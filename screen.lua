local Players = game:GetService("Players")
local UserInputService = game:GetService("UserInputService")
local RunService = game:GetService("RunService")
local HttpService = game:GetService("HttpService")
local CoreGui = game:GetService("CoreGui")
local player = Players.LocalPlayer
local mouse = player:GetMouse()
local env = (getgenv and getgenv()) or _G
local send_request = (syn and syn.request) or (http and http.request) or (fluxus and fluxus.request) or http_request or request
local read_clipboard = getclipboard

local LAN_HOST = "192.168.1.9"

local Settings = {
	cols = 60,
	rows = 34,
	screen_width = 32,
	neon = true,
	brightness = 60,
	stream_threshold = 8,
	distance = 40,
	thickness = 0.5,
	brush_size = 1,
	tool = "pen",
	color = Color3.fromRGB(255, 0, 0),
	background = Color3.new(0, 0, 0),
	autoplay_seconds = 3,
	fill_shapes = false,
	mirror_x = false,
	mirror_y = false,
	import_fit = "fit",
	match_ratio = false,
	use_converter = true,
	export_scale = 8,
	use_clone = true,
	prefix = ".",
	stream_url = "http://" .. LAN_HOST .. ":8765",
	stream_fps = 24,
	anticrash = true,
}

local Limits = {
	min_grid = 2,
	max_grid = 256,
	max_parts = math.huge,
	concurrency = 20,
	batch_size = 100,
	fast_batch = 400,
	clone_batch = 1000,
	flush_interval = 0.03,
	max_layers = 16,
	history_limit = 100,
	max_source_pixels = 16000000,
	max_download_bytes = 40000000,
}

local MENU_KEY = Enum.KeyCode.Insert
local DEFAULT_FILE = "pixel_screen.json"
local DEFAULT_PNG = "pixel_screen.png"
local IMAGE_DIR = "pixel_screen_images"
local UPDATE_URL = "https://raw.githubusercontent.com/XaniiButWorst/pixel-tool/main/screen.lua"
local BUILD_ID = "2026-12-24-3"

local SyncAction = {
	create_part = "CreatePart",
	clone = "Clone",
	material = "SyncMaterial",
	resize = "SyncResize",
	color = "SyncColor",
	anchor = "SyncAnchor",
	collision = "SyncCollision",
	remove = "Remove",
}

local FRAMES = {}

local Codec = (function()
	local band, bor, bxor, lshift, rshift = bit32.band, bit32.bor, bit32.bxor, bit32.lshift, bit32.rshift
	local readu8, writeu8 = buffer.readu8, buffer.writeu8
	local readu32, writeu32 = buffer.readu32, buffer.writeu32
	local readi16, writei16 = buffer.readi16, buffer.writei16

	local function pause()
		task.wait()
	end

	local LEN_BASE = { 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258 }
	local LEN_EXTRA = { 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0 }
	local DIST_BASE = { 1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577 }
	local DIST_EXTRA = { 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13 }
	local CL_ORDER = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 }

	local function build_table(lengths, first, count_n)
		local count = {}
		for i = 0, 15 do
			count[i] = 0
		end
		local maxbits = 0
		for i = 1, count_n do
			local l = lengths[first + i]
			count[l] += 1
			if l > maxbits then
				maxbits = l
			end
		end
		if maxbits == 0 then
			return { 0 }, 0
		end
		count[0] = 0
		local next_code = {}
		local code = 0
		for bits = 1, 15 do
			code = (code + count[bits - 1]) * 2
			next_code[bits] = code
		end
		local size = lshift(1, maxbits)
		local out = table.create(size, 0)
		for sym = 0, count_n - 1 do
			local l = lengths[first + sym + 1]
			if l > 0 then
				local c = next_code[l]
				next_code[l] = c + 1
				local rev = 0
				for _ = 1, l do
					rev = rev * 2 + band(c, 1)
					c = rshift(c, 1)
				end
				local entry = sym * 16 + l
				local idx = rev
				local step = lshift(1, l)
				while idx < size do
					out[idx + 1] = entry
					idx += step
				end
			end
		end
		return out, maxbits
	end

	local fixed_tables = nil
	local function get_fixed_tables()
		if not fixed_tables then
			local lengths = table.create(288, 8)
			for i = 145, 256 do
				lengths[i] = 9
			end
			for i = 257, 280 do
				lengths[i] = 7
			end
			local lit, lit_bits = build_table(lengths, 0, 288)
			local dist, dist_bits = build_table(table.create(30, 5), 0, 30)
			fixed_tables = { lit = lit, lit_bits = lit_bits, dist = dist, dist_bits = dist_bits }
		end
		return fixed_tables
	end

	local function inflate(src, pos, out_size)
		local n = buffer.len(src)
		local out = buffer.create(out_size)
		local o = 0
		local bitbuf, bitcnt = 0, 0

		local function need(count)
			while bitcnt < count do
				local b = 0
				if pos < n then
					b = readu8(src, pos)
				end
				pos += 1
				bitbuf = bor(bitbuf, lshift(b, bitcnt))
				bitcnt += 8
			end
		end

		while true do
			need(16)
			if pos > n + 8 then
				error("compressed data is truncated")
			end
			local final = band(bitbuf, 1)
			local btype = band(rshift(bitbuf, 1), 3)
			bitbuf = rshift(bitbuf, 3)
			bitcnt -= 3
			if btype == 0 then
				pos -= bitcnt // 8
				bitbuf, bitcnt = 0, 0
				if pos + 4 > n then
					error("compressed data is truncated")
				end
				local len = readu8(src, pos) + readu8(src, pos + 1) * 256
				local nlen = readu8(src, pos + 2) + readu8(src, pos + 3) * 256
				if bxor(len, 65535) ~= nlen then
					error("bad stored block")
				end
				pos += 4
				if pos + len > n or o + len > out_size then
					error("stored block overflow")
				end
				buffer.copy(out, o, src, pos, len)
				pos += len
				o += len
			elseif btype == 1 or btype == 2 then
				local lit_table, lit_bits, dist_table, dist_bits
				if btype == 1 then
					local fixed = get_fixed_tables()
					lit_table, lit_bits, dist_table, dist_bits = fixed.lit, fixed.lit_bits, fixed.dist, fixed.dist_bits
				else
					local hlit = band(bitbuf, 31) + 257
					bitbuf = rshift(bitbuf, 5)
					bitcnt -= 5
					local hdist = band(bitbuf, 31) + 1
					bitbuf = rshift(bitbuf, 5)
					bitcnt -= 5
					need(16)
					local hclen = band(bitbuf, 15) + 4
					bitbuf = rshift(bitbuf, 4)
					bitcnt -= 4
					local cl_lengths = table.create(19, 0)
					for i = 1, hclen do
						need(3)
						cl_lengths[CL_ORDER[i] + 1] = band(bitbuf, 7)
						bitbuf = rshift(bitbuf, 3)
						bitcnt -= 3
					end
					local cl_table, cl_bits = build_table(cl_lengths, 0, 19)
					if cl_bits == 0 then
						error("bad code length table")
					end
					local total = hlit + hdist
					local lengths = table.create(total, 0)
					local cl_mask = lshift(1, cl_bits) - 1
					local i = 1
					while i <= total do
						need(16)
						local e = cl_table[band(bitbuf, cl_mask) + 1]
						if e == 0 then
							error("bad code length code")
						end
						local l = band(e, 15)
						local sym = rshift(e, 4)
						bitbuf = rshift(bitbuf, l)
						bitcnt -= l
						if sym < 16 then
							lengths[i] = sym
							i += 1
						else
							local val, rep = 0, 0
							if sym == 16 then
								if i == 1 then
									error("bad repeat code")
								end
								val = lengths[i - 1]
								rep = 3 + band(bitbuf, 3)
								bitbuf = rshift(bitbuf, 2)
								bitcnt -= 2
							elseif sym == 17 then
								rep = 3 + band(bitbuf, 7)
								bitbuf = rshift(bitbuf, 3)
								bitcnt -= 3
							else
								rep = 11 + band(bitbuf, 127)
								bitbuf = rshift(bitbuf, 7)
								bitcnt -= 7
							end
							if i - 1 + rep > total then
								error("bad repeat length")
							end
							for _ = 1, rep do
								lengths[i] = val
								i += 1
							end
						end
					end
					lit_table, lit_bits = build_table(lengths, 0, hlit)
					dist_table, dist_bits = build_table(lengths, hlit, hdist)
				end
				local lit_mask = lshift(1, lit_bits) - 1
				local dist_mask = lshift(1, dist_bits) - 1
				while true do
					while bitcnt < 16 do
						local b = 0
						if pos < n then
							b = readu8(src, pos)
						end
						pos += 1
						bitbuf = bor(bitbuf, lshift(b, bitcnt))
						bitcnt += 8
					end
					local e = lit_table[band(bitbuf, lit_mask) + 1]
					if e == 0 then
						error("bad literal code")
					end
					local l = band(e, 15)
					local sym = rshift(e, 4)
					bitbuf = rshift(bitbuf, l)
					bitcnt -= l
					if sym < 256 then
						if o >= out_size then
							error("output overflow")
						end
						writeu8(out, o, sym)
						o += 1
					elseif sym == 256 then
						break
					else
						sym -= 256
						if sym > 29 then
							error("bad length symbol")
						end
						local length = LEN_BASE[sym]
						local eb = LEN_EXTRA[sym]
						if eb > 0 then
							need(16)
							length += band(bitbuf, lshift(1, eb) - 1)
							bitbuf = rshift(bitbuf, eb)
							bitcnt -= eb
						end
						need(16)
						local de = dist_table[band(bitbuf, dist_mask) + 1]
						if de == 0 then
							error("bad distance code")
						end
						local dl = band(de, 15)
						local dsym = rshift(de, 4) + 1
						bitbuf = rshift(bitbuf, dl)
						bitcnt -= dl
						if dsym > 30 then
							error("bad distance symbol")
						end
						local dist = DIST_BASE[dsym]
						local deb = DIST_EXTRA[dsym]
						if deb > 0 then
							need(16)
							dist += band(bitbuf, lshift(1, deb) - 1)
							bitbuf = rshift(bitbuf, deb)
							bitcnt -= deb
						end
						if dist > o or o + length > out_size then
							error("bad distance")
						end
						if dist >= length then
							buffer.copy(out, o, out, o - dist, length)
						else
							for k = 0, length - 1 do
								writeu8(out, o + k, readu8(out, o + k - dist))
							end
						end
						o += length
					end
				end
				if pos > n + 8 then
					error("compressed data is truncated")
				end
				pause()
			else
				error("bad block type")
			end
			if final == 1 then
				break
			end
		end
		return out, o
	end

	local PNG_SIGNATURE = "\137PNG\r\n\26\n"
	local ADAM7 = { { 0, 0, 8, 8 }, { 4, 0, 8, 8 }, { 0, 4, 4, 8 }, { 2, 0, 4, 4 }, { 0, 2, 2, 4 }, { 1, 0, 2, 2 }, { 0, 1, 1, 2 } }
	local PNG_SAMPLES = { [0] = 1, [2] = 3, [3] = 1, [4] = 2, [6] = 4 }
	local PNG_DEPTHS = {
		[0] = { [1] = true, [2] = true, [4] = true, [8] = true, [16] = true },
		[2] = { [8] = true, [16] = true },
		[3] = { [1] = true, [2] = true, [4] = true, [8] = true },
		[4] = { [8] = true, [16] = true },
		[6] = { [8] = true, [16] = true },
	}

	local function unfilter_row(raw, row, prev, stride, bpp, ft)
		if ft == 0 then
			return
		elseif ft == 1 then
			for i = bpp, stride - 1 do
				writeu8(raw, row + i, band(readu8(raw, row + i) + readu8(raw, row + i - bpp), 255))
			end
		elseif ft == 2 then
			if prev >= 0 then
				for i = 0, stride - 1 do
					writeu8(raw, row + i, band(readu8(raw, row + i) + readu8(raw, prev + i), 255))
				end
			end
		elseif ft == 3 then
			for i = 0, stride - 1 do
				local left, up = 0, 0
				if i >= bpp then
					left = readu8(raw, row + i - bpp)
				end
				if prev >= 0 then
					up = readu8(raw, prev + i)
				end
				writeu8(raw, row + i, band(readu8(raw, row + i) + rshift(left + up, 1), 255))
			end
		elseif ft == 4 then
			for i = 0, stride - 1 do
				local a, b, c = 0, 0, 0
				if i >= bpp then
					a = readu8(raw, row + i - bpp)
				end
				if prev >= 0 then
					b = readu8(raw, prev + i)
					if i >= bpp then
						c = readu8(raw, prev + i - bpp)
					end
				end
				local pa, pb, pc = math.abs(b - c), math.abs(a - c), math.abs(a + b - 2 * c)
				local pr = c
				if pa <= pb and pa <= pc then
					pr = a
				elseif pb <= pc then
					pr = b
				end
				writeu8(raw, row + i, band(readu8(raw, row + i) + pr, 255))
			end
		else
			error("bad png filter")
		end
	end

	local function decode_png(data, max_pixels)
		if string.sub(data, 1, 8) ~= PNG_SIGNATURE then
			error("not a png")
		end
		local pos, n = 9, #data
		local w, h, depth, ct, interlace
		local pal_r, pal_g, pal_b = {}, {}, {}
		local pal_count = 0
		local trns = nil
		local idat = {}
		while pos + 7 <= n do
			local length = string.unpack(">I4", data, pos)
			local ctype = string.sub(data, pos + 4, pos + 7)
			local body = pos + 8
			if body + length - 1 > n then
				error("png chunk is truncated")
			end
			if ctype == "IHDR" then
				w, h = string.unpack(">I4I4", data, body)
				local comp, filt
				depth, ct, comp, filt, interlace = string.byte(data, body + 8, body + 12)
				if comp ~= 0 or filt ~= 0 then
					error("bad png header")
				end
			elseif ctype == "PLTE" then
				pal_count = length // 3
				for k = 1, pal_count do
					local r, g, b = string.byte(data, body + (k - 1) * 3, body + (k - 1) * 3 + 2)
					pal_r[k], pal_g[k], pal_b[k] = r, g, b
				end
			elseif ctype == "tRNS" then
				trns = string.sub(data, body, body + length - 1)
			elseif ctype == "IDAT" then
				table.insert(idat, string.sub(data, body, body + length - 1))
			elseif ctype == "IEND" then
				break
			end
			pos = body + length + 4
		end
		if not w or w < 1 or h < 1 then
			error("png has no header")
		end
		if w * h > max_pixels then
			error("image is too large")
		end
		if not PNG_DEPTHS[ct] or not PNG_DEPTHS[ct][depth] then
			error("unsupported png type")
		end
		if interlace > 1 then
			error("bad png interlace")
		end
		if ct == 3 and pal_count == 0 then
			error("png palette is missing")
		end
		local z = table.concat(idat)
		if #z < 2 then
			error("png has no data")
		end
		local cmf, flg = string.byte(z, 1, 2)
		if band(cmf, 15) ~= 8 or band(flg, 32) ~= 0 then
			error("bad zlib header")
		end
		local bits_pp = PNG_SAMPLES[ct] * depth
		local bpp = math.max(1, (bits_pp + 7) // 8)
		local passes = interlace == 0 and { { 0, 0, 1, 1 } } or ADAM7
		local plan = {}
		local total = 0
		for _, p in ipairs(passes) do
			local xs, ys, dx, dy = p[1], p[2], p[3], p[4]
			local pw = w > xs and (w - xs + dx - 1) // dx or 0
			local ph = h > ys and (h - ys + dy - 1) // dy or 0
			if pw > 0 and ph > 0 then
				local stride = (pw * bits_pp + 7) // 8
				table.insert(plan, { xs = xs, ys = ys, dx = dx, dy = dy, pw = pw, ph = ph, stride = stride })
				total += ph * (stride + 1)
			end
		end
		local raw, got = inflate(buffer.fromstring(z), 2, total)
		if got < total then
			error("png data is truncated")
		end
		local rgba = buffer.create(w * h * 4)
		local key_gray, key_r, key_g, key_b = -1, -1, -1, -1
		if trns then
			if ct == 0 and #trns >= 2 then
				local hi, lo = string.byte(trns, 1, 2)
				key_gray = hi * 256 + lo
			elseif ct == 2 and #trns >= 6 then
				local a1, a2, b1, b2, c1, c2 = string.byte(trns, 1, 6)
				key_r, key_g, key_b = a1 * 256 + a2, b1 * 256 + b2, c1 * 256 + c2
			end
		end

		local function convert_row(row, y, xs, dx, pw)
			local base = y * w
			if ct == 6 then
				if depth == 8 then
					for px = 0, pw - 1 do
						writeu32(rgba, (base + xs + px * dx) * 4, readu32(raw, row + px * 4))
					end
				else
					for px = 0, pw - 1 do
						local o = row + px * 8
						local v = readu8(raw, o) + readu8(raw, o + 2) * 256 + readu8(raw, o + 4) * 65536 + readu8(raw, o + 6) * 16777216
						writeu32(rgba, (base + xs + px * dx) * 4, v)
					end
				end
			elseif ct == 2 then
				for px = 0, pw - 1 do
					local r, g, b, a
					if depth == 8 then
						local o = row + px * 3
						r, g, b = readu8(raw, o), readu8(raw, o + 1), readu8(raw, o + 2)
						a = (r == key_r and g == key_g and b == key_b) and 0 or 255
					else
						local o = row + px * 6
						r, g, b = readu8(raw, o), readu8(raw, o + 2), readu8(raw, o + 4)
						local r16 = r * 256 + readu8(raw, o + 1)
						local g16 = g * 256 + readu8(raw, o + 3)
						local b16 = b * 256 + readu8(raw, o + 5)
						a = (r16 == key_r and g16 == key_g and b16 == key_b) and 0 or 255
					end
					writeu32(rgba, (base + xs + px * dx) * 4, r + g * 256 + b * 65536 + a * 16777216)
				end
			elseif ct == 4 then
				for px = 0, pw - 1 do
					local v, a
					if depth == 8 then
						local o = row + px * 2
						v, a = readu8(raw, o), readu8(raw, o + 1)
					else
						local o = row + px * 4
						v, a = readu8(raw, o), readu8(raw, o + 2)
					end
					writeu32(rgba, (base + xs + px * dx) * 4, v + v * 256 + v * 65536 + a * 16777216)
				end
			else
				local maxv = lshift(1, depth) - 1
				for px = 0, pw - 1 do
					local sv, v
					if depth == 16 then
						local o = row + px * 2
						v = readu8(raw, o)
						sv = v * 256 + readu8(raw, o + 1)
					elseif depth == 8 then
						sv = readu8(raw, row + px)
						v = sv
					else
						local bitoff = px * depth
						local byte = readu8(raw, row + rshift(bitoff, 3))
						sv = band(rshift(byte, 8 - depth - band(bitoff, 7)), maxv)
						v = sv
					end
					local pixel
					if ct == 0 then
						if depth < 8 then
							v = sv * (255 // maxv)
						end
						local a = sv == key_gray and 0 or 255
						pixel = v + v * 256 + v * 65536 + a * 16777216
					else
						if sv >= pal_count then
							error("bad png palette index")
						end
						local a = 255
						if trns and sv < #trns then
							a = string.byte(trns, sv + 1)
						end
						pixel = pal_r[sv + 1] + pal_g[sv + 1] * 256 + pal_b[sv + 1] * 65536 + a * 16777216
					end
					writeu32(rgba, (base + xs + px * dx) * 4, pixel)
				end
			end
		end

		local p = 0
		for _, step in ipairs(plan) do
			local prev = -1
			for py = 0, step.ph - 1 do
				local ft = readu8(raw, p)
				local row = p + 1
				unfilter_row(raw, row, prev, step.stride, bpp, ft)
				convert_row(row, step.ys + py * step.dy, step.xs, step.dx, step.pw)
				prev = row
				p += step.stride + 1
				if py % 256 == 255 then
					pause()
				end
			end
		end
		return { w = w, h = h, data = rgba }
	end

	local ZZ = { 0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5, 12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28, 35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51, 58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63 }

	local COS = table.create(64, 0)
	for u = 0, 7 do
		for x = 0, 7 do
			COS[u * 8 + x + 1] = 0.5 * (u == 0 and math.sqrt(0.5) or 1) * math.cos((2 * x + 1) * u * math.pi / 16)
		end
	end

	local function build_huff(counts, symbols)
		local tbl = table.create(65536, 0)
		local code, k = 0, 0
		for l = 1, 16 do
			for _ = 1, counts[l] do
				k += 1
				local sym = symbols[k]
				local span = lshift(1, 16 - l)
				local base = code * span
				if base + span > 65536 then
					error("bad huffman table")
				end
				local entry = sym * 32 + l
				for j = 1, span do
					tbl[base + j] = entry
				end
				code += 1
			end
			code *= 2
		end
		return tbl
	end

	local function extend(v, k)
		if v < lshift(1, k - 1) then
			return v - lshift(1, k) + 1
		end
		return v
	end

	local idct_tmp = table.create(64, 0)

	local function idct_block(coef, off, q, plane, stride, px, py)
		local base = off * 2
		local dc_only = true
		for i = 1, 63 do
			if readi16(coef, base + i * 2) ~= 0 then
				dc_only = false
				break
			end
		end
		if dc_only then
			local v = math.clamp(math.floor(readi16(coef, base) * q[1] * 0.125 + 128.5), 0, 255)
			for y = 0, 7 do
				buffer.fill(plane, (py + y) * stride + px, v, 8)
			end
			return
		end
		local tmp = idct_tmp
		for i = 1, 64 do
			tmp[i] = 0
		end
		for v = 0, 7 do
			local row = v * 8
			for u = 0, 7 do
				local c = readi16(coef, base + (row + u) * 2)
				if c ~= 0 then
					c *= q[row + u + 1]
					local cu = u * 8
					for x = 0, 7 do
						tmp[row + x + 1] += c * COS[cu + x + 1]
					end
				end
			end
		end
		for x = 0, 7 do
			for y = 0, 7 do
				local s = 0
				for v = 0, 7 do
					local t = tmp[v * 8 + x + 1]
					if t ~= 0 then
						s += t * COS[v * 8 + y + 1]
					end
				end
				local val = math.clamp(math.floor(s + 128.5), 0, 255)
				writeu8(plane, (py + y) * stride + px + x, val)
			end
		end
	end

	local function decode_jpeg(data, max_pixels)
		local src = buffer.fromstring(data)
		local n = buffer.len(src)
		if n < 4 or readu8(src, 0) ~= 255 or readu8(src, 1) ~= 216 then
			error("not a jpeg")
		end
		local pos = 2
		local qts, dc_tables, ac_tables = {}, {}, {}
		local frame = nil
		local restart, adobe, progressive = 0, -1, false
		local spos, acc, nbits, marker_hit, eobrun = 0, 0, 0, false, 0

		local function fill()
			while nbits <= 24 do
				local b = 0
				local skip = false
				if not marker_hit and spos < n then
					b = readu8(src, spos)
					if b == 255 then
						local b2 = 217
						if spos + 1 < n then
							b2 = readu8(src, spos + 1)
						end
						if b2 == 0 then
							spos += 2
						elseif b2 == 255 then
							spos += 1
							skip = true
						else
							marker_hit = true
							b = 0
						end
					else
						spos += 1
					end
				end
				if not skip then
					acc = lshift(acc, 8) + b
					nbits += 8
				end
			end
		end

		local function huff(tbl)
			if nbits < 16 then
				fill()
			end
			local e = tbl[band(rshift(acc, nbits - 16), 65535) + 1]
			if e == 0 then
				error("bad huffman code")
			end
			nbits -= band(e, 31)
			return rshift(e, 5)
		end

		local function receive(k)
			if k == 0 then
				return 0
			end
			if nbits < k then
				fill()
			end
			local v = band(rshift(acc, nbits - k), lshift(1, k) - 1)
			nbits -= k
			return v
		end

		local function decode_baseline(comp, off, dct, act)
			local coef = comp.coef
			local t = huff(dct)
			local diff = 0
			if t > 0 then
				diff = extend(receive(t), t)
			end
			comp.pred += diff
			writei16(coef, off * 2, comp.pred)
			local k = 1
			while k < 64 do
				local rs = huff(act)
				local s, r = band(rs, 15), rshift(rs, 4)
				if s == 0 then
					if r < 15 then
						break
					end
					k += 16
				else
					k += r
					if k > 63 then
						break
					end
					writei16(coef, (off + ZZ[k + 1]) * 2, extend(receive(s), s))
					k += 1
				end
			end
		end

		local function decode_dc_first(comp, off, dct, al)
			local t = huff(dct)
			local diff = 0
			if t > 0 then
				diff = extend(receive(t), t)
			end
			comp.pred += diff
			writei16(comp.coef, off * 2, comp.pred * lshift(1, al))
		end

		local function decode_dc_refine(comp, off, al)
			if receive(1) == 1 then
				writei16(comp.coef, off * 2, readi16(comp.coef, off * 2) + lshift(1, al))
			end
		end

		local function decode_ac_first(comp, off, act, ss, se, al)
			if eobrun > 0 then
				eobrun -= 1
				return
			end
			local coef = comp.coef
			local k = ss
			while k <= se do
				local rs = huff(act)
				local s, r = band(rs, 15), rshift(rs, 4)
				if s == 0 then
					if r < 15 then
						eobrun = receive(r) + lshift(1, r) - 1
						break
					end
					k += 16
				else
					k += r
					if k > 63 then
						break
					end
					writei16(coef, (off + ZZ[k + 1]) * 2, extend(receive(s), s) * lshift(1, al))
					k += 1
				end
			end
		end

		local function refine_nonzero(coef, idx, p1)
			local v = readi16(coef, idx)
			if receive(1) == 1 then
				if band(math.abs(v), p1) == 0 then
					if v >= 0 then
						writei16(coef, idx, v + p1)
					else
						writei16(coef, idx, v - p1)
					end
				end
			end
		end

		local function decode_ac_refine(comp, off, act, ss, se, al)
			local coef = comp.coef
			local p1 = lshift(1, al)
			local k = ss
			if eobrun == 0 then
				while k <= se do
					local rs = huff(act)
					local s, r = band(rs, 15), rshift(rs, 4)
					if s ~= 0 then
						if receive(1) == 1 then
							s = p1
						else
							s = -p1
						end
					elseif r ~= 15 then
						eobrun = lshift(1, r)
						if r > 0 then
							eobrun += receive(r)
						end
						break
					end
					while k <= se do
						local idx = (off + ZZ[k + 1]) * 2
						if readi16(coef, idx) ~= 0 then
							refine_nonzero(coef, idx, p1)
						else
							r -= 1
							if r < 0 then
								break
							end
						end
						k += 1
					end
					if s ~= 0 and k <= se then
						writei16(coef, (off + ZZ[k + 1]) * 2, s)
					end
					k += 1
				end
			end
			if eobrun > 0 then
				while k <= se do
					local idx = (off + ZZ[k + 1]) * 2
					if readi16(coef, idx) ~= 0 then
						refine_nonzero(coef, idx, p1)
					end
					k += 1
				end
				eobrun -= 1
			end
		end

		local function decode_scan(scan, ss, se, ah, al)
			local single = #scan == 1
			local total
			if single then
				total = scan[1].comp.bw * scan[1].comp.bh
			else
				total = frame.mx * frame.my
			end
			for _, s in ipairs(scan) do
				s.comp.pred = 0
			end
			eobrun = 0
			for mcu = 0, total - 1 do
				if restart > 0 and mcu > 0 and mcu % restart == 0 then
					acc, nbits, marker_hit = 0, 0, false
					local p = spos
					while p + 1 < n and not (readu8(src, p) == 255 and readu8(src, p + 1) >= 208 and readu8(src, p + 1) <= 215) do
						p += 1
					end
					spos = p + 2
					for _, s in ipairs(scan) do
						s.comp.pred = 0
					end
					eobrun = 0
				end
				for _, s in ipairs(scan) do
					local comp = s.comp
					local v_count, h_count = comp.v, comp.h
					if single then
						v_count, h_count = 1, 1
					end
					for v = 0, v_count - 1 do
						for h = 0, h_count - 1 do
							local brow, bcol
							if single then
								brow, bcol = mcu // comp.bw, mcu % comp.bw
							else
								brow = (mcu // frame.mx) * comp.v + v
								bcol = (mcu % frame.mx) * comp.h + h
							end
							local off = (brow * comp.bpl + bcol) * 64
							if not progressive then
								decode_baseline(comp, off, dc_tables[s.td], ac_tables[s.ta])
							elseif ss == 0 then
								if ah == 0 then
									decode_dc_first(comp, off, dc_tables[s.td], al)
								else
									decode_dc_refine(comp, off, al)
								end
							elseif ah == 0 then
								decode_ac_first(comp, off, ac_tables[s.ta], ss, se, al)
							else
								decode_ac_refine(comp, off, ac_tables[s.ta], ss, se, al)
							end
						end
					end
				end
				if mcu % 512 == 511 then
					pause()
				end
			end
		end

		while pos < n do
			if readu8(src, pos) ~= 255 then
				pos += 1
				continue
			end
			while pos < n and readu8(src, pos) == 255 do
				pos += 1
			end
			if pos >= n then
				break
			end
			local marker = readu8(src, pos)
			pos += 1
			if marker == 0 or marker == 1 or (marker >= 208 and marker <= 216) then
				continue
			end
			if marker == 217 then
				break
			end
			if pos + 2 > n then
				break
			end
			local length = readu8(src, pos) * 256 + readu8(src, pos + 1)
			local seg = pos + 2
			local seg_end = pos + length
			if seg_end > n then
				error("jpeg segment is truncated")
			end
			if marker == 219 then
				local p = seg
				while p < seg_end do
					local pq, tq = rshift(readu8(src, p), 4), band(readu8(src, p), 15)
					p += 1
					local qt = table.create(64, 0)
					for i = 0, 63 do
						if pq == 0 then
							qt[ZZ[i + 1] + 1] = readu8(src, p)
							p += 1
						else
							qt[ZZ[i + 1] + 1] = readu8(src, p) * 256 + readu8(src, p + 1)
							p += 2
						end
					end
					qts[tq] = qt
				end
			elseif marker == 192 or marker == 193 or marker == 194 then
				if frame then
					error("jpeg has multiple frames")
				end
				progressive = marker == 194
				if readu8(src, seg) ~= 8 then
					error("unsupported jpeg precision")
				end
				local height = readu8(src, seg + 1) * 256 + readu8(src, seg + 2)
				local width = readu8(src, seg + 3) * 256 + readu8(src, seg + 4)
				local nc = readu8(src, seg + 5)
				if width < 1 or height < 1 or (nc ~= 1 and nc ~= 3) then
					error("unsupported jpeg layout")
				end
				if width * height > max_pixels then
					error("image is too large")
				end
				local comps = {}
				local hmax, vmax = 1, 1
				for i = 0, nc - 1 do
					local o = seg + 6 + i * 3
					local hv = readu8(src, o + 1)
					local c = { id = readu8(src, o), h = rshift(hv, 4), v = band(hv, 15), tq = readu8(src, o + 2), pred = 0 }
					if c.h < 1 or c.v < 1 or c.h > 4 or c.v > 4 then
						error("bad jpeg sampling")
					end
					hmax, vmax = math.max(hmax, c.h), math.max(vmax, c.v)
					table.insert(comps, c)
				end
				local mx = math.ceil(width / (8 * hmax))
				local my = math.ceil(height / (8 * vmax))
				for _, c in ipairs(comps) do
					c.bw = math.ceil(math.ceil(width * c.h / hmax) / 8)
					c.bh = math.ceil(math.ceil(height * c.v / vmax) / 8)
					c.bpl = mx * c.h
					c.bpc = my * c.v
					c.coef = buffer.create(c.bpl * c.bpc * 128)
				end
				frame = { w = width, h = height, comps = comps, hmax = hmax, vmax = vmax, mx = mx, my = my }
			elseif marker == 196 then
				local p = seg
				while p < seg_end do
					local info = readu8(src, p)
					local tc, th = rshift(info, 4), band(info, 15)
					local counts, total = {}, 0
					for i = 1, 16 do
						counts[i] = readu8(src, p + i)
						total += counts[i]
					end
					local symbols = {}
					for i = 1, total do
						symbols[i] = readu8(src, p + 16 + i)
					end
					p += 17 + total
					local tbl = build_huff(counts, symbols)
					if tc == 0 then
						dc_tables[th] = tbl
					else
						ac_tables[th] = tbl
					end
				end
			elseif marker == 221 then
				restart = readu8(src, seg) * 256 + readu8(src, seg + 1)
			elseif marker == 238 then
				if seg_end - seg >= 12 and string.char(readu8(src, seg), readu8(src, seg + 1), readu8(src, seg + 2), readu8(src, seg + 3), readu8(src, seg + 4)) == "Adobe" then
					adobe = readu8(src, seg + 11)
				end
			elseif marker == 218 then
				if not frame then
					error("jpeg scan before frame")
				end
				local ns = readu8(src, seg)
				local scan = {}
				for i = 0, ns - 1 do
					local cid = readu8(src, seg + 1 + i * 2)
					local tt = readu8(src, seg + 2 + i * 2)
					local comp = nil
					for _, c in ipairs(frame.comps) do
						if c.id == cid then
							comp = c
						end
					end
					if not comp then
						error("bad jpeg scan component")
					end
					table.insert(scan, { comp = comp, td = rshift(tt, 4), ta = band(tt, 15) })
				end
				local ss = readu8(src, seg + 1 + ns * 2)
				local se = readu8(src, seg + 2 + ns * 2)
				local ahal = readu8(src, seg + 3 + ns * 2)
				local ah, al = rshift(ahal, 4), band(ahal, 15)
				if not progressive then
					ss, se, ah, al = 0, 63, 0, 0
				end
				if se > 63 or ss > se then
					error("bad jpeg scan range")
				end
				for _, s in ipairs(scan) do
					local need_dc = not progressive or (ss == 0 and ah == 0)
					local need_ac = not progressive or ss > 0
					if (need_dc and not dc_tables[s.td]) or (need_ac and not ac_tables[s.ta]) then
						error("missing jpeg huffman table")
					end
				end
				spos = seg_end
				acc, nbits, marker_hit = 0, 0, false
				decode_scan(scan, ss, se, ah, al)
				pos = spos
				while pos + 1 < n and not (readu8(src, pos) == 255 and readu8(src, pos + 1) ~= 0 and readu8(src, pos + 1) ~= 255 and not (readu8(src, pos + 1) >= 208 and readu8(src, pos + 1) <= 215)) do
					pos += 1
				end
				continue
			elseif marker == 195 or (marker >= 197 and marker <= 199) or (marker >= 201 and marker <= 203) or (marker >= 205 and marker <= 207) then
				error("unsupported jpeg type")
			end
			pos = seg_end
		end
		if not frame then
			error("jpeg has no frame")
		end

		local w, h, comps = frame.w, frame.h, frame.comps
		for _, c in ipairs(comps) do
			local stride = c.bpl * 8
			local plane = buffer.create(stride * c.bpc * 8)
			local q = qts[c.tq]
			if not q then
				error("missing jpeg quantization table")
			end
			for brow = 0, c.bpc - 1 do
				for bcol = 0, c.bpl - 1 do
					idct_block(c.coef, (brow * c.bpl + bcol) * 64, q, plane, stride, bcol * 8, brow * 8)
				end
				if brow % 16 == 15 then
					pause()
				end
			end
			c.plane, c.stride = plane, stride
		end
		local hmax, vmax = frame.hmax, frame.vmax
		local rgba = buffer.create(w * h * 4)
		local xmaps = {}
		for ci, c in ipairs(comps) do
			local m = table.create(w, 0)
			for x = 0, w - 1 do
				m[x + 1] = x * c.h // hmax
			end
			xmaps[ci] = m
		end
		if #comps == 1 then
			local c = comps[1]
			local xm = xmaps[1]
			for y = 0, h - 1 do
				local rowo = (y * c.v // vmax) * c.stride
				for x = 0, w - 1 do
					local v = readu8(c.plane, rowo + xm[x + 1])
					writeu32(rgba, (y * w + x) * 4, v + v * 256 + v * 65536 + 4278190080)
				end
				if y % 64 == 63 then
					pause()
				end
			end
		else
			local rgb_mode = adobe == 0 or (comps[1].id == 82 and comps[2].id == 71 and comps[3].id == 66)
			local c1, c2, c3 = comps[1], comps[2], comps[3]
			local m1, m2, m3 = xmaps[1], xmaps[2], xmaps[3]
			for y = 0, h - 1 do
				local r1 = (y * c1.v // vmax) * c1.stride
				local r2 = (y * c2.v // vmax) * c2.stride
				local r3 = (y * c3.v // vmax) * c3.stride
				for x = 0, w - 1 do
					local a = readu8(c1.plane, r1 + m1[x + 1])
					local b = readu8(c2.plane, r2 + m2[x + 1])
					local c = readu8(c3.plane, r3 + m3[x + 1])
					local r, g, bl = a, b, c
					if not rgb_mode then
						local cb, cr = b - 128, c - 128
						r = math.clamp(math.floor(a + 1.402 * cr + 0.5), 0, 255)
						g = math.clamp(math.floor(a - 0.344136 * cb - 0.714136 * cr + 0.5), 0, 255)
						bl = math.clamp(math.floor(a + 1.772 * cb + 0.5), 0, 255)
					end
					writeu32(rgba, (y * w + x) * 4, r + g * 256 + bl * 65536 + 4278190080)
				end
				if y % 64 == 63 then
					pause()
				end
			end
		end
		return { w = w, h = h, data = rgba }
	end

	local function decode_image(data, max_pixels)
		local b1, b2, b3, b4 = string.byte(data, 1, 4)
		if b1 == 137 and b2 == 80 and b3 == 78 and b4 == 71 then
			return decode_png(data, max_pixels), "png"
		elseif b1 == 255 and b2 == 216 then
			return decode_jpeg(data, max_pixels), "jpeg"
		elseif b1 == 71 and b2 == 73 and b3 == 70 then
			error("unsupported gif")
		elseif b1 == 82 and b2 == 73 and b3 == 70 and b4 == 70 then
			error("unsupported webp")
		end
		error("unsupported image format")
	end

	local crc_table = nil
	local function crc32(str)
		if not crc_table then
			crc_table = table.create(256, 0)
			for i = 0, 255 do
				local c = i
				for _ = 1, 8 do
					if band(c, 1) == 1 then
						c = bxor(0xEDB88320, rshift(c, 1))
					else
						c = rshift(c, 1)
					end
				end
				crc_table[i + 1] = c
			end
		end
		local c = 0xFFFFFFFF
		for i = 1, #str do
			c = bxor(crc_table[band(bxor(c, string.byte(str, i)), 255) + 1], rshift(c, 8))
		end
		return bxor(c, 0xFFFFFFFF)
	end

	local function png_chunk(kind, body)
		return string.pack(">I4", #body) .. kind .. body .. string.pack(">I4", crc32(kind .. body))
	end

	local function encode_png(w, h, rows)
		local raw = "\0" .. table.concat(rows, "\0")
		local pieces = { "\120\1" }
		local total = #raw
		local at = 1
		while at <= total do
			local len = math.min(65535, total - at + 1)
			local final = (at + len > total) and 1 or 0
			table.insert(pieces, string.char(final) .. string.pack("<I2I2", len, bxor(len, 65535)) .. string.sub(raw, at, at + len - 1))
			at += len
		end
		local a, b = 1, 0
		for i = 1, total do
			a = (a + string.byte(raw, i)) % 65521
			b = (b + a) % 65521
		end
		table.insert(pieces, string.pack(">I4", b * 65536 + a))
		return PNG_SIGNATURE .. png_chunk("IHDR", string.pack(">I4I4BBBBB", w, h, 8, 2, 0, 0, 0)) .. png_chunk("IDAT", table.concat(pieces)) .. png_chunk("IEND", "")
	end

	return { decode_image = decode_image, encode_png = encode_png }
end)()

local NEIGHBORS = { { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 } }

local function cell_index(w, x, y)
	return y * w + x + 1
end

local function decode_frame(frame)
	local count = frame.w * frame.h
	assert(#frame.data == count * 6, "frame data length does not match w*h*6")
	local colors = table.create(count)
	for i = 1, count do
		local value = tonumber(string.sub(frame.data, (i - 1) * 6 + 1, i * 6), 16)
		assert(value, "frame data contains non-hex characters")
		colors[i] = Color3.fromRGB(math.floor(value / 65536), math.floor(value / 256) % 256, value % 256)
	end
	return { w = frame.w, h = frame.h, colors = colors }
end

local function encode_colors(colors)
	local chunks = table.create(#colors)
	for i, c in ipairs(colors) do
		chunks[i] = string.format("%02x%02x%02x", math.floor(c.R * 255 + 0.5), math.floor(c.G * 255 + 0.5), math.floor(c.B * 255 + 0.5))
	end
	return table.concat(chunks)
end

local function color_to_hex(c)
	return string.format("%02X%02X%02X", math.floor(c.R * 255 + 0.5), math.floor(c.G * 255 + 0.5), math.floor(c.B * 255 + 0.5))
end

local function hex_to_color(text)
	local clean = string.gsub(text, "^#", "")
	if not string.match(clean, "^%x%x%x%x%x%x$") then return nil end
	local value = tonumber(clean, 16)
	return Color3.fromRGB(math.floor(value / 65536), math.floor(value / 256) % 256, value % 256)
end

local function quantize(c)
	return Color3.fromRGB(math.floor(c.R * 255 + 0.5), math.floor(c.G * 255 + 0.5), math.floor(c.B * 255 + 0.5))
end

local function color_to_int(c)
	return math.floor(c.R * 255 + 0.5) * 65536 + math.floor(c.G * 255 + 0.5) * 256 + math.floor(c.B * 255 + 0.5)
end

local function pixel_cframe(base, x, y, w, h, size)
	return base * CFrame.new(-(x - (w - 1) / 2) * size, ((h - 1) / 2 - y) * size, 0)
end

local function brush_cells(w, h, cx, cy, size)
	local cells = {}
	local low = -math.floor((size - 1) / 2)
	local high = low + size - 1
	for dy = low, high do
		for dx = low, high do
			local x, y = cx + dx, cy + dy
			if x >= 0 and x < w and y >= 0 and y < h then
				table.insert(cells, cell_index(w, x, y))
			end
		end
	end
	return cells
end

local function line_points(x0, y0, x1, y1)
	local points = {}
	local dx, dy = math.abs(x1 - x0), -math.abs(y1 - y0)
	local sx = x0 < x1 and 1 or -1
	local sy = y0 < y1 and 1 or -1
	local err = dx + dy
	while true do
		table.insert(points, { x0, y0 })
		if x0 == x1 and y0 == y1 then break end
		local e2 = 2 * err
		if e2 >= dy then
			err += dy
			x0 += sx
		end
		if e2 <= dx then
			err += dx
			y0 += sy
		end
	end
	return points
end

local function flood_cells(keys, w, h, x, y, bx0, by0, bx1, by1)
	local start = cell_index(w, x, y)
	local target = keys[start]
	local cells, visited, stack = {}, { [start] = true }, { start }
	while #stack > 0 do
		local i = table.remove(stack)
		table.insert(cells, i)
		local cx, cy = (i - 1) % w, math.floor((i - 1) / w)
		for _, d in ipairs(NEIGHBORS) do
			local nx, ny = cx + d[1], cy + d[2]
			if nx >= bx0 and nx <= bx1 and ny >= by0 and ny <= by1 then
				local ni = cell_index(w, nx, ny)
				if not visited[ni] and keys[ni] == target then
					visited[ni] = true
					table.insert(stack, ni)
				end
			end
		end
	end
	return cells
end

local function shape_cells(tool, x0, y0, x1, y1, filled)
	if tool == "line" then
		return line_points(x0, y0, x1, y1)
	end
	local lx, hx = math.min(x0, x1), math.max(x0, x1)
	local ly, hy = math.min(y0, y1), math.max(y0, y1)
	local points = {}
	if tool == "rect" then
		for y = ly, hy do
			for x = lx, hx do
				if filled or x == lx or x == hx or y == ly or y == hy then
					table.insert(points, { x, y })
				end
			end
		end
		return points
	end
	local cx, cy = (lx + hx) / 2, (ly + hy) / 2
	local rx, ry = (hx - lx) / 2 + 0.5, (hy - ly) / 2 + 0.5
	local function inside(x, y)
		local ex, ey = (x - cx) / rx, (y - cy) / ry
		return ex * ex + ey * ey <= 1
	end
	for y = ly, hy do
		for x = lx, hx do
			if inside(x, y) and (filled or not (inside(x - 1, y) and inside(x + 1, y) and inside(x, y - 1) and inside(x, y + 1))) then
				table.insert(points, { x, y })
			end
		end
	end
	return points
end

local function axis_range(i, old_n, new_n)
	if new_n < old_n then
		local first = math.floor(i * old_n / new_n)
		local last = math.max(first, math.ceil((i + 1) * old_n / new_n) - 1)
		return first, math.min(last, old_n - 1)
	end
	local center = math.min(old_n - 1, math.floor((i + 0.5) * old_n / new_n))
	return center, center
end

local function resample_colors(colors, old_w, old_h, new_w, new_h)
	local out = table.create(new_w * new_h)
	for y = 0, new_h - 1 do
		local sy0, sy1 = axis_range(y, old_h, new_h)
		for x = 0, new_w - 1 do
			local sx0, sx1 = axis_range(x, old_w, new_w)
			local color
			if sx0 == sx1 and sy0 == sy1 then
				color = colors[sy0 * old_w + sx0 + 1]
			else
				local r, g, b, n = 0, 0, 0, 0
				for sy = sy0, sy1 do
					for sx = sx0, sx1 do
						local c = colors[sy * old_w + sx + 1]
						r, g, b, n = r + c.R, g + c.G, b + c.B, n + 1
					end
				end
				color = Color3.new(r / n, g / n, b / n)
			end
			out[y * new_w + x + 1] = color
		end
	end
	return out
end

local function new_layer(name, count)
	return { name = name, visible = true, opacity = 100, rgb = table.create(count, 0), alpha = table.create(count, 0) }
end

local function clone_layer(layer)
	return { name = layer.name, visible = layer.visible, opacity = layer.opacity, rgb = table.clone(layer.rgb), alpha = table.clone(layer.alpha) }
end

local function layer_from_colors(colors, name)
	local layer = new_layer(name, #colors)
	for i = 1, #colors do
		layer.rgb[i] = color_to_int(colors[i])
		layer.alpha[i] = 255
	end
	return layer
end

local function resample_layer(layer, old_w, old_h, new_w, new_h)
	local out = new_layer(layer.name, new_w * new_h)
	out.visible, out.opacity = layer.visible, layer.opacity
	for y = 0, new_h - 1 do
		local sy0, sy1 = axis_range(y, old_h, new_h)
		for x = 0, new_w - 1 do
			local sx0, sx1 = axis_range(x, old_w, new_w)
			local di = y * new_w + x + 1
			if sx0 == sx1 and sy0 == sy1 then
				local si = sy0 * old_w + sx0 + 1
				out.rgb[di], out.alpha[di] = layer.rgb[si], layer.alpha[si]
			else
				local sum_a, sr, sg, sb, n = 0, 0, 0, 0, 0
				for sy = sy0, sy1 do
					for sx = sx0, sx1 do
						local si = sy * old_w + sx + 1
						local a = layer.alpha[si]
						n += 1
						if a > 0 then
							local v = layer.rgb[si]
							sum_a += a
							sr += (v // 65536) * a
							sg += ((v // 256) % 256) * a
							sb += (v % 256) * a
						end
					end
				end
				local alpha = math.floor(sum_a / n + 0.5)
				if sum_a > 0 and alpha > 0 then
					out.alpha[di] = alpha
					out.rgb[di] = math.floor(sr / sum_a + 0.5) * 65536 + math.floor(sg / sum_a + 0.5) * 256 + math.floor(sb / sum_a + 0.5)
				end
			end
		end
	end
	return out
end

local function place_image(img, cw, ch, fit)
	local sw, sh, data = img.w, img.h, img.data
	local fx, fy = cw / sw, ch / sh
	if fit == "fit" then
		fx = math.min(fx, fy)
		fy = fx
	elseif fit == "fill" then
		fx = math.max(fx, fy)
		fy = fx
	end
	local dw, dh = sw * fx, sh * fy
	local ox, oy = (cw - dw) / 2, (ch - dh) / 2
	local col_lo, col_hi, col_cov = {}, {}, {}
	for cx = 0, cw - 1 do
		local d0, d1 = math.max(cx, ox), math.min(cx + 1, ox + dw)
		if d1 - d0 > 1e-6 then
			col_lo[cx] = math.max(0, (d0 - ox) / fx)
			col_hi[cx] = math.min(sw, (d1 - ox) / fx)
			col_cov[cx] = d1 - d0
		end
	end
	local row_lo, row_hi, row_cov = {}, {}, {}
	for cy = 0, ch - 1 do
		local d0, d1 = math.max(cy, oy), math.min(cy + 1, oy + dh)
		if d1 - d0 > 1e-6 then
			row_lo[cy] = math.max(0, (d0 - oy) / fy)
			row_hi[cy] = math.min(sh, (d1 - oy) / fy)
			row_cov[cy] = d1 - d0
		end
	end
	local rgb, alpha = table.create(cw * ch, 0), table.create(cw * ch, 0)
	local readu8 = buffer.readu8
	for cy = 0, ch - 1 do
		local sy0, sy1 = row_lo[cy], row_hi[cy]
		if sy0 then
			local iy0, iy1 = math.floor(sy0), math.min(math.ceil(sy1), sh) - 1
			for cx = 0, cw - 1 do
				local sx0, sx1 = col_lo[cx], col_hi[cx]
				if sx0 then
					local ix0, ix1 = math.floor(sx0), math.min(math.ceil(sx1), sw) - 1
					local sum_w, sum_a, sum_r, sum_g, sum_b = 0, 0, 0, 0, 0
					for iy = iy0, iy1 do
						local wy = math.min(sy1, iy + 1) - math.max(sy0, iy)
						local rowo = iy * sw * 4
						if wy > 0 then
							for ix = ix0, ix1 do
								local wx = math.min(sx1, ix + 1) - math.max(sx0, ix)
								if wx > 0 then
									local weight = wx * wy
									local p = rowo + ix * 4
									local a = readu8(data, p + 3)
									sum_w += weight
									if a > 0 then
										local wa = weight * a
										sum_a += wa
										sum_r += readu8(data, p) * wa
										sum_g += readu8(data, p + 1) * wa
										sum_b += readu8(data, p + 2) * wa
									end
								end
							end
						end
					end
					if sum_w > 0 and sum_a > 0 then
						local a_out = math.floor(sum_a / sum_w * col_cov[cx] * row_cov[cy] + 0.5)
						if a_out > 0 then
							local i = cy * cw + cx + 1
							alpha[i] = math.min(255, a_out)
							rgb[i] = math.floor(sum_r / sum_a + 0.5) * 65536 + math.floor(sum_g / sum_a + 0.5) * 256 + math.floor(sum_b / sum_a + 0.5)
						end
					end
				end
			end
		end
		if cy % 16 == 15 then
			task.wait()
		end
	end
	return rgb, alpha
end

local function parse_resolution(text, current_w, current_h)
	local a, b = string.match(text, "^%s*(%d+)%s*[xX*,%s]%s*(%d+)%s*$")
	if a then return tonumber(a), tonumber(b) end
	local single = string.match(text, "^%s*(%d+)%s*$")
	if single then
		local w = tonumber(single)
		return w, math.max(1, math.floor(w * current_h / current_w + 0.5))
	end
	return nil
end

local function find_f3x_endpoint()
	local places = {}
	local backpack = player:FindFirstChildOfClass("Backpack")
	if backpack then table.insert(places, backpack) end
	if player.Character then table.insert(places, player.Character) end
	for _, place in ipairs(places) do
		for _, tool in ipairs(place:GetChildren()) do
			if tool:IsA("Tool") then
				local sync = tool:FindFirstChild("SyncAPI")
				local endpoint = sync and sync:FindFirstChild("ServerEndpoint")
				if endpoint and endpoint:IsA("RemoteFunction") then
					return endpoint
				end
			end
		end
	end
	return nil
end

local function invoke(endpoint, ...)
	local action = (...)
	local ok, result = pcall(endpoint.InvokeServer, endpoint, ...)
	if not ok then
		warn("[screen] " .. tostring(action) .. " failed: " .. tostring(result))
		return nil, false
	end
	return result, true
end

local function send_batches(endpoint, action, items, size)
	size = size or Limits.batch_size
	local total = #items
	local failed = {}
	if total == 0 then return failed end
	local starts = {}
	for first = 1, total, size do
		table.insert(starts, first)
	end
	local next_slot, finished = 0, 0
	local worker_count = math.min(Limits.concurrency, #starts)
	for _ = 1, worker_count do
		task.spawn(function()
			pcall(function()
				while true do
					next_slot += 1
					local first = starts[next_slot]
					if not first then break end
					local last = math.min(first + size - 1, total)
					local batch = table.move(items, first, last, 1, {})
					local _, ok = invoke(endpoint, action, batch)
					if not ok then
						for _, item in ipairs(batch) do
							table.insert(failed, item)
						end
					end
				end
			end)
			finished += 1
		end)
	end
	while finished < worker_count do
		task.wait()
	end
	return failed
end

local function endpoint_alive(endpoint)
	return endpoint ~= nil and endpoint.Parent ~= nil and endpoint:IsDescendantOf(game)
end

if env.__f3x_pixel_screen then
	pcall(env.__f3x_pixel_screen)
end

local frames, frame_index = {}, 1
for index, raw in ipairs(FRAMES) do
	local frame = decode_frame(raw)
	if #frames == 0 or (frame.w == frames[1].w and frame.h == frames[1].h) then
		table.insert(frames, frame)
	else
		warn("[screen] baked image " .. index .. " has a different size than image 1, skipped")
	end
end

local Canvas = nil
local Layers, active_layer, layer_counter = {}, 1, 1
local Selection, Clipboard = nil, nil
local undo_stack, redo_stack, Edit = {}, {}, nil
local touched, full_dirty = {}, false
local preview = { cells = {}, box = nil, cell_px = 4, outline = nil }
local Screen = nil
local building = false
local world_draw = false
local importing = false
local autoplay_token = 0
local connections = {}

local pk = {}
pk.h, pk.s, pk.v = Settings.color:ToHSV()
local set_status, refresh_frame_label, set_color, set_hsv, set_canvas, update_build_info, show_page, refresh_picker
local refresh_layers_ui, refresh_selection
local res_box = nil

local function paint(i, color)
	if Canvas.colors[i] == color then return end
	Canvas.colors[i] = color
	local cell = preview.cells[i]
	if cell then cell.BackgroundColor3 = color end
	if Screen and not Screen.dirty[i] then
		Screen.dirty[i] = true
		Screen.dirty_count += 1
	end
end

local function mark_all_dirty()
	if not Screen then return end
	for i = 1, Screen.total do
		if Screen.parts[i] and not Screen.dirty[i] then
			Screen.dirty[i] = true
			Screen.dirty_count += 1
		end
	end
end

local function reacquire_endpoint(screen)
	if endpoint_alive(screen.endpoint) then return true end
	local endpoint = find_f3x_endpoint()
	if endpoint then
		screen.endpoint = endpoint
		screen.warned_missing = false
		set_status("F3X tool found again, screen resumed")
		return true
	end
	return false
end

local function brighten(color)
	local gain = 1 + Settings.brightness / 100
	return Color3.new(math.min(color.R * gain, 1), math.min(color.G * gain, 1), math.min(color.B * gain, 1))
end

local function flush(screen)
	if not reacquire_endpoint(screen) then
		if not screen.warned_missing then
			screen.warned_missing = true
			set_status("F3X tool lost, get it again and the screen will resume")
		end
		return
	end
	if screen.retry_after and os.clock() < screen.retry_after then return end
	local changes = {}
	for i in pairs(screen.dirty) do
		local part, color = screen.parts[i], Canvas.colors[i]
		if part and part.Parent and color and screen.sent[i] ~= color then
			table.insert(changes, { Part = part, Color = brighten(color), UnionColoring = false })
			screen.sent[i] = color
		end
	end
	screen.dirty = {}
	screen.dirty_count = 0
	local failed = send_batches(screen.endpoint, SyncAction.color, changes, Limits.fast_batch)
	if #failed > 0 then
		failed = send_batches(screen.endpoint, SyncAction.color, failed)
	end
	if #failed > 0 then
		for _, change in ipairs(failed) do
			local i = screen.index_of[change.Part]
			if i then
				screen.sent[i] = nil
				if not screen.dirty[i] then
					screen.dirty[i] = true
					screen.dirty_count += 1
				end
			end
		end
		screen.retry_after = os.clock() + 1
		return
	end
	if not screen.synced_once then
		screen.synced_once = true
		if #changes > 0 then
			set_status(("built in %.1f s, colors in %.1f s (%d px)"):format(screen.build_seconds, os.clock() - screen.built_at, #changes))
		end
	end
end

local function destroy_screen()
	local screen = Screen
	if not screen then return end
	Screen = nil
	screen.alive = false
	local list = {}
	for i = 1, screen.total do
		local part = screen.parts[i]
		if part and part.Parent then table.insert(list, part) end
	end
	if screen.back and screen.back.Parent then table.insert(list, screen.back) end
	local endpoint = screen.endpoint
	if not endpoint_alive(endpoint) then endpoint = find_f3x_endpoint() end
	if endpoint then send_batches(endpoint, SyncAction.remove, list) end
end

local function build_screen_inner()
	local endpoint = find_f3x_endpoint()
	if not endpoint then
		set_status("no F3X tool in Backpack or Character")
		return
	end
	local w, h = Canvas.w, Canvas.h
	local total = w * h
	if total > Limits.max_parts then
		set_status(("%d pixels is over the %s limit"):format(total, tostring(Limits.max_parts)))
		return
	end
	local root = player.Character and player.Character:FindFirstChild("HumanoidRootPart")
	if not root then
		set_status("no character, spawn in first")
		return
	end

	destroy_screen()

	local size = math.max(Settings.screen_width / w, 0.05)
	local flat = Vector3.new(root.CFrame.LookVector.X, 0, root.CFrame.LookVector.Z)
	flat = flat.Magnitude > 1e-3 and flat.Unit or Vector3.new(0, 0, -1)
	local center = root.Position + flat * Settings.distance + Vector3.new(0, h * size / 2 - 3, 0)
	local base = CFrame.lookAt(center, Vector3.new(root.Position.X, center.Y, root.Position.Z))

	local cframes = table.create(total)
	for i = 1, total do
		cframes[i] = pixel_cframe(base, (i - 1) % w, math.floor((i - 1) / w), w, h, size)
	end

	local part_size = Vector3.new(size, size, Settings.thickness)
	local parts = table.create(total)
	local plain_made = {}
	local template_colored = false
	local cloned = 0
	local t_start = os.clock()

	if Settings.use_clone and total > 1 then
		set_status("preparing template part")
		local template = invoke(endpoint, SyncAction.create_part, "Normal", cframes[1], workspace)
		if typeof(template) == "Instance" and template:IsA("BasePart") then
			invoke(endpoint, SyncAction.resize, { { Part = template, CFrame = cframes[1], Size = part_size } })
			invoke(endpoint, SyncAction.anchor, { { Part = template, Anchored = true } })
			invoke(endpoint, SyncAction.collision, { { Part = template, CanCollide = false } })
			if Settings.neon then
				invoke(endpoint, SyncAction.material, { { Part = template, Material = Enum.Material.Neon } })
			end
			local _, colored = invoke(endpoint, SyncAction.color, { { Part = template, Color = Settings.background, UnionColoring = false } })
			template_colored = colored
			parts[1] = template
			local filled = 1
			while filled < total do
				local want = math.min(filled == 1 and 10 or Limits.clone_batch, total - filled)
				set_status(("cloning parts %d/%d"):format(filled, total))
				local clones = invoke(endpoint, SyncAction.clone, table.create(want, template), workspace)
				if type(clones) ~= "table" then break end
				local got = 0
				for _, clone in ipairs(clones) do
					if filled < total and typeof(clone) == "Instance" and clone:IsA("BasePart") then
						filled += 1
						got += 1
						parts[filled] = clone
					end
				end
				if got == 0 then break end
			end
			cloned = filled - 1
			if filled < total then
				warn(("[screen] Clone gave %d of %d parts, creating the rest one by one"):format(filled, total))
			end
		else
			warn("[screen] template CreatePart failed, using one-by-one creation")
		end
	end

	local missing = {}
	for i = 1, total do
		if not parts[i] then table.insert(missing, i) end
	end
	if #missing > 0 then
		local next_slot, finished_workers = 0, 0
		local worker_count = math.min(Limits.concurrency, #missing)
		for _ = 1, worker_count do
			task.spawn(function()
				pcall(function()
					while true do
						next_slot += 1
						local i = missing[next_slot]
						if not i then break end
						local part = invoke(endpoint, SyncAction.create_part, "Normal", cframes[i], workspace)
						if typeof(part) == "Instance" and part:IsA("BasePart") then
							parts[i] = part
							plain_made[i] = true
						end
					end
				end)
				finished_workers += 1
			end)
		end
		while finished_workers < worker_count do
			set_status(("creating parts %d/%d"):format(math.min(next_slot, #missing), #missing))
			task.wait(0.1)
		end
	end
	local t_made = os.clock()

	local resize_items, anchor_items, collision_items, material_items, created = {}, {}, {}, {}, 0
	for i = 1, total do
		local part = parts[i]
		if part then
			created += 1
			table.insert(resize_items, { Part = part, CFrame = cframes[i], Size = part_size })
			if plain_made[i] then
				table.insert(anchor_items, { Part = part, Anchored = true })
				table.insert(collision_items, { Part = part, CanCollide = false })
				if Settings.neon then
					table.insert(material_items, { Part = part, Material = Enum.Material.Neon })
				end
			end
		end
	end
	if created == 0 then
		set_status("CreatePart returned nothing, F3X payload differs here (see output)")
		return
	end

	set_status("placing parts")
	local rejected = send_batches(endpoint, SyncAction.resize, resize_items, Limits.fast_batch)
	if #rejected > 0 then
		send_batches(endpoint, SyncAction.resize, rejected)
	end
	send_batches(endpoint, SyncAction.anchor, anchor_items)
	send_batches(endpoint, SyncAction.collision, collision_items)
	if Settings.neon then
		send_batches(endpoint, SyncAction.material, material_items)
	end

	local back = nil
	do
		local back_thickness = 0.2
		local back_size = Vector3.new(w * size + 0.2, h * size + 0.2, back_thickness)
		local back_cframe = base * CFrame.new(0, 0, Settings.thickness / 2 + back_thickness / 2 + 0.02)
		local ok_back, made = pcall(function()
			local part = invoke(endpoint, SyncAction.create_part, "Normal", back_cframe, workspace)
			if typeof(part) ~= "Instance" or not part:IsA("BasePart") then return nil end
			invoke(endpoint, SyncAction.resize, { { Part = part, CFrame = back_cframe, Size = back_size } })
			invoke(endpoint, SyncAction.anchor, { { Part = part, Anchored = true } })
			invoke(endpoint, SyncAction.collision, { { Part = part, CanCollide = false } })
			invoke(endpoint, SyncAction.material, { { Part = part, Material = Enum.Material.SmoothPlastic } })
			invoke(endpoint, SyncAction.color, { { Part = part, Color = Color3.new(0, 0, 0), UnionColoring = false } })
			return part
		end)
		if ok_back then back = made end
	end

	local t_placed = os.clock()

	local screen = {
		w = w, h = h, total = total, parts = parts, index_of = {}, back = back,
		sent = {}, dirty = {}, dirty_count = 0, endpoint = endpoint, alive = true,
		built_at = t_placed, build_seconds = t_placed - t_start, synced_once = false,
	}
	for i = 1, total do
		local part = parts[i]
		if part then
			screen.index_of[part] = i
			if template_colored and not plain_made[i] and Settings.brightness == 0 then
				screen.sent[i] = Settings.background
			end
		end
	end
	Screen = screen
	mark_all_dirty()
	task.spawn(function()
		while screen.alive do
			if screen.dirty_count > 0 then flush(screen) end
			task.wait(Limits.flush_interval)
		end
	end)

	local failed_count = total - created
	local method = cloned == 0 and "one-by-one" or (cloned == total - 1 and "clone" or "clone + one-by-one")
	print(("[screen] build %.1f s via %s: make %.1f s, place %.1f s, %d parts"):format(t_placed - t_start, method, t_made - t_start, t_placed - t_made, created))
	set_status(("built %dx%d in %.1f s via %s%s"):format(w, h, t_placed - t_start, method, failed_count > 0 and (", " .. failed_count .. " failed") or ""))
end

local function build_screen()
	if building then return end
	if not Canvas then return end
	building = true
	local ok, err = pcall(build_screen_inner)
	building = false
	if not ok then set_status("build error: " .. tostring(err)) end
end

local function composite_cell(i)
	local bg = Settings.background
	local r, g, b = bg.R * 255, bg.G * 255, bg.B * 255
	for li = 1, #Layers do
		local layer = Layers[li]
		local a = layer.alpha[i]
		if a > 0 and layer.visible then
			local v = layer.rgb[i]
			local lr, lg, lb = v // 65536, (v // 256) % 256, v % 256
			local f = a * layer.opacity / 25500
			if f >= 0.999 then
				r, g, b = lr, lg, lb
			else
				r += (lr - r) * f
				g += (lg - g) * f
				b += (lb - b) * f
			end
		end
	end
	return Color3.fromRGB(math.floor(r + 0.5), math.floor(g + 0.5), math.floor(b + 0.5))
end

local function recomposite_all()
	for i = 1, Canvas.w * Canvas.h do
		paint(i, composite_cell(i))
	end
end

local function flush_touched()
	if full_dirty then
		full_dirty = false
		touched = {}
		recomposite_all()
		return
	end
	for i in pairs(touched) do
		paint(i, composite_cell(i))
	end
	touched = {}
end

local function begin_edit()
	Edit = { records = {} }
end

local function record_cell(layer, i)
	if not Edit then return end
	local rec = Edit.records[layer]
	if not rec then
		rec = { cells = {}, old_rgb = {}, old_alpha = {}, seen = {} }
		Edit.records[layer] = rec
	end
	if not rec.seen[i] then
		rec.seen[i] = true
		table.insert(rec.cells, i)
		rec.old_rgb[i] = layer.rgb[i]
		rec.old_alpha[i] = layer.alpha[i]
	end
end

local function put_pixel(layer, i, rgb, alpha)
	if alpha == 0 then rgb = 0 end
	if layer.rgb[i] == rgb and layer.alpha[i] == alpha then return end
	record_cell(layer, i)
	layer.rgb[i] = rgb
	layer.alpha[i] = alpha
	touched[i] = true
end

local function revert_edit()
	if not Edit then return end
	for layer, rec in pairs(Edit.records) do
		for _, i in ipairs(rec.cells) do
			layer.rgb[i] = rec.old_rgb[i]
			layer.alpha[i] = rec.old_alpha[i]
			touched[i] = true
		end
	end
	Edit.records = {}
end

local function push_step(step)
	table.insert(undo_stack, step)
	if #undo_stack > Limits.history_limit then
		table.remove(undo_stack, 1)
	end
	redo_stack = {}
end

local function commit_edit()
	local edit = Edit
	Edit = nil
	if not edit then return end
	local list = {}
	for layer, rec in pairs(edit.records) do
		local changed, new_rgb, new_alpha = {}, {}, {}
		for _, i in ipairs(rec.cells) do
			if layer.rgb[i] ~= rec.old_rgb[i] or layer.alpha[i] ~= rec.old_alpha[i] then
				table.insert(changed, i)
				new_rgb[i], new_alpha[i] = layer.rgb[i], layer.alpha[i]
			end
		end
		if #changed > 0 then
			table.insert(list, { layer = layer, cells = changed, old_rgb = rec.old_rgb, old_alpha = rec.old_alpha, new_rgb = new_rgb, new_alpha = new_alpha })
		end
	end
	if #list == 0 then return end
	push_step({
		undo = function()
			for _, e in ipairs(list) do
				for _, i in ipairs(e.cells) do
					e.layer.rgb[i], e.layer.alpha[i] = e.old_rgb[i], e.old_alpha[i]
					touched[i] = true
				end
			end
		end,
		redo = function()
			for _, e in ipairs(list) do
				for _, i in ipairs(e.cells) do
					e.layer.rgb[i], e.layer.alpha[i] = e.new_rgb[i], e.new_alpha[i]
					touched[i] = true
				end
			end
		end,
	})
end

local function history_clear()
	undo_stack, redo_stack, Edit = {}, {}, nil
end

local function step_history(from, to, method, all)
	if Edit then commit_edit() end
	local count = 0
	while #from > 0 do
		local step = table.remove(from)
		step[method]()
		table.insert(to, step)
		count += 1
		if not all then break end
	end
	if count > 0 then
		active_layer = math.clamp(active_layer, 1, #Layers)
		flush_touched()
		refresh_layers_ui()
	end
	return count
end

local function undo(all)
	local count = step_history(undo_stack, redo_stack, "undo", all)
	set_status(count == 0 and "nothing to undo" or (all and ("undid " .. count .. " steps") or "undo"))
end

local function redo(all)
	local count = step_history(redo_stack, undo_stack, "redo", all)
	set_status(count == 0 and "nothing to redo" or (all and ("redid " .. count .. " steps") or "redo"))
end

local Ops = {}

function Ops.apply_brightness()
	if not Screen then return end
	Screen.sent = {}
	mark_all_dirty()
end

function Ops.apply_neon()
	local screen = Screen
	if not screen or not endpoint_alive(screen.endpoint) then return end
	local material = Settings.neon and Enum.Material.Neon or Enum.Material.SmoothPlastic
	local items = {}
	for i = 1, screen.total do
		local part = screen.parts[i]
		if part and part.Parent then
			table.insert(items, { Part = part, Material = material })
		end
	end
	task.spawn(send_batches, screen.endpoint, SyncAction.material, items)
end

Ops.filters = {
	invert = function(r, g, b)
		return 255 - r, 255 - g, 255 - b
	end,
	gray = function(r, g, b)
		local v = math.floor(0.299 * r + 0.587 * g + 0.114 * b + 0.5)
		return v, v, v
	end,
	sepia = function(r, g, b)
		return math.min(255, math.floor(r * 0.393 + g * 0.769 + b * 0.189 + 0.5)),
			math.min(255, math.floor(r * 0.349 + g * 0.686 + b * 0.168 + 0.5)),
			math.min(255, math.floor(r * 0.272 + g * 0.534 + b * 0.131 + 0.5))
	end,
	brighter = function(r, g, b)
		return math.min(255, r + 24), math.min(255, g + 24), math.min(255, b + 24)
	end,
	darker = function(r, g, b)
		return math.max(0, r - 24), math.max(0, g - 24), math.max(0, b - 24)
	end,
	posterize = function(r, g, b)
		return math.floor(r / 85 + 0.5) * 85, math.floor(g / 85 + 0.5) * 85, math.floor(b / 85 + 0.5) * 85
	end,
}

function Ops.refresh()
	flush_touched()
	refresh_layers_ui()
end

function Ops.bounds()
	if Selection then
		return Selection.x0, Selection.y0, Selection.x1, Selection.y1
	end
	return 0, 0, Canvas.w - 1, Canvas.h - 1
end

function Ops.set_selection(x0, y0, x1, y1)
	Selection = nil
	if x0 then
		local lx = math.clamp(math.min(x0, x1), 0, Canvas.w - 1)
		local hx = math.clamp(math.max(x0, x1), 0, Canvas.w - 1)
		local ly = math.clamp(math.min(y0, y1), 0, Canvas.h - 1)
		local hy = math.clamp(math.max(y0, y1), 0, Canvas.h - 1)
		Selection = { x0 = lx, y0 = ly, x1 = hx, y1 = hy }
	end
	refresh_selection()
end

function Ops.select_all()
	Ops.set_selection(0, 0, Canvas.w - 1, Canvas.h - 1)
end

function Ops.edit_layer(action)
	if Edit then commit_edit() end
	begin_edit()
	action(Layers[active_layer])
	commit_edit()
	Ops.refresh()
end

function Ops.delete()
	local x0, y0, x1, y1 = Ops.bounds()
	Ops.edit_layer(function(layer)
		for y = y0, y1 do
			for x = x0, x1 do
				put_pixel(layer, cell_index(Canvas.w, x, y), 0, 0)
			end
		end
	end)
end

function Ops.fill_selection()
	local x0, y0, x1, y1 = Ops.bounds()
	local rgb = color_to_int(Settings.color)
	Ops.edit_layer(function(layer)
		for y = y0, y1 do
			for x = x0, x1 do
				put_pixel(layer, cell_index(Canvas.w, x, y), rgb, 255)
			end
		end
	end)
end

function Ops.copy(cut)
	local x0, y0, x1, y1 = Ops.bounds()
	local layer = Layers[active_layer]
	local cw, ch = x1 - x0 + 1, y1 - y0 + 1
	local rgb, alpha = table.create(cw * ch, 0), table.create(cw * ch, 0)
	for y = y0, y1 do
		for x = x0, x1 do
			local i = cell_index(Canvas.w, x, y)
			local k = (y - y0) * cw + (x - x0) + 1
			rgb[k], alpha[k] = layer.rgb[i], layer.alpha[i]
		end
	end
	Clipboard = { w = cw, h = ch, rgb = rgb, alpha = alpha }
	if cut then
		Ops.delete()
	end
	set_status((cut and "cut " or "copied ") .. cw .. "x" .. ch)
end

function Ops.paste()
	if not Clipboard then
		set_status("clipboard is empty")
		return
	end
	local ox, oy = 0, 0
	if Selection then
		ox, oy = Selection.x0, Selection.y0
	end
	local clip = Clipboard
	Ops.edit_layer(function(layer)
		for y = 0, clip.h - 1 do
			for x = 0, clip.w - 1 do
				local k = y * clip.w + x + 1
				local tx, ty = ox + x, oy + y
				if clip.alpha[k] > 0 and tx < Canvas.w and ty < Canvas.h then
					put_pixel(layer, cell_index(Canvas.w, tx, ty), clip.rgb[k], clip.alpha[k])
				end
			end
		end
	end)
	Ops.set_selection(ox, oy, ox + clip.w - 1, oy + clip.h - 1)
end

function Ops.flip(horizontal)
	local x0, y0, x1, y1 = Ops.bounds()
	Ops.edit_layer(function(layer)
		local w = Canvas.w
		local rgb, alpha = {}, {}
		for y = y0, y1 do
			for x = x0, x1 do
				local i = cell_index(w, x, y)
				rgb[i], alpha[i] = layer.rgb[i], layer.alpha[i]
			end
		end
		for y = y0, y1 do
			for x = x0, x1 do
				local sx, sy = x, y
				if horizontal then
					sx = x0 + x1 - x
				else
					sy = y0 + y1 - y
				end
				local si = cell_index(w, sx, sy)
				put_pixel(layer, cell_index(w, x, y), rgb[si], alpha[si])
			end
		end
	end)
end

function Ops.nudge(dx, dy)
	local x0, y0, x1, y1 = Ops.bounds()
	local w, h = Canvas.w, Canvas.h
	Ops.edit_layer(function(layer)
		local rgb, alpha = {}, {}
		for y = y0, y1 do
			for x = x0, x1 do
				local i = cell_index(w, x, y)
				rgb[i], alpha[i] = layer.rgb[i], layer.alpha[i]
				put_pixel(layer, i, 0, 0)
			end
		end
		for y = y0, y1 do
			for x = x0, x1 do
				local i = cell_index(w, x, y)
				local nx, ny = x + dx, y + dy
				if alpha[i] > 0 and nx >= 0 and nx < w and ny >= 0 and ny < h then
					put_pixel(layer, cell_index(w, nx, ny), rgb[i], alpha[i])
				end
			end
		end
	end)
	if Selection then
		Ops.set_selection(x0 + dx, y0 + dy, x1 + dx, y1 + dy)
	end
end

function Ops.filter(name)
	local fn = Ops.filters[name]
	local x0, y0, x1, y1 = Ops.bounds()
	Ops.edit_layer(function(layer)
		for y = y0, y1 do
			for x = x0, x1 do
				local i = cell_index(Canvas.w, x, y)
				local a = layer.alpha[i]
				if a > 0 then
					local v = layer.rgb[i]
					local r, g, b = fn(v // 65536, (v // 256) % 256, v % 256)
					put_pixel(layer, i, r * 65536 + g * 256 + b, a)
				end
			end
		end
	end)
end

function Ops.replace_layers(new_layers, new_active, record)
	if Edit then commit_edit() end
	local old_layers, old_active = Layers, active_layer
	local function applier(layers, active)
		return function()
			Layers = layers
			active_layer = active
			full_dirty = true
		end
	end
	if record then
		push_step({ undo = applier(old_layers, old_active), redo = applier(new_layers, new_active) })
	else
		history_clear()
	end
	applier(new_layers, new_active)()
	Ops.refresh()
end

function Ops.insert_layer(layer)
	if #Layers >= Limits.max_layers then
		set_status("layer limit reached")
		return false
	end
	if Edit then commit_edit() end
	local at, before = active_layer + 1, active_layer
	local function apply()
		table.insert(Layers, at, layer)
		active_layer = at
		full_dirty = true
	end
	apply()
	push_step({
		undo = function()
			table.remove(Layers, at)
			active_layer = before
			full_dirty = true
		end,
		redo = apply,
	})
	Ops.refresh()
	return true
end

function Ops.add_layer()
	layer_counter += 1
	Ops.insert_layer(new_layer("Layer " .. layer_counter, Canvas.w * Canvas.h))
end

function Ops.duplicate_layer()
	local copy = clone_layer(Layers[active_layer])
	copy.name = string.sub(copy.name, 1, 11) .. " copy"
	Ops.insert_layer(copy)
end

function Ops.delete_layer()
	if Edit then commit_edit() end
	if #Layers == 1 then
		Ops.select_all()
		Ops.delete()
		Ops.set_selection(nil)
		return
	end
	local idx = active_layer
	local layer = Layers[idx]
	local function apply()
		table.remove(Layers, idx)
		active_layer = math.min(idx, #Layers)
		full_dirty = true
	end
	apply()
	push_step({
		undo = function()
			table.insert(Layers, idx, layer)
			active_layer = idx
			full_dirty = true
		end,
		redo = apply,
	})
	Ops.refresh()
end

function Ops.clear_layer()
	local saved = Selection
	Selection = nil
	Ops.delete()
	Selection = saved
end

function Ops.move_layer(direction)
	if Edit then commit_edit() end
	local from = active_layer
	local to = from + direction
	if to < 1 or to > #Layers then return end
	local function swap(a, b)
		Layers[a], Layers[b] = Layers[b], Layers[a]
		active_layer = b
		full_dirty = true
	end
	swap(from, to)
	push_step({
		undo = function() swap(to, from) end,
		redo = function() swap(from, to) end,
	})
	Ops.refresh()
end

function Ops.set_prop(layer, key, value)
	if Edit then commit_edit() end
	local old = layer[key]
	if old == value then return end
	local function applier(v)
		return function()
			layer[key] = v
			if key ~= "name" then full_dirty = true end
		end
	end
	applier(value)()
	push_step({ undo = applier(old), redo = applier(value) })
	Ops.refresh()
end

function Ops.merge_down()
	if Edit then commit_edit() end
	local idx = active_layer
	if idx < 2 then
		set_status("no layer below")
		return
	end
	local upper, lower = Layers[idx], Layers[idx - 1]
	local old_rgb, old_alpha = lower.rgb, lower.alpha
	local new_rgb, new_alpha = table.clone(old_rgb), table.clone(old_alpha)
	if upper.visible then
		for i = 1, Canvas.w * Canvas.h do
			local ua = upper.alpha[i] * upper.opacity / 25500
			if ua > 0 then
				local ba = old_alpha[i] / 255
				local out_a = ua + ba * (1 - ua)
				local wu, wl = ua / out_a, ba * (1 - ua) / out_a
				local uv, lv = upper.rgb[i], old_rgb[i]
				local r = math.floor((uv // 65536) * wu + (lv // 65536) * wl + 0.5)
				local g = math.floor(((uv // 256) % 256) * wu + ((lv // 256) % 256) * wl + 0.5)
				local b = math.floor((uv % 256) * wu + (lv % 256) * wl + 0.5)
				new_rgb[i] = r * 65536 + g * 256 + b
				new_alpha[i] = math.floor(out_a * 255 + 0.5)
			end
		end
	end
	local function apply()
		lower.rgb, lower.alpha = new_rgb, new_alpha
		table.remove(Layers, idx)
		active_layer = idx - 1
		full_dirty = true
	end
	apply()
	push_step({
		undo = function()
			lower.rgb, lower.alpha = old_rgb, old_alpha
			table.insert(Layers, idx, upper)
			active_layer = idx
			full_dirty = true
		end,
		redo = apply,
	})
	Ops.refresh()
end

function Ops.flatten()
	local count = Canvas.w * Canvas.h
	local flat = new_layer("Flattened", count)
	for i = 1, count do
		flat.rgb[i] = color_to_int(Canvas.colors[i])
		flat.alpha[i] = 255
	end
	Ops.replace_layers({ flat }, 1, true)
end

function Ops.show_all()
	if Edit then commit_edit() end
	local changed = {}
	for _, layer in ipairs(Layers) do
		if not layer.visible then table.insert(changed, layer) end
	end
	if #changed == 0 then return end
	local function setter(value)
		return function()
			for _, layer in ipairs(changed) do layer.visible = value end
			full_dirty = true
		end
	end
	setter(true)()
	push_step({ undo = setter(false), redo = setter(true) })
	Ops.refresh()
end

local function stroke_color()
	if Settings.tool == "eraser" then
		return 0, 0
	end
	return color_to_int(Settings.color), 255
end

local function stamp(layer, x, y, rgb, alpha, size)
	local w, h = Canvas.w, Canvas.h
	local points = { { x, y } }
	if Settings.mirror_x then table.insert(points, { w - 1 - x, y }) end
	if Settings.mirror_y then table.insert(points, { x, h - 1 - y }) end
	if Settings.mirror_x and Settings.mirror_y then table.insert(points, { w - 1 - x, h - 1 - y }) end
	for _, p in ipairs(points) do
		for _, i in ipairs(brush_cells(w, h, p[1], p[2], size)) do
			local allowed = true
			if Selection then
				local cx, cy = (i - 1) % w, math.floor((i - 1) / w)
				allowed = cx >= Selection.x0 and cx <= Selection.x1 and cy >= Selection.y0 and cy <= Selection.y1
			end
			if allowed then
				put_pixel(layer, i, rgb, alpha)
			end
		end
	end
end

local function draw_shape(layer, tool, x0, y0, x1, y1)
	local filled = Settings.fill_shapes and tool ~= "line"
	local size = filled and 1 or Settings.brush_size
	local rgb = color_to_int(Settings.color)
	for _, p in ipairs(shape_cells(tool, x0, y0, x1, y1, filled)) do
		stamp(layer, p[1], p[2], rgb, 255, size)
	end
end

local function flood_fill(layer, x, y)
	local bx0, by0, bx1, by1 = Ops.bounds()
	if x < bx0 or x > bx1 or y < by0 or y > by1 then return end
	local count = Canvas.w * Canvas.h
	local keys = table.create(count, 0)
	for i = 1, count do
		local a = layer.alpha[i]
		keys[i] = a == 0 and -1 or (layer.rgb[i] * 256 + a)
	end
	local rgb = color_to_int(Settings.color)
	if keys[cell_index(Canvas.w, x, y)] == rgb * 256 + 255 then return end
	for _, i in ipairs(flood_cells(keys, Canvas.w, Canvas.h, x, y, bx0, by0, bx1, by1)) do
		put_pixel(layer, i, rgb, 255)
	end
end

local drawing, drawing_source, last_x, last_y = false, nil, nil, nil
local anchor_x, anchor_y, stroke_moved = nil, nil, false

local function stroke_to(x, y)
	local tool = Settings.tool
	if tool == "select" then
		if x ~= anchor_x or y ~= anchor_y then stroke_moved = true end
		Ops.set_selection(anchor_x, anchor_y, x, y)
	elseif tool == "line" or tool == "rect" or tool == "oval" then
		revert_edit()
		draw_shape(Layers[active_layer], tool, anchor_x, anchor_y, x, y)
		flush_touched()
	else
		local layer = Layers[active_layer]
		local rgb, alpha = stroke_color()
		if last_x then
			for _, p in ipairs(line_points(last_x, last_y, x, y)) do
				stamp(layer, p[1], p[2], rgb, alpha, Settings.brush_size)
			end
		else
			stamp(layer, x, y, rgb, alpha, Settings.brush_size)
		end
		flush_touched()
	end
	last_x, last_y = x, y
end

local function begin_stroke(x, y)
	local tool = Settings.tool
	local i = cell_index(Canvas.w, x, y)
	if tool == "pick" then
		set_color(Canvas.colors[i])
		return false
	end
	if tool == "select" then
		anchor_x, anchor_y, stroke_moved = x, y, false
		last_x, last_y = nil, nil
		Ops.set_selection(x, y, x, y)
		return true
	end
	local layer = Layers[active_layer]
	if not layer.visible then
		set_status("this layer is hidden")
		return false
	end
	if Edit then commit_edit() end
	begin_edit()
	if tool == "fill" then
		flood_fill(layer, x, y)
		commit_edit()
		flush_touched()
		return false
	end
	anchor_x, anchor_y = x, y
	last_x, last_y = nil, nil
	stroke_to(x, y)
	return true
end

local function finish_stroke()
	if not drawing then return end
	drawing = false
	if Settings.tool == "select" then
		if not stroke_moved then
			Ops.set_selection(nil)
		end
	else
		commit_edit()
		flush_touched()
	end
	last_x, last_y = nil, nil
end

local function sample_world_cell()
	local target = mouse.Target
	local i = target and Screen and Screen.index_of[target]
	if not i then return nil end
	return (i - 1) % Screen.w, math.floor((i - 1) / Screen.w)
end

table.insert(connections, RunService.RenderStepped:Connect(function()
	if not drawing or drawing_source ~= "world" then return end
	local x, y = sample_world_cell()
	if x then
		stroke_to(x, y)
	else
		last_x, last_y = nil, nil
	end
end))

table.insert(connections, player.CharacterAdded:Connect(function(character)
	mouse = player:GetMouse()
	task.spawn(function()
		local waited = 0
		while Screen and Screen.alive and not endpoint_alive(Screen.endpoint) do
			if reacquire_endpoint(Screen) then
				mark_all_dirty()
				flush(Screen)
				return
			end
			if waited >= 30 then
				if Screen then set_status("F3X tool not found after respawn, get it again") end
				return
			end
			task.wait(0.5)
			waited += 0.5
		end
	end)
end))

local function snapshot()
	return { w = Canvas.w, h = Canvas.h, colors = table.clone(Canvas.colors) }
end

local function load_frame(index, silent)
	if #frames == 0 then set_status("no saved images yet") return end
	index = ((index - 1) % #frames) + 1
	local frame = frames[index]
	local layer = layer_from_colors(frame.colors, "Frame " .. index)
	if frame.w ~= Canvas.w or frame.h ~= Canvas.h then
		if not set_canvas(frame.w, frame.h, { layer }) then return end
		frame_index = index
		refresh_frame_label()
		set_status("canvas resized to the image, press Build to redo the 3D screen")
		return
	end
	frame_index = index
	Ops.replace_layers({ layer }, 1, not silent)
	refresh_frame_label()
end

local function save_frame()
	frames[frame_index] = snapshot()
	refresh_frame_label()
	set_status("saved image " .. frame_index)
end

local function new_frame()
	table.insert(frames, snapshot())
	frame_index = #frames
	refresh_frame_label()
	set_status("created image " .. frame_index)
end

local function delete_frame()
	if #frames == 0 then set_status("no saved images yet") return end
	table.remove(frames, frame_index)
	frame_index = math.clamp(frame_index, 1, math.max(#frames, 1))
	refresh_frame_label()
	set_status("deleted image, " .. #frames .. " left")
end

local function ensure_image_dir()
	if isfolder and makefolder then
		local ok, exists = pcall(isfolder, IMAGE_DIR)
		if ok and not exists then pcall(makefolder, IMAGE_DIR) end
	end
end

local function image_path(name, for_write)
	name = string.gsub(name or "", "^%s+", "")
	name = string.gsub(name, "%s+$", "")
	if name == "" or string.find(name, "[/\\]") then
		return name
	end
	if for_write then ensure_image_dir() end
	return IMAGE_DIR .. "/" .. name
end

local function list_image_files()
	if not listfiles then return nil end
	ensure_image_dir()
	local ok, entries = pcall(listfiles, IMAGE_DIR)
	if not ok or type(entries) ~= "table" then return nil end
	local names = {}
	for index = 1, math.min(#entries, 500) do
		local name = string.match(tostring(entries[index]), "([^/\\]+)$")
		local ext = name and string.lower(string.match(name, "%.([^.]+)$") or "")
		if ext == "png" or ext == "jpg" or ext == "jpeg" then
			table.insert(names, name)
		end
	end
	table.sort(names, function(a, b) return string.lower(a) < string.lower(b) end)
	return names
end

local function export_frames(name)
	if not writefile then set_status("writefile is not available in this executor") return end
	save_frame()
	local encoded = {}
	for _, frame in ipairs(frames) do
		table.insert(encoded, encode_colors(frame.colors))
	end
	local json = HttpService:JSONEncode({ w = frames[1].w, h = frames[1].h, frames = encoded })
	local path = image_path(name, true)
	local ok, err = pcall(writefile, path, json)
	set_status(ok and ("exported " .. #frames .. " image(s) to " .. path) or ("export failed: " .. tostring(err)))
end

local function import_frames(name)
	if not readfile then set_status("readfile is not available in this executor") return end
	local path = image_path(name)
	local ok, text = pcall(readfile, path)
	if not ok and path ~= name then ok, text = pcall(readfile, name) end
	if not ok then set_status("cannot read " .. path) return end
	local ok_json, data = pcall(HttpService.JSONDecode, HttpService, text)
	if not ok_json or type(data) ~= "table" or type(data.frames) ~= "table" or #data.frames == 0 then
		set_status("file is not a pixel screen export")
		return
	end
	local w, h = tonumber(data.w), tonumber(data.h)
	if not w or not h then set_status("file has no valid size") return end
	w, h = math.floor(w), math.floor(h)
	if w < Limits.min_grid or h < Limits.min_grid or w > Limits.max_grid or h > Limits.max_grid or w * h > Limits.max_parts then
		set_status("file size is outside the allowed grid range")
		return
	end
	local decoded = {}
	for _, hex in ipairs(data.frames) do
		local ok_frame, frame = pcall(decode_frame, { w = w, h = h, data = hex })
		if not ok_frame then set_status("a frame in the file is invalid") return end
		table.insert(decoded, frame)
	end
	frames, frame_index = decoded, 1
	load_frame(1)
	set_status("imported " .. #decoded .. " image(s)")
end

local function export_png(name)
	if not writefile then set_status("writefile is not available in this executor") return end
	local limit = math.max(1, 2048 // math.max(Canvas.w, Canvas.h))
	local scale = math.clamp(Settings.export_scale, 1, limit)
	local rows = {}
	for y = 0, Canvas.h - 1 do
		local parts = table.create(Canvas.w)
		for x = 0, Canvas.w - 1 do
			local c = Canvas.colors[cell_index(Canvas.w, x, y)]
			parts[x + 1] = string.rep(string.char(math.floor(c.R * 255 + 0.5), math.floor(c.G * 255 + 0.5), math.floor(c.B * 255 + 0.5)), scale)
		end
		local row = table.concat(parts)
		for _ = 1, scale do
			table.insert(rows, row)
		end
	end
	set_status("encoding png")
	local ok, png = pcall(Codec.encode_png, Canvas.w * scale, Canvas.h * scale, rows)
	if not ok then set_status("png encode failed: " .. tostring(png)) return end
	local path = image_path(name, true)
	local written, err = pcall(writefile, path, png)
	set_status(written and ("saved " .. path .. " at " .. scale .. "x") or ("export failed: " .. tostring(err)))
end

local function resize_canvas(w, h)
	if building then
		set_status("wait for the build to finish")
		return false
	end
	local new_layers = {}
	for i, layer in ipairs(Layers) do
		new_layers[i] = resample_layer(layer, Canvas.w, Canvas.h, w, h)
	end
	if not set_canvas(w, h, new_layers, active_layer) then return false end
	for _, frame in ipairs(frames) do
		frame.colors = resample_colors(frame.colors, frame.w, frame.h, w, h)
		frame.w, frame.h = w, h
	end
	return true
end

local function ratio_size(iw, ih)
	local w = Canvas.w
	local h = math.max(Limits.min_grid, math.floor(w * ih / iw + 0.5))
	while (h > Limits.max_grid or w * h > Limits.max_parts) and w > Limits.min_grid do
		w -= 1
		h = math.max(Limits.min_grid, math.floor(w * ih / iw + 0.5))
	end
	return w, h
end

local function http_get(url)
	if send_request then
		local ok, res = pcall(send_request, { Url = url, Method = "GET" })
		if ok and type(res) == "table" then
			local code = res.StatusCode or 0
			if (res.Success or code == 200) and type(res.Body) == "string" and #res.Body > 0 then
				if #res.Body > Limits.max_download_bytes then error("file is too big", 0) end
				return res.Body
			end
			error("http " .. tostring(res.StatusCode or "error"), 0)
		end
	end
	local ok, body = pcall(function()
		return game:HttpGet(url)
	end)
	if ok and type(body) == "string" and #body > 0 then
		if #body > Limits.max_download_bytes then error("file is too big", 0) end
		return body
	end
	error("download failed", 0)
end

local function image_candidates(url, size)
	local list = {}
	local host, path = string.match(url, "^https?://([^/]+)(/.*)$")
	if host and (host == "cdn.discordapp.com" or host == "media.discordapp.net") then
		local base, query = string.match(path, "^([^?]*)%??(.*)$")
		local kept = {}
		for pair in string.gmatch(query, "[^&]+") do
			local key = string.match(pair, "^([^=]*)")
			if key ~= "" and key ~= "format" and key ~= "width" and key ~= "height" and key ~= "quality" then
				table.insert(kept, pair)
			end
		end
		local function build(extra)
			local parts = table.clone(kept)
			for _, item in ipairs(extra) do
				table.insert(parts, item)
			end
			return "https://media.discordapp.net" .. base .. "?" .. table.concat(parts, "&")
		end
		table.insert(list, build({ "format=png", "width=" .. size }))
		table.insert(list, build({ "format=png" }))
	end
	table.insert(list, url)
	return list
end

local function fetch_image(url)
	if string.find(url, "discord.com/channels/", 1, true) or string.find(url, "discordapp.com/channels/", 1, true) then
		error("that is a message link, copy the image link instead", 0)
	end
	local size = math.max(512, math.max(Canvas.w, Canvas.h) * 2)
	local list = image_candidates(url, size)
	if Settings.use_converter then
		table.insert(list, "https://wsrv.nl/?url=" .. HttpService:UrlEncode(url) .. "&output=png&w=" .. size .. "&h=" .. size .. "&fit=inside&we")
	end
	local first_error = nil
	for index, candidate in ipairs(list) do
		set_status(("downloading %d/%d"):format(index, #list))
		local ok, img, fmt = pcall(function()
			local body = http_get(candidate)
			set_status("decoding image")
			return Codec.decode_image(body, Limits.max_source_pixels)
		end)
		if ok then
			return img, fmt
		end
		first_error = first_error or tostring(img)
	end
	error(first_error or "download failed", 0)
end

function Ops.import_image(text)
	if importing then
		set_status("an import is already running")
		return
	end
	text = string.gsub(text, "^%s+", "")
	text = string.gsub(text, "%s+$", "")
	if text == "" then
		set_status("type a link or a file name first")
		return
	end
	if #Layers >= Limits.max_layers then
		set_status("layer limit reached")
		return
	end
	importing = true
	local ok, err = pcall(function()
		local img, fmt, name
		if string.match(text, "^https?://") then
			img, fmt = fetch_image(text)
			name = string.match(string.gsub(text, "%?.*$", ""), "([^/]+)$")
		else
			if not readfile then error("readfile is not available in this executor", 0) end
			local path = image_path(text)
			if isfile and path ~= text and not isfile(path) and isfile(text) then path = text end
			if isfile and not isfile(path) then error("file not found: " .. path, 0) end
			set_status("reading file")
			img, fmt = Codec.decode_image(readfile(path), Limits.max_source_pixels)
			name = string.match(path, "([^/\\]+)$")
		end
		if Settings.match_ratio then
			local w, h = ratio_size(img.w, img.h)
			if (w ~= Canvas.w or h ~= Canvas.h) and not resize_canvas(w, h) then
				return
			end
		end
		set_status("placing image")
		local layer = new_layer(string.sub(name or "Image", 1, 14), Canvas.w * Canvas.h)
		layer.rgb, layer.alpha = place_image(img, Canvas.w, Canvas.h, Settings.import_fit)
		if Ops.insert_layer(layer) then
			set_status(("imported %s %dx%d"):format(fmt, img.w, img.h))
		end
	end)
	importing = false
	if not ok then
		local message = string.gsub(tostring(err), "^.-:%d+: ", "")
		set_status("import failed: " .. message)
	end
end

local Theme = {
	bg = Color3.fromRGB(26, 26, 32),
	panel = Color3.fromRGB(42, 42, 52),
	deep = Color3.fromRGB(18, 18, 22),
	accent = Color3.fromRGB(235, 90, 150),
	text = Color3.fromRGB(236, 236, 242),
	dim = Color3.fromRGB(150, 150, 168),
}

local PALETTE = {
	"000000", "FFFFFF", "7F7F7F", "FF0000", "FF8000", "FFFF00", "00C800", "00FFFF",
	"0000FF", "8000FF", "FF00FF", "FF90B0", "804000", "004020", "000060", "F0C8A0",
}

local TITLE_H, MARGIN, RIGHT_W, MIN_CONTENT_H, PAGE_W = 20, 6, 144, 240, 242

local function make(class, props, parent)
	local inst = Instance.new(class)
	for key, value in pairs(props) do
		inst[key] = value
	end
	inst.Parent = parent
	return inst
end

local function add_corner(inst)
	make("UICorner", { CornerRadius = UDim.new(0, 5) }, inst)
end

local function add_label(parent, text, x, y, w, h, size)
	return make("TextLabel", {
		Text = text, Position = UDim2.fromOffset(x, y), Size = UDim2.fromOffset(w, h),
		BackgroundTransparency = 1, TextColor3 = Theme.text, Font = Enum.Font.Gotham, TextSize = size or 12,
		TextXAlignment = Enum.TextXAlignment.Left, TextYAlignment = Enum.TextYAlignment.Top, TextWrapped = true,
	}, parent)
end

local function add_button(parent, text, x, y, w, h, on_click, text_size)
	local button = make("TextButton", {
		Text = text, Position = UDim2.fromOffset(x, y), Size = UDim2.fromOffset(w, h),
		BackgroundColor3 = Theme.panel, TextColor3 = Theme.text, Font = Enum.Font.GothamMedium,
		TextSize = text_size or 12, AutoButtonColor = true, BorderSizePixel = 0,
	}, parent)
	add_corner(button)
	button.MouseButton1Click:Connect(function()
		task.spawn(on_click)
	end)
	return button
end

local function add_textbox(parent, text, x, y, w, h)
	local box = make("TextBox", {
		Text = text, Position = UDim2.fromOffset(x, y), Size = UDim2.fromOffset(w, h),
		BackgroundColor3 = Theme.panel, TextColor3 = Theme.text, Font = Enum.Font.Gotham,
		TextSize = 12, ClearTextOnFocus = false, BorderSizePixel = 0,
	}, parent)
	add_corner(box)
	return box
end

local function add_toggle(parent, text, x, y, w, key)
	local button
	local function refresh()
		button.Text = text .. ": " .. (Settings[key] and "ON" or "OFF")
		button.BackgroundColor3 = Settings[key] and Theme.accent or Theme.panel
	end
	button = add_button(parent, text, x, y, w, 24, function()
		Settings[key] = not Settings[key]
		refresh()
		if key == "neon" then Ops.apply_neon() end
	end, 11)
	Ops["refresh_" .. key] = refresh
	refresh()
	return button
end

local boxes = {}
local function add_setting_row(parent, y, text, key, low, high, integer, on_change, box_x, box_w)
	box_x, box_w = box_x or 104, box_w or 138
	add_label(parent, text, 0, y + 4, box_x - 4, 18)
	local box = add_textbox(parent, tostring(Settings[key]), box_x, y, box_w, 22)
	boxes[key] = box
	box.FocusLost:Connect(function()
		local n = tonumber(box.Text)
		if n then
			if integer then n = math.floor(n + 0.5) end
			Settings[key] = math.clamp(n, low, high)
		end
		box.Text = tostring(Settings[key])
		if on_change then on_change() end
	end)
end

local gui = make("ScreenGui", {
	Name = "PixelScreen", ResetOnSpawn = false, IgnoreGuiInset = true, ZIndexBehavior = Enum.ZIndexBehavior.Sibling,
})
do
	local ok = pcall(function()
		gui.Parent = (gethui and gethui()) or CoreGui
	end)
	if not ok or not gui.Parent then
		gui.Parent = player:WaitForChild("PlayerGui")
	end
end

local function make_draggable(handle, target, on_tap)
	local dragging, moved, start_pos, target_start = false, false, nil, nil
	handle.InputBegan:Connect(function(input)
		local kind = input.UserInputType
		if kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch then
			dragging, moved = true, false
			start_pos, target_start = input.Position, target.Position
		end
	end)
	table.insert(connections, UserInputService.InputChanged:Connect(function(input)
		local kind = input.UserInputType
		if dragging and (kind == Enum.UserInputType.MouseMovement or kind == Enum.UserInputType.Touch) then
			local delta = input.Position - start_pos
			if delta.Magnitude > 8 then moved = true end
			if moved then
				target.Position = UDim2.new(
					target_start.X.Scale, target_start.X.Offset + delta.X,
					target_start.Y.Scale, target_start.Y.Offset + delta.Y
				)
			end
		end
	end))
	table.insert(connections, UserInputService.InputEnded:Connect(function(input)
		local kind = input.UserInputType
		if dragging and (kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch) then
			dragging = false
			if not moved and on_tap then on_tap() end
		end
	end))
end

local main = make("Frame", {
	Size = UDim2.fromOffset(300, 260), Position = UDim2.fromOffset(52, 40),
	BackgroundColor3 = Theme.bg, BorderSizePixel = 0, Active = true,
}, gui)
add_corner(main)

local toggle = make("TextButton", {
	Text = "PX", Size = UDim2.fromOffset(34, 34), Position = UDim2.fromOffset(8, 64),
	BackgroundColor3 = Theme.accent, TextColor3 = Theme.text, Font = Enum.Font.GothamBold,
	TextSize = 13, AutoButtonColor = false, BorderSizePixel = 0, ZIndex = 50,
}, gui)
make("UICorner", { CornerRadius = UDim.new(1, 0) }, toggle)
make_draggable(toggle, toggle, function()
	main.Visible = not main.Visible
end)

local title = make("TextLabel", {
	Text = "  Pixel Screen", Size = UDim2.new(1, 0, 0, TITLE_H), BackgroundColor3 = Theme.panel,
	TextColor3 = Theme.text, Font = Enum.Font.GothamBold, TextSize = 12,
	TextXAlignment = Enum.TextXAlignment.Left, BorderSizePixel = 0,
}, main)
add_corner(title)
make_draggable(title, main)
do
	local hide = make("TextButton", {
		Text = "-", Size = UDim2.fromOffset(24, 16), Position = UDim2.new(1, -28, 0, 2),
		BackgroundColor3 = Theme.bg, TextColor3 = Theme.text, Font = Enum.Font.GothamBold,
		TextSize = 14, BorderSizePixel = 0,
	}, title)
	add_corner(hide)
	hide.MouseButton1Click:Connect(function()
		main.Visible = false
	end)
end

local status_label = make("TextLabel", {
	Text = "", Position = UDim2.fromOffset(100, 0), Size = UDim2.fromOffset(200, TITLE_H),
	BackgroundTransparency = 1, TextColor3 = Theme.dim, Font = Enum.Font.Gotham, TextSize = 11,
	TextXAlignment = Enum.TextXAlignment.Left, TextTruncate = Enum.TextTruncate.AtEnd,
}, title)

local canvas_area = make("Frame", { BackgroundColor3 = Theme.deep, BorderSizePixel = 0 }, main)
add_corner(canvas_area)
local right_col = make("Frame", { BackgroundTransparency = 1 }, main)
local bottom_bar = make("Frame", { BackgroundTransparency = 1 }, main)
local panel = make("Frame", { BackgroundColor3 = Theme.bg, BorderSizePixel = 0, Active = true, Visible = false, ZIndex = 10 }, main)
add_corner(panel)
make("UIStroke", { Color = Theme.accent, Thickness = 1 }, panel)

preview.box = make("Frame", { BackgroundColor3 = Theme.deep, BorderSizePixel = 0 }, canvas_area)
local catcher = make("TextButton", {
	Text = "", BackgroundTransparency = 1, Size = UDim2.fromScale(1, 1), AutoButtonColor = false, ZIndex = 5,
}, preview.box)
preview.outline = make("Frame", { BackgroundTransparency = 1, BorderSizePixel = 0, Visible = false, ZIndex = 4 }, preview.box)
make("UIStroke", { Color = Color3.new(1, 1, 1), Thickness = 2 }, preview.outline)

set_status = function(text)
	print("[screen] " .. text)
	status_label.Text = text
end

local selection_label, layer_list, layer_name_box, layer_opacity_box = nil, nil, nil, nil

local big_canvas = false

local function layout_cells()
	local cp, w = preview.cell_px, Canvas.w
	for i, cell in ipairs(preview.cells) do
		local x, y = (i - 1) % w, math.floor((i - 1) / w)
		local x0, x1 = math.floor(x * cp), math.floor((x + 1) * cp)
		local y0, y1 = math.floor(y * cp), math.floor((y + 1) * cp)
		cell.Position = UDim2.fromOffset(x0, y0)
		cell.Size = UDim2.fromOffset(x1 - x0, y1 - y0)
	end
end

refresh_selection = function()
	local outline = preview.outline
	if Selection then
		local cp = preview.cell_px
		local x0, y0 = math.floor(Selection.x0 * cp), math.floor(Selection.y0 * cp)
		local x1, y1 = math.floor((Selection.x1 + 1) * cp), math.floor((Selection.y1 + 1) * cp)
		outline.Position = UDim2.fromOffset(x0, y0)
		outline.Size = UDim2.fromOffset(x1 - x0, y1 - y0)
		outline.Visible = true
	else
		outline.Visible = false
	end
	if selection_label then
		if Selection then
			selection_label.Text = ("%d,%d  %dx%d"):format(Selection.x0, Selection.y0, Selection.x1 - Selection.x0 + 1, Selection.y1 - Selection.y0 + 1)
		else
			selection_label.Text = "none"
		end
	end
end

local function apply_layout()
	local view = gui.AbsoluteSize
	local area_w, area_h = 250, MIN_CONTENT_H
	if big_canvas then
		area_w = math.clamp(view.X - 52 - RIGHT_W - 4 * MARGIN - 8, 200, 760)
		area_h = math.clamp(view.Y - 110, MIN_CONTENT_H, 400)
	end
	local cell_px = math.max(1.5, math.min(area_w / Canvas.w, area_h / Canvas.h))
	local canvas_w, canvas_h = math.floor(Canvas.w * cell_px), math.floor(Canvas.h * cell_px)
	local content_h = math.max(canvas_h, MIN_CONTENT_H)
	local total_w = area_w + RIGHT_W + 3 * MARGIN
	preview.cell_px = cell_px

	main.Size = UDim2.fromOffset(total_w, TITLE_H + MARGIN + content_h + 4 + 22 + MARGIN)
	canvas_area.Position = UDim2.fromOffset(MARGIN, TITLE_H + MARGIN)
	canvas_area.Size = UDim2.fromOffset(area_w, content_h)
	preview.box.Position = UDim2.fromOffset(math.floor((area_w - canvas_w) / 2), math.floor((content_h - canvas_h) / 2))
	preview.box.Size = UDim2.fromOffset(canvas_w, canvas_h)
	right_col.Position = UDim2.fromOffset(area_w + 2 * MARGIN, TITLE_H + MARGIN)
	right_col.Size = UDim2.fromOffset(RIGHT_W, content_h)
	bottom_bar.Position = UDim2.fromOffset(MARGIN, TITLE_H + MARGIN + content_h + 4)
	bottom_bar.Size = UDim2.fromOffset(total_w - 2 * MARGIN, 22)
	status_label.Size = UDim2.fromOffset(math.max(total_w - 136, 40), TITLE_H)
	panel.Position = canvas_area.Position
	panel.Size = canvas_area.Size
	layout_cells()
	refresh_selection()
end

local function rebuild_preview()
	for _, cell in ipairs(preview.cells) do
		cell:Destroy()
	end
	preview.cells = table.create(Canvas.w * Canvas.h)
	for i = 1, Canvas.w * Canvas.h do
		preview.cells[i] = make("Frame", { BackgroundColor3 = Canvas.colors[i], BorderSizePixel = 0 }, preview.box)
	end
	apply_layout()
end

set_canvas = function(w, h, layers, active)
	if building then
		set_status("wait for the build to finish")
		return false
	end
	if Screen and (Screen.w ~= w or Screen.h ~= h) then
		task.spawn(destroy_screen)
	end
	Canvas = { w = w, h = h, colors = table.create(w * h, Settings.background) }
	Layers = layers or { new_layer("Layer 1", w * h) }
	active_layer = math.clamp(active or #Layers, 1, #Layers)
	history_clear()
	touched, full_dirty = {}, false
	Selection = nil
	Settings.cols, Settings.rows = w, h
	if boxes.cols then boxes.cols.Text = tostring(w) end
	if boxes.rows then boxes.rows.Text = tostring(h) end
	if res_box then res_box.Text = w .. "x" .. h end
	if update_build_info then update_build_info() end
	rebuild_preview()
	recomposite_all()
	mark_all_dirty()
	refresh_layers_ui()
	return true
end

do
	local function cell_at(position)
		local box = preview.box
		local rel_x, rel_y = position.X - box.AbsolutePosition.X, position.Y - box.AbsolutePosition.Y
		if rel_x < 0 or rel_y < 0 then return nil end
		local x = math.floor(rel_x / preview.cell_px)
		local y = math.floor(rel_y / preview.cell_px)
		if x >= Canvas.w or y >= Canvas.h then return nil end
		return x, y
	end

	catcher.InputBegan:Connect(function(input)
		local kind = input.UserInputType
		if kind ~= Enum.UserInputType.MouseButton1 and kind ~= Enum.UserInputType.Touch then return end
		local x, y = cell_at(input.Position)
		if not x then return end
		drawing = begin_stroke(x, y)
		drawing_source = "canvas"
	end)

	table.insert(connections, UserInputService.InputChanged:Connect(function(input)
		if not drawing or drawing_source ~= "canvas" then return end
		local kind = input.UserInputType
		if kind ~= Enum.UserInputType.MouseMovement and kind ~= Enum.UserInputType.Touch then return end
		local x, y = cell_at(input.Position)
		if x then
			stroke_to(x, y)
		else
			last_x, last_y = nil, nil
		end
	end))
end

do
	local tool_buttons = {}
	local function select_tool(name)
		Settings.tool = name
		for tool_name, button in pairs(tool_buttons) do
			button.BackgroundColor3 = (tool_name == name) and Theme.accent or Theme.panel
		end
	end
	local tools = {
		{ "pen", "Pen" }, { "eraser", "Erase" }, { "fill", "Fill" },
		{ "pick", "Pick" }, { "line", "Line" }, { "rect", "Rect" },
		{ "oval", "Oval" }, { "select", "Select" },
	}
	for index, entry in ipairs(tools) do
		local column, row = (index - 1) % 3, math.floor((index - 1) / 3)
		tool_buttons[entry[1]] = add_button(right_col, entry[2], column * 48, row * 28, 44, 24, function()
			select_tool(entry[1])
		end, 11)
	end
	local zoom_button
	zoom_button = add_button(right_col, "Zoom", 96, 56, 44, 24, function()
		big_canvas = not big_canvas
		zoom_button.BackgroundColor3 = big_canvas and Theme.accent or Theme.panel
		apply_layout()
	end, 11)
	add_button(right_col, "Undo", 0, 84, 68, 24, function() undo(false) end)
	add_button(right_col, "Redo", 72, 84, 68, 24, function() redo(false) end)
	add_button(right_col, "Undo all", 0, 112, 140, 24, function() undo(true) end)

	for index, hex in ipairs(PALETTE) do
		local column, row = (index - 1) % 8, math.floor((index - 1) / 8)
		local cell = make("TextButton", {
			Text = "", Position = UDim2.fromOffset(column * 18, 142 + row * 24), Size = UDim2.fromOffset(16, 20),
			BackgroundColor3 = hex_to_color(hex), BorderSizePixel = 0, AutoButtonColor = true,
		}, right_col)
		add_corner(cell)
		cell.MouseButton1Click:Connect(function()
			set_color(hex_to_color(hex))
		end)
	end

	local hex_box = add_textbox(right_col, color_to_hex(Settings.color), 0, 192, 80, 22)
	local swatch = make("TextButton", {
		Text = "Edit", Position = UDim2.fromOffset(84, 192), Size = UDim2.fromOffset(56, 22),
		BackgroundColor3 = Settings.color, TextColor3 = Theme.text, Font = Enum.Font.GothamMedium,
		TextSize = 12, AutoButtonColor = false, BorderSizePixel = 0,
	}, right_col)
	add_corner(swatch)
	swatch.MouseButton1Click:Connect(function()
		show_page("COLOR")
	end)
	local function apply_color(color, h, s, v)
		Settings.color = color
		pk.h, pk.s, pk.v = h, s, v
		swatch.BackgroundColor3 = color
		swatch.TextColor3 = (0.299 * color.R + 0.587 * color.G + 0.114 * color.B > 0.55) and Color3.new(0, 0, 0) or Color3.new(1, 1, 1)
		hex_box.Text = color_to_hex(color)
		if refresh_picker then refresh_picker() end
	end
	set_color = function(color)
		color = quantize(color)
		local h, s, v = color:ToHSV()
		if v < 0.002 then s = pk.s end
		if s < 0.002 or v < 0.002 then h = pk.h end
		apply_color(color, h, s, v)
	end
	set_hsv = function(h, s, v)
		h, s, v = math.clamp(h, 0, 1), math.clamp(s, 0, 1), math.clamp(v, 0, 1)
		apply_color(quantize(Color3.fromHSV(h, s, v)), h, s, v)
	end
	hex_box.FocusLost:Connect(function()
		local color = hex_to_color(hex_box.Text)
		if color then
			set_color(color)
		else
			hex_box.Text = color_to_hex(Settings.color)
		end
	end)

	add_setting_row(right_col, 218, "Brush", "brush_size", 1, 9, true, nil, 60, 84)
	select_tool(Settings.tool)
end

local pages, panel_buttons, open_page = {}, {}, nil
show_page = function(name)
	open_page = (open_page ~= name) and name or nil
	panel.Visible = open_page ~= nil
	for page_name, page in pairs(pages) do
		page.Visible = (page_name == open_page)
		local button = panel_buttons[page_name]
		if button then
			button.BackgroundColor3 = (page_name == open_page) and Theme.accent or Theme.panel
		end
	end
end
for index, name in ipairs({ "BUILD", "FRAMES", "IMPORT", "LAYERS", "EDIT" }) do
	pages[name] = make("ScrollingFrame", {
		Position = UDim2.fromOffset(4, 4), Size = UDim2.new(1, -8, 1, -8), BackgroundTransparency = 1,
		BorderSizePixel = 0, Visible = false, ScrollBarThickness = 3, CanvasSize = UDim2.fromOffset(0, 0),
		ScrollingDirection = Enum.ScrollingDirection.Y,
	}, panel)
	panel_buttons[name] = add_button(bottom_bar, name, (index - 1) * 50, 0, 48, 22, function()
		show_page(name)
	end, 10)
end

do
	res_box = add_textbox(bottom_bar, Canvas and (Canvas.w .. "x" .. Canvas.h) or "", 254, 0, 64, 22)
	local function apply_resolution()
		local current = Canvas.w .. "x" .. Canvas.h
		local w, h = parse_resolution(res_box.Text, Canvas.w, Canvas.h)
		if not w then
			set_status("type a size like 64x36, or just 64")
			res_box.Text = current
			return
		end
		if w < Limits.min_grid or h < Limits.min_grid or w > Limits.max_grid or h > Limits.max_grid or w * h > Limits.max_parts then
			set_status(("sides %d-%d"):format(Limits.min_grid, Limits.max_grid))
			res_box.Text = current
			return
		end
		if w == Canvas.w and h == Canvas.h then return end
		local had_screen = Screen ~= nil
		if resize_canvas(w, h) then
			set_status(("canvas is now %dx%d, layers resampled%s"):format(w, h, had_screen and ", press Build to redo the 3D screen" or ""))
		else
			res_box.Text = current
		end
	end
	res_box.FocusLost:Connect(function(enter_pressed)
		if enter_pressed then task.spawn(apply_resolution) end
	end)
	add_button(bottom_bar, "Set", 322, 0, 34, 22, apply_resolution, 11)
end

do
	local page = pages.BUILD
	page.CanvasSize = UDim2.fromOffset(0, 384)
	local info_label = add_label(page, "", 0, 98, PAGE_W, 14, 10)
	update_build_info = function()
		local w = Canvas and Canvas.w or Settings.cols
		local h = Canvas and Canvas.h or Settings.rows
		local pixel = math.max(Settings.screen_width / w, 0.05)
		info_label.Text = ("Canvas %dx%d | screen %.1f x %.1f studs | pixel %.2f"):format(w, h, w * pixel, h * pixel, pixel)
	end
	add_setting_row(page, 0, "Columns", "cols", Limits.min_grid, Limits.max_grid, true)
	add_setting_row(page, 24, "Rows", "rows", Limits.min_grid, Limits.max_grid, true)
	add_setting_row(page, 48, "Width (studs)", "screen_width", 4, 512, false, update_build_info)
	add_setting_row(page, 72, "Distance", "distance", 5, 300, false)
	update_build_info()
	add_button(page, "New canvas", 0, 116, 118, 24, function()
		if Settings.cols * Settings.rows > Limits.max_parts then
			set_status(("too many pixels, max %s"):format(tostring(Limits.max_parts)))
			return
		end
		if set_canvas(Settings.cols, Settings.rows) then
			set_status("new blank canvas " .. Settings.cols .. "x" .. Settings.rows)
		end
	end)
	add_button(page, "Build 3D screen", 124, 116, 118, 24, build_screen)
	add_button(page, "Remove 3D screen", 0, 144, 118, 24, function()
		destroy_screen()
		set_status("3D screen removed")
	end)
	local world_button
	world_button = add_button(page, "Click-draw 3D: OFF", 124, 144, 118, 24, function()
		world_draw = not world_draw
		world_button.Text = world_draw and "Click-draw 3D: ON" or "Click-draw 3D: OFF"
	end, 11)
	add_toggle(page, "Neon glow (true colors)", 0, 172, PAGE_W, "neon")
	add_label(page, "Draw first, then Build. Neon off follows game lighting.", 0, 198, PAGE_W, 12, 9)
	add_label(page, "Screen share: address of the PC server, for example http://192.168.1.20:8765", 0, 224, PAGE_W, 40, 10)
	Ops.stream_box = add_textbox(page, Settings.stream_url, 0, 266, PAGE_W, 24)
	add_button(page, "Start stream", 0, 296, 118, 24, function() Ops.stream_start(Ops.stream_box.Text) end)
	add_button(page, "Stop stream", 124, 296, 118, 24, function() Ops.stream_stop() end)
	add_setting_row(page, 352, "Brightness %", "brightness", 0, 150, true, function()
		Ops.apply_brightness()
	end)
	add_setting_row(page, 326, "Stream fps", "stream_fps", 1, 30, true, function()
		if Ops.save_config then Ops.save_config() end
	end)
end

do
	local page = pages.FRAMES
	page.CanvasSize = UDim2.fromOffset(0, 346)
	local frame_label = add_label(page, "", 0, 0, PAGE_W, 18)
	refresh_frame_label = function()
		frame_label.Text = ("Image %d / %d"):format(math.min(frame_index, math.max(#frames, 1)), math.max(#frames, 1))
	end
	add_button(page, "Previous", 0, 22, 118, 26, function() load_frame(frame_index - 1) end)
	add_button(page, "Next", 124, 22, 118, 26, function() load_frame(frame_index + 1) end)
	add_button(page, "Save to this", 0, 52, 118, 26, save_frame)
	add_button(page, "New from canvas", 124, 52, 118, 26, new_frame)
	add_button(page, "Delete this", 0, 82, 118, 26, delete_frame)
	add_setting_row(page, 114, "Autoplay sec", "autoplay_seconds", 0.5, 60, false)
	local autoplay_button
	autoplay_button = add_button(page, "Autoplay: OFF", 0, 140, PAGE_W, 24, function()
		if autoplay_button.Text == "Autoplay: OFF" then
			autoplay_button.Text = "Autoplay: ON"
			autoplay_token += 1
			local token = autoplay_token
			while autoplay_token == token do
				task.wait(Settings.autoplay_seconds)
				if autoplay_token == token and #frames > 1 then
					load_frame(frame_index + 1, true)
				end
			end
		else
			autoplay_button.Text = "Autoplay: OFF"
			autoplay_token += 1
		end
	end)
	add_label(page, "File", 0, 174, 40, 18)
	local file_box = add_textbox(page, DEFAULT_FILE, 44, 170, 198, 22)
	add_button(page, "Export (saves)", 0, 196, 118, 26, function() export_frames(file_box.Text) end)
	add_button(page, "Import", 124, 196, 118, 26, function() import_frames(file_box.Text) end)
	add_label(page, "PNG", 0, 234, 40, 18)
	local png_box = add_textbox(page, DEFAULT_PNG, 44, 230, 198, 22)
	add_setting_row(page, 256, "PNG scale", "export_scale", 1, 32, true)
	add_button(page, "Export PNG", 0, 282, PAGE_W, 26, function() export_png(png_box.Text) end)
	add_label(page, "Saves and exports go in workspace/" .. IMAGE_DIR .. ".", 0, 314, PAGE_W, 28, 10)
	refresh_frame_label()
end

do
	local page = pages.IMPORT
	page.CanvasSize = UDim2.fromOffset(0, 486)
	add_label(page, "Image link or file name", 0, 0, PAGE_W, 18)
	local import_box = add_textbox(page, "", 0, 20, PAGE_W, 24)
	add_button(page, "Import as layer", 0, 50, 118, 26, function()
		Ops.import_image(import_box.Text)
	end)
	add_button(page, "Paste link", 124, 50, 118, 26, function()
		local ok, text = false, nil
		if read_clipboard then
			ok, text = pcall(read_clipboard)
		end
		if ok and type(text) == "string" and text ~= "" then
			import_box.Text = text
		else
			set_status("no clipboard access, paste into the box")
		end
	end)
	local fit_names = { fit = "Fit", fill = "Fill", stretch = "Stretch" }
	local fit_next = { fit = "fill", fill = "stretch", stretch = "fit" }
	local fit_button
	fit_button = add_button(page, "", 0, 82, PAGE_W, 24, function()
		Settings.import_fit = fit_next[Settings.import_fit]
		fit_button.Text = "Placement: " .. fit_names[Settings.import_fit]
	end, 11)
	fit_button.Text = "Placement: " .. fit_names[Settings.import_fit]
	add_toggle(page, "Match canvas to image ratio", 0, 110, PAGE_W, "match_ratio")
	add_toggle(page, "Converter fallback", 0, 138, PAGE_W, "use_converter")
	add_label(page, "Use the direct image link, not the message link. A plain file name is read from workspace/" .. IMAGE_DIR .. ".", 0, 168, PAGE_W, 40, 10)

	local file_list = make("ScrollingFrame", {
		Position = UDim2.fromOffset(0, 244), Size = UDim2.fromOffset(PAGE_W, 112), BackgroundColor3 = Theme.deep,
		BorderSizePixel = 0, ScrollBarThickness = 3, CanvasSize = UDim2.fromOffset(0, 0),
		ScrollingDirection = Enum.ScrollingDirection.Y,
	}, page)
	add_corner(file_list)

	local THUMB_SIDE = 40
	local PREVIEW_BOX = 112
	local PREVIEW_HINT = "Pick a file to see a preview."
	local preview_frame = make("Frame", {
		Position = UDim2.fromOffset(0, 364), Size = UDim2.fromOffset(PREVIEW_BOX, PREVIEW_BOX),
		BackgroundColor3 = Theme.deep, BorderSizePixel = 0, ClipsDescendants = true,
	}, page)
	add_corner(preview_frame)
	local preview_info = add_label(page, PREVIEW_HINT, PREVIEW_BOX + 8, 364, PAGE_W - PREVIEW_BOX - 8, PREVIEW_BOX, 10)
	preview_info.TextColor3 = Theme.dim
	local preview_holder = nil
	local preview_token = 0
	local thumb_cache = {}
	local rows = {}
	local selected_name = nil

	local function format_bytes(count)
		if count >= 1048576 then return ("%.1f MB"):format(count / 1048576) end
		if count >= 1024 then return ("%.0f KB"):format(count / 1024) end
		return count .. " B"
	end

	local function show_thumb(entry)
		if preview_holder then
			preview_holder:Destroy()
			preview_holder = nil
		end
		if not entry then return end
		local longest = math.max(entry.tw, entry.th)
		local holder = make("Frame", {
			AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.fromScale(0.5, 0.5),
			Size = UDim2.fromOffset(entry.tw / longest * PREVIEW_BOX, entry.th / longest * PREVIEW_BOX),
			BackgroundTransparency = 1,
		}, preview_frame)
		for y = 0, entry.th - 1 do
			for x = 0, entry.tw - 1 do
				make("Frame", {
					Position = UDim2.fromScale(x / entry.tw, y / entry.th),
					Size = UDim2.new(1 / entry.tw, 1, 1 / entry.th, 1),
					BackgroundColor3 = entry.colors[y * entry.tw + x + 1], BorderSizePixel = 0,
				}, holder)
			end
		end
		preview_holder = holder
	end

	local function highlight_row(name)
		for row_name, row in pairs(rows) do
			row.BackgroundColor3 = row_name == name and Theme.accent or Theme.panel
		end
	end

	local function load_preview(name)
		preview_token += 1
		local token = preview_token
		selected_name = name
		highlight_row(name)
		local cached = thumb_cache[name]
		if cached then
			show_thumb(cached)
			preview_info.Text = cached.text
			return
		end
		show_thumb(nil)
		preview_info.Text = name .. "\nloading preview"
		local ok, result = pcall(function()
			if not readfile then error("readfile is not available in this executor", 0) end
			local data = readfile(image_path(name))
			local img, fmt = Codec.decode_image(data, Limits.max_source_pixels)
			local tw, th
			if img.w >= img.h then
				tw = THUMB_SIDE
				th = math.max(1, math.floor(THUMB_SIDE * img.h / img.w + 0.5))
			else
				th = THUMB_SIDE
				tw = math.max(1, math.floor(THUMB_SIDE * img.w / img.h + 0.5))
			end
			local rgb, alpha = place_image(img, tw, th, "stretch")
			local back = Theme.deep
			local back_r, back_g, back_b = back.R * 255, back.G * 255, back.B * 255
			local colors = table.create(tw * th)
			for i = 1, tw * th do
				local v, a = rgb[i], alpha[i] / 255
				colors[i] = Color3.fromRGB(
					math.floor((v // 65536) * a + back_r * (1 - a) + 0.5),
					math.floor(((v // 256) % 256) * a + back_g * (1 - a) + 0.5),
					math.floor((v % 256) * a + back_b * (1 - a) + 0.5)
				)
			end
			return {
				tw = tw, th = th, colors = colors,
				text = ("%s\n%dx%d %s\n%s"):format(name, img.w, img.h, string.upper(tostring(fmt)), format_bytes(#data)),
			}
		end)
		if token ~= preview_token then return end
		if ok then
			thumb_cache[name] = result
			show_thumb(result)
			preview_info.Text = result.text
		else
			local message = string.gsub(tostring(result), "^.-:%d+: ", "")
			preview_info.Text = name .. "\ncannot preview: " .. string.sub(message, 1, 80)
		end
	end

	local function refresh_file_list()
		for _, child in ipairs(file_list:GetChildren()) do
			if child:IsA("TextButton") then
				child:Destroy()
			end
		end
		rows = {}
		table.clear(thumb_cache)
		local names = list_image_files()
		if not names then
			file_list.CanvasSize = UDim2.fromOffset(0, 0)
			set_status("listfiles is not available in this executor, type the file name")
			return
		end
		for index, name in ipairs(names) do
			local row = make("TextButton", {
				Text = name, Position = UDim2.fromOffset(0, (index - 1) * 26), Size = UDim2.new(1, -6, 0, 24),
				BackgroundColor3 = Theme.panel, TextColor3 = Theme.text, Font = Enum.Font.Gotham, TextSize = 12,
				TextXAlignment = Enum.TextXAlignment.Left, TextTruncate = Enum.TextTruncate.AtEnd, BorderSizePixel = 0,
			}, file_list)
			add_corner(row)
			rows[name] = row
			row.MouseButton1Click:Connect(function()
				import_box.Text = name
				load_preview(name)
			end)
		end
		file_list.CanvasSize = UDim2.fromOffset(0, #names * 26)
		if selected_name and rows[selected_name] then
			highlight_row(selected_name)
		elseif selected_name then
			selected_name = nil
			preview_token += 1
			show_thumb(nil)
			preview_info.Text = PREVIEW_HINT
		end
		set_status(#names == 0 and ("no png or jpg files in " .. IMAGE_DIR) or (#names .. " image(s) in " .. IMAGE_DIR))
	end
	add_button(page, "Refresh image list", 0, 212, PAGE_W, 26, refresh_file_list)
	task.spawn(refresh_file_list)
end

do
	local page = pages.LAYERS
	page.CanvasSize = UDim2.fromOffset(0, 262)
	layer_list = make("ScrollingFrame", {
		Position = UDim2.fromOffset(0, 0), Size = UDim2.fromOffset(PAGE_W, 112), BackgroundColor3 = Theme.deep,
		BorderSizePixel = 0, ScrollBarThickness = 3, CanvasSize = UDim2.fromOffset(0, 0),
		ScrollingDirection = Enum.ScrollingDirection.Y,
	}, page)
	add_corner(layer_list)
	layer_name_box = add_textbox(page, "", 0, 118, PAGE_W, 24)
	layer_name_box.FocusLost:Connect(function()
		local layer = Layers[active_layer]
		local text = string.sub(layer_name_box.Text, 1, 20)
		if text ~= "" then
			Ops.set_prop(layer, "name", text)
		end
		layer_name_box.Text = layer.name
	end)
	add_label(page, "Opacity %", 0, 150, 98, 18)
	layer_opacity_box = add_textbox(page, "100", 104, 146, 138, 22)
	layer_opacity_box.FocusLost:Connect(function()
		local layer = Layers[active_layer]
		local n = tonumber(layer_opacity_box.Text)
		if n then
			Ops.set_prop(layer, "opacity", math.clamp(math.floor(n + 0.5), 0, 100))
		end
		layer_opacity_box.Text = tostring(layer.opacity)
	end)
	add_button(page, "New", 0, 174, 78, 24, Ops.add_layer)
	add_button(page, "Copy", 82, 174, 78, 24, Ops.duplicate_layer)
	add_button(page, "Delete", 164, 174, 78, 24, Ops.delete_layer)
	add_button(page, "Up", 0, 202, 78, 24, function() Ops.move_layer(1) end)
	add_button(page, "Down", 82, 202, 78, 24, function() Ops.move_layer(-1) end)
	add_button(page, "Merge down", 164, 202, 78, 24, Ops.merge_down, 11)
	add_button(page, "Flatten", 0, 230, 78, 24, Ops.flatten)
	add_button(page, "Clear", 82, 230, 78, 24, Ops.clear_layer)
	add_button(page, "Show all", 164, 230, 78, 24, Ops.show_all, 11)

	refresh_layers_ui = function()
		for _, child in ipairs(layer_list:GetChildren()) do
			if child:IsA("Frame") then
				child:Destroy()
			end
		end
		for position = #Layers, 1, -1 do
			local layer = Layers[position]
			local row = make("Frame", {
				Position = UDim2.fromOffset(0, (#Layers - position) * 26), Size = UDim2.new(1, -6, 0, 24),
				BackgroundColor3 = position == active_layer and Theme.accent or Theme.panel, BorderSizePixel = 0,
			}, layer_list)
			add_corner(row)
			local eye = make("TextButton", {
				Text = layer.visible and "ON" or "OFF", Position = UDim2.fromOffset(2, 2), Size = UDim2.fromOffset(34, 20),
				BackgroundColor3 = Theme.bg, TextColor3 = layer.visible and Theme.text or Theme.dim,
				Font = Enum.Font.GothamMedium, TextSize = 10, BorderSizePixel = 0,
			}, row)
			add_corner(eye)
			eye.MouseButton1Click:Connect(function()
				Ops.set_prop(layer, "visible", not layer.visible)
			end)
			local pick = make("TextButton", {
				Text = ("%s  %d%%"):format(layer.name, layer.opacity), Position = UDim2.fromOffset(42, 0),
				Size = UDim2.new(1, -44, 1, 0), BackgroundTransparency = 1, TextColor3 = layer.visible and Theme.text or Theme.dim,
				Font = Enum.Font.Gotham, TextSize = 12, TextXAlignment = Enum.TextXAlignment.Left,
				TextTruncate = Enum.TextTruncate.AtEnd, BorderSizePixel = 0,
			}, row)
			pick.MouseButton1Click:Connect(function()
				active_layer = position
				refresh_layers_ui()
			end)
		end
		layer_list.CanvasSize = UDim2.fromOffset(0, #Layers * 26)
		local current = Layers[active_layer]
		if current then
			layer_name_box.Text = current.name
			layer_opacity_box.Text = tostring(current.opacity)
		end
	end
end

do
	local page = pages.EDIT
	page.CanvasSize = UDim2.fromOffset(0, 322)
	add_label(page, "Selection", 0, 2, 90, 18)
	selection_label = add_label(page, "none", 90, 2, 152, 18)
	selection_label.TextColor3 = Theme.dim
	add_button(page, "Select all", 0, 22, 78, 24, Ops.select_all, 11)
	add_button(page, "None", 82, 22, 78, 24, function() Ops.set_selection(nil) end)
	add_button(page, "Fill", 164, 22, 78, 24, Ops.fill_selection)
	add_button(page, "Copy", 0, 50, 78, 24, function() Ops.copy(false) end)
	add_button(page, "Cut", 82, 50, 78, 24, function() Ops.copy(true) end)
	add_button(page, "Paste", 164, 50, 78, 24, Ops.paste)
	add_button(page, "Delete", 0, 78, 78, 24, Ops.delete)
	add_button(page, "Flip H", 82, 78, 78, 24, function() Ops.flip(true) end)
	add_button(page, "Flip V", 164, 78, 78, 24, function() Ops.flip(false) end)
	add_button(page, "Left", 0, 106, 56, 24, function() Ops.nudge(-1, 0) end)
	add_button(page, "Up", 62, 106, 56, 24, function() Ops.nudge(0, -1) end)
	add_button(page, "Down", 124, 106, 56, 24, function() Ops.nudge(0, 1) end)
	add_button(page, "Right", 186, 106, 56, 24, function() Ops.nudge(1, 0) end)
	add_label(page, "Filters", 0, 140, PAGE_W, 18)
	add_button(page, "Invert", 0, 160, 78, 24, function() Ops.filter("invert") end)
	add_button(page, "Gray", 82, 160, 78, 24, function() Ops.filter("gray") end)
	add_button(page, "Sepia", 164, 160, 78, 24, function() Ops.filter("sepia") end)
	add_button(page, "Brighter", 0, 188, 78, 24, function() Ops.filter("brighter") end)
	add_button(page, "Darker", 82, 188, 78, 24, function() Ops.filter("darker") end)
	add_button(page, "Posterize", 164, 188, 78, 24, function() Ops.filter("posterize") end, 11)
	add_label(page, "Tool options", 0, 222, PAGE_W, 18)
	add_toggle(page, "Fill shapes", 0, 242, 119, "fill_shapes")
	add_toggle(page, "Mirror X", 123, 242, 119, "mirror_x")
	add_toggle(page, "Mirror Y", 0, 270, 119, "mirror_y")
	add_button(page, "Undo all", 123, 270, 119, 24, function() undo(true) end)
	add_button(page, "Redo all", 0, 298, 119, 24, function() redo(true) end)
end

do
	local page = make("Frame", {
		Position = UDim2.fromOffset(4, 4), Size = UDim2.fromOffset(PAGE_W, MIN_CONTENT_H - 8),
		BackgroundTransparency = 1, Visible = false,
	}, panel)
	pages.COLOR = page

	local PICKER_PALETTE = {
		"000000", "3A3A3A", "7F7F7F", "BFBFBF", "FFFFFF", "6B4423", "C08040", "F0C8A0",
		"FF0000", "FF8000", "FFFF00", "80FF00", "00C800", "00FFC0", "00FFFF", "0080FF",
		"0000FF", "8000FF", "FF00FF", "FF0080", "FF90B0", "FFB266", "FFFF99", "99FF99",
		"800000", "804000", "808000", "004020", "004080", "000060", "400080", "800060",
	}
	local WHEEL, WHEEL_R, RING_MID, RING_W, RING_INNER, SV_SIDE, SEGMENTS = 100, 50, 45, 10, 40, 48, 90
	local COS45, SIN45 = math.cos(math.rad(45)), math.sin(math.rad(45))

	local function group(y, h)
		return make("Frame", { BackgroundTransparency = 1, Position = UDim2.fromOffset(0, y), Size = UDim2.fromOffset(PAGE_W, h) }, page)
	end
	local palette_group, wheel_group = group(28, 124), group(26, WHEEL)
	local rgb_group, hsb_group = group(132, 74), group(132, 74)

	for index, hex in ipairs(PICKER_PALETTE) do
		local column, row = (index - 1) % 8, math.floor((index - 1) / 8)
		local cell = make("TextButton", {
			Text = "", Position = UDim2.fromOffset(column * 30, row * 30), Size = UDim2.fromOffset(28, 28),
			BackgroundColor3 = hex_to_color(hex), BorderSizePixel = 0, AutoButtonColor = true,
		}, palette_group)
		add_corner(cell)
		cell.MouseButton1Click:Connect(function()
			set_color(hex_to_color(hex))
		end)
	end

	local wheel_box = make("Frame", { BackgroundTransparency = 1, Size = UDim2.fromOffset(WHEEL, WHEEL) }, wheel_group)
	local arc = 2 * math.pi * RING_MID / SEGMENTS + 2
	for i = 0, SEGMENTS - 1 do
		local hue = i / SEGMENTS
		local angle = hue * 2 * math.pi
		make("Frame", {
			AnchorPoint = Vector2.new(0.5, 0.5), BorderSizePixel = 0, BackgroundColor3 = Color3.fromHSV(hue, 1, 1),
			Position = UDim2.fromOffset(WHEEL_R + RING_MID * math.cos(angle), WHEEL_R - RING_MID * math.sin(angle)),
			Size = UDim2.fromOffset(RING_W, arc), Rotation = -math.deg(angle),
		}, wheel_box)
	end
	local sv = make("Frame", {
		AnchorPoint = Vector2.new(0.5, 0.5), Position = UDim2.fromOffset(WHEEL_R, WHEEL_R),
		Size = UDim2.fromOffset(SV_SIDE, SV_SIDE), Rotation = 45, BorderSizePixel = 0, BackgroundColor3 = Color3.new(1, 0, 0),
	}, wheel_box)
	local sv_white = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundColor3 = Color3.new(1, 1, 1), BorderSizePixel = 0 }, sv)
	make("UIGradient", { Transparency = NumberSequence.new(0, 1) }, sv_white)
	local sv_black = make("Frame", { Size = UDim2.fromScale(1, 1), BackgroundColor3 = Color3.new(0, 0, 0), BorderSizePixel = 0 }, sv)
	make("UIGradient", { Rotation = 90, Transparency = NumberSequence.new(1, 0) }, sv_black)

	local function add_cursor(parent)
		local cursor = make("Frame", {
			AnchorPoint = Vector2.new(0.5, 0.5), Size = UDim2.fromOffset(14, 14), BackgroundTransparency = 1, BorderSizePixel = 0,
		}, parent)
		make("UICorner", { CornerRadius = UDim.new(1, 0) }, cursor)
		make("UIStroke", { Color = Color3.new(1, 1, 1), Thickness = 2 }, cursor)
		return cursor
	end
	local ring_cursor, sv_cursor = add_cursor(wheel_box), add_cursor(wheel_box)

	local wheel_catcher = make("TextButton", { Text = "", BackgroundTransparency = 1, Size = UDim2.fromScale(1, 1), ZIndex = 5 }, wheel_box)
	local wheel_mode = nil
	local function wheel_input(position, mode)
		local center = wheel_box.AbsolutePosition + wheel_box.AbsoluteSize / 2
		local dx, dy = position.X - center.X, position.Y - center.Y
		local lx, ly = dx * COS45 + dy * SIN45, -dx * SIN45 + dy * COS45
		if not mode then
			local dist = math.sqrt(dx * dx + dy * dy)
			if dist >= RING_INNER - 6 and dist <= WHEEL_R + 6 then
				mode = "hue"
			elseif math.abs(lx) <= SV_SIDE / 2 + 4 and math.abs(ly) <= SV_SIDE / 2 + 4 then
				mode = "sv"
			else
				return nil
			end
		end
		if mode == "hue" then
			set_hsv((math.atan2(-dy, dx) / (2 * math.pi)) % 1, pk.s, pk.v)
		else
			set_hsv(pk.h, math.clamp(lx / SV_SIDE + 0.5, 0, 1), 1 - math.clamp(ly / SV_SIDE + 0.5, 0, 1))
		end
		return mode
	end
	wheel_catcher.InputBegan:Connect(function(input)
		local kind = input.UserInputType
		if kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch then
			wheel_mode = wheel_input(input.Position, nil)
		end
	end)
	table.insert(connections, UserInputService.InputChanged:Connect(function(input)
		local kind = input.UserInputType
		if wheel_mode and (kind == Enum.UserInputType.MouseMovement or kind == Enum.UserInputType.Touch) then
			wheel_input(input.Position, wheel_mode)
		end
	end))
	table.insert(connections, UserInputService.InputEnded:Connect(function(input)
		local kind = input.UserInputType
		if kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch then
			wheel_mode = nil
		end
	end))

	local preview_swatch = make("TextLabel", {
		Position = UDim2.fromOffset(108, 4), Size = UDim2.fromOffset(134, 56), BorderSizePixel = 0,
		Font = Enum.Font.GothamBold, TextSize = 14, BackgroundColor3 = Settings.color, Text = "",
	}, wheel_group)
	add_corner(preview_swatch)
	add_button(wheel_group, "Done", 108, 72, 134, 26, function()
		show_page("COLOR")
	end)

	local function hold_repeat(button, step)
		local token = 0
		local function stop() token += 1 end
		button.MouseButton1Down:Connect(function()
			token += 1
			local mine = token
			step()
			task.delay(0.4, function()
				while token == mine do
					step()
					task.wait(0.05)
				end
			end)
		end)
		button.MouseButton1Up:Connect(stop)
		button.MouseLeave:Connect(stop)
		button.InputEnded:Connect(function(input)
			local kind = input.UserInputType
			if kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch then stop() end
		end)
	end

	local refreshers = {}
	local TRACK_X, TRACK_W = 60, PAGE_W - 60 - 28
	local function add_slider(parent, y, spec)
		local value_label = add_label(parent, "", 0, y + 4, 30, 16, 11)
		local minus = add_button(parent, "-", 32, y, 22, 22, function() end, 14)
		local plus = add_button(parent, "+", PAGE_W - 24, y, 24, 22, function() end, 14)
		local track = make("Frame", {
			Position = UDim2.fromOffset(TRACK_X, y + 7), Size = UDim2.fromOffset(TRACK_W, 8),
			BackgroundColor3 = Color3.new(1, 1, 1), BorderSizePixel = 0,
		}, parent)
		make("UICorner", { CornerRadius = UDim.new(1, 0) }, track)
		local gradient = make("UIGradient", {}, track)
		local knob = make("Frame", {
			AnchorPoint = Vector2.new(0.5, 0.5), Size = UDim2.fromOffset(16, 16), Position = UDim2.fromScale(0, 0.5),
			BackgroundColor3 = Color3.new(1, 1, 1), BorderSizePixel = 0, ZIndex = 2,
		}, track)
		make("UICorner", { CornerRadius = UDim.new(1, 0) }, knob)
		make("UIStroke", { Color = Color3.new(0, 0, 0), Thickness = 1 }, knob)
		local hit = make("TextButton", {
			Text = "", BackgroundTransparency = 1, Position = UDim2.fromOffset(TRACK_X - 6, y), Size = UDim2.fromOffset(TRACK_W + 12, 22), ZIndex = 3,
		}, parent)

		local dragging = false
		local function set_from_position(position)
			local norm = math.clamp((position.X - hit.AbsolutePosition.X - 6) / TRACK_W, 0, 1)
			spec.apply(math.floor(norm * spec.max + 0.5))
		end
		hit.InputBegan:Connect(function(input)
			local kind = input.UserInputType
			if kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch then
				dragging = true
				set_from_position(input.Position)
			end
		end)
		table.insert(connections, UserInputService.InputChanged:Connect(function(input)
			local kind = input.UserInputType
			if dragging and (kind == Enum.UserInputType.MouseMovement or kind == Enum.UserInputType.Touch) then
				set_from_position(input.Position)
			end
		end))
		table.insert(connections, UserInputService.InputEnded:Connect(function(input)
			local kind = input.UserInputType
			if kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch then
				dragging = false
			end
		end))
		hold_repeat(minus, function() spec.apply(math.clamp(spec.get() - 1, 0, spec.max)) end)
		hold_repeat(plus, function() spec.apply(math.clamp(spec.get() + 1, 0, spec.max)) end)

		table.insert(refreshers, function()
			local value = spec.get()
			value_label.Text = tostring(value)
			knob.Position = UDim2.new(value / spec.max, 0, 0.5, 0)
			gradient.Color = spec.gradient()
		end)
	end

	local function channel(index)
		local c = Settings.color
		return math.floor(({ c.R, c.G, c.B })[index] * 255 + 0.5)
	end
	local function rgb_spec(index, full)
		return {
			max = 255,
			get = function() return channel(index) end,
			apply = function(value)
				local rgb = { channel(1), channel(2), channel(3) }
				rgb[index] = value
				set_color(Color3.fromRGB(rgb[1], rgb[2], rgb[3]))
			end,
			gradient = function() return ColorSequence.new(Color3.new(0, 0, 0), full) end,
		}
	end
	add_slider(rgb_group, 0, rgb_spec(1, Color3.new(1, 0, 0)))
	add_slider(rgb_group, 26, rgb_spec(2, Color3.new(0, 1, 0)))
	add_slider(rgb_group, 52, rgb_spec(3, Color3.new(0, 0, 1)))

	local rainbow = {}
	for k = 0, 6 do
		table.insert(rainbow, ColorSequenceKeypoint.new(k / 6, Color3.fromHSV(k / 6, 1, 1)))
	end
	add_slider(hsb_group, 0, {
		max = 360,
		get = function() return math.floor(pk.h * 360 + 0.5) end,
		apply = function(value) set_hsv(value / 360, pk.s, pk.v) end,
		gradient = function() return ColorSequence.new(rainbow) end,
	})
	add_slider(hsb_group, 26, {
		max = 100,
		get = function() return math.floor(pk.s * 100 + 0.5) end,
		apply = function(value) set_hsv(pk.h, value / 100, pk.v) end,
		gradient = function() return ColorSequence.new(Color3.fromHSV(pk.h, 0, pk.v), Color3.fromHSV(pk.h, 1, pk.v)) end,
	})
	add_slider(hsb_group, 52, {
		max = 100,
		get = function() return math.floor(pk.v * 100 + 0.5) end,
		apply = function(value) set_hsv(pk.h, pk.s, value / 100) end,
		gradient = function() return ColorSequence.new(Color3.new(0, 0, 0), Color3.fromHSV(pk.h, pk.s, 1)) end,
	})

	refresh_picker = function()
		local angle = pk.h * 2 * math.pi
		ring_cursor.Position = UDim2.fromOffset(WHEEL_R + RING_MID * math.cos(angle), WHEEL_R - RING_MID * math.sin(angle))
		sv.BackgroundColor3 = Color3.fromHSV(pk.h, 1, 1)
		local lx, ly = (pk.s - 0.5) * SV_SIDE, ((1 - pk.v) - 0.5) * SV_SIDE
		sv_cursor.Position = UDim2.fromOffset(WHEEL_R + lx * COS45 - ly * SIN45, WHEEL_R + lx * SIN45 + ly * COS45)
		local color = Settings.color
		preview_swatch.BackgroundColor3 = color
		preview_swatch.Text = "#" .. color_to_hex(color)
		preview_swatch.TextColor3 = (0.299 * color.R + 0.587 * color.G + 0.114 * color.B > 0.55) and Color3.new(0, 0, 0) or Color3.new(1, 1, 1)
		for _, refresh in ipairs(refreshers) do
			refresh()
		end
	end

	local mode_buttons = {}
	local function set_mode(name)
		palette_group.Visible = name == "Palette"
		wheel_group.Visible = name ~= "Palette"
		rgb_group.Visible = name == "RGB"
		hsb_group.Visible = name == "HSB"
		for tab_name, button in pairs(mode_buttons) do
			button.BackgroundColor3 = (tab_name == name) and Theme.accent or Theme.panel
		end
	end
	for index, name in ipairs({ "Palette", "RGB", "HSB" }) do
		mode_buttons[name] = add_button(page, name, (index - 1) * 82, 0, 78, 22, function()
			set_mode(name)
		end)
	end
	set_mode("RGB")
	refresh_picker()
end

if #frames > 0 then
	set_canvas(frames[1].w, frames[1].h, { layer_from_colors(frames[1].colors, "Frame 1") })
else
	set_canvas(Settings.cols, Settings.rows)
end
refresh_frame_label()
set_status("draw here. Type a size at the bottom for more pixels")

local stream_token = 0
local update_token = 0

do
	local TextChatService = game:GetService("TextChatService")
	local StarterGui = game:GetService("StarterGui")
	local CONFIG_FILE = "pixel_screen_config.json"

	local function valid_prefix(text)
		return type(text) == "string" and #text >= 1 and #text <= 2 and not string.find(text, "[%w%s/]")
	end

	local function save_config()
		if not writefile then return end
		pcall(writefile, CONFIG_FILE, HttpService:JSONEncode({ prefix = Settings.prefix, stream_url = Settings.stream_url }))
	end
	Ops.save_config = save_config

	if readfile then
		local ok, text = pcall(readfile, CONFIG_FILE)
		if ok then
			local ok_json, data = pcall(HttpService.JSONDecode, HttpService, text)
			if ok_json and type(data) == "table" then
				if valid_prefix(data.prefix) then
					Settings.prefix = data.prefix
				end
				if type(data.stream_url) == "string" and string.match(data.stream_url, "^https?://") then
					local host, port = string.match(data.stream_url, "^https?://([^/:]+):?(%d*)")
					local loopback = host == "127.0.0.1" or string.lower(host) == "localhost"
					if loopback or not host then
						Settings.stream_url = "http://" .. LAN_HOST .. ":" .. (port ~= "" and port or 8765)
					else
						Settings.stream_url = data.stream_url
					end
				end
			end
		end
	end

	if Ops.stream_box then Ops.stream_box.Text = Settings.stream_url end
	if boxes.stream_fps then boxes.stream_fps.Text = tostring(Settings.stream_fps) end

	local function reply(text)
		set_status(text)
		print("[screen] " .. text)
		pcall(function()
			local channels = TextChatService:FindFirstChild("TextChannels")
			local general = channels and channels:FindFirstChild("RBXGeneral")
			if general then
				general:DisplaySystemMessage("[screen] " .. text)
			else
				StarterGui:SetCore("ChatMakeSystemMessage", { Text = "[screen] " .. text })
			end
		end)
	end

	local Commands = {}

	Commands.help = function()
		local p = Settings.prefix
		for _, line in ipairs({
			p .. "load  build the 3D screen from the canvas",
			p .. "clear  blank the canvas (undo brings it back)",
			p .. "remove  delete the 3D screen",
			p .. "clearmap  remove every part, particle, image effect and junk object from the map except the ground",
			p .. "backup [name]  save the map as a backup, default is used when no name given",
			p .. "backupload [name] or bload [name]  rebuild the map from a backup",
			p .. "revert [name]  same as backupload",
			p .. "removeparts <name>  delete parts whose name contains it",
			p .. "anchor [name]  anchor matching parts, all when no name is given",
			p .. "nocollide [name]  make matching parts walk-through, all when no name is given",
			p .. "partcount  count parts in the map",
			p .. "anticrash on or off  block crash effects from other players",
			p .. "size 64x36  resize the canvas",
			p .. "color ff8800  set the draw color",
			p .. "import <link or file>  add an image as a layer",
			p .. "save [name]  export the saved images as json",
			p .. "png [name]  export the canvas as png",
			p .. "next and " .. p .. "prev  step through saved images",
			p .. "undo and " .. p .. "redo",
			p .. "stream start [port]  show your PC screen on the canvas",
			p .. "stream stop",
			p .. "stream fps 10  change the stream speed, 1 to 30",
			p .. "stream skip 20  ignore small colour changes, 0 to 80",
			p .. "neon on or off  true colours or game lighting",
			p .. "bright 40  brighten the 3D screen, 0 to 150",
			p .. "menu  show or hide the window",
			p .. "prefix <symbol>  change the command prefix",
		}) do
			reply(line)
		end
	end

	Commands.prefix = function(rest)
		local symbol = string.match(rest, "^(%S+)")
		if not symbol then
			reply("prefix is " .. Settings.prefix)
			return
		end
		if not valid_prefix(symbol) then
			reply("prefix must be 1 or 2 symbols, no letters, digits, spaces or /")
			return
		end
		Settings.prefix = symbol
		save_config()
		reply("prefix is now " .. symbol)
	end

	Commands.load = function()
		if building then
			reply("already building")
			return
		end
		reply("building the 3D screen")
		build_screen()
		reply(status_label.Text)
	end

	Commands.clear = function()
		if building then
			reply("wait for the build to finish")
			return
		end
		Ops.replace_layers({ new_layer("Layer 1", Canvas.w * Canvas.h) }, 1, true)
		reply("canvas cleared")
	end

	Commands.remove = function()
		destroy_screen()
		reply("3D screen removed")
	end

	local ground_words = { "baseplate", "base", "plate", "ground", "floor", "terrain", "grass", "dirt", "road", "path", "land", "island", "park", "field" }
	local grass_materials = { Grass = true, LeafyGrass = true, Ground = true, Mud = true, Sand = true }
	local function is_ground_name(part)
		local name = string.lower(part.Name)
		for _, word in ipairs(ground_words) do
			if string.find(name, word, 1, true) then return true end
		end
		return false
	end
	local function is_ground_slab(part, lowest)
		local size = part.Size
		local small = math.min(size.X, size.Z)
		if small < 48 or size.Y > small * 0.2 then return false end
		local bottom = part.Position.Y - size.Y / 2
		if bottom > lowest + 12 then return false end
		if small >= 96 then return true end
		local c = part.Color
		if grass_materials[part.Material.Name] or (c.G > c.R and c.G > c.B) then return true end
		return bottom <= lowest + 1
	end

	local MAP_BACKUP_FILE = "pixel_map_backup.json"
	local map_backup = nil

	local function collect_map_parts()
		local list = {}
		for _, item in ipairs(workspace:GetDescendants()) do
			if item:IsA("BasePart") then
				local keep = false
				for _, other in ipairs(Players:GetPlayers()) do
					local character = other.Character
					if character and item:IsDescendantOf(character) then
						keep = true
						break
					end
				end
				if not keep then table.insert(list, item) end
			end
		end
		return list
	end

	local function snapshot_map(parts)
		local entries = {}
		for _, part in ipairs(parts) do
			local c = { part.CFrame:GetComponents() }
			local sz, color = part.Size, part.Color
			table.insert(entries, {
				cf = c,
				size = { sz.X, sz.Y, sz.Z },
				color = { color.R, color.G, color.B },
				material = part.Material.Name,
				anchored = part.Anchored,
				collide = part.CanCollide,
			})
		end
		return entries
	end

	local function backup_file(name)
		name = string.lower(name or "")
		if name == "" or name == "default" then return MAP_BACKUP_FILE end
		local clean = string.gsub(name, "[^%w_%-]", "_")
		return "pixel_map_backup_" .. clean .. ".json"
	end

	local function save_map_backup(entries, name)
		name = string.lower(name or "")
		if name == "" or name == "default" then map_backup = entries end
		if writefile then pcall(writefile, backup_file(name), HttpService:JSONEncode({ parts = entries })) end
	end

	local function load_map_backup(name)
		name = string.lower(name or "")
		if name == "" or name == "default" then
			if map_backup then return map_backup end
		end
		if readfile then
			local ok, text = pcall(readfile, backup_file(name))
			if ok and type(text) == "string" then
				local ok_json, data = pcall(HttpService.JSONDecode, HttpService, text)
				if ok_json and type(data) == "table" and type(data.parts) == "table" and #data.parts > 0 then
					if name == "" or name == "default" then map_backup = data.parts end
					return data.parts
				end
			end
		end
		return nil
	end

	local function entry_cframe(e)
		local c = e.cf
		return CFrame.new(c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[12])
	end

	local function entry_color(e)
		local c = e.color
		return Color3.new(c[1] or 1, c[2] or 1, c[3] or 1)
	end

	local function entry_material(e)
		local ok, material = pcall(function()
			return Enum.Material[e.material]
		end)
		if ok and typeof(material) == "EnumItem" then return material end
		return Enum.Material.Plastic
	end

	local ground_guard = { started = false }

	local function make_ground_at(endpoint, cf, size)
		local part = invoke(endpoint, SyncAction.create_part, "Normal", cf, workspace)
		if typeof(part) ~= "Instance" or not part:IsA("BasePart") then return nil end
		invoke(endpoint, SyncAction.resize, { { Part = part, CFrame = cf, Size = size } })
		invoke(endpoint, SyncAction.anchor, { { Part = part, Anchored = true } })
		invoke(endpoint, SyncAction.collision, { { Part = part, CanCollide = true } })
		invoke(endpoint, SyncAction.material, { { Part = part, Material = Enum.Material.Grass } })
		invoke(endpoint, SyncAction.color, { { Part = part, Color = Color3.fromRGB(86, 145, 72), UnionColoring = false } })
		pcall(function()
			part.Name = "Ground"
		end)
		return part
	end

	local function guard_ground(part)
		if not part then return end
		ground_guard.part = part
		ground_guard.cf = part.CFrame
		ground_guard.size = part.Size
		if ground_guard.started then return end
		ground_guard.started = true
		local watch_token = update_token
		task.spawn(function()
			while update_token == watch_token do
				task.wait(1)
				local ground = ground_guard.part
				local saved_cf = ground_guard.cf
				local saved_size = ground_guard.size
				if ground and saved_cf and saved_size and not building then
					local endpoint = find_f3x_endpoint()
					if endpoint then
						if ground.Parent == nil then
							local made = make_ground_at(endpoint, saved_cf, saved_size)
							if made then ground_guard.part = made end
						elseif ground.CFrame ~= saved_cf or ground.Size ~= saved_size or not ground.Anchored or not ground.CanCollide then
							invoke(endpoint, SyncAction.resize, { { Part = ground, CFrame = saved_cf, Size = saved_size } })
							if not ground.Anchored then
								invoke(endpoint, SyncAction.anchor, { { Part = ground, Anchored = true } })
							end
							if not ground.CanCollide then
								invoke(endpoint, SyncAction.collision, { { Part = ground, CanCollide = true } })
							end
						end
					end
				end
			end
		end)
	end

	local junk_classes = {
		ParticleEmitter = true, Beam = true, Trail = true, Fire = true, Smoke = true, Sparkles = true,
		Decal = true, Texture = true, SurfaceAppearance = true, SpecialMesh = true, FileMesh = true,
		PointLight = true, SpotLight = true, SurfaceLight = true, Highlight = true, SelectionBox = true,
		BoxHandleAdornment = true, ScreenGui = true, BillboardGui = true, SurfaceGui = true,
		ImageLabel = true, ImageButton = true, VideoFrame = true, Sound = true, Explosion = true, Attachment = true,
	}

	local function collect_effects(parts_set)
		local effects = {}
		for _, item in ipairs(workspace:GetDescendants()) do
			if junk_classes[item.ClassName] then
				local skip = false
				local parent = item.Parent
				while parent and parent ~= workspace do
					if parts_set[parent] or junk_classes[parent.ClassName] then
						skip = true
						break
					end
					parent = parent.Parent
				end
				if not skip then
					for _, other in ipairs(Players:GetPlayers()) do
						local character = other.Character
						if character and (item == character or item:IsDescendantOf(character)) then
							skip = true
							break
						end
					end
				end
				if not skip then table.insert(effects, item) end
			end
		end
		return effects
	end

	Commands.clearmap = function()
		if building then
			reply("wait for the build to finish")
			return
		end
		destroy_screen()
		local endpoint = find_f3x_endpoint()
		if not endpoint then
			reply("no F3X tool in Backpack or Character")
			return
		end
		local candidates, lowest = collect_map_parts(), math.huge
		for _, item in ipairs(candidates) do
			local bottom = item.Position.Y - item.Size.Y / 2
			if bottom < lowest then lowest = bottom end
		end
		if #candidates > 0 and not load_map_backup() then
			save_map_backup(snapshot_map(candidates))
		end
		local parts, kept = {}, 0
		for _, item in ipairs(candidates) do
			if item.Parent == nil or is_ground_name(item) or is_ground_slab(item, lowest) then
				kept += 1
			else
				table.insert(parts, item)
			end
		end
		local parts_set = {}
		for _, item in ipairs(parts) do parts_set[item] = true end
		local effects = collect_effects(parts_set)
		if #parts == 0 and #effects == 0 then
			reply(kept > 0 and "only the ground is left in the map" or "no junk left in the map")
			return
		end
		local removed, failed_parts = 0, 0
		if #parts > 0 then
			reply(("clearing %d parts, %d effects and objects, keeping %d ground parts"):format(#parts, #effects, kept))
			local failed = send_batches(endpoint, SyncAction.remove, parts)
			if #failed > 0 then
				failed = send_batches(endpoint, SyncAction.remove, failed)
			end
			removed = #parts - #failed
			failed_parts = #failed
		end
		local cleared_effects, failed_effects = 0, 0
		if #effects > 0 then
			local failed = send_batches(endpoint, SyncAction.remove, effects)
			if #failed > 0 then
				failed = send_batches(endpoint, SyncAction.remove, failed)
			end
			cleared_effects = #effects - #failed
			for _, item in ipairs(failed) do
				if item and item.Parent then pcall(function() item:Destroy() end) end
			end
		end
		local empty_containers = 0
		for _, item in ipairs(workspace:GetDescendants()) do
			if (item:IsA("Model") or item:IsA("Folder")) and item.Parent ~= nil and item ~= workspace then
				if #item:GetChildren() == 0 then
					local ok = pcall(function() item:Destroy() end)
					if ok then empty_containers += 1 end
				end
			end
		end
		local extras = {}
		if kept == 0 and #parts > 0 then
			local top_y = lowest == math.huge and 0 or lowest
			local ground = make_ground_at(endpoint, CFrame.new(0, top_y - 2, 0), Vector3.new(512, 4, 512))
			if ground then
				guard_ground(ground)
				table.insert(extras, "created a protected ground")
			end
		end
		local text = ("removed %d parts"):format(removed)
		if cleared_effects > 0 then text ..= (", cleared %d effects and objects"):format(cleared_effects) end
		if empty_containers > 0 then text ..= (", cleaned %d empty containers"):format(empty_containers) end
		if failed_parts > 0 then text ..= (", %d parts failed"):format(failed_parts) end
		for _, extra in ipairs(extras) do text ..= (", " .. extra) end
		reply(text)
	end

	Commands.backup = function(rest)
		local name = string.match(rest or "", "^(%S*)") or ""
		local parts = collect_map_parts()
		if #parts == 0 then
			reply("no parts to save in the map")
			return
		end
		save_map_backup(snapshot_map(parts), name)
		reply(("saved map backup '%s' with %d parts"):format(name == "" and "default" or string.lower(name), #parts))
	end

	local function restore_map_backup(entries)
		if building then
			reply("wait for the build to finish")
			return
		end
		ground_guard.part, ground_guard.cf, ground_guard.size = nil, nil, nil
		local endpoint = find_f3x_endpoint()
		if not endpoint then
			reply("no F3X tool in Backpack or Character")
			return
		end
		destroy_screen()
		local existing = collect_map_parts()
		if #existing > 0 then
			reply(("removing %d parts before restore"):format(#existing))
			local failed = send_batches(endpoint, SyncAction.remove, existing)
			if #failed > 0 then send_batches(endpoint, SyncAction.remove, failed) end
		end
		local total = #entries
		set_status(("restoring %d map parts"):format(total))
		local first_cf = entry_cframe(entries[1])
		local first_size = entries[1].size
		local parts = table.create(total)
		do
			local template = invoke(endpoint, SyncAction.create_part, "Normal", first_cf, workspace)
			if typeof(template) ~= "Instance" or not template:IsA("BasePart") then
				reply("could not create the restore template part")
				return
			end
			invoke(endpoint, SyncAction.resize, { { Part = template, CFrame = first_cf, Size = Vector3.new(first_size[1], first_size[2], first_size[3]) } })
			invoke(endpoint, SyncAction.anchor, { { Part = template, Anchored = entries[1].anchored ~= false } })
			invoke(endpoint, SyncAction.collision, { { Part = template, CanCollide = entries[1].collide ~= false } })
			parts[1] = template
			local filled = 1
			while filled < total do
				local want = math.min(filled == 1 and 10 or Limits.clone_batch, total - filled)
				set_status(("restoring parts %d/%d"):format(filled, total))
				local clones = invoke(endpoint, SyncAction.clone, table.create(want, template), workspace)
				if type(clones) ~= "table" then break end
				local got = 0
				for _, clone in ipairs(clones) do
					if filled < total and typeof(clone) == "Instance" and clone:IsA("BasePart") then
						filled += 1
						got += 1
						parts[filled] = clone
					end
				end
				if got == 0 then break end
			end
		end
		local resize_items, anchor_items, collision_items, material_items, color_items, created = {}, {}, {}, {}, {}, 0
		for i = 1, total do
			local part, e = parts[i], entries[i]
			if part then
				created += 1
				local sz = e.size
				table.insert(resize_items, { Part = part, CFrame = entry_cframe(e), Size = Vector3.new(sz[1], sz[2], sz[3]) })
				table.insert(anchor_items, { Part = part, Anchored = e.anchored ~= false })
				table.insert(collision_items, { Part = part, CanCollide = e.collide ~= false })
				table.insert(material_items, { Part = part, Material = entry_material(e) })
				table.insert(color_items, { Part = part, Color = entry_color(e), UnionColoring = false })
			end
		end
		if created == 0 then
			reply("could not recreate any parts")
			return
		end
		set_status("placing restored parts")
		local rejected = send_batches(endpoint, SyncAction.resize, resize_items, Limits.fast_batch)
		if #rejected > 0 then send_batches(endpoint, SyncAction.resize, rejected) end
		send_batches(endpoint, SyncAction.anchor, anchor_items)
		send_batches(endpoint, SyncAction.collision, collision_items)
		send_batches(endpoint, SyncAction.material, material_items)
		send_batches(endpoint, SyncAction.color, color_items, Limits.fast_batch)
		reply(("restored %d of %d map parts%s"):format(created, total, created < total and (", " .. (total - created) .. " failed") or ""))
	end

	local function backupload_command(rest)
		local name = string.match(rest or "", "^(%S*)") or ""
		local entries = load_map_backup(name)
		if not entries then
			reply(("no backup named '%s', use %sbackup [name] first"):format(name == "" and "default" or string.lower(name), Settings.prefix))
			return
		end
		reply(("loading map backup '%s' (%d parts)"):format(name == "" and "default" or string.lower(name), #entries))
		restore_map_backup(entries)
	end

	Commands.backupload = backupload_command
	Commands.bload = backupload_command
	Commands.revert = function(rest)
		backupload_command(rest or "")
	end

	local function find_parts_by_name(keyword)
		keyword = string.lower(keyword or "")
		local parts = {}
		for _, item in ipairs(workspace:GetDescendants()) do
			if item:IsA("BasePart") and string.find(string.lower(item.Name), keyword, 1, true) then
				local keep = item == ground_guard.part or (Screen ~= nil and (item == Screen.back or Screen.index_of[item] ~= nil))
				if not keep then
					for _, other in ipairs(Players:GetPlayers()) do
						local character = other.Character
						if character and item:IsDescendantOf(character) then
							keep = true
							break
						end
					end
				end
				if not keep then table.insert(parts, item) end
			end
		end
		return parts
	end

	Commands.removeparts = function(rest)
		local keyword = string.match(rest or "", "^%s*(.-)%s*$")
		if keyword == "" then
			reply("usage: removeparts <name part>")
			return
		end
		local endpoint = find_f3x_endpoint()
		if not endpoint then
			reply("no F3X tool in Backpack or Character")
			return
		end
		local parts = find_parts_by_name(keyword)
		if #parts == 0 then
			reply("no parts named like " .. keyword)
			return
		end
		reply(("removing %d parts matching '%s'"):format(#parts, keyword))
		local failed = send_batches(endpoint, SyncAction.remove, parts)
		if #failed > 0 then
			failed = send_batches(endpoint, SyncAction.remove, failed)
		end
		reply(("removed %d parts%s"):format(#parts - #failed, #failed > 0 and (", " .. #failed .. " failed") or ""))
	end

	local function part_count_command()
		reply(("%d parts in the map"):format(#collect_map_parts()))
	end
	Commands.partcount = part_count_command
	Commands.countparts = part_count_command

	Commands.anchor = function(rest)
		local keyword = string.match(rest or "", "^%s*(.-)%s*$")
		local endpoint = find_f3x_endpoint()
		if not endpoint then
			reply("no F3X tool in Backpack or Character")
			return
		end
		local parts = find_parts_by_name(keyword)
		if #parts == 0 then
			reply("no matching parts")
			return
		end
		local items = {}
		for _, part in ipairs(parts) do
			table.insert(items, { Part = part, Anchored = true })
		end
		reply(("anchoring %d parts"):format(#items))
		local failed = send_batches(endpoint, SyncAction.anchor, items)
		if #failed > 0 then
			failed = send_batches(endpoint, SyncAction.anchor, failed)
		end
		reply(("anchored %d parts%s"):format(#items - #failed, #failed > 0 and (", " .. #failed .. " failed") or ""))
	end

	Commands.nocollide = function(rest)
		local keyword = string.match(rest or "", "^%s*(.-)%s*$")
		local endpoint = find_f3x_endpoint()
		if not endpoint then
			reply("no F3X tool in Backpack or Character")
			return
		end
		local parts = find_parts_by_name(keyword)
		if #parts == 0 then
			reply("no matching parts")
			return
		end
		local items = {}
		for _, part in ipairs(parts) do
			table.insert(items, { Part = part, CanCollide = false })
		end
		reply(("making %d parts walk-through"):format(#items))
		local failed = send_batches(endpoint, SyncAction.collision, items)
		if #failed > 0 then
			failed = send_batches(endpoint, SyncAction.collision, failed)
		end
		reply(("updated %d parts%s"):format(#items - #failed, #failed > 0 and (", " .. #failed .. " failed") or ""))
	end

	Commands.size = function(rest)
		local w, h = parse_resolution(rest, Canvas.w, Canvas.h)
		if not w then
			reply("usage: size 64x36 or size 64")
			return
		end
		if w < Limits.min_grid or h < Limits.min_grid or w > Limits.max_grid or h > Limits.max_grid or w * h > Limits.max_parts then
			reply(("sides %d-%d"):format(Limits.min_grid, Limits.max_grid))
			return
		end
		if w == Canvas.w and h == Canvas.h then
			reply(("canvas is already %dx%d"):format(w, h))
			return
		end
		local had_screen = Screen ~= nil
		if resize_canvas(w, h) then
			reply(("canvas is now %dx%d%s"):format(w, h, had_screen and ", use " .. Settings.prefix .. "load to redo the 3D screen" or ""))
		end
	end

	Commands.color = function(rest)
		local color = hex_to_color(string.match(rest, "^(%S+)") or "")
		if not color then
			reply("usage: color ff8800")
			return
		end
		set_color(color)
		reply("color set to " .. color_to_hex(color))
	end

	Commands.import = function(rest)
		local old_w, old_h = Canvas.w, Canvas.h
		local had_screen = Screen ~= nil
		local previous = Settings.match_ratio
		Settings.match_ratio = true
		local ok, err = pcall(Ops.import_image, rest)
		Settings.match_ratio = previous
		if not ok then error(err, 0) end
		local text = status_label.Text
		if (Canvas.w ~= old_w or Canvas.h ~= old_h) and had_screen then
			text = text .. ", use " .. Settings.prefix .. "load to rebuild the 3D screen"
		end
		reply(text)
	end

	Commands.save = function(rest)
		export_frames(rest ~= "" and rest or DEFAULT_FILE)
		reply(status_label.Text)
	end

	Commands.png = function(rest)
		export_png(rest ~= "" and rest or DEFAULT_PNG)
		reply(status_label.Text)
	end

	local function step_frame(offset)
		if #frames == 0 then
			reply("no saved images yet")
			return
		end
		load_frame(frame_index + offset)
		reply(("image %d / %d"):format(frame_index, #frames))
	end

	Commands.next = function()
		step_frame(1)
	end

	Commands.prev = function()
		step_frame(-1)
	end

	Commands.undo = function()
		undo(false)
		reply(status_label.Text)
	end

	Commands.redo = function()
		redo(false)
		reply(status_label.Text)
	end

	Commands.menu = function()
		main.Visible = not main.Visible
		reply(main.Visible and "window shown" or "window hidden")
	end

	local hex_value = {}
	for digit = 0, 9 do
		hex_value[48 + digit] = digit
	end
	for offset = 0, 5 do
		hex_value[97 + offset] = 10 + offset
		hex_value[65 + offset] = 10 + offset
	end
	local stream_layer = nil

	local function stream_apply(w, h, hex, follow)
		if Canvas.w ~= w or Canvas.h ~= h then
			if follow then return false end
			if w < Limits.min_grid or h < Limits.min_grid or w > Limits.max_grid or h > Limits.max_grid or w * h > Limits.max_parts then
				error("stream size " .. w .. "x" .. h .. " is outside the canvas limits", 0)
			end
			if not set_canvas(w, h) then error("canvas is busy", 0) end
			stream_layer = nil
			reply(("canvas set to %dx%d to match the stream, use %sload to build the 3D screen"):format(w, h, Settings.prefix))
		end
		local total = w * h
		if #hex < total * 6 then error("short frame", 0) end
		if not stream_layer or not table.find(Layers, stream_layer) then
			stream_layer = nil
			for _, layer in ipairs(Layers) do
				if layer.name == "Stream" then
					stream_layer = layer
				end
			end
		end
		if not stream_layer then
			stream_layer = new_layer("Stream", total)
			if not Ops.insert_layer(stream_layer) then
				stream_layer = nil
				error("layer limit reached", 0)
			end
		end
		local rgb, alpha = stream_layer.rgb, stream_layer.alpha
		local byte = string.byte
		for i = 1, total do
			local a, b, c, d, e, f = byte(hex, i * 6 - 5, i * 6)
			local red = hex_value[a] * 16 + hex_value[b]
			local green = hex_value[c] * 16 + hex_value[d]
			local blue = hex_value[e] * 16 + hex_value[f]
			local value = red * 65536 + green * 256 + blue
			local old = rgb[i]
			if alpha[i] ~= 255 or math.abs(old // 65536 - red) + math.abs((old // 256) % 256 - green) + math.abs(old % 256 - blue) > Settings.stream_threshold then
				rgb[i] = value
				alpha[i] = 255
				touched[i] = true
			end
		end
		flush_touched()
		return true
	end

	local function stream_loop(base, token)
		local since, applied, waiting = 0, 0, false
		local window_start = os.clock()
		local follow, mismatches = false, 0
		local last_w, last_h, had_screen = Canvas.w, Canvas.h, Screen ~= nil
		local rebuild = false
		while stream_token == token do
			if Canvas.w ~= last_w or Canvas.h ~= last_h then
				since = 0
				rebuild = rebuild or had_screen
			end
			if rebuild and not building then
				rebuild = false
				task.spawn(build_screen)
			end
			last_w, last_h, had_screen = Canvas.w, Canvas.h, Screen ~= nil or building
			local url = base .. "/frame?since=" .. since
			if follow then
				url = url .. "&w=" .. Canvas.w .. "&h=" .. Canvas.h
			end
			local requested_at = os.clock()
			local ok, body = pcall(http_get, url)
			if not ok then
				if string.match(base, "^https://%d+%.%d+%.%d+%.%d+") or string.match(base, "^https://localhost") then
					base = "http://" .. string.sub(base, 9)
					Settings.stream_url = base
					if Ops.stream_box then Ops.stream_box.Text = base end
					save_config()
					reply("stream: switched to " .. base .. ", retrying")
				elseif string.match(base, "^http://(127%.0%.0%.1|localhost):") then
					base = string.gsub(base, "^http://[^/:]+", "http://" .. LAN_HOST)
					Settings.stream_url = base
					if Ops.stream_box then Ops.stream_box.Text = base end
					save_config()
					reply("stream: retrying at " .. base)
				elseif not waiting then
					waiting = true
					reply("stream: cannot reach " .. base .. ", retrying")
				end
				task.wait(1)
			elseif string.sub(body, 1, 4) ~= "same" then
				waiting = false
				local newline = string.find(body, "\n", 1, true)
				local counter, w, h = string.match(string.sub(body, 1, (newline or 1) - 1), "^(%d+) (%d+) (%d+)$")
				if not newline or not counter then
					reply("stream: unexpected reply, is that the screenshare server?")
					stream_token += 1
					return
				end
				if stream_token ~= token then return end
				local ok_apply, applied_frame = pcall(stream_apply, tonumber(w), tonumber(h), string.sub(body, newline + 1), follow)
				if not ok_apply then
					local err = applied_frame
					local message = string.gsub(tostring(err), "^.-:%d+: ", "")
					reply("stream stopped: " .. message)
					stream_token += 1
					return
				end
				if applied_frame then
					follow, mismatches = true, 0
					since = tonumber(counter)
					applied += 1
				else
					since = 0
					mismatches += 1
					if mismatches == 5 then
						reply("stream: the server ignores the canvas size, update screenshare_server.py")
					end
				end
				local now = os.clock()
				if now - window_start >= 2 then
					set_status(("streaming %dx%d, %.1f frames/s"):format(Canvas.w, Canvas.h, applied / (now - window_start)))
					applied, window_start = 0, now
				end
			end
			task.wait(math.max(0, 1 / Settings.stream_fps - (os.clock() - requested_at)))
		end
	end

	function Ops.stream_start(argument)
		argument = string.gsub(argument or "", "^%s+", "")
		argument = string.gsub(argument, "%s+$", "")
		local base
		if argument == "" then
			base = Settings.stream_url
		elseif string.match(argument, "^%d+$") then
			local host = string.match(Settings.stream_url, "^(https?://[^/:]+)") or ("http://" .. LAN_HOST)
			if host == "http://127.0.0.1" or host == "http://localhost" then host = "http://" .. LAN_HOST end
			base = host .. ":" .. argument
		elseif string.match(argument, "^[%w%.%-]+:%d+$") then
			base = "http://" .. argument
		elseif string.match(argument, "^https?://") then
			base = string.gsub(argument, "/+$", "")
		else
			reply("use a port or an address like http://192.168.1.20:8765")
			return
		end
		Settings.stream_url = base
		if Ops.stream_box then Ops.stream_box.Text = base end
		save_config()
		stream_token += 1
		local token = stream_token
		reply("streaming from " .. base)
		stream_loop(base, token)
	end

	function Ops.stream_stop()
		stream_token += 1
		reply("stream stopped")
	end

	Commands.stream = function(rest)
		local action, argument = string.match(rest, "^(%S*)%s*(.-)%s*$")
		action = string.lower(action)
		if action == "stop" then
			Ops.stream_stop()
		elseif action == "start" then
			Ops.stream_start(argument)
		elseif action == "skip" then
			local amount = tonumber(argument)
			if not amount then
				reply("stream skip is " .. Settings.stream_threshold .. ", use stream skip 0 to 80")
				return
			end
			Settings.stream_threshold = math.clamp(math.floor(amount + 0.5), 0, 80)
			reply("stream skip set to " .. Settings.stream_threshold)
		elseif action == "fps" then
			local fps = tonumber(argument)
			if not fps then
				reply("stream fps is " .. Settings.stream_fps .. ", use stream fps 1 to 30")
				return
			end
			Settings.stream_fps = math.clamp(math.floor(fps + 0.5), 1, 30)
			if boxes.stream_fps then boxes.stream_fps.Text = tostring(Settings.stream_fps) end
			save_config()
			reply("stream fps set to " .. Settings.stream_fps)
		else
			reply("usage: stream start [port or url], stream stop, stream fps <1-30>")
		end
	end

	Commands.bright = function(rest)
		local amount = tonumber(rest)
		if not amount then
			reply("brightness is " .. Settings.brightness .. ", use bright 0 to 150")
			return
		end
		Settings.brightness = math.clamp(math.floor(amount + 0.5), 0, 150)
		if boxes.brightness then boxes.brightness.Text = tostring(Settings.brightness) end
		Ops.apply_brightness()
		reply("brightness set to " .. Settings.brightness)
	end

	Commands.neon = function(rest)
		local word = string.lower(rest)
		if word == "on" then
			Settings.neon = true
		elseif word == "off" then
			Settings.neon = false
		else
			reply("use neon on or neon off")
			return
		end
		if Ops.refresh_neon then Ops.refresh_neon() end
		Ops.apply_neon()
		reply("neon " .. word)
	end

	local function is_crash_part(item)
		local ok, size = pcall(function() return item.Size end)
		if not ok or not size then return false end
		local volume = size.X * size.Y * size.Z
		return volume > 250000000 or (size.X == size.Y and size.Y == size.Z and size.X > 500)
	end

	local function is_crash_effect(item)
		local class = item.ClassName
		if class == "ParticleEmitter" then
			local ok, bad = pcall(function()
				return item.Rate > 1500 or item.Lifetime.Max > 30 or item.Speed.Max > 300 or item.Size.Max > 80 or item.Transparency.Max == 0 and item.Rate > 800
			end)
			return ok and bad
		elseif class == "Beam" then
			local ok, bad = pcall(function()
				return item.Width0 > 100 or item.Width1 > 100 or item.Segments > 500 or math.abs(item.CurveSize0) > 200 or math.abs(item.CurveSize1) > 200
			end)
			return ok and bad
		elseif class == "Trail" then
			local ok, bad = pcall(function()
				return item.Lifetime.Max > 30 or item.WidthScale.Max > 60
			end)
			return ok and bad
		elseif class == "Fire" or class == "Smoke" then
			local ok, bad = pcall(function()
				return item.Size > 60
			end)
			return ok and bad
		elseif class == "Sparkles" then
			local ok, bad = pcall(function()
				return item.Count > 200
			end)
			return ok and bad
		end
		return false
	end

	local function anticrash_scan()
		if not Settings.anticrash or building then return 0 end
		local removed = 0
		local my_character = player.Character
		local screen = Screen
		for _, item in ipairs(workspace:GetDescendants()) do
			if item:IsA("BasePart") then
				local skip = screen ~= nil and (item == screen.back or screen.index_of[item] ~= nil)
				if not skip and item.Parent ~= nil and not (my_character and item:IsDescendantOf(my_character)) then
					if is_crash_part(item) then
						local ok = pcall(function() item:Destroy() end)
						if ok then removed += 1 end
					end
				end
			elseif not (my_character and item:IsDescendantOf(my_character)) then
				if is_crash_effect(item) then
					local ok = pcall(function() item:Destroy() end)
					if ok then removed += 1 end
				end
			end
		end
		return removed
	end

	task.spawn(function()
		local my_token = update_token
		while update_token == my_token do
			task.wait(0.75)
			local ok, removed = pcall(anticrash_scan)
			if ok and removed and removed > 0 then
				set_status(("anti crash removed %d bad objects"):format(removed))
			end
		end
	end)

	Commands.anticrash = function(rest)
		local word = string.lower(string.match(rest or "", "^%s*(%a*)"))
		if word == "on" then
			Settings.anticrash = true
		elseif word == "off" then
			Settings.anticrash = false
		else
			Settings.anticrash = not Settings.anticrash
		end
		reply("anti crash " .. (Settings.anticrash and "on" or "off"))
	end

	local last_text, last_time = nil, 0
	local function on_chat(message)
		if type(message) ~= "string" then return end
		local prefix = Settings.prefix
		if string.sub(message, 1, #prefix) ~= prefix then return end
		local name, rest = string.match(string.sub(message, #prefix + 1), "^(%a+)%s*(.-)%s*$")
		if not name then return end
		local now = os.clock()
		if message == last_text and now - last_time < 0.5 then return end
		last_text, last_time = message, now
		local handler = Commands[string.lower(name)]
		if not handler then
			reply("unknown command, try " .. prefix .. "help")
			return
		end
		task.spawn(function()
			local ok, err = pcall(handler, rest)
			if not ok then
				reply("command failed: " .. string.gsub(tostring(err), "^.-:%d+: ", ""))
			end
		end)
	end

	pcall(function()
		table.insert(connections, player.Chatted:Connect(on_chat))
	end)
	pcall(function()
		if TextChatService.ChatVersion == Enum.ChatVersion.TextChatService then
			table.insert(connections, TextChatService.MessageReceived:Connect(function(message)
				local source = message.TextSource
				if source and source.UserId == player.UserId then
					on_chat(message.Text)
				end
			end))
		end
	end)
	print(("[screen] chat commands start with %s, try %shelp"):format(Settings.prefix, Settings.prefix))

	task.spawn(function()
		task.wait(3)
		if load_map_backup() then return end
		local parts = collect_map_parts()
		if #parts == 0 then return end
		save_map_backup(snapshot_map(parts))
		print(("[screen] map backup saved: %d parts, use %srevert to restore it"):format(#parts, Settings.prefix))
	end)

	update_token += 1
	local my_update_token = update_token
	task.spawn(function()
		task.wait(3)
		while update_token == my_update_token do
			local ok, body = pcall(http_get, UPDATE_URL)
			if ok and type(body) == "string" then
				local remote_id = string.match(body, 'local BUILD_ID = "([^"]+)"')
				if remote_id and remote_id ~= BUILD_ID then
					local loader = loadstring or load
					local compiled, chunk = pcall(loader, body, "=pixel_screen_update")
					if compiled and type(chunk) == "function" then
						reply("new update " .. remote_id .. " found, reloading")
						local previous = env.__f3x_pixel_screen
						update_token += 1
						env.__f3x_pixel_screen = nil
						if previous then pcall(previous) end
						local ran, err = pcall(chunk)
						if not ran then
							reply("update failed: " .. tostring(err))
						end
						return
					end
				end
			end
			task.wait(20)
		end
	end)
end

table.insert(connections, UserInputService.InputBegan:Connect(function(input, processed)
	if processed then return end
	local kind = input.UserInputType
	if kind == Enum.UserInputType.Keyboard then
		local key = input.KeyCode
		local ctrl = UserInputService:IsKeyDown(Enum.KeyCode.LeftControl) or UserInputService:IsKeyDown(Enum.KeyCode.RightControl)
		if key == MENU_KEY then
			main.Visible = not main.Visible
		elseif ctrl and main.Visible then
			local shift = UserInputService:IsKeyDown(Enum.KeyCode.LeftShift) or UserInputService:IsKeyDown(Enum.KeyCode.RightShift)
			if key == Enum.KeyCode.Z then
				if shift then redo(false) else undo(false) end
			elseif key == Enum.KeyCode.Y then
				redo(false)
			elseif key == Enum.KeyCode.C then
				Ops.copy(false)
			elseif key == Enum.KeyCode.X then
				Ops.copy(true)
			elseif key == Enum.KeyCode.V then
				Ops.paste()
			elseif key == Enum.KeyCode.A then
				Ops.select_all()
			end
		elseif key == Enum.KeyCode.Delete and main.Visible then
			Ops.delete()
		end
	elseif world_draw and Screen and kind == Enum.UserInputType.MouseButton1 then
		local x, y = sample_world_cell()
		if x then
			drawing = begin_stroke(x, y)
			drawing_source = "world"
		end
	end
end))

table.insert(connections, UserInputService.InputEnded:Connect(function(input)
	local kind = input.UserInputType
	if kind == Enum.UserInputType.MouseButton1 or kind == Enum.UserInputType.Touch then
		finish_stroke()
	end
end))

local function shutdown()
	update_token += 1
	autoplay_token += 1
	stream_token += 1
	for _, connection in ipairs(connections) do
		connection:Disconnect()
	end
	gui:Destroy()
	destroy_screen()
	env.__f3x_pixel_screen = nil
end
env.__f3x_pixel_screen = shutdown
