"""Exact signed-support search for |G| <= 256 and <= 128 sign classes using CUDA.

Checks a ladder of implications in one pass. No assumed small-k combinatorial bounds.
See solution.md for the minimal-counterexample justification and memory limits.
"""
if not __debug__:
    raise RuntimeError("assertions required")

import os
import argparse
import ctypes as C
import json
import math
from pathlib import Path
import struct
import time
from explore import groups, group_tables, recover, verify

ROOT = Path(__file__).resolve().parent
os.environ['CUDA_CACHE_DISABLE'] = '1'
os.environ['TMP'] = os.environ['TEMP'] = str(ROOT)
P, I, Q = C.c_void_p, C.c_uint, C.c_ulonglong
MiB = 1 << 20


def check(code):
    if code:
        raise RuntimeError(f'Driver or compiler API returned {code}')


def compile_kernel(wide, echelon):
    bindir = Path(os.environ['CUDA_PATH']) / 'bin'
    with os.add_dll_directory(str(bindir)):
        nv = C.WinDLL(str(bindir / 'nvrtc64_120_0.dll'))
        src = (ROOT / 'expand.cu').read_bytes()
        prog = P()
        check(nv.nvrtcCreateProgram(C.byref(prog), src, b'expand.cu', 0, None, None))
        options = [b'--gpu-architecture=sm_120', b'--std=c++17']
        if wide:
            options.append(b'-DWIDE')
        if echelon:
            options.append(b'-DECHELON')
        flags = (C.c_char_p*len(options))(*options)
        err = nv.nvrtcCompileProgram(prog, len(flags), flags)
        size = C.c_size_t()
        check(nv.nvrtcGetProgramLogSize(prog, C.byref(size)))
        log = C.create_string_buffer(size.value)
        check(nv.nvrtcGetProgramLog(prog, log))
        if log.value:
            print(log.value.decode(errors='replace'))
        check(err)
        check(nv.nvrtcGetCUBINSize(prog, C.byref(size)))
        binary = C.create_string_buffer(size.value)
        check(nv.nvrtcGetCUBIN(prog, binary))
        check(nv.nvrtcDestroyProgram(C.byref(prog)))
        return binary


class GPU:
    def __init__(self, wide=False, echelon=False):
        self.width, self.echelon = (32 if wide else 24), echelon
        binary = compile_kernel(wide, echelon)
        dll = self.dll = C.WinDLL('nvcuda.dll')
        check(dll.cuInit(0))
        self.ctx = P()
        # Blocking synchronization avoids using a CPU core while waiting.
        check(dll.cuCtxCreate_v2(C.byref(self.ctx), 4, 0))
        self.module, self.func = P(), P()
        check(dll.cuModuleLoadData(C.byref(self.module), binary))
        check(dll.cuModuleGetFunction(C.byref(self.func), self.module, b'expand'))
        self.allocated = 0
        self.pool = self.alloc(768*MiB)
        self.allow = self.alloc(24*MiB)
        self.moves = self.alloc(2*MiB)
        self.offset = self.alloc(2048 if echelon else 1024)
        self.stats = self.alloc(32)

    def alloc(self, size):
        self.allocated += size
        assert self.allocated < 800*MiB
        ptr = Q()
        check(self.dll.cuMemAlloc_v2(C.byref(ptr), Q(size)))
        return ptr.value

    def upload(self, ptr, raw):
        if raw:
            check(self.dll.cuMemcpyHtoD_v2(Q(ptr), bytes(raw), Q(len(raw))))

    def expand(self, start, size, out, cap, cyclic, depth, test, cutoff, need):
        check(self.dll.cuMemsetD8_v2(Q(self.stats), 0, Q(32)))
        params = [Q(start), I(size), Q(out), I(cap), Q(self.stats), Q(self.allow),
                  Q(self.moves), Q(self.offset), I(cyclic), I(depth), I(test),
                  C.c_int(cutoff), I(need)]
        pack = (P*len(params))(*(C.addressof(x) for x in params))
        check(self.dll.cuLaunchKernel(self.func, (size+127)//128, 1, 1, 128, 1, 1, 0,
                                      None, pack, None))
        buf = C.create_string_buffer(32)
        check(self.dll.cuMemcpyDtoH_v2(buf, Q(self.stats), Q(32)))
        return struct.unpack('<IIQQQ', buf.raw)

    def close(self):
        check(self.dll.cuCtxDestroy_v2(self.ctx))


def prepare(factors, reverse=False, width=24, echelon=False):
    n = math.prod(factors)
    assert 3 <= n <= 8*width
    plus, neg = group_tables(factors)
    order = []
    for x in range(n):
        y, j = x, 1
        while y:
            y, j = plus[x][y], j+1
        order.append(j)
    reps = sorted((x for x in range(1, n) if x <= neg[x]),
                  key=lambda x: (-order[x], -x if reverse else x))
    m = len(reps)
    assert m <= 128
    label = {y: i for i, x in enumerate(reps) for y in (x, neg[x])}
    # Construct invertible elementary changes of coordinates.
    perms = []
    for i, a in enumerate(factors):
        u = math.prod(factors[:i])
        for t in range(2, a):
            if math.gcd(t, a) == 1:
                perms.append([label[x + ((t*(x//u)) % a - (x//u)%a)*u] for x in reps])
        for j, b in enumerate(factors):
            if i == j:
                continue
            v = math.prod(factors[:j])
            t = a//math.gcd(a, b)
            perms.append([label[x + (((x//u) + t*((x//v)%b)) % a - (x//u)%a)*u]
                          for x in reps])
    perms = set(map(tuple, perms))
    assert all(sorted(h) == list(range(m)) for h in perms)
    # Orbit minima of singletons and unordered pairs by graph traversal.
    least = [[None]*m for _ in range(m)]
    anchors = []
    for i in range(m):
        for j in range(i, m):
            if least[i][j] is not None:
                continue
            least[i][j] = least[j][i] = (i, j)
            orbit = [(i, j)]
            for a, b in orbit:
                for perm in perms:
                    x, y = perm[a], perm[b]
                    if least[x][y] is None:
                        least[x][y] = least[y][x] = (i, j)
                        orbit.append((x, y))
            if i < j and least[i][i] == (i, i):
                anchors.append((i, j))
    nodes, masks = bytearray(), bytearray()
    # Optional canonical basis on the leading elementary abelian direct factor.
    # Among sorted images of a subset, the first vector outside the old span
    # must be the next coordinate vector. A change of basis can force this
    # while fixing all earlier vectors. Only valid with ascending ID tie breaks.
    prime, proj_mod = 1, 1
    if echelon:
        assert not reverse
        a = factors[0]
        if all(a%q for q in range(2,math.isqrt(a)+1)):
            prime, proj_mod = a, a**factors.count(a)
    for i, j in anchors:
        pair = (i, j)
        cand = sum(1 << x for x in range(j+1, m)
                   if least[i][x] >= pair and least[j][x] >= pair)
        if not cand:
            continue
        a, b = reps[i], reps[j]
        span=1
        if a%proj_mod > span:
            continue
        if a%proj_mod == span:
            span *= prime
        if b%proj_mod > span:
            continue
        if b%proj_mod == span:
            span *= prime
        s = 1 | (1 << a) | (1 << b) | (1 << plus[a][b])
        assert s.bit_count() == 4
        nodes += (s.to_bytes(width, 'little')*2 + cand.to_bytes(16, 'little') +
                  ((1 << i) | (1 << j)).to_bytes(16, 'little') +
                  struct.pack('<Q', len(masks)//16 + ((span<<32) if echelon else 0)))
        for x in range(m):
            ok = sum(1 << y for y in range(x+1, m) if least[x][y] >= pair)
            masks += ok.to_bytes(16, 'little')
    shifts, offs = bytearray(), []
    if len(factors)==1:
        offs = reps
        shifts += ((1 << n)-1).to_bytes(width, 'little') + bytes(8)
    else:
        for x in reps:
            offs.append(len(shifts)//(width+8))
            kinds = {}
            for y, z in enumerate(plus[x]):
                kinds[z-y] = kinds.get(z-y, 0) | (1 << y)
            for delta, mask in kinds.items():
                shifts += mask.to_bytes(width, 'little') + struct.pack('<ii', delta, 0)
        offs.append(len(shifts)//(width+8))
    if echelon:
        offs += [0]*(256-len(offs))
        offs += [x%proj_mod for x in reps]
        offs += [0]*(400-len(offs))+[prime]
    return (reps, plus, neg, nodes, masks, shifts, struct.pack(f'<{len(offs)}i', *offs))


def lower_ladder(n, d):
    # Hypotheses to be verified, NOT premises. f(k) counts nonempty subset sums.
    f = [0] + [k*k//2 + int(k not in (4, 7)) for k in range(1, d)]
    f.append(n)
    return f


def prove(gpu, factors, d, reverse=False, f=None):
    n = math.prod(factors)
    NODE = 2*gpu.width+40
    reps, plus, neg, nodes, masks, moves, offsets = prepare(factors, reverse, gpu.width, gpu.echelon)
    if f is None:
        f = lower_ladder(n, d)
    assert d>=3 and f[:3]==[0, 1, 3] and len(f)==d+1 and f[-1]==n
    assert len(masks)<=24*MiB and len(moves)<=2*MiB and len(offsets)<=(2048 if gpu.echelon else 1024)
    assert len(nodes)%NODE==0
    cap = (768*MiB)//(NODE*(d-1))
    assert len(nodes)//NODE <= cap
    gpu.upload(gpu.pool, nodes)
    gpu.upload(gpu.allow, masks)
    gpu.upload(gpu.moves, moves)
    gpu.upload(gpu.offset, offsets)
    # At depth r a minimal violation of size j>r needs count <= f(j) - f(j-r).
    cutoffs = [max((f[j]-f[j-r] for j in range(r+1, d+1)), default=-1)
               for r in range(d+1)]
    counts = [0]*(d+1)
    counts[2] = len(nodes)//NODE
    trials = [0]*(d+1)
    batches = [cap]*(d+1)
    def walk(r, start, size):
        target = gpu.pool + (r-2)*cap*NODE
        while size:
            take = min(size, batches[r])
            out, bad, lo, hi, tried = gpu.expand(start, take, target, cap,
                n if len(factors)==1 else 0, r, f[r], cutoffs[r], 1)
            if bad:
                picked = lo + (hi << 64)
                A = recover([x for i, x in enumerate(reps) if picked >> i & 1], plus, neg)
                verify(factors, A)
                support = {0}
                for x in A:
                    support |= {plus[x][y] for y in support}
                assert len(A)==bad==r and len(support)<=f[r]
                return {'size': r, 'nonempty_sums': len(support)-1, 'witness': A}
            if out > cap:  # discard partial output and rerun this interval in smaller batches
                assert take>1
                batches[r] = max(1, take*cap*7//(out*8))
                continue
            if out:
                assert r<d
                counts[r] += out
                if take==batches[r] and out < cap//2:
                    batches[r] = min(cap, max(take+1, take*cap*3//(out*4)))
                failed = walk(r+1, target, out)
                if failed:
                    return failed
            trials[r] += tried
            size -= take
            start += take*NODE
        return None
    bad = walk(3, gpu.pool, counts[2])
    return dict(factors=list(factors), order=n, target=d, bounds=f, bad=bad, counts=counts, trials=trials)


def target(n):
    t = 1+math.isqrt(2*n-1)
    exceptional = any(25*s*(s+1)==2*n for s in range(1, t))
    return t-int(n%2 and not exceptional and t*(t-1)//2>n+1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--first', type=int, default=129)
    parser.add_argument('--last', type=int, default=160)
    parser.add_argument('--out', type=Path, default=Path('gpu.jsonl'))
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--reverse', action='store_true')
    parser.add_argument('--wide', action='store_true')
    parser.add_argument('--echelon', action='store_true')
    parser.add_argument('--crosscheck', action='store_true')
    parser.add_argument('--only', type=int, nargs='+')
    args = parser.parse_args()
    assert __debug__
    todo = [tuple(args.only)] if args.only else [
        g for n in range(args.first, args.last+1) for g in groups(n)]
    if args.resume:
        done = {tuple(json.loads(s)['factors']) for s in args.out.read_text().splitlines()}
        todo = [g for g in todo if g not in done]
    if args.crosscheck:
        table = {tuple(r['factors']): r['maximum'] for r in
                 map(json.loads, (ROOT/'census.jsonl').read_text().splitlines())}
    gpu = GPU(args.wide or any(math.prod(g)>192 for g in todo), args.echelon)
    print('CUDA device buffers:', gpu.allocated, 'bytes', flush=True)
    try:
        with args.out.open('a' if args.resume else 'w', encoding='ascii') as out:
            for g in todo:
                n = math.prod(g)
                assert n>=6
                d = table[g]+1 if args.crosscheck else target(n)
                t0 = time.monotonic()
                result = prove(gpu, g, d, args.reverse)
                if args.crosscheck and d>=4:
                    lower = prove(gpu, g, d-1, not args.reverse and not args.echelon)
                    assert lower['bad'] and lower['bad']['size']==d-1, lower
                    result['lower'] = lower['bad']['witness']
                print(g, d, sum(result['trials']), round(time.monotonic()-t0, 3),
                      result['bad'] or 'PASS', flush=True)
                print(json.dumps(result, separators=(',', ':')), file=out, flush=True)
                if result['bad']:
                    raise RuntimeError('Inspect and verify the reported example before proceeding')
    finally:
        gpu.close()


if __name__=='__main__':
    main()
