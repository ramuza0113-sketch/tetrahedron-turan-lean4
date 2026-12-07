#!/usr/bin/env python3
"""
Standalone Zero-Float 128-Bit Integer Verifier for all 4 Certified Stages of pi(K_4^(3)).

  - Reconstructs all 964 canonical 6-vertex K_4^(3)-free hypergraphs, all 32 PSD flag blocks,
    all 63 1-rooted 5-flags F^1_5, and the 40-row integer kernel matrix K_{5,Z} from first principles
    using ONLY exact integer & rational arithmetic (zero floating-point operations anywhere!).
  - Compiles `exact128_kernel.cpp` natively (`g++/clang++` on Linux/macOS, `cl.exe` on Windows).
  - Scans all 13,051,375 admissible 7-vertex K_4^(3)-free extensions in 128-bit integer arithmetic
    for Stages 1..4, independently cross-checks each stage's maximizing 7-graph in pure-Python
    arbitrary-precision integers, verifies bootstrap interval soundness B^(k-1) <= B_hi^(k),
    and asserts bit-for-bit equality against `verified_records_master.json`!
"""
from __future__ import annotations
import ctypes
from fractions import Fraction
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = ROOT / "certificates"
VER_DIR = ROOT / "verifier"
MASTER_JSON = ROOT / "verified_records_master.json"


def triples(n: int) -> list[tuple[int, int, int]]:
    return list(itertools.combinations(range(n), 3))


def edge_index(n: int) -> dict[tuple[int, int, int], int]:
    return {e: i for i, e in enumerate(triples(n))}


def k4_masks(n: int) -> list[int]:
    ix = edge_index(n)
    out = []
    for q in itertools.combinations(range(n), 4):
        m = 0
        for e in itertools.combinations(q, 3):
            m |= 1 << ix[e]
        out.append(m)
    return out


def is_k4free(mask: int, k4s: list[int]) -> bool:
    return all((mask & f) != f for f in k4s)


def perm_edge_map(n: int, perm: tuple[int, ...], t_n, ix_n) -> list[int]:
    return [ix_n[tuple(sorted((perm[a], perm[b], perm[c])))] for a, b, c in t_n]


def permute_mask_map(mask: int, mp: list[int]) -> int:
    out = 0
    mm = mask
    while mm:
        lb = mm & -mm
        out |= 1 << mp[lb.bit_length() - 1]
        mm ^= lb
    return out


def build_unlabeled_reps(s: int) -> list[int]:
    if s < 3:
        return [0]
    t_s, ix_s = triples(s), edge_index(s)
    k4s = k4_masks(s)
    maps = [perm_edge_map(s, p, t_s, ix_s) for p in itertools.permutations(range(s))]
    seen = bytearray(1 << math.comb(s, 3))
    reps = []
    for mask in range(1 << math.comb(s, 3)):
        if seen[mask] or not is_k4free(mask, k4s):
            continue
        mn = mask
        for mp in maps:
            z = permute_mask_map(mask, mp)
            seen[z] = 1
            if z < mn:
                mn = z
        reps.append(mn)
    return sorted(reps)


def build_rooted_canon(l: int, s: int) -> np.ndarray:
    m = math.comb(l, 3)
    t_l, ix_l = triples(l), edge_index(l)
    maps = [perm_edge_map(l, tuple(range(s)) + pf, t_l, ix_l)
            for pf in itertools.permutations(range(s, l))]
    tab = np.empty(1 << m, dtype=np.int32)
    for mask in range(1 << m):
        tab[mask] = min(permute_mask_map(mask, mp) for mp in maps)
    return tab


def flags_for_type(s: int, l: int, sigma: int, ctab: np.ndarray) -> list[int]:
    ix_l = edge_index(l)
    t_s = triples(s)
    k4s = k4_masks(l)
    out = set()
    for mask in range(1 << math.comb(l, 3)):
        if not is_k4free(mask, k4s):
            continue
        if all(((mask >> ix_l[e]) & 1) == ((sigma >> i) & 1) for i, e in enumerate(t_s)):
            out.add(int(ctab[mask]))
    return sorted(out)


def induced_mask(mask: int, n: int, verts: tuple[int, ...], t_sub, ix_n) -> int:
    out = 0
    for i, (a, b, c) in enumerate(t_sub):
        e = tuple(sorted((verts[a], verts[b], verts[c])))
        if (mask >> ix_n[e]) & 1:
            out |= 1 << i
    return out


def build_order6_selected_blocks(reps6: list[int]) -> list[np.ndarray]:
    """Rebuilds exact integer counts (scaled to denominator 720) for the 6 selected Order-6 blocks."""
    # All 9 Order-6 blocks in (s, sigma) order: s=0(1), s=1(1), s=2(1), s=3(2), s=4(4); leg_idx = [0, 2, 5, 6, 7, 8]!
    ix6 = edge_index(6)
    specs = []
    for s in range(0, 5):
        l = (6 + s) // 2
        r = l - s
        if 2 * r > 6 - s:
            continue
        for sig in build_unlabeled_reps(s):
            specs.append((s, l, r, sig))
    leg_idx = [0, 2, 5, 6, 7, 8]
    ctabs = {}
    out_blocks = []
    for idx in leg_idx:
        s, l, r, sig = specs[idx]
        if (l, s) not in ctabs:
            ctabs[(l, s)] = build_rooted_canon(l, s)
        ctab = ctabs[(l, s)]
        fls = flags_for_type(s, l, sig, ctab)
        d = len(fls)
        fmap = {f: i for i, f in enumerate(fls)}
        t_s, t_l = triples(s), triples(l)
        falling = 1
        for k in range(s):
            falling *= (6 - k)
        denom = falling * math.comb(6 - s, r) * math.comb(6 - s - r, r)
        assert 720 % denom == 0
        mult = 720 // denom
        roots = list(itertools.permutations(range(6), s)) if s else [()]
        counts = np.zeros((len(reps6), d, d), dtype=np.int64)
        for hi, H in enumerate(reps6):
            for root in roots:
                if s and induced_mask(H, 6, root, t_s, ix6) != sig:
                    continue
                rem = tuple(v for v in range(6) if v not in root)
                for U in itertools.combinations(rem, r):
                    rest2 = tuple(v for v in rem if v not in U)
                    i_f = fmap[int(ctab[induced_mask(H, 6, tuple(root) + U, t_l, ix6)])]
                    for V in itertools.combinations(rest2, r):
                        j_f = fmap[int(ctab[induced_mask(H, 6, tuple(root) + V, t_l, ix6)])]
                        counts[hi, i_f, j_f] += mult
        out_blocks.append(counts)
    return out_blocks


def stat_numerators6(reps6: list[int]) -> np.ndarray:
    ix6 = edge_index(6)
    out = []
    for mask in reps6:
        n1 = n2 = 0
        for root in range(6):
            rem = [v for v in range(6) if v != root]
            for a in range(5):
                for b in range(a + 1, 5):
                    u, v = rem[a], rem[b]
                    if not ((mask >> ix6[tuple(sorted((root, u, v)))]) & 1):
                        continue
                    rest = [z for z in rem if z not in (u, v)]
                    if (mask >> ix6[tuple(sorted(rest))]) & 1:
                        n1 += 1
                    for i in range(3):
                        for j in range(i + 1, 3):
                            if (mask >> ix6[tuple(sorted((root, rest[i], rest[j])))]) & 1:
                                n2 += 1
        out.append(3 * n1 - n2)
    return np.asarray(out, dtype=np.int64)


def compile_kernel() -> Path:
    src = VER_DIR / "exact128_kernel.cpp"
    ext = ".dll" if os.name == "nt" else ".so"
    lib_path = VER_DIR / f"_exact128_kernel{ext}"
    if lib_path.exists() and lib_path.stat().st_mtime >= src.stat().st_mtime:
        return lib_path
    if os.name == "nt":
        vcvars_candidates = [
            r"C:\Program Files (x86)\Microsoft Visual Studio\18\BuildTools\VC\Auxiliary\Build\vcvars64.bat",
            r"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat",
            r"C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat",
            r"C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat",
        ]
        gpp = shutil.which("g++") or shutil.which("clang++")
        vcvars = next((p for p in vcvars_candidates if Path(p).exists()), None)
        if vcvars:
            cmd = f'"{vcvars}" && cl /O2 /EHsc /std:c++17 /LD "{src}" /Fe:"{lib_path}"'
            subprocess.run(cmd, shell=True, check=True)
        elif gpp:
            subprocess.run([gpp, "-O3", "-std=c++17", "-shared", str(src), "-o", str(lib_path)], check=True)
        else:
            raise RuntimeError("No C++17 compiler (MSVC cl.exe or g++) found on Windows.")
    else:
        cxx = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++") or "c++"
        subprocess.run([cxx, "-O3", "-std=c++17", "-pthread", "-shared", "-fPIC", str(src), "-o", str(lib_path)], check=True)
    return lib_path


def split_signed_128(val: int) -> tuple[int, int]:
    # Enforce <= 2^120 so 7 * |six128[h]| + |D_B * z7| < 7 * 2^120 + 2^98 < 2^123 << 2^127 - 1!
    if not (-(1 << 120) <= val <= (1 << 120)):
        raise OverflowError(f"six128 entry {val} exceeds 2^120 7-deletion headroom bound")
    u = val & ((1 << 128) - 1)
    lo = u & ((1 << 64) - 1)
    hi_u = (u >> 64) & ((1 << 64) - 1)
    hi = hi_u - (1 << 64) if hi_u >= (1 << 63) else hi_u
    assert (hi << 64) + lo == val
    return hi, lo


def main():
    t_start = time.time()
    print("1. Rebuilding Order-6 / Order-7 combinatorial flag tables from first principles (zero floats)...", flush=True)
    reps6 = build_unlabeled_reps(6)
    assert len(reps6) == 964
    N6_blocks = build_order6_selected_blocks(reps6)
    edge_cnt6 = np.array([h.bit_count() for h in reps6], dtype=np.int64)
    stat_cnt6 = stat_numerators6(reps6)

    t4, t5, t6, t7 = triples(4), triples(5), triples(6), triples(7)
    ix6, ix7 = edge_index(6), edge_index(7)
    reps6_arr = np.array(reps6, dtype=np.uint64)
    bits6 = [((reps6_arr >> i) & 1).astype(np.int64) for i in range(20)]
    disj6 = [(i, j) for i, e1 in enumerate(t6) for j, e2 in enumerate(t6) if i < j and len(set(e1) & set(e2)) == 0]
    disj_cnt6 = sum(bits6[i] * bits6[j] for i, j in disj6)

    ctab40 = build_rooted_canon(4, 0); flags40 = flags_for_type(0, 4, 0, ctab40)
    f40_lut16 = np.array([{f: i for i, f in enumerate(flags40)}.get(int(ctab40[m]), -1) for m in range(16)], dtype=np.int16)
    ctab41 = build_rooted_canon(4, 1); flags41 = flags_for_type(1, 4, 0, ctab41)
    f41_idx16 = np.array([{f: i for i, f in enumerate(flags41)}.get(int(ctab41[m]), -1) for m in range(16)], dtype=np.int16)

    ctab50 = build_rooted_canon(5, 0); flags50 = flags_for_type(0, 5, 0, ctab50)
    ctab51 = build_rooted_canon(5, 1); flags51 = flags_for_type(1, 5, 0, ctab51)
    f51_lut1024 = np.array([{f: i for i, f in enumerate(flags51)}.get(int(ctab51[m]), -1) for m in range(1024)], dtype=np.int16)

    ctab53 = build_rooted_canon(5, 3)
    flags53_ne = flags_for_type(3, 5, 0, ctab53)
    flags53_ed = flags_for_type(3, 5, 1, ctab53)
    f53_ne1024 = np.array([{f: i for i, f in enumerate(flags53_ne)}.get(int(ctab53[m]), -1) for m in range(1024)], dtype=np.int16)
    f53_ed1024 = np.array([{f: i for i, f in enumerate(flags53_ed)}.get(int(ctab53[m]), -1) for m in range(1024)], dtype=np.int16)

    # S_3 root permutations on (3, 5) blocks:
    ix5 = edge_index(5)
    perms35 = []
    for fls in (flags53_ne, flags53_ed):
        lk = {f: i for i, f in enumerate(fls)}
        p_list = []
        for p3 in itertools.permutations(range(3)):
            mp = perm_edge_map(5, p3 + (3, 4), t5, ix5)
            p_list.append(np.array([lk[int(ctab53[permute_mask_map(f, mp)])] for f in fls], dtype=np.int32))
        perms35.append(p_list)

    # 23 Five-root (5, 6) tables:
    perms5 = list(itertools.permutations(range(5)))
    pairs5 = list(itertools.combinations(range(5), 2))
    pix5 = {p: i for i, p in enumerate(pairs5)}
    masks10 = np.arange(1024, dtype=np.uint16)
    root_perm5 = np.zeros((120, 1024), dtype=np.uint16)
    pair_perm5 = np.zeros((120, 1024), dtype=np.uint16)
    for k, p in enumerate(perms5):
        mp = perm_edge_map(5, p, t5, ix5)
        for j, dst in enumerate(mp):
            root_perm5[k] |= ((masks10 >> j) & 1) << dst
        for j, (a, b) in enumerate(pairs5):
            dst = pix5[tuple(sorted((p[a], p[b])))]
            pair_perm5[k] |= ((masks10 >> j) & 1) << dst
    cperm50 = np.argmin(root_perm5, axis=0).astype(np.uint8)
    canon50_all = root_perm5[cperm50, np.arange(1024)]
    k4s5, k4s6 = k4_masks(5), k4_masks(6)
    sigmas5 = sorted({int(canon50_all[m]) for m in range(1024) if is_k4free(m, k4s5)})
    assert len(sigmas5) == 23
    type50 = np.array([{s: i for i, s in enumerate(sigmas5)}.get(int(c), -1) for c in canon50_all], dtype=np.int16)

    fi56_rows, dims56, aut_perms56, flags56_list = [], [], [], []
    for sig in sigmas5:
        root6 = sum(1 << ix6[e] for j, e in enumerate(t5) if (sig >> j) & 1)
        pairs6_5 = [ix6[(a, b, 5)] for a, b in pairs5]
        rawflags = [root6 | sum(1 << pairs6_5[j] for j in range(10) if (lnk >> j) & 1) for lnk in range(1024)]
        fls = sorted(f for f in rawflags if is_k4free(f, k4s6))
        idx_map = {f: i for i, f in enumerate(fls)}
        fids = np.array([idx_map.get(f, -1) for f in rawflags], dtype=np.int16)
        aut_ids = np.flatnonzero(root_perm5[:, sig] == sig)
        fps = []
        for k in aut_ids:
            ids = np.empty(len(fls), dtype=np.int32)
            for lnk, old in enumerate(fids):
                if old >= 0:
                    ids[old] = fids[pair_perm5[k, lnk]]
            fps.append(ids)
        fi56_rows.append(fids)
        dims56.append(len(fls))
        aut_perms56.append(fps)
        flags56_list.append(fls)

    H4_cnt6 = np.zeros((4, 964), dtype=np.int64)
    for S in itertools.combinations(range(6), 4):
        sub = np.zeros(964, dtype=np.int32)
        for li, (a, b, c) in enumerate(t4):
            sub |= (bits6[ix6[tuple(sorted((S[a], S[b], S[c])))]].astype(np.int32) << li)
        uids = f40_lut16[sub]
        for u in range(4):
            H4_cnt6[u] += (uids == u).astype(np.int64)

    F5_cnt6 = np.zeros((63, 964), dtype=np.int64)
    for r in range(6):
        rem = [v for v in range(6) if v != r]
        for B in itertools.combinations(rem, 4):
            tup = (r,) + B
            sub = np.zeros(964, dtype=np.int32)
            for li, (a, b, c) in enumerate(t5):
                sub |= (bits6[ix6[tuple(sorted((tup[a], tup[b], tup[c])))]].astype(np.int32) << li)
            fids = f51_lut1024[sub]
            for fid in range(63):
                F5_cnt6[fid] += (fids == fid).astype(np.int64)

    same_cnt5 = np.zeros(63, dtype=np.int64)
    down_u5 = np.zeros(63, dtype=int)
    for i, f in enumerate(flags51):
        down_u5[i] = flags50.index(int(ctab50[f]))
        cnt = 0
        for r in range(5):
            perm_r = tuple(0 if v == r else ([x for x in range(5) if x != r].index(v) + 1) for v in range(5))
            if int(ctab51[permute_mask_map(f, perm_edge_map(5, perm_r, t5, ix5))]) == f:
                cnt += 1
        same_cnt5[i] = cnt

    K5_Z = []
    Q5_Z = np.zeros((23, 63), dtype=np.int64)
    for u_id in range(23):
        grp = [i for i in range(63) if down_u5[i] == u_id]
        for i in grp:
            Q5_Z[u_id, i] = 1
        for i in grp[1:]:
            row = np.zeros(63, dtype=np.int64)
            row[i] = 12 // int(same_cnt5[i])
            row[grp[0]] = -12 // int(same_cnt5[grp[0]])
            K5_Z.append(row)
    K5_Z = np.array(K5_Z, dtype=np.int64)
    U5_cnt6 = Q5_Z @ F5_cnt6

    print(f"   Rebuilt tables in {time.time() - t_start:.2f}s. Compiling 128-bit integer C++17 kernel...", flush=True)
    lib_path = compile_kernel()
    lib = ctypes.CDLL(str(lib_path))
    ptr = np.ctypeslib.ndpointer
    lib.init_exact_universe.argtypes = [
        ptr(np.uint32), ctypes.c_int, ptr(np.int16), ptr(np.int16), ptr(np.int16),
        ptr(np.int16), ptr(np.uint8), ptr(np.uint16), ptr(np.int16), ptr(np.int32), ctypes.c_int,
        ptr(np.int16), ptr(np.int16)
    ]
    lib.init_exact_universe.restype = ctypes.c_uint64
    lib.verify_all_extensions_128.argtypes = [
        ptr(np.int64), ptr(np.uint64), ctypes.c_uint64,
        ptr(np.int64), ptr(np.int64), ptr(np.int64), ptr(np.int64), ptr(np.int64),
        ctypes.c_int, ptr(np.int64), ptr(np.uint64), ptr(np.uint64)
    ]

    n_ext = int(lib.init_exact_universe(
        np.array(reps6, dtype=np.uint32), 964, f41_idx16, f53_ne1024, f53_ed1024,
        type50, cperm50, pair_perm5.ravel(), np.ascontiguousarray(np.stack(fi56_rows).ravel()),
        np.array(dims56, dtype=np.int32), 23, f40_lut16, f51_lut1024
    ))
    assert n_ext == 13051375, f"Expected 13,051,375 extensions, got {n_ext}"
    print(f"   Initialized exhaustive 7-vertex universe: {n_ext:,} admissible extensions!", flush=True)

    # Canonical 6-graph lookup in Python for independent pure-Python big-int spot-check of maximizers:
    six_lookup = {}
    for p6 in itertools.permutations(range(6)):
        mp6 = perm_edge_map(6, p6, t6, ix6)
        for hi, rh in enumerate(reps6):
            six_lookup[permute_mask_map(rh, mp6)] = hi

    def pure_python_eval_7graph(m7: int, six128_py, z7_scale: int, Q1_72_mat, Q3_mats, Q5_mats, w_r4_144, w_df5_48, cshift_L: int) -> int:
        k4s7 = k4_masks(7)
        assert is_k4free(m7, k4s7)
        tot = cshift_L
        for v in range(7):
            sub6 = induced_mask(m7, 7, tuple(w for w in range(7) if w != v), t6, ix7)
            tot += six128_py[six_lookup[sub6]]
        z7 = 0
        # (1, 4): 7 roots * 10 unordered 3+3 leaf partitions = 70 events (70 * 72 = 5040)
        for r in range(7):
            rem = [v for v in range(7) if v != r]
            for c1 in range(1, 6):
                for c2 in range(c1 + 1, 6):
                    U = (rem[0], rem[c1], rem[c2])
                    V = tuple(v for v in rem if v not in U)
                    fa = int(f41_idx16[induced_mask(m7, 7, (r,) + U, t4, ix7)])
                    fb = int(f41_idx16[induced_mask(m7, 7, (r,) + V, t4, ix7)])
                    z7 += int(Q1_72_mat[fa, fb])
        # (3, 5): 210 ordered 3-roots * 3 unordered 2+2 leaf partitions = 630 events (630 * 8 = 5040)
        idx53 = [{f: i for i, f in enumerate(flags53_ne)}, {f: i for i, f in enumerate(flags53_ed)}]
        for roots in itertools.permutations(range(7), 3):
            sig = (m7 >> ix7[tuple(sorted(roots))]) & 1
            rem = sorted(v for v in range(7) if v not in roots)
            for p_i in range(1, 4):
                U = (rem[0], rem[p_i])
                V = tuple(x for x in rem if x not in U)
                fa = idx53[sig][int(ctab53[induced_mask(m7, 7, roots + U, t5, ix7)])]
                fb = idx53[sig][int(ctab53[induced_mask(m7, 7, roots + V, t5, ix7)])]
                z7 += 8 * int(Q3_mats[sig][fa, fb])
        # (5, 6): 21 unordered (u, v) pairs
        idx56 = [{f: i for i, f in enumerate(fls)} for fls in flags56_list]
        for u in range(7):
            for v in range(u + 1, 7):
                R = tuple(w for w in range(7) if w != u and w != v)
                rmask = induced_mask(m7, 7, R, t5, ix7)
                t_id = int(type50[rmask])
                cp_k = int(cperm50[rmask])
                p5 = perms5[cp_k]
                # p5 maps R's vertex i -> canonical position p5[i], so canonical pos pos -> R[inv_p5[pos]]!
                inv_p5 = [0] * 5
                for i_orig, i_dst in enumerate(p5):
                    inv_p5[i_dst] = i_orig
                R_can = tuple(R[inv_p5[pos]] for pos in range(5))
                fa = idx56[t_id][induced_mask(m7, 7, R_can + (u,), t6, ix7)]
                fb = idx56[t_id][induced_mask(m7, 7, R_can + (v,), t6, ix7)]
                for fp in aut_perms56[t_id]:
                    z7 += 2 * int(Q5_mats[t_id][fp[fa], fp[fb]])
        # Genuine 7-vertex features:
        for ei, e in enumerate(t7):
            if (m7 >> ei) & 1:
                B = tuple(v for v in range(7) if v not in e)
                z7 += int(w_r4_144[int(f40_lut16[induced_mask(m7, 7, B, t4, ix7)])])
                for rv in e:
                    z7 += int(w_df5_48[int(f51_lut1024[induced_mask(m7, 7, (rv,) + B, t5, ix7)])])
        return tot + z7_scale * z7

    master = json.loads(MASTER_JSON.read_text(encoding="utf-8"))
    prior_frac = Fraction(master["prior_world_record"]["numerator"], master["prior_world_record"]["denominator"])
    cert_files = [
        CERT_DIR / "stage1_exact_int.npz",
        CERT_DIR / "stage2_exact_int.npz",
        CERT_DIR / "stage3_exact_int.npz",
        CERT_DIR / "stage4_exact_int.npz",
    ]
    nth = max(1, os.cpu_count() or 4)
    prev_certified = prior_frac

    for cpath, expected in zip(cert_files, master["verified_stages"]):
        tv = time.time()
        d = np.load(cpath, allow_pickle=False)
        M = int(d["scale_M"])
        M2 = M * M
        assert list(map(int, d["five_root_type_masks"])) == sigmas5
        dims32 = list(map(int, d["dimensions"]))
        int_factors = [np.asarray(d[f"int_factors{bi}"], dtype=np.int64).reshape(-1, dims32[bi]) for bi in range(32)]
        tot_rows = sum(len(f) for f in int_factors)
        assert tot_rows == expected["total_factor_rows"]

        tau_num = int(d["tau_num"])
        face_num = [int(x) for x in d["face_num"]]
        ker5_num = [int(x) for x in d["ker5_num"]]

        six_base = [36 * int(edge_cnt6[h]) * M2 + 12 * tau_num * int(stat_cnt6[h]) for h in range(964)]
        for bi in range(6):
            amat = int_factors[bi]
            if len(amat):
                Q_int = amat.T.astype(object) @ amat.astype(object)
                bvals = np.einsum("hij,ij->h", N6_blocks[bi].astype(object), Q_int)
                for h in range(964):
                    six_base[h] += int(bvals[h])

        w_r4_num = [0, 0, 0, 0]
        w_df5_num = [int(v) for v in (K5_Z.T.astype(object) @ np.array(ker5_num, dtype=object))]

        has_boot = int(d["has_bootstrap"]) == 1
        if has_boot:
            D_B = int(d["D_B"])
            P_lo, P_hi = int(d["P_lo"]), int(d["P_hi"])
            B_lo_frac = Fraction(P_lo, D_B)
            B_hi_frac = Fraction(P_hi, D_B)
            assert prev_certified <= B_hi_frac, f"Bootstrap prior soundness failed: {prev_certified} > {B_hi_frac}"
            z7_scale = D_B
            L_denom = 5040 * M2 * D_B
            m0_num = int(d["m0_num"])
            assert m0_num >= 0
            six128_py = [v * D_B for v in six_base]
            for h in range(964):
                six128_py[h] += m0_num * (-72 * int(disj_cnt6[h]) * (D_B * D_B) + 36 * int(edge_cnt6[h]) * (P_lo + P_hi) * D_B)
            cshift_L = -5040 * P_lo * P_hi * m0_num

            mlo4 = [int(x) for x in d["mlo4_num"]]; mhi4 = [int(x) for x in d["mhi4_num"]]
            assert all(x >= 0 for x in mlo4 + mhi4)
            for u in range(3):
                w_r4_num[u] += (mlo4[u] - mhi4[u])
                for h in range(964):
                    six128_py[h] += 48 * int(H4_cnt6[u, h]) * (-P_lo * mlo4[u] + P_hi * mhi4[u])

            mlo5 = [int(x) for x in d["mlo5_num"]]; mhi5 = [int(x) for x in d["mhi5_num"]]
            assert all(x >= 0 for x in mlo5 + mhi5)
            for u in range(22):
                for i in range(63):
                    if down_u5[i] == u:
                        w_df5_num[i] += (mlo5[u] - mhi5[u])
                for h in range(964):
                    six128_py[h] += 24 * int(U5_cnt6[u, h]) * (-P_lo * mlo5[u] + P_hi * mhi5[u])
        else:
            z7_scale = 1
            L_denom = 5040 * M2
            six128_py = six_base
            cshift_L = 0
            B_lo_frac = Fraction(0, 1)

        v3_int = np.array([0, -1, -2, -3, 3, 2, 1], dtype=object)
        Q1_72_mat = 72 * (int_factors[6].T.astype(object) @ int_factors[6].astype(object))
        for i in range(7):
            ei = np.zeros(7, dtype=object); ei[i] = 1
            Q1_72_mat += 12 * face_num[i] * (np.outer(ei, v3_int) + np.outer(v3_int, ei))
        def to_checked_i64(arr_obj: np.ndarray, label: str) -> np.ndarray:
            flat = [int(x) for x in np.asarray(arr_obj, dtype=object).ravel()]
            lo64, hi64 = -(1 << 63), (1 << 63) - 1
            for v in flat:
                if not (lo64 <= v <= hi64):
                    raise OverflowError(f"{label} entry {v} exceeds signed int64 bounds")
            return np.array(flat, dtype=np.int64)

        q1_72 = to_checked_i64([Q1_72_mat[i, j] for i in range(7) for j in range(i, 7)], "q1_72")

        Q3_ne = int_factors[7].T.astype(object) @ int_factors[7].astype(object)
        Q3_ed = int_factors[8].T.astype(object) @ int_factors[8].astype(object)
        q3_8 = np.concatenate([
            to_checked_i64(8 * sum(Q3_ne[np.ix_(p, p)] for p in perms35[0]), "q3_8_ne"),
            to_checked_i64(8 * sum(Q3_ed[np.ix_(p, p)] for p in perms35[1]), "q3_8_ed"),
        ])

        Q5_mats = [(int_factors[9 + t].T.astype(object) @ int_factors[9 + t].astype(object)) for t in range(23)]
        q5_sym2 = np.concatenate([
            to_checked_i64(
                sum((Q5_mats[t][np.ix_(fp, fp)] for fp in aut_perms56[t]),
                    start=np.zeros((dims56[t], dims56[t]), dtype=object)) * 2,
                f"q5_sym2_{t}",
            )
            for t in range(23)
        ])

        w_r4_144 = to_checked_i64([144 * x for x in w_r4_num], "w_r4_144")
        w_df5_48 = to_checked_i64([48 * x for x in w_df5_num], "w_df5_48")

        six_hi = np.empty(964, dtype=np.int64); six_lo = np.empty(964, dtype=np.uint64)
        for h in range(964):
            six_hi[h], six_lo[h] = split_signed_128(six128_py[h])
        out_hi = np.empty(964, dtype=np.int64); out_lo = np.empty(964, dtype=np.uint64); out_m = np.empty(964, dtype=np.uint64)

        lib.verify_all_extensions_128(six_hi, six_lo, np.uint64(z7_scale), q1_72, q3_8, q5_sym2, w_r4_144, w_df5_48, nth, out_hi, out_lo, out_m)
        vals128 = [(int(out_hi[h]) << 64) + int(out_lo[h]) for h in range(964)]
        best_h = max(range(964), key=lambda h: vals128[h])
        max_C7 = vals128[best_h] + cshift_L
        max_mask = int(out_m[best_h])

        # Independent pure-Python arbitrary-precision big-int cross-check on maximizing 7-graph!
        py_val = pure_python_eval_7graph(max_mask, six128_py, z7_scale, Q1_72_mat, [Q3_ne, Q3_ed], Q5_mats, w_r4_144, w_df5_48, cshift_L)
        assert py_val == max_C7, f"Pure-Python big-int mismatch on {cpath.name}: {py_val} != {max_C7}"

        raw_frac = Fraction(max_C7, L_denom)
        cert_frac = max(B_lo_frac, raw_frac) if has_boot else raw_frac
        assert max_C7 == expected["max_C7_numerator"], f"max_C7 mismatch: {max_C7} != {expected['max_C7_numerator']}"
        assert cert_frac == Fraction(expected["reduced_numerator"], expected["reduced_denominator"])
        assert cert_frac < prev_certified
        prev_certified = cert_frac
        dec18_trunc = f"0.{(cert_frac.numerator * 10**18) // cert_frac.denominator:018d}"
        assert dec18_trunc == expected["decimal_18"], f"decimal_18 mismatch: {dec18_trunc} != {expected['decimal_18']}"
        print(f"   [PASS] {expected['stage_id']:22s} | {cert_frac.numerator} / {cert_frac.denominator} "
              f"= {dec18_trunc}... ({time.time() - tv:.2f}s, pure-bigint cross-checked!)", flush=True)

    print(f"\nALL 4 STAGES VERIFIED IN ZERO-FLOAT 128-BIT INTEGER ARITHMETIC ({time.time() - t_start:.2f}s total)!")
    print(f"FINAL CERTIFIED UPPER BOUND: pi(K_4^(3)) <= {prev_certified.numerator} / {prev_certified.denominator} < 0.55773482")


if __name__ == "__main__":
    main()
