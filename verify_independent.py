#!/usr/bin/env python3
"""
Independent Zero-Float Cross-Verification Suite (`verify_independent.py`)
=========================================================================
Second completely independent pure-stdlib zero-float implementation (AST-audited).
Uses bisection square-root enclosures, polynomial GF(4) arithmetic, iterative
partition enumeration, pure-integer cross-multiplied Farkas & Coupled-Dual checks,
and independent Bernstein polynomial evaluation.
"""
import ast
import hashlib
import itertools
import json
import math
import pathlib
import time
from fractions import Fraction

CERTS_SHA256 = "5ca94dc7bde6bb8f7c66ca89e7c6a3a75a89b9e20db2a33751b1199e90cdbf81"

def audit_file_ast(path: str) -> None:
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal in {path}: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call in {path}")


def cdiv(a: int, b: int) -> int:
    return (a + b - 1) // b


def sqrt_interval_bisect(x: Fraction, iters: int = 80) -> tuple[Fraction, Fraction]:
    """Independent interval bisection enclosure [lo, hi] for sqrt(x) without math.isqrt."""
    assert x >= 0
    if x == 0:
        return Fraction(0), Fraction(0)
    lo = Fraction(0)
    hi = max(Fraction(1), x)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if mid * mid <= x:
            lo = mid
        else:
            hi = mid
    assert lo * lo <= x <= hi * hi
    return lo, hi


def quad_roots_enclosure(qa: Fraction, eta0: Fraction) -> tuple[Fraction, Fraction]:
    """Return (slo, shi) strictly inside open interval where qa*s^2 - 2*s + eta0 < 0."""
    disc_lo, _ = sqrt_interval_bisect(Fraction(1) - qa * eta0, 60)
    slo = (Fraction(1) - disc_lo) / qa + Fraction(1, 10**6)
    shi = (Fraction(1) + disc_lo) / qa - Fraction(1, 10**6)
    slo = Fraction((slo.numerator * 10000) // slo.denominator + 2, 10000)
    shi = Fraction((shi.numerator * 10000) // shi.denominator - 1, 10000)
    assert qa * slo * slo - 2 * slo + eta0 < 0
    assert qa * shi * shi - 2 * shi + eta0 < 0
    return slo, shi


def gf4_add(a: int, b: int) -> int:
    return a ^ b


def gf4_mul(a: int, b: int) -> int:
    """Polynomial GF(4) = F_2[w]/(w^2 + w + 1) multiplication without lookup tables."""
    p = 0
    if a & 1:
        p ^= b
    if a & 2:
        p ^= ((b << 1) ^ (3 if (b & 2) else 0)) & 3
    return p


def gf4_frob(a: int) -> int:
    return gf4_mul(a, a)


# ==============================================================================
# 1. STANDALONE THEOREM 1 VERIFICATION
# ==============================================================================

def check_theorem_1_independent() -> None:
    regimes = [
        ("F3_d2", 3, 2, Fraction(1), Fraction(1079, 5000), Fraction(16, 27), Fraction(2, 27), Fraction(16, 27), Fraction(21, 40), Fraction(7, 8)),
        ("F3_d3", 3, 3, Fraction(1), Fraction(1079, 5000), Fraction(5601, 10000), Fraction(1, 9), Fraction(416, 729), Fraction(3, 5), Fraction(7, 8)),
        ("F4_d2", 4, 2, Fraction(8, 9), Fraction(2499, 10000), Fraction(45, 64), Fraction(3, 64), Fraction(45, 64), Fraction(2, 5), Fraction(17, 20)),
        ("F4_d3", 4, 3, Fraction(8, 9), Fraction(2499, 10000), Fraction(6885, 10000), Fraction(1, 16), Fraction(2835, 4096), Fraction(2, 5), Fraction(17, 20)),
        ("F5_d3", 5, 3, Fraction(5, 8), Fraction(3347, 10000), Fraction(7603, 10000), Fraction(1, 25), Fraction(11904, 15625), Fraction(17, 20), Fraction(31, 40)),
    ]
    for name, q, d0, cbar, eta0, c_lb, miss_cd, ptr_hi, a0, aq in regimes:
        prod_q = Fraction(1)
        for j in range(1, 16):
            prod_q *= Fraction(q**j - 1, q**j)
        euler_lb = prod_q * (Fraction(1) - Fraction(1, (q - 1) * (q**15)))
        if d0 == 3:
            assert c_lb < euler_lb
        disc_lo, _ = sqrt_interval_bisect(Fraction(1) - 4 * cbar * eta0, 60)
        rp = (1 + disc_lo) / 2
        rm = (1 - disc_lo) / 2
        assert 2 * rm < rp
        sig = ((1 - eta0) ** 2 - rm) / (1 - rm)
        Mmax = Fraction((sig.denominator * 10000) // sig.numerator + 1, 10000)
        assert Mmax * sig > 1
        qa = Fraction(3) if q == 3 else Fraction(2 * q, q - 1)
        slo, shi = quad_roots_enclosure(qa, eta0)
        u_max = 1 - rp
        v_max = slo / (1 - slo)
        A0 = 2 * a0 - a0 * a0
        Aq = 2 * aq - aq * aq
        assert 0 < c_lb <= ptr_hi <= 1
        # c = 0 Chebyshev check across all d >= d0
        qd = Fraction(q ** d0)
        assert qd * rp > 1 and qd / (qd * rp - 1) ** 2 < c_lb
        # Test 11 x 11 interior grid AND corners on all ptr endpoints [c_lb, 1]
        for ptr in (c_lb, ptr_hi, Fraction(1)):
            for ui in range(11):
                u = Fraction(ui, 10) * u_max
                for vi in range(11):
                    v = Fraction(vi, 10) * v_max
                    ex = (
                        ptr * (-A0 * u - Aq * v + (A0 + 2 * Aq) * u * v + aq * aq * v * v)
                        + ((1 - ptr) / (q - 1)) * u
                        + (1 - ptr) * v
                    )
                    assert ex <= 0, f"{name} grid fail at ({ui},{vi}, ptr={ptr})"
        # Separating-hyperplane origin-miss c < d (< 1/q^2 for d>=3; < (q-1)/q^3 for d=2) & c >= d+2
        assert miss_cd + (1 - miss_cd) * Fraction(q, q - 1) * rm < c_lb
        assert Fraction(1) / (q * q * sig) < c_lb
        pp = Fraction(q**d0 - 1, q * (q**(d0 + 1) - 1))
        pp_hi = Fraction(1, q * q)
        M_top = Fraction(9, 5) if q == 3 else (Fraction(38, 10) if q == 5 else Mmax)
        assert rm * (M_top if q == 3 else Mmax) / q < c_lb
        assert Fraction(1, q) >= 2 * pp_hi * sig * (M_top if q == 3 else Mmax)
        assert sig * M_top * M_top > 1
        assert M_top / q - pp * (sig * M_top * M_top - 1) < c_lb

        if q == 3:
            def f3_sos(R: Fraction, U: Fraction) -> Fraction:
                if R <= 0 or U <= 0:
                    return Fraction(0)
                k = int(R // U)
                rem = R - k * U
                return k * U * U + rem * rem

            def rec_f3(MA: Fraction, MB: Fraction, rA: Fraction, rB: Fraction, check_cd: bool, d: int) -> None:
                if (1 - shi) * MB < rA if check_cd else MB < rA:
                    return
                Rmx = max(Fraction(0), MB - rA)
                Umx = min(rB, rm * MB / rA)
                if sig * MA * MA > rB * rB + f3_sos(Rmx, Umx):
                    return
                if not check_cd:
                    if (MB / 3 - pp * max(Fraction(0), sig * MA * MA - 1) < c_lb) and (rm * MB / 3 < c_lb):
                        return
                assert d < 22
                MM = (MA + MB) / 2
                rM = (rA + rB) / 2
                if MB - MA >= rB - rA:
                    rec_f3(MA, MM, rA, rB, check_cd, d + 1)
                    rec_f3(MM, MB, rA, rB, check_cd, d + 1)
                else:
                    rec_f3(MA, MB, rA, rM, check_cd, d + 1)
                    rec_f3(MA, MB, rM, rB, check_cd, d + 1)

            rec_f3(rp / (1 - shi), Mmax, rp, Fraction(1), True, 0)
            rec_f3(M_top, Mmax, rp, Fraction(1), False, 0)
        elif q == 4:
            mu_min = rp / (1 - shi)
            vtx = Fraction(1) / (2 * sig)
            vtx_v = Fraction(1) / (4 * sig)
            for idx in range(40):
                uA = mu_min + Fraction(idx, 40) * (Mmax - mu_min)
                uB = mu_min + Fraction(idx + 1, 40) * (Mmax - mu_min)
                vmx = max(Fraction(0), uA - sig * uA * uA, uB - sig * uB * uB)
                if uA <= vtx <= uB:
                    vmx = max(vmx, vtx_v)
                cant = vmx / (vmx + (uA - 1) ** 2)
                nt = min(Fraction(1), rm * uB)
                assert cant < c_lb and c_lb * cant + (1 - c_lb) * nt < c_lb
        elif q == 5:
            mu_min = rp / (1 - shi)
            vtx = Fraction(1) / (2 * sig)
            vtx_v = Fraction(1) / (4 * sig)
            for idx in range(40):
                uA = mu_min + Fraction(idx, 40) * (Mmax - mu_min)
                uB = mu_min + Fraction(idx + 1, 40) * (Mmax - mu_min)
                vmx = max(Fraction(0), uA - sig * uA * uA, uB - sig * uB * uB)
                if uA <= vtx <= uB:
                    vmx = max(vmx, vtx_v)
                cant = vmx / (vmx + (uA - 1) ** 2)
                nt = min(Fraction(1), rm * uB)
                assert cant < c_lb and c_lb * cant + (1 - c_lb) * nt < c_lb

            p3_nc = Fraction(1, 125)

            def rec_f5(MA, MB, r1A, r1B, r2A, r2B, r3A, r3B, d: int) -> None:
                if r1A > MB or r2A > r1B or r1A + r2A > MB or r3A > r2B or r1A + r2A + r3A > MB:
                    return
                rmx = max(Fraction(0), MB - r1A - r2A - r3A)
                r4ub = min(r3B, rmx)
                if r3B > 0:
                    qt = int(rmx // r3B)
                    rt = rmx - qt * r3B
                    tmx = qt * r3B * r3B + rt * rt
                else:
                    tmx = Fraction(0)
                if r1B * r1B + r2B * r2B + r3B * r3B + tmx < sig * MA * MA:
                    return
                s123 = r1A * r2A + r1A * r3A + r2A * r3A
                p123 = r1A * r2A * r3A
                z2lb = max(Fraction(0), sig * MA * MA - r1B * r1B - r2B * r2B - r3B * r3B - r4ub * r4ub)
                v1_nc = MB / 5 - (2 * pp * s123 - 3 * p3_nc * p123) - pp * z2lb
                is_col = (s123 <= 2 * rm * MB)
                crns = [(x1, x2, x3) for x1 in (r1A, r1B) for x2 in (r2A, r2B) for x3 in (r3A, r3B)]
                la_v = [2 * x1 * x2 + 2 * x1 * x3 - x2 * x3 for (x1, x2, x3) in crns]
                lb_v = [3 * (x1 + x2 + x3 - 1) - (x1 * x2 + x1 * x3 + x2 * x3) for (x1, x2, x3) in crns]
                two_s_min = max(min(la_v), min(lb_v))
                v1_col = max(MB / 5 - pv * two_s_min - pv * z2lb for pv in (pp, pp_hi)) if is_col else Fraction(0)
                r4eq3 = (r1B + r2B + 2 * r3B <= MA)
                c3 = 2 if r4eq3 else 1
                g_ub = min(
                    max(x1 * x1 + x2 * x2 + c3 * x3 * x3 - la for (x1, x2, x3), la in zip(crns, la_v)),
                    max(x1 * x1 + x2 * x2 + c3 * x3 * x3 - lb for (x1, x2, x3), lb in zip(crns, lb_v)),
                )
                ex4 = Fraction(0) if r4eq3 else r4ub * r4ub
                v2_col = max(
                    MB / 5 - pv * sig * MB * MB + pv * (ex4 + g_ub) for pv in (pp, pp_hi)
                ) if (is_col and z2lb > 0) else Fraction(10)
                if max(v1_nc, min(v1_col, v2_col) if is_col else Fraction(0)) < c_lb:
                    return
                assert d < 36
                best_dim = max(((MB - MA) / 5, 0), (r1B - r1A, 1), (r2B - r2A, 2), (r3B - r3A, 3))[1]
                if best_dim == 0:
                    MM = (MA + MB) / 2
                    rec_f5(MA, MM, r1A, r1B, r2A, r2B, r3A, r3B, d + 1)
                    rec_f5(MM, MB, r1A, r1B, r2A, r2B, r3A, r3B, d + 1)
                elif best_dim == 1:
                    rM = (r1A + r1B) / 2
                    rec_f5(MA, MB, r1A, rM, r2A, r2B, r3A, r3B, d + 1)
                    rec_f5(MA, MB, rM, r1B, r2A, r2B, r3A, r3B, d + 1)
                elif best_dim == 2:
                    rM = (r2A + r2B) / 2
                    rec_f5(MA, MB, r1A, r1B, r2A, rM, r3A, r3B, d + 1)
                    rec_f5(MA, MB, r1A, r1B, rM, r2B, r3A, r3B, d + 1)
                else:
                    rM = (r3A + r3B) / 2
                    rec_f5(MA, MB, r1A, r1B, r2A, r2B, r3A, rM, d + 1)
                    rec_f5(MA, MB, r1A, r1B, r2A, r2B, rM, r3B, d + 1)

            rec_f5(M_top, Mmax, rp, Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1), 0)
    print("[PASS-INDEP] Theorem 1 stability intervals, bisection roots, [c_lb,1] basin grids, and Stepped-SoS/triad verified.")


# ==============================================================================
# 2. STANDALONE EXHAUSTIVE SPECTRA & 2D FIBER B&B + 46 PARTITIONS
# ==============================================================================

def gen_partitions_iter(n: int, k_parts: int, max_part: int):
    """Iterative non-recursive non-increasing partition generator of sum n into k_parts <= max_part."""
    stack = [([], n, max_part, k_parts)]
    while stack:
        cur, rem, mx, left = stack.pop()
        if rem == 0:
            yield tuple(cur + [0] * left)
            continue
        if left == 0 or rem > left * mx:
            continue
        lo = (rem + left - 1) // left
        hi = min(rem, mx)
        for v in range(lo, hi + 1):
            stack.append((cur + [v], rem - v, v, left - 1))


def indep_2d_fiber_check(q: int, d0: int, K: int, max_x: int, mn: int, md: int, Mc: int, expected: Fraction) -> Fraction:
    """Independent forward DFS verifier using explicit coordinate vectors and poly GF(4)."""
    pts = [(0, 0), (0, 1), (1, 0)] + [(0, y) for y in range(2, q)] + [(x, y) for x in range(1, q) for y in range(q) if not (x == 1 and y == 0)]
    lines_pts = []
    cls_of_line = []
    for a in range(q):
        for b in range(q):
            if not ((a == 0 and b == 1) or a == 1):
                continue
            cid = q if a == 0 else b
            for c in range(q):
                if q == 4:
                    L = [idx for idx, (x, y) in enumerate(pts) if gf4_add(gf4_mul(a, x), gf4_mul(b, y)) == c]
                else:
                    L = [idx for idx, (x, y) in enumerate(pts) if (a * x + b * y) % q == c]
                lines_pts.append(L)
                cls_of_line.append(cid)
    npts = q * q
    nl = len(lines_pts)
    p2l = [[] for _ in range(npts)]
    for lid, L in enumerate(lines_pts):
        for idx in L:
            p2l[idx].append(lid)
    lsum = [0] * nl

    def dfs_iterative_check(idx0: int, rem0: int, cf2_0: int, x1: int, xq: int) -> None:
        def rec(idx: int, rem: int, cf2: int) -> None:
            if rem == 0:
                assert sum(1 for s in lsum if s == 1) * md - cf2 * mn <= Mc
                return
            if idx == npts:
                return
            cells = npts - idx
            row0_left = max(0, (q + 1) - idx)
            other_left = cells - row0_left
            if rem > row0_left * x1 + other_left * xq:
                return
            c1_now = 0
            cle1 = 0
            c1_by_cls = [0] * (q + 1)
            n0r_by_cls = [0] * (q + 1)
            for lid in range(nl):
                s = lsum[lid]
                cid = cls_of_line[lid]
                if s <= 1:
                    cle1 += 1
                if s == 1:
                    c1_now += 1
                    c1_by_cls[cid] += 1
                elif s == 0:
                    if any(p >= idx for p in lines_pts[lid]):
                        n0r_by_cls[cid] += 1
            cls_ub = min(cle1, sum(c1_by_cls[c] + min(rem, n0r_by_cls[c]) for c in range(q + 1)))
            if rem <= cells:
                mf2_all = 0
            else:
                q0, r0 = divmod(rem, cells)
                mf2_all = r0 * (q0 + 1) * q0 + (cells - r0) * q0 * (q0 - 1)
            if cls_ub * md - (cf2 + mf2_all) * mn <= Mc:
                return
            zs = sorted((sum(1 for l in p2l[p] if lsum[l] == 0) for p in range(idx, npts)), reverse=True)
            pref = 0
            pruned = True
            for k1 in range(min(rem, cells) + 1):
                rem_ge2 = rem - k1
                if rem_ge2 != 1:
                    ub = min(cls_ub, c1_now + pref)
                    mf2 = max(mf2_all, rem_ge2)
                    if ub * md - (cf2 + mf2) * mn > Mc:
                        pruned = False
                        break
                if k1 < len(zs):
                    pref += zs[k1]
            if pruned:
                return
            cap = x1 if idx <= q else xq
            for v in range(min(rem, cap), -1, -1):
                if v > 0:
                    for l in p2l[idx]:
                        lsum[l] += v
                rec(idx + 1, rem - v, cf2 + v * (v - 1))
                if v > 0:
                    for l in p2l[idx]:
                        lsum[l] -= v

        rec(idx0, rem0, cf2_0)

    for x0 in range(1, min(K, max_x) + 1):
        for l in p2l[0]:
            lsum[l] += x0
        rem1 = K - x0
        if rem1 == 0:
            assert sum(1 for s in lsum if s == 1) * md - x0 * (x0 - 1) * mn <= Mc
        else:
            for x1 in range(1, min(rem1, x0) + 1):
                for l in p2l[1]:
                    lsum[l] += x1
                rem2 = rem1 - x1
                if rem2 == 0:
                    assert sum(1 for s in lsum if s == 1) * md - (x0 * (x0 - 1) + x1 * (x1 - 1)) * mn <= Mc
                else:
                    for xq in range(0, min(rem2, x1) + 1):
                        if xq == 0 and rem2 > (q - 2) * x1:
                            continue
                        if xq > 0:
                            for l in p2l[2]:
                                lsum[l] += xq
                        dfs_iterative_check(3, rem2 - xq, x0 * (x0 - 1) + x1 * (x1 - 1) + xq * (xq - 1), x1, xq)
                        if xq > 0:
                            for l in p2l[2]:
                                lsum[l] -= xq
                for l in p2l[1]:
                    lsum[l] -= x1
        for l in p2l[0]:
            lsum[l] -= x0

    avg = Fraction(K * (K - 1), q * q + q + 1) if d0 == 2 else Fraction(K * (K - 1), q * q)
    raw = (Fraction(Mc, md) + Fraction(mn, md) * avg) / Fraction(nl)
    if d0 == 2:
        tot_h = q * (q * q + q + 1)
        got = Fraction(int(raw * tot_h), tot_h)
    else:
        got = raw
    assert got == expected, f"indep 2D fail {(q,d0,K)}: {got} != {expected}"
    return got



def indep_all_spectra() -> dict:
    """Complete independent exhaustive enumeration across AG(2..8,3), AG(2..6,4), AG(2,5)."""
    # --- 1. AG(2,3) & AG(3,3) free (k<=10) & has-line (k=3..12) ---
    pts23 = [(x, y) for x in range(3) for y in range(3)]
    lines23 = [(a, b, c) for a, b in [(0, 1), (1, 0), (1, 1), (1, 2)] for c in range(3)]
    mf23, mh23 = [0] * 10, [0] * 10
    for m in range(512):
        sub = [pts23[i] for i in range(9) if (m >> i) & 1]
        k = len(sub)
        cnts = [sum(1 for (x, y) in sub if (a * x + b * y) % 3 == c) for (a, b, c) in lines23]
        n1 = sum(1 for c in cnts if c == 1)
        if any(c == 3 for c in cnts):
            mh23[k] = max(mh23[k], n1)
        else:
            mf23[k] = max(mf23[k], n1)
    assert mf23 == [0, 4, 6, 6, 4, 0, 0, 0, 0, 0]
    assert mh23 == [0, 0, 0, 9, 7, 6, 3, 1, 0, 0]

    pts33 = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    norms33 = [v for v in itertools.product((0, 1, 2), repeat=3) if next((z for z in v if z != 0), 0) == 1]
    dot33 = [[(n[0] * x[0] + n[1] * x[1] + n[2] * x[2]) % 3 for x in pts33] for n in norms33]

    def n1_33(chosen: tuple[int, ...] | list[int]) -> int:
        tot = 0
        for row in dot33:
            c0 = c1 = c2 = 0
            for p in chosen:
                v = row[p]
                if v == 0:
                    c0 += 1
                elif v == 1:
                    c1 += 1
                else:
                    c2 += 1
            tot += (c0 == 1) + (c1 == 1) + (c2 == 1)
        return tot

    # Free AG(3,3) k=0..10 using canonical simplex basis + line_third33
    line_third33 = [[sum(((6 - pts33[i][c] - pts33[j][c]) % 3) * (3 ** (2 - c)) for c in range(3)) for j in range(27)] for i in range(27)]
    free33 = {0: 0, 1: 13, 2: 18, 3: 18}
    base33 = {0, 1, 3, 9}
    rem33 = [p for p in range(27) if p not in base33]
    cap_max = [0] * 11

    def dfs33(k: int, idx: int, chosen: list[int], chset: set[int]) -> None:
        v = n1_33(chosen)
        if v > cap_max[k]:
            cap_max[k] = v
        if k == 10:
            return
        for j in range(idx, len(rem33)):
            p = rem33[j]
            if any(line_third33[p][a] in chset for a in chosen):
                continue
            chset.add(p)
            chosen.append(p)
            dfs33(k + 1, j + 1, chosen, chset)
            chosen.pop()
            chset.remove(p)

    dfs33(4, 0, [0, 1, 3, 9], set(base33))
    assert cap_max[10] == 0 and cap_max[4:10] == [16, 15, 10, 8, 8, 9]
    for k in range(4, 10):
        free33[k] = cap_max[k]

    # Has-line AG(3,3) k=3..12 independently using alternate anchor line {(0,0,0),(0,1,0),(0,2,0)} + (1,0,0),(0,0,1)
    # Wait: {(0,0,0), (1,0,0), (2,0,0)} in index notation is {0, 9, 18}, plus {1, 3} -> {0, 9, 18, 1, 3}!
    has33 = {k: 3 * mh23[k] for k in range(3, 10)} | {10: 0, 11: 0, 12: 0}
    anc33 = (0, 9, 18, 1, 3)
    anc33_s = set(anc33)
    rem_h33 = [p for p in range(27) if p not in anc33_s]
    stab_h33 = []
    for sw in (0, 1):
        for a in (1, 2):
            for b in (0, 1, 2):
                mp = [0] * 27
                for p in range(27):
                    x0, x1, x2 = pts33[p]
                    nx1, nx2 = (x2, x1) if sw else (x1, x2)
                    s12 = (x1 + x2) % 3
                    nx0 = (a * x0 + b * ((1 - s12) % 3)) % 3
                    mp[p] = nx0 * 9 + nx1 * 3 + nx2
                assert set(mp) == set(range(27))
                stab_h33.append(mp)
    orb_h33 = [-1] * 27
    reps_h33 = []
    for p in rem_h33:
        if orb_h33[p] < 0:
            r = len(reps_h33)
            reps_h33.append(p)
            for g in stab_h33:
                if g[p] not in anc33_s:
                    orb_h33[g[p]] = r
    has33[5] = max(has33[5], n1_33(anc33))
    for r, p1 in enumerate(reps_h33):
        cands = [p for p in rem_h33 if p != p1 and orb_h33[p] >= r]
        cur = [0, 9, 18, 1, 3, p1]

        def dfs_h33(k: int, idx: int) -> None:
            v = n1_33(cur)
            if v > has33[k]:
                has33[k] = v
            if k == 12:
                return
            for j in range(idx, len(cands)):
                cur.append(cands[j])
                dfs_h33(k + 1, j + 1)
                cur.pop()

        dfs_h33(6, 0)
    assert has33 == {3: 27, 4: 21, 5: 18, 6: 15, 7: 11, 8: 8, 9: 6, 10: 5, 11: 3, 12: 3}

    # --- 2. AG(4,3) free & has k=6..9 (using S_5 barycentric orbits & alternate stabilizers) ---
    pts43 = list(itertools.product((0, 1, 2), repeat=4))
    norms43 = [v for v in itertools.product((0, 1, 2), repeat=4) if next((z for z in v if z != 0), 0) == 1]
    dot43 = [[sum(n[i] * x[i] for i in range(4)) % 3 for x in pts43] for n in norms43]

    def n1_43(S: tuple[int, ...]) -> int:
        tot = 0
        for row in dot43:
            c0 = c1 = c2 = 0
            for p in S:
                v = row[p]
                if v == 0:
                    c0 += 1
                elif v == 1:
                    c1 += 1
                else:
                    c2 += 1
            tot += (c0 == 1) + (c1 == 1) + (c2 == 1)
        return tot

    third4 = [[sum(((6 - pts43[i][c] - pts43[j][c]) % 3) * (3 ** (3 - c)) for c in range(4)) for j in range(81)] for i in range(81)]
    b45 = (0, 27, 9, 3, 1)
    forb4 = set(b45) | {third4[b45[i]][b45[j]] for i in range(5) for j in range(i + 1, 5)}
    bary4 = [((1 - sum(pts43[p])) % 3, *pts43[p]) for p in range(81)]
    G5 = []
    for perm in itertools.permutations(range(5)):
        mp = [0] * 81
        for p in range(81):
            nb = [bary4[p][perm[i]] for i in range(5)]
            mp[p] = nb[1] * 27 + nb[2] * 9 + nb[3] * 3 + nb[4]
        G5.append(mp)
    orb1, rep1 = [-1] * 81, []
    for p in range(81):
        if p in forb4 or orb1[p] >= 0:
            continue
        r = len(rep1)
        rep1.append(p)
        for g in G5:
            if g[p] not in forb4:
                orb1[g[p]] = r
    nonb = [p for p in range(81) if orb1[p] >= 0]
    free4 = {6: 0, 7: 0, 8: 0, 9: 0}
    for r, p1 in enumerate(rep1):
        c6 = b45 + (p1,)
        free4[6] = max(free4[6], n1_43(c6))
        h1 = [g for g in G5 if g[p1] == p1]
        orb2, rep2 = [-1] * 81, []
        for p in nonb:
            if p == p1 or orb1[p] < r or orb2[p] >= 0:
                continue
            r2 = len(rep2)
            rep2.append(p)
            for g in h1:
                orb2[g[p]] = r2
        s6 = set(c6)
        for r2, p2 in enumerate(rep2):
            if any(third4[p2][a] in s6 for a in c6):
                continue
            c7 = c6 + (p2,)
            free4[7] = max(free4[7], n1_43(c7))
            h2 = [g for g in h1 if g[p2] == p2]
            orb3, rep3 = [-1] * 81, []
            for p in nonb:
                if p in (p1, p2) or orb1[p] < r or (0 <= orb2[p] < r2) or orb3[p] >= 0:
                    continue
                r3 = len(rep3)
                rep3.append(p)
                for g in h2:
                    orb3[g[p]] = r3
            s7 = s6 | {p2}
            for r3, p3 in enumerate(rep3):
                if any(third4[p3][a] in s7 for a in c7):
                    continue
                c8 = c7 + (p3,)
                free4[8] = max(free4[8], n1_43(c8))
                s8 = s7 | {p3}
                for p4 in nonb:
                    if p4 in (p1, p2, p3) or orb1[p4] < r or (0 <= orb2[p4] < r2) or (0 <= orb3[p4] < r3):
                        continue
                    if any(third4[p4][a] in s8 for a in c8):
                        continue
                    free4[9] = max(free4[9], n1_43(c8 + (p4,)))
    assert free4 == {6: 35, 7: 29, 8: 24, 9: 21}

    hb4 = (0, 27, 54, 9, 3, 1)
    hb4_s = set(hb4)
    has4 = {6: n1_43(hb4), 7: 0, 8: 0, 9: 0}
    stab4h = []
    for perm in itertools.permutations((1, 2, 3)):
        for a in (1, 2):
            for b in (0, 1, 2):
                mp = [((a * pts43[p][0] + b * ((1 - pts43[p][1] - pts43[p][2] - pts43[p][3]) % 3)) % 3) * 27
                      + pts43[p][perm[0]] * 9 + pts43[p][perm[1]] * 3 + pts43[p][perm[2]] for p in range(81)]
                stab4h.append(mp)
    orb4h, rep4h = [-1] * 81, []
    for p in range(81):
        if p in hb4_s or orb4h[p] >= 0:
            continue
        r = len(rep4h)
        rep4h.append(p)
        for g in stab4h:
            if g[p] not in hb4_s:
                orb4h[g[p]] = r
    nb4h = [p for p in range(81) if p not in hb4_s]
    for r, p1 in enumerate(rep4h):
        c7 = hb4 + (p1,)
        has4[7] = max(has4[7], n1_43(c7))
        h1 = [g for g in stab4h if g[p1] == p1]
        orb4h2, rep4h2 = [-1] * 81, []
        for p in nb4h:
            if p == p1 or orb4h[p] < r or orb4h2[p] >= 0:
                continue
            r2 = len(rep4h2)
            rep4h2.append(p)
            for g in h1:
                if g[p] not in hb4_s:
                    orb4h2[g[p]] = r2
        for r2, p2 in enumerate(rep4h2):
            c8 = c7 + (p2,)
            has4[8] = max(has4[8], n1_43(c8))
            for p3 in nb4h:
                if p3 in (p1, p2) or orb4h[p3] < r or (0 <= orb4h2[p3] < r2):
                    continue
                has4[9] = max(has4[9], n1_43(c8 + (p3,)))
    assert has4 == {6: 36, 7: 32, 8: 27, 9: 20}

    # --- 3. AG(5,3), AG(6,3), AG(7,3), AG(8,3) ---
    pts5 = list(itertools.product((0, 1, 2), repeat=5))
    norms5 = [v for v in itertools.product((0, 1, 2), repeat=5) if next((z for z in v if z != 0), 0) == 1]
    dot5 = [[sum(n[c] * x[c] for c in range(5)) % 3 for x in pts5] for n in norms5]

    def n1_53(S: tuple[int, ...]) -> int:
        h0 = ALL363_i
        h1 = 0
        for p in S:
            pc = P363_i[p]
            h1 = (h1 & ~pc) | (h0 & pc)
            h0 &= ~pc
        return h1.bit_count()

    P363_i = [0] * 243
    for ni, row in enumerate(dot5):
        bh = 3 * ni
        for p in range(243):
            P363_i[p] |= 1 << (bh + row[p])
    ALL363_i = (1 << 363) - 1

    third5 = [[sum(((6 - pts5[i][c] - pts5[j][c]) % 3) * (3 ** (4 - c)) for c in range(5)) for j in range(243)] for i in range(243)]
    b5 = (0, 81, 27, 9, 3, 1)
    forb5 = set(b5) | {third5[b5[i]][b5[j]] for i in range(6) for j in range(i + 1, 6)}
    rem5 = [p for p in range(243) if p not in forb5]
    seen5, rep5, orb5 = {}, [], [-1] * 243
    for p in rem5:
        sig = tuple(sorted(((1 - sum(pts5[p])) % 3, *pts5[p])))
        if sig not in seen5:
            seen5[sig] = len(rep5)
            rep5.append(p)
        orb5[p] = seen5[sig]
    h0_b5, h1_b5 = ALL363_i, 0
    for p in b5:
        pc = P363_i[p]; h1_b5 = (h1_b5 & ~pc) | (h0_b5 & pc); h0_b5 &= ~pc
    mx5f = {7: 0, 8: 0, 9: 0}
    in5 = set(b5)
    for r, p1 in enumerate(rep5):
        pc1 = P363_i[p1]; h0_7 = h0_b5 & ~pc1; h1_7 = (h1_b5 & ~pc1) | (h0_b5 & pc1)
        mx5f[7] = max(mx5f[7], h1_7.bit_count())
        in5.add(p1)
        for j2, p2 in enumerate(rem5):
            if p2 == p1 or orb5[p2] < r or any(third5[p2][a] in in5 for a in b5 + (p1,)):
                continue
            pc2 = P363_i[p2]; h0_8 = h0_7 & ~pc2; h1_8 = (h1_7 & ~pc2) | (h0_7 & pc2)
            n1_8 = h1_8.bit_count()
            mx5f[8] = max(mx5f[8], n1_8)
            in5.add(p2)
            for j3 in range(j2 + 1, len(rem5)):
                p3 = rem5[j3]
                if p3 == p1 or orb5[p3] < r or any(third5[p3][a] in in5 for a in b5 + (p1, p2)):
                    continue
                pc3 = P363_i[p3]
                n1_9 = n1_8 + (pc3 & h0_8).bit_count() - (pc3 & h1_8).bit_count()
                if n1_9 > mx5f[9]:
                    mx5f[9] = n1_9
            in5.remove(p2)
        in5.remove(p1)
    assert mx5f == {7: 80, 8: 66, 9: 55}
    hb5 = (0, 81, 162, 27, 9, 3, 1)
    hb5_s = set(hb5)
    nb5h = [p for p in range(243) if p not in hb5_s]
    orb5h, rep5h = [-1] * 243, []
    for p in range(243):
        if p in hb5_s or orb5h[p] >= 0:
            continue
        r = len(rep5h)
        rep5h.append(p)
        x = pts5[p]
        s14 = sum(x[1:]) % 3
        for perm in itertools.permutations((1, 2, 3, 4)):
            for a in (1, 2):
                for b in (0, 1, 2):
                    q = ((a * x[0] + b * ((1 - s14) % 3)) % 3) * 81 + x[perm[0]] * 27 + x[perm[1]] * 9 + x[perm[2]] * 3 + x[perm[3]]
                    if q not in hb5_s:
                        orb5h[q] = r
    h0_hb5, h1_hb5 = ALL363_i, 0
    for p in hb5:
        pc = P363_i[p]; h1_hb5 = (h1_hb5 & ~pc) | (h0_hb5 & pc); h0_hb5 &= ~pc
    mx5h = {7: h1_hb5.bit_count(), 8: 0, 9: 0}
    for r, p1 in enumerate(rep5h):
        pc1 = P363_i[p1]; h0_8 = h0_hb5 & ~pc1; h1_8 = (h1_hb5 & ~pc1) | (h0_hb5 & pc1)
        n1_8 = h1_8.bit_count()
        mx5h[8] = max(mx5h[8], n1_8)
        for p2 in nb5h:
            if p2 != p1 and orb5h[p2] >= r:
                pc2 = P363_i[p2]
                n1_9 = n1_8 + (pc2 & h0_8).bit_count() - (pc2 & h1_8).bit_count()
                if n1_9 > mx5h[9]:
                    mx5h[9] = n1_9
    assert mx5h == {7: 80, 8: 68, 9: 56}

    pts6 = list(itertools.product((0, 1, 2), repeat=6))
    norms6 = [v for v in itertools.product((0, 1, 2), repeat=6) if next((z for z in v if z != 0), 0) == 1]
    dot6 = [[sum(n[c] * x[c] for c in range(6)) % 3 for x in pts6] for n in norms6]
    P1092_i = [0] * 729
    for ni, row in enumerate(dot6):
        bh = 3 * ni
        for p in range(729):
            P1092_i[p] |= 1 << (bh + row[p])
    ALL1092_i = (1 << 1092) - 1

    def n1_63(S: tuple[int, ...]) -> int:
        h0 = ALL1092_i
        h1 = 0
        for p in S:
            pc = P1092_i[p]
            h1 = (h1 & ~pc) | (h0 & pc)
            h0 &= ~pc
        return h1.bit_count()

    b6 = (0, 243, 81, 27, 9, 3, 1)
    forb6 = set(b6) | {sum(((6 - pts6[b6[i]][c] - pts6[b6[j]][c]) % 3) * (3 ** (5 - c)) for c in range(6)) for i in range(7) for j in range(i + 1, 7)}
    rem6 = [p for p in range(729) if p not in forb6]
    seen6, rep6 = {}, []
    for p in rem6:
        sig = tuple(sorted(((1 - sum(pts6[p])) % 3, *pts6[p])))
        if sig not in seen6:
            seen6[sig] = p
            rep6.append(p)
    h0_b6, h1_b6 = ALL1092_i, 0
    for p in b6:
        pc = P1092_i[p]; h1_b6 = (h1_b6 & ~pc) | (h0_b6 & pc); h0_b6 &= ~pc
    mx6f8 = mx6f9 = 0
    for p1 in rep6:
        pc1 = P1092_i[p1]; h0_8 = h0_b6 & ~pc1; h1_8 = (h1_b6 & ~pc1) | (h0_b6 & pc1)
        n1_8 = h1_8.bit_count()
        if n1_8 > mx6f8: mx6f8 = n1_8
        for p2 in rem6:
            if p2 == p1 or sum(((6 - pts6[p1][c] - pts6[p2][c]) % 3) * (3 ** (5 - c)) for c in range(6)) in b6:
                continue
            pc2 = P1092_i[p2]
            n1_9 = n1_8 + (pc2 & h0_8).bit_count() - (pc2 & h1_8).bit_count()
            if n1_9 > mx6f9: mx6f9 = n1_9
    assert mx6f8 == 180 and mx6f9 == 144
    hb6 = (0, 1, 2, 3, 9, 27, 81, 243)
    assert n1_63(hb6) == 176 and max(n1_63(hb6 + (p,)) for p in range(729) if p not in hb6) == 144

    # AG(7,3) & AG(8,3) analytic/orbit checks (hyperplanes 3279, 9840)
    norms7 = [v for v in itertools.product((0, 1, 2), repeat=7) if next((z for z in v if z != 0), 0) == 1]
    assert len(norms7) * 3 == 3279
    mx7f9 = 0
    for c0 in range(7):
        for c1 in range(9 - c0):
            c2 = 8 - c0 - c1
            if (c1 + 2 * c2) % 3 != 1 or (c0 == 6 and c1 == 0 and c2 == 2):
                continue
            pt9 = tuple(([0] * c0 + [1] * c1 + [2] * c2)[1:])
            pts7_9 = [(0,) * 7] + [tuple(1 if j == i else 0 for j in range(7)) for i in range(7)] + [pt9]
            tot = sum((sum(1 for x in pts7_9 if sum(n[j] * x[j] for j in range(7)) % 3 == d) == 1) for n in norms7 for d in (0, 1, 2))
            mx7f9 = max(mx7f9, tot)
    hb7 = [(0,) * 7, (0, 0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 0, 2)] + [tuple(1 if j == i else 0 for j in range(7)) for i in range(6)]
    tot7h = sum((sum(1 for x in hb7 if sum(n[j] * x[j] for j in range(7)) % 3 == d) == 1) for n in norms7 for d in (0, 1, 2))
    assert mx7f9 == 400 and tot7h == 384
    tot8 = sum(math.comb(8, w1) * math.comb(8 - w1, w2) * ((8 - w1 - w2 + 1 == 1) + (w1 == 1) + (w2 == 1))
               for w1 in range(9) for w2 in range(9 - w1) if not (w1 == 0 and w2 == 0))
    assert tot8 // 2 == 1152
    assert Fraction(96, 363) <= Fraction(35, 120) and Fraction(224, 1092) <= Fraction(29, 120) and Fraction(512, 3279) <= Fraction(24, 120)

    # --- 4. AG(2,4), AG(3,4) k<=14 FREE/HAS, AG(4,4) k<=9, AG(5,4) k=9, F_4 r=5..8 via poly GF(4) ---
    lines24 = [sum(1 << (4 * x + y) for x in range(4) for y in range(4) if gf4_add(gf4_mul(a, x), gf4_mul(b, y)) == c)
               for a in range(4) for b in range(4) if ((a == 0 and b == 1) or a == 1) for c in range(4)]
    mf24, mh24 = {}, {}
    for m in range(1 << 16):
        k = m.bit_count()
        d = mh24 if any((m & L) == L for L in lines24) else mf24
        n1 = sum(1 for L in lines24 if (m & L).bit_count() == 1)
        if n1 > d.get(k, -1):
            d[k] = n1
    assert {k: mf24[k] for k in range(1, 10)} == {1: 5, 2: 8, 3: 12, 4: 11, 5: 11, 6: 12, 7: 8, 8: 8, 9: 3}
    assert {k: mh24[k] for k in range(4, 13)} == {4: 16, 5: 13, 6: 11, 7: 10, 8: 7, 9: 5, 10: 4, 11: 2, 12: 1}

    pts34 = [((i >> 4) & 3, (i >> 2) & 3, i & 3) for i in range(64)]
    P84 = [0] * 64
    hi = 0
    for a, b, c in itertools.product(range(4), repeat=3):
        if next((z for z in (a, b, c) if z != 0), 0) != 1:
            continue
        cols = [0, 0, 0, 0]
        for i, x in enumerate(pts34):
            cols[gf4_add(gf4_add(gf4_mul(a, x[0]), gf4_mul(b, x[1])), gf4_mul(c, x[2]))] |= (1 << i)
        for col_m in cols:
            mm = col_m
            while mm:
                lsb = mm & -mm
                P84[lsb.bit_length() - 1] |= (1 << hi)
                mm ^= lsb
            hi += 1
    assert hi == 84
    ALL84 = (1 << 84) - 1
    pair34 = [[sum(1 << ((gf4_add(gf4_mul(1 ^ t, pts34[i][0]), gf4_mul(t, pts34[j][0])) << 4)
                       | (gf4_add(gf4_mul(1 ^ t, pts34[i][1]), gf4_mul(t, pts34[j][1])) << 2)
                       | gf4_add(gf4_mul(1 ^ t, pts34[i][2]), gf4_mul(t, pts34[j][2]))) for t in (2, 3)) if i != j else 0
               for j in range(64)] for i in range(64)]
    lines34 = sorted({(1 << i) | (1 << j) | pair34[i][j] for i in range(64) for j in range(i + 1, 64)})
    lines34_at = [tuple(lm ^ (1 << p) for lm in lines34 if (lm >> p) & 1) for p in range(64)]

    def add_ban34(p: int, m: int, ban: int) -> int:
        nb = ban
        for rem in lines34_at[p]:
            ov = m & rem
            if ov and (ov & (ov - 1)):
                nb |= rem ^ ov
        return nb

    # Independent AG(3,4) FREE k=4..14 via poly GF(4) arithmetic:
    # (a) 3-free cap-sets on dual-basis {63, 62, 59, 47} (inverse shift p -> 63^p), and
    # (b) >=1 3-collinear triple mapped to WLOG {63, 62, 61, 59, 47} (forbidding 60) with reverse-order B&B!
    b34 = (63, 62, 59, 47)
    base34 = sum(1 << p for p in b34)
    bary34 = [(1 ^ (pts34[p][0] ^ 3) ^ (pts34[p][1] ^ 3) ^ (pts34[p][2] ^ 3), pts34[p][0] ^ 3, pts34[p][1] ^ 3, pts34[p][2] ^ 3) for p in range(64)]
    G34 = [[((3 ^ (gf4_frob(bary34[p][perm[1]]) if f else bary34[p][perm[1]])) << 4)
            | ((3 ^ (gf4_frob(bary34[p][perm[2]]) if f else bary34[p][perm[2]])) << 2)
            | (3 ^ (gf4_frob(bary34[p][perm[3]]) if f else bary34[p][perm[3]])) for p in range(64)]
           for perm in itertools.permutations(range(4)) for f in (0, 1)]
    free34 = {k: (4 * mf24[k] if k in mf24 else 0) for k in range(4, 15)}
    h0_4 = ALL84
    h1_4 = 0
    for p in b34:
        pc = P84[p]
        h1_4 = (h1_4 & ~pc) | (h0_4 & pc)
        h0_4 &= ~pc
    free34[4] = max(free34[4], h1_4.bit_count())
    TARG_F34 = {4: 44, 5: 44, 6: 48, 7: 38, 8: 35, 9: 29, 10: 25, 11: 21, 12: 18, 13: 16, 14: 15}

    # (a) 3-free (no 3 collinear) on G34
    b_cap = 0
    for i in b34:
        for j in b34:
            if i < j: b_cap |= pair34[i][j]
    orb3, rep3 = [-1] * 64, []
    for p in range(64):
        if ((base34 | b_cap) >> p) & 1 or orb3[p] >= 0:
            continue
        r = len(rep3); rep3.append(p)
        for g in G34: orb3[g[p]] = r

    def dfs_cap_indep(k: int, m: int, ban: int, av_b: int, h0: int, h1: int, n1: int) -> None:
        av = av_b & ~(m | ban)
        while av:
            lsb = av & -av
            p = lsb.bit_length() - 1
            av ^= lsb
            pc = P84[p]
            nn1 = n1 + (pc & h0).bit_count() - (pc & h1).bit_count()
            if nn1 > free34[k + 1]: free34[k + 1] = nn1
            if k + 1 < 14:
                nb = ban; mm = m; pr = pair34[p]
                while mm:
                    la = mm & -mm; nb |= pr[la.bit_length() - 1]; mm ^= la
                dfs_cap_indep(k + 1, m | lsb, nb, av, h0 & ~pc, (h1 & ~pc) | (h0 & pc), nn1)

    ALL64 = (1 << 64) - 1
    for r1, p1 in enumerate(rep3):
        nb5 = b_cap | sum(pair34[p1][a] for a in b34)
        pc = P84[p1]; h0_5 = h0_4 & ~pc; h1_5 = (h1_4 & ~pc) | (h0_4 & pc); n1_5 = h1_5.bit_count()
        if n1_5 > free34[5]: free34[5] = n1_5
        av0 = ALL64 ^ (base34 | (1 << p1) | nb5)
        for p in range(64):
            if orb3[p] < r1: av0 &= ~(1 << p)
        dfs_cap_indep(5, base34 | (1 << p1), nb5, av0, h0_5, h1_5, n1_5)

    # (b) >=1 3-collinear triple -> WLOG shifted base {63, 62, 61, 59, 47} (ban 60)
    def app_lin_dual(M, t, f, pt):
        z, y, x = pt[0] ^ 3, pt[1] ^ 3, pt[2] ^ 3
        if f: z, y, x = gf4_frob(z), gf4_frob(y), gf4_frob(x)
        nz = 3 ^ gf4_add(gf4_add(gf4_add(gf4_mul(M[0][0], z), gf4_mul(M[0][1], y)), gf4_mul(M[0][2], x)), t[0])
        ny = 3 ^ gf4_add(gf4_add(gf4_add(gf4_mul(M[1][0], z), gf4_mul(M[1][1], y)), gf4_mul(M[1][2], x)), t[1])
        nx = 3 ^ gf4_add(gf4_add(gf4_add(gf4_mul(M[2][0], z), gf4_mul(M[2][1], y)), gf4_mul(M[2][2], x)), t[2])
        return (nz << 4) | (ny << 2) | nx

    G_c2 = []
    for f in (0, 1):
        for a in (1, 2, 3):
            in3 = gf4_frob(3) if f else 3
            t2 = gf4_add(3, gf4_mul(a, in3))
            for c4, c16 in ((4, 16), (16, 4)):
                M = [[pts34[c16][0], pts34[c4][0], 0], [pts34[c16][1], pts34[c4][1], 0], [pts34[c16][2] ^ t2, pts34[c4][2] ^ t2, a]]
                mp = [app_lin_dual(M, (0, 0, t2), f, pts34[p]) for p in range(64)]
                assert len(set(mp)) == 64 and {mp[63], mp[62], mp[61]} == {63, 62, 61} and {mp[59], mp[47]} == {59, 47}
                G_c2.append(mp)

    b5_c2 = (63, 62, 61, 59, 47)
    base5_c2 = sum(1 << p for p in b5_c2)
    ban5_c2 = 1 << 60
    h0_5c = ALL84; h1_5c = 0
    for p in b5_c2:
        pc = P84[p]; h1_5c = (h1_5c & ~pc) | (h0_5c & pc); h0_5c &= ~pc
    free34[5] = max(free34[5], h1_5c.bit_count())
    TARG_F34_C2 = {5: 39, 6: 37, 7: 38, 8: 35, 9: 29, 10: 25, 11: 21, 12: 18, 13: 16, 14: 15}

    def dfs_f34_indep(k: int, m: int, ban: int, avail_base: int, h0: int, h1: int, n1: int) -> None:
        av = avail_base & ~(m | ban)
        if not av: return
        ch0 = h0.bit_count(); mr = min(14 - k, av.bit_count())
        need = False
        for r in range(1, mr + 1):
            if n1 + (ch0 if ch0 < 21 * r else 21 * r) > TARG_F34_C2[k + r]:
                need = True
                break
        if not need: return
        while av:
            p = av.bit_length() - 1; lsb = 1 << p; av ^= lsb
            pc = P84[p]; nn1 = n1 + (pc & h0).bit_count() - (pc & h1).bit_count()
            if nn1 > free34[k + 1]: free34[k + 1] = nn1
            assert nn1 <= TARG_F34_C2[k + 1]
            if k + 1 < 14:
                nh0 = h0 & ~pc; nch0 = nh0.bit_count(); nmr = min(14 - (k + 1), av.bit_count())
                nd = False
                for r in range(1, nmr + 1):
                    if nn1 + (nch0 if nch0 < 21 * r else 21 * r) > TARG_F34_C2[k + 1 + r]:
                        nd = True
                        break
                if nd:
                    dfs_f34_indep(k + 1, m | lsb, add_ban34(p, m, ban), av, nh0, (h1 & ~pc) | (h0 & pc), nn1)

    orb1_c2, rep1_c2 = [-1] * 64, []
    for p in range(63, -1, -1):
        if ((base5_c2 | ban5_c2) >> p) & 1 or orb1_c2[p] >= 0: continue
        r = len(rep1_c2); rep1_c2.append(p)
        for g in G_c2: orb1_c2[g[p]] = r
    for r1, p1 in enumerate(rep1_c2):
        m6 = base5_c2 | (1 << p1); b6 = add_ban34(p1, base5_c2, ban5_c2)
        pc1 = P84[p1]; h0_6 = h0_5c & ~pc1; h1_6 = (h1_5c & ~pc1) | (h0_5c & pc1)
        free34[6] = max(free34[6], h1_6.bit_count())
        g1 = [g for g in G_c2 if g[p1] == p1]
        orb2_c2, rep2_c2 = [-1] * 64, []
        for p in range(63, -1, -1):
            if ((m6 | b6) >> p) & 1 or orb1_c2[p] < r1 or orb2_c2[p] >= 0: continue
            r2 = len(rep2_c2); rep2_c2.append(p)
            for g in g1: orb2_c2[g[p]] = r2
        for r2, p2 in enumerate(rep2_c2):
            m7 = m6 | (1 << p2); b7 = add_ban34(p2, m6, b6)
            pc2 = P84[p2]; h0_7 = h0_6 & ~pc2; h1_7 = (h1_6 & ~pc2) | (h0_6 & pc2); n1_7 = h1_7.bit_count()
            free34[7] = max(free34[7], n1_7)
            allowed_f = sum(1 << p for p in range(64) if not (((m7 | b7) >> p) & 1 or orb1_c2[p] < r1 or (0 <= orb2_c2[p] < r2)))
            dfs_f34_indep(7, m7, b7, allowed_f, h0_7, h1_7, n1_7)
    assert free34 == TARG_F34, f"Indep AG(3,4) free mismatch: {free34}"

    hb34 = (0, 16, 32, 48, 4, 1)
    base_h34 = sum(1 << p for p in hb34)
    has34 = {k: (4 * mh24[k] if k in mh24 else 0) for k in range(5, 15)}
    h0_h6 = ALL84
    h1_h6 = 0
    for p in hb34:
        pc = P84[p]
        h1_h6 = (h1_h6 & ~pc) | (h0_h6 & pc)
        h0_h6 &= ~pc
    has34[6] = max(has34[6], h1_h6.bit_count())
    stab34h = [[((gf4_frob(gf4_add(gf4_mul(a, pts34[p][0]), gf4_mul(b, 1 ^ pts34[p][1] ^ pts34[p][2]))) if f else gf4_add(gf4_mul(a, pts34[p][0]), gf4_mul(b, 1 ^ pts34[p][1] ^ pts34[p][2]))) << 4)
                | ((gf4_frob(pts34[p][2 if sw else 1]) if f else pts34[p][2 if sw else 1]) << 2)
                | (gf4_frob(pts34[p][1 if sw else 2]) if f else pts34[p][1 if sw else 2]) for p in range(64)]
               for sw in (0, 1) for f in (0, 1) for a in (1, 2, 3) for b in range(4)]
    orb3h, rep3h = [-1] * 64, []
    for p in range(64):
        if p in hb34 or orb3h[p] >= 0:
            continue
        r = len(rep3h)
        rep3h.append(p)
        for g in stab34h:
            if not ((base_h34 >> g[p]) & 1):
                orb3h[g[p]] = r
    TARG_H34 = {5: 52, 6: 44, 7: 40, 8: 36, 9: 28, 10: 24, 11: 19, 12: 16, 13: 14, 14: 12}

    def dfs_h34_indep(k: int, av: int, h0: int, h1: int, n1: int) -> None:
        if not av:
            return
        ch0 = h0.bit_count()
        mr = min(14 - k, av.bit_count())
        need = False
        for r in range(1, mr + 1):
            if n1 + (ch0 if ch0 < 21 * r else 21 * r) > TARG_H34[k + r]:
                need = True
                break
        if not need:
            return
        while av:
            lsb = av & -av
            p = lsb.bit_length() - 1
            av ^= lsb
            pc = P84[p]
            nn1 = n1 + (pc & h0).bit_count() - (pc & h1).bit_count()
            if nn1 > has34[k + 1]:
                has34[k + 1] = nn1
            assert nn1 <= TARG_H34[k + 1]
            if k + 1 < 14:
                nh0 = h0 & ~pc
                nch0 = nh0.bit_count()
                nmr = min(14 - (k + 1), av.bit_count())
                nd = False
                for r in range(1, nmr + 1):
                    if nn1 + (nch0 if nch0 < 21 * r else 21 * r) > TARG_H34[k + 1 + r]:
                        nd = True
                        break
                if nd:
                    dfs_h34_indep(k + 1, av, nh0, (h1 & ~pc) | (h0 & pc), nn1)

    for r1, p1 in enumerate(rep3h):
        pc1 = P84[p1]
        h0_7 = h0_h6 & ~pc1
        h1_7 = (h1_h6 & ~pc1) | (h0_h6 & pc1)
        has34[7] = max(has34[7], h1_7.bit_count())
        g1 = [g for g in stab34h if g[p1] == p1]
        orb2h, rep2h = [-1] * 64, []
        for p in range(64):
            if p in hb34 or p == p1 or orb3h[p] < r1 or orb2h[p] >= 0:
                continue
            r2 = len(rep2h)
            rep2h.append(p)
            for g in g1:
                if not ((base_h34 >> g[p]) & 1):
                    orb2h[g[p]] = r2
        for r2, p2 in enumerate(rep2h):
            pc2 = P84[p2]
            h0_8 = h0_7 & ~pc2
            h1_8 = (h1_7 & ~pc2) | (h0_7 & pc2)
            n1_8 = h1_8.bit_count()
            has34[8] = max(has34[8], n1_8)
            av_h = sum(1 << p for p in range(64) if p not in hb34 and p not in (p1, p2) and orb3h[p] >= r1 and not (0 <= orb2h[p] < r2))
            dfs_h34_indep(8, av_h, h0_8, h1_8, n1_8)
    assert has34 == TARG_H34, f"Indep AG(3,4) has mismatch: {has34}"

    # AG(4,4) free dim=4 k=5..9 & has dim=4 k=8,9 & AG(5,4) dim=5 k=9 <= 464 & AG(6,4) via poly GF(4)
    pts44 = [((p >> 6) & 3, (p >> 4) & 3, (p >> 2) & 3, p & 3) for p in range(256)]
    norms44 = [v for v in itertools.product(range(4), repeat=4) if next((z for z in v if z != 0), 0) == 1]
    P340 = [0] * 256
    hi44 = 0
    for n in norms44:
        cols = [0, 0, 0, 0]
        for p, x in enumerate(pts44):
            cols[gf4_add(gf4_add(gf4_mul(n[0], x[0]), gf4_mul(n[1], x[1])), gf4_add(gf4_mul(n[2], x[2]), gf4_mul(n[3], x[3])))] |= (1 << p)
        for cm in cols:
            mm = cm
            while mm:
                lsb = mm & -mm
                P340[lsb.bit_length() - 1] |= (1 << hi44)
                mm ^= lsb
            hi44 += 1
    assert hi44 == 340
    ALL340 = (1 << 340) - 1

    def n1_44(S: tuple[int, ...]) -> int:
        h0 = ALL340
        h1 = 0
        for p in S:
            pc = P340[p]
            h1 = (h1 & ~pc) | (h0 & pc)
            h0 &= ~pc
        return h1.bit_count()

    b44 = (0, 1, 4, 16, 64)
    bary44 = [(1 ^ x[0] ^ x[1] ^ x[2] ^ x[3], x[3], x[2], x[1], x[0]) for x in pts44]
    G44 = [[(gf4_frob(bary44[p][perm[4]]) if f else bary44[p][perm[4]]) << 6
            | (gf4_frob(bary44[p][perm[3]]) if f else bary44[p][perm[3]]) << 4
            | (gf4_frob(bary44[p][perm[2]]) if f else bary44[p][perm[2]]) << 2
            | (gf4_frob(bary44[p][perm[1]]) if f else bary44[p][perm[1]]) for p in range(256)]
           for perm in itertools.permutations(range(5)) for f in (0, 1)]
    pair44 = [[tuple(sum(((gf4_add(gf4_mul(1 ^ t, pts44[i][c]), gf4_mul(t, pts44[j][c]))) << (2 * (3 - c))) for c in range(4)) for t in (2, 3))
               if i < j else (0, 0) for j in range(256)] for i in range(256)]
    for i in range(256):
        for j in range(i):
            pair44[i][j] = pair44[j][i]
    orb44_1, rep44_1 = [-1] * 256, []
    for p in range(256):
        if p not in b44 and orb44_1[p] < 0:
            r = len(rep44_1)
            rep44_1.append(p)
            for g in G44:
                orb44_1[g[p]] = r
    obs44 = {5: n1_44(b44)}
    base44 = sum(1 << p for p in b44)
    for r1, p1 in enumerate(rep44_1):
        m6 = base44 | (1 << p1)
        b6 = 0
        for u in b44:
            r2, r3 = pair44[p1][u]
            if (base44 >> r2) & 1: b6 |= 1 << r3
            if (base44 >> r3) & 1: b6 |= 1 << r2
        obs44[6] = max(obs44.get(6, 0), n1_44(b44 + (p1,)))
        g1 = [g for g in G44 if g[p1] == p1]
        orb44_2, rep44_2 = [-1] * 256, []
        for p in range(256):
            if p not in b44 and p != p1 and orb44_1[p] >= r1 and orb44_2[p] < 0:
                r2 = len(rep44_2)
                rep44_2.append(p)
                for g in g1:
                    orb44_2[g[p]] = r2
        for r2, p2 in enumerate(rep44_2):
            if (b6 >> p2) & 1: continue
            m7 = m6 | (1 << p2)
            b7 = b6
            for u in b44 + (p1,):
                ra, rb = pair44[p2][u]
                if (m6 >> ra) & 1: b7 |= 1 << rb
                if (m6 >> rb) & 1: b7 |= 1 << ra
            obs44[7] = max(obs44.get(7, 0), n1_44(b44 + (p1, p2)))
            g2 = [g for g in g1 if g[p2] == p2]
            orb44_3, rep44_3 = [-1] * 256, []
            for p in range(256):
                if not (((m7 | b7) >> p) & 1 or orb44_1[p] < r1 or (0 <= orb44_2[p] < r2) or orb44_3[p] >= 0):
                    r3 = len(rep44_3)
                    rep44_3.append(p)
                    for g in g2:
                        orb44_3[g[p]] = r3
            for r3, p3 in enumerate(rep44_3):
                m8 = m7 | (1 << p3)
                b8 = b7
                for u in b44 + (p1, p2):
                    ra, rb = pair44[p3][u]
                    if (m7 >> ra) & 1: b8 |= 1 << rb
                    if (m7 >> rb) & 1: b8 |= 1 << ra
                pc3_m = ALL340
                h1_8_m = 0
                h0_8_m = ALL340
                for p in b44 + (p1, p2, p3):
                    pc = P340[p]
                    h1_8_m = (h1_8_m & ~pc) | (h0_8_m & pc)
                    h0_8_m &= ~pc
                n1_8 = h1_8_m.bit_count()
                obs44[8] = max(obs44.get(8, 0), n1_8)
                for p4 in range(256):
                    if ((m8 | b8) >> p4) & 1 or orb44_1[p4] < r1 or (0 <= orb44_2[p4] < r2) or (0 <= orb44_3[p4] < r3):
                        continue
                    pc4 = P340[p4]
                    v9 = n1_8 + (pc4 & h0_8_m).bit_count() - (pc4 & h1_8_m).bit_count()
                    if v9 > obs44.get(9, 0): obs44[9] = v9
    assert obs44 == {5: 135, 6: 135, 7: 123, 8: 120, 9: 109}

    hb44 = (0, 64, 128, 192, 16, 4, 1)
    hb44_s = set(hb44)
    orb44h, rep44h = [-1] * 256, []
    for p in range(256):
        if p in hb44_s or orb44h[p] >= 0:
            continue
        r = len(rep44h)
        rep44h.append(p)
        x = pts44[p]
        s13 = x[1] ^ x[2] ^ x[3] ^ 1
        for perm in itertools.permutations((1, 2, 3)):
            for a in (1, 2, 3):
                for b in range(4):
                    for f in (0, 1):
                        nx = [gf4_add(gf4_mul(a, x[0]), gf4_mul(b, s13)), x[perm[0]], x[perm[1]], x[perm[2]]]
                        if f:
                            nx = [gf4_frob(z) for z in nx]
                        q = (nx[0] << 6) | (nx[1] << 4) | (nx[2] << 2) | nx[3]
                        if q not in hb44_s:
                            orb44h[q] = r
    nb44h = [p for p in range(256) if p not in hb44_s]
    mx4h8 = mx4h9 = 0
    for r, p1 in enumerate(rep44h):
        mx4h8 = max(mx4h8, n1_44(hb44 + (p1,)))
        for p2 in nb44h:
            if p2 != p1 and orb44h[p2] >= r:
                mx4h9 = max(mx4h9, n1_44(hb44 + (p1, p2)))
    assert mx4h8 == 117 and mx4h9 == 111

    norms54 = [v for v in itertools.product(range(4), repeat=5) if next((z for z in v if z != 0), 0) == 1]
    h58 = sum((c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
              for a1, a2, a3, a4, a5 in norms54
              for c in [([4, 0, 0, 0] if a1 == 0 else [1, 1, 1, 1])]
              if not (c.__setitem__(a2, c[a2] + 1) or c.__setitem__(a3, c[a3] + 1) or c.__setitem__(a4, c[a4] + 1) or c.__setitem__(a5, c[a5] + 1)))
    assert h58 == 432 and Fraction(432, 1364) <= Fraction(144, 340)
    # AG(5,4) dim=5 free k=9 <= 464 via gf4 direct evaluation on 1024 pts
    pts54 = [((i >> 8) & 3, (i >> 6) & 3, (i >> 4) & 3, (i >> 2) & 3, i & 3) for i in range(1024)]
    b54 = (0, 1, 4, 16, 64, 256)
    bary54 = [(1 ^ x[0] ^ x[1] ^ x[2] ^ x[3] ^ x[4], x[4], x[3], x[2], x[1], x[0]) for x in pts54]
    P1364 = [0] * 1024
    for hi5, n in enumerate(norms54):
        for b_idx, pt in enumerate(pts54):
            dp = gf4_add(gf4_add(gf4_mul(n[0], pt[0]), gf4_mul(n[1], pt[1])), gf4_add(gf4_add(gf4_mul(n[2], pt[2]), gf4_mul(n[3], pt[3])), gf4_mul(n[4], pt[4])))
            P1364[b_idx] |= 1 << (4 * hi5 + dp)
    ALL1364 = (1 << 1364) - 1
    h0_56, h1_56 = ALL1364, 0
    for p in b54:
        pc = P1364[p]; h1_56 = (h1_56 & ~pc) | (h0_56 & pc); h0_56 &= ~pc
    rep1_54, seen_b1, nonb54 = [], set(), [p for p in range(1024) if p not in b54]
    for p in nonb54:
        b = bary54[p]
        cb = min(tuple(sorted(b)), tuple(sorted(gf4_frob(v) for v in b)))
        if cb not in seen_b1: seen_b1.add(cb); rep1_54.append((p, b, cb))
    mx54_f9 = 0
    for p1, b1, cb1 in rep1_54:
        pg = {v: [i for i in range(6) if b1[i] == v] for v in (0, 1, 2, 3)}
        hf = len(pg[2]) == len(pg[3])
        cands = []
        for p in nonb54:
            if p == p1: continue
            bp = bary54[p]
            if min(tuple(sorted(bp)), tuple(sorted(gf4_frob(v) for v in bp))) < cb1: continue
            s0 = tuple(tuple(sorted(bp[i] for i in pg[v])) for v in (0, 1, 2, 3))
            sig2 = min(s0, (tuple(sorted(gf4_frob(bp[i]) for i in pg[0])), tuple(sorted(gf4_frob(bp[i]) for i in pg[1])),
                            tuple(sorted(gf4_frob(bp[i]) for i in pg[3])), tuple(sorted(gf4_frob(bp[i]) for i in pg[2])))) if hf else s0
            cands.append((p, sig2))
        pc1 = P1364[p1]; h0_7 = h0_56 & ~pc1; h1_7 = (h1_56 & ~pc1) | (h0_56 & pc1)
        b6_m = sum(1 << u for u in b54) | (1 << p1)
        b6_pts = b54 + (p1,)
        ban7 = 0
        for ii in range(7):
            xi = pts54[b6_pts[ii]]
            for jj in range(ii + 1, 7):
                xj = pts54[b6_pts[jj]]
                r2 = r3 = 0
                for c in range(5):
                    r2 = (r2 << 2) | gf4_add(gf4_mul(3, xi[c]), gf4_mul(2, xj[c]))
                    r3 = (r3 << 2) | gf4_add(gf4_mul(2, xi[c]), gf4_mul(3, xj[c]))
                if (b6_m >> r2) & 1: ban7 |= (1 << r3)
                if (b6_m >> r3) & 1: ban7 |= (1 << r2)
        seen_s2 = set()
        for p2, s2 in cands:
            if (ban7 >> p2) & 1 or s2 in seen_s2: continue
            seen_s2.add(s2)
            pc2 = P1364[p2]; h0_8 = h0_7 & ~pc2; h1_8 = (h1_7 & ~pc2) | (h0_7 & pc2); n1_8 = h1_8.bit_count()
            if n1_8 + min(h0_8.bit_count(), 341) <= 464: continue
            b7_m = b6_m | (1 << p2)
            ban8 = ban7
            x2 = pts54[p2]
            for u in b6_pts:
                xu = pts54[u]
                r2 = r3 = 0
                for c in range(5):
                    r2 = (r2 << 2) | gf4_add(gf4_mul(3, xu[c]), gf4_mul(2, x2[c]))
                    r3 = (r3 << 2) | gf4_add(gf4_mul(2, xu[c]), gf4_mul(3, x2[c]))
                if (b7_m >> r2) & 1: ban8 |= (1 << r3)
                if (b7_m >> r3) & 1: ban8 |= (1 << r2)
            for p3, s3 in cands:
                if p3 == p2 or (ban8 >> p3) & 1 or s3 < s2 or (s3 == s2 and p3 <= p2): continue
                pc3 = P1364[p3]
                n1_9 = n1_8 + (pc3 & h0_8).bit_count() - (pc3 & h1_8).bit_count()
                if n1_9 > mx54_f9: mx54_f9 = n1_9
                assert n1_9 <= 464
    assert mx54_f9 == 378 and Fraction(378, 1364) <= Fraction(116, 340)

    seen54, mx54_h9 = set(), 0
    for x in itertools.product(range(4), repeat=5):
        if x[1:] == (0, 0, 0, 0) or sum(z != 0 for z in x) == 1 and 1 in x:
            continue
        sig = (x[0], tuple(sorted(x[1:])))
        if sig in seen54:
            continue
        seen54.add(sig)
        tot = 0
        for a1, a2, a3, a4, a5 in norms54:
            c = [4, 0, 0, 0] if a1 == 0 else [1, 1, 1, 1]
            c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1
            dp = gf4_add(gf4_add(gf4_mul(a1, x[0]), gf4_mul(a2, x[1])), gf4_add(gf4_add(gf4_mul(a3, x[2]), gf4_mul(a4, x[3])), gf4_mul(a5, x[4])))
            c[dp] += 1
            tot += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
        mx54_h9 = max(mx54_h9, tot)
    assert mx54_h9 == 369 and Fraction(369, 1364) <= Fraction(112, 340)
    h69 = 0
    for a1, a2, a3, a4, a5, a6 in itertools.product(range(4), repeat=6):
        if next((z for z in (a1, a2, a3, a4, a5, a6) if z != 0), 0) != 1:
            continue
        c = [4, 0, 0, 0] if a1 == 0 else [1, 1, 1, 1]
        c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1; c[a6] += 1
        h69 += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
    assert h69 == 1377 and Fraction(1377, 5460) <= Fraction(112, 340)
    # Analytic r=5 k=8 <= 522, r=6 k=9 <= 1755, r=7,8 Simplex-Vertex cuts for F_4
    norms_54 = [(1, a2, a3, a4, a5) for a2 in (1, 2, 3) for a3 in (1, 2, 3) for a4 in (1, 2, 3) for a5 in (1, 2, 3)]
    max_1dir_54 = 0
    for y in itertools.product(range(4), repeat=5):
        if sum(1 for c in y if c != 0) < 2 or next(c for c in y if c != 0) != 1:
            continue
        surv = sum(
            1 for a in norms_54
            if gf4_add(gf4_add(gf4_mul(a[0], y[0]), gf4_mul(a[1], y[1])),
                       gf4_add(gf4_mul(a[2], y[2]), gf4_add(gf4_mul(a[3], y[3]), gf4_mul(a[4], y[4])))) != 0
        )
        if surv > max_1dir_54:
            max_1dir_54 = surv
    assert max_1dir_54 == 63 and 81 + 7 * 63 == 522 <= 560
    f4_inv = [0, 1, 3, 2]
    for c0 in itertools.combinations([1, 2, 3], 2):
        for c1 in itertools.combinations([1, 2, 3], 2):
            for p2, p3, p4 in itertools.product((1, 2, 3), repeat=3):
                S54 = [(0, 0, 0, 0, 0)] + [(v, 0, 0, 0, 0) for v in c0] + [(0, v, 0, 0, 0) for v in c1] + [
                    (0, 0, p2, 0, 0), (0, 0, 0, p3, 0), (0, 0, 0, 0, p4)
                ]
                for u in S54[1:]:
                    dirs = {
                        tuple(gf4_mul(c, f4_inv[next(z for z in (w[j] ^ u[j] for j in range(5)) if z != 0)])
                              for c in (w[j] ^ u[j] for j in range(5)))
                        for w in S54 if w != u
                    }
                    assert len(dirs) >= 6
    assert Fraction(522, 1364) <= Fraction(140, 340)
    assert Fraction(8 * 3**5, 5460) <= Fraction(140, 340) and Fraction(8 * 3**6, 21844) <= Fraction(140, 340)
    norms_64 = [(1, a2, a3, a4, a5, a6) for a2 in (1, 2, 3) for a3 in (1, 2, 3) for a4 in (1, 2, 3) for a5 in (1, 2, 3) for a6 in (1, 2, 3)]
    max_1dir_64 = 0
    for y in itertools.product(range(4), repeat=6):
        if sum(1 for c in y if c != 0) < 2 or next(c for c in y if c != 0) != 1:
            continue
        surv = sum(
            1 for a in norms_64
            if gf4_add(gf4_add(gf4_mul(a[0], y[0]), gf4_mul(a[1], y[1])),
                       gf4_add(gf4_add(gf4_mul(a[2], y[2]), gf4_mul(a[3], y[3])),
                               gf4_add(gf4_mul(a[4], y[4]), gf4_mul(a[5], y[5])))) != 0
        )
        if surv > max_1dir_64:
            max_1dir_64 = surv
    assert max_1dir_64 == 189 and 243 + 8 * 189 == 1755 <= 1856
    assert Fraction(1755, 5460) <= Fraction(116, 340)
    assert Fraction(9 * 3**6, 21844) <= Fraction(116, 340) and Fraction(9 * 3**7, 87380) <= Fraction(116, 340)


    # Standalone AG(4,3) has k=5 = 48 <= 54, AG(4,4) has k=7 = 135 <= 160, & full AG(2..5,5) checks!
    assert n1_43((0, 1, 3, 27, 54)) == 48 <= 54
    norms44 = [v for v in itertools.product(range(4), repeat=4) if next((z for z in v if z != 0), 0) == 1]
    hb44_7 = [(0,0,0,0), (1,0,0,0), (2,0,0,0), (3,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]
    tot44_7 = 0
    for nn in norms44:
        cc = [0, 0, 0, 0]
        for xx in hb44_7:
            dp = gf4_add(gf4_add(gf4_mul(nn[0], xx[0]), gf4_mul(nn[1], xx[1])), gf4_add(gf4_mul(nn[2], xx[2]), gf4_mul(nn[3], xx[3])))
            cc[dp] += 1
        tot44_7 += sum(1 for v in cc if v == 1)
    assert tot44_7 == 135 <= 160


    return {"free33": free33, "has33": has33, "free34": free34, "has34": has34}


def indep_check_alpha_bar() -> None:
    """Independent verification of C_bar_3 = 1 (alpha_bar_3 = 1/2) and C_bar_4 = 8/9 (alpha_bar_4 = 9/16)
    using polynomial GF(4) arithmetic over all subsets of F_3^2 and F_4^2."""
    for q, an, ad in ((3, 1, 2), (4, 9, 16)):
        for a in range(q + 1):
            lhs = a * (a - 1) // 2 if a < q else 0
            assert ad * (q - 1) * (q - 1) * lhs >= an * a * (a - 1) * a * (q - a)
        lines = []
        for m in range(q):
            for b in range(q):
                pts = []
                for x in range(q):
                    y = gf4_add(gf4_mul(m, x), b) if q == 4 else (m * x + b) % q
                    pts.append(x * q + y)
                lines.append(sum(1 << p for p in pts))
        cmasks = [sum(1 << (x * q + y) for y in range(q)) for x in range(q)]
        scale = ad * (q - 1) * (q - 1)
        qp = q * (q - 1) // 2
        for mask in range(1 << (q * q)):
            cs = [(mask & cm).bit_count() for cm in cmasks]
            s1 = sum(cs)
            s2 = sum(v * v for v in cs)
            f_cnt = sum(1 for lm in lines if (mask & lm) == lm)
            bcross = (s1 * s1 - s2) // 2 - qp * f_cnt
            rhs = sum(cs[i] * (cs[i] - 1) * cs[j] * (q - cs[j]) for i in range(q) for j in range(q) if i != j)
            assert scale * bcross >= an * rhs


def indep_check_euler_and_f3_f4_stability() -> None:
    indep_check_alpha_bar()
    # Independent N=12 Euler tail check
    p3 = Fraction(1)
    for j in range(1, 13):
        p3 *= Fraction(3**j - 1, 3**j)
    assert Fraction(56012, 100000) < p3 * (1 - Fraction(1, 2 * 3**12))
    p4 = Fraction(1)
    for j in range(1, 13):
        p4 *= Fraction(4**j - 1, 4**j)
    assert Fraction(6885, 10000) < p4 * (1 - Fraction(1, 3 * 4**12))
    # Run C58 independent stability verifier (covers F_3 d=2, d>=3 and F_4 d=2, d>=3 + F_5)
    check_theorem_1_independent()
    print("[PASS-INDEP] Theorem 1: Independent C_bar_3/C_bar_4, Euler N=12 (56012/100000), and all stability branches verified.")


def indep_gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def indep_lcm(a: int, b: int) -> int:
    return (a // indep_gcd(a, b)) * b


def indep_check_farkas_int(q: int, k: int, L: int, Lmax: list[int], mp: int, f_lo: Fraction, f_hi: Fraction, mu: Fraction, nu: Fraction) -> None:
    """Pure integer cross-multiplied Farkas verification (zero Fraction inside partition loop)."""
    D = indep_lcm(mu.denominator, nu.denominator)
    muN = mu.numerator * (D // mu.denominator)
    nuN = nu.numerator * (D // nu.denominator)
    Rmax_int = None
    for a in gen_partitions_iter(k, q, mp):
        q2 = sum(x * (x - 1) for x in a)
        lin_hi = L if a[0] == k else sum(Lmax[x] for x in a)
        tmax = a[-2] * a[-1]
        lo = L - tmax if L > tmax else 0
        hi = L if L < lin_hi else lin_hi
        if lo > hi:
            continue
        for lin in (lo, hi):
            v = -muN * q2 - nuN * lin
            if Rmax_int is None or v > Rmax_int:
                Rmax_int = v
    if Rmax_int is None:
        return
    slope = muN * k * (k - 1) + nuN * L
    for f in (f_lo, f_hi):
        assert Rmax_int * f.denominator + slope * f.numerator < 0


def indep_check_dual_int(q: int, k: int, L: int, Lmax: list[int], mp: int, f_lo: Fraction, f_hi: Fraction, mu: Fraction, nu: Fraction, ub_claim: Fraction) -> Fraction:
    """Pure integer cross-multiplied coupled dual verification."""
    D = indep_lcm(mu.denominator, nu.denominator)
    muN = mu.numerator * (D // mu.denominator)
    nuN = nu.numerator * (D // nu.denominator)
    Rmax_int = None
    for a in gen_partitions_iter(k, q, mp):
        c1 = sum(1 for x in a if x == 1)
        q2 = sum(x * (x - 1) for x in a)
        lin_hi = L if a[0] == k else sum(Lmax[x] for x in a)
        tmax = a[-2] * a[-1]
        lo = L - tmax if L > tmax else 0
        hi = L if L < lin_hi else lin_hi
        if lo > hi:
            continue
        for lin in (lo, hi):
            v = D * c1 - muN * q2 - nuN * lin
            if Rmax_int is None or v > Rmax_int:
                Rmax_int = v
    if Rmax_int is None:
        return Fraction(0)
    slope = muN * k * (k - 1) + nuN * L
    best = Fraction(0)
    for f in (f_lo, f_hi):
        cand = Fraction(Rmax_int * f.denominator + slope * f.numerator, q * D * f.denominator)
        if cand > best:
            best = cand
    assert best <= ub_claim
    return best


def indep_bernstein_direct(L: Fraction, R: Fraction, a0: Fraction, a1: Fraction, a2: Fraction, a3: Fraction):
    """Independent cubic Bernstein coefficients via polar form (blossoming):
    B_0 = P(L,L,L), B_1 = P(L,L,R), B_2 = P(L,R,R), B_3 = P(R,R,R)."""
    def polar(x: Fraction, y: Fraction, z: Fraction) -> Fraction:
        return a0 + a1 * (x + y + z) / 3 + a2 * (x * y + y * z + z * x) / 3 + a3 * x * y * z
    return (polar(L, L, L), polar(L, L, R), polar(L, R, R), polar(R, R, R))


def indep_drop_cant(q: int, k: int) -> Fraction:
    if k <= q:
        return Fraction(0)
    return Fraction(q - 1, q) - min(
        Fraction(q - 1, q),
        Fraction((q - 1) * k, (q - 1) * k + (k - q) ** 2),
    )


def indep_p1_jbs_sound(q: int, k: int, d0: int, exact_d: bool = False) -> Fraction:
    if k == 0:
        return Fraction(0)
    if k == 1:
        return Fraction(1, q)
    m1 = Fraction(k, q)
    m2 = (
        Fraction(k * (k - 1) * (q**d0 - 1), q * (q**(d0 + 1) - 1))
        if (exact_d or d0 == 2)
        else Fraction(k * (k - 1), q * q)
    )
    best = min(Fraction(1), m1)
    for t in range(2, k + 5):
        num = Fraction(t * (t + 1)) - Fraction(2 * t) * m1 + m2
        best = min(best, max(Fraction(0), num / Fraction(t * (t - 1))))
    den = Fraction(1) + m2 - m1
    if den > 0:
        nc = (m1 + m2) - m1 * m1
        best = min(best, Fraction(0) if nc <= 0 else nc / den)
    return best


def indep_l_max_ub(q: int, k: int) -> int:
    if k < q:
        return 0
    if k <= 2 * q - 2:
        return 1
    b = (k * (k - 1)) // (q * (q - 1))
    ms = 0
    for L in range(1, q + 2):
        if sum(max(0, q - j) for j in range(L)) <= k:
            ms = L
    if ms <= q:
        b = min(b, ms)
    return min(b, (k * ((k - 1) // (q - 1))) // q)


def indep_psi_theta(q: int, k: int, th: Fraction) -> Fraction:
    w = Fraction(1) - th * Fraction(k - q)
    return w if w >= 0 else Fraction(indep_l_max_ub(q, k)) * w



def indep_verify_all() -> None:
    cert_path = pathlib.Path(__file__).resolve().parent / "c59_certs.json"
    raw = cert_path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == CERTS_SHA256
    certs = json.loads(raw.decode("utf-8"))

    sp = indep_all_spectra()
    free33, has33, free34, has34 = sp["free33"], sp["has33"], sp["free34"], sp["has34"]

    # Independent 2D fiber duals
    f33_2d = {
        10: indep_2d_fiber_check(3, 3, 10, 10, 1, 3, -1, Fraction(1, 4)),
        11: indep_2d_fiber_check(3, 3, 11, 11, 1, 4, -2, Fraction(23, 108)),
        12: indep_2d_fiber_check(3, 3, 12, 12, 1, 4, -6, Fraction(13, 72)),
        13: indep_2d_fiber_check(3, 3, 13, 13, 1, 6, -6, Fraction(17, 108)),
    }
    f43_2d = {
        8: indep_2d_fiber_check(4, 3, 8, 8, 12, 24, 192, Fraction(39, 80)),
        9: indep_2d_fiber_check(4, 3, 9, 9, 6, 24, 180, Fraction(69, 160)),
        10: indep_2d_fiber_check(4, 3, 10, 10, 6, 24, 144, Fraction(237, 640)),
        11: indep_2d_fiber_check(4, 3, 11, 11, 8, 24, 104, Fraction(53, 160)),
        12: indep_2d_fiber_check(4, 3, 12, 12, 8, 24, 72, Fraction(23, 80)),
        13: indep_2d_fiber_check(4, 3, 13, 13, 5, 24, 80, Fraction(103, 384)),
        14: indep_2d_fiber_check(4, 3, 14, 14, 4, 24, 72, Fraction(47, 192)),
        15: indep_2d_fiber_check(4, 3, 15, 15, 4, 24, 56, Fraction(217, 960)),
        16: indep_2d_fiber_check(4, 3, 16, 16, 3, 24, 60, Fraction(7, 32)),
    }

    part_33 = {10: (Fraction(1, 4), Fraction(1, 8), Fraction(-3)), 11: (Fraction(2, 9), Fraction(1, 10), Fraction(-3)), 12: (Fraction(4, 21), Fraction(1, 14), Fraction(-18, 7)), 13: (Fraction(1, 6), Fraction(1, 16), Fraction(-11, 4)), 14: (Fraction(13, 90), Fraction(1, 20), Fraction(-13, 5)), 15: (Fraction(5, 36), Fraction(1, 24), Fraction(-5, 2))}
    part_42_f = {10: (Fraction(11, 28), Fraction(1, 6), Fraction(-2)), 11: (Fraction(13, 42), Fraction(1, 8), Fraction(-2)), 12: (Fraction(2, 7), Fraction(1, 10), Fraction(-2)), 13: (Fraction(11, 42), Fraction(1, 14), Fraction(-11, 7)), 14: (Fraction(19, 84), Fraction(1, 8), Fraction(-9, 2)), 15: (Fraction(4, 21), Fraction(1, 10), Fraction(-21, 5)), 16: (Fraction(4, 21), Fraction(1, 12), Fraction(-4)), 17: (Fraction(13, 84), Fraction(1, 14), Fraction(-4)), 18: (Fraction(11, 84), Fraction(1, 16), Fraction(-4)), 19: (Fraction(11, 84), Fraction(1, 18), Fraction(-4)), 20: (Fraction(5, 42), Fraction(1, 22), Fraction(-40, 11)), 21: (Fraction(2, 21), Fraction(1, 24), Fraction(-15, 4)), 22: (Fraction(2, 21), Fraction(1, 26), Fraction(-50, 13))}
    part_42_h = {k: part_42_f[k] for k in range(10, 21)}
    part_43 = {9: (Fraction(1, 2), Fraction(1, 4), Fraction(-5, 2)), 10: (Fraction(7, 16), Fraction(1, 6), Fraction(-2)), 11: (Fraction(23, 64), Fraction(1, 8), Fraction(-2)), 12: (Fraction(13, 40), Fraction(1, 10), Fraction(-2)), 13: (Fraction(17, 56), Fraction(1, 14), Fraction(-11, 7)), 14: (Fraction(35, 128), Fraction(1, 16), Fraction(-7, 4)), 15: (Fraction(41, 160), Fraction(1, 20), Fraction(-8, 5)), 16: (Fraction(1, 4), Fraction(1, 24), Fraction(-3, 2)), 17: (Fraction(3, 14), Fraction(1, 14), Fraction(-4)), 18: (Fraction(25, 128), Fraction(1, 16), Fraction(-4)), 19: (Fraction(3, 16), Fraction(1, 18), Fraction(-4)), 20: (Fraction(15, 88), Fraction(1, 22), Fraction(-40, 11)), 21: (Fraction(5, 32), Fraction(1, 24), Fraction(-15, 4)), 22: (Fraction(31, 208), Fraction(1, 26), Fraction(-50, 13))}

    for q, d0, cap, dd in ((3, 3, None, part_33), (4, 2, 12, part_42_f), (4, 2, None, part_42_h), (4, 3, None, part_43)):
        for k, (ub, mu, R) in dd.items():
            mp = (q * q if d0 == 2 else k) if cap is None else cap
            for a in gen_partitions_iter(k, q, mp):
                assert sum(1 for x in a if x == 1) - mu * sum(x * (x - 1) for x in a) <= R
            if d0 == 2:
                aq2 = Fraction(k * (k - 1) * (q * q - 1), q**3 - 1)
                nh = q * (q * q + q + 1)
                assert Fraction(int(((R + mu * aq2) / q) * nh), nh) == ub
            else:
                assert (R + mu * Fraction(k * (k - 1), q)) / q == ub

    df32 = [Fraction(2, 3) - Fraction(free33[k], 39) if k <= 9 else Fraction(10) for k in range(61)]
    dh32 = {k: (Fraction(2, 3) - Fraction(has33[k], 39) if k <= 12 else max(indep_drop_cant(3, k), Fraction(2, 3) - indep_p1_jbs_sound(3, k, 2, exact_d=True))) for k in range(3, 61)}
    ovf33 = {0: Fraction(2, 3), 1: Fraction(1, 3), 2: Fraction(13, 60), 3: Fraction(13, 60), 4: Fraction(4, 15), 5: Fraction(7, 24), 6: Fraction(3, 8), 7: Fraction(17, 40), 8: Fraction(7, 15), 9: Fraction(53, 120)}
    ovh33_base = {4: Fraction(17, 120), 5: Fraction(13, 60), 6: Fraction(7, 24), 7: Fraction(47, 120), 8: Fraction(53, 120), 9: Fraction(1, 2)}
    def mk3(d0, ex, K0):
        exc = Fraction(2, 3 * (3**(d0 + 1) - 1))
        df = [ovf33[k] if k in ovf33 else max(indep_drop_cant(3, k), Fraction(2, 3) - min(indep_p1_jbs_sound(3, k, d0, exact_d=ex), f33_2d.get(k, Fraction(1)), part_33.get(k, (Fraction(1),))[0])) for k in range(K0 + 1)]
        dh = {3: -exc}
        for k in range(4, K0 + 1):
            dh[k] = ovh33_base[k] if k in ovh33_base else max(indep_drop_cant(3, k), Fraction(2, 3) - min(indep_p1_jbs_sound(3, k, d0, exact_d=ex), f33_2d.get(k, Fraction(1)), part_33.get(k, (Fraction(1),))[0]))
        return df, dh

    ovf42 = {0: Fraction(3, 4), 1: Fraction(2, 4), 2: Fraction(3, 4) - Fraction(32, 84), 3: Fraction(3, 4) - Fraction(48, 84)}
    df42 = [Fraction(3, 4) - Fraction(free34[k], 84) if k in free34 else (ovf42[k] if k in ovf42 else max(indep_drop_cant(4, k), Fraction(3, 4) - min(indep_p1_jbs_sound(4, k, 2, exact_d=True), part_42_f.get(k, (Fraction(1),))[0]))) for k in range(65)]
    dh42 = {k: (Fraction(3, 4) - Fraction(has34[k], 84) if k in has34 else (Fraction(3, 4) - Fraction(64, 84) if k == 4 else max(indep_drop_cant(4, k), Fraction(3, 4) - min(indep_p1_jbs_sound(4, k, 2, exact_d=True), part_42_h.get(k, (Fraction(1),))[0])))) for k in range(4, 65)}
    ovf43 = {0: Fraction(3, 4), 1: Fraction(1, 2), 2: Fraction(127, 340), 3: Fraction(63, 340), 4: Fraction(79, 340), 5: Fraction(3, 4) - Fraction(176, 340), 6: Fraction(3, 4) - Fraction(192, 340), 7: Fraction(103, 340), 8: Fraction(115, 340), 9: Fraction(139, 340)}
    ovh43_base = {5: Fraction(47, 340), 6: Fraction(79, 340), 7: Fraction(95, 340), 8: Fraction(3, 4) - Fraction(144, 340), 9: Fraction(3, 4) - Fraction(112, 340)}
    def mk4(d0, ex, K0):
        exc = Fraction(3, 4 * (4**(d0 + 1) - 1))
        df = [ovf43[k] if k in ovf43 else max(indep_drop_cant(4, k), Fraction(3, 4) - min(indep_p1_jbs_sound(4, k, d0, exact_d=ex), f43_2d.get(k, Fraction(1)), part_43.get(k, (Fraction(1),))[0])) for k in range(K0 + 1)]
        dh = {4: -exc}
        for k in range(5, K0 + 1):
            dh[k] = ovh43_base[k] if k in ovh43_base else max(indep_drop_cant(4, k), Fraction(3, 4) - min(indep_p1_jbs_sound(4, k, d0, exact_d=ex), f43_2d.get(k, Fraction(1)), part_43.get(k, (Fraction(1),))[0]))
        return df, dh

    tables = {
        "3_2": (df32, dh32, True, False), "3_3": (*mk3(3, True, 80), False, False),
        "3_4": (*mk3(4, True, 80), False, False), "3_5": (*mk3(5, True, 80), False, False),
        "3_6p": (*mk3(6, False, 80), False, False), "4_2": (df42, dh42, False, True),
        "4_3": (*mk4(3, True, 120), False, False), "4_4p": (*mk4(4, False, 120), False, False),
    }

    nf_tot = nd_tot = np_tot = 0
    for name, (df, dh, et_q3d2, fsp) in tables.items():
        b = certs[name]
        q, d0, exact_d, K0, Kc = b["q"], b["d0"], b["exact_d"], b["K0"], b["K_coupled"]
        f_lo = Fraction(q**d0 - 1, q**(d0 + 1) - 1)
        f_hi = f_lo if exact_d else Fraction(1, q)
        Lmax = [0] * (Kc + 1)
        p1_d = {}
        for k in range(q, Kc + 1):
            mp = min(k, q * q) if (d0 == 2 and exact_d) else k
            lub = indep_l_max_ub(q, k)
            fmap = {int(L): (Fraction(m), Fraction(n)) for (L, m, n) in b["farkas"].get(str(k), [])}
            for L in range(b["Lmax_ind"][k] + 1, lub + 1):
                indep_check_farkas_int(q, k, L, Lmax, mp, f_lo, f_hi, *fmap[L])
                nf_tot += 1
            Lmax[k] = b["Lmax_ind"][k]
            for L in range(1, Lmax[k] + 1):
                kk = f"{k},{L}"
                if kk in b["duals"]:
                    ms, ns, us = b["duals"][kk]
                    p1_d[(k, L)] = indep_check_dual_int(q, k, L, Lmax, mp, f_lo, f_hi, Fraction(ms), Fraction(ns), Fraction(us))
                    nd_tot += 1
        # Verify Subcase 2b + 38 polar-form Bernsteins
        eta0, lam_min, t_v, targ = Fraction(b["eta0"]), Fraction(b["lam_min"]), Fraction(b["t"]), Fraction(b["targ"])
        qq1, K1 = Fraction(q * (q - 1)), K0 + 1
        m2_lo, dden_lo = Fraction(q**(d0 + 1) - 1, q**(d0 + 1)), Fraction(q**d0 - 1, q**d0)
        assert lam_min / q <= Fraction(q - 1, q) - targ
        exc = Fraction(q - 1, q * (q**(d0 + 1) - 1))
        aq = min(min(df[q + u], dh[q + u]) / u for u in range(1, q + 1))
        bcut = min([indep_drop_cant(q, K1)] + [min(df[k], dh[k]) for k in range(2 * q, K0 + 1)])
        assert aq * (t_v * t_v + q + t_v) < 2 * bcut * t_v
        assert aq * t_v - aq * aq * (t_v * t_v + q + t_v) / (4 * bcut) - exc > targ

        pcs = [[Fraction(z) for z in p] for p in b["pieces"]]
        assert pcs[0][0] == lam_min and pcs[-1][1] == Fraction(q) + t_v
        for i in range(len(pcs) - 1):
            assert pcs[i][1] == pcs[i + 1][0]
        for (lA, lB, c0, c1, c2, c3n, gam, th) in pcs:
            assert lA < lB and c3n >= 0 and gam >= 0 and th >= 0
            if th == 0:
                assert gam == 0
            else:
                assert 1 - th * (dden_lo if exact_d else Fraction(1)) * lB >= 0
                if not fsp:
                    assert 1 - th * (K1 - q) <= 0
                if not exact_d:
                    assert c3n - gam * (1 - eta0) * th / qq1 >= 0
            for k in range(K0 + 1):
                if et_q3d2 and k >= 10:
                    continue
                assert c0 + c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2) <= df[k]
            for k in range(q, K0 + 1):
                bp = c0 + c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)
                w = Fraction(1) - th * (k - q)
                if k <= Kc:
                    for L in range(1, Lmax[k] + 1):
                        dkl = max(dh[k], Fraction(q - 1, q) - p1_d[(k, L)]) if (k, L) in p1_d else dh[k]
                        assert bp - gam * L * w <= dkl
                else:
                    assert bp - gam * (1 if w >= 0 else indep_l_max_ub(q, k)) * w <= dh[k]
            if not fsp:
                if not et_q3d2:
                    assert 2 * c2 - 3 * c3n * (2 * K0 + 1) <= 0 and c1 + 2 * c2 * K1 - 3 * c3n * K1 * (K1 - 1) <= 0
                    assert c0 + c1 * K1 + c2 * K1 * (K1 - 1) - c3n * K1 * (K1 - 1) * (K1 - 2) <= indep_drop_cant(q, K1)
                if th > 0:
                    ct2, ct3n = c2 - gam * (1 + th * (q - 2)) / qq1, c3n - gam * th / qq1
                    assert ct3n >= 0 and 2 * ct2 - 3 * ct3n * (2 * K0 + 1) <= 0 and c1 + 2 * ct2 * K1 - 3 * ct3n * K1 * (K1 - 1) <= 0
                    assert c0 + c1 * K1 + ct2 * K1 * (K1 - 1) - ct3n * K1 * (K1 - 1) * (K1 - 2) <= indep_drop_cant(q, K1)
                elif et_q3d2:
                    assert 2 * c2 - 3 * c3n * (2 * K0 + 1) <= 0 and c1 + 2 * c2 * K1 - 3 * c3n * K1 * (K1 - 1) <= 0
                    assert c0 + c1 * K1 + c2 * K1 * (K1 - 1) - c3n * K1 * (K1 - 1) * (K1 - 2) - gam <= indep_drop_cant(q, K1)
            for m2, dde in ([(m2_lo, dden_lo)] if exact_d else [(m2_lo, Fraction(1)), (Fraction(1), Fraction(1))]):
                fac = gam * (1 - eta0) / qq1 if th > 0 else Fraction(0)
                bs = indep_bernstein_direct(lA, lB, c0 - targ, c1, (c2 - c3n * (Fraction(q - 2) - eta0) - fac) * m2, (-c3n + fac * th) * m2 * dde)
                assert min(bs) > 0
            np_tot += 1

    assert nf_tot == 638 and nd_tot == 2033 and np_tot == 38
    print(f"[PASS-INDEP] Theorems 2 & 3: {nf_tot} integer Farkas certs, {nd_tot} integer coupled duals, and {np_tot} polar-form cubic Bernsteins verified.")


def main() -> None:
    t0 = time.monotonic_ns()
    audit_file_ast(__file__)
    indep_check_euler_and_f3_f4_stability()
    indep_verify_all()
    dt_ms = (time.monotonic_ns() - t0) // 10**6
    print(f"[ALL PASS-INDEP] Independent Zero-Float Suite completed in {dt_ms} ms (0 floats, AST-clean).")


if __name__ == "__main__":
    main()

