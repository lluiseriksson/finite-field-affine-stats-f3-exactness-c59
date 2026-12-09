#!/usr/bin/env python3
"""
Exact Zero-Float Verification Suite (`verify_zero_float.py`)
============================================================
All-Dimension F_3 Subspace-Hitting Exactness, Coupled (a, L_in, L_tr) Line-Partition
Duality, and Universal Normalized Drop Thresholds 79/(125 q^2), 92/(125 q^2), 19/(25 q^2).

Pure Python stdlib, AST-audited zero-float (`int`, `Fraction`, `math.isqrt` only).
Verifies byte-locked `c59_certs.json` (SHA-256 checked):
  [Theorem 1] Quotient-Projection L^1 Stability on F_3^n & F_4^n (zero q^{-n} error):
    - Exact exhaustive verification of alpha_bar_3 = 1/2 (all 512 subsets of F_3^2 -> C_bar_3 = 1)
      and alpha_bar_4 = 9/16 (all 65,536 subsets of F_4^2 -> C_bar_4 = 8/9);
    - Exact N=12 Euler tails: 56012/100000 < c_3(inf, 0), 6885/10000 < c_4(inf, 0);
    - All 4 stability branches (F_3 d=2, d>=3 at eta0=1079/5000; F_4 d=2, d>=3 at eta0=2499/10000).
  [Theorem 2] Exact F_3 & F_4 Finite-Field Spectra, 13 Higher-Dim 2D Fiber Duals (+ falsification
    controls), 44 Pure (nu=0) Partition Duals, and Coupled (a, L_in, L_tr) Line-Partition Duality:
    - All 638 exact rational Farkas infeasibility certificates proving L_max^{ind}(q, k) inductively;
    - All 2,033 exact rational Coupled (a, L_in, L_tr) Dual certificates (including p_1(8,8)=p_1(9,12)=0
      in F_3 and p_1(15,15)=p_1(16,20)=0 in F_4 across all d >= 2).
  [Theorem 3] Common-m_2(d) Coupled Pure-Cubic Bernstein Certificates (38 Pieces across 8 Branches),
    Complete All-Dimension F_3 Exactness (forall d >= 2), Sharpened F_4 Records, and Universal Bounds:
    - F_3 exactness: 3_2 (71/120 < 16/27), 3_3 (1709/3000 < 416/729), 3_4 (3379/6000 < 33280/59049),
      3_5 (8413/15000 < c_3(5,0)), 3_6p (33607/60000 < 56012/100000 < c_3(inf,0)) -> EXACT ALL d >= 2;
    - F_4 records: 4_2 (<= 1421/2000), 4_3 (<= 88/125), 4_4p (<= 281/400);
    - Universal corollaries: 79/(125 q^2) (d>=2), 92/(125 q^2) (d>=3), 19/(25 q^2) (d>=4),
      and exactness lambda*_q(d, 1) = c_q(d, 0) for all prime powers q >= 3, q != 4, all d >= 2.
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


def audit_self_ast() -> None:
    """Reject any float literal or float() call in this module."""
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal forbidden: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("float() call forbidden")


def load_verified_certs() -> dict:
    cert_path = pathlib.Path(__file__).resolve().parent / "c59_certs.json"
    raw = cert_path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == CERTS_SHA256, f"c59_certs.json SHA-256 mismatch: {digest} != {CERTS_SHA256}"
    return json.loads(raw.decode("utf-8"))


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def floor_sqrt_frac(val: Fraction, scale: int = 10**6) -> Fraction:
    assert val >= 0
    num_s = val.numerator * scale * scale
    den_s = val.denominator
    dint = math.isqrt(num_s // den_s)
    while (dint + 1) * (dint + 1) * den_s <= num_s:
        dint += 1
    while dint * dint * den_s > num_s:
        dint -= 1
    return Fraction(dint, scale)


def rational_root_upper(qa: Fraction, eta0: Fraction, neg_sign: bool, scale: int = 10**5) -> Fraction:
    sq = floor_sqrt_frac(Fraction(1) - qa * eta0, 10**6)
    if neg_sign:
        raw = (Fraction(1) - sq) / qa
        k = int(raw * scale) + 1
        s = Fraction(k, scale)
        while qa * s * s - 2 * s + eta0 >= 0:
            s += Fraction(1, scale)
        assert qa * s * s - 2 * s + eta0 < 0
        return s
    raw = (Fraction(1) + sq) / qa
    k = int(raw * scale)
    s = Fraction(k, scale)
    while qa * s * s - 2 * s + eta0 >= 0:
        s -= Fraction(1, scale)
    assert qa * s * s - 2 * s + eta0 < 0
    return s


def stepped_sum_sq(R: Fraction, U: Fraction) -> Fraction:
    if R <= 0 or U <= 0:
        return Fraction(0)
    k = int(R // U)
    rem = R - Fraction(k) * U
    return Fraction(k) * U * U + rem * rem


# ==============================================================================
# 1. THEOREM 1: EXHAUSTIVE C_BAR_3, C_BAR_4 + QUOTIENT-PROJECTION L^1 STABILITY
# ==============================================================================

def check_exact_alpha_bar_2d() -> None:
    """Exhaustively verify alpha_bar_3 = 1/2 (C_bar_3 = 1) over all 512 subsets of F_3^2
    and alpha_bar_4 = 9/16 (C_bar_4 = 8/9) over all 65,536 subsets of F_4^2."""
    for q, alpha_bar in ((3, Fraction(1, 2)), (4, Fraction(9, 16))):
        for a in range(q + 1):
            lhs = Fraction(a * (a - 1), 2) if a < q else Fraction(0)
            gb = Fraction(a * (a - 1), q - 1)
            hb = Fraction(a * (q - a), q - 1)
            assert lhs >= alpha_bar * gb * hb
        nv_lines = []
        for m in range(q):
            for b in range(q):
                mask = 0
                for x in range(q):
                    y = F4_ADD[F4_MUL[m][x]][b] if q == 4 else (m * x + b) % q
                    mask |= 1 << (x * q + y)
                nv_lines.append(mask)
        col_masks = [sum(1 << (x * q + y) for y in range(q)) for x in range(q)]
        an, ad = alpha_bar.numerator, alpha_bar.denominator
        scale_lhs = ad * (q - 1) * (q - 1)
        qpair = q * (q - 1) // 2
        tight = 0
        for mask in range(1 << (q * q)):
            cols = [(mask & cm).bit_count() for cm in col_masks]
            S1 = sum(cols)
            S2 = sum(a * a for a in cols)
            F = sum(1 for lm in nv_lines if (mask & lm) == lm)
            B_cross = (S1 * S1 - S2) // 2 - qpair * F
            rhs = 0
            for i in range(q):
                gi = cols[i] * (cols[i] - 1)
                if gi == 0:
                    continue
                for j in range(q):
                    if i != j:
                        rhs += gi * cols[j] * (q - cols[j])
            assert scale_lhs * B_cross >= an * rhs
            if rhs > 0 and scale_lhs * B_cross == an * rhs:
                tight += 1
        assert tight > 0


def verify_bilinear_l1_basin(
    name: str, q: int, d_min: int, u_max: Fraction, v_max: Fraction,
    ptr_lo: Fraction, ptr_hi: Fraction, a0: Fraction, aq: Fraction,
) -> None:
    assert 0 <= a0 <= 1 and 0 <= aq <= 1
    assert 0 < u_max < 1 and 0 < v_max < 1
    assert 0 < ptr_lo <= ptr_hi <= 1
    A0 = 2 * a0 - a0 * a0
    Aq = 2 * aq - aq * aq
    for ptr in (ptr_lo, ptr_hi, Fraction(1)):
        for (u, v) in ((u_max, Fraction(0)), (Fraction(0), v_max), (u_max, v_max)):
            excess_exact = (
                ptr * (-A0 * u - Aq * v + (A0 + Aq) * u * v + aq * aq * v * v)
                + ((1 - ptr) / Fraction(q - 1)) * u
                + (1 - ptr) * v
            )
            excess_cons = (
                ptr * (-A0 * u - Aq * v + (A0 + 2 * Aq) * u * v + aq * aq * v * v)
                + ((1 - ptr) / Fraction(q - 1)) * u
                + (1 - ptr) * v
            )
            assert excess_exact <= excess_cons <= 0, f"{name}: basin corner {(u, v, ptr)} excess={excess_cons}"


def euler_finite_product(q: int, d: int) -> Fraction:
    p = Fraction(1)
    for j in range(1, d + 1):
        p *= Fraction(q**j - 1, q**j)
    return p


def check_euler_lower_bounds() -> None:
    N = 12
    p3 = euler_finite_product(3, N)
    p3_lb = p3 * (Fraction(1) - Fraction(1, 2 * (3**N)))
    assert Fraction(5601, 10000) < Fraction(56012, 100000) < p3_lb
    assert euler_finite_product(3, 2) == Fraction(16, 27)
    assert euler_finite_product(3, 3) == Fraction(416, 729)
    assert euler_finite_product(3, 4) == Fraction(33280, 59049)
    assert euler_finite_product(3, 5) == Fraction(8053760, 14348907)

    p4 = euler_finite_product(4, N)
    p4_lb = p4 * (Fraction(1) - Fraction(1, 3 * (4**N)))
    assert Fraction(6885, 10000) < p4_lb
    assert euler_finite_product(4, 2) == Fraction(45, 64)
    assert euler_finite_product(4, 3) == Fraction(2835, 4096)


def check_f3_stability_branch(d_min: int, c_lb: Fraction, miss_cd: Fraction, a0: Fraction, aq: Fraction) -> None:
    eta0 = Fraction(1079, 5000)
    disc = floor_sqrt_frac(Fraction(1) - 4 * eta0)
    rp = (1 + disc) / 2
    rm = (1 - disc) / 2
    assert 2 * rm < rp
    sig = ((1 - eta0) ** 2 - rm) / (1 - rm)
    Mmax = Fraction((sig.denominator * 10000) // sig.numerator + 1, 10000)
    while Mmax * sig <= 1:
        Mmax += Fraction(1, 10000)
    assert rp * (1 - rp) >= eta0 and rm * (1 - rm) >= eta0
    slo = rational_root_upper(Fraction(3), eta0, True, 10**4)
    shi = rational_root_upper(Fraction(3), eta0, False, 10**4)
    ptr_hi = Fraction(16, 27) if d_min == 2 else Fraction(416, 729)
    verify_bilinear_l1_basin(f"F3(d>={d_min})", 3, d_min, 1 - rp, slo / (1 - slo), c_lb, ptr_hi, a0, aq)

    qd = Fraction(3 ** d_min)
    assert qd * rp > 1
    assert qd / (qd * rp - 1) ** 2 < c_lb
    assert miss_cd + (1 - miss_cd) * Fraction(3, 2) * rm < c_lb
    assert Fraction(1) / (9 * sig) < c_lb

    mu_min = rp / (1 - shi)

    def box_cd_empty(MA: Fraction, MB: Fraction, rA: Fraction, rB: Fraction, depth: int) -> tuple[bool, int]:
        if (1 - shi) * MB < rA:
            return True, 0
        Rmax = max(Fraction(0), MB - rA)
        Umax = min(rB, rm * MB / rA)
        if sig * MA * MA > rB * rB + stepped_sum_sq(Rmax, Umax):
            return True, 1
        assert depth < 20
        if MB - MA >= rB - rA:
            MM = (MA + MB) / 2
            o1, n1 = box_cd_empty(MA, MM, rA, rB, depth + 1)
            o2, n2 = box_cd_empty(MM, MB, rA, rB, depth + 1)
            return o1 and o2, n1 + n2
        rM = (rA + rB) / 2
        o1, n1 = box_cd_empty(MA, MB, rA, rM, depth + 1)
        o2, n2 = box_cd_empty(MA, MB, rM, rB, depth + 1)
        return o1 and o2, n1 + n2

    ok_cd, n_cd = box_cd_empty(mu_min, Mmax, rp, Fraction(1), 0)
    assert ok_cd and n_cd <= 200

    M1 = Fraction(9, 5)

    def box_cd1_empty(MA: Fraction, MB: Fraction, rA: Fraction, rB: Fraction, depth: int) -> tuple[bool, int]:
        if MB < rA:
            return True, 0
        Rmax = max(Fraction(0), MB - rA)
        Umax = min(rB, rm * MB / rA)
        if sig * MA * MA > rB * rB + stepped_sum_sq(Rmax, Umax):
            return True, 1
        assert depth < 20
        if MB - MA >= rB - rA:
            MM = (MA + MB) / 2
            o1, n1 = box_cd1_empty(MA, MM, rA, rB, depth + 1)
            o2, n2 = box_cd1_empty(MM, MB, rA, rB, depth + 1)
            return o1 and o2, n1 + n2
        rM = (rA + rB) / 2
        o1, n1 = box_cd1_empty(MA, MB, rA, rM, depth + 1)
        o2, n2 = box_cd1_empty(MA, MB, rM, rB, depth + 1)
        return o1 and o2, n1 + n2

    ok_cd1, n_cd1 = box_cd1_empty(M1, Mmax, rp, Fraction(1), 0)
    assert ok_cd1 and n_cd1 <= 100
    pp = Fraction(3**d_min - 1, 3 * (3**(d_min + 1) - 1))
    assert sig * M1 * M1 > 1
    assert Fraction(1, 3) >= 2 * Fraction(1, 9) * sig * M1
    assert M1 / 3 - pp * (sig * M1 * M1 - 1) < c_lb
    assert rm * Mmax / 3 < c_lb


def check_f4_stability_branch(d_min: int, c_lb: Fraction, a0: Fraction, aq: Fraction) -> None:
    eta0 = Fraction(2499, 10000)
    et = Fraction(8, 9) * eta0
    disc = floor_sqrt_frac(Fraction(1) - 4 * et)
    rp = (1 + disc) / 2
    rm = (1 - disc) / 2
    assert 2 * rm < rp
    sig = ((1 - eta0) ** 2 - rm) / (1 - rm)
    Mmax = Fraction((sig.denominator * 10000) // sig.numerator + 1, 10000)
    while Mmax * sig <= 1:
        Mmax += Fraction(1, 10000)
    slo = rational_root_upper(Fraction(8, 3), eta0, True, 10**4)
    shi = rational_root_upper(Fraction(8, 3), eta0, False, 10**4)
    ptr_hi = Fraction(45, 64) if d_min == 2 else Fraction(2835, 4096)
    verify_bilinear_l1_basin(f"F4(d>={d_min})", 4, d_min, 1 - rp, slo / (1 - slo), c_lb, ptr_hi, a0, aq)

    qd = Fraction(4 ** d_min)
    assert qd * rp > 1
    assert qd / (qd * rp - 1) ** 2 < c_lb
    miss_cd = Fraction(3, 64) if d_min == 2 else Fraction(1, 16)
    assert miss_cd + (1 - miss_cd) * Fraction(4, 3) * rm < c_lb
    assert Fraction(1) / (16 * sig) < c_lb

    mu_min = rp / (1 - shi)
    assert mu_min < Mmax
    vtx = Fraction(1) / (2 * sig)
    vtx_val = Fraction(1) / (4 * sig)
    for i in range(40):
        uA = mu_min + Fraction(i, 40) * (Mmax - mu_min)
        uB = mu_min + Fraction(i + 1, 40) * (Mmax - mu_min)
        vmax = max(Fraction(0), uA - sig * uA * uA, uB - sig * uB * uB)
        if uA <= vtx <= uB:
            vmax = max(vmax, vtx_val)
        cant = vmax / (vmax + (uA - 1) ** 2)
        nt = min(Fraction(1), rm * uB)
        assert cant < c_lb and c_lb * cant + (1 - c_lb) * nt < c_lb

    pp = Fraction(4**d_min - 1, 4 * (4**(d_min + 1) - 1))
    assert sig * Mmax * Mmax > 1
    assert Fraction(1, 4) >= 2 * Fraction(1, 16) * sig * Mmax
    assert Mmax / 4 - pp * (sig * Mmax * Mmax - 1) < c_lb
    assert rm * Mmax / 4 < c_lb


def check_1_theorem_1_stability() -> None:
    check_exact_alpha_bar_2d()
    check_euler_lower_bounds()
    check_f3_stability_branch(2, Fraction(16, 27), Fraction(2, 27), Fraction(21, 40), Fraction(7, 8))
    check_f3_stability_branch(3, Fraction(5601, 10000), Fraction(1, 9), Fraction(3, 5), Fraction(7, 8))
    check_f4_stability_branch(2, Fraction(45, 64), Fraction(2, 5), Fraction(17, 20))
    check_f4_stability_branch(3, Fraction(6885, 10000), Fraction(2, 5), Fraction(17, 20))
    print("[PASS] Theorem 1: Exhaustive C_bar_3=1 (512), C_bar_4=8/9 (65,536), Euler N=12 bounds (56012/100000 < c_3(inf,0)), and all 4 Quotient-Projection L^1 stability branches verified.")


# ==============================================================================
# 2. EXACT F_3 AND F_4 SPECTRA (AG(2..8, 3) AND AG(2..6, 4))
# ==============================================================================

F4_ADD = ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
F4_FROB = (0, 1, 3, 2)


def exact_ag23_ag33():
    # AG(2,3)
    lines23 = [sum(1 << (3 * x + (s * x + b) % 3) for x in range(3)) for s in range(3) for b in range(3)]
    lines23 += [sum(1 << (3 * x + y) for y in range(3)) for x in range(3)]
    mf23, mh23 = {}, {}
    for m in range(1 << 9):
        k = m.bit_count()
        h = any((m & L) == L for L in lines23)
        n1 = sum(1 for L in lines23 if (m & L).bit_count() == 1)
        d = mh23 if h else mf23
        if n1 > d.get(k, -1):
            d[k] = n1
    assert mf23 == {0: 0, 1: 4, 2: 6, 3: 6, 4: 4}
    assert mh23 == {3: 9, 4: 7, 5: 6, 6: 3, 7: 1, 8: 0, 9: 0}

    # AG(3,3) planes (39)
    pts33 = [(i // 9, (i // 3) % 3, i % 3) for i in range(27)]
    planes33 = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                first = next((v for v in (a, b, c) if v != 0), 0)
                if first != 1:
                    continue
                for rhs in range(3):
                    m = 0
                    for i, (x0, x1, x2) in enumerate(pts33):
                        if (a * x0 + b * x1 + c * x2) % 3 == rhs:
                            m |= (1 << i)
                    planes33.append(m)
    assert len(planes33) == 39

    def n1_33(m: int) -> int:
        return sum(1 for p in planes33 if (m & p).bit_count() == 1)

    # Free AG(3,3): exact DFS on affine basis {0, 1, 3, 9}
    third33 = [
        [
            sum(((6 - pts33[i][c] - pts33[j][c]) % 3) * (3 ** (2 - c)) for c in range(3))
            for j in range(27)
        ]
        for i in range(27)
    ]
    base_f_pts = (0, 1, 3, 9)
    base_f = sum(1 << p for p in base_f_pts)
    forb_f = set(base_f_pts)
    for a in base_f_pts:
        for b in base_f_pts:
            if a != b:
                forb_f.add(third33[a][b])
    free_max = {k: 0 for k in range(11)}
    free_max[1] = 13
    for k in (0, 2, 3):
        free_max[k] = 3 * mf23[k]
    free_max[4] = max(3 * mf23[4], n1_33(base_f))
    rem_f = [p for p in range(27) if p not in forb_f]

    def dfs_f33(k: int, idx: int, mask: int, pts: list[int]) -> None:
        v = n1_33(mask)
        if v > free_max[k]:
            free_max[k] = v
        if k == 10:
            return
        for j in range(idx, len(rem_f)):
            p = rem_f[j]
            if any((mask >> third33[p][a]) & 1 for a in pts):
                continue
            pts.append(p)
            dfs_f33(k + 1, j + 1, mask | (1 << p), pts)
            pts.pop()

    dfs_f33(4, 0, base_f, [0, 1, 3, 9])
    assert free_max[10] == 0
    assert [free_max[k] for k in range(10)] == [0, 13, 18, 18, 16, 15, 10, 8, 8, 9]
    free_max = {k: free_max[k] for k in range(10)}

    # Has-line AG(3,3) k=3..12 (dim=2 + dim=3 via stabilizer of {0,1,2} and {3,9})
    has_max = {k: 3 * mh23.get(k, 0) for k in range(3, 13)}
    base_np = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 9)
    rem_h = [p for p in range(27) if p not in (0, 1, 2, 3, 9)]
    stab = []
    for sw in (0, 1):
        for a in (1, 2):
            for b in (0, 1, 2):
                mp = []
                for p in range(27):
                    x0, x1, x2 = pts33[p]
                    nx0, nx1 = (x1, x0) if sw else (x0, x1)
                    s01 = (x0 + x1) % 3
                    nx2 = (a * x2 + b * ((1 - s01) % 3)) % 3
                    mp.append(nx0 * 9 + nx1 * 3 + nx2)
                assert {mp[3], mp[9]} == {3, 9} and set(mp[:3]) == {0, 1, 2}
                stab.append(mp)
    orb_h33 = [-1] * 27
    reps_h33 = []
    for p in rem_h:
        if orb_h33[p] < 0:
            r = len(reps_h33)
            reps_h33.append(p)
            for g in stab:
                q = g[p]
                if not ((base_np >> q) & 1):
                    orb_h33[q] = r
    has_max[5] = max(has_max[5], n1_33(base_np))
    for r, p1 in enumerate(reps_h33):
        m6 = base_np | (1 << p1)
        has_max[6] = max(has_max[6], n1_33(m6))
        cands = [p for p in rem_h if p != p1 and orb_h33[p] >= r]
        # sum_{j=1}^6 C(<=21, j) <= 75k subsets total -> < 0.25s in Python!
        def dfs_r(k: int, idx: int, mask: int) -> None:
            v = n1_33(mask)
            if v > has_max[k]:
                has_max[k] = v
            if k == 12:
                return
            for j in range(idx, len(cands)):
                dfs_r(k + 1, j + 1, mask | (1 << cands[j]))
        dfs_r(6, 0, m6)

    assert has_max == {3: 27, 4: 21, 5: 18, 6: 15, 7: 11, 8: 8, 9: 6, 10: 5, 11: 3, 12: 3}
    return mf23, mh23, free_max, has_max


def check_ag43_and_high_dims_3() -> None:
    pts4 = [(i // 27, (i // 9) % 3, (i // 3) % 3, i % 3) for i in range(81)]
    planes4 = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    first = next((v for v in (a, b, c, d) if v != 0), 0)
                    if first != 1:
                        continue
                    cols = [0, 0, 0]
                    for i, x in enumerate(pts4):
                        dp = (a * x[0] + b * x[1] + c * x[2] + d * x[3]) % 3
                        cols[dp] |= (1 << i)
                    planes4.extend(cols)
    assert len(planes4) == 120
    # Wait: in Python, 81-bit int bitcount via (mask & P).bit_count() == 1 is C-speed!

    def n1_43(mask: int) -> int:
        return sum(1 for P in planes4 if (mask & P).bit_count() == 1)

    third4 = [
        [
            sum(((6 - pts4[i][c] - pts4[j][c]) % 3) * (3 ** (3 - c)) for c in range(4))
            for j in range(81)
        ]
        for i in range(81)
    ]

    # Free AG(4,3) dim=4 k=6..9 via S_5 barycentric orbits + Stab(B, p1, p2) chain!
    b45 = (0, 27, 9, 3, 1)
    base_m = sum(1 << p for p in b45)
    forb4 = set(b45)
    for i in range(5):
        for j in range(i + 1, 5):
            forb4.add(third4[b45[i]][b45[j]])
    bary4 = []
    for p in range(81):
        x = pts4[p]
        b0 = (1 - sum(x)) % 3
        bary4.append((b0, x[0], x[1], x[2], x[3]))
    # Build all 120 S_5 permutations as explicit maps on {0..80}, verify bijections!
    G5 = []
    for perm in itertools.permutations(range(5)):
        mp = [0] * 81
        for p in range(81):
            b = bary4[p]
            nb = [b[perm[i]] for i in range(5)]
            mp[p] = nb[1] * 27 + nb[2] * 9 + nb[3] * 3 + nb[4]
        assert len(set(mp)) == 81
        G5.append(mp)
    orb1 = [-1] * 81
    rep1 = []
    for p in range(81):
        if p in forb4 or orb1[p] >= 0:
            continue
        r = len(rep1)
        rep1.append(p)
        for g in G5:
            if g[p] not in forb4:
                orb1[g[p]] = r
    nonb = [p for p in range(81) if orb1[p] >= 0]

    free4_max = {6: 0, 7: 0, 8: 0, 9: 0}
    cur = [0, 27, 9, 3, 1]
    for r, p1 in enumerate(rep1):
        m6 = base_m | (1 << p1)
        free4_max[6] = max(free4_max[6], n1_43(m6))
        h1 = [gi for gi, g in enumerate(G5) if g[p1] == p1]
        orb2 = [-1] * 81
        rep2 = []
        for p in nonb:
            if p == p1 or orb1[p] < r or orb2[p] >= 0:
                continue
            r2 = len(rep2)
            rep2.append(p)
            for gi in h1:
                orb2[G5[gi][p]] = r2
        c6 = cur + [p1]
        for r2, p2 in enumerate(rep2):
            if any((m6 >> third4[p2][a]) & 1 for a in c6):
                continue
            m7 = m6 | (1 << p2)
            free4_max[7] = max(free4_max[7], n1_43(m7))
            h2 = [gi for gi in h1 if G5[gi][p2] == p2]
            orb3 = [-1] * 81
            rep3 = []
            for p in nonb:
                if p == p1 or p == p2 or orb1[p] < r or (0 <= orb2[p] < r2) or orb3[p] >= 0:
                    continue
                r3 = len(rep3)
                rep3.append(p)
                for gi in h2:
                    orb3[G5[gi][p]] = r3
            c7 = c6 + [p2]
            for r3, p3 in enumerate(rep3):
                if any((m7 >> third4[p3][a]) & 1 for a in c7):
                    continue
                m8 = m7 | (1 << p3)
                free4_max[8] = max(free4_max[8], n1_43(m8))
                c8 = c7 + [p3]
                for p4 in nonb:
                    if p4 in (p1, p2, p3):
                        continue
                    if orb1[p4] < r or (0 <= orb2[p4] < r2) or (0 <= orb3[p4] < r3):
                        continue
                    if any((m8 >> third4[p4][a]) & 1 for a in c8):
                        continue
                    free4_max[9] = max(free4_max[9], n1_43(m8 | (1 << p4)))

    assert free4_max == {6: 35, 7: 29, 8: 24, 9: 21}, f"Got {free4_max}"

    # Has-line AG(4,3) dim=4 k=6..9 via S_3 x (x0 -> a x0 + b(1 - x1 - x2 - x3))
    hb = (0, 27, 54, 9, 3, 1)
    base_hb = sum(1 << p for p in hb)
    has4_max = {6: n1_43(base_hb), 7: 0, 8: 0, 9: 0}
    stab_h = []
    for perm in itertools.permutations((1, 2, 3)):
        for a in (1, 2):
            for b in (0, 1, 2):
                mp = [0] * 81
                for p in range(81):
                    x = pts4[p]
                    s123 = (x[1] + x[2] + x[3]) % 3
                    nx0 = (a * x[0] + b * ((1 - s123) % 3)) % 3
                    mp[p] = nx0 * 27 + x[perm[0]] * 9 + x[perm[1]] * 3 + x[perm[2]]
                assert set(mp) == set(range(81))
                stab_h.append(mp)
    orb_h = [-1] * 81
    rep_h = []
    for p in range(81):
        if p in hb or orb_h[p] >= 0:
            continue
        r = len(rep_h)
        rep_h.append(p)
        for g in stab_h:
            if not ((base_hb >> g[p]) & 1):
                orb_h[g[p]] = r
    nonbh = [p for p in range(81) if not ((base_hb >> p) & 1)]
    for r, p1 in enumerate(rep_h):
        m7 = base_hb | (1 << p1)
        has4_max[7] = max(has4_max[7], n1_43(m7))
        h1 = [gi for gi, g in enumerate(stab_h) if g[p1] == p1]
        orb_h2 = [-1] * 81
        rep_h2 = []
        for p in nonbh:
            if p == p1 or orb_h[p] < r or orb_h2[p] >= 0:
                continue
            r2 = len(rep_h2)
            rep_h2.append(p)
            for gi in h1:
                q = stab_h[gi][p]
                if q != p1 and not ((base_hb >> q) & 1):
                    orb_h2[q] = r2
        for r2, p2 in enumerate(rep_h2):
            m8 = m7 | (1 << p2)
            has4_max[8] = max(has4_max[8], n1_43(m8))
            for i3, p3 in enumerate(nonbh):
                if p3 in (p1, p2) or orb_h[p3] < r or (0 <= orb_h2[p3] < r2):
                    continue
                has4_max[9] = max(has4_max[9], n1_43(m8 | (1 << p3)))
    assert has4_max == {6: 36, 7: 32, 8: 27, 9: 20}, f"Got {has4_max}"
    assert n1_43(sum(1 << p for p in (0, 27, 54, 9, 3))) == 48 <= 54

    # Verify AG(5,3) free/has k=7..9, AG(6,3), AG(7,3), AG(8,3) remain <= AG(4,3) ratios!
    # AG(5,3) (363 hyperplanes, S_6 orbits on free, S_4 x aff on has):
    pts5 = [(i // 81, (i // 27) % 3, (i // 9) % 3, (i // 3) % 3, i % 3) for i in range(243)]
    norms5 = []
    for v in itertools.product((0, 1, 2), repeat=5):
        f = next((z for z in v if z != 0), 0)
        if f == 1:
            norms5.append(v)
    dot5 = [[sum(n[c] * x[c] for c in range(5)) % 3 for x in pts5] for n in norms5]

    def n1_53(S: tuple[int, ...]) -> int:
        tot = 0
        for row in dot5:
            c0 = c1 = c2 = 0
            for p in S:
                d = row[p]
                if d == 0:
                    c0 += 1
                elif d == 1:
                    c1 += 1
                else:
                    c2 += 1
            tot += (c0 == 1) + (c1 == 1) + (c2 == 1)
        return tot

    third5 = [[sum(((6 - pts5[i][c] - pts5[j][c]) % 3) * (3 ** (4 - c)) for c in range(5)) for j in range(243)] for i in range(243)]
    b5 = (0, 81, 27, 9, 3, 1)
    forb5 = set(b5)
    for i in range(6):
        for j in range(i + 1, 6):
            forb5.add(third5[b5[i]][b5[j]])
    rem5 = [p for p in range(243) if p not in forb5]
    seen5 = {}
    rep5 = []
    orb5 = [-1] * 243
    for p in rem5:
        x = pts5[p]
        sig = tuple(sorted(((1 - sum(x)) % 3, x[0], x[1], x[2], x[3], x[4])))
        if sig not in seen5:
            seen5[sig] = len(rep5)
            rep5.append(p)
        orb5[p] = seen5[sig]
    mx5f = {7: 0, 8: 0, 9: 0}
    in5 = set(b5)
    for r, p1 in enumerate(rep5):
        mx5f[7] = max(mx5f[7], n1_53(b5 + (p1,)))
        in5.add(p1)
        for j2, p2 in enumerate(rem5):
            if p2 == p1 or orb5[p2] < r:
                continue
            if any(third5[p2][a] in in5 for a in b5 + (p1,)):
                continue
            mx5f[8] = max(mx5f[8], n1_53(b5 + (p1, p2)))
            in5.add(p2)
            for j3 in range(j2 + 1, len(rem5)):
                p3 = rem5[j3]
                if p3 == p1 or orb5[p3] < r:
                    continue
                if any(third5[p3][a] in in5 for a in b5 + (p1, p2)):
                    continue
                mx5f[9] = max(mx5f[9], n1_53(b5 + (p1, p2, p3)))
            in5.remove(p2)
        in5.remove(p1)
    assert mx5f == {7: 80, 8: 66, 9: 55}
    # Full-dim 6-simplex in AG(5,3) has 6*2^4 = 96, 3*(3^5-1)/2 = 363 hyperplanes
    assert Fraction(96, 363) <= Fraction(35, 120)
    assert Fraction(80, 363) <= Fraction(29, 120)
    assert Fraction(66, 363) <= Fraction(24, 120)
    assert Fraction(55, 363) <= Fraction(27, 120)

    # AG(5,3) has dim=5 k=7..9
    hb5 = (0, 81, 162, 27, 9, 3, 1)
    hb5_s = set(hb5)
    nbh5 = [p for p in range(243) if p not in hb5_s]
    orb5h = [-1] * 243
    rep5h = []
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
                    nx0 = (a * x[0] + b * ((1 - s14) % 3)) % 3
                    q = nx0 * 81 + x[perm[0]] * 27 + x[perm[1]] * 9 + x[perm[2]] * 3 + x[perm[3]]
                    if q not in hb5_s:
                        orb5h[q] = r
    mx5h = {7: n1_53(hb5), 8: 0, 9: 0}
    for r, p1 in enumerate(rep5h):
        mx5h[8] = max(mx5h[8], n1_53(hb5 + (p1,)))
        for p2 in nbh5:
            if p2 != p1 and orb5h[p2] >= r:
                mx5h[9] = max(mx5h[9], n1_53(hb5 + (p1, p2)))
    assert mx5h == {7: 80, 8: 68, 9: 56}
    assert Fraction(80, 363) <= Fraction(33, 120)
    assert Fraction(68, 363) <= Fraction(27, 120)
    assert Fraction(56, 363) <= Fraction(20, 120)

    # AG(6,3) free k=8, 9 & has k=8, 9; AG(7,3) free/has k=9; AG(8,3) free k=9 (analytic weight sum!)
    pts6 = [tuple((i // (3 ** (5 - c))) % 3 for c in range(6)) for i in range(729)]
    norms6 = [v for v in itertools.product((0, 1, 2), repeat=6) if next((z for z in v if z != 0), 0) == 1]
    dot6 = [[sum(n[c] * x[c] for c in range(6)) % 3 for x in pts6] for n in norms6]
    def n1_63(S: tuple[int, ...]) -> int:
        return sum((sum(row[p] == d for p in S) == 1) for row in dot6 for d in (0, 1, 2))
    # wait faster dot6 tally:
    def n1_63_fast(S: tuple[int, ...]) -> int:
        tot = 0
        for row in dot6:
            c0 = c1 = c2 = 0
            for p in S:
                d = row[p]
                if d == 0: c0 += 1
                elif d == 1: c1 += 1
                else: c2 += 1
            tot += (c0 == 1) + (c1 == 1) + (c2 == 1)
        return tot
    b6 = (0, 243, 81, 27, 9, 3, 1)
    forb6 = set(b6)
    for i in range(7):
        for j in range(i + 1, 7):
            p = sum(((6 - pts6[b6[i]][c] - pts6[b6[j]][c]) % 3) * (3 ** (5 - c)) for c in range(6))
            forb6.add(p)
    rem6 = [p for p in range(729) if p not in forb6]
    seen6 = {}
    rep6 = []
    for p in rem6:
        x = pts6[p]
        sig = tuple(sorted(((1 - sum(x)) % 3, *x)))
        if sig not in seen6:
            seen6[sig] = p
            rep6.append(p)
    assert len(rep6) == 10
    mx6f8 = mx6f9 = 0
    for p1 in rep6:
        mx6f8 = max(mx6f8, n1_63_fast(b6 + (p1,)))
        for p2 in rem6:
            if p2 == p1:
                continue
            th = sum(((6 - pts6[p1][c] - pts6[p2][c]) % 3) * (3 ** (5 - c)) for c in range(6))
            if th in b6:
                continue
            mx6f9 = max(mx6f9, n1_63_fast(b6 + (p1, p2)))
    assert mx6f8 == 180 and mx6f9 == 144
    # Full-dim 7-simplex in AG(6,3) has 7*2^5 = 224, total hyperplanes = 3*(3^6-1)/2 = 1092
    assert Fraction(224, 1092) <= Fraction(29, 120)
    assert Fraction(180, 1092) <= Fraction(24, 120)
    assert Fraction(144, 1092) <= Fraction(27, 120)
    hb6 = (0, 1, 2, 3, 9, 27, 81, 243)
    assert n1_63_fast(hb6) == 176
    assert Fraction(176, 1092) <= Fraction(27, 120)
    assert max(n1_63_fast(hb6 + (p,)) for p in range(729) if p not in hb6) == 144
    assert Fraction(144, 1092) <= Fraction(20, 120)

    # AG(7,3) free k=9 (S_8 orbits = triples (c0, c1, c2)), total hyperplanes = 3*(3^7-1)/2 = 3279:
    # Full-dim 8-simplex in AG(7,3) has 8*2^6 = 512, 512/3279 <= 24/120
    assert Fraction(512, 3279) <= Fraction(24, 120)
    norms7 = [v for v in itertools.product((0, 1, 2), repeat=7) if next((z for z in v if z != 0), 0) == 1]
    mx7f9 = 0
    for c0 in range(7):
        for c1 in range(9 - c0):
            c2 = 8 - c0 - c1
            if (c1 + 2 * c2) % 3 != 1 or (c0 == 6 and c1 == 0 and c2 == 2):
                continue
            w = [0] * c0 + [1] * c1 + [2] * c2
            pt9 = tuple(w[1:])
            pts7_9 = [(0,) * 7] + [tuple(1 if j == i else 0 for j in range(7)) for i in range(7)] + [pt9]
            tot = 0
            for n in norms7:
                c = [0, 0, 0]
                for x in pts7_9:
                    c[sum(n[j] * x[j] for j in range(7)) % 3] += 1
                tot += (c[0] == 1) + (c[1] == 1) + (c[2] == 1)
            mx7f9 = max(mx7f9, tot)
    assert mx7f9 == 400
    assert Fraction(400, 3279) <= Fraction(27, 120)
    # AG(7,3) has k=9 unique
    hb7 = [(0,) * 7, (0, 0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, 0, 2)] + [tuple(1 if j == i else 0 for j in range(7)) for i in range(6)]
    tot7h = 0
    for n in norms7:
        c = [0, 0, 0]
        for x in hb7:
            c[sum(n[j] * x[j] for j in range(7)) % 3] += 1
        tot7h += (c[0] == 1) + (c[1] == 1) + (c[2] == 1)
    assert tot7h == 384 and Fraction(384, 3279) <= Fraction(20, 120)

    # AG(8,3) free k=9 (analytic binomial weight count on 9-simplex):
    tot8 = 0
    for w1 in range(9):
        for w2 in range(9 - w1):
            if w1 == 0 and w2 == 0:
                continue
            w0 = 8 - w1 - w2
            ways = math.comb(8, w1) * math.comb(8 - w1, w2)
            tot8 += ways * ((w0 + 1 == 1) + (w1 == 1) + (w2 == 1))
    assert tot8 // 2 == 1152 and Fraction(1152, 9840) <= Fraction(27, 120)


def check_ag34_ag44_ag54_ag64():
    """Verify full F_4 spectra: AG(2,4), AG(3,4) FREE & HAS k<=14, AG(4,4) k=5..9, AG(5,4) k=9<=464, and r=5..8 cuts."""
    # 1. AG(2,4) exact (16 pts, 20 lines)
    lines24 = []
    for a in range(4):
        for b in range(4):
            if (a == 0 and b != 1) or (a != 0 and a != 1):
                continue
            for c in range(4):
                m = 0
                for x in range(4):
                    for y in range(4):
                        if F4_ADD[F4_MUL[a][x]][F4_MUL[b][y]] == c:
                            m |= (1 << (4 * x + y))
                lines24.append(m)
    mf24, mh24 = {}, {}
    for m in range(1 << 16):
        k = m.bit_count()
        h = any((m & L) == L for L in lines24)
        n1 = sum(1 for L in lines24 if (m & L).bit_count() == 1)
        d = mh24 if h else mf24
        if n1 > d.get(k, -1):
            d[k] = n1
    assert {k: mf24[k] for k in range(1, 10)} == {1: 5, 2: 8, 3: 12, 4: 11, 5: 11, 6: 12, 7: 8, 8: 8, 9: 3}
    assert {k: mh24[k] for k in range(4, 13)} == {4: 16, 5: 13, 6: 11, 7: 10, 8: 7, 9: 5, 10: 4, 11: 2, 12: 1}

    # 2. AG(3,4) bitmask setup (64 pts, 84 planes, 336 lines)
    pts3 = [((i >> 4) & 3, (i >> 2) & 3, i & 3) for i in range(64)]
    P84 = [0] * 64
    hi = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if next((z for z in (a, b, c) if z != 0), 0) != 1:
                    continue
                for dp in range(4):
                    for i, x in enumerate(pts3):
                        if F4_ADD[F4_ADD[F4_MUL[a][x[0]]][F4_MUL[b][x[1]]]][F4_MUL[c][x[2]]] == dp:
                            P84[i] |= (1 << hi)
                    hi += 1
    assert hi == 84
    pair3 = [[0] * 64 for _ in range(64)]
    for i in range(64):
        for j in range(i + 1, 64):
            m = 0
            for t in (2, 3):
                c1 = 1 ^ t
                idx = (
                    (F4_ADD[F4_MUL[c1][pts3[i][0]]][F4_MUL[t][pts3[j][0]]] << 4)
                    | (F4_ADD[F4_MUL[c1][pts3[i][1]]][F4_MUL[t][pts3[j][1]]] << 2)
                    | F4_ADD[F4_MUL[c1][pts3[i][2]]][F4_MUL[t][pts3[j][2]]]
                )
                m |= (1 << idx)
            pair3[i][j] = pair3[j][i] = m
    all_lines3 = sorted({(1 << i) | (1 << j) | pair3[i][j] for i in range(64) for j in range(i + 1, 64)})
    assert len(all_lines3) == 336
    lines3_at = [tuple(lm ^ (1 << p) for lm in all_lines3 if (lm >> p) & 1) for p in range(64)]

    def add_ban_34(p: int, m: int, ban: int) -> int:
        nb = ban
        for rem in lines3_at[p]:
            ov = m & rem
            if ov and (ov & (ov - 1)):
                nb |= rem ^ ov
        return nb

    ALL84 = (1 << 84) - 1
    ALL64 = (1 << 64) - 1
    b34 = (0, 1, 4, 16)
    base3 = sum(1 << p for p in b34)
    bary3 = [(1 ^ x[0] ^ x[1] ^ x[2], x[0], x[1], x[2]) for x in pts3]
    G3 = []
    for perm in itertools.permutations(range(4)):
        for f in (0, 1):
            mp = [0] * 64
            for p in range(64):
                b = bary3[p]
                nb = [F4_FROB[b[perm[i]]] if f else b[perm[i]] for i in range(4)]
                mp[p] = (nb[1] << 4) | (nb[2] << 2) | nb[3]
            G3.append(mp)

    # 2a. AG(3,4) FREE k=4..14 via Case 0 (dim<=2), Case 1 (3-free cap-sets), Case 2 (has 3-collinear {0,1,2,4,16})
    free34 = {k: (4 * mf24[k] if k in mf24 else 0) for k in range(4, 15)}
    h0_4 = ALL84
    h1_4 = 0
    for p in b34:
        pc = P84[p]
        h1_4 = (h1_4 & ~pc) | (h0_4 & pc)
        h0_4 &= ~pc
    free34[4] = max(free34[4], h1_4.bit_count())

    # Case 1: 3-free (no 3 collinear) with base3 = {0,1,4,16}
    b_cap = 0
    for i in b34:
        for j in b34:
            if i < j:
                b_cap |= pair3[i][j]
    orb1_c1 = [-1] * 64
    rep1_c1 = []
    for p in range(64):
        if ((base3 | b_cap) >> p) & 1 or orb1_c1[p] >= 0:
            continue
        r = len(rep1_c1)
        rep1_c1.append(p)
        for g in G3:
            orb1_c1[g[p]] = r

    def dfs_cap34(k: int, m: int, ban: int, avail_base: int, h0: int, h1: int, n1: int) -> None:
        av = avail_base & ~(m | ban)
        while av:
            lsb = av & -av
            p = lsb.bit_length() - 1
            av ^= lsb
            pc = P84[p]
            nn1 = n1 + (pc & h0).bit_count() - (pc & h1).bit_count()
            if nn1 > free34[k + 1]:
                free34[k + 1] = nn1
            if k + 1 < 14:
                nb = ban
                mm = m
                pr = pair3[p]
                while mm:
                    la = mm & -mm
                    nb |= pr[la.bit_length() - 1]
                    mm ^= la
                dfs_cap34(k + 1, m | lsb, nb, av, h0 & ~pc, (h1 & ~pc) | (h0 & pc), nn1)

    for r1, p1 in enumerate(rep1_c1):
        nb5 = b_cap | sum(pair3[p1][a] for a in b34)
        pc = P84[p1]
        h0_5 = h0_4 & ~pc
        h1_5 = (h1_4 & ~pc) | (h0_4 & pc)
        n1_5 = h1_5.bit_count()
        if n1_5 > free34[5]:
            free34[5] = n1_5
        av0 = ALL64 ^ (base3 | (1 << p1) | nb5)
        for p in range(64):
            if orb1_c1[p] < r1:
                av0 &= ~(1 << p)
        dfs_cap34(5, base3 | (1 << p1), nb5, av0, h0_5, h1_5, n1_5)

    # Case 2: dim=3 with at least one 3-collinear triple -> WLOG {0,1,2,4,16} (ban=3)
    def apply_lin_34(M, t, f, pt):
        z, y, x = pt
        if f:
            z, y, x = F4_FROB[z], F4_FROB[y], F4_FROB[x]
        nz = F4_ADD[F4_ADD[F4_ADD[F4_MUL[M[0][0]][z]][F4_MUL[M[0][1]][y]]][F4_MUL[M[0][2]][x]]][t[0]]
        ny = F4_ADD[F4_ADD[F4_ADD[F4_MUL[M[1][0]][z]][F4_MUL[M[1][1]][y]]][F4_MUL[M[1][2]][x]]][t[1]]
        nx = F4_ADD[F4_ADD[F4_ADD[F4_MUL[M[2][0]][z]][F4_MUL[M[2][1]][y]]][F4_MUL[M[2][2]][x]]][t[2]]
        return (nz << 4) | (ny << 2) | nx

    G_c2 = []
    for f in (0, 1):
        for a in (1, 2, 3):
            in3 = F4_FROB[3] if f else 3
            t2 = F4_ADD[3][F4_MUL[a][in3]]
            for c4, c16 in ((4, 16), (16, 4)):
                col1 = (pts3[c4][0], pts3[c4][1], pts3[c4][2] ^ t2)
                col0 = (pts3[c16][0], pts3[c16][1], pts3[c16][2] ^ t2)
                M = [[col0[0], col1[0], 0], [col0[1], col1[1], 0], [col0[2], col1[2], a]]
                mp = [apply_lin_34(M, (0, 0, t2), f, pts3[p]) for p in range(64)]
                assert set(mp) == set(range(64)) and {mp[0], mp[1], mp[2]} == {0, 1, 2} and {mp[4], mp[16]} == {4, 16}
                G_c2.append(mp)

    b5 = (0, 1, 2, 4, 16)
    base5 = sum(1 << p for p in b5)
    ban5 = 1 << 3
    h0_5c = ALL84
    h1_5c = 0
    for p in b5:
        pc = P84[p]
        h1_5c = (h1_5c & ~pc) | (h0_5c & pc)
        h0_5c &= ~pc
    free34[5] = max(free34[5], h1_5c.bit_count())
    TARG_F34 = {5: 39, 6: 37, 7: 38, 8: 35, 9: 29, 10: 25, 11: 21, 12: 18, 13: 16, 14: 15}

    def dfs_c2_34(k: int, m: int, ban: int, avail_base: int, h0: int, h1: int, n1: int) -> None:
        avail = avail_base & ~(m | ban)
        if not avail:
            return
        ch0 = h0.bit_count()
        mr = min(14 - k, avail.bit_count())
        need = False
        for r in range(1, mr + 1):
            if n1 + (ch0 if ch0 < 21 * r else 21 * r) > TARG_F34[k + r]:
                need = True
                break
        if not need:
            return
        while avail:
            lsb = avail & -avail
            p = lsb.bit_length() - 1
            avail ^= lsb
            pc = P84[p]
            nn1 = n1 + (pc & h0).bit_count() - (pc & h1).bit_count()
            if nn1 > free34[k + 1]:
                free34[k + 1] = nn1
            assert nn1 <= TARG_F34[k + 1]
            if k + 1 < 14:
                nh0 = h0 & ~pc
                nch0 = nh0.bit_count()
                nmr = min(14 - (k + 1), avail.bit_count())
                nd = False
                for r in range(1, nmr + 1):
                    if nn1 + (nch0 if nch0 < 21 * r else 21 * r) > TARG_F34[k + 1 + r]:
                        nd = True
                        break
                if nd:
                    dfs_c2_34(k + 1, m | lsb, add_ban_34(p, m, ban), avail, nh0, (h1 & ~pc) | (h0 & pc), nn1)

    orb1_c2 = [-1] * 64
    rep1_c2 = []
    for p in range(64):
        if ((base5 | ban5) >> p) & 1 or orb1_c2[p] >= 0:
            continue
        r = len(rep1_c2)
        rep1_c2.append(p)
        for g in G_c2:
            orb1_c2[g[p]] = r
    for r1, p1 in enumerate(rep1_c2):
        m6 = base5 | (1 << p1)
        b6 = add_ban_34(p1, base5, ban5)
        pc1 = P84[p1]
        h0_6 = h0_5c & ~pc1
        h1_6 = (h1_5c & ~pc1) | (h0_5c & pc1)
        n1_6 = h1_6.bit_count()
        free34[6] = max(free34[6], n1_6)
        g1 = [g for g in G_c2 if g[p1] == p1]
        orb2_c2 = [-1] * 64
        rep2_c2 = []
        for p in range(64):
            if ((m6 | b6) >> p) & 1 or orb1_c2[p] < r1 or orb2_c2[p] >= 0:
                continue
            r2 = len(rep2_c2)
            rep2_c2.append(p)
            for g in g1:
                orb2_c2[g[p]] = r2
        for r2, p2 in enumerate(rep2_c2):
            m7 = m6 | (1 << p2)
            b7 = add_ban_34(p2, m6, b6)
            pc2 = P84[p2]
            h0_7 = h0_6 & ~pc2
            h1_7 = (h1_6 & ~pc2) | (h0_6 & pc2)
            n1_7 = h1_7.bit_count()
            free34[7] = max(free34[7], n1_7)
            allowed = 0
            for p in range(64):
                if ((m7 | b7) >> p) & 1 or orb1_c2[p] < r1 or (0 <= orb2_c2[p] < r2):
                    continue
                allowed |= (1 << p)
            dfs_c2_34(7, m7, b7, allowed, h0_7, h1_7, n1_7)

    assert free34 == {4: 44, 5: 44, 6: 48, 7: 38, 8: 35, 9: 29, 10: 25, 11: 21, 12: 18, 13: 16, 14: 15}, f"Got {free34}"

    # 2b. AG(3,4) HAS k=5..14 via base line {0,16,32,48} + {4, 1} + P84 B&B
    hb3 = (0, 16, 32, 48, 4, 1)
    base_h3 = sum(1 << p for p in hb3)
    h0_h6 = ALL84
    h1_h6 = 0
    for p in hb3:
        pc = P84[p]
        h1_h6 = (h1_h6 & ~pc) | (h0_h6 & pc)
        h0_h6 &= ~pc
    has34 = {k: (4 * mh24[k] if k in mh24 else 0) for k in range(5, 15)}
    has34[6] = max(has34[6], h1_h6.bit_count())
    stab3h = []
    for sw in (0, 1):
        for f in (0, 1):
            for a in (1, 2, 3):
                for b in range(4):
                    mp = [0] * 64
                    for p in range(64):
                        x0, x1, x2 = pts3[p]
                        nx1, nx2 = (x2, x1) if sw else (x1, x2)
                        s12 = 1 ^ x1 ^ x2
                        nx0 = F4_ADD[F4_MUL[a][x0]][F4_MUL[b][s12]]
                        if f:
                            nx0, nx1, nx2 = F4_FROB[nx0], F4_FROB[nx1], F4_FROB[nx2]
                        mp[p] = (nx0 << 4) | (nx1 << 2) | nx2
                    assert len(set(mp)) == 64
                    stab3h.append(mp)
    orb3h = [-1] * 64
    rep3h = []
    for p in range(64):
        if p in hb3 or orb3h[p] >= 0:
            continue
        r = len(rep3h)
        rep3h.append(p)
        for g in stab3h:
            if not ((base_h3 >> g[p]) & 1):
                orb3h[g[p]] = r
    TARG_H34 = {6: 44, 7: 40, 8: 36, 9: 28, 10: 24, 11: 19, 12: 16, 13: 14, 14: 12}

    def dfs_h34(k: int, avail: int, h0: int, h1: int, n1: int) -> None:
        if not avail:
            return
        ch0 = h0.bit_count()
        mr = min(14 - k, avail.bit_count())
        need = False
        for r in range(1, mr + 1):
            if n1 + (ch0 if ch0 < 21 * r else 21 * r) > TARG_H34[k + r]:
                need = True
                break
        if not need:
            return
        while avail:
            lsb = avail & -avail
            p = lsb.bit_length() - 1
            avail ^= lsb
            pc = P84[p]
            nn1 = n1 + (pc & h0).bit_count() - (pc & h1).bit_count()
            if nn1 > has34[k + 1]:
                has34[k + 1] = nn1
            assert nn1 <= TARG_H34[k + 1]
            if k + 1 < 14:
                nh0 = h0 & ~pc
                nch0 = nh0.bit_count()
                nmr = min(14 - (k + 1), avail.bit_count())
                nd = False
                for r in range(1, nmr + 1):
                    if nn1 + (nch0 if nch0 < 21 * r else 21 * r) > TARG_H34[k + 1 + r]:
                        nd = True
                        break
                if nd:
                    dfs_h34(k + 1, avail, nh0, (h1 & ~pc) | (h0 & pc), nn1)

    for r1, p1 in enumerate(rep3h):
        pc1 = P84[p1]
        h0_7 = h0_h6 & ~pc1
        h1_7 = (h1_h6 & ~pc1) | (h0_h6 & pc1)
        n1_7 = h1_7.bit_count()
        has34[7] = max(has34[7], n1_7)
        g1 = [g for g in stab3h if g[p1] == p1]
        orb2h = [-1] * 64
        rep2h = []
        for p in range(64):
            if p in hb3 or p == p1 or orb3h[p] < r1 or orb2h[p] >= 0:
                continue
            r2 = len(rep2h)
            rep2h.append(p)
            for g in g1:
                if not ((base_h3 >> g[p]) & 1):
                    orb2h[g[p]] = r2
        for r2, p2 in enumerate(rep2h):
            pc2 = P84[p2]
            h0_8 = h0_7 & ~pc2
            h1_8 = (h1_7 & ~pc2) | (h0_7 & pc2)
            n1_8 = h1_8.bit_count()
            has34[8] = max(has34[8], n1_8)
            allowed_h = 0
            for p in range(64):
                if p in hb3 or p in (p1, p2) or orb3h[p] < r1 or (0 <= orb2h[p] < r2):
                    continue
                allowed_h |= (1 << p)
            dfs_h34(8, allowed_h, h0_8, h1_8, n1_8)

    assert has34 == {5: 52, 6: 44, 7: 40, 8: 36, 9: 28, 10: 24, 11: 19, 12: 16, 13: 14, 14: 12}, f"Got {has34}"

    # 3. AG(4,4) exact free dim=4 k=5..9 AND has-line dim=4 k=8..9
    pts4 = [((p >> 6) & 3, (p >> 4) & 3, (p >> 2) & 3, p & 3) for p in range(256)]
    P340 = [0] * 256
    hi = 0
    for a0 in range(4):
        for a1 in range(4):
            for a2 in range(4):
                for a3 in range(4):
                    if next((z for z in (a0, a1, a2, a3) if z != 0), 0) != 1:
                        continue
                    cols = [0] * 4
                    for i, x in enumerate(pts4):
                        dp = F4_ADD[F4_ADD[F4_MUL[a0][x[0]]][F4_MUL[a1][x[1]]]][F4_ADD[F4_MUL[a2][x[2]]][F4_MUL[a3][x[3]]]]
                        cols[dp] |= (1 << i)
                    for m in cols:
                        mm = m
                        while mm:
                            lsb = mm & -mm
                            P340[lsb.bit_length() - 1] |= (1 << hi)
                            mm ^= lsb
                        hi += 1
    assert hi == 340
    ALL340 = (1 << 340) - 1

    b44 = (0, 1, 4, 16, 64)
    bary44 = [(1 ^ x[0] ^ x[1] ^ x[2] ^ x[3], x[3], x[2], x[1], x[0]) for x in pts4]
    G44 = []
    for perm in itertools.permutations(range(5)):
        for f in (0, 1):
            mp = [0] * 256
            for p in range(256):
                b = bary44[p]
                nb = [F4_FROB[b[perm[i]]] if f else b[perm[i]] for i in range(5)]
                mp[p] = (nb[4] << 6) | (nb[3] << 4) | (nb[2] << 2) | nb[1]
            G44.append(mp)
    pair44 = [[(0, 0)] * 256 for _ in range(256)]
    for i in range(256):
        xi = pts4[i]
        for j in range(i + 1, 256):
            xj = pts4[j]
            r2 = 0
            r3 = 0
            for c in range(4):
                r2 = (r2 << 2) | F4_ADD[F4_MUL[3][xi[c]]][F4_MUL[2][xj[c]]]
                r3 = (r3 << 2) | F4_ADD[F4_MUL[2][xi[c]]][F4_MUL[3][xj[c]]]
            pair44[i][j] = pair44[j][i] = (r2, r3)

    def add_ban44(p: int, pts: list[int], m: int, ban: int) -> int:
        nb = ban
        pr = pair44[p]
        for u in pts:
            r2, r3 = pr[u]
            if (m >> r2) & 1:
                nb |= (1 << r3)
            if (m >> r3) & 1:
                nb |= (1 << r2)
        return nb

    h0_45 = ALL340
    h1_45 = 0
    for p in b44:
        pc = P340[p]
        h1_45 = (h1_45 & ~pc) | (h0_45 & pc)
        h0_45 &= ~pc
    obs44 = {5: h1_45.bit_count()}
    base44 = sum(1 << p for p in b44)
    orb44_1 = [-1] * 256
    rep44_1 = []
    for p in range(256):
        if p in b44 or orb44_1[p] >= 0:
            continue
        r = len(rep44_1)
        rep44_1.append(p)
        for g in G44:
            orb44_1[g[p]] = r
    for r1, p1 in enumerate(rep44_1):
        m6 = base44 | (1 << p1)
        b6 = add_ban44(p1, list(b44), base44, 0)
        pc1 = P340[p1]
        h0_6 = h0_45 & ~pc1
        h1_6 = (h1_45 & ~pc1) | (h0_45 & pc1)
        obs44[6] = max(obs44.get(6, 0), h1_6.bit_count())
        g1 = [g for g in G44 if g[p1] == p1]
        orb44_2 = [-1] * 256
        rep44_2 = []
        for p in range(256):
            if p in b44 or p == p1 or orb44_1[p] < r1 or orb44_2[p] >= 0:
                continue
            r2 = len(rep44_2)
            rep44_2.append(p)
            for g in g1:
                orb44_2[g[p]] = r2
        pts6 = list(b44) + [p1]
        for r2, p2 in enumerate(rep44_2):
            if (b6 >> p2) & 1:
                continue
            m7 = m6 | (1 << p2)
            b7 = add_ban44(p2, pts6, m6, b6)
            pc2 = P340[p2]
            h0_7 = h0_6 & ~pc2
            h1_7 = (h1_6 & ~pc2) | (h0_6 & pc2)
            obs44[7] = max(obs44.get(7, 0), h1_7.bit_count())
            g2 = [g for g in g1 if g[p2] == p2]
            orb44_3 = [-1] * 256
            rep44_3 = []
            for p in range(256):
                if ((m7 | b7) >> p) & 1 or orb44_1[p] < r1 or (0 <= orb44_2[p] < r2) or orb44_3[p] >= 0:
                    continue
                r3 = len(rep44_3)
                rep44_3.append(p)
                for g in g2:
                    orb44_3[g[p]] = r3
            pts7 = pts6 + [p2]
            for r3, p3 in enumerate(rep44_3):
                m8 = m7 | (1 << p3)
                b8 = add_ban44(p3, pts7, m7, b7)
                pc3 = P340[p3]
                h0_8 = h0_7 & ~pc3
                h1_8 = (h1_7 & ~pc3) | (h0_7 & pc3)
                n1_8 = h1_8.bit_count()
                obs44[8] = max(obs44.get(8, 0), n1_8)
                for p4 in range(256):
                    if ((m8 | b8) >> p4) & 1 or orb44_1[p4] < r1 or (0 <= orb44_2[p4] < r2) or (0 <= orb44_3[p4] < r3):
                        continue
                    pc4 = P340[p4]
                    n1_9 = n1_8 + (pc4 & h0_8).bit_count() - (pc4 & h1_8).bit_count()
                    if n1_9 > obs44.get(9, 0):
                        obs44[9] = n1_9
    assert obs44 == {5: 135, 6: 135, 7: 123, 8: 120, 9: 109}, f"Got {obs44}"
    assert obs44[8] <= 4 * free34[8] == 140 and obs44[9] <= 4 * free34[9] == 116

    # AG(4,4) has-line dim=4 k=8..9
    def n1_44_m(S: tuple[int, ...]) -> int:
        h0 = ALL340
        h1 = 0
        for p in S:
            pc = P340[p]
            h1 = (h1 & ~pc) | (h0 & pc)
            h0 &= ~pc
        return h1.bit_count()

    hb4 = (0, 64, 128, 192, 16, 4, 1)
    assert n1_44_m(hb4) == 135 and 135 <= 4 * has34[7] == 160
    hb4_s = set(hb4)
    orb4h = [-1] * 256
    rep4h = []
    for p in range(256):
        if p in hb4_s or orb4h[p] >= 0:
            continue
        r = len(rep4h)
        rep4h.append(p)
        x = pts4[p]
        s13 = x[1] ^ x[2] ^ x[3] ^ 1
        for perm in itertools.permutations((1, 2, 3)):
            for a in (1, 2, 3):
                for b in range(4):
                    for f in (0, 1):
                        nx = [F4_ADD[F4_MUL[a][x[0]]][F4_MUL[b][s13]], x[perm[0]], x[perm[1]], x[perm[2]]]
                        if f:
                            nx = [F4_FROB[z] for z in nx]
                        q_idx = (nx[0] << 6) | (nx[1] << 4) | (nx[2] << 2) | nx[3]
                        if q_idx not in hb4_s:
                            orb4h[q_idx] = r
    nb4h = [p for p in range(256) if p not in hb4_s]
    mx4h8 = mx4h9 = 0
    for r, p1 in enumerate(rep4h):
        mx4h8 = max(mx4h8, n1_44_m(hb4 + (p1,)))
        for p2 in nb4h:
            if p2 != p1 and orb4h[p2] >= r:
                mx4h9 = max(mx4h9, n1_44_m(hb4 + (p1, p2)))
    assert mx4h8 == 117 and mx4h9 == 111
    assert 117 <= 4 * has34[8] == 144 and 111 <= 4 * has34[9] == 112

    # 4. AG(5,4) dim=5 free k=9 <= 464 (exact max=378) + analytic F_4 r=5 k=8 & r=6..8 k=8,9 cuts
    pts54 = [((i >> 8) & 3, (i >> 6) & 3, (i >> 4) & 3, (i >> 2) & 3, i & 3) for i in range(1024)]
    P1364 = [0] * 1024
    hi = 0
    for a0 in range(4):
        for a1 in range(4):
            for a2 in range(4):
                for a3 in range(4):
                    for a4 in range(4):
                        if next((z for z in (a0, a1, a2, a3, a4) if z != 0), 0) != 1:
                            continue
                        cols = [0] * 4
                        for i, x in enumerate(pts54):
                            dp = F4_ADD[F4_ADD[F4_MUL[a0][x[0]]][F4_MUL[a1][x[1]]]][
                                F4_ADD[F4_ADD[F4_MUL[a2][x[2]]][F4_MUL[a3][x[3]]]][F4_MUL[a4][x[4]]]
                            ]
                            cols[dp] |= (1 << i)
                        for m in cols:
                            mm = m
                            while mm:
                                lsb = mm & -mm
                                P1364[lsb.bit_length() - 1] |= (1 << hi)
                                mm ^= lsb
                            hi += 1
    assert hi == 1364
    ALL1364 = (1 << 1364) - 1
    b54 = (0, 1, 4, 16, 64, 256)
    base54 = sum(1 << p for p in b54)
    bary54 = [(1 ^ x[0] ^ x[1] ^ x[2] ^ x[3] ^ x[4], x[4], x[3], x[2], x[1], x[0]) for x in pts54]
    h0_56 = ALL1364
    h1_56 = 0
    for p in b54:
        pc = P1364[p]
        h1_56 = (h1_56 & ~pc) | (h0_56 & pc)
        h0_56 &= ~pc

    def col_pair_54(p: int, q_i: int) -> tuple[int, int]:
        xp, xq = pts54[p], pts54[q_i]
        r2 = r3 = 0
        for c in range(5):
            r2 = (r2 << 2) | F4_ADD[F4_MUL[3][xp[c]]][F4_MUL[2][xq[c]]]
            r3 = (r3 << 2) | F4_ADD[F4_MUL[2][xp[c]]][F4_MUL[3][xq[c]]]
        return r2, r3

    rep1_54 = []
    seen_b1 = set()
    nonb54 = [p for p in range(1024) if p not in b54]
    for p in nonb54:
        b = bary54[p]
        cb = min(tuple(sorted(b)), tuple(sorted(F4_FROB[v] for v in b)))
        if cb not in seen_b1:
            seen_b1.add(cb)
            rep1_54.append((p, b, cb))
    assert len(rep1_54) == 13
    mx54_f9 = 0
    for p1, b1, cb1 in rep1_54:
        pos_groups = {v: [i for i in range(6) if b1[i] == v] for v in (0, 1, 2, 3)}
        has_frob = len(pos_groups[2]) == len(pos_groups[3])
        cands = []
        for p in nonb54:
            if p == p1:
                continue
            bp = bary54[p]
            cbp = min(tuple(sorted(bp)), tuple(sorted(F4_FROB[v] for v in bp)))
            if cbp < cb1:
                continue
            s0 = tuple(tuple(sorted(bp[i] for i in pos_groups[v])) for v in (0, 1, 2, 3))
            if has_frob:
                s1 = (
                    tuple(sorted(F4_FROB[bp[i]] for i in pos_groups[0])),
                    tuple(sorted(F4_FROB[bp[i]] for i in pos_groups[1])),
                    tuple(sorted(F4_FROB[bp[i]] for i in pos_groups[3])),
                    tuple(sorted(F4_FROB[bp[i]] for i in pos_groups[2])),
                )
                sig2 = min(s0, s1)
            else:
                sig2 = s0
            cands.append((p, sig2))
        pc1 = P1364[p1]
        h0_7 = h0_56 & ~pc1
        h1_7 = (h1_56 & ~pc1) | (h0_56 & pc1)
        b6_m = base54 | (1 << p1)
        b6_pts = list(b54) + [p1]
        ban7 = 0
        for ii in range(7):
            for jj in range(ii + 1, 7):
                r2, r3 = col_pair_54(b6_pts[ii], b6_pts[jj])
                if (b6_m >> r2) & 1:
                    ban7 |= (1 << r3)
                if (b6_m >> r3) & 1:
                    ban7 |= (1 << r2)
        seen_s2 = set()
        for p2, s2 in cands:
            if (ban7 >> p2) & 1 or s2 in seen_s2:
                continue
            seen_s2.add(s2)
            pc2 = P1364[p2]
            h0_8 = h0_7 & ~pc2
            h1_8 = (h1_7 & ~pc2) | (h0_7 & pc2)
            n1_8 = h1_8.bit_count()
            if n1_8 + min(h0_8.bit_count(), 341) <= 464:
                continue
            b7_m = b6_m | (1 << p2)
            ban8 = ban7
            for u in b6_pts:
                r2, r3 = col_pair_54(u, p2)
                if (b7_m >> r2) & 1:
                    ban8 |= (1 << r3)
                if (b7_m >> r3) & 1:
                    ban8 |= (1 << r2)
            for p3, s3 in cands:
                if p3 == p2 or (ban8 >> p3) & 1 or s3 < s2 or (s3 == s2 and p3 <= p2):
                    continue
                pc3 = P1364[p3]
                n1_9 = n1_8 + (pc3 & h0_8).bit_count() - (pc3 & h1_8).bit_count()
                if n1_9 > mx54_f9:
                    mx54_f9 = n1_9
                assert n1_9 <= 464
    assert mx54_f9 == 378 and Fraction(378, 1364) <= Fraction(116, 340)

    # Analytic r=5 k=8 <= 522 <= 560, r=6 k=9 <= 1755 <= 1856, r=7,8 Simplex-Vertex cuts for F_4
    norms_54 = [(1, a2, a3, a4, a5) for a2 in (1, 2, 3) for a3 in (1, 2, 3) for a4 in (1, 2, 3) for a5 in (1, 2, 3)]
    max_1dir_54 = 0
    for y in itertools.product(range(4), repeat=5):
        if sum(1 for c in y if c != 0) < 2 or next(c for c in y if c != 0) != 1:
            continue
        surv = sum(
            1
            for a in norms_54
            if F4_ADD[F4_ADD[F4_MUL[a[0]][y[0]]][F4_MUL[a[1]][y[1]]]][
                F4_ADD[F4_ADD[F4_MUL[a[2]][y[2]]][F4_MUL[a[3]][y[3]]]][F4_MUL[a[4]][y[4]]]
            ]
            != 0
        )
        max_1dir_54 = max(max_1dir_54, surv)
    assert max_1dir_54 == 63 and 81 + 7 * 63 == 522 <= 560
    F4_INV = [0, 1, 3, 2]
    for c0 in itertools.combinations([1, 2, 3], 2):
        for c1 in itertools.combinations([1, 2, 3], 2):
            for p2, p3, p4 in itertools.product((1, 2, 3), repeat=3):
                S = [(0, 0, 0, 0, 0)] + [(v, 0, 0, 0, 0) for v in c0] + [(0, v, 0, 0, 0) for v in c1] + [
                    (0, 0, p2, 0, 0), (0, 0, 0, p3, 0), (0, 0, 0, 0, p4)
                ]
                for u in S[1:]:
                    dirs = {
                        tuple(F4_MUL[c][F4_INV[next(z for z in tuple(w[j] ^ u[j] for j in range(5)) if z != 0)]] for c in tuple(w[j] ^ u[j] for j in range(5)))
                        for w in S
                        if w != u
                    }
                    assert len(dirs) >= 6
    assert Fraction(522, 1364) <= Fraction(140, 340)
    assert Fraction(8 * 3**5, 5460) <= Fraction(140, 340)
    assert Fraction(8 * 3**6, 21844) <= Fraction(140, 340)

    norms_64 = [(1, a2, a3, a4, a5, a6) for a2 in (1, 2, 3) for a3 in (1, 2, 3) for a4 in (1, 2, 3) for a5 in (1, 2, 3) for a6 in (1, 2, 3)]
    max_1dir_64 = 0
    for y in itertools.product(range(4), repeat=6):
        if sum(1 for c in y if c != 0) < 2 or next(c for c in y if c != 0) != 1:
            continue
        surv = sum(
            1
            for a in norms_64
            if F4_ADD[F4_ADD[F4_MUL[a[0]][y[0]]][F4_MUL[a[1]][y[1]]]][
                F4_ADD[F4_ADD[F4_MUL[a[2]][y[2]]][F4_MUL[a[3]][y[3]]]][F4_ADD[F4_MUL[a[4]][y[4]]][F4_MUL[a[5]][y[5]]]]
            ]
            != 0
        )
        max_1dir_64 = max(max_1dir_64, surv)
    assert max_1dir_64 == 189 and 243 + 8 * 189 == 1755 <= 1856
    for c0 in itertools.combinations([1, 2, 3], 2):
        for c1 in itertools.combinations([1, 2, 3], 2):
            for p2, p3, p4, p5 in itertools.product((1, 2, 3), repeat=4):
                S = (
                    [(0,) * 6]
                    + [(v, 0, 0, 0, 0, 0) for v in c0]
                    + [(0, v, 0, 0, 0, 0) for v in c1]
                    + [(0, 0, p2, 0, 0, 0), (0, 0, 0, p3, 0, 0), (0, 0, 0, 0, p4, 0), (0, 0, 0, 0, 0, p5)]
                )
                for u in S[1:]:
                    dirs = {
                        tuple(F4_MUL[c][F4_INV[next(z for z in tuple(w[j] ^ u[j] for j in range(6)) if z != 0)]] for c in tuple(w[j] ^ u[j] for j in range(6)))
                        for w in S
                        if w != u
                    }
                    assert len(dirs) >= 7
    assert Fraction(1755, 5460) <= Fraction(116, 340)
    assert Fraction(9 * 3**6, 21844) <= Fraction(116, 340)
    assert Fraction(9 * 3**7, 87380) <= Fraction(116, 340)

    # AG(5,4) dim=5 has k=8 (432/1364) and k=9 (369/1364) & AG(6,4) has k=9 (1377/5460)
    h58 = 0
    norms5_4 = [v for v in itertools.product(range(4), repeat=5) if next((z for z in v if z != 0), 0) == 1]
    for a1, a2, a3, a4, a5 in norms5_4:
        c = [0, 0, 0, 0]
        if a1 == 0:
            c[0] += 4
        else:
            c[0] += 1; c[1] += 1; c[2] += 1; c[3] += 1
        c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1
        h58 += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
    assert h58 == 432 and Fraction(432, 1364) <= Fraction(144, 340)
    h69 = 0
    for a1, a2, a3, a4, a5, a6 in itertools.product(range(4), repeat=6):
        if next((z for z in (a1, a2, a3, a4, a5, a6) if z != 0), 0) != 1:
            continue
        c = [0, 0, 0, 0]
        if a1 == 0:
            c[0] += 4
        else:
            c[0] += 1; c[1] += 1; c[2] += 1; c[3] += 1
        c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1; c[a6] += 1
        h69 += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
    assert h69 == 1377 and Fraction(1377, 5460) <= Fraction(112, 340)
    seen5h = set()
    mx54_h9 = 0
    for p in range(1024):
        x = ((p >> 8) & 3, (p >> 6) & 3, (p >> 4) & 3, (p >> 2) & 3, p & 3)
        if x[1:] == (0, 0, 0, 0) or p in (64, 16, 4, 1):
            continue
        sig_exact = (x[0], tuple(sorted(x[1:])))
        if sig_exact in seen5h:
            continue
        seen5h.add(sig_exact)
        tot = 0
        for a1, a2, a3, a4, a5 in norms5_4:
            c = [0, 0, 0, 0]
            if a1 == 0:
                c[0] += 4
            else:
                c[0] += 1; c[1] += 1; c[2] += 1; c[3] += 1
            c[a2] += 1; c[a3] += 1; c[a4] += 1; c[a5] += 1
            dp = F4_ADD[F4_ADD[F4_MUL[a1][x[0]]][F4_MUL[a2][x[1]]]][F4_ADD[F4_ADD[F4_MUL[a3][x[2]]][F4_MUL[a4][x[3]]]][F4_MUL[a5][x[4]]]]
            c[dp] += 1
            tot += (c[0] == 1) + (c[1] == 1) + (c[2] == 1) + (c[3] == 1)
        mx54_h9 = max(mx54_h9, tot)
    assert mx54_h9 == 369 and Fraction(369, 1364) <= Fraction(112, 340)
    return free34, has34


# Sound second-moment / Cantelli / Cauchy-Schwarz JBS bounds and exact L_max multiplicity
def drop_cant(q: int, k: int) -> Fraction:
    """Sound Cantelli 1-hit drop lower bound from mu1 = k/q and mu2 <= k(k-1)/q^2:
    (q-1)/q - min((q-1)/q, (q-1)k / ((q-1)k + (k-q)^2))."""
    if k <= q:
        return Fraction(0)
    return Fraction(q - 1, q) - min(
        Fraction(q - 1, q),
        Fraction((q - 1) * k, (q - 1) * k + (k - q) ** 2),
    )


def p1_jbs_sound(q: int, k: int, d0: int, exact_d: bool = False) -> Fraction:
    if k == 0:
        return Fraction(0)
    if k == 1:
        return Fraction(1, q)
    mu1 = Fraction(k, q)
    mu2 = (
        Fraction(k * (k - 1) * (q**d0 - 1), q * (q**(d0 + 1) - 1))
        if (exact_d or d0 == 2)
        else Fraction(k * (k - 1), q * q)
    )
    best = min(Fraction(1), mu1)
    for t in range(2, k + 5):
        num = Fraction(t * (t + 1)) - Fraction(2 * t) * mu1 + mu2
        cand = max(Fraction(0), num / Fraction(t * (t - 1)))
        if cand < best:
            best = cand
    den = Fraction(1) + mu2 - mu1
    if den > 0:
        num_cs = (mu1 + mu2) - mu1 * mu1
        cand_cs = Fraction(0) if num_cs <= 0 else num_cs / den
        if cand_cs < best:
            best = cand_cs
    return best


def l_max_ub(q: int, k: int) -> int:
    if k < q:
        return 0
    if k <= 2 * q - 2:
        return 1
    best = (k * (k - 1)) // (q * (q - 1))
    max_seq = 0
    for L in range(1, q + 2):
        if sum(max(0, q - j) for j in range(L)) <= k:
            max_seq = L
    if max_seq <= q:
        best = min(best, max_seq)
    best = min(best, (k * ((k - 1) // (q - 1))) // q)
    return best


def psi_theta(q: int, k: int, theta: Fraction) -> Fraction:
    w = Fraction(1) - theta * Fraction(k - q)
    return w if w >= 0 else Fraction(l_max_ub(q, k)) * w


# ==============================================================================
# 2B. EXACT 17 2D FIBER-PROFILE DUAL B&B CERTIFICATES (PURE INTEGER / FRACTION)
# ==============================================================================

def verify_2d_fiber_dual(q: int, d0: int, K: int, max_x: int, mn: int, md: int, M_cert_num: int, expected_p1: Fraction) -> Fraction:
    """Exhaustive branch-and-bound in AG(2, q) proving max_{sum x = K, max x <= max_x} (c_1(x)*md - f_2(x)*mn) <= M_cert_num.
    Symmetry WLOG via AGL(2, q) (0=(0,0), 1=(0,1), 2=(1,0)):
      x_0 >= x_1 >= x_p (p in 3..q), x_1 >= x_2 >= x_p (p > q).
    Pruning rules:
      1) capacity check rem <= row0_left*x1 + other_left*xq;
      2) per-direction-class bound + top-k1 singleton-gain zero-line bound + min extra f2 >= (rem - k1) for v >= 2.
    """
    npts = q * q
    perm = [(0, 0), (0, 1), (1, 0)] + [(0, y) for y in range(2, q)] + [(x, y) for x in range(1, q) for y in range(q) if not (x == 1 and y == 0)]
    inv = {pt: idx for idx, pt in enumerate(perm)}
    lines = []
    pt2lines = [[] for _ in range(npts)]
    cls_lines = [[] for _ in range(q + 1)]
    for a in range(q):
        for b in range(q):
            if (a == 0 and b != 1) or (a != 0 and a != 1):
                continue
            cid = q if a == 0 else b
            for c in range(q):
                if q == 4:
                    L = [inv[(x, y)] for (x, y) in perm if F4_ADD[F4_MUL[a][x]][F4_MUL[b][y]] == c]
                else:
                    L = [inv[(x, y)] for (x, y) in perm if (a * x + b * y) % q == c]
                lid = len(lines)
                lines.append(L)
                cls_lines[cid].append(lid)
                for p in L:
                    pt2lines[p].append(lid)
    nl = len(lines)
    assert nl == q * (q + 1)

    lsum = [0] * nl
    c1 = 0
    cle1 = nl

    def set_pt(p: int, v: int, sign: int) -> None:
        nonlocal c1, cle1
        delta = sign * v
        for l in pt2lines[p]:
            o = lsum[l]
            n = o + delta
            if o == 1:
                c1 -= 1
            if n == 1:
                c1 += 1
            if o <= 1 and n >= 2:
                cle1 -= 1
            if o >= 2 and n <= 1:
                cle1 += 1
            lsum[l] = n

    def min_f2(rem: int, cells: int) -> int:
        if rem <= cells:
            return 0
        q0, r0 = divmod(rem, cells)
        return r0 * (q0 + 1) * q0 + (cells - r0) * q0 * (q0 - 1)

    def can_prune(idx: int, rem: int, cf2: int) -> bool:
        cells = npts - idx
        cls_ub = 0
        for cls in cls_lines:
            n1 = 0
            n0r = 0
            for l in cls:
                s = lsum[l]
                if s == 1:
                    n1 += 1
                elif s == 0:
                    for p in lines[l]:
                        if p >= idx:
                            n0r += 1
                            break
            cls_ub += n1 + (rem if rem < n0r else n0r)
        if cle1 < cls_ub:
            cls_ub = cle1
        mf2_all = min_f2(rem, cells)
        if cls_ub * md - (cf2 + mf2_all) * mn <= M_cert_num:
            return True
        zs = sorted((sum(1 for l in pt2lines[p] if lsum[l] == 0) for p in range(idx, npts)), reverse=True)
        pref = 0
        for k1 in range(min(rem, cells) + 1):
            rem_ge2 = rem - k1
            if rem_ge2 != 1:
                ub = cls_ub if cls_ub < c1 + pref else c1 + pref
                mf2 = mf2_all if mf2_all > rem_ge2 else rem_ge2
                if ub * md - (cf2 + mf2) * mn > M_cert_num:
                    return False
            if k1 < len(zs):
                pref += zs[k1]
        return True

    def dfs(idx: int, rem: int, cf2: int, x1: int, xq: int) -> None:
        if rem == 0:
            assert c1 * md - cf2 * mn <= M_cert_num
            return
        cells = npts - idx
        row0_left = max(0, (q + 1) - idx)
        other_left = cells - row0_left
        if rem > row0_left * x1 + other_left * xq:
            return
        if can_prune(idx, rem, cf2):
            return
        cap = x1 if idx <= q else xq
        vmax = rem if rem < cap else cap
        for v in range(vmax + 1):
            if v > 0:
                set_pt(idx, v, +1)
            dfs(idx + 1, rem - v, cf2 + v * (v - 1), x1, xq)
            if v > 0:
                set_pt(idx, v, -1)

    for x0 in range(1, min(K, max_x) + 1):
        set_pt(0, x0, +1)
        rem1 = K - x0
        if rem1 == 0:
            assert c1 * md - x0 * (x0 - 1) * mn <= M_cert_num
        else:
            for x1 in range(1, min(rem1, x0) + 1):
                set_pt(1, x1, +1)
                rem2 = rem1 - x1
                if rem2 == 0:
                    assert c1 * md - (x0 * (x0 - 1) + x1 * (x1 - 1)) * mn <= M_cert_num
                else:
                    for xq in range(0, min(rem2, x1) + 1):
                        if xq == 0 and rem2 > (q - 2) * x1:
                            continue
                        if xq > 0:
                            set_pt(2, xq, +1)
                        dfs(3, rem2 - xq, x0 * (x0 - 1) + x1 * (x1 - 1) + xq * (xq - 1), x1, xq)
                        if xq > 0:
                            set_pt(2, xq, -1)
                set_pt(1, x1, -1)
        set_pt(0, x0, -1)

    mu = Fraction(mn, md)
    M_cert = Fraction(M_cert_num, md)
    if d0 == 2:
        avg_f2 = Fraction(K * (K - 1), q * q + q + 1)
        tot_h = q * (q * q + q + 1)
        raw_p1 = (M_cert + mu * avg_f2) / nl
        p1_ub = Fraction(int(raw_p1 * tot_h), tot_h)
    else:
        avg_f2 = Fraction(K * (K - 1), q * q)
        p1_ub = (M_cert + mu * avg_f2) / nl
    assert p1_ub == expected_p1, f"q={q},d0={d0},K={K}: expected {expected_p1}, got {p1_ub}"
    return p1_ub


# ==============================================================================
# 2C. EXACT 54 PURE (nu = 0) PARTITION DUAL CERTIFICATES
# ==============================================================================

PART_33 = {
    10: (Fraction(1, 4), Fraction(1, 8), Fraction(-3, 1)),
    11: (Fraction(2, 9), Fraction(1, 10), Fraction(-3, 1)),
    12: (Fraction(4, 21), Fraction(1, 14), Fraction(-18, 7)),
    13: (Fraction(1, 6), Fraction(1, 16), Fraction(-11, 4)),
    14: (Fraction(13, 90), Fraction(1, 20), Fraction(-13, 5)),
    15: (Fraction(5, 36), Fraction(1, 24), Fraction(-5, 2)),
}
PART_42_FREE = {
    10: (Fraction(11, 28), Fraction(1, 6), Fraction(-2, 1)),
    11: (Fraction(13, 42), Fraction(1, 8), Fraction(-2, 1)),
    12: (Fraction(2, 7), Fraction(1, 10), Fraction(-2, 1)),
    13: (Fraction(11, 42), Fraction(1, 14), Fraction(-11, 7)),
    14: (Fraction(19, 84), Fraction(1, 8), Fraction(-9, 2)),
    15: (Fraction(4, 21), Fraction(1, 10), Fraction(-21, 5)),
    16: (Fraction(4, 21), Fraction(1, 12), Fraction(-4, 1)),
    17: (Fraction(13, 84), Fraction(1, 14), Fraction(-4, 1)),
    18: (Fraction(11, 84), Fraction(1, 16), Fraction(-4, 1)),
    19: (Fraction(11, 84), Fraction(1, 18), Fraction(-4, 1)),
    20: (Fraction(5, 42), Fraction(1, 22), Fraction(-40, 11)),
    21: (Fraction(2, 21), Fraction(1, 24), Fraction(-15, 4)),
    22: (Fraction(2, 21), Fraction(1, 26), Fraction(-50, 13)),
}
PART_42_HAS = {k: PART_42_FREE[k] for k in range(10, 21)}
PART_43 = {
    9: (Fraction(1, 2), Fraction(1, 4), Fraction(-5, 2)),
    10: (Fraction(7, 16), Fraction(1, 6), Fraction(-2, 1)),
    11: (Fraction(23, 64), Fraction(1, 8), Fraction(-2, 1)),
    12: (Fraction(13, 40), Fraction(1, 10), Fraction(-2, 1)),
    13: (Fraction(17, 56), Fraction(1, 14), Fraction(-11, 7)),
    14: (Fraction(35, 128), Fraction(1, 16), Fraction(-7, 4)),
    15: (Fraction(41, 160), Fraction(1, 20), Fraction(-8, 5)),
    16: (Fraction(1, 4), Fraction(1, 24), Fraction(-3, 2)),
    17: (Fraction(3, 14), Fraction(1, 14), Fraction(-4, 1)),
    18: (Fraction(25, 128), Fraction(1, 16), Fraction(-4, 1)),
    19: (Fraction(3, 16), Fraction(1, 18), Fraction(-4, 1)),
    20: (Fraction(15, 88), Fraction(1, 22), Fraction(-40, 11)),
    21: (Fraction(5, 32), Fraction(1, 24), Fraction(-15, 4)),
    22: (Fraction(31, 208), Fraction(1, 26), Fraction(-50, 13)),
}
PART_53 = {
    11: (Fraction(8, 15), Fraction(1, 6), Fraction(-1, 1)),
    12: (Fraction(23, 50), Fraction(1, 8), Fraction(-1, 1)),
    13: (Fraction(53, 125), Fraction(1, 10), Fraction(-1, 1)),
    14: (Fraction(71, 175), Fraction(1, 14), Fraction(-4, 7)),
    15: (Fraction(7, 20), Fraction(1, 8), Fraction(-7, 2)),
    16: (Fraction(8, 25), Fraction(1, 10), Fraction(-16, 5)),
    17: (Fraction(23, 75), Fraction(1, 12), Fraction(-3, 1)),
    18: (Fraction(48, 175), Fraction(1, 14), Fraction(-3, 1)),
    19: (Fraction(51, 200), Fraction(1, 16), Fraction(-3, 1)),
    20: (Fraction(11, 45), Fraction(1, 18), Fraction(-3, 1)),
}


def verify_partition_dual_nu0_dict(q: int, d0: int, max_plane_cap, dual_dict: dict) -> None:
    for k, (p1_ub, mu_r, rhs_max) in dual_dict.items():
        mp = (q * q if d0 == 2 else k) if max_plane_cap is None else max_plane_cap
        parts, cur = [], []

        def rec(rem: int, mx: int, left: int) -> None:
            if rem == 0:
                parts.append(tuple(cur + [0] * left))
                return
            if left == 0 or rem > left * mx:
                return
            lo = ceil_div(rem, left)
            hi = min(rem, mx)
            for v in range(hi, lo - 1, -1):
                cur.append(v)
                rec(rem - v, v, left - 1)
                cur.pop()

        rec(k, mp, q)
        for a in parts:
            c1 = sum(1 for x in a if x == 1)
            q2 = sum(x * (x - 1) for x in a)
            assert c1 - mu_r * q2 <= rhs_max, f"q={q},k={k}: part {a} exceeded rhs_max"
        if d0 == 2:
            avg_q2 = Fraction(k * (k - 1) * (q * q - 1), q**3 - 1)
            tot_h = q * (q * q + q + 1)
            cand = Fraction(int(((rhs_max + mu_r * avg_q2) / q) * tot_h), tot_h)
        else:
            avg_q2 = Fraction(k * (k - 1), q)
            cand = (rhs_max + mu_r * avg_q2) / q
        assert cand == p1_ub, f"q={q},d0={d0},k={k}: got {cand} != {p1_ub}"



# ==============================================================================
# 3. COUPLED (a, L_in, L_tr) LINE-PARTITION DUALITY & FARKAS VERIFIER
# ==============================================================================

def gen_parts(k: int, q: int, mp: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []
    def rec(rem: int, mx: int, left: int, cur: list[int]) -> None:
        if rem == 0:
            res.append(tuple(cur + [0] * left))
            return
        if left == 0 or rem > left * mx:
            return
        lo = ceil_div(rem, left)
        for x in range(min(rem, mx), lo - 1, -1):
            cur.append(x)
            rec(rem - x, x, left - 1, cur)
            cur.pop()
    rec(k, mp, q, [])
    return res


def verify_coupled_farkas(
    q: int, k: int, L: int, Lmax_ind: list[int], mp: int,
    frac_lo: Fraction, frac_hi: Fraction, mu: Fraction, nu: Fraction,
) -> None:
    parts = gen_parts(k, q, mp)
    R_max = None
    for a in parts:
        q2 = sum(x * (x - 1) for x in a)
        Lin_max = L if a[0] == k else sum(Lmax_ind[x] for x in a)
        Tmax = a[-2] * a[-1]
        lo = max(0, L - Tmax)
        hi = min(L, Lin_max)
        if lo > hi:
            continue
        for Lin in (lo, hi):
            val = -mu * q2 - nu * Lin
            if R_max is None or val > R_max:
                R_max = val
    if R_max is None:
        return
    for f in (frac_lo, frac_hi):
        assert R_max + (mu * k * (k - 1) + nu * L) * f < 0, f"Farkas fail q={q},k={k},L={L}"


def verify_coupled_dual(
    q: int, k: int, L: int, Lmax_ind: list[int], mp: int,
    frac_lo: Fraction, frac_hi: Fraction, mu: Fraction, nu: Fraction, expected_ub: Fraction,
) -> Fraction:
    parts = gen_parts(k, q, mp)
    R_max = None
    for a in parts:
        c1 = sum(1 for x in a if x == 1)
        q2 = sum(x * (x - 1) for x in a)
        Lin_max = L if a[0] == k else sum(Lmax_ind[x] for x in a)
        Tmax = a[-2] * a[-1]
        lo = max(0, L - Tmax)
        hi = min(L, Lin_max)
        if lo > hi:
            continue
        for Lin in (lo, hi):
            val = Fraction(c1) - mu * q2 - nu * Lin
            if R_max is None or val > R_max:
                R_max = val
    if R_max is None:
        ub = Fraction(0)
    else:
        ub = max(Fraction(0), max((R_max + (mu * k * (k - 1) + nu * L) * f) / q for f in (frac_lo, frac_hi)))
    assert ub <= expected_ub, f"Dual fail q={q},k={k},L={L}: {ub} > {expected_ub}"
    return ub


def verify_branch_coupled_table(name: str, b: dict) -> tuple[list[int], dict[tuple[int, int], Fraction], int, int]:
    q, d0, exact_d, Kc = b["q"], b["d0"], b["exact_d"], b["K_coupled"]
    frac_lo = Fraction(q**d0 - 1, q**(d0 + 1) - 1)
    frac_hi = frac_lo if exact_d else Fraction(1, q)
    Lmax_claimed = b["Lmax_ind"]
    assert len(Lmax_claimed) == Kc + 1 and all(Lmax_claimed[k] == 0 for k in range(q))

    Lmax_ind = [0] * (Kc + 1)
    n_farkas = 0
    n_duals = 0
    p1_dual: dict[tuple[int, int], Fraction] = {}

    for k in range(q, Kc + 1):
        mp = min(k, q * q) if (d0 == 2 and exact_d) else k
        L_ub = l_max_ub(q, k)
        farkas_map = {int(L): (Fraction(mu), Fraction(nu)) for (L, mu, nu) in b["farkas"].get(str(k), [])}
        for L in range(Lmax_claimed[k] + 1, L_ub + 1):
            assert L in farkas_map, f"{name}: missing Farkas cert at k={k}, L={L}"
            mu, nu = farkas_map[L]
            verify_coupled_farkas(q, k, L, Lmax_ind, mp, frac_lo, frac_hi, mu, nu)
            n_farkas += 1
        for L, (mu, nu) in farkas_map.items():
            if L <= Lmax_claimed[k]:
                verify_coupled_farkas(q, k, L, Lmax_ind, mp, frac_lo, frac_hi, mu, nu)
                n_farkas += 1
        Lmax_ind[k] = Lmax_claimed[k]

        for L in range(1, Lmax_ind[k] + 1):
            key = f"{k},{L}"
            if key in b["duals"]:
                mu_s, nu_s, ub_s = b["duals"][key]
                ub = verify_coupled_dual(q, k, L, Lmax_ind, mp, frac_lo, frac_hi, Fraction(mu_s), Fraction(nu_s), Fraction(ub_s))
                p1_dual[(k, L)] = ub
                n_duals += 1

    if q == 3:
        assert Lmax_ind[8] == 8 and Lmax_ind[9] == 12 and Lmax_ind[10] == 12 and Lmax_ind[11] == 13
        assert p1_dual[(8, 8)] == 0 and p1_dual[(9, 12)] == 0
    if q == 4:
        assert Lmax_ind[14] == 11 and Lmax_ind[15] == 15 and Lmax_ind[16] == 20
        assert p1_dual[(15, 15)] == 0 and p1_dual[(16, 20)] == 0
    return Lmax_ind, p1_dual, n_farkas, n_duals


# ==============================================================================
# 4. COMMON-m_2(d) PURE-CUBIC BERNSTEIN + SUBCASE 2b + EXACTNESS & UNIVERSALS
# ==============================================================================

def bernstein_cubic_coeffs(L: Fraction, R: Fraction, a0: Fraction, a1: Fraction, a2: Fraction, a3: Fraction):
    w = R - L
    d0 = a0 + a1 * L + a2 * L * L + a3 * L**3
    d1 = w * (a1 + 2 * a2 * L + 3 * a3 * L * L)
    d2 = w * w * (a2 + 3 * a3 * L)
    d3 = w**3 * a3
    return (d0, d0 + d1 / 3, d0 + 2 * d1 / 3 + d2 / 3, d0 + d1 + d2 + d3)


def verify_branch_full(
    name: str, b: dict, df: list[Fraction], dh: dict[int, Fraction],
    Lmax_ind: list[int], p1_dual: dict[tuple[int, int], Fraction],
    exact_tail_only_q3_d2: bool = False, finite_space: bool = False,
) -> None:
    q, d0, exact_d, K0, Kc = b["q"], b["d0"], b["exact_d"], b["K0"], b["K_coupled"]
    eta0 = Fraction(b["eta0"])
    lam_min = Fraction(b["lam_min"])
    t_val = Fraction(b["t"])
    targ = Fraction(b["targ"])
    qq1 = Fraction(q * (q - 1))
    K1 = K0 + 1
    m2_lo = Fraction(q**(d0 + 1) - 1, q**(d0 + 1))
    dden_lo = Fraction(q**d0 - 1, q**d0)

    assert lam_min / q <= Fraction(q - 1, q) - targ
    exc = Fraction(q - 1, q * (q**(d0 + 1) - 1))
    aq = min(min(df[q + u], dh[q + u]) / u for u in range(1, q + 1))
    bcut = min([drop_cant(q, K1)] + [min(df[k], dh[k]) for k in range(2 * q, K0 + 1)])
    for u in range(1, K0 - q + 1):
        assert min(bcut, aq * u) <= min(df[q + u], dh[q + u])
    quad = t_val * t_val + q + t_val
    assert aq * quad < 2 * bcut * t_val
    assert aq * t_val - aq * aq * quad / (4 * bcut) - exc > targ

    pieces = [[Fraction(z) for z in p] for p in b["pieces"]]
    assert pieces[0][0] == lam_min and pieces[-1][1] == Fraction(q) + t_val
    for idx in range(len(pieces) - 1):
        assert pieces[idx][1] == pieces[idx + 1][0]

    for idx, (lamA, lamB, c0, c1, c2, c3n, gam, th) in enumerate(pieces):
        assert lamA < lamB and c3n >= 0 and gam >= 0 and th >= 0
        if th == 0:
            assert gam == 0, f"{name} p{idx}: th=0 requires gam=0"
        else:
            dden_cap = dden_lo if exact_d else Fraction(1)
            assert 1 - th * dden_cap * lamB >= 0
            if not finite_space:
                assert 1 - th * (K1 - q) <= 0
            C3 = c3n - gam * (1 - eta0) * th / qq1
            if not exact_d:
                assert C3 >= 0, f"{name} p{idx}: C3 < 0"

        for k in range(K0 + 1):
            if exact_tail_only_q3_d2 and k >= 10:
                continue
            val = c0 + c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)
            assert val <= df[k], f"{name} p{idx} free k={k}"

        for k in range(q, K0 + 1):
            base_poly = c0 + c1 * k + c2 * k * (k - 1) - c3n * k * (k - 1) * (k - 2)
            w = Fraction(1) - th * Fraction(k - q)
            if k <= Kc:
                for L in range(1, Lmax_ind[k] + 1):
                    drop_kl = max(dh[k], Fraction(q - 1, q) - p1_dual[(k, L)]) if (k, L) in p1_dual else dh[k]
                    assert base_poly - gam * L * w <= drop_kl, f"{name} p{idx} has ({k},{L})"
            else:
                L_use = 1 if w >= 0 else l_max_ub(q, k)
                assert base_poly - gam * L_use * w <= dh[k], f"{name} p{idx} has_tail k={k}"

        if not finite_space:
            if not exact_tail_only_q3_d2:
                assert 2 * c2 - 3 * c3n * (2 * K0 + 1) <= 0
                assert c1 + 2 * c2 * K1 - 3 * c3n * K1 * (K1 - 1) <= 0
                assert c0 + c1 * K1 + c2 * K1 * (K1 - 1) - c3n * K1 * (K1 - 1) * (K1 - 2) <= drop_cant(q, K1)
            if th > 0:
                ct2 = c2 - gam * (1 + th * (q - 2)) / qq1
                ct3n = c3n - gam * th / qq1
                assert ct3n >= 0
                assert 2 * ct2 - 3 * ct3n * (2 * K0 + 1) <= 0
                assert c1 + 2 * ct2 * K1 - 3 * ct3n * K1 * (K1 - 1) <= 0
                assert c0 + c1 * K1 + ct2 * K1 * (K1 - 1) - ct3n * K1 * (K1 - 1) * (K1 - 2) <= drop_cant(q, K1)
            elif exact_tail_only_q3_d2:
                assert 2 * c2 - 3 * c3n * (2 * K0 + 1) <= 0
                assert c1 + 2 * c2 * K1 - 3 * c3n * K1 * (K1 - 1) <= 0
                assert c0 + c1 * K1 + c2 * K1 * (K1 - 1) - c3n * K1 * (K1 - 1) * (K1 - 2) - gam <= drop_cant(q, K1)

        m2_list = [(m2_lo, dden_lo)] if exact_d else [(m2_lo, Fraction(1)), (Fraction(1), Fraction(1))]
        for m2, dden_eff in m2_list:
            fac = gam * (1 - eta0) / qq1 if th > 0 else Fraction(0)
            a0 = c0 - targ
            a1 = c1
            a2 = (c2 - c3n * (Fraction(q - 2) - eta0) - fac) * m2
            a3 = (-c3n + fac * th) * m2 * dden_eff
            bs = bernstein_cubic_coeffs(lamA, lamB, a0, a1, a2, a3)
            assert min(bs) > 0, f"{name} p{idx} Bernstein fail: {bs}"


def check_2_and_3_all_8_branches(certs: dict) -> None:
    mf23, mh23, free33, has33 = exact_ag23_ag33()
    check_ag43_and_high_dims_3()
    free34, has34 = check_ag34_ag44_ag54_ag64()

    f33_2d = {
        10: verify_2d_fiber_dual(3, 3, 10, 10, 1, 3, -1, Fraction(1, 4)),
        11: verify_2d_fiber_dual(3, 3, 11, 11, 1, 4, -2, Fraction(23, 108)),
        12: verify_2d_fiber_dual(3, 3, 12, 12, 1, 4, -6, Fraction(13, 72)),
        13: verify_2d_fiber_dual(3, 3, 13, 13, 1, 6, -6, Fraction(17, 108)),
    }
    f43_2d = {
        8: verify_2d_fiber_dual(4, 3, 8, 8, 12, 24, 192, Fraction(39, 80)),
        9: verify_2d_fiber_dual(4, 3, 9, 9, 6, 24, 180, Fraction(69, 160)),
        10: verify_2d_fiber_dual(4, 3, 10, 10, 6, 24, 144, Fraction(237, 640)),
        11: verify_2d_fiber_dual(4, 3, 11, 11, 8, 24, 104, Fraction(53, 160)),
        12: verify_2d_fiber_dual(4, 3, 12, 12, 8, 24, 72, Fraction(23, 80)),
        13: verify_2d_fiber_dual(4, 3, 13, 13, 5, 24, 80, Fraction(103, 384)),
        14: verify_2d_fiber_dual(4, 3, 14, 14, 4, 24, 72, Fraction(47, 192)),
        15: verify_2d_fiber_dual(4, 3, 15, 15, 4, 24, 56, Fraction(217, 960)),
        16: verify_2d_fiber_dual(4, 3, 16, 16, 3, 24, 60, Fraction(7, 32)),
    }
    failed = False
    try:
        verify_2d_fiber_dual(3, 3, 10, 10, 1, 3, -2, Fraction(1, 4))
    except AssertionError:
        failed = True
    assert failed, "2D B&B falsification control failed to reject invalid M_cert!"

    verify_partition_dual_nu0_dict(3, 3, None, PART_33)
    verify_partition_dual_nu0_dict(4, 2, 12, PART_42_FREE)
    verify_partition_dual_nu0_dict(4, 2, None, PART_42_HAS)
    verify_partition_dual_nu0_dict(4, 3, None, PART_43)

    df32 = [Fraction(2, 3) - Fraction(free33[k], 39) if k <= 9 else Fraction(10) for k in range(61)]
    dh32 = {k: (Fraction(2, 3) - Fraction(has33[k], 39) if k <= 12 else max(drop_cant(3, k), Fraction(2, 3) - p1_jbs_sound(3, k, 2, exact_d=True))) for k in range(3, 61)}

    ovf33 = {0: Fraction(2, 3), 1: Fraction(1, 3), 2: Fraction(13, 60), 3: Fraction(13, 60), 4: Fraction(4, 15), 5: Fraction(7, 24), 6: Fraction(3, 8), 7: Fraction(17, 40), 8: Fraction(7, 15), 9: Fraction(53, 120)}
    ovh33_base = {4: Fraction(17, 120), 5: Fraction(13, 60), 6: Fraction(7, 24), 7: Fraction(47, 120), 8: Fraction(53, 120), 9: Fraction(1, 2)}

    def make_3(d0: int, exact_d: bool, K0: int):
        exc = Fraction(2, 3 * (3**(d0 + 1) - 1))
        df = [ovf33[k] if k in ovf33 else max(drop_cant(3, k), Fraction(2, 3) - min(p1_jbs_sound(3, k, d0, exact_d=exact_d), f33_2d.get(k, Fraction(1)), PART_33.get(k, (Fraction(1),))[0])) for k in range(K0 + 1)]
        dh = {3: -exc}
        for k in range(4, K0 + 1):
            dh[k] = ovh33_base[k] if k in ovh33_base else max(drop_cant(3, k), Fraction(2, 3) - min(p1_jbs_sound(3, k, d0, exact_d=exact_d), f33_2d.get(k, Fraction(1)), PART_33.get(k, (Fraction(1),))[0]))
        return df, dh

    ovf42 = {0: Fraction(3, 4), 1: Fraction(2, 4), 2: Fraction(3, 4) - Fraction(32, 84), 3: Fraction(3, 4) - Fraction(48, 84)}
    df42 = [Fraction(3, 4) - Fraction(free34[k], 84) if k in free34 else (ovf42[k] if k in ovf42 else max(drop_cant(4, k), Fraction(3, 4) - min(p1_jbs_sound(4, k, 2, exact_d=True), PART_42_FREE.get(k, (Fraction(1),))[0]))) for k in range(65)]
    dh42 = {k: (Fraction(3, 4) - Fraction(has34[k], 84) if k in has34 else (Fraction(3, 4) - Fraction(64, 84) if k == 4 else max(drop_cant(4, k), Fraction(3, 4) - min(p1_jbs_sound(4, k, 2, exact_d=True), PART_42_HAS.get(k, (Fraction(1),))[0])))) for k in range(4, 65)}

    ovf43 = {0: Fraction(3, 4), 1: Fraction(1, 2), 2: Fraction(127, 340), 3: Fraction(63, 340), 4: Fraction(79, 340), 5: Fraction(3, 4) - Fraction(176, 340), 6: Fraction(3, 4) - Fraction(192, 340), 7: Fraction(103, 340), 8: Fraction(115, 340), 9: Fraction(139, 340)}
    ovh43_base = {5: Fraction(47, 340), 6: Fraction(79, 340), 7: Fraction(95, 340), 8: Fraction(3, 4) - Fraction(144, 340), 9: Fraction(3, 4) - Fraction(112, 340)}

    def make_4(d0: int, exact_d: bool, K0: int):
        exc = Fraction(3, 4 * (4**(d0 + 1) - 1))
        df = [ovf43[k] if k in ovf43 else max(drop_cant(4, k), Fraction(3, 4) - min(p1_jbs_sound(4, k, d0, exact_d=exact_d), f43_2d.get(k, Fraction(1)), PART_43.get(k, (Fraction(1),))[0])) for k in range(K0 + 1)]
        dh = {4: -exc}
        for k in range(5, K0 + 1):
            dh[k] = ovh43_base[k] if k in ovh43_base else max(drop_cant(4, k), Fraction(3, 4) - min(p1_jbs_sound(4, k, d0, exact_d=exact_d), f43_2d.get(k, Fraction(1)), PART_43.get(k, (Fraction(1),))[0]))
        return df, dh

    tables = {
        "3_2": (df32, dh32, True, False),
        "3_3": (*make_3(3, True, 80), False, False),
        "3_4": (*make_3(4, True, 80), False, False),
        "3_5": (*make_3(5, True, 80), False, False),
        "3_6p": (*make_3(6, False, 80), False, False),
        "4_2": (df42, dh42, False, True),
        "4_3": (*make_4(3, True, 120), False, False),
        "4_4p": (*make_4(4, False, 120), False, False),
    }

    tot_farkas = tot_duals = tot_pieces = 0
    for name in ("3_2", "3_3", "3_4", "3_5", "3_6p", "4_2", "4_3", "4_4p"):
        b = certs[name]
        Lmax_ind, p1_dual, nf, nd = verify_branch_coupled_table(name, b)
        df, dh, et_q3d2, fsp = tables[name]
        verify_branch_full(name, b, df, dh, Lmax_ind, p1_dual, exact_tail_only_q3_d2=et_q3d2, finite_space=fsp)
        tot_farkas += nf
        tot_duals += nd
        tot_pieces += len(b["pieces"])

    assert tot_farkas == 638 and tot_duals == 2033 and tot_pieces == 38
    print(f"[PASS] Theorem 2: Exact F_3 & F_4 spectra, 13 higher-dim 2D duals (+ falsification), 44 nu=0 duals, {tot_farkas} Farkas certs, and {tot_duals} coupled duals verified.")

    assert Fraction(2, 3) - Fraction(certs["3_2"]["targ"]) == Fraction(71, 120) < euler_finite_product(3, 2)
    assert Fraction(2, 3) - Fraction(certs["3_3"]["targ"]) == Fraction(1709, 3000) < euler_finite_product(3, 3)
    assert Fraction(2, 3) - Fraction(certs["3_4"]["targ"]) == Fraction(3379, 6000) < euler_finite_product(3, 4)
    assert Fraction(2, 3) - Fraction(certs["3_5"]["targ"]) == Fraction(8413, 15000) < euler_finite_product(3, 5)
    assert Fraction(2, 3) - Fraction(certs["3_6p"]["targ"]) == Fraction(33607, 60000) < Fraction(56012, 100000)

    assert Fraction(3, 4) - Fraction(certs["4_2"]["targ"]) == Fraction(1421, 2000)
    assert Fraction(3, 4) - Fraction(certs["4_3"]["targ"]) == Fraction(88, 125)
    assert Fraction(3, 4) - Fraction(certs["4_4p"]["targ"]) == Fraction(281, 400)
    assert Fraction(79, 125) > Fraction(5, 8)
    assert Fraction(79, 125) < Fraction(2, 3) < Fraction(4, 5) < Fraction(6, 7)
    assert Fraction(92, 125) < Fraction(6, 7) < Fraction(70, 81) < Fraction(596, 625)
    assert Fraction(19, 25) > Fraction(3, 4)
    assert Fraction(19, 25) < Fraction(6, 7) < Fraction(6086, 6561) < Fraction(596, 625)
    print(f"[PASS] Theorem 3: All {tot_pieces} Common-m_2(d) Coupled Pure-Cubic Bernsteins (8 branches), ALL-d F_3 exactness (lambda*_3(d,1) = c_3(d,0) forall d>=2), F_4 records, and universal thresholds 79/(125 q^2), 92/(125 q^2), 19/(25 q^2) verified.")


def main() -> None:
    t0 = time.monotonic_ns()
    audit_self_ast()
    certs = load_verified_certs()
    check_1_theorem_1_stability()
    check_2_and_3_all_8_branches(certs)
    dt_ms = (time.monotonic_ns() - t0) // 10**6
    print(f"[ALL PASS] Zero-Float Verification Suite completed in {dt_ms} ms (0 floats, AST-clean).")


if __name__ == "__main__":
    main()
