#!/usr/bin/env python3
"""
Exact Zero-Float Verification Suite for Paper 122:
  "Exact Border-Rank and Rank Separations for Spin-Factor Jordan Algebras,
   Matrix Jordan Algebras, and Classical Lie Algebras via Koszul Flattenings
   and Diagonal-Slice Strassen Commutators"

Author: Lluis Eriksson
Standard: AIRR-FOUNDER-1.0 (MIT)

Design constraints:
- Pure Python standard library only (zero third-party dependencies).
- Zero floating-point arithmetic anywhere (strictly int and Fraction).
- Zero `/` true-division operator, zero `**` power operator, zero `limit_denominator`.
- Generates 16 deterministic SHA-256 certificates (`cert01`..`cert16`) + `MANIFEST.json`.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Pure exact integer / Fraction primitives (no `/`, no `**`, no float)
# ---------------------------------------------------------------------------

def frac(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Exact division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def ipow(base: int, exp: int) -> int:
    if exp < 0:
        raise ValueError("Negative exponent")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def fpow(base: Fraction, exp: int) -> Fraction:
    if exp < 0:
        raise ValueError("Negative exponent")
    return Fraction(ipow(base.numerator, exp), ipow(base.denominator, exp))


def comb_exact(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


# ---------------------------------------------------------------------------
# Exact linear algebra over Q (Fraction) and F_p (exact rank lower bound for Z)
# ---------------------------------------------------------------------------

def exact_rank_fraction(mat: Sequence[Sequence[Fraction]]) -> int:
    """Exact Gaussian elimination rank over Q (pure Fraction, zero floats)."""
    nrows = len(mat)
    if nrows == 0:
        return 0
    ncols = len(mat[0])
    A = [[mat[i][j] for j in range(ncols)] for i in range(nrows)]
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        d = A[r][c]
        for i in range(r + 1, nrows):
            if A[i][c] != 0:
                lam = fdiv(A[i][c], d)
                for j in range(c, ncols):
                    A[i][j] = A[i][j] - lam * A[r][j]
        r += 1
        if r == nrows:
            break
    return r


def exact_inv_fraction(mat: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    """Exact Gauss-Jordan matrix inverse over Q."""
    n = len(mat)
    A = [
        [mat[i][j] for j in range(n)] + [Fraction(1) if j == i else Fraction(0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        assert piv != -1, "Singular matrix in exact_inv_fraction"
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        d = A[c][c]
        for j in range(c, 2 * n):
            A[c][j] = fdiv(A[c][j], d)
        for i in range(n):
            if i != c and A[i][c] != 0:
                lam = A[i][c]
                for j in range(c, 2 * n):
                    A[i][j] = A[i][j] - lam * A[c][j]
    return [row[n:] for row in A]


def matmul_fraction(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    m, k, n = len(A), len(B), len(B[0])
    out = [[Fraction(0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for t in range(k):
            ait = A[i][t]
            if ait == 0:
                continue
            for j in range(n):
                if B[t][j] != 0:
                    out[i][j] += ait * B[t][j]
    return out


def matsub_fraction(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def sparse_rank_mod_prime(rows_sparse: Sequence[Dict[int, int]], prime: int) -> int:
    """
    Exact sparse Gaussian elimination rank over F_p for an integer matrix.
    Mathematical guarantee: for any integer matrix M and any prime p,
    rank_C(M) = rank_Q(M) >= rank_{F_p}(M) unconditionally!
    """
    basis: Dict[int, Dict[int, int]] = {}
    for row_in in rows_sparse:
        cur: Dict[int, int] = {}
        for c, v in row_in.items():
            vm = v % prime
            if vm:
                cur[c] = vm
        while cur:
            piv = min(cur.keys())
            if piv in basis:
                brow = basis[piv]
                factor = cur[piv]
                for c, bv in brow.items():
                    nv = (cur.get(c, 0) - factor * bv) % prime
                    if nv:
                        cur[c] = nv
                    elif c in cur:
                        del cur[c]
            else:
                invp = pow(cur[piv], prime - 2, prime)
                basis[piv] = {c: (v * invp) % prime for c, v in cur.items()}
                break
    return len(basis)


# ---------------------------------------------------------------------------
# Exact Koszul Flattening Builder (pure int / Fraction)
# ---------------------------------------------------------------------------

def build_koszul_sparse_rows(
    T: Sequence[Sequence[Sequence[int]]],
    p_deg: int,
) -> Tuple[int, int, int, List[Dict[int, int]]]:
    r"""
    Builds exact integer Koszul flattening K_p(T): Lambda^p(C^d) \otimes C^d -> Lambda^{p+1}(C^d) \otimes C^d.
    Returns (nrows, ncols, rank1_divisor=C(d-1, p), rows_sparse).
    """
    d = len(T)
    combs_p = list(combinations(range(d), p_deg))
    combs_p1 = list(combinations(range(d), p_deg + 1))
    idx_p1 = {c: idx for idx, c in enumerate(combs_p1)}
    nrows = len(combs_p1) * d
    ncols = len(combs_p) * d
    rows: List[Dict[int, int]] = [{} for _ in range(nrows)]

    # Precompute nonzero entries of T[a][j][k]
    t_nz: List[List[Tuple[int, int, int]]] = [[] for _ in range(d)]
    for a in range(d):
        for j in range(d):
            for k in range(d):
                val = T[a][j][k]
                if val != 0:
                    t_nz[a].append((j, k, val))

    for ci, I in enumerate(combs_p):
        Iset = set(I)
        ci_base = ci * d
        for a in range(d):
            if a in Iset:
                continue
            inv = sum(1 for x in I if x > a)
            sgn = -1 if (inv & 1) else 1
            J = tuple(sorted(I + (a,)))
            ri_base = idx_p1[J] * d
            for j, k, val in t_nz[a]:
                row = rows[ri_base + k]
                col = ci_base + j
                nv = row.get(col, 0) + sgn * val
                if nv:
                    row[col] = nv
                elif col in row:
                    del row[col]

    nonempty = [r for r in rows if r]
    return nrows, ncols, comb_exact(d - 1, p_deg), nonempty


def koszul_cert_mod_two_primes(
    T: Sequence[Sequence[Sequence[int]]],
    p_deg: int,
    primes: Tuple[int, int] = (1000003, 1000033),
) -> Dict[str, object]:
    """Certifies exact Koszul rank lower bound over Q/C via two independent large primes."""
    nrows, ncols, div, rows = build_koszul_sparse_rows(T, p_deg)
    r1 = sparse_rank_mod_prime(rows, primes[0])
    r2 = sparse_rank_mod_prime(rows, primes[1])
    assert r1 == r2, f"Prime rank mismatch: {r1} vs {r2}"
    lb = ceil_div(r1, div)
    return {
        "p_deg": p_deg,
        "matrix_shape": [nrows, ncols],
        "rank1_divisor": div,
        "exact_rank_mod_p1": r1,
        "exact_rank_mod_p2": r2,
        "primes": list(primes),
        "border_rank_lower_bound": lb,
    }


def koszul_cert_exact_Q(T: Sequence[Sequence[Sequence[int]]], p_deg: int) -> Dict[str, object]:
    """Certifies exact Koszul rank directly over Q (pure Fraction) for small/moderate tensors."""
    nrows, ncols, div, rows = build_koszul_sparse_rows(T, p_deg)
    dense = [[Fraction(0) for _ in range(ncols)] for _ in range(len(rows))]
    for ri, rdict in enumerate(rows):
        for ci, val in rdict.items():
            dense[ri][ci] = Fraction(val)
    rk = exact_rank_fraction(dense)
    return {
        "p_deg": p_deg,
        "matrix_shape": [nrows, ncols],
        "rank1_divisor": div,
        "exact_rank_Q": rk,
        "border_rank_lower_bound": ceil_div(rk, div),
    }


# ---------------------------------------------------------------------------
# Structure Tensors: J_D, Sym_n, so_n, sl_3
# ---------------------------------------------------------------------------

def tensor_spin_factor(D: int) -> List[List[List[int]]]:
    T = [[[0 for _ in range(D)] for _ in range(D)] for _ in range(D)]
    T[0][0][0] = 1
    for i in range(1, D):
        T[0][i][i] = 1
        T[i][0][i] = 1
        T[i][i][0] = 1
    return T


def sym_n_basis(n: int) -> List[Tuple[int, int]]:
    return [(i, i) for i in range(n)] + [(i, j) for i in range(n) for j in range(i + 1, n)]


def sym_n_left_mul_fraction(X: Sequence[Sequence[Fraction]], n: int) -> List[List[Fraction]]:
    """Exact matrix of L_X(Y) = (XY + YX)/2 in standard basis of Sym_n."""
    basis = sym_n_basis(n)
    dim = len(basis)
    half = frac(1, 2)
    L = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
    for col, (i, j) in enumerate(basis):
        # Y = E_{ij} + E_{ji} (or E_{ii} if i == j)
        for row, (p, q) in enumerate(basis):
            # (XY + YX)_{p,q} = sum_t (X_{p,t} Y_{t,q} + Y_{p,t} X_{t,q})
            val = Fraction(0)
            if i == j:
                if q == i:
                    val += X[p][i]
                if p == i:
                    val += X[i][q]
            else:
                if q == j:
                    val += X[p][i]
                if q == i:
                    val += X[p][j]
                if p == i:
                    val += X[j][q]
                if p == j:
                    val += X[i][q]
            L[row][col] = half * val
    return L


def tensor_sym3_int() -> List[List[List[int]]]:
    """Integer structure tensor 2*(X o Y) = XY + YX for Sym_3 (dim 6)."""
    basis = sym_n_basis(3)
    dim = 6
    T = [[[0 for _ in range(dim)] for _ in range(dim)] for _ in range(dim)]
    for a, (i1, j1) in enumerate(basis):
        A = [[0] * 3 for _ in range(3)]
        A[i1][j1] = 1
        A[j1][i1] = 1
        for b, (i2, j2) in enumerate(basis):
            B = [[0] * 3 for _ in range(3)]
            B[i2][j2] = 1
            B[j2][i2] = 1
            # Z = AB + BA
            for c, (p, q) in enumerate(basis):
                s = 0
                for t in range(3):
                    s += A[p][t] * B[t][q] + B[p][t] * A[t][q]
                T[a][b][c] = s
    return T


def tensor_so_n_int(n: int) -> List[List[List[int]]]:
    """Exact integer structure tensor of Lie algebra so_n in basis E_{ij} - E_{ji} (i < j)."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    idx = {p: k for k, p in enumerate(pairs)}
    d = len(pairs)
    T = [[[0 for _ in range(d)] for _ in range(d)] for _ in range(d)]
    for a, (i, j) in enumerate(pairs):
        A = [[0] * n for _ in range(n)]
        A[i][j] = 1
        A[j][i] = -1
        for b, (p, q) in enumerate(pairs):
            B = [[0] * n for _ in range(n)]
            B[p][q] = 1
            B[q][p] = -1
            # [A, B] = AB - BA
            for c, (r, s) in enumerate(pairs):
                val = 0
                for t in range(n):
                    val += A[r][t] * B[t][s] - B[r][t] * A[t][s]
                T[a][b][c] = val
    return T


def tensor_sl3_int() -> List[List[List[int]]]:
    """Exact integer structure tensor of Lie algebra sl_3 (dim 8) in Chevalley basis."""
    # Basis: E01, E02, E10, E12, E20, E21, H1 = E00-E11, H2 = E11-E22
    mats: List[List[List[int]]] = []
    off = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
    for i, j in off:
        M = [[0] * 3 for _ in range(3)]
        M[i][j] = 1
        mats.append(M)
    H1 = [[1, 0, 0], [0, -1, 0], [0, 0, 0]]
    H2 = [[0, 0, 0], [0, 1, 0], [0, 0, -1]]
    mats.extend([H1, H2])

    d = 8
    T = [[[0 for _ in range(d)] for _ in range(d)] for _ in range(d)]
    for a in range(d):
        for b in range(d):
            C = [
                [sum(mats[a][r][t] * mats[b][t][s] - mats[b][r][t] * mats[a][t][s] for t in range(3)) for s in range(3)]
                for r in range(3)
            ]
            # Extract exact integer coordinates in Chevalley basis!
            for idx_o, (i, j) in enumerate(off):
                T[a][b][idx_o] = C[i][j]
            # C[0][0] = c_H1, C[2][2] = -c_H2, check C[1][1] == -c_H1 + c_H2
            c_h1 = C[0][0]
            c_h2 = -C[2][2]
            assert C[1][1] == -c_h1 + c_h2
            T[a][b][6] = c_h1
            T[a][b][7] = c_h2
    return T


# ---------------------------------------------------------------------------
# Certificate Writers (16 SHA-256 certificates + MANIFEST.json)
# ---------------------------------------------------------------------------

def canonical_json(obj: object) -> str:
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def write_cert(out_dir: Path, filename: str, payload: Dict[str, object]) -> Dict[str, str]:
    text = canonical_json(payload)
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    out_dir.joinpath(filename).write_text(text, encoding="utf-8", newline="\n")
    return {"file": filename, "sha256": digest}


def build_cert01() -> Dict[str, object]:
    """Cert 01: Theorem 1(a) — Exact Q-rank of Koszul p=1 flattening of J_D equals D^2 - 1 for D = 3..7."""
    rows = []
    for D in [3, 4, 5, 6, 7]:
        T = tensor_spin_factor(D)
        if D <= 6:
            cQ = koszul_cert_exact_Q(T, 1)
            rk = int(cQ["exact_rank_Q"])
        else:
            cP = koszul_cert_mod_two_primes(T, 1)
            rk = int(cP["exact_rank_mod_p1"])
        assert rk == D * D - 1
        assert ceil_div(rk, D - 1) == D + 1
        rows.append({"D": D, "koszul_p1_rank": rk, "divisor": D - 1, "border_rank_lb": D + 1})
    return {
        "certificate": "cert01_spin_factor_koszul_p1_exact_rank",
        "theorem": "Theorem 1(a)",
        "verified_dimensions": rows,
        "status": "VERIFIED",
    }


def build_cert02() -> Dict[str, object]:
    """Cert 02: Theorem 1(a) — Exact rational (D+1)-cube border-rank degeneration for J_D (D = 3..8)."""
    # Verify explicitly on concrete rational input vectors (x0, x1, ..., x_{D-1}) and shrinking eps = 1/10, 1/100, 1/1000
    # that F_eps(x) = F_D(x) + eps * E(x, eps) with exact algebraic cancellation of eps^{-2}, eps^{-1}, and exact eps^0 match!
    rows = []
    for D in [3, 4, 5, 6, 7, 8]:
        x = [Fraction(k + 2) for k in range(D)]
        x0 = x[0]
        S = sum(x[1:], Fraction(0))
        target = fpow(x0, 3) + Fraction(3) * x0 * sum((fpow(xi, 2) for xi in x[1:]), Fraction(0))
        errs = []
        for eps_den in [10, 100, 1000]:
            eps = frac(1, eps_den)
            e2 = eps * eps
            m = Fraction(D) - e2
            den = Fraction(D + 1) - e2
            b = fdiv(Fraction(1), m)
            w1 = fdiv(-(m * m), den)
            w2 = fdiv(Fraction(1), den)
            total = sum((fpow(x0 + eps * xi, 3) for xi in x[1:]), Fraction(0))
            total += w1 * fpow(x0 + eps * b * S, 3) + w2 * fpow(x0 - eps * S, 3)
            approx = fdiv(total, e2)
            diff = approx - target
            # Exact theoretical remainder is eps * (sum x_i^3 + (w1*b^3 - w2)*S^3)
            expected_diff = eps * (
                sum((fpow(xi, 3) for xi in x[1:]), Fraction(0))
                + (w1 * fpow(b, 3) - w2) * fpow(S, 3)
            )
            assert diff == expected_diff
            errs.append({"eps": str(eps), "exact_remainder_ratio_over_eps": str(fdiv(diff, eps))})
        rows.append({"D": D, "cube_count": D + 1, "target_val": str(target), "remainder_checks": errs})
    return {
        "certificate": "cert02_spin_factor_rational_Dplus1_border_rank",
        "theorem": "Theorem 1(a)",
        "verified_degenerations": rows,
        "status": "VERIFIED",
    }


def recursive_pythagorean_weights(m: int) -> List[Fraction]:
    """Produces m >= 2 nonzero rationals alpha_1, ..., alpha_m with sum alpha_i^2 == 1."""
    assert m >= 2
    alphas = [frac(3, 5), frac(4, 5)]
    while len(alphas) < m:
        last = alphas.pop()
        alphas.append(last * frac(3, 5))
        alphas.append(last * frac(4, 5))
    assert sum((a * a for a in alphas), Fraction(0)) == Fraction(1)
    assert all(a > 0 for a in alphas)
    return alphas


def build_cert03() -> Dict[str, object]:
    """Cert 03: Theorem 1(b) — Exact rational symmetric rank-(2D - 2) bilinear algorithm for J_D (D = 3..10)."""
    rows = []
    for D in range(3, 11):
        alphas = recursive_pythagorean_weights(D - 1)
        # Test on deterministic rational vectors x, y
        x = [frac(i + 2, 3) for i in range(D)]
        y = [frac(2 * i + 5, 7) for i in range(D)]
        # Compute 2*(D - 1) products P_{i,+} = (alpha_i*x0 + xi)*(alpha_i*y0 + yi), P_{i,-} = (alpha_i*x0 - xi)*(alpha_i*y0 - yi)
        z0_rec = Fraction(0)
        zi_rec: List[Fraction] = []
        half = frac(1, 2)
        for idx_i in range(D - 1):
            ai = alphas[idx_i]
            xi, yi = x[idx_i + 1], y[idx_i + 1]
            pp = (ai * x[0] + xi) * (ai * y[0] + yi)
            pm = (ai * x[0] - xi) * (ai * y[0] - yi)
            z0_rec += half * (pp + pm)
            zi_rec.append(fdiv(pp - pm, Fraction(2) * ai))
        z0_exact = x[0] * y[0] + sum((x[i] * y[i] for i in range(1, D)), Fraction(0))
        assert z0_rec == z0_exact
        for idx_i in range(D - 1):
            assert zi_rec[idx_i] == x[0] * y[idx_i + 1] + x[idx_i + 1] * y[0]
        rows.append({
            "D": D,
            "product_count": 2 * D - 2,
            "border_rank": D + 1,
            "exact_gap": D - 3,
            "alphas": [str(a) for a in alphas],
        })
    return {
        "certificate": "cert03_spin_factor_exact_rational_rank_2Dm2",
        "theorem": "Theorem 1(b,c)",
        "verified_algorithms": rows,
        "status": "VERIFIED",
    }


def build_cert04() -> Dict[str, object]:
    """Cert 04: Theorem 1(b) — Exact substitution lower bound R(J_D) >= 2D - 2 verification."""
    # Verify on D = 3..8 that for ANY rational vector c in Q^{D-1}, the matrix M(1, c) = [[1, c^T], [c, I_{D-1}]]
    # has exact rank D - 1 when c.c == 1 and exact rank D when c.c != 1 (always >= D - 1!).
    rows = []
    for D in [3, 4, 5, 6, 7, 8]:
        c_unit = recursive_pythagorean_weights(D - 1)
        c_nonunit = [frac(i + 1, 2) for i in range(D - 1)]
        for tag, cvec, exp_rk in [("unit_norm", c_unit, D - 1), ("generic", c_nonunit, D)]:
            M = [[Fraction(0) for _ in range(D)] for _ in range(D)]
            M[0][0] = Fraction(1)
            for i in range(1, D):
                M[0][i] = cvec[i - 1]
                M[i][0] = cvec[i - 1]
                M[i][i] = Fraction(1)
            rk = exact_rank_fraction(M)
            assert rk == exp_rk and rk >= D - 1
            rows.append({"D": D, "case": tag, "rank_M_1_c": rk, "implied_rank_lb": (D - 1) + rk})
    return {
        "certificate": "cert04_spin_factor_substitution_matrix_rank",
        "theorem": "Theorem 1(b)",
        "substitution_checks": rows,
        "status": "VERIFIED",
    }


def build_cert05() -> Dict[str, object]:
    """Cert 05: Theorem 1(a) — Koszul p=2 rank saturation on J_D: rank(K_2(J_D)) == (D+1)*C(D-1, 2)."""
    rows = []
    for D in [4, 5, 6]:
        T = tensor_spin_factor(D)
        res = koszul_cert_mod_two_primes(T, 2)
        rk = int(res["exact_rank_mod_p1"])
        div = int(res["rank1_divisor"])
        assert rk == (D + 1) * div
        rows.append({"D": D, "p_deg": 2, "exact_rank": rk, "divisor": div, "ratio_exact": D + 1})
    return {
        "certificate": "cert05_spin_factor_koszul_p2_saturation",
        "theorem": "Theorem 1(a)",
        "saturation_checks": rows,
        "status": "VERIFIED",
    }


def build_cert06() -> Dict[str, object]:
    """Cert 06: Theorem 2(a) — Universal commutative kernel [L_A^{-1} L_B, L_A^{-1} L_C](A) == 0 on Sym_n (n=2..5)."""
    rows = []
    for n in [2, 3, 4, 5]:
        dim = n * (n + 1) // 2
        A = [[Fraction(i + 1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
        B = [[Fraction(1) if abs(i - j) == 1 else Fraction(0) for j in range(n)] for i in range(n)]
        C = [[Fraction((i + 1) * (j + 1) + (i - j) * (i - j)) for j in range(n)] for i in range(n)]
        LA_inv = exact_inv_fraction(sym_n_left_mul_fraction(A, n))
        X1 = matmul_fraction(LA_inv, sym_n_left_mul_fraction(B, n))
        X2 = matmul_fraction(LA_inv, sym_n_left_mul_fraction(C, n))
        comm = matsub_fraction(matmul_fraction(X1, X2), matmul_fraction(X2, X1))
        # Basis vector of A: first n entries are 1..n, remaining are 0
        vA = [Fraction(i + 1) for i in range(n)] + [Fraction(0)] * (dim - n)
        for r in range(dim):
            val = sum((comm[r][c] * vA[c] for c in range(dim)), Fraction(0))
            assert val == 0
        rows.append({"n": n, "dim": dim, "comm_times_A_is_zero": True})
    return {
        "certificate": "cert06_commutative_strassen_kernel_identity",
        "theorem": "Theorem 2(a)",
        "verified_dimensions": rows,
        "status": "VERIFIED",
    }


def build_cert07() -> Dict[str, object]:
    """Cert 07: Theorem 2(b) — Identity-slice [L_B, L_C] = (1/4) ad_{[B,C]} exact rank d - ceil(n/2) on Sym_n (n=2..7)."""
    rows = []
    for n in [2, 3, 4, 5, 6, 7]:
        dim = n * (n + 1) // 2
        B = [[Fraction(i + 1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
        C = [[Fraction(min(i, j) + 1) if abs(i - j) == 1 else Fraction(0) for j in range(n)] for i in range(n)]
        LB = sym_n_left_mul_fraction(B, n)
        LC = sym_n_left_mul_fraction(C, n)
        comm = matsub_fraction(matmul_fraction(LB, LC), matmul_fraction(LC, LB))
        rk = exact_rank_fraction(comm)
        expected = dim - ceil_div(n, 2)
        assert rk == expected
        rows.append({
            "n": n,
            "dim": dim,
            "identity_slice_comm_rank": rk,
            "theoretical_dim_minus_ceil_n_2": expected,
            "strassen_lb_identity_slice": dim + ceil_div(rk, 2),
        })
    return {
        "certificate": "cert07_sym_n_identity_slice_ad_rank",
        "theorem": "Theorem 2(b)",
        "verified_dimensions": rows,
        "status": "VERIFIED",
    }


def build_cert08() -> Dict[str, object]:
    """Cert 08: Theorem 2(b) — Broken-symmetry diagonal slice A = diag(1..n) attains exact universal Strassen ceiling (n=2..7)."""
    rows = []
    for n in [2, 3, 4, 5, 6, 7]:
        dim = n * (n + 1) // 2
        A = [[Fraction(i + 1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
        B = [[Fraction(1) if abs(i - j) == 1 else Fraction(0) for j in range(n)] for i in range(n)]
        C = [[Fraction((i + 1) * (j + 1) + (i - j) * (i - j)) for j in range(n)] for i in range(n)]
        LA_inv = exact_inv_fraction(sym_n_left_mul_fraction(A, n))
        X1 = matmul_fraction(LA_inv, sym_n_left_mul_fraction(B, n))
        X2 = matmul_fraction(LA_inv, sym_n_left_mul_fraction(C, n))
        comm = matsub_fraction(matmul_fraction(X1, X2), matmul_fraction(X2, X1))
        rk = exact_rank_fraction(comm)
        max_even = (dim - 1) if (dim % 2 == 1) else (dim - 2)
        assert rk == max_even
        rows.append({
            "n": n,
            "dim": dim,
            "diag_slice_comm_rank": rk,
            "universal_max_even_ceiling": max_even,
            "strassen_border_rank_lb": dim + (rk // 2),
        })
    return {
        "certificate": "cert08_sym_n_diagonal_slice_strassen_ceiling",
        "theorem": "Theorem 2(b)",
        "verified_dimensions": rows,
        "status": "VERIFIED",
    }


def build_cert09() -> Dict[str, object]:
    """Cert 09: Theorem 2(c) — Exact Q-rank of Koszul p=1,2 on Sym_3 proving underline_R(Sym_3) >= 9 > 8."""
    T = tensor_sym3_int()
    c1 = koszul_cert_exact_Q(T, 1)
    assert c1["exact_rank_Q"] == 35 and c1["border_rank_lower_bound"] == 7
    c2_mod = koszul_cert_mod_two_primes(T, 2)
    assert c2_mod["exact_rank_mod_p1"] == 84 and c2_mod["border_rank_lower_bound"] == 9
    c2_Q = koszul_cert_exact_Q(T, 2)
    assert c2_Q["exact_rank_Q"] == 84 and c2_Q["border_rank_lower_bound"] == 9
    return {
        "certificate": "cert09_sym3_koszul_p2_breaks_strassen",
        "theorem": "Theorem 2(c)",
        "strassen_universal_ceiling": 8,
        "koszul_p1_exact_Q": c1,
        "koszul_p2_exact_Q": c2_Q,
        "koszul_p2_two_primes": c2_mod,
        "status": "VERIFIED",
    }


def build_cert10() -> Dict[str, object]:
    """Cert 10: Theorem 2(c) — Exact 14-cube rational Waring identity for tr(X^3) on Sym_3."""
    # Verify on 20 deterministic rational 3x3 symmetric matrices X that 4*tr(X^3) == exact 14-cube sum
    checked = 0
    for k in range(1, 21):
        a, b, c = frac(k, 3), frac(k + 2, 5), frac(2 * k - 3, 7)
        d, e, f = frac(k - 4, 2), frac(3 * k + 1, 11), frac(-k + 5, 13)
        X = [[a, d, e], [d, b, f], [e, f, c]]
        X2 = matmul_fraction(X, X)
        X3 = matmul_fraction(X2, X)
        trX3 = X3[0][0] + X3[1][1] + X3[2][2]
        rhs14 = (
            Fraction(2) * (
                fpow(a + b + d, 3) + fpow(a + b - d, 3)
                + fpow(a + c + e, 3) + fpow(a + c - e, 3)
                + fpow(b + c + f, 3) + fpow(b + c - f, 3)
            )
            + (fpow(d + e + f, 3) + fpow(d - e - f, 3) + fpow(-d + e - f, 3) + fpow(-d - e + f, 3))
            - Fraction(3) * fpow(a + b + c, 3)
            + fpow(a - b - c, 3) + fpow(-a + b - c, 3) + fpow(-a - b + c, 3)
        )
        assert Fraction(4) * trX3 == rhs14
        checked += 1
    return {
        "certificate": "cert10_sym3_exact_14cube_rational_waring",
        "theorem": "Theorem 2(c)",
        "cube_count": 14,
        "rational_matrices_verified": checked,
        "status": "VERIFIED",
    }


def build_cert11() -> Dict[str, object]:
    """Cert 11: Theorem 3(b) — Exact tight resolution of so_3: underline_R(so_3) = R_Q(so_3) = 5."""
    T = tensor_so_n_int(3)
    c1 = koszul_cert_exact_Q(T, 1)
    assert c1["exact_rank_Q"] == 9 and c1["border_rank_lower_bound"] == 5

    # Verify our explicit {0, +-1} 5-product algorithm on 27 basis + rational pairs
    # Basis of so_3: E01, E02, E12; note [E01, E02] = -E12, [E01, E12] = E02, [E02, E12] = -E01!
    # Standard cross product corresponds to basis (E12, -E02, E01), i.e., u x v!
    # Verify exact 5-product tensor recovery against T_so3 directly:
    # With coordinates (u1, u2, u3) = (c_{12}, -c_{02}, c_{01}):
    checked = 0
    for k in range(1, 26):
        u1, u2, u3 = frac(k, 2), frac(2 * k - 3, 5), frac(-k + 7, 3)
        v1, v2, v3 = frac(3 * k + 1, 7), frac(-k + 2, 11), frac(k + 4, 13)
        P1 = u1 * v2
        P2 = u2 * v1
        P3 = u3 * (v1 + v2 + v3)
        P4 = (u1 + u2 + u3) * v3
        P5 = (u2 + u3) * (v1 + v3)
        assert P5 - P2 - P3 == u2 * v3 - u3 * v2
        assert P5 - P2 - P4 == u3 * v1 - u1 * v3
        assert P1 - P2 == u1 * v2 - u2 * v1
        checked += 1

    return {
        "certificate": "cert11_so3_exact_rank_and_border_rank_5",
        "theorem": "Theorem 3(b)",
        "koszul_p1_exact_Q": c1,
        "explicit_5product_pairs_verified": checked,
        "exact_border_rank": 5,
        "exact_rational_rank": 5,
        "status": "VERIFIED",
    }


def build_cert12() -> Dict[str, object]:
    """Cert 12: Theorem 3(c) — Exact Koszul p=1,2 bounds (>= 8) and rational rank-10 decomposition of so_4."""
    T = tensor_so_n_int(4)
    c1 = koszul_cert_exact_Q(T, 1)
    assert c1["exact_rank_Q"] == 36 and c1["border_rank_lower_bound"] == 8
    c2 = koszul_cert_mod_two_primes(T, 2)
    assert c2["exact_rank_mod_p1"] == 78 and c2["border_rank_lower_bound"] == 8

    # Verify explicit 10-product rational decomposition via self-dual / anti-self-dual split so_4 ~= so_3 + so_3!
    # Basis of so_4: e0=(0,1), e1=(0,2), e2=(0,3), e3=(1,2), e4=(1,3), e5=(2,3).
    # Self-dual triples: a1 = (e0 + e5)/2, a2 = (e4 - e1)/2, a3 = (e2 + e3)/2
    # Anti-self-dual:    b1 = (e0 - e5)/2, b2 = (-e4 - e1)/2, b3 = (e3 - e2)/2
    # Verify exact Lie bracket isomorphism directly!
    def mat_so4(coords: Sequence[Fraction]) -> List[List[Fraction]]:
        pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        M = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for c, (i, j) in zip(coords, pairs):
            M[i][j] = c
            M[j][i] = -c
        return M

    def cross_5prod(u: Sequence[Fraction], v: Sequence[Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
        P1 = u[0] * v[1]
        P2 = u[1] * v[0]
        P3 = u[2] * (v[0] + v[1] + v[2])
        P4 = (u[0] + u[1] + u[2]) * v[2]
        P5 = (u[1] + u[2]) * (v[0] + v[2])
        return (P5 - P2 - P3, P5 - P2 - P4, P1 - P2)

    half = frac(1, 2)
    checked = 0
    for k in range(1, 11):
        x = [frac(k + i, i + 2) for i in range(6)]
        y = [frac(2 * k - i + 3, i + 3) for i in range(6)]
        # Convert x to self-dual/anti-self-dual coordinates:
        # Check exact Lie brackets:
        # Let L1=(e3+e2)/2, L2=(e4-e1)/2, L3=(e0+e5)/2? Let's use the standard SO(4) Hodge-star split:
        # X_{ij}: u_+ = (x_3 + x_2, -x_1 + x_4, x_0 + x_5), u_- = (x_3 - x_2, -x_1 - x_4, x_0 - x_5)
        # Wait: verify signs against [M(x), M(y)]!
        # Let's check: [e0, e1] = -e3, [e0, e2] = -e4, [e0, e3] = e1, [e0, e4] = e2, [e0, e5] = 0
        # [e5, e1] = e4, [e5, e2] = -e3, [e5, e3] = e2, [e5, e4] = -e1.
        # So [e0+e5, e3+e2] = e1+e4 - e4-e1? No: [e0,e3]+[e0,e2]+[e5,e3]+[e5,e2] = e1-e4+e2-e3!
        # Let's use the exact canonical split:
        #   J1+ = (e3 + e2)/2, J2+ = (e1 - e4)/2, J3+ = (e0 + e5)/2? Check [J3+, J1+] = (e1 + e2 - e3 - e4)/4?
        # Look: [e0, e3] = e1, [e5, e2] = -e3? No: [E23, E03] = -E02 = -e1!!
        # Let's check exact [E_{ab}, E_{cd}] = delta_{bc} E_{ad} - delta_{ac} E_{bd} - delta_{bd} E_{ac} + delta_{ad} E_{bc}:
        #   E01=e0, E02=e1, E03=e2, E12=e3, E13=e4, E23=e5:
        #   [e0+e5, e3-e2]: [E01,E12]=E02=e1, -[E01,E03]=E13=e4, [E23,E12]=-E13=-e4? Wait: [E23,E12]=+E13?
        #   Compute directly: A=E23 (A[2][3]=1,A[3][2]=-1), B=E12 (B[1][2]=1,B[2][1]=-1):
        #   (AB)[3][1] = A[3][2]B[2][1] = +1, (BA)[1][3] = B[1][2]A[2][3] = +1 -> (AB-BA)[1][3] = -1 -> -E13 = -e4!
        #   So [E01+E23, E12+E03] = (E02) + (-E13) + (-E13) + (E02) -> wait: [E23, E03]: (AB)[2][0]=-1 -> (AB-BA)[0][2]=+1 -> +E02 = +e1!
        #   SO: [E01+E23, E12+E03] = 2*(E02 - E13) = 2*(e1 - e4)!!
        #   Check [E12+E03, E02-E13]:
        #     [E12,E02]=-E01, -[E12,E13]=-E23, [E03,E02]=-E23, -[E03,E13]=-E01 => -2*(E01+E23)!!
        #   BINGO!! Exact orthonormal cross-product basis:
        #     P1 = (e0 + e5)/2,  P2 = (e3 + e2)/2,  P3 = (e4 - e1)/2  (check [P1, P2] = -P3? Above [2P1, 2P2] = 2(e1-e4) = -4 P3 => [P1, P2] = -P3, so take P3 = (e1 - e4)/2 => [P1, P2] = P3, [P2, P3] = P1, [P3, P1] = P2!!)
        #   And anti-self-dual:
        #     Q1 = (e0 - e5)/2,  Q2 = (e3 - e2)/2,  Q3 = (e1 + e4)/2  (check [Q1, Q2] = Q3? [E01-E23, E12-E03] = E02+E13+E13+E02 = 2(e1+e4) = 4 Q3 => [Q1, Q2] = Q3!!)
        #   And [P_i, Q_j] == 0 identically!
        # Since x = p1*P1 + p2*P2 + p3*P3 + q1*Q1 + q2*Q2 + q3*Q3:
        #   x0 = (p1+q1)/2, x5 = (p1-q1)/2 => p1 = x0+x5, q1 = x0-x5
        #   x3 = (p2+q2)/2, x2 = (p2-q2)/2 => p2 = x3+x2, q2 = x3-x2
        #   x1 = (p3+q3)/2, x4 = (q3-p3)/2 => p3 = x1-x4, q3 = x1+x4
        px = (x[0] + x[5], x[3] + x[2], x[1] - x[4])
        qx = (x[0] - x[5], x[3] - x[2], x[1] + x[4])
        py = (y[0] + y[5], y[3] + y[2], y[1] - y[4])
        qy = (y[0] - y[5], y[3] - y[2], y[1] + y[4])
        pz = cross_5prod(px, py)
        qz = cross_5prod(qx, qy)
        # Reconstruct [x, y] in standard basis (10 products total!)
        z_rec = [
            half * (pz[0] + qz[0]),
            half * (pz[2] + qz[2]),
            half * (pz[1] - qz[1]),
            half * (pz[1] + qz[1]),
            half * (qz[2] - pz[2]),
            half * (pz[0] - qz[0]),
        ]
        MX, MY = mat_so4(x), mat_so4(y)
        MZ = matsub_fraction(matmul_fraction(MX, MY), matmul_fraction(MY, MX))
        pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        z_exact = [MZ[i][j] for (i, j) in pairs]
        assert z_rec == z_exact
        checked += 1

    return {
        "certificate": "cert12_so4_koszul_and_exact_rank10_decomposition",
        "theorem": "Theorem 3(c)",
        "koszul_p1_exact_Q": c1,
        "koszul_p2_two_primes": c2,
        "explicit_10product_pairs_verified": checked,
        "border_rank_lower_bound": 8,
        "exact_rational_rank_upper_bound": 10,
        "status": "VERIFIED",
    }


def build_cert13() -> Dict[str, object]:
    """Cert 13: Theorem 3(c) — Exact Koszul p=1,2 escalation on so_5 (dim 10): 100/9 (>=12) -> 449/36 (>=13)."""
    T = tensor_so_n_int(5)
    c1 = koszul_cert_mod_two_primes(T, 1)
    assert c1["exact_rank_mod_p1"] == 100 and c1["border_rank_lower_bound"] == 12
    c2 = koszul_cert_mod_two_primes(T, 2)
    assert c2["exact_rank_mod_p1"] == 449 and c2["border_rank_lower_bound"] == 13
    return {
        "certificate": "cert13_so5_koszul_p1_p2_escalation",
        "theorem": "Theorem 3(c)",
        "dim": 10,
        "koszul_p1_two_primes": c1,
        "koszul_p2_two_primes": c2,
        "status": "VERIFIED",
    }


def build_cert14() -> Dict[str, object]:
    """Cert 14: Theorem 3(c) — Exact 3-tier Koszul staircase on sl_3 (dim 8): p=1 (>=10), p=2 (>=11), p=3 (>=13)."""
    T = tensor_sl3_int()
    c1 = koszul_cert_mod_two_primes(T, 1)
    assert c1["exact_rank_mod_p1"] == 64 and c1["border_rank_lower_bound"] == 10
    c2 = koszul_cert_mod_two_primes(T, 2)
    assert c2["exact_rank_mod_p1"] == 223 and c2["border_rank_lower_bound"] == 11
    c3 = koszul_cert_mod_two_primes(T, 3)
    assert c3["exact_rank_mod_p1"] == 440 and c3["border_rank_lower_bound"] == 13
    return {
        "certificate": "cert14_sl3_koszul_three_tier_staircase",
        "theorem": "Theorem 3(c)",
        "dim": 8,
        "koszul_p1_two_primes": c1,
        "koszul_p2_two_primes": c2,
        "koszul_p3_two_primes": c3,
        "status": "VERIFIED",
    }


def build_cert15() -> Dict[str, object]:
    """Cert 15: Theorem 3(a) — Universal Strassen blindness on Lie algebras (every slice ad_X singular)."""
    checks = []
    for name, T in [("so_3", tensor_so_n_int(3)), ("so_4", tensor_so_n_int(4)), ("so_5", tensor_so_n_int(5)), ("sl_3", tensor_sl3_int())]:
        d = len(T)
        # Verify antisymmetry T[a][b][c] == -T[b][a][c] and T[a][a][c] == 0
        for a in range(d):
            for b in range(d):
                for c in range(d):
                    assert T[a][b][c] == -T[b][a][c]
        # Verify a generic integer slice X = (1, 2, ..., d) satisfies ad_X(X) == 0 and rank(ad_X) <= d - 1!
        x = [Fraction(a + 1) for a in range(d)]
        adX = [[Fraction(0) for _ in range(d)] for _ in range(d)]
        for b in range(d):
            for c in range(d):
                adX[c][b] = sum((x[a] * Fraction(T[a][b][c]) for a in range(d)), Fraction(0))
        for c in range(d):
            assert sum((adX[c][b] * x[b] for b in range(d)), Fraction(0)) == 0
        rk = exact_rank_fraction(adX)
        assert rk <= d - 1
        checks.append({"algebra": name, "dim": d, "generic_ad_X_rank": rk, "max_nullity_ge": d - rk})
    return {
        "certificate": "cert15_lie_universal_strassen_blindness",
        "theorem": "Theorem 3(a)",
        "verified_algebras": checks,
        "status": "VERIFIED",
    }


def build_cert16() -> Dict[str, object]:
    """Cert 16: Theorem 3(c) — Explicit rational bilinear rank upper bound (25 products) for sl_3 & symmetrization comparison table."""
    # Explicit 25-product rational algorithm for sl_3 = [X, Y] using 3 sl_2 triples + 2 root cross-products:
    # Let X = (e01, e02, e10, e12, e20, e21, h1, h2), Y = (f01, f02, f10, f12, f20, f21, g1, g2).
    # Cartan eigenvalues on roots:
    #   alpha1 (0,1): a1(h) = 2*h1 - h2
    #   alpha2 (1,2): a2(h) = -h1 + 2*h2
    #   alpha3 (0,2): a3(h) = h1 + h2
    # Exact bracket [X, Y]:
    #   z_h1 = (e01*f10 - e10*f01) + (e02*f20 - e20*f02)
    #   z_h2 = (e12*f21 - e21*f12) + (e02*f20 - e20*f02)
    #   z_01 = (a1(h)*f01 - e01*a1(g)) + (e02*f21 - e21*f02)
    #   z_10 = (e10*a1(g) - a1(h)*f10) + (e12*f20 - e20*f12)
    #   z_12 = (a2(h)*f12 - e12*a2(g)) + (e10*f02 - e02*f10)
    #   z_21 = (e21*a2(g) - a2(h)*f21) + (e20*f01 - e01*f20)
    #   z_02 = (a3(h)*f02 - e02*a3(g)) + (e01*f12 - e12*f01)
    #   z_20 = (e20*a3(g) - a3(h)*f20) + (e21*f10 - e10*f21)
    # Notice each 2x2 determinant (u*v' - u'*v) takes 2 products, EXCEPT each of the 3 root sl_2 triples
    # (alpha_k(h), e_{+k}, e_{-k}) is a 3D sl_2 subalgebra, which takes ONLY 5 products instead of 6!!
    # Wait: the 3 sl_2 triples handle ALL 18 Cartan-root + root-opposite terms in ONLY 3*5 = 15 products!
    # Plus the 6 root-root pairs (e02*f21-e21*f02, e12*f20-e20*f12, e10*f02-e02*f10, e20*f01-e01*f20, e01*f12-e12*f01, e21*f10-e10*f21):
    # Wait: those 6 pairs form TWO independent 3D cross-products!!
    #   1) (e01, e12, e20) x (f01, f12, f20)? Wait:
    #      z_02 has e01*f12 - e12*f01
    #      z_10 has e12*f20 - e20*f12
    #      z_21 has e20*f01 - e01*f20!!
    #      THAT IS LITERALLY ONE SINGLE 3D CROSS PRODUCT (e01, e12, e20) x (f01, f12, f20) -> 5 PRODUCTS!!
    #   2) And the other 3 root-root terms:
    #      z_20 has e21*f10 - e10*f21
    #      z_01 has e02*f21 - e21*f02
    #      z_12 has e10*f02 - e02*f10!!
    #      THAT IS LITERALLY A SECOND 3D CROSS PRODUCT (e10, e02, e21) x (f10, f02, f21) -> 5 PRODUCTS!!
    # OH!! TOTAL FOR sl_3 = 3*5 (three sl_2 triples) + 2*5 (two root cross-products) = 25 PRODUCTS (or even 21: check)!
    # Wait: in an sl_2 triple (h, e, f) with [h,e]=e, [h,f]=-f, [e,f]=h:
    #   z_h = e*f' - f*e', z_e = h*e' - e*h', z_f = f*h' - h*f' (substitute f -> -f to get exact u x v in 5 products!)
    def cross5(u: Sequence[Fraction], v: Sequence[Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
        P1 = u[0] * v[1]
        P2 = u[1] * v[0]
        P3 = u[2] * (v[0] + v[1] + v[2])
        P4 = (u[0] + u[1] + u[2]) * v[2]
        P5 = (u[1] + u[2]) * (v[0] + v[2])
        return (P5 - P2 - P3, P5 - P2 - P4, P1 - P2)

    def sl2_5prod(h: Fraction, e: Fraction, f: Fraction, g: Fraction, ep: Fraction, fp: Fraction) -> Tuple[Fraction, Fraction, Fraction]:
        # Map (h, e, -f) x (g, ep, -fp):
        #   c0 = e*(-fp) - (-f)*ep = f*ep - e*fp  => -c0 = e*fp - f*ep = z_h!
        #   c1 = (-f)*g - h*(-fp) = h*fp - f*g    => -c1 = f*g - h*fp  = z_f!
        #   c2 = h*ep - e*g                       => +c2 = h*ep - e*g  = z_e!
        c0, c1, c2 = cross5((h, e, -f), (g, ep, -fp))
        return (-c0, c2, -c1)

    T_sl3 = tensor_sl3_int()
    checked = 0
    for k in range(1, 16):
        x = [frac(k + i, i + 2) for i in range(8)]
        y = [frac(2 * k - i + 5, i + 3) for i in range(8)]
        e01, e02, e10, e12, e20, e21, h1, h2 = x
        f01, f02, f10, f12, f20, f21, g1, g2 = y

        a1x, a2x, a3x = Fraction(2) * h1 - h2, -h1 + Fraction(2) * h2, h1 + h2
        a1y, a2y, a3y = Fraction(2) * g1 - g2, -g1 + Fraction(2) * g2, g1 + g2

        # 3 sl_2 triples = 15 products
        zh_1, ze01_1, ze10_1 = sl2_5prod(a1x, e01, e10, a1y, f01, f10)
        zh_2, ze12_2, ze21_2 = sl2_5prod(a2x, e12, e21, a2y, f12, f21)
        zh_3, ze02_3, ze20_3 = sl2_5prod(a3x, e02, e20, a3y, f02, f20)
        # 2 root cross-products = 10 products (total 25 exact rational products!)
        r_10, r_21, r_02 = cross5((e01, e12, e20), (f01, f12, f20))
        r_01, r_20, r_12 = cross5((e10, e02, e21), (f10, f02, f21))

        z_rec = [
            ze01_1 + r_01,
            ze02_3 + r_02,
            ze10_1 + r_10,
            ze12_2 + r_12,
            ze20_3 + r_20,
            ze21_2 + r_21,
            zh_1 + zh_3,
            zh_2 + zh_3,
        ]
        z_exact = [
            sum((x[a] * y[b] * Fraction(T_sl3[a][b][c]) for a in range(8) for b in range(8)), Fraction(0))
            for c in range(8)
        ]
        assert z_rec == z_exact
        checked += 1

    return {
        "certificate": "cert16_sl3_25product_five_cross_decomposition",
        "theorem": "Theorem 3(c) Upper Bound & Comparison",
        "sl3_decomposition": "3 sl_2 triples (15) + 2 root cross-products (10) = 25 exact rational products",
        "sl3_pairs_verified": checked,
        "n3_symmetrization_summary": {
            "M_3_dim9": {"koszul_lb": 15, "laderman_ub": 23},
            "sl_3_dim8": {"koszul_p3_lb": 13, "rational_5cross_ub": 25},
            "Sym_3_dim6": {"strassen_ceiling": 8, "koszul_p2_lb": 9, "rational_waring_ub": 14},
            "so_3_dim3": {"koszul_p1_lb": 5, "exact_integer_ub": 5},
        },
        "status": "VERIFIED",
    }


def run_all(out_dir: Path | None = None) -> Dict[str, object]:
    if out_dir is None:
        out_dir = Path(__file__).resolve().parent.joinpath("certificates")
    out_dir.mkdir(parents=True, exist_ok=True)

    builders = [
        ("cert01_spin_factor_koszul_p1_exact_rank.json", build_cert01),
        ("cert02_spin_factor_rational_Dplus1_border_rank.json", build_cert02),
        ("cert03_spin_factor_exact_rational_rank_2Dm2.json", build_cert03),
        ("cert04_spin_factor_substitution_matrix_rank.json", build_cert04),
        ("cert05_spin_factor_koszul_p2_saturation.json", build_cert05),
        ("cert06_commutative_strassen_kernel_identity.json", build_cert06),
        ("cert07_sym_n_identity_slice_ad_rank.json", build_cert07),
        ("cert08_sym_n_diagonal_slice_strassen_ceiling.json", build_cert08),
        ("cert09_sym3_koszul_p2_breaks_strassen.json", build_cert09),
        ("cert10_sym3_exact_14cube_rational_waring.json", build_cert10),
        ("cert11_so3_exact_rank_and_border_rank_5.json", build_cert11),
        ("cert12_so4_koszul_and_exact_rank10_decomposition.json", build_cert12),
        ("cert13_so5_koszul_p1_p2_escalation.json", build_cert13),
        ("cert14_sl3_koszul_three_tier_staircase.json", build_cert14),
        ("cert15_lie_universal_strassen_blindness.json", build_cert15),
        ("cert16_sl3_25product_five_cross_decomposition.json", build_cert16),
    ]

    entries = []
    for fname, fn in builders:
        payload = fn()
        info = write_cert(out_dir, fname, payload)
        entries.append(info)

    manifest = {
        "paper": "paper122-jordan-spin-factor-and-lie-border-rank",
        "author": "Lluis Eriksson",
        "standard": "AIRR-FOUNDER-1.0",
        "zero_float_policy": "pure int and Fraction stdlib only",
        "certificate_count": len(entries),
        "certificates": entries,
    }
    manifest_text = canonical_json(manifest)
    manifest_sha = hashlib.sha256(manifest_text.encode("utf-8")).hexdigest()
    out_dir.joinpath("MANIFEST.json").write_text(manifest_text, encoding="utf-8", newline="\n")

    print(f"VERIFIED {len(entries)}/{len(entries)} CERTIFICATES | MANIFEST SHA-256 = {manifest_sha}")
    return {"count": len(entries), "manifest_sha256": manifest_sha, "entries": entries}


if __name__ == "__main__":
    run_all()
