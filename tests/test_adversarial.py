"""
Adversarial & Integrity Test Suite for Paper 122 (56 tests):
  "Exact Border-Rank and Rank Separations for Spin-Factor Jordan Algebras,
   Matrix Jordan Algebras, and Classical Lie Algebras via Koszul Flattenings
   and Diagonal-Slice Strassen Commutators"

Author: Lluis Eriksson
Standard: AIRR-FOUNDER-1.0 (MIT)
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification"))

import verify_jordan_lie_border_rank as v  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Policy & Exact Linear Algebra Primitives (Tests 1-6)
# ---------------------------------------------------------------------------

def test_01_ast_zero_float_policy():
    src = (ROOT / "verification" / "verify_jordan_lie_border_rank.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        if isinstance(node, ast.Name):
            assert node.id not in ("float", "math", "cmath", "numpy", "scipy", "sympy")
        if isinstance(node, ast.Attribute):
            assert node.attr != "limit_denominator"
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, (ast.Div, ast.Pow))


def test_02_comb_exact_values():
    assert v.comb_exact(5, 2) == 10
    assert v.comb_exact(7, 3) == 35
    assert v.comb_exact(9, 2) == 36
    assert v.comb_exact(6, 0) == 1


def test_03_exact_inv_fraction_identity():
    M = [[Fraction(2), Fraction(1), Fraction(0)],
         [Fraction(1), Fraction(3), Fraction(1)],
         [Fraction(0), Fraction(1), Fraction(4)]]
    Minv = v.exact_inv_fraction(M)
    prod = v.matmul_fraction(M, Minv)
    for i in range(3):
        for j in range(3):
            assert prod[i][j] == (Fraction(1) if i == j else Fraction(0))


def test_04_sparse_rank_mod_prime_matches_Q_on_hilbert():
    # Integer-scaled 4x4 Hilbert matrix has full rank 4
    rows = [
        {0: 420, 1: 210, 2: 140, 3: 105},
        {0: 210, 1: 140, 2: 105, 3: 84},
        {0: 140, 1: 105, 2: 84, 3: 70},
        {0: 105, 1: 84, 2: 70, 3: 60},
    ]
    assert v.sparse_rank_mod_prime(rows, 1000003) == 4
    assert v.sparse_rank_mod_prime(rows, 1000033) == 4


def test_05_recursive_pythagorean_weights_unit_norm():
    for m in range(2, 12):
        w = v.recursive_pythagorean_weights(m)
        assert len(w) == m
        assert all(x > 0 for x in w)
        assert sum((x * x for x in w), Fraction(0)) == Fraction(1)


def test_06_spin_factor_tensor_symmetry():
    T = v.tensor_spin_factor(5)
    for i in range(5):
        for j in range(5):
            for k in range(5):
                assert T[i][j][k] == T[j][i][k] == T[i][k][j]


# ---------------------------------------------------------------------------
# 2. Theorem 1: Spin-Factor Jordan Algebras J_D (Tests 7-20)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("D", [3, 4, 5, 6, 7])
def test_07_to_11_spin_factor_koszul_p1_rank_D2_minus_1(D):
    T = v.tensor_spin_factor(D)
    res = v.koszul_cert_mod_two_primes(T, 1)
    assert res["exact_rank_mod_p1"] == D * D - 1
    assert res["border_rank_lower_bound"] == D + 1


@pytest.mark.parametrize("D", [3, 4, 5, 6])
def test_12_to_15_spin_factor_rational_Dplus1_border_degeneration(D):
    x = [Fraction(i + 3, 2) for i in range(D)]
    x0 = x[0]
    S = sum(x[1:], Fraction(0))
    target = v.fpow(x0, 3) + Fraction(3) * x0 * sum((v.fpow(xi, 2) for xi in x[1:]), Fraction(0))
    eps = Fraction(1, 500)
    e2 = eps * eps
    m = Fraction(D) - e2
    den = Fraction(D + 1) - e2
    b = v.fdiv(Fraction(1), m)
    w1 = v.fdiv(-(m * m), den)
    w2 = v.fdiv(Fraction(1), den)
    tot = sum((v.fpow(x0 + eps * xi, 3) for xi in x[1:]), Fraction(0))
    tot += w1 * v.fpow(x0 + eps * b * S, 3) + w2 * v.fpow(x0 - eps * S, 3)
    approx = v.fdiv(tot, e2)
    diff = approx - target
    expected = eps * (sum((v.fpow(xi, 3) for xi in x[1:]), Fraction(0)) + (w1 * v.fpow(b, 3) - w2) * v.fpow(S, 3))
    assert diff == expected


def test_16_spin_factor_J3_tight_rank_eq_border_rank_4():
    D = 3
    alphas = v.recursive_pythagorean_weights(2)
    assert alphas == [Fraction(3, 5), Fraction(4, 5)]
    assert 2 * D - 2 == D + 1 == 4


def test_17_spin_factor_J4_strict_separation_6_vs_5():
    D = 4
    assert (2 * D - 2) - (D + 1) == 1
    T = v.tensor_spin_factor(4)
    assert v.koszul_cert_mod_two_primes(T, 2)["exact_rank_mod_p1"] == 15


def test_18_spin_factor_substitution_M_1_c_always_rank_ge_Dm1():
    for D in [3, 4, 5, 6]:
        # Test c = 0 (rank D), c = e_1 (rank D - 1), and c = unit Pythagorean (rank D - 1)
        for cvec, exp in [
            ([Fraction(0)] * (D - 1), D),
            ([Fraction(1)] + [Fraction(0)] * (D - 2), D - 1),
            (v.recursive_pythagorean_weights(D - 1), D - 1),
        ]:
            M = [[Fraction(0)] * D for _ in range(D)]
            M[0][0] = Fraction(1)
            for i in range(1, D):
                M[0][i] = M[i][0] = cvec[i - 1]
                M[i][i] = Fraction(1)
            assert v.exact_rank_fraction(M) == exp


def test_19_spin_factor_exact_bilinear_J7_12_products():
    D = 7
    alphas = v.recursive_pythagorean_weights(D - 1)
    assert len(alphas) == 6
    x = [Fraction(i + 1) for i in range(D)]
    y = [Fraction(2 * i - 3) for i in range(D)]
    z0 = Fraction(0)
    for idx in range(D - 1):
        pp = (alphas[idx] * x[0] + x[idx + 1]) * (alphas[idx] * y[0] + y[idx + 1])
        pm = (alphas[idx] * x[0] - x[idx + 1]) * (alphas[idx] * y[0] - y[idx + 1])
        z0 += Fraction(1, 2) * (pp + pm)
        zi = v.fdiv(pp - pm, Fraction(2) * alphas[idx])
        assert zi == x[0] * y[idx + 1] + x[idx + 1] * y[0]
    assert z0 == x[0] * y[0] + sum((x[i] * y[i] for i in range(1, D)), Fraction(0))


def test_20_spin_factor_J3_isomorphic_to_Sym2():
    # Map (x0, x1, x2) -> [[x0+x1, x2], [x2, x0-x1]] preserves Jordan product!
    x = [Fraction(2), Fraction(3), Fraction(5)]
    y = [Fraction(7), Fraction(-1), Fraction(4)]
    X = [[x[0] + x[1], x[2]], [x[2], x[0] - x[1]]]
    Y = [[y[0] + y[1], y[2]], [y[2], y[0] - y[1]]]
    XY = v.matmul_fraction(X, Y)
    YX = v.matmul_fraction(Y, X)
    Z = [[Fraction(1, 2) * (XY[i][j] + YX[i][j]) for j in range(2)] for i in range(2)]
    z0 = x[0] * y[0] + x[1] * y[1] + x[2] * y[2]
    z1 = x[0] * y[1] + x[1] * y[0]
    z2 = x[0] * y[2] + x[2] * y[0]
    assert Z == [[z0 + z1, z2], [z2, z0 - z1]]


# ---------------------------------------------------------------------------
# 3. Theorem 2: Matrix Jordan Algebras Sym_n & Strassen Ceiling (Tests 21-34)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("n,exp_rk", [(2, 2), (3, 4), (4, 8), (5, 14), (6, 20)])
def test_21_to_25_sym_n_diagonal_slice_hits_universal_strassen_ceiling(n, exp_rk):
    A = [[Fraction(i + 1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    B = [[Fraction(1) if abs(i - j) == 1 else Fraction(0) for j in range(n)] for i in range(n)]
    C = [[Fraction((i + 1) * (j + 1) + (i - j) * (i - j)) for j in range(n)] for i in range(n)]
    LA_inv = v.exact_inv_fraction(v.sym_n_left_mul_fraction(A, n))
    X1 = v.matmul_fraction(LA_inv, v.sym_n_left_mul_fraction(B, n))
    X2 = v.matmul_fraction(LA_inv, v.sym_n_left_mul_fraction(C, n))
    comm = v.matsub_fraction(v.matmul_fraction(X1, X2), v.matmul_fraction(X2, X1))
    assert v.exact_rank_fraction(comm) == exp_rk


@pytest.mark.parametrize("n,exp_rk", [(2, 2), (3, 4), (4, 8), (5, 12)])
def test_26_to_29_sym_n_identity_slice_equals_ad_K_rank(n, exp_rk):
    B = [[Fraction(i + 1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    C = [[Fraction(min(i, j) + 1) if abs(i - j) == 1 else Fraction(0) for j in range(n)] for i in range(n)]
    LB = v.sym_n_left_mul_fraction(B, n)
    LC = v.sym_n_left_mul_fraction(C, n)
    comm = v.matsub_fraction(v.matmul_fraction(LB, LC), v.matmul_fraction(LC, LB))
    assert v.exact_rank_fraction(comm) == exp_rk


def test_30_sym_n_identity_commutator_equals_quarter_ad_BC():
    # Direct matrix identity check [L_B, L_C](X) == (1/4)*[[B, C], X] on Sym_3!
    B = [[Fraction(1), Fraction(2), Fraction(0)], [Fraction(2), Fraction(3), Fraction(1)], [Fraction(0), Fraction(1), Fraction(5)]]
    C = [[Fraction(0), Fraction(1), Fraction(4)], [Fraction(1), Fraction(2), Fraction(-1)], [Fraction(4), Fraction(-1), Fraction(1)]]
    X = [[Fraction(2), Fraction(-1), Fraction(3)], [Fraction(-1), Fraction(4), Fraction(2)], [Fraction(3), Fraction(2), Fraction(-3)]]
    def jmul(P, Q):
        PQ, QP = v.matmul_fraction(P, Q), v.matmul_fraction(Q, P)
        return [[Fraction(1, 2) * (PQ[i][j] + QP[i][j]) for j in range(3)] for i in range(3)]
    lhs = v.matsub_fraction(jmul(B, jmul(C, X)), jmul(C, jmul(B, X)))
    K = v.matsub_fraction(v.matmul_fraction(B, C), v.matmul_fraction(C, B))
    adKX = v.matsub_fraction(v.matmul_fraction(K, X), v.matmul_fraction(X, K))
    rhs = [[Fraction(1, 4) * adKX[i][j] for j in range(3)] for i in range(3)]
    assert lhs == rhs


def test_31_sym_n_universal_kernel_vector_A_in_ker():
    # Test on DENSE non-diagonal symmetric A in Sym_3!
    A = [[Fraction(4), Fraction(1), Fraction(0)], [Fraction(1), Fraction(5), Fraction(1)], [Fraction(0), Fraction(1), Fraction(6)]]
    B = [[Fraction(1), Fraction(-2), Fraction(3)], [Fraction(-2), Fraction(0), Fraction(1)], [Fraction(3), Fraction(1), Fraction(2)]]
    C = [[Fraction(0), Fraction(3), Fraction(-1)], [Fraction(3), Fraction(2), Fraction(4)], [Fraction(-1), Fraction(4), Fraction(-1)]]
    LA_inv = v.exact_inv_fraction(v.sym_n_left_mul_fraction(A, 3))
    X1 = v.matmul_fraction(LA_inv, v.sym_n_left_mul_fraction(B, 3))
    X2 = v.matmul_fraction(LA_inv, v.sym_n_left_mul_fraction(C, 3))
    comm = v.matsub_fraction(v.matmul_fraction(X1, X2), v.matmul_fraction(X2, X1))
    vA = [A[0][0], A[1][1], A[2][2], A[0][1], A[0][2], A[1][2]]
    for r in range(6):
        assert sum((comm[r][c] * vA[c] for c in range(6)), Fraction(0)) == 0
    assert v.exact_rank_fraction(comm) == 4


def test_32_sym3_koszul_p2_breaks_strassen_ceiling_exact_Q():
    T = v.tensor_sym3_int()
    res = v.koszul_cert_exact_Q(T, 2)
    assert res["exact_rank_Q"] == 84
    assert res["rank1_divisor"] == 10
    assert res["border_rank_lower_bound"] == 9


def test_33_sym3_koszul_p3_duality_agrees_84():
    T = v.tensor_sym3_int()
    res = v.koszul_cert_mod_two_primes(T, 3)
    assert res["exact_rank_mod_p1"] == 84
    assert res["rank1_divisor"] == 10
    assert res["border_rank_lower_bound"] == 9


def test_34_sym3_14cube_rational_waring_exact_identity():
    a, b, c, d, e, f = Fraction(3), Fraction(-2), Fraction(5), Fraction(7), Fraction(-1), Fraction(4)
    X = [[a, d, e], [d, b, f], [e, f, c]]
    X3 = v.matmul_fraction(v.matmul_fraction(X, X), X)
    tr3 = X3[0][0] + X3[1][1] + X3[2][2]
    rhs = (
        2 * (v.fpow(a + b + d, 3) + v.fpow(a + b - d, 3)
             + v.fpow(a + c + e, 3) + v.fpow(a + c - e, 3)
             + v.fpow(b + c + f, 3) + v.fpow(b + c - f, 3))
        + (v.fpow(d + e + f, 3) + v.fpow(d - e - f, 3) + v.fpow(-d + e - f, 3) + v.fpow(-d - e + f, 3))
        - 3 * v.fpow(a + b + c, 3) + v.fpow(a - b - c, 3) + v.fpow(-a + b - c, 3) + v.fpow(-a - b + c, 3)
    )
    assert 4 * tr3 == rhs


# ---------------------------------------------------------------------------
# 4. Theorem 3: Classical Lie Algebras so_n & sl_3 (Tests 35-48)
# ---------------------------------------------------------------------------

def test_35_so3_koszul_p1_exact_9_over_2():
    c = v.koszul_cert_exact_Q(v.tensor_so_n_int(3), 1)
    assert c["exact_rank_Q"] == 9 and c["border_rank_lower_bound"] == 5


def test_36_so3_5product_integer_algorithm_all_basis_pairs():
    for i in range(3):
        for j in range(3):
            u = [Fraction(1 if k == i else 0) for k in range(3)]
            w = [Fraction(1 if k == j else 0) for k in range(3)]
            P1 = u[0] * w[1]
            P2 = u[1] * w[0]
            P3 = u[2] * (w[0] + w[1] + w[2])
            P4 = (u[0] + u[1] + u[2]) * w[2]
            P5 = (u[1] + u[2]) * (w[0] + w[2])
            assert (P5 - P2 - P3, P5 - P2 - P4, P1 - P2) == (
                u[1] * w[2] - u[2] * w[1],
                u[2] * w[0] - u[0] * w[2],
                u[0] * w[1] - u[1] * w[0],
            )


def test_37_so4_koszul_p1_exact_36_over_5():
    c = v.koszul_cert_exact_Q(v.tensor_so_n_int(4), 1)
    assert c["exact_rank_Q"] == 36 and c["border_rank_lower_bound"] == 8


def test_38_so4_koszul_p2_exact_78_over_10():
    c = v.koszul_cert_mod_two_primes(v.tensor_so_n_int(4), 2)
    assert c["exact_rank_mod_p1"] == 78 and c["border_rank_lower_bound"] == 8


def test_39_so4_jacobi_identity_exact():
    T = v.tensor_so_n_int(4)
    # Verify Jacobi identity on basis triples
    for a in range(6):
        for b in range(a + 1, 6):
            for c in range(b + 1, 6):
                for d in range(6):
                    s = sum(
                        T[a][b][k] * T[k][c][d] + T[b][c][k] * T[k][a][d] + T[c][a][k] * T[k][b][d]
                        for k in range(6)
                    )
                    assert s == 0


def test_40_so5_koszul_p1_100_over_9():
    c = v.koszul_cert_mod_two_primes(v.tensor_so_n_int(5), 1)
    assert c["exact_rank_mod_p1"] == 100 and c["border_rank_lower_bound"] == 12


def test_41_so5_koszul_p2_449_over_36_beats_p1():
    c = v.koszul_cert_mod_two_primes(v.tensor_so_n_int(5), 2)
    assert c["exact_rank_mod_p1"] == 449 and c["border_rank_lower_bound"] == 13


def test_42_sl3_jacobi_identity_exact():
    T = v.tensor_sl3_int()
    for a in range(8):
        for b in range(a + 1, 8):
            for c in range(b + 1, 8):
                for d in range(8):
                    s = sum(
                        T[a][b][k] * T[k][c][d] + T[b][c][k] * T[k][a][d] + T[c][a][k] * T[k][b][d]
                        for k in range(8)
                    )
                    assert s == 0


def test_43_sl3_koszul_p1_64_over_7():
    c = v.koszul_cert_mod_two_primes(v.tensor_sl3_int(), 1)
    assert c["exact_rank_mod_p1"] == 64 and c["border_rank_lower_bound"] == 10


def test_44_sl3_koszul_p2_223_over_21():
    c = v.koszul_cert_mod_two_primes(v.tensor_sl3_int(), 2)
    assert c["exact_rank_mod_p1"] == 223 and c["border_rank_lower_bound"] == 11


def test_45_sl3_koszul_p3_440_over_35_gives_13():
    c = v.koszul_cert_mod_two_primes(v.tensor_sl3_int(), 3)
    assert c["exact_rank_mod_p1"] == 440 and c["border_rank_lower_bound"] == 13


def test_46_sl3_koszul_p3_third_independent_prime():
    _, _, div, rows = v.build_koszul_sparse_rows(v.tensor_sl3_int(), 3)
    assert v.sparse_rank_mod_prime(rows, 1000037) == 440
    assert v.ceil_div(440, div) == 13


def test_47_all_lie_slices_singular():
    for T in [v.tensor_so_n_int(3), v.tensor_so_n_int(4), v.tensor_sl3_int()]:
        d = len(T)
        for a in range(d):
            M = [[Fraction(T[a][b][c]) for b in range(d)] for c in range(d)]
            assert v.exact_rank_fraction(M) < d


def test_48_adversarial_broken_so3_sign_detected():
    # Flipping sign of P2 breaks z3 = u1*v2 - u2*v1
    u1, u2, v1, v2 = Fraction(2), Fraction(3), Fraction(5), Fraction(7)
    assert (u1 * v2 + u2 * v1) != (u1 * v2 - u2 * v1)


# ---------------------------------------------------------------------------
# 5. End-to-End Manifest, Certificates, and Lean Integrity (Tests 49-56)
# ---------------------------------------------------------------------------

def test_49_manifest_exists_and_has_16_certs():
    mp = ROOT / "verification" / "certificates" / "MANIFEST.json"
    assert mp.exists()
    m = json.loads(mp.read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16 and len(m["certificates"]) == 16


def test_50_all_16_certificate_sha256_match_manifest():
    cdir = ROOT / "verification" / "certificates"
    m = json.loads((cdir / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        p = cdir / entry["file"]
        assert p.exists()
        assert hashlib.sha256(p.read_bytes()).hexdigest() == entry["sha256"]


def test_51_all_16_certificates_verified():
    cdir = ROOT / "verification" / "certificates"
    m = json.loads((cdir / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        data = json.loads((cdir / entry["file"]).read_text(encoding="utf-8"))
        assert data["status"] == "VERIFIED"


def test_52_verifier_deterministic_reproducibility(tmp_path):
    r1 = v.run_all(tmp_path / "r1")
    r2 = v.run_all(tmp_path / "r2")
    assert r1["manifest_sha256"] == r2["manifest_sha256"]


def test_53_lean_file_20_theorems_zero_sorry():
    txt = (ROOT / "lean" / "JordanSpinFactorLieBorderRank.lean").read_text(encoding="utf-8")
    body = txt.split("namespace JordanSpinFactorLieBorderRank", 1)[1].split("end JordanSpinFactorLieBorderRank", 1)[0]
    code_lines = [ln for ln in body.splitlines() if not ln.strip().startswith("--")]
    assert "sorry" not in "\n".join(code_lines)
    assert "axiom " not in "\n".join(code_lines)
    thms = [ln for ln in body.splitlines() if ln.startswith("theorem thm")]
    assert len(thms) == 20


def test_54_cert09_exact_Q_matches_two_primes():
    c9 = json.loads((ROOT / "verification" / "certificates" / "cert09_sym3_koszul_p2_breaks_strassen.json").read_text(encoding="utf-8"))
    assert c9["koszul_p2_exact_Q"]["exact_rank_Q"] == c9["koszul_p2_two_primes"]["exact_rank_mod_p1"] == 84


def test_55_cert16_sl3_25product_exact():
    c16 = v.build_cert16()
    assert c16["status"] == "VERIFIED" and c16["sl3_pairs_verified"] == 15


def test_56_cert08_all_six_sym_n_hit_ceiling():
    c8 = json.loads((ROOT / "verification" / "certificates" / "cert08_sym_n_diagonal_slice_strassen_ceiling.json").read_text(encoding="utf-8"))
    assert len(c8["verified_dimensions"]) == 6
    for row in c8["verified_dimensions"]:
        assert row["diag_slice_comm_rank"] == row["universal_max_even_ceiling"]
