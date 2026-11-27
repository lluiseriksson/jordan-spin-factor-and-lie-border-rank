# Exact Border-Rank and Rank Separations for Spin-Factor Jordan Algebras, Matrix Jordan Algebras, and Classical Lie Algebras via Koszul Flattenings and Diagonal-Slice Strassen Commutators

**Author:** Lluis Eriksson  
**Standard:** AIRR-FOUNDER-1.0  
**Licenses:** MIT (code, Lean 4 formalization, tests, certificates) / CC-BY-4.0 (manuscript & figures)

## Overview

We establish exact algebraic complexity theorems for three canonical families of non-associative classical algebras—spin-factor Jordan algebras $J_D$, matrix Jordan algebras $\mathrm{Sym}_n$, and classical Lie algebras $\mathfrak{so}_n, \mathfrak{sl}_3$:

1. **Theorem 1 (Complete Exact Resolution of Spin-Factor Jordan Algebras $J_D$, ALL $D \ge 3$):**
   - **Exact border rank:** $\underline{R}_{\mathbb{C}}(J_D) = \underline{R}_{\mathbb{Q}}(J_D) = D + 1$ for every $D \ge 3$, proved by exact Koszul $p = 1$ flattening rank $D^2 - 1$ ($\implies \ge D + 1$) and an explicit **purely rational $(D+1)$-cube symmetric degeneration** over $\mathbb{Q}(\varepsilon)$ with zero irrational roots.
   - **Exact tensor rank:** $R_{\mathbb{Q}}(J_D) = R_{\mathbb{R}}(J_D) = R_{\mathbb{C}}(J_D) = 2D - 2$ for every $D \ge 3$, proved by a 5-line exact substitution lower bound ($M(1, \mathbf{c})$ contains $I_{D-1}$) and an explicit symmetric rational $(2D - 2)$-product algorithm constructed via recursive Pythagorean splitting $(\frac{3}{5}, \frac{4}{5})$.
   - **Unbounded exact factor-2 separation:** $R_{\mathbb{Q}}(J_D) - \underline{R}_{\mathbb{C}}(J_D) = D - 3 \to \infty$ and $R_{\mathbb{Q}}(J_D)/\underline{R}_{\mathbb{C}}(J_D) = 2 - \frac{4}{D + 1} \to 2$.
2. **Theorem 2 (Matrix Jordan Algebras $\mathrm{Sym}_n$: Universal Commutative-Trace Strassen Ceiling & Koszul Breakthrough):**
   - **Universal Commutative-Trace Strassen Ceiling:** In every $d$-dimensional commutative algebra over a field $\mathbb{K}$ ($\operatorname{char}\mathbb{K} \neq 2$, in particular $\mathbb{R}, \mathbb{C}$) with a non-degenerate symmetric invariant bilinear form, $[L_A^{-1} L_B, L_A^{-1} L_C](A) = L_A^{-1}(B\circ C - C\circ B) = 0$ and $K = L_A[L_A^{-1}L_B, L_A^{-1}L_C] = L_B L_A^{-1} L_C - L_C L_A^{-1} L_B$ is skew-adjoint ($K^\top = -K$) for every invertible $L_A$, unconditionally capping Strassen's commutator rank at $d - 1$ ($d$ odd) and $d - 2$ ($d$ even), and capping Strassen's lower bound at $\frac{3}{2}d - \frac{1}{2}$ ($d$ odd) and $\frac{3}{2}d - 1$ ($d$ even).
   - **Exact attainment:** At $A = I_n$, $[L_B, L_C] = \frac{1}{4}\operatorname{ad}_{[B,C]}$ has rank at most $d - \lceil n/2 \rceil$ (attained for $n = 2..7$); breaking symmetry with $A = \mathrm{diag}(1, \dots, n)$ attains the exact universal ceiling (`2, 4, 8, 14, 20, 26` for $n = 2..7 \implies \underline{R} \ge 4, 8, 14, 22, 31, 41$).
   - **Breaking Strassen's ceiling at $\mathrm{Sym}_3$:** Exact $\mathbb{Q}$-rank Koszul $p = 2$ certificate (`84/10`) proves $\underline{R}_{\mathbb{C}}(\mathrm{Sym}_3) \ge 9 > 8 = \mathrm{Strassen}_{\max}(\mathrm{Sym}_3)$, paired with an exact rational 14-cube Waring identity for $\operatorname{tr}(X^3)$.
3. **Theorem 3 (Classical Lie Algebras $\mathfrak{so}_n, \mathfrak{sl}_3$: Strassen Blindness & Multi-Degree Koszul Escalation):**
   - Every slice $\operatorname{ad}_X$ of every Lie algebra is singular ($\operatorname{ad}_X(X) = 0$), rendering Strassen's equations universally blind.
   - Exact Koszul flattening certificates establish $\underline{R}_{\mathbb{C}}(\mathfrak{so}_3) = R_{\mathbb{Q}}(\mathfrak{so}_3) = 5$ (sharp via a $\{0, \pm 1\}$ 5-product cross-product algorithm), $\underline{R}_{\mathbb{C}}(\mathfrak{so}_4) \ge 8$ ($R_{\mathbb{Q}} \le 10$ via $\mathfrak{so}_3 \oplus \mathfrak{so}_3$), $\underline{R}_{\mathbb{C}}(\mathfrak{so}_5) \ge 13$ (`449/36` at $p = 2$, beating $p = 1$'s `12`), and a 3-tier escalation on $\mathfrak{sl}_3$: `10` ($p=1$) $\to$ `11` ($p=2$) $\to$ **`13`** (`440/35` at $p=3$), paired with an exact 25-product rational 5-cross-product algorithm for $\mathfrak{sl}_3$.

## Independent Verification & Reproducibility

- **Lean 4.36.0 (`lean/JordanSpinFactorLieBorderRank.lean`):** 20 constructive theorems, `0 sorry`, `0 Classical.choice`, `0 custom axioms`, zero external dependencies (`lean -DwarningAsError=true JordanSpinFactorLieBorderRank.lean`).
- **Zero-Float Exact Python Verifier (`verification/verify_jordan_lie_border_rank.py`):** AST-audited pure Python standard library (`int`/`Fraction`), generating 16 deterministic SHA-256 certificates (`MANIFEST.json` SHA-256: `2afa9455de5696c8e19f6ded85d021fe7c1386a8778594807bcf81e526cf1589`).
- **Adversarial Test Suite (`tests/test_adversarial.py`):** 56 automated tests (`pytest tests/test_adversarial.py`).

## AI Disclosure

Manuscript drafting, algebraic exploration, Lean 4 formalization, exact Python verification, and adversarial testing were performed by Lluis Eriksson using Google Antigravity, with every claim independently verified by Lean 4.36.0 and zero-float rational/modular certificates.
