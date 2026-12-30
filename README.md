# Erdős Problem 457 — Upper Bound on the Least Prime Not Dividing Consecutive Integers (Lean 4)

## 1. Overview

This repository provides a complete, axiom-clean Lean 4 formalization of the asymptotic upper bound in **Erdős Problem 457** (`Erdos457.erdos_457.variants.upper`):

$$q(n, \log n) \le (1 + o(1)) (\log n)^2,$$

where $q(n, k)$ denotes the least prime number not dividing the product $\prod_{1 \le i \le \lfloor k \rfloor} (n + i)$.

To obtain the sharp leading constant $1$ without external axioms or shortcuts, this repository also contains a self-contained Lean 4 proof of the **Prime Number Theorem** in the Chebyshev $\psi$ and $\vartheta$ forms ($\psi(x)/x \to 1$ and $\vartheta(x)/x \to 1$) via **Newman's Analytic Tauberian Theorem** (Newman 1980 / Zagier 1997) built on Mathlib's non-vanishing of the Riemann zeta function on $\operatorname{Re}(s) \ge 1$.

## 2. Target Statement & Upstream Alignment

The target statement is adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/457.lean) at commit `384a0d0e79b08027ae992a3feda8fa75c794806a`:

```lean
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

theorem erdos_457.variants.upper : ∃ error : ℕ → ℝ,
    error =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in Filter.atTop,
      (q n (Real.log n) : ℝ) ≤ (1 + error n) * Real.log n ^ 2
```

| Theorem | Upstream File | Upstream Commit | Alignment Status |
| :--- | :--- | :--- | :--- |
| `Erdos457.erdos_457.variants.upper` | `FormalConjectures/ErdosProblems/457.lean` | `384a0d0e79b08027ae992a3feda8fa75c794806a` | **EXACT** |

`Challenge.lean` imports only `Mathlib` (inlining the 3-line helper `Nat.exists_prime_not_dvd`) and intentionally retains a single `sorry` on `Erdos457.erdos_457.variants.upper` for comparator verification. `Solution.lean` does not import `Challenge.lean` and proves the exact same statement with 0 `sorry`s.

## 3. Mathematical Proof Architecture

The formalization is organized into four clean modules:

1. **Laplace Transform & Analytic Continuation (`Solution/ZetaLaplace.lean`, 372 lines)**
   - Defines the bounded measurable residual $f(t) = e^{-t}\psi(e^t) - 1$ (`psiResidual`) and proves `norm_psiResidual_le` from Mathlib's Chebyshev upper bound `Chebyshev.psi_le_const_mul_self`.
   - Defines the shifted zeta function $\zeta_{\mathrm{shift}}(z) = z \zeta(z + 1)$ (`zetaShift`, with $\zeta_{\mathrm{shift}}(0) = 1$), proves it is entire and non-vanishing on $\operatorname{Re}(z) \ge 0$ via Mathlib's `riemannZeta_ne_zero_of_one_le_re` and `riemannZeta_residue_one`.
   - Constructs the holomorphic extension `zetaLaplaceExt` on $\operatorname{Re}(z) \ge 0$ and proves $\int_0^\infty (e^{-t}\psi(e^t) - 1) e^{-zt}\,dt = \mathrm{zetaLaplaceExt}(z)$ for $\operatorname{Re}(z) > 0$ via term-by-term integration (`integral_tsum`) and `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`.

2. **Newman's Analytic Tauberian Theorem (`Solution/NewmanTauberian.lean`, 1,198 lines)**
   - Proves `newman_tauberian`: if $f : \mathbb{R} \to \mathbb{C}$ is measurable and bounded on $[0, \infty)$ and its Laplace transform $g(z) = \int_0^\infty f(t) e^{-zt}\,dt$ extends holomorphically to an open set $U \supseteq \{\operatorname{Re}(z) \ge 0\}$, then $\int_0^T f(t)\,dt \to g(0)$ as $T \to \infty$.
   - Uses the Newman kernel $K_{R,T}(z) = e^{Tz}(1 + z^2 / R^2)$, Cauchy's integral formula on $|z| = R$ for the entire truncated Laplace transform $g_T(z)$, polar-rectangle semicircle deformation (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` on $w \mapsto H(e^w)e^w$), Cartesian rectangle deformation on $[-\delta', 0] \times [-R, R]$, an elementary evaluation of the $1/z$ contour integral via $\arctan(\delta'/R) + \arctan(R/\delta') = \pi/2$, and dominated convergence on the left-half-plane boundary segments.

3. **Prime Number Theorem (`Solution/PNT.lean`, 216 lines)**
   - Applies `newman_tauberian` to `psiResidual` and `zetaLaplaceExt` to prove the improper integral $\int_0^\infty (e^{-t}\psi(e^t) - 1)\,dt$ converges (`tendsto_integral_psiResidualReal`).
   - Uses Zagier's monotonicity argument on $\psi$ to deduce `tendsto_psi_div_self` ($\psi(x)/x \to 1$), and combines it with Mathlib's `Chebyshev.isLittleO_psi_sub_theta_id` to obtain `tendsto_theta_div_self` ($\vartheta(x)/x \to 1$).

4. **Erdős Problem 457 Upper Bound (`Solution.lean`, 228 lines)**
   - Every prime $p < q(n, \log n)$ divides $P(n) = \prod_{1 \le i \le \lfloor \log n \rfloor} (n + i)$; since distinct primes are pairwise coprime, $\operatorname{primorial}(q(n, \log n) - 1) \mid P(n) \le (2n)^{\lfloor \log n \rfloor}$ for $n \ge 3$.
   - Taking logarithms via `Chebyshev.theta_eq_log_primorial` yields $\vartheta(q(n, \log n) - 1) \le \log n \cdot (\log n + \log 2)$.
   - Combining this with `tendsto_theta_div_self` shows that $\mathrm{error}(n) := \max\!\bigl(0,\, q(n, \log n) / (\log n)^2 - 1\bigr)$ satisfies $\mathrm{error} = o(1)$ and $q(n, \log n) \le (1 + \mathrm{error}(n))(\log n)^2$ eventually.

## 4. Repository Structure

| File | Lines | `sorry` | Description |
| :--- | ---: | ---: | :--- |
| `Challenge.lean` | 53 | 1 (target) | Upstream problem statement (pure Mathlib) |
| `Solution/ZetaLaplace.lean` | 372 | 0 | Chebyshev $\psi$ Laplace transform and $\zeta$-function analytic continuation |
| `Solution/NewmanTauberian.lean` | 1,198 | 0 | Full proof of Newman's Analytic Tauberian Theorem |
| `Solution/PNT.lean` | 216 | 0 | Prime Number Theorem ($\psi(x)/x \to 1$ and $\vartheta(x)/x \to 1$) |
| `Solution.lean` | 228 | 0 | Main proof of `Erdos457.erdos_457.variants.upper` |
| `comparator.json` | — | — | Comparator configuration (`definition_names: []`) |
| `formalization.yaml` | — | — | Formalization metadata (schema `v0.4`) |
| **Total (Lean)** | **2,067** | **0 in Solution** | **2,014 lines of verified proof code** |

## 5. Verification & Axiom Audit

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build command**: `lake build Challenge Solution` — passes with 0 errors and 0 warnings.
- **Axiom check**: `#print axioms Erdos457.erdos_457.variants.upper` reports strictly the three standard Lean/Mathlib axioms:
  `[propext, Classical.choice, Quot.sound]`.
- **No shortcuts**: 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms in `Solution.lean` and `Solution/`.

## 6. Build Instructions

```bash
lake build Challenge Solution
```

To verify axioms locally:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms Erdos457.erdos_457.variants.upper
EOF
```

## 7. Mathematical References

1. P. Erdős, *Some unconventional problems in number theory*, Acta Math. Acad. Sci. Hungar. **33** (1979), 71–80.
2. D. J. Newman, *Simple analytic proof of the prime number theorem*, Amer. Math. Monthly **87** (1980), no. 9, 693–696.
3. D. Zagier, *Newman's short proof of the prime number theorem*, Amer. Math. Monthly **104** (1997), no. 8, 705–708.
4. Erdős Problems database: [erdosproblems.com/457](https://www.erdosproblems.com/457) and [erdosproblems.com/1181](https://www.erdosproblems.com/1181).
5. `google-deepmind/formal-conjectures`: [`FormalConjectures/ErdosProblems/457.lean`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/457.lean).

## 8. Limitations & Scope

This repository proves the asymptotic upper bound variant `Erdos457.erdos_457.variants.upper` ($q(n, \log n) \le (1 + o(1))(\log n)^2$). The open main conjecture of Erdős Problem 457 (whether there exist infinitely many $n$ such that all primes $p \le (2 + \varepsilon)\log n$ divide $\prod_{1 \le i \le \lfloor \log n \rfloor} (n + i)$) is not addressed here.

## 9. Attribution & AI Disclosure

**Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

**AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. Mechanically verified via Lean 4 / Lake compilation, axiom auditing, and upstream statement alignment checks; no independent human review of the mathematical proof is claimed.

## 10. License

Licensed under the [Apache License, Version 2.0](LICENSE).

## 11. Citation

```bibtex
@misc{hong2026erdos457upper,
  author       = {Hong, Haomiao},
  title        = {Lean 4 Formalization of the Upper Bound in Erd\H{o}s Problem 457},
  year         = {2026},
  howpublished = {\url{https://github.com/dumbjack/erdos-457-upper-lean}}
}
```
