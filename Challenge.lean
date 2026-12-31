/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

lemma Nat.exists_prime_not_dvd {n : ℕ} (hn : n ≠ 0) : ∃ p, p.Prime ∧ ¬p ∣ n :=
  let ⟨p, hnp, hp⟩ := (n + 1).exists_infinite_primes
  ⟨p, hp, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (Nat.lt_of_succ_le hnp)⟩

namespace Erdos457

/-- Let $q(n, k)$ denote the least prime which does not divide
$\prod_{1 \le i \le k}(n + i)$. -/
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

/--
The upper bound
$$
  q(n, \log n) \le (1 + o(1)) (\log n)^2
$$
is noted at [erdosproblems.com/1181](https://www.erdosproblems.com/1181): every prime below
$q(n, k)$ divides $\prod_{1 \le i \le k}(n + i)$, so their product is at most this product.
Erdős states the bound $q(n, k) < (1 + o(1)) k \log n$ in
[Er79d, p. 78, (10)](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=8), and the case
$k = \lfloor \log n \rfloor$ gives this bound. The constant $1$ uses the prime number theorem.

[Er79d] Erdős, P., *Some unconventional problems in number theory*. Acta Math. Acad. Sci.
Hungar. 33 (1979), 71–80.
-/
theorem erdos_457.variants.upper : ∃ error : ℕ → ℝ,
    error =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in Filter.atTop,
      (q n (Real.log n) : ℝ) ≤ (1 + error n) * Real.log n ^ 2 := by
  sorry

end Erdos457
