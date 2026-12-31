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
public import Solution.PNT

/-!
# Erdős Problem 457 — Upper Bound

Proves `Erdos457.erdos_457.variants.upper`:
$$q(n, \log n) \le (1 + o(1)) (\log n)^2,$$
where $q(n, k)$ is the least prime not dividing $\prod_{1 \le i \le k} (n + i)$.
-/

@[expose] public section

namespace Erdos457

open Filter Topology

/-- Let $q(n, k)$ denote the least prime which does not divide
$\prod_{1 \le i \le k}(n + i)$. -/
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (show ∃ p, p.Prime ∧ ¬p ∣ ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i) from
      let m := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i)
      let hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => by aesop
      let ⟨p, hnp, hp⟩ := (m + 1).exists_infinite_primes
      ⟨p, hp, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) (Nat.lt_of_succ_le hnp)⟩)

private lemma primorial_pred_q_dvd (n : ℕ) (k : ℝ) :
    primorial (q n k - 1) ∣ ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i) := by
  have hexists : ∃ p, p.Prime ∧ ¬p ∣ ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i) :=
    let m := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i)
    let hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => by aesop
    let ⟨p, hnp, hp⟩ := (m + 1).exists_infinite_primes
    ⟨p, hp, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) (Nat.lt_of_succ_le hnp)⟩
  have hspec := Nat.find_spec hexists
  have hq_pos : 0 < q n k := hspec.1.pos
  rw [primorial, show q n k - 1 + 1 = q n k by omega]
  have hdiv : ∀ p ∈ Finset.filter Nat.Prime (Finset.range (q n k)),
      p ∣ ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hnot := Nat.find_min hexists hp.1
    push Not at hnot
    exact hnot hp.2
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, p ∣ ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i)) →
      (∏ p ∈ s, p) ∣ ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a s ha ih =>
        intro hpr hd
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mpr
              (fun heq => ha (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
          (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hd p (Finset.mem_insert_of_mem hp)))
  exact hprod_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2) hdiv

private lemma theta_pred_q_le (n : ℕ) (hn : 3 ≤ n) :
    Chebyshev.theta ((q n (Real.log n) - 1 : ℕ) : ℝ) ≤
      Real.log n * (Real.log n + Real.log 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by norm_cast; omega)
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) :=
    Finset.prod_pos fun i hi => by
      simp only [Finset.mem_Icc] at hi; omega
  have hprim_le : primorial (q n (Real.log n) - 1) ≤
      ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) :=
    Nat.le_of_dvd hprod_pos (primorial_pred_q_dvd n (Real.log n))
  have hfloor_le_n : ⌊Real.log n⌋₊ ≤ n := by
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hprod_le : (∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)) ≤ (2 * n) ^ ⌊Real.log n⌋₊ := by
    calc ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)
        ≤ ∏ _i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (2 * n) := by
            refine Finset.prod_le_prod fun i hi => ?_
            simp only [Finset.mem_Icc] at hi
            omega
      _ = (2 * n) ^ ⌊Real.log n⌋₊ := by simp
  have hprim_pos : (0 : ℝ) < (primorial (q n (Real.log n) - 1) : ℝ) := by
    exact_mod_cast primorial_pos (q n (Real.log n) - 1)
  have htheta : Chebyshev.theta ((q n (Real.log n) - 1 : ℕ) : ℝ) =
      Real.log (primorial (q n (Real.log n) - 1) : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [htheta]
  calc Real.log (primorial (q n (Real.log n) - 1) : ℝ)
      ≤ Real.log (((2 * n) ^ ⌊Real.log n⌋₊ : ℕ) : ℝ) :=
        Real.log_le_log hprim_pos (by exact_mod_cast hprim_le.trans hprod_le)
    _ = (⌊Real.log n⌋₊ : ℝ) * Real.log (2 * (n : ℝ)) := by
        push_cast; rw [Real.log_pow]
    _ ≤ Real.log n * (Real.log n + Real.log 2) := by
        rw [Real.log_mul (by norm_num) hn_pos.ne']
        have hfl : (⌊Real.log n⌋₊ : ℝ) ≤ Real.log n := Nat.floor_le hlog_pos.le
        have hadd : Real.log 2 + Real.log n = Real.log n + Real.log 2 := add_comm _ _
        rw [hadd]
        exact mul_le_mul_of_nonneg_right hfl (by positivity)

theorem erdos_457.variants.upper : ∃ error : ℕ → ℝ,
    error =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in Filter.atTop,
      (q n (Real.log n) : ℝ) ≤ (1 + error n) * Real.log n ^ 2 := by
  let error : ℕ → ℝ := fun n => max 0 ((q n (Real.log n) : ℝ) / Real.log n ^ 2 - 1)
  refine ⟨error, ?_, ?_⟩
  · -- error =o[atTop] 1 ↔ error → 0
    rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_nhds]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (1 / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    -- Pick δ > 0 with (1 + δ) / (1 - δ) ≤ 1 + ε' / 2
    let δ : ℝ := ε' / 8
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_half : δ < 1 / 2 := by
      have h1 : ε' ≤ 1 / 2 := min_le_right _ _
      have h2 : δ = ε' / 8 := rfl
      linarith
    -- From PNT (Chebyshev θ form): ∃ X₀, ∀ x ≥ X₀, θ(x) ≥ (1 - δ) x
    have hPNT := Metric.tendsto_nhds.mp Erdos457.PNT.tendsto_theta_div_self δ hδ_pos
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hPNT
    have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
    have h2 : ∀ᶠ n : ℕ in atTop, Real.log 2 / δ ≤ Real.log (n : ℝ) :=
      hlog_top.eventually_ge_atTop (Real.log 2 / δ)
    have h3 : ∀ᶠ n : ℕ in atTop, max 1 (Real.sqrt ((max X₀ 1 + 1) / (1 + ε'))) ≤ Real.log (n : ℝ) :=
      hlog_top.eventually_ge_atTop _
    have h4 : ∀ᶠ n : ℕ in atTop, Real.sqrt (2 / ε') ≤ Real.log (n : ℝ) :=
      hlog_top.eventually_ge_atTop _
    filter_upwards [h1, h2, h3, h4] with n hn3 hlog2 hlogX hlogeps
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by norm_cast; omega)
    have hq_le : (q n (Real.log n) : ℝ) ≤ (1 + ε') * Real.log (n : ℝ) ^ 2 := by
      by_cases hsmall : ((q n (Real.log n) - 1 : ℕ) : ℝ) < max X₀ 1
      · have hq1 : (q n (Real.log n) : ℝ) ≤ max X₀ 1 + 1 := by
          have hexists : ∃ p, p.Prime ∧ ¬p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) :=
            let m := ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)
            let hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => by aesop
            let ⟨p, hnp, hp⟩ := (m + 1).exists_infinite_primes
            ⟨p, hp, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) (Nat.lt_of_succ_le hnp)⟩
          have hspec := Nat.find_spec hexists
          have hqp : 1 ≤ q n (Real.log n) := hspec.1.one_le
          have hcast : ((q n (Real.log n) - 1 : ℕ) : ℝ) = (q n (Real.log n) : ℝ) - 1 := by
            simpa using (Nat.cast_sub hqp : ((q n (Real.log n) - 1 : ℕ) : ℝ) = _)
          linarith
        have hsq : (max X₀ 1 + 1) / (1 + ε') ≤ Real.log (n : ℝ) ^ 2 := by
          have hle : Real.sqrt ((max X₀ 1 + 1) / (1 + ε')) ≤ Real.log (n : ℝ) :=
            (le_max_right _ _).trans hlogX
          have hnonneg : 0 ≤ (max X₀ 1 + 1) / (1 + ε') := by
            have : 1 ≤ max X₀ 1 := le_max_right _ _
            positivity
          calc (max X₀ 1 + 1) / (1 + ε')
              = Real.sqrt ((max X₀ 1 + 1) / (1 + ε')) ^ 2 := (Real.sq_sqrt hnonneg).symm
            _ ≤ Real.log (n : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε')).mp hsq
        linarith
      · push Not at hsmall
        have hX : X₀ ≤ ((q n (Real.log n) - 1 : ℕ) : ℝ) := (le_max_left _ _).trans hsmall
        have hpos_qm1 : 0 < ((q n (Real.log n) - 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hsmall)
        have hdist : |Chebyshev.theta ((q n (Real.log n) - 1 : ℕ) : ℝ) /
            ((q n (Real.log n) - 1 : ℕ) : ℝ) - 1| < δ := by
          simpa [Real.dist_eq] using hX₀ _ hX
        have htheta_lb : (1 - δ) * ((q n (Real.log n) - 1 : ℕ) : ℝ) ≤
            Chebyshev.theta ((q n (Real.log n) - 1 : ℕ) : ℝ) := by
          rw [abs_lt] at hdist
          have := (le_div_iff₀ hpos_qm1).mp (by linarith : 1 - δ ≤
            Chebyshev.theta ((q n (Real.log n) - 1 : ℕ) : ℝ) / ((q n (Real.log n) - 1 : ℕ) : ℝ))
          linarith
        have htheta_ub := theta_pred_q_le n hn3
        have hlog2_le : Real.log 2 ≤ δ * Real.log (n : ℝ) := by
          have := (div_le_iff₀ hδ_pos).mp hlog2
          linarith
        have hub2 : Real.log (n : ℝ) * (Real.log (n : ℝ) + Real.log 2) ≤
            (1 + δ) * Real.log (n : ℝ) ^ 2 := by nlinarith
        have hqm1_le : ((q n (Real.log n) - 1 : ℕ) : ℝ) ≤
            ((1 + δ) / (1 - δ)) * Real.log (n : ℝ) ^ 2 := by
          have h1 : (1 - δ) * ((q n (Real.log n) - 1 : ℕ) : ℝ) ≤
              (1 + δ) * Real.log (n : ℝ) ^ 2 := by linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]
          linarith
        have hexists : ∃ p, p.Prime ∧ ¬p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) :=
          let m := ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i)
          let hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => by aesop
          let ⟨p, hnp, hp⟩ := (m + 1).exists_infinite_primes
          ⟨p, hp, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm) (Nat.lt_of_succ_le hnp)⟩
        have hspec := Nat.find_spec hexists
        have hcast : ((q n (Real.log n) - 1 : ℕ) : ℝ) = (q n (Real.log n) : ℝ) - 1 := by
          simpa using (Nat.cast_sub hspec.1.one_le : ((q n (Real.log n) - 1 : ℕ) : ℝ) = _)
        have hratio : (1 + δ) / (1 - δ) ≤ 1 + ε' / 2 := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]
          have h1 : ε' ≤ 1 / 2 := min_le_right _ _
          have h2 : δ = ε' / 8 := rfl
          nlinarith
        have h1_le : 1 ≤ (ε' / 2) * Real.log (n : ℝ) ^ 2 := by
          have hsq : 2 / ε' ≤ Real.log (n : ℝ) ^ 2 := by
            calc 2 / ε' = Real.sqrt (2 / ε') ^ 2 := (Real.sq_sqrt (by positivity)).symm
              _ ≤ Real.log (n : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlogeps 2
          have := (div_le_iff₀ hε'_pos).mp hsq
          linarith
        have hlogsq_nonneg : 0 ≤ Real.log (n : ℝ) ^ 2 := sq_nonneg _
        nlinarith
    have herr_nonneg : 0 ≤ error n := le_max_left _ _
    have herr_le : error n ≤ ε' := by
      refine max_le hε'_pos.le ?_
      have hdiv : (q n (Real.log n) : ℝ) / Real.log (n : ℝ) ^ 2 ≤ 1 + ε' :=
        (div_le_iff₀ (sq_pos_of_pos hlog_pos)).mpr hq_le
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nonneg]
    linarith
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by norm_cast; omega)
    have hlogsq_pos : 0 < Real.log (n : ℝ) ^ 2 := sq_pos_of_pos hlog_pos
    have h1 : (q n (Real.log n) : ℝ) / Real.log (n : ℝ) ^ 2 - 1 ≤ error n := le_max_right _ _
    have h2 : (q n (Real.log n) : ℝ) / Real.log (n : ℝ) ^ 2 ≤ 1 + error n := by linarith
    exact (div_le_iff₀ hlogsq_pos).mp h2

end Erdos457
