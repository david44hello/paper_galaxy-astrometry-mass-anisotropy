-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators

private lemma t10_bernoulli_kl_bounds (p q : ℝ)
    (hp1 : 1 / 4 ≤ p) (hp2 : p ≤ 3 / 4) (hq1 : 1 / 4 ≤ q) (hq2 : q ≤ 3 / 4) :
    0 ≤ bernoulliKL p q ∧ bernoulliKL p q ≤ (8 / 3 : ℝ) * (p - q) ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  let f : ℝ → ℝ := fun x => bernoulliKL x q
  let f' : ℝ → ℝ := fun x => Real.log (x / q) - Real.log ((1 - x) / (1 - q))
  have hf_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt f (f' x) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => t * Real.log (t / q)) (Real.log (x / q) + 1) x := by
      have hdlog : HasDerivAt (fun t => Real.log (t / q)) (1 / x) x := by
        have hdiv := (hasDerivAt_id' x).div_const q
        have hlog := hdiv.log (div_ne_zero (ne_of_gt hx_pos) (ne_of_gt hq_pos))
        convert hlog using 1
        field_simp [ne_of_gt hx_pos, ne_of_gt hq_pos]
      have hmul := (hasDerivAt_id' x).fun_mul hdlog
      convert hmul using 1
      field_simp [ne_of_gt hx_pos]
    have h2 : HasDerivAt (fun t => (1 - t) * Real.log ((1 - t) / (1 - q)))
        (-Real.log ((1 - x) / (1 - q)) - 1) x := by
      have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
        convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
      have hdlog : HasDerivAt (fun t => Real.log ((1 - t) / (1 - q))) (-(1 / (1 - x))) x := by
        have hdiv := hsub.div_const (1 - q)
        have hlog := hdiv.log (div_ne_zero (ne_of_gt h1x_pos) (ne_of_gt h1q_pos))
        convert hlog using 1
        field_simp [ne_of_gt h1x_pos, ne_of_gt h1q_pos]
      have hmul := hsub.fun_mul hdlog
      convert hmul using 1
      field_simp [ne_of_gt h1x_pos]
      ring
    unfold f bernoulliKL
    convert h1.fun_add h2 using 1
    dsimp only [f']; ring
  have hf'_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt f' (1 / (x * (1 - x))) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => Real.log (t / q)) (1 / x) x := by
      have hdiv := (hasDerivAt_id' x).div_const q
      have hlog := hdiv.log (div_ne_zero (ne_of_gt hx_pos) (ne_of_gt hq_pos))
      convert hlog using 1
      field_simp [ne_of_gt hx_pos, ne_of_gt hq_pos]
    have h2 : HasDerivAt (fun t => Real.log ((1 - t) / (1 - q))) (-(1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
        convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
      have hdiv := hsub.div_const (1 - q)
      have hlog := hdiv.log (div_ne_zero (ne_of_gt h1x_pos) (ne_of_gt h1q_pos))
      convert hlog using 1
      field_simp [ne_of_gt h1x_pos, ne_of_gt h1q_pos]
    dsimp only [f']
    convert h1.fun_sub h2 using 1
    field_simp [ne_of_gt hx_pos, ne_of_gt h1x_pos]
    ring
  have hf0 : f q = 0 := by
    dsimp only [f, bernoulliKL]
    rw [div_self (ne_of_gt hq_pos), div_self (ne_of_gt h1q_pos), Real.log_one]
    ring
  have hf'0 : f' q = 0 := by
    dsimp only [f']
    rw [div_self (ne_of_gt hq_pos), div_self (ne_of_gt h1q_pos), Real.log_one, sub_self]
  have hf'_mono : MonotoneOn f' (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hf'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx_icc := interior_subset hx
    rw [(hf'_deriv x hx_icc).deriv]
    have hx_pos : 0 < x := by linarith [hx_icc.1]
    have h1x_pos : 0 < 1 - x := by linarith [hx_icc.2]
    positivity
  have hlow : 0 ≤ f p := by
    by_cases hpq : q ≤ p
    · have hmono : MonotoneOn f (Set.Icc q (3 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x hx => (hf_deriv x ⟨le_trans hq1 hx.1, hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hf_deriv x ⟨le_trans hq1 (interior_subset hx).1, (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have hx_icc : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨le_trans hq1 (interior_subset hx).1, (interior_subset hx).2⟩
        rw [(hf_deriv x hx_icc).deriv, ← hf'0]
        exact hf'_mono ⟨hq1, hq2⟩ hx_icc (interior_subset hx).1
      rw [← hf0]
      exact hmono ⟨le_rfl, hq2⟩ ⟨hpq, hp2⟩ hpq
    · push Not at hpq
      have hanti : AntitoneOn f (Set.Icc (1 / 4 : ℝ) q) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x hx => (hf_deriv x ⟨hx.1, le_trans hx.2 hq2⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hf_deriv x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hq2⟩).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have hx_icc : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hq2⟩
        rw [(hf_deriv x hx_icc).deriv, ← hf'0]
        exact hf'_mono hx_icc ⟨hq1, hq2⟩ (interior_subset hx).2
      rw [← hf0]
      exact hanti ⟨hp1, le_of_lt hpq⟩ ⟨hq1, le_rfl⟩ (le_of_lt hpq)
  let g : ℝ → ℝ := fun x => (8 / 3 : ℝ) * (x - q) ^ 2 - f x
  let g' : ℝ → ℝ := fun x => (16 / 3 : ℝ) * (x - q) - f' x
  have hg_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt g (g' x) x := fun x hx => by
    have h1 : HasDerivAt (fun t => (8 / 3 : ℝ) * (t - q) ^ 2) ((16 / 3 : ℝ) * (x - q)) x := by
      have hs := ((hasDerivAt_id' x).sub_const q).pow 2
      convert hs.const_mul (8 / 3 : ℝ) using 1; ring
    exact h1.fun_sub (hf_deriv x hx)
  have hg'_deriv : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt g' (16 / 3 - 1 / (x * (1 - x))) x := fun x hx => by
    have h1 : HasDerivAt (fun t => (16 / 3 : ℝ) * (t - q)) (16 / 3) x := by
      convert ((hasDerivAt_id' x).sub_const q).const_mul (16 / 3 : ℝ) using 1; ring
    exact h1.fun_sub (hf'_deriv x hx)
  have hg'_mono : MonotoneOn g' (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hg'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx_icc := interior_subset hx
    rw [(hg'_deriv x hx_icc).deriv]
    have hprod : (3 / 16 : ℝ) ≤ x * (1 - x) := by nlinarith [hx_icc.1, hx_icc.2]
    have hdiv : 1 / (x * (1 - x)) ≤ 16 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hg0 : g q = 0 := by simp [g, hf0]
  have hg'0 : g' q = 0 := by simp [g', hf'0]
  have hup : 0 ≤ g p := by
    by_cases hpq : q ≤ p
    · have hmono : MonotoneOn g (Set.Icc q (3 / 4)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x hx => (hg_deriv x ⟨le_trans hq1 hx.1, hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hg_deriv x ⟨le_trans hq1 (interior_subset hx).1, (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have hx_icc : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨le_trans hq1 (interior_subset hx).1, (interior_subset hx).2⟩
        rw [(hg_deriv x hx_icc).deriv, ← hg'0]
        exact hg'_mono ⟨hq1, hq2⟩ hx_icc (interior_subset hx).1
      rw [← hg0]
      exact hmono ⟨le_rfl, hq2⟩ ⟨hpq, hp2⟩ hpq
    · push Not at hpq
      have hanti : AntitoneOn g (Set.Icc (1 / 4 : ℝ) q) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x hx => (hg_deriv x ⟨hx.1, le_trans hx.2 hq2⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hg_deriv x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hq2⟩).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have hx_icc : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hq2⟩
        rw [(hg_deriv x hx_icc).deriv, ← hg'0]
        exact hg'_mono hx_icc ⟨hq1, hq2⟩ (interior_subset hx).2
      rw [← hg0]
      exact hanti ⟨hp1, le_of_lt hpq⟩ ⟨hq1, le_rfl⟩ (le_of_lt hpq)
  dsimp only [f, g] at hlow hup
  exact ⟨hlow, by linarith⟩

private lemma t10_pinsker_scalar {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 / (2 * x + 4) ≤ x * Real.log x - x + 1 := by
  by_cases hx0 : x = 0
  · subst hx0; norm_num
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  let g : ℝ → ℝ := fun t => t * Real.log t - t + 1 - 3 * (t - 1) ^ 2 / (2 * t + 4)
  let g' : ℝ → ℝ := fun t => Real.log t - (3 / 2 : ℝ) * (1 - 9 / (t + 2) ^ 2)
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := by
    intro t ht
    have ht2 : t + 2 ≠ 0 := by linarith
    have h2t4 : 2 * t + 4 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s => s * Real.log s - s + 1) (Real.log t) t := by
      have ha : HasDerivAt (fun s => s * Real.log s) (Real.log t + 1) t := by
        have h := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log (ne_of_gt ht))
        convert h using 1; field_simp [ne_of_gt ht]
      convert (ha.fun_sub (hasDerivAt_id' t)).fun_add (hasDerivAt_const t (1 : ℝ)) using 1; ring
    have h2 : HasDerivAt (fun s => 3 * (s - 1) ^ 2 / (2 * s + 4))
        ((3 / 2 : ℝ) * (1 - 9 / (t + 2) ^ 2)) t := by
      have hnum : HasDerivAt (fun s => 3 * (s - 1) ^ 2) (6 * (t - 1)) t := by
        convert (((hasDerivAt_id' t).sub_const (1 : ℝ)).pow 2).const_mul (3 : ℝ) using 1; ring
      have hden : HasDerivAt (fun s => 2 * s + 4) 2 t := by
        convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).add_const (4 : ℝ) using 1; ring
      have hdiv := hnum.fun_div hden h2t4
      convert hdiv using 1
      field_simp [ht2, h2t4]
      ring
    exact h1.fun_sub h2
  have hg'_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g' ((t - 1) ^ 2 * (t + 8) / (t * (t + 2) ^ 3)) t := by
    intro t ht
    have ht2 : t + 2 ≠ 0 := by linarith
    have h1 := Real.hasDerivAt_log (ne_of_gt ht)
    have h2 : HasDerivAt (fun s => (3 / 2 : ℝ) * (1 - 9 / (s + 2) ^ 2))
        (27 / (t + 2) ^ 3) t := by
      have hden : HasDerivAt (fun s => (s + 2) ^ 2) (2 * (t + 2)) t := by
        convert (((hasDerivAt_id' t).add_const (2 : ℝ)).pow 2) using 1; ring
      have hinv := (hasDerivAt_const t (9 : ℝ)).fun_div hden (pow_ne_zero 2 ht2)
      have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub hinv
      convert hsub.const_mul (3 / 2 : ℝ) using 1
      field_simp [ht2]
      ring
    convert h1.fun_sub h2 using 1
    field_simp [ne_of_gt ht, ht2]
    ring
  have hg'_mono : MonotoneOn g' (Set.Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht_pos : 0 < t := interior_subset ht
    rw [(hg'_deriv t ht_pos).deriv]
    positivity
  have hg1 : g 1 = 0 := by simp [g]
  have hg'1 : g' 1 = 0 := by simp [g']; norm_num
  suffices h0 : 0 ≤ g x by dsimp only [g] at h0; linarith
  by_cases h1x : 1 ≤ x
  · have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t ht => (hg_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (by linarith [Set.mem_Ici.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht_ge : 1 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [(hg_deriv t (by linarith)).deriv, ← hg'1]
      exact hg'_mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) ht_ge
    rw [← hg1]
    exact hmono le_rfl h1x h1x
  · push Not at h1x
    have hanti : AntitoneOn g (Set.Ioc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
        (fun t ht => (hg_deriv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht_ioc := interior_subset ht
      rw [(hg_deriv t ht_ioc.1).deriv, ← hg'1]
      exact hg'_mono ht_ioc.1 (by norm_num) ht_ioc.2
    rw [← hg1]
    exact hanti ⟨hx_pos, le_of_lt h1x⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt h1x)

private lemma t10_discrete_pinsker (m : ℕ) (p q : Fin m → ℝ)
    (hpq : ∀ i : Fin m, 0 ≤ p i ∧ 0 < q i)
    (hp1 : ∑ i : Fin m, p i = 1) (hq1 : ∑ i : Fin m, q i = 1) :
    (∑ i : Fin m, |p i - q i|) ^ 2 ≤
      2 * ∑ i : Fin m, p i * Real.log (p i / q i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin m => |p i - q i| / Real.sqrt (2 * p i + 4 * q i))
    (fun i : Fin m => Real.sqrt (2 * p i + 4 * q i))
  have hlhs_eq : ∑ i : Fin m, (|p i - q i| / Real.sqrt (2 * p i + 4 * q i)) * Real.sqrt (2 * p i + 4 * q i) =
      ∑ i : Fin m, |p i - q i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 0 < Real.sqrt (2 * p i + 4 * q i) :=
      Real.sqrt_pos.mpr (by linarith [(hpq i).1, (hpq i).2])
    exact div_mul_cancel₀ _ (ne_of_gt hpos)
  rw [hlhs_eq] at hcs
  have hsum_w : ∑ i : Fin m, Real.sqrt (2 * p i + 4 * q i) ^ 2 = 6 := by
    have h1 : ∑ i : Fin m, Real.sqrt (2 * p i + 4 * q i) ^ 2 = ∑ i : Fin m, (2 * p i + 4 * q i) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by linarith [(hpq i).1, (hpq i).2])
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]
    ring
  rw [hsum_w] at hcs
  have hterm_le : ∀ i : Fin m,
      6 * (|p i - q i| / Real.sqrt (2 * p i + 4 * q i)) ^ 2 ≤
        2 * (p i * Real.log (p i / q i) - p i + q i) := by
    intro i
    have hp_nn : 0 ≤ p i := (hpq i).1
    have hq_pos : 0 < q i := (hpq i).2
    have hsc := t10_pinsker_scalar (div_nonneg hp_nn (le_of_lt hq_pos))
    have hmul := mul_le_mul_of_nonneg_left hsc (by linarith : 0 ≤ 2 * q i)
    have hrhs_eq : 2 * q i * (p i / q i * Real.log (p i / q i) - p i / q i + 1) =
        2 * (p i * Real.log (p i / q i) - p i + q i) := by
      field_simp [ne_of_gt hq_pos]
    have hlhs_eq2 : 2 * q i * (3 * (p i / q i - 1) ^ 2 / (2 * (p i / q i) + 4)) =
        6 * (|p i - q i| / Real.sqrt (2 * p i + 4 * q i)) ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt (by linarith)]
      have hden : 2 * p i + 4 * q i ≠ 0 := by linarith
      field_simp [ne_of_gt hq_pos, hden]
      ring
    linarith
  have hsum_le : (∑ i : Fin m, (|p i - q i| / Real.sqrt (2 * p i + 4 * q i)) ^ 2) * 6 ≤
      2 * ∑ i : Fin m, p i * Real.log (p i / q i) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm_le i
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : ∑ i : Fin m, (p i * Real.log (p i / q i) - p i + q i) =
        ∑ i : Fin m, p i * Real.log (p i / q i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1]; ring
    rw [h2] at h1
    linarith
  exact le_trans hcs hsum_le

private lemma t10_pow_le_factorial_mul_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ (Nat.factorial k : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx k
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rwa [div_le_iff₀ hf, mul_comm] at h

private lemma t10_lower_rate_balancing (s : ℕ) (C₁ ϑ : ℝ)
    (_hs : 1 ≤ s) (hC₁ : 0 < C₁) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C_lo c_lo : ℝ, ∃ n₀ : ℕ, 0 < C_lo ∧ 0 < c_lo ∧ 3 ≤ n₀ ∧
      ∀ (J n : ℕ), 1 ≤ J → n₀ ≤ n →
        let N_noise : ℕ := Nat.ceil (C_lo * Real.log (n : ℝ))
        let N : ℕ := min J N_noise
        1 ≤ N ∧
        C₁ * (n : ℝ) * ϑ ^ (2 * N_noise) ≤ 1 / 8 ∧
        c_lo * losStarRate s J n ≤ (N : ℝ) ^ (-(s : ℤ)) := by
  have hlogϑ_pos : 0 < Real.log (1 / ϑ) := Real.log_pos ((one_lt_div hϑ0).mpr hϑ1)
  set C_lo : ℝ := 1 / Real.log (1 / ϑ)
  have hC_lo_pos : 0 < C_lo := by positivity
  set M_fac : ℝ := max 1 (C_lo + 1)
  have hM_fac_pos : 0 < M_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c_lo : ℝ := (M_fac ^ s)⁻¹
  have hc_lo_pos : 0 < c_lo := by positivity
  set n₀ : ℕ := max 3 (Nat.ceil (8 * C₁))
  refine ⟨C_lo, c_lo, n₀, hC_lo_pos, hc_lo_pos, le_max_left _ _, fun J n hJ hn => ?_⟩
  dsimp only
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h1 : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num))
      (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ))
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hCL_pos : 0 < C_lo * Real.log (n : ℝ) := mul_pos hC_lo_pos (by linarith)
  set N_noise : ℕ := Nat.ceil (C_lo * Real.log (n : ℝ))
  set N : ℕ := min J N_noise
  have hNn_ge1 : 1 ≤ N_noise := Nat.ceil_pos.mpr hCL_pos
  have hN_ge1 : 1 ≤ N := le_min hJ hNn_ge1
  have hkl : C₁ * (n : ℝ) * ϑ ^ (2 * N_noise) ≤ 1 / 8 := by
    have hNn_ge : C_lo * Real.log (n : ℝ) ≤ (N_noise : ℝ) := Nat.le_ceil _
    have hϑ_eq : ϑ ^ (2 * N_noise) = Real.exp (-(((2 * N_noise : ℕ) : ℝ) * Real.log (1 / ϑ))) := by
      have h1 : -(((2 * N_noise : ℕ) : ℝ) * Real.log (1 / ϑ)) = ((2 * N_noise : ℕ) : ℝ) * Real.log ϑ := by
        rw [one_div, Real.log_inv]; ring
      rw [h1, Real.exp_nat_mul, Real.exp_log hϑ0]
    have hexp_le : ϑ ^ (2 * N_noise) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      rw [hϑ_eq]
      have h1 : 2 * Real.log (n : ℝ) ≤ ((2 * N_noise : ℕ) : ℝ) * Real.log (1 / ϑ) := by
        push_cast
        have := mul_le_mul_of_nonneg_right hNn_ge (le_of_lt hlogϑ_pos)
        have hcancel : C_lo * Real.log (n : ℝ) * Real.log (1 / ϑ) = Real.log (n : ℝ) := by
          dsimp only [C_lo]; field_simp [ne_of_gt hlogϑ_pos]
        linarith
      have h2 : Real.exp (-(((2 * N_noise : ℕ) : ℝ) * Real.log (1 / ϑ))) ≤ Real.exp (-(2 * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      linarith
    have hn_ge_8C1 : 8 * C₁ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 3 _) hn)
    calc C₁ * (n : ℝ) * ϑ ^ (2 * N_noise)
        ≤ C₁ * (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = C₁ / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  have hrate : c_lo * losStarRate s J n ≤ (N : ℝ) ^ (-(s : ℤ)) := by
    have hN_le : (N : ℝ) ≤ M_fac * min (J : ℝ) (Real.log (n : ℝ)) := by
      have hNn_le : (N_noise : ℝ) ≤ (C_lo + 1) * Real.log (n : ℝ) := by
        have hlt := Nat.ceil_lt_add_one (le_of_lt hCL_pos)
        nlinarith
      have h1 : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast min_le_left J N_noise
      have h2 : (N : ℝ) ≤ (N_noise : ℝ) := by exact_mod_cast min_le_right J N_noise
      have hM1 : 1 ≤ M_fac := le_max_left _ _
      have hM2 : C_lo + 1 ≤ M_fac := le_max_right _ _
      rcases le_total (J : ℝ) (Real.log (n : ℝ)) with hJL | hLJ
      · rw [min_eq_left hJL]
        have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith
      · rw [min_eq_right hLJ]
        nlinarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN_ge1
    have hmin_pos : 0 < min (J : ℝ) (Real.log (n : ℝ)) :=
      lt_min (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hJ) (by linarith)
    unfold losStarRate
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hpow : (N : ℝ) ^ s ≤ M_fac ^ s * (min (J : ℝ) (Real.log (n : ℝ))) ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_of_lt hN_pos) hN_le s
    have hinv := inv_anti₀ (pow_pos hN_pos s) hpow
    rw [mul_inv] at hinv
    exact hinv
  exact ⟨hN_ge1, hkl, hrate⟩

private lemma t10_upper_rate_balancing (s : ℕ) (C₁ C₂ c₂ ρ ρ₀ : ℝ)
    (_hs : 1 ≤ s) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hρ : 1 < ρ) (hρ₀ : ρ < ρ₀) :
    ∃ c₀ C_up : ℝ, ∃ n₀ : ℕ, 0 < c₀ ∧ 0 < C_up ∧ 3 ≤ n₀ ∧
      ∀ (J n : ℕ), 1 ≤ J → n₀ ≤ n →
        let N : ℕ := min J (max 1 (Nat.floor (c₀ * Real.log (n : ℝ))))
        1 ≤ N ∧
        C₁ * (N : ℝ) ^ (-(s : ℤ)) +
          C₂ * ((N : ℝ) ^ 2 * ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) + (ρ / ρ₀) ^ N +
            (N : ℝ) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ)))) ≤
          C_up * losStarRate s J n := by
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ
  have hρ_pos : 0 < ρ := by linarith
  have hρ₀_pos : 0 < ρ₀ := by linarith
  have hα_pos : 0 < Real.log (ρ₀ / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ₀)
  set c₀ : ℝ := min (1 / (8 * Real.log ρ)) 1
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) zero_lt_one
  set K_dec : ℝ := (Nat.factorial s : ℝ) / (Real.log (ρ₀ / ρ)) ^ s
  have hK_dec_nn : 0 ≤ K_dec := by positivity
  set K_noise : ℝ := (8 * c₀) ^ (s + 2) * (Nat.factorial (s + 2) : ℝ)
  have hK_noise_nn : 0 ≤ K_noise := by positivity
  set K_hoeff : ℝ := (32 / c₂) ^ (s + 1) * (Nat.factorial (s + 1) : ℝ)
  have hK_hoeff_nn : 0 ≤ K_hoeff := by positivity
  have hKsum_nn : 0 ≤ C₁ + C₂ * (K_noise + K_dec + K_hoeff) :=
    add_nonneg (le_of_lt hC₁) (mul_nonneg (le_of_lt hC₂) (add_nonneg (add_nonneg hK_noise_nn hK_dec_nn) hK_hoeff_nn))
  set C_scale : ℝ := (2 / c₀) ^ s
  set C_up : ℝ := (C₁ + C₂ * (K_noise + K_dec + K_hoeff)) * C_scale
  have hC_up_pos : 0 < C_up := mul_pos (by linarith [mul_nonneg (le_of_lt hC₂) (add_nonneg (add_nonneg hK_noise_nn hK_dec_nn) hK_hoeff_nn)]) (by positivity)
  set n₀ : ℕ := max 16 (Nat.ceil (Real.exp (2 / c₀)))
  refine ⟨c₀, C_up, n₀, hc₀_pos, hC_up_pos, le_trans (by norm_num) (le_max_left 16 _), fun J n hJ hn => ?_⟩
  dsimp only
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : 2 / c₀ ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (2 / c₀) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 16 _) hn)
    have := Real.log_le_log (Real.exp_pos (2 / c₀)) h1
    rwa [Real.log_exp] at this
  have hcL_ge2 : 2 ≤ c₀ * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlogn_ge (le_of_lt hc₀_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc₀_pos)] at this
  set N_fl : ℕ := Nat.floor (c₀ * Real.log (n : ℝ))
  set N : ℕ := min J (max 1 N_fl)
  have hN_ge1 : 1 ≤ N := le_min hJ (le_max_left 1 N_fl)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN_ge1
  have hNfl_ge2 : 2 ≤ N_fl := Nat.le_floor hcL_ge2
  have hmax_eq : max 1 N_fl = N_fl := max_eq_right (by omega)
  have hN_le_cL : (N : ℝ) ≤ c₀ * Real.log (n : ℝ) := by
    have h1 : N ≤ N_fl := by rw [← hmax_eq]; exact min_le_right _ _
    have h2 : (N_fl : ℝ) ≤ c₀ * Real.log (n : ℝ) := Nat.floor_le (by linarith)
    exact le_trans (by exact_mod_cast h1) h2
  have hdec : (ρ / ρ₀) ^ N ≤ K_dec * (N : ℝ) ^ (-(s : ℤ)) := by
    have hfac := t10_pow_le_factorial_mul_exp s (x := Real.log (ρ₀ / ρ) * (N : ℝ)) (by positivity)
    rw [mul_pow, mul_comm (Real.log (ρ₀ / ρ)) (N : ℝ), Real.exp_nat_mul,
      Real.exp_log (div_pos hρ₀_pos hρ_pos)] at hfac
    have hinv_eq : (ρ / ρ₀) ^ N = ((ρ₀ / ρ) ^ N)⁻¹ := by rw [← inv_pow, inv_div]
    rw [hinv_eq, zpow_neg, zpow_natCast]
    have hpos_pow : 0 < (ρ₀ / ρ) ^ N := pow_pos (div_pos hρ₀_pos hρ_pos) N
    have hpos_den : 0 < (Real.log (ρ₀ / ρ)) ^ s * (N : ℝ) ^ s := by positivity
    have hdiv : ((ρ₀ / ρ) ^ N)⁻¹ ≤ (Nat.factorial s : ℝ) / ((Real.log (ρ₀ / ρ)) ^ s * (N : ℝ) ^ s) := by
      rw [le_div_iff₀ hpos_den, inv_mul_le_iff₀ hpos_pow]; linarith
    refine le_trans hdiv (le_of_eq ?_)
    dsimp only [K_dec]; ring
  have hnoise : (N : ℝ) ^ 2 * ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ K_noise * (N : ℝ) ^ (-(s : ℤ)) := by
    have hρN : ρ ^ N ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : (N : ℝ) * Real.log ρ ≤ (1 / 8 : ℝ) * Real.log (n : ℝ) := by
        have hc1 : c₀ ≤ 1 / (8 * Real.log ρ) := min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_right hN_le_cL (le_of_lt hlogρ_pos)
        have hc2 : c₀ * Real.log ρ ≤ 1 / 8 := by
          calc c₀ * Real.log ρ ≤ (1 / (8 * Real.log ρ)) * Real.log ρ :=
                mul_le_mul_of_nonneg_right hc1 (le_of_lt hlogρ_pos)
            _ = 1 / 8 := by field_simp [ne_of_gt hlogρ_pos]
        have hL_nn : 0 ≤ Real.log (n : ℝ) := le_of_lt (lt_of_lt_of_le (div_pos (by norm_num) hc₀_pos) hlogn_ge)
        nlinarith
      have h2 : ρ ^ N = Real.exp ((N : ℝ) * Real.log ρ) := by
        rw [Real.exp_nat_mul, Real.exp_log hρ_pos]
      have h3 : Real.exp ((1 / 8 : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      rw [h2, ← h3]
      exact Real.exp_le_exp.mpr h1
    have hprod_n : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = Real.exp (-(Real.log (n : ℝ) / 8)) := by
      rw [← Real.rpow_add hn_pos, show (1 / 8 : ℝ) + -(1 / 4 : ℝ) = -(1 / 8 : ℝ) by norm_num,
        Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hc₀_pos) hlogn_ge
    have hfac := t10_pow_le_factorial_mul_exp (s + 2) (x := Real.log (n : ℝ) / 8) (by positivity)
    have hL_pow : (c₀ * Real.log (n : ℝ)) ^ (s + 2) * Real.exp (-(Real.log (n : ℝ) / 8)) ≤ K_noise := by
      have h1 : (c₀ * Real.log (n : ℝ)) ^ (s + 2) = (8 * c₀) ^ (s + 2) * (Real.log (n : ℝ) / 8) ^ (s + 2) := by
        rw [← mul_pow]; congr 1; ring
      rw [h1, mul_assoc]
      have h2 : (Real.log (n : ℝ) / 8) ^ (s + 2) * Real.exp (-(Real.log (n : ℝ) / 8)) ≤
          (Nat.factorial (s + 2) : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg (-(Real.log (n : ℝ) / 8)))
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
        exact h3
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hN_pow : (N : ℝ) ^ (s + 2) * (ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ))) ≤ K_noise := by
      have h1 : (N : ℝ) ^ (s + 2) ≤ (c₀ * Real.log (n : ℝ)) ^ (s + 2) :=
        pow_le_pow_left₀ (le_of_lt hN_pos) hN_le_cL (s + 2)
      have h2 : ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-(Real.log (n : ℝ) / 8)) := by
        rw [← hprod_n]
        exact mul_le_mul_of_nonneg_right hρN (Real.rpow_nonneg (le_of_lt hn_pos) _)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) hL_pow
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hN_pos s)]
    have hrew : (N : ℝ) ^ 2 * ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ s =
        (N : ℝ) ^ (s + 2) * (ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
      rw [pow_add]; ring
    linarith
  have hhoeff : (N : ℝ) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ))) ≤
      K_hoeff * (N : ℝ) ^ (-(s : ℤ)) := by
    have hq_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hlog_le_4q : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hq_pos]
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hN_le_4q : (N : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hc1 : c₀ ≤ 1 := min_le_right _ _
      have hL_nn : 0 ≤ Real.log (n : ℝ) := le_of_lt (lt_of_lt_of_le (div_pos (by norm_num) hc₀_pos) hlogn_ge)
      exact le_trans hN_le_cL (le_trans (mul_le_of_le_one_left hL_nn hc1) hlog_le_4q)
    have hq_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith only [h1, h2]
    have hq4 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
    have hq2 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
    have h2N_le_n : 2 * (N : ℝ) ≤ (n : ℝ) := by
      have hq3_ge8 : (8 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq_ge2 3
        linarith only [this]
      have h1 : 8 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
        calc 8 * (n : ℝ) ^ (1 / 4 : ℝ)
            ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 * (n : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hq3_ge8 (le_of_lt hq_pos)
          _ = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
      linarith only [hN_le_4q, h1, hq4]
    have hdiv_ge : (n : ℝ) / (2 * (N : ℝ)) ≤ ((n / N : ℕ) : ℝ) := by
      have hnat : n < N * (n / N) + N := by
        have := Nat.div_add_mod n N
        have hmod : n % N < N := Nat.mod_lt n (by omega)
        omega
      have hreal : (n : ℝ) < (N : ℝ) * ((n / N : ℕ) : ℝ) + (N : ℝ) := by exact_mod_cast hnat
      have hsub : (n : ℝ) / (N : ℝ) - 1 ≤ ((n / N : ℕ) : ℝ) := by
        have hdiv1 : ((n : ℝ) - (N : ℝ)) / (N : ℝ) ≤ ((n / N : ℕ) : ℝ) :=
          (div_le_iff₀' hN_pos).mpr (by linarith only [hreal])
        have hrew : ((n : ℝ) - (N : ℝ)) / (N : ℝ) = (n : ℝ) / (N : ℝ) - 1 := by
          field_simp [ne_of_gt hN_pos]
        linarith only [hdiv1, hrew]
      have hhalf : (n : ℝ) / (2 * (N : ℝ)) ≤ (n : ℝ) / (N : ℝ) - 1 := by
        have h1 : 1 ≤ (n : ℝ) / (2 * (N : ℝ)) := (one_le_div (by positivity)).mpr h2N_le_n
        have hrew : (n : ℝ) / (N : ℝ) = 2 * ((n : ℝ) / (2 * (N : ℝ))) := by ring
        linarith only [h1, hrew]
      exact le_trans hhalf hsub
    have hexp_arg : (c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
      have h1 : (n : ℝ) ^ (1 / 4 : ℝ) / 8 ≤ ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr hn_pos)]
        have h2 : (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
          rw [← hq2]; ring
        have h3 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 / 8 ≤ (n : ℝ) / (2 * (N : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          calc ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 * (2 * (N : ℝ))
              ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 * (8 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith only [hN_le_4q]) (pow_nonneg (le_of_lt hq_pos) 3)
            _ = 8 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
            _ = (n : ℝ) * 8 := by rw [hq4]; ring
        linarith only [h2, h3, hdiv_ge]
      calc (c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ)
          = c₂ * ((n : ℝ) ^ (1 / 4 : ℝ) / 8) := by ring
        _ ≤ c₂ * (((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hc₂)
        _ = c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by ring
    have hfac := t10_pow_le_factorial_mul_exp (s + 1) (x := (c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) (by positivity)
    have hN_pow : (N : ℝ) ^ (s + 1) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ))) ≤ K_hoeff := by
      have h1 : (N : ℝ) ^ (s + 1) ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (s + 1) :=
        pow_le_pow_left₀ (le_of_lt hN_pos) hN_le_4q (s + 1)
      have h2 : Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ))) ≤
          Real.exp (-((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (s + 1) =
          (32 / c₂) ^ (s + 1) * ((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (s + 1) := by
        rw [← mul_pow]; congr 1; field_simp [ne_of_gt hc₂]; ring
      have h4 : ((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (s + 1) *
          Real.exp (-((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ))) ≤ (Nat.factorial (s + 1) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg (-((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ))))
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
        exact this
      calc (N : ℝ) ^ (s + 1) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ)))
          ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (s + 1) * Real.exp (-((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ))) :=
            mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
        _ = (32 / c₂) ^ (s + 1) * (((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (s + 1) *
              Real.exp (-((c₂ / 8) * (n : ℝ) ^ (1 / 4 : ℝ)))) := by rw [h3]; ring
        _ ≤ K_hoeff := mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hN_pos s)]
    have hrew : (N : ℝ) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ))) * (N : ℝ) ^ s =
        (N : ℝ) ^ (s + 1) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ))) := by
      rw [pow_succ]; ring
    linarith
  have hN_vs_min : (N : ℝ) ^ (-(s : ℤ)) ≤ C_scale * losStarRate s J n := by
    have hNfl_ge : (c₀ / 2) * Real.log (n : ℝ) ≤ (N_fl : ℝ) := by
      have hlt := Nat.lt_floor_add_one (c₀ * Real.log (n : ℝ))
      linarith
    have hN_ge : (c₀ / 2) * min (J : ℝ) (Real.log (n : ℝ)) ≤ (N : ℝ) := by
      have hc2_le1 : c₀ / 2 ≤ 1 := by have : c₀ ≤ 1 := min_le_right _ _; linarith
      dsimp only [N]
      rw [hmax_eq]
      rcases le_total J N_fl with hJN | hNJ
      · rw [min_eq_left hJN]
        have h1 : min (J : ℝ) (Real.log (n : ℝ)) ≤ (J : ℝ) := min_le_left _ _
        have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_of_le_one_left hJ_nn hc2_le1)
      · rw [min_eq_right hNJ]
        have h1 : min (J : ℝ) (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := min_le_right _ _
        exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) hNfl_ge
    have hmin_pos : 0 < min (J : ℝ) (Real.log (n : ℝ)) :=
      lt_min (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hJ)
        (lt_of_lt_of_le (div_pos (by norm_num) hc₀_pos) hlogn_ge)
    unfold losStarRate
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hpow : ((c₀ / 2) * min (J : ℝ) (Real.log (n : ℝ))) ^ s ≤ (N : ℝ) ^ s :=
      pow_le_pow_left₀ (by positivity) hN_ge s
    rw [mul_pow] at hpow
    have hinv := inv_anti₀ (by positivity) hpow
    rw [mul_inv] at hinv
    have hinv_c : ((c₀ / 2) ^ s)⁻¹ = C_scale := by
      dsimp only [C_scale]; rw [← inv_pow, inv_div]
    rw [hinv_c] at hinv
    exact hinv
  have hsum3 : (N : ℝ) ^ 2 * ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) + (ρ / ρ₀) ^ N +
      (N : ℝ) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ))) ≤
      (K_noise + K_dec + K_hoeff) * (N : ℝ) ^ (-(s : ℤ)) := by
    linarith only [hnoise, hdec, hhoeff]
  have hcomb : C₁ * (N : ℝ) ^ (-(s : ℤ)) +
      C₂ * ((N : ℝ) ^ 2 * ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) + (ρ / ρ₀) ^ N +
        (N : ℝ) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ)))) ≤
      (C₁ + C₂ * (K_noise + K_dec + K_hoeff)) * (N : ℝ) ^ (-(s : ℤ)) := by
    have hm := mul_le_mul_of_nonneg_left hsum3 (le_of_lt hC₂)
    linarith only [hm]
  have hfin : (C₁ + C₂ * (K_noise + K_dec + K_hoeff)) * (N : ℝ) ^ (-(s : ℤ)) ≤
      C_up * losStarRate s J n := by
    dsimp only [C_up]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hN_vs_min hKsum_nn
  exact ⟨hN_ge1, le_trans hcomb hfin⟩

/-- Target 10 (Theorem 2 Part 2, Eq. (6)): Exact Bernoulli KL quadratic upper bound
`KL(p ‖ q) ≤ (8/3)(p - q)²` on `[1/4, 3/4]`, discrete Pinsker and Le Cam two-point lower
bounds, and exact finite-star LOS-only minimax rate balancing `Θ(min{J, log n}^(-s))`
including the fixed-`J` floor `Ω(J^(-s))`. -/
theorem t10_los_only_finite_star_minimax_rate :
    (∀ p q : ℝ, 1 / 4 ≤ p → p ≤ 3 / 4 → 1 / 4 ≤ q → q ≤ 3 / 4 →
      0 ≤ bernoulliKL p q ∧ bernoulliKL p q ≤ (8 / 3 : ℝ) * (p - q) ^ 2) ∧
    (∀ (m : ℕ) (p q : Fin m → ℝ),
      (∀ i : Fin m, 0 ≤ p i ∧ 0 < q i) →
      (∑ i : Fin m, p i = 1) → (∑ i : Fin m, q i = 1) →
      (∑ i : Fin m, |p i - q i|) ^ 2 ≤
        2 * ∑ i : Fin m, p i * Real.log (p i / q i)) ∧
    (∀ (R₁ R₂ δ tv : ℝ), 0 ≤ δ → 0 ≤ tv → tv ≤ 1 →
      δ * (1 - tv) ≤ R₁ + R₂ → (δ / 2) * (1 - tv) ≤ max R₁ R₂) ∧
    (∀ (s : ℕ) (C₁ ϑ : ℝ), 1 ≤ s → 0 < C₁ → 0 < ϑ → ϑ < 1 →
      ∃ C_lo c_lo : ℝ, ∃ n₀ : ℕ, 0 < C_lo ∧ 0 < c_lo ∧ 3 ≤ n₀ ∧
        ∀ (J n : ℕ), 1 ≤ J → n₀ ≤ n →
          let N_noise : ℕ := Nat.ceil (C_lo * Real.log (n : ℝ))
          let N : ℕ := min J N_noise
          1 ≤ N ∧
          C₁ * (n : ℝ) * ϑ ^ (2 * N_noise) ≤ 1 / 8 ∧
          c_lo * losStarRate s J n ≤ (N : ℝ) ^ (-(s : ℤ))) ∧
    (∀ (s : ℕ) (C₁ C₂ c₂ ρ ρ₀ : ℝ),
      1 ≤ s → 0 < C₁ → 0 < C₂ → 0 < c₂ → 1 < ρ → ρ < ρ₀ →
      ∃ c₀ C_up : ℝ, ∃ n₀ : ℕ, 0 < c₀ ∧ 0 < C_up ∧ 3 ≤ n₀ ∧
        ∀ (J n : ℕ), 1 ≤ J → n₀ ≤ n →
          let N : ℕ := min J (max 1 (Nat.floor (c₀ * Real.log (n : ℝ))))
          1 ≤ N ∧
          C₁ * (N : ℝ) ^ (-(s : ℤ)) +
            C₂ * ((N : ℝ) ^ 2 * ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) + (ρ / ρ₀) ^ N +
              (N : ℝ) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ)))) ≤
            C_up * losStarRate s J n) :=
  ⟨t10_bernoulli_kl_bounds, t10_discrete_pinsker,
    fun R₁ R₂ δ tv _ _ _ h => by linarith [le_max_left R₁ R₂, le_max_right R₁ R₂],
    t10_lower_rate_balancing, t10_upper_rate_balancing⟩

end GalaxyAstrometry
