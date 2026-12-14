-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators

private lemma t12_log_div_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (n : ℝ) / (n : ℝ) ∧ Real.log (n : ℝ) / (n : ℝ) < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_lt : Real.log (n : ℝ) < (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  exact ⟨div_pos hlog_pos hn_pos, (div_lt_one hn_pos).mpr hlog_lt⟩

private lemma t12_unique_root (s n : ℕ) (θ : ℝ) (hs : 1 ≤ s) (hn : 3 ≤ n)
    (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1) :
    ∃! h : ℝ, 0 < h ∧ h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
  set r : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (t12_log_div_pos hn).1
  let f : ℝ → ℝ := fun x => x ^ ((s : ℝ) + 2) * (θ + x)
  have hf_strict : StrictMonoOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp only [f]
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
    have hs2_pos : 0 < (s : ℝ) + 2 := by positivity
    have hpow : x ^ ((s : ℝ) + 2) < y ^ ((s : ℝ) + 2) := Real.rpow_lt_rpow hx0 hxy hs2_pos
    have h1 : x ^ ((s : ℝ) + 2) * (θ + x) ≤ x ^ ((s : ℝ) + 2) * (θ + y) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0 _)
    have h2 : x ^ ((s : ℝ) + 2) * (θ + y) < y ^ ((s : ℝ) + 2) * (θ + y) :=
      mul_lt_mul_of_pos_right hpow (by linarith)
    exact lt_of_le_of_lt h1 h2
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 + r)) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ ((s : ℝ) + 2)) (Set.Icc 0 (1 + r)) :=
      (Continuous.rpow_const continuous_id fun _ => Or.inr (by positivity)).continuousOn
    exact h1.mul (continuousOn_const.add continuousOn_id)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Real.zero_rpow (by positivity : (s : ℝ) + 2 ≠ 0), zero_mul]
  have hf_hi : r ≤ f (1 + r) := by
    dsimp only [f]
    have h1 : (1 : ℝ) ≤ (1 + r) ^ ((s : ℝ) + 2) := Real.one_le_rpow (by linarith) (by positivity)
    nlinarith
  have hmem : r ∈ Set.Icc (f 0) (f (1 + r)) := ⟨by linarith, hf_hi⟩
  obtain ⟨h, hh_icc, hfh⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1 + r) hf_cont hmem
  have hh_pos : 0 < h := by
    rcases eq_or_lt_of_le hh_icc.1 with rfl | hlt
    · rw [hf0] at hfh; linarith
    · exact hlt
  refine ⟨h, ⟨hh_pos, hfh⟩, fun h' hh' => ?_⟩
  exact hf_strict.injOn (le_of_lt hh'.1) (le_of_lt hh_pos) (hh'.2.trans hfh.symm)

private lemma t12_root_regime_bounds (s n : ℕ) (θ h : ℝ)
    (hs : 1 ≤ s) (hn : 3 ≤ n) (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1) (hh : 0 < h)
    (heq : h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    let r : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    (θ = 0 → h ^ (s : ℝ) = (Real.log (n : ℝ) / (n : ℝ)) ^ ((s : ℝ) / (2 * (s : ℝ) + 6))) ∧
    (0 < θ →
      (1 / 2 : ℝ) * min ((r / θ) ^ (1 / ((s : ℝ) + 2))) (r ^ (1 / ((s : ℝ) + 3))) ≤ h ∧
      h ≤ min ((r / θ) ^ (1 / ((s : ℝ) + 2))) (r ^ (1 / ((s : ℝ) + 3)))) := by
  dsimp only
  set r : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (t12_log_div_pos hn).1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hs
  have hs2_pos : (0 : ℝ) < (s : ℝ) + 2 := by linarith
  have hs3_pos : (0 : ℝ) < (s : ℝ) + 3 := by linarith
  constructor
  · intro hθ
    subst hθ
    rw [zero_add] at heq
    have hpow3 : h ^ ((s : ℝ) + 3) = r := by
      have h1 : h ^ ((s : ℝ) + 2) * h = h ^ ((s : ℝ) + 3) := by
        conv_lhs => rhs; rw [← Real.rpow_one h]
        rw [← Real.rpow_add hh]; congr 1; ring
      linarith
    have hlog_pos := (t12_log_div_pos hn).1
    have hr_rpow : r = (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hh_eq : h = (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * (s : ℝ) + 6)) := by
      have h1 := congrArg (fun x => x ^ (1 / ((s : ℝ) + 3))) hpow3
      rw [← Real.rpow_mul (le_of_lt hh), mul_one_div_cancel (ne_of_gt hs3_pos), Real.rpow_one,
        hr_rpow, ← Real.rpow_mul (le_of_lt hlog_pos)] at h1
      rw [h1]; congr 1; field_simp [ne_of_gt hs3_pos]; ring
    rw [hh_eq, ← Real.rpow_mul (le_of_lt hlog_pos)]
    congr 1; ring
  · intro hθ_pos
    set M : ℝ := min ((r / θ) ^ (1 / ((s : ℝ) + 2))) (r ^ (1 / ((s : ℝ) + 3)))
    have hM_le1 : M ≤ (r / θ) ^ (1 / ((s : ℝ) + 2)) := min_le_left _ _
    have hM_le2 : M ≤ r ^ (1 / ((s : ℝ) + 3)) := min_le_right _ _
    have hM_pos : 0 < M := lt_min (Real.rpow_pos_of_pos (div_pos hr_pos hθ_pos) _)
      (Real.rpow_pos_of_pos hr_pos _)
    have hup1 : h ≤ (r / θ) ^ (1 / ((s : ℝ) + 2)) := by
      have h1 : h ^ ((s : ℝ) + 2) ≤ r / θ := by
        rw [le_div_iff₀ hθ_pos]
        nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 2)]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hh) _) h1 (by positivity : (0 : ℝ) ≤ 1 / ((s : ℝ) + 2))
      rwa [← Real.rpow_mul (le_of_lt hh), mul_one_div_cancel (ne_of_gt hs2_pos), Real.rpow_one] at h2
    have hup2 : h ≤ r ^ (1 / ((s : ℝ) + 3)) := by
      have h1 : h ^ ((s : ℝ) + 3) ≤ r := by
        have hpow3 : h ^ ((s : ℝ) + 3) = h ^ ((s : ℝ) + 2) * h := by
          conv_rhs => rhs; rw [← Real.rpow_one h]
          rw [← Real.rpow_add hh]; congr 1; ring
        nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 2)]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hh) _) h1 (by positivity : (0 : ℝ) ≤ 1 / ((s : ℝ) + 3))
      rwa [← Real.rpow_mul (le_of_lt hh), mul_one_div_cancel (ne_of_gt hs3_pos), Real.rpow_one] at h2
    have hup : h ≤ M := le_min hup1 hup2
    have hlo : (1 / 2 : ℝ) * M ≤ h := by
      by_contra hlt
      push Not at hlt
      have h2h_lt_M : 2 * h < M := by linarith
      rcases le_total θ h with hθh | hhθ
      · have h1 : r ≤ 2 * h ^ ((s : ℝ) + 3) := by
          have hpow3 : h ^ ((s : ℝ) + 3) = h ^ ((s : ℝ) + 2) * h := by
            conv_rhs => rhs; rw [← Real.rpow_one h]
            rw [← Real.rpow_add hh]; congr 1; ring
          nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 2)]
        have h2 : 2 * h ^ ((s : ℝ) + 3) ≤ (2 * h) ^ ((s : ℝ) + 3) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hh)]
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) + 3) := by
            conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (le_of_lt hh) _)
        have h3 : (2 * h) ^ ((s : ℝ) + 3) < M ^ ((s : ℝ) + 3) :=
          Real.rpow_lt_rpow (by positivity) h2h_lt_M hs3_pos
        have h4 : M ^ ((s : ℝ) + 3) ≤ r := by
          have := Real.rpow_le_rpow (le_of_lt hM_pos) hM_le2 (le_of_lt hs3_pos)
          rwa [← Real.rpow_mul (le_of_lt hr_pos), one_div_mul_cancel (ne_of_gt hs3_pos), Real.rpow_one] at this
        linarith
      · have h1 : r ≤ 2 * θ * h ^ ((s : ℝ) + 2) := by
          nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 2)]
        have h2 : 2 * h ^ ((s : ℝ) + 2) ≤ (2 * h) ^ ((s : ℝ) + 2) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hh)]
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) + 2) := by
            conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (le_of_lt hh) _)
        have h3 : (2 * h) ^ ((s : ℝ) + 2) < M ^ ((s : ℝ) + 2) :=
          Real.rpow_lt_rpow (by positivity) h2h_lt_M hs2_pos
        have h4 : M ^ ((s : ℝ) + 2) ≤ r / θ := by
          have := Real.rpow_le_rpow (le_of_lt hM_pos) hM_le1 (le_of_lt hs2_pos)
          rwa [← Real.rpow_mul (le_of_lt (div_pos hr_pos hθ_pos)),
            one_div_mul_cancel (ne_of_gt hs2_pos), Real.rpow_one] at this
        have h5 : θ * M ^ ((s : ℝ) + 2) ≤ r := by
          have := mul_le_mul_of_nonneg_left h4 (le_of_lt hθ_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hθ_pos)] at this
        have h6 : θ * (2 * h) ^ ((s : ℝ) + 2) < θ * M ^ ((s : ℝ) + 2) :=
          mul_lt_mul_of_pos_left h3 hθ_pos
        nlinarith
    exact ⟨hlo, hup⟩

private lemma t12_median_of_means_chernoff (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) :
    ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1),
      (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k) ≤
      (Real.sqrt 3 / 2) ^ (2 * m + 1) := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_ge : ∀ k ∈ Finset.Icc (m + 1) (2 * m + 1),
      (Real.sqrt 3) ^ (2 * m + 1) ≤ (3 : ℝ) ^ k := by
    intro k hk
    have hkm : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h2k : 2 * m + 1 ≤ 2 * k := by omega
    have hsq : (Real.sqrt 3) ^ (2 * k) = (3 : ℝ) ^ k := by
      rw [pow_mul, Real.sq_sqrt (by norm_num)]
    rw [← hsq]
    exact pow_le_pow_right₀ (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]) h2k
  have hmul_sum : (Real.sqrt 3) ^ (2 * m + 1) *
      ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1),
        (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k) ≤
      (3 * p + (1 - p)) ^ (2 * m + 1) := by
    rw [Finset.mul_sum]
    have hstep1 : ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1),
        (Real.sqrt 3) ^ (2 * m + 1) *
          ((Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k)) ≤
        ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1),
          (3 * p) ^ k * (1 - p) ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hterm_nn : 0 ≤ (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k) := by
        have h1p : 0 ≤ 1 - p := by linarith
        positivity
      calc (Real.sqrt 3) ^ (2 * m + 1) * ((Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k))
          ≤ (3 : ℝ) ^ k * ((Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k)) :=
            mul_le_mul_of_nonneg_right (h3_ge k hk) hterm_nn
        _ = (3 * p) ^ k * (1 - p) ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℝ) := by
            rw [mul_pow]; ring
    have hsub : Finset.Icc (m + 1) (2 * m + 1) ⊆ Finset.range (2 * m + 2) := by
      intro k hk; rw [Finset.mem_range]; rw [Finset.mem_Icc] at hk; omega
    have hstep2 : ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1),
        (3 * p) ^ k * (1 - p) ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℝ) ≤
        ∑ k ∈ Finset.range (2 * m + 2),
          (3 * p) ^ k * (1 - p) ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
        have h1p : 0 ≤ 1 - p := by linarith
        positivity
    rw [← add_pow (3 * p) (1 - p) (2 * m + 1)] at hstep2
    exact le_trans hstep1 hstep2
  have hle_rhs : (3 * p + (1 - p)) ^ (2 * m + 1) ≤ (3 / 2 : ℝ) ^ (2 * m + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (2 * m + 1)
  have hdiv := (le_div_iff₀' (pow_pos hsqrt3_pos (2 * m + 1))).mpr (le_trans hmul_sum hle_rhs)
  refine le_trans hdiv (le_of_eq ?_)
  rw [← div_pow]
  congr 1
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [ne_of_gt hsqrt3_pos]
  linarith

private lemma t12_variance_truncation_balancing (s n : ℕ) (θ h : ℝ)
    (_hs : 1 ≤ s) (_hn : 3 ≤ n) (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1) (hh0 : 0 < h) (hh2 : h ≤ 1 / 2)
    (heq : h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :
    let L : ℝ := (θ + h)⁻¹
    let p₀ : ℝ := h ^ ((s : ℝ) + 3 / 2) / L
    p₀ * (L * h ^ (-(3 / 2 : ℝ))) = h ^ (s : ℝ) ∧
    L * h ^ (-2 : ℤ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = h ^ (s : ℝ) ∧
    h ^ (-3 : ℤ) * Real.log (1 / p₀) ≤ ((s : ℝ) + 5 / 2) * h ^ (-4 : ℤ) := by
  dsimp only
  have hθh_pos : 0 < θ + h := by linarith
  have hL_pos : 0 < (θ + h)⁻¹ := inv_pos.mpr hθh_pos
  have hp₀_eq : h ^ ((s : ℝ) + 3 / 2) / (θ + h)⁻¹ = h ^ ((s : ℝ) + 3 / 2) * (θ + h) := by
    rw [div_inv_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp₀_eq]
    calc h ^ ((s : ℝ) + 3 / 2) * (θ + h) * ((θ + h)⁻¹ * h ^ (-(3 / 2 : ℝ)))
        = (h ^ ((s : ℝ) + 3 / 2) * h ^ (-(3 / 2 : ℝ))) * ((θ + h) * (θ + h)⁻¹) := by ring
      _ = h ^ (s : ℝ) * 1 := by
          rw [← Real.rpow_add hh0, add_neg_cancel_right, mul_inv_cancel₀ (ne_of_gt hθh_pos)]
      _ = h ^ (s : ℝ) := mul_one _
  · rw [← heq]
    have h2 : h ^ (-2 : ℤ) = h ^ (-(2 : ℝ)) := by norm_cast
    rw [h2]
    calc (θ + h)⁻¹ * h ^ (-(2 : ℝ)) * (h ^ ((s : ℝ) + 2) * (θ + h))
        = (h ^ (-(2 : ℝ)) * h ^ ((s : ℝ) + 2)) * ((θ + h)⁻¹ * (θ + h)) := by ring
      _ = h ^ (s : ℝ) * 1 := by
          rw [← Real.rpow_add hh0, show -(2 : ℝ) + ((s : ℝ) + 2) = (s : ℝ) by ring,
            inv_mul_cancel₀ (ne_of_gt hθh_pos)]
      _ = h ^ (s : ℝ) := mul_one _
  · rw [hp₀_eq]
    have hp₀_ge : h ^ ((s : ℝ) + 5 / 2) ≤ h ^ ((s : ℝ) + 3 / 2) * (θ + h) := by
      have h1 : h ^ ((s : ℝ) + 5 / 2) = h ^ ((s : ℝ) + 3 / 2) * h := by
        conv_rhs => rhs; rw [← Real.rpow_one h]
        rw [← Real.rpow_add hh0]; congr 1; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (le_of_lt hh0) _)
    have hinv_le : 1 / (h ^ ((s : ℝ) + 3 / 2) * (θ + h)) ≤ (1 / h) ^ ((s : ℝ) + 5 / 2) := by
      have h1 : 1 / (h ^ ((s : ℝ) + 3 / 2) * (θ + h)) ≤ 1 / h ^ ((s : ℝ) + 5 / 2) :=
        div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hh0 _) hp₀_ge
      have h2 : 1 / h ^ ((s : ℝ) + 5 / 2) = (1 / h) ^ ((s : ℝ) + 5 / 2) := by
        rw [one_div, one_div, Real.inv_rpow (le_of_lt hh0)]
      exact h2 ▸ h1
    have hlog_le : Real.log (1 / (h ^ ((s : ℝ) + 3 / 2) * (θ + h))) ≤ ((s : ℝ) + 5 / 2) * (1 / h) := by
      have h1 := Real.log_le_log (by positivity) hinv_le
      rw [Real.log_rpow (div_pos zero_lt_one hh0)] at h1
      have h2 : Real.log (1 / h) ≤ 1 / h := by linarith [Real.log_le_sub_one_of_pos (div_pos zero_lt_one hh0)]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hlog_le (zpow_nonneg (le_of_lt hh0) (-3 : ℤ))
    have h3 : h ^ (-3 : ℤ) * (1 / h) = h ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_neg, one_div]; norm_cast; field_simp [ne_of_gt hh0]
    calc h ^ (-3 : ℤ) * Real.log (1 / (h ^ ((s : ℝ) + 3 / 2) * (θ + h)))
        ≤ h ^ (-3 : ℤ) * (((s : ℝ) + 5 / 2) * (1 / h)) := hmul
      _ = ((s : ℝ) + 5 / 2) * (h ^ (-3 : ℤ) * (1 / h)) := by ring
      _ = ((s : ℝ) + 5 / 2) * h ^ (-4 : ℤ) := by rw [h3]

private lemma t12_pure2d_identities (s n : ℕ) (hs : 1 ≤ s) (hn : 3 ≤ n) :
    let h2d : ℝ := (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * (s : ℝ) + 4))
    h2d ^ (s : ℝ) = (Real.log (n : ℝ) / (n : ℝ)) ^ ((s : ℝ) / (2 * (s : ℝ) + 4)) ∧
    h2d ^ (-2 : ℤ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = h2d ^ (s : ℝ) ∧
    h2d ^ (-3 : ℤ) ≤ h2d ^ (-4 : ℤ) := by
  dsimp only
  set q : ℝ := Real.log (n : ℝ) / (n : ℝ)
  have hq := t12_log_div_pos hn
  have hden : 2 * (s : ℝ) + 4 ≠ 0 := by positivity
  set h2d : ℝ := q ^ (1 / (2 * (s : ℝ) + 4))
  have hh2d_pos : 0 < h2d := Real.rpow_pos_of_pos hq.1 _
  have hh2d_le1 : h2d ≤ 1 := Real.rpow_le_one (le_of_lt hq.1) (le_of_lt hq.2) (by positivity)
  have h1 : h2d ^ (s : ℝ) = q ^ ((s : ℝ) / (2 * (s : ℝ) + 4)) := by
    dsimp only [h2d]
    rw [← Real.rpow_mul (le_of_lt hq.1)]
    congr 1; ring
  have h2 : h2d ^ (-2 : ℤ) * Real.sqrt q = h2d ^ (s : ℝ) := by
    rw [h1, Real.sqrt_eq_rpow]
    have hm2 : h2d ^ (-2 : ℤ) = h2d ^ (-(2 : ℝ)) := by norm_cast
    rw [hm2]
    dsimp only [h2d]
    rw [← Real.rpow_mul (le_of_lt hq.1), ← Real.rpow_add hq.1]
    congr 1
    field_simp [hden]; ring
  have h3 : h2d ^ (-3 : ℤ) ≤ h2d ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_neg]
    norm_cast
    rw [inv_le_inv₀ (pow_pos hh2d_pos 3) (pow_pos hh2d_pos 4)]
    have h4 : h2d ^ 4 = h2d ^ 3 * h2d := by ring
    rw [h4]
    exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hh2d_pos) 3) hh2d_le1
  exact ⟨h1, h2, h3⟩

private lemma t12_fano_packing (s : ℕ) (C' c₁ : ℝ) (hs : 1 ≤ s) (hC' : 0 < C') (hc₁ : 0 < c₁) :
    ∃ α : ℝ, ∃ n₀ : ℕ, 0 < α ∧ 16 ≤ n₀ ∧
      ∀ (n : ℕ) (θ h : ℝ), n₀ ≤ n → 0 ≤ θ → θ ≤ 1 → 0 < h →
        h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) →
        C' * (n : ℝ) * (α ^ 2 * h ^ (2 * (s : ℝ) + 4) * (θ + h) ^ 2) ≤
          (1 / 8 : ℝ) * Real.log (c₁ / h) := by
  have hs3_pos : (0 : ℝ) < 2 * (s : ℝ) + 6 := by positivity
  set α : ℝ := Real.sqrt (1 / (32 * (2 * (s : ℝ) + 6) * C'))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = 1 / (32 * (2 * (s : ℝ) + 6) * C') := Real.sq_sqrt (by positivity)
  set K₀ : ℝ := max 16 (max (Real.exp (4 * (2 * (s : ℝ) + 6) * |Real.log c₁| + 4)) 256)
  set n₀ : ℕ := max 16 (Nat.ceil K₀)
  refine ⟨α, n₀, hα_pos, le_max_left _ _, fun n θ h hn hθ0 hθ1 hh heq => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlhs : C' * (n : ℝ) * (α ^ 2 * h ^ (2 * (s : ℝ) + 4) * (θ + h) ^ 2) =
      (1 / (32 * (2 * (s : ℝ) + 6))) * Real.log (n : ℝ) := by
    have hsq := congrArg (fun x => x ^ 2) heq
    rw [mul_pow, Real.sq_sqrt (le_of_lt (t12_log_div_pos hn3).1)] at hsq
    have hpow2 : (h ^ ((s : ℝ) + 2)) ^ 2 = h ^ (2 * (s : ℝ) + 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hh)]
      congr 1; push_cast; ring
    rw [hpow2] at hsq
    calc C' * (n : ℝ) * (α ^ 2 * h ^ (2 * (s : ℝ) + 4) * (θ + h) ^ 2)
        = C' * α ^ 2 * ((n : ℝ) * (h ^ (2 * (s : ℝ) + 4) * (θ + h) ^ 2)) := by ring
      _ = C' * (1 / (32 * (2 * (s : ℝ) + 6) * C')) * ((n : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) := by
          rw [hα_sq, hsq]
      _ = (1 / (32 * (2 * (s : ℝ) + 6))) * Real.log (n : ℝ) := by
          field_simp [ne_of_gt hC', ne_of_gt hn_pos, ne_of_gt hs3_pos]
  rw [hlhs]
  have hh_le : h ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * (s : ℝ) + 6)) := by
    have h1 : h ^ ((s : ℝ) + 3) ≤ Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      have hpow3 : h ^ ((s : ℝ) + 3) = h ^ ((s : ℝ) + 2) * h := by
        conv_rhs => rhs; rw [← Real.rpow_one h]
        rw [← Real.rpow_add hh]; congr 1; ring
      nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 2)]
    have hs3_ne : (s : ℝ) + 3 ≠ 0 := by positivity
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hh) _) h1
      (by positivity : (0 : ℝ) ≤ 1 / ((s : ℝ) + 3))
    rw [← Real.rpow_mul (le_of_lt hh), mul_one_div_cancel hs3_ne,
      Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt (t12_log_div_pos hn3).1)] at h2
    have hexp_eq : (1 / 2 : ℝ) * (1 / ((s : ℝ) + 3)) = 1 / (2 * (s : ℝ) + 6) := by
      field_simp [hs3_ne, ne_of_gt hs3_pos]; ring
    rwa [hexp_eq] at h2
  have hlog_inv_h : (1 / (2 * (s : ℝ) + 6)) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) ≤
      Real.log (1 / h) := by
    have hinv : (Real.log (n : ℝ) / (n : ℝ)) ^ (-(1 / (2 * (s : ℝ) + 6))) ≤ 1 / h := by
      rw [Real.rpow_neg (le_of_lt (t12_log_div_pos hn3).1), one_div h]
      exact inv_anti₀ hh hh_le
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (t12_log_div_pos hn3).1 _) hinv
    rw [Real.log_rpow (t12_log_div_pos hn3).1, Real.log_div (ne_of_gt hlogn_pos) (ne_of_gt hn_pos)] at h1
    linarith
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 2 := by
    have h1 : Real.log (Real.log (n : ℝ) / 2) ≤ Real.log (n : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div (ne_of_gt hlogn_pos) (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at this
    linarith
  have hlogc1_bd : |Real.log c₁| ≤ Real.log (n : ℝ) / (4 * (2 * (s : ℝ) + 6)) := by
    have hn_ge_exp : Real.exp (4 * (2 * (s : ℝ) + 6) * |Real.log c₁| + 4) ≤ (n : ℝ) := by
      have h1 : Real.exp (4 * (2 * (s : ℝ) + 6) * |Real.log c₁| + 4) ≤ K₀ :=
        le_trans (le_max_left _ _) (le_max_right 16 _)
      exact le_trans h1 (le_trans (Nat.le_ceil K₀) (by exact_mod_cast le_trans (le_max_right 16 _) hn))
    have h2 := Real.log_le_log (Real.exp_pos _) hn_ge_exp
    rw [Real.log_exp] at h2
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog_c1h : Real.log (c₁ / h) = Real.log c₁ + Real.log (1 / h) := by
    rw [Real.log_div (ne_of_gt hc₁) (ne_of_gt hh), one_div, Real.log_inv]; ring
  rw [hlog_c1h]
  have h1 : (1 / (2 * (s : ℝ) + 6)) * (Real.log (n : ℝ) / 2) ≤ Real.log (1 / h) := by
    have := mul_le_mul_of_nonneg_left (show Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) by linarith)
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (s : ℝ) + 6))
    exact le_trans this hlog_inv_h
  have h2 : -(Real.log (n : ℝ) / (4 * (2 * (s : ℝ) + 6))) ≤ Real.log c₁ := by
    linarith [(abs_le.mp hlogc1_bd).1]
  have h3 : Real.log (n : ℝ) / (4 * (2 * (s : ℝ) + 6)) ≤ Real.log c₁ + Real.log (1 / h) := by
    have heq1 : (1 / (2 * (s : ℝ) + 6)) * (Real.log (n : ℝ) / 2) =
        2 * (Real.log (n : ℝ) / (4 * (2 * (s : ℝ) + 6))) := by
      field_simp [ne_of_gt hs3_pos]; ring
    linarith
  have h4 : (1 / (32 * (2 * (s : ℝ) + 6))) * Real.log (n : ℝ) =
      (1 / 8 : ℝ) * (Real.log (n : ℝ) / (4 * (2 * (s : ℝ) + 6))) := by
    field_simp [ne_of_gt hs3_pos]; ring
  linarith

/-- Target 12 (Theorem 5, Eqs. (12)–(13)): Unique positive root of the finite-star orientation
equation `h^(s+2) (θ + h) = √(log n / n)` and pure-2D `(log n / n)^(s/(2s+4))` rate, exact
median-of-means binomial-Chernoff concentration `≤ (√3 / 2)^G`, variance-truncation balancing,
and Fano hypercube-packing lower-bound balancing. -/
theorem t12_finite_star_minimax_orientation_and_pure2d_law :
    (∀ (s n : ℕ) (θ : ℝ), 1 ≤ s → 3 ≤ n → 0 ≤ θ → θ ≤ 1 →
      ∃! h : ℝ, 0 < h ∧ h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ∧
    (∀ (s n : ℕ) (θ h : ℝ), 1 ≤ s → 3 ≤ n → 0 ≤ θ → θ ≤ 1 → 0 < h →
      h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) →
      let r : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      (θ = 0 → h ^ (s : ℝ) = (Real.log (n : ℝ) / (n : ℝ)) ^ ((s : ℝ) / (2 * (s : ℝ) + 6))) ∧
      (0 < θ →
        (1 / 2 : ℝ) * min ((r / θ) ^ (1 / ((s : ℝ) + 2))) (r ^ (1 / ((s : ℝ) + 3))) ≤ h ∧
        h ≤ min ((r / θ) ^ (1 / ((s : ℝ) + 2))) (r ^ (1 / ((s : ℝ) + 3))))) ∧
    (∀ (m : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 / 4 →
      ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1),
        (Nat.choose (2 * m + 1) k : ℝ) * p ^ k * (1 - p) ^ (2 * m + 1 - k) ≤
        (Real.sqrt 3 / 2) ^ (2 * m + 1)) ∧
    (∀ (s n : ℕ) (θ h : ℝ), 1 ≤ s → 3 ≤ n → 0 ≤ θ → θ ≤ 1 → 0 < h → h ≤ 1 / 2 →
      h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) →
      let L : ℝ := (θ + h)⁻¹
      let p₀ : ℝ := h ^ ((s : ℝ) + 3 / 2) / L
      p₀ * (L * h ^ (-(3 / 2 : ℝ))) = h ^ (s : ℝ) ∧
      L * h ^ (-2 : ℤ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = h ^ (s : ℝ) ∧
      h ^ (-3 : ℤ) * Real.log (1 / p₀) ≤ ((s : ℝ) + 5 / 2) * h ^ (-4 : ℤ)) ∧
    (∀ (s n : ℕ), 1 ≤ s → 3 ≤ n →
      let h2d : ℝ := (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / (2 * (s : ℝ) + 4))
      h2d ^ (s : ℝ) = (Real.log (n : ℝ) / (n : ℝ)) ^ ((s : ℝ) / (2 * (s : ℝ) + 4)) ∧
      h2d ^ (-2 : ℤ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = h2d ^ (s : ℝ) ∧
      h2d ^ (-3 : ℤ) ≤ h2d ^ (-4 : ℤ)) ∧
    ((∀ (m : ℕ) (δ klAvg risk : ℝ), 2 ≤ m → 0 ≤ δ → 0 ≤ klAvg →
        δ * (1 - (klAvg + Real.log 2) / Real.log (m : ℝ)) ≤ risk →
        klAvg ≤ (1 / 8 : ℝ) * Real.log (m : ℝ) →
        Real.log 2 ≤ (3 / 8 : ℝ) * Real.log (m : ℝ) →
        (1 / 2 : ℝ) * δ ≤ risk) ∧
      (∀ (s : ℕ) (C' c₁ : ℝ), 1 ≤ s → 0 < C' → 0 < c₁ →
        ∃ α : ℝ, ∃ n₀ : ℕ, 0 < α ∧ 16 ≤ n₀ ∧
          ∀ (n : ℕ) (θ h : ℝ), n₀ ≤ n → 0 ≤ θ → θ ≤ 1 → 0 < h →
            h ^ ((s : ℝ) + 2) * (θ + h) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) →
            C' * (n : ℝ) * (α ^ 2 * h ^ (2 * (s : ℝ) + 4) * (θ + h) ^ 2) ≤
              (1 / 8 : ℝ) * Real.log (c₁ / h))) := by
  refine ⟨t12_unique_root, t12_root_regime_bounds, t12_median_of_means_chernoff,
    t12_variance_truncation_balancing, t12_pure2d_identities, ?_, t12_fano_packing⟩
  intro m δ klAvg risk hm hδ _ hrisk hkl hlog2
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hfrac : (klAvg + Real.log 2) / Real.log (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlogm_pos]; linarith
  have hmul : (1 / 2 : ℝ) * δ ≤ δ * (1 - (klAvg + Real.log 2) / Real.log (m : ℝ)) := by nlinarith
  exact le_trans hmul hrisk

end GalaxyAstrometry
