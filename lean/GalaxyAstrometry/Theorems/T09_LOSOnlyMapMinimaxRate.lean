-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators

private lemma t09_holomorphic_tail_bound (c : ℕ → ℂ) (M r R : ℝ) (N : ℕ) (z : ℂ)
    (hM : 0 < M) (hr0 : 0 ≤ r) (hrR : r < R) (hz : ‖z‖ ≤ r)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ M / R ^ k) :
    ∑' k : ℕ, ‖c (N + k) * z ^ (N + k)‖ ≤ (M / (1 - r / R)) * (r / R) ^ N := by
  have hR_pos : 0 < R := lt_of_le_of_lt hr0 hrR
  have hq_nn : 0 ≤ r / R := div_nonneg hr0 (le_of_lt hR_pos)
  have hq_lt1 : r / R < 1 := (div_lt_one hR_pos).mpr hrR
  have hgeom : Summable (fun k : ℕ => (M * (r / R) ^ N) * (r / R) ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (M * (r / R) ^ N)
  have hterm : ∀ k : ℕ, ‖c (N + k) * z ^ (N + k)‖ ≤ (M * (r / R) ^ N) * (r / R) ^ k := by
    intro k
    rw [norm_mul, norm_pow]
    have h1 : ‖c (N + k)‖ ≤ M / R ^ (N + k) := hc (N + k)
    have h2 : ‖z‖ ^ (N + k) ≤ r ^ (N + k) := pow_le_pow_left₀ (norm_nonneg z) hz (N + k)
    have h3 : ‖c (N + k)‖ * ‖z‖ ^ (N + k) ≤ (M / R ^ (N + k)) * r ^ (N + k) :=
      mul_le_mul h1 h2 (pow_nonneg (norm_nonneg z) _) (div_nonneg (le_of_lt hM) (pow_nonneg (le_of_lt hR_pos) _))
    refine le_trans h3 (le_of_eq ?_)
    rw [div_pow, div_pow, pow_add, pow_add]
    field_simp [ne_of_gt hR_pos]
  have hsum : Summable (fun k : ℕ => ‖c (N + k) * z ^ (N + k)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm hgeom
  calc ∑' k : ℕ, ‖c (N + k) * z ^ (N + k)‖
      ≤ ∑' k : ℕ, (M * (r / R) ^ N) * (r / R) ^ k :=
        Summable.tsum_le_tsum hterm hsum hgeom
    _ = (M * (r / R) ^ N) * ∑' k : ℕ, (r / R) ^ k := tsum_mul_left
    _ = (M * (r / R) ^ N) * (1 - r / R)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nn hq_lt1]
    _ = (M / (1 - r / R)) * (r / R) ^ N := by ring

private lemma t09_two_point_reduction {α β : Type} (dist : α → α → ℝ) (g₁ g₂ : α) (y : β) (δ : ℝ)
    (htri : ∀ x z w : α, dist x z ≤ dist x w + dist w z)
    (hsym : ∀ x z : α, dist x z = dist z x)
    (hsep : 2 * δ ≤ dist g₁ g₂)
    (est : β → α) :
    δ ≤ max (dist (est y) g₁) (dist (est y) g₂) := by
  have h1 : dist g₁ g₂ ≤ dist g₁ (est y) + dist (est y) g₂ := htri g₁ g₂ (est y)
  rw [hsym g₁ (est y)] at h1
  have hm1 : dist (est y) g₁ ≤ max (dist (est y) g₁) (dist (est y) g₂) := le_max_left _ _
  have hm2 : dist (est y) g₂ ≤ max (dist (est y) g₁) (dist (est y) g₂) := le_max_right _ _
  linarith

private lemma t09_pow_le_factorial_mul_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ (Nat.factorial k : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx k
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rwa [div_le_iff₀ hf, mul_comm] at h

private lemma t09_lower_rate_balancing (s : ℕ) (C₁ ϑ : ℝ)
    (_hs : 1 ≤ s) (hC₁ : 0 < C₁) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C_lo c_lo ε₀ : ℝ, 0 < C_lo ∧ 0 < c_lo ∧ 0 < ε₀ ∧
      ∀ (J : ℕ) (ε : ℝ), 1 ≤ J → ε ∈ Set.Ioo 0 ε₀ →
        let N_noise : ℕ := Nat.ceil (C_lo * Real.log (1 / ε))
        let N : ℕ := min J N_noise
        1 ≤ N ∧
        C₁ * ϑ ^ N_noise ≤ ε ∧
        c_lo * losMapRate s J ε ≤ (N : ℝ) ^ (-(s : ℤ)) := by
  have hlogϑ_pos : 0 < Real.log (1 / ϑ) := Real.log_pos ((one_lt_div hϑ0).mpr hϑ1)
  set C_lo : ℝ := 2 / Real.log (1 / ϑ)
  have hC_lo_pos : 0 < C_lo := by positivity
  set M_fac : ℝ := max 1 (C_lo + 1)
  have hM_fac_pos : 0 < M_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c_lo : ℝ := (M_fac ^ s)⁻¹
  have hc_lo_pos : 0 < c_lo := by positivity
  set ε₀ : ℝ := min (Real.exp (-1)) (1 / (C₁ + 1))
  have hε₀_pos : 0 < ε₀ := lt_min (Real.exp_pos _) (by positivity)
  refine ⟨C_lo, c_lo, ε₀, hC_lo_pos, hc_lo_pos, hε₀_pos, fun J ε hJ hε => ?_⟩
  dsimp only
  have hε_pos : 0 < ε := hε.1
  have hε_lt_exp : ε < Real.exp (-1) := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_lt_C1 : ε < 1 / (C₁ + 1) := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hL_gt1 : 1 < Real.log (1 / ε) := by
    have h1 : Real.exp 1 < 1 / ε := by
      rw [lt_div_iff₀ hε_pos]
      have h2 := mul_lt_mul_of_pos_left hε_lt_exp (Real.exp_pos 1)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hCL_pos : 0 < C_lo * Real.log (1 / ε) := mul_pos hC_lo_pos (by linarith)
  set N_noise : ℕ := Nat.ceil (C_lo * Real.log (1 / ε))
  set N : ℕ := min J N_noise
  have hNn_ge1 : 1 ≤ N_noise := Nat.ceil_pos.mpr hCL_pos
  have hN_ge1 : 1 ≤ N := le_min hJ hNn_ge1
  have hpow_le : C₁ * ϑ ^ N_noise ≤ ε := by
    have hNn_ge : C_lo * Real.log (1 / ε) ≤ (N_noise : ℝ) := Nat.le_ceil _
    have hϑ_eq : ϑ ^ N_noise = Real.exp (-((N_noise : ℝ) * Real.log (1 / ϑ))) := by
      have h1 : -((N_noise : ℝ) * Real.log (1 / ϑ)) = (N_noise : ℝ) * Real.log ϑ := by
        rw [one_div, Real.log_inv]; ring
      rw [h1, Real.exp_nat_mul, Real.exp_log hϑ0]
    have hexp_le : ϑ ^ N_noise ≤ ε ^ 2 := by
      rw [hϑ_eq]
      have h1 : 2 * Real.log (1 / ε) ≤ (N_noise : ℝ) * Real.log (1 / ϑ) := by
        have := mul_le_mul_of_nonneg_right hNn_ge (le_of_lt hlogϑ_pos)
        have hcancel : C_lo * Real.log (1 / ε) * Real.log (1 / ϑ) = 2 * Real.log (1 / ε) := by
          dsimp only [C_lo]; field_simp [ne_of_gt hlogϑ_pos]
        linarith
      have h2 : Real.exp (-((N_noise : ℝ) * Real.log (1 / ϑ))) ≤ Real.exp (-(2 * Real.log (1 / ε))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (-(2 * Real.log (1 / ε))) = ε ^ 2 := by
        rw [one_div, Real.log_inv, mul_neg, neg_neg,
          show (2 : ℝ) * Real.log ε = ((2 : ℕ) : ℝ) * Real.log ε by norm_num,
          Real.exp_nat_mul, Real.exp_log hε_pos]
      linarith
    have hC1ε : C₁ * ε ≤ 1 := by
      have : (C₁ + 1) * ε < 1 := (lt_div_iff₀' (by linarith : 0 < C₁ + 1)).mp hε_lt_C1
      nlinarith
    calc C₁ * ϑ ^ N_noise ≤ C₁ * ε ^ 2 := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hC₁)
      _ = (C₁ * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hC1ε (le_of_lt hε_pos)
      _ = ε := one_mul ε
  have hrate : c_lo * losMapRate s J ε ≤ (N : ℝ) ^ (-(s : ℤ)) := by
    have hN_le : (N : ℝ) ≤ M_fac * min (J : ℝ) (Real.log (1 / ε)) := by
      have hNn_le : (N_noise : ℝ) ≤ (C_lo + 1) * Real.log (1 / ε) := by
        have hlt := Nat.ceil_lt_add_one (le_of_lt hCL_pos)
        nlinarith
      have h1 : (N : ℝ) ≤ (J : ℝ) := by exact_mod_cast min_le_left J N_noise
      have h2 : (N : ℝ) ≤ (N_noise : ℝ) := by exact_mod_cast min_le_right J N_noise
      have hM1 : 1 ≤ M_fac := le_max_left _ _
      have hM2 : C_lo + 1 ≤ M_fac := le_max_right _ _
      rcases le_total (J : ℝ) (Real.log (1 / ε)) with hJL | hLJ
      · rw [min_eq_left hJL]
        have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith
      · rw [min_eq_right hLJ]
        nlinarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN_ge1
    have hmin_pos : 0 < min (J : ℝ) (Real.log (1 / ε)) :=
      lt_min (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hJ) (by linarith)
    unfold losMapRate
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hpow : (N : ℝ) ^ s ≤ M_fac ^ s * (min (J : ℝ) (Real.log (1 / ε))) ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_of_lt hN_pos) hN_le s
    have hinv := inv_anti₀ (pow_pos hN_pos s) hpow
    rw [mul_inv] at hinv
    exact hinv
  exact ⟨hN_ge1, hpow_le, hrate⟩

private lemma t09_upper_rate_balancing (s : ℕ) (C₁ C₂ ρ ρ₀ : ℝ)
    (_hs : 1 ≤ s) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hρ : 1 < ρ) (hρ₀ : ρ < ρ₀) :
    ∃ c₀ C_up ε₀ : ℝ, 0 < c₀ ∧ 0 < C_up ∧ 0 < ε₀ ∧
      ∀ (J : ℕ) (ε : ℝ), 1 ≤ J → ε ∈ Set.Ioo 0 ε₀ →
        let N : ℕ := min J (max 1 (Nat.floor (c₀ * Real.log (1 / ε))))
        1 ≤ N ∧
        C₁ * (N : ℝ) ^ (-(s : ℤ)) + C₂ * ((N : ℝ) ^ 2 * ρ ^ N * ε + (ρ / ρ₀) ^ N) ≤
          C_up * losMapRate s J ε := by
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ
  have hρ_pos : 0 < ρ := by linarith
  have hρ₀_pos : 0 < ρ₀ := by linarith
  have hα_pos : 0 < Real.log (ρ₀ / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hρ₀)
  set c₀ : ℝ := min (1 / (2 * Real.log ρ)) 1
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) zero_lt_one
  set K_dec : ℝ := (Nat.factorial s : ℝ) / (Real.log (ρ₀ / ρ)) ^ s
  have hK_dec_nn : 0 ≤ K_dec := by positivity
  set K_noise : ℝ := max ρ ((2 * c₀) ^ (s + 2) * (Nat.factorial (s + 2) : ℝ))
  have hK_noise_nn : 0 ≤ K_noise := le_trans (le_of_lt hρ_pos) (le_max_left _ _)
  set C_scale : ℝ := (2 / c₀) ^ s
  have hC_scale_pos : 0 < C_scale := by positivity
  set C_up : ℝ := (C₁ + C₂ * (K_noise + K_dec)) * C_scale
  have hC_up_pos : 0 < C_up := by positivity
  set ε₀ : ℝ := min (Real.exp (-(2 / c₀))) (1 / ρ)
  have hε₀_pos : 0 < ε₀ := lt_min (Real.exp_pos _) (by positivity)
  refine ⟨c₀, C_up, ε₀, hc₀_pos, hC_up_pos, hε₀_pos, fun J ε hJ hε => ?_⟩
  dsimp only
  have hε_pos : 0 < ε := hε.1
  have hε_lt_exp : ε < Real.exp (-(2 / c₀)) := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_lt_ρ : ε < 1 / ρ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hL_gt : 2 / c₀ < Real.log (1 / ε) := by
    have h1 : Real.exp (2 / c₀) < 1 / ε := by
      rw [lt_div_iff₀ hε_pos]
      have h2 := mul_lt_mul_of_pos_left hε_lt_exp (Real.exp_pos (2 / c₀))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have := Real.log_lt_log (Real.exp_pos (2 / c₀)) h1
    rwa [Real.log_exp] at this
  have hcL_gt2 : 2 < c₀ * Real.log (1 / ε) := by
    have := mul_lt_mul_of_pos_left hL_gt hc₀_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hc₀_pos)] at this
  set N_fl : ℕ := Nat.floor (c₀ * Real.log (1 / ε))
  set N : ℕ := min J (max 1 N_fl)
  have hN_ge1 : 1 ≤ N := le_min hJ (le_max_left 1 N_fl)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN_ge1
  have hNfl_ge2 : 2 ≤ N_fl := Nat.le_floor (le_of_lt hcL_gt2)
  have hmax_eq : max 1 N_fl = N_fl := max_eq_right (by omega)
  have hN_le_cL : (N : ℝ) ≤ c₀ * Real.log (1 / ε) := by
    have h1 : N ≤ N_fl := by rw [← hmax_eq]; exact min_le_right _ _
    have h2 : (N_fl : ℝ) ≤ c₀ * Real.log (1 / ε) := Nat.floor_le (by linarith)
    exact le_trans (by exact_mod_cast h1) h2
  have hdec : (ρ / ρ₀) ^ N ≤ K_dec * (N : ℝ) ^ (-(s : ℤ)) := by
    have hfac := t09_pow_le_factorial_mul_exp s (x := Real.log (ρ₀ / ρ) * (N : ℝ)) (by positivity)
    rw [mul_pow, mul_comm (Real.log (ρ₀ / ρ)) (N : ℝ), Real.exp_nat_mul,
      Real.exp_log (div_pos hρ₀_pos hρ_pos)] at hfac
    have hinv_eq : (ρ / ρ₀) ^ N = ((ρ₀ / ρ) ^ N)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv_eq, zpow_neg, zpow_natCast]
    have hpos_pow : 0 < (ρ₀ / ρ) ^ N := pow_pos (div_pos hρ₀_pos hρ_pos) N
    have hpos_den : 0 < (Real.log (ρ₀ / ρ)) ^ s * (N : ℝ) ^ s := by positivity
    have hdiv : ((ρ₀ / ρ) ^ N)⁻¹ ≤ (Nat.factorial s : ℝ) / ((Real.log (ρ₀ / ρ)) ^ s * (N : ℝ) ^ s) := by
      rw [le_div_iff₀ hpos_den, inv_mul_le_iff₀ hpos_pow]
      linarith
    refine le_trans hdiv (le_of_eq ?_)
    dsimp only [K_dec]; ring
  have hnoise : (N : ℝ) ^ 2 * ρ ^ N * ε ≤ K_noise * (N : ℝ) ^ (-(s : ℤ)) := by
    have hρN : ρ ^ N ≤ ε ^ (-(1 / 2 : ℝ)) := by
      have h1 : (N : ℝ) * Real.log ρ ≤ (1 / 2 : ℝ) * Real.log (1 / ε) := by
        have hc1 : c₀ ≤ 1 / (2 * Real.log ρ) := min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_right hN_le_cL (le_of_lt hlogρ_pos)
        have hc2 : c₀ * Real.log ρ ≤ 1 / 2 := by
          calc c₀ * Real.log ρ ≤ (1 / (2 * Real.log ρ)) * Real.log ρ :=
                mul_le_mul_of_nonneg_right hc1 (le_of_lt hlogρ_pos)
            _ = 1 / 2 := by field_simp [ne_of_gt hlogρ_pos]
        have hL_nn : 0 ≤ Real.log (1 / ε) := le_of_lt (lt_trans (div_pos (by norm_num) hc₀_pos) hL_gt)
        nlinarith
      have h2 : ρ ^ N = Real.exp ((N : ℝ) * Real.log ρ) := by
        rw [Real.exp_nat_mul, Real.exp_log hρ_pos]
      have h3 : Real.exp ((1 / 2 : ℝ) * Real.log (1 / ε)) = ε ^ (-(1 / 2 : ℝ)) := by
        rw [Real.log_div one_ne_zero (ne_of_gt hε_pos), Real.log_one, zero_sub,
          Real.rpow_def_of_pos hε_pos]; congr 1; ring
      rw [h2, ← h3]
      exact Real.exp_le_exp.mpr h1
    have hε_half : ε ^ (-(1 / 2 : ℝ)) * ε = Real.exp (-(Real.log (1 / ε) / 2)) := by
      rw [Real.rpow_def_of_pos hε_pos, Real.log_div one_ne_zero (ne_of_gt hε_pos), Real.log_one, zero_sub]
      calc Real.exp (Real.log ε * -(1 / 2 : ℝ)) * ε
          = Real.exp (Real.log ε * -(1 / 2 : ℝ)) * Real.exp (Real.log ε) := by rw [Real.exp_log hε_pos]
        _ = Real.exp (Real.log ε * -(1 / 2 : ℝ) + Real.log ε) := (Real.exp_add _ _).symm
        _ = Real.exp (-(-Real.log ε / 2)) := by congr 1; ring
    have hL_pos : 0 < Real.log (1 / ε) := lt_trans (div_pos (by norm_num) hc₀_pos) hL_gt
    have hfac := t09_pow_le_factorial_mul_exp (s + 2) (x := Real.log (1 / ε) / 2) (by positivity)
    have hL_pow : (c₀ * Real.log (1 / ε)) ^ (s + 2) * Real.exp (-(Real.log (1 / ε) / 2)) ≤
        (2 * c₀) ^ (s + 2) * (Nat.factorial (s + 2) : ℝ) := by
      have h1 : (c₀ * Real.log (1 / ε)) ^ (s + 2) = (2 * c₀) ^ (s + 2) * (Real.log (1 / ε) / 2) ^ (s + 2) := by
        rw [← mul_pow]; congr 1; ring
      rw [h1, mul_assoc]
      have h2 : (Real.log (1 / ε) / 2) ^ (s + 2) * Real.exp (-(Real.log (1 / ε) / 2)) ≤
          (Nat.factorial (s + 2) : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg (-(Real.log (1 / ε) / 2)))
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
        exact h3
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hN_pow : (N : ℝ) ^ (s + 2) * (ρ ^ N * ε) ≤ K_noise := by
      have h1 : (N : ℝ) ^ (s + 2) ≤ (c₀ * Real.log (1 / ε)) ^ (s + 2) :=
        pow_le_pow_left₀ (le_of_lt hN_pos) hN_le_cL (s + 2)
      have h2 : ρ ^ N * ε ≤ Real.exp (-(Real.log (1 / ε) / 2)) := by
        rw [← hε_half]; exact mul_le_mul_of_nonneg_right hρN (le_of_lt hε_pos)
      have h3 : (N : ℝ) ^ (s + 2) * (ρ ^ N * ε) ≤
          (c₀ * Real.log (1 / ε)) ^ (s + 2) * Real.exp (-(Real.log (1 / ε) / 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      exact le_trans (le_trans h3 hL_pow) (le_max_right _ _)
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hN_pos s)]
    have hrew : (N : ℝ) ^ 2 * ρ ^ N * ε * (N : ℝ) ^ s = (N : ℝ) ^ (s + 2) * (ρ ^ N * ε) := by
      rw [pow_add]; ring
    linarith
  have hN_vs_min : (N : ℝ) ^ (-(s : ℤ)) ≤ C_scale * losMapRate s J ε := by
    have hNfl_ge : (c₀ / 2) * Real.log (1 / ε) ≤ (N_fl : ℝ) := by
      have hlt := Nat.lt_floor_add_one (c₀ * Real.log (1 / ε))
      linarith
    have hN_ge : (c₀ / 2) * min (J : ℝ) (Real.log (1 / ε)) ≤ (N : ℝ) := by
      have hc2_le1 : c₀ / 2 ≤ 1 := by have : c₀ ≤ 1 := min_le_right _ _; linarith
      dsimp only [N]
      rw [hmax_eq]
      rcases le_total J N_fl with hJN | hNJ
      · rw [min_eq_left hJN]
        have h1 : min (J : ℝ) (Real.log (1 / ε)) ≤ (J : ℝ) := min_le_left _ _
        have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith
      · rw [min_eq_right hNJ]
        have h1 : min (J : ℝ) (Real.log (1 / ε)) ≤ Real.log (1 / ε) := min_le_right _ _
        nlinarith
    have hmin_pos : 0 < min (J : ℝ) (Real.log (1 / ε)) :=
      lt_min (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hJ)
        (lt_trans (div_pos (by norm_num) hc₀_pos) hL_gt)
    unfold losMapRate
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have hpow : ((c₀ / 2) * min (J : ℝ) (Real.log (1 / ε))) ^ s ≤ (N : ℝ) ^ s :=
      pow_le_pow_left₀ (by positivity) hN_ge s
    rw [mul_pow] at hpow
    have hinv := inv_anti₀ (by positivity) hpow
    rw [mul_inv] at hinv
    have hinv_c : ((c₀ / 2) ^ s)⁻¹ = C_scale := by
      dsimp only [C_scale]; rw [← inv_pow, inv_div]
    rw [hinv_c] at hinv
    exact hinv
  have hcomb : C₁ * (N : ℝ) ^ (-(s : ℤ)) + C₂ * ((N : ℝ) ^ 2 * ρ ^ N * ε + (ρ / ρ₀) ^ N) ≤
      (C₁ + C₂ * (K_noise + K_dec)) * (N : ℝ) ^ (-(s : ℤ)) := by
    nlinarith
  have hfin : (C₁ + C₂ * (K_noise + K_dec)) * (N : ℝ) ^ (-(s : ℤ)) ≤ C_up * losMapRate s J ε := by
    dsimp only [C_up]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hN_vs_min (by positivity)
  exact ⟨hN_ge1, le_trans hcomb hfin⟩

/-- Target 09 (Theorem 2 Part 1, Eq. (5)): Holomorphic-disk Taylor truncation bound,
two-point minimax lower-bound reduction, and matching LOS-only map-error minimax rate
balancing `Θ(min{J, log(1/ε)}^(-s))`. -/
theorem t09_los_only_map_minimax_rate :
    (∀ (c : ℕ → ℂ) (M r R : ℝ) (N : ℕ) (z : ℂ),
      0 < M → 0 ≤ r → r < R → ‖z‖ ≤ r →
      (∀ k : ℕ, ‖c k‖ ≤ M / R ^ k) →
      ∑' k : ℕ, ‖c (N + k) * z ^ (N + k)‖ ≤ (M / (1 - r / R)) * (r / R) ^ N) ∧
    (∀ {α β : Type} (dist : α → α → ℝ) (g₁ g₂ : α) (y : β) (δ : ℝ),
      (∀ x z w : α, dist x z ≤ dist x w + dist w z) →
      (∀ x z : α, dist x z = dist z x) →
      2 * δ ≤ dist g₁ g₂ →
      ∀ est : β → α, δ ≤ max (dist (est y) g₁) (dist (est y) g₂)) ∧
    (∀ (s : ℕ) (C₁ ϑ : ℝ), 1 ≤ s → 0 < C₁ → 0 < ϑ → ϑ < 1 →
      ∃ C_lo c_lo ε₀ : ℝ, 0 < C_lo ∧ 0 < c_lo ∧ 0 < ε₀ ∧
        ∀ (J : ℕ) (ε : ℝ), 1 ≤ J → ε ∈ Set.Ioo 0 ε₀ →
          let N_noise : ℕ := Nat.ceil (C_lo * Real.log (1 / ε))
          let N : ℕ := min J N_noise
          1 ≤ N ∧
          C₁ * ϑ ^ N_noise ≤ ε ∧
          c_lo * losMapRate s J ε ≤ (N : ℝ) ^ (-(s : ℤ))) ∧
    (∀ (s : ℕ) (C₁ C₂ ρ ρ₀ : ℝ),
      1 ≤ s → 0 < C₁ → 0 < C₂ → 1 < ρ → ρ < ρ₀ →
      ∃ c₀ C_up ε₀ : ℝ, 0 < c₀ ∧ 0 < C_up ∧ 0 < ε₀ ∧
        ∀ (J : ℕ) (ε : ℝ), 1 ≤ J → ε ∈ Set.Ioo 0 ε₀ →
          let N : ℕ := min J (max 1 (Nat.floor (c₀ * Real.log (1 / ε))))
          1 ≤ N ∧
          C₁ * (N : ℝ) ^ (-(s : ℤ)) + C₂ * ((N : ℝ) ^ 2 * ρ ^ N * ε + (ρ / ρ₀) ^ N) ≤
            C_up * losMapRate s J ε) :=
  ⟨t09_holomorphic_tail_bound, fun dist g₁ g₂ y δ htri hsym hsep est =>
    t09_two_point_reduction dist g₁ g₂ y δ htri hsym hsep est,
    t09_lower_rate_balancing, t09_upper_rate_balancing⟩

end GalaxyAstrometry
