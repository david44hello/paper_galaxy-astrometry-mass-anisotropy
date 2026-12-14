-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Helper Lemmas for Target 02 -/

private lemma t02_sin_pow_two_mul_int (m : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (2 * m) =
      (∏ i ∈ Finset.range m, ((2 * i + 1 : ℝ) / (2 * i + 2))) * (Real.pi / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    rw [integral_sin_pow (2 * m), Real.cos_pi_div_two, Real.sin_zero, zero_pow (by omega : 2 * m + 1 ≠ 0)]
    simp only [mul_zero, zero_mul, sub_self, zero_div, zero_add]
    rw [ih, Finset.prod_range_succ]
    push_cast
    ring

private lemma t02_plummer_eddington_integrals (u : ℝ) (hu : 0 ≤ u) :
    4 * Real.pi * Real.sqrt 2 * ∫ E in (0 : ℝ)..u, Real.sqrt (u - E) * plummerF0 E = u ^ 5 ∧
    (4 * Real.pi / 3) * ∫ E in (0 : ℝ)..u, (2 * (u - E)) ^ (3 / 2 : ℝ) * plummerF0 E =
      u ^ 6 / 6 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  -- Substitution E = u * (sin θ)^2 on [0, π/2]
  let g : ℝ → ℝ := fun θ => u * (Real.sin θ) ^ 2
  let g' : ℝ → ℝ := fun θ => 2 * u * Real.sin θ * Real.cos θ
  have hg_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x => (Real.sin x) ^ 2) (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    have h2 := h1.const_mul u
    convert h2 using 1
    dsimp [g']
    ring
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 (Real.pi / 2)) := by
    have : Continuous g' := by fun_prop
    exact this.continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hgpi : g (Real.pi / 2) = u := by simp [g, Real.sin_pi_div_two]
  have hsin_8 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ 8 = 35 * Real.pi / 256 := by
    have h := t02_sin_pow_two_mul_int 4
    norm_num [Finset.prod_range_succ] at h
    linarith
  have hsin_10 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ 10 = 63 * Real.pi / 512 := by
    have h := t02_sin_pow_two_mul_int 5
    norm_num [Finset.prod_range_succ] at h
    linarith
  have hsin_12 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ 12 = 231 * Real.pi / 2048 := by
    have h := t02_sin_pow_two_mul_int 6
    norm_num [Finset.prod_range_succ] at h
    linarith
  refine ⟨?_, ?_⟩
  · -- Density integral: 4π√2 ∫_0^u √(u-E) F0(E) dE = u^5
    let f : ℝ → ℝ := fun E => Real.sqrt (u - E) * plummerF0 E
    have hf_cont : ContinuousOn f (g '' Set.uIcc 0 (Real.pi / 2)) := by
      have : Continuous f := by
        dsimp [f, plummerF0]
        fun_prop
      exact this.continuousOn
    have hsub := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hf_cont
    rw [hg0, hgpi] at hsub
    rw [← hsub]
    have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        f (g θ) * g' θ =
          ((64 * Real.sqrt 2 / (7 * Real.pi ^ 2)) * u ^ 5) *
            ((Real.sin θ) ^ 8 - (Real.sin θ) ^ 10) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have h1 : u - g θ = u * (Real.cos θ) ^ 2 := by
        dsimp [g]
        have := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hsq : Real.sqrt (u - g θ) = Real.sqrt u * Real.cos θ := by
        rw [h1, Real.sqrt_mul (le_of_lt hu_pos), Real.sqrt_sq hcos_nn]
      have hpow : (g θ) ^ (7 / 2 : ℝ) = u ^ (7 / 2 : ℝ) * (Real.sin θ) ^ 7 := by
        dsimp [g]
        rw [Real.mul_rpow (le_of_lt hu_pos) (sq_nonneg _),
          show (Real.sin θ) ^ 2 = (Real.sin θ) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hsin_nn]
        norm_num
      have hu5 : Real.sqrt u * u ^ (7 / 2 : ℝ) * u = u ^ 5 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu_pos,
          show (1 / 2 : ℝ) + 7 / 2 = (4 : ℝ) by norm_num,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      dsimp [f, plummerF0, g']
      rw [hsq, hpow]
      have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      calc Real.sqrt u * Real.cos θ *
            (32 * Real.sqrt 2 / (7 * Real.pi ^ 2) * (u ^ (7 / 2 : ℝ) * Real.sin θ ^ 7)) *
            (2 * u * Real.sin θ * Real.cos θ)
          = (64 * Real.sqrt 2 / (7 * Real.pi ^ 2)) * (Real.sqrt u * u ^ (7 / 2 : ℝ) * u) *
              (Real.sin θ ^ 8 * Real.cos θ ^ 2) := by ring
        _ = (64 * Real.sqrt 2 / (7 * Real.pi ^ 2) * u ^ 5) *
              (Real.sin θ ^ 8 - Real.sin θ ^ 10) := by rw [hu5, hcs]; ring
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hsub_s : ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.sin x ^ 8 - Real.sin x ^ 10) =
        (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 8) -
          ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 10 :=
      intervalIntegral.integral_sub
        ((Real.continuous_sin.pow 8).intervalIntegrable _ _)
        ((Real.continuous_sin.pow 10).intervalIntegrable _ _)
    rw [hsub_s, hsin_8, hsin_10]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    nlinarith [hsq2]
  · -- Pressure integral: (4π/3) ∫_0^u (2(u-E))^(3/2) F0(E) dE = u^6 / 6
    let f : ℝ → ℝ := fun E => (2 * (u - E)) ^ (3 / 2 : ℝ) * plummerF0 E
    have hf_cont : ContinuousOn f (g '' Set.uIcc 0 (Real.pi / 2)) := by
      have : Continuous f := by
        dsimp [f, plummerF0]
        fun_prop
      exact this.continuousOn
    have hsub := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hf_cont
    rw [hg0, hgpi] at hsub
    rw [← hsub]
    have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        f (g θ) * g' θ =
          ((256 / (7 * Real.pi ^ 2)) * u ^ 6) *
            ((Real.sin θ) ^ 8 - 2 * (Real.sin θ) ^ 10 + (Real.sin θ) ^ 12) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have h1 : u - g θ = u * (Real.cos θ) ^ 2 := by
        dsimp [g]; nlinarith [Real.sin_sq_add_cos_sq θ]
      have hpow1 : (2 * (u - g θ)) ^ (3 / 2 : ℝ) =
          (2 * Real.sqrt 2) * u ^ (3 / 2 : ℝ) * (Real.cos θ) ^ 3 := by
        rw [h1, show 2 * (u * Real.cos θ ^ 2) = (2 * u) * Real.cos θ ^ 2 by ring,
          Real.mul_rpow (by positivity) (sq_nonneg _),
          Real.mul_rpow (by norm_num) (le_of_lt hu_pos),
          show (Real.cos θ) ^ 2 = (Real.cos θ) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hcos_nn]
        have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [h232]
        norm_num
      have hpow2 : (g θ) ^ (7 / 2 : ℝ) = u ^ (7 / 2 : ℝ) * (Real.sin θ) ^ 7 := by
        dsimp [g]
        rw [Real.mul_rpow (le_of_lt hu_pos) (sq_nonneg _),
          show (Real.sin θ) ^ 2 = (Real.sin θ) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hsin_nn]
        norm_num
      have hu6 : u ^ (3 / 2 : ℝ) * u ^ (7 / 2 : ℝ) * u = u ^ 6 := by
        rw [← Real.rpow_add hu_pos, show (3 / 2 : ℝ) + 7 / 2 = (5 : ℝ) by norm_num,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      dsimp [f, plummerF0, g']
      rw [hpow1, hpow2]
      calc 2 * Real.sqrt 2 * u ^ (3 / 2 : ℝ) * Real.cos θ ^ 3 *
            (32 * Real.sqrt 2 / (7 * Real.pi ^ 2) * (u ^ (7 / 2 : ℝ) * Real.sin θ ^ 7)) *
            (2 * u * Real.sin θ * Real.cos θ)
          = (128 * (Real.sqrt 2 * Real.sqrt 2) / (7 * Real.pi ^ 2)) *
              (u ^ (3 / 2 : ℝ) * u ^ (7 / 2 : ℝ) * u) *
              (Real.sin θ ^ 8 * (Real.cos θ ^ 2) ^ 2) := by ring
        _ = (256 / (7 * Real.pi ^ 2) * u ^ 6) *
              (Real.sin θ ^ 8 - 2 * Real.sin θ ^ 10 + Real.sin θ ^ 12) := by
            rw [hsq2, hu6, hcs]; ring
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hadd : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin θ) ^ 8 - 2 * (Real.sin θ) ^ 10 + (Real.sin θ) ^ 12) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ 8) -
          2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ 10) +
          (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ 12) := by
      have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((Real.sin θ ^ 8 - 2 * Real.sin θ ^ 10) + Real.sin θ ^ 12) =
          (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 8 - 2 * Real.sin θ ^ 10)) +
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 12 :=
        intervalIntegral.integral_add
          (((Real.continuous_sin.pow 8).sub (continuous_const.mul (Real.continuous_sin.pow 10))).intervalIntegrable _ _)
          ((Real.continuous_sin.pow 12).intervalIntegrable _ _)
      have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 8 - 2 * Real.sin θ ^ 10) =
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 8) -
            ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Real.sin θ ^ 10 :=
        intervalIntegral.integral_sub
          ((Real.continuous_sin.pow 8).intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_sin.pow 10)).intervalIntegrable _ _)
      rw [h1, h2, intervalIntegral.integral_const_mul]
    rw [hadd, hsin_8, hsin_10, hsin_12]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

private lemma t02_abel_plummer_u5 (p : ℝ) (hp : 0 ≤ p) :
    abelOp (fun r => (plummerU r) ^ 5) p = (4 / 3 : ℝ) / (1 + p ^ 2) ^ 2 := by
  dsimp [abelOp]
  let a : ℝ := 1 + p ^ 2
  have ha : 0 < a := by positivity
  let w : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 - p ^ 2) / Real.sqrt (1 + r ^ 2)
  let F : ℝ → ℝ := fun r => (1 / a ^ 2) * (w r - (w r) ^ 3 / 3)
  have hw_deriv : ∀ r ∈ Set.Ioi p,
      HasDerivAt w (r * a / (Real.sqrt (r ^ 2 - p ^ 2) * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2))) r := by
    intro r hr
    have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp, Set.mem_Ioi.mp hr]
    have h1r : 0 < 1 + r ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x => Real.sqrt (x ^ 2 - p ^ 2))
        (r / Real.sqrt (r ^ 2 - p ^ 2)) r := by
      have h := ((hasDerivAt_pow 2 r).sub_const (p ^ 2)).sqrt (ne_of_gt hrp)
      convert h using 1; field_simp; ring
    have hd2 : HasDerivAt (fun x => Real.sqrt (1 + x ^ 2))
        (r / Real.sqrt (1 + r ^ 2)) r := by
      have h := ((hasDerivAt_pow 2 r).const_add 1).sqrt (ne_of_gt h1r)
      convert h using 1; field_simp; ring
    have hd := hd1.div hd2 (ne_of_gt (Real.sqrt_pos.mpr h1r))
    convert hd using 1
    have hsq1 : Real.sqrt (r ^ 2 - p ^ 2) ^ 2 = r ^ 2 - p ^ 2 := Real.sq_sqrt (le_of_lt hrp)
    have hsq2 : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (le_of_lt h1r)
    have hne1 : Real.sqrt (r ^ 2 - p ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrp)
    have hne2 : Real.sqrt (1 + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
    field_simp
    dsimp [a]
    rw [hsq1, hsq2]
    ring
  have hF_deriv : ∀ r ∈ Set.Ioi p,
      HasDerivAt F (r * (plummerU r) ^ 5 / Real.sqrt (r ^ 2 - p ^ 2)) r := by
    intro r hr
    have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp, Set.mem_Ioi.mp hr]
    have h1r : 0 < 1 + r ^ 2 := by positivity
    have h1 : HasDerivAt (fun x => w x - (w x) ^ 3 / 3)
        ((1 - (w r) ^ 2) * (r * a / (Real.sqrt (r ^ 2 - p ^ 2) * (1 + r ^ 2) * Real.sqrt (1 + r ^ 2)))) r := by
      have hpow := ((hw_deriv r hr).pow 3).div_const 3
      have hsub := (hw_deriv r hr).sub hpow
      convert hsub using 1; ring
    have h2 := h1.const_mul (1 / a ^ 2)
    convert h2 using 1
    have h1w : 1 - (w r) ^ 2 = a / (1 + r ^ 2) := by
      dsimp [w, a]
      rw [div_pow, Real.sq_sqrt (le_of_lt hrp), Real.sq_sqrt (le_of_lt h1r)]
      field_simp; ring
    rw [h1w]
    dsimp [plummerU]
    have hsq2 : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (le_of_lt h1r)
    have hne1 : Real.sqrt (r ^ 2 - p ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrp)
    have hne2 : Real.sqrt (1 + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have h5 : Real.sqrt (1 + r ^ 2) ^ 5 = (1 + r ^ 2) ^ 2 * Real.sqrt (1 + r ^ 2) := by
      calc Real.sqrt (1 + r ^ 2) ^ 5 = (Real.sqrt (1 + r ^ 2) ^ 2) ^ 2 * Real.sqrt (1 + r ^ 2) := by ring
        _ = (1 + r ^ 2) ^ 2 * Real.sqrt (1 + r ^ 2) := by rw [hsq2]
    rw [one_div_pow, h5]
    field_simp
  have hw_zero : Tendsto w (nhdsWithin p (Set.Ioi p)) (nhds 0) := by
    have hcont : ContinuousAt w p := by
      dsimp [w]
      exact ((continuous_id.pow 2 |>.sub continuous_const).sqrt).continuousAt.div
        ((continuous_const.add (continuous_id.pow 2)).sqrt).continuousAt
        (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have h0 : w p = 0 := by simp [w]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hw_inf : Tendsto w atTop (nhds 1) := by
    have hsq_lim : Tendsto (fun r : ℝ => (r ^ 2 - p ^ 2) / (1 + r ^ 2)) atTop (nhds 1) := by
      have h1 : Tendsto (fun r : ℝ => (1 - p ^ 2 / r ^ 2) / (1 / r ^ 2 + 1)) atTop (nhds 1) := by
        have hinv : Tendsto (fun r : ℝ => (1 : ℝ) / r ^ 2) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
        have hp2 : Tendsto (fun r : ℝ => p ^ 2 / r ^ 2) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
        have hnum : Tendsto (fun r : ℝ => 1 - p ^ 2 / r ^ 2) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hp2
        have hden : Tendsto (fun r : ℝ => 1 / r ^ 2 + 1) atTop (nhds (0 + 1)) :=
          hinv.add tendsto_const_nhds
        have hdiv := hnum.div hden (by norm_num)
        simpa [Pi.div_def] using hdiv
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hrne : r ≠ 0 := ne_of_gt hr
      field_simp
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_lim
    simp only [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop p] with r hr
    dsimp [w, Function.comp]
    have hrp : 0 ≤ r ^ 2 - p ^ 2 := by nlinarith [hp, hr]
    rw [Real.sqrt_div hrp]
  have hF_zero : Tendsto F (nhdsWithin p (Set.Ioi p)) (nhds 0) := by
    have := ((hw_zero.sub ((hw_zero.pow 3).div_const 3)).const_mul (1 / a ^ 2))
    simpa [F] using this
  have hF_inf : Tendsto F atTop (nhds ((2 / 3 : ℝ) / a ^ 2)) := by
    have := ((hw_inf.sub ((hw_inf.pow 3).div_const 3)).const_mul (1 / a ^ 2))
    convert this using 2
    ring
  have hnn : ∀ r ∈ Set.Ioi p, 0 ≤ r * (plummerU r) ^ 5 / Real.sqrt (r ^ 2 - p ^ 2) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt hp hr)
    dsimp [plummerU]
    positivity
  have hF_cwa : ContinuousWithinAt F (Set.Ici p) p := by
    have h0 : F p = 0 := by simp [F, w]
    rw [continuousWithinAt_Ioi_iff_Ici.symm, ContinuousWithinAt, h0]
    exact hF_zero
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hF_cwa hF_deriv hnn hF_inf
  have hF0 : F p = 0 := by simp [F, w]
  rw [hval, hF0, sub_zero]
  dsimp [a]
  ring

private lemma t02_abel_plummer_u6 (p : ℝ) (hp : 0 ≤ p) :
    abelOp (fun r => (plummerU r) ^ 6 / 6) p =
      (Real.pi / 16) * (1 + p ^ 2) ^ (-(5 / 2 : ℝ)) := by
  dsimp [abelOp]
  let a : ℝ := 1 + p ^ 2
  have ha : 0 < a := by positivity
  let θ : ℝ → ℝ := fun r => Real.arctan (Real.sqrt (r ^ 2 - p ^ 2) / Real.sqrt a)
  let F : ℝ → ℝ := fun r =>
    (1 / (6 * a ^ (5 / 2 : ℝ))) *
      ((3 / 8 : ℝ) * θ r + (1 / 4 : ℝ) * Real.sin (2 * θ r) + (1 / 32 : ℝ) * Real.sin (4 * θ r))
  have hθ_deriv : ∀ r ∈ Set.Ioi p,
      HasDerivAt θ (r * Real.sqrt a / ((1 + r ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) r := by
    intro r hr
    have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp, Set.mem_Ioi.mp hr]
    have h1r : 0 < 1 + r ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x => Real.sqrt (x ^ 2 - p ^ 2) / Real.sqrt a)
        (r / (Real.sqrt (r ^ 2 - p ^ 2) * Real.sqrt a)) r := by
      have h := (((hasDerivAt_pow 2 r).sub_const (p ^ 2)).sqrt (ne_of_gt hrp)).div_const (Real.sqrt a)
      convert h using 1; field_simp; ring
    have hd := hd1.arctan
    convert hd using 1
    have hsq1 : Real.sqrt (r ^ 2 - p ^ 2) ^ 2 = r ^ 2 - p ^ 2 := Real.sq_sqrt (le_of_lt hrp)
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    have hne1 : Real.sqrt (r ^ 2 - p ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrp)
    have hnea : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    have hden : 1 + (Real.sqrt (r ^ 2 - p ^ 2) / Real.sqrt a) ^ 2 = (1 + r ^ 2) / a := by
      rw [div_pow, hsq1, hsqa]
      dsimp [a]; field_simp; ring
    rw [hden]
    field_simp
    rw [hsqa]
  have hF_deriv : ∀ r ∈ Set.Ioi p,
      HasDerivAt F (r * ((plummerU r) ^ 6 / 6) / Real.sqrt (r ^ 2 - p ^ 2)) r := by
    intro r hr
    have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp, Set.mem_Ioi.mp hr]
    have h1r : 0 < 1 + r ^ 2 := by positivity
    let φ : ℝ → ℝ := fun t => (3 / 8 : ℝ) * t + (1 / 4 : ℝ) * Real.sin (2 * t) +
      (1 / 32 : ℝ) * Real.sin (4 * t)
    have hφ : ∀ t : ℝ, HasDerivAt φ ((Real.cos t) ^ 4) t := by
      intro t
      have h1 : HasDerivAt (fun x => (3 / 8 : ℝ) * x) (3 / 8 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (3 / 8 : ℝ)
      have h2 : HasDerivAt (fun x => (1 / 4 : ℝ) * Real.sin (2 * x))
          ((1 / 2 : ℝ) * Real.cos (2 * t)) t := by
        have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have hcomp : HasDerivAt (fun y => (1 / 4 : ℝ) * Real.sin (2 * y))
            ((1 / 4 : ℝ) * (Real.cos (2 * t) * 2)) t :=
          ((Real.hasDerivAt_sin (2 * t)).comp t hlin).const_mul (1 / 4 : ℝ)
        convert hcomp using 1
        ring
      have h3 : HasDerivAt (fun x => (1 / 32 : ℝ) * Real.sin (4 * x))
          ((1 / 8 : ℝ) * Real.cos (4 * t)) t := by
        have hlin : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by
          simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
        have hcomp : HasDerivAt (fun y => (1 / 32 : ℝ) * Real.sin (4 * y))
            ((1 / 32 : ℝ) * (Real.cos (4 * t) * 4)) t :=
          ((Real.hasDerivAt_sin (4 * t)).comp t hlin).const_mul (1 / 32 : ℝ)
        convert hcomp using 1
        ring
      have hsum := (h1.add h2).add h3
      convert hsum using 1
      have hc2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
      have hc4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
        rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
      rw [hc4, hc2]; ring
    have hcomp := ((hφ (θ r)).comp r (hθ_deriv r hr)).const_mul (1 / (6 * a ^ (5 / 2 : ℝ)))
    have hfun : (fun y => 1 / (6 * a ^ (5 / 2 : ℝ)) * (φ ∘ θ) y) = F := rfl
    rw [hfun] at hcomp
    convert hcomp using 1
    have hcos_sq : (Real.cos (θ r)) ^ 2 = a / (1 + r ^ 2) := by
      dsimp [θ]
      rw [Real.cos_arctan, one_div_pow, Real.sq_sqrt (by positivity), div_pow,
        Real.sq_sqrt (le_of_lt hrp), Real.sq_sqrt (le_of_lt ha)]
      dsimp [a]
      field_simp; ring
    have hcos4 : (Real.cos (θ r)) ^ 4 = a ^ 2 / (1 + r ^ 2) ^ 2 := by
      calc (Real.cos (θ r)) ^ 4 = ((Real.cos (θ r)) ^ 2) ^ 2 := by ring
        _ = (a / (1 + r ^ 2)) ^ 2 := by rw [hcos_sq]
        _ = a ^ 2 / (1 + r ^ 2) ^ 2 := by field_simp
    have ha52 : a ^ (5 / 2 : ℝ) = a ^ 2 * Real.sqrt a := by
      rw [Real.sqrt_eq_rpow, show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_add ha]
      congr 1; norm_num
    have hu6 : (plummerU r) ^ 6 = 1 / (1 + r ^ 2) ^ 3 := by
      dsimp [plummerU]
      rw [one_div_pow, show Real.sqrt (1 + r ^ 2) ^ 6 = (Real.sqrt (1 + r ^ 2) ^ 2) ^ 3 by ring,
        Real.sq_sqrt (le_of_lt h1r)]
    rw [hcos4, ha52, hu6]
    have hne1 : Real.sqrt (r ^ 2 - p ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrp)
    have hnea : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp
  have hθ_zero : Tendsto θ (nhdsWithin p (Set.Ioi p)) (nhds 0) := by
    have hcont : ContinuousAt θ p := by
      dsimp [θ]; fun_prop
    have h0 : θ p = 0 := by simp [θ]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hθ_inf : Tendsto θ atTop (nhds (Real.pi / 2)) := by
    have harg : Tendsto (fun r : ℝ => Real.sqrt (r ^ 2 - p ^ 2) / Real.sqrt a) atTop atTop := by
      have h1 : Tendsto (fun r : ℝ => r ^ 2 - p ^ 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).atTop_add (tendsto_const_nhds (x := -(p ^ 2)))).congr
          (fun x => by ring)
      exact (Real.tendsto_sqrt_atTop.comp h1).atTop_div_const (Real.sqrt_pos.mpr ha)
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  let ψ : ℝ → ℝ := fun t => (1 / (6 * a ^ (5 / 2 : ℝ))) *
    ((3 / 8 : ℝ) * t + (1 / 4 : ℝ) * Real.sin (2 * t) + (1 / 32 : ℝ) * Real.sin (4 * t))
  have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hF_eq : F = ψ ∘ θ := rfl
  have hF_zero : Tendsto F (nhdsWithin p (Set.Ioi p)) (nhds 0) := by
    rw [hF_eq]
    have hlim := (hψ_cont.continuousAt (x := 0) |>.tendsto).comp hθ_zero
    have h0 : ψ 0 = 0 := by simp [ψ]
    rwa [h0] at hlim
  have hF_inf : Tendsto F atTop (nhds ((Real.pi / 32) * a ^ (-(5 / 2 : ℝ)))) := by
    rw [hF_eq]
    have hlim := (hψ_cont.continuousAt (x := Real.pi / 2) |>.tendsto).comp hθ_inf
    have h1 : ψ (Real.pi / 2) = (Real.pi / 32) * a ^ (-(5 / 2 : ℝ)) := by
      dsimp [ψ]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
        Real.sin_pi, Real.sin_two_pi, Real.rpow_neg (le_of_lt ha)]
      ring
    rwa [h1] at hlim
  have hnn : ∀ r ∈ Set.Ioi p, 0 ≤ r * ((plummerU r) ^ 6 / 6) / Real.sqrt (r ^ 2 - p ^ 2) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt hp hr)
    dsimp [plummerU]
    positivity
  have hF_cwa : ContinuousWithinAt F (Set.Ici p) p := by
    have h0 : F p = 0 := by simp [F, θ]
    rw [continuousWithinAt_Ioi_iff_Ici.symm, ContinuousWithinAt, h0]
    exact hF_zero
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hF_cwa hF_deriv hnn hF_inf
  have hF0 : F p = 0 := by simp [F, θ]
  rw [hval, hF0, sub_zero]
  dsimp [a]
  ring

private lemma t02_multiscale_plummer (a r : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (_hr : 0 ≤ r) :
    plummerNu a r = (plummerU r) ^ 5 * (1 - (1 - a) * (plummerU r) ^ 2) ^ (-(5 / 2 : ℝ)) ∧
    (plummerU r) ^ 5 ≤ plummerNu a r := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hra : 0 < r ^ 2 + a := by positivity
  have hu_pos : 0 < plummerU r := by dsimp [plummerU]; positivity
  have hu2 : (plummerU r) ^ 2 = 1 / (1 + r ^ 2) := by
    dsimp [plummerU]; rw [one_div_pow, Real.sq_sqrt (le_of_lt h1r)]
  have hfac : 1 - (1 - a) * (plummerU r) ^ 2 = (r ^ 2 + a) / (1 + r ^ 2) := by
    rw [hu2]; field_simp; ring
  have hnu_rpow : plummerNu a r = (r ^ 2 + a) ^ (-(5 / 2 : ℝ)) := by
    dsimp [plummerNu]
    rw [Real.rpow_neg (le_of_lt hra), one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, show (r ^ 2 + a) ^ 2 = (r ^ 2 + a) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hra]
    congr 1; norm_num
  have hu5_rpow : (plummerU r) ^ 5 = (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) := by
    dsimp [plummerU]
    rw [one_div_pow, Real.rpow_neg (le_of_lt h1r), one_div]
    congr 1
    calc Real.sqrt (1 + r ^ 2) ^ 5 = (Real.sqrt (1 + r ^ 2) ^ 2) ^ 2 * Real.sqrt (1 + r ^ 2) := by ring
      _ = (1 + r ^ 2) ^ 2 * Real.sqrt (1 + r ^ 2) := by rw [Real.sq_sqrt (le_of_lt h1r)]
      _ = (1 + r ^ 2) ^ (2 : ℝ) * (1 + r ^ 2) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; norm_cast
      _ = (1 + r ^ 2) ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add h1r]; congr 1; norm_num
  refine ⟨?_, ?_⟩
  · rw [hnu_rpow, hu5_rpow, hfac, Real.div_rpow (le_of_lt hra) (le_of_lt h1r)]
    have hne : (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1r _)
    field_simp
  · rw [hnu_rpow, hu5_rpow]
    exact Real.rpow_le_rpow_of_nonpos hra (by linarith) (by norm_num)

private lemma t02_gram_pos_def (K : ℕ) (v : Fin (K + 1) → ℝ) (hv : ∃ i : Fin (K + 1), v i ≠ 0) :
    0 < ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      v i * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * i.1 + 2 * j.1 + 1)) * v j := by
  let P : Polynomial ℝ := ∑ i : Fin (K + 1), Polynomial.C (v i) * Polynomial.X ^ (2 * i.1)
  have hP_ne : P ≠ 0 := by
    rcases hv with ⟨i₀, hi₀⟩
    intro h0
    have hcoeff : P.coeff (2 * i₀.1) = 0 := by rw [h0]; simp
    have hcalc : P.coeff (2 * i₀.1) = v i₀ := by
      dsimp [P]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hne
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne2 : 2 * i₀.1 ≠ 2 * j.1 := fun h => hne (Fin.ext (by omega))
        simp [hne2]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    exact hi₀ (hcalc.symm.trans hcoeff)
  have heval : ∀ θ : ℝ, P.eval (Real.sin θ) = ∑ i : Fin (K + 1), v i * (Real.sin θ) ^ (2 * i.1) := by
    intro θ
    simp [P, Polynomial.eval_finsetSum]
  have hsum_eq : ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      v i * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * i.1 + 2 * j.1 + 1)) * v j =
      ∫ θ in (0 : ℝ)..Real.pi, (P.eval (Real.sin θ)) ^ 2 * Real.sin θ := by
    have h1 : ∀ θ : ℝ, (P.eval (Real.sin θ)) ^ 2 * Real.sin θ =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (v i * v j) * (Real.sin θ) ^ (2 * i.1 + 2 * j.1 + 1) := by
      intro θ
      rw [heval θ, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [pow_add, pow_add, pow_one]
      ring
    simp_rw [h1]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum _ (fun j _ => by fun_prop)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinner : ∫ x in (0 : ℝ)..Real.pi, ∑ j : Fin (K + 1),
        v i * v j * Real.sin x ^ (2 * i.1 + 2 * j.1 + 1) =
        ∑ j : Fin (K + 1), ∫ x in (0 : ℝ)..Real.pi,
          v i * v j * Real.sin x ^ (2 * i.1 + 2 * j.1 + 1) :=
      intervalIntegral.integral_finsetSum (fun j _ =>
        (continuous_const.mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)
    rw [hinner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hsum_eq]
  have hroot : ∃ x ∈ Set.Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (P.roots.toFinset : Set ℝ) := by
      intro x hx
      simp [Polynomial.mem_roots hP_ne, hall x hx]
    exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
  rcases hroot with ⟨x, hx, hPx⟩
  let θ₀ : ℝ := Real.arcsin x
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi := by
    have h1 : 0 < θ₀ := Real.arcsin_pos.mpr hx.1
    have h2 : θ₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
    exact ⟨le_of_lt h1, by linarith [Real.pi_pos]⟩
  have hsin_θ₀ : Real.sin θ₀ = x := Real.sin_arcsin (by linarith [hx.1]) (le_of_lt hx.2)
  have hpos_at : 0 < (P.eval (Real.sin θ₀)) ^ 2 * Real.sin θ₀ := by
    rw [hsin_θ₀]
    exact mul_pos (sq_pos_of_ne_zero hPx) hx.1
  refine intervalIntegral.integral_pos Real.pi_pos ?_ ?_ ⟨θ₀, hθ₀_mem, hpos_at⟩
  · exact ((P.continuous.comp Real.continuous_sin).pow 2 |>.mul Real.continuous_sin).continuousOn
  · intro θ hθ
    exact mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc (Set.Ioc_subset_Icc_self hθ))

private lemma t02_fricke_positivity (K : ℕ) (f₀ : ℝ → ℝ) (ΔF : Fin (K + 1) → ℝ → ℝ)
    (c₁ c₂ E₀ Lmax M : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hE₀ : 0 < E₀) (hE1 : E₀ < 1) (hL : 0 ≤ Lmax) (hM : 0 ≤ M)
    (hf₀ : ∀ E ∈ Set.Ioc (0 : ℝ) 1,
      c₁ * E ^ (7 / 2 : ℝ) ≤ f₀ E ∧ c₂ * E ^ (5 / 2 : ℝ) ≤ deriv f₀ E)
    (hΔF : ∀ j : Fin (K + 1),
      (∀ E : ℝ, E < E₀ → ΔF j E = 0 ∧ deriv (ΔF j) E = 0) ∧
      (∀ E ∈ Set.Icc E₀ 1, |ΔF j E| ≤ M ∧ |deriv (ΔF j) E| ≤ M)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, |ε| < ε₀ →
        ∀ E ∈ Set.Ioc (0 : ℝ) 1, ∀ L ∈ Set.Icc (0 : ℝ) Lmax,
          0 < f₀ E + ε * ∑ j : Fin (K + 1), L ^ (2 * j.1) * ΔF j E ∧
          0 < deriv f₀ E + ε * ∑ j : Fin (K + 1), L ^ (2 * j.1) * deriv (ΔF j) E := by
  let S : ℝ := ∑ j : Fin (K + 1), Lmax ^ (2 * j.1)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ => pow_nonneg hL _)
  let m0 : ℝ := min (c₁ * E₀ ^ (7 / 2 : ℝ)) (c₂ * E₀ ^ (5 / 2 : ℝ))
  have hm0 : 0 < m0 := lt_min (mul_pos hc₁ (Real.rpow_pos_of_pos hE₀ _))
    (mul_pos hc₂ (Real.rpow_pos_of_pos hE₀ _))
  let D : ℝ := (M + 1) * (S + 1)
  have hD : 0 < D := by positivity
  refine ⟨m0 / D, div_pos hm0 hD, ?_⟩
  intro ε hε E hE L hLmem
  by_cases hlt : E < E₀
  · have hsum1 : ∑ j : Fin (K + 1), L ^ (2 * j.1) * ΔF j E = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [(hΔF j).1 E hlt |>.1, mul_zero])
    have hsum2 : ∑ j : Fin (K + 1), L ^ (2 * j.1) * deriv (ΔF j) E = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [(hΔF j).1 E hlt |>.2, mul_zero])
    rw [hsum1, hsum2, mul_zero, add_zero, add_zero]
    exact ⟨lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos hE.1 _)) (hf₀ E hE).1,
      lt_of_lt_of_le (mul_pos hc₂ (Real.rpow_pos_of_pos hE.1 _)) (hf₀ E hE).2⟩
  · have hge : E₀ ≤ E := le_of_not_gt hlt
    have hE_Icc : E ∈ Set.Icc E₀ 1 := ⟨hge, hE.2⟩
    have hbound1 : |∑ j : Fin (K + 1), L ^ (2 * j.1) * ΔF j E| ≤ M * S := by
      calc |∑ j : Fin (K + 1), L ^ (2 * j.1) * ΔF j E|
          ≤ ∑ j : Fin (K + 1), |L ^ (2 * j.1) * ΔF j E| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (K + 1), Lmax ^ (2 * j.1) * M := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (pow_nonneg hLmem.1 _)]
            exact mul_le_mul (pow_le_pow_left₀ hLmem.1 hLmem.2 _) ((hΔF j).2 E hE_Icc).1
              (abs_nonneg _) (pow_nonneg hL _)
        _ = M * S := by rw [← Finset.sum_mul, mul_comm]
    have hbound2 : |∑ j : Fin (K + 1), L ^ (2 * j.1) * deriv (ΔF j) E| ≤ M * S := by
      calc |∑ j : Fin (K + 1), L ^ (2 * j.1) * deriv (ΔF j) E|
          ≤ ∑ j : Fin (K + 1), |L ^ (2 * j.1) * deriv (ΔF j) E| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (K + 1), Lmax ^ (2 * j.1) * M := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (pow_nonneg hLmem.1 _)]
            exact mul_le_mul (pow_le_pow_left₀ hLmem.1 hLmem.2 _) ((hΔF j).2 E hE_Icc).2
              (abs_nonneg _) (pow_nonneg hL _)
        _ = M * S := by rw [← Finset.sum_mul, mul_comm]
    have hMS_lt : M * S < D := by dsimp [D]; nlinarith
    have hεMS : |ε| * (M * S) < m0 := by
      calc |ε| * (M * S) ≤ |ε| * D := mul_le_mul_of_nonneg_left (le_of_lt hMS_lt) (abs_nonneg _)
        _ < (m0 / D) * D := mul_lt_mul_of_pos_right hε hD
        _ = m0 := div_mul_cancel₀ m0 (ne_of_gt hD)
    have hf_lo : m0 ≤ f₀ E := by
      calc m0 ≤ c₁ * E₀ ^ (7 / 2 : ℝ) := min_le_left _ _
        _ ≤ c₁ * E ^ (7 / 2 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_of_lt hE₀) hge (by norm_num)) (le_of_lt hc₁)
        _ ≤ f₀ E := (hf₀ E hE).1
    have hfd_lo : m0 ≤ deriv f₀ E := by
      calc m0 ≤ c₂ * E₀ ^ (5 / 2 : ℝ) := min_le_right _ _
        _ ≤ c₂ * E ^ (5 / 2 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_of_lt hE₀) hge (by norm_num)) (le_of_lt hc₂)
        _ ≤ deriv f₀ E := (hf₀ E hE).2
    have h1 : |ε * ∑ j : Fin (K + 1), L ^ (2 * j.1) * ΔF j E| < m0 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound1 (abs_nonneg _)) hεMS
    have h2 : |ε * ∑ j : Fin (K + 1), L ^ (2 * j.1) * deriv (ΔF j) E| < m0 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound2 (abs_nonneg _)) hεMS
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).1]⟩

private lemma t02_dark_matter_subtraction (J : ℕ) (c_tot : ℝ) (M : Fin J → ℝ)
    (f_tot : ℝ → ℝ) (f_a : Fin J → ℝ → ℝ → ℝ)
    (hc : 0 < c_tot) (hM : ∀ a : Fin J, 0 ≤ M a)
    (hftot : ∀ E : ℝ, 0 < E → c_tot * E ^ (7 / 2 : ℝ) ≤ f_tot E)
    (hfa : ∀ a : Fin J, ∀ E : ℝ, 0 < E → ∀ L : ℝ, 0 ≤ L →
      0 ≤ f_a a E L ∧ f_a a E L ≤ M a * E ^ (7 / 2 : ℝ)) :
    ∃ lam : Fin J → ℝ,
      (∀ a : Fin J, 0 < lam a) ∧
      ∀ E : ℝ, 0 < E → ∀ L : ℝ, 0 ≤ L →
        0 < f_tot E - ∑ a : Fin J, lam a * f_a a E L := by
  let lam : Fin J → ℝ := fun a => c_tot / (2 * ((J : ℝ) + 1) * (M a + 1))
  refine ⟨lam, fun a => by dsimp [lam]; have := hM a; positivity, ?_⟩
  intro E hE L hL
  have hEpow : 0 < E ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hE _
  have hsum : ∑ a : Fin J, lam a * f_a a E L ≤ (c_tot / 2) * E ^ (7 / 2 : ℝ) := by
    calc ∑ a : Fin J, lam a * f_a a E L
        ≤ ∑ _a : Fin J, (c_tot / (2 * ((J : ℝ) + 1))) * E ^ (7 / 2 : ℝ) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          have hMa : 0 ≤ M a := hM a
          have hlam_pos : 0 < lam a := by dsimp [lam]; positivity
          calc lam a * f_a a E L
              ≤ lam a * (M a * E ^ (7 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hfa a E hE L hL).2 (le_of_lt hlam_pos)
            _ = (c_tot / (2 * ((J : ℝ) + 1))) * (M a / (M a + 1)) * E ^ (7 / 2 : ℝ) := by
                dsimp [lam]; field_simp
            _ ≤ (c_tot / (2 * ((J : ℝ) + 1))) * 1 * E ^ (7 / 2 : ℝ) := by
                have hfrac : M a / (M a + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                have hfac : 0 ≤ c_tot / (2 * ((J : ℝ) + 1)) := by positivity
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hfac) (le_of_lt hEpow)
            _ = (c_tot / (2 * ((J : ℝ) + 1))) * E ^ (7 / 2 : ℝ) := by ring
      _ = (J : ℝ) * (c_tot / (2 * ((J : ℝ) + 1))) * E ^ (7 / 2 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (c_tot / 2) * E ^ (7 / 2 : ℝ) := by
          have hJ : (J : ℝ) / ((J : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have hrew : (J : ℝ) * (c_tot / (2 * ((J : ℝ) + 1))) =
              (c_tot / 2) * ((J : ℝ) / ((J : ℝ) + 1)) := by field_simp
          rw [hrew]
          have h1 : (c_tot / 2) * ((J : ℝ) / ((J : ℝ) + 1)) ≤ (c_tot / 2) * 1 :=
            mul_le_mul_of_nonneg_left hJ (by positivity)
          simpa only [mul_one] using mul_le_mul_of_nonneg_right h1 (le_of_lt hEpow)
  have hpos : 0 < (c_tot / 2) * E ^ (7 / 2 : ℝ) := by positivity
  linarith [hftot E hE]

private lemma t02_disjoint_bumps (s : ℕ) (a₀ b₀ c : ℝ) (_hs : 1 ≤ s) (hab : a₀ < b₀) (hc : 0 < c) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ d : ℕ, 1 ≤ d →
        ∃ ψ : Fin (d + 1) → ℝ → ℝ,
          (∀ j : Fin (d + 1),
            ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ ∀ r : ℝ, r ∉ Set.Ioo a₀ b₀ → ψ j r = 0) ∧
          (∀ j₁ j₂ : Fin (d + 1), ∀ r : ℝ, j₁ ≠ j₂ → ψ j₁ r = 0 ∨ ψ j₂ r = 0) ∧
          (∀ j : Fin (d + 1),
            ∃ r_j ∈ Set.Ioo a₀ b₀, ψ j r_j = c₀ * ((d + 1 : ℝ) ^ (-(s : ℤ)))) ∧
          (∀ u : Fin (d + 1) → ℝ, (∀ j : Fin (d + 1), |u j| ≤ 1) →
            (∀ k ≤ s, ∀ r : ℝ,
              |iteratedDeriv k (fun t => ∑ j : Fin (d + 1), u j * ψ j t) r| ≤ c) ∧
            ((∃ j : Fin (d + 1), |u j| = 1) →
              ∃ r ∈ Set.Ioo a₀ b₀,
                2 * c₀ * ((d + 1 : ℝ) ^ (-(s : ℤ))) ≤
                  |(∑ j : Fin (d + 1), u j * ψ j r) - (-(∑ j : Fin (d + 1), u j * ψ j r))|)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hb_supp : ∀ x : ℝ, 1 / 2 ≤ |x| → b x = 0 := by
    intro x hx
    exact b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hx)
  -- Uniform bound M on |iteratedDeriv k b x| for k ≤ s and all x ∈ ℝ
  have hMk : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv k b x| ≤ M := by
    intro k
    have hcont : Continuous (iteratedDeriv k b) := hb_smooth.continuous_iteratedDeriv k (by simp)
    have hzero : ∀ x : ℝ, 1 / 2 < |x| → iteratedDeriv k b x = 0 := by
      intro x hx
      have hEq : (b : ℝ → ℝ) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : ℝ | (1 / 2 : ℝ) < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact hb_supp y (le_of_lt hy)
      rw [hEq.iteratedDeriv_eq]
      cases k with
      | zero => simp
      | succ k => simp
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num)) (hcont.abs.continuousOn)
    refine ⟨|iteratedDeriv k b x₀|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : |x| ≤ 1 / 2
    · exact hx₀ (abs_le.mp hx)
    · rw [hzero x (lt_of_not_ge hx), abs_zero]; exact abs_nonneg _
  choose M hM_nn hM_le using hMk
  let L : ℝ := b₀ - a₀
  have hL : 0 < L := sub_pos.mpr hab
  let Mmax : ℝ := 1 + ∑ k ∈ Finset.range (s + 1), M k * (max 1 (2 / L)) ^ k
  have hMmax : 0 < Mmax := by
    have : 0 ≤ ∑ k ∈ Finset.range (s + 1), M k * (max 1 (2 / L)) ^ k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hM_nn k) (pow_nonneg (le_max_of_le_left zero_le_one) _))
    linarith
  let c₀ : ℝ := c / Mmax
  refine ⟨c₀, div_pos hc hMmax, ?_⟩
  intro d hd
  let q : ℝ := (d + 1 : ℝ)
  have hq : 1 ≤ q := by dsimp [q]; norm_cast; omega
  have hq_pos : 0 < q := by linarith
  let h : ℝ := L / (2 * q)
  have hh_pos : 0 < h := by positivity
  let cen : Fin (d + 1) → ℝ := fun j => a₀ + (2 * (j.1 : ℝ) + 1) * h
  let amp : ℝ := c₀ * q ^ (-(s : ℤ))
  have hamp_pos : 0 < amp := by
    have : 0 < q ^ (-(s : ℤ)) := zpow_pos hq_pos _
    dsimp [amp, c₀]; positivity
  let ψ : Fin (d + 1) → ℝ → ℝ := fun j r => amp * b ((r - cen j) / h)
  have hψ_supp_cell : ∀ j : Fin (d + 1), ∀ r : ℝ,
      h / 2 ≤ |r - cen j| → ψ j r = 0 := by
    intro j r hr
    dsimp [ψ]
    have hdiv : 1 / 2 ≤ |(r - cen j) / h| := by
      rw [abs_div, abs_of_pos hh_pos]
      exact (le_div_iff₀ hh_pos).mpr (by linarith)
    rw [hb_supp _ hdiv, mul_zero]
  have hcen_mem : ∀ j : Fin (d + 1), cen j ∈ Set.Ioo a₀ b₀ := by
    intro j
    have hj_lt : (j.1 : ℝ) + 1 ≤ q := by dsimp [q]; exact_mod_cast j.2
    refine ⟨?_, ?_⟩
    · dsimp [cen]; nlinarith [hh_pos]
    · dsimp [cen, h, L]
      have h1 : (2 * (j.1 : ℝ) + 1) < 2 * q := by linarith
      have : (2 * (j.1 : ℝ) + 1) * ((b₀ - a₀) / (2 * q)) < b₀ - a₀ := by
        have hrew : (2 * (j.1 : ℝ) + 1) * ((b₀ - a₀) / (2 * q)) =
            ((2 * (j.1 : ℝ) + 1) / (2 * q)) * (b₀ - a₀) := by ring
        rw [hrew]
        have hlt1 : (2 * (j.1 : ℝ) + 1) / (2 * q) < 1 := (div_lt_one (by positivity)).mpr h1
        nlinarith [hab]
      linarith
  have hcell_sub : ∀ j : Fin (d + 1), ∀ r : ℝ, |r - cen j| < h / 2 → r ∈ Set.Ioo a₀ b₀ := by
    intro j r hr
    have h1 := (abs_lt.mp hr).1
    have h2 := (abs_lt.mp hr).2
    have hj_lt : (j.1 : ℝ) + 1 ≤ q := by dsimp [q]; exact_mod_cast j.2
    refine ⟨?_, ?_⟩
    · dsimp [cen] at h1; nlinarith [hh_pos]
    · dsimp [cen, h, L] at h2
      have hle : (2 * (j.1 : ℝ) + 3 / 2) < 2 * q := by linarith
      have h3 : (2 * (j.1 : ℝ) + 3 / 2) * ((b₀ - a₀) / (2 * q)) < b₀ - a₀ := by
        have hrew : (2 * (j.1 : ℝ) + 3 / 2) * ((b₀ - a₀) / (2 * q)) =
            ((2 * (j.1 : ℝ) + 3 / 2) / (2 * q)) * (b₀ - a₀) := by ring
        rw [hrew]
        have hlt1 : (2 * (j.1 : ℝ) + 3 / 2) / (2 * q) < 1 := (div_lt_one (by positivity)).mpr hle
        nlinarith [hab]
      linarith
  have hdisj_dist : ∀ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ → 2 * h ≤ |cen j₁ - cen j₂| := by
    intro j₁ j₂ hne
    have hnat : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      by_cases hlt : j₁.1 < j₂.1
      · have hle : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hgt : j₂.1 < j₁.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
        have hle : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hdiff : cen j₁ - cen j₂ = 2 * h * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) := by dsimp [cen]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
    nlinarith [hh_pos]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, fun r hr => hψ_supp_cell j r (by by_contra hlt; exact hr (hcell_sub j r (lt_of_not_ge hlt)))⟩
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (r - cen j) / h) := by fun_prop
    exact contDiff_const.mul (hb_smooth.comp hlin)
  · intro j₁ j₂ r hne
    by_cases h1 : h / 2 ≤ |r - cen j₁|
    · exact Or.inl (hψ_supp_cell j₁ r h1)
    · refine Or.inr (hψ_supp_cell j₂ r ?_)
      have hdist := hdisj_dist j₁ j₂ hne
      have htri : |cen j₁ - cen j₂| ≤ |r - cen j₁| + |r - cen j₂| := by
        calc |cen j₁ - cen j₂| = |(r - cen j₂) - (r - cen j₁)| := by congr 1; ring
          _ ≤ |r - cen j₂| + |r - cen j₁| := abs_sub _ _
          _ = |r - cen j₁| + |r - cen j₂| := add_comm _ _
      linarith [lt_of_not_ge h1]
  · intro j
    refine ⟨cen j, hcen_mem j, ?_⟩
    dsimp [ψ, amp, q]
    rw [sub_self, zero_div, hb0, mul_one]
  · intro u hu
    refine ⟨?_, ?_⟩
    · intro k hk r
      -- At any r, at most one j has |r - cen j| < h; outside |r - cen j| > h/2, ψ j vanishes in a neighborhood
      have hder_j : ∀ j : Fin (d + 1),
          iteratedDeriv k (fun t => u j * ψ j t) r =
            u j * amp * (1 / h) ^ k * iteratedDeriv k b ((r - cen j) / h) := by
        intro j
        have hcomp_aff : ∀ (m : ℕ) (x : ℝ),
            iteratedDeriv m (fun t => b ((1 / h) * t + (-(cen j / h)))) x =
              (1 / h) ^ m * iteratedDeriv m b ((1 / h) * x + (-(cen j / h))) := by
          intro m
          induction m with
          | zero => intro x; simp
          | succ m ih =>
            intro x
            rw [iteratedDeriv_succ, iteratedDeriv_succ]
            have hfun : iteratedDeriv m (fun t => b ((1 / h) * t + (-(cen j / h)))) =
                fun t => (1 / h) ^ m * iteratedDeriv m b ((1 / h) * t + (-(cen j / h))) :=
              funext ih
            rw [hfun, deriv_const_mul_field]
            have hdiff : DifferentiableAt ℝ (iteratedDeriv m b) ((1 / h) * x + -(cen j / h)) :=
              (hb_smooth.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))) _
            have hlin : HasDerivAt (fun t : ℝ => (1 / h) * t + -(cen j / h)) (1 / h) x := by
              simpa using ((hasDerivAt_id x).const_mul (1 / h)).add_const (-(cen j / h))
            have hd0 := (hdiff.hasDerivAt.comp x hlin).deriv
            have hcomp_eq : (iteratedDeriv m (b : ℝ → ℝ) ∘ fun t => 1 / h * t + -(cen j / h)) =
                fun t => iteratedDeriv m (b : ℝ → ℝ) (1 / h * t + -(cen j / h)) := rfl
            rw [hcomp_eq] at hd0
            rw [hd0, pow_succ]
            ring
        have hmul : (fun t => u j * ψ j t) = fun t => (u j * amp) * b ((1 / h) * t + (-(cen j / h))) := by
          ext t; dsimp [ψ]; ring_nf
        rw [hmul, iteratedDeriv_const_mul_field, hcomp_aff k r]
        have harg : (1 / h) * r + -(cen j / h) = (r - cen j) / h := by ring
        rw [harg]
        ring
      have hder_sum : iteratedDeriv k (fun t => ∑ j : Fin (d + 1), u j * ψ j t) r =
          ∑ j : Fin (d + 1), iteratedDeriv k (fun t => u j * ψ j t) r := by
        have hsmooth : ∀ j : Fin (d + 1), ContDiff ℝ k (fun t => u j * ψ j t) := by
          intro j
          have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t - cen j) / h) := by fun_prop
          exact (contDiff_const.mul (contDiff_const.mul (hb_smooth.comp hlin))).of_le (by simp)
        have hsum_add : ∀ (S : Finset (Fin (d + 1))),
            iteratedDeriv k (fun t => ∑ j ∈ S, u j * ψ j t) r =
              ∑ j ∈ S, iteratedDeriv k (fun t => u j * ψ j t) r := by
          intro S
          classical
          induction S using Finset.induction with
          | empty =>
            simp only [Finset.sum_empty]
            cases k with
            | zero => simp
            | succ k => simp
          | insert a S ha ih =>
            have hfun : (fun t => ∑ j ∈ insert a S, u j * ψ j t) =
                (fun t => u a * ψ a t) + (fun t => ∑ j ∈ S, u j * ψ j t) := by
              ext t; simp [Finset.sum_insert ha]
            rw [hfun, Finset.sum_insert ha]
            have hS_smooth : ContDiff ℝ k (fun t => ∑ j ∈ S, u j * ψ j t) :=
              ContDiff.sum (fun j _ => hsmooth j)
            rw [iteratedDeriv_add (hsmooth a).contDiffAt hS_smooth.contDiffAt, ih]
        exact hsum_add Finset.univ
      rw [hder_sum]
      have hvan : ∀ j : Fin (d + 1), h / 2 < |r - cen j| →
          iteratedDeriv k (fun t => u j * ψ j t) r = 0 := by
        intro j hj
        have hEq : (fun t => u j * ψ j t) =ᶠ[nhds r] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | h / 2 < |t - cen j|} :=
            isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
          filter_upwards [hopen.mem_nhds hj] with t ht
          rw [hψ_supp_cell j t (le_of_lt ht), mul_zero]
        rw [hEq.iteratedDeriv_eq]
        cases k with
        | zero => simp
        | succ k => simp
      by_cases hex : ∃ j₀ : Fin (d + 1), |r - cen j₀| ≤ h / 2
      · rcases hex with ⟨j₀, hj₀⟩
        have hsingle : ∑ j : Fin (d + 1), iteratedDeriv k (fun t => u j * ψ j t) r =
            iteratedDeriv k (fun t => u j₀ * ψ j₀ t) r := by
          refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ j₀) h)
          refine hvan j ?_
          have hdist := hdisj_dist j₀ j (Ne.symm hne)
          have htri : |cen j₀ - cen j| ≤ |r - cen j₀| + |r - cen j| := by
            calc |cen j₀ - cen j| = |(r - cen j) - (r - cen j₀)| := by congr 1; ring
              _ ≤ |r - cen j| + |r - cen j₀| := abs_sub _ _
              _ = |r - cen j₀| + |r - cen j| := add_comm _ _
          linarith
        rw [hsingle, hder_j j₀, abs_mul, abs_mul, abs_mul, abs_of_pos hamp_pos,
          abs_of_pos (pow_pos (one_div_pos.mpr hh_pos) k)]
        have h1h : (1 / h) ^ k = (2 / L) ^ k * q ^ k := by
          dsimp [h]; rw [← mul_pow]; congr 1; field_simp
        have hqk : q ^ (-(s : ℤ)) * q ^ k ≤ 1 := by
          rw [← zpow_natCast q k, ← zpow_add₀ (ne_of_gt hq_pos)]
          have hexp : (-(s : ℤ) + (k : ℤ)) ≤ 0 := by omega
          exact zpow_le_one_of_nonpos₀ hq hexp
        have hterm : M k * (max 1 (2 / L)) ^ k ≤ Mmax := by
          have hmem : k ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
          have hle := Finset.single_le_sum (f := fun i => M i * (max 1 (2 / L)) ^ i)
            (fun i _ => mul_nonneg (hM_nn i) (pow_nonneg (le_max_of_le_left zero_le_one) _)) hmem
          dsimp [Mmax]; linarith
        have h2L : (2 / L) ^ k ≤ (max 1 (2 / L)) ^ k :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) k
        calc |u j₀| * amp * (1 / h) ^ k * |iteratedDeriv k b ((r - cen j₀) / h)|
            ≤ 1 * amp * (1 / h) ^ k * M k := by
              have h1 : |u j₀| * amp * (1 / h) ^ k ≤ 1 * amp * (1 / h) ^ k :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu j₀) (le_of_lt hamp_pos))
                  (pow_nonneg (le_of_lt (one_div_pos.mpr hh_pos)) k)
              exact mul_le_mul h1 (hM_le k _) (abs_nonneg _) (by positivity)
          _ = c₀ * (q ^ (-(s : ℤ)) * q ^ k) * (M k * (2 / L) ^ k) := by
              dsimp [amp]; rw [h1h]; ring
          _ ≤ c₀ * 1 * (M k * (max 1 (2 / L)) ^ k) := by
              have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
              have hMk_nn : 0 ≤ M k := hM_nn k
              have hq_nn : 0 ≤ q ^ (-(s : ℤ)) * q ^ k := by
                have := zpow_pos hq_pos (-(s : ℤ)); positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_left hqk hc₀_nn)
                (mul_le_mul_of_nonneg_left h2L hMk_nn) (by positivity) (by positivity)
          _ ≤ c₀ * Mmax := by
              have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
              nlinarith
          _ = c := by dsimp [c₀]; exact div_mul_cancel₀ c (ne_of_gt hMmax)
      · push Not at hex
        have hzero : ∑ j : Fin (d + 1), iteratedDeriv k (fun t => u j * ψ j t) r = 0 :=
          Finset.sum_eq_zero (fun j _ => hvan j (hex j))
        rw [hzero, abs_zero]
        exact le_of_lt hc
    · rintro ⟨j₀, hj₀⟩
      refine ⟨cen j₀, hcen_mem j₀, ?_⟩
      have hsum : ∑ j : Fin (d + 1), u j * ψ j (cen j₀) = u j₀ * amp := by
        rw [Finset.sum_eq_single j₀]
        · dsimp [ψ]; rw [sub_self, zero_div, hb0, mul_one]
        · intro j _ hne
          have hdist := hdisj_dist j₀ j (Ne.symm hne)
          rw [hψ_supp_cell j (cen j₀) (by linarith), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hsum, sub_neg_eq_add, show u j₀ * amp + u j₀ * amp = 2 * (u j₀ * amp) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hj₀, one_mul,
        abs_of_pos hamp_pos]
      dsimp [amp, q]
      linarith

private lemma t02_borsuk_ulam_1d (f : ℝ → ℝ) (hf : Continuous f)
    (hodd : ∀ θ : ℝ, f (θ + Real.pi) = -f θ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ = 0 := by
  have hpi : f Real.pi = -f 0 := by simpa using hodd 0
  by_cases h0 : f 0 ≤ 0
  · have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) := ⟨h0, by linarith⟩
    exact intermediate_value_Icc (le_of_lt Real.pi_pos) hf.continuousOn hmem
  · have hmem : (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0) := ⟨by linarith, le_of_lt (lt_of_not_ge h0)⟩
    exact intermediate_value_Icc' (le_of_lt Real.pi_pos) hf.continuousOn hmem

private lemma t02_linear_rank_nullity (d : ℕ) (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    ∃ u : Fin (d + 1) → ℝ, u ≠ 0 ∧ L u = 0 := by
  have hlt : Module.finrank ℝ (Fin d → ℝ) < Module.finrank ℝ (Fin (d + 1) → ℝ) := by
    simp
  have hker : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hr := LinearMap.finrank_range_add_finrank_ker L
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin d → ℝ) :=
      Submodule.finrank_le _
    omega
  have hnt : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos hker
  obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : LinearMap.ker L)
  refine ⟨u, ?_, hu⟩
  intro h0
  exact hne (Subtype.ext h0)

/-- Target 02 (Theorem 1 Stages 3–4 & Eq. (4)): Exact isotropic Plummer Eddington DF and
projected `(Σ, Z)` formulas, multi-scale Plummer positivity lower bound, strict
positive-definiteness of angular Gram matrices `Gram_{ij} = ∫_0^π sin^(2i+2j+1) θ dθ`,
Fricke positivity on compact energy bands, dark-matter remainder subtraction, disjoint
`C^∞` bump separation, and 1D Borsuk–Ulam. -/
theorem t02_fricke_abel_lift_and_plummer_positivity :
    ((∀ u : ℝ, 0 ≤ u →
        4 * Real.pi * Real.sqrt 2 * ∫ E in (0 : ℝ)..u, Real.sqrt (u - E) * plummerF0 E = u ^ 5 ∧
        (4 * Real.pi / 3) * ∫ E in (0 : ℝ)..u, (2 * (u - E)) ^ (3 / 2 : ℝ) * plummerF0 E =
          u ^ 6 / 6) ∧
      (∀ p : ℝ, 0 ≤ p →
        abelOp (fun r => (plummerU r) ^ 5) p = (4 / 3 : ℝ) / (1 + p ^ 2) ^ 2 ∧
        abelOp (fun r => (plummerU r) ^ 6 / 6) p =
          (Real.pi / 16) * (1 + p ^ 2) ^ (-(5 / 2 : ℝ)))) ∧
    (∀ a r : ℝ, 0 < a → a ≤ 1 → 0 ≤ r →
      plummerNu a r = (plummerU r) ^ 5 * (1 - (1 - a) * (plummerU r) ^ 2) ^ (-(5 / 2 : ℝ)) ∧
      (plummerU r) ^ 5 ≤ plummerNu a r) ∧
    (∀ (K : ℕ) (v : Fin (K + 1) → ℝ), (∃ i : Fin (K + 1), v i ≠ 0) →
      0 < ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        v i * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * i.1 + 2 * j.1 + 1)) * v j) ∧
    (∀ (K : ℕ) (f₀ : ℝ → ℝ) (ΔF : Fin (K + 1) → ℝ → ℝ) (c₁ c₂ E₀ Lmax M : ℝ),
      0 < c₁ → 0 < c₂ → 0 < E₀ → E₀ < 1 → 0 ≤ Lmax → 0 ≤ M →
      (∀ E ∈ Set.Ioc (0 : ℝ) 1,
        c₁ * E ^ (7 / 2 : ℝ) ≤ f₀ E ∧ c₂ * E ^ (5 / 2 : ℝ) ≤ deriv f₀ E) →
      (∀ j : Fin (K + 1),
        (∀ E : ℝ, E < E₀ → ΔF j E = 0 ∧ deriv (ΔF j) E = 0) ∧
        (∀ E ∈ Set.Icc E₀ 1, |ΔF j E| ≤ M ∧ |deriv (ΔF j) E| ≤ M)) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, |ε| < ε₀ →
          ∀ E ∈ Set.Ioc (0 : ℝ) 1, ∀ L ∈ Set.Icc (0 : ℝ) Lmax,
            0 < f₀ E + ε * ∑ j : Fin (K + 1), L ^ (2 * j.1) * ΔF j E ∧
            0 < deriv f₀ E + ε * ∑ j : Fin (K + 1), L ^ (2 * j.1) * deriv (ΔF j) E) ∧
    (∀ (J : ℕ) (c_tot : ℝ) (M : Fin J → ℝ) (f_tot : ℝ → ℝ) (f_a : Fin J → ℝ → ℝ → ℝ),
      0 < c_tot → (∀ a : Fin J, 0 ≤ M a) →
      (∀ E : ℝ, 0 < E → c_tot * E ^ (7 / 2 : ℝ) ≤ f_tot E) →
      (∀ a : Fin J, ∀ E : ℝ, 0 < E → ∀ L : ℝ, 0 ≤ L →
        0 ≤ f_a a E L ∧ f_a a E L ≤ M a * E ^ (7 / 2 : ℝ)) →
      ∃ lam : Fin J → ℝ,
        (∀ a : Fin J, 0 < lam a) ∧
        ∀ E : ℝ, 0 < E → ∀ L : ℝ, 0 ≤ L →
          0 < f_tot E - ∑ a : Fin J, lam a * f_a a E L) ∧
    ((∀ (s : ℕ) (a₀ b₀ c : ℝ), 1 ≤ s → a₀ < b₀ → 0 < c →
        ∃ c₀ : ℝ, 0 < c₀ ∧
          ∀ d : ℕ, 1 ≤ d →
            ∃ ψ : Fin (d + 1) → ℝ → ℝ,
              (∀ j : Fin (d + 1),
                ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ ∀ r : ℝ, r ∉ Set.Ioo a₀ b₀ → ψ j r = 0) ∧
              (∀ j₁ j₂ : Fin (d + 1), ∀ r : ℝ, j₁ ≠ j₂ → ψ j₁ r = 0 ∨ ψ j₂ r = 0) ∧
              (∀ j : Fin (d + 1),
                ∃ r_j ∈ Set.Ioo a₀ b₀, ψ j r_j = c₀ * ((d + 1 : ℝ) ^ (-(s : ℤ)))) ∧
              (∀ u : Fin (d + 1) → ℝ, (∀ j : Fin (d + 1), |u j| ≤ 1) →
                (∀ k ≤ s, ∀ r : ℝ,
                  |iteratedDeriv k (fun t => ∑ j : Fin (d + 1), u j * ψ j t) r| ≤ c) ∧
                ((∃ j : Fin (d + 1), |u j| = 1) →
                  ∃ r ∈ Set.Ioo a₀ b₀,
                    2 * c₀ * ((d + 1 : ℝ) ^ (-(s : ℤ))) ≤
                      |(∑ j : Fin (d + 1), u j * ψ j r) - (-(∑ j : Fin (d + 1), u j * ψ j r))|))) ∧
      (∀ f : ℝ → ℝ, Continuous f → (∀ θ : ℝ, f (θ + Real.pi) = -f θ) →
        ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ = 0) ∧
      (∀ (d : ℕ) (L : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
        ∃ u : Fin (d + 1) → ℝ, u ≠ 0 ∧ L u = 0)) := by
  exact ⟨⟨t02_plummer_eddington_integrals, fun p hp => ⟨t02_abel_plummer_u5 p hp, t02_abel_plummer_u6 p hp⟩⟩,
    t02_multiscale_plummer, t02_gram_pos_def, t02_fricke_positivity,
    t02_dark_matter_subtraction, ⟨t02_disjoint_bumps, t02_borsuk_ulam_1d, t02_linear_rank_nullity⟩⟩

end GalaxyAstrometry
