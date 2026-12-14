-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators

private lemma t07_integrableOn_Ioi_inv_one_add_pow (k : ℕ) (hk : 2 ≤ k) :
    MeasureTheory.IntegrableOn (fun u : ℝ => 1 / (1 + u) ^ k) (Set.Ioi (0 : ℝ)) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; rcases le_or_gt u 1 with hle | hgt
      · exact Or.inl ⟨hu, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hu, _⟩ | hu) <;> linarith
  rw [hsplit]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ => 1 / (1 + u) ^ k) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow k)
        (fun u hu => pow_ne_zero k (by linarith [hu.1]))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · have hk_lt : (-(k : ℝ)) < -1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : MeasureTheory.IntegrableOn (fun v : ℝ => v ^ (-(k : ℝ))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hk_lt (by norm_num : (0 : ℝ) < 1)
    have hcont : ContinuousOn (fun u : ℝ => 1 / (1 + u) ^ k) (Set.Ioi (1 : ℝ)) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow k)
        (fun u hu => pow_ne_zero k (by linarith [Set.mem_Ioi.mp hu]))
    refine h1.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : 1 < u := hu
    have hu_pos : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg (le_of_lt hu_pos),
      Real.rpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos hu_pos k)
      (pow_le_pow_left₀ (le_of_lt hu_pos) (by linarith) k)

private lemma t07_change_of_var_sqrt {p : ℝ} (hp : 0 < p) (g : ℝ → ℝ) :
    ∫ r in Set.Ioi p, g r =
      ∫ u in Set.Ioi (0 : ℝ), (u / Real.sqrt (p ^ 2 + u ^ 2)) * g (Real.sqrt (p ^ 2 + u ^ 2)) := by
  let φ : ℝ → ℝ := fun u => Real.sqrt (p ^ 2 + u ^ 2)
  have hφ_image : φ '' Set.Ioi (0 : ℝ) = Set.Ioi p := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu_pos : 0 < u := hu
      calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq (le_of_lt hp)).symm
        _ < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg p) (by nlinarith)
    · intro hr
      have hr_gt : p < r := hr
      have hdiff_pos : 0 < r ^ 2 - p ^ 2 := by nlinarith
      refine ⟨Real.sqrt (r ^ 2 - p ^ 2), Real.sqrt_pos.mpr hdiff_pos, ?_⟩
      dsimp only [φ]
      rw [Real.sq_sqrt (le_of_lt hdiff_pos), add_sub_cancel, Real.sqrt_sq (by linarith)]
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : 0 < u₁ := hu₁
    have hu₂' : 0 < u₂ := hu₂
    have hsq : p ^ 2 + u₁ ^ 2 = p ^ 2 + u₂ ^ 2 := by
      have := congrArg (fun x => x ^ 2) heq
      dsimp only [φ] at this
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
    nlinarith
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (u / Real.sqrt (p ^ 2 + u ^ 2)) (Set.Ioi (0 : ℝ)) u := by
    intro u hu
    have hpos : 0 < p ^ 2 + u ^ 2 := by positivity
    have h1 : HasDerivAt (fun x => p ^ 2 + x ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (p ^ 2)
    have h2 := h1.sqrt (ne_of_gt hpos)
    have hval : 2 * u / (2 * Real.sqrt (p ^ 2 + u ^ 2)) = u / Real.sqrt (p ^ 2 + u ^ 2) := by
      field_simp
    rw [hval] at h2
    exact h2.hasDerivWithinAt
  rw [← hφ_image,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu_pos : 0 < u := hu
  have hden_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |u / Real.sqrt (p ^ 2 + u ^ 2)| = u / Real.sqrt (p ^ 2 + u ^ 2) :=
    abs_of_pos (div_pos hu_pos hden_pos)
  simp only [smul_eq_mul, habs, φ]

private lemma t07_abel_u_form {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) :
    ∫ r in Set.Ioi p, r * f r / Real.sqrt (r ^ 2 - p ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), f (Real.sqrt (p ^ 2 + u ^ 2)) := by
  rw [t07_change_of_var_sqrt hp]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu_pos : 0 < u := hu
  have hden_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsub : Real.sqrt (Real.sqrt (p ^ 2 + u ^ 2) ^ 2 - p ^ 2) = u := by
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (le_of_lt hu_pos)]
  dsimp only
  rw [hsub]
  field_simp [ne_of_gt hden_pos, ne_of_gt hu_pos]

private lemma t07_moment_u_form {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) :
    ∫ r in Set.Ioi p, r * f r * Real.sqrt (r ^ 2 - p ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * f (Real.sqrt (p ^ 2 + u ^ 2)) := by
  rw [t07_change_of_var_sqrt hp]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu_pos : 0 < u := hu
  have hden_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsub : Real.sqrt (Real.sqrt (p ^ 2 + u ^ 2) ^ 2 - p ^ 2) = u := by
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (le_of_lt hu_pos)]
  dsimp only
  rw [hsub]
  field_simp [ne_of_gt hden_pos]

private lemma t07_projQ_u_form {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) :
    ∫ r in Set.Ioi p, f r * Real.sqrt (r ^ 2 - p ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ),
        (u ^ 2 / Real.sqrt (p ^ 2 + u ^ 2)) * f (Real.sqrt (p ^ 2 + u ^ 2)) := by
  rw [t07_change_of_var_sqrt hp]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu_pos : 0 < u := hu
  have hden_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsub : Real.sqrt (Real.sqrt (p ^ 2 + u ^ 2) ^ 2 - p ^ 2) = u := by
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (le_of_lt hu_pos)]
  dsimp only
  rw [hsub]
  field_simp [ne_of_gt hden_pos]

private lemma t07_div_sqrt_u_form {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) :
    ∫ r in Set.Ioi p, f r / Real.sqrt (r ^ 2 - p ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), f (Real.sqrt (p ^ 2 + u ^ 2)) / Real.sqrt (p ^ 2 + u ^ 2) := by
  rw [t07_change_of_var_sqrt hp]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu_pos : 0 < u := hu
  have hden_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsub : Real.sqrt (Real.sqrt (p ^ 2 + u ^ 2) ^ 2 - p ^ 2) = u := by
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (le_of_lt hu_pos)]
  dsimp only
  rw [hsub]
  field_simp [ne_of_gt hden_pos, ne_of_gt hu_pos]

private lemma t07_integral_Ioi_deriv_eq_sub {F F' : ℝ → ℝ} {a L : ℝ}
    (hF_cont : ContinuousOn F (Set.Ici a))
    (hF_deriv : ∀ x : ℝ, a < x → HasDerivAt F (F' x) x)
    (hF'_int : MeasureTheory.IntegrableOn F' (Set.Ioi a))
    (hF_lim : Filter.Tendsto F Filter.atTop (nhds L)) :
    ∫ x in Set.Ioi a, F' x = L - F a := by
  have hlim_int : Filter.Tendsto (fun b => ∫ x in a..b, F' x) Filter.atTop
      (nhds (∫ x in Set.Ioi a, F' x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hF'_int Filter.tendsto_id
  have hlim_sub : Filter.Tendsto (fun b => F b - F a) Filter.atTop (nhds (L - F a)) :=
    hF_lim.sub_const (F a)
  have hev : (fun b => ∫ x in a..b, F' x) =ᶠ[Filter.atTop] (fun b => F b - F a) := by
    filter_upwards [Filter.eventually_gt_atTop a] with b hb
    have hcont_ab : ContinuousOn F (Set.Icc a b) := hF_cont.mono (fun x hx => hx.1)
    have hint_ab : IntervalIntegrable F' MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hb)]
      exact hF'_int.mono_set (fun x hx => hx.1)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hb) hcont_ab
      (fun x hx => hF_deriv x hx.1) hint_ab
  exact tendsto_nhds_unique hlim_int (hlim_sub.congr' hev.symm)

private lemma t07_conjunct1 (P_t H : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (_hPt_cont : ContinuousOn P_t (Set.Ici 0)) (hH_diff : ContDiff ℝ 1 H)
    (hdecay : ∀ r : ℝ, 0 ≤ r →
      |P_t r| ≤ C / (1 + r) ^ 5 ∧ |H r| ≤ C / (1 + r) ^ 6 ∧
      |deriv H r| ≤ C / (1 + r) ^ 7) :
    let T : ℝ → ℝ := abelOp P_t
    let Z : ℝ → ℝ := fun p => T p + 2 * ∫ r in Set.Ioi p, r * H r * Real.sqrt (r ^ 2 - p ^ 2)
    let R : ℝ → ℝ := fun p => T p + 2 * p ^ 2 * ∫ r in Set.Ioi p, r * H r / Real.sqrt (r ^ 2 - p ^ 2)
    ∀ p : ℝ, 0 < p →
      HasDerivAt (fun s => T s - Z s) ((R p - T p) / p) p ∧
      R p - T p = p * deriv (fun s => T s - Z s) p := by
  dsimp only
  intro p₀ hp₀
  let F : ℝ → ℝ → ℝ := fun s u => u ^ 2 * H (Real.sqrt (s ^ 2 + u ^ 2))
  let F' : ℝ → ℝ → ℝ := fun s u =>
    u ^ 2 * (deriv H (Real.sqrt (s ^ 2 + u ^ 2)) * (s / Real.sqrt (s ^ 2 + u ^ 2)))
  let bound : ℝ → ℝ := fun u => C * (1 / (1 + u) ^ 5)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))
  have hε_pos : 0 < p₀ / 2 := by linarith
  have hF_meas : ∀ᶠ s in nhds p₀, MeasureTheory.AEStronglyMeasurable (F s) μ := by
    refine Filter.Eventually.of_forall fun s => ?_
    exact ((continuous_pow 2).mul (hH_diff.continuous.comp
      (Continuous.sqrt (continuous_const.add (continuous_pow 2))))).aestronglyMeasurable
  have hbound_int : MeasureTheory.Integrable bound μ :=
    (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
  have hF_int : MeasureTheory.Integrable (F p₀) μ := by
    have hdom : MeasureTheory.Integrable (fun u : ℝ => C * (1 / (1 + u) ^ 4)) μ :=
      (t07_integrableOn_Ioi_inv_one_add_pow 4 (by norm_num)).const_mul C
    refine hdom.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hsqrt_ge : u ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := by
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
        _ ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h1u_pos : 0 < 1 + u := by linarith
    have h1r_ge : 1 + u ≤ 1 + Real.sqrt (p₀ ^ 2 + u ^ 2) := by linarith
    have hH_le : |H (Real.sqrt (p₀ ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 6 := by
      calc |H (Real.sqrt (p₀ ^ 2 + u ^ 2))|
          ≤ C / (1 + Real.sqrt (p₀ ^ 2 + u ^ 2)) ^ 6 :=
            (hdecay _ (Real.sqrt_nonneg _)).2.1
        _ ≤ C / (1 + u) ^ 6 := by
            exact div_le_div_of_nonneg_left hC (pow_pos h1u_pos 6)
              (pow_le_pow_left₀ (le_of_lt h1u_pos) h1r_ge 6)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have hu2_le : u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
    calc u ^ 2 * |H (Real.sqrt (p₀ ^ 2 + u ^ 2))|
        ≤ (1 + u) ^ 2 * (C / (1 + u) ^ 6) :=
          mul_le_mul hu2_le hH_le (abs_nonneg _) (sq_nonneg _)
      _ = C * (1 / (1 + u) ^ 4) := by field_simp [ne_of_gt h1u_pos]
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' p₀) μ := by
    have h1 : Continuous (fun u : ℝ => deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2))) :=
      (hH_diff.continuous_deriv le_rfl).comp (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
    have h2 : Continuous (fun u : ℝ => p₀ / Real.sqrt (p₀ ^ 2 + u ^ 2)) :=
      continuous_const.div (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
        (fun u => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    exact ((continuous_pow 2).mul (h1.mul h2)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂μ, ∀ s ∈ Metric.ball p₀ (p₀ / 2), ‖F' s u‖ ≤ bound u := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu_pos : 0 < u := hu
    have hs_pos : 0 < s := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith [(abs_lt.mp hs).1]
    have h1u_pos : 0 < 1 + u := by linarith
    have hsqrt_ge : u ≤ Real.sqrt (s ^ 2 + u ^ 2) := by
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
        _ ≤ Real.sqrt (s ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h1r_ge : 1 + u ≤ 1 + Real.sqrt (s ^ 2 + u ^ 2) := by linarith
    have hH'_le : |deriv H (Real.sqrt (s ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 7 := by
      calc |deriv H (Real.sqrt (s ^ 2 + u ^ 2))|
          ≤ C / (1 + Real.sqrt (s ^ 2 + u ^ 2)) ^ 7 :=
            (hdecay _ (Real.sqrt_nonneg _)).2.2
        _ ≤ C / (1 + u) ^ 7 :=
            div_le_div_of_nonneg_left hC (pow_pos h1u_pos 7)
              (pow_le_pow_left₀ (le_of_lt h1u_pos) h1r_ge 7)
    have hfrac : |s / Real.sqrt (s ^ 2 + u ^ 2)| ≤ 1 := by
      rw [abs_of_pos (div_pos hs_pos (Real.sqrt_pos.mpr (by positivity))),
        div_le_one (Real.sqrt_pos.mpr (by positivity))]
      calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq (le_of_lt hs_pos)).symm
        _ ≤ Real.sqrt (s ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_mul]
    have hu2_le : u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
    have hprod_le : |deriv H (Real.sqrt (s ^ 2 + u ^ 2))| * |s / Real.sqrt (s ^ 2 + u ^ 2)| ≤
        C / (1 + u) ^ 7 := by
      calc |deriv H (Real.sqrt (s ^ 2 + u ^ 2))| * |s / Real.sqrt (s ^ 2 + u ^ 2)|
          ≤ (C / (1 + u) ^ 7) * 1 := mul_le_mul hH'_le hfrac (abs_nonneg _) (by positivity)
        _ = C / (1 + u) ^ 7 := mul_one _
    calc u ^ 2 * (|deriv H (Real.sqrt (s ^ 2 + u ^ 2))| * |s / Real.sqrt (s ^ 2 + u ^ 2)|)
        ≤ (1 + u) ^ 2 * (C / (1 + u) ^ 7) :=
          mul_le_mul hu2_le hprod_le (by positivity) (sq_nonneg _)
      _ = C * (1 / (1 + u) ^ 5) := by field_simp [ne_of_gt h1u_pos]
  have h_diff : ∀ᵐ u ∂μ, ∀ s ∈ Metric.ball p₀ (p₀ / 2), HasDerivAt (fun x => F x u) (F' s u) s := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu_pos : 0 < u := hu
    have hpos : 0 < s ^ 2 + u ^ 2 := by positivity
    have hinner : HasDerivAt (fun x => Real.sqrt (x ^ 2 + u ^ 2))
        (s / Real.sqrt (s ^ 2 + u ^ 2)) s := by
      have h1 : HasDerivAt (fun x => x ^ 2 + u ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).add_const (u ^ 2)
      have h2 := h1.sqrt (ne_of_gt hpos)
      have hval : 2 * s / (2 * Real.sqrt (s ^ 2 + u ^ 2)) = s / Real.sqrt (s ^ 2 + u ^ 2) := by
        field_simp
      rwa [hval] at h2
    have hcomp := (hH_diff.differentiable one_ne_zero (Real.sqrt (s ^ 2 + u ^ 2))).hasDerivAt.comp s hinner
    exact hcomp.const_mul (u ^ 2)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p₀ hε_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  -- Integration by parts in u: ∫_0^∞ (H(√(p₀²+u²)) + u² H'(√(p₀²+u²))/√(p₀²+u²)) du = 0
  let φ : ℝ → ℝ := fun u => u * H (Real.sqrt (p₀ ^ 2 + u ^ 2))
  let φ₁ : ℝ → ℝ := fun u => H (Real.sqrt (p₀ ^ 2 + u ^ 2))
  let φ₂ : ℝ → ℝ := fun u => u ^ 2 * (deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2)) / Real.sqrt (p₀ ^ 2 + u ^ 2))
  have hφ₁_int : MeasureTheory.IntegrableOn φ₁ (Set.Ioi (0 : ℝ)) := by
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => C * (1 / (1 + u) ^ 6)) (Set.Ioi (0 : ℝ)) :=
      (t07_integrableOn_Ioi_inv_one_add_pow 6 (by norm_num)).const_mul C
    refine hdom.mono' ((hH_diff.continuous.comp
      (Continuous.sqrt (continuous_const.add (continuous_pow 2)))).aestronglyMeasurable) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have h1u_pos : 0 < 1 + u := by linarith
    have hsqrt_ge : u ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := by
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
        _ ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    dsimp only [φ₁]
    rw [Real.norm_eq_abs]
    calc |H (Real.sqrt (p₀ ^ 2 + u ^ 2))|
        ≤ C / (1 + Real.sqrt (p₀ ^ 2 + u ^ 2)) ^ 6 := (hdecay _ (Real.sqrt_nonneg _)).2.1
      _ ≤ C / (1 + u) ^ 6 :=
          div_le_div_of_nonneg_left hC (pow_pos h1u_pos 6)
            (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 6)
      _ = C * (1 / (1 + u) ^ 6) := by ring
  have hφ₂_int : MeasureTheory.IntegrableOn φ₂ (Set.Ioi (0 : ℝ)) := by
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => C * (1 / (1 + u) ^ 6)) (Set.Ioi (0 : ℝ)) :=
      (t07_integrableOn_Ioi_inv_one_add_pow 6 (by norm_num)).const_mul C
    have hmeas : MeasureTheory.AEStronglyMeasurable φ₂ μ := by
      have h1 : Continuous (fun u : ℝ => deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2))) :=
        (hH_diff.continuous_deriv le_rfl).comp (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
      have h2 : Continuous (fun u : ℝ => Real.sqrt (p₀ ^ 2 + u ^ 2)) :=
        Continuous.sqrt (continuous_const.add (continuous_pow 2))
      exact ((continuous_pow 2).mul (h1.div h2 fun u => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have h1u_pos : 0 < 1 + u := by linarith
    have hsqrt_ge : u ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := by
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
        _ ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hsqrt_pos : 0 < Real.sqrt (p₀ ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [φ₂]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u), abs_div, abs_of_pos hsqrt_pos]
    have hH'_le : |deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 7 := by
      calc |deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2))|
          ≤ C / (1 + Real.sqrt (p₀ ^ 2 + u ^ 2)) ^ 7 := (hdecay _ (Real.sqrt_nonneg _)).2.2
        _ ≤ C / (1 + u) ^ 7 :=
            div_le_div_of_nonneg_left hC (pow_pos h1u_pos 7)
              (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 7)
    have hu_div : u ^ 2 / Real.sqrt (p₀ ^ 2 + u ^ 2) ≤ 1 + u := by
      rw [div_le_iff₀ hsqrt_pos]
      nlinarith
    calc u ^ 2 * (|deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2))| / Real.sqrt (p₀ ^ 2 + u ^ 2))
        = (u ^ 2 / Real.sqrt (p₀ ^ 2 + u ^ 2)) * |deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2))| := by ring
      _ ≤ (1 + u) * (C / (1 + u) ^ 7) :=
          mul_le_mul hu_div hH'_le (abs_nonneg _) (le_of_lt h1u_pos)
      _ = C * (1 / (1 + u) ^ 6) := by field_simp [ne_of_gt h1u_pos]
  have hφ_ibp : ∫ u in Set.Ioi (0 : ℝ), (φ₁ u + φ₂ u) = 0 := by
    have hcont : ContinuousOn φ (Set.Ici 0) :=
      (continuous_id.mul (hH_diff.continuous.comp
        (Continuous.sqrt (continuous_const.add (continuous_pow 2))))).continuousOn
    have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt φ (φ₁ u + φ₂ u) u := by
      intro u hu
      have hpos : 0 < p₀ ^ 2 + u ^ 2 := by positivity
      have hinner : HasDerivAt (fun x => Real.sqrt (p₀ ^ 2 + x ^ 2))
          (u / Real.sqrt (p₀ ^ 2 + u ^ 2)) u := by
        have h1 : HasDerivAt (fun x => p₀ ^ 2 + x ^ 2) (2 * u) u := by
          simpa using (hasDerivAt_pow 2 u).const_add (p₀ ^ 2)
        have h2 := h1.sqrt (ne_of_gt hpos)
        have hval : 2 * u / (2 * Real.sqrt (p₀ ^ 2 + u ^ 2)) = u / Real.sqrt (p₀ ^ 2 + u ^ 2) := by
          field_simp
        rwa [hval] at h2
      have hcomp := (hH_diff.differentiable one_ne_zero (Real.sqrt (p₀ ^ 2 + u ^ 2))).hasDerivAt.comp u hinner
      have hprod := (hasDerivAt_id u).mul hcomp
      dsimp only [Function.comp_def, id_eq] at hprod
      have hval : 1 * H (Real.sqrt (p₀ ^ 2 + u ^ 2)) +
          u * (deriv H (Real.sqrt (p₀ ^ 2 + u ^ 2)) * (u / Real.sqrt (p₀ ^ 2 + u ^ 2))) =
          φ₁ u + φ₂ u := by dsimp only [φ₁, φ₂]; ring
      rw [hval] at hprod
      exact hprod
    have hlim : Filter.Tendsto φ Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := C)).div_atTop
          (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id))
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      have h1u_pos : 0 < 1 + u := by linarith
      have hsqrt_ge : u ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu)).symm
          _ ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      dsimp only [φ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu]
      have hH_le : |H (Real.sqrt (p₀ ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 6 := by
        calc |H (Real.sqrt (p₀ ^ 2 + u ^ 2))|
            ≤ C / (1 + Real.sqrt (p₀ ^ 2 + u ^ 2)) ^ 6 := (hdecay _ (Real.sqrt_nonneg _)).2.1
          _ ≤ C / (1 + u) ^ 6 :=
              div_le_div_of_nonneg_left hC (pow_pos h1u_pos 6)
                (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 6)
      have hpow5 : (1 : ℝ) ≤ (1 + u) ^ 4 := one_le_pow₀ (by linarith)
      calc u * |H (Real.sqrt (p₀ ^ 2 + u ^ 2))|
          ≤ (1 + u) * (C / (1 + u) ^ 6) :=
            mul_le_mul (by linarith) hH_le (abs_nonneg _) (le_of_lt h1u_pos)
        _ = C / ((1 + u) * (1 + u) ^ 4) := by field_simp [ne_of_gt h1u_pos]
        _ ≤ C / (1 + u) := by
            have hle : 1 + u ≤ (1 + u) * (1 + u) ^ 4 := by nlinarith
            exact div_le_div_of_nonneg_left hC h1u_pos hle
    have h0 : φ 0 = 0 := by dsimp only [φ]; rw [zero_mul]
    rw [t07_integral_Ioi_deriv_eq_sub hcont hderiv (hφ₁_int.add hφ₂_int) hlim, h0, sub_zero]
  have hsum_zero : (∫ u in Set.Ioi (0 : ℝ), φ₁ u) + (∫ u in Set.Ioi (0 : ℝ), φ₂ u) = 0 := by
    rw [← MeasureTheory.integral_add hφ₁_int hφ₂_int, hφ_ibp]
  have hderiv_val : (-2) * (∫ u in Set.Ioi (0 : ℝ), F' p₀ u) =
      (2 * p₀ ^ 2 * ∫ r in Set.Ioi p₀, r * H r / Real.sqrt (r ^ 2 - p₀ ^ 2)) / p₀ := by
    have hF'_eq : ∫ u in Set.Ioi (0 : ℝ), F' p₀ u = p₀ * ∫ u in Set.Ioi (0 : ℝ), φ₂ u := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro u _
      dsimp only [F', φ₂]
      ring
    rw [hF'_eq, t07_abel_u_form hp₀ H]
    have hneg : ∫ u in Set.Ioi (0 : ℝ), φ₂ u = - ∫ u in Set.Ioi (0 : ℝ), φ₁ u := by linarith
    rw [hneg]
    dsimp only [φ₁]
    field_simp [ne_of_gt hp₀]
  have heq_nhds : (fun s => (-2) * ∫ u in Set.Ioi (0 : ℝ), F s u) =ᶠ[nhds p₀]
      (fun s => abelOp P_t s - (abelOp P_t s + 2 * ∫ r in Set.Ioi s, r * H r * Real.sqrt (r ^ 2 - s ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hp₀] with s hs
    dsimp only [F]
    rw [t07_moment_u_form hs H]
    ring
  have hd : HasDerivAt
      (fun s => abelOp P_t s - (abelOp P_t s + 2 * ∫ r in Set.Ioi s, r * H r * Real.sqrt (r ^ 2 - s ^ 2)))
      (((abelOp P_t p₀ + 2 * p₀ ^ 2 * ∫ r in Set.Ioi p₀, r * H r / Real.sqrt (r ^ 2 - p₀ ^ 2)) -
        abelOp P_t p₀) / p₀) p₀ := by
    have h1 := (hderiv_int.const_mul (-2)).congr_of_eventuallyEq heq_nhds.symm
    have h2 : ((abelOp P_t p₀ + 2 * p₀ ^ 2 * ∫ r in Set.Ioi p₀, r * H r / Real.sqrt (r ^ 2 - p₀ ^ 2)) -
        abelOp P_t p₀) / p₀ =
        (2 * p₀ ^ 2 * ∫ r in Set.Ioi p₀, r * H r / Real.sqrt (r ^ 2 - p₀ ^ 2)) / p₀ := by ring
    rwa [hderiv_val, ← h2] at h1
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  field_simp [ne_of_gt hp₀]

private lemma t07_inner_sqrt_integral {a c r : ℝ} (ha : 0 < a) (hac : a ≤ c) (hcr : c ≤ r) :
    ∫ s in Set.Ioc a c, s / Real.sqrt (r ^ 2 - s ^ 2) =
      Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - c ^ 2) := by
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp
  · rw [← intervalIntegral.integral_of_le hac]
    let Φ : ℝ → ℝ := fun s => -Real.sqrt (r ^ 2 - s ^ 2)
    have hcont : ContinuousOn Φ (Set.Icc a c) :=
      ((continuous_const.sub (continuous_pow 2)).sqrt.neg).continuousOn
    have hderiv : ∀ s ∈ Set.Ioo a c, HasDerivAt Φ (s / Real.sqrt (r ^ 2 - s ^ 2)) s := by
      intro s hs
      have hpos : 0 < r ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h1 : HasDerivAt (fun x => r ^ 2 - x ^ 2) (-(2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_sub (r ^ 2)
      have h2 := (h1.sqrt (ne_of_gt hpos)).neg
      have hval : -(-(2 * s) / (2 * Real.sqrt (r ^ 2 - s ^ 2))) = s / Real.sqrt (r ^ 2 - s ^ 2) := by
        field_simp
      rwa [hval] at h2
    have hint : IntervalIntegrable (fun s => s / Real.sqrt (r ^ 2 - s ^ 2)) MeasureTheory.volume a c := by
      have hrpow : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 (r - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      have hshift : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume a r := by
        have h1 := hrpow.comp_sub_left r
        simpa [sub_self, sub_zero] using h1.symm
      have hsub : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume a c :=
        hshift.mono_set (by
          rw [Set.uIcc_of_le hac, Set.uIcc_of_le (le_trans hac hcr)]
          exact Set.Icc_subset_Icc_right hcr)
      have hdom : IntervalIntegrable (fun s : ℝ => Real.sqrt r * (r - s) ^ (-(1 / 2 : ℝ)))
          MeasureTheory.volume a c := hsub.const_mul (Real.sqrt r)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac] at hdom ⊢
      refine hdom.mono' ?_ ?_
      · exact (continuous_id.measurable.div
          ((continuous_const.sub (continuous_pow 2)).sqrt.measurable)).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hsr : s < r
        · have hs_pos : 0 < s := lt_trans ha hs.1
          have hpos1 : 0 < r - s := by linarith
          have hpos2 : 0 < r + s := by linarith
          have hsq : Real.sqrt (r ^ 2 - s ^ 2) = Real.sqrt (r + s) * Real.sqrt (r - s) := by
            rw [← Real.sqrt_mul (le_of_lt hpos2)]; congr 1; ring
          rw [Real.norm_eq_abs, abs_of_pos (div_pos hs_pos (Real.sqrt_pos.mpr (by nlinarith))),
            hsq, Real.rpow_neg (le_of_lt hpos1), ← Real.sqrt_eq_rpow]
          have hle : s / Real.sqrt (r + s) ≤ Real.sqrt r := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos2)]
            have hr_pos : 0 < r := by linarith
            calc s ≤ r := le_of_lt hsr
              _ = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt (le_of_lt hr_pos)).symm
              _ ≤ Real.sqrt r * Real.sqrt (r + s) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg r)
          calc s / (Real.sqrt (r + s) * Real.sqrt (r - s))
              = (s / Real.sqrt (r + s)) * (Real.sqrt (r - s))⁻¹ := by ring
            _ ≤ Real.sqrt r * (Real.sqrt (r - s))⁻¹ :=
                mul_le_mul_of_nonneg_right hle (by positivity)
        · have heq : s = r := le_antisymm (le_trans hs.2 hcr) (not_lt.mp hsr)
          subst heq
          simp only [sub_self, Real.sqrt_zero, div_zero, Real.norm_eq_abs, abs_zero]
          positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hcont hderiv hint]
    dsimp only [Φ]; ring

private lemma t07_hasDerivAt_projQOp {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_decay : ∀ r : ℝ, 0 ≤ r → |f r| ≤ C / (1 + r) ^ 6)
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    HasDerivAt (fun p => 2 * ∫ r in Set.Ioi p, f r * Real.sqrt (r ^ 2 - p ^ 2))
      (-(p₀ * (2 * ∫ r in Set.Ioi p₀, r * (f r / r) / Real.sqrt (r ^ 2 - p₀ ^ 2)))) p₀ := by
  let G : ℝ → ℝ := fun p => ∫ r in Set.Ioi p, f r * Real.sqrt (r ^ 2 - p ^ 2)
  let K : ℝ → ℝ := fun p => -(p * ∫ r in Set.Ioi p, f r / Real.sqrt (r ^ 2 - p ^ 2))
  -- Step 1: K is continuous on Set.Ioi 0 (via u-coordinates)
  have hK_cont : ContinuousOn K (Set.Ioi 0) := by
    have hK_u : Set.EqOn K
        (fun p => -(p * ∫ u in Set.Ioi (0 : ℝ), f (Real.sqrt (p ^ 2 + u ^ 2)) / Real.sqrt (p ^ 2 + u ^ 2)))
        (Set.Ioi 0) := by
      intro p hp
      dsimp only [K]
      rw [t07_div_sqrt_u_form hp f]
    rw [continuousOn_congr hK_u]
    refine (continuousOn_id.mul ?_).neg
    intro p hp
    have hp_pos : 0 < p := hp
    have hloc : ContinuousOn
        (fun s => ∫ u in Set.Ioi (0 : ℝ), f (Real.sqrt (s ^ 2 + u ^ 2)) / Real.sqrt (s ^ 2 + u ^ 2))
        (Set.Icc (p / 2) (2 * p)) := by
      apply MeasureTheory.continuousOn_of_dominated
        (bound := fun u : ℝ => (C / (p / 2)) * (1 / (1 + u) ^ 6))
      · intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        have h1 : Continuous (fun u : ℝ => f (Real.sqrt (s ^ 2 + u ^ 2))) :=
          hf_cont.comp_continuous (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
            (fun u => Real.sqrt_nonneg _)
        have h2 : Continuous (fun u : ℝ => Real.sqrt (s ^ 2 + u ^ 2)) :=
          Continuous.sqrt (continuous_const.add (continuous_pow 2))
        exact (h1.div h2 (fun u => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))).aestronglyMeasurable
      · intro s hs
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := hu
        have hs_lo : p / 2 ≤ s := hs.1
        have h1u_pos : 0 < 1 + u := by linarith
        have hsqrt_ge_u : u ≤ Real.sqrt (s ^ 2 + u ^ 2) := by
          calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
            _ ≤ Real.sqrt (s ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        have hsqrt_ge_p : p / 2 ≤ Real.sqrt (s ^ 2 + u ^ 2) := by
          calc p / 2 ≤ s := hs_lo
            _ = Real.sqrt (s ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt (s ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + u ^ 2) := lt_of_lt_of_le (by linarith) hsqrt_ge_p
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hsqrt_pos]
        have hf_le : |f (Real.sqrt (s ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 6 := by
          calc |f (Real.sqrt (s ^ 2 + u ^ 2))|
              ≤ C / (1 + Real.sqrt (s ^ 2 + u ^ 2)) ^ 6 := hf_decay _ (Real.sqrt_nonneg _)
            _ ≤ C / (1 + u) ^ 6 :=
                div_le_div_of_nonneg_left hC (pow_pos h1u_pos 6)
                  (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 6)
        calc |f (Real.sqrt (s ^ 2 + u ^ 2))| / Real.sqrt (s ^ 2 + u ^ 2)
            ≤ (C / (1 + u) ^ 6) / (p / 2) :=
              div_le_div₀ (by positivity) hf_le (by linarith) hsqrt_ge_p
          _ = (C / (p / 2)) * (1 / (1 + u) ^ 6) := by ring
      · exact (t07_integrableOn_Ioi_inv_one_add_pow 6 (by norm_num)).const_mul (C / (p / 2))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := hu
        have h1 : ContinuousOn (fun s : ℝ => f (Real.sqrt (s ^ 2 + u ^ 2))) (Set.Icc (p / 2) (2 * p)) :=
          hf_cont.comp (Continuous.sqrt ((continuous_pow 2).add continuous_const)).continuousOn
            (fun s _ => Real.sqrt_nonneg _)
        have h2 : ContinuousOn (fun s : ℝ => Real.sqrt (s ^ 2 + u ^ 2)) (Set.Icc (p / 2) (2 * p)) :=
          (Continuous.sqrt ((continuous_pow 2).add continuous_const)).continuousOn
        exact h1.div h2 (fun s _ => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    have hmem_nhds : Set.Icc (p / 2) (2 * p) ∈ nhds p :=
      Icc_mem_nhds (by linarith) (by linarith)
    exact (hloc.continuousAt hmem_nhds).continuousWithinAt
  -- Step 2: For a = p₀ / 2 and any b > a, ∫ s in a..b, K s = G b - G a (via Fubini)
  let a : ℝ := p₀ / 2
  have ha_pos : 0 < a := by positivity
  have hFTC_eq : ∀ b : ℝ, a < b → ∫ s in a..b, K s = G b - G a := by
    intro b hab
    rw [intervalIntegral.integral_of_le (le_of_lt hab)]
    let μ₁ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc a b)
    let μ₂ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi a)
    let h : ℝ × ℝ → ℝ := fun q => if q.1 < q.2 then q.1 * f q.2 / Real.sqrt (q.2 ^ 2 - q.1 ^ 2) else 0
    have hK_eq : ∫ s in Set.Ioc a b, K s = -(∫ s in Set.Ioc a b, ∫ r in Set.Ioi a, h (s, r)) := by
      rw [← MeasureTheory.integral_neg]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hs_gt : a < s := hs.1
      dsimp only [K, h]
      congr 1
      have h_ind : Set.EqOn (fun r => if s < r then s * f r / Real.sqrt (r ^ 2 - s ^ 2) else 0)
          (Set.indicator (Set.Ioi s) (fun r => s * (f r / Real.sqrt (r ^ 2 - s ^ 2)))) (Set.Ioi a) := by
        intro r _
        by_cases hsr : s < r
        · have hmem : r ∈ Set.Ioi s := hsr
          simp only [hsr, ↓reduceIte, Set.indicator_of_mem hmem]; ring
        · have hnot : r ∉ Set.Ioi s := hsr
          simp only [hsr, ↓reduceIte, Set.indicator_of_notMem hnot]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_ind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt hs_gt)),
        MeasureTheory.integral_const_mul]
    have h_meas : MeasureTheory.AEStronglyMeasurable h (μ₁.prod μ₂) := by
      have hf_meas2 : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ => f q.2) (μ₁.prod μ₂) := by
        have h1 : MeasureTheory.AEStronglyMeasurable f μ₂ :=
          (hf_cont.mono (fun r (hr : a < r) => le_of_lt (lt_trans ha_pos hr))).aestronglyMeasurable
            measurableSet_Ioi
        exact h1.comp_snd
      have hnum : MeasureTheory.AEStronglyMeasurable
          (fun q : ℝ × ℝ => q.1 * f q.2 / Real.sqrt (q.2 ^ 2 - q.1 ^ 2)) (μ₁.prod μ₂) := by
        have h1 : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ => q.1) (μ₁.prod μ₂) :=
          continuous_fst.aestronglyMeasurable
        have h3 : MeasureTheory.AEStronglyMeasurable
            (fun q : ℝ × ℝ => (Real.sqrt (q.2 ^ 2 - q.1 ^ 2))⁻¹) (μ₁.prod μ₂) :=
          (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt.measurable.inv).aestronglyMeasurable
        have heq_div : (fun q : ℝ × ℝ => q.1 * f q.2 / Real.sqrt (q.2 ^ 2 - q.1 ^ 2)) =
            (fun q : ℝ × ℝ => (q.1 * f q.2) * (Real.sqrt (q.2 ^ 2 - q.1 ^ 2))⁻¹) := by
          ext q; rw [div_eq_mul_inv]
        rw [heq_div]
        exact (h1.mul hf_meas2).mul h3
      have hopen : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet
      have heq_pw : h = Set.piecewise {q : ℝ × ℝ | q.1 < q.2}
          (fun q : ℝ × ℝ => q.1 * f q.2 / Real.sqrt (q.2 ^ 2 - q.1 ^ 2)) (fun _ => 0) := by
        ext q; simp [h, Set.piecewise]
      rw [heq_pw]
      exact hnum.restrict.piecewise hopen.nullMeasurableSet MeasureTheory.aestronglyMeasurable_const
    have h_slice_int : ∀ r : ℝ, a < r →
        MeasureTheory.Integrable (fun s => h (s, r)) μ₁ ∧
        (∫ s in Set.Ioc a b, h (s, r)) =
          f r * (Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2)) ∧
        (∫ s in Set.Ioc a b, ‖h (s, r)‖) =
          |f r| * (Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2)) ∧
        (∫ s in Set.Ioc a b, ‖h (s, r)‖) ≤ C * (1 / (1 + r) ^ 5) := by
      intro r hr
      have hc_ge : a ≤ min b r := le_min (le_of_lt hab) (le_of_lt hr)
      have hc_le_r : min b r ≤ r := min_le_right b r
      have h_eq_ind : Set.EqOn (fun s => h (s, r))
          (Set.indicator (Set.Ioc a (min b r)) (fun s => f r * (s / Real.sqrt (r ^ 2 - s ^ 2))))
          (Set.Ioc a b) := by
        intro s hs
        by_cases hsr : s < r
        · have hmem : s ∈ Set.Ioc a (min b r) := ⟨hs.1, le_min hs.2 (le_of_lt hsr)⟩
          dsimp only [h]
          simp only [hsr, ↓reduceIte, Set.indicator_of_mem hmem]; ring
        · have hle : r ≤ s := not_lt.mp hsr
          rcases eq_or_lt_of_le hle with rfl | hgt
          · dsimp only [h]
            simp only [lt_irrefl, ↓reduceIte]
            by_cases hmem : r ∈ Set.Ioc a (min b r)
            · rw [Set.indicator_of_mem hmem, sub_self, Real.sqrt_zero, div_zero, mul_zero]
            · rw [Set.indicator_of_notMem hmem]
          · have hnot : s ∉ Set.Ioc a (min b r) := fun hm => not_lt.mpr (le_trans hm.2 (min_le_right b r)) hgt
            dsimp only [h]
            simp only [hsr, ↓reduceIte, Set.indicator_of_notMem hnot]
      -- Integrability of s ↦ s / √(r² - s²) on Ioc a (min b r)
      have hker_int : MeasureTheory.IntegrableOn (fun s => s / Real.sqrt (r ^ 2 - s ^ 2))
          (Set.Ioc a (min b r)) := by
        have hrpow : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 (r - a) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        have hshift : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume a r := by
          have h1 := hrpow.comp_sub_left r
          simpa [sub_self, sub_zero] using h1.symm
        have hsub : IntervalIntegrable (fun s : ℝ => (r - s) ^ (-(1 / 2 : ℝ)))
            MeasureTheory.volume a (min b r) :=
          hshift.mono_set (by
            rw [Set.uIcc_of_le hc_ge, Set.uIcc_of_le (le_of_lt hr)]
            exact Set.Icc_subset_Icc_right hc_le_r)
        have hdom := (hsub.const_mul (Real.sqrt r))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc_ge] at hdom
        refine hdom.mono' ?_ ?_
        · exact (continuous_id.measurable.div
          ((continuous_const.sub (continuous_pow 2)).sqrt.measurable)).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
          by_cases hsr : s < r
          · have hs_pos : 0 < s := lt_trans ha_pos hs.1
            have hpos1 : 0 < r - s := by linarith
            have hpos2 : 0 < r + s := by linarith
            have hsq : Real.sqrt (r ^ 2 - s ^ 2) = Real.sqrt (r + s) * Real.sqrt (r - s) := by
              rw [← Real.sqrt_mul (le_of_lt hpos2)]; congr 1; ring
            rw [Real.norm_eq_abs, abs_of_pos (div_pos hs_pos (Real.sqrt_pos.mpr (by nlinarith))),
              hsq, Real.rpow_neg (le_of_lt hpos1), ← Real.sqrt_eq_rpow]
            have hle : s / Real.sqrt (r + s) ≤ Real.sqrt r := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos2)]
              have hr_pos : 0 < r := lt_trans ha_pos hr
              calc s ≤ r := le_of_lt hsr
                _ = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt (le_of_lt hr_pos)).symm
                _ ≤ Real.sqrt r * Real.sqrt (r + s) :=
                    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg r)
            calc s / (Real.sqrt (r + s) * Real.sqrt (r - s))
                = (s / Real.sqrt (r + s)) * (Real.sqrt (r - s))⁻¹ := by ring
              _ ≤ Real.sqrt r * (Real.sqrt (r - s))⁻¹ :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
          · have heq : s = r := le_antisymm (le_trans hs.2 hc_le_r) (not_lt.mp hsr)
            subst heq
            simp only [sub_self, Real.sqrt_zero, div_zero, Real.norm_eq_abs, abs_zero]
            positivity
      have hind_int : MeasureTheory.Integrable
          (Set.indicator (Set.Ioc a (min b r)) (fun s => f r * (s / Real.sqrt (r ^ 2 - s ^ 2)))) μ₁ :=
        ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr (hker_int.const_mul (f r))).restrict
      have hint_slice : MeasureTheory.Integrable (fun s => h (s, r)) μ₁ :=
        hind_int.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => (h_eq_ind hs).symm)
      have hinter : Set.Ioc a b ∩ Set.Ioc a (min b r) = Set.Ioc a (min b r) :=
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (min_le_left b r))
      have hval_slice : (∫ s in Set.Ioc a b, h (s, r)) =
          f r * (Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2)) := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq_ind,
          MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter,
          MeasureTheory.integral_const_mul, t07_inner_sqrt_integral ha_pos hc_ge hc_le_r]
      have hnorm_val : (∫ s in Set.Ioc a b, ‖h (s, r)‖) =
          |f r| * (Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2)) := by
        have h_norm_eq : Set.EqOn (fun s => ‖h (s, r)‖)
            (Set.indicator (Set.Ioc a (min b r)) (fun s => |f r| * (s / Real.sqrt (r ^ 2 - s ^ 2))))
            (Set.Ioc a b) := by
          intro s hs
          dsimp only
          have hval_s := h_eq_ind hs
          dsimp only at hval_s
          rw [hval_s, Real.norm_eq_abs]
          by_cases hmem : s ∈ Set.Ioc a (min b r)
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, abs_mul]
            have hnonneg : 0 ≤ s / Real.sqrt (r ^ 2 - s ^ 2) :=
              div_nonneg (le_of_lt (lt_trans ha_pos hmem.1)) (Real.sqrt_nonneg _)
            rw [abs_of_nonneg hnonneg]
          · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, abs_zero]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_norm_eq,
          MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter,
          MeasureTheory.integral_const_mul, t07_inner_sqrt_integral ha_pos hc_ge hc_le_r]
      have hnorm_slice : (∫ s in Set.Ioc a b, ‖h (s, r)‖) ≤ C * (1 / (1 + r) ^ 5) := by
        rw [hnorm_val]
        have hr_pos : 0 < r := lt_trans ha_pos hr
        have h1r_pos : 0 < 1 + r := by linarith
        have hdiff_le : Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2) ≤ 1 + r := by
          have h1 : Real.sqrt (r ^ 2 - a ^ 2) ≤ r := by
            calc Real.sqrt (r ^ 2 - a ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = r := Real.sqrt_sq (le_of_lt hr_pos)
          linarith [Real.sqrt_nonneg (r ^ 2 - (min b r) ^ 2)]
        calc |f r| * (Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2))
            ≤ (C / (1 + r) ^ 6) * (1 + r) := by
              have hnonneg : 0 ≤ Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2) := by
                have := Real.sqrt_le_sqrt (show r ^ 2 - (min b r) ^ 2 ≤ r ^ 2 - a ^ 2 by nlinarith)
                linarith
              exact mul_le_mul (hf_decay r (le_of_lt hr_pos)) hdiff_le hnonneg (by positivity)
          _ = C * (1 / (1 + r) ^ 5) := by field_simp [ne_of_gt h1r_pos]
      exact ⟨hint_slice, hval_slice, hnorm_val, hnorm_slice⟩
    have h_prod_int : MeasureTheory.Integrable h (μ₁.prod μ₂) := by
      rw [MeasureTheory.integrable_prod_iff' h_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
        exact (h_slice_int r hr).1
      · have hdom0 : MeasureTheory.IntegrableOn (fun r : ℝ => C * (1 / (1 + r) ^ 5)) (Set.Ioi (0 : ℝ)) :=
          (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
        have hdom : MeasureTheory.Integrable (fun r : ℝ => C * (1 / (1 + r) ^ 5)) μ₂ :=
          hdom0.mono_set (Set.Ioi_subset_Ioi (le_of_lt ha_pos))
        have h_ae_eq : (fun r => ∫ s in Set.Ioc a b, ‖h (s, r)‖) =ᵐ[μ₂]
            (fun r => |f r| * (Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2))) := by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
          exact (h_slice_int r hr).2.2.1
        have hmeas_norm : MeasureTheory.AEStronglyMeasurable
            (fun r => ∫ s in Set.Ioc a b, ‖h (s, r)‖) μ₂ := by
          have hf_meas2 : MeasureTheory.AEStronglyMeasurable (fun r => |f r|) μ₂ :=
            ((hf_cont.mono (fun r (hr : a < r) => le_of_lt (lt_trans ha_pos hr))).abs).aestronglyMeasurable
              measurableSet_Ioi
          have hker_cont : Continuous (fun r : ℝ => Real.sqrt (r ^ 2 - a ^ 2) - Real.sqrt (r ^ 2 - (min b r) ^ 2)) :=
            ((continuous_pow 2).sub continuous_const).sqrt.sub
              (((continuous_pow 2).sub ((continuous_const.min continuous_id).pow 2)).sqrt)
          exact (hf_meas2.mul hker_cont.aestronglyMeasurable).congr h_ae_eq.symm
        refine hdom.mono' hmeas_norm ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))]
        exact (h_slice_int r hr).2.2.2
    rw [hK_eq, MeasureTheory.integral_integral_swap h_prod_int]
    have hswap_eq : ∫ r in Set.Ioi a, ∫ s in Set.Ioc a b, h (s, r) =
        ∫ r in Set.Ioi a, (f r * Real.sqrt (r ^ 2 - a ^ 2) -
          Set.indicator (Set.Ioi b) (fun r => f r * Real.sqrt (r ^ 2 - b ^ 2)) r) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [(h_slice_int r hr).2.1]
      by_cases hbr : b < r
      · have hmem : r ∈ Set.Ioi b := hbr
        rw [min_eq_left (le_of_lt hbr), Set.indicator_of_mem hmem]; ring
      · have hnot : r ∉ Set.Ioi b := hbr
        rw [min_eq_right (not_lt.mp hbr), sub_self, Real.sqrt_zero, sub_zero,
          Set.indicator_of_notMem hnot, sub_zero]
    have hint_Ga : MeasureTheory.IntegrableOn (fun r => f r * Real.sqrt (r ^ 2 - a ^ 2)) (Set.Ioi a) := by
      have hdom0 : MeasureTheory.IntegrableOn (fun r : ℝ => C * (1 / (1 + r) ^ 5)) (Set.Ioi (0 : ℝ)) :=
        (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
      have hdom : MeasureTheory.IntegrableOn (fun r : ℝ => C * (1 / (1 + r) ^ 5)) (Set.Ioi a) :=
        hdom0.mono_set (Set.Ioi_subset_Ioi (le_of_lt ha_pos))
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun r => f r * Real.sqrt (r ^ 2 - a ^ 2)) μ₂ :=
        ((hf_cont.mono (fun r (hr : a < r) => le_of_lt (lt_trans ha_pos hr))).aestronglyMeasurable
          measurableSet_Ioi).mul ((continuous_pow 2).sub continuous_const).sqrt.aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := lt_trans ha_pos hr
      have h1r_pos : 0 < 1 + r := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsqrt_le : Real.sqrt (r ^ 2 - a ^ 2) ≤ 1 + r := by
        calc Real.sqrt (r ^ 2 - a ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = r := Real.sqrt_sq (le_of_lt hr_pos)
          _ ≤ 1 + r := by linarith
      calc |f r| * Real.sqrt (r ^ 2 - a ^ 2)
          ≤ (C / (1 + r) ^ 6) * (1 + r) :=
            mul_le_mul (hf_decay r (le_of_lt hr_pos)) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = C * (1 / (1 + r) ^ 5) := by field_simp [ne_of_gt h1r_pos]
    have hint_Gb_on : MeasureTheory.IntegrableOn (fun r => f r * Real.sqrt (r ^ 2 - b ^ 2)) (Set.Ioi b) := by
      have hb_pos : 0 < b := lt_trans ha_pos hab
      have hdom0 : MeasureTheory.IntegrableOn (fun r : ℝ => C * (1 / (1 + r) ^ 5)) (Set.Ioi (0 : ℝ)) :=
        (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
      have hdom : MeasureTheory.IntegrableOn (fun r : ℝ => C * (1 / (1 + r) ^ 5)) (Set.Ioi b) :=
        hdom0.mono_set (Set.Ioi_subset_Ioi (le_of_lt hb_pos))
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun r => f r * Real.sqrt (r ^ 2 - b ^ 2))
          (MeasureTheory.volume.restrict (Set.Ioi b)) :=
        ((hf_cont.mono (fun r (hr : b < r) => le_of_lt (lt_trans hb_pos hr))).aestronglyMeasurable
          measurableSet_Ioi).mul ((continuous_pow 2).sub continuous_const).sqrt.aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := lt_trans hb_pos hr
      have h1r_pos : 0 < 1 + r := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsqrt_le : Real.sqrt (r ^ 2 - b ^ 2) ≤ 1 + r := by
        calc Real.sqrt (r ^ 2 - b ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = r := Real.sqrt_sq (le_of_lt hr_pos)
          _ ≤ 1 + r := by linarith
      calc |f r| * Real.sqrt (r ^ 2 - b ^ 2)
          ≤ (C / (1 + r) ^ 6) * (1 + r) :=
            mul_le_mul (hf_decay r (le_of_lt hr_pos)) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        _ = C * (1 / (1 + r) ^ 5) := by field_simp [ne_of_gt h1r_pos]
    have hint_Gb_ind : MeasureTheory.IntegrableOn
        (Set.indicator (Set.Ioi b) (fun r => f r * Real.sqrt (r ^ 2 - b ^ 2))) (Set.Ioi a) :=
      ((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hint_Gb_on).restrict
    rw [hswap_eq, MeasureTheory.integral_sub hint_Ga hint_Gb_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt hab))]
    dsimp only [G]; ring
  -- Step 3: Differentiate G(b) = G(a) + ∫ s in a..b, K s at p₀ > a using FTC!
  have hK_int : IntervalIntegrable K MeasureTheory.volume a p₀ := by
    have hcont_ap : ContinuousOn K (Set.Icc a p₀) :=
      hK_cont.mono (fun x hx => lt_of_lt_of_le ha_pos hx.1)
    exact hcont_ap.intervalIntegrable_of_Icc (by dsimp only [a]; linarith)
  have hK_meas : StronglyMeasurableAtFilter K (nhds p₀) MeasureTheory.volume :=
    hK_cont.stronglyMeasurableAtFilter isOpen_Ioi p₀ hp₀
  have hFTC_deriv : HasDerivAt (fun b => G a + ∫ s in a..b, K s) (K p₀) p₀ := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hK_int hK_meas
      (hK_cont.continuousAt (Ioi_mem_nhds hp₀))).const_add (G a)
  have hev : (fun b => G a + ∫ s in a..b, K s) =ᶠ[nhds p₀] G := by
    filter_upwards [Ioi_mem_nhds (show a < p₀ by dsimp only [a]; linarith)] with b hb
    rw [hFTC_eq b hb]; ring
  have hG_deriv : HasDerivAt G (K p₀) p₀ := hFTC_deriv.congr_of_eventuallyEq hev.symm
  have h2G := hG_deriv.const_mul 2
  have hval : 2 * K p₀ =
      -(p₀ * (2 * ∫ r in Set.Ioi p₀, r * (f r / r) / Real.sqrt (r ^ 2 - p₀ ^ 2))) := by
    dsimp only [K]
    have heq_int : ∫ r in Set.Ioi p₀, r * (f r / r) / Real.sqrt (r ^ 2 - p₀ ^ 2) =
        ∫ r in Set.Ioi p₀, f r / Real.sqrt (r ^ 2 - p₀ ^ 2) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr_pos : 0 < r := lt_trans hp₀ hr
      dsimp only
      rw [mul_div_cancel₀ _ (ne_of_gt hr_pos)]
    rw [heq_int]; ring
  rwa [hval] at h2G

private lemma t07_conjunct2 (P_r P_t ν g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hPr_diff : ContDiff ℝ 1 P_r) (hPt_diff : ContDiff ℝ 1 P_t)
    (hν_cont : ContinuousOn ν (Set.Ici 0)) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hjeans : ∀ r : ℝ, 0 < r → HasDerivAt P_r (-(2 / r) * (P_r r - P_t r) - ν r * g r) r)
    (hdecay : ∀ r : ℝ, 0 ≤ r →
      |P_r r| ≤ C / (1 + r) ^ 5 ∧ |P_t r| ≤ C / (1 + r) ^ 5 ∧
      |deriv P_r r| ≤ C / (1 + r) ^ 6 ∧ |deriv P_t r| ≤ C / (1 + r) ^ 6 ∧
      |ν r * g r| ≤ C / (1 + r) ^ 6)
    (haniso : ∀ r : ℝ, 0 < r → |P_r r - P_t r| ≤ C * r ^ 2 / (1 + r) ^ 7) :
    let H : ℝ → ℝ := fun r => if r = 0 then 0 else (P_r r - P_t r) / r ^ 2
    let T : ℝ → ℝ := abelOp P_t
    let Z : ℝ → ℝ := fun p => T p + 2 * ∫ r in Set.Ioi p, r * H r * Real.sqrt (r ^ 2 - p ^ 2)
    let R : ℝ → ℝ := fun p => T p + 2 * p ^ 2 * ∫ r in Set.Ioi p, r * H r / Real.sqrt (r ^ 2 - p ^ 2)
    let Q : ℝ → ℝ := fun p => R p + T p - Z p
    ∀ p : ℝ, 0 < p →
      Q p = projQOp ν g p ∧
      HasDerivAt Q (-(p * abelOp (fun r => ν r * g r / r) p)) p := by
  dsimp only
  let H : ℝ → ℝ := fun r => if r = 0 then 0 else (P_r r - P_t r) / r ^ 2
  have hQ_eq : ∀ p : ℝ, 0 < p →
      (abelOp P_t p + 2 * p ^ 2 * ∫ r in Set.Ioi p, r * H r / Real.sqrt (r ^ 2 - p ^ 2)) +
        abelOp P_t p -
        (abelOp P_t p + 2 * ∫ r in Set.Ioi p, r * H r * Real.sqrt (r ^ 2 - p ^ 2)) =
      projQOp ν g p := by
    intro p hp
    unfold abelOp projQOp
    rw [t07_abel_u_form hp P_t, t07_abel_u_form hp H, t07_moment_u_form hp H,
      t07_projQ_u_form hp (fun r => ν r * g r)]
    -- Integrability of P_t, H, u^2 H, P_r, and u^2/r * P_r' in u ∈ Ioi 0
    have hH_decay : ∀ r : ℝ, 0 < r → |H r| ≤ C / (1 + r) ^ 7 := by
      intro r hr
      dsimp only [H]
      simp only [ne_of_gt hr, ↓reduceIte, abs_div, abs_of_pos (sq_pos_of_pos hr)]
      calc |P_r r - P_t r| / r ^ 2
          ≤ (C * r ^ 2 / (1 + r) ^ 7) / r ^ 2 :=
            div_le_div_of_nonneg_right (haniso r hr) (sq_nonneg r)
        _ = C / (1 + r) ^ 7 := by field_simp [ne_of_gt hr]
    have hPt_int : MeasureTheory.IntegrableOn (fun u => P_t (Real.sqrt (p ^ 2 + u ^ 2))) (Set.Ioi (0 : ℝ)) := by
      have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => C * (1 / (1 + u) ^ 5)) (Set.Ioi (0 : ℝ)) :=
        (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
      refine hdom.mono' (hPt_diff.continuous.comp
        (Continuous.sqrt (continuous_const.add (continuous_pow 2)))).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have h1u_pos : 0 < 1 + u := by linarith
      have hsqrt_ge : u ≤ Real.sqrt (p ^ 2 + u ^ 2) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
          _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rw [Real.norm_eq_abs]
      calc |P_t (Real.sqrt (p ^ 2 + u ^ 2))|
          ≤ C / (1 + Real.sqrt (p ^ 2 + u ^ 2)) ^ 5 := (hdecay _ (Real.sqrt_nonneg _)).2.1
        _ ≤ C / (1 + u) ^ 5 :=
            div_le_div_of_nonneg_left hC (pow_pos h1u_pos 5)
              (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 5)
        _ = C * (1 / (1 + u) ^ 5) := by ring
    have hH_cont_u : Continuous (fun u : ℝ => H (Real.sqrt (p ^ 2 + u ^ 2))) := by
      have heq : (fun u : ℝ => H (Real.sqrt (p ^ 2 + u ^ 2))) =
          (fun u : ℝ => (P_r (Real.sqrt (p ^ 2 + u ^ 2)) - P_t (Real.sqrt (p ^ 2 + u ^ 2))) /
            (Real.sqrt (p ^ 2 + u ^ 2)) ^ 2) := by
        ext u
        dsimp only [H]
        have hne : Real.sqrt (p ^ 2 + u ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        simp only [hne, ↓reduceIte]
      rw [heq]
      have hsq : Continuous (fun u : ℝ => Real.sqrt (p ^ 2 + u ^ 2)) :=
        Continuous.sqrt (continuous_const.add (continuous_pow 2))
      exact ((hPr_diff.continuous.comp hsq).sub (hPt_diff.continuous.comp hsq)).div
        (hsq.pow 2) (fun u => pow_ne_zero 2 (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
    have hH_int : MeasureTheory.IntegrableOn (fun u => H (Real.sqrt (p ^ 2 + u ^ 2))) (Set.Ioi (0 : ℝ)) := by
      have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => C * (1 / (1 + u) ^ 7)) (Set.Ioi (0 : ℝ)) :=
        (t07_integrableOn_Ioi_inv_one_add_pow 7 (by norm_num)).const_mul C
      refine hdom.mono' hH_cont_u.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have h1u_pos : 0 < 1 + u := by linarith
      have hsqrt_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_ge : u ≤ Real.sqrt (p ^ 2 + u ^ 2) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
          _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rw [Real.norm_eq_abs]
      calc |H (Real.sqrt (p ^ 2 + u ^ 2))|
          ≤ C / (1 + Real.sqrt (p ^ 2 + u ^ 2)) ^ 7 := hH_decay _ hsqrt_pos
        _ ≤ C / (1 + u) ^ 7 :=
            div_le_div_of_nonneg_left hC (pow_pos h1u_pos 7)
              (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 7)
        _ = C * (1 / (1 + u) ^ 7) := by ring
    have hu2H_int : MeasureTheory.IntegrableOn (fun u => u ^ 2 * H (Real.sqrt (p ^ 2 + u ^ 2))) (Set.Ioi (0 : ℝ)) := by
      have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => C * (1 / (1 + u) ^ 5)) (Set.Ioi (0 : ℝ)) :=
        (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
      refine hdom.mono' ((continuous_pow 2).mul hH_cont_u).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have h1u_pos : 0 < 1 + u := by linarith
      have hsqrt_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_ge : u ≤ Real.sqrt (p ^ 2 + u ^ 2) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
          _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u)]
      have hH_le : |H (Real.sqrt (p ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 7 := by
        calc |H (Real.sqrt (p ^ 2 + u ^ 2))|
            ≤ C / (1 + Real.sqrt (p ^ 2 + u ^ 2)) ^ 7 := hH_decay _ hsqrt_pos
          _ ≤ C / (1 + u) ^ 7 :=
              div_le_div_of_nonneg_left hC (pow_pos h1u_pos 7)
                (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 7)
      calc u ^ 2 * |H (Real.sqrt (p ^ 2 + u ^ 2))|
          ≤ (1 + u) ^ 2 * (C / (1 + u) ^ 7) :=
            mul_le_mul (by nlinarith) hH_le (abs_nonneg _) (sq_nonneg _)
        _ = C * (1 / (1 + u) ^ 5) := by field_simp [ne_of_gt h1u_pos]
    -- IBP on ψ u = u * P_r (√(p² + u²))
    let ψ : ℝ → ℝ := fun u => u * P_r (Real.sqrt (p ^ 2 + u ^ 2))
    let ψ₁ : ℝ → ℝ := fun u => P_r (Real.sqrt (p ^ 2 + u ^ 2))
    let ψ₂ : ℝ → ℝ := fun u => (u ^ 2 / Real.sqrt (p ^ 2 + u ^ 2)) * deriv P_r (Real.sqrt (p ^ 2 + u ^ 2))
    have hψ₁_int : MeasureTheory.IntegrableOn ψ₁ (Set.Ioi (0 : ℝ)) := by
      have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => C * (1 / (1 + u) ^ 5)) (Set.Ioi (0 : ℝ)) :=
        (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
      refine hdom.mono' (hPr_diff.continuous.comp
        (Continuous.sqrt (continuous_const.add (continuous_pow 2)))).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have h1u_pos : 0 < 1 + u := by linarith
      have hsqrt_ge : u ≤ Real.sqrt (p ^ 2 + u ^ 2) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
          _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      dsimp only [ψ₁]
      rw [Real.norm_eq_abs]
      calc |P_r (Real.sqrt (p ^ 2 + u ^ 2))|
          ≤ C / (1 + Real.sqrt (p ^ 2 + u ^ 2)) ^ 5 := (hdecay _ (Real.sqrt_nonneg _)).1
        _ ≤ C / (1 + u) ^ 5 :=
            div_le_div_of_nonneg_left hC (pow_pos h1u_pos 5)
              (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 5)
        _ = C * (1 / (1 + u) ^ 5) := by ring
    have hψ₂_int : MeasureTheory.IntegrableOn ψ₂ (Set.Ioi (0 : ℝ)) := by
      have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => C * (1 / (1 + u) ^ 5)) (Set.Ioi (0 : ℝ)) :=
        (t07_integrableOn_Ioi_inv_one_add_pow 5 (by norm_num)).const_mul C
      have hmeas : MeasureTheory.AEStronglyMeasurable ψ₂
          (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
        have hsq : Continuous (fun u : ℝ => Real.sqrt (p ^ 2 + u ^ 2)) :=
          Continuous.sqrt (continuous_const.add (continuous_pow 2))
        have h1 : Continuous (fun u : ℝ => u ^ 2 / Real.sqrt (p ^ 2 + u ^ 2)) :=
          (continuous_pow 2).div hsq (fun u => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
        have h2 : Continuous (fun u : ℝ => deriv P_r (Real.sqrt (p ^ 2 + u ^ 2))) :=
          (hPr_diff.continuous_deriv le_rfl).comp hsq
        exact (h1.mul h2).aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have h1u_pos : 0 < 1 + u := by linarith
      have hsqrt_pos : 0 < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsqrt_ge : u ≤ Real.sqrt (p ^ 2 + u ^ 2) := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
          _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      dsimp only [ψ₂]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg u) (le_of_lt hsqrt_pos))]
      have hPr'_le : |deriv P_r (Real.sqrt (p ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 6 := by
        calc |deriv P_r (Real.sqrt (p ^ 2 + u ^ 2))|
            ≤ C / (1 + Real.sqrt (p ^ 2 + u ^ 2)) ^ 6 := (hdecay _ (Real.sqrt_nonneg _)).2.2.1
          _ ≤ C / (1 + u) ^ 6 :=
              div_le_div_of_nonneg_left hC (pow_pos h1u_pos 6)
                (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 6)
      have hu_div : u ^ 2 / Real.sqrt (p ^ 2 + u ^ 2) ≤ 1 + u := by
        rw [div_le_iff₀ hsqrt_pos]; nlinarith
      calc (u ^ 2 / Real.sqrt (p ^ 2 + u ^ 2)) * |deriv P_r (Real.sqrt (p ^ 2 + u ^ 2))|
          ≤ (1 + u) * (C / (1 + u) ^ 6) :=
            mul_le_mul hu_div hPr'_le (abs_nonneg _) (le_of_lt h1u_pos)
        _ = C * (1 / (1 + u) ^ 5) := by field_simp [ne_of_gt h1u_pos]
    have hψ_ibp : (∫ u in Set.Ioi (0 : ℝ), ψ₁ u) + (∫ u in Set.Ioi (0 : ℝ), ψ₂ u) = 0 := by
      rw [← MeasureTheory.integral_add hψ₁_int hψ₂_int]
      have hcont : ContinuousOn ψ (Set.Ici 0) :=
        (continuous_id.mul (hPr_diff.continuous.comp
          (Continuous.sqrt (continuous_const.add (continuous_pow 2))))).continuousOn
      have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt ψ (ψ₁ u + ψ₂ u) u := by
        intro u hu
        have hpos : 0 < p ^ 2 + u ^ 2 := by positivity
        have hinner : HasDerivAt (fun x => Real.sqrt (p ^ 2 + x ^ 2))
            (u / Real.sqrt (p ^ 2 + u ^ 2)) u := by
          have h1 : HasDerivAt (fun x => p ^ 2 + x ^ 2) (2 * u) u := by
            simpa using (hasDerivAt_pow 2 u).const_add (p ^ 2)
          have h2 := h1.sqrt (ne_of_gt hpos)
          have hval : 2 * u / (2 * Real.sqrt (p ^ 2 + u ^ 2)) = u / Real.sqrt (p ^ 2 + u ^ 2) := by
            field_simp
          rwa [hval] at h2
        have hcomp := (hPr_diff.differentiable one_ne_zero (Real.sqrt (p ^ 2 + u ^ 2))).hasDerivAt.comp u hinner
        have hprod := (hasDerivAt_id u).mul hcomp
        dsimp only [Function.comp_def, id_eq] at hprod
        have hval : 1 * P_r (Real.sqrt (p ^ 2 + u ^ 2)) +
            u * (deriv P_r (Real.sqrt (p ^ 2 + u ^ 2)) * (u / Real.sqrt (p ^ 2 + u ^ 2))) =
            ψ₁ u + ψ₂ u := by dsimp only [ψ₁, ψ₂]; ring
        rw [hval] at hprod
        exact hprod
      have hlim : Filter.Tendsto ψ Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_
          ((tendsto_const_nhds (x := C)).div_atTop
            (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id))
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
        have h1u_pos : 0 < 1 + u := by linarith
        have hsqrt_ge : u ≤ Real.sqrt (p ^ 2 + u ^ 2) := by
          calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu)).symm
            _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        dsimp only [ψ]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu]
        have hPr_le : |P_r (Real.sqrt (p ^ 2 + u ^ 2))| ≤ C / (1 + u) ^ 5 := by
          calc |P_r (Real.sqrt (p ^ 2 + u ^ 2))|
              ≤ C / (1 + Real.sqrt (p ^ 2 + u ^ 2)) ^ 5 := (hdecay _ (Real.sqrt_nonneg _)).1
            _ ≤ C / (1 + u) ^ 5 :=
                div_le_div_of_nonneg_left hC (pow_pos h1u_pos 5)
                  (pow_le_pow_left₀ (le_of_lt h1u_pos) (by linarith) 5)
        have hpow3 : (1 : ℝ) ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
        calc u * |P_r (Real.sqrt (p ^ 2 + u ^ 2))|
            ≤ (1 + u) * (C / (1 + u) ^ 5) :=
              mul_le_mul (by linarith) hPr_le (abs_nonneg _) (le_of_lt h1u_pos)
          _ = C / ((1 + u) * (1 + u) ^ 3) := by field_simp [ne_of_gt h1u_pos]
          _ ≤ C / (1 + u) := by
              have hle : 1 + u ≤ (1 + u) * (1 + u) ^ 3 := by nlinarith
              exact div_le_div_of_nonneg_left hC h1u_pos hle
      have h0 : ψ 0 = 0 := by dsimp only [ψ]; rw [zero_mul]
      rw [t07_integral_Ioi_deriv_eq_sub hcont hderiv (hψ₁_int.add hψ₂_int) hlim, h0, sub_zero]
    -- Pointwise Jeans equation: (u² / r) ν(r) g(r) = -ψ₂(u) - 2 u² H(r)
    have hpt_jeans : ∀ u ∈ Set.Ioi (0 : ℝ),
        (u ^ 2 / Real.sqrt (p ^ 2 + u ^ 2)) *
          (ν (Real.sqrt (p ^ 2 + u ^ 2)) * g (Real.sqrt (p ^ 2 + u ^ 2))) =
        -ψ₂ u - 2 * (u ^ 2 * H (Real.sqrt (p ^ 2 + u ^ 2))) := by
      intro u _
      set r : ℝ := Real.sqrt (p ^ 2 + u ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hPr' := (hjeans r hr_pos).deriv
      have hHr : H r = (P_r r - P_t r) / r ^ 2 := by
        dsimp only [H]; simp only [ne_of_gt hr_pos, ↓reduceIte]
      have hνg : ν r * g r = -deriv P_r r - 2 * r * H r := by
        rw [hPr', hHr]
        field_simp [ne_of_gt hr_pos]; ring
      dsimp only [ψ₂]
      change (u ^ 2 / r) * (ν r * g r) = -((u ^ 2 / r) * deriv P_r r) - 2 * (u ^ 2 * H r)
      rw [hνg]
      field_simp [ne_of_gt hr_pos]
    have hpt_Pr : ∀ u ∈ Set.Ioi (0 : ℝ),
        ψ₁ u = P_t (Real.sqrt (p ^ 2 + u ^ 2)) +
          p ^ 2 * H (Real.sqrt (p ^ 2 + u ^ 2)) +
          u ^ 2 * H (Real.sqrt (p ^ 2 + u ^ 2)) := by
      intro u _
      set r : ℝ := Real.sqrt (p ^ 2 + u ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr2 : r ^ 2 = p ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hHr : H r = (P_r r - P_t r) / r ^ 2 := by
        dsimp only [H]; simp only [ne_of_gt hr_pos, ↓reduceIte]
      dsimp only [ψ₁]
      change P_r r = P_t r + p ^ 2 * H r + u ^ 2 * H r
      rw [hHr]
      have hne : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr_pos)
      calc P_r r = P_t r + r ^ 2 * ((P_r r - P_t r) / r ^ 2) := by field_simp [hne]; ring
        _ = P_t r + (p ^ 2 + u ^ 2) * ((P_r r - P_t r) / r ^ 2) := by rw [hr2]
        _ = P_t r + p ^ 2 * ((P_r r - P_t r) / r ^ 2) + u ^ 2 * ((P_r r - P_t r) / r ^ 2) := by ring
    have h_projQ_eval :
        (∫ u in Set.Ioi (0 : ℝ),
          (u ^ 2 / Real.sqrt (p ^ 2 + u ^ 2)) *
            (ν (Real.sqrt (p ^ 2 + u ^ 2)) * g (Real.sqrt (p ^ 2 + u ^ 2)))) =
        (∫ u in Set.Ioi (0 : ℝ), P_t (Real.sqrt (p ^ 2 + u ^ 2))) +
        p ^ 2 * (∫ u in Set.Ioi (0 : ℝ), H (Real.sqrt (p ^ 2 + u ^ 2))) -
        (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * H (Real.sqrt (p ^ 2 + u ^ 2))) := by
      have hψ₂_neg : MeasureTheory.IntegrableOn (fun u => -ψ₂ u) (Set.Ioi (0 : ℝ)) := hψ₂_int.neg
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt_jeans,
        MeasureTheory.integral_sub hψ₂_neg (hu2H_int.const_mul 2),
        MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
      have hneg_ψ₂ : -(∫ u in Set.Ioi (0 : ℝ), ψ₂ u) = ∫ u in Set.Ioi (0 : ℝ), ψ₁ u := by linarith
      have hsum1 : MeasureTheory.IntegrableOn
          (fun u => P_t (Real.sqrt (p ^ 2 + u ^ 2)) + p ^ 2 * H (Real.sqrt (p ^ 2 + u ^ 2)))
          (Set.Ioi (0 : ℝ)) := hPt_int.add (hH_int.const_mul (p ^ 2))
      rw [hneg_ψ₂, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt_Pr,
        MeasureTheory.integral_add hsum1 hu2H_int,
        MeasureTheory.integral_add hPt_int (hH_int.const_mul (p ^ 2)),
        MeasureTheory.integral_const_mul]
      ring
    rw [h_projQ_eval]
    ring
  intro p hp
  refine ⟨hQ_eq p hp, ?_⟩
  have hd_proj := t07_hasDerivAt_projQOp hC (hν_cont.mul hg_cont)
    (fun r hr => (hdecay r hr).2.2.2.2) hp
  have hev : (fun s => 2 * ∫ r in Set.Ioi s, (ν r * g r) * Real.sqrt (r ^ 2 - s ^ 2)) =ᶠ[nhds p]
      (fun s => (abelOp P_t s + 2 * s ^ 2 * ∫ r in Set.Ioi s, r * H r / Real.sqrt (r ^ 2 - s ^ 2)) +
        abelOp P_t s -
        (abelOp P_t s + 2 * ∫ r in Set.Ioi s, r * H r * Real.sqrt (r ^ 2 - s ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hp] with s hs
    exact (hQ_eq s hs).symm
  have hd_Q := hd_proj.congr_of_eventuallyEq hev.symm
  exact hd_Q

private lemma t07_conjunct3 (θ : ℝ) (R T Z : ℝ → ℝ) (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1) :
    let U : ℝ → ℝ := fun p => T p - Z p
    ContinuousOn U (Set.Ici 0) →
    ContinuousOn (fun p => dirPress θ R T p - Z p) (Set.Ici 0) →
    (∀ p : ℝ, 0 < p → HasDerivAt U ((R p - T p) / p) p) →
    ∀ p : ℝ, 0 < p →
      U p = volterraH θ (fun s => dirPress θ R T s - Z s) p ∧
      R p + T p - Z p = Z p + 2 * U p + (dirPress θ R T p - Z p - U p) / θ := by
  dsimp only
  intro hU_cont hD_cont hU_deriv p hp
  constructor
  · unfold volterraH
    let V : ℝ → ℝ := fun t => t * (T (p * t ^ θ) - Z (p * t ^ θ))
    have hpow_cont : ContinuousOn (fun t : ℝ => p * t ^ θ) (Set.Icc 0 1) :=
      continuousOn_const.mul
        ((Continuous.rpow_const continuous_id fun _ => Or.inr (le_of_lt hθ0)).continuousOn)
    have hpow_maps : Set.MapsTo (fun t : ℝ => p * t ^ θ) (Set.Icc 0 1) (Set.Ici 0) := by
      intro t ht
      exact mul_nonneg (le_of_lt hp) (Real.rpow_nonneg ht.1 θ)
    have hV_cont : ContinuousOn V (Set.Icc 0 1) :=
      continuousOn_id.mul (hU_cont.comp hpow_cont hpow_maps)
    have hV_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt V (dirPress θ R T (p * t ^ θ) - Z (p * t ^ θ)) t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have hs_pos : 0 < p * t ^ θ := mul_pos hp (Real.rpow_pos_of_pos ht_pos θ)
      have hinner : HasDerivAt (fun x => p * x ^ θ) (p * (θ * t ^ (θ - 1))) t := by
        simpa using ((hasDerivAt_id t).rpow_const (p := θ) (Or.inl (ne_of_gt ht_pos))).const_mul p
      have hcomp := (hU_deriv (p * t ^ θ) hs_pos).comp t hinner
      have hprod := (hasDerivAt_id t).mul hcomp
      dsimp only [Function.comp_def, id_eq] at hprod
      have ht_pow : t * t ^ (θ - 1) = t ^ θ := by
        conv_lhs => lhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      have hval : 1 * (T (p * t ^ θ) - Z (p * t ^ θ)) +
          t * ((R (p * t ^ θ) - T (p * t ^ θ)) / (p * t ^ θ) * (p * (θ * t ^ (θ - 1)))) =
          dirPress θ R T (p * t ^ θ) - Z (p * t ^ θ) := by
        unfold dirPress
        have h1 : t * ((R (p * t ^ θ) - T (p * t ^ θ)) / (p * t ^ θ) * (p * (θ * t ^ (θ - 1)))) =
            θ * (R (p * t ^ θ) - T (p * t ^ θ)) * ((t * t ^ (θ - 1)) / t ^ θ) * (p / p) := by ring
        rw [h1, ht_pow, div_self (ne_of_gt (Real.rpow_pos_of_pos ht_pos θ)),
          div_self (ne_of_gt hp)]
        ring
      rw [hval] at hprod
      exact hprod
    have hint : IntervalIntegrable (fun t => dirPress θ R T (p * t ^ θ) - Z (p * t ^ θ))
        MeasureTheory.volume 0 1 :=
      (hD_cont.comp hpow_cont hpow_maps).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hV_cont hV_deriv hint]
    dsimp only [V]
    rw [Real.one_rpow, mul_one, one_mul, zero_mul, sub_zero]
  · unfold dirPress
    field_simp [ne_of_gt hθ0]
    ring

private lemma t07_conjunct4 (θ : ℝ) (_hθ0 : 0 < θ) (_hθ1 : θ ≤ 1) :
    (∀ (F : ℝ → ℝ) (M p : ℝ), 0 ≤ M → 0 ≤ p →
      ContinuousOn F (Set.Ici 0) → (∀ s : ℝ, 0 ≤ s → |F s| ≤ M) →
      |volterraH θ F p| ≤ M) ∧
    ∀ p : ℝ, volterraH θ (fun _ => 1) p = 1 := by
  constructor
  · intro F M p hM hp _hF_cont hF_bound
    unfold volterraH
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
      (f := fun t => F (p * t ^ θ)) (fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [Real.norm_eq_abs]
        exact hF_bound (p * t ^ θ) (mul_nonneg hp (Real.rpow_nonneg (le_of_lt ht.1) θ)))
    simpa [Real.norm_eq_abs] using hnorm
  · intro p
    unfold volterraH
    simp

private lemma t07_conjunct5 :
    ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos φ) ^ 2 = 1 / 2) ∧
    (∀ (R T Z : ℝ → ℝ) (p : ℝ), R p + T p - Z p = 2 * dirPress (1 / 2) R T p - Z p) ∧
    (∀ (R T Z : ℝ → ℝ) (p : ℝ), 0 < p →
      ContinuousOn (fun s => T s - Z s) (Set.Ici 0) →
      Filter.Tendsto (fun s => T s - Z s) Filter.atTop (nhds 0) →
      (∀ s : ℝ, 0 < s → HasDerivAt (fun x => T x - Z x) ((R s - T s) / s) s) →
      MeasureTheory.IntegrableOn (fun t => (R t - T t) / t) (Set.Ioi p) →
      R p + T p - Z p = R p - ∫ t in Set.Ioi p, (R t - T t) / t) ∧
    (∀ (R T Z : ℝ → ℝ),
      let U : ℝ → ℝ := fun s => T s - Z s
      ContinuousOn U (Set.Ici 0) →
      Filter.Tendsto (fun s => s ^ 2 * U s) Filter.atTop (nhds 0) →
      (∀ s : ℝ, 0 < s → HasDerivAt U ((R s - T s) / s) s) →
      MeasureTheory.IntegrableOn (fun p => p * (R p + T p - 2 * Z p)) (Set.Ioi 0) →
      ∫ p in Set.Ioi (0 : ℝ), p * (R p + T p - 2 * Z p) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1 / (2π)) ∫_0^{2π} cos² φ dφ = 1/2
    let F : ℝ → ℝ := fun φ => (φ + Real.sin φ * Real.cos φ) / 2
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F ((Real.cos φ) ^ 2) φ := by
      intro φ _
      have h1 : HasDerivAt (fun x => Real.sin x * Real.cos x)
          (Real.cos φ * Real.cos φ + Real.sin φ * (-Real.sin φ)) φ :=
        (Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)
      have h2 := ((hasDerivAt_id φ).add h1).div_const 2
      have hval : (1 + (Real.cos φ * Real.cos φ + Real.sin φ * -Real.sin φ)) / 2 =
          (Real.cos φ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq φ]
      rwa [hval] at h2
    have hint : IntervalIntegrable (fun φ => (Real.cos φ) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    rw [Real.sin_two_pi, Real.sin_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  · -- R + T - Z = 2 D_{1/2} - Z
    intro R T Z p
    unfold dirPress
    ring
  · -- Pure-2D formula: R p + T p - Z p = R p - ∫_{Ioi p} (R t - T t) / t
    intro R T Z p hp hU_cont hU_lim hU_deriv hint
    have hcont_p : ContinuousOn (fun s => T s - Z s) (Set.Ici p) :=
      hU_cont.mono (fun s hs => le_trans (le_of_lt hp) hs)
    have hderiv_p : ∀ s : ℝ, p < s → HasDerivAt (fun x => T x - Z x) ((R s - T s) / s) s :=
      fun s hs => hU_deriv s (lt_trans hp hs)
    have heq := t07_integral_Ioi_deriv_eq_sub hcont_p hderiv_p hint hU_lim
    linarith
  · -- Null identity: ∫_{Ioi 0} p (R + T - 2 Z) = 0
    intro R T Z
    dsimp only
    intro hU_cont hlim hU_deriv hint
    let F : ℝ → ℝ := fun s => s ^ 2 * (T s - Z s)
    have hF_cont : ContinuousOn F (Set.Ici 0) :=
      (continuous_pow 2).continuousOn.mul hU_cont
    have hF_deriv : ∀ s : ℝ, 0 < s → HasDerivAt F (s * (R s + T s - 2 * Z s)) s := by
      intro s hs
      have h1 : HasDerivAt (fun x => x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h2 := h1.mul (hU_deriv s hs)
      have hval : 2 * s * (T s - Z s) + s ^ 2 * ((R s - T s) / s) =
          s * (R s + T s - 2 * Z s) := by
        field_simp [ne_of_gt hs]; ring
      rwa [hval] at h2
    have h0 : F 0 = 0 := by dsimp only [F]; simp
    rw [t07_integral_Ioi_deriv_eq_sub hF_cont hF_deriv hint hlim, h0, sub_zero]

/-- Target 07 (Theorem 4 Part 1, Eqs. (9)–(10)): Exact projected-Jeans identities
`R - T = p (T - Z)'` and `R' + (R - T)/p = -p 𝒜[ν g / r]`, scalar force integral
`Q = R + T - Z = 2 ∫_p^∞ ν g √(r² - p²) dr`, bounded Volterra closure `U = H_θ(D_θ - Z)`
with operator norm `1` for all `θ ∈ (0, 1]`, fixed-Cartesian algebraic shortcut
`Q = 2 D_(1/2) - Z`, zero-spectroscopy pure-2D formula, and model-free kinematic-distance
null identity. -/
theorem t07_projected_jeans_volterra_and_cartesian_closure :
    (∀ (P_t H : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      ContinuousOn P_t (Set.Ici 0) → ContDiff ℝ 1 H →
      (∀ r : ℝ, 0 ≤ r →
        |P_t r| ≤ C / (1 + r) ^ 5 ∧ |H r| ≤ C / (1 + r) ^ 6 ∧
        |deriv H r| ≤ C / (1 + r) ^ 7) →
      let T : ℝ → ℝ := abelOp P_t
      let Z : ℝ → ℝ := fun p => T p + 2 * ∫ r in Set.Ioi p, r * H r * Real.sqrt (r ^ 2 - p ^ 2)
      let R : ℝ → ℝ := fun p => T p + 2 * p ^ 2 * ∫ r in Set.Ioi p, r * H r / Real.sqrt (r ^ 2 - p ^ 2)
      ∀ p : ℝ, 0 < p →
        HasDerivAt (fun s => T s - Z s) ((R p - T p) / p) p ∧
        R p - T p = p * deriv (fun s => T s - Z s) p) ∧
    (∀ (P_r P_t ν g : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      ContDiff ℝ 1 P_r → ContDiff ℝ 1 P_t →
      ContinuousOn ν (Set.Ici 0) → ContinuousOn g (Set.Ici 0) →
      (∀ r : ℝ, 0 < r → HasDerivAt P_r (-(2 / r) * (P_r r - P_t r) - ν r * g r) r) →
      (∀ r : ℝ, 0 ≤ r →
        |P_r r| ≤ C / (1 + r) ^ 5 ∧ |P_t r| ≤ C / (1 + r) ^ 5 ∧
        |deriv P_r r| ≤ C / (1 + r) ^ 6 ∧ |deriv P_t r| ≤ C / (1 + r) ^ 6 ∧
        |ν r * g r| ≤ C / (1 + r) ^ 6) →
      (∀ r : ℝ, 0 < r → |P_r r - P_t r| ≤ C * r ^ 2 / (1 + r) ^ 7) →
      let H : ℝ → ℝ := fun r => if r = 0 then 0 else (P_r r - P_t r) / r ^ 2
      let T : ℝ → ℝ := abelOp P_t
      let Z : ℝ → ℝ := fun p => T p + 2 * ∫ r in Set.Ioi p, r * H r * Real.sqrt (r ^ 2 - p ^ 2)
      let R : ℝ → ℝ := fun p => T p + 2 * p ^ 2 * ∫ r in Set.Ioi p, r * H r / Real.sqrt (r ^ 2 - p ^ 2)
      let Q : ℝ → ℝ := fun p => R p + T p - Z p
      ∀ p : ℝ, 0 < p →
        Q p = projQOp ν g p ∧
        HasDerivAt Q (-(p * abelOp (fun r => ν r * g r / r) p)) p) ∧
    (∀ (θ : ℝ) (R T Z : ℝ → ℝ), 0 < θ → θ ≤ 1 →
      let U : ℝ → ℝ := fun p => T p - Z p
      ContinuousOn U (Set.Ici 0) →
      ContinuousOn (fun p => dirPress θ R T p - Z p) (Set.Ici 0) →
      (∀ p : ℝ, 0 < p → HasDerivAt U ((R p - T p) / p) p) →
      ∀ p : ℝ, 0 < p →
        U p = volterraH θ (fun s => dirPress θ R T s - Z s) p ∧
        R p + T p - Z p = Z p + 2 * U p + (dirPress θ R T p - Z p - U p) / θ) ∧
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      (∀ (F : ℝ → ℝ) (M p : ℝ), 0 ≤ M → 0 ≤ p →
        ContinuousOn F (Set.Ici 0) → (∀ s : ℝ, 0 ≤ s → |F s| ≤ M) →
        |volterraH θ F p| ≤ M) ∧
      ∀ p : ℝ, volterraH θ (fun _ => 1) p = 1) ∧
    (((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos φ) ^ 2 = 1 / 2) ∧
      (∀ (R T Z : ℝ → ℝ) (p : ℝ), R p + T p - Z p = 2 * dirPress (1 / 2) R T p - Z p) ∧
      (∀ (R T Z : ℝ → ℝ) (p : ℝ), 0 < p →
        ContinuousOn (fun s => T s - Z s) (Set.Ici 0) →
        Filter.Tendsto (fun s => T s - Z s) Filter.atTop (nhds 0) →
        (∀ s : ℝ, 0 < s → HasDerivAt (fun x => T x - Z x) ((R s - T s) / s) s) →
        MeasureTheory.IntegrableOn (fun t => (R t - T t) / t) (Set.Ioi p) →
        R p + T p - Z p = R p - ∫ t in Set.Ioi p, (R t - T t) / t) ∧
      (∀ (R T Z : ℝ → ℝ),
        let U : ℝ → ℝ := fun s => T s - Z s
        ContinuousOn U (Set.Ici 0) →
        Filter.Tendsto (fun s => s ^ 2 * U s) Filter.atTop (nhds 0) →
        (∀ s : ℝ, 0 < s → HasDerivAt U ((R s - T s) / s) s) →
        MeasureTheory.IntegrableOn (fun p => p * (R p + T p - 2 * Z p)) (Set.Ioi 0) →
        ∫ p in Set.Ioi (0 : ℝ), p * (R p + T p - 2 * Z p) = 0)) :=
  ⟨t07_conjunct1, t07_conjunct2, t07_conjunct3, t07_conjunct4, t07_conjunct5⟩

end GalaxyAstrometry
