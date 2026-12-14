-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators

private lemma t11_unique_root (s : ℕ) (θ ε : ℝ) (hs : 1 ≤ s) (hθ0 : 0 ≤ θ)
    (_hθ1 : θ ≤ 1) (hε : 0 < ε) :
    ∃! h : ℝ, 0 < h ∧ h ^ ((s : ℝ) + 3 / 2) * (θ + h) = ε := by
  let f : ℝ → ℝ := fun x => x ^ ((s : ℝ) + 3 / 2) * (θ + x)
  have hs32_pos : (0 : ℝ) < (s : ℝ) + 3 / 2 := by positivity
  have hf_strict : StrictMonoOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    dsimp only [f]
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
    have hpow : x ^ ((s : ℝ) + 3 / 2) < y ^ ((s : ℝ) + 3 / 2) :=
      Real.rpow_lt_rpow hx0 hxy hs32_pos
    have h1 : x ^ ((s : ℝ) + 3 / 2) * (θ + x) ≤ x ^ ((s : ℝ) + 3 / 2) * (θ + y) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0 _)
    have h2 : x ^ ((s : ℝ) + 3 / 2) * (θ + y) < y ^ ((s : ℝ) + 3 / 2) * (θ + y) :=
      mul_lt_mul_of_pos_right hpow (by linarith)
    exact lt_of_le_of_lt h1 h2
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 + ε)) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ ((s : ℝ) + 3 / 2)) (Set.Icc 0 (1 + ε)) :=
      (Continuous.rpow_const continuous_id fun _ => Or.inr (le_of_lt hs32_pos)).continuousOn
    exact h1.mul (continuousOn_const.add continuousOn_id)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Real.zero_rpow (ne_of_gt hs32_pos), zero_mul]
  have hf_hi : ε ≤ f (1 + ε) := by
    dsimp only [f]
    have h1 : (1 : ℝ) ≤ (1 + ε) ^ ((s : ℝ) + 3 / 2) :=
      Real.one_le_rpow (by linarith) (le_of_lt hs32_pos)
    nlinarith
  have hmem : ε ∈ Set.Icc (f 0) (f (1 + ε)) := ⟨by linarith, hf_hi⟩
  obtain ⟨h, hh_icc, hfh⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1 + ε) hf_cont hmem
  have hh_pos : 0 < h := by
    rcases eq_or_lt_of_le hh_icc.1 with rfl | hlt
    · rw [hf0] at hfh; linarith
    · exact hlt
  refine ⟨h, ⟨hh_pos, hfh⟩, fun h' hh' => ?_⟩
  exact hf_strict.injOn (le_of_lt hh'.1) (le_of_lt hh_pos) (hh'.2.trans hfh.symm)

private lemma t11_root_regime_bounds (s : ℕ) (θ ε h : ℝ)
    (hs : 1 ≤ s) (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    (heq : h ^ ((s : ℝ) + 3 / 2) * (θ + h) = ε) :
    (θ = 0 → h ^ (s : ℝ) = ε ^ ((s : ℝ) / ((s : ℝ) + 5 / 2))) ∧
    (0 < θ →
      (1 / 2 : ℝ) * min ((ε / θ) ^ (1 / ((s : ℝ) + 3 / 2))) (ε ^ (1 / ((s : ℝ) + 5 / 2))) ≤ h ∧
      h ≤ min ((ε / θ) ^ (1 / ((s : ℝ) + 3 / 2))) (ε ^ (1 / ((s : ℝ) + 5 / 2)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hs
  have hs32_pos : (0 : ℝ) < (s : ℝ) + 3 / 2 := by linarith
  have hs52_pos : (0 : ℝ) < (s : ℝ) + 5 / 2 := by linarith
  constructor
  · intro hθ
    subst hθ
    rw [zero_add] at heq
    have hpow : h ^ ((s : ℝ) + 5 / 2) = ε := by
      have h1 : h ^ ((s : ℝ) + 3 / 2) * h = h ^ ((s : ℝ) + 5 / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one h]
        rw [← Real.rpow_add hh]; congr 1; ring
      linarith
    have hh_eq : h = ε ^ (1 / ((s : ℝ) + 5 / 2)) := by
      have h1 := congrArg (fun x => x ^ (1 / ((s : ℝ) + 5 / 2))) hpow
      rwa [← Real.rpow_mul (le_of_lt hh), mul_one_div_cancel (ne_of_gt hs52_pos),
        Real.rpow_one] at h1
    rw [hh_eq, ← Real.rpow_mul (le_of_lt hε)]
    congr 1; ring
  · intro hθ_pos
    set M : ℝ := min ((ε / θ) ^ (1 / ((s : ℝ) + 3 / 2))) (ε ^ (1 / ((s : ℝ) + 5 / 2)))
    have hM_le1 : M ≤ (ε / θ) ^ (1 / ((s : ℝ) + 3 / 2)) := min_le_left _ _
    have hM_le2 : M ≤ ε ^ (1 / ((s : ℝ) + 5 / 2)) := min_le_right _ _
    have hM_pos : 0 < M := lt_min (Real.rpow_pos_of_pos (div_pos hε hθ_pos) _)
      (Real.rpow_pos_of_pos hε _)
    have hup1 : h ≤ (ε / θ) ^ (1 / ((s : ℝ) + 3 / 2)) := by
      have h1 : h ^ ((s : ℝ) + 3 / 2) ≤ ε / θ := by
        rw [le_div_iff₀ hθ_pos]
        nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 3 / 2)]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hh) _) h1
        (by positivity : (0 : ℝ) ≤ 1 / ((s : ℝ) + 3 / 2))
      rwa [← Real.rpow_mul (le_of_lt hh), mul_one_div_cancel (ne_of_gt hs32_pos),
        Real.rpow_one] at h2
    have hup2 : h ≤ ε ^ (1 / ((s : ℝ) + 5 / 2)) := by
      have h1 : h ^ ((s : ℝ) + 5 / 2) ≤ ε := by
        have hpow : h ^ ((s : ℝ) + 5 / 2) = h ^ ((s : ℝ) + 3 / 2) * h := by
          conv_rhs => rhs; rw [← Real.rpow_one h]
          rw [← Real.rpow_add hh]; congr 1; ring
        nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 3 / 2)]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hh) _) h1
        (by positivity : (0 : ℝ) ≤ 1 / ((s : ℝ) + 5 / 2))
      rwa [← Real.rpow_mul (le_of_lt hh), mul_one_div_cancel (ne_of_gt hs52_pos),
        Real.rpow_one] at h2
    have hup : h ≤ M := le_min hup1 hup2
    have hlo : (1 / 2 : ℝ) * M ≤ h := by
      by_contra hlt
      push Not at hlt
      have h2h_lt_M : 2 * h < M := by linarith
      rcases le_total θ h with hθh | hhθ
      · have h1 : ε ≤ 2 * h ^ ((s : ℝ) + 5 / 2) := by
          have hpow : h ^ ((s : ℝ) + 5 / 2) = h ^ ((s : ℝ) + 3 / 2) * h := by
            conv_rhs => rhs; rw [← Real.rpow_one h]
            rw [← Real.rpow_add hh]; congr 1; ring
          nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 3 / 2)]
        have h2 : 2 * h ^ ((s : ℝ) + 5 / 2) ≤ (2 * h) ^ ((s : ℝ) + 5 / 2) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hh)]
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) + 5 / 2) := by
            conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (le_of_lt hh) _)
        have h3 : (2 * h) ^ ((s : ℝ) + 5 / 2) < M ^ ((s : ℝ) + 5 / 2) :=
          Real.rpow_lt_rpow (by positivity) h2h_lt_M hs52_pos
        have h4 : M ^ ((s : ℝ) + 5 / 2) ≤ ε := by
          have := Real.rpow_le_rpow (le_of_lt hM_pos) hM_le2 (le_of_lt hs52_pos)
          rwa [← Real.rpow_mul (le_of_lt hε), one_div_mul_cancel (ne_of_gt hs52_pos),
            Real.rpow_one] at this
        linarith
      · have h1 : ε ≤ 2 * θ * h ^ ((s : ℝ) + 3 / 2) := by
          nlinarith [Real.rpow_pos_of_pos hh ((s : ℝ) + 3 / 2)]
        have h2 : 2 * h ^ ((s : ℝ) + 3 / 2) ≤ (2 * h) ^ ((s : ℝ) + 3 / 2) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hh)]
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) + 3 / 2) := by
            conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (le_of_lt hh) _)
        have h3 : (2 * h) ^ ((s : ℝ) + 3 / 2) < M ^ ((s : ℝ) + 3 / 2) :=
          Real.rpow_lt_rpow (by positivity) h2h_lt_M hs32_pos
        have h4 : M ^ ((s : ℝ) + 3 / 2) ≤ ε / θ := by
          have := Real.rpow_le_rpow (le_of_lt hM_pos) hM_le1 (le_of_lt hs32_pos)
          rwa [← Real.rpow_mul (le_of_lt (div_pos hε hθ_pos)),
            one_div_mul_cancel (ne_of_gt hs32_pos), Real.rpow_one] at this
        have h5 : θ * M ^ ((s : ℝ) + 3 / 2) ≤ ε := by
          have := mul_le_mul_of_nonneg_left h4 (le_of_lt hθ_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hθ_pos)] at this
        have h6 : θ * (2 * h) ^ ((s : ℝ) + 3 / 2) < θ * M ^ ((s : ℝ) + 3 / 2) :=
          mul_lt_mul_of_pos_left h3 hθ_pos
        nlinarith
    exact ⟨hlo, hup⟩

private lemma t11_bias_variance_balance (s : ℕ) (C₁ C₂ θ ε h : ℝ)
    (_hs : 1 ≤ s) (_hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1) (_hε : 0 < ε) (hh : 0 < h)
    (heq : h ^ ((s : ℝ) + 3 / 2) * (θ + h) = ε) :
    C₁ * h ^ (s : ℝ) + C₂ * ε * h ^ (-(3 / 2 : ℝ)) / (θ + h) = (C₁ + C₂) * h ^ (s : ℝ) ∧
    (0 < θ → 1 / (θ + h) ≤ min (θ⁻¹) (h⁻¹) ∧ min (θ⁻¹) (h⁻¹) ≤ 2 / (θ + h)) := by
  have hθh_pos : 0 < θ + h := by linarith
  constructor
  · have hcancel : ε * h ^ (-(3 / 2 : ℝ)) / (θ + h) = h ^ (s : ℝ) := by
      rw [← heq]
      have hmul : h ^ ((s : ℝ) + 3 / 2) * (θ + h) * h ^ (-(3 / 2 : ℝ)) =
          (h ^ ((s : ℝ) + 3 / 2) * h ^ (-(3 / 2 : ℝ))) * (θ + h) := by ring
      rw [hmul, ← Real.rpow_add hh]
      have hexp : ((s : ℝ) + 3 / 2) + -(3 / 2 : ℝ) = (s : ℝ) := by ring
      rw [hexp, mul_div_cancel_right₀ _ (ne_of_gt hθh_pos)]
    calc C₁ * h ^ (s : ℝ) + C₂ * ε * h ^ (-(3 / 2 : ℝ)) / (θ + h)
        = C₁ * h ^ (s : ℝ) + C₂ * (ε * h ^ (-(3 / 2 : ℝ)) / (θ + h)) := by ring
      _ = C₁ * h ^ (s : ℝ) + C₂ * h ^ (s : ℝ) := by rw [hcancel]
      _ = (C₁ + C₂) * h ^ (s : ℝ) := by ring
  · intro hθ_pos
    constructor
    · apply le_min
      · rw [one_div, inv_le_inv₀ hθh_pos hθ_pos]; linarith
      · rw [one_div, inv_le_inv₀ hθh_pos hh]; linarith
    · rcases le_total θ h with hle | hle
      · calc min (θ⁻¹) (h⁻¹) ≤ h⁻¹ := min_le_right _ _
          _ = 1 / h := by rw [one_div]
          _ ≤ 2 / (θ + h) := by
            rw [div_le_div_iff₀ hh hθh_pos]; linarith
      · calc min (θ⁻¹) (h⁻¹) ≤ θ⁻¹ := min_le_left _ _
          _ = 1 / θ := by rw [one_div]
          _ ≤ 2 / (θ + h) := by
            rw [div_le_div_iff₀ hθ_pos hθh_pos]; linarith

private lemma t11_abelOp_eq_u_integral (w : ℝ → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    abelOp w p = 2 * ∫ u in Set.Ioi (0 : ℝ), w (Real.sqrt (p ^ 2 + u ^ 2)) := by
  unfold abelOp
  congr 1
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr_pos : 0 < r := hr
    have hsq : Real.sqrt (r ^ 2 - (0 : ℝ) ^ 2) = r := by
      rw [zero_pow (by norm_num), sub_zero, Real.sqrt_sq (le_of_lt hr_pos)]
    have hsq2 : Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) = r := by
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (le_of_lt hr_pos)]
    dsimp only
    rw [hsq, hsq2, mul_div_cancel_left₀ _ (ne_of_gt hr_pos)]
  · let φ : ℝ → ℝ := fun u => Real.sqrt (p ^ 2 + u ^ 2)
    have hφ_image : φ '' Set.Ioi (0 : ℝ) = Set.Ioi p := by
      ext r
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu_pos : 0 < u := hu
        have hlt : p ^ 2 < p ^ 2 + u ^ 2 := by nlinarith
        calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq (le_of_lt hp_pos)).symm
          _ < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg p) hlt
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
    have hsub : Real.sqrt (φ u ^ 2 - p ^ 2) = u := by
      dsimp only [φ]
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (le_of_lt hu_pos)]
    simp only [smul_eq_mul, habs, hsub]
    dsimp only [φ]
    field_simp [ne_of_gt hden_pos, ne_of_gt hu_pos]

private lemma t11_hasDerivAt_abelOp {w : ℝ → ℝ} {B M₁ : ℝ} (hB : 0 < B) (hM₁ : 0 ≤ M₁)
    (hw : ContDiff ℝ 1 w)
    (hsupp : ∀ r : ℝ, B ≤ r → w r = 0 ∧ deriv w r = 0)
    (hbound : ∀ r : ℝ, |deriv w r| ≤ M₁)
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    HasDerivAt (abelOp w)
      (2 * ∫ u in Set.Ioi (0 : ℝ),
        deriv w (Real.sqrt (p₀ ^ 2 + u ^ 2)) * (p₀ / Real.sqrt (p₀ ^ 2 + u ^ 2))) p₀ := by
  let F : ℝ → ℝ → ℝ := fun p u => w (Real.sqrt (p ^ 2 + u ^ 2))
  let F' : ℝ → ℝ → ℝ := fun p u =>
    deriv w (Real.sqrt (p ^ 2 + u ^ 2)) * (p / Real.sqrt (p ^ 2 + u ^ 2))
  let bound : ℝ → ℝ := Set.indicator (Set.Ioc 0 B) (fun _ => M₁)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))
  have hε_pos : 0 < p₀ / 2 := by linarith
  have hF_meas : ∀ᶠ p in nhds p₀, MeasureTheory.AEStronglyMeasurable (F p) μ := by
    refine Filter.Eventually.of_forall fun p => ?_
    exact (hw.continuous.comp (Continuous.sqrt (continuous_const.add (continuous_pow 2)))).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F p₀) μ := by
    have hcont : Continuous (F p₀) :=
      hw.continuous.comp (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
    have hsupp_u : ∀ u ∈ Set.Ioi (0 : ℝ), B < u → F p₀ u = 0 := by
      intro u _ hu
      dsimp only [F]
      have hge : B ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := by
        calc B ≤ u := le_of_lt hu
          _ = Real.sqrt (u ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (p₀ ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      exact (hsupp _ hge).1
    have h_eq : Set.EqOn (F p₀) (Set.indicator (Set.Ioc 0 B) (F p₀)) (Set.Ioi (0 : ℝ)) := by
      intro u hu
      by_cases hle : u ≤ B
      · have hmem : u ∈ Set.Ioc 0 B := ⟨hu, hle⟩
        exact (Set.indicator_of_mem hmem (F p₀)).symm
      · push Not at hle
        simp [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 B => not_lt.mpr h.2 hle),
          hsupp_u u hu hle]
    have hint_icc : MeasureTheory.IntegrableOn (F p₀) (Set.Ioc 0 B) MeasureTheory.volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint_ind : MeasureTheory.Integrable (Set.indicator (Set.Ioc 0 B) (F p₀)) μ :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hint_icc |>.restrict
    exact hint_ind.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (h_eq hu).symm)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' p₀) μ := by
    have h1 : Continuous (fun u : ℝ => deriv w (Real.sqrt (p₀ ^ 2 + u ^ 2))) :=
      (hw.continuous_deriv le_rfl).comp (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
    have h2 : Continuous (fun u : ℝ => p₀ / Real.sqrt (p₀ ^ 2 + u ^ 2)) :=
      continuous_const.div (Continuous.sqrt (continuous_const.add (continuous_pow 2)))
        (fun u => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    exact (h1.mul h2).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂μ, ∀ p ∈ Metric.ball p₀ (p₀ / 2), ‖F' p u‖ ≤ bound u := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu p hp
    have hu_pos : 0 < u := hu
    have hp_pos : 0 < p := by
      rw [Metric.mem_ball, Real.dist_eq] at hp
      linarith [(abs_lt.mp hp).1]
    by_cases hle : u ≤ B
    · have hmem : u ∈ Set.Ioc 0 B := ⟨hu_pos, hle⟩
      dsimp only [bound, F']
      rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
      have hfrac : |p / Real.sqrt (p ^ 2 + u ^ 2)| ≤ 1 := by
        rw [abs_of_pos (div_pos hp_pos (Real.sqrt_pos.mpr (by positivity))),
          div_le_one (Real.sqrt_pos.mpr (by positivity))]
        calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq (le_of_lt hp_pos)).symm
          _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      calc |deriv w (Real.sqrt (p ^ 2 + u ^ 2))| * |p / Real.sqrt (p ^ 2 + u ^ 2)|
          ≤ M₁ * 1 := mul_le_mul (hbound _) hfrac (abs_nonneg _) hM₁
        _ = M₁ := mul_one _
    · push Not at hle
      have hge : B ≤ Real.sqrt (p ^ 2 + u ^ 2) := by
        calc B ≤ u := le_of_lt hle
          _ = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
          _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      simp only [bound, Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 B => not_lt.mpr h.2 hle),
        Real.norm_eq_abs, F']
      rw [(hsupp _ hge).2, zero_mul, abs_zero]
  have hbound_int : MeasureTheory.Integrable bound μ := by
    have h1 : MeasureTheory.Integrable bound MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
        (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
    exact h1.restrict
  have h_diff : ∀ᵐ u ∂μ, ∀ p ∈ Metric.ball p₀ (p₀ / 2), HasDerivAt (fun x => F x u) (F' p u) p := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu p hp
    have hu_pos : 0 < u := hu
    have hpos : 0 < p ^ 2 + u ^ 2 := by positivity
    have hinner : HasDerivAt (fun x => Real.sqrt (x ^ 2 + u ^ 2))
        (p / Real.sqrt (p ^ 2 + u ^ 2)) p := by
      have h1 : HasDerivAt (fun x => x ^ 2 + u ^ 2) (2 * p) p := by
        simpa using (hasDerivAt_pow 2 p).add_const (u ^ 2)
      have h2 := h1.sqrt (ne_of_gt hpos)
      have hval : 2 * p / (2 * Real.sqrt (p ^ 2 + u ^ 2)) = p / Real.sqrt (p ^ 2 + u ^ 2) := by
        field_simp
      rwa [hval] at h2
    exact (hw.differentiable one_ne_zero (Real.sqrt (p ^ 2 + u ^ 2))).hasDerivAt.comp p hinner
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p₀ hε_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hderiv_scaled := hderiv_int.const_mul 2
  have heq_nhds : (fun p => 2 * ∫ u in Set.Ioi (0 : ℝ), F p u) =ᶠ[nhds p₀] abelOp w := by
    filter_upwards [Ioi_mem_nhds hp₀] with p hp
    exact (t11_abelOp_eq_u_integral w (le_of_lt hp)).symm
  exact hderiv_scaled.congr_of_eventuallyEq heq_nhds.symm

private lemma t11_sqrt_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) - Real.sqrt x ≤ Real.sqrt y := by
  have h : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
    have hsq : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
      have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * Real.sqrt x * Real.sqrt y := by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)
  linarith

private lemma t11_bump_forward_abel (b : ℝ → ℝ) (A B : ℝ) (s : ℕ)
    (hA : 0 < A) (hAB : A < B) (_hs : 1 ≤ s)
    (hb : ContDiff ℝ 2 b) (hb_supp : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → b x = 0)
    (_hb_zero : ∫ x in (0 : ℝ)..1, b x = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r₀ ℓ : ℝ), A ≤ r₀ → 0 < ℓ → r₀ + ℓ ≤ B →
        let w : ℝ → ℝ := fun r => ℓ ^ ((s : ℝ) + 2) * b ((r - r₀) / ℓ)
        (∀ p : ℝ, 0 ≤ p → |abelOp w p| ≤ C * ℓ ^ ((s : ℝ) + 5 / 2)) ∧
        (∀ p : ℝ, 0 < p → |p * deriv (abelOp w) p| ≤ C * ℓ ^ ((s : ℝ) + 3 / 2)) ∧
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ, 0 < p →
          |abelOp w p + θ * (p * deriv (abelOp w) p)| ≤
            C * ℓ ^ ((s : ℝ) + 3 / 2) * (θ + ℓ)) := by
  have hB : 0 < B := lt_trans hA hAB
  obtain ⟨M₀, hM₀_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hb.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M₁, hM₁_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hb.continuous_deriv (by norm_num)).continuousOn (s := Set.Icc (0 : ℝ) 1))
  set M₀' : ℝ := max M₀ 0
  set M₁' : ℝ := max M₁ 0
  have hM₀'_nonneg : 0 ≤ M₀' := le_max_right _ _
  have hM₁'_nonneg : 0 ≤ M₁' := le_max_right _ _
  have hb_abs : ∀ x : ℝ, |b x| ≤ M₀' := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · calc |b x| = ‖b x‖ := (Real.norm_eq_abs _).symm
        _ ≤ M₀ := hM₀_bound x (Set.Ioo_subset_Icc_self hx)
        _ ≤ M₀' := le_max_left _ _
    · rw [hb_supp x hx, abs_zero]; exact hM₀'_nonneg
  have hb'_supp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → deriv b x = 0 := by
    intro x hx
    have hopen : x ∈ (Set.Icc (0 : ℝ) 1)ᶜ := hx
    have hev : b =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hopen] with y hy
      exact hb_supp y (fun h => hy (Set.Ioo_subset_Icc_self h))
    rw [hev.deriv_eq, deriv_const]
  have hb'_abs : ∀ x : ℝ, |deriv b x| ≤ M₁' := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · calc |deriv b x| = ‖deriv b x‖ := (Real.norm_eq_abs _).symm
        _ ≤ M₁ := hM₁_bound x hx
        _ ≤ M₁' := le_max_left _ _
    · rw [hb'_supp x hx, abs_zero]; exact hM₁'_nonneg
  let C : ℝ := max (2 * Real.sqrt (2 * B) * M₀' + 1) (2 * B * Real.sqrt (2 * B) * M₁' + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun r₀ ℓ hr₀ hℓ hr₀ℓ => ?_⟩
  dsimp only
  let w : ℝ → ℝ := fun r => ℓ ^ ((s : ℝ) + 2) * b ((r - r₀) / ℓ)
  have hw_contDiff : ContDiff ℝ 1 w := by
    have haff : ContDiff ℝ 1 (fun r : ℝ => (r - r₀) / ℓ) :=
      (contDiff_id.sub contDiff_const).div_const ℓ
    exact contDiff_const.mul ((hb.of_le (by norm_num)).comp haff)
  have hw_deriv : ∀ r : ℝ, deriv w r = ℓ ^ ((s : ℝ) + 1) * deriv b ((r - r₀) / ℓ) := by
    intro r
    have h1 : HasDerivAt (fun x => (x - r₀) / ℓ) (1 / ℓ) r := by
      simpa using ((hasDerivAt_id r).sub_const r₀).div_const ℓ
    have h2 : HasDerivAt (fun x => b ((x - r₀) / ℓ)) (deriv b ((r - r₀) / ℓ) * (1 / ℓ)) r :=
      (hb.differentiable (by norm_num) _).hasDerivAt.comp r h1
    have h3 : HasDerivAt w (ℓ ^ ((s : ℝ) + 2) * (deriv b ((r - r₀) / ℓ) * (1 / ℓ))) r :=
      h2.const_mul _
    rw [h3.deriv]
    have hpow : ℓ ^ ((s : ℝ) + 2) * (1 / ℓ) = ℓ ^ ((s : ℝ) + 1) := by
      have h1' : ℓ ^ ((s : ℝ) + 1) * ℓ = ℓ ^ ((s : ℝ) + 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one ℓ]
        rw [← Real.rpow_add hℓ]; congr 1; ring
      rw [← h1']; field_simp [ne_of_gt hℓ]
    calc ℓ ^ ((s : ℝ) + 2) * (deriv b ((r - r₀) / ℓ) * (1 / ℓ))
        = (ℓ ^ ((s : ℝ) + 2) * (1 / ℓ)) * deriv b ((r - r₀) / ℓ) := by ring
      _ = ℓ ^ ((s : ℝ) + 1) * deriv b ((r - r₀) / ℓ) := by rw [hpow]
  have hw_supp_outside : ∀ r : ℝ, r ∉ Set.Icc r₀ (r₀ + ℓ) → w r = 0 ∧ deriv w r = 0 := by
    intro r hr
    have hnot : (r - r₀) / ℓ ∉ Set.Icc (0 : ℝ) 1 := by
      intro hmem
      apply hr
      constructor
      · have := hmem.1; rw [le_div_iff₀ hℓ] at this; linarith
      · have := hmem.2; rw [div_le_iff₀ hℓ] at this; linarith
    refine ⟨?_, ?_⟩
    · dsimp only [w]
      rw [hb_supp _ (fun h => hnot (Set.Ioo_subset_Icc_self h)), mul_zero]
    · rw [hw_deriv, hb'_supp _ hnot, mul_zero]
  have hw_supp_B : ∀ r : ℝ, B + 1 ≤ r → w r = 0 ∧ deriv w r = 0 := by
    intro r hr
    exact hw_supp_outside r (fun h => by linarith [h.2])
  have hw_abs : ∀ r : ℝ, |w r| ≤ ℓ ^ ((s : ℝ) + 2) * M₀' := by
    intro r
    dsimp only [w]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hℓ _)]
    exact mul_le_mul_of_nonneg_left (hb_abs _) (le_of_lt (Real.rpow_pos_of_pos hℓ _))
  have hw'_abs : ∀ r : ℝ, |deriv w r| ≤ ℓ ^ ((s : ℝ) + 1) * M₁' := by
    intro r
    rw [hw_deriv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hℓ _)]
    exact mul_le_mul_of_nonneg_left (hb'_abs _) (le_of_lt (Real.rpow_pos_of_pos hℓ _))
  have h_u_len : ∀ p : ℝ, 0 ≤ p → p < r₀ + ℓ →
      Real.sqrt ((r₀ + ℓ) ^ 2 - p ^ 2) - Real.sqrt (max 0 (r₀ ^ 2 - p ^ 2)) ≤
        Real.sqrt (2 * B * ℓ) := by
    intro p hp hplt
    set X : ℝ := max 0 (r₀ ^ 2 - p ^ 2)
    have hX0 : 0 ≤ X := le_max_left _ _
    have hdiff_le : (r₀ + ℓ) ^ 2 - p ^ 2 ≤ X + 2 * B * ℓ := by
      have h1 : (r₀ + ℓ) ^ 2 - r₀ ^ 2 ≤ 2 * B * ℓ := by nlinarith
      rcases le_total p r₀ with hle | hle
      · have hXeq : X = r₀ ^ 2 - p ^ 2 := max_eq_right (by nlinarith)
        linarith
      · have hXeq : X = 0 := max_eq_left (by nlinarith)
        have h2 : (r₀ + ℓ) ^ 2 - p ^ 2 ≤ (r₀ + ℓ) ^ 2 - r₀ ^ 2 := by nlinarith
        linarith
    calc Real.sqrt ((r₀ + ℓ) ^ 2 - p ^ 2) - Real.sqrt X
        ≤ Real.sqrt (X + 2 * B * ℓ) - Real.sqrt X :=
          sub_le_sub_right (Real.sqrt_le_sqrt hdiff_le) _
      _ ≤ Real.sqrt (2 * B * ℓ) := t11_sqrt_add_sub_le hX0 (by positivity)
  have h_bound1 : ∀ p : ℝ, 0 ≤ p → |abelOp w p| ≤ C * ℓ ^ ((s : ℝ) + 5 / 2) := by
    intro p hp
    rw [t11_abelOp_eq_u_integral w hp]
    by_cases hplt : p < r₀ + ℓ
    · set u_lo : ℝ := Real.sqrt (max 0 (r₀ ^ 2 - p ^ 2))
      set u_hi : ℝ := Real.sqrt ((r₀ + ℓ) ^ 2 - p ^ 2)
      have hu_le : u_lo ≤ u_hi := by
        apply Real.sqrt_le_sqrt
        exact max_le (by nlinarith) (by nlinarith)
      have h_eq' : Set.EqOn (fun u => w (Real.sqrt (p ^ 2 + u ^ 2)))
          (Set.indicator (Set.Icc u_lo u_hi) (fun u => w (Real.sqrt (p ^ 2 + u ^ 2))))
          (Set.Ioi (0 : ℝ)) := by
        intro u hu
        have hu_pos : 0 < u := hu
        by_cases hmem : u ∈ Set.Icc u_lo u_hi
        · simp [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          have hnot_r : Real.sqrt (p ^ 2 + u ^ 2) ∉ Set.Icc r₀ (r₀ + ℓ) := by
            intro hr
            apply hmem
            constructor
            · have hr_lo : r₀ ^ 2 ≤ p ^ 2 + u ^ 2 := by
                have := Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + u ^ 2)
                nlinarith [hr.1]
              have hmax : max 0 (r₀ ^ 2 - p ^ 2) ≤ u ^ 2 := max_le (sq_nonneg u) (by linarith)
              calc u_lo = Real.sqrt (max 0 (r₀ ^ 2 - p ^ 2)) := rfl
                _ ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hmax
                _ = u := Real.sqrt_sq (le_of_lt hu_pos)
            · have hr_hi : p ^ 2 + u ^ 2 ≤ (r₀ + ℓ) ^ 2 := by
                have := Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + u ^ 2)
                nlinarith [hr.2, Real.sqrt_nonneg (p ^ 2 + u ^ 2)]
              calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
                _ ≤ Real.sqrt ((r₀ + ℓ) ^ 2 - p ^ 2) := Real.sqrt_le_sqrt (by linarith)
          exact (hw_supp_outside _ hnot_r).1
      have h_int_eq : ∫ u in Set.Ioi (0 : ℝ), w (Real.sqrt (p ^ 2 + u ^ 2)) =
          ∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, w (Real.sqrt (p ^ 2 + u ^ 2)) := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq',
          MeasureTheory.setIntegral_indicator measurableSet_Icc]
      rw [h_int_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hmeas_le : (MeasureTheory.volume (Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)).toReal ≤ u_hi - u_lo := by
        have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi ⊆ Set.Icc u_lo u_hi := Set.inter_subset_right
        have hfin : MeasureTheory.volume (Set.Icc u_lo u_hi) ≠ ⊤ := measure_Icc_lt_top.ne
        calc (MeasureTheory.volume (Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)).toReal
            ≤ (MeasureTheory.volume (Set.Icc u_lo u_hi)).toReal :=
              ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)
          _ = u_hi - u_lo := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu_le)]
      have hnorm : |∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, w (Real.sqrt (p ^ 2 + u ^ 2))| ≤
          (ℓ ^ ((s : ℝ) + 2) * M₀') * (MeasureTheory.volume (Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)).toReal := by
        have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (μ := MeasureTheory.volume)
          (s := Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)
          (f := fun u => w (Real.sqrt (p ^ 2 + u ^ 2)))
          (C := ℓ ^ ((s : ℝ) + 2) * M₀')
          (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_right) measure_Icc_lt_top)
          (fun u _ => by rw [Real.norm_eq_abs]; exact hw_abs (Real.sqrt (p ^ 2 + u ^ 2)))
        simpa [Real.norm_eq_abs, MeasureTheory.measureReal_def] using h
      have hlen : u_hi - u_lo ≤ Real.sqrt (2 * B) * Real.sqrt ℓ := by
        calc u_hi - u_lo ≤ Real.sqrt (2 * B * ℓ) := h_u_len p hp hplt
          _ = Real.sqrt (2 * B) * Real.sqrt ℓ := Real.sqrt_mul (by positivity) ℓ
      have hpow : ℓ ^ ((s : ℝ) + 2) * Real.sqrt ℓ = ℓ ^ ((s : ℝ) + 5 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hℓ]; congr 1; ring
      have hC_ge : 2 * Real.sqrt (2 * B) * M₀' ≤ C := by
        have := le_max_left (2 * Real.sqrt (2 * B) * M₀' + 1) (2 * B * Real.sqrt (2 * B) * M₁' + 1)
        linarith
      calc 2 * |∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, w (Real.sqrt (p ^ 2 + u ^ 2))|
          ≤ 2 * ((ℓ ^ ((s : ℝ) + 2) * M₀') * (u_hi - u_lo)) := by
            have h1 : |∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, w (Real.sqrt (p ^ 2 + u ^ 2))| ≤
                (ℓ ^ ((s : ℝ) + 2) * M₀') * (u_hi - u_lo) :=
              le_trans (by simpa [Real.norm_eq_abs] using hnorm)
                (mul_le_mul_of_nonneg_left hmeas_le (by positivity))
            linarith
        _ ≤ 2 * ((ℓ ^ ((s : ℝ) + 2) * M₀') * (Real.sqrt (2 * B) * Real.sqrt ℓ)) := by
            gcongr
        _ = (2 * Real.sqrt (2 * B) * M₀') * (ℓ ^ ((s : ℝ) + 2) * Real.sqrt ℓ) := by ring
        _ = (2 * Real.sqrt (2 * B) * M₀') * ℓ ^ ((s : ℝ) + 5 / 2) := by rw [hpow]
        _ ≤ C * ℓ ^ ((s : ℝ) + 5 / 2) :=
            mul_le_mul_of_nonneg_right hC_ge (le_of_lt (Real.rpow_pos_of_pos hℓ _))
    · push Not at hplt
      have hzero : ∫ u in Set.Ioi (0 : ℝ), w (Real.sqrt (p ^ 2 + u ^ 2)) = 0 := by
        apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
        intro u hu
        have hu_pos : 0 < u := hu
        have hgt : r₀ + ℓ < Real.sqrt (p ^ 2 + u ^ 2) := by
          calc r₀ + ℓ ≤ p := hplt
            _ = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp).symm
            _ < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg p) (by nlinarith)
        exact (hw_supp_outside _ (fun h => not_lt.mpr h.2 hgt)).1
      rw [hzero, mul_zero, abs_zero]
      exact mul_nonneg (le_of_lt hC_pos) (le_of_lt (Real.rpow_pos_of_pos hℓ _))
  have h_bound2 : ∀ p : ℝ, 0 < p → |p * deriv (abelOp w) p| ≤ C * ℓ ^ ((s : ℝ) + 3 / 2) := by
    intro p hp
    have hd := t11_hasDerivAt_abelOp (B := B + 1) (M₁ := ℓ ^ ((s : ℝ) + 1) * M₁')
      (by linarith) (by positivity) hw_contDiff hw_supp_B hw'_abs hp
    rw [hd.deriv]
    by_cases hplt : p < r₀ + ℓ
    · set u_lo : ℝ := Real.sqrt (max 0 (r₀ ^ 2 - p ^ 2))
      set u_hi : ℝ := Real.sqrt ((r₀ + ℓ) ^ 2 - p ^ 2)
      have hu_le : u_lo ≤ u_hi := by
        apply Real.sqrt_le_sqrt
        exact max_le (by nlinarith) (by nlinarith)
      let g : ℝ → ℝ := fun u =>
        deriv w (Real.sqrt (p ^ 2 + u ^ 2)) * (p / Real.sqrt (p ^ 2 + u ^ 2))
      have h_eq' : Set.EqOn g (Set.indicator (Set.Icc u_lo u_hi) g) (Set.Ioi (0 : ℝ)) := by
        intro u hu
        have hu_pos : 0 < u := hu
        by_cases hmem : u ∈ Set.Icc u_lo u_hi
        · simp [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          have hnot_r : Real.sqrt (p ^ 2 + u ^ 2) ∉ Set.Icc r₀ (r₀ + ℓ) := by
            intro hr
            apply hmem
            constructor
            · have hr_lo : r₀ ^ 2 ≤ p ^ 2 + u ^ 2 := by
                have := Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + u ^ 2)
                nlinarith [hr.1]
              have hmax : max 0 (r₀ ^ 2 - p ^ 2) ≤ u ^ 2 := max_le (sq_nonneg u) (by linarith)
              calc u_lo = Real.sqrt (max 0 (r₀ ^ 2 - p ^ 2)) := rfl
                _ ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hmax
                _ = u := Real.sqrt_sq (le_of_lt hu_pos)
            · have hr_hi : p ^ 2 + u ^ 2 ≤ (r₀ + ℓ) ^ 2 := by
                have := Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + u ^ 2)
                nlinarith [hr.2, Real.sqrt_nonneg (p ^ 2 + u ^ 2)]
              calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu_pos)).symm
                _ ≤ Real.sqrt ((r₀ + ℓ) ^ 2 - p ^ 2) := Real.sqrt_le_sqrt (by linarith)
          dsimp only [g]
          rw [(hw_supp_outside _ hnot_r).2, zero_mul]
      have h_int_eq : ∫ u in Set.Ioi (0 : ℝ), g u =
          ∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, g u := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq',
          MeasureTheory.setIntegral_indicator measurableSet_Icc]
      change |p * (2 * ∫ u in Set.Ioi (0 : ℝ), g u)| ≤ C * ℓ ^ ((s : ℝ) + 3 / 2)
      rw [h_int_eq, abs_mul, abs_of_pos hp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hg_bound : ∀ u, |g u| ≤ ℓ ^ ((s : ℝ) + 1) * M₁' := by
        intro u
        dsimp only [g]
        rw [abs_mul]
        have hfrac : |p / Real.sqrt (p ^ 2 + u ^ 2)| ≤ 1 := by
          rw [abs_of_pos (div_pos hp (Real.sqrt_pos.mpr (by positivity))),
            div_le_one (Real.sqrt_pos.mpr (by positivity))]
          calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq (le_of_lt hp)).symm
            _ ≤ Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        calc |deriv w (Real.sqrt (p ^ 2 + u ^ 2))| * |p / Real.sqrt (p ^ 2 + u ^ 2)|
            ≤ (ℓ ^ ((s : ℝ) + 1) * M₁') * 1 :=
              mul_le_mul (hw'_abs _) hfrac (abs_nonneg _) (by positivity)
          _ = ℓ ^ ((s : ℝ) + 1) * M₁' := mul_one _
      have hmeas_le : (MeasureTheory.volume (Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)).toReal ≤ u_hi - u_lo := by
        have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi ⊆ Set.Icc u_lo u_hi := Set.inter_subset_right
        have hfin : MeasureTheory.volume (Set.Icc u_lo u_hi) ≠ ⊤ := measure_Icc_lt_top.ne
        calc (MeasureTheory.volume (Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)).toReal
            ≤ (MeasureTheory.volume (Set.Icc u_lo u_hi)).toReal :=
              ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)
          _ = u_hi - u_lo := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu_le)]
      have hnorm : |∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, g u| ≤
          (ℓ ^ ((s : ℝ) + 1) * M₁') * (MeasureTheory.volume (Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)).toReal := by
        have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (μ := MeasureTheory.volume)
          (s := Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi)
          (f := g) (C := ℓ ^ ((s : ℝ) + 1) * M₁')
          (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_right) measure_Icc_lt_top)
          (fun u _ => by rw [Real.norm_eq_abs]; exact hg_bound u)
        simpa [Real.norm_eq_abs, MeasureTheory.measureReal_def] using h
      have hlen : u_hi - u_lo ≤ Real.sqrt (2 * B) * Real.sqrt ℓ := by
        calc u_hi - u_lo ≤ Real.sqrt (2 * B * ℓ) := h_u_len p (le_of_lt hp) hplt
          _ = Real.sqrt (2 * B) * Real.sqrt ℓ := Real.sqrt_mul (by positivity) ℓ
      have hp_le_B : p ≤ B := by linarith
      have hpow : ℓ ^ ((s : ℝ) + 1) * Real.sqrt ℓ = ℓ ^ ((s : ℝ) + 3 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hℓ]; congr 1; ring
      have hC_ge : 2 * B * Real.sqrt (2 * B) * M₁' ≤ C := by
        have := le_max_right (2 * Real.sqrt (2 * B) * M₀' + 1) (2 * B * Real.sqrt (2 * B) * M₁' + 1)
        linarith
      calc p * (2 * |∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, g u|)
          ≤ B * (2 * ((ℓ ^ ((s : ℝ) + 1) * M₁') * (u_hi - u_lo))) := by
            have h1 : |∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, g u| ≤
                (ℓ ^ ((s : ℝ) + 1) * M₁') * (u_hi - u_lo) :=
              le_trans (by simpa [Real.norm_eq_abs] using hnorm)
                (mul_le_mul_of_nonneg_left hmeas_le (by positivity))
            have h2 : 2 * |∫ u in Set.Ioi (0 : ℝ) ∩ Set.Icc u_lo u_hi, g u| ≤
                2 * ((ℓ ^ ((s : ℝ) + 1) * M₁') * (u_hi - u_lo)) := by linarith
            exact mul_le_mul hp_le_B h2 (by positivity) (le_of_lt hB)
        _ ≤ B * (2 * ((ℓ ^ ((s : ℝ) + 1) * M₁') * (Real.sqrt (2 * B) * Real.sqrt ℓ))) := by
            gcongr
        _ = (2 * B * Real.sqrt (2 * B) * M₁') * (ℓ ^ ((s : ℝ) + 1) * Real.sqrt ℓ) := by ring
        _ = (2 * B * Real.sqrt (2 * B) * M₁') * ℓ ^ ((s : ℝ) + 3 / 2) := by rw [hpow]
        _ ≤ C * ℓ ^ ((s : ℝ) + 3 / 2) :=
            mul_le_mul_of_nonneg_right hC_ge (le_of_lt (Real.rpow_pos_of_pos hℓ _))
    · push Not at hplt
      have hzero : ∫ u in Set.Ioi (0 : ℝ),
          deriv w (Real.sqrt (p ^ 2 + u ^ 2)) * (p / Real.sqrt (p ^ 2 + u ^ 2)) = 0 := by
        apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
        intro u hu
        have hu_pos : 0 < u := hu
        have hgt : r₀ + ℓ < Real.sqrt (p ^ 2 + u ^ 2) := by
          calc r₀ + ℓ ≤ p := hplt
            _ = Real.sqrt (p ^ 2) := (Real.sqrt_sq (le_of_lt hp)).symm
            _ < Real.sqrt (p ^ 2 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg p) (by nlinarith)
        rw [(hw_supp_outside _ (fun h => not_lt.mpr h.2 hgt)).2, zero_mul]
      rw [hzero, mul_zero, mul_zero, abs_zero]
      exact mul_nonneg (le_of_lt hC_pos) (le_of_lt (Real.rpow_pos_of_pos hℓ _))
  refine ⟨h_bound1, h_bound2, fun θ hθ p hp => ?_⟩
  have h1 := h_bound1 p (le_of_lt hp)
  have h2 := h_bound2 p hp
  have hpow : ℓ ^ ((s : ℝ) + 5 / 2) = ℓ ^ ((s : ℝ) + 3 / 2) * ℓ := by
    conv_rhs => rhs; rw [← Real.rpow_one ℓ]
    rw [← Real.rpow_add hℓ]; congr 1; ring
  calc |abelOp w p + θ * (p * deriv (abelOp w) p)|
      ≤ |abelOp w p| + |θ * (p * deriv (abelOp w) p)| := abs_add_le _ _
    _ = |abelOp w p| + θ * |p * deriv (abelOp w) p| := by
        rw [abs_mul, abs_of_nonneg hθ.1]
    _ ≤ C * ℓ ^ ((s : ℝ) + 5 / 2) + θ * (C * ℓ ^ ((s : ℝ) + 3 / 2)) := by
        linarith [mul_le_mul_of_nonneg_left h2 hθ.1]
    _ = C * ℓ ^ ((s : ℝ) + 3 / 2) * (θ + ℓ) := by rw [hpow]; ring

/-- Target 11 (Theorem 4 Part 2, Eq. (11)): Unique positive root of the orientation crossover
equation `h^(s+3/2) (θ + h) = ε` with uniform closed-form regime bounds proving the full
one-derivative radial advantage over `θ = 0`, exact upper-bound bias–variance balancing, and
zero-integral bump forward Abel scaling `O(ℓ^(s+3/2) (θ + ℓ))`. -/
theorem t11_orientation_crossover_map_minimax_law :
    (∀ (s : ℕ) (θ ε : ℝ), 1 ≤ s → 0 ≤ θ → θ ≤ 1 → 0 < ε →
      ∃! h : ℝ, 0 < h ∧ h ^ ((s : ℝ) + 3 / 2) * (θ + h) = ε) ∧
    (∀ (s : ℕ) (θ ε h : ℝ), 1 ≤ s → 0 ≤ θ → θ ≤ 1 → 0 < ε → 0 < h →
      h ^ ((s : ℝ) + 3 / 2) * (θ + h) = ε →
      (θ = 0 → h ^ (s : ℝ) = ε ^ ((s : ℝ) / ((s : ℝ) + 5 / 2))) ∧
      (0 < θ →
        (1 / 2 : ℝ) * min ((ε / θ) ^ (1 / ((s : ℝ) + 3 / 2))) (ε ^ (1 / ((s : ℝ) + 5 / 2))) ≤ h ∧
        h ≤ min ((ε / θ) ^ (1 / ((s : ℝ) + 3 / 2))) (ε ^ (1 / ((s : ℝ) + 5 / 2))))) ∧
    (∀ (s : ℕ) (C₁ C₂ θ ε h : ℝ), 1 ≤ s → 0 < C₁ → 0 < C₂ →
      0 ≤ θ → θ ≤ 1 → 0 < ε → 0 < h →
      h ^ ((s : ℝ) + 3 / 2) * (θ + h) = ε →
      C₁ * h ^ (s : ℝ) + C₂ * ε * h ^ (-(3 / 2 : ℝ)) / (θ + h) = (C₁ + C₂) * h ^ (s : ℝ) ∧
      (0 < θ → 1 / (θ + h) ≤ min (θ⁻¹) (h⁻¹) ∧ min (θ⁻¹) (h⁻¹) ≤ 2 / (θ + h))) ∧
    (∀ (b : ℝ → ℝ) (A B : ℝ) (s : ℕ), 0 < A → A < B → 1 ≤ s →
      ContDiff ℝ 2 b → (∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → b x = 0) →
      (∫ x in (0 : ℝ)..1, b x = 0) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (r₀ ℓ : ℝ), A ≤ r₀ → 0 < ℓ → r₀ + ℓ ≤ B →
          let w : ℝ → ℝ := fun r => ℓ ^ ((s : ℝ) + 2) * b ((r - r₀) / ℓ)
          (∀ p : ℝ, 0 ≤ p → |abelOp w p| ≤ C * ℓ ^ ((s : ℝ) + 5 / 2)) ∧
          (∀ p : ℝ, 0 < p → |p * deriv (abelOp w) p| ≤ C * ℓ ^ ((s : ℝ) + 3 / 2)) ∧
          (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ, 0 < p →
            |abelOp w p + θ * (p * deriv (abelOp w) p)| ≤
              C * ℓ ^ ((s : ℝ) + 3 / 2) * (θ + ℓ))) :=
  ⟨t11_unique_root, t11_root_regime_bounds, t11_bias_variance_balance, t11_bump_forward_abel⟩

end GalaxyAstrometry
