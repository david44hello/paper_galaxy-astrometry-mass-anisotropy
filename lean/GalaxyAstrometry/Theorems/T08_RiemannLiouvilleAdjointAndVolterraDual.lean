-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators

private lemma t08_ae_ne (s : Set ℝ) (c : ℝ) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict s), x ≠ c :=
  MeasureTheory.ae_restrict_of_ae (by rw [MeasureTheory.ae_iff]; simp)

private lemma t08_inter_Ioi_Ioc {a b : ℝ} (ha : 0 < a) :
    Set.Ioi (0 : ℝ) ∩ Set.Ioc a b = Set.Ioc a b :=
  Set.inter_eq_right.mpr (fun _ hx => lt_trans ha hx.1)

private lemma t08_conjunct1 (ν g : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (_hint : MeasureTheory.IntegrableOn (fun r => ν r * g r * Real.sqrt (r ^ 2 - x))
      (Set.Ioi (Real.sqrt x))) :
    projQOp ν g (Real.sqrt x) =
      rlRight32 (fun y => ν (Real.sqrt y) * g (Real.sqrt y) / Real.sqrt y) x := by
  unfold projQOp rlRight32
  let φ : ℝ → ℝ := fun y => Real.sqrt y
  have hφ_image : φ '' Set.Ioi x = Set.Ioi (Real.sqrt x) := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Real.sqrt_lt_sqrt (le_of_lt hx) hy
    · intro hr
      have hr_gt : Real.sqrt x < r := hr
      have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr hx) hr_gt
      have hx_lt : x < r ^ 2 := by
        have := Real.sq_sqrt (le_of_lt hx)
        nlinarith [Real.sqrt_nonneg x]
      exact ⟨r ^ 2, hx_lt, Real.sqrt_sq (le_of_lt hr_pos)⟩
  have hφ_inj : Set.InjOn φ (Set.Ioi x) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : 0 ≤ y₁ := le_of_lt (lt_trans hx hy₁)
    have hy₂' : 0 ≤ y₂ := le_of_lt (lt_trans hx hy₂)
    have := congrArg (fun z => z ^ 2) heq
    dsimp only [φ] at this
    rwa [Real.sq_sqrt hy₁', Real.sq_sqrt hy₂'] at this
  have hφ_deriv : ∀ y ∈ Set.Ioi x, HasDerivWithinAt φ (1 / (2 * Real.sqrt y)) (Set.Ioi x) y := by
    intro y hy
    have hy_pos : 0 < y := lt_trans hx hy
    have h1 := (hasDerivAt_id y).sqrt (ne_of_gt hy_pos)
    exact h1.hasDerivWithinAt
  rw [← hφ_image,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy_pos : 0 < y := lt_trans hx hy
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have habs : |1 / (2 * Real.sqrt y)| = 1 / (2 * Real.sqrt y) :=
    abs_of_pos (by positivity)
  dsimp only [φ]
  rw [smul_eq_mul, habs, Real.sq_sqrt (le_of_lt hy_pos), Real.sq_sqrt (le_of_lt hx)]
  field_simp [ne_of_gt hsqrt_pos]

private lemma t08_deriv_zero_outside {κ : ℝ → ℝ} {a b : ℝ}
    (hκ : ContDiff ℝ 2 κ) (hsupp : ∀ x : ℝ, x ∉ Set.Ioo a b → κ x = 0) :
    (∀ x : ℝ, x ∉ Set.Ioo a b → deriv κ x = 0) ∧
    (∀ x : ℝ, x ∉ Set.Ioo a b → iteratedDeriv 2 κ x = 0) := by
  have hd1_open : ∀ x : ℝ, x < a ∨ b < x → deriv κ x = 0 := by
    intro x hx
    have hopen : IsOpen ({y : ℝ | y < a} ∪ {y : ℝ | b < y}) :=
      isOpen_Iio.union isOpen_Ioi
    have hev : κ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      apply hsupp y
      intro hmem
      rcases hy with hlt | hgt
      · have hlt' : y < a := hlt; linarith [hmem.1]
      · have hgt' : b < y := hgt; linarith [hmem.2]
    rw [hev.deriv_eq, deriv_const]
  have hd1_cont : Continuous (deriv κ) := hκ.continuous_deriv (by norm_num)
  have hd1_all : ∀ x : ℝ, x ∉ Set.Ioo a b → deriv κ x = 0 := by
    intro x hx
    rcases le_or_gt x a with hle | hgt
    · rcases eq_or_lt_of_le hle with hxa | hlt
      · rw [hxa]
        have hlim : Filter.Tendsto (deriv κ) (nhdsWithin a (Set.Iio a)) (nhds (deriv κ a)) :=
          hd1_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Filter.Tendsto (deriv κ) (nhdsWithin a (Set.Iio a)) (nhds 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy
            exact (hd1_open y (Or.inl hy)).symm)
        exact tendsto_nhds_unique hlim hlim0
      · exact hd1_open x (Or.inl hlt)
    · have hge : b ≤ x := by
        by_contra hlt; push Not at hlt; exact hx ⟨hgt, hlt⟩
      rcases eq_or_lt_of_le hge with hbx | hlt
      · rw [← hbx]
        have hlim : Filter.Tendsto (deriv κ) (nhdsWithin b (Set.Ioi b)) (nhds (deriv κ b)) :=
          hd1_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Filter.Tendsto (deriv κ) (nhdsWithin b (Set.Ioi b)) (nhds 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy
            exact (hd1_open y (Or.inr hy)).symm)
        exact tendsto_nhds_unique hlim hlim0
      · exact hd1_open x (Or.inr hlt)
  have hd2_eq : iteratedDeriv 2 κ = deriv (deriv κ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd2_open : ∀ x : ℝ, x < a ∨ b < x → iteratedDeriv 2 κ x = 0 := by
    intro x hx
    rw [hd2_eq]
    have hopen : IsOpen ({y : ℝ | y < a} ∪ {y : ℝ | b < y}) :=
      isOpen_Iio.union isOpen_Ioi
    have hev : deriv κ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      apply hd1_all y
      intro hmem
      rcases hy with hlt | hgt
      · have hlt' : y < a := hlt; linarith [hmem.1]
      · have hgt' : b < y := hgt; linarith [hmem.2]
    rw [hev.deriv_eq, deriv_const]
  have hd2_cont : Continuous (iteratedDeriv 2 κ) := hκ.continuous_iteratedDeriv 2 le_rfl
  have hd2_all : ∀ x : ℝ, x ∉ Set.Ioo a b → iteratedDeriv 2 κ x = 0 := by
    intro x hx
    rcases le_or_gt x a with hle | hgt
    · rcases eq_or_lt_of_le hle with hxa | hlt
      · rw [hxa]
        have hlim : Filter.Tendsto (iteratedDeriv 2 κ) (nhdsWithin a (Set.Iio a))
            (nhds (iteratedDeriv 2 κ a)) :=
          hd2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Filter.Tendsto (iteratedDeriv 2 κ) (nhdsWithin a (Set.Iio a)) (nhds 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy
            exact (hd2_open y (Or.inl hy)).symm)
        exact tendsto_nhds_unique hlim hlim0
      · exact hd2_open x (Or.inl hlt)
    · have hge : b ≤ x := by
        by_contra hlt; push Not at hlt; exact hx ⟨hgt, hlt⟩
      rcases eq_or_lt_of_le hge with hbx | hlt
      · rw [← hbx]
        have hlim : Filter.Tendsto (iteratedDeriv 2 κ) (nhdsWithin b (Set.Ioi b))
            (nhds (iteratedDeriv 2 κ b)) :=
          hd2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Filter.Tendsto (iteratedDeriv 2 κ) (nhdsWithin b (Set.Ioi b)) (nhds 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy
            exact (hd2_open y (Or.inr hy)).symm)
        exact tendsto_nhds_unique hlim hlim0
      · exact hd2_open x (Or.inr hlt)
  exact ⟨hd1_all, hd2_all⟩

private lemma t08_beta_half_three_halves :
    ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u) = Real.pi / 2 := by
  let Φ : ℝ → ℝ := fun u => Real.arcsin (Real.sqrt u) + Real.sqrt (u * (1 - u))
  have hcont : ContinuousOn Φ (Set.Icc (0 : ℝ) 1) :=
    ((Real.continuous_arcsin.comp Real.continuous_sqrt).add
      ((continuous_id.mul (continuous_const.sub continuous_id)).sqrt)).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Φ (u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u)) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have h1mu : 0 < 1 - u := by linarith
    have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hsqrt_1mu : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1mu
    have hsqrt_lt1 : Real.sqrt u < 1 := by
      calc Real.sqrt u < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hu0) hu1
        _ = 1 := Real.sqrt_one
    have h1 : HasDerivAt (fun x => Real.arcsin (Real.sqrt x))
        ((1 / Real.sqrt (1 - (Real.sqrt u) ^ 2)) * (1 / (2 * Real.sqrt u))) u := by
      have hsq := (hasDerivAt_id u).sqrt (ne_of_gt hu0)
      have harc := Real.hasDerivAt_arcsin (x := Real.sqrt u) (by linarith) (ne_of_lt hsqrt_lt1)
      exact harc.comp u hsq
    have h2 : HasDerivAt (fun x => Real.sqrt (x * (1 - x)))
        ((1 - 2 * u) / (2 * Real.sqrt (u * (1 - u)))) u := by
      have hpoly : HasDerivAt (fun x => x * (1 - x)) (1 - 2 * u) u := by
        have hsub1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        have hp := (hasDerivAt_id u).mul hsub1
        dsimp only [id_eq] at hp
        have hval : 1 * (1 - u) + u * (-1) = 1 - 2 * u := by ring
        rw [hval] at hp
        exact hp
      exact hpoly.sqrt (ne_of_gt (mul_pos hu0 h1mu))
    have hsum := h1.add h2
    have hval : (1 / Real.sqrt (1 - (Real.sqrt u) ^ 2)) * (1 / (2 * Real.sqrt u)) +
        (1 - 2 * u) / (2 * Real.sqrt (u * (1 - u))) =
        u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u) := by
      rw [Real.sq_sqrt (le_of_lt hu0), Real.sqrt_mul (le_of_lt hu0),
        Real.rpow_neg (le_of_lt hu0), ← Real.sqrt_eq_rpow]
      have hsq1 : Real.sqrt (1 - u) * Real.sqrt (1 - u) = 1 - u :=
        Real.mul_self_sqrt (le_of_lt h1mu)
      field_simp [ne_of_gt hsqrt_u, ne_of_gt hsqrt_1mu]
      nlinarith [hsq1]
    rwa [hval] at hsum
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u))
      MeasureTheory.volume 0 1 := by
    have hdom : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hdom ⊢
    refine hdom.mono' ?_ ?_
    · exact (((continuous_id.measurable.pow_const (-(1 / 2 : ℝ))).mul
        ((continuous_const.sub continuous_id).sqrt.measurable))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have h1mu : 0 ≤ 1 - u := by linarith [hu.2]
      have hsq_le : Real.sqrt (1 - u) ≤ 1 := by
        calc Real.sqrt (1 - u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u)
          ≤ u ^ (-(1 / 2 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hsq_le (le_of_lt (Real.rpow_pos_of_pos hu0 _))
        _ = u ^ (-(1 / 2 : ℝ)) := mul_one _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint]
  dsimp only [Φ]
  simp [Real.arcsin_one, Real.arcsin_zero]

private lemma t08_beta_interval {t y : ℝ} (hty : t < y) :
    ∫ x in Set.Ioc t y, (x - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - x) = (Real.pi / 2) * (y - t) := by
  have hd_pos : 0 < y - t := sub_pos.mpr hty
  rw [← intervalIntegral.integral_of_le (le_of_lt hty)]
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun x => (x - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - x)) (a := (0 : ℝ)) (b := 1)
    (c := y - t) (d := t) (ne_of_gt hd_pos)
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
  have hlhs : ∫ u in (0 : ℝ)..1,
      ((y - t) * u + t - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - ((y - t) * u + t)) =
      (y - t) ^ (0 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u) := by
    rw [Real.rpow_zero, one_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu0 : 0 ≤ u := hu.1
    have h1mu : 0 ≤ 1 - u := by linarith [hu.2]
    have h1 : (y - t) * u + t - t = (y - t) * u := by ring
    have h2 : y - ((y - t) * u + t) = (y - t) * (1 - u) := by ring
    dsimp only
    rw [h1, h2, Real.mul_rpow (le_of_lt hd_pos) hu0, Real.sqrt_mul (le_of_lt hd_pos)]
    have hcancel : (y - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - t) = 1 := by
      rw [Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow,
        inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hd_pos))]
    calc (y - t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (y - t) * Real.sqrt (1 - u))
        = ((y - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - t)) * (u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u)) := by ring
      _ = u ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 - u) := by rw [hcancel, one_mul]
  rw [hlhs, Real.rpow_zero, one_mul, t08_beta_half_three_halves] at hsub
  have hne : y - t ≠ 0 := ne_of_gt hd_pos
  have heq : ∫ x in t..y, (x - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - x) =
      (y - t) * (Real.pi / 2) := by
    have := congrArg (fun z => (y - t) * z) hsub
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at this
    exact this.symm
  linarith

private lemma t08_rpow_neg_half_Ioc {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, (b - t) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (b - a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) b (a := a) (b := b)
  simp only [sub_self] at h1
  rw [h1, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hexp, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  ring

private lemma t08_conjunct2 (κ F : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hκ : ContDiff ℝ 2 κ) (hκ_supp : ∀ x : ℝ, x ∉ Set.Ioo a b → κ x = 0)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_supp : ∀ y : ℝ, b < y → F y = 0) :
    ∫ x in Set.Ioi (0 : ℝ), rlLeft32 κ x * rlRight32 F x =
      (Real.pi / 2) * ∫ y in Set.Ioi (0 : ℝ), κ y * F y := by
  have ⟨hd1_supp, hd2_supp⟩ := t08_deriv_zero_outside hκ hκ_supp
  have hd2_cont : Continuous (iteratedDeriv 2 κ) := hκ.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.continuousOn (s := Set.Icc a b))
  set M₂' : ℝ := max M₂ 0
  have hM₂_nonneg : 0 ≤ M₂' := le_max_right _ _
  have hd2_abs : ∀ t : ℝ, |iteratedDeriv 2 κ t| ≤ M₂' := by
    intro t
    by_cases ht : t ∈ Set.Ioo a b
    · calc |iteratedDeriv 2 κ t| = ‖iteratedDeriv 2 κ t‖ := (Real.norm_eq_abs _).symm
        _ ≤ M₂ := hM₂ t (Set.Ioo_subset_Icc_self ht)
        _ ≤ M₂' := le_max_left _ _
    · rw [hd2_supp t ht, abs_zero]; exact hM₂_nonneg
  obtain ⟨M_F, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.mono (fun y (hy : y ∈ Set.Icc a b) => le_trans (le_of_lt ha) hy.1))
  set M_F' : ℝ := max M_F 0
  have hMF_nonneg : 0 ≤ M_F' := le_max_right _ _
  have hF_abs : ∀ y ∈ Set.Icc a b, |F y| ≤ M_F' := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hMF y hy) (le_max_left _ _)
  -- Reduce LHS to Set.Ioc a b
  have hrlL_zero : ∀ x : ℝ, 0 < x → x ≤ a → rlLeft32 κ x = 0 := by
    intro x hx hxa
    unfold rlLeft32
    rw [intervalIntegral.integral_of_le (le_of_lt hx)]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hnot : t ∉ Set.Ioo a b := fun h => by linarith [ht.2, h.1]
    rw [hd2_supp t hnot, mul_zero]
  have hrlR_zero : ∀ x : ℝ, b ≤ x → rlRight32 F x = 0 := by
    intro x hbx
    unfold rlRight32
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rw [hF_supp y (lt_of_le_of_lt hbx hy), mul_zero]
  have hrlL_Ioc : ∀ x : ℝ, a < x →
      rlLeft32 κ x = ∫ t in Set.Ioc a x, (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t := by
    intro x hax
    unfold rlLeft32
    rw [intervalIntegral.integral_of_le (le_of_lt (lt_trans ha hax))]
    have hsplit : Set.Ioc (0 : ℝ) x = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a x :=
      (Set.Ioc_union_Ioc_eq_Ioc (le_of_lt ha) (le_of_lt hax)).symm
    have h_eq : Set.EqOn (fun t => (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t)
        (Set.indicator (Set.Ioc a x) (fun t => (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t))
        (Set.Ioc (0 : ℝ) x) := by
      intro t ht
      dsimp only
      by_cases hmem : t ∈ Set.Ioc a x
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hle : t ≤ a := by
          by_contra hgt; push Not at hgt; exact hmem ⟨hgt, ht.2⟩
        rw [hd2_supp t (fun h => not_lt.mpr hle h.1), mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_of_lt ha))]
  have hrlR_Ioc : ∀ x : ℝ, a < x → x ≤ b →
      rlRight32 F x = ∫ y in Set.Ioc x b, Real.sqrt (y - x) * F y := by
    intro x hax hxb
    unfold rlRight32
    have h_eq : Set.EqOn (fun y => Real.sqrt (y - x) * F y)
        (Set.indicator (Set.Ioc x b) (fun y => Real.sqrt (y - x) * F y)) (Set.Ioi x) := by
      intro y hy
      dsimp only
      by_cases hmem : y ∈ Set.Ioc x b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hgt : b < y := by
          by_contra hle; push Not at hle; exact hmem ⟨hy, hle⟩
        rw [hF_supp y hgt, mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (show Set.Ioc x b ⊆ Set.Ioi x from fun y hy => hy.1)]
  have hLHS_red : ∫ x in Set.Ioi (0 : ℝ), rlLeft32 κ x * rlRight32 F x =
      ∫ x in Set.Ioc a b, rlLeft32 κ x * rlRight32 F x := by
    have h_eq : Set.EqOn (fun x => rlLeft32 κ x * rlRight32 F x)
        (Set.indicator (Set.Ioc a b) (fun x => rlLeft32 κ x * rlRight32 F x)) (Set.Ioi (0 : ℝ)) := by
      intro x hx
      dsimp only
      by_cases hmem : x ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        rcases le_or_gt x a with hle | hgt
        · rw [hrlL_zero x hx hle, zero_mul]
        · have hge : b ≤ x := by
            by_contra hlt; push Not at hlt; exact hmem ⟨hgt, le_of_lt hlt⟩
          rw [hrlR_zero x hge, mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, t08_inter_Ioi_Ioc ha]
  have hRHS_red : ∫ y in Set.Ioi (0 : ℝ), κ y * F y = ∫ y in Set.Ioc a b, κ y * F y := by
    have h_eq : Set.EqOn (fun y => κ y * F y)
        (Set.indicator (Set.Ioc a b) (fun y => κ y * F y)) (Set.Ioi (0 : ℝ)) := by
      intro y _
      dsimp only
      by_cases hmem : y ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, hκ_supp y (fun h => hmem ⟨h.1, le_of_lt h.2⟩), zero_mul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_eq,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, t08_inter_Ioi_Ioc ha]
  -- Uniform bound and measurability of rlLeft32 κ on Ioc a b
  have hrlL_bound : ∀ x ∈ Set.Ioc a b, |rlLeft32 κ x| ≤ 2 * Real.sqrt (b - a) * M₂' := by
    intro x hx
    rw [hrlL_Ioc x hx.1]
    have hint_ker : MeasureTheory.IntegrableOn (fun t : ℝ => (x - t) ^ (-(1 / 2 : ℝ))) (Set.Ioc a x) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hx.1)]
      have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := x - a)
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      simpa [sub_self, sub_zero] using (h1.comp_sub_left x).symm
    have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume.restrict (Set.Ioc a x))
      (f := fun t => (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t)
    have hint_rhs : MeasureTheory.IntegrableOn (fun t => M₂' * (x - t) ^ (-(1 / 2 : ℝ))) (Set.Ioc a x) :=
      hint_ker.const_mul M₂'
    have hint_lhs : MeasureTheory.IntegrableOn
        (fun t => ‖(x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t‖) (Set.Ioc a x) := by
      refine hint_rhs.mono' ?_ ?_
      · exact ((((continuous_const.sub continuous_id).measurable.pow_const (-(1 / 2 : ℝ))).mul
          hd2_cont.measurable).norm).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)]
        calc (x - t) ^ (-(1 / 2 : ℝ)) * |iteratedDeriv 2 κ t|
            ≤ (x - t) ^ (-(1 / 2 : ℝ)) * M₂' :=
              mul_le_mul_of_nonneg_left (hd2_abs t) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
          _ = M₂' * (x - t) ^ (-(1 / 2 : ℝ)) := by ring
    have hmono : (∫ t in Set.Ioc a x, ‖(x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t‖) ≤
        ∫ t in Set.Ioc a x, M₂' * (x - t) ^ (-(1 / 2 : ℝ)) := by
      refine MeasureTheory.integral_mono_ae hint_lhs hint_rhs ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)]
      calc (x - t) ^ (-(1 / 2 : ℝ)) * |iteratedDeriv 2 κ t|
          ≤ (x - t) ^ (-(1 / 2 : ℝ)) * M₂' :=
            mul_le_mul_of_nonneg_left (hd2_abs t) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
        _ = M₂' * (x - t) ^ (-(1 / 2 : ℝ)) := by ring
    calc |∫ t in Set.Ioc a x, (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t|
        = ‖∫ t in Set.Ioc a x, (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioc a x, ‖(x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t‖ := hnorm_le
      _ ≤ ∫ t in Set.Ioc a x, M₂' * (x - t) ^ (-(1 / 2 : ℝ)) := hmono
      _ = M₂' * (2 * Real.sqrt (x - a)) := by
          rw [MeasureTheory.integral_const_mul, t08_rpow_neg_half_Ioc (le_of_lt hx.1)]
      _ ≤ M₂' * (2 * Real.sqrt (b - a)) := by
          have := Real.sqrt_le_sqrt (show x - a ≤ b - a by linarith [hx.2])
          nlinarith
      _ = 2 * Real.sqrt (b - a) * M₂' := by ring
  -- Inner identity for fixed y ∈ Ioc a b: ∫ x in Ioc a y, rlLeft32 κ x * √(y - x) = (π/2) * κ y
  have hinner_y : ∀ y ∈ Set.Ioc a b,
      ∫ x in Set.Ioc a y, rlLeft32 κ x * Real.sqrt (y - x) = (Real.pi / 2) * κ y := by
    intro y hy
    have hay : a < y := hy.1
    let μy : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc a y)
    let K : ℝ × ℝ → ℝ := fun q =>
      if q.2 < q.1 then (q.1 - q.2) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ q.2 * Real.sqrt (y - q.1) else 0
    have hK_meas : MeasureTheory.AEStronglyMeasurable K (μy.prod μy) := by
      have hopen : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
        (isOpen_lt continuous_snd continuous_fst).measurableSet
      have hbody : MeasureTheory.AEStronglyMeasurable
          (fun q : ℝ × ℝ => (q.1 - q.2) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ q.2 * Real.sqrt (y - q.1))
          (μy.prod μy) :=
        ((((continuous_fst.sub continuous_snd).measurable.pow_const (-(1 / 2 : ℝ))).mul
          (hd2_cont.comp continuous_snd).measurable).mul
          ((continuous_const.sub continuous_fst).sqrt.measurable)).aestronglyMeasurable
      have heq_pw : K = Set.piecewise {q : ℝ × ℝ | q.2 < q.1}
          (fun q : ℝ × ℝ => (q.1 - q.2) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ q.2 * Real.sqrt (y - q.1))
          (fun _ => 0) := by
        ext q; simp [K, Set.piecewise]
      rw [heq_pw]
      exact hbody.restrict.piecewise hopen.nullMeasurableSet MeasureTheory.aestronglyMeasurable_const
    have hK_int : MeasureTheory.Integrable K (μy.prod μy) := by
      rw [MeasureTheory.integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have hdom_t : MeasureTheory.IntegrableOn
            (fun x : ℝ => M₂' * Real.sqrt (y - a) * (x - t) ^ (-(1 / 2 : ℝ))) (Set.Ioc t y) := by
          have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := y - t)
            (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
          have h2 : IntervalIntegrable (fun x : ℝ => (x - t) ^ (-(1 / 2 : ℝ)))
              MeasureTheory.volume t y := by
            simpa [sub_self] using h1.comp_sub_right t
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2] at h2
          exact h2.const_mul (M₂' * Real.sqrt (y - a))
        have hind_int : MeasureTheory.Integrable
            (Set.indicator (Set.Ioc t y) (fun x : ℝ => M₂' * Real.sqrt (y - a) * (x - t) ^ (-(1 / 2 : ℝ))))
            μy :=
          ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hdom_t).restrict
        refine hind_int.mono' ?_ ?_
        · have hopen_t : MeasurableSet {x : ℝ | t < x} := isOpen_Ioi.measurableSet
          have hbody_t : MeasureTheory.AEStronglyMeasurable
              (fun x : ℝ => (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t * Real.sqrt (y - x)) μy :=
            ((((continuous_id.sub continuous_const).measurable.pow_const (-(1 / 2 : ℝ))).mul
              measurable_const).mul ((continuous_const.sub continuous_id).sqrt.measurable)).aestronglyMeasurable
          have heq_t : (fun x => K (x, t)) = Set.piecewise {x : ℝ | t < x}
              (fun x : ℝ => (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t * Real.sqrt (y - x))
              (fun _ => 0) := by
            ext x; simp [K, Set.piecewise]
          rw [heq_t]
          exact hbody_t.restrict.piecewise hopen_t.nullMeasurableSet MeasureTheory.aestronglyMeasurable_const
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
          dsimp only [K]
          by_cases htx : t < x
          · have hmem : x ∈ Set.Ioc t y := ⟨htx, hx.2⟩
            simp only [htx, ↓reduceIte, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
            rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt htx)) _),
              abs_of_nonneg (Real.sqrt_nonneg _)]
            have hsq_le : Real.sqrt (y - x) ≤ Real.sqrt (y - a) :=
              Real.sqrt_le_sqrt (by linarith [hx.1])
            have hrpow_nn : 0 ≤ (x - t) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt htx)) _
            calc (x - t) ^ (-(1 / 2 : ℝ)) * |iteratedDeriv 2 κ t| * Real.sqrt (y - x)
                ≤ (x - t) ^ (-(1 / 2 : ℝ)) * M₂' * Real.sqrt (y - a) := by
                  have h1 : (x - t) ^ (-(1 / 2 : ℝ)) * |iteratedDeriv 2 κ t| ≤
                      (x - t) ^ (-(1 / 2 : ℝ)) * M₂' :=
                    mul_le_mul_of_nonneg_left (hd2_abs t) hrpow_nn
                  exact mul_le_mul h1 hsq_le (Real.sqrt_nonneg _) (by positivity)
              _ = M₂' * Real.sqrt (y - a) * (x - t) ^ (-(1 / 2 : ℝ)) := by ring
          · have hnot : x ∉ Set.Ioc t y := fun hm => htx hm.1
            simp only [htx, ↓reduceIte, Set.indicator_of_notMem hnot, norm_zero, le_refl]
      · have hconst : MeasureTheory.Integrable (fun _ : ℝ => (Real.pi / 2) * (y - a) * M₂') μy :=
          MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hslice_norm : ∀ t ∈ Set.Ioc a y,
            (∫ x in Set.Ioc a y, ‖K (x, t)‖) =
              |iteratedDeriv 2 κ t| * ((Real.pi / 2) * (y - t)) := by
          intro t ht
          rcases eq_or_lt_of_le ht.2 with rfl | hty
          · have hz : ∀ x ∈ Set.Ioc a t, ‖K (x, t)‖ = 0 := by
              intro x hx
              have hnot : ¬ t < x := not_lt.mpr hx.2
              dsimp only [K]; simp [hnot]
            rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hz]
            simp
          · have h_eq : Set.EqOn (fun x => ‖K (x, t)‖)
                (Set.indicator (Set.Ioc t y) (fun x => |iteratedDeriv 2 κ t| *
                  ((x - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - x)))) (Set.Ioc a y) := by
              intro x hx
              dsimp only [K]
              by_cases htx : t < x
              · have hmem : x ∈ Set.Ioc t y := ⟨htx, hx.2⟩
                simp only [htx, ↓reduceIte, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
                rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt htx)) _),
                  abs_of_nonneg (Real.sqrt_nonneg _)]
                ring
              · have hnot : x ∉ Set.Ioc t y := fun hm => htx hm.1
                simp only [htx, ↓reduceIte, Set.indicator_of_notMem hnot, norm_zero]
            rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq,
              MeasureTheory.setIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_of_lt ht.1)),
              MeasureTheory.integral_const_mul, t08_beta_interval hty]
        have hmeas_norm : MeasureTheory.AEStronglyMeasurable (fun t => ∫ x in Set.Ioc a y, ‖K (x, t)‖) μy := by
          have hcont_rhs : Continuous (fun t : ℝ => |iteratedDeriv 2 κ t| * ((Real.pi / 2) * (y - t))) :=
            hd2_cont.abs.mul (continuous_const.mul (continuous_const.sub continuous_id))
          exact hcont_rhs.aestronglyMeasurable.congr
            (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hslice_norm t ht).symm)
        refine hconst.mono' hmeas_norm ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)),
          hslice_norm t ht]
        have hpi : 0 ≤ Real.pi / 2 := by positivity
        have hle1 : y - t ≤ y - a := by linarith [ht.1]
        have hle2 : 0 ≤ y - t := sub_nonneg.mpr ht.2
        calc |iteratedDeriv 2 κ t| * ((Real.pi / 2) * (y - t))
            ≤ M₂' * ((Real.pi / 2) * (y - a)) :=
              mul_le_mul (hd2_abs t) (mul_le_mul_of_nonneg_left hle1 hpi) (by positivity) hM₂_nonneg
          _ = (Real.pi / 2) * (y - a) * M₂' := by ring
    have hLHS_K : ∫ x in Set.Ioc a y, rlLeft32 κ x * Real.sqrt (y - x) =
        ∫ x in Set.Ioc a y, ∫ t in Set.Ioc a y, K (x, t) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      dsimp only
      rw [hrlL_Ioc x hx.1, ← MeasureTheory.integral_mul_const]
      have h_eq : Set.EqOn (fun t => (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t * Real.sqrt (y - x))
          (fun t => K (x, t)) (Set.Ioc a x) := by
        intro t ht
        dsimp only [K]
        by_cases htx : t < x
        · simp only [htx, ↓reduceIte]
        · have heq : t = x := le_antisymm ht.2 (not_lt.mp htx)
          subst heq
          simp only [lt_irrefl, ↓reduceIte, sub_self, Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) ≠ 0),
            zero_mul]
      have h_ind : Set.EqOn (fun t => K (x, t))
          (Set.indicator (Set.Ioc a x) (fun t => K (x, t))) (Set.Ioc a y) := by
        intro t ht
        dsimp only
        by_cases hmem : t ∈ Set.Ioc a x
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          have hle : x ≤ t := by
            by_contra hlt; push Not at hlt; exact hmem ⟨ht.1, le_of_lt hlt⟩
          dsimp only [K]
          simp only [not_lt.mpr hle, ↓reduceIte]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_ind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hx.2),
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq]
    rw [hLHS_K, MeasureTheory.integral_integral_swap hK_int]
    have h_eval_t : ∫ t in Set.Ioc a y, ∫ x in Set.Ioc a y, K (x, t) =
        ∫ t in Set.Ioc a y, (Real.pi / 2) * ((y - t) * iteratedDeriv 2 κ t) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only
      rcases eq_or_lt_of_le ht.2 with rfl | hty
      · have hz : ∀ x ∈ Set.Ioc a t, K (x, t) = 0 := by
          intro x hx; dsimp only [K]; simp [not_lt.mpr hx.2]
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hz]; simp
      · have h_eq : Set.EqOn (fun x => K (x, t))
            (Set.indicator (Set.Ioc t y) (fun x =>
              iteratedDeriv 2 κ t * ((x - t) ^ (-(1 / 2 : ℝ)) * Real.sqrt (y - x))))
            (Set.Ioc a y) := by
          intro x hx
          dsimp only [K]
          by_cases htx : t < x
          · have hmem : x ∈ Set.Ioc t y := ⟨htx, hx.2⟩
            simp only [htx, ↓reduceIte, Set.indicator_of_mem hmem]; ring
          · have hnot : x ∉ Set.Ioc t y := fun hm => htx hm.1
            simp only [htx, ↓reduceIte, Set.indicator_of_notMem hnot]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_eq,
          MeasureTheory.setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_of_lt ht.1)),
          MeasureTheory.integral_const_mul, t08_beta_interval hty]
        ring
    rw [h_eval_t, MeasureTheory.integral_const_mul]
    congr 1
    -- ∫ t in Ioc a y, (y - t) * κ''(t) = κ y via Ψ(t) = (y - t) κ'(t) + κ(t)
    rw [← intervalIntegral.integral_of_le (le_of_lt hay)]
    let Ψ : ℝ → ℝ := fun t => (y - t) * deriv κ t + κ t
    have hΨ_deriv : ∀ t ∈ Set.uIcc a y, HasDerivAt Ψ ((y - t) * iteratedDeriv 2 κ t) t := by
      intro t _
      have h1 : HasDerivAt (fun x => y - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub y
      have hd1_diff : Differentiable ℝ (deriv κ) :=
        (contDiff_succ_iff_deriv.mp hκ).2.2.differentiable one_ne_zero
      have h2 : HasDerivAt (deriv κ) (iteratedDeriv 2 κ t) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hd1_diff t).hasDerivAt
      have h3 : HasDerivAt κ (deriv κ t) t :=
        (hκ.differentiable (by norm_num) t).hasDerivAt
      have hsum := (h1.mul h2).add h3
      have hval : -1 * deriv κ t + (y - t) * iteratedDeriv 2 κ t + deriv κ t =
          (y - t) * iteratedDeriv 2 κ t := by ring
      rwa [hval] at hsum
    have hint_Ψ : IntervalIntegrable (fun t => (y - t) * iteratedDeriv 2 κ t) MeasureTheory.volume a y :=
      ((continuous_const.sub continuous_id).mul hd2_cont).intervalIntegrable a y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hint_Ψ]
    dsimp only [Ψ]
    rw [sub_self, zero_mul, zero_add, hκ_supp a (fun h => lt_irrefl a h.1),
      hd1_supp a (fun h => lt_irrefl a h.1), mul_zero, add_zero, sub_zero]
  -- Outer Fubini on Set.Ioc a b × Set.Ioc a b!
  rw [hLHS_red, hRHS_red]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc a b)
  let G : ℝ × ℝ → ℝ := fun q => if q.1 < q.2 then rlLeft32 κ q.1 * (Real.sqrt (q.2 - q.1) * F q.2) else 0
  have hrlL_meas : MeasureTheory.AEStronglyMeasurable (rlLeft32 κ) μ := by
    -- rlLeft32 κ is continuous on (a, b] (or measurable via integral_prod_right)
    have hcont : ContinuousOn (fun x => ∫ u in (0 : ℝ)..1,
        u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (x - a) * iteratedDeriv 2 κ (a + (x - a) * (1 - u)))) (Set.Icc a b) := by
      -- even simpler: x ↦ ∫ t in a..x, ... = √(x-a) ∫_0^1 u^(-1/2) κ''(x - (x-a)u) du is continuous!
      have hdom : MeasureTheory.Integrable (fun u : ℝ => Real.sqrt (b - a) * M₂' * u ^ (-(1 / 2 : ℝ)))
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h1
        exact h1.const_mul (Real.sqrt (b - a) * M₂')
      have hEq : (fun x => ∫ u in (0 : ℝ)..1,
          u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (x - a) * iteratedDeriv 2 κ (a + (x - a) * (1 - u)))) =
          (fun x => ∫ u in Set.Ioc (0 : ℝ) 1,
          u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (x - a) * iteratedDeriv 2 κ (a + (x - a) * (1 - u)))) := by
        ext x; rw [intervalIntegral.integral_of_le (by norm_num)]
      rw [hEq]
      apply MeasureTheory.continuousOn_of_dominated (bound := fun u : ℝ => Real.sqrt (b - a) * M₂' * u ^ (-(1 / 2 : ℝ)))
      · intro x _
        exact ((continuous_id.measurable.pow_const (-(1 / 2 : ℝ))).mul
          (continuous_const.mul (hd2_cont.comp (continuous_const.add
            (continuous_const.mul (continuous_const.sub continuous_id))))).measurable).aestronglyMeasurable
      · intro x hx
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : Real.sqrt (x - a) ≤ Real.sqrt (b - a) := Real.sqrt_le_sqrt (by linarith [hx.2])
        have h1 : Real.sqrt (x - a) * |iteratedDeriv 2 κ (a + (x - a) * (1 - u))| ≤
            Real.sqrt (b - a) * M₂' :=
          mul_le_mul hsq (hd2_abs _) (abs_nonneg _) (Real.sqrt_nonneg _)
        calc u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (x - a) * |iteratedDeriv 2 κ (a + (x - a) * (1 - u))|)
            ≤ u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (b - a) * M₂') :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hu.1) _)
          _ = Real.sqrt (b - a) * M₂' * u ^ (-(1 / 2 : ℝ)) := by ring
      · exact hdom
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u _
        exact (continuousOn_const.mul
          (((continuous_id.sub continuous_const).sqrt.continuousOn).mul
            (hd2_cont.comp (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const))).continuousOn))
    have hEq_rlL : Set.EqOn (rlLeft32 κ)
        (fun x => ∫ u in (0 : ℝ)..1,
          u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (x - a) * iteratedDeriv 2 κ (a + (x - a) * (1 - u))))
        (Set.Ioc a b) := by
      intro x hx
      have hxa : 0 < x - a := sub_pos.mpr hx.1
      rw [hrlL_Ioc x hx.1, ← intervalIntegral.integral_of_le (le_of_lt hx.1)]
      have hsub := intervalIntegral.integral_comp_mul_add
        (f := fun t => (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t) (a := (0 : ℝ)) (b := 1)
        (c := -(x - a)) (d := x) (neg_ne_zero.mpr (ne_of_gt hxa))
      have hbd1 : -(x - a) * 0 + x = x := by ring
      have hbd2 : -(x - a) * 1 + x = a := by ring
      rw [hbd1, hbd2, intervalIntegral.integral_symm a x] at hsub
      have hval : ∫ t in a..x, (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t =
          (x - a) * ∫ u in (0 : ℝ)..1,
            (x - (-(x - a) * u + x)) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ (-(x - a) * u + x) := by
        have := congrArg (fun z => -(x - a) * z) hsub
        have hne : -(x - a) ≠ 0 := neg_ne_zero.mpr (ne_of_gt hxa)
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at this
        linarith
      rw [hval, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have harg1 : x - (-(x - a) * u + x) = (x - a) * u := by ring
      have harg2 : -(x - a) * u + x = a + (x - a) * (1 - u) := by ring
      rw [harg1, harg2, Real.mul_rpow (le_of_lt hxa) hu.1]
      have hpow : (x - a) * (x - a) ^ (-(1 / 2 : ℝ)) = Real.sqrt (x - a) := by
        rw [Real.rpow_neg (le_of_lt hxa), ← Real.sqrt_eq_rpow]
        have hsq := Real.mul_self_sqrt (le_of_lt hxa)
        have hne : Real.sqrt (x - a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxa)
        field_simp [hne]; linarith
      calc (x - a) * ((x - a) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) *
            iteratedDeriv 2 κ (a + (x - a) * (1 - u)))
          = ((x - a) * (x - a) ^ (-(1 / 2 : ℝ))) *
              (u ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ (a + (x - a) * (1 - u))) := by ring
        _ = u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (x - a) * iteratedDeriv 2 κ (a + (x - a) * (1 - u))) := by
            rw [hpow]; ring
    exact ((hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).congr
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => (hEq_rlL hx).symm)
  have hG_meas : MeasureTheory.AEStronglyMeasurable G (μ.prod μ) := by
    have hopen : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hF_meas : MeasureTheory.AEStronglyMeasurable F μ :=
      (hF_cont.mono (fun y (hy : y ∈ Set.Ioc a b) => le_of_lt (lt_trans ha hy.1))).aestronglyMeasurable
        measurableSet_Ioc
    have hbody : MeasureTheory.AEStronglyMeasurable
        (fun q : ℝ × ℝ => rlLeft32 κ q.1 * (Real.sqrt (q.2 - q.1) * F q.2)) (μ.prod μ) :=
      hrlL_meas.comp_fst.mul (((continuous_snd.sub continuous_fst).sqrt.aestronglyMeasurable).mul hF_meas.comp_snd)
    have heq_pw : G = Set.piecewise {q : ℝ × ℝ | q.1 < q.2}
        (fun q : ℝ × ℝ => rlLeft32 κ q.1 * (Real.sqrt (q.2 - q.1) * F q.2)) (fun _ => 0) := by
      ext q; simp [G, Set.piecewise]
    rw [heq_pw]
    exact hbody.restrict.piecewise hopen.nullMeasurableSet MeasureTheory.aestronglyMeasurable_const
  have hG_int : MeasureTheory.Integrable G (μ.prod μ) := by
    have hfin : (μ.prod μ) Set.univ < ⊤ := by
      rw [← Set.univ_prod_univ, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [μ]) (by simp [μ])
    have : MeasureTheory.IsFiniteMeasure (μ.prod μ) := ⟨hfin⟩
    have hconst : MeasureTheory.Integrable
        (fun _ : ℝ × ℝ => (2 * Real.sqrt (b - a) * M₂') * (Real.sqrt (b - a) * M_F')) (μ.prod μ) :=
      MeasureTheory.integrable_const _
    refine hconst.mono' hG_meas ?_
    have hae : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q.1 ∈ Set.Ioc a b ∧ q.2 ∈ Set.Ioc a b := by
      dsimp only [μ]
      rw [MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with q ⟨hq1, hq2⟩
    dsimp only [G]
    by_cases hlt : q.1 < q.2
    · simp only [hlt, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : Real.sqrt (q.2 - q.1) ≤ Real.sqrt (b - a) :=
        Real.sqrt_le_sqrt (by linarith [hq1.1, hq2.2])
      have h1 := hrlL_bound q.1 hq1
      have h2 := hF_abs q.2 (Set.Ioc_subset_Icc_self hq2)
      exact mul_le_mul h1 (mul_le_mul hsq h2 (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity)
    · simp only [hlt, ↓reduceIte, norm_zero]
      positivity
  have hLHS_G : ∫ x in Set.Ioc a b, rlLeft32 κ x * rlRight32 F x =
      ∫ x in Set.Ioc a b, ∫ y in Set.Ioc a b, G (x, y) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [hrlR_Ioc x hx.1 hx.2, ← MeasureTheory.integral_const_mul]
    have h_ind : Set.EqOn (fun y => G (x, y))
        (Set.indicator (Set.Ioc x b) (fun y => rlLeft32 κ x * (Real.sqrt (y - x) * F y))) (Set.Ioc a b) := by
      intro y hy
      dsimp only [G]
      by_cases hxy : x < y
      · have hmem : y ∈ Set.Ioc x b := ⟨hxy, hy.2⟩
        simp only [hxy, ↓reduceIte, Set.indicator_of_mem hmem]
      · have hnot : y ∉ Set.Ioc x b := fun hm => hxy hm.1
        simp only [hxy, ↓reduceIte, Set.indicator_of_notMem hnot]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_of_lt hx.1))]
  rw [hLHS_G, MeasureTheory.integral_integral_swap hG_int, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have h_ind : Set.EqOn (fun x => G (x, y))
      (Set.indicator (Set.Ioc a y) (fun x => (rlLeft32 κ x * Real.sqrt (y - x)) * F y)) (Set.Ioc a b) := by
    intro x hx
    dsimp only [G]
    by_cases hxy : x < y
    · have hmem : x ∈ Set.Ioc a y := ⟨hx.1, le_of_lt hxy⟩
      simp only [hxy, ↓reduceIte, Set.indicator_of_mem hmem]; ring
    · have hle : y ≤ x := not_lt.mp hxy
      rcases eq_or_lt_of_le hle with rfl | hgt
      · simp only [lt_irrefl, ↓reduceIte]
        by_cases hmem : y ∈ Set.Ioc a y
        · rw [Set.indicator_of_mem hmem, sub_self, Real.sqrt_zero, mul_zero, zero_mul]
        · rw [Set.indicator_of_notMem hmem]
      · have hnot : x ∉ Set.Ioc a y := fun hm => not_lt.mpr hm.2 hgt
        simp only [hxy, ↓reduceIte, Set.indicator_of_notMem hnot]
  dsimp only
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_ind,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hy.2),
    MeasureTheory.integral_mul_const, hinner_y y hy]
  ring

private lemma t08_conjunct3 (κ : ℝ → ℝ) (x₀ : ℝ) (hx₀ : 0 < x₀)
    (hκ3 : ContDiff ℝ 3 κ) (hκ_supp : ∀ u : ℝ, u ∉ Set.Ioo (0 : ℝ) 1 → κ u = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        let φ : ℝ → ℝ := rlLeft32 (fun y => h⁻¹ * κ ((y - x₀) / h))
        (∫ x in Set.Icc x₀ (x₀ + 1), |φ x|) ≤ C * h ^ (-(3 / 2 : ℝ)) ∧
        (∫ x in Set.Icc x₀ (x₀ + 1), (φ x) ^ 2) ≤ C * h ^ (-4 : ℤ) := by
  have hκ2 : ContDiff ℝ 2 κ := hκ3.of_le (by norm_num)
  have ⟨hd1_supp, hd2_supp⟩ := t08_deriv_zero_outside hκ2 hκ_supp
  have hd2_cont : Continuous (iteratedDeriv 2 κ) := hκ2.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hκ2.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  set M₀' : ℝ := max M₀ 0
  set M₂' : ℝ := max M₂ 0
  have hM₀_nn : 0 ≤ M₀' := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂' := le_max_right _ _
  have hκ_abs : ∀ u : ℝ, |κ u| ≤ M₀' := by
    intro u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ u (Set.Ioo_subset_Icc_self hu)) (le_max_left _ _)
    · rw [hκ_supp u hu, abs_zero]; exact hM₀_nn
  have hd2_abs : ∀ u : ℝ, |iteratedDeriv 2 κ u| ≤ M₂' := by
    intro u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₂ u (Set.Ioo_subset_Icc_self hu)) (le_max_left _ _)
    · rw [hd2_supp u hu, abs_zero]; exact hM₂_nn
  let Φ : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u
  let B : ℝ := 27 * M₂' + 12 * M₀'
  have hB_nn : 0 ≤ B := by positivity
  -- Unified decay bound: ∀ v ≥ 0, |Φ v| ≤ B / (1 + v) ^ 2
  have hΦ_bound : ∀ v : ℝ, 0 ≤ v → |Φ v| ≤ B / (1 + v) ^ 2 := by
    intro v hv
    by_cases hv2 : v ≤ 2
    · -- Case 0 ≤ v ≤ 2: |Φ v| ≤ 2 √v M₂' ≤ 3 M₂' ≤ 27 M₂' / (1 + v)² ≤ B / (1 + v)²
      dsimp only [Φ]
      rw [intervalIntegral.integral_of_le hv]
      have hint_ker : MeasureTheory.IntegrableOn (fun u : ℝ => (v - u) ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 v) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hv]
        have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := v)
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        simpa [sub_self, sub_zero] using (h1.comp_sub_left v).symm
      have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) v))
        (f := fun u => (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u)
      have hint_rhs : MeasureTheory.IntegrableOn (fun u => M₂' * (v - u) ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 v) :=
        hint_ker.const_mul M₂'
      have hint_lhs : MeasureTheory.IntegrableOn
          (fun u => ‖(v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u‖) (Set.Ioc 0 v) := by
        refine hint_rhs.mono' ?_ ?_
        · exact ((((continuous_const.sub continuous_id).measurable.pow_const (-(1 / 2 : ℝ))).mul
            hd2_cont.measurable).norm).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)]
          calc (v - u) ^ (-(1 / 2 : ℝ)) * |iteratedDeriv 2 κ u|
              ≤ (v - u) ^ (-(1 / 2 : ℝ)) * M₂' :=
                mul_le_mul_of_nonneg_left (hd2_abs u) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
            _ = M₂' * (v - u) ^ (-(1 / 2 : ℝ)) := by ring
      have hmono : (∫ u in Set.Ioc 0 v, ‖(v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u‖) ≤
          ∫ u in Set.Ioc 0 v, M₂' * (v - u) ^ (-(1 / 2 : ℝ)) := by
        refine MeasureTheory.integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)]
        calc (v - u) ^ (-(1 / 2 : ℝ)) * |iteratedDeriv 2 κ u|
            ≤ (v - u) ^ (-(1 / 2 : ℝ)) * M₂' :=
              mul_le_mul_of_nonneg_left (hd2_abs u) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
          _ = M₂' * (v - u) ^ (-(1 / 2 : ℝ)) := by ring
      have hsqrt_le : 2 * Real.sqrt v ≤ 3 := by
        have h1 : Real.sqrt v ≤ 3 / 2 := by
          calc Real.sqrt v ≤ Real.sqrt (9 / 4) := Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt ((3 / 2) ^ 2) := by norm_num
            _ = 3 / 2 := Real.sqrt_sq (by norm_num)
        linarith
      have h1v_le : (1 + v) ^ 2 ≤ 9 := by nlinarith
      have h1v_pos : 0 < (1 + v) ^ 2 := by positivity
      calc |∫ u in Set.Ioc 0 v, (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u|
          = ‖∫ u in Set.Ioc 0 v, (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u in Set.Ioc 0 v, ‖(v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u‖ := hnorm_le
        _ ≤ ∫ u in Set.Ioc 0 v, M₂' * (v - u) ^ (-(1 / 2 : ℝ)) := hmono
        _ = M₂' * (2 * Real.sqrt v) := by
            rw [MeasureTheory.integral_const_mul, t08_rpow_neg_half_Ioc hv, sub_zero]
        _ ≤ 3 * M₂' := by nlinarith
        _ ≤ 27 * M₂' / (1 + v) ^ 2 := by
            rw [le_div_iff₀ h1v_pos]; nlinarith
        _ ≤ B / (1 + v) ^ 2 :=
            div_le_div_of_nonneg_right (by dsimp only [B]; linarith) (le_of_lt h1v_pos)
    · -- Case v > 2: two integrations by parts on [0, 1] using W(u) = (v-u)^(-1/2) κ'(u) - (1/2)(v-u)^(-3/2) κ(u)
      push Not at hv2
      have hΦ_eq1 : Φ v = ∫ u in (0 : ℝ)..1, (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u := by
        dsimp only [Φ]
        rw [intervalIntegral.integral_of_le hv, intervalIntegral.integral_of_le (by norm_num)]
        have h_ind : Set.EqOn (fun u => (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u)
            (Set.indicator (Set.Ioc 0 1) (fun u => (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u))
            (Set.Ioc 0 v) := by
          intro u hu
          dsimp only
          by_cases hmem : u ∈ Set.Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]
            have hgt : 1 < u := by
              by_contra hle; push Not at hle; exact hmem ⟨hu.1, hle⟩
            rw [hd2_supp u (fun h => not_lt.mpr (le_of_lt h.2) hgt), mul_zero]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_ind,
          MeasureTheory.setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith))]
      let W : ℝ → ℝ := fun u =>
        (v - u) ^ (-(1 / 2 : ℝ)) * deriv κ u - (1 / 2 : ℝ) * (v - u) ^ (-(3 / 2 : ℝ)) * κ u
      have hW_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt W ((v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u -
            (3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * κ u) u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have hvu_pos : 0 < v - u := by linarith [hu.2]
        have hvu_ne : v - u ≠ 0 := ne_of_gt hvu_pos
        have hsub : HasDerivAt (fun x => v - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub v
        have hp1 : HasDerivAt (fun x => (v - x) ^ (-(1 / 2 : ℝ)))
            ((1 / 2 : ℝ) * (v - u) ^ (-(3 / 2 : ℝ))) u := by
          have h1 := hsub.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hvu_ne)
          have hval : (-1 : ℝ) * (-(1 / 2 : ℝ)) * (v - u) ^ (-(1 / 2 : ℝ) - 1) =
              (1 / 2 : ℝ) * (v - u) ^ (-(3 / 2 : ℝ)) := by
            have he : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by ring
            rw [he]; ring
          rwa [hval] at h1
        have hp2 : HasDerivAt (fun x => (v - x) ^ (-(3 / 2 : ℝ)))
            ((3 / 2 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ))) u := by
          have h1 := hsub.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hvu_ne)
          have hval : (-1 : ℝ) * (-(3 / 2 : ℝ)) * (v - u) ^ (-(3 / 2 : ℝ) - 1) =
              (3 / 2 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) := by
            have he : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by ring
            rw [he]; ring
          rwa [hval] at h1
        have hd1_diff : Differentiable ℝ (deriv κ) :=
          (contDiff_succ_iff_deriv.mp hκ2).2.2.differentiable one_ne_zero
        have hd2 : HasDerivAt (deriv κ) (iteratedDeriv 2 κ u) u := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hd1_diff u).hasDerivAt
        have hd1 : HasDerivAt κ (deriv κ u) u :=
          (hκ2.differentiable (by norm_num) u).hasDerivAt
        have hterm1 := hp1.mul hd2
        have hterm2 := (hp2.const_mul (1 / 2 : ℝ)).mul hd1
        have hdiff := hterm1.sub hterm2
        have hval : (1 / 2 : ℝ) * (v - u) ^ (-(3 / 2 : ℝ)) * deriv κ u +
            (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u -
            (1 / 2 * ((3 / 2 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ))) * κ u +
              1 / 2 * (v - u) ^ (-(3 / 2 : ℝ)) * deriv κ u) =
            (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u -
              (3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * κ u := by ring
        rwa [hval] at hdiff
      have hcont1 : ContinuousOn (fun u => (v - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u)
          (Set.Icc (0 : ℝ) 1) := by
        have hp : ContinuousOn (fun u => (v - u) ^ (-(1 / 2 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
          ((continuousOn_const.sub continuousOn_id).rpow_const
            (fun u hu => Or.inl (ne_of_gt (show 0 < v - u by linarith [hu.2]))))
        exact hp.mul hd2_cont.continuousOn
      have hcont2 : ContinuousOn (fun u => (3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * κ u)
          (Set.Icc (0 : ℝ) 1) := by
        have hp : ContinuousOn (fun u => (v - u) ^ (-(5 / 2 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
          ((continuousOn_const.sub continuousOn_id).rpow_const
            (fun u hu => Or.inl (ne_of_gt (show 0 < v - u by linarith [hu.2]))))
        exact (continuousOn_const.mul hp).mul hκ2.continuous.continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
        ((hcont1.sub hcont2).intervalIntegrable_of_Icc (by norm_num))
      have hW0 : W 0 = 0 := by
        dsimp only [W]
        rw [hκ_supp 0 (fun h => lt_irrefl 0 h.1), hd1_supp 0 (fun h => lt_irrefl 0 h.1)]
        ring
      have hW1 : W 1 = 0 := by
        dsimp only [W]
        rw [hκ_supp 1 (fun h => lt_irrefl 1 h.2), hd1_supp 1 (fun h => lt_irrefl 1 h.2)]
        ring
      rw [hW1, hW0, sub_zero,
        intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc (by norm_num))
          (hcont2.intervalIntegrable_of_Icc (by norm_num))] at hftc
      have hΦ_ibp : Φ v = ∫ u in (0 : ℝ)..1, (3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * κ u := by
        rw [hΦ_eq1]; linarith
      rw [hΦ_ibp]
      have hbound_u : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
          ‖(3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * κ u‖ ≤ 3 * M₀' / v ^ 2 := by
        intro u hu
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have hvu_ge : v / 2 ≤ v - u := by linarith [hu.2]
        have hvu_ge1 : 1 ≤ v - u := by linarith [hu.2]
        have hvu_pos : 0 < v - u := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
          abs_of_pos (Real.rpow_pos_of_pos hvu_pos _)]
        have hrpow_le : (v - u) ^ (-(5 / 2 : ℝ)) ≤ 4 / v ^ 2 := by
          have h1 : (v - u) ^ (2 : ℝ) ≤ (v - u) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hvu_ge1 (by norm_num)
          have h2 : (v / 2) ^ 2 ≤ (v - u) ^ (5 / 2 : ℝ) := by
            have hsq : (v / 2) ^ 2 ≤ (v - u) ^ 2 := by nlinarith
            have hcast : (v - u) ^ (2 : ℝ) = (v - u) ^ 2 := Real.rpow_two (v - u)
            rw [hcast] at h1
            linarith
          rw [Real.rpow_neg (le_of_lt hvu_pos), ← one_div]
          calc 1 / (v - u) ^ (5 / 2 : ℝ) ≤ 1 / (v / 2) ^ 2 :=
                one_div_le_one_div_of_le (by positivity) h2
            _ = 4 / v ^ 2 := by field_simp; ring
        calc (3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * |κ u|
            ≤ (3 / 4 : ℝ) * (4 / v ^ 2) * M₀' :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) (hκ_abs u)
                (abs_nonneg _) (by positivity)
          _ = 3 * M₀' / v ^ 2 := by ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
      have hv_pos : 0 < v := by linarith
      have h1v_pos : 0 < (1 + v) ^ 2 := by positivity
      have h1v_le : (1 + v) ^ 2 ≤ 4 * v ^ 2 := by nlinarith
      calc |∫ u in (0 : ℝ)..1, (3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * κ u|
          = ‖∫ u in (0 : ℝ)..1, (3 / 4 : ℝ) * (v - u) ^ (-(5 / 2 : ℝ)) * κ u‖ := (Real.norm_eq_abs _).symm
        _ ≤ (3 * M₀' / v ^ 2) * |1 - 0| := hnorm
        _ = 3 * M₀' / v ^ 2 := by norm_num
        _ ≤ 12 * M₀' / (1 + v) ^ 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hv_pos) h1v_pos]
            nlinarith
        _ ≤ B / (1 + v) ^ 2 :=
            div_le_div_of_nonneg_right (by dsimp only [B]; linarith) (le_of_lt h1v_pos)
  -- Choose C = max B (B ^ 2) + 1 > 0
  let C : ℝ := max B (B ^ 2) + 1
  have hC_pos : 0 < C := by
    have hmax : 0 ≤ max B (B ^ 2) := le_trans hB_nn (le_max_left _ _)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun h hh => ?_⟩
  dsimp only
  have hh_pos : 0 < h := hh.1
  let ψ : ℝ → ℝ := fun y => h⁻¹ * κ ((y - x₀) / h)
  -- Compute iteratedDeriv 2 ψ t = h^(-3) * iteratedDeriv 2 κ ((t - x₀) / h)
  have hψ_d1 : deriv ψ = fun t => h⁻¹ ^ 2 * deriv κ ((t - x₀) / h) := by
    ext t
    have h1 : HasDerivAt (fun y => (y - x₀) / h) h⁻¹ t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const x₀).div_const h
    have h2 : HasDerivAt ψ (h⁻¹ * (deriv κ ((t - x₀) / h) * h⁻¹)) t :=
      ((hκ2.differentiable (by norm_num) _).hasDerivAt.comp t h1).const_mul h⁻¹
    rw [h2.deriv]; ring
  have hψ_d2 : iteratedDeriv 2 ψ = fun t => h⁻¹ ^ 3 * iteratedDeriv 2 κ ((t - x₀) / h) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hψ_d1]
    ext t
    have h1 : HasDerivAt (fun y => (y - x₀) / h) h⁻¹ t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const x₀).div_const h
    have hd1_diff : Differentiable ℝ (deriv κ) :=
      (contDiff_succ_iff_deriv.mp hκ2).2.2.differentiable one_ne_zero
    have h2 : HasDerivAt (fun y => h⁻¹ ^ 2 * deriv κ ((y - x₀) / h))
        (h⁻¹ ^ 2 * (iteratedDeriv 2 κ ((t - x₀) / h) * h⁻¹)) t := by
      have hd : HasDerivAt (deriv κ) (iteratedDeriv 2 κ ((t - x₀) / h)) ((t - x₀) / h) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hd1_diff ((t - x₀) / h)).hasDerivAt
      exact (hd.comp t h1).const_mul (h⁻¹ ^ 2)
    rw [h2.deriv]; ring
  -- Scaling identity: ∀ x ≥ x₀, rlLeft32 ψ x = h ^ (-(5/2)) * Φ ((x - x₀) / h)
  have hφ_scale : ∀ x : ℝ, x₀ ≤ x → rlLeft32 ψ x = h ^ (-(5 / 2 : ℝ)) * Φ ((x - x₀) / h) := by
    intro x hx
    unfold rlLeft32
    rw [hψ_d2, intervalIntegral.integral_of_le (le_trans (le_of_lt hx₀) hx)]
    have h_ind : Set.EqOn (fun t => (x - t) ^ (-(1 / 2 : ℝ)) * (h⁻¹ ^ 3 * iteratedDeriv 2 κ ((t - x₀) / h)))
        (Set.indicator (Set.Ioc x₀ x)
          (fun t => (x - t) ^ (-(1 / 2 : ℝ)) * (h⁻¹ ^ 3 * iteratedDeriv 2 κ ((t - x₀) / h))))
        (Set.Ioc (0 : ℝ) x) := by
      intro t ht
      dsimp only
      by_cases hmem : t ∈ Set.Ioc x₀ x
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hle : t ≤ x₀ := by
          by_contra hgt; push Not at hgt; exact hmem ⟨hgt, ht.2⟩
        have harg : (t - x₀) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt hh_pos)
        rw [hd2_supp _ (fun hm => not_lt.mpr harg hm.1), mul_zero, mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_of_lt hx₀)),
      ← intervalIntegral.integral_of_le hx]
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun t => (x - t) ^ (-(1 / 2 : ℝ)) * (h⁻¹ ^ 3 * iteratedDeriv 2 κ ((t - x₀) / h)))
      (a := (0 : ℝ)) (b := (x - x₀) / h) (c := h) (d := x₀) (ne_of_gt hh_pos)
    have hbd1 : h * 0 + x₀ = x₀ := by ring
    have hbd2 : h * ((x - x₀) / h) + x₀ = x := by field_simp [ne_of_gt hh_pos]; ring
    rw [hbd1, hbd2] at hsub
    have hval : ∫ t in x₀..x, (x - t) ^ (-(1 / 2 : ℝ)) * (h⁻¹ ^ 3 * iteratedDeriv 2 κ ((t - x₀) / h)) =
        h * ∫ u in (0 : ℝ)..((x - x₀) / h),
          (x - (h * u + x₀)) ^ (-(1 / 2 : ℝ)) * (h⁻¹ ^ 3 * iteratedDeriv 2 κ ((h * u + x₀ - x₀) / h)) := by
      have := congrArg (fun z => h * z) hsub
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hh_pos), one_mul] at this
      exact this.symm
    rw [hval]
    dsimp only [Φ]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le (div_nonneg (sub_nonneg.mpr hx) (le_of_lt hh_pos))] at hu
    have hdiff : x - (h * u + x₀) = h * ((x - x₀) / h - u) := by field_simp [ne_of_gt hh_pos]; ring
    have harg : (h * u + x₀ - x₀) / h = u := by field_simp [ne_of_gt hh_pos]; ring
    rw [hdiff, harg, Real.mul_rpow (le_of_lt hh_pos) (sub_nonneg.mpr hu.2)]
    have hpow : h * (h ^ (-(1 / 2 : ℝ)) * h⁻¹ ^ 3) = h ^ (-(5 / 2 : ℝ)) := by
      have h1 : h⁻¹ ^ 3 = h ^ (-3 : ℝ) := by
        rw [inv_pow, Real.rpow_neg (le_of_lt hh_pos),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1, ← Real.rpow_add hh_pos]
      conv_lhs => lhs; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh_pos]
      congr 1; ring
    calc h * (h ^ (-(1 / 2 : ℝ)) * ((x - x₀) / h - u) ^ (-(1 / 2 : ℝ)) * (h⁻¹ ^ 3 * iteratedDeriv 2 κ u))
        = (h * (h ^ (-(1 / 2 : ℝ)) * h⁻¹ ^ 3)) * (((x - x₀) / h - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u) := by ring
      _ = h ^ (-(5 / 2 : ℝ)) * (((x - x₀) / h - u) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ u) := by rw [hpow]
  -- Continuity/measurability of Φ on Ici 0 (hence rlLeft32 ψ is measurable on Icc x₀ (x₀ + 1))
  have hΦ_meas : MeasureTheory.AEStronglyMeasurable (fun x => Φ ((x - x₀) / h))
      (MeasureTheory.volume.restrict (Set.Icc x₀ (x₀ + 1))) := by
    have hcont : ContinuousOn (fun v => ∫ u in (0 : ℝ)..1,
        u ^ (-(1 / 2 : ℝ)) * (Real.sqrt v * iteratedDeriv 2 κ (v * (1 - u)))) (Set.Icc (0 : ℝ) (1 / h)) := by
      have hdom : MeasureTheory.Integrable (fun u : ℝ => Real.sqrt (1 / h) * M₂' * u ^ (-(1 / 2 : ℝ)))
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h1
        exact h1.const_mul (Real.sqrt (1 / h) * M₂')
      have hEq : (fun v => ∫ u in (0 : ℝ)..1,
          u ^ (-(1 / 2 : ℝ)) * (Real.sqrt v * iteratedDeriv 2 κ (v * (1 - u)))) =
          (fun v => ∫ u in Set.Ioc (0 : ℝ) 1,
          u ^ (-(1 / 2 : ℝ)) * (Real.sqrt v * iteratedDeriv 2 κ (v * (1 - u)))) := by
        ext v; rw [intervalIntegral.integral_of_le (by norm_num)]
      rw [hEq]
      apply MeasureTheory.continuousOn_of_dominated
        (bound := fun u : ℝ => Real.sqrt (1 / h) * M₂' * u ^ (-(1 / 2 : ℝ)))
      · intro v _
        exact ((continuous_id.measurable.pow_const (-(1 / 2 : ℝ))).mul
          (continuous_const.mul (hd2_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))).measurable).aestronglyMeasurable
      · intro v hv
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : Real.sqrt v ≤ Real.sqrt (1 / h) := Real.sqrt_le_sqrt hv.2
        have h1 : Real.sqrt v * |iteratedDeriv 2 κ (v * (1 - u))| ≤ Real.sqrt (1 / h) * M₂' :=
          mul_le_mul hsq (hd2_abs _) (abs_nonneg _) (Real.sqrt_nonneg _)
        calc u ^ (-(1 / 2 : ℝ)) * (Real.sqrt v * |iteratedDeriv 2 κ (v * (1 - u))|)
            ≤ u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (1 / h) * M₂') :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hu.1) _)
          _ = Real.sqrt (1 / h) * M₂' * u ^ (-(1 / 2 : ℝ)) := by ring
      · exact hdom
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u _
        exact (continuousOn_const.mul
          (Real.continuous_sqrt.continuousOn.mul
            (hd2_cont.comp (continuous_id.mul continuous_const)).continuousOn))
    have hEq_Φ : ∀ v : ℝ, 0 ≤ v →
        Φ v = ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) * (Real.sqrt v * iteratedDeriv 2 κ (v * (1 - u))) := by
      intro v hv
      rcases eq_or_lt_of_le hv with rfl | hv_pos
      · simp [Φ]
      · dsimp only [Φ]
        have hsub := intervalIntegral.integral_comp_mul_add
          (f := fun t => (v - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t) (a := (0 : ℝ)) (b := 1)
          (c := -v) (d := v) (neg_ne_zero.mpr (ne_of_gt hv_pos))
        have hbd1 : -v * 0 + v = v := by ring
        have hbd2 : -v * 1 + v = 0 := by ring
        rw [hbd1, hbd2, intervalIntegral.integral_symm 0 v] at hsub
        have hval : ∫ t in (0 : ℝ)..v, (v - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t =
            v * ∫ u in (0 : ℝ)..1, (v - (-v * u + v)) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ (-v * u + v) := by
          have := congrArg (fun z => -v * z) hsub
          rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr (ne_of_gt hv_pos)), one_mul] at this
          linarith
        rw [hval, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp only
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have h1 : v - (-v * u + v) = v * u := by ring
        have h2 : -v * u + v = v * (1 - u) := by ring
        rw [h1, h2, Real.mul_rpow (le_of_lt hv_pos) hu.1]
        have hpow : v * v ^ (-(1 / 2 : ℝ)) = Real.sqrt v := by
          rw [Real.rpow_neg (le_of_lt hv_pos), ← Real.sqrt_eq_rpow]
          have hsq := Real.mul_self_sqrt (le_of_lt hv_pos)
          have hne : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
          field_simp [hne]; linarith
        calc v * (v ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ (v * (1 - u)))
            = (v * v ^ (-(1 / 2 : ℝ))) * (u ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ (v * (1 - u))) := by ring
          _ = u ^ (-(1 / 2 : ℝ)) * (Real.sqrt v * iteratedDeriv 2 κ (v * (1 - u))) := by
              rw [hpow]; ring
    have hcomp : ContinuousOn (fun x => ∫ u in (0 : ℝ)..1,
        u ^ (-(1 / 2 : ℝ)) * (Real.sqrt ((x - x₀) / h) * iteratedDeriv 2 κ (((x - x₀) / h) * (1 - u))))
        (Set.Icc x₀ (x₀ + 1)) := by
      refine hcont.comp ((continuousOn_id.sub continuousOn_const).div_const h) ?_
      intro x hx
      exact ⟨div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos),
        div_le_div_of_nonneg_right (by linarith [hx.2]) (le_of_lt hh_pos)⟩
    refine (hcomp.aestronglyMeasurable measurableSet_Icc).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
    exact (hEq_Φ ((x - x₀) / h) (div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos))).symm
  -- L¹ and L² bounds via explicit antiderivatives on [x₀, x₀ + 1]!
  have h1_dom : ∫ x in Set.Icc x₀ (x₀ + 1), 1 / (1 + (x - x₀) / h) ^ 2 ≤ h := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    let F1 : ℝ → ℝ := fun x => -(h / (1 + (x - x₀) / h))
    have hF1_deriv : ∀ x ∈ Set.uIcc x₀ (x₀ + 1),
        HasDerivAt F1 (1 / (1 + (x - x₀) / h) ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : x₀ ≤ x₀ + 1)] at hx
      have hden_pos : 0 < 1 + (x - x₀) / h := by
        have : 0 ≤ (x - x₀) / h := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos)
        linarith
      have hinner : HasDerivAt (fun y => 1 + (y - x₀) / h) (1 / h) x := by
        simpa using (((hasDerivAt_id x).sub_const x₀).div_const h).const_add 1
      have hinv := (hinner.inv (ne_of_gt hden_pos)).const_mul (-h)
      dsimp only [Pi.inv_apply] at hinv
      have hval : (-h) * (-(1 / h) / (1 + (x - x₀) / h) ^ 2) = 1 / (1 + (x - x₀) / h) ^ 2 := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hden_pos]
      have hfun : (fun y => (-h) * (1 + (y - x₀) / h)⁻¹) = F1 := by
        ext y; dsimp only [F1]; rw [div_eq_mul_inv]; ring
      rw [hfun, hval] at hinv
      exact hinv
    have hint : IntervalIntegrable (fun x => 1 / (1 + (x - x₀) / h) ^ 2)
        MeasureTheory.volume x₀ (x₀ + 1) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      exact continuousOn_const.div
        ((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const h)).pow 2)
        (fun x hx => pow_ne_zero 2 (ne_of_gt (by
          have : 0 ≤ (x - x₀) / h := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos)
          linarith)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1_deriv hint]
    dsimp only [F1]
    have hpos : 0 < 1 + (x₀ + 1 - x₀) / h := by
      have : 0 < (x₀ + 1 - x₀) / h := by ring_nf; exact inv_pos.mpr hh_pos
      linarith
    have h0 : 1 + (x₀ - x₀) / h = 1 := by simp
    rw [h0, div_one]
    have hnn : 0 ≤ h / (1 + (x₀ + 1 - x₀) / h) := div_nonneg (le_of_lt hh_pos) (le_of_lt hpos)
    linarith
  have h2_dom : ∫ x in Set.Icc x₀ (x₀ + 1), 1 / (1 + (x - x₀) / h) ^ 4 ≤ h := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    let F2 : ℝ → ℝ := fun x => -(h / 3) * (1 + (x - x₀) / h) ^ (-3 : ℤ)
    have hF2_deriv : ∀ x ∈ Set.uIcc x₀ (x₀ + 1),
        HasDerivAt F2 (1 / (1 + (x - x₀) / h) ^ 4) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : x₀ ≤ x₀ + 1)] at hx
      have hden_pos : 0 < 1 + (x - x₀) / h := by
        have : 0 ≤ (x - x₀) / h := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos)
        linarith
      have hinner : HasDerivAt (fun y => 1 + (y - x₀) / h) (1 / h) x := by
        simpa using (((hasDerivAt_id x).sub_const x₀).div_const h).const_add 1
      have hpow := (hasDerivAt_zpow (-3 : ℤ) (1 + (x - x₀) / h) (Or.inl (ne_of_gt hden_pos))).comp x hinner
      have hsc := hpow.const_mul (-(h / 3))
      have hval : -(h / 3) * ((-3 : ℤ) * (1 + (x - x₀) / h) ^ ((-3 : ℤ) - 1) * (1 / h)) =
          1 / (1 + (x - x₀) / h) ^ 4 := by
        have he : (-3 : ℤ) - 1 = (-4 : ℤ) := by norm_num
        rw [he, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
        push_cast
        field_simp [ne_of_gt hh_pos, ne_of_gt hden_pos]
      rwa [hval] at hsc
    have hint : IntervalIntegrable (fun x => 1 / (1 + (x - x₀) / h) ^ 4)
        MeasureTheory.volume x₀ (x₀ + 1) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      exact continuousOn_const.div
        ((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const h)).pow 4)
        (fun x hx => pow_ne_zero 4 (ne_of_gt (by
          have : 0 ≤ (x - x₀) / h := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos)
          linarith)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2_deriv hint]
    dsimp only [F2]
    have hpos : 0 < 1 + (x₀ + 1 - x₀) / h := by
      have : 0 < (x₀ + 1 - x₀) / h := by ring_nf; exact inv_pos.mpr hh_pos
      linarith
    have h0 : 1 + (x₀ - x₀) / h = 1 := by simp
    rw [h0, one_zpow]
    have hnn : 0 ≤ (h / 3) * (1 + (x₀ + 1 - x₀) / h) ^ (-3 : ℤ) :=
      mul_nonneg (by positivity) (zpow_nonneg (le_of_lt hpos) _)
    linarith
  have h1_int : MeasureTheory.IntegrableOn (fun x => 1 / (1 + (x - x₀) / h) ^ 2) (Set.Icc x₀ (x₀ + 1)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_const.div
      ((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const h)).pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (by
        have : 0 ≤ (x - x₀) / h := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos)
        linarith)))
  have h2_int : MeasureTheory.IntegrableOn (fun x => 1 / (1 + (x - x₀) / h) ^ 4) (Set.Icc x₀ (x₀ + 1)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_const.div
      ((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const h)).pow 4)
      (fun x hx => pow_ne_zero 4 (ne_of_gt (by
        have : 0 ≤ (x - x₀) / h := div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos)
        linarith)))
  have hφ_meas : MeasureTheory.AEStronglyMeasurable (rlLeft32 ψ)
      (MeasureTheory.volume.restrict (Set.Icc x₀ (x₀ + 1))) :=
    (hΦ_meas.const_mul _).congr
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun x hx => (hφ_scale x hx.1).symm)
  constructor
  · -- L¹ bound
    have hdom_int : MeasureTheory.IntegrableOn
        (fun x => (h ^ (-(5 / 2 : ℝ)) * B) * (1 / (1 + (x - x₀) / h) ^ 2)) (Set.Icc x₀ (x₀ + 1)) :=
      h1_int.const_mul _
    have hlhs_int : MeasureTheory.IntegrableOn (fun x => |rlLeft32 ψ x|) (Set.Icc x₀ (x₀ + 1)) := by
      refine hdom_int.mono' (by simpa only [Real.norm_eq_abs] using hφ_meas.norm) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_abs, hφ_scale x hx.1, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hh_pos _)]
      have hb := hΦ_bound ((x - x₀) / h) (div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos))
      calc h ^ (-(5 / 2 : ℝ)) * |Φ ((x - x₀) / h)|
          ≤ h ^ (-(5 / 2 : ℝ)) * (B / (1 + (x - x₀) / h) ^ 2) :=
            mul_le_mul_of_nonneg_left hb (le_of_lt (Real.rpow_pos_of_pos hh_pos _))
        _ = (h ^ (-(5 / 2 : ℝ)) * B) * (1 / (1 + (x - x₀) / h) ^ 2) := by ring
    have hmono : (∫ x in Set.Icc x₀ (x₀ + 1), |rlLeft32 ψ x|) ≤
        ∫ x in Set.Icc x₀ (x₀ + 1), (h ^ (-(5 / 2 : ℝ)) * B) * (1 / (1 + (x - x₀) / h) ^ 2) := by
      refine MeasureTheory.integral_mono_ae hlhs_int hdom_int ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      rw [hφ_scale x hx.1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh_pos _)]
      have hb := hΦ_bound ((x - x₀) / h) (div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos))
      calc h ^ (-(5 / 2 : ℝ)) * |Φ ((x - x₀) / h)|
          ≤ h ^ (-(5 / 2 : ℝ)) * (B / (1 + (x - x₀) / h) ^ 2) :=
            mul_le_mul_of_nonneg_left hb (le_of_lt (Real.rpow_pos_of_pos hh_pos _))
        _ = (h ^ (-(5 / 2 : ℝ)) * B) * (1 / (1 + (x - x₀) / h) ^ 2) := by ring
    have hpow : h ^ (-(5 / 2 : ℝ)) * h = h ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    have hB_le_C : B ≤ C := by dsimp only [C]; linarith [le_max_left B (B ^ 2)]
    calc ∫ x in Set.Icc x₀ (x₀ + 1), |rlLeft32 ψ x|
        ≤ (h ^ (-(5 / 2 : ℝ)) * B) * ∫ x in Set.Icc x₀ (x₀ + 1), 1 / (1 + (x - x₀) / h) ^ 2 := by
          rwa [MeasureTheory.integral_const_mul] at hmono
      _ ≤ (h ^ (-(5 / 2 : ℝ)) * B) * h :=
          mul_le_mul_of_nonneg_left h1_dom (by positivity)
      _ = B * (h ^ (-(5 / 2 : ℝ)) * h) := by ring
      _ = B * h ^ (-(3 / 2 : ℝ)) := by rw [hpow]
      _ ≤ C * h ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_le_C (le_of_lt (Real.rpow_pos_of_pos hh_pos _))
  · -- L² bound
    have hdom_int : MeasureTheory.IntegrableOn
        (fun x => (h ^ (-5 : ℝ) * B ^ 2) * (1 / (1 + (x - x₀) / h) ^ 4)) (Set.Icc x₀ (x₀ + 1)) :=
      h2_int.const_mul _
    have hsq_rpow : (h ^ (-(5 / 2 : ℝ))) ^ 2 = h ^ (-5 : ℝ) := by
      rw [sq, ← Real.rpow_add hh_pos]; congr 1; ring
    have hlhs_int : MeasureTheory.IntegrableOn (fun x => (rlLeft32 ψ x) ^ 2) (Set.Icc x₀ (x₀ + 1)) := by
      refine hdom_int.mono' (hφ_meas.pow 2) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hφ_scale x hx.1, mul_pow, hsq_rpow]
      have hb := hΦ_bound ((x - x₀) / h) (div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos))
      have hb2 : (Φ ((x - x₀) / h)) ^ 2 ≤ B ^ 2 / (1 + (x - x₀) / h) ^ 4 := by
        have h1 : |Φ ((x - x₀) / h)| ^ 2 ≤ (B / (1 + (x - x₀) / h) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 2
        rw [sq_abs] at h1
        calc (Φ ((x - x₀) / h)) ^ 2 ≤ (B / (1 + (x - x₀) / h) ^ 2) ^ 2 := h1
          _ = B ^ 2 / (1 + (x - x₀) / h) ^ 4 := by rw [div_pow]; ring
      calc h ^ (-5 : ℝ) * (Φ ((x - x₀) / h)) ^ 2
          ≤ h ^ (-5 : ℝ) * (B ^ 2 / (1 + (x - x₀) / h) ^ 4) :=
            mul_le_mul_of_nonneg_left hb2 (le_of_lt (Real.rpow_pos_of_pos hh_pos _))
        _ = (h ^ (-5 : ℝ) * B ^ 2) * (1 / (1 + (x - x₀) / h) ^ 4) := by ring
    have hmono : (∫ x in Set.Icc x₀ (x₀ + 1), (rlLeft32 ψ x) ^ 2) ≤
        ∫ x in Set.Icc x₀ (x₀ + 1), (h ^ (-5 : ℝ) * B ^ 2) * (1 / (1 + (x - x₀) / h) ^ 4) := by
      refine MeasureTheory.integral_mono_ae hlhs_int hdom_int ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      rw [hφ_scale x hx.1, mul_pow, hsq_rpow]
      have hb := hΦ_bound ((x - x₀) / h) (div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hh_pos))
      have hb2 : (Φ ((x - x₀) / h)) ^ 2 ≤ B ^ 2 / (1 + (x - x₀) / h) ^ 4 := by
        have h1 : |Φ ((x - x₀) / h)| ^ 2 ≤ (B / (1 + (x - x₀) / h) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 2
        rw [sq_abs] at h1
        calc (Φ ((x - x₀) / h)) ^ 2 ≤ (B / (1 + (x - x₀) / h) ^ 2) ^ 2 := h1
          _ = B ^ 2 / (1 + (x - x₀) / h) ^ 4 := by rw [div_pow]; ring
      calc h ^ (-5 : ℝ) * (Φ ((x - x₀) / h)) ^ 2
          ≤ h ^ (-5 : ℝ) * (B ^ 2 / (1 + (x - x₀) / h) ^ 4) :=
            mul_le_mul_of_nonneg_left hb2 (le_of_lt (Real.rpow_pos_of_pos hh_pos _))
        _ = (h ^ (-5 : ℝ) * B ^ 2) * (1 / (1 + (x - x₀) / h) ^ 4) := by ring
    have hpow : h ^ (-5 : ℝ) * h = h ^ (-4 : ℤ) := by
      conv_lhs => rhs; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh_pos, show (-5 : ℝ) + 1 = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have hB2_le_C : B ^ 2 ≤ C := by dsimp only [C]; linarith [le_max_right B (B ^ 2)]
    calc ∫ x in Set.Icc x₀ (x₀ + 1), (rlLeft32 ψ x) ^ 2
        ≤ (h ^ (-5 : ℝ) * B ^ 2) * ∫ x in Set.Icc x₀ (x₀ + 1), 1 / (1 + (x - x₀) / h) ^ 4 := by
          rwa [MeasureTheory.integral_const_mul] at hmono
      _ ≤ (h ^ (-5 : ℝ) * B ^ 2) * h :=
          mul_le_mul_of_nonneg_left h2_dom (by positivity)
      _ = B ^ 2 * (h ^ (-5 : ℝ) * h) := by ring
      _ = B ^ 2 * h ^ (-4 : ℤ) := by rw [hpow]
      _ ≤ C * h ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right hB2_le_C (zpow_nonneg (le_of_lt hh_pos) _)

private lemma t08_scale_Ioc {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hc1 : c ≤ 1)
    (g : ℝ → ℝ) (hsupp : ∀ p : ℝ, p ∉ Set.Icc a b → g p = 0) :
    ∫ p in Set.Ioc a b, g p = ∫ q in Set.Ioc (0 : ℝ) b, c⁻¹ * g (q * c⁻¹) := by
  let φ : ℝ → ℝ := fun q => q * c⁻¹
  have hφ_image : φ '' Set.Ioc (a * c) (b * c) = Set.Ioc a b := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      dsimp only [φ]
      exact ⟨(lt_mul_inv_iff₀ hc).mpr hq.1, (mul_inv_le_iff₀ hc).mpr hq.2⟩
    · intro hp
      refine ⟨p * c, ⟨mul_lt_mul_of_pos_right hp.1 hc, mul_le_mul_of_nonneg_right hp.2 (le_of_lt hc)⟩, ?_⟩
      dsimp only [φ]; field_simp [ne_of_gt hc]
  have hφ_inj : Set.InjOn φ (Set.Ioc (a * c) (b * c)) := by
    intro q₁ _ q₂ _ heq
    dsimp only [φ] at heq
    exact mul_right_cancel₀ (inv_ne_zero (ne_of_gt hc)) heq
  have hφ_deriv : ∀ q ∈ Set.Ioc (a * c) (b * c), HasDerivWithinAt φ c⁻¹ (Set.Ioc (a * c) (b * c)) q := by
    intro q _
    simpa using ((hasDerivAt_id q).mul_const c⁻¹).hasDerivWithinAt
  rw [← hφ_image,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hφ_deriv hφ_inj]
  have hsub : Set.Ioc (a * c) (b * c) ⊆ Set.Ioc (0 : ℝ) b := fun q hq =>
    ⟨lt_trans (mul_pos ha hc) hq.1, le_trans hq.2 (by nlinarith)⟩
  have h_ae_eq : (fun q => c⁻¹ * g (q * c⁻¹)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) b)]
      Set.indicator (Set.Ioc (a * c) (b * c)) (fun q => c⁻¹ * g (q * c⁻¹)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      t08_ae_ne (Set.Ioc (0 : ℝ) b) (a * c)] with q _ hq_ne
    by_cases hmem : q ∈ Set.Ioc (a * c) (b * c)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hnot : q * c⁻¹ ∉ Set.Icc a b := by
        intro hm
        apply hmem
        have hle1 : a * c ≤ q := (le_mul_inv_iff₀ hc).mp hm.1
        have hlt1 : a * c < q := lt_of_le_of_ne hle1 (Ne.symm hq_ne)
        exact ⟨hlt1, (mul_inv_le_iff₀ hc).mp hm.2⟩
      rw [hsupp _ hnot, mul_zero]
  have hrhs : ∫ q in Set.Ioc (0 : ℝ) b, c⁻¹ * g (q * c⁻¹) =
      ∫ q in Set.Ioc (a * c) (b * c), c⁻¹ * g (q * c⁻¹) := by
    rw [MeasureTheory.integral_congr_ae h_ae_eq, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hsub]
  rw [hrhs]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro q _
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hc), φ]

private lemma t08_conjunct4 (θ : ℝ) (F ψ : ℝ → ℝ) (a b : ℝ)
    (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1) (ha : 0 < a) (hab : a < b)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_supp : ∀ p : ℝ, p ∉ Set.Icc a b → ψ p = 0) :
    ∫ p in Set.Ioi (0 : ℝ), volterraH θ F p * ψ p =
      ∫ p in Set.Ioi (0 : ℝ), F p * volterraHAdj θ ψ p := by
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨M_F, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.mono (fun q (hq : q ∈ Set.Icc (0 : ℝ) b) => hq.1))
  obtain ⟨M_ψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ_cont.mono (fun p (hp : p ∈ Set.Icc a b) => le_trans (le_of_lt ha) hp.1))
  set M_F' : ℝ := max M_F 0
  set M_ψ' : ℝ := max M_ψ 0
  have hF_abs : ∀ q ∈ Set.Icc (0 : ℝ) b, |F q| ≤ M_F' := fun q hq =>
    le_trans (by simpa [Real.norm_eq_abs] using hMF q hq) (le_max_left _ _)
  have hψ_abs : ∀ p : ℝ, |ψ p| ≤ M_ψ' := by
    intro p
    by_cases hp : p ∈ Set.Icc a b
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMψ p hp) (le_max_left _ _)
    · rw [hψ_supp p hp, abs_zero]; exact le_max_right _ _
  -- Reduce LHS to Ioc a b and RHS to Ioc 0 b
  have hLHS_red : ∫ p in Set.Ioi (0 : ℝ), volterraH θ F p * ψ p =
      ∫ p in Set.Ioc a b, volterraH θ F p * ψ p := by
    have hae : (fun p => volterraH θ F p * ψ p) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
        Set.indicator (Set.Ioc a b) (fun p => volterraH θ F p * ψ p) := by
      filter_upwards [t08_ae_ne (Set.Ioi (0 : ℝ)) a] with p hp_ne
      by_cases hmem : p ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hnot : p ∉ Set.Icc a b := fun hm =>
          hmem ⟨lt_of_le_of_ne hm.1 (Ne.symm hp_ne), hm.2⟩
        rw [hψ_supp p hnot, mul_zero]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      t08_inter_Ioi_Ioc ha]
  have hRHS_red : ∫ q in Set.Ioi (0 : ℝ), F q * volterraHAdj θ ψ q =
      ∫ q in Set.Ioc (0 : ℝ) b, F q * volterraHAdj θ ψ q := by
    have h_ind : Set.EqOn (fun q => F q * volterraHAdj θ ψ q)
        (Set.indicator (Set.Ioc (0 : ℝ) b) (fun q => F q * volterraHAdj θ ψ q)) (Set.Ioi (0 : ℝ)) := by
      intro q hq
      dsimp only
      by_cases hmem : q ∈ Set.Ioc (0 : ℝ) b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hqb : b < q := by
          by_contra hle; push Not at hle; exact hmem ⟨hq, hle⟩
        have hz : volterraHAdj θ ψ q = 0 := by
          unfold volterraHAdj
          rw [intervalIntegral.integral_of_le (by norm_num)]
          apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
          intro t ht
          have ht1 : 1 ≤ t ^ (-θ) := by
            rw [Real.rpow_neg (le_of_lt ht.1), one_le_inv₀ (Real.rpow_pos_of_pos ht.1 θ)]
            exact Real.rpow_le_one (le_of_lt ht.1) ht.2 (le_of_lt hθ0)
          have hgt : b < q * t ^ (-θ) := by nlinarith
          rw [hψ_supp _ (fun hm => not_lt.mpr hm.2 hgt), mul_zero]
        rw [hz, mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (show Set.Ioc (0 : ℝ) b ⊆ Set.Ioi 0 from fun q hq => hq.1)]
  rw [hLHS_red, hRHS_red]
  let μp : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc a b)
  let μt : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (0 : ℝ) 1)
  let μq : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (0 : ℝ) b)
  -- Step 1: Fubini on Ioc a b × Ioc 0 1
  have hstep1 : ∫ p in Set.Ioc a b, volterraH θ F p * ψ p =
      ∫ t in Set.Ioc (0 : ℝ) 1, ∫ p in Set.Ioc a b, F (p * t ^ θ) * ψ p := by
    have heq : ∫ p in Set.Ioc a b, volterraH θ F p * ψ p =
        ∫ p in Set.Ioc a b, ∫ t in Set.Ioc (0 : ℝ) 1, F (p * t ^ θ) * ψ p := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro p _
      dsimp only
      unfold volterraH
      rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_mul_const]
    rw [heq]
    have hcont : ContinuousOn (fun q : ℝ × ℝ => F (q.1 * q.2 ^ θ) * ψ q.1)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ => q.1 * q.2 ^ θ) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
        continuousOn_fst.mul ((continuous_snd.rpow_const fun _ => Or.inr (le_of_lt hθ0)).continuousOn)
      have hmaps1 : Set.MapsTo (fun q : ℝ × ℝ => q.1 * q.2 ^ θ)
          (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) (Set.Ici 0) := fun q hq =>
        mul_nonneg (le_trans (le_of_lt ha) hq.1.1) (Real.rpow_nonneg hq.2.1 θ)
      have hmaps2 : Set.MapsTo (fun q : ℝ × ℝ => q.1)
          (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) (Set.Ici 0) := fun q hq =>
        le_trans (le_of_lt ha) hq.1.1
      exact (hF_cont.comp h1 hmaps1).mul (hψ_cont.comp continuousOn_fst hmaps2)
    have hint : MeasureTheory.Integrable (fun q : ℝ × ℝ => F (q.1 * q.2 ^ θ) * ψ q.1) (μp.prod μt) := by
      have hsub : Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 :=
        Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ => F (q.1 * q.2 ^ θ) * ψ q.1)
          (μp.prod μt) := by
        dsimp only [μp, μt]
        rw [MeasureTheory.Measure.prod_restrict]
        exact (hcont.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
      have hfin : (μp.prod μt) Set.univ < ⊤ := by
        rw [← Set.univ_prod_univ, MeasureTheory.Measure.prod_prod]
        exact ENNReal.mul_lt_top (by simp [μp]) (by simp [μt])
      have : MeasureTheory.IsFiniteMeasure (μp.prod μt) := ⟨hfin⟩
      have hconst : MeasureTheory.Integrable (fun _ : ℝ × ℝ => M_F' * M_ψ') (μp.prod μt) :=
        MeasureTheory.integrable_const _
      refine hconst.mono' hmeas ?_
      have hae : ∀ᵐ q : ℝ × ℝ ∂(μp.prod μt), q.1 ∈ Set.Ioc a b ∧ q.2 ∈ Set.Ioc (0 : ℝ) 1 := by
        dsimp only [μp, μt]
        rw [MeasureTheory.Measure.prod_restrict]
        exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with q ⟨hq1, hq2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have ht_le1 : q.2 ^ θ ≤ 1 := Real.rpow_le_one (le_of_lt hq2.1) hq2.2 (le_of_lt hθ0)
      have hq1_pos : 0 < q.1 := lt_trans ha hq1.1
      have hmemF : q.1 * q.2 ^ θ ∈ Set.Icc (0 : ℝ) b :=
        ⟨mul_nonneg (le_of_lt hq1_pos) (Real.rpow_nonneg (le_of_lt hq2.1) θ),
          by nlinarith [hq1.2]⟩
      exact mul_le_mul (hF_abs _ hmemF) (hψ_abs q.1) (abs_nonneg _) (le_max_right _ _)
    exact MeasureTheory.integral_integral_swap hint
  -- Step 2: For each t ∈ Ioc 0 1, scale p = q * t^(-θ)
  have hstep2 : ∫ t in Set.Ioc (0 : ℝ) 1, ∫ p in Set.Ioc a b, F (p * t ^ θ) * ψ p =
      ∫ t in Set.Ioc (0 : ℝ) 1, ∫ q in Set.Ioc (0 : ℝ) b, F q * (t ^ (-θ) * ψ (q * t ^ (-θ))) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have ht_pos : 0 < t := ht.1
    have hc_pos : 0 < t ^ θ := Real.rpow_pos_of_pos ht_pos θ
    have hc_le1 : t ^ θ ≤ 1 := Real.rpow_le_one (le_of_lt ht_pos) ht.2 (le_of_lt hθ0)
    have hsc := t08_scale_Ioc ha hab hc_pos hc_le1 (fun p => F (p * t ^ θ) * ψ p)
      (fun p hp => by rw [hψ_supp p hp, mul_zero])
    rw [hsc]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro q _
    have hinv : (t ^ θ)⁻¹ = t ^ (-θ) := (Real.rpow_neg (le_of_lt ht_pos) θ).symm
    have hmul : q * (t ^ θ)⁻¹ * t ^ θ = q := by field_simp [ne_of_gt hc_pos]
    dsimp only
    rw [hmul, hinv]
    ring
  -- Step 3: Fubini back on Ioc 0 1 × Ioc 0 b
  rw [hstep1, hstep2]
  let H : ℝ × ℝ → ℝ := fun z => F z.2 * (z.1 ^ (-θ) * ψ (z.2 * z.1 ^ (-θ)))
  have hH_meas : MeasureTheory.AEStronglyMeasurable H (μt.prod μq) := by
    dsimp only [μt, μq]
    rw [MeasureTheory.Measure.prod_restrict]
    have hcont : ContinuousOn H (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) b) := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => F z.2) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) b) :=
        hF_cont.comp continuousOn_snd (fun z hz => le_of_lt hz.2.1)
      have hpow : ContinuousOn (fun z : ℝ × ℝ => z.1 ^ (-θ)) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) b) :=
        continuousOn_fst.rpow_const (fun z hz => Or.inl (ne_of_gt hz.1.1))
      have harg : ContinuousOn (fun z : ℝ × ℝ => z.2 * z.1 ^ (-θ))
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) b) := continuousOn_snd.mul hpow
      have hmaps : Set.MapsTo (fun z : ℝ × ℝ => z.2 * z.1 ^ (-θ))
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) b) (Set.Ici 0) := fun z hz =>
        mul_nonneg (le_of_lt hz.2.1) (Real.rpow_nonneg (le_of_lt hz.1.1) _)
      exact h1.mul (hpow.mul (hψ_cont.comp harg hmaps))
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hH_int : MeasureTheory.Integrable H (μt.prod μq) := by
    rw [MeasureTheory.integrable_prod_iff hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hcont_t : ContinuousOn (fun q => H (t, q)) (Set.Icc (0 : ℝ) b) := by
        have h1 : ContinuousOn F (Set.Icc (0 : ℝ) b) :=
          hF_cont.mono (fun q (hq : q ∈ Set.Icc (0 : ℝ) b) => hq.1)
        have h2 : ContinuousOn (fun q => ψ (q * t ^ (-θ))) (Set.Icc (0 : ℝ) b) :=
          hψ_cont.comp (continuousOn_id.mul continuousOn_const)
            (fun q (hq : q ∈ Set.Icc (0 : ℝ) b) => mul_nonneg hq.1 (Real.rpow_nonneg (le_of_lt ht.1) _))
        exact h1.mul (h2.const_mul (t ^ (-θ)))
      exact hcont_t.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · have hconst : MeasureTheory.Integrable (fun _ : ℝ => (b - a) * (M_F' * M_ψ')) μt :=
        MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hslice_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (∫ q in Set.Ioc (0 : ℝ) b, ‖H (t, q)‖) =
            ∫ p in Set.Ioc a b, |F (p * t ^ θ) * ψ p| := by
        intro t ht
        have ht_pos : 0 < t := ht.1
        have hc_pos : 0 < t ^ θ := Real.rpow_pos_of_pos ht_pos θ
        have hc_le1 : t ^ θ ≤ 1 := Real.rpow_le_one (le_of_lt ht_pos) ht.2 (le_of_lt hθ0)
        have hsc := t08_scale_Ioc ha hab hc_pos hc_le1 (fun p => |F (p * t ^ θ) * ψ p|)
          (fun p hp => by rw [hψ_supp p hp, mul_zero, abs_zero])
        rw [hsc]
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        intro q _
        have hinv : (t ^ θ)⁻¹ = t ^ (-θ) := (Real.rpow_neg (le_of_lt ht_pos) θ).symm
        have hmul : q * (t ^ θ)⁻¹ * t ^ θ = q := by field_simp [ne_of_gt hc_pos]
        dsimp only [H]
        rw [hmul, hinv, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos ht_pos (-θ))]
        ring
      have hmeas_t : MeasureTheory.AEStronglyMeasurable (fun t => ∫ q in Set.Ioc (0 : ℝ) b, ‖H (t, q)‖) μt := by
        have hcont_t : ContinuousOn (fun t => ∫ p in Set.Ioc a b, |F (p * t ^ θ) * ψ p|) (Set.Icc (0 : ℝ) 1) := by
          apply MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ => M_F' * M_ψ')
          · intro t ht
            have h1 : ContinuousOn (fun p => |F (p * t ^ θ) * ψ p|) (Set.Icc a b) :=
              ((hF_cont.comp (continuousOn_id.mul continuousOn_const)
                (fun p (hp : p ∈ Set.Icc a b) => mul_nonneg (le_trans (le_of_lt ha) hp.1) (Real.rpow_nonneg ht.1 θ))).mul
                (hψ_cont.mono (fun p (hp : p ∈ Set.Icc a b) => le_trans (le_of_lt ha) hp.1))).abs
            exact (h1.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          · intro t ht
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with p hp
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            have ht_le1 : t ^ θ ≤ 1 := Real.rpow_le_one ht.1 ht.2 (le_of_lt hθ0)
            have hp_pos : 0 < p := lt_trans ha hp.1
            have hmemF : p * t ^ θ ∈ Set.Icc (0 : ℝ) b :=
              ⟨mul_nonneg (le_of_lt hp_pos) (Real.rpow_nonneg ht.1 θ),
                by nlinarith [hp.2]⟩
            exact mul_le_mul (hF_abs _ hmemF) (hψ_abs p) (abs_nonneg _) (le_max_right _ _)
          · exact MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with p hp
            have h1 : ContinuousOn (fun t : ℝ => p * t ^ θ) (Set.Icc (0 : ℝ) 1) :=
              continuousOn_const.mul ((continuous_id.rpow_const fun _ => Or.inr (le_of_lt hθ0)).continuousOn)
            exact ((hF_cont.comp h1 (fun t ht => mul_nonneg (le_of_lt (lt_trans ha hp.1))
              (Real.rpow_nonneg ht.1 θ))).mul continuousOn_const).abs
        exact ((hcont_t.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).congr
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hslice_eq t ht).symm)
      refine hconst.mono' hmeas_t ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)),
        hslice_eq t ht]
      have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
        (s := Set.Ioc a b) (f := fun p => |F (p * t ^ θ) * ψ p|) (C := M_F' * M_ψ')
        measure_Ioc_lt_top (fun p hp => by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          have ht_le1 : t ^ θ ≤ 1 := Real.rpow_le_one (le_of_lt ht.1) ht.2 (le_of_lt hθ0)
          have hp_pos : 0 < p := lt_trans ha hp.1
          have hmemF : p * t ^ θ ∈ Set.Icc (0 : ℝ) b :=
            ⟨mul_nonneg (le_of_lt hp_pos) (Real.rpow_nonneg (le_of_lt ht.1) θ),
              by nlinarith [hp.2]⟩
          exact mul_le_mul (hF_abs _ hmemF) (hψ_abs p) (abs_nonneg _) (le_max_right _ _))
      have hnn : 0 ≤ ∫ p in Set.Ioc a b, |F (p * t ^ θ) * ψ p| :=
        MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, MeasureTheory.measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt hab))] at hnorm
      linarith
  rw [MeasureTheory.integral_integral_swap hH_int]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro q _
  dsimp only [H]
  unfold volterraHAdj
  rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_const_mul]

private lemma t08_cauchy_schwarz_Ioc {f g : ℝ → ℝ}
    (hf2 : MeasureTheory.IntegrableOn (fun t => (f t) ^ 2) (Set.Ioc (0 : ℝ) 1))
    (hg2 : MeasureTheory.IntegrableOn (fun t => (g t) ^ 2) (Set.Ioc (0 : ℝ) 1))
    (hfg : MeasureTheory.IntegrableOn (fun t => f t * g t) (Set.Ioc (0 : ℝ) 1)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, f t * g t) ^ 2 ≤
      (∫ t in Set.Ioc (0 : ℝ) 1, (f t) ^ 2) * (∫ t in Set.Ioc (0 : ℝ) 1, (g t) ^ 2) := by
  set A : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, (f t) ^ 2
  set B : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, f t * g t
  set C : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, (g t) ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * B + C := by
    intro lam
    have hnn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (lam * f t - g t) ^ 2 :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have hexp : (fun t => (lam * f t - g t) ^ 2) =
        (fun t => lam ^ 2 * (f t) ^ 2 - 2 * lam * (f t * g t) + (g t) ^ 2) := by
      ext t; ring
    have h1 : MeasureTheory.IntegrableOn (fun t => lam ^ 2 * (f t) ^ 2) (Set.Ioc (0 : ℝ) 1) :=
      hf2.const_mul (lam ^ 2)
    have h2 : MeasureTheory.IntegrableOn (fun t => 2 * lam * (f t * g t)) (Set.Ioc (0 : ℝ) 1) :=
      hfg.const_mul (2 * lam)
    have h12 : MeasureTheory.IntegrableOn (fun t => lam ^ 2 * (f t) ^ 2 - 2 * lam * (f t * g t))
        (Set.Ioc (0 : ℝ) 1) := h1.sub h2
    rw [hexp, MeasureTheory.integral_add h12 hg2, MeasureTheory.integral_sub h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_contra hgt
    push Not at hgt
    rw [← hA0, zero_mul] at hgt
    have hB_ne : B ≠ 0 := by intro h0; rw [h0] at hgt; linarith
    have h1 := hquad ((C + 1) / (2 * B))
    rw [← hA0, mul_zero, zero_sub] at h1
    have h2 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB_ne]
    linarith
  · have h1 := hquad (B / A)
    have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [ne_of_gt hA_pos]; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma t08_conjunct5 (θ : ℝ) (ψ : ℝ → ℝ) (a b : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 < a) (hab : a < b)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hψ_supp : ∀ p : ℝ, p ∉ Set.Icc a b → ψ p = 0) :
    ∫ p in Set.Ioi (0 : ℝ), (volterraHAdj θ ψ p) ^ 2 ≤
      4 * ∫ p in Set.Ioi (0 : ℝ), (ψ p) ^ 2 := by
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨M_ψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ_cont.mono (fun p (hp : p ∈ Set.Icc a b) => le_trans (le_of_lt ha) hp.1))
  set M_ψ' : ℝ := max M_ψ 0
  have hMψ_nn : 0 ≤ M_ψ' := le_max_right _ _
  have hψ_abs : ∀ p : ℝ, |ψ p| ≤ M_ψ' := by
    intro p
    by_cases hp : p ∈ Set.Icc a b
    · exact le_trans (by simpa [Real.norm_eq_abs] using hMψ p hp) (le_max_left _ _)
    · rw [hψ_supp p hp, abs_zero]; exact hMψ_nn
  -- Reduce LHS to Ioc 0 b and RHS to Ioc a b
  have hLHS_red : ∫ p in Set.Ioi (0 : ℝ), (volterraHAdj θ ψ p) ^ 2 =
      ∫ p in Set.Ioc (0 : ℝ) b, (volterraHAdj θ ψ p) ^ 2 := by
    have h_ind : Set.EqOn (fun p => (volterraHAdj θ ψ p) ^ 2)
        (Set.indicator (Set.Ioc (0 : ℝ) b) (fun p => (volterraHAdj θ ψ p) ^ 2)) (Set.Ioi (0 : ℝ)) := by
      intro p hp
      dsimp only
      by_cases hmem : p ∈ Set.Ioc (0 : ℝ) b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hpb : b < p := by
          by_contra hle; push Not at hle; exact hmem ⟨hp, hle⟩
        have hz : volterraHAdj θ ψ p = 0 := by
          unfold volterraHAdj
          rw [intervalIntegral.integral_of_le (by norm_num)]
          apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
          intro t ht
          have ht1 : 1 ≤ t ^ (-θ) := by
            rw [Real.rpow_neg (le_of_lt ht.1), one_le_inv₀ (Real.rpow_pos_of_pos ht.1 θ)]
            exact Real.rpow_le_one (le_of_lt ht.1) ht.2 (le_of_lt hθ0)
          have hgt : b < p * t ^ (-θ) := by nlinarith
          rw [hψ_supp _ (fun hm => not_lt.mpr hm.2 hgt), mul_zero]
        rw [hz, zero_pow (by norm_num)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (show Set.Ioc (0 : ℝ) b ⊆ Set.Ioi 0 from fun p hp => hp.1)]
  have hRHS_red : ∫ p in Set.Ioi (0 : ℝ), (ψ p) ^ 2 = ∫ p in Set.Ioc a b, (ψ p) ^ 2 := by
    have hae : (fun p => (ψ p) ^ 2) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
        Set.indicator (Set.Ioc a b) (fun p => (ψ p) ^ 2) := by
      filter_upwards [t08_ae_ne (Set.Ioi (0 : ℝ)) a] with p hp_ne
      by_cases hmem : p ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hnot : p ∉ Set.Icc a b := fun hm =>
          hmem ⟨lt_of_le_of_ne hm.1 (Ne.symm hp_ne), hm.2⟩
        rw [hψ_supp p hnot, zero_pow (by norm_num)]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      t08_inter_Ioi_Ioc ha]
  rw [hLHS_red, hRHS_red]
  -- Key constant: ∫_0^1 t ^ (-θ / 2) dt = 1 / (1 - θ / 2) ≤ 2
  have hpow_int : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(θ / 2))) (Set.Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow_val : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(θ / 2)) = 1 / (1 - θ / 2) := by
    rw [← intervalIntegral.integral_of_le (by norm_num),
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -(θ / 2)))]
    have hpos : 0 < -(θ / 2) + 1 := by linarith
    rw [Real.one_rpow, Real.zero_rpow (ne_of_gt hpos), sub_zero]
    congr 1; ring
  have hK_le2 : 1 / (1 - θ / 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  -- Pointwise Cauchy-Schwarz for p ∈ Ioc 0 b with f(t) = t ^ (-θ/4), g(t) = t ^ (-3θ/4) * ψ(p * t ^ (-θ))
  have hpt_cs : ∀ p ∈ Set.Ioc (0 : ℝ) b,
      (volterraHAdj θ ψ p) ^ 2 ≤
        (1 / (1 - θ / 2)) * ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(3 * θ / 2)) * (ψ (p * t ^ (-θ))) ^ 2 := by
    intro p hp
    have hp_pos : 0 < p := hp.1
    set t₀ : ℝ := (p / b) ^ (1 / θ)
    have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hp_pos hb) _
    have hzero_below : ∀ t : ℝ, 0 < t → t < t₀ → ψ (p * t ^ (-θ)) = 0 := by
      intro t ht hlt
      have hpow_lt : t ^ θ < p / b := by
        have h1 := Real.rpow_lt_rpow (le_of_lt ht) hlt hθ0
        dsimp only [t₀] at h1
        rwa [← Real.rpow_mul (le_of_lt (div_pos hp_pos hb)),
          one_div_mul_cancel (ne_of_gt hθ0), Real.rpow_one] at h1
      have hgt : b < p * t ^ (-θ) := by
        rw [Real.rpow_neg (le_of_lt ht), ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos ht θ)]
        have h1 : t ^ θ * b < p := (lt_div_iff₀ hb).mp hpow_lt
        linarith
      exact hψ_supp _ (fun hm => not_lt.mpr hm.2 hgt)
    let f : ℝ → ℝ := fun t => t ^ (-(θ / 4))
    let g : ℝ → ℝ := fun t => t ^ (-(3 * θ / 4)) * ψ (p * t ^ (-θ))
    have hf2 : MeasureTheory.IntegrableOn (fun t => (f t) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
      refine hpow_int.congr_fun (fun t ht => ?_) measurableSet_Ioc
      dsimp only [f]
      rw [sq, ← Real.rpow_add ht.1]; congr 1; ring
    have hfg_eq : Set.EqOn (fun t => f t * g t) (fun t => t ^ (-θ) * ψ (p * t ^ (-θ))) (Set.Ioc (0 : ℝ) 1) := by
      intro t ht
      dsimp only [f, g]
      rw [← mul_assoc, ← Real.rpow_add ht.1]
      congr 2; ring
    have hg2_eq : Set.EqOn (fun t => (g t) ^ 2)
        (fun t => t ^ (-(3 * θ / 2)) * (ψ (p * t ^ (-θ))) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
      intro t ht
      dsimp only [g]
      rw [mul_pow, sq (t ^ _), ← Real.rpow_add ht.1]
      congr 2; ring
    have hg2 : MeasureTheory.IntegrableOn (fun t => (g t) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
      have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => t₀ ^ (-(3 * θ / 2)) * M_ψ' ^ 2) (Set.Ioc (0 : ℝ) 1) :=
        MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun t => (g t) ^ 2)
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        have hcont : ContinuousOn (fun t => (g t) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
          have hp1 : ContinuousOn (fun t : ℝ => t ^ (-(3 * θ / 4))) (Set.Ioc (0 : ℝ) 1) :=
            continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht.1))
          have hp2 : ContinuousOn (fun t : ℝ => p * t ^ (-θ)) (Set.Ioc (0 : ℝ) 1) :=
            continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht.1)))
          exact (hp1.mul (hψ_cont.comp hp2 (fun t ht => mul_nonneg (le_of_lt hp_pos)
            (Real.rpow_nonneg (le_of_lt ht.1) _)))).pow 2
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      refine hconst.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hg2_t := hg2_eq ht
      dsimp only at hg2_t
      rw [hg2_t, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht.1) _) (sq_nonneg _))]
      rcases lt_or_ge t t₀ with hlt | hge
      · rw [hzero_below t ht.1 hlt, zero_pow (by norm_num), mul_zero]
        positivity
      · have hrpow : t ^ (-(3 * θ / 2)) ≤ t₀ ^ (-(3 * θ / 2)) := by
          rw [Real.rpow_neg (le_of_lt ht.1), Real.rpow_neg (le_of_lt ht₀_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht₀_pos _)
            (Real.rpow_le_rpow (le_of_lt ht₀_pos) hge (by positivity))
        have hψ2 : (ψ (p * t ^ (-θ))) ^ 2 ≤ M_ψ' ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hψ_abs (p * t ^ (-θ))) 2
          rwa [sq_abs] at this
        exact mul_le_mul hrpow hψ2 (sq_nonneg _) (Real.rpow_nonneg (le_of_lt ht₀_pos) _)
    have hfg : MeasureTheory.IntegrableOn (fun t => f t * g t) (Set.Ioc (0 : ℝ) 1) := by
      have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => t₀ ^ (-θ) * M_ψ') (Set.Ioc (0 : ℝ) 1) :=
        MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hmeas : MeasureTheory.AEStronglyMeasurable (fun t => f t * g t)
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        have hcont : ContinuousOn (fun t => t ^ (-θ) * ψ (p * t ^ (-θ))) (Set.Ioc (0 : ℝ) 1) := by
          have hp1 : ContinuousOn (fun t : ℝ => t ^ (-θ)) (Set.Ioc (0 : ℝ) 1) :=
            continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht.1))
          exact hp1.mul (hψ_cont.comp (continuousOn_const.mul hp1)
            (fun t ht => mul_nonneg (le_of_lt hp_pos) (Real.rpow_nonneg (le_of_lt ht.1) _)))
        exact (hcont.aestronglyMeasurable measurableSet_Ioc).congr
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hfg_eq ht).symm)
      refine hconst.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hfg_t := hfg_eq ht
      dsimp only at hfg_t
      rw [hfg_t, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
      rcases lt_or_ge t t₀ with hlt | hge
      · rw [hzero_below t ht.1 hlt, abs_zero, mul_zero]; positivity
      · have hrpow : t ^ (-θ) ≤ t₀ ^ (-θ) := by
          rw [Real.rpow_neg (le_of_lt ht.1), Real.rpow_neg (le_of_lt ht₀_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht₀_pos _)
            (Real.rpow_le_rpow (le_of_lt ht₀_pos) hge (le_of_lt hθ0))
        exact mul_le_mul hrpow (hψ_abs _) (abs_nonneg _) (Real.rpow_nonneg (le_of_lt ht₀_pos) _)
    have hcs := t08_cauchy_schwarz_Ioc hf2 hg2 hfg
    have hf2_eq : Set.EqOn (fun t => (f t) ^ 2) (fun t => t ^ (-(θ / 2))) (Set.Ioc (0 : ℝ) 1) := by
      intro t ht
      dsimp only [f]
      rw [sq, ← Real.rpow_add ht.1]; congr 1; ring
    have hf2_val : ∫ t in Set.Ioc (0 : ℝ) 1, (f t) ^ 2 = 1 / (1 - θ / 2) := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hf2_eq, hpow_val]
    have hfg_val : ∫ t in Set.Ioc (0 : ℝ) 1, f t * g t = volterraHAdj θ ψ p := by
      unfold volterraHAdj
      rw [intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hfg_eq]
    rw [hf2_val, hfg_val, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hg2_eq] at hcs
    exact hcs
  -- Fubini on Ioc 0 b × Ioc 0 1 for J(p, t) = t ^ (-3θ/2) * ψ(p * t ^ (-θ))²
  let μq : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (0 : ℝ) b)
  let μt : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (0 : ℝ) 1)
  let J : ℝ × ℝ → ℝ := fun z => z.2 ^ (-(3 * θ / 2)) * (ψ (z.1 * z.2 ^ (-θ))) ^ 2
  have hJ_meas : MeasureTheory.AEStronglyMeasurable J (μq.prod μt) := by
    dsimp only [μq, μt]
    rw [MeasureTheory.Measure.prod_restrict]
    have hcont : ContinuousOn J (Set.Ioc (0 : ℝ) b ×ˢ Set.Ioc (0 : ℝ) 1) := by
      have hp1 : ContinuousOn (fun z : ℝ × ℝ => z.2 ^ (-(3 * θ / 2)))
          (Set.Ioc (0 : ℝ) b ×ˢ Set.Ioc (0 : ℝ) 1) :=
        continuousOn_snd.rpow_const (fun z hz => Or.inl (ne_of_gt hz.2.1))
      have hp2 : ContinuousOn (fun z : ℝ × ℝ => z.1 * z.2 ^ (-θ))
          (Set.Ioc (0 : ℝ) b ×ˢ Set.Ioc (0 : ℝ) 1) :=
        continuousOn_fst.mul (continuousOn_snd.rpow_const (fun z hz => Or.inl (ne_of_gt hz.2.1)))
      exact hp1.mul ((hψ_cont.comp hp2 (fun z hz => mul_nonneg (le_of_lt hz.1.1)
        (Real.rpow_nonneg (le_of_lt hz.2.1) _))).pow 2)
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hJ_slice_t : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∫ p in Set.Ioc (0 : ℝ) b, J (p, t) =
        t ^ (-(θ / 2)) * ∫ q in Set.Ioc a b, (ψ q) ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hc_pos : 0 < t ^ θ := Real.rpow_pos_of_pos ht_pos θ
    have hc_le1 : t ^ θ ≤ 1 := Real.rpow_le_one (le_of_lt ht_pos) ht.2 (le_of_lt hθ0)
    have hsc := t08_scale_Ioc ha hab hc_pos hc_le1 (fun q => (ψ q) ^ 2)
      (fun q hq => by rw [hψ_supp q hq, zero_pow (by norm_num)])
    have hinv : (t ^ θ)⁻¹ = t ^ (-θ) := (Real.rpow_neg (le_of_lt ht_pos) θ).symm
    have hsc2 : ∫ p in Set.Ioc (0 : ℝ) b, (ψ (p * t ^ (-θ))) ^ 2 =
        t ^ θ * ∫ q in Set.Ioc a b, (ψ q) ^ 2 := by
      rw [hsc, ← MeasureTheory.integral_const_mul]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro p _
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul, hinv]
    dsimp only [J]
    rw [MeasureTheory.integral_const_mul, hsc2, ← mul_assoc, ← Real.rpow_add ht_pos]
    congr 2; ring
  have hJ_int : MeasureTheory.Integrable J (μq.prod μt) := by
    rw [MeasureTheory.integrable_prod_iff' hJ_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hcont_t : ContinuousOn (fun p => J (p, t)) (Set.Icc (0 : ℝ) b) := by
        dsimp only [J]
        have h1 : ContinuousOn (fun p : ℝ => p * t ^ (-θ)) (Set.Icc (0 : ℝ) b) :=
          continuousOn_id.mul continuousOn_const
        have h2 : ContinuousOn (fun p : ℝ => ψ (p * t ^ (-θ))) (Set.Icc (0 : ℝ) b) :=
          hψ_cont.comp h1 (fun p (hp : p ∈ Set.Icc (0 : ℝ) b) =>
            mul_nonneg hp.1 (Real.rpow_nonneg (le_of_lt ht.1) (-θ)))
        exact (h2.pow 2).const_mul (t ^ (-(3 * θ / 2)))
      exact hcont_t.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · have hdom : MeasureTheory.Integrable
          (fun t : ℝ => t ^ (-(θ / 2)) * ∫ q in Set.Ioc a b, (ψ q) ^ 2) μt :=
        hpow_int.mul_const _
      refine hdom.congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hnn : ∀ p ∈ Set.Ioc (0 : ℝ) b, ‖J (p, t)‖ = J (p, t) := by
        intro p _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht.1) _) (sq_nonneg _))]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hnn, hJ_slice_t t ht]
  have hRHS_int : MeasureTheory.IntegrableOn
      (fun p => (1 / (1 - θ / 2)) * ∫ t in Set.Ioc (0 : ℝ) 1, J (p, t)) (Set.Ioc (0 : ℝ) b) :=
    (hJ_int.integral_prod_left).const_mul _
  have hvol_meas : MeasureTheory.AEStronglyMeasurable (fun p => (volterraHAdj θ ψ p) ^ 2) μq := by
    have hK_meas : MeasureTheory.AEStronglyMeasurable (fun z : ℝ × ℝ => z.2 ^ (-θ) * ψ (z.1 * z.2 ^ (-θ)))
        (μq.prod μt) := by
      dsimp only [μq, μt]
      rw [MeasureTheory.Measure.prod_restrict]
      have hcont : ContinuousOn (fun z : ℝ × ℝ => z.2 ^ (-θ) * ψ (z.1 * z.2 ^ (-θ)))
          (Set.Ioc (0 : ℝ) b ×ˢ Set.Ioc (0 : ℝ) 1) := by
        have hp : ContinuousOn (fun z : ℝ × ℝ => z.2 ^ (-θ)) (Set.Ioc (0 : ℝ) b ×ˢ Set.Ioc (0 : ℝ) 1) :=
          continuousOn_snd.rpow_const (fun z hz => Or.inl (ne_of_gt hz.2.1))
        exact hp.mul (hψ_cont.comp (continuousOn_fst.mul hp)
          (fun z hz => mul_nonneg (le_of_lt hz.1.1) (Real.rpow_nonneg (le_of_lt hz.2.1) _)))
      exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    have h1 : MeasureTheory.AEStronglyMeasurable
        (fun p => ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-θ) * ψ (p * t ^ (-θ))) μq :=
      hK_meas.integral_prod_right'
    have heq : (fun p => ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-θ) * ψ (p * t ^ (-θ))) =
        volterraHAdj θ ψ := by
      ext p; unfold volterraHAdj; rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [heq] at h1
    exact h1.pow 2
  have hLHS_int : MeasureTheory.IntegrableOn (fun p => (volterraHAdj θ ψ p) ^ 2) (Set.Ioc (0 : ℝ) b) := by
    refine hRHS_int.mono' hvol_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_cs p hp
  have hmono : (∫ p in Set.Ioc (0 : ℝ) b, (volterraHAdj θ ψ p) ^ 2) ≤
      ∫ p in Set.Ioc (0 : ℝ) b, (1 / (1 - θ / 2)) * ∫ t in Set.Ioc (0 : ℝ) 1, J (p, t) := by
    refine MeasureTheory.integral_mono_ae hLHS_int hRHS_int ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with p hp
    exact hpt_cs p hp
  have heval_rhs : (∫ p in Set.Ioc (0 : ℝ) b, (1 / (1 - θ / 2)) * ∫ t in Set.Ioc (0 : ℝ) 1, J (p, t)) =
      (1 / (1 - θ / 2)) ^ 2 * ∫ q in Set.Ioc a b, (ψ q) ^ 2 := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hJ_int,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hJ_slice_t,
      MeasureTheory.integral_mul_const, hpow_val]
    ring
  have hψ2_nn : 0 ≤ ∫ q in Set.Ioc a b, (ψ q) ^ 2 :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have hK2_le4 : (1 / (1 - θ / 2)) ^ 2 ≤ 4 := by
    have hnn : 0 ≤ 1 / (1 - θ / 2) := div_nonneg zero_le_one (by linarith)
    nlinarith
  calc ∫ p in Set.Ioc (0 : ℝ) b, (volterraHAdj θ ψ p) ^ 2
      ≤ (1 / (1 - θ / 2)) ^ 2 * ∫ q in Set.Ioc a b, (ψ q) ^ 2 := by rwa [heval_rhs] at hmono
    _ ≤ 4 * ∫ q in Set.Ioc a b, (ψ q) ^ 2 := mul_le_mul_of_nonneg_right hK2_le4 hψ2_nn

private lemma t08_conjunct6 (u : ℝ) (hu : 1 ≤ u) :
    u * (2 : ℝ) ^ (-(u - 1)) ≤ 2 ∧ u ^ 2 * (2 : ℝ) ^ (-(u - 1)) ≤ 3 := by
  set x : ℝ := u - 1
  have hx : 0 ≤ x := by dsimp only [x]; linarith
  have hu_eq : u = 1 + x := by dsimp only [x]; ring
  have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 8 := by
      have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [h1]
      have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      nlinarith
    have hlog_lt : (2 : ℝ) < Real.log 8 := by
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (Real.exp_pos 2) he2
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have h2pow : (2 : ℝ) ^ (-(u - 1)) = (Real.exp (x * Real.log 2))⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2; dsimp only [x]; ring
  have hexp_pos : 0 < Real.exp (x * Real.log 2) := Real.exp_pos _
  have hcx_nn : 0 ≤ x * Real.log 2 := mul_nonneg hx (le_trans (by norm_num) hlog2_ge)
  have htaylor : ∑ k ∈ Finset.range 4, (x * Real.log 2) ^ k / (k.factorial : ℝ) ≤
      Real.exp (x * Real.log 2) := Real.sum_le_exp_of_nonneg hcx_nn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one] at htaylor
  have hcx_ge : (2 / 3 : ℝ) * x ≤ x * Real.log 2 := by nlinarith
  have hexp_ge : 1 + (2 / 3 : ℝ) * x + (2 / 9 : ℝ) * x ^ 2 + (4 / 81 : ℝ) * x ^ 3 ≤
      Real.exp (x * Real.log 2) := by
    have h2 : ((2 / 3 : ℝ) * x) ^ 2 ≤ (x * Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcx_ge 2
    have h3 : ((2 / 3 : ℝ) * x) ^ 3 ≤ (x * Real.log 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hcx_ge 3
    linarith
  rw [h2pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hexp_pos, div_le_iff₀ hexp_pos, hu_eq]
  constructor
  · nlinarith [sq_nonneg x, pow_nonneg hx 3]
  · have hcubic : (0 : ℝ) ≤ (4 / 27 : ℝ) * (x - 3 / 2) ^ 2 * (x + 3 / 4) + 7 / 4 := by
      have hsq : 0 ≤ (x - 3 / 2) ^ 2 := sq_nonneg _
      have hlin : 0 ≤ x + 3 / 4 := by linarith
      have hprod : 0 ≤ (4 / 27 : ℝ) * (x - 3 / 2) ^ 2 * (x + 3 / 4) := by positivity
      linarith
    nlinarith

private lemma t08_conjunct7 (ψ g : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (_hab : a < b)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hψ_supp : ∀ p : ℝ, p ∉ Set.Icc a b → ψ p = 0)
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_supp : ∀ t : ℝ, b < t → g t = 0) :
    ∫ p in Set.Ioi (0 : ℝ), ψ p * (∫ t in Set.Ioi p, g t / t) =
      ∫ t in Set.Ioi (0 : ℝ), ((∫ p in (0 : ℝ)..t, ψ p) / t) * g t := by
  -- Reduce LHS to Ioc a b and RHS to Ioc a b
  have hLHS_red : ∫ p in Set.Ioi (0 : ℝ), ψ p * (∫ t in Set.Ioi p, g t / t) =
      ∫ p in Set.Ioc a b, ψ p * (∫ t in Set.Ioc p b, g t / t) := by
    have hae : (fun p => ψ p * (∫ t in Set.Ioi p, g t / t)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
        Set.indicator (Set.Ioc a b) (fun p => ψ p * (∫ t in Set.Ioi p, g t / t)) := by
      filter_upwards [t08_ae_ne (Set.Ioi (0 : ℝ)) a] with p hp_ne
      by_cases hmem : p ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hnot : p ∉ Set.Icc a b := fun hm =>
          hmem ⟨lt_of_le_of_ne hm.1 (Ne.symm hp_ne), hm.2⟩
        rw [hψ_supp p hnot, zero_mul]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      t08_inter_Ioi_Ioc ha]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro p _
    dsimp only
    congr 1
    have h_ind : Set.EqOn (fun t => g t / t) (Set.indicator (Set.Ioc p b) (fun t => g t / t)) (Set.Ioi p) := by
      intro t ht
      dsimp only
      by_cases hmem : t ∈ Set.Ioc p b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hgt : b < t := by by_contra hle; push Not at hle; exact hmem ⟨ht, hle⟩
        rw [hg_supp t hgt, zero_div]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (show Set.Ioc p b ⊆ Set.Ioi p from fun t ht => ht.1)]
  have hRHS_red : ∫ t in Set.Ioi (0 : ℝ), ((∫ p in (0 : ℝ)..t, ψ p) / t) * g t =
      ∫ t in Set.Ioc a b, ((∫ p in Set.Ioc a t, ψ p) / t) * g t := by
    have h_ind : Set.EqOn (fun t => ((∫ p in (0 : ℝ)..t, ψ p) / t) * g t)
        (Set.indicator (Set.Ioc a b) (fun t => ((∫ p in (0 : ℝ)..t, ψ p) / t) * g t))
        (Set.Ioi (0 : ℝ)) := by
      intro t ht
      dsimp only
      by_cases hmem : t ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        rcases le_or_gt t a with hle | hgt
        · have hz : ∫ p in (0 : ℝ)..t, ψ p = 0 := by
            rw [intervalIntegral.integral_of_le (le_of_lt ht)]
            have hae : ψ =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t)] fun _ => (0 : ℝ) := by
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
                t08_ae_ne (Set.Ioc (0 : ℝ) t) a] with p hp hp_ne
              have hnot : p ∉ Set.Icc a b := fun hm =>
                hp_ne (le_antisymm (le_trans hp.2 hle) hm.1)
              exact hψ_supp p hnot
            rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
          rw [hz, zero_div, zero_mul]
        · have hbt : b < t := by by_contra hle; push Not at hle; exact hmem ⟨hgt, hle⟩
          rw [hg_supp t hbt, mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, t08_inter_Ioi_Ioc ha]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    congr 2
    rw [intervalIntegral.integral_of_le (le_of_lt (lt_trans ha ht.1))]
    have hae : ψ =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t)]
        Set.indicator (Set.Ioc a t) ψ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        t08_ae_ne (Set.Ioc (0 : ℝ) t) a] with p hp hp_ne
      by_cases hmem : p ∈ Set.Ioc a t
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hle : p ≤ a := by by_contra hgt; push Not at hgt; exact hmem ⟨hgt, hp.2⟩
        exact hψ_supp p (fun hm => hp_ne (le_antisymm hle hm.1))
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_of_lt ha))]
  rw [hLHS_red, hRHS_red]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc a b)
  let K : ℝ × ℝ → ℝ := fun q => if q.1 < q.2 then ψ q.1 * (g q.2 / q.2) else 0
  have hK_int : MeasureTheory.Integrable K (μ.prod μ) := by
    have hopen : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
      (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hbody_cont : ContinuousOn (fun q : ℝ × ℝ => ψ q.1 * (g q.2 / q.2))
        (Set.Icc a b ×ˢ Set.Icc a b) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ => ψ q.1) (Set.Icc a b ×ˢ Set.Icc a b) :=
        hψ_cont.comp continuousOn_fst (fun q hq => le_trans (le_of_lt ha) hq.1.1)
      have h2 : ContinuousOn (fun q : ℝ × ℝ => g q.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
        hg_cont.comp continuousOn_snd (fun q hq => le_trans (le_of_lt ha) hq.2.1)
      exact h1.mul (h2.div continuousOn_snd (fun q hq => ne_of_gt (lt_of_lt_of_le ha hq.2.1)))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hbody_cont
    have hsub : Set.Ioc a b ×ˢ Set.Ioc a b ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hbody_meas : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ => ψ q.1 * (g q.2 / q.2))
        (μ.prod μ) := by
      dsimp only [μ]
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hbody_cont.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    have hK_meas : MeasureTheory.AEStronglyMeasurable K (μ.prod μ) := by
      have heq_pw : K = Set.piecewise {q : ℝ × ℝ | q.1 < q.2}
          (fun q : ℝ × ℝ => ψ q.1 * (g q.2 / q.2)) (fun _ => 0) := by
        ext q; simp [K, Set.piecewise]
      rw [heq_pw]
      exact hbody_meas.restrict.piecewise hopen.nullMeasurableSet MeasureTheory.aestronglyMeasurable_const
    have hfin : (μ.prod μ) Set.univ < ⊤ := by
      rw [← Set.univ_prod_univ, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [μ]) (by simp [μ])
    have : MeasureTheory.IsFiniteMeasure (μ.prod μ) := ⟨hfin⟩
    have hconst : MeasureTheory.Integrable (fun _ : ℝ × ℝ => max M 0) (μ.prod μ) :=
      MeasureTheory.integrable_const _
    refine hconst.mono' hK_meas ?_
    have hae : ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), q ∈ Set.Ioc a b ×ˢ Set.Ioc a b := by
      dsimp only [μ]
      rw [MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with q hq
    dsimp only [K]
    by_cases hlt : q.1 < q.2
    · simp only [hlt, ↓reduceIte]
      exact le_trans (hM q (hsub hq)) (le_max_left _ _)
    · simp only [hlt, ↓reduceIte, norm_zero, le_max_right]
  have hLHS_K : ∫ p in Set.Ioc a b, ψ p * (∫ t in Set.Ioc p b, g t / t) =
      ∫ p in Set.Ioc a b, ∫ t in Set.Ioc a b, K (p, t) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro p hp
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    have h_ind : Set.EqOn (fun t => K (p, t))
        (Set.indicator (Set.Ioc p b) (fun t => ψ p * (g t / t))) (Set.Ioc a b) := by
      intro t ht
      dsimp only [K]
      by_cases hpt : p < t
      · have hmem : t ∈ Set.Ioc p b := ⟨hpt, ht.2⟩
        simp only [hpt, ↓reduceIte, Set.indicator_of_mem hmem]
      · have hnot : t ∉ Set.Ioc p b := fun hm => hpt hm.1
        simp only [hpt, ↓reduceIte, Set.indicator_of_notMem hnot]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (le_of_lt hp.1))]
  rw [hLHS_K, MeasureTheory.integral_integral_swap hK_int]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hae : (fun p => K (p, t)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)]
      Set.indicator (Set.Ioc a t) (fun p => ψ p * (g t / t)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      t08_ae_ne (Set.Ioc a b) t] with p hp hp_ne
    dsimp only [K]
    by_cases hpt : p < t
    · have hmem : p ∈ Set.Ioc a t := ⟨hp.1, le_of_lt hpt⟩
      simp only [hpt, ↓reduceIte, Set.indicator_of_mem hmem]
    · have hnot : p ∉ Set.Ioc a t := fun hm => hpt (lt_of_le_of_ne hm.2 hp_ne)
      simp only [hpt, ↓reduceIte, Set.indicator_of_notMem hnot]
  dsimp only
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2),
    MeasureTheory.integral_mul_const]
  ring

/-- Target 08 (Theorem 4 Part 2 & Theorem 5): Quadratic substitution
`Q(√x) = ∫_x^∞ √(y - x) F(y) dy`, exact `3/2`-order Riemann–Liouville adjoint identity and
bandwidth scaling of `L¹`/`L²` norms, formal Volterra adjoint `H_θ*` with uniform `L²` norm
bound `≤ 2`, elementary kernel bounds `u 2^(-(u-1)) ≤ 2` and `u² 2^(-(u-1)) ≤ 3` for `u ≥ 1`,
and the pure-2D adjoint kernel identity. -/
theorem t08_riemann_liouville_adjoint_and_volterra_dual :
    (∀ (ν g : ℝ → ℝ) (x : ℝ), 0 < x →
      MeasureTheory.IntegrableOn (fun r => ν r * g r * Real.sqrt (r ^ 2 - x))
        (Set.Ioi (Real.sqrt x)) →
      projQOp ν g (Real.sqrt x) =
        rlRight32 (fun y => ν (Real.sqrt y) * g (Real.sqrt y) / Real.sqrt y) x) ∧
    (∀ (κ F : ℝ → ℝ) (a b : ℝ), 0 < a → a < b →
      ContDiff ℝ 2 κ → (∀ x : ℝ, x ∉ Set.Ioo a b → κ x = 0) →
      ContinuousOn F (Set.Ici 0) → (∀ y : ℝ, b < y → F y = 0) →
      ∫ x in Set.Ioi (0 : ℝ), rlLeft32 κ x * rlRight32 F x =
        (Real.pi / 2) * ∫ y in Set.Ioi (0 : ℝ), κ y * F y) ∧
    (∀ (κ : ℝ → ℝ) (x₀ : ℝ), 0 < x₀ →
      ContDiff ℝ 3 κ → (∀ u : ℝ, u ∉ Set.Ioo (0 : ℝ) 1 → κ u = 0) →
      ∃ C : ℝ, 0 < C ∧
        ∀ h ∈ Set.Ioo (0 : ℝ) 1,
          let φ : ℝ → ℝ := rlLeft32 (fun y => h⁻¹ * κ ((y - x₀) / h))
          (∫ x in Set.Icc x₀ (x₀ + 1), |φ x|) ≤ C * h ^ (-(3 / 2 : ℝ)) ∧
          (∫ x in Set.Icc x₀ (x₀ + 1), (φ x) ^ 2) ≤ C * h ^ (-4 : ℤ)) ∧
    (∀ (θ : ℝ) (F ψ : ℝ → ℝ) (a b : ℝ), 0 < θ → θ ≤ 1 → 0 < a → a < b →
      ContinuousOn F (Set.Ici 0) → ContinuousOn ψ (Set.Ici 0) →
      (∀ p : ℝ, p ∉ Set.Icc a b → ψ p = 0) →
      ∫ p in Set.Ioi (0 : ℝ), volterraH θ F p * ψ p =
        ∫ p in Set.Ioi (0 : ℝ), F p * volterraHAdj θ ψ p) ∧
    (∀ (θ : ℝ) (ψ : ℝ → ℝ) (a b : ℝ), 0 < θ → θ ≤ 1 → 0 < a → a < b →
      ContinuousOn ψ (Set.Ici 0) → (∀ p : ℝ, p ∉ Set.Icc a b → ψ p = 0) →
      ∫ p in Set.Ioi (0 : ℝ), (volterraHAdj θ ψ p) ^ 2 ≤
        4 * ∫ p in Set.Ioi (0 : ℝ), (ψ p) ^ 2) ∧
    (∀ u : ℝ, 1 ≤ u → u * (2 : ℝ) ^ (-(u - 1)) ≤ 2 ∧ u ^ 2 * (2 : ℝ) ^ (-(u - 1)) ≤ 3) ∧
    (∀ (ψ g : ℝ → ℝ) (a b : ℝ), 0 < a → a < b →
      ContinuousOn ψ (Set.Ici 0) → (∀ p : ℝ, p ∉ Set.Icc a b → ψ p = 0) →
      ContinuousOn g (Set.Ici 0) → (∀ t : ℝ, b < t → g t = 0) →
      ∫ p in Set.Ioi (0 : ℝ), ψ p * (∫ t in Set.Ioi p, g t / t) =
        ∫ t in Set.Ioi (0 : ℝ), ((∫ p in (0 : ℝ)..t, ψ p) / t) * g t) :=
  ⟨t08_conjunct1, t08_conjunct2, t08_conjunct3, t08_conjunct4, t08_conjunct5,
    t08_conjunct6, t08_conjunct7⟩

end GalaxyAstrometry
