-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Helper Lemmas for Target 03 -/

private lemma t03_cusp_potential_drop (ρ g : ℝ → ℝ) (γ c R : ℝ)
    (_hγ0 : 0 < γ) (hγ2 : γ < 2) (hc : 0 < c) (hR : 0 < R)
    (hρ_cont : ContinuousOn ρ (Set.Ioc 0 R))
    (hρ_lim : Tendsto (fun r => r ^ γ * ρ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds c))
    (hg : ∀ r ∈ Set.Ioc 0 R, g r = (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) :
    Tendsto (fun r => (∫ s in (0 : ℝ)..r, g s) / r ^ (2 - γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * c / ((3 - γ) * (2 - γ)))) := by
  have h3γ : 0 < 3 - γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  have h1γ : -1 < 1 - γ := by linarith
  have h2γ_gt : -1 < 2 - γ := by linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := ε * ((3 - γ) * (2 - γ)) / (4 * Real.pi + 1)
  have hη : 0 < η := by
    have := Real.pi_pos; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hρ_lim η hη
  let δ : ℝ := min δ₁ R
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hR
  refine ⟨δ, hδ_pos, ?_⟩
  intro r hr_pos hr_dist
  have hr_lt : r < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    exact hr_dist
  have hr_leR : r ≤ R := le_trans (le_of_lt hr_lt) (min_le_right _ _)
  -- On (0, r], |s^γ ρ s - c| < η
  have hρ_bd : ∀ s ∈ Set.Ioc (0 : ℝ) r,
      (c - η) * s ^ (2 - γ) ≤ s ^ 2 * ρ s ∧ s ^ 2 * ρ s ≤ (c + η) * s ^ (2 - γ) := by
    intro s hs
    have hs_lt : s < δ₁ := lt_of_le_of_lt hs.2 (lt_of_lt_of_le hr_lt (min_le_left _ _))
    have hclose := hδ₁ hs.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs_lt)
    rw [Real.dist_eq, abs_lt] at hclose
    have hs_rpow : s ^ (2 - γ) * s ^ γ = s ^ 2 := by
      rw [← Real.rpow_add hs.1, show (2 - γ) + γ = (2 : ℝ) by ring,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrew : s ^ 2 * ρ s = s ^ (2 - γ) * (s ^ γ * ρ s) := by
      rw [← mul_assoc, hs_rpow]
    rw [hrew]
    have hs_pos : 0 < s ^ (2 - γ) := Real.rpow_pos_of_pos hs.1 _
    exact ⟨by nlinarith [hclose.1], by nlinarith [hclose.2]⟩
  -- Continuity and integrability of s^2 * ρ s on (0, t] for t ∈ (0, r]
  have hint_s2ρ : ∀ t ∈ Set.Ioc (0 : ℝ) r,
      IntervalIntegrable (fun s => s ^ 2 * ρ s) volume 0 t := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)]
    have hM : IntegrableOn (fun s : ℝ => (|c| + η) * s ^ (2 - γ)) (Set.Ioc 0 t) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := 2 - γ) h2γ_gt
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mp h).const_mul _
    refine hM.mono' ?_ ?_
    · exact ((continuousOn_id.pow 2).mul
        (hρ_cont.mono (Set.Ioc_subset_Ioc_right (le_trans ht.2 hr_leR)))).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hbd := hρ_bd s ⟨hs.1, le_trans hs.2 ht.2⟩
      rw [Real.norm_eq_abs]
      have hs_nn : 0 ≤ s ^ (2 - γ) := Real.rpow_nonneg (le_of_lt hs.1) _
      exact abs_le.mpr ⟨by nlinarith [neg_abs_le c, hbd.1], by nlinarith [le_abs_self c, hbd.2]⟩
  have hg_bd : ∀ t ∈ Set.Ioc (0 : ℝ) r,
      (4 * Real.pi * (c - η) / (3 - γ)) * t ^ (1 - γ) ≤ g t ∧
      g t ≤ (4 * Real.pi * (c + η) / (3 - γ)) * t ^ (1 - γ) := by
    intro t ht
    have ht_leR : t ≤ R := le_trans ht.2 hr_leR
    rw [hg t ⟨ht.1, ht_leR⟩]
    have hint_pow : IntervalIntegrable (fun s : ℝ => s ^ (2 - γ)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' h2γ_gt
    have hval_pow : ∫ s in (0 : ℝ)..t, s ^ (2 - γ) = t ^ (3 - γ) / (3 - γ) := by
      rw [integral_rpow (Or.inl h2γ_gt), Real.zero_rpow (by linarith : (2 - γ) + 1 ≠ 0), sub_zero]
      have h3eq : (2 - γ) + 1 = 3 - γ := by ring
      rw [h3eq]
    have hlo : (c - η) * (t ^ (3 - γ) / (3 - γ)) ≤ ∫ s in (0 : ℝ)..t, s ^ 2 * ρ s := by
      rw [← hval_pow, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (le_of_lt ht.1),
        intervalIntegral.integral_of_le (le_of_lt ht.1)]
      refine setIntegral_mono_ae_restrict
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mp (hint_pow.const_mul _))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mp (hint_s2ρ t ht)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hρ_bd s ⟨hs.1, le_trans hs.2 ht.2⟩).1
    have hhi : ∫ s in (0 : ℝ)..t, s ^ 2 * ρ s ≤ (c + η) * (t ^ (3 - γ) / (3 - γ)) := by
      rw [← hval_pow, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (le_of_lt ht.1),
        intervalIntegral.integral_of_le (le_of_lt ht.1)]
      refine setIntegral_mono_ae_restrict
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mp (hint_s2ρ t ht))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mp (hint_pow.const_mul _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hρ_bd s ⟨hs.1, le_trans hs.2 ht.2⟩).2
    have hfac : 0 < 4 * Real.pi / t ^ 2 := by have := Real.pi_pos; have := ht.1; positivity
    have ht_pow : t ^ (3 - γ) / t ^ 2 = t ^ (1 - γ) := by
      rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht.1]
      congr 1; ring
    have hrew1 : (4 * Real.pi / t ^ 2) * ((c - η) * (t ^ (3 - γ) / (3 - γ))) =
        (4 * Real.pi * (c - η) / (3 - γ)) * t ^ (1 - γ) := by
      rw [← ht_pow]; ring
    have hrew2 : (4 * Real.pi / t ^ 2) * ((c + η) * (t ^ (3 - γ) / (3 - γ))) =
        (4 * Real.pi * (c + η) / (3 - γ)) * t ^ (1 - γ) := by
      rw [← ht_pow]; ring
    exact ⟨by rw [← hrew1]; exact mul_le_mul_of_nonneg_left hlo (le_of_lt hfac),
      by rw [← hrew2]; exact mul_le_mul_of_nonneg_left hhi (le_of_lt hfac)⟩
  -- Continuity of g on (0, r]
  have hg_cont : ContinuousOn g (Set.Ioc 0 r) := by
    have hI_cont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, s ^ 2 * ρ s) (Set.Ioc 0 r) := by
      intro t ht
      have hsub : ContinuousWithinAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, s ^ 2 * ρ s) (Set.Icc (t / 2) r) t := by
        have h1 : ∀ x ∈ Set.Icc (t / 2) r,
            ∫ s in (0 : ℝ)..x, s ^ 2 * ρ s =
              (∫ s in (0 : ℝ)..(t / 2), s ^ 2 * ρ s) + ∫ s in (t / 2)..x, s ^ 2 * ρ s := by
          intro x hx
          have ht2 : t / 2 ∈ Set.Ioc (0 : ℝ) r := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
          have hmid : IntervalIntegrable (fun s => s ^ 2 * ρ s) volume (t / 2) x := by
            have hcont_sub : ContinuousOn (fun s => s ^ 2 * ρ s) (Set.uIcc (t / 2) x) := by
              rw [Set.uIcc_of_le hx.1]
              exact (continuousOn_id.pow 2).mul
                (hρ_cont.mono (fun s hs => ⟨by linarith [ht.1, hs.1], le_trans hs.2 (le_trans hx.2 hr_leR)⟩))
            exact hcont_sub.intervalIntegrable
          exact (intervalIntegral.integral_add_adjacent_intervals (hint_s2ρ (t / 2) ht2) hmid).symm
        have hcont2 : ContinuousOn (fun x : ℝ => ∫ s in (t / 2)..x, s ^ 2 * ρ s) (Set.Icc (t / 2) r) := by
          have hint_tr : IntervalIntegrable (fun s => s ^ 2 * ρ s) volume (t / 2) r := by
            have hcont_sub : ContinuousOn (fun s => s ^ 2 * ρ s) (Set.uIcc (t / 2) r) := by
              rw [Set.uIcc_of_le (by linarith [ht.1, ht.2])]
              exact (continuousOn_id.pow 2).mul
                (hρ_cont.mono (fun s hs => ⟨by linarith [ht.1, hs.1], le_trans hs.2 hr_leR⟩))
            exact hcont_sub.intervalIntegrable
          exact intervalIntegral.continuousOn_primitive_interval' hint_tr
            (Set.left_mem_uIcc)
            |>.mono (by rw [Set.uIcc_of_le (by linarith [ht.1, ht.2])])
        exact (continuousWithinAt_const.add (hcont2 t ⟨by linarith [ht.1], ht.2⟩)).congr
          (fun x hx => h1 x hx) (h1 t ⟨by linarith [ht.1], ht.2⟩)
      have hmem : Set.Icc (t / 2) r ∈ nhdsWithin t (Set.Ioc 0 r) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Ioi (t / 2), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith [ht.1]), ?_⟩
        intro x hx; exact ⟨le_of_lt (Set.mem_Ioi.mp hx.1), hx.2.2⟩
      exact hsub.mono_of_mem_nhdsWithin hmem
    refine ContinuousOn.congr ?_ (fun t ht => hg t ⟨ht.1, le_trans ht.2 hr_leR⟩)
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt ht.1))).mul hI_cont
  have hint_g : IntervalIntegrable g volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr_pos)]
    have hM : IntegrableOn (fun t : ℝ => (4 * Real.pi * (|c| + η) / (3 - γ)) * t ^ (1 - γ))
        (Set.Ioc 0 r) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := 1 - γ) h1γ
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr_pos)).mp h).const_mul _
    refine hM.mono' (hg_cont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hbd := hg_bd t ht
    rw [Real.norm_eq_abs]
    have ht_nn : 0 ≤ t ^ (1 - γ) := Real.rpow_nonneg (le_of_lt ht.1) _
    have hfac : 0 < 4 * Real.pi / (3 - γ) := by have := Real.pi_pos; positivity
    exact abs_le.mpr ⟨by
        have hneg_eq : -(4 * Real.pi * (|c| + η) / (3 - γ) * t ^ (1 - γ)) =
            4 * Real.pi * (-(|c| + η)) / (3 - γ) * t ^ (1 - γ) := by ring
        have h1 : 4 * Real.pi * (-(|c| + η)) / (3 - γ) * t ^ (1 - γ) ≤
            4 * Real.pi * (c - η) / (3 - γ) * t ^ (1 - γ) := by
          have : 4 * Real.pi * (-(|c| + η)) / (3 - γ) ≤ 4 * Real.pi * (c - η) / (3 - γ) := by
            have := Real.pi_pos; have := neg_abs_le c
            exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt h3γ)
          exact mul_le_mul_of_nonneg_right this ht_nn
        linarith [hbd.1, hneg_eq],
      by
        have h1 : 4 * Real.pi * (c + η) / (3 - γ) * t ^ (1 - γ) ≤
            4 * Real.pi * (|c| + η) / (3 - γ) * t ^ (1 - γ) := by
          have : 4 * Real.pi * (c + η) / (3 - γ) ≤ 4 * Real.pi * (|c| + η) / (3 - γ) := by
            have := Real.pi_pos; have := le_abs_self c
            exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt h3γ)
          exact mul_le_mul_of_nonneg_right this ht_nn
        linarith [hbd.2]⟩
  have hint_pow1 : IntervalIntegrable (fun t : ℝ => t ^ (1 - γ)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' h1γ
  have hval_pow1 : ∫ t in (0 : ℝ)..r, t ^ (1 - γ) = r ^ (2 - γ) / (2 - γ) := by
    rw [integral_rpow (Or.inl h1γ), Real.zero_rpow (by linarith : (1 - γ) + 1 ≠ 0), sub_zero]
    have h2eq : (1 - γ) + 1 = 2 - γ := by ring
    rw [h2eq]
  have hlo2 : (4 * Real.pi * (c - η) / (3 - γ)) * (r ^ (2 - γ) / (2 - γ)) ≤
      ∫ s in (0 : ℝ)..r, g s := by
    rw [← hval_pow1, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (le_of_lt hr_pos),
      intervalIntegral.integral_of_le (le_of_lt hr_pos)]
    refine setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr_pos)).mp (hint_pow1.const_mul _))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr_pos)).mp hint_g) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hg_bd t ht).1
  have hhi2 : ∫ s in (0 : ℝ)..r, g s ≤
      (4 * Real.pi * (c + η) / (3 - γ)) * (r ^ (2 - γ) / (2 - γ)) := by
    rw [← hval_pow1, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (le_of_lt hr_pos),
      intervalIntegral.integral_of_le (le_of_lt hr_pos)]
    refine setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr_pos)).mp hint_g)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr_pos)).mp (hint_pow1.const_mul _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hg_bd t ht).2
  have hr2γ_pos : 0 < r ^ (2 - γ) := Real.rpow_pos_of_pos hr_pos _
  rw [Real.dist_eq, abs_lt]
  have hdiv_lo : 4 * Real.pi * (c - η) / ((3 - γ) * (2 - γ)) ≤
      (∫ s in (0 : ℝ)..r, g s) / r ^ (2 - γ) := by
    rw [le_div_iff₀ hr2γ_pos]
    calc 4 * Real.pi * (c - η) / ((3 - γ) * (2 - γ)) * r ^ (2 - γ)
        = (4 * Real.pi * (c - η) / (3 - γ)) * (r ^ (2 - γ) / (2 - γ)) := by
          have := ne_of_gt h3γ; have := ne_of_gt h2γ; field_simp
      _ ≤ ∫ s in (0 : ℝ)..r, g s := hlo2
  have hdiv_hi : (∫ s in (0 : ℝ)..r, g s) / r ^ (2 - γ) ≤
      4 * Real.pi * (c + η) / ((3 - γ) * (2 - γ)) := by
    rw [div_le_iff₀ hr2γ_pos]
    calc ∫ s in (0 : ℝ)..r, g s
        ≤ (4 * Real.pi * (c + η) / (3 - γ)) * (r ^ (2 - γ) / (2 - γ)) := hhi2
      _ = 4 * Real.pi * (c + η) / ((3 - γ) * (2 - γ)) * r ^ (2 - γ) := by
          have := ne_of_gt h3γ; have := ne_of_gt h2γ; field_simp
  have hgap : 4 * Real.pi * η / ((3 - γ) * (2 - γ)) < ε := by
    dsimp [η]
    have hden : 0 < (3 - γ) * (2 - γ) := mul_pos h3γ h2γ
    have hpi_lt : 4 * Real.pi / (4 * Real.pi + 1) < 1 :=
      (div_lt_one (by have := Real.pi_pos; linarith)).mpr (by linarith)
    have hrew : 4 * Real.pi * (ε * ((3 - γ) * (2 - γ)) / (4 * Real.pi + 1)) /
        ((3 - γ) * (2 - γ)) = ε * (4 * Real.pi / (4 * Real.pi + 1)) := by
      field_simp
    rw [hrew]
    nlinarith
  have hdiff1 : 4 * Real.pi * (c - η) / ((3 - γ) * (2 - γ)) -
      4 * Real.pi * c / ((3 - γ) * (2 - γ)) = -(4 * Real.pi * η / ((3 - γ) * (2 - γ))) := by ring
  have hdiff2 : 4 * Real.pi * (c + η) / ((3 - γ) * (2 - γ)) -
      4 * Real.pi * c / ((3 - γ) * (2 - γ)) = 4 * Real.pi * η / ((3 - γ) * (2 - γ)) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma t03_core_potential_drop (ρ g : ℝ → ℝ) (γ M R : ℝ)
    (hγ0 : 0 < γ) (_hγ2 : γ < 2) (_hM : 0 ≤ M) (hR : 0 < R)
    (hρ_cont : ContinuousOn ρ (Set.Ioc 0 R))
    (hρ_bd : ∀ r ∈ Set.Ioc 0 R, |ρ r| ≤ M)
    (hg : ∀ r ∈ Set.Ioc 0 R, g r = (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) :
    (∀ r ∈ Set.Ioc 0 R, |∫ s in (0 : ℝ)..r, g s| ≤ (2 * Real.pi * M / 3) * r ^ 2) ∧
    Tendsto (fun r => (∫ s in (0 : ℝ)..r, g s) / r ^ (2 - γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hint_s2ρ : ∀ t ∈ Set.Ioc (0 : ℝ) R,
      IntervalIntegrable (fun s => s ^ 2 * ρ s) volume 0 t := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)]
    have hdom : IntegrableOn (fun s : ℝ => M * s ^ 2) (Set.Ioc 0 t) :=
      ((continuous_const.mul (continuous_pow 2)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    refine hdom.mono' ?_ ?_
    · exact ((continuousOn_id.pow 2).mul
        (hρ_cont.mono (Set.Ioc_subset_Ioc_right ht.2))).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)]
      have h1 := hρ_bd s ⟨hs.1, le_trans hs.2 ht.2⟩
      nlinarith [sq_nonneg s]
  have hg_bd : ∀ t ∈ Set.Ioc (0 : ℝ) R, |g t| ≤ (4 * Real.pi * M / 3) * t := by
    intro t ht
    rw [hg t ht, abs_mul, abs_of_pos (by have := Real.pi_pos; have := ht.1; positivity)]
    have hnorm : |∫ s in (0 : ℝ)..t, s ^ 2 * ρ s| ≤ ∫ s in (0 : ℝ)..t, M * s ^ 2 := by
      calc |∫ s in (0 : ℝ)..t, s ^ 2 * ρ s|
          = ‖∫ s in (0 : ℝ)..t, s ^ 2 * ρ s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in (0 : ℝ)..t, ‖s ^ 2 * ρ s‖ :=
            intervalIntegral.norm_integral_le_integral_norm (le_of_lt ht.1)
        _ ≤ ∫ s in (0 : ℝ)..t, M * s ^ 2 := by
            rw [intervalIntegral.integral_of_le (le_of_lt ht.1),
              intervalIntegral.integral_of_le (le_of_lt ht.1)]
            refine setIntegral_mono_ae_restrict
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)).mp (hint_s2ρ t ht).norm)
              ((continuous_const.mul (continuous_pow 2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)]
            have h1 := hρ_bd s ⟨hs.1, le_trans hs.2 ht.2⟩
            nlinarith [sq_nonneg s]
    have hpow : ∫ s in (0 : ℝ)..t, M * s ^ 2 = M * t ^ 3 / 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      ring
    rw [hpow] at hnorm
    have hfac : 0 ≤ 4 * Real.pi / t ^ 2 := by have := Real.pi_pos; positivity
    calc 4 * Real.pi / t ^ 2 * |∫ s in (0 : ℝ)..t, s ^ 2 * ρ s|
        ≤ 4 * Real.pi / t ^ 2 * (M * t ^ 3 / 3) := mul_le_mul_of_nonneg_left hnorm hfac
      _ = (4 * Real.pi * M / 3) * t := by
          have htne : t ≠ 0 := ne_of_gt ht.1
          field_simp
  have hg_cont : ContinuousOn g (Set.Ioc 0 R) := by
    have hI_cont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, s ^ 2 * ρ s) (Set.Ioc 0 R) := by
      intro t ht
      have hsub : ContinuousWithinAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, s ^ 2 * ρ s)
          (Set.Icc (t / 2) R) t := by
        have h1 : ∀ x ∈ Set.Icc (t / 2) R,
            ∫ s in (0 : ℝ)..x, s ^ 2 * ρ s =
              (∫ s in (0 : ℝ)..(t / 2), s ^ 2 * ρ s) + ∫ s in (t / 2)..x, s ^ 2 * ρ s := by
          intro x hx
          have ht2 : t / 2 ∈ Set.Ioc (0 : ℝ) R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hmid : IntervalIntegrable (fun s => s ^ 2 * ρ s) volume (t / 2) x := by
            have hcont_sub : ContinuousOn (fun s => s ^ 2 * ρ s) (Set.uIcc (t / 2) x) := by
              rw [Set.uIcc_of_le hx.1]
              exact (continuousOn_id.pow 2).mul
                (hρ_cont.mono (fun s hs => ⟨by linarith [ht.1, hs.1], le_trans hs.2 hx.2⟩))
            exact hcont_sub.intervalIntegrable
          exact (intervalIntegral.integral_add_adjacent_intervals (hint_s2ρ (t / 2) ht2) hmid).symm
        have hcont2 : ContinuousOn (fun x : ℝ => ∫ s in (t / 2)..x, s ^ 2 * ρ s) (Set.Icc (t / 2) R) := by
          have hint_tr : IntervalIntegrable (fun s => s ^ 2 * ρ s) volume (t / 2) R := by
            have hcont_sub : ContinuousOn (fun s => s ^ 2 * ρ s) (Set.uIcc (t / 2) R) := by
              rw [Set.uIcc_of_le (by linarith [ht.1, ht.2])]
              exact (continuousOn_id.pow 2).mul
                (hρ_cont.mono (fun s hs => ⟨by linarith [ht.1, hs.1], hs.2⟩))
            exact hcont_sub.intervalIntegrable
          exact intervalIntegral.continuousOn_primitive_interval' hint_tr Set.left_mem_uIcc
            |>.mono (by rw [Set.uIcc_of_le (by linarith [ht.1, ht.2])])
        exact (continuousWithinAt_const.add (hcont2 t ⟨by linarith [ht.1], ht.2⟩)).congr
          (fun x hx => h1 x hx) (h1 t ⟨by linarith [ht.1], ht.2⟩)
      have hmem : Set.Icc (t / 2) R ∈ nhdsWithin t (Set.Ioc 0 R) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Ioi (t / 2), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith [ht.1]), ?_⟩
        intro x hx; exact ⟨le_of_lt (Set.mem_Ioi.mp hx.1), hx.2.2⟩
      exact hsub.mono_of_mem_nhdsWithin hmem
    refine ContinuousOn.congr ?_ (fun t ht => hg t ht)
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt ht.1))).mul hI_cont
  have hmain : ∀ r ∈ Set.Ioc 0 R, |∫ s in (0 : ℝ)..r, g s| ≤ (2 * Real.pi * M / 3) * r ^ 2 := by
    intro r hr
    have hint_g : IntervalIntegrable g volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr.1)]
      have hdom : IntegrableOn (fun t : ℝ => (4 * Real.pi * M / 3) * t) (Set.Ioc 0 r) :=
        ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      refine hdom.mono' ((hg_cont.mono (Set.Ioc_subset_Ioc_right hr.2)).aestronglyMeasurable
        measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      exact hg_bd t ⟨ht.1, le_trans ht.2 hr.2⟩
    calc |∫ s in (0 : ℝ)..r, g s|
        = ‖∫ s in (0 : ℝ)..r, g s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in (0 : ℝ)..r, ‖g s‖ :=
          intervalIntegral.norm_integral_le_integral_norm (le_of_lt hr.1)
      _ ≤ ∫ s in (0 : ℝ)..r, (4 * Real.pi * M / 3) * s := by
          rw [intervalIntegral.integral_of_le (le_of_lt hr.1),
            intervalIntegral.integral_of_le (le_of_lt hr.1)]
          refine setIntegral_mono_ae_restrict
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr.1)).mp hint_g.norm)
            ((continuous_const.mul continuous_id).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_eq_abs]
          exact hg_bd t ⟨ht.1, le_trans ht.2 hr.2⟩
      _ = (2 * Real.pi * M / 3) * r ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  refine ⟨hmain, ?_⟩
  have hlim_γ : Tendsto (fun r : ℝ => (2 * Real.pi * M / 3) * r ^ γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := Real.continuous_rpow_const (le_of_lt hγ0)
      have h0 : (0 : ℝ) ^ γ = 0 := Real.zero_rpow (ne_of_gt hγ0)
      have ht : Tendsto (fun r : ℝ => r ^ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ γ)) :=
        h.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    simpa using h1.const_mul (2 * Real.pi * M / 3)
  refine squeeze_zero_norm' ?_ hlim_γ
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
  have h1 := hmain r ⟨hr.1, le_of_lt hr.2⟩
  have hrpow : r ^ 2 / r ^ (2 - γ) = r ^ γ := by
    rw [show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hr.1]
    congr 1; ring
  calc |∫ s in (0 : ℝ)..r, g s| / r ^ (2 - γ)
      ≤ ((2 * Real.pi * M / 3) * r ^ 2) / r ^ (2 - γ) :=
        div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hr.1) _)
    _ = (2 * Real.pi * M / 3) * r ^ γ := by rw [mul_div_assoc, hrpow]

private lemma t03_radial_eddington_deriv (f₀ : ℝ → ℝ) (Ψ₀ a : ℝ)
    (ha0 : 0 ≤ a) (haΨ : a < Ψ₀)
    (hf_cont : ContinuousOn f₀ (Set.Icc 0 Ψ₀))
    (hf_nn : ∀ E ∈ Set.Icc 0 Ψ₀, 0 ≤ f₀ E)
    (hf_pos : ∀ E ∈ Set.Icc a Ψ₀, 0 < f₀ E) :
    let N : ℝ → ℝ := fun y =>
      4 * Real.pi * Real.sqrt 2 * ∫ E in (0 : ℝ)..y, Real.sqrt (y - E) * f₀ E
    ∃ N' : ℝ, 0 < N' ∧
      Tendsto (fun h => (N Ψ₀ - N (Ψ₀ - h)) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds N') := by
  have hΨ₀ : 0 < Ψ₀ := lt_of_le_of_lt ha0 haΨ
  -- Uniform bound M on f₀ on [0, Ψ₀]
  obtain ⟨E_max, hE_max_mem, hE_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_of_lt hΨ₀)) hf_cont
  let M : ℝ := f₀ E_max
  have hM_nn : 0 ≤ M := hf_nn E_max hE_max_mem
  -- Positive lower bound m on [a, Ψ₀]
  obtain ⟨E_min, hE_min_mem, hE_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_lt haΨ)) (hf_cont.mono (Set.Icc_subset_Icc ha0 le_rfl))
  let m : ℝ := f₀ E_min
  have hm_pos : 0 < m := hf_pos E_min hE_min_mem
  -- Integrability of (Ψ₀ - E)^(-1/2) on (0, Ψ₀)
  have hint_inv_sqrt : IntegrableOn (fun E : ℝ => (Ψ₀ - E) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 Ψ₀) := by
    have h0 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 Ψ₀) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hΨ₀)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have h1 := ((integrable_indicator_iff measurableSet_Ioo).mpr h0).comp_sub_left Ψ₀
    have h2 : Integrable (Set.indicator (Set.Ioo 0 Ψ₀) (fun E : ℝ => (Ψ₀ - E) ^ (-(1 / 2 : ℝ)))) := by
      refine h1.congr (Filter.Eventually.of_forall (fun E => ?_))
      by_cases hE : E ∈ Set.Ioo (0 : ℝ) Ψ₀
      · have hmem : Ψ₀ - E ∈ Set.Ioo (0 : ℝ) Ψ₀ := ⟨by linarith [hE.2], by linarith [hE.1]⟩
        simp [Set.indicator_of_mem hE, Set.indicator_of_mem hmem]
      · have hnot : Ψ₀ - E ∉ Set.Ioo (0 : ℝ) Ψ₀ := fun h => hE ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem hE, Set.indicator_of_notMem hnot]
    exact (integrable_indicator_iff measurableSet_Ioo).mp h2
  have hint_f_div : IntegrableOn (fun E : ℝ => f₀ E / Real.sqrt (Ψ₀ - E)) (Set.Ioo 0 Ψ₀) := by
    refine (hint_inv_sqrt.const_mul M).mono' ?_ ?_
    · exact ((hf_cont.mono Set.Ioo_subset_Icc_self).div
        ((continuousOn_const.sub continuousOn_id).sqrt)
        (fun E hE => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hE.2)))).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with E hE
      have hpos : 0 < Ψ₀ - E := sub_pos.mpr hE.2
      rw [Real.norm_of_nonneg (div_nonneg (hf_nn E (Set.Ioo_subset_Icc_self hE)) (Real.sqrt_nonneg _)),
        Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hE_max (Set.Ioo_subset_Icc_self hE)) (Real.sqrt_nonneg _)
  let N' : ℝ := 2 * Real.pi * Real.sqrt 2 * ∫ E in Set.Ioo (0 : ℝ) Ψ₀, f₀ E / Real.sqrt (Ψ₀ - E)
  have hN'_pos : 0 < N' := by
    have hsub_pos : 0 < ∫ E in Set.Ioo a Ψ₀, f₀ E / Real.sqrt (Ψ₀ - E) := by
      have hint_sub : IntegrableOn (fun E => f₀ E / Real.sqrt (Ψ₀ - E)) (Set.Ioo a Ψ₀) :=
        hint_f_div.mono_set (Set.Ioo_subset_Ioo ha0 le_rfl)
      have hlo : IntegrableOn (fun _ : ℝ => m / Real.sqrt Ψ₀) (Set.Ioo a Ψ₀) :=
        integrableOn_const (by simp [Real.volume_Ioo])
      have hle : ∫ E in Set.Ioo a Ψ₀, m / Real.sqrt Ψ₀ ≤
          ∫ E in Set.Ioo a Ψ₀, f₀ E / Real.sqrt (Ψ₀ - E) := by
        refine setIntegral_mono_on hlo hint_sub measurableSet_Ioo (fun E hE => ?_)
        have hpos : 0 < Ψ₀ - E := sub_pos.mpr hE.2
        have hle_sq : Real.sqrt (Ψ₀ - E) ≤ Real.sqrt Ψ₀ :=
          Real.sqrt_le_sqrt (by linarith [ha0, hE.1])
        have h1 : m ≤ f₀ E := hE_min (Set.Ioo_subset_Icc_self hE)
        exact div_le_div₀ (le_of_lt (hf_pos E (Set.Ioo_subset_Icc_self hE))) h1
          (Real.sqrt_pos.mpr hpos) hle_sq
      have hval : ∫ _ in Set.Ioo a Ψ₀, m / Real.sqrt Ψ₀ = (Ψ₀ - a) * (m / Real.sqrt Ψ₀) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
      have hpos2 : 0 < (Ψ₀ - a) * (m / Real.sqrt Ψ₀) := by
        have := Real.sqrt_pos.mpr hΨ₀
        have : 0 < Ψ₀ - a := sub_pos.mpr haΨ
        positivity
      linarith
    have hmon : ∫ E in Set.Ioo a Ψ₀, f₀ E / Real.sqrt (Ψ₀ - E) ≤
        ∫ E in Set.Ioo (0 : ℝ) Ψ₀, f₀ E / Real.sqrt (Ψ₀ - E) := by
      refine setIntegral_mono_set hint_f_div ?_ (Eventually.of_forall (Set.Ioo_subset_Ioo ha0 le_rfl))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with E hE
      exact div_nonneg (hf_nn E (Set.Ioo_subset_Icc_self hE)) (Real.sqrt_nonneg _)
    have hfac : 0 < 2 * Real.pi * Real.sqrt 2 := by have := Real.pi_pos; positivity
    dsimp [N']
    nlinarith
  refine ⟨N', hN'_pos, ?_⟩
  -- Split (N Ψ₀ - N (Ψ₀ - h)) / h into main term + tail term
  have hmain_lim : Tendsto
      (fun h : ℝ => ∫ E in Set.Ioo (0 : ℝ) (Ψ₀ - h),
        f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ E in Set.Ioo (0 : ℝ) Ψ₀, f₀ E / (2 * Real.sqrt (Ψ₀ - E)))) := by
    let F : ℝ → ℝ → ℝ := fun h E => Set.indicator (Set.Ioo 0 (Ψ₀ - h))
      (fun E => f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E))) E
    let limF : ℝ → ℝ := Set.indicator (Set.Ioo 0 Ψ₀) (fun E => f₀ E / (2 * Real.sqrt (Ψ₀ - E)))
    let dom : ℝ → ℝ := Set.indicator (Set.Ioo 0 Ψ₀) (fun E => M * (Ψ₀ - E) ^ (-(1 / 2 : ℝ)))
    have h := tendsto_integral_filter_of_dominated_convergence dom (F := F) (f := limF)
      (μ := volume) (l := nhdsWithin 0 (Set.Ioi 0))
      (by
        filter_upwards [Ioo_mem_nhdsGT hΨ₀] with h hh
        refine (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr ?_
        have hcont : ContinuousOn (fun E => f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E)))
            (Set.Ioo 0 (Ψ₀ - h)) := by
          refine (hf_cont.mono (fun E hE => ⟨le_of_lt hE.1, by linarith [hE.2, hh.1]⟩)).div ?_ ?_
          · exact ((continuousOn_const.sub continuousOn_id).sqrt).add
              ((continuousOn_const.sub continuousOn_id).sqrt)
          · intro E hE
            have h1 : 0 < Real.sqrt (Ψ₀ - E) := Real.sqrt_pos.mpr (by linarith [hE.2, hh.1])
            linarith [Real.sqrt_nonneg (Ψ₀ - h - E)]
        exact hcont.aestronglyMeasurable measurableSet_Ioo)
      (by
        filter_upwards [Ioo_mem_nhdsGT hΨ₀] with h hh
        filter_upwards with E
        by_cases hE : E ∈ Set.Ioo (0 : ℝ) (Ψ₀ - h)
        · have hE0 : E ∈ Set.Ioo (0 : ℝ) Ψ₀ := ⟨hE.1, by linarith [hE.2, hh.1]⟩
          simp only [F, dom, Set.indicator_of_mem hE, Set.indicator_of_mem hE0]
          have hpos : 0 < Ψ₀ - E := sub_pos.mpr hE0.2
          have hden_pos : 0 < Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E) := by
            have := Real.sqrt_pos.mpr hpos; linarith [Real.sqrt_nonneg (Ψ₀ - h - E)]
          rw [Real.norm_of_nonneg (div_nonneg (hf_nn E (Set.Ioo_subset_Icc_self hE0)) (le_of_lt hden_pos)),
            Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
          exact div_le_div₀ hM_nn (hE_max (Set.Ioo_subset_Icc_self hE0)) (Real.sqrt_pos.mpr hpos)
            (by linarith [Real.sqrt_nonneg (Ψ₀ - h - E)])
        · simp only [F, dom, Set.indicator_of_notMem hE, norm_zero]
          by_cases hE0 : E ∈ Set.Ioo (0 : ℝ) Ψ₀
          · rw [Set.indicator_of_mem hE0]
            exact mul_nonneg hM_nn (Real.rpow_nonneg (le_of_lt (sub_pos.mpr hE0.2)) _)
          · rw [Set.indicator_of_notMem hE0])
      ((integrable_indicator_iff measurableSet_Ioo).mpr (hint_inv_sqrt.const_mul M))
      (by
        filter_upwards with E
        by_cases hE0 : E ∈ Set.Ioo (0 : ℝ) Ψ₀
        · have hpos : 0 < Ψ₀ - E := sub_pos.mpr hE0.2
          have hcont : ContinuousAt
              (fun h : ℝ => f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E))) 0 := by
            refine continuousAt_const.div ?_ ?_
            · exact continuousAt_const.add
                (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).sqrt)
            · simp only [sub_zero]
              have := Real.sqrt_pos.mpr hpos; linarith
          have ht : Tendsto (fun h : ℝ => f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - 0 - E)))) :=
            hcont.tendsto.mono_left nhdsWithin_le_nhds
          have h0 : f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - 0 - E)) =
              f₀ E / (2 * Real.sqrt (Ψ₀ - E)) := by ring_nf
          rw [h0] at ht
          simp only [limF, Set.indicator_of_mem hE0]
          refine ht.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
          have hE : E ∈ Set.Ioo (0 : ℝ) (Ψ₀ - h) := ⟨hE0.1, by linarith [hh.2]⟩
          simp [F, Set.indicator_of_mem hE]
        · simp only [limF, Set.indicator_of_notMem hE0]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with h hh
          have hnot : E ∉ Set.Ioo (0 : ℝ) (Ψ₀ - h) := fun hmem =>
            hE0 ⟨hmem.1, by linarith [hmem.2, Set.mem_Ioi.mp hh]⟩
          simp [F, Set.indicator_of_notMem hnot])
    simpa only [F, limF, integral_indicator measurableSet_Ioo] using h
  have htail_lim : Tendsto
      (fun h : ℝ => (∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq_lim : Tendsto (fun h : ℝ => M * Real.sqrt h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.sqrt_zero] at h1
      simpa using h1.const_mul M
    refine squeeze_zero_norm' ?_ hsq_lim
    filter_upwards [Ioo_mem_nhdsGT hΨ₀] with h hh
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh.1]
    have hcont_sub : ContinuousOn (fun E => Real.sqrt (Ψ₀ - E) * f₀ E) (Set.Icc (Ψ₀ - h) Ψ₀) :=
      ((continuousOn_const.sub continuousOn_id).sqrt).mul
        (hf_cont.mono (Set.Icc_subset_Icc (by linarith [hh.2]) le_rfl))
    have hle : |∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E| ≤ M * h * Real.sqrt h := by
      calc |∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E|
          = ‖∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ E in (Ψ₀ - h)..Ψ₀, ‖Real.sqrt (Ψ₀ - E) * f₀ E‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith [hh.1])
        _ ≤ ∫ _ in (Ψ₀ - h)..Ψ₀, M * Real.sqrt h := by
            refine intervalIntegral.integral_mono_on (by linarith [hh.1])
              (hcont_sub.norm.intervalIntegrable_of_Icc (by linarith [hh.1]))
              (continuous_const.intervalIntegrable _ _) (fun E hE => ?_)
            have hE_Icc : E ∈ Set.Icc 0 Ψ₀ := ⟨by linarith [hh.2, hE.1], hE.2⟩
            rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hf_nn E hE_Icc))]
            have h1 : Real.sqrt (Ψ₀ - E) ≤ Real.sqrt h := Real.sqrt_le_sqrt (by linarith [hE.1])
            have h2 : f₀ E ≤ M := hE_max hE_Icc
            have h3 : 0 ≤ f₀ E := hf_nn E hE_Icc
            nlinarith [Real.sqrt_nonneg (Ψ₀ - E), Real.sqrt_nonneg h]
        _ = M * h * Real.sqrt h := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc |∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E| / h
        ≤ (M * h * Real.sqrt h) / h := div_le_div_of_nonneg_right hle (le_of_lt hh.1)
      _ = M * Real.sqrt h := by have := ne_of_gt hh.1; field_simp
  have hcomb : Tendsto
      (fun h : ℝ => 4 * Real.pi * Real.sqrt 2 *
        ((∫ E in Set.Ioo (0 : ℝ) (Ψ₀ - h),
            f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E))) +
          (∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E) / h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds N') := by
    have hadd := (hmain_lim.add htail_lim).const_mul (4 * Real.pi * Real.sqrt 2)
    convert hadd using 2
    rw [add_zero]
    have h2 : ∫ E in Set.Ioo (0 : ℝ) Ψ₀, f₀ E / (2 * Real.sqrt (Ψ₀ - E)) =
        (1 / 2 : ℝ) * ∫ E in Set.Ioo (0 : ℝ) Ψ₀, f₀ E / Real.sqrt (Ψ₀ - E) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun E _ => ?_)
      ring
    rw [h2]
    dsimp [N']
    ring
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hΨ₀] with h hh
  have hcont1 : ContinuousOn (fun E => Real.sqrt (Ψ₀ - E) * f₀ E) (Set.Icc 0 Ψ₀) :=
    ((continuousOn_const.sub continuousOn_id).sqrt).mul hf_cont
  have hcont2 : ContinuousOn (fun E => Real.sqrt (Ψ₀ - h - E) * f₀ E) (Set.Icc 0 (Ψ₀ - h)) :=
    ((continuousOn_const.sub continuousOn_id).sqrt).mul
      (hf_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith [hh.1])))
  have hsplit : ∫ E in (0 : ℝ)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E =
      (∫ E in (0 : ℝ)..(Ψ₀ - h), Real.sqrt (Ψ₀ - E) * f₀ E) +
      (∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont1.mono (Set.Icc_subset_Icc le_rfl (by linarith [hh.1]))).intervalIntegrable_of_Icc
        (by linarith [hh.2]))
      ((hcont1.mono (Set.Icc_subset_Icc (by linarith [hh.2]) le_rfl)).intervalIntegrable_of_Icc
        (by linarith [hh.1]))).symm
  have hdiff : ((∫ E in (0 : ℝ)..(Ψ₀ - h), Real.sqrt (Ψ₀ - E) * f₀ E) -
      (∫ E in (0 : ℝ)..(Ψ₀ - h), Real.sqrt (Ψ₀ - h - E) * f₀ E)) / h =
      ∫ E in Set.Ioo (0 : ℝ) (Ψ₀ - h),
        f₀ E / (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E)) := by
    rw [← intervalIntegral.integral_sub
      ((hcont1.mono (Set.Icc_subset_Icc le_rfl (by linarith [hh.1]))).intervalIntegrable_of_Icc
        (by linarith [hh.2]))
      (hcont2.intervalIntegrable_of_Icc (by linarith [hh.2])),
      ← intervalIntegral.integral_div, intervalIntegral.integral_of_le (by linarith [hh.2]),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun E hE => ?_)
    have h1 : 0 ≤ Ψ₀ - E := by linarith [hE.2, hh.1]
    have h2 : 0 ≤ Ψ₀ - h - E := by linarith [hE.2]
    have hden : Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E) ≠ 0 := by
      have : 0 < Real.sqrt (Ψ₀ - E) := Real.sqrt_pos.mpr (by linarith [hE.2, hh.1])
      linarith [Real.sqrt_nonneg (Ψ₀ - h - E)]
    have hne : h ≠ 0 := ne_of_gt hh.1
    have hsq1 : Real.sqrt (Ψ₀ - E) ^ 2 = Ψ₀ - E := Real.sq_sqrt h1
    have hsq2 : Real.sqrt (Ψ₀ - h - E) ^ 2 = Ψ₀ - h - E := Real.sq_sqrt h2
    have hmul_diff : (Real.sqrt (Ψ₀ - E) - Real.sqrt (Ψ₀ - h - E)) *
        (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E)) = h := by
      calc (Real.sqrt (Ψ₀ - E) - Real.sqrt (Ψ₀ - h - E)) *
            (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E))
          = Real.sqrt (Ψ₀ - E) ^ 2 - Real.sqrt (Ψ₀ - h - E) ^ 2 := by ring
        _ = h := by rw [hsq1, hsq2]; ring
    field_simp
    calc f₀ E * (Real.sqrt (Ψ₀ - E) - Real.sqrt (Ψ₀ - h - E)) *
          (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E))
        = f₀ E * ((Real.sqrt (Ψ₀ - E) - Real.sqrt (Ψ₀ - h - E)) *
          (Real.sqrt (Ψ₀ - E) + Real.sqrt (Ψ₀ - h - E))) := by ring
      _ = f₀ E * h := by rw [hmul_diff]
  have hstep : (4 * Real.pi * Real.sqrt 2 *
        ((∫ E in (0 : ℝ)..(Ψ₀ - h), Real.sqrt (Ψ₀ - E) * f₀ E) +
          ∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E) -
      4 * Real.pi * Real.sqrt 2 * ∫ E in (0 : ℝ)..(Ψ₀ - h), Real.sqrt (Ψ₀ - h - E) * f₀ E) / h =
      4 * Real.pi * Real.sqrt 2 *
        (((∫ E in (0 : ℝ)..(Ψ₀ - h), Real.sqrt (Ψ₀ - E) * f₀ E) -
          ∫ E in (0 : ℝ)..(Ψ₀ - h), Real.sqrt (Ψ₀ - h - E) * f₀ E) / h +
          (∫ E in (Ψ₀ - h)..Ψ₀, Real.sqrt (Ψ₀ - E) * f₀ E) / h) := by ring
  rw [hsplit, hstep, hdiff]

private lemma t03_density_incompatibility (ν₁ ν₂ N₁ N₂ Ψ₁ Ψ₂ : ℝ → ℝ) (γ C₁ N₁' N₂' : ℝ)
    (_hγ0 : 0 < γ) (hγ2 : γ < 2) (hC₁ : 0 < C₁) (hN₁' : 0 < N₁') (_hN₂' : 0 < N₂')
    (hΨ₁ : Tendsto (fun r => (Ψ₁ 0 - Ψ₁ r) / r ^ (2 - γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds C₁))
    (hΨ₂ : Tendsto (fun r => (Ψ₂ 0 - Ψ₂ r) / r ^ (2 - γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hN₁ : Tendsto (fun h => (N₁ (Ψ₁ 0) - N₁ (Ψ₁ 0 - h)) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds N₁'))
    (hN₂ : Tendsto (fun h => (N₂ (Ψ₂ 0) - N₂ (Ψ₂ 0 - h)) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds N₂'))
    (hΨ_lt : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), Ψ₁ r < Ψ₁ 0 ∧ Ψ₂ r ≤ Ψ₂ 0)
    (hν₁ : Tendsto (fun r => (ν₁ r - N₁ (Ψ₁ r)) / r ^ (2 - γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hν₂ : Tendsto (fun r => (ν₂ r - N₂ (Ψ₂ r)) / r ^ (2 - γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h0₁ : ν₁ 0 = N₁ (Ψ₁ 0)) (h0₂ : ν₂ 0 = N₂ (Ψ₂ 0)) :
    ¬ (∀ r : ℝ, 0 ≤ r → ν₁ r = ν₂ r) := by
  have hr2γ_zero : Tendsto (fun r : ℝ => r ^ (2 - γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont := Real.continuous_rpow_const (by linarith : 0 ≤ 2 - γ)
    have h0 : (0 : ℝ) ^ (2 - γ) = 0 := Real.zero_rpow (by linarith)
    have ht : Tendsto (fun r : ℝ => r ^ (2 - γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (2 - γ))) :=
      hcont.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  -- Limit for ν₁: (ν₁ 0 - ν₁ r) / r^(2-γ) → N₁' * C₁
  have hΨ₁_diff0 : Tendsto (fun r => Ψ₁ 0 - Ψ₁ r) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hprod := hΨ₁.mul hr2γ_zero
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hr) _))
    · filter_upwards [hΨ_lt] with r hr
      exact sub_pos.mpr hr.1
  have hlim1 : Tendsto (fun r => (ν₁ 0 - ν₁ r) / r ^ (2 - γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (N₁' * C₁)) := by
    have hcomp := (hN₁.comp hΨ₁_diff0).mul hΨ₁
    have hsub := hcomp.sub hν₁
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hΨ_lt, self_mem_nhdsWithin] with r hr hr_pos
    have hd_pos : 0 < Ψ₁ 0 - Ψ₁ r := sub_pos.mpr hr.1
    have hne : Ψ₁ 0 - Ψ₁ r ≠ 0 := ne_of_gt hd_pos
    have hrne : r ^ (2 - γ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hr_pos) _)
    dsimp [Function.comp]
    rw [show Ψ₁ 0 - (Ψ₁ 0 - Ψ₁ r) = Ψ₁ r by ring, h0₁]
    field_simp
    ring
  -- Limit for ν₂: (ν₂ 0 - ν₂ r) / r^(2-γ) → 0
  have hΨ₂_diff0 : Tendsto (fun r => Ψ₂ 0 - Ψ₂ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hprod := hΨ₂.mul hr2γ_zero
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hr) _))
  have hN₂_ev : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      |(N₂ (Ψ₂ 0) - N₂ (Ψ₂ 0 - h)) / h| ≤ |N₂'| + 1 := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hN₂ 1 zero_lt_one
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
    have hclose := hδ hh.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]; exact hh.2)
    rw [Real.dist_eq] at hclose
    have := abs_sub_abs_le_abs_sub ((N₂ (Ψ₂ 0) - N₂ (Ψ₂ 0 - h)) / h) N₂'
    linarith
  have hlim2_main : Tendsto (fun r => (N₂ (Ψ₂ 0) - N₂ (Ψ₂ r)) / r ^ (2 - γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hN₂ 1 zero_lt_one
    have hdom : Tendsto (fun r => (|N₂'| + 1) * ((Ψ₂ 0 - Ψ₂ r) / r ^ (2 - γ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hΨ₂.const_mul (|N₂'| + 1)
    have hΨ₂_small : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), |Ψ₂ 0 - Ψ₂ r| < δ := by
      have := hΨ₂_diff0.eventually (Metric.ball_mem_nhds 0 hδ_pos)
      filter_upwards [this] with r hr
      simpa [Metric.mem_ball, Real.dist_eq] using hr
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hΨ_lt, hΨ₂_small, self_mem_nhdsWithin] with r hr hsm hr_pos
    rw [Real.norm_eq_abs]
    have hrpow_pos : 0 < r ^ (2 - γ) := Real.rpow_pos_of_pos (Set.mem_Ioi.mp hr_pos) _
    rcases eq_or_lt_of_le hr.2 with heq | hlt
    · rw [heq, sub_self, zero_div, abs_zero, sub_self, zero_div, mul_zero]
    · have hd_pos : 0 < Ψ₂ 0 - Ψ₂ r := sub_pos.mpr hlt
      have hclose := hδ hd_pos (by simpa [Real.dist_eq, abs_of_pos hd_pos] using hsm)
      rw [Real.dist_eq] at hclose
      have hquot : |(N₂ (Ψ₂ 0) - N₂ (Ψ₂ r)) / (Ψ₂ 0 - Ψ₂ r)| ≤ |N₂'| + 1 := by
        have hrew : Ψ₂ 0 - (Ψ₂ 0 - Ψ₂ r) = Ψ₂ r := by ring
        rw [hrew] at hclose
        have := abs_sub_abs_le_abs_sub ((N₂ (Ψ₂ 0) - N₂ (Ψ₂ r)) / (Ψ₂ 0 - Ψ₂ r)) N₂'
        linarith
      have hrew : (N₂ (Ψ₂ 0) - N₂ (Ψ₂ r)) / r ^ (2 - γ) =
          ((N₂ (Ψ₂ 0) - N₂ (Ψ₂ r)) / (Ψ₂ 0 - Ψ₂ r)) * ((Ψ₂ 0 - Ψ₂ r) / r ^ (2 - γ)) := by
        have := ne_of_gt hd_pos; field_simp
      rw [hrew, abs_mul, abs_of_pos (div_pos hd_pos hrpow_pos)]
      exact mul_le_mul_of_nonneg_right hquot (le_of_lt (div_pos hd_pos hrpow_pos))
  have hlim2 : Tendsto (fun r => (ν₂ 0 - ν₂ r) / r ^ (2 - γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsub := hlim2_main.sub hν₂
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards with r
    rw [h0₂]
    ring
  intro heq
  have hsame : Tendsto (fun r => (ν₁ 0 - ν₁ r) / r ^ (2 - γ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hlim2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [heq 0 le_rfl, heq r (le_of_lt (Set.mem_Ioi.mp hr))]
  have hzero : N₁' * C₁ = 0 := tendsto_nhds_unique hlim1 hsame
  linarith [mul_pos hN₁' hC₁]

private lemma t03_abel_inner_pi (x r : ℝ) (hx : 0 < x) (hxr : x < r) :
    ∫ p in Set.Ioo x r,
      2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)) = Real.pi := by
  have hD : 0 < r ^ 2 - x ^ 2 := by nlinarith
  let F : ℝ → ℝ := fun p => 2 * Real.arcsin (Real.sqrt ((p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2)))
  have hF_deriv : ∀ p ∈ Set.Ioo x r,
      HasDerivAt F (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) p := by
    intro p hp
    have hpx : 0 < p ^ 2 - x ^ 2 := by nlinarith [hx, hp.1]
    have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hx, hp.1, hp.2]
    have hq_pos : 0 < (p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2) := div_pos hpx hD
    have hq_lt1 : (p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2) < 1 := (div_lt_one hD).mpr (by nlinarith [hp.2])
    have hd1 : HasDerivAt (fun s => (s ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2)) (2 * p / (r ^ 2 - x ^ 2)) p := by
      have := ((hasDerivAt_pow 2 p).sub_const (x ^ 2)).div_const (r ^ 2 - x ^ 2)
      simpa using this
    have hd2 := hd1.sqrt (ne_of_gt hq_pos)
    have hne_neg1 : Real.sqrt ((p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2)) ≠ -1 := by
      linarith [Real.sqrt_nonneg ((p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2))]
    have hne_pos1 : Real.sqrt ((p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2)) ≠ 1 := by
      have : Real.sqrt ((p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2)) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (le_of_lt hq_pos) hq_lt1
      rw [Real.sqrt_one] at this; exact ne_of_lt this
    have hd3 := ((Real.hasDerivAt_arcsin hne_neg1 hne_pos1).comp p hd2).const_mul 2
    have hfun : (fun y => 2 * (Real.arcsin ∘ fun y => Real.sqrt ((y ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2))) y) = F := rfl
    rw [hfun] at hd3
    convert hd3 using 1
    have h1 : 1 - (Real.sqrt ((p ^ 2 - x ^ 2) / (r ^ 2 - x ^ 2))) ^ 2 =
        (r ^ 2 - p ^ 2) / (r ^ 2 - x ^ 2) := by
      rw [Real.sq_sqrt (le_of_lt hq_pos)]; field_simp; ring
    rw [h1, Real.sqrt_div (le_of_lt hrp), Real.sqrt_div (le_of_lt hpx)]
    have hsqD : Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt (le_of_lt hD)
    have hne1 : Real.sqrt (p ^ 2 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpx)
    have hne2 : Real.sqrt (r ^ 2 - p ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrp)
    have hneD : Real.sqrt (r ^ 2 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
    have hDne : r ^ 2 - x ^ 2 ≠ 0 := ne_of_gt hD
    field_simp
    rw [hsqD]
  have hnn : ∀ p ∈ Set.Ioo x r,
      0 ≤ 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)) := by
    intro p hp
    have hp0 : 0 ≤ p := le_of_lt (lt_trans hx hp.1)
    positivity
  have hF_left : Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds 0) := by
    have hcont : Continuous F := by dsimp [F]; fun_prop
    have h0 : F x = 0 := by simp [F]
    have ht : Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x)) :=
      hcont.continuousAt (x := x) |>.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hF_right : Tendsto F (nhdsWithin r (Set.Iio r)) (nhds Real.pi) := by
    have hcont : Continuous F := by dsimp [F]; fun_prop
    have h1 : F r = Real.pi := by
      dsimp [F]
      rw [div_self (ne_of_gt hD), Real.sqrt_one, Real.arcsin_one]
      ring
    have ht : Tendsto F (nhdsWithin r (Set.Iio r)) (nhds (F r)) :=
      hcont.continuousAt (x := r) |>.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h1] at ht
  -- Use integral_Ioo_of_hasDerivAt_of_nonneg or explicit subinterval [x+ε, r-ε]
  have hsub : ∀ a b : ℝ, x < a → a ≤ b → b < r →
      ∫ p in a..b, 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)) = F b - F a := by
    intro a b hxa hab hbr
    have hcont : ContinuousOn
        (fun p => 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro p hp
      have hpx : 0 < p ^ 2 - x ^ 2 := by nlinarith [hx, hxa, hp.1]
      have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hx, hxa, hp.1, hp.2, hbr]
      exact ((continuousAt_const.mul continuousAt_id).div
        (((continuousAt_id.pow 2).sub continuousAt_const).sqrt.mul
          ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
        (ne_of_gt (mul_pos (Real.sqrt_pos.mpr hpx) (Real.sqrt_pos.mpr hrp)))).continuousWithinAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p hp => ?_) hcont.intervalIntegrable
    rw [Set.uIcc_of_le hab] at hp
    exact hF_deriv p ⟨lt_of_lt_of_le hxa hp.1, lt_of_le_of_lt hp.2 hbr⟩
  -- Prove integrability on Ioo x r via lintegral / direct bound:
  -- 2p / (√(p²-x²) √(r²-p²)) ≤ C (p - x)^(-1/2) on (x, m] and ≤ C (r - p)^(-1/2) on [m, r)
  let mid : ℝ := (x + r) / 2
  have hxm : x < mid := by dsimp [mid]; linarith
  have hmr : mid < r := by dsimp [mid]; linarith
  have hint_left : IntegrableOn
      (fun p => 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) (Set.Ioo x mid) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 (mid - x)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hshift : IntegrableOn (fun p : ℝ => (p - x) ^ (-(1 / 2 : ℝ))) (Set.Ioo x mid) := by
      have hi := ((integrable_indicator_iff measurableSet_Ioo).mpr h1).comp_sub_right x
      have h2 : Integrable (Set.indicator (Set.Ioo x mid) (fun p : ℝ => (p - x) ^ (-(1 / 2 : ℝ)))) := by
        refine hi.congr (Filter.Eventually.of_forall (fun p => ?_))
        by_cases hp : p ∈ Set.Ioo x mid
        · have hm : p - x ∈ Set.Ioo (0 : ℝ) (mid - x) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
          simp [Set.indicator_of_mem hp, Set.indicator_of_mem hm]
        · have hn : p - x ∉ Set.Ioo (0 : ℝ) (mid - x) := fun h => hp ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hn]
      exact (integrable_indicator_iff measurableSet_Ioo).mp h2
    let C : ℝ := 2 * r / (Real.sqrt x * Real.sqrt (r ^ 2 - mid ^ 2))
    refine (hshift.const_mul C).mono' ?_ ?_
    · exact ((continuousOn_const.mul continuousOn_id).div
        (((continuousOn_id.pow 2).sub continuousOn_const).sqrt.mul
          ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt))
        (fun p hp => by
          have hpx : 0 < p ^ 2 - x ^ 2 := by nlinarith [hx, hp.1]
          have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hx, hp.1, hp.2, hmr]
          exact ne_of_gt (mul_pos (Real.sqrt_pos.mpr hpx) (Real.sqrt_pos.mpr hrp)))).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      have hp_pos : 0 < p := lt_trans hx hp.1
      have hpx : 0 < p - x := sub_pos.mpr hp.1
      have hrm : 0 < r ^ 2 - mid ^ 2 := by nlinarith [hx, hxm, hmr]
      have hfac : Real.sqrt (p ^ 2 - x ^ 2) = Real.sqrt (p + x) * Real.sqrt (p - x) := by
        rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
      rw [Real.norm_of_nonneg (hnn p ⟨hp.1, lt_trans hp.2 hmr⟩), hfac,
        Real.rpow_neg (le_of_lt hpx), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      dsimp [C]
      rw [div_div]
      have hr0 : 0 ≤ 2 * r := by linarith
      refine div_le_div₀ hr0 (by linarith [hp.2, hmr])
        (mul_pos (mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hrm)) (Real.sqrt_pos.mpr hpx)) ?_
      have h1 : Real.sqrt x ≤ Real.sqrt (p + x) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (r ^ 2 - mid ^ 2) ≤ Real.sqrt (r ^ 2 - p ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hp.1, hp.2, hx])
      have h3 : Real.sqrt x * Real.sqrt (r ^ 2 - mid ^ 2) ≤
          Real.sqrt (p + x) * Real.sqrt (r ^ 2 - p ^ 2) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hrew : Real.sqrt (p + x) * Real.sqrt (p - x) * Real.sqrt (r ^ 2 - p ^ 2) =
          (Real.sqrt (p + x) * Real.sqrt (r ^ 2 - p ^ 2)) * Real.sqrt (p - x) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hint_right : IntegrableOn
      (fun p => 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) (Set.Ico mid r) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 (r - mid)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hshift : IntegrableOn (fun p : ℝ => (r - p) ^ (-(1 / 2 : ℝ))) (Set.Ico mid r) := by
      have hi := ((integrable_indicator_iff measurableSet_Ioc).mpr h1).comp_sub_left r
      have h2 : Integrable (Set.indicator (Set.Ico mid r) (fun p : ℝ => (r - p) ^ (-(1 / 2 : ℝ)))) := by
        refine hi.congr (Filter.Eventually.of_forall (fun p => ?_))
        by_cases hp : p ∈ Set.Ico mid r
        · have hm : r - p ∈ Set.Ioc (0 : ℝ) (r - mid) := ⟨by linarith [hp.2], by linarith [hp.1]⟩
          simp [Set.indicator_of_mem hp, Set.indicator_of_mem hm]
        · have hn : r - p ∉ Set.Ioc (0 : ℝ) (r - mid) := fun h => hp ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hn]
      exact (integrable_indicator_iff measurableSet_Ico).mp h2
    let C : ℝ := 2 * r / (Real.sqrt (mid ^ 2 - x ^ 2) * Real.sqrt r)
    refine (hshift.const_mul C).mono' ?_ ?_
    · exact ((continuousOn_const.mul continuousOn_id).div
        (((continuousOn_id.pow 2).sub continuousOn_const).sqrt.mul
          ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt))
        (fun p hp => by
          have hpx : 0 < p ^ 2 - x ^ 2 := by nlinarith [hx, hxm, hp.1]
          have hrp : 0 < r ^ 2 - p ^ 2 := by nlinarith [hx, hxm, hp.1, hp.2]
          exact ne_of_gt (mul_pos (Real.sqrt_pos.mpr hpx) (Real.sqrt_pos.mpr hrp)))).aestronglyMeasurable
        measurableSet_Ico
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with p hp
      have hp_pos : 0 < p := lt_of_lt_of_le (lt_trans hx hxm) hp.1
      have hrp : 0 < r - p := sub_pos.mpr hp.2
      have hmx : 0 < mid ^ 2 - x ^ 2 := by nlinarith [hx, hxm]
      have hfac : Real.sqrt (r ^ 2 - p ^ 2) = Real.sqrt (r + p) * Real.sqrt (r - p) := by
        rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
      rw [Real.norm_of_nonneg (hnn p ⟨lt_of_lt_of_le hxm hp.1, hp.2⟩), hfac,
        Real.rpow_neg (le_of_lt hrp), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      dsimp [C]
      rw [div_div]
      have hr0 : 0 ≤ 2 * r := by linarith
      refine div_le_div₀ hr0 (by linarith [hp.2])
        (mul_pos (mul_pos (Real.sqrt_pos.mpr hmx) (Real.sqrt_pos.mpr (lt_trans hx hxr)))
          (Real.sqrt_pos.mpr hrp)) ?_
      have h1 : Real.sqrt (mid ^ 2 - x ^ 2) ≤ Real.sqrt (p ^ 2 - x ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hp.1, hx, hxm])
      have h2 : Real.sqrt r ≤ Real.sqrt (r + p) := Real.sqrt_le_sqrt (by linarith)
      have h3 : Real.sqrt (mid ^ 2 - x ^ 2) * Real.sqrt r ≤
          Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r + p) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hrew : Real.sqrt (p ^ 2 - x ^ 2) * (Real.sqrt (r + p) * Real.sqrt (r - p)) =
          (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r + p)) * Real.sqrt (r - p) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hint_all : IntegrableOn
      (fun p => 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) (Set.Ioo x r) := by
    have hunion : Set.Ioo x r = Set.Ioo x mid ∪ Set.Ico mid r := (Set.Ioo_union_Ico_eq_Ioo hxm (le_of_lt hmr)).symm
    rw [hunion]
    exact hint_left.union hint_right
  -- Evaluate via DCT on [x + ε, r - ε] as ε → 0⁺
  let δ₀ : ℝ := (r - x) / 3
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  let g : ℝ → ℝ := fun p => 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))
  have htend1 : Tendsto (fun ε : ℝ => ∫ p in (x + ε)..(r - ε), g p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ p in Set.Ioo x r, g p)) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (Set.indicator (Set.Ioo x r) g)
      (F := fun ε p => Set.indicator (Set.Ioo (x + ε) (r - ε)) g p)
      (f := Set.indicator (Set.Ioo x r) g)
      (μ := volume) (l := nhdsWithin 0 (Set.Ioi 0))
      (by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
        exact ((integrable_indicator_iff measurableSet_Ioo).mpr
          (hint_all.mono_set (Set.Ioo_subset_Ioo (by linarith [hε.1]) (by linarith [hε.1])))).aestronglyMeasurable)
      (by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
        filter_upwards with p
        by_cases hp : p ∈ Set.Ioo (x + ε) (r - ε)
        · have hp0 : p ∈ Set.Ioo x r := ⟨by linarith [hp.1, hε.1], by linarith [hp.2, hε.1]⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp0, Real.norm_of_nonneg (hnn p hp0)]
        · simp only [Set.indicator_of_notMem hp, norm_zero]
          by_cases hp0 : p ∈ Set.Ioo x r
          · rw [Set.indicator_of_mem hp0]; exact hnn p hp0
          · rw [Set.indicator_of_notMem hp0])
      ((integrable_indicator_iff measurableSet_Ioo).mpr hint_all)
      (by
        filter_upwards with p
        by_cases hp0 : p ∈ Set.Ioo x r
        · refine tendsto_const_nhds.congr' ?_
          have hm : 0 < min (p - x) (r - p) := lt_min (sub_pos.mpr hp0.1) (sub_pos.mpr hp0.2)
          filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
          have hp : p ∈ Set.Ioo (x + ε) (r - ε) :=
            ⟨by linarith [lt_of_lt_of_le hε.2 (min_le_left _ _)],
             by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]⟩
          simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp0]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hnot : p ∉ Set.Ioo (x + ε) (r - ε) := fun h =>
            hp0 ⟨by linarith [h.1, Set.mem_Ioi.mp hε], by linarith [h.2, Set.mem_Ioi.mp hε]⟩
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp0])
    have h2 : Tendsto (fun ε : ℝ => ∫ p in Set.Ioo (x + ε) (r - ε), g p)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ p in Set.Ioo x r, g p)) := by
      simpa only [integral_indicator measurableSet_Ioo] using h
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    rw [intervalIntegral.integral_of_le (by dsimp [δ₀] at hε; linarith [hε.1, hε.2]),
      integral_Ioc_eq_integral_Ioo]
  have htend2 : Tendsto (fun ε : ℝ => ∫ p in (x + ε)..(r - ε), g p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
    have hL : Tendsto (fun ε : ℝ => F (x + ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine hF_left.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun ε : ℝ => x + ε) := continuous_const.add continuous_id
        have ht : Tendsto (fun ε : ℝ => x + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (x + 0)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [add_zero] at ht
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact lt_add_of_pos_right x (Set.mem_Ioi.mp hε)
    have hR : Tendsto (fun ε : ℝ => F (r - ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
      refine hF_right.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun ε : ℝ => r - ε) := continuous_const.sub continuous_id
        have ht : Tendsto (fun ε : ℝ => r - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (r - 0)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [sub_zero] at ht
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact sub_lt_self r (Set.mem_Ioi.mp hε)
    have hdiff := hR.sub hL
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    exact (hsub (x + ε) (r - ε) (by linarith [hε.1]) (by dsimp [δ₀] at hε; linarith [hε.1, hε.2])
      (by linarith [hε.1])).symm
  exact tendsto_nhds_unique htend1 htend2

private lemma t03_abel_injectivity (ν₁ ν₂ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h1_cont : ContinuousOn ν₁ (Set.Ici 0)) (h2_cont : ContinuousOn ν₂ (Set.Ici 0))
    (hdecay : ∀ r : ℝ, 0 ≤ r → |ν₁ r| ≤ C / (1 + r) ^ 3 ∧ |ν₂ r| ≤ C / (1 + r) ^ 3)
    (habel : ∀ p : ℝ, 0 < p → abelOp ν₁ p = abelOp ν₂ p) :
    ∀ r : ℝ, 0 ≤ r → ν₁ r = ν₂ r := by
  let f : ℝ → ℝ := fun r => ν₁ r - ν₂ r
  have hf_cont : ContinuousOn f (Set.Ici 0) := h1_cont.sub h2_cont
  have hf_bd : ∀ r : ℝ, 0 ≤ r → |f r| ≤ 2 * C / (1 + r) ^ 3 := by
    intro r hr
    calc |ν₁ r - ν₂ r| ≤ |ν₁ r| + |ν₂ r| := abs_sub _ _
      _ ≤ C / (1 + r) ^ 3 + C / (1 + r) ^ 3 := add_le_add (hdecay r hr).1 (hdecay r hr).2
      _ = 2 * C / (1 + r) ^ 3 := by ring
  -- First prove abelOp f p = 0 for all p > 0
  have hint_abel : ∀ (ν : ℝ → ℝ) (p : ℝ), 0 < p → ContinuousOn ν (Set.Ici 0) →
      (∀ r : ℝ, 0 ≤ r → |ν r| ≤ C / (1 + r) ^ 3) →
      IntegrableOn (fun r => r * ν r / Real.sqrt (r ^ 2 - p ^ 2)) (Set.Ioi p) := by
    intro ν p hp hν_cont hν_bd
    -- Split (p, ∞) into (p, p + 1] and (p + 1, ∞)
    have hsplit : Set.Ioi p = Set.Ioc p (p + 1) ∪ Set.Ioi (p + 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith : p ≤ p + 1)).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      have hshift : IntegrableOn (fun r : ℝ => (r - p) ^ (-(1 / 2 : ℝ))) (Set.Ioc p (p + 1)) := by
        have hi := ((integrable_indicator_iff measurableSet_Ioc).mpr h1).comp_sub_right p
        have h2 : Integrable (Set.indicator (Set.Ioc p (p + 1)) (fun r : ℝ => (r - p) ^ (-(1 / 2 : ℝ)))) := by
          refine hi.congr (Filter.Eventually.of_forall (fun r => ?_))
          by_cases hr : r ∈ Set.Ioc p (p + 1)
          · have hm : r - p ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
            simp [Set.indicator_of_mem hr, Set.indicator_of_mem hm]
          · have hn : r - p ∉ Set.Ioc (0 : ℝ) 1 := fun h => hr ⟨by linarith [h.1], by linarith [h.2]⟩
            simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hn]
        exact (integrable_indicator_iff measurableSet_Ioc).mp h2
      let M : ℝ := (p + 1) * C / Real.sqrt p
      refine (hshift.const_mul M).mono' ?_ ?_
      · exact ((continuousOn_id.mul (hν_cont.mono (fun r hr => le_of_lt (lt_trans hp hr.1)))).div
          (((continuousOn_id.pow 2).sub continuousOn_const).sqrt)
          (fun r hr => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < r ^ 2 - p ^ 2; nlinarith [hp, hr.1])))).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr0 : 0 ≤ r := le_of_lt (lt_trans hp hr.1)
        have hrp : 0 < r - p := sub_pos.mpr hr.1
        have hfac : Real.sqrt (r ^ 2 - p ^ 2) = Real.sqrt (r + p) * Real.sqrt (r - p) := by
          rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (Real.sqrt_nonneg _),
          hfac, Real.rpow_neg (le_of_lt hrp), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
        dsimp [M]; rw [div_div]
        have hνC : |ν r| ≤ C := by
          have h1 : (1 : ℝ) ≤ (1 + r) ^ 3 := one_le_pow₀ (by linarith)
          exact le_trans (hν_bd r hr0) (div_le_self hC h1)
        have hnum : r * |ν r| ≤ (p + 1) * C := mul_le_mul hr.2 hνC (abs_nonneg _) (by positivity)
        have hden : Real.sqrt p * Real.sqrt (r - p) ≤ Real.sqrt (r + p) * Real.sqrt (r - p) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
        exact div_le_div₀ (by positivity) hnum (mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hrp)) hden
    · -- On (p + 1, ∞): √(r² - p²) ≥ √(r - p) * √(r + p) ≥ √1 * √r = √r, so r |ν r| / √(r²-p²) ≤ C / r^(3/2)
      have hdom : IntegrableOn (fun r : ℝ => C * r ^ (-(3 / 2 : ℝ))) (Set.Ioi (p + 1)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul C
      refine hdom.mono' ?_ ?_
      · exact ((continuousOn_id.mul (hν_cont.mono (fun r hr =>
            Set.mem_Ici.mpr (by linarith [hp, Set.mem_Ioi.mp hr])))).div
          (((continuousOn_id.pow 2).sub continuousOn_const).sqrt)
          (fun r hr => ne_of_gt (Real.sqrt_pos.mpr (by
            change 0 < r ^ 2 - p ^ 2; nlinarith [hp, Set.mem_Ioi.mp hr])))).aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr_gt : p + 1 < r := Set.mem_Ioi.mp hr
        have hr_pos : 0 < r := by linarith
        have hrp_ge : Real.sqrt r ≤ Real.sqrt (r ^ 2 - p ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hbd1 : r * |ν r| ≤ C / r ^ 2 := by
          have h1 : |ν r| ≤ C / r ^ 3 := le_trans (hν_bd r (le_of_lt hr_pos))
            (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ (le_of_lt hr_pos) (by linarith) 3))
          calc r * |ν r| ≤ r * (C / r ^ 3) := mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
            _ = C / r ^ 2 := by have := ne_of_gt hr_pos; field_simp
        have hdom_bd : C / r ^ 2 / Real.sqrt r ≤ C * r ^ (-(3 / 2 : ℝ)) := by
          have hr1 : 1 ≤ r := by linarith
          have hpow : r ^ (3 / 2 : ℝ) ≤ r ^ 2 * Real.sqrt r := by
            rw [Real.sqrt_eq_rpow, show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hr_pos]
            exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
          rw [div_div, Real.rpow_neg (le_of_lt hr_pos), ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hr_pos _) hpow
        calc r * |ν r| / Real.sqrt (r ^ 2 - p ^ 2)
            ≤ (C / r ^ 2) / Real.sqrt r :=
              div_le_div₀ (by positivity) hbd1 (Real.sqrt_pos.mpr hr_pos) hrp_ge
          _ ≤ C * r ^ (-(3 / 2 : ℝ)) := hdom_bd
  have habel_f : ∀ p : ℝ, 0 < p → abelOp f p = 0 := by
    intro p hp
    have h1 := hint_abel ν₁ p hp h1_cont (fun r hr => (hdecay r hr).1)
    have h2 := hint_abel ν₂ p hp h2_cont (fun r hr => (hdecay r hr).2)
    have hsub : ∀ r : ℝ, r * f r / Real.sqrt (r ^ 2 - p ^ 2) =
        r * ν₁ r / Real.sqrt (r ^ 2 - p ^ 2) - r * ν₂ r / Real.sqrt (r ^ 2 - p ^ 2) := by
      intro r; dsimp [f]; ring
    have heq := habel p hp
    dsimp [abelOp] at heq ⊢
    simp_rw [hsub]
    rw [integral_sub h1 h2]
    linarith
  -- For any x > 0, integrate (p / √(p² - x²)) * abelOp f p over p ∈ (x, ∞) and swap by Fubini!
  have hG_zero : ∀ x : ℝ, 0 < x → ∫ r in Set.Ioi x, r * f r = 0 := by
    intro x hx
    let K : ℝ × ℝ → ℝ := fun q =>
      if q.1 < q.2 then
        (2 * q.1 / (Real.sqrt (q.1 ^ 2 - x ^ 2) * Real.sqrt (q.2 ^ 2 - q.1 ^ 2))) * (q.2 * f q.2)
      else 0
    have hK_meas : AEStronglyMeasurable K
        ((volume.restrict (Set.Ioi x)).prod (volume.restrict (Set.Ioi x))) := by
      have hopen : IsOpen {q : ℝ × ℝ | x < q.1 ∧ q.1 < q.2} :=
        (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
      have hcont : ContinuousOn (fun q : ℝ × ℝ =>
          (2 * q.1 / (Real.sqrt (q.1 ^ 2 - x ^ 2) * Real.sqrt (q.2 ^ 2 - q.1 ^ 2))) * (q.2 * f q.2))
          {q : ℝ × ℝ | x < q.1 ∧ q.1 < q.2} := by
        intro q hq
        have hq2_pos : 0 < q.2 := lt_trans (lt_trans hx hq.1) hq.2
        have hpx : 0 < q.1 ^ 2 - x ^ 2 := by nlinarith [hx, hq.1]
        have hrp : 0 < q.2 ^ 2 - q.1 ^ 2 := by nlinarith [hx, hq.1, hq.2]
        have hf_at : ContinuousAt (fun z : ℝ × ℝ => f z.2) q :=
          (hf_cont.continuousAt (Ici_mem_nhds hq2_pos)).comp continuous_snd.continuousAt
        have hden : ContinuousAt (fun z : ℝ × ℝ =>
            Real.sqrt (z.1 ^ 2 - x ^ 2) * Real.sqrt (z.2 ^ 2 - z.1 ^ 2)) q := by fun_prop
        exact (((continuousAt_const.mul continuous_fst.continuousAt).div hden
          (ne_of_gt (mul_pos (Real.sqrt_pos.mpr hpx) (Real.sqrt_pos.mpr hrp)))).mul
          (continuous_snd.continuousAt.mul hf_at)).continuousWithinAt
      have hind : AEStronglyMeasurable
          (Set.indicator {q : ℝ × ℝ | x < q.1 ∧ q.1 < q.2}
            (fun q : ℝ × ℝ =>
              (2 * q.1 / (Real.sqrt (q.1 ^ 2 - x ^ 2) * Real.sqrt (q.2 ^ 2 - q.1 ^ 2))) * (q.2 * f q.2)))
          ((volume.restrict (Set.Ioi x)).prod (volume.restrict (Set.Ioi x))) :=
        (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
          (hcont.aestronglyMeasurable hopen.measurableSet)
      refine hind.congr ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with q hq
      by_cases hlt : q.1 < q.2
      · have hmem : q ∈ {q : ℝ × ℝ | x < q.1 ∧ q.1 < q.2} := ⟨hq.1, hlt⟩
        simp [Set.indicator_of_mem hmem, K, hlt]
      · have hnot : q ∉ {q : ℝ × ℝ | x < q.1 ∧ q.1 < q.2} := fun h => hlt h.2
        simp [K, hlt]
    have hpi_int : ∀ r : ℝ, x < r →
        IntegrableOn (fun p => 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)))
          (Set.Ioo x r) := by
      intro r hxr
      have hval := t03_abel_inner_pi x r hx hxr
      by_contra hnot
      rw [integral_undef hnot] at hval
      linarith [Real.pi_pos]
    have hK_dom_pt : ∀ r : ℝ, x < r → ∀ p : ℝ, x < p →
        ‖K (p, r)‖ ≤ Set.indicator (Set.Ioo x r)
          (fun p => (r * |f r|) *
            (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)))) p := by
      intro r hxr p hxp
      by_cases hlt : p < r
      · have hmem : p ∈ Set.Ioo x r := ⟨hxp, hlt⟩
        rw [Set.indicator_of_mem hmem]
        simp only [K, hlt, ↓reduceIte, Real.norm_eq_abs]
        have hr0 : 0 ≤ r := le_of_lt (lt_trans hx hxr)
        have hp0 : 0 ≤ p := le_of_lt (lt_trans hx hxp)
        have hfac_nn : 0 ≤ 2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)) := by
          positivity
        rw [abs_mul, abs_mul, abs_of_nonneg hfac_nn, abs_of_nonneg hr0, mul_comm]
      · rw [Set.indicator_of_notMem (fun h => hlt h.2)]
        simp [K, hlt]
    have hK_int : Integrable K
        ((volume.restrict (Set.Ioi x)).prod (volume.restrict (Set.Ioi x))) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, hK_meas.prodMk_right] with r hr hKr
        have hdom : Integrable (Set.indicator (Set.Ioo x r)
            (fun p => (r * |f r|) *
              (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)))))
            (volume.restrict (Set.Ioi x)) :=
          ((integrable_indicator_iff measurableSet_Ioo).mpr
            ((hpi_int r hr).const_mul (r * |f r|))).restrict
        refine hdom.mono' hKr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
        exact hK_dom_pt r hr p hp
      · have hdom_r : IntegrableOn (fun r : ℝ => (2 * Real.pi * C) * r ^ (-(2 : ℝ))) (Set.Ioi x) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) hx).const_mul (2 * Real.pi * C)
        refine hdom_r.mono' ?_ ?_
        · exact MeasureTheory.AEStronglyMeasurable.integral_prod_right'
            (hK_meas.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi, hK_meas.prodMk_right] with r hr hKr
          have hr_pos : 0 < r := lt_trans hx hr
          rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
          have hdom : Integrable (Set.indicator (Set.Ioo x r)
              (fun p => (r * |f r|) *
                (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)))))
              (volume.restrict (Set.Ioi x)) :=
            ((integrable_indicator_iff measurableSet_Ioo).mpr
              ((hpi_int r hr).const_mul (r * |f r|))).restrict
          have hle : ∫ p in Set.Ioi x, ‖K (p, r)‖ ≤
              ∫ p in Set.Ioo x r, (r * |f r|) *
                (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) := by
            have hind_eq : ∫ p in Set.Ioi x, Set.indicator (Set.Ioo x r)
                (fun p => (r * |f r|) *
                  (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2)))) p =
                ∫ p in Set.Ioo x r, (r * |f r|) *
                  (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) := by
              rw [← integral_indicator measurableSet_Ioo]
              refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)
              exact Set.indicator_of_notMem (fun h => hp h.1) _
            rw [← hind_eq]
            refine integral_mono_ae ?_ hdom ?_
            · refine hdom.mono' hKr.norm ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
              rw [norm_norm]
              exact hK_dom_pt r hr p hp
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
              exact hK_dom_pt r hr p hp
          calc ∫ p in Set.Ioi x, ‖K (p, r)‖
              ≤ ∫ p in Set.Ioo x r, (r * |f r|) *
                  (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) := hle
            _ = (r * |f r|) * Real.pi := by
                rw [integral_const_mul, t03_abel_inner_pi x r hx hr]
            _ ≤ (r * (2 * C / r ^ 3)) * Real.pi := by
                have hf1 : |f r| ≤ 2 * C / r ^ 3 := le_trans (hf_bd r (le_of_lt hr_pos))
                  (div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_left₀ (le_of_lt hr_pos) (by linarith) 3))
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf1 (le_of_lt hr_pos))
                  (le_of_lt Real.pi_pos)
            _ = (2 * Real.pi * C) * r ^ (-(2 : ℝ)) := by
                rw [Real.rpow_neg (le_of_lt hr_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
                have := ne_of_gt hr_pos
                field_simp
    have hlhs0 : ∫ p in Set.Ioi x, ∫ r in Set.Ioi x, K (p, r) = 0 := by
      have hinner : ∀ p ∈ Set.Ioi x, ∫ r in Set.Ioi x, K (p, r) = 0 := by
        intro p hp
        have hp_pos : 0 < p := lt_trans hx hp
        have hsub : Set.Ioi p ⊆ Set.Ioi x := fun r hr => lt_trans hp hr
        have hset_r : ∫ r in Set.Ioi x, K (p, r) = ∫ r in Set.Ioi p, K (p, r) := by
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet hsub ?_
          filter_upwards with r hr
          have hnot : ¬ (p < r) := hr.2
          simp [K, hnot]
        rw [hset_r]
        have hfac : ∀ r ∈ Set.Ioi p,
            K (p, r) = (p / Real.sqrt (p ^ 2 - x ^ 2)) * (2 * (r * f r / Real.sqrt (r ^ 2 - p ^ 2))) := by
          intro r hr
          simp only [K, Set.mem_Ioi.mp hr, ↓reduceIte]
          ring
        rw [setIntegral_congr_fun measurableSet_Ioi hfac, integral_const_mul, integral_const_mul]
        have h0 := habel_f p hp_pos
        dsimp [abelOp] at h0
        rw [h0, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner]
      simp
    have hrhs_pi : ∫ r in Set.Ioi x, ∫ p in Set.Ioi x, K (p, r) =
        Real.pi * ∫ r in Set.Ioi x, r * f r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hset_p : ∫ p in Set.Ioi x, K (p, r) = ∫ p in Set.Ioo x r, K (p, r) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          (fun p hp => hp.1) ?_
        filter_upwards with p hp
        have hnot : ¬ (p < r) := fun h => hp.2 ⟨hp.1, h⟩
        simp [K, hnot]
      rw [hset_p]
      have hsplit : ∀ p ∈ Set.Ioo x r,
          K (p, r) = (r * f r) * (2 * p / (Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (r ^ 2 - p ^ 2))) := by
        intro p hp
        simp only [K, hp.2, ↓reduceIte]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_const_mul,
        t03_abel_inner_pi x r hx hr]
      ring
    have hswap := integral_integral_swap (f := fun p r => K (p, r)) hK_int
    rw [hlhs0, hrhs_pi] at hswap
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    exact (mul_eq_zero.mp hswap.symm).resolve_left hpi_ne
  -- Differentiate ∫_x^∞ r f(r) dr = 0 at any x > 0 to get x f(x) = 0
  have hf_pos_zero : ∀ x : ℝ, 0 < x → f x = 0 := by
    intro x hx
    have hint_rf : IntegrableOn (fun r => r * f r) (Set.Ioi (x / 2)) := by
      have hdom : IntegrableOn (fun r : ℝ => (2 * C) * r ^ (-(2 : ℝ))) (Set.Ioi (x / 2)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul (2 * C)
      refine hdom.mono' ?_ ?_
      · exact ((continuousOn_id.mul (hf_cont.mono (fun r hr =>
            Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hr]))))).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos, Real.rpow_neg (le_of_lt hr_pos),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
        have hf1 : |f r| ≤ 2 * C / r ^ 3 := le_trans (hf_bd r (le_of_lt hr_pos))
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (le_of_lt hr_pos) (by linarith) 3))
        calc r * |f r| ≤ r * (2 * C / r ^ 3) := mul_le_mul_of_nonneg_left hf1 (le_of_lt hr_pos)
          _ = 2 * C / r ^ 2 := by have := ne_of_gt hr_pos; field_simp
    -- For y > x / 2, ∫_{x/2}^y r f(r) dr = ∫_{x/2}^∞ r f(r) dr - ∫_y^∞ r f(r) dr = 0 - 0 = 0
    have hint_eq0 : ∀ y : ℝ, x / 2 < y → ∫ r in (x / 2)..y, r * f r = 0 := by
      intro y hy
      have hsplit : Set.Ioi (x / 2) = Set.Ioc (x / 2) y ∪ Set.Ioi y :=
        (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hy)).symm
      have hdisj : Disjoint (Set.Ioc (x / 2) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
      have h1 : IntegrableOn (fun r => r * f r) (Set.Ioc (x / 2) y) :=
        hint_rf.mono_set (Set.Ioc_subset_Ioi_self)
      have h2 : IntegrableOn (fun r => r * f r) (Set.Ioi y) :=
        hint_rf.mono_set (Set.Ioi_subset_Ioi (le_of_lt hy))
      have hsum : ∫ r in Set.Ioi (x / 2), r * f r =
          (∫ r in Set.Ioc (x / 2) y, r * f r) + ∫ r in Set.Ioi y, r * f r := by
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioi h1 h2]
      rw [hG_zero (x / 2) (by linarith), hG_zero y (by linarith)] at hsum
      rw [intervalIntegral.integral_of_le (le_of_lt hy)]
      linarith
    have hcont_at : ContinuousAt (fun r => r * f r) x :=
      continuousAt_id.mul (hf_cont.continuousAt (Ici_mem_nhds hx))
    have hftc : HasDerivAt (fun y => ∫ r in (x / 2)..y, r * f r) (x * f x) x := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcont_at
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
          (hint_rf.mono_set Set.Ioc_subset_Ioi_self)
      · have hsc : ContinuousOn (fun r => r * f r) (Set.Ioi (x / 2)) :=
          continuousOn_id.mul (hf_cont.mono (fun r hr =>
            Set.mem_Ici.mpr (by linarith [hx, Set.mem_Ioi.mp hr])))
        have hsm := hsc.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioi x
        rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds (by linarith : x / 2 < x))] at hsm
    have hzero_d : HasDerivAt (fun y => ∫ r in (x / 2)..y, r * f r) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith : x / 2 < x)] with y hy
      exact hint_eq0 y hy
    have hxf : x * f x = 0 := hftc.unique hzero_d
    exact (mul_eq_zero.mp hxf).resolve_left (ne_of_gt hx)
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · -- Continuity at 0
    have h1 : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
      (hf_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have h2 : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hf_pos_zero x (Set.mem_Ioi.mp hx)).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  · exact sub_eq_zero.mp (hf_pos_zero r hr_pos)

/-- Target 03 (Theorem 3 Part 1): General `o(L^(2-γ))` angular-regularity core–cusp obstruction
for every `0 < γ < 2`: Poisson potential-drop asymptotics for `r^(-γ)` cusps vs cores, positive
finite radial Eddington derivative `N'(Ψ(0))`, core-vs-cusp density incompatibility, and Abel
projection injectivity. -/
theorem t03_core_cusp_angular_regularity_obstruction :
    (∀ (ρ g : ℝ → ℝ) (γ c R : ℝ), 0 < γ → γ < 2 → 0 < c → 0 < R →
      ContinuousOn ρ (Set.Ioc 0 R) →
      Filter.Tendsto (fun r => r ^ γ * ρ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) →
      (∀ r ∈ Set.Ioc 0 R, g r = (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) →
      Filter.Tendsto (fun r => (∫ s in (0 : ℝ)..r, g s) / r ^ (2 - γ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * c / ((3 - γ) * (2 - γ))))) ∧
    (∀ (ρ g : ℝ → ℝ) (γ M R : ℝ), 0 < γ → γ < 2 → 0 ≤ M → 0 < R →
      ContinuousOn ρ (Set.Ioc 0 R) →
      (∀ r ∈ Set.Ioc 0 R, |ρ r| ≤ M) →
      (∀ r ∈ Set.Ioc 0 R, g r = (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) →
      (∀ r ∈ Set.Ioc 0 R, |∫ s in (0 : ℝ)..r, g s| ≤ (2 * Real.pi * M / 3) * r ^ 2) ∧
      Filter.Tendsto (fun r => (∫ s in (0 : ℝ)..r, g s) / r ^ (2 - γ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ (f₀ : ℝ → ℝ) (Ψ₀ a : ℝ), 0 ≤ a → a < Ψ₀ →
      ContinuousOn f₀ (Set.Icc 0 Ψ₀) →
      (∀ E ∈ Set.Icc 0 Ψ₀, 0 ≤ f₀ E) →
      (∀ E ∈ Set.Icc a Ψ₀, 0 < f₀ E) →
      let N : ℝ → ℝ := fun y => 4 * Real.pi * Real.sqrt 2 * ∫ E in (0 : ℝ)..y, Real.sqrt (y - E) * f₀ E
      ∃ N' : ℝ, 0 < N' ∧
        Filter.Tendsto (fun h => (N Ψ₀ - N (Ψ₀ - h)) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds N')) ∧
    (∀ (ν₁ ν₂ N₁ N₂ Ψ₁ Ψ₂ : ℝ → ℝ) (γ C₁ N₁' N₂' : ℝ),
      0 < γ → γ < 2 → 0 < C₁ → 0 < N₁' → 0 < N₂' →
      Filter.Tendsto (fun r => (Ψ₁ 0 - Ψ₁ r) / r ^ (2 - γ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds C₁) →
      Filter.Tendsto (fun r => (Ψ₂ 0 - Ψ₂ r) / r ^ (2 - γ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Filter.Tendsto (fun h => (N₁ (Ψ₁ 0) - N₁ (Ψ₁ 0 - h)) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds N₁') →
      Filter.Tendsto (fun h => (N₂ (Ψ₂ 0) - N₂ (Ψ₂ 0 - h)) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds N₂') →
      (∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), Ψ₁ r < Ψ₁ 0 ∧ Ψ₂ r ≤ Ψ₂ 0) →
      Filter.Tendsto (fun r => (ν₁ r - N₁ (Ψ₁ r)) / r ^ (2 - γ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Filter.Tendsto (fun r => (ν₂ r - N₂ (Ψ₂ r)) / r ^ (2 - γ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      ν₁ 0 = N₁ (Ψ₁ 0) → ν₂ 0 = N₂ (Ψ₂ 0) →
      ¬ (∀ r : ℝ, 0 ≤ r → ν₁ r = ν₂ r)) ∧
    (∀ (ν₁ ν₂ : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      ContinuousOn ν₁ (Set.Ici 0) → ContinuousOn ν₂ (Set.Ici 0) →
      (∀ r : ℝ, 0 ≤ r → |ν₁ r| ≤ C / (1 + r) ^ 3 ∧ |ν₂ r| ≤ C / (1 + r) ^ 3) →
      (∀ p : ℝ, 0 < p → abelOp ν₁ p = abelOp ν₂ p) →
      ∀ r : ℝ, 0 ≤ r → ν₁ r = ν₂ r) := by
  exact ⟨t03_cusp_potential_drop, t03_core_potential_drop, t03_radial_eddington_deriv,
    t03_density_incompatibility, t03_abel_injectivity⟩

end GalaxyAstrometry
