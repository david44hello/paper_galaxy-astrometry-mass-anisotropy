-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Helper Lemmas for Target 01 -/

private lemma t01_part1_chord_ftc (F F' : ℝ → ℝ) (B : ℝ) (hB : 0 < B)
    (hF'_cont : Continuous F')
    (hderiv : ∀ z : ℝ, HasDerivAt F (F' z) z)
    (hsupp : ∀ z : ℝ, B ≤ |z| → F z = 0) :
    ∫ z : ℝ, F' z = 0 := by
  have hF'_zero : ∀ z : ℝ, B < |z| → F' z = 0 := by
    intro z hz
    have hEq : F =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {x : ℝ | B < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hz] with x hx
      exact hsupp x (le_of_lt hx)
    have h0 : HasDerivAt F 0 z := (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hEq
    exact (hderiv z).unique h0
  have hcompl : ∀ z : ℝ, z ∉ Set.Ioc (-B) B → F' z = 0 := by
    intro z hz
    by_cases hgt : B < |z|
    · exact hF'_zero z hgt
    · have hle : |z| ≤ B := le_of_not_gt hgt
      have hbd : z = -B ∨ z = B := by
        rcases abs_le.mp hle with ⟨h1, h2⟩
        by_cases hlt : -B < z
        · exact Or.inr (le_antisymm h2 (by by_contra h; exact hz ⟨hlt, h2⟩))
        · exact Or.inl (le_antisymm (le_of_not_gt hlt) h1)
      rcases hbd with hz_eq | hz_eq
      · rw [hz_eq]
        have h1 : Tendsto F' (nhdsWithin (-B) (Set.Iio (-B))) (nhds (F' (-B))) :=
          hF'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto F' (nhdsWithin (-B) (Set.Iio (-B))) (nhds 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hx' : x < -B := Set.mem_Iio.mp hx
          have hlt : B < |x| := by
            rw [abs_of_neg (by linarith)]
            linarith
          exact (hF'_zero x hlt).symm
        exact tendsto_nhds_unique h1 h2
      · rw [hz_eq]
        have h1 : Tendsto F' (nhdsWithin B (Set.Ioi B)) (nhds (F' B)) :=
          hF'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto F' (nhdsWithin B (Set.Ioi B)) (nhds 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hx' : B < x := Set.mem_Ioi.mp hx
          have hlt : B < |x| := by
            rw [abs_of_pos (lt_trans hB hx')]
            exact hx'
          exact (hF'_zero x hlt).symm
        exact tendsto_nhds_unique h1 h2
  have hset : ∫ z in Set.Ioc (-B) B, F' z = ∫ z : ℝ, F' z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl
  rw [← hset, ← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hF'_cont.intervalIntegrable _ _)]
  rw [hsupp B (by rw [abs_of_pos hB]), hsupp (-B) (by rw [abs_neg, abs_of_pos hB]), sub_self]

private lemma t01_part2_radial_chord (w : ℝ → ℝ) (B : ℝ) (hB : 0 < B)
    (hw : ContDiff ℝ 1 w) (hsupp : ∀ r : ℝ, B ≤ r → w r = 0) :
    (∀ p : ℝ, 0 < p →
      ∫ z : ℝ,
        (w (Real.sqrt (p ^ 2 + z ^ 2)) +
          (z ^ 2 / Real.sqrt (p ^ 2 + z ^ 2)) * deriv w (Real.sqrt (p ^ 2 + z ^ 2))) = 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), (w r + r * deriv w r) = 0 := by
  have hw_cont : Continuous w := hw.continuous
  have hw'_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hw_diff : ∀ x : ℝ, HasDerivAt w (deriv w x) x := fun x =>
    (hw.differentiable one_ne_zero x).hasDerivAt
  refine ⟨?_, ?_⟩
  · intro p hp
    let rfn : ℝ → ℝ := fun z => Real.sqrt (p ^ 2 + z ^ 2)
    have hrfn_pos : ∀ z : ℝ, 0 < p ^ 2 + z ^ 2 := fun z => by positivity
    have hrfn_cont : Continuous rfn := by fun_prop
    have hrfn_deriv : ∀ z : ℝ, HasDerivAt rfn (z / rfn z) z := by
      intro z
      have h1 : HasDerivAt (fun x : ℝ => p ^ 2 + x ^ 2) (2 * z) z := by
        have := (hasDerivAt_pow 2 z).const_add (p ^ 2)
        simpa using this
      have h2 := h1.sqrt (ne_of_gt (hrfn_pos z))
      convert h2 using 1
      dsimp [rfn]
      field_simp
    let F : ℝ → ℝ := fun z => z * w (rfn z)
    let F' : ℝ → ℝ := fun z => w (rfn z) + (z ^ 2 / rfn z) * deriv w (rfn z)
    have hF'_cont : Continuous F' := by
      refine (hw_cont.comp hrfn_cont).add ?_
      refine ((continuous_pow 2).div hrfn_cont
        (fun z => ne_of_gt (Real.sqrt_pos.mpr (hrfn_pos z)))).mul (hw'_cont.comp hrfn_cont)
    have hF_deriv : ∀ z : ℝ, HasDerivAt F (F' z) z := by
      intro z
      have hcomp : HasDerivAt (fun x => w (rfn x)) (deriv w (rfn z) * (z / rfn z)) z :=
        (hw_diff (rfn z)).comp z (hrfn_deriv z)
      have hmul := (hasDerivAt_id z).mul hcomp
      have hfun : (id * fun x => w (rfn x)) = F := rfl
      rw [hfun] at hmul
      convert hmul using 1
      dsimp [F']
      ring
    have hF_supp : ∀ z : ℝ, B ≤ |z| → F z = 0 := by
      intro z hz
      have hle : |z| ≤ rfn z := by
        dsimp [rfn]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)
      show z * w (Real.sqrt (p ^ 2 + z ^ 2)) = 0
      rw [hsupp (Real.sqrt (p ^ 2 + z ^ 2)) (le_trans hz hle), mul_zero]
    exact t01_part1_chord_ftc F F' B hB hF'_cont hF_deriv hF_supp
  · have hderiv_zero : ∀ r : ℝ, B < r → deriv w r = 0 := by
      intro r hr
      have hEq : w =ᶠ[nhds r] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
        exact hsupp x (le_of_lt hx)
      exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hEq).deriv
    let G : ℝ → ℝ := fun r => r * w r
    let G' : ℝ → ℝ := fun r => w r + r * deriv w r
    have hG'_cont : Continuous G' := hw_cont.add (continuous_id.mul hw'_cont)
    have hG_deriv : ∀ r : ℝ, HasDerivAt G (G' r) r := by
      intro r
      have hmul := (hasDerivAt_id r).mul (hw_diff r)
      have hfun : (id * w) = G := rfl
      rw [hfun] at hmul
      convert hmul using 1
      dsimp [G']
      ring
    have hG'_zero : ∀ r : ℝ, B < r → G' r = 0 := by
      intro r hr
      show w r + r * deriv w r = 0
      rw [hsupp r (le_of_lt hr), hderiv_zero r hr]
      ring
    have hset : ∫ r in Set.Ioc (0 : ℝ) B, G' r = ∫ r in Set.Ioi (0 : ℝ), G' r := by
      symm
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Set.Ioc_subset_Ioi_self ?_
      filter_upwards with r hr
      have hr_gt : B < r := lt_of_not_ge (fun h => hr.2 ⟨hr.1, h⟩)
      exact hG'_zero r hr_gt
    rw [← hset, ← intervalIntegral.integral_of_le (le_of_lt hB)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG_deriv x)
      (hG'_cont.intervalIntegrable _ _)]
    show B * w B - 0 * w 0 = 0
    rw [hsupp B le_rfl]
    ring

private lemma t01_part4_interior_uniqueness (n : ℕ) (Zmax : ℝ)
    (m₁ m₂ : Fin (n + 1) → ℝ → ℝ) (rhs : Fin n → ℝ → ℝ)
    (_hn : 1 ≤ n) (_hZ : 0 < Zmax)
    (hderiv : ∀ k : Fin (n + 1), ∀ z ∈ Set.Icc 0 Zmax,
      HasDerivAt (m₁ k) (deriv (m₁ k) z) z ∧ HasDerivAt (m₂ k) (deriv (m₂ k) z) z)
    (htop : ∀ z ∈ Set.Icc 0 Zmax, m₁ ⟨n, Nat.lt_succ_self n⟩ z = m₂ ⟨n, Nat.lt_succ_self n⟩ z)
    (hend : ∀ k : Fin (n + 1), m₁ k Zmax = m₂ k Zmax)
    (hrec : ∀ j : Fin n, ∀ z ∈ Set.Icc 0 Zmax,
      2 * ((n - j.1 : ℕ) : ℝ) * deriv (m₁ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) z +
        2 * ((j.1 : ℝ) + 1) *
          ((2 * (n : ℝ) + 2) * m₁ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ z +
            2 * z * deriv (m₁ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) z) = rhs j z ∧
      2 * ((n - j.1 : ℕ) : ℝ) * deriv (m₂ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) z +
        2 * ((j.1 : ℝ) + 1) *
          ((2 * (n : ℝ) + 2) * m₂ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ z +
            2 * z * deriv (m₂ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) z) = rhs j z) :
    ∀ k : Fin (n + 1), ∀ z ∈ Set.Icc 0 Zmax, m₁ k z = m₂ k z := by
  have hstep : ∀ t : ℕ, (ht : t ≤ n) →
      ∀ z ∈ Set.Icc 0 Zmax,
        m₁ ⟨n - t, Nat.lt_succ_of_le (Nat.sub_le n t)⟩ z =
        m₂ ⟨n - t, Nat.lt_succ_of_le (Nat.sub_le n t)⟩ z := by
    intro t
    induction t with
    | zero =>
      intro _ z hz
      simpa using htop z hz
    | succ t ih =>
      intro ht z hz
      have ht' : t ≤ n := Nat.le_of_succ_le ht
      have hprev := ih ht'
      let j : Fin n := ⟨n - (t + 1), by omega⟩
      have hj1 : j.1 + 1 = n - t := by dsimp [j]; omega
      let d : ℝ → ℝ := fun x =>
        m₁ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ x - m₂ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ x
      have hd_cont : ContinuousOn d (Set.Icc 0 Zmax) := by
        intro x hx
        exact ((hderiv _ x hx).1.continuousAt.sub
          (hderiv _ x hx).2.continuousAt).continuousWithinAt
      have hd_deriv_zero : ∀ x ∈ Set.Ioo 0 Zmax, HasDerivAt d 0 x := by
        intro x hx
        have hxIcc : x ∈ Set.Icc 0 Zmax := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have hEqNext : m₁ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ =ᶠ[nhds x]
            m₂ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          have h := hprev y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
          convert h using 2 <;> exact Fin.ext hj1
        have hvalNext : m₁ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ x =
            m₂ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ x := hEqNext.eq_of_nhds
        have hderNext : deriv (m₁ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) x =
            deriv (m₂ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) x := hEqNext.deriv_eq
        rcases hrec j x hxIcc with ⟨hr1, hr2⟩
        rw [hvalNext, hderNext] at hr1
        have hsub : 2 * ((n - j.1 : ℕ) : ℝ) *
            (deriv (m₁ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) x -
              deriv (m₂ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) x) = 0 := by
          linarith
        have hpos : (2 : ℝ) * ((n - j.1 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < n - j.1 := Nat.sub_pos_of_lt j.2
          positivity
        have hder0 : deriv (m₁ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) x -
            deriv (m₂ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) x = 0 := by
          rcases mul_eq_zero.mp hsub with h | h
          · exact absurd h hpos
          · exact h
        have hd_at := (hderiv ⟨j.1, Nat.lt_succ_of_lt j.2⟩ x hxIcc).1.sub
          (hderiv ⟨j.1, Nat.lt_succ_of_lt j.2⟩ x hxIcc).2
        rwa [hder0] at hd_at
      have hd_eq : d z = d Zmax := by
        by_cases hzeq : z = Zmax
        · rw [hzeq]
        · have hzlt : z < Zmax := lt_of_le_of_ne hz.2 hzeq
          have hmv := exists_hasDerivAt_eq_slope d (fun _ => 0) hzlt
            (hd_cont.mono (Set.Icc_subset_Icc hz.1 le_rfl))
            (fun x hx => hd_deriv_zero x ⟨lt_of_le_of_lt hz.1 hx.1, hx.2⟩)
          rcases hmv with ⟨c, _, hc⟩
          have hsub : d Zmax - d z = 0 := by
            have hne : Zmax - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt hzlt)
            exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
          linarith
      have hdZ : d Zmax = 0 := sub_eq_zero.mpr (hend ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      have hdz : d z = 0 := hd_eq.trans hdZ
      exact sub_eq_zero.mp hdz
  intro k z hz
  have h := hstep (n - k.1) (Nat.sub_le n k.1) z hz
  have hk : n - (n - k.1) = k.1 := Nat.sub_sub_self (Nat.le_of_lt_succ k.2)
  convert h using 2 <;> exact Fin.ext hk.symm

private lemma t01_integrable_inv_pow (k : ℕ) (hk : 2 ≤ k) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-(k : ℝ))) (Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-(k : ℝ))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_cast; omega : -(k : ℝ) < -1) zero_lt_one
  have h2 : Integrable (Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(k : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have h3 : Integrable (fun r : ℝ =>
      Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(k : ℝ))) (r + 1)) :=
    h2.comp_add_right 1
  have h4 : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) (fun r : ℝ => (1 + r) ^ (-(k : ℝ)))) := by
    refine h3.congr (Filter.Eventually.of_forall (fun r => ?_))
    by_cases hr : 0 < r
    · have h1r : 1 < r + 1 := by linarith
      simp [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr),
        Set.indicator_of_mem (show r + 1 ∈ Set.Ioi (1 : ℝ) from h1r), add_comm]
    · have h1r : ¬ (1 < r + 1) := by linarith
      simp [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr),
        Set.indicator_of_notMem (show r + 1 ∉ Set.Ioi (1 : ℝ) from h1r)]
  exact (integrable_indicator_iff measurableSet_Ioi).mp h4

private lemma t01_integrable_p_div_sqrt (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun p => p / Real.sqrt (r ^ 2 - p ^ 2)) (Set.Ioo (0 : ℝ) r) := by
  have hsub : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) r) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := -(1 / 2 : ℝ))
      (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hr)).mp h
  have hshift : IntegrableOn (fun p : ℝ => (r - p) ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) r) := by
    have hi : Integrable (Set.indicator (Set.Ioo (0 : ℝ) r) (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hsub
    have hc : Integrable (fun p : ℝ =>
        Set.indicator (Set.Ioo (0 : ℝ) r) (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (r - p)) :=
      hi.comp_sub_left r
    have h4 : Integrable (Set.indicator (Set.Ioo (0 : ℝ) r) (fun p : ℝ => (r - p) ^ (-(1 / 2 : ℝ)))) := by
      refine hc.congr (Filter.Eventually.of_forall (fun p => ?_))
      by_cases hp : p ∈ Set.Ioo (0 : ℝ) r
      · have hmem : r - p ∈ Set.Ioo (0 : ℝ) r := ⟨by linarith [hp.2], by linarith [hp.1]⟩
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]
      · have hnot : r - p ∉ Set.Ioo (0 : ℝ) r := fun h => hp ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnot]
    exact (integrable_indicator_iff measurableSet_Ioo).mp h4
  refine (hshift.const_mul (Real.sqrt r)).mono' ?_ ?_
  · exact (continuousOn_id.div
      ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
      (fun p hp => by
        have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
        exact ne_of_gt (Real.sqrt_pos.mpr hpos))).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hsub_pos : 0 < r - p := by linarith [hp.2]
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt hp.1) (Real.sqrt_nonneg _))]
    have hfac : Real.sqrt (r ^ 2 - p ^ 2) = Real.sqrt (r + p) * Real.sqrt (r - p) := by
      rw [← Real.sqrt_mul (by linarith [hp.1] : 0 ≤ r + p)]
      congr 1; ring
    rw [hfac, Real.rpow_neg (le_of_lt hsub_pos), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    have h1 : Real.sqrt r ≤ Real.sqrt (r + p) := Real.sqrt_le_sqrt (by linarith [hp.1])
    have h2 : p / (Real.sqrt (r + p) * Real.sqrt (r - p)) ≤
        r / (Real.sqrt r * Real.sqrt (r - p)) := by
      refine div_le_div₀ (le_of_lt hr) (le_of_lt hp.2)
        (mul_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hsub_pos))
        (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
    have h3 : r / (Real.sqrt r * Real.sqrt (r - p)) = Real.sqrt r / Real.sqrt (r - p) := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
      have hne1 : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
      have hne2 : Real.sqrt (r - p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsub_pos)
      field_simp
      linarith [hsq]
    linarith

private lemma t01_inner_p_integral_1 (r : ℝ) (hr : 0 < r) :
    ∫ p in Set.Ioo (0 : ℝ) r, p / Real.sqrt (r ^ 2 - p ^ 2) = r := by
  have hint := t01_integrable_p_div_sqrt r hr
  have h1 : ∀ b ∈ Set.Ioo (0 : ℝ) r,
      ∫ p in (0 : ℝ)..b, p / Real.sqrt (r ^ 2 - p ^ 2) = r - Real.sqrt (r ^ 2 - b ^ 2) := by
    intro b hb
    let F : ℝ → ℝ := fun p => -Real.sqrt (r ^ 2 - p ^ 2)
    have hF : ∀ p ∈ Set.uIcc (0 : ℝ) b, HasDerivAt F (p / Real.sqrt (r ^ 2 - p ^ 2)) p := by
      intro p hp
      rw [Set.uIcc_of_le (le_of_lt hb.1)] at hp
      have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2, hb.1, hb.2]
      have hd1 : HasDerivAt (fun x : ℝ => r ^ 2 - x ^ 2) (-(2 * p)) p := by
        simpa using (hasDerivAt_pow 2 p).const_sub (r ^ 2)
      have hd2 := (hd1.sqrt (ne_of_gt hpos)).neg
      convert hd2 using 1
      field_simp
    have hcont : ContinuousOn (fun p => p / Real.sqrt (r ^ 2 - p ^ 2)) (Set.uIcc 0 b) := by
      rw [Set.uIcc_of_le (le_of_lt hb.1)]
      intro p hp
      have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2, hb.1, hb.2]
      exact (continuousAt_id.div
        ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt)
        (ne_of_gt (Real.sqrt_pos.mpr hpos))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    dsimp [F]
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (le_of_lt hr)]
    ring
  have hnonneg : ∀ p ∈ Set.Ioo (0 : ℝ) r, 0 ≤ p / Real.sqrt (r ^ 2 - p ^ 2) := fun p hp =>
    div_nonneg (le_of_lt hp.1) (Real.sqrt_nonneg _)
  have htend : Tendsto (fun b => ∫ p in (0 : ℝ)..b, p / Real.sqrt (r ^ 2 - p ^ 2))
      (nhdsWithin r (Set.Iio r)) (nhds (∫ p in Set.Ioo (0 : ℝ) r, p / Real.sqrt (r ^ 2 - p ^ 2))) := by
    have hconv : Tendsto (fun b : ℝ => ∫ p in Set.Ioo (0 : ℝ) b, p / Real.sqrt (r ^ 2 - p ^ 2))
        (nhdsWithin r (Set.Iio r))
        (nhds (∫ p in Set.Ioo (0 : ℝ) r, p / Real.sqrt (r ^ 2 - p ^ 2))) := by
      have h := tendsto_integral_filter_of_dominated_convergence
        (fun p => Set.indicator (Set.Ioo (0 : ℝ) r) (fun p => p / Real.sqrt (r ^ 2 - p ^ 2)) p)
        (F := fun b p => Set.indicator (Set.Ioo (0 : ℝ) b) (fun p => p / Real.sqrt (r ^ 2 - p ^ 2)) p)
        (f := Set.indicator (Set.Ioo (0 : ℝ) r) (fun p => p / Real.sqrt (r ^ 2 - p ^ 2)))
        (μ := volume) (l := nhdsWithin r (Set.Iio r))
      have hres := h
        (by
          filter_upwards [self_mem_nhdsWithin] with b hb
          refine (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr ?_
          exact (continuousOn_id.div
            ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
            (fun p hp => by
              have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2, Set.mem_Iio.mp hb]
              exact ne_of_gt (Real.sqrt_pos.mpr hpos))).aestronglyMeasurable measurableSet_Ioo)
        (by
          filter_upwards [self_mem_nhdsWithin] with b hb
          filter_upwards with p
          by_cases hpb : p ∈ Set.Ioo (0 : ℝ) b
          · have hpr : p ∈ Set.Ioo (0 : ℝ) r := ⟨hpb.1, lt_trans hpb.2 (Set.mem_Iio.mp hb)⟩
            simp [Set.indicator_of_mem hpb, Set.indicator_of_mem hpr,
              Real.norm_of_nonneg (hnonneg p hpr)]
          · simp only [Set.indicator_of_notMem hpb, norm_zero]
            by_cases hpr : p ∈ Set.Ioo (0 : ℝ) r
            · simp [Set.indicator_of_mem hpr, hnonneg p hpr]
            · simp [Set.indicator_of_notMem hpr])
        ((integrable_indicator_iff measurableSet_Ioo).mpr hint)
        (by
          filter_upwards with p
          by_cases hpr : p ∈ Set.Ioo (0 : ℝ) r
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT hpr.2] with b hb
            simp [Set.indicator_of_mem (show p ∈ Set.Ioo (0 : ℝ) b from ⟨hpr.1, hb.1⟩),
              Set.indicator_of_mem hpr]
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with b hb
            have hnb : p ∉ Set.Ioo (0 : ℝ) b := fun h => hpr ⟨h.1, lt_trans h.2 (Set.mem_Iio.mp hb)⟩
            simp [Set.indicator_of_notMem hnb, Set.indicator_of_notMem hpr])
      simpa only [integral_indicator measurableSet_Ioo] using hres
    refine hconv.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with b hb
    rw [intervalIntegral.integral_of_le (le_of_lt hb.1), integral_Ioc_eq_integral_Ioo]
  have hlim2 : Tendsto (fun b => ∫ p in (0 : ℝ)..b, p / Real.sqrt (r ^ 2 - p ^ 2))
      (nhdsWithin r (Set.Iio r)) (nhds r) := by
    have hcont : Continuous (fun b : ℝ => r - Real.sqrt (r ^ 2 - b ^ 2)) := by fun_prop
    have h0 : r - Real.sqrt (r ^ 2 - r ^ 2) = r := by simp
    have ht : Tendsto (fun b : ℝ => r - Real.sqrt (r ^ 2 - b ^ 2))
        (nhdsWithin r (Set.Iio r)) (nhds (r - Real.sqrt (r ^ 2 - r ^ 2))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [h0] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with b hb
    exact (h1 b hb).symm
  exact tendsto_nhds_unique htend hlim2

private lemma t01_inner_p_integral_2 (r : ℝ) (hr : 0 < r) :
    ∫ p in Set.Ioo (0 : ℝ) r,
      p * (1 - p ^ 2 / r ^ 2) / Real.sqrt (r ^ 2 - p ^ 2) = r / 3 := by
  have heq : ∀ p ∈ Set.Ioo (0 : ℝ) r,
      p * (1 - p ^ 2 / r ^ 2) / Real.sqrt (r ^ 2 - p ^ 2) =
        (1 / r ^ 2) * (p * Real.sqrt (r ^ 2 - p ^ 2)) := by
    intro p hp
    have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hsq : Real.sqrt (r ^ 2 - p ^ 2) ^ 2 = r ^ 2 - p ^ 2 :=
      Real.sq_sqrt (le_of_lt hpos)
    have hne_r : r ≠ 0 := ne_of_gt hr
    have hne_s : Real.sqrt (r ^ 2 - p ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp
    rw [hsq]
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hr)]
  let F : ℝ → ℝ := fun p => -(1 / (3 * r ^ 2)) * (r ^ 2 - p ^ 2) ^ (3 / 2 : ℝ)
  have hF_cont : ContinuousOn F (Set.Icc 0 r) := by
    have hcont : Continuous F := by fun_prop
    exact hcont.continuousOn
  have hF_deriv : ∀ p ∈ Set.Ioo (0 : ℝ) r,
      HasDerivAt F ((1 / r ^ 2) * (p * Real.sqrt (r ^ 2 - p ^ 2))) p := by
    intro p hp
    have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have hd1 : HasDerivAt (fun x : ℝ => r ^ 2 - x ^ 2) (-(2 * p)) p := by
      simpa using (hasDerivAt_pow 2 p).const_sub (r ^ 2)
    have hd2 := hd1.rpow_const (p := (3 / 2 : ℝ)) (Or.inl (ne_of_gt hpos))
    have hd3 := hd2.const_mul (-(1 / (3 * r ^ 2)))
    convert hd3 using 1
    have hrpow : (r ^ 2 - p ^ 2) ^ ((3 / 2 : ℝ) - 1) = Real.sqrt (r ^ 2 - p ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      norm_num
    rw [hrpow]
    have hne_r : r ≠ 0 := ne_of_gt hr
    field_simp
  have hint_cont : ContinuousOn (fun p => (1 / r ^ 2) * (p * Real.sqrt (r ^ 2 - p ^ 2)))
      (Set.uIcc 0 r) := by
    have hcont : Continuous (fun p => (1 / r ^ 2) * (p * Real.sqrt (r ^ 2 - p ^ 2))) := by fun_prop
    exact hcont.continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hr) hF_cont hF_deriv
    hint_cont.intervalIntegrable]
  dsimp [F]
  rw [sub_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, zero_sub,
    zero_pow two_ne_zero, sub_zero]
  have hrpow3 : (r ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 := by
    rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (le_of_lt hr)]
    norm_num
  rw [hrpow3]
  have hne_r : r ≠ 0 := ne_of_gt hr
  field_simp

private lemma t01_part5_virial (P_r P_t ν g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hPr_cont : ContinuousOn P_r (Set.Ici 0)) (hPt_cont : ContinuousOn P_t (Set.Ici 0))
    (hnu_cont : ContinuousOn ν (Set.Ici 0)) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hjeans : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s => s ^ 2 * P_r s) (2 * r * P_t r - r ^ 2 * ν r * g r) r)
    (hdecay : ∀ r : ℝ, 0 ≤ r →
      |P_r r| ≤ C / (1 + r) ^ 5 ∧ |P_t r| ≤ C / (1 + r) ^ 5 ∧
      |ν r * g r| ≤ C / (1 + r) ^ 6) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (P_r r + 2 * P_t r) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * ν r * g r) ∧
    (let Z : ℝ → ℝ := fun p =>
       2 * ∫ r in Set.Ioi p,
         (P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)) * (r / Real.sqrt (r ^ 2 - p ^ 2))
     ∫ p in Set.Ioi (0 : ℝ), 2 * Real.pi * p * Z p =
       (4 * Real.pi / 3) * ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * ν r * g r) := by
  have hint_inv3 : IntegrableOn (fun r : ℝ => (3 * C) * (1 + r) ^ (-(3 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    (t01_integrable_inv_pow 3 (by norm_num)).const_mul (3 * C)
  have hint_P : IntegrableOn (fun r => r ^ 2 * (P_r r + 2 * P_t r)) (Set.Ioi (0 : ℝ)) := by
    refine hint_inv3.mono' ?_ ?_
    · exact (((continuousOn_id.pow 2).mul (hPr_cont.add (continuousOn_const.mul hPt_cont))).mono
        Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      have h1r : 0 < 1 + r := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
      have hbound : |P_r r + 2 * P_t r| ≤ 3 * C / (1 + r) ^ 5 := by
        calc |P_r r + 2 * P_t r| ≤ |P_r r| + 2 * |P_t r| := by
              simpa [abs_mul] using abs_add_le (P_r r) (2 * P_t r)
          _ ≤ C / (1 + r) ^ 5 + 2 * (C / (1 + r) ^ 5) := by
              linarith [(hdecay r hr0).1, (hdecay r hr0).2.1]
          _ = 3 * C / (1 + r) ^ 5 := by ring
      calc r ^ 2 * |P_r r + 2 * P_t r|
          ≤ r ^ 2 * (3 * C / (1 + r) ^ 5) :=
            mul_le_mul_of_nonneg_left hbound (sq_nonneg r)
        _ ≤ (1 + r) ^ 2 * (3 * C / (1 + r) ^ 5) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = 3 * C * (1 + r) ^ (-(3 : ℝ)) := by
            rw [Real.rpow_neg (le_of_lt h1r), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp
  have hint_ng : IntegrableOn (fun r => r ^ 3 * ν r * g r) (Set.Ioi (0 : ℝ)) := by
    refine hint_inv3.mono' ?_ ?_
    · exact ((((continuousOn_id.pow 3).mul hnu_cont).mul hg_cont).mono
        Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      have h1r : 0 < 1 + r := by linarith
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (pow_nonneg hr0 3)]
      calc r ^ 3 * |ν r * g r|
          ≤ r ^ 3 * (C / (1 + r) ^ 6) :=
            mul_le_mul_of_nonneg_left (hdecay r hr0).2.2 (pow_nonneg hr0 3)
        _ ≤ (1 + r) ^ 3 * (C / (1 + r) ^ 6) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 (by linarith) 3) (by positivity)
        _ ≤ 3 * C * (1 + r) ^ (-(3 : ℝ)) := by
            rw [Real.rpow_neg (le_of_lt h1r), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have : (1 + r) ^ 3 * (C / (1 + r) ^ 6) = C * ((1 + r) ^ 3)⁻¹ := by field_simp
            rw [this]
            have hinv : 0 ≤ ((1 + r) ^ 3)⁻¹ := by positivity
            nlinarith
  have hvirial : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (P_r r + 2 * P_t r) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * ν r * g r := by
    let H : ℝ → ℝ := fun r => r ^ 3 * P_r r
    let H' : ℝ → ℝ := fun r => r ^ 2 * (P_r r + 2 * P_t r) - r ^ 3 * ν r * g r
    have hH_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt H (H' r) r := by
      intro r hr
      have hd := (hasDerivAt_id r).mul (hjeans r hr)
      have hfun : (id * fun s => s ^ 2 * P_r s) = H := by ext s; simp [H]; ring
      rw [hfun] at hd
      convert hd using 1
      dsimp [H']
      ring
    have hH_zero : Tendsto H (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : ContinuousWithinAt H (Set.Ici 0) 0 :=
        ((continuousOn_id.pow 3).mul hPr_cont) 0 (Set.mem_Ici.mpr le_rfl)
      have h0 : H 0 = 0 := by simp [H]
      have ht := hcont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      rwa [h0] at ht
    have hH_inf : Tendsto H atTop (nhds 0) := by
      have h1add : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      have hsq : Tendsto (fun r : ℝ => (1 + r) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp h1add
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C) |>.div_atTop hsq)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [Real.norm_eq_abs]
      dsimp [H]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr 3)]
      have h1r : 0 < 1 + r := by linarith
      calc r ^ 3 * |P_r r| ≤ r ^ 3 * (C / (1 + r) ^ 5) :=
            mul_le_mul_of_nonneg_left (hdecay r hr).1 (pow_nonneg hr 3)
        _ ≤ (1 + r) ^ 3 * (C / (1 + r) ^ 5) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (by linarith) 3) (by positivity)
        _ = C / (1 + r) ^ 2 := by field_simp
    have hsub_int : IntegrableOn H' (Set.Ioi (0 : ℝ)) := hint_P.sub hint_ng
    have hftc_eps : ∀ ε : ℝ, 0 < ε → ∫ r in Set.Ioi ε, H' r = 0 - H ε := by
      intro ε hε
      exact integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x hx => hH_deriv x (lt_of_lt_of_le hε hx))
        (hsub_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hε)))
        hH_inf
    have hlim_int : Tendsto (fun ε : ℝ => ∫ r in Set.Ioi ε, H' r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ r in Set.Ioi (0 : ℝ), H' r)) := by
      have h := tendsto_integral_filter_of_dominated_convergence
        (fun r => ‖Set.indicator (Set.Ioi (0 : ℝ)) H' r‖)
        (F := fun ε r => Set.indicator (Set.Ioi ε) H' r)
        (f := Set.indicator (Set.Ioi (0 : ℝ)) H')
        (μ := volume) (l := nhdsWithin 0 (Set.Ioi 0))
      have hres := h
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          exact ((integrable_indicator_iff measurableSet_Ioi).mpr
            (hsub_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt (Set.mem_Ioi.mp hε))))).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          filter_upwards with r
          by_cases hrε : ε < r
          · have hr0 : 0 < r := lt_trans (Set.mem_Ioi.mp hε) hrε
            simp [Set.indicator_of_mem (show r ∈ Set.Ioi ε from hrε),
              Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr0)]
          · simp [Set.indicator_of_notMem (show r ∉ Set.Ioi ε from hrε)])
        (((integrable_indicator_iff measurableSet_Ioi).mpr hsub_int).norm)
        (by
          filter_upwards with r
          by_cases hr0 : 0 < r
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
            simp [Set.indicator_of_mem (show r ∈ Set.Ioi ε from hε.2),
              Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr0)]
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have hne : r ∉ Set.Ioi ε := fun h => hr0 (lt_trans (Set.mem_Ioi.mp hε) h)
            simp [Set.indicator_of_notMem hne,
              Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr0)])
      simpa only [integral_indicator measurableSet_Ioi] using hres
    have hlim_rhs : Tendsto (fun ε : ℝ => ∫ r in Set.Ioi ε, H' r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun ε : ℝ => (0 : ℝ) - H ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hH_zero
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hftc_eps ε (Set.mem_Ioi.mp hε)).symm
    have hzero : ∫ r in Set.Ioi (0 : ℝ), H' r = 0 := tendsto_nhds_unique hlim_int hlim_rhs
    dsimp [H'] at hzero
    rw [integral_sub hint_P hint_ng] at hzero
    linarith
  refine ⟨hvirial, ?_⟩
  -- Part 2: Fubini on {(p, r) : 0 < p < r}
  dsimp only
  let K : ℝ × ℝ → ℝ := fun q =>
    if q.1 < q.2 then
      2 * Real.pi * q.1 * (2 * ((P_t q.2 + (1 - q.1 ^ 2 / q.2 ^ 2) * (P_r q.2 - P_t q.2)) *
        (q.2 / Real.sqrt (q.2 ^ 2 - q.1 ^ 2))))
    else 0
  have hK_meas : AEStronglyMeasurable K ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hopen : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
    have hcont : ContinuousOn (fun q : ℝ × ℝ =>
        2 * Real.pi * q.1 * (2 * ((P_t q.2 + (1 - q.1 ^ 2 / q.2 ^ 2) * (P_r q.2 - P_t q.2)) *
          (q.2 / Real.sqrt (q.2 ^ 2 - q.1 ^ 2)))))
        {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := by
      intro q hq
      have hq2_pos : 0 < q.2 := lt_trans hq.1 hq.2
      have hdiff_pos : 0 < q.2 ^ 2 - q.1 ^ 2 := by nlinarith [hq.1, hq.2]
      have hPr_at : ContinuousAt (fun x : ℝ × ℝ => P_r x.2) q :=
        (hPr_cont.continuousAt (Ici_mem_nhds hq2_pos)).comp continuous_snd.continuousAt
      have hPt_at : ContinuousAt (fun x : ℝ × ℝ => P_t x.2) q :=
        (hPt_cont.continuousAt (Ici_mem_nhds hq2_pos)).comp continuous_snd.continuousAt
      have hden_at : ContinuousAt (fun x : ℝ × ℝ => Real.sqrt (x.2 ^ 2 - x.1 ^ 2)) q := by fun_prop
      have hrat : ContinuousAt (fun x : ℝ × ℝ => 1 - x.1 ^ 2 / x.2 ^ 2) q :=
        continuousAt_const.sub ((continuous_fst.pow 2).continuousAt.div
          (continuous_snd.pow 2).continuousAt (pow_ne_zero 2 (ne_of_gt hq2_pos)))
      have hfrac : ContinuousAt (fun x : ℝ × ℝ => x.2 / Real.sqrt (x.2 ^ 2 - x.1 ^ 2)) q :=
        continuous_snd.continuousAt.div hden_at (ne_of_gt (Real.sqrt_pos.mpr hdiff_pos))
      exact ((continuousAt_const.mul continuous_fst.continuousAt).mul
        (continuousAt_const.mul ((hPt_at.add (hrat.mul (hPr_at.sub hPt_at))).mul hfrac))).continuousWithinAt
    have hmeas_S : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet.inter hopen.measurableSet
    have hind : AEStronglyMeasurable
        (Set.indicator {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}
          (fun q : ℝ × ℝ =>
            2 * Real.pi * q.1 * (2 * ((P_t q.2 + (1 - q.1 ^ 2 / q.2 ^ 2) * (P_r q.2 - P_t q.2)) *
              (q.2 / Real.sqrt (q.2 ^ 2 - q.1 ^ 2))))))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (aestronglyMeasurable_indicator_iff hmeas_S).mpr (hcont.aestronglyMeasurable hmeas_S)
    refine hind.congr ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with q hq
    by_cases hlt : q.1 < q.2
    · have hmem : q ∈ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := ⟨hq.1, hlt⟩
      simp [Set.indicator_of_mem hmem, K, hlt]
    · have hnot : q ∉ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := fun h => hlt h.2
      simp [K, hlt]
  -- Pointwise domination helper for fixed r > 0
  have hK_dom_pt : ∀ r : ℝ, 0 < r → ∀ p : ℝ, 0 < p →
      ‖K (p, r)‖ ≤ Set.indicator (Set.Ioo (0 : ℝ) r)
        (fun p => (4 * Real.pi * r * (3 * C / (1 + r) ^ 5)) * (p / Real.sqrt (r ^ 2 - p ^ 2))) p := by
    intro r hr p hp
    have hr0 : 0 ≤ r := le_of_lt hr
    by_cases hlt : p < r
    · have hmem : p ∈ Set.Ioo (0 : ℝ) r := ⟨hp, hlt⟩
      rw [Set.indicator_of_mem hmem]
      simp only [K, hlt, ↓reduceIte, Real.norm_eq_abs]
      have h1pr : |1 - p ^ 2 / r ^ 2| ≤ 1 := by
        have h0 : 0 ≤ p ^ 2 / r ^ 2 := by positivity
        have h1 : p ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr (by nlinarith [hp, hlt])
        rw [abs_of_nonneg (by linarith)]; linarith
      have hmid : |P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)| ≤ 3 * C / (1 + r) ^ 5 := by
        have hd1 := (hdecay r hr0).1
        have hd2 := (hdecay r hr0).2.1
        have h3eq : C / (1 + r) ^ 5 + 1 * (C / (1 + r) ^ 5 + C / (1 + r) ^ 5) = 3 * C / (1 + r) ^ 5 := by ring
        calc |P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)|
            ≤ |P_t r| + |(1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)| := abs_add_le _ _
          _ = |P_t r| + |1 - p ^ 2 / r ^ 2| * |P_r r - P_t r| := by rw [abs_mul]
          _ ≤ |P_t r| + 1 * (|P_r r| + |P_t r|) := by
              have hsub : |P_r r - P_t r| ≤ |P_r r| + |P_t r| := abs_sub _ _
              nlinarith [abs_nonneg (P_r r - P_t r)]
          _ ≤ 3 * C / (1 + r) ^ 5 := by linarith
      have hpos_fac : 0 ≤ 4 * Real.pi * r * (p / Real.sqrt (r ^ 2 - p ^ 2)) := by
        have := Real.pi_pos; positivity
      calc |2 * Real.pi * p * (2 * ((P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)) *
              (r / Real.sqrt (r ^ 2 - p ^ 2))))|
          = (4 * Real.pi * r * (p / Real.sqrt (r ^ 2 - p ^ 2))) *
              |P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)| := by
            rw [show 2 * Real.pi * p * (2 * ((P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)) *
                (r / Real.sqrt (r ^ 2 - p ^ 2)))) =
                (4 * Real.pi * r * (p / Real.sqrt (r ^ 2 - p ^ 2))) *
                  (P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)) by ring,
              abs_mul, abs_of_nonneg hpos_fac]
        _ ≤ (4 * Real.pi * r * (3 * C / (1 + r) ^ 5)) * (p / Real.sqrt (r ^ 2 - p ^ 2)) := by
            nlinarith [hmid, hpos_fac]
    · rw [Set.indicator_of_notMem (fun h => hlt h.2)]
      simp [K, hlt]
  have hK_int : Integrable K ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hK_meas.prodMk_right] with r hr hKr
      let M : ℝ := 4 * Real.pi * r * (3 * C / (1 + r) ^ 5)
      have hint_p1 := t01_integrable_p_div_sqrt r hr
      have hdom : Integrable (Set.indicator (Set.Ioo (0 : ℝ) r)
          (fun p => M * (p / Real.sqrt (r ^ 2 - p ^ 2)))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
        ((integrable_indicator_iff measurableSet_Ioo).mpr (hint_p1.const_mul M)).restrict
      refine hdom.mono' hKr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      exact hK_dom_pt r hr p hp
    · have hdom_r : IntegrableOn (fun r : ℝ => (12 * Real.pi * C) * (1 + r) ^ (-(3 : ℝ)))
          (Set.Ioi (0 : ℝ)) :=
        (t01_integrable_inv_pow 3 (by norm_num)).const_mul (12 * Real.pi * C)
      refine hdom_r.mono' ?_ ?_
      · exact MeasureTheory.AEStronglyMeasurable.integral_prod_right'
          (hK_meas.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, hK_meas.prodMk_right] with r hr hKr
        have h1r : 0 < 1 + r := by linarith [Set.mem_Ioi.mp hr]
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        let M : ℝ := 4 * Real.pi * r * (3 * C / (1 + r) ^ 5)
        have hint_p1 := t01_integrable_p_div_sqrt r hr
        have hdom : Integrable (Set.indicator (Set.Ioo (0 : ℝ) r)
            (fun p => M * (p / Real.sqrt (r ^ 2 - p ^ 2)))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((integrable_indicator_iff measurableSet_Ioo).mpr (hint_p1.const_mul M)).restrict
        have hle_int : ∫ p in Set.Ioi (0 : ℝ), ‖K (p, r)‖ ≤
            ∫ p in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo (0 : ℝ) r)
              (fun p => M * (p / Real.sqrt (r ^ 2 - p ^ 2))) p := by
          refine integral_mono_ae ?_ hdom ?_
          · refine hdom.mono' hKr.norm ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
            rw [norm_norm]
            exact hK_dom_pt r hr p hp
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
            exact hK_dom_pt r hr p hp
        have hind_eq : ∫ p in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioo (0 : ℝ) r)
            (fun p => M * (p / Real.sqrt (r ^ 2 - p ^ 2))) p =
            ∫ p in Set.Ioo (0 : ℝ) r, M * (p / Real.sqrt (r ^ 2 - p ^ 2)) := by
          rw [← integral_indicator measurableSet_Ioo]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)
          exact Set.indicator_of_notMem (fun h => hp h.1) _
        calc ∫ p in Set.Ioi (0 : ℝ), ‖K (p, r)‖
            ≤ ∫ p in Set.Ioo (0 : ℝ) r, M * (p / Real.sqrt (r ^ 2 - p ^ 2)) := by
              rwa [← hind_eq]
          _ = M * r := by rw [integral_const_mul, t01_inner_p_integral_1 r hr]
          _ = 12 * Real.pi * C * (r ^ 2 / (1 + r) ^ 5) := by dsimp [M]; ring
          _ ≤ 12 * Real.pi * C * ((1 + r) ^ 2 / (1 + r) ^ 5) := by
              have hnn : 0 ≤ 12 * Real.pi * C := by have := Real.pi_pos; positivity
              refine mul_le_mul_of_nonneg_left ?_ hnn
              exact div_le_div_of_nonneg_right (by nlinarith [Set.mem_Ioi.mp hr]) (by positivity)
          _ = 12 * Real.pi * C * (1 + r) ^ (-(3 : ℝ)) := by
              rw [Real.rpow_neg (le_of_lt h1r), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              field_simp
  -- Apply Fubini!
  have hlhs : ∫ p in Set.Ioi (0 : ℝ), 2 * Real.pi * p *
      (2 * ∫ r in Set.Ioi p,
        (P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)) * (r / Real.sqrt (r ^ 2 - p ^ 2))) =
      ∫ p in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi (0 : ℝ), K (p, r) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun p hp => ?_)
    rw [← integral_const_mul, ← integral_const_mul]
    have hsub : Set.Ioi p ⊆ Set.Ioi (0 : ℝ) := fun r hr => lt_trans hp hr
    have hset_r : ∫ r in Set.Ioi (0 : ℝ), K (p, r) = ∫ r in Set.Ioi p, K (p, r) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet hsub ?_
      filter_upwards with r hr
      have hnot : ¬ (p < r) := hr.2
      simp [K, hnot]
    rw [hset_r]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    simp [K, Set.mem_Ioi.mp hr]
  rw [hlhs, integral_integral_swap (f := fun p r => K (p, r)) hK_int]
  have hrhs : ∫ r in Set.Ioi (0 : ℝ), ∫ p in Set.Ioi (0 : ℝ), K (p, r) =
      (4 * Real.pi / 3) * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (P_r r + 2 * P_t r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hset_p : ∫ p in Set.Ioi (0 : ℝ), K (p, r) = ∫ p in Set.Ioo (0 : ℝ) r, K (p, r) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (fun p hp => hp.1) ?_
      filter_upwards with p hp
      have hnot : ¬ (p < r) := fun h => hp.2 ⟨hp.1, h⟩
      simp [K, hnot]
    rw [hset_p]
    have hsplit : ∀ p ∈ Set.Ioo (0 : ℝ) r,
        K (p, r) = (4 * Real.pi * r * P_t r) * (p / Real.sqrt (r ^ 2 - p ^ 2)) +
          (4 * Real.pi * r * (P_r r - P_t r)) *
            (p * (1 - p ^ 2 / r ^ 2) / Real.sqrt (r ^ 2 - p ^ 2)) := by
      intro p hp
      simp only [K, hp.2, ↓reduceIte]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit]
    have hint1 := t01_integrable_p_div_sqrt r hr
    have hint2 : IntegrableOn (fun p => p * (1 - p ^ 2 / r ^ 2) / Real.sqrt (r ^ 2 - p ^ 2))
        (Set.Ioo (0 : ℝ) r) := by
      refine hint1.mono' ?_ ?_
      · exact ((continuousOn_id.mul (continuousOn_const.sub
          ((continuousOn_id.pow 2).div_const (r ^ 2)))).div
          ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
          (fun p hp => by
            have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
            exact ne_of_gt (Real.sqrt_pos.mpr hpos))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        have hpos : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.1, hp.2]
        have h1pr : 0 ≤ 1 - p ^ 2 / r ^ 2 := by
          have : p ^ 2 / r ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hr)).mpr (by nlinarith [hp.1, hp.2])
          linarith
        have h1le : 1 - p ^ 2 / r ^ 2 ≤ 1 := by
          have : 0 ≤ p ^ 2 / r ^ 2 := by positivity
          linarith
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (le_of_lt hp.1) h1pr) (Real.sqrt_nonneg _))]
        exact div_le_div_of_nonneg_right (by nlinarith [hp.1]) (Real.sqrt_nonneg _)
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul,
      t01_inner_p_integral_1 r hr, t01_inner_p_integral_2 r hr]
    ring
  rw [hrhs, hvirial]

/-- Target 01 (Theorem 1 Stages 1–2, Eqs. (2)–(3) & Theorem 2 global scalar virial identity):
Compactly supported symmetrized-gradient LOS chord cancellation (general 1D and rank-2 radial),
exact interior tensor-Jeans polynomial divergence recursion uniqueness, and the global scalar
virial identity linking projected LOS pressure `2π ∫ p Z(p) dp` to `(4π/3) ∫ r³ ν(r) g(r) dr`. -/
theorem t01_los_projection_cancellation_and_interior_recursion :
    (∀ (F F' : ℝ → ℝ) (B : ℝ), 0 < B → Continuous F' →
      (∀ z : ℝ, HasDerivAt F (F' z) z) →
      (∀ z : ℝ, B ≤ |z| → F z = 0) →
      ∫ z : ℝ, F' z = 0) ∧
    (∀ (w : ℝ → ℝ) (B : ℝ), 0 < B → ContDiff ℝ 1 w →
      (∀ r : ℝ, B ≤ r → w r = 0) →
      (∀ p : ℝ, 0 < p →
        ∫ z : ℝ,
          (w (Real.sqrt (p ^ 2 + z ^ 2)) +
            (z ^ 2 / Real.sqrt (p ^ 2 + z ^ 2)) * deriv w (Real.sqrt (p ^ 2 + z ^ 2))) = 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), (w r + r * deriv w r) = 0) ∧
    (∀ (n j : ℕ), 1 ≤ n → j < n →
      (3 + 2 * j + 1) + 2 * (n - j - 1) = 2 * n + 2 ∧ 2 ≤ 2 * (n - j)) ∧
    (∀ (n : ℕ) (Zmax : ℝ) (m₁ m₂ : Fin (n + 1) → ℝ → ℝ) (rhs : Fin n → ℝ → ℝ),
      1 ≤ n → 0 < Zmax →
      (∀ k : Fin (n + 1), ∀ z ∈ Set.Icc 0 Zmax,
        HasDerivAt (m₁ k) (deriv (m₁ k) z) z ∧ HasDerivAt (m₂ k) (deriv (m₂ k) z) z) →
      (∀ z ∈ Set.Icc 0 Zmax, m₁ ⟨n, Nat.lt_succ_self n⟩ z = m₂ ⟨n, Nat.lt_succ_self n⟩ z) →
      (∀ k : Fin (n + 1), m₁ k Zmax = m₂ k Zmax) →
      (∀ j : Fin n, ∀ z ∈ Set.Icc 0 Zmax,
        2 * ((n - j.1 : ℕ) : ℝ) * deriv (m₁ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) z +
          2 * ((j.1 : ℝ) + 1) *
            ((2 * (n : ℝ) + 2) * m₁ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ z +
              2 * z * deriv (m₁ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) z) = rhs j z ∧
        2 * ((n - j.1 : ℕ) : ℝ) * deriv (m₂ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) z +
          2 * ((j.1 : ℝ) + 1) *
            ((2 * (n : ℝ) + 2) * m₂ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ z +
              2 * z * deriv (m₂ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) z) = rhs j z) →
      ∀ k : Fin (n + 1), ∀ z ∈ Set.Icc 0 Zmax, m₁ k z = m₂ k z) ∧
    (∀ (P_r P_t ν g : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      ContinuousOn P_r (Set.Ici 0) → ContinuousOn P_t (Set.Ici 0) →
      ContinuousOn ν (Set.Ici 0) → ContinuousOn g (Set.Ici 0) →
      (∀ r : ℝ, 0 < r →
        HasDerivAt (fun s => s ^ 2 * P_r s) (2 * r * P_t r - r ^ 2 * ν r * g r) r) →
      (∀ r : ℝ, 0 ≤ r →
        |P_r r| ≤ C / (1 + r) ^ 5 ∧ |P_t r| ≤ C / (1 + r) ^ 5 ∧
        |ν r * g r| ≤ C / (1 + r) ^ 6) →
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (P_r r + 2 * P_t r) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * ν r * g r) ∧
      (let Z : ℝ → ℝ := fun p =>
         2 * ∫ r in Set.Ioi p,
           (P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)) * (r / Real.sqrt (r ^ 2 - p ^ 2))
       ∫ p in Set.Ioi (0 : ℝ), 2 * Real.pi * p * Z p =
         (4 * Real.pi / 3) * ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * ν r * g r)) := by
  refine ⟨t01_part1_chord_ftc, t01_part2_radial_chord, ?_, t01_part4_interior_uniqueness, t01_part5_virial⟩
  intro n j hn hj
  omega

end GalaxyAstrometry
