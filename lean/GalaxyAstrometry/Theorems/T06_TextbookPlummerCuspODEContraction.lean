-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Helper Lemmas for Target 06 -/

private lemma t06_plummerU_deriv (r : ℝ) :
    HasDerivAt plummerU (-(r * (plummerU r) ^ 3)) r := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hne : Real.sqrt (1 + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
  have hd_sq : HasDerivAt (fun x => Real.sqrt (1 + x ^ 2)) (r / Real.sqrt (1 + r ^ 2)) r := by
    have h := ((hasDerivAt_pow 2 r).const_add 1).sqrt (ne_of_gt h1r)
    convert h using 1; field_simp; ring
  have hd := hd_sq.inv hne
  have heq : (fun x => Real.sqrt (1 + x ^ 2))⁻¹ = plummerU := by
    ext x; simp [plummerU, one_div]
  rw [heq] at hd
  convert hd using 1
  dsimp [plummerU]
  rw [one_div_pow]
  field_simp

private lemma t06_compactT_deriv (r : ℝ) :
    HasDerivAt compactT ((plummerU r) ^ 3) r := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (le_of_lt h1r)
  have hne : Real.sqrt (1 + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
  have hd := (hasDerivAt_id r).mul (t06_plummerU_deriv r)
  have heq : (id * plummerU) = compactT := rfl
  rw [heq] at hd
  convert hd using 1
  dsimp [plummerU]
  rw [one_div_pow]
  field_simp
  rw [hsq]
  ring

private lemma t06_part1_alg (η r t u z y : ℝ) (hu : u ≠ 0)
    (hru : r * u = t) (hu2 : u ^ 2 = 1 - t ^ 2)
    (hy : y = 1 + η * (1 - t ^ 2) ^ 2 * z)
    (hd : 1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 * y ^ 10 ≠ 0) :
    -((r * u ^ 3 * u ^ 5 + 2 * (η * (u * y) ^ 11)) /
      (u ^ 5 + (1 / 2 : ℝ) * r * (11 * η * (u * y) ^ 10))) =
    -(r * u ^ 3) * y +
      u * (η * (1 - t ^ 2) *
        (t * z - (2 * y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * y ^ 10) /
          (1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 * y ^ 10)) * u ^ 3) := by
  set D : ℝ := 1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 * y ^ 10
  have hD_ne : D ≠ 0 := hd
  have huD_ne : u ^ 5 * D ≠ 0 := mul_ne_zero (pow_ne_zero 5 hu) hD_ne
  have hden_r : u ^ 5 + (1 / 2 : ℝ) * r * (11 * η * (u * y) ^ 10) = u ^ 5 * D := by
    calc u ^ 5 + (1 / 2 : ℝ) * r * (11 * η * (u * y) ^ 10)
        = u ^ 5 + (11 / 2 : ℝ) * η * (r * u) * (u ^ 2) ^ 2 * u ^ 5 * y ^ 10 := by ring
      _ = u ^ 5 * D := by rw [hru, hu2]; dsimp [D]; ring
  have hnum_r : r * u ^ 3 * u ^ 5 + 2 * (η * (u * y) ^ 11) =
      u ^ 7 * (t + 2 * η * (1 - t ^ 2) ^ 2 * y ^ 11) := by
    calc r * u ^ 3 * u ^ 5 + 2 * (η * (u * y) ^ 11)
        = u ^ 7 * ((r * u) + 2 * η * (u ^ 2) ^ 2 * y ^ 11) := by ring
      _ = u ^ 7 * (t + 2 * η * (1 - t ^ 2) ^ 2 * y ^ 11) := by rw [hru, hu2]
  have hru_eq : r * u ^ 3 = u ^ 2 * t := by rw [← hru]; ring
  have hu4_eq : u * (η * (1 - t ^ 2) * (t * z - (2 * y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * y ^ 10) / D) * u ^ 3) =
      u ^ 2 * (η * (1 - t ^ 2) ^ 2 * (t * z - (2 * y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * y ^ 10) / D)) := by
    calc u * (η * (1 - t ^ 2) * (t * z - (2 * y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * y ^ 10) / D) * u ^ 3)
        = u ^ 2 * (η * (1 - t ^ 2) * (u ^ 2) *
            (t * z - (2 * y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * y ^ 10) / D)) := by ring
      _ = _ := by rw [hu2]; ring
  rw [hden_r, hnum_r, hru_eq, hu4_eq]
  apply mul_right_cancel₀ huD_ne
  have hL : -((u ^ 7 * (t + 2 * η * (1 - t ^ 2) ^ 2 * y ^ 11)) / (u ^ 5 * D)) * (u ^ 5 * D) =
      -(u ^ 7 * (t + 2 * η * (1 - t ^ 2) ^ 2 * y ^ 11)) := by
    rw [neg_mul, div_mul_cancel₀ _ huD_ne]
  have hR : (-(u ^ 2 * t) * y +
      u ^ 2 * (η * (1 - t ^ 2) ^ 2 * (t * z - (2 * y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * y ^ 10) / D))) *
      (u ^ 5 * D) =
      u ^ 7 * (-(t * y - η * (1 - t ^ 2) ^ 2 * (t * z)) * D -
        η * (1 - t ^ 2) ^ 2 * (2 * y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * y ^ 10)) := by
    field_simp [hD_ne]; ring
  rw [hL, hR]
  have hcancel : t * y - η * (1 - t ^ 2) ^ 2 * (t * z) = t := by rw [hy]; ring
  rw [hcancel]
  dsimp [D]
  ring

private lemma t06_part1_ode_equiv (η : ℝ) (Z : ℝ → ℝ) (hη : 0 < η)
    (hZ_cont : ContinuousOn Z (Set.Icc 0 1))
    (hZ_fp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t = plummerCuspOp η Z t)
    (hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < 1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 *
        (1 + η * (1 - t ^ 2) ^ 2 * Z t) ^ 10) :
    let Y : ℝ → ℝ := fun t => 1 + η * (1 - t ^ 2) ^ 2 * Z t
    let Ψ : ℝ → ℝ := fun r => plummerU r * Y (compactT r)
    Y 1 = 1 ∧
    ∀ r : ℝ, 0 < r →
      HasDerivAt Ψ
        (-((plummerG0 r * (plummerU r) ^ 5 + 2 * (η * (Ψ r) ^ 11)) /
          ((plummerU r) ^ 5 + (1 / 2 : ℝ) * r * (11 * η * (Ψ r) ^ 10)))) r := by
  dsimp only
  let Y : ℝ → ℝ := fun t => 1 + η * (1 - t ^ 2) ^ 2 * Z t
  let Bfn : ℝ → ℝ := fun a => plummerCuspB η a (Y a)
  have hY_cont : ContinuousOn Y (Set.Icc 0 1) :=
    continuousOn_const.add ((continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)).mul hZ_cont)
  have hB_cont : ContinuousOn Bfn (Set.Icc 0 1) := by
    dsimp [Bfn, plummerCuspB]
    refine ((continuousOn_const.mul (hY_cont.pow 11)).sub
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hY_cont.pow 10))).div ?_ ?_
    · exact continuousOn_const.add
        ((((continuousOn_const.mul continuousOn_id).mul ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)).mul
          (hY_cont.pow 10)))
    · intro a ha; exact ne_of_gt (hden_pos a ha)
  -- For t ∈ [0, 1), (1 - t^2)^(5/2) * Z t = ∫_t^1 (1 - a^2)^(3/2) * Bfn a da
  have hint_eq : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (1 - t ^ 2) ^ (5 / 2 : ℝ) * Z t = ∫ a in t..1, (1 - a ^ 2) ^ (3 / 2 : ℝ) * Bfn a := by
    intro t ht
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have ht_p1 : 0 < 1 + t := by linarith [ht.1]
    have hv_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [hZ_fp t ⟨ht.1, le_of_lt ht.2⟩]
    dsimp [plummerCuspOp]
    -- Substitution a = t + (1 - t) * b, b ∈ [0, 1]
    let φ : ℝ → ℝ := fun b => t + (1 - t) * b
    have hφ_deriv : ∀ b ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (1 - t) b := by
      intro b _
      have h := ((hasDerivAt_id b).const_mul (1 - t)).const_add t
      simpa [φ] using h
    have hcont_f : ContinuousOn (fun a => (1 - a ^ 2) ^ (3 / 2 : ℝ) * Bfn a) (φ '' Set.uIcc 0 1) := by
      have hsub : φ '' Set.uIcc 0 1 ⊆ Set.Icc 0 1 := by
        rintro _ ⟨b, hb, rfl⟩
        rw [Set.uIcc_of_le zero_le_one] at hb
        dsimp [φ]
        exact ⟨by nlinarith [ht.1, ht.2, hb.1], by nlinarith [ht.1, ht.2, hb.2]⟩
      refine (((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
        (fun _ _ => Or.inr (by norm_num))).mul hB_cont).mono hsub
    have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv continuousOn_const hcont_f
    have hφ0 : φ 0 = t := by simp [φ]
    have hφ1 : φ 1 = 1 := by dsimp [φ]; ring
    rw [hφ0, hφ1] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun b hb => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hb
    simp only [Function.comp_apply]
    set a : ℝ := t + (1 - t) * b
    have h1a : 1 - a = (1 - t) * (1 - b) := by dsimp [a]; ring
    have h1a_nn : 0 ≤ 1 - a := by rw [h1a]; exact mul_nonneg (le_of_lt ht1) (by linarith [hb.2])
    have h1ap_nn : 0 ≤ 1 + a := by dsimp [a]; nlinarith [ht.1, ht.2, hb.1]
    have h1a2 : (1 - a ^ 2) ^ (3 / 2 : ℝ) =
        (1 - t) ^ (3 / 2 : ℝ) * (1 - b) ^ (3 / 2 : ℝ) * (1 + a) ^ (3 / 2 : ℝ) := by
      rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring, Real.mul_rpow h1a_nn h1ap_nn,
        h1a, Real.mul_rpow (le_of_lt ht1) (by linarith [hb.2])]
    have hv52 : (1 - t ^ 2) ^ (5 / 2 : ℝ) = (1 - t) ^ (5 / 2 : ℝ) * (1 + t) ^ (5 / 2 : ℝ) := by
      rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
        Real.mul_rpow (le_of_lt ht1) (le_of_lt ht_p1)]
    have h1t52 : (1 - t) ^ (5 / 2 : ℝ) = (1 - t) ^ (3 / 2 : ℝ) * (1 - t) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add ht1, Real.rpow_one]
    have h1tp_ne : (1 + t) ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht_p1 _)
    have hphi_eq : φ b = a := rfl
    rw [hphi_eq, h1a2, hv52, h1t52]
    dsimp [Bfn, Y]
    field_simp [h1tp_ne]
  refine ⟨by ring, ?_⟩
  intro r hr
  set t : ℝ := compactT r
  set u : ℝ := plummerU r
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hu_pos : 0 < u := by dsimp [u, plummerU]; positivity
  have hu2 : u ^ 2 = 1 - t ^ 2 := by
    dsimp [u, t, plummerU, compactT]
    rw [mul_pow, one_div_pow, Real.sq_sqrt (le_of_lt h1r)]
    field_simp; ring
  have hru : r * u = t := rfl
  have ht0 : 0 < t := by dsimp [t, compactT]; positivity
  have ht1 : t < 1 := by
    have : t ^ 2 < 1 := by linarith [sq_pos_of_pos hu_pos]
    nlinarith
  have hv_pos : 0 < 1 - t ^ 2 := by nlinarith
  -- Differentiate (1 - s^2)^(5/2) * Z s = ∫_s^1 (1 - a^2)^(3/2) * Bfn a da at s = t
  let gInt : ℝ → ℝ := fun a => (1 - a ^ 2) ^ (3 / 2 : ℝ) * Bfn a
  have hgInt_cont : ContinuousOn gInt (Set.Icc 0 1) :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
      (fun _ _ => Or.inr (by norm_num))).mul hB_cont
  have hftc : HasDerivAt (fun s => ∫ a in s..1, gInt a) (-(gInt t)) t := by
    have h1 : HasDerivAt (fun s => ∫ a in (0 : ℝ)..s, gInt a) (gInt t) t := by
      refine intervalIntegral.integral_hasDerivAt_right
        ((hgInt_cont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt ht1))).intervalIntegrable_of_Icc
          (le_of_lt ht0)) ?_ (hgInt_cont.continuousAt (Icc_mem_nhds ht0 ht1))
      have hsc : ContinuousOn gInt (Set.Ioo 0 1) := hgInt_cont.mono Set.Ioo_subset_Icc_self
      have hsm := hsc.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioo t
      rwa [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds ht0 ht1)] at hsm
    have h2 := (hasDerivAt_const t (∫ a in (0 : ℝ)..1, gInt a)).sub h1
    rw [zero_sub] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hgInt_cont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hs.2))).intervalIntegrable_of_Icc
        (le_of_lt hs.1))
      ((hgInt_cont.mono (Set.Icc_subset_Icc (le_of_lt hs.1) le_rfl)).intervalIntegrable_of_Icc
        (le_of_lt hs.2))
    simp only [Pi.sub_apply]
    linarith only [hadj]
  have hd_prod : HasDerivAt (fun s => (1 - s ^ 2) ^ (5 / 2 : ℝ) * Z s) (-(gInt t)) t := by
    refine hftc.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    exact hint_eq s ⟨le_of_lt hs.1, hs.2⟩
  -- Deduce HasDerivAt Z at t
  have hd_v52 : HasDerivAt (fun s => (1 - s ^ 2) ^ (5 / 2 : ℝ))
      (-(5 * t * (1 - t ^ 2) ^ (3 / 2 : ℝ))) t := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
    have h2 := h1.rpow_const (p := (5 / 2 : ℝ)) (Or.inl (ne_of_gt hv_pos))
    convert h2 using 1
    have h32 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    rw [h32]; ring
  have hv52_ne : (1 - t ^ 2) ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv_pos _)
  have hd_Z : HasDerivAt Z ((5 * t * Z t - Bfn t) / (1 - t ^ 2)) t := by
    have hq := hd_prod.div hd_v52 hv52_ne
    have hq' : HasDerivAt (fun s => (1 - s ^ 2) ^ (5 / 2 : ℝ) * Z s / (1 - s ^ 2) ^ (5 / 2 : ℝ))
        ((5 * t * Z t - Bfn t) / (1 - t ^ 2)) t := by
      convert hq using 1
      dsimp [gInt]
      have h52 : (1 - t ^ 2) ^ (5 / 2 : ℝ) = (1 - t ^ 2) ^ (3 / 2 : ℝ) * (1 - t ^ 2) := by
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hv_pos, Real.rpow_one]
      have h32_ne : (1 - t ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv_pos _)
      have hv_ne : 1 - t ^ 2 ≠ 0 := ne_of_gt hv_pos
      rw [h52]
      field_simp [h32_ne, hv_ne]
      ring
    refine hq'.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    have hvs : (1 - s ^ 2) ^ (5 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by nlinarith [hs.1, hs.2]) _)
    exact (mul_div_cancel_left₀ (Z s) hvs).symm
  -- Derivative of Y at t
  have hd_Y : HasDerivAt Y (η * (1 - t ^ 2) * (t * Z t - Bfn t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (-(4 * t * (1 - t ^ 2))) t := by
      have h0 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
      have h := h0.pow 2
      convert h using 1; ring
    have hmul : HasDerivAt (fun s => (1 - s ^ 2) ^ 2 * Z s)
        (-(4 * t * (1 - t ^ 2)) * Z t + (1 - t ^ 2) ^ 2 * ((5 * t * Z t - Bfn t) / (1 - t ^ 2))) t :=
      h1.mul hd_Z
    have h2 := (hmul.const_mul η).const_add 1
    have hfun : (fun s => 1 + η * ((1 - s ^ 2) ^ 2 * Z s)) = Y := by
      ext s; dsimp [Y]; ring
    rw [hfun] at h2
    convert h2 using 1
    have hv_ne : 1 - t ^ 2 ≠ 0 := ne_of_gt hv_pos
    field_simp [hv_ne]
    ring
  -- Derivative of Ψ(r) = u * Y(t)
  have hd_Yt : HasDerivAt (Y ∘ compactT) (η * (1 - t ^ 2) * (t * Z t - Bfn t) * u ^ 3) r :=
    hd_Y.comp r (t06_compactT_deriv r)
  have hd_Ψ : HasDerivAt (fun s => plummerU s * Y (compactT s))
      (-(r * u ^ 3) * Y t + u * (η * (1 - t ^ 2) * (t * Z t - Bfn t) * u ^ 3)) r :=
    (t06_plummerU_deriv r).mul hd_Yt
  convert hd_Ψ using 1
  -- Pure algebra: delegate to opaque-y helper lemma (avoids unfolding Y^11)
  have hd_ne : 1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 * (Y t) ^ 10 ≠ 0 :=
    ne_of_gt (hden_pos t ⟨le_of_lt ht0, le_of_lt ht1⟩)
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  exact t06_part1_alg η r t u (Z t) (Y t) hu_ne hru hu2 rfl hd_ne

/-! ### Part 2: Banach Contraction on `C([0, 1])` Closed Ball `‖Z‖_∞ ≤ 5` -/

private lemma t06_kernel_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ b in (0 : ℝ)..1,
      (1 - b) ^ (3 / 2 : ℝ) * (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ) ≤
      6 / 5 := by
  have h1t : 1 ≤ 1 + t := by linarith
  have hden : 1 ≤ (1 + t) ^ (5 / 2 : ℝ) := Real.one_le_rpow h1t (by norm_num)
  have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  have hcont_l : ContinuousOn
      (fun b => (1 - b) ^ (3 / 2 : ℝ) * (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ))
      (Set.Icc 0 1) := by
    refine (((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr (by norm_num))).mul
      ((continuousOn_const.add (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).rpow_const
        (fun _ _ => Or.inr (by norm_num)))).div_const _
  have hcont_r : ContinuousOn (fun b : ℝ => 3 * (1 - b) ^ (3 / 2 : ℝ)) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      (fun _ _ => Or.inr (by norm_num)))
  have hle : ∫ b in (0 : ℝ)..1,
      (1 - b) ^ (3 / 2 : ℝ) * (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ) ≤
      ∫ b in (0 : ℝ)..1, 3 * (1 - b) ^ (3 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_l.intervalIntegrable_of_Icc zero_le_one)
      (hcont_r.intervalIntegrable_of_Icc zero_le_one) (fun b hb => ?_)
    have ha_le1 : t + (1 - t) * b ≤ 1 := by nlinarith [ht0, ht1, hb.1, hb.2]
    have ha_nn : 0 ≤ t + (1 - t) * b := by nlinarith [ht0, ht1, hb.1, hb.2]
    have h1a : (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) ≤ 3 :=
      le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) h232
    have h1b_nn : 0 ≤ (1 - b) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hb.2]) _
    calc (1 - b) ^ (3 / 2 : ℝ) * (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ)
        ≤ (1 - b) ^ (3 / 2 : ℝ) * (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) :=
          div_le_self (mul_nonneg h1b_nn (Real.rpow_nonneg (by linarith) _)) hden
      _ ≤ (1 - b) ^ (3 / 2 : ℝ) * 3 := mul_le_mul_of_nonneg_left h1a h1b_nn
      _ = 3 * (1 - b) ^ (3 / 2 : ℝ) := mul_comm _ _
  have hval : ∫ b in (0 : ℝ)..1, 3 * (1 - b) ^ (3 / 2 : ℝ) = 6 / 5 := by
    rw [intervalIntegral.integral_const_mul]
    have hsub : ∫ b in (0 : ℝ)..1, (1 - b) ^ (3 / 2 : ℝ) = ∫ u in (0 : ℝ)..1, u ^ (3 / 2 : ℝ) := by
      simpa using intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (3 / 2 : ℝ)) (1 : ℝ) (a := 0) (b := 1)
    rw [hsub, integral_rpow (Or.inl (by norm_num))]
    norm_num
  linarith

private lemma t06_pow_sub_bound (k : ℕ) (x y : ℝ) (hx : |x| ≤ 11 / 10) (hy : |y| ≤ 11 / 10) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * (11 / 10 : ℝ) ^ (k - 1) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [h1]
    have htri : |x * (x ^ k - y ^ k) + (x - y) * y ^ k| ≤
        |x| * |x ^ k - y ^ k| + |x - y| * |y| ^ k := by
      calc |x * (x ^ k - y ^ k) + (x - y) * y ^ k|
          ≤ |x * (x ^ k - y ^ k)| + |(x - y) * y ^ k| := abs_add_le _ _
        _ = |x| * |x ^ k - y ^ k| + |x - y| * |y| ^ k := by rw [abs_mul, abs_mul, abs_pow]
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : (k + 1 + 1 : ℕ) - 1 = k + 1 := rfl
      have hk0 : (k + 1 : ℕ) - 1 = k := rfl
      rw [hk1]
      rw [hk0] at ih
      have hterm1 : |x| * |x ^ (k + 1) - y ^ (k + 1)| ≤
          ((k + 1 : ℕ) : ℝ) * (11 / 10 : ℝ) ^ (k + 1) * |x - y| := by
        calc |x| * |x ^ (k + 1) - y ^ (k + 1)|
            ≤ (11 / 10 : ℝ) * (((k + 1 : ℕ) : ℝ) * (11 / 10 : ℝ) ^ k * |x - y|) :=
              mul_le_mul hx ih (abs_nonneg _) (by norm_num)
          _ = ((k + 1 : ℕ) : ℝ) * (11 / 10 : ℝ) ^ (k + 1) * |x - y| := by rw [pow_succ]; ring
      have hterm2 : |x - y| * |y| ^ (k + 1) ≤ (11 / 10 : ℝ) ^ (k + 1) * |x - y| := by
        have hp := pow_le_pow_left₀ (abs_nonneg y) hy (k + 1)
        nlinarith [abs_nonneg (x - y)]
      push_cast at hterm1 ⊢
      linarith

private lemma t06_B_abs (η a Y : ℝ) (hη0 : 0 < η) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hY : |Y - 1| ≤ 1 / 1000) :
    |plummerCuspB η a Y| ≤ 4 ∧
    1 ≤ 1 + (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 * Y ^ 10 := by
  have hY_lo : 999 / 1000 ≤ Y := by linarith [(abs_le.mp hY).1]
  have hY_hi : Y ≤ 1001 / 1000 := by linarith [(abs_le.mp hY).2]
  have hY0 : 0 ≤ Y := by linarith
  have hY10_le : Y ^ 10 ≤ 102 / 100 := by
    calc Y ^ 10 ≤ (1001 / 1000 : ℝ) ^ 10 := pow_le_pow_left₀ hY0 hY_hi 10
      _ ≤ 102 / 100 := by norm_num
  have hY11_le : Y ^ 11 ≤ 103 / 100 := by
    calc Y ^ 11 ≤ (1001 / 1000 : ℝ) ^ 11 := pow_le_pow_left₀ hY0 hY_hi 11
      _ ≤ 103 / 100 := by norm_num
  have hY10_ge : 98 / 100 ≤ Y ^ 10 := by
    calc (98 / 100 : ℝ) ≤ (999 / 1000 : ℝ) ^ 10 := by norm_num
      _ ≤ Y ^ 10 := pow_le_pow_left₀ (by norm_num) hY_lo 10
  have hY11_ge : 98 / 100 ≤ Y ^ 11 := by
    calc (98 / 100 : ℝ) ≤ (999 / 1000 : ℝ) ^ 11 := by norm_num
      _ ≤ Y ^ 11 := pow_le_pow_left₀ (by norm_num) hY_lo 11
  have hden_ge : 1 ≤ 1 + (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 * Y ^ 10 := by
    have : 0 ≤ (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 * Y ^ 10 := by positivity
    linarith
  refine ⟨?_, hden_ge⟩
  dsimp [plummerCuspB]
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 + (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 * Y ^ 10)]
  refine le_trans (div_le_self (abs_nonneg _) hden_ge) ?_
  have ha2_le : a ^ 2 ≤ 1 := by nlinarith
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma t06_B_lip (η a Y₁ Y₂ : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 10000)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hY₁ : |Y₁ - 1| ≤ 1 / 1000) (hY₂ : |Y₂ - 1| ≤ 1 / 1000) :
    |plummerCuspB η a Y₁ - plummerCuspB η a Y₂| ≤ 250 * |Y₁ - Y₂| := by
  have h1 := t06_B_abs η a Y₁ hη0 ha0 ha1 hY₁
  have h2 := t06_B_abs η a Y₂ hη0 ha0 ha1 hY₂
  set D₁ : ℝ := 1 + (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 * Y₁ ^ 10
  set D₂ : ℝ := 1 + (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 * Y₂ ^ 10
  set N₁ : ℝ := 2 * Y₁ ^ 11 - (11 / 2 : ℝ) * a ^ 2 * Y₁ ^ 10
  set N₂ : ℝ := 2 * Y₂ ^ 11 - (11 / 2 : ℝ) * a ^ 2 * Y₂ ^ 10
  have hY₁_abs : |Y₁| ≤ 11 / 10 := by
    rw [abs_le]; exact ⟨by linarith [(abs_le.mp hY₁).1], by linarith [(abs_le.mp hY₁).2]⟩
  have hY₂_abs : |Y₂| ≤ 11 / 10 := by
    rw [abs_le]; exact ⟨by linarith [(abs_le.mp hY₂).1], by linarith [(abs_le.mp hY₂).2]⟩
  have hp10 := t06_pow_sub_bound 10 Y₁ Y₂ hY₁_abs hY₂_abs
  have hp11 := t06_pow_sub_bound 11 Y₁ Y₂ hY₁_abs hY₂_abs
  have h10_num : (10 : ℝ) * (11 / 10 : ℝ) ^ 9 ≤ 25 := by norm_num
  have h11_num : (11 : ℝ) * (11 / 10 : ℝ) ^ 10 ≤ 30 := by norm_num
  have hY10_diff : |Y₁ ^ 10 - Y₂ ^ 10| ≤ 25 * |Y₁ - Y₂| := by
    have : (10 : ℝ) * (11 / 10 : ℝ) ^ (10 - 1) * |Y₁ - Y₂| ≤ 25 * |Y₁ - Y₂| :=
      mul_le_mul_of_nonneg_right (by simpa using h10_num) (abs_nonneg _)
    exact le_trans (by simpa using hp10) this
  have hY11_diff : |Y₁ ^ 11 - Y₂ ^ 11| ≤ 30 * |Y₁ - Y₂| := by
    have : (11 : ℝ) * (11 / 10 : ℝ) ^ (11 - 1) * |Y₁ - Y₂| ≤ 30 * |Y₁ - Y₂| :=
      mul_le_mul_of_nonneg_right (by simpa using h11_num) (abs_nonneg _)
    exact le_trans (by simpa using hp11) this
  have hN_diff : |N₁ - N₂| ≤ 200 * |Y₁ - Y₂| := by
    have hrew : N₁ - N₂ = 2 * (Y₁ ^ 11 - Y₂ ^ 11) - ((11 / 2 : ℝ) * a ^ 2) * (Y₁ ^ 10 - Y₂ ^ 10) := by
      dsimp [N₁, N₂]; ring
    rw [hrew]
    have ha2 : (11 / 2 : ℝ) * a ^ 2 ≤ 11 / 2 := by nlinarith
    calc |2 * (Y₁ ^ 11 - Y₂ ^ 11) - ((11 / 2 : ℝ) * a ^ 2) * (Y₁ ^ 10 - Y₂ ^ 10)|
        ≤ |2 * (Y₁ ^ 11 - Y₂ ^ 11)| + |((11 / 2 : ℝ) * a ^ 2) * (Y₁ ^ 10 - Y₂ ^ 10)| := abs_sub _ _
      _ = 2 * |Y₁ ^ 11 - Y₂ ^ 11| + ((11 / 2 : ℝ) * a ^ 2) * |Y₁ ^ 10 - Y₂ ^ 10| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (11 / 2 : ℝ) * a ^ 2)]
      _ ≤ 2 * (30 * |Y₁ - Y₂|) + (11 / 2) * (25 * |Y₁ - Y₂|) := by
          have := mul_le_mul ha2 hY10_diff (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 200 * |Y₁ - Y₂| := by linarith [abs_nonneg (Y₁ - Y₂)]
  have hD_diff : |D₁ - D₂| ≤ 1 * |Y₁ - Y₂| := by
    have hrew : D₁ - D₂ = ((11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2) * (Y₁ ^ 10 - Y₂ ^ 10) := by
      dsimp [D₁, D₂]; ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    have hv0 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hv1 : 1 - a ^ 2 ≤ 1 := by nlinarith
    have hv : (1 - a ^ 2) ^ 2 ≤ 1 := by nlinarith
    have hav : a * (1 - a ^ 2) ^ 2 ≤ 1 := by nlinarith
    have hc : (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 ≤ 1 / 100 := by nlinarith
    have h1' : ((11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2) * |Y₁ ^ 10 - Y₂ ^ 10| ≤
        (1 / 100 : ℝ) * (25 * |Y₁ - Y₂|) :=
      mul_le_mul hc hY10_diff (abs_nonneg _) (by norm_num)
    linarith [abs_nonneg (Y₁ - Y₂)]
  have hD1_ge : 1 ≤ D₁ := h1.2
  have hD2_ge : 1 ≤ D₂ := h2.2
  have hN2_bd : |N₂ / D₂| ≤ 4 := h2.1
  have hrew_diff : plummerCuspB η a Y₁ - plummerCuspB η a Y₂ =
      (N₁ - N₂) / D₁ - (N₂ / D₂) * ((D₁ - D₂) / D₁) := by
    dsimp [plummerCuspB, N₁, N₂, D₁, D₂]
    have hne1 : D₁ ≠ 0 := by linarith
    have hne2 : D₂ ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  rw [hrew_diff]
  calc |(N₁ - N₂) / D₁ - (N₂ / D₂) * ((D₁ - D₂) / D₁)|
      ≤ |(N₁ - N₂) / D₁| + |(N₂ / D₂) * ((D₁ - D₂) / D₁)| := abs_sub _ _
    _ = |N₁ - N₂| / D₁ + |N₂ / D₂| * (|D₁ - D₂| / D₁) := by
        rw [abs_div (N₁ - N₂), abs_mul, abs_div (D₁ - D₂), abs_of_pos (by linarith : 0 < D₁)]
    _ ≤ |N₁ - N₂| + 4 * |D₁ - D₂| := by
        have ha : |N₁ - N₂| / D₁ ≤ |N₁ - N₂| := div_le_self (abs_nonneg _) hD1_ge
        have hb : |D₁ - D₂| / D₁ ≤ |D₁ - D₂| := div_le_self (abs_nonneg _) hD1_ge
        have hc : |N₂ / D₂| * (|D₁ - D₂| / D₁) ≤ 4 * |D₁ - D₂| :=
          mul_le_mul hN2_bd hb (by positivity) (by norm_num)
        linarith
    _ ≤ 250 * |Y₁ - Y₂| := by linarith [abs_nonneg (Y₁ - Y₂)]

private lemma t06_kernel_cont_b (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 10000)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 5)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousOn (fun b : ℝ =>
      ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ)) *
        plummerCuspB η (t + (1 - t) * b) (1 + η * (1 - (t + (1 - t) * b) ^ 2) ^ 2 * g (t + (1 - t) * b)))
      (Set.Icc 0 1) := by
  intro b hb
  set a : ℝ := t + (1 - t) * b
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [a]; nlinarith [ht0, ht1, hb.1], by dsimp [a]; nlinarith [ht0, ht1, hb.2]⟩
  have hY_close : |(1 + η * (1 - a ^ 2) ^ 2 * g a) - 1| ≤ 1 / 1000 := by
    have hv0 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
    have hv1 : 1 - a ^ 2 ≤ 1 := by nlinarith [ha_mem.1, ha_mem.2]
    have hv : (1 - a ^ 2) ^ 2 ≤ 1 := by nlinarith
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hη0, abs_of_nonneg (sq_nonneg _)]
    have h1 : η * (1 - a ^ 2) ^ 2 ≤ 1 / 10000 := by nlinarith
    have h2 := mul_le_mul h1 (hg_bd a ha_mem) (abs_nonneg _) (by norm_num)
    linarith
  have hden : 0 < 1 + (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 *
      (1 + η * (1 - a ^ 2) ^ 2 * g a) ^ 10 :=
    lt_of_lt_of_le zero_lt_one (t06_B_abs η a _ hη0 ha_mem.1 ha_mem.2 hY_close).2
  have hca : Continuous (fun b : ℝ => t + (1 - t) * b) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hcY : Continuous (fun b : ℝ =>
      1 + η * (1 - (t + (1 - t) * b) ^ 2) ^ 2 * g (t + (1 - t) * b)) :=
    continuous_const.add ((continuous_const.mul ((continuous_const.sub (hca.pow 2)).pow 2)).mul
      (hg_cont.comp hca))
  have hcB : ContinuousAt (fun b : ℝ =>
      plummerCuspB η (t + (1 - t) * b)
        (1 + η * (1 - (t + (1 - t) * b) ^ 2) ^ 2 * g (t + (1 - t) * b))) b := by
    dsimp [plummerCuspB]
    refine ((continuousAt_const.mul (hcY.continuousAt.pow 11)).sub
      ((continuousAt_const.mul (hca.continuousAt.pow 2)).mul (hcY.continuousAt.pow 10))).div ?_ (ne_of_gt hden)
    exact continuousAt_const.add
      ((((continuousAt_const.mul hca.continuousAt).mul
        ((continuousAt_const.sub (hca.continuousAt.pow 2)).pow 2)).mul (hcY.continuousAt.pow 10)))
  have hcK : Continuous (fun b : ℝ =>
      (1 - b) ^ (3 / 2 : ℝ) * (1 + (t + (1 - t) * b)) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ)) :=
    (((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num))).mul
      ((continuous_const.add hca).rpow_const (fun _ => Or.inr (by norm_num)))).div_const _
  exact (hcK.continuousAt.mul hcB).continuousWithinAt

private lemma t06_opFun_cont (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 10000)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 5) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 => plummerCuspOp η g t.1) := by
  let I : Type := Set.Icc (0 : ℝ) 1
  let cl : ℝ → ℝ := fun b => max 0 (min 1 b)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ b : ℝ, cl b ∈ Set.Icc (0 : ℝ) 1 := fun b =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_eq : ∀ b ∈ Set.Icc (0 : ℝ) 1, cl b = b := fun b hb => by
    dsimp [cl]; rw [min_eq_right hb.2, max_eq_right hb.1]
  let K : I × ℝ → ℝ := fun q =>
    let b' : ℝ := cl q.2
    let a : ℝ := q.1.1 + (1 - q.1.1) * b'
    ((1 - b') ^ (3 / 2 : ℝ) * (1 + a) ^ (3 / 2 : ℝ) / (1 + q.1.1) ^ (5 / 2 : ℝ)) *
      plummerCuspB η a (1 + η * (1 - a ^ 2) ^ 2 * g a)
  have hK_cont : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro q
    set b' : ℝ := cl q.2
    have hb' : b' ∈ Set.Icc (0 : ℝ) 1 := hcl_mem q.2
    set a : ℝ := q.1.1 + (1 - q.1.1) * b'
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [a]; nlinarith [q.1.2.1, q.1.2.2, hb'.1],
       by dsimp [a]; nlinarith [q.1.2.1, q.1.2.2, hb'.2]⟩
    have hY_close : |(1 + η * (1 - a ^ 2) ^ 2 * g a) - 1| ≤ 1 / 1000 := by
      have hv0 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
      have hv1 : 1 - a ^ 2 ≤ 1 := by nlinarith [ha_mem.1, ha_mem.2]
      have hv : (1 - a ^ 2) ^ 2 ≤ 1 := by nlinarith
      rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hη0, abs_of_nonneg (sq_nonneg _)]
      have h1 : η * (1 - a ^ 2) ^ 2 ≤ 1 / 10000 := by nlinarith
      have h2 := mul_le_mul h1 (hg_bd a ha_mem) (abs_nonneg _) (by norm_num)
      linarith only [h2]
    have hden : 0 < 1 + (11 / 2 : ℝ) * η * a * (1 - a ^ 2) ^ 2 *
        (1 + η * (1 - a ^ 2) ^ 2 * g a) ^ 10 :=
      lt_of_lt_of_le zero_lt_one (t06_B_abs η a _ hη0 ha_mem.1 ha_mem.2 hY_close).2
    have h1t : 0 < 1 + q.1.1 := add_pos_of_pos_of_nonneg zero_lt_one q.1.2.1
    have h1 : Continuous (fun p : I × ℝ => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : I × ℝ => cl p.2) := hcl_cont.comp continuous_snd
    have hca : Continuous (fun p : I × ℝ => p.1.1 + (1 - p.1.1) * cl p.2) :=
      h1.add ((continuous_const.sub h1).mul h2)
    have hcY : Continuous (fun p : I × ℝ =>
        1 + η * (1 - (p.1.1 + (1 - p.1.1) * cl p.2) ^ 2) ^ 2 * g (p.1.1 + (1 - p.1.1) * cl p.2)) :=
      continuous_const.add ((continuous_const.mul ((continuous_const.sub (hca.pow 2)).pow 2)).mul
        (hg_cont.comp hca))
    have hcB : ContinuousAt (fun p : I × ℝ =>
        plummerCuspB η (p.1.1 + (1 - p.1.1) * cl p.2)
          (1 + η * (1 - (p.1.1 + (1 - p.1.1) * cl p.2) ^ 2) ^ 2 * g (p.1.1 + (1 - p.1.1) * cl p.2))) q := by
      dsimp [plummerCuspB]
      refine ((continuousAt_const.mul (hcY.continuousAt.pow 11)).sub
        ((continuousAt_const.mul (hca.continuousAt.pow 2)).mul (hcY.continuousAt.pow 10))).div ?_ (ne_of_gt hden)
      exact continuousAt_const.add
        ((((continuousAt_const.mul hca.continuousAt).mul
          ((continuousAt_const.sub (hca.continuousAt.pow 2)).pow 2)).mul (hcY.continuousAt.pow 10)))
    have hcK1 : ContinuousAt (fun p : I × ℝ =>
        (1 - cl p.2) ^ (3 / 2 : ℝ) * (1 + (p.1.1 + (1 - p.1.1) * cl p.2)) ^ (3 / 2 : ℝ) /
          (1 + p.1.1) ^ (5 / 2 : ℝ)) q := by
      have hp1 : Continuous (fun p : I × ℝ => (1 - cl p.2) ^ (3 / 2 : ℝ)) :=
        (continuous_const.sub h2).rpow_const (fun _ => Or.inr (by norm_num))
      have hp2 : Continuous (fun p : I × ℝ => (1 + (p.1.1 + (1 - p.1.1) * cl p.2)) ^ (3 / 2 : ℝ)) :=
        (continuous_const.add hca).rpow_const (fun _ => Or.inr (by norm_num))
      have hp3 : Continuous (fun p : I × ℝ => (1 + (p.1 : ℝ)) ^ (5 / 2 : ℝ)) :=
        (continuous_const.add h1).rpow_const (fun _ => Or.inr (by norm_num))
      exact (hp1.continuousAt.mul hp2.continuousAt).div hp3.continuousAt
        (ne_of_gt (Real.rpow_pos_of_pos h1t _))
    exact hcK1.mul hcB
  have hcont_ext : Continuous (fun t : I => ∫ b in (0 : ℝ)..1, K (t, b)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (t : I) (b : ℝ) => K (t, b)) (a₀ := 0) (b₀ := 1) hK_cont
  have heq : (fun t : I => ∫ b in (0 : ℝ)..1, K (t, b)) =
      fun t : I => plummerCuspOp η g t.1 := by
    ext t
    dsimp [plummerCuspOp]
    refine intervalIntegral.integral_congr (fun b hb => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hb
    dsimp [K]
    rw [hcl_eq b hb]
  rwa [heq] at hcont_ext

private lemma t06_part2_contraction :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
        ∃ Z : ℝ → ℝ,
          ContinuousOn Z (Set.Icc 0 1) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, |Z t| ≤ 5 ∧ Z t = plummerCuspOp η Z t) ∧
          (∀ Z₂ : ℝ → ℝ, ContinuousOn Z₂ (Set.Icc 0 1) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, |Z₂ t| ≤ 5 ∧ Z₂ t = plummerCuspOp η Z₂ t) →
            ∀ t ∈ Set.Icc (0 : ℝ) 1, Z₂ t = Z t) ∧
          let Y : ℝ → ℝ := fun t => 1 + η * (1 - t ^ 2) ^ 2 * Z t
          let G : ℝ → ℝ := fun t => t + η * (1 - t ^ 2) ^ 2 * plummerCuspB η t (Y t)
          0 < Y 0 ∧ Y 1 = 1 ∧ G 1 = 1 ∧ G 0 = 2 * η * (Y 0) ^ 11 ∧ 0 < G 0 ∧
          Tendsto (fun t => G t / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine ⟨1 / 10000, by norm_num, ?_⟩
  intro η hη
  have hη0 : 0 < η := hη.1
  have hη1 : η < 1 / 10000 := hη.2
  let I : Type := Set.Icc (0 : ℝ) 1
  let Ball : Set C(I, ℝ) := Metric.closedBall 0 5
  have hBall_closed : IsClosed Ball := Metric.isClosed_closedBall
  have : CompleteSpace Ball := hBall_closed.completeSpace_coe
  have : Nonempty Ball := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let clamp : ℝ → I := fun x => ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hclamp_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, (clamp x : ℝ) = x := by
    intro x hx; dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hf_bd : ∀ (f : Ball) (x : ℝ), |f.1 (clamp x)| ≤ 5 := by
    intro f x
    have h := f.2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact le_trans (ContinuousMap.norm_coe_le_norm f.1 (clamp x)) h
  have hY_close : ∀ (f : Ball) (a : I),
      |(1 + η * (1 - (a : ℝ) ^ 2) ^ 2 * f.1 a) - 1| ≤ 1 / 1000 := by
    intro f a
    have hf5 : |f.1 a| ≤ 5 := by
      have h := f.2
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact le_trans (ContinuousMap.norm_coe_le_norm f.1 a) h
    have hv0 : 0 ≤ 1 - (a : ℝ) ^ 2 := by nlinarith [a.2.1, a.2.2]
    have hv1 : 1 - (a : ℝ) ^ 2 ≤ 1 := by nlinarith [a.2.1, a.2.2]
    have hv : (1 - (a : ℝ) ^ 2) ^ 2 ≤ 1 := by nlinarith
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hη0, abs_of_nonneg (sq_nonneg _)]
    have h1 : η * (1 - (a : ℝ) ^ 2) ^ 2 ≤ 1 / 10000 := by nlinarith
    have h2 : η * (1 - (a : ℝ) ^ 2) ^ 2 * |f.1 a| ≤ (1 / 10000 : ℝ) * 5 :=
      mul_le_mul h1 hf5 (abs_nonneg _) (by norm_num)
    linarith
  let opFun : Ball → I → ℝ := fun f t => plummerCuspOp η (fun x => f.1 (clamp x)) t.1
  have hopFun_cont : ∀ f : Ball, Continuous (opFun f) := fun f =>
    t06_opFun_cont η hη0 hη1 (fun x => f.1 (clamp x)) (f.1.continuous.comp hclamp_cont)
      (fun x _ => hf_bd f x)
  have hopFun_mem : ∀ f : Ball, ContinuousMap.mk (opFun f) (hopFun_cont f) ∈ Ball := by
    intro f
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (ContinuousMap.norm_le _ (by norm_num)).mpr (fun t => ?_)
    change |plummerCuspOp η (fun x => f.1 (clamp x)) t.1| ≤ 5
    dsimp only [plummerCuspOp]
    have hcont_int := t06_kernel_cont_b η hη0 hη1 (fun x => f.1 (clamp x))
      (f.1.continuous.comp hclamp_cont) (fun x _ => hf_bd f x) t.1 t.2.1 t.2.2
    have hcont_r : ContinuousOn (fun b : ℝ =>
        4 * ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)))
        (Set.Icc 0 1) :=
      continuousOn_const.mul ((((continuousOn_const.sub continuousOn_id).rpow_const
        (fun _ _ => Or.inr (by norm_num))).mul
        ((continuousOn_const.add (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).rpow_const
          (fun _ _ => Or.inr (by norm_num)))).div_const _)
    have hle : |∫ b in (0 : ℝ)..1,
        ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)) *
          plummerCuspB η (t.1 + (1 - t.1) * b)
            (1 + η * (1 - (t.1 + (1 - t.1) * b) ^ 2) ^ 2 * f.1 (clamp (t.1 + (1 - t.1) * b)))| ≤
        ∫ b in (0 : ℝ)..1,
          4 * ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)) := by
      calc |∫ b in (0 : ℝ)..1, _|
          = ‖∫ b in (0 : ℝ)..1, _‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ b in (0 : ℝ)..1, ‖_‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ b in (0 : ℝ)..1, 4 * ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) /
              (1 + t.1) ^ (5 / 2 : ℝ)) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hcont_int.norm.intervalIntegrable_of_Icc zero_le_one)
              (hcont_r.intervalIntegrable_of_Icc zero_le_one) (fun b hb => ?_)
            have ha_mem : t.1 + (1 - t.1) * b ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by nlinarith [t.2.1, t.2.2, hb.1], by nlinarith [t.2.1, t.2.2, hb.2]⟩
            have hclose := hY_close f (clamp (t.1 + (1 - t.1) * b))
            rw [hclamp_mem _ ha_mem] at hclose
            have hB4 := (t06_B_abs η _ _ hη0 ha_mem.1 ha_mem.2 hclose).1
            have hk_nn : 0 ≤ (1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) /
                (1 + t.1) ^ (5 / 2 : ℝ) := by
              have h1 := Real.rpow_nonneg (by linarith [hb.2] : 0 ≤ 1 - b) (3 / 2 : ℝ)
              have h2 := Real.rpow_nonneg (by linarith [ha_mem.1] : 0 ≤ 1 + (t.1 + (1 - t.1) * b)) (3 / 2 : ℝ)
              have h3 := Real.rpow_nonneg (by linarith [t.2.1] : 0 ≤ 1 + t.1) (5 / 2 : ℝ)
              positivity
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
            nlinarith
    rw [intervalIntegral.integral_const_mul] at hle
    have hkb := t06_kernel_bound t.1 t.2.1 t.2.2
    linarith
  let T : Ball → Ball := fun f => ⟨⟨opFun f, hopFun_cont f⟩, hopFun_mem f⟩
  have hT_contr : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun f₁ f₂ => ?_)⟩
    change dist (T f₁).1 (T f₂).1 ≤ (1 / 2 : ℝ) * dist f₁.1 f₂.1
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr (fun t => ?_)
    change |plummerCuspOp η (fun x => f₁.1 (clamp x)) t.1 -
      plummerCuspOp η (fun x => f₂.1 (clamp x)) t.1| ≤ (1 / 2 : ℝ) * ‖f₁.1 - f₂.1‖
    have hcont_i : ∀ (f : Ball), ContinuousOn (fun b : ℝ =>
        ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)) *
          plummerCuspB η (t.1 + (1 - t.1) * b)
            (1 + η * (1 - (t.1 + (1 - t.1) * b) ^ 2) ^ 2 * f.1 (clamp (t.1 + (1 - t.1) * b))))
        (Set.Icc 0 1) := fun f =>
      t06_kernel_cont_b η hη0 hη1 (fun x => f.1 (clamp x))
        (f.1.continuous.comp hclamp_cont) (fun x _ => hf_bd f x) t.1 t.2.1 t.2.2
    dsimp [plummerCuspOp]
    rw [← intervalIntegral.integral_sub
      ((hcont_i f₁).intervalIntegrable_of_Icc zero_le_one)
      ((hcont_i f₂).intervalIntegrable_of_Icc zero_le_one)]
    have hcont_r : ContinuousOn (fun b : ℝ =>
        (250 * η * ‖f₁.1 - f₂.1‖) *
          ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)))
        (Set.Icc 0 1) :=
      continuousOn_const.mul ((((continuousOn_const.sub continuousOn_id).rpow_const
        (fun _ _ => Or.inr (by norm_num))).mul
        ((continuousOn_const.add (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).rpow_const
          (fun _ _ => Or.inr (by norm_num)))).div_const _)
    have hle : |∫ b in (0 : ℝ)..1,
        (((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)) *
          plummerCuspB η (t.1 + (1 - t.1) * b)
            (1 + η * (1 - (t.1 + (1 - t.1) * b) ^ 2) ^ 2 * f₁.1 (clamp (t.1 + (1 - t.1) * b))) -
        ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)) *
          plummerCuspB η (t.1 + (1 - t.1) * b)
            (1 + η * (1 - (t.1 + (1 - t.1) * b) ^ 2) ^ 2 * f₂.1 (clamp (t.1 + (1 - t.1) * b))))| ≤
        ∫ b in (0 : ℝ)..1, (250 * η * ‖f₁.1 - f₂.1‖) *
          ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)) := by
      calc |∫ b in (0 : ℝ)..1, _|
          = ‖∫ b in (0 : ℝ)..1, _‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ b in (0 : ℝ)..1, ‖_‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ b in (0 : ℝ)..1, (250 * η * ‖f₁.1 - f₂.1‖) *
              ((1 - b) ^ (3 / 2 : ℝ) * (1 + (t.1 + (1 - t.1) * b)) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ)) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((hcont_i f₁).sub (hcont_i f₂)).norm.intervalIntegrable_of_Icc zero_le_one)
              (hcont_r.intervalIntegrable_of_Icc zero_le_one) (fun b hb => ?_)
            set a : ℝ := t.1 + (1 - t.1) * b
            have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by dsimp [a]; nlinarith [t.2.1, t.2.2, hb.1], by dsimp [a]; nlinarith [t.2.1, t.2.2, hb.2]⟩
            have hc1 := hY_close f₁ (clamp a); rw [hclamp_mem _ ha_mem] at hc1
            have hc2 := hY_close f₂ (clamp a); rw [hclamp_mem _ ha_mem] at hc2
            have hlip := t06_B_lip η a _ _ hη0 hη1 ha_mem.1 ha_mem.2 hc1 hc2
            have hYdiff : |(1 + η * (1 - a ^ 2) ^ 2 * f₁.1 (clamp a)) -
                (1 + η * (1 - a ^ 2) ^ 2 * f₂.1 (clamp a))| ≤ η * ‖f₁.1 - f₂.1‖ := by
              have hrew : (1 + η * (1 - a ^ 2) ^ 2 * f₁.1 (clamp a)) -
                  (1 + η * (1 - a ^ 2) ^ 2 * f₂.1 (clamp a)) =
                  η * (1 - a ^ 2) ^ 2 * (f₁.1 - f₂.1) (clamp a) := by simp; ring
              rw [hrew, abs_mul, abs_mul, abs_of_pos hη0, abs_of_nonneg (sq_nonneg _)]
              have hv0 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
              have hv1 : 1 - a ^ 2 ≤ 1 := by nlinarith [ha_mem.1, ha_mem.2]
              have hv : (1 - a ^ 2) ^ 2 ≤ 1 := by nlinarith
              have hnf : |(f₁.1 - f₂.1) (clamp a)| ≤ ‖f₁.1 - f₂.1‖ :=
                ContinuousMap.norm_coe_le_norm (f₁.1 - f₂.1) (clamp a)
              have h1 : η * (1 - a ^ 2) ^ 2 ≤ η := by nlinarith
              exact mul_le_mul h1 hnf (abs_nonneg _) (le_of_lt hη0)
            have hk_nn : 0 ≤ (1 - b) ^ (3 / 2 : ℝ) * (1 + a) ^ (3 / 2 : ℝ) / (1 + t.1) ^ (5 / 2 : ℝ) := by
              have h1 := Real.rpow_nonneg (by linarith [hb.2] : 0 ≤ 1 - b) (3 / 2 : ℝ)
              have h2 := Real.rpow_nonneg (by linarith [ha_mem.1] : 0 ≤ 1 + a) (3 / 2 : ℝ)
              have h3 := Real.rpow_nonneg (by linarith [t.2.1] : 0 ≤ 1 + t.1) (5 / 2 : ℝ)
              positivity
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hk_nn]
            have hprod : |plummerCuspB η a (1 + η * (1 - a ^ 2) ^ 2 * f₁.1 (clamp a)) -
                plummerCuspB η a (1 + η * (1 - a ^ 2) ^ 2 * f₂.1 (clamp a))| ≤
                250 * η * ‖f₁.1 - f₂.1‖ := by linarith
            nlinarith
    rw [intervalIntegral.integral_const_mul] at hle
    have hkb := t06_kernel_bound t.1 t.2.1 t.2.2
    have hcoeff : (250 * η * ‖f₁.1 - f₂.1‖) * (6 / 5 : ℝ) ≤ (1 / 2 : ℝ) * ‖f₁.1 - f₂.1‖ := by
      have hnn : 0 ≤ ‖f₁.1 - f₂.1‖ := norm_nonneg _
      nlinarith
    have hnn2 : 0 ≤ 250 * η * ‖f₁.1 - f₂.1‖ := by positivity
    nlinarith
  -- Apply Banach fixed-point theorem
  let zStar : Ball := hT_contr.fixedPoint T
  have hfp : T zStar = zStar := hT_contr.fixedPoint_isFixedPt
  let Z : ℝ → ℝ := fun x => zStar.1 (clamp x)
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · exact (zStar.1.continuous.comp hclamp_cont).continuousOn
  · intro t ht
    refine ⟨?_, ?_⟩
    · have h := zStar.2
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact le_trans (ContinuousMap.norm_coe_le_norm zStar.1 (clamp t)) h
    · have hpt : (T zStar).1 ⟨t, ht⟩ = zStar.1 ⟨t, ht⟩ := by
        have hval := congrArg Subtype.val hfp
        exact congrArg (fun f : C(I, ℝ) => f ⟨t, ht⟩) hval
      have hcl : clamp t = ⟨t, ht⟩ := Subtype.ext (hclamp_mem t ht)
      dsimp [Z]
      rw [hcl, ← hpt]
      rfl
  · intro Z₂ hZ₂_cont hZ₂_fp
    let g₂ : C(I, ℝ) := ⟨fun x => Z₂ x.1, hZ₂_cont.comp_continuous continuous_subtype_val (fun x => x.2)⟩
    have hg₂_mem : g₂ ∈ Ball := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (ContinuousMap.norm_le _ (by norm_num)).mpr (fun x => (hZ₂_fp x.1 x.2).1)
    let b₂ : Ball := ⟨g₂, hg₂_mem⟩
    have hb₂_fp : T b₂ = b₂ := by
      refine Subtype.ext (ContinuousMap.ext (fun t => ?_))
      change plummerCuspOp η (fun x => Z₂ (clamp x).1) t.1 = Z₂ t.1
      rw [(hZ₂_fp t.1 t.2).2]
      dsimp [plummerCuspOp]
      refine intervalIntegral.integral_congr (fun b hb => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hb
      have ha_mem : t.1 + (1 - t.1) * b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [t.2.1, t.2.2, hb.1], by nlinarith [t.2.1, t.2.2, hb.2]⟩
      rw [hclamp_mem _ ha_mem]
    have heq_b : b₂ = zStar := hT_contr.fixedPoint_unique hb₂_fp
    intro t ht
    have hcl : clamp t = ⟨t, ht⟩ := Subtype.ext (hclamp_mem t ht)
    dsimp [Z]
    rw [hcl]
    have hval := congrArg (fun b : Ball => b.1 ⟨t, ht⟩) heq_b
    exact hval
  · dsimp only
    let Y : ℝ → ℝ := fun t => 1 + η * (1 - t ^ 2) ^ 2 * Z t
    let G : ℝ → ℝ := fun t => t + η * (1 - t ^ 2) ^ 2 * plummerCuspB η t (Y t)
    have hY0_close : |Y 0 - 1| ≤ 1 / 1000 := by
      have h := hY_close zStar (clamp 0)
      rw [hclamp_mem 0 ⟨le_rfl, zero_le_one⟩] at h
      simpa [Y, Z] using h
    have hY0_pos : 0 < Y 0 := by linarith [(abs_le.mp hY0_close).1]
    have hG0 : G 0 = 2 * η * (Y 0) ^ 11 := by
      dsimp [G, plummerCuspB]; ring
    have hG0_pos : 0 < G 0 := by rw [hG0]; positivity
    have hG_cont0 : ContinuousAt G 0 := by
      have hY_cont : Continuous Y :=
        continuous_const.add ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow 2)).mul
          (zStar.1.continuous.comp hclamp_cont))
      have hden0 : 1 + (11 / 2 : ℝ) * η * 0 * (1 - 0 ^ 2) ^ 2 * (Y 0) ^ 10 ≠ 0 := by norm_num
      dsimp [G, plummerCuspB]
      refine continuousAt_id.add
        ((continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2)).mul ?_)
      refine ((continuousAt_const.mul (hY_cont.continuousAt.pow 11)).sub
        ((continuousAt_const.mul (continuousAt_id.pow 2)).mul (hY_cont.continuousAt.pow 10))).div ?_ hden0
      exact continuousAt_const.add
        ((((continuousAt_const.mul continuousAt_id).mul
          ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2)).mul (hY_cont.continuousAt.pow 10)))
    have hG_lim : Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0)) :=
      hG_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv_top : Tendsto (fun t => G t / t) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have hprod := hG_lim.pos_mul_atTop hG0_pos tendsto_inv_nhdsGT_zero
      simpa only [div_eq_mul_inv] using hprod
    refine ⟨hY0_pos, by ring, by ring, hG0, hG0_pos, hdiv_top⟩

private lemma t06_part3_pressure_match (η C : ℝ) (Ψ : ℝ → ℝ) (hη : 0 < η) (hC : 0 ≤ C)
    (hΨ_cont : ContinuousOn Ψ (Set.Ici 0))
    (hΨ_bd : ∀ r : ℝ, 0 ≤ r → |Ψ r| ≤ C * plummerU r) :
    let wP : ℝ → ℝ := fun r => (1 / 2 : ℝ) * ∫ s in Set.Ioi r, η * (Ψ s) ^ 11
    let P0 : ℝ → ℝ := fun r => (plummerU r) ^ 6 / 6
    let Pt : ℝ → ℝ := fun r => P0 r + wP r
    ∀ r : ℝ, 0 < r →
      HasDerivAt wP (-(1 / 2 : ℝ) * η * (Ψ r) ^ 11) r ∧
      HasDerivAt (fun s => Pt s - wP s) (-(plummerG0 r * (plummerU r) ^ 5)) r := by
  dsimp only
  intro r hr
  have hint_tail : IntegrableOn (fun s => η * (Ψ s) ^ 11) (Set.Ioi (r / 2)) := by
    have hdom : IntegrableOn (fun s : ℝ => (η * C ^ 11) * s ^ (-(11 : ℝ))) (Set.Ioi (r / 2)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
    refine hdom.mono' ?_ ?_
    · exact (continuousOn_const.mul ((hΨ_cont.mono (fun s hs =>
        Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hs]))).pow 11)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := by linarith [Set.mem_Ioi.mp hs]
      have hu_le : plummerU s ≤ s⁻¹ := by
        dsimp [plummerU]
        rw [one_div]
        refine inv_anti₀ hs_pos ?_
        calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq (le_of_lt hs_pos)).symm
          _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη, abs_pow, Real.rpow_neg (le_of_lt hs_pos),
        show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← inv_pow]
      have h1 : |Ψ s| ≤ C * s⁻¹ := le_trans (hΨ_bd s (le_of_lt hs_pos))
        (mul_le_mul_of_nonneg_left hu_le hC)
      have h2 : |Ψ s| ^ 11 ≤ (C * s⁻¹) ^ 11 := pow_le_pow_left₀ (abs_nonneg _) h1 11
      rw [mul_pow] at h2
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt hη)
      linarith
  have hsplit : ∀ y : ℝ, r / 2 < y →
      ∫ s in Set.Ioi y, η * (Ψ s) ^ 11 =
        (∫ s in Set.Ioi (r / 2), η * (Ψ s) ^ 11) - ∫ s in (r / 2)..y, η * (Ψ s) ^ 11 := by
    intro y hy
    have hunion : Set.Ioi (r / 2) = Set.Ioc (r / 2) y ∪ Set.Ioi y :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hy)).symm
    have hdisj : Disjoint (Set.Ioc (r / 2) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
    have hsum : ∫ s in Set.Ioi (r / 2), η * (Ψ s) ^ 11 =
        (∫ s in Set.Ioc (r / 2) y, η * (Ψ s) ^ 11) + ∫ s in Set.Ioi y, η * (Ψ s) ^ 11 := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_tail.mono_set Set.Ioc_subset_Ioi_self)
        (hint_tail.mono_set (Set.Ioi_subset_Ioi (le_of_lt hy)))]
    rw [intervalIntegral.integral_of_le (le_of_lt hy)]
    linarith
  have hcont_at : ContinuousAt (fun s => η * (Ψ s) ^ 11) r :=
    continuousAt_const.mul ((hΨ_cont.continuousAt (Ici_mem_nhds hr)).pow 11)
  have hftc : HasDerivAt (fun y => ∫ s in (r / 2)..y, η * (Ψ s) ^ 11) (η * (Ψ r) ^ 11) r := by
    refine intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hint_tail.mono_set Set.Ioc_subset_Ioi_self)) ?_ hcont_at
    have hsc : ContinuousOn (fun s => η * (Ψ s) ^ 11) (Set.Ioi (r / 2)) :=
      continuousOn_const.mul ((hΨ_cont.mono (fun s hs =>
        Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hs]))).pow 11)
    have hsm := hsc.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioi r
    rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds (by linarith : r / 2 < r))] at hsm
  have hd_w : HasDerivAt (fun y => (1 / 2 : ℝ) * ∫ s in Set.Ioi y, η * (Ψ s) ^ 11)
      (-(1 / 2 : ℝ) * η * (Ψ r) ^ 11) r := by
    have hd1 : HasDerivAt (fun y => ∫ s in Set.Ioi y, η * (Ψ s) ^ 11) (-(η * (Ψ r) ^ 11)) r := by
      have hd := (hasDerivAt_const r (∫ s in Set.Ioi (r / 2), η * (Ψ s) ^ 11)).sub hftc
      rw [zero_sub] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with y hy
      exact hsplit y hy
    have h := hd1.const_mul (1 / 2 : ℝ)
    convert h using 1; ring
  refine ⟨hd_w, ?_⟩
  simp only [add_sub_cancel_right]
  have h := ((t06_plummerU_deriv r).pow 6).div_const 6
  have hpow : (plummerU ^ 6) = fun s => (plummerU s) ^ 6 := rfl
  rw [hpow] at h
  convert h using 1
  dsimp [plummerG0]
  ring

private lemma t06_central_margin_aux (n : ℝ) :
    HasDerivAt
      (fun η =>
        eddyH (fun t => 1 - n * η * t * (1 - t ^ 2) ^ 2)
          (fun t => t + η * (1 - t ^ 2) ^ 2 * (2 - (n / 2 : ℝ) * t ^ 2)) 0) (n - 10) 0 := by
  have hval : ∀ η : ℝ,
      eddyH (fun t => 1 - n * η * t * (1 - t ^ 2) ^ 2)
        (fun t => t + η * (1 - t ^ 2) ^ 2 * (2 - (n / 2 : ℝ) * t ^ 2)) 0 =
        (n - 10) * η + 0 := by
    intro η
    set B : ℝ → ℝ := fun t => 1 - n * η * t * (1 - t ^ 2) ^ 2
    set G : ℝ → ℝ := fun t => t + η * (1 - t ^ 2) ^ 2 * (2 - (n / 2 : ℝ) * t ^ 2)
    have hdB : ∀ t : ℝ, HasDerivAt B (-(n * η * ((1 - t ^ 2) ^ 2 - 4 * t ^ 2 * (1 - t ^ 2)))) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => x * (1 - x ^ 2) ^ 2)
          ((1 - t ^ 2) ^ 2 - 4 * t ^ 2 * (1 - t ^ 2)) t := by
        have hsq : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (-(4 * t * (1 - t ^ 2))) t := by
          have h0 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
            simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
          have h := h0.pow 2; convert h using 1; ring
        have hm := (hasDerivAt_id t).mul hsq
        have hfun_m : (id * fun x : ℝ => (1 - x ^ 2) ^ 2) = fun x : ℝ => x * (1 - x ^ 2) ^ 2 := rfl
        rw [hfun_m] at hm
        convert hm using 1; dsimp; ring
      have h2 := (h1.const_mul (n * η)).const_sub 1
      have hfun : (fun x : ℝ => 1 - n * η * (x * (1 - x ^ 2) ^ 2)) = B := by ext x; dsimp [B]; ring
      rw [hfun] at h2
      convert h2 using 1
    have hC_eq : ∀ t : ℝ, eddyC B t =
        5 * t * (1 - n * η * t * (1 - t ^ 2) ^ 2) +
          (1 - t ^ 2) * (n * η * ((1 - t ^ 2) ^ 2 - 4 * t ^ 2 * (1 - t ^ 2))) := by
      intro t; dsimp [eddyC]; rw [(hdB t).deriv]; dsimp [B]; ring
    have hdC0 : HasDerivAt (eddyC B) 5 0 := by
      rw [show eddyC B = fun t =>
          5 * t * (1 - n * η * t * (1 - t ^ 2) ^ 2) +
            (1 - t ^ 2) * (n * η * ((1 - t ^ 2) ^ 2 - 4 * t ^ 2 * (1 - t ^ 2))) from funext hC_eq]
      have hpoly : (fun t : ℝ =>
          5 * t * (1 - n * η * t * (1 - t ^ 2) ^ 2) +
            (1 - t ^ 2) * (n * η * ((1 - t ^ 2) ^ 2 - 4 * t ^ 2 * (1 - t ^ 2)))) =
          fun t => n * η + 5 * t + t ^ 2 * (n * η * (-12 + 21 * t ^ 2 - 10 * t ^ 4)) := by
        ext t; ring
      rw [hpoly]
      have h1 : HasDerivAt (fun t : ℝ => n * η + 5 * t) 5 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (5 : ℝ)).const_add (n * η)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (n * η * (-12 + 21 * t ^ 2 - 10 * t ^ 4))) 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hd_rest : DifferentiableAt ℝ
            (fun t : ℝ => n * η * (-12 + 21 * t ^ 2 - 10 * t ^ 4)) 0 := by fun_prop
        have hm := hsq.mul hd_rest.hasDerivAt
        convert hm using 1; simp
      have h12 := h1.add h2
      have hadd : ((fun t : ℝ => n * η + 5 * t) + fun t : ℝ => t ^ 2 * (n * η * (-12 + 21 * t ^ 2 - 10 * t ^ 4))) =
          fun t : ℝ => n * η + 5 * t + t ^ 2 * (n * η * (-12 + 21 * t ^ 2 - 10 * t ^ 4)) := rfl
      rw [hadd, add_zero] at h12
      exact h12
    have hdG0 : HasDerivAt G 1 0 := by
      have hpoly : G = fun t => 2 * η + t + t ^ 2 * (η * (-(4 + n / 2) + (2 + n) * t ^ 2 - (n / 2) * t ^ 4)) := by
        ext t; dsimp [G]; ring
      rw [hpoly]
      have h1 : HasDerivAt (fun t : ℝ => 2 * η + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (2 * η)
      have h2 : HasDerivAt (fun t : ℝ =>
          t ^ 2 * (η * (-(4 + n / 2) + (2 + n) * t ^ 2 - (n / 2) * t ^ 4))) 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hd_rest : DifferentiableAt ℝ
            (fun t : ℝ => η * (-(4 + n / 2) + (2 + n) * t ^ 2 - (n / 2) * t ^ 4)) 0 := by fun_prop
        have hm := hsq.mul hd_rest.hasDerivAt
        convert hm using 1; simp
      have h12 := h1.add h2
      have hadd : ((fun t : ℝ => 2 * η + t) + fun t : ℝ =>
            t ^ 2 * (η * (-(4 + n / 2) + (2 + n) * t ^ 2 - (n / 2) * t ^ 4))) =
          fun t : ℝ => 2 * η + t + t ^ 2 * (η * (-(4 + n / 2) + (2 + n) * t ^ 2 - (n / 2) * t ^ 4)) := rfl
      rw [hadd, add_zero] at h12
      exact h12
    have hC0 : eddyC B 0 = n * η := by rw [hC_eq 0]; ring
    have hG0 : G 0 = 2 * η := by dsimp [G]; ring
    change 4 * 0 * eddyC B 0 * G 0 + (1 - 0 ^ 2) * (eddyC B 0 * deriv G 0 - deriv (eddyC B) 0 * G 0) = _
    rw [hC0, hG0, hdG0.deriv, hdC0.deriv]
    ring
  have hfun : (fun η =>
      eddyH (fun t => 1 - n * η * t * (1 - t ^ 2) ^ 2)
        (fun t => t + η * (1 - t ^ 2) ^ 2 * (2 - (n / 2 : ℝ) * t ^ 2)) 0) =
      fun η => (n - 10) * η + 0 := funext hval
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (n - 10)).add_const 0

private lemma t06_part5_orbit_dom (r E L Ymax : ℝ) (hr : 0 ≤ r) (hY : 0 < Ymax)
    (hE0 : 0 < E) (hEu : E ≤ plummerU r * Ymax)
    (hL0 : 0 ≤ L) (hL : L ≤ r * Real.sqrt (2 * (plummerU r * Ymax - E))) :
    L * E ^ 8 ≤ Real.sqrt 2 * Ymax * E ^ (15 / 2 : ℝ) := by
  set u : ℝ := plummerU r
  have hu_pos : 0 < u := by dsimp [u, plummerU]; positivity
  have hru_le1 : r * u ≤ 1 := by
    have hsq : (r * u) ^ 2 ≤ 1 := by
      dsimp [u, plummerU]
      rw [mul_pow, one_div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + r ^ 2), mul_one_div]
      exact (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [mul_nonneg hr (le_of_lt hu_pos)]
  have hLsq : L ^ 2 ≤ 2 * Ymax ^ 2 / E := by
    have h1 : L ^ 2 ≤ 2 * r ^ 2 * (u * Ymax) := by
      have hsq : L ^ 2 ≤ (r * Real.sqrt (2 * (u * Ymax - E))) ^ 2 :=
        pow_le_pow_left₀ hL0 hL 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
      nlinarith [sq_nonneg r, hE0]
    have h2 : r ^ 2 * u ≤ Ymax / E := by
      have hru2 : r ^ 2 * u ^ 2 ≤ 1 := by
        rw [← mul_pow]; nlinarith [mul_nonneg hr (le_of_lt hu_pos)]
      have h3 : r ^ 2 * u = (r ^ 2 * u ^ 2) / u := by have := ne_of_gt hu_pos; field_simp
      rw [h3]
      have h4 : 1 / u ≤ Ymax / E := by
        rw [div_le_div_iff₀ hu_pos hE0]
        linarith
      exact le_trans (div_le_div_of_nonneg_right hru2 (le_of_lt hu_pos)) h4
    calc L ^ 2 ≤ 2 * (r ^ 2 * u) * Ymax := by linarith
      _ ≤ 2 * (Ymax / E) * Ymax := by nlinarith
      _ = 2 * Ymax ^ 2 / E := by ring
  have hL_bd : L ≤ Real.sqrt 2 * Ymax / Real.sqrt E := by
    have hsq : L ^ 2 ≤ (Real.sqrt 2 * Ymax / Real.sqrt E) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hE0)]
      exact hLsq
    have hrhs_nn : 0 ≤ Real.sqrt 2 * Ymax / Real.sqrt E := by positivity
    nlinarith
  have hE_split : E ^ 8 / Real.sqrt E = E ^ (15 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show E ^ 8 = E ^ (8 : ℝ) by norm_cast, ← Real.rpow_sub hE0]
    congr 1; norm_num
  calc L * E ^ 8 ≤ (Real.sqrt 2 * Ymax / Real.sqrt E) * E ^ 8 :=
        mul_le_mul_of_nonneg_right hL_bd (by positivity)
    _ = Real.sqrt 2 * Ymax * (E ^ 8 / Real.sqrt E) := by ring
    _ = Real.sqrt 2 * Ymax * E ^ (15 / 2 : ℝ) := by rw [hE_split]

/-- Target 06 (Theorem 3 Part 4, Eq. (8) & §7.2): Equivalence of the textbook-Plummer `+ L E⁸`
terminal-value ODE with the compactified integral fixed-point operator `plummerCuspOp`,
unconditional Banach contraction existence and uniqueness for small `η > 0`, exact textbook
Plummer pressure-difference matching, central Eddington convexity margin `+1`, and accessible
bound-orbit domination `L E⁸ ≤ √2 Y_max E^(15/2)`. -/
theorem t06_textbook_plummer_cusp_ode_contraction :
    (∀ (η : ℝ) (Z : ℝ → ℝ), 0 < η →
      ContinuousOn Z (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc 0 1, Z t = plummerCuspOp η Z t) →
      (∀ t ∈ Set.Icc 0 1,
        0 < 1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 *
          (1 + η * (1 - t ^ 2) ^ 2 * Z t) ^ 10) →
      let Y : ℝ → ℝ := fun t => 1 + η * (1 - t ^ 2) ^ 2 * Z t
      let Ψ : ℝ → ℝ := fun r => plummerU r * Y (compactT r)
      Y 1 = 1 ∧
      ∀ r : ℝ, 0 < r →
        HasDerivAt Ψ
          (-((plummerG0 r * (plummerU r) ^ 5 + 2 * (η * (Ψ r) ^ 11)) /
            ((plummerU r) ^ 5 + (1 / 2 : ℝ) * r * (11 * η * (Ψ r) ^ 10)))) r) ∧
    (∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
        ∃ Z : ℝ → ℝ,
          ContinuousOn Z (Set.Icc 0 1) ∧
          (∀ t ∈ Set.Icc 0 1, |Z t| ≤ 5 ∧ Z t = plummerCuspOp η Z t) ∧
          (∀ Z₂ : ℝ → ℝ, ContinuousOn Z₂ (Set.Icc 0 1) →
            (∀ t ∈ Set.Icc 0 1, |Z₂ t| ≤ 5 ∧ Z₂ t = plummerCuspOp η Z₂ t) →
            ∀ t ∈ Set.Icc 0 1, Z₂ t = Z t) ∧
          let Y : ℝ → ℝ := fun t => 1 + η * (1 - t ^ 2) ^ 2 * Z t
          let G : ℝ → ℝ := fun t => t + η * (1 - t ^ 2) ^ 2 * plummerCuspB η t (Y t)
          0 < Y 0 ∧ Y 1 = 1 ∧ G 1 = 1 ∧ G 0 = 2 * η * (Y 0) ^ 11 ∧ 0 < G 0 ∧
          Filter.Tendsto (fun t => G t / t) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
    (∀ (η C : ℝ) (Ψ : ℝ → ℝ), 0 < η → 0 ≤ C →
      ContinuousOn Ψ (Set.Ici 0) →
      (∀ r : ℝ, 0 ≤ r → |Ψ r| ≤ C * plummerU r) →
      let wP : ℝ → ℝ := fun r => (1 / 2 : ℝ) * ∫ s in Set.Ioi r, η * (Ψ s) ^ 11
      let P0 : ℝ → ℝ := fun r => (plummerU r) ^ 6 / 6
      let Pt : ℝ → ℝ := fun r => P0 r + wP r
      ∀ r : ℝ, 0 < r →
        HasDerivAt wP (-(1 / 2 : ℝ) * η * (Ψ r) ^ 11) r ∧
        HasDerivAt (fun s => Pt s - wP s) (-(plummerG0 r * (plummerU r) ^ 5)) r) ∧
    (HasDerivAt
        (fun η =>
          eddyH (fun t => 1 - 11 * η * t * (1 - t ^ 2) ^ 2)
            (fun t => t + η * (1 - t ^ 2) ^ 2 * (2 - (11 / 2 : ℝ) * t ^ 2)) 0) 1 0 ∧
      HasDerivAt
        (fun η =>
          eddyH (fun t => 1 - 9 * η * t * (1 - t ^ 2) ^ 2)
            (fun t => t + η * (1 - t ^ 2) ^ 2 * (2 - (9 / 2 : ℝ) * t ^ 2)) 0) (-1) 0) ∧
    (∀ r E L Ymax : ℝ, 0 ≤ r → 0 < Ymax → 0 < E → E ≤ plummerU r * Ymax →
      0 ≤ L → L ≤ r * Real.sqrt (2 * (plummerU r * Ymax - E)) →
      L * E ^ 8 ≤ Real.sqrt 2 * Ymax * E ^ (15 / 2 : ℝ)) := by
  refine ⟨t06_part1_ode_equiv, t06_part2_contraction, t06_part3_pressure_match,
    ⟨?_, ?_⟩, t06_part5_orbit_dom⟩
  · convert t06_central_margin_aux 11 using 1; norm_num
  · convert t06_central_margin_aux 9 using 1; norm_num

end GalaxyAstrometry
