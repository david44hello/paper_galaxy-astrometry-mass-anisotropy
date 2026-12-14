-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Helper Lemmas for Target 04 -/

private lemma t04_part1_params (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    let b : ℝ := 2 - γ
    let k : ℝ := b / 2
    let c : ℝ := b * (b + 3) / 2
    let n : ℝ := 5 * (b + 3) / 2
    n * b = 5 * c ∧
    (1 + k) * b + k = c ∧
    n * (n - 1) = 5 * (1 + k) * n + 3 * n / 2 ∧
    5 * (1 + k) - (n - 1) = -(3 / 2 : ℝ) ∧
    0 < (γ ^ 2 + γ * b) * ((1 + b) * c) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  have hb : 0 < 2 - γ := by linarith
  positivity

private lemma t04_part2_cancellation (γ u X A : ℝ)
    (_hγ0 : 0 < γ) (_hγ2 : γ < 2) (hu : 0 < u) (hX : 0 < X) (hA : 0 < A) :
    let b : ℝ := 2 - γ
    let k : ℝ := b / 2
    let c : ℝ := b * (b + 3) / 2
    let n : ℝ := 5 * (b + 3) / 2
    n * A < 1 →
    0 < X + c * A - (1 + k) * n * X * A →
    let tau : ℝ := u * (X + c * A - (1 + k) * n * X * A) / (1 - n * A)
    let negDotN : ℝ := u ^ 5 * (5 * X + n * b * A - n * (n - 1) * X * A)
    negDotN / tau = u ^ 4 * (1 - n * A) * (5 - (3 * n / 2) / (1 / A + c / X - (1 + k) * n)) := by
  dsimp only
  intro h1 h2
  set b : ℝ := 2 - γ
  set k : ℝ := b / 2
  set c : ℝ := b * (b + 3) / 2
  set n : ℝ := 5 * (b + 3) / 2
  have hnb : n * b = 5 * c := by dsimp [b, c, n]; ring
  have hnn : n * (n - 1) = 5 * (1 + k) * n + 3 * n / 2 := by dsimp [b, k, n]; ring
  have h1ne : 1 - n * A ≠ 0 := by linarith
  have h2ne : X + c * A - (1 + k) * n * X * A ≠ 0 := ne_of_gt h2
  have hXne : X ≠ 0 := ne_of_gt hX
  have hAne : A ≠ 0 := ne_of_gt hA
  have hune : u ≠ 0 := ne_of_gt hu
  have h3eq : 1 / A + c / X - (1 + k) * n = (X + c * A - (1 + k) * n * X * A) / (X * A) := by
    field_simp
  set D : ℝ := X + c * A - (1 + k) * n * X * A
  have hDne : D ≠ 0 := h2ne
  rw [h3eq]
  change (u ^ 5 * (5 * X + n * b * A - n * (n - 1) * X * A)) / (u * D / (1 - n * A)) =
    u ^ 4 * (1 - n * A) * (5 - 3 * n / 2 / (D / (X * A)))
  field_simp [hDne, h1ne, hXne, hAne, hune]
  rw [hnb]
  have hrew : X * n * A * (n - 1) = X * A * (n * (n - 1)) := by ring
  rw [hrew, hnn]
  dsimp [D]
  ring

private lemma t04_part3_monotonicity (γ : ℝ) (_hγ0 : 0 < γ) (hγ2 : γ < 2) :
    let b : ℝ := 2 - γ
    let k : ℝ := b / 2
    let c : ℝ := b * (b + 3) / 2
    let n : ℝ := 5 * (b + 3) / 2
    ∃ δ : ℝ, 0 < δ ∧
      ∀ X₁ A₁ X₂ A₂ : ℝ,
        0 < X₁ → X₁ < X₂ → X₂ < δ →
        0 < A₁ → A₁ < A₂ → A₂ < δ →
        0 < (1 - n * A₂) * (5 - (3 * n / 2) / (1 / A₂ + c / X₂ - (1 + k) * n)) ∧
        (1 - n * A₂) * (5 - (3 * n / 2) / (1 / A₂ + c / X₂ - (1 + k) * n)) <
          (1 - n * A₁) * (5 - (3 * n / 2) / (1 / A₁ + c / X₁ - (1 + k) * n)) := by
  dsimp only
  set b : ℝ := 2 - γ
  set k : ℝ := b / 2
  set c : ℝ := b * (b + 3) / 2
  set n : ℝ := 5 * (b + 3) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  let M : ℝ := (1 + k) * n + 3 * n + 2 * n
  have hM : 0 < M := by positivity
  refine ⟨1 / M, one_div_pos.mpr hM, ?_⟩
  intro X₁ A₁ X₂ A₂ hX₁ hX12 hX₂ hA₁ hA12 hA₂
  have hX₂_pos : 0 < X₂ := lt_trans hX₁ hX12
  have hA₂_pos : 0 < A₂ := lt_trans hA₁ hA12
  have hA₂_inv : M < 1 / A₂ := by
    rw [lt_div_iff₀ hA₂_pos]
    have := (lt_div_iff₀ hM).mp hA₂
    linarith
  have hA_inv_lt : 1 / A₂ < 1 / A₁ := one_div_lt_one_div_of_lt hA₁ hA12
  have hX_inv_lt : c / X₂ < c / X₁ := div_lt_div_of_pos_left hc hX₁ hX12
  set D₁ : ℝ := 1 / A₁ + c / X₁ - (1 + k) * n
  set D₂ : ℝ := 1 / A₂ + c / X₂ - (1 + k) * n
  have hD₂_gt : 3 * n / 2 < D₂ := by
    have hcx : 0 < c / X₂ := div_pos hc hX₂_pos
    dsimp [D₂, M] at hA₂_inv ⊢
    linarith
  have hD₂_pos : 0 < D₂ := lt_trans (by positivity) hD₂_gt
  have hD_lt : D₂ < D₁ := by dsimp [D₁, D₂]; linarith
  have hD₁_pos : 0 < D₁ := lt_trans hD₂_pos hD_lt
  have h1A₂_pos : 0 < 1 - n * A₂ := by
    have : n * A₂ < M * A₂ := mul_lt_mul_of_pos_right (by dsimp [M]; nlinarith) hA₂_pos
    have hMA : M * A₂ < 1 := by
      have := (lt_div_iff₀ hM).mp hA₂; linarith
    linarith
  have h1A_lt : 1 - n * A₂ < 1 - n * A₁ := by nlinarith
  have hfac₂_pos : 0 < 5 - (3 * n / 2) / D₂ := by
    have hlt1 : (3 * n / 2) / D₂ < 1 := (div_lt_one hD₂_pos).mpr hD₂_gt
    linarith
  have hfac_lt : 5 - (3 * n / 2) / D₂ < 5 - (3 * n / 2) / D₁ := by
    have hquot : (3 * n / 2) / D₁ < (3 * n / 2) / D₂ :=
      div_lt_div_of_pos_left (by positivity) hD₂_pos hD_lt
    linarith
  exact ⟨mul_pos h1A₂_pos hfac₂_pos,
    mul_lt_mul'' h1A_lt hfac_lt (le_of_lt h1A₂_pos) (le_of_lt hfac₂_pos)⟩

private lemma t04_plummerU_hasDerivAt (r : ℝ) :
    HasDerivAt plummerU (-(r * (plummerU r) ^ 3)) r := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (le_of_lt h1r)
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

private lemma t04_part4_plummer_convexity (r : ℝ) (_hr : 0 < r) :
    let ρ₀ : ℝ → ℝ := fun s => 3 * (plummerU s) ^ 5 / (4 * Real.pi)
    let X : ℝ := r ^ 2 * (plummerU r) ^ 2
    r * deriv ρ₀ r = -(5 * X) * ρ₀ r ∧
    r * deriv (fun s => s * deriv ρ₀ s) r - (2 - 3 * X) * (r * deriv ρ₀ r) =
      20 * X ^ 2 * ρ₀ r ∧
    0 ≤ 20 * X ^ 2 * ρ₀ r := by
  let ρ₀ : ℝ → ℝ := fun s => 3 * (plummerU s) ^ 5 / (4 * Real.pi)
  have hρ_deriv : ∀ s : ℝ, HasDerivAt ρ₀ (-(5 * s * (plummerU s) ^ 2) * ρ₀ s) s := by
    intro s
    have hd1 : HasDerivAt (fun x => (plummerU x) ^ 5)
        (5 * (plummerU s) ^ 4 * (-(s * (plummerU s) ^ 3))) s := by
      have h := (t04_plummerU_hasDerivAt s).pow 5
      convert h using 1
    have hd2 := (hd1.const_mul 3).div_const (4 * Real.pi)
    convert hd2 using 1
    dsimp [ρ₀]; ring
  have hρ_der_eq : ∀ s : ℝ, s * deriv ρ₀ s = -(5 * s ^ 2 * (plummerU s) ^ 2) * ρ₀ s := by
    intro s
    rw [(hρ_deriv s).deriv]
    ring
  have h1 : r * deriv ρ₀ r = -(5 * (r ^ 2 * (plummerU r) ^ 2)) * ρ₀ r := by
    rw [hρ_der_eq r]; ring
  have h2_deriv : HasDerivAt (fun s => s * deriv ρ₀ s)
      ((35 * r ^ 4 * (plummerU r) ^ 4 - 10 * r ^ 2 * (plummerU r) ^ 2) * ρ₀ r / r) r := by
    have hfun : (fun s => s * deriv ρ₀ s) = fun s => -(5 : ℝ) * (s ^ 2 * (plummerU s) ^ 2 * ρ₀ s) := by
      ext s; rw [hρ_der_eq s]; ring
    rw [hfun]
    have hd_u2 : HasDerivAt (fun s => (plummerU s) ^ 2) (2 * plummerU r * (-(r * (plummerU r) ^ 3))) r := by
      have h := (t04_plummerU_hasDerivAt r).pow 2
      convert h using 1
      ring
    have hd_s2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hd_prod := ((hd_s2.mul hd_u2).mul (hρ_deriv r)).const_mul (-(5 : ℝ))
    have hfun2 : (fun y => -(5 : ℝ) * (((fun s : ℝ => s ^ 2) * fun s => (plummerU s) ^ 2) * ρ₀) y) =
        fun s => -(5 : ℝ) * (s ^ 2 * (plummerU s) ^ 2 * ρ₀ s) := rfl
    rw [hfun2] at hd_prod
    convert hd_prod using 1
    simp only [Pi.mul_apply]
    have hrne : r ≠ 0 := ne_of_gt _hr
    field_simp
    ring
  have h2 : r * deriv (fun s => s * deriv ρ₀ s) r -
      (2 - 3 * (r ^ 2 * (plummerU r) ^ 2)) * (r * deriv ρ₀ r) =
      20 * (r ^ 2 * (plummerU r) ^ 2) ^ 2 * ρ₀ r := by
    rw [h2_deriv.deriv, h1]
    have hrne : r ≠ 0 := ne_of_gt _hr
    field_simp
    ring
  have h3 : 0 ≤ 20 * (r ^ 2 * (plummerU r) ^ 2) ^ 2 * ρ₀ r := by
    dsimp [ρ₀, plummerU]
    have := Real.pi_pos
    positivity
  exact ⟨h1, h2, h3⟩

private lemma t04_part5_angular_ratio (b : ℝ) (hb : 0 < b) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 3)) /
      (2 * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2) =
      1 + b / 2 := by
  let F : ℝ → ℝ := fun θ => Real.cos θ * (Real.sin θ) ^ (b + 2)
  let F' : ℝ → ℝ := fun θ =>
    -(Real.sin θ) ^ (b + 3) + (b + 2) * ((Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 Real.pi) := by
    refine Real.continuous_cos.continuousOn.mul ?_
    exact (Real.continuous_sin.continuousOn).rpow_const (fun _ _ => Or.inr (by linarith))
  have hF_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hd1 := Real.hasDerivAt_cos θ
    have hd2 := (Real.hasDerivAt_sin θ).rpow_const (p := b + 2) (Or.inl (ne_of_gt hsin_pos))
    have hmul := hd1.mul hd2
    convert hmul using 1
    dsimp [F']
    have h1 : Real.sin θ ^ (b + 3) = Real.sin θ * Real.sin θ ^ (b + 2) := by
      rw [show b + 3 = 1 + (b + 2) by ring, Real.rpow_add hsin_pos, Real.rpow_one]
    have h2 : (b + 2) - 1 = b + 1 := by ring
    rw [h1, h2]
    ring
  have hcont1 : ContinuousOn (fun θ => (Real.sin θ) ^ (b + 3)) (Set.Icc 0 Real.pi) :=
    (Real.continuous_sin.continuousOn).rpow_const (fun _ _ => Or.inr (by linarith))
  have hcont2 : ContinuousOn (fun θ => (Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2) (Set.Icc 0 Real.pi) :=
    ((Real.continuous_sin.continuousOn).rpow_const (fun _ _ => Or.inr (by linarith))).mul
      (Real.continuous_cos.pow 2).continuousOn
  have hF'_int : IntervalIntegrable F' volume 0 Real.pi :=
    ((hcont1.neg.add (continuousOn_const.mul hcont2)).intervalIntegrable_of_Icc (le_of_lt Real.pi_pos))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt Real.pi_pos)
    hF_cont hF_deriv hF'_int
  have hFpi : F Real.pi = 0 := by
    dsimp [F]; rw [Real.sin_pi, Real.zero_rpow (by linarith), mul_zero]
  have hF0 : F 0 = 0 := by
    dsimp [F]; rw [Real.sin_zero, Real.zero_rpow (by linarith), mul_zero]
  rw [hFpi, hF0, sub_self] at hftc
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, F' θ =
      -(∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 3)) +
        (b + 2) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2 := by
    have h1 : ∫ θ in (0 : ℝ)..Real.pi,
        (-(Real.sin θ ^ (b + 3)) + (b + 2) * (Real.sin θ ^ (b + 1) * Real.cos θ ^ 2)) =
        (∫ θ in (0 : ℝ)..Real.pi, -(Real.sin θ ^ (b + 3))) +
          ∫ θ in (0 : ℝ)..Real.pi, (b + 2) * (Real.sin θ ^ (b + 1) * Real.cos θ ^ 2) :=
      intervalIntegral.integral_add
        (hcont1.neg.intervalIntegrable_of_Icc (le_of_lt Real.pi_pos))
        ((continuousOn_const.mul hcont2).intervalIntegrable_of_Icc (le_of_lt Real.pi_pos))
    dsimp [F']
    rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have hpos_den : 0 < ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2 := by
    refine intervalIntegral.integral_pos Real.pi_pos hcont2 ?_ ?_
    · intro θ hθ
      exact mul_nonneg (Real.rpow_nonneg (Real.sin_nonneg_of_mem_Icc (Set.Ioc_subset_Icc_self hθ)) _)
        (sq_nonneg _)
    · refine ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      have h1 : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
      have h2 : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
      exact mul_pos (Real.rpow_pos_of_pos h1 _) (sq_pos_of_pos h2)
  have hne : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2 ≠ 0 :=
    ne_of_gt hpos_den
  have hrel : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 3) =
      (b + 2) * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2 := by linarith
  rw [hrel]
  field_simp
  ring

private lemma t04_part6_aux_shift (S : ℝ → ℝ) (b k η C : ℝ)
    (_hb0 : 0 < b) (hb2 : b < 2) (_hk : k = b / 2) (hC : 0 ≤ C)
    (hS_cont : ContinuousOn S (Set.Ici 0))
    (hS_bd : ∀ s : ℝ, 0 ≤ s → |S s| ≤ C / (1 + s) ^ 4) :
    let w : ℝ → ℝ := fun r => -(k * η) * ∫ s in Set.Ioi r, s ^ (b - 1) * S s
    ∀ r : ℝ, 0 < r →
      HasDerivAt w (k * η * r ^ (b - 1) * S r) r ∧
      r * (k * η * r ^ (b - 1) * S r) = k * η * r ^ b * S r := by
  dsimp only
  intro r hr
  have hint_tail : IntegrableOn (fun s : ℝ => s ^ (b - 1) * S s) (Set.Ioi (r / 2)) := by
    have hdom : IntegrableOn (fun s : ℝ => C * s ^ (b - 5)) (Set.Ioi (r / 2)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : b - 5 < -1) (by linarith)).const_mul C
    refine hdom.mono' ?_ ?_
    · exact (((continuousOn_id.rpow_const (fun s hs => Or.inl (ne_of_gt (by
        change 0 < s; linarith [Set.mem_Ioi.mp hs])))).mul
        (hS_cont.mono (fun s hs => Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hs]))))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := by linarith [Set.mem_Ioi.mp hs]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
      have hS1 : |S s| ≤ C / s ^ 4 := le_trans (hS_bd s (le_of_lt hs_pos))
        (div_le_div_of_nonneg_left hC (by positivity)
          (pow_le_pow_left₀ (le_of_lt hs_pos) (by linarith) 4))
      calc s ^ (b - 1) * |S s|
          ≤ s ^ (b - 1) * (C / s ^ 4) :=
            mul_le_mul_of_nonneg_left hS1 (Real.rpow_nonneg (le_of_lt hs_pos) _)
        _ = C * s ^ (b - 5) := by
            rw [show s ^ 4 = s ^ (4 : ℝ) by norm_cast, mul_div_assoc', mul_comm (s ^ (b - 1)) C,
              mul_div_assoc, ← Real.rpow_sub hs_pos]
            congr 2; ring
  have hsplit : ∀ y : ℝ, r / 2 < y →
      ∫ s in Set.Ioi y, s ^ (b - 1) * S s =
        (∫ s in Set.Ioi (r / 2), s ^ (b - 1) * S s) - ∫ s in (r / 2)..y, s ^ (b - 1) * S s := by
    intro y hy
    have hunion : Set.Ioi (r / 2) = Set.Ioc (r / 2) y ∪ Set.Ioi y :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hy)).symm
    have hdisj : Disjoint (Set.Ioc (r / 2) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
    have h1 : IntegrableOn (fun s => s ^ (b - 1) * S s) (Set.Ioc (r / 2) y) :=
      hint_tail.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun s => s ^ (b - 1) * S s) (Set.Ioi y) :=
      hint_tail.mono_set (Set.Ioi_subset_Ioi (le_of_lt hy))
    have hsum : ∫ s in Set.Ioi (r / 2), s ^ (b - 1) * S s =
        (∫ s in Set.Ioc (r / 2) y, s ^ (b - 1) * S s) + ∫ s in Set.Ioi y, s ^ (b - 1) * S s := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2]
    rw [intervalIntegral.integral_of_le (le_of_lt hy)]
    linarith
  have hcont_at : ContinuousAt (fun s => s ^ (b - 1) * S s) r :=
    (continuousAt_id.rpow_const (Or.inl (ne_of_gt hr))).mul
      (hS_cont.continuousAt (Ici_mem_nhds hr))
  have hftc : HasDerivAt (fun y => ∫ s in (r / 2)..y, s ^ (b - 1) * S s) (r ^ (b - 1) * S r) r := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcont_at
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hint_tail.mono_set Set.Ioc_subset_Ioi_self)
    · have hsc : ContinuousOn (fun s => s ^ (b - 1) * S s) (Set.Ioi (r / 2)) :=
        (continuousOn_id.rpow_const (fun s hs => Or.inl (ne_of_gt (by
          change 0 < s; linarith [Set.mem_Ioi.mp hs])))).mul
          (hS_cont.mono (fun s hs => Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hs])))
      have hsm := hsc.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioi r
      rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds (by linarith : r / 2 < r))] at hsm
  have hderiv_Ioi : HasDerivAt (fun y => ∫ s in Set.Ioi y, s ^ (b - 1) * S s)
      (-(r ^ (b - 1) * S r)) r := by
    have hd := (hasDerivAt_const r (∫ s in Set.Ioi (r / 2), s ^ (b - 1) * S s)).sub hftc
    rw [zero_sub] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with y hy
    exact hsplit y hy
  refine ⟨?_, ?_⟩
  · have h := hderiv_Ioi.const_mul (-(k * η))
    convert h using 1
    ring
  · have hpow : r * r ^ (b - 1) = r ^ b := by
      conv_lhs => arg 1; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      congr 1; ring
    calc r * (k * η * r ^ (b - 1) * S r) = k * η * (r * r ^ (b - 1)) * S r := by ring
      _ = k * η * r ^ b * S r := by rw [hpow]

/-- Target 04 (Theorem 3 Part 2): All-`γ` sharp attainment identities at order `L^(2-γ)` for
every `0 < γ < 2`: exact exponent relations `nb = 5c` and `(1+k)b + k = c`, exact `N_Ψ`
cancellation formula and strict central monotonicity, baseline Plummer convexity bracket
`20 X² ρ₀` with cusp singular positivity, and `L^b F(E)` transverse/radial pressure ratio
`1 + b/2` with auxiliary LOS-canceling shift `w(r)`. -/
theorem t04_all_gamma_attainment_and_exact_cancellation :
    (∀ γ : ℝ, 0 < γ → γ < 2 →
      let b : ℝ := 2 - γ
      let k : ℝ := b / 2
      let c : ℝ := b * (b + 3) / 2
      let n : ℝ := 5 * (b + 3) / 2
      n * b = 5 * c ∧
      (1 + k) * b + k = c ∧
      n * (n - 1) = 5 * (1 + k) * n + 3 * n / 2 ∧
      5 * (1 + k) - (n - 1) = -(3 / 2 : ℝ) ∧
      0 < (γ ^ 2 + γ * b) * ((1 + b) * c)) ∧
    (∀ (γ u X A : ℝ), 0 < γ → γ < 2 → 0 < u → 0 < X → 0 < A →
      let b : ℝ := 2 - γ
      let k : ℝ := b / 2
      let c : ℝ := b * (b + 3) / 2
      let n : ℝ := 5 * (b + 3) / 2
      n * A < 1 →
      0 < X + c * A - (1 + k) * n * X * A →
      let tau : ℝ := u * (X + c * A - (1 + k) * n * X * A) / (1 - n * A)
      let negDotN : ℝ := u ^ 5 * (5 * X + n * b * A - n * (n - 1) * X * A)
      negDotN / tau = u ^ 4 * (1 - n * A) * (5 - (3 * n / 2) / (1 / A + c / X - (1 + k) * n))) ∧
    (∀ γ : ℝ, 0 < γ → γ < 2 →
      let b : ℝ := 2 - γ
      let k : ℝ := b / 2
      let c : ℝ := b * (b + 3) / 2
      let n : ℝ := 5 * (b + 3) / 2
      ∃ δ : ℝ, 0 < δ ∧
        ∀ X₁ A₁ X₂ A₂ : ℝ,
          0 < X₁ → X₁ < X₂ → X₂ < δ →
          0 < A₁ → A₁ < A₂ → A₂ < δ →
          0 < (1 - n * A₂) * (5 - (3 * n / 2) / (1 / A₂ + c / X₂ - (1 + k) * n)) ∧
          (1 - n * A₂) * (5 - (3 * n / 2) / (1 / A₂ + c / X₂ - (1 + k) * n)) <
            (1 - n * A₁) * (5 - (3 * n / 2) / (1 / A₁ + c / X₁ - (1 + k) * n))) ∧
    (∀ r : ℝ, 0 < r →
      let ρ₀ : ℝ → ℝ := fun s => 3 * (plummerU s) ^ 5 / (4 * Real.pi)
      let X : ℝ := r ^ 2 * (plummerU r) ^ 2
      r * deriv ρ₀ r = -(5 * X) * ρ₀ r ∧
      r * deriv (fun s => s * deriv ρ₀ s) r - (2 - 3 * X) * (r * deriv ρ₀ r) =
        20 * X ^ 2 * ρ₀ r ∧
      0 ≤ 20 * X ^ 2 * ρ₀ r) ∧
    (∀ b : ℝ, 0 < b →
      (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 3)) /
        (2 * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (b + 1) * (Real.cos θ) ^ 2) =
        1 + b / 2) ∧
    (∀ (S : ℝ → ℝ) (b k η C : ℝ), 0 < b → b < 2 → k = b / 2 → 0 ≤ C →
      ContinuousOn S (Set.Ici 0) →
      (∀ s : ℝ, 0 ≤ s → |S s| ≤ C / (1 + s) ^ 4) →
      let w : ℝ → ℝ := fun r => -(k * η) * ∫ s in Set.Ioi r, s ^ (b - 1) * S s
      ∀ r : ℝ, 0 < r →
        HasDerivAt w (k * η * r ^ (b - 1) * S r) r ∧
        r * (k * η * r ^ (b - 1) * S r) = k * η * r ^ b * S r) := by
  exact ⟨t04_part1_params, t04_part2_cancellation, t04_part3_monotonicity,
    t04_part4_plummer_convexity, t04_part5_angular_ratio, t04_part6_aux_shift⟩

end GalaxyAstrometry
