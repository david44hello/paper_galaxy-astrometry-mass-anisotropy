/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# One Proper-Motion Direction Breaks the Galaxy Dark-Matter Mass–Anisotropy Degeneracy

Zero-custom-definition (`definition_names: []`) standalone pure-Mathlib specification of all five
main theorems of *One Proper-Motion Direction Breaks the Galaxy Dark-Matter Mass–Anisotropy
Degeneracy* (Zenodo Concept DOI `10.5281/zenodo.25184681`):

1. **Theorem 1 (Arbitrary-Order, Multi-Population Physical Non-Identifiability):** Exact interior
   tensor-Jeans polynomial divergence recursion uniqueness, global scalar virial identity linking
   projected line-of-sight pressure `2π ∫ p Z(p) dp` to `(4π/3) ∫ r³ ν(r) g(r) dr`, and strict
   positive-definiteness of angular Gram matrices `Gram_{ij} = ∫_0^π sin^{2i+2j+1} θ dθ`.
2. **Theorem 2 (Sharp LOS-Only Minimax Laws):** Discrete Pinsker inequality and LOS-only
   map-error (`min{J, log(1/ε)}^{-s}`) and finite-star (`min{J, log n}^{-s}`) minimax rate
   balancing.
3. **Theorem 3 (Sharp `O(L^{2-γ})` Core–Cusp Threshold, Rational Twins & Textbook-Plummer Cusp
   ODE Contraction):** Poisson potential-drop asymptotics for `r^{-γ}` cusps (`0 < γ < 2`), Abel
   projection injectivity, strict core DF positivity/monotonicity and kernel-checked bivariate
   positivity of all eight cleared Eddington sign functions on `(0, 1) × (0, 1/20]` for the
   explicit rational `n = 11` core-vs-`1/r`-cusp twins, and unconditional Banach contraction
   existence and uniqueness for the textbook-Plummer `+ L E⁸` `1/r`-cusp integral fixed-point
   operator.
4. **Theorem 4 (Exact Projected-Jeans Closure, `3/2`-Order Riemann–Liouville Adjoint & Uniform
   Orientation Crossover Law):** Exact projected-Jeans identities
   `Q = R + T - Z = 2 ∫_p^∞ ν g √(r² - p²) dr` and `Q'(p) = -p 𝒜[ν g / r](p)`, Volterra closure
   `U = H_θ(D_θ - Z)` for all `θ ∈ (0, 1]`, model-free kinematic-distance null identity
   `∫ p (R + T - 2 Z) dp = 0`, exact `3/2`-order Riemann–Liouville adjoint pairing
   `∫ (D_L^{3/2} κ)(I_R^{3/2} F) = (π/2) ∫ κ F`, uniform Volterra `L²`-adjoint bound
   `‖H_θ* ψ‖_{L²} ≤ 2 ‖ψ‖_{L²}`, unique positive root of `h^{s+3/2} (θ + h) = ε`, and zero-integral
   bump forward Abel scaling.
5. **Theorem 5 (Exact Discrete-Star Minimax Orientation Law):** Unique positive root and uniform
   regime bounds for `h^{s+2} (θ + h) = √(log n / n)` (yielding the full one-derivative radial
   advantage over `θ = 0`) together with exact median-of-means binomial-Chernoff concentration
   `≤ (√3 / 2)^{2m+1}`.

Scope boundary: multi-dimensional empirical-process coupling for finite-sample star catalogs and
numerical galaxy-modeling benchmarks remain outside this standalone pure-Mathlib target.
-/

@[expose] public section

namespace GalaxyAstrometryTarget

open scoped BigOperators

theorem galaxy_astrometry_core_theorems :
    let plummerU : ℝ → ℝ := fun r => 1 / Real.sqrt (1 + r ^ 2)
    let plummerF0 : ℝ → ℝ := fun E => (32 * Real.sqrt 2 / (7 * Real.pi ^ 2)) * E ^ (7 / 2 : ℝ)
    let abelOp : (ℝ → ℝ) → ℝ → ℝ := fun f p =>
      2 * ∫ r in Set.Ioi p, r * f r / Real.sqrt (r ^ 2 - p ^ 2)
    let projQOp : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun ν g p =>
      2 * ∫ r in Set.Ioi p, ν r * g r * Real.sqrt (r ^ 2 - p ^ 2)
    let dirPress : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun θ R T p => θ * R p + (1 - θ) * T p
    let volterraH : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun θ F p => ∫ t in (0 : ℝ)..1, F (p * t ^ θ)
    let volterraHAdj : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun θ ψ p =>
      ∫ t in (0 : ℝ)..1, t ^ (-θ) * ψ (p * t ^ (-θ))
    let rlLeft32 : (ℝ → ℝ) → ℝ → ℝ := fun κ x =>
      ∫ t in (0 : ℝ)..x, (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t
    let rlRight32 : (ℝ → ℝ) → ℝ → ℝ := fun F x => ∫ y in Set.Ioi x, Real.sqrt (y - x) * F y
    let dTr : ℝ → ℝ → ℝ := fun η t => 1 - 11 * η * t * (1 - t ^ 2) ^ 2
    let gCusp : ℝ → ℝ → ℝ := fun η t =>
      t + η * (1 - t ^ 2) ^ 2 * (2 - (11 / 2 : ℝ) * t ^ 2) / dTr η t
    let bTot : ℝ → ℝ → ℝ := fun η t => 2 * gCusp η t / t + deriv (gCusp η) t
    let fCore : ℝ → ℝ → ℝ → ℝ := fun η E L =>
      plummerF0 E - (990 * η / (2 * Real.pi ^ 2)) * L * E ^ 8
    let eddyC : (ℝ → ℝ) → ℝ → ℝ := fun B t => 5 * t * B t - (1 - t ^ 2) * deriv B t
    let eddyH : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun B G t =>
      4 * t * eddyC B t * G t + (1 - t ^ 2) * (eddyC B t * deriv G t - deriv (eddyC B) t * G t)
    let plummerCuspB : ℝ → ℝ → ℝ → ℝ := fun η t Y =>
      (2 * Y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * Y ^ 10) /
        (1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 * Y ^ 10)
    let plummerCuspOp : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun η Z t =>
      ∫ b in (0 : ℝ)..1,
        let a : ℝ := t + (1 - t) * b
        ((1 - b) ^ (3 / 2 : ℝ) * (1 + a) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ)) *
          plummerCuspB η a (1 + η * (1 - a ^ 2) ^ 2 * Z a)
    -- (1) Theorem 1: Tensor-Jeans recursion uniqueness, global scalar virial identity,
    --     and strict angular Gram positive-definiteness
    ((∀ (n : ℕ) (Zmax : ℝ) (m₁ m₂ : Fin (n + 1) → ℝ → ℝ) (rhs : Fin n → ℝ → ℝ),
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
        let Z : ℝ → ℝ := fun p =>
          2 * ∫ r in Set.Ioi p,
            (P_t r + (1 - p ^ 2 / r ^ 2) * (P_r r - P_t r)) * (r / Real.sqrt (r ^ 2 - p ^ 2))
        ∫ p in Set.Ioi (0 : ℝ), 2 * Real.pi * p * Z p =
          (4 * Real.pi / 3) * ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * ν r * g r) ∧
     (∀ (K : ℕ) (v : Fin (K + 1) → ℝ), (∃ i : Fin (K + 1), v i ≠ 0) →
        0 < ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          v i * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * i.1 + 2 * j.1 + 1)) * v j)) ∧
    -- (2) Theorem 2: Discrete Pinsker inequality & matching LOS-only map and finite-star minimax laws
    ((∀ (m : ℕ) (p q : Fin m → ℝ),
        (∀ i : Fin m, 0 ≤ p i ∧ 0 < q i) →
        (∑ i : Fin m, p i = 1) → (∑ i : Fin m, q i = 1) →
        (∑ i : Fin m, |p i - q i|) ^ 2 ≤ 2 * ∑ i : Fin m, p i * Real.log (p i / q i)) ∧
     (∀ (s : ℕ) (C₁ C₂ ρ ρ₀ : ℝ), 1 ≤ s → 0 < C₁ → 0 < C₂ → 1 < ρ → ρ < ρ₀ →
        ∃ c₀ C_up ε₀ : ℝ, 0 < c₀ ∧ 0 < C_up ∧ 0 < ε₀ ∧
          ∀ (J : ℕ) (ε : ℝ), 1 ≤ J → ε ∈ Set.Ioo 0 ε₀ →
            let N : ℕ := min J (max 1 (Nat.floor (c₀ * Real.log (1 / ε))))
            1 ≤ N ∧
            C₁ * (N : ℝ) ^ (-(s : ℤ)) + C₂ * ((N : ℝ) ^ 2 * ρ ^ N * ε + (ρ / ρ₀) ^ N) ≤
              C_up * (min (J : ℝ) (Real.log (1 / ε))) ^ (-(s : ℤ))) ∧
     (∀ (s : ℕ) (C₁ C₂ c₂ ρ ρ₀ : ℝ),
        1 ≤ s → 0 < C₁ → 0 < C₂ → 0 < c₂ → 1 < ρ → ρ < ρ₀ →
        ∃ c₀ C_up : ℝ, ∃ n₀ : ℕ, 0 < c₀ ∧ 0 < C_up ∧ 3 ≤ n₀ ∧
          ∀ (J n : ℕ), 1 ≤ J → n₀ ≤ n →
            let N : ℕ := min J (max 1 (Nat.floor (c₀ * Real.log (n : ℝ))))
            1 ≤ N ∧
            C₁ * (N : ℝ) ^ (-(s : ℤ)) +
              C₂ * ((N : ℝ) ^ 2 * ρ ^ N * (n : ℝ) ^ (-(1 / 4 : ℝ)) + (ρ / ρ₀) ^ N +
                (N : ℝ) * Real.exp (-(c₂ * ((n / N : ℕ) : ℝ) / Real.sqrt (n : ℝ)))) ≤
              C_up * (min (J : ℝ) (Real.log (n : ℝ))) ^ (-(s : ℤ)))) ∧
    -- (3) Theorem 3: Core-vs-cusp obstruction & Abel injectivity, rational n=11 core-cusp twins
    --     (8 bivariate Eddington positivity certificates), and textbook-Plummer cusp ODE contraction
    ((∀ (ρ g : ℝ → ℝ) (γ c R : ℝ), 0 < γ → γ < 2 → 0 < c → 0 < R →
        ContinuousOn ρ (Set.Ioc 0 R) →
        Filter.Tendsto (fun r => r ^ γ * ρ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) →
        (∀ r ∈ Set.Ioc 0 R, g r = (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) →
        Filter.Tendsto (fun r => (∫ s in (0 : ℝ)..r, g s) / r ^ (2 - γ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * c / ((3 - γ) * (2 - γ))))) ∧
     (∀ (ν₁ ν₂ : ℝ → ℝ) (C : ℝ), 0 ≤ C →
        ContinuousOn ν₁ (Set.Ici 0) → ContinuousOn ν₂ (Set.Ici 0) →
        (∀ r : ℝ, 0 ≤ r → |ν₁ r| ≤ C / (1 + r) ^ 3 ∧ |ν₂ r| ≤ C / (1 + r) ^ 3) →
        (∀ p : ℝ, 0 < p → abelOp ν₁ p = abelOp ν₂ p) →
        ∀ r : ℝ, 0 ≤ r → ν₁ r = ν₂ r) ∧
     (∀ η r E L : ℝ, 0 < η → η ≤ 1 / 20 → 0 ≤ r → 0 < E → E < plummerU r →
        0 ≤ L → L ≤ r * Real.sqrt (2 * (plummerU r - E)) →
        0 < fCore η E L ∧ 0 < deriv (fun e => fCore η e L) E) ∧
     (∀ η t : ℝ, 0 < η → η ≤ 1 / 20 → 0 < t → t < 1 →
        0 < dTr η t ∧ 0 < gCusp η t ∧ 0 < eddyC (dTr η) t ∧ 0 < eddyH (dTr η) (gCusp η) t ∧
        0 < bTot η t ∧ 0 < eddyC (bTot η) t ∧ 0 < eddyH (bTot η) (gCusp η) t ∧
        0 < eddyH (bTot η) (gCusp η) t - (1 / 100 : ℝ) * eddyH (dTr η) (gCusp η) t) ∧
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
            Filter.Tendsto (fun t => G t / t) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)) ∧
    -- (4) Theorem 4: Projected-Jeans closure, bounded Volterra operator H_θ & adjoint H_θ*,
    --     3/2-order Riemann–Liouville adjoint pairing, and orientation crossover map law
    ((∀ (P_r P_t ν g : ℝ → ℝ) (C : ℝ), 0 ≤ C →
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
          Q p = projQOp ν g p ∧ HasDerivAt Q (-(p * abelOp (fun r => ν r * g r / r) p)) p) ∧
     (∀ (θ : ℝ) (R T Z : ℝ → ℝ), 0 < θ → θ ≤ 1 →
        let U : ℝ → ℝ := fun p => T p - Z p
        ContinuousOn U (Set.Ici 0) →
        ContinuousOn (fun p => dirPress θ R T p - Z p) (Set.Ici 0) →
        (∀ p : ℝ, 0 < p → HasDerivAt U ((R p - T p) / p) p) →
        ∀ p : ℝ, 0 < p → U p = volterraH θ (fun s => dirPress θ R T s - Z s) p) ∧
     (∀ (R T Z : ℝ → ℝ),
        let U : ℝ → ℝ := fun s => T s - Z s
        ContinuousOn U (Set.Ici 0) →
        Filter.Tendsto (fun s => s ^ 2 * U s) Filter.atTop (nhds 0) →
        (∀ s : ℝ, 0 < s → HasDerivAt U ((R s - T s) / s) s) →
        MeasureTheory.IntegrableOn (fun p => p * (R p + T p - 2 * Z p)) (Set.Ioi 0) →
        ∫ p in Set.Ioi (0 : ℝ), p * (R p + T p - 2 * Z p) = 0) ∧
     (∀ (κ F : ℝ → ℝ) (a b : ℝ), 0 < a → a < b →
        ContDiff ℝ 2 κ → (∀ x : ℝ, x ∉ Set.Ioo a b → κ x = 0) →
        ContinuousOn F (Set.Ici 0) → (∀ y : ℝ, b < y → F y = 0) →
        ∫ x in Set.Ioi (0 : ℝ), rlLeft32 κ x * rlRight32 F x =
          (Real.pi / 2) * ∫ y in Set.Ioi (0 : ℝ), κ y * F y) ∧
     (∀ (θ : ℝ) (ψ : ℝ → ℝ) (a b : ℝ), 0 < θ → θ ≤ 1 → 0 < a → a < b →
        ContinuousOn ψ (Set.Ici 0) → (∀ p : ℝ, p ∉ Set.Icc a b → ψ p = 0) →
        ∫ p in Set.Ioi (0 : ℝ), (volterraHAdj θ ψ p) ^ 2 ≤
          4 * ∫ p in Set.Ioi (0 : ℝ), (ψ p) ^ 2) ∧
     (∀ (s : ℕ) (θ ε : ℝ), 1 ≤ s → 0 ≤ θ → θ ≤ 1 → 0 < ε →
        ∃! h : ℝ, 0 < h ∧ h ^ ((s : ℝ) + 3 / 2) * (θ + h) = ε) ∧
     (∀ (b : ℝ → ℝ) (A B : ℝ) (s : ℕ), 0 < A → A < B → 1 ≤ s →
        ContDiff ℝ 2 b → (∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → b x = 0) →
        (∫ x in (0 : ℝ)..1, b x = 0) →
        ∃ C : ℝ, 0 < C ∧
          ∀ (r₀ ℓ : ℝ), A ≤ r₀ → 0 < ℓ → r₀ + ℓ ≤ B →
            let w : ℝ → ℝ := fun r => ℓ ^ ((s : ℝ) + 2) * b ((r - r₀) / ℓ)
            ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ, 0 < p →
              |abelOp w p + θ * (p * deriv (abelOp w) p)| ≤
                C * ℓ ^ ((s : ℝ) + 3 / 2) * (θ + ℓ))) ∧
    -- (5) Theorem 5: Finite-star orientation crossover equation & median-of-means Chernoff bound
    ((∀ (s n : ℕ) (θ : ℝ), 1 ≤ s → 3 ≤ n → 0 ≤ θ → θ ≤ 1 →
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
          (Real.sqrt 3 / 2) ^ (2 * m + 1))) := by
  sorry

end GalaxyAstrometryTarget
