-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators

/-! ### Baseline Plummer Potential, Force, and Multi-Scale Tracers -/

/-- Baseline isotropic Plummer relative potential `u(r) = (1 + r²)^(-1/2)`. -/
noncomputable def plummerU (r : ℝ) : ℝ :=
  1 / Real.sqrt (1 + r ^ 2)

/-- Baseline isotropic Plummer inward gravitational acceleration `g₀(r) = r u(r)³`. -/
noncomputable def plummerG0 (r : ℝ) : ℝ :=
  r * (plummerU r) ^ 3

/-- Multi-scale Plummer tracer density `ν_a(r) = (r² + a)^(-5/2)`. -/
noncomputable def plummerNu (a r : ℝ) : ℝ :=
  1 / ((r ^ 2 + a) ^ 2 * Real.sqrt (r ^ 2 + a))

/-- Compactified radial coordinate `t(r) = r / √(1 + r²) = r u(r) ∈ [0, 1)`. -/
noncomputable def compactT (r : ℝ) : ℝ :=
  r * plummerU r

/-- Isotropic Plummer Eddington distribution function `F₀(E) = (32√2 / (7π²)) E^(7/2)`. -/
noncomputable def plummerF0 (E : ℝ) : ℝ :=
  (32 * Real.sqrt 2 / (7 * Real.pi ^ 2)) * E ^ (7 / 2 : ℝ)

/-! ### Abel Projection, Scalar Force Functional, and Single-Direction Proper Motions -/

/-- Classical spherical Abel projection `𝒜[f](p) = 2 ∫_p^∞ (r f(r) / √(r² - p²)) dr`. -/
noncomputable def abelOp (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  2 * ∫ r in Set.Ioi p, r * f r / Real.sqrt (r ^ 2 - p ^ 2)

/-- Anisotropy-free projected force integral `Q[ν, g](p) = 2 ∫_p^∞ ν(r) g(r) √(r² - p²) dr`. -/
noncomputable def projQOp (ν g : ℝ → ℝ) (p : ℝ) : ℝ :=
  2 * ∫ r in Set.Ioi p, ν r * g r * Real.sqrt (r ^ 2 - p ^ 2)

/-- Directional projected proper-motion pressure `D_θ(p) = θ R(p) + (1 - θ) T(p)`. -/
noncomputable def dirPress (θ : ℝ) (R T : ℝ → ℝ) (p : ℝ) : ℝ :=
  θ * R p + (1 - θ) * T p

/-- Bounded Volterra closure operator `H_θ F(p) = ∫_0^1 F(p t^θ) dt` (`θ ∈ (0, 1]`). -/
noncomputable def volterraH (θ : ℝ) (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, F (p * t ^ θ)

/-- Formal `L²` adjoint `(H_θ* ψ)(p) = ∫_0^1 t^(-θ) ψ(p t^(-θ)) dt` (`θ ∈ (0, 1]`). -/
noncomputable def volterraHAdj (θ : ℝ) (ψ : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (-θ) * ψ (p * t ^ (-θ))

/-- Unnormalized `3/2`-order left Riemann–Liouville derivative `D_L^(3/2) κ(x) = ∫_0^x (x - t)^(-1/2) κ''(t) dt`. -/
noncomputable def rlLeft32 (κ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (x - t) ^ (-(1 / 2 : ℝ)) * iteratedDeriv 2 κ t

/-- Right `3/2`-order Abel–Riemann–Liouville integral `(I_R^(3/2) F)(x) = ∫_x^∞ √(y - x) F(y) dy`. -/
noncomputable def rlRight32 (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi x, Real.sqrt (y - x) * F y

/-! ### Exact Rational `n = 11` Core-vs-`1/r`-Cusp Twins and Eddington Operators -/

/-- Rational tracer density factor `D_tr(η, t) = 1 - 11 η t (1 - t²)²` (`n = 11`). -/
noncomputable def dTr (η t : ℝ) : ℝ :=
  1 - 11 * η * t * (1 - t ^ 2) ^ 2

/-- Rational `1/r`-cusp gravity factor `G(η, t) = t + η (1 - t²)² (2 - (11/2) t²) / D_tr(η, t)`. -/
noncomputable def gCusp (η t : ℝ) : ℝ :=
  t + η * (1 - t ^ 2) ^ 2 * (2 - (11 / 2 : ℝ) * t ^ 2) / dTr η t

/-- Total gravitating density factor `B_tot(η, t) = 2 G(η, t) / t + G'(η, t)` (`4π ρ₁ = u⁵ B_tot`). -/
noncomputable def bTot (η t : ℝ) : ℝ :=
  2 * gCusp η t / t + deriv (gCusp η) t

/-- Cored companion phase-space distribution `f_core(η, E, L) = F₀(E) - (990 η / (2π²)) L E⁸`. -/
noncomputable def fCore (η E L : ℝ) : ℝ :=
  plummerF0 E - (990 * η / (2 * Real.pi ^ 2)) * L * E ^ 8

/-- Compactified-radius first Eddington operator `C(B)(t) = 5 t B(t) - (1 - t²) B'(t)`. -/
noncomputable def eddyC (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  5 * t * B t - (1 - t ^ 2) * deriv B t

/-- Compactified-radius second Eddington (convexity) operator
`H(B, G)(t) = 4 t C(B)(t) G(t) + (1 - t²) (C(B)(t) G'(t) - C(B)'(t) G(t))`. -/
noncomputable def eddyH (B G : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * t * eddyC B t * G t + (1 - t ^ 2) * (eddyC B t * deriv G t - deriv (eddyC B) t * G t)

/-! ### Textbook-Plummer `+ L E⁸` `1/r`-Cusp ODE Fixed-Point Operator -/

/-- Rational integrand kernel `B(η, t, Y) = (2 Y¹¹ - (11/2) t² Y¹⁰) / (1 + (11/2) η t (1 - t²)² Y¹⁰)`. -/
noncomputable def plummerCuspB (η t Y : ℝ) : ℝ :=
  (2 * Y ^ 11 - (11 / 2 : ℝ) * t ^ 2 * Y ^ 10) /
    (1 + (11 / 2 : ℝ) * η * t * (1 - t ^ 2) ^ 2 * Y ^ 10)

/-- Compactified integral contraction operator `T_η(Z)(t)` for the textbook-Plummer `+ L E⁸` cusp ODE. -/
noncomputable def plummerCuspOp (η : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ b in (0 : ℝ)..1,
    let a : ℝ := t + (1 - t) * b
    ((1 - b) ^ (3 / 2 : ℝ) * (1 + a) ^ (3 / 2 : ℝ) / (1 + t) ^ (5 / 2 : ℝ)) *
      plummerCuspB η a (1 + η * (1 - a ^ 2) ^ 2 * Z a)

/-! ### Information-Theoretic and Minimax Rate Definitions -/

/-- Binary Bernoulli Kullback–Leibler divergence `D_KL(Ber(p) ‖ Ber(q))`. -/
noncomputable def bernoulliKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- LOS-only map-error minimax benchmark rate `min(J, log(1/ε))^(-s)`. -/
noncomputable def losMapRate (s J : ℕ) (ε : ℝ) : ℝ :=
  (min (J : ℝ) (Real.log (1 / ε))) ^ (-(s : ℤ))

/-- LOS-only finite-star minimax benchmark rate `min(J, log n)^(-s)`. -/
noncomputable def losStarRate (s J n : ℕ) : ℝ :=
  (min (J : ℝ) (Real.log (n : ℝ))) ^ (-(s : ℤ))

end GalaxyAstrometry
