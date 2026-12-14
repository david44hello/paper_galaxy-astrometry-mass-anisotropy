-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

/-- Closed-form pure-Mathlib witnesses proving that all `Core.Basic` definitions (Plummer baseline,
compactified radius, rational `n = 11` core-vs-`1/r`-cusp profiles, directional pressure,
Volterra closure, Bernoulli KL, and minimax rate functions) are non-vacuously inhabited and
well-behaved at concrete parameter points. -/
theorem nv_plummer_and_projection_witnesses :
    plummerU 0 = 1 ∧
    plummerG0 0 = 0 ∧
    plummerNu 1 0 = 1 ∧
    compactT 0 = 0 ∧
    dTr (1 / 20) 0 = 1 ∧
    dTr (1 / 20) 1 = 1 ∧
    gCusp (1 / 20) 0 = 1 / 10 ∧
    gCusp (1 / 20) 1 = 1 ∧
    dirPress (1 / 2) (fun _ => 3) (fun _ => 1) 0 = 2 ∧
    volterraH (1 / 2) (fun _ => 1) 1 = 1 ∧
    bernoulliKL (1 / 2) (1 / 2) = 0 ∧
    losMapRate 1 1 (Real.exp (-1)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [plummerU]
  · simp [plummerG0]
  · simp [plummerNu]
  · simp [compactT]
  · norm_num [dTr]
  · norm_num [dTr]
  · norm_num [gCusp, dTr]
  · norm_num [gCusp, dTr]
  · norm_num [dirPress]
  · simp [volterraH]
  · simp [bernoulliKL]
  · simp [losMapRate, one_div, Real.log_inv]

end GalaxyAstrometry
