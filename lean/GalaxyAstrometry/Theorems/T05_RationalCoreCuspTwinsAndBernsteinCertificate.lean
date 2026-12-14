-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GalaxyAstrometry.Core.Basic

@[expose] public section

namespace GalaxyAstrometry

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Computable 1D and 2D Integer Polynomial + Bernstein Positivity Engine -/

private def add1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add1 p q

private def scale1 (c : ℤ) : List ℤ → List ℤ :=
  List.map (c * ·)

private def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add1 (scale1 a q) (0 :: mul1 p q)

private def trim1 : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    match trim1 p with
    | [] => if a == 0 then [] else [a]
    | rest => a :: rest

private noncomputable def eval1 : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * eval1 p x

private lemma eval1_add1 (p q : List ℤ) (x : ℝ) :
    eval1 (add1 p q) x = eval1 p x + eval1 q x := by
  induction p generalizing q with
  | nil => simp [add1, eval1]
  | cons a p ih =>
    cases q with
    | nil => simp [add1, eval1]
    | cons b q =>
      simp only [add1, eval1, Int.cast_add, ih q]
      ring

private lemma eval1_scale1 (c : ℤ) (p : List ℤ) (x : ℝ) :
    eval1 (scale1 c p) x = (c : ℝ) * eval1 p x := by
  induction p with
  | nil => simp [scale1, eval1]
  | cons a p ih =>
    have hcons : scale1 c (a :: p) = (c * a) :: scale1 c p := rfl
    rw [hcons, eval1, eval1, ih]
    push_cast
    ring

private lemma eval1_mul1 (p q : List ℤ) (x : ℝ) :
    eval1 (mul1 p q) x = eval1 p x * eval1 q x := by
  induction p with
  | nil => simp [mul1, eval1]
  | cons a p ih =>
    simp only [mul1, eval1_add1, eval1_scale1, eval1, Int.cast_zero, zero_add, ih]
    ring

private lemma eval1_trim1 (p : List ℤ) (x : ℝ) :
    eval1 (trim1 p) x = eval1 p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim1]
    cases h : trim1 p with
    | nil =>
      rw [h] at ih
      simp only [eval1] at ih ⊢
      by_cases ha : a = 0
      · subst ha; simp [eval1, ← ih]
      · have hne : (a == 0) = false := beq_false_of_ne ha
        simp [hne, eval1, ← ih]
    | cons b rest =>
      rw [h] at ih
      show (a : ℝ) + x * eval1 (b :: rest) x = (a : ℝ) + x * eval1 p x
      rw [ih]

private def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => trim1 (add1 a b) :: add2 p q

private def neg2 (p : List (List ℤ)) : List (List ℤ) :=
  p.map (scale1 (-1))

private def sub2 (p q : List (List ℤ)) : List (List ℤ) :=
  add2 p (neg2 q)

private def scale2 (c : ℤ) (p : List (List ℤ)) : List (List ℤ) :=
  p.map (scale1 c)

private def mulRow2 (r : List ℤ) (q : List (List ℤ)) : List (List ℤ) :=
  q.map (fun s => trim1 (mul1 r s))

private def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | r :: p, q => add2 (mulRow2 r q) ([] :: mul2 p q)

private def derivT2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | _ :: p => add2 p ([] :: derivT2 p)

private def trim2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: p =>
    let r' := trim1 r
    match trim2 p with
    | [] => if r'.isEmpty then [] else [r']
    | rest => r' :: rest

private noncomputable def eval2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: p, t, z => eval1 r z + t * eval2 p t z

private lemma eval2_add2 (p q : List (List ℤ)) (t z : ℝ) :
    eval2 (add2 p q) t z = eval2 p t z + eval2 q t z := by
  induction p generalizing q with
  | nil => simp [add2, eval2]
  | cons a p ih =>
    cases q with
    | nil => simp [add2, eval2]
    | cons b q =>
      simp only [add2, eval2, eval1_trim1, eval1_add1, ih q]
      ring

private lemma eval2_scale2 (c : ℤ) (p : List (List ℤ)) (t z : ℝ) :
    eval2 (scale2 c p) t z = (c : ℝ) * eval2 p t z := by
  induction p with
  | nil => simp [scale2, eval2]
  | cons a p ih =>
    have hcons : scale2 c (a :: p) = scale1 c a :: scale2 c p := rfl
    rw [hcons, eval2, eval2, eval1_scale1, ih]
    ring

private lemma eval2_sub2 (p q : List (List ℤ)) (t z : ℝ) :
    eval2 (sub2 p q) t z = eval2 p t z - eval2 q t z := by
  have hneg : neg2 q = scale2 (-1) q := rfl
  dsimp only [sub2]
  rw [hneg, eval2_add2, eval2_scale2]
  push_cast
  ring

private lemma eval2_mulRow2 (r : List ℤ) (q : List (List ℤ)) (t z : ℝ) :
    eval2 (mulRow2 r q) t z = eval1 r z * eval2 q t z := by
  induction q with
  | nil => simp [mulRow2, eval2]
  | cons s q ih =>
    have hcons : mulRow2 r (s :: q) = trim1 (mul1 r s) :: mulRow2 r q := rfl
    rw [hcons, eval2, eval2, eval1_trim1, eval1_mul1, ih]
    ring

private lemma eval2_mul2 (p q : List (List ℤ)) (t z : ℝ) :
    eval2 (mul2 p q) t z = eval2 p t z * eval2 q t z := by
  induction p with
  | nil => simp [mul2, eval2]
  | cons r p ih =>
    simp only [mul2, eval2_add2, eval2_mulRow2, eval2, eval1, zero_add, ih]
    ring

private lemma eval2_trim2 (p : List (List ℤ)) (t z : ℝ) :
    eval2 (trim2 p) t z = eval2 p t z := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    simp only [trim2]
    cases h : trim2 p with
    | nil =>
      rw [h] at ih
      simp only [eval2] at ih ⊢
      cases hr : trim1 r with
      | nil =>
        have hr0 : eval1 r z = 0 := by rw [← eval1_trim1, hr]; rfl
        simp [eval2, hr0, ← ih]
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, eval2, mul_zero, add_zero]
        rw [← hr, eval1_trim1, ← ih]
        ring
    | cons s rest =>
      rw [h] at ih
      show eval1 (trim1 r) z + t * eval2 (s :: rest) t z = eval1 r z + t * eval2 p t z
      rw [eval1_trim1, ih]

private lemma eval2_hasDerivAt_t (p : List (List ℤ)) (t z : ℝ) :
    HasDerivAt (fun x => eval2 p x z) (eval2 (derivT2 p) t z) t := by
  induction p with
  | nil =>
    simp only [derivT2, eval2]
    exact hasDerivAt_const t 0
  | cons r p ih =>
    simp only [derivT2, eval2_add2, eval2, eval1, zero_add]
    have hmul : HasDerivAt (fun x => x * eval2 p x z)
        (1 * eval2 p t z + t * eval2 (derivT2 p) t z) t :=
      (hasDerivAt_id t).mul ih
    have hadd := hmul.const_add (eval1 r z)
    convert hadd using 1
    ring

/-! ### 1D and 2D Exact Integer Horner-Bernstein Positivity Certificate -/

private noncomputable def evalBern1 : List ℤ → ℝ → ℝ
  | [], _ => 0
  | [a], _ => (a : ℝ)
  | a :: rest, x => (a : ℝ) * (1 - x) ^ rest.length + x * evalBern1 rest x

private lemma evalBern1_zero_cons (b : List ℤ) (hb : b ≠ []) (x : ℝ) :
    evalBern1 (0 :: b) x = x * evalBern1 b x := by
  cases b with
  | nil => exact absurd rfl hb
  | cons a rest => simp [evalBern1]

private lemma evalBern1_append_zero (b : List ℤ) (hb : b ≠ []) (x : ℝ) :
    evalBern1 (b ++ [0]) x = (1 - x) * evalBern1 b x := by
  induction b with
  | nil => exact absurd rfl hb
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, evalBern1, List.length_singleton, pow_one,
        Int.cast_zero, mul_zero, add_zero]
      ring
    | cons b rest' =>
      have hne : (b :: rest') ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      simp only [List.cons_append, evalBern1, List.length_append, List.length_cons,
        List.length_nil] at ih' ⊢
      rw [ih', pow_succ]
      ring

private lemma evalBern1_zipWith_add (u v : List ℤ) (h : u.length = v.length) (x : ℝ) :
    evalBern1 (List.zipWith (· + ·) u v) x = evalBern1 u x + evalBern1 v x := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [evalBern1]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases u with
      | nil =>
        cases v with
        | nil => simp [evalBern1]
        | cons _ _ => simp at h
      | cons a' u' =>
        cases v with
        | nil => simp at h
        | cons b' v' =>
          have hlen : (List.zipWith (· + ·) (a' :: u') (b' :: v')).length = (a' :: u').length := by
            rw [List.length_zipWith, h, min_self]
          have hne : List.zipWith (· + ·) (a' :: u') (b' :: v') ≠ [] := by simp
          cases hzip : List.zipWith (· + ·) (a' :: u') (b' :: v') with
          | nil => exact absurd hzip hne
          | cons c rest =>
            rw [List.zipWith_cons_cons, hzip]
            change ((a + b : ℤ) : ℝ) * (1 - x) ^ (c :: rest).length + x * evalBern1 (c :: rest) x =
              ((a : ℝ) * (1 - x) ^ (a' :: u').length + x * evalBern1 (a' :: u') x) +
              ((b : ℝ) * (1 - x) ^ (b' :: v').length + x * evalBern1 (b' :: v') x)
            rw [← hzip, hlen, ih (b' :: v') h, h]
            push_cast
            ring

private lemma evalBern1_map_mul (c : ℤ) (b : List ℤ) (x : ℝ) :
    evalBern1 (b.map (c * ·)) x = (c : ℝ) * evalBern1 b x := by
  induction b with
  | nil => simp [evalBern1]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalBern1]
    | cons b rest' =>
      have hne : (b :: rest').map (c * ·) ≠ [] := by simp
      cases hmap : (b :: rest').map (c * ·) with
      | nil => exact absurd hmap hne
      | cons d rest'' =>
        rw [List.map_cons, hmap]
        change ((c * a : ℤ) : ℝ) * (1 - x) ^ (d :: rest'').length + x * evalBern1 (d :: rest'') x =
          (c : ℝ) * ((a : ℝ) * (1 - x) ^ (b :: rest').length + x * evalBern1 (b :: rest') x)
        rw [← hmap, List.length_map, ih]
        push_cast
        ring

private def bernStep1 (one : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (0 :: one) (one ++ [0])

private lemma bernStep1_len (one : List ℤ) : (bernStep1 one).length = one.length + 1 := by
  simp [bernStep1]

private lemma evalBern1_bernStep1 (one : List ℤ) (hne : one ≠ []) (x : ℝ) :
    evalBern1 (bernStep1 one) x = evalBern1 one x := by
  dsimp [bernStep1]
  rw [evalBern1_zipWith_add _ _ (by simp), evalBern1_zero_cons one hne x,
    evalBern1_append_zero one hne x]
  ring

private def toBern1Aux : List ℤ → List ℤ × List ℤ
  | [] => ([0], [1])
  | [a] => ([a], [1])
  | a :: rest =>
    let res := toBern1Aux rest
    let one' := bernStep1 res.2
    (List.zipWith (· + ·) (0 :: res.1) (one'.map (a * ·)), one')

private lemma toBern1Aux_spec (p : List ℤ) (x : ℝ) :
    (toBern1Aux p).1.length = (toBern1Aux p).2.length ∧
    (toBern1Aux p).2 ≠ [] ∧
    evalBern1 (toBern1Aux p).2 x = 1 ∧
    evalBern1 (toBern1Aux p).1 x = eval1 p x := by
  induction p with
  | nil => simp [toBern1Aux, evalBern1, eval1]
  | cons a rest ih =>
    cases rest with
    | nil => simp [toBern1Aux, evalBern1, eval1]
    | cons b rest' =>
      rcases ih with ⟨hlen, hne2, hone, heval⟩
      have hne1 : (toBern1Aux (b :: rest')).1 ≠ [] := by
        intro h0; rw [h0, List.length_nil] at hlen; exact hne2 (List.eq_nil_of_length_eq_zero hlen.symm)
      have hone' : (bernStep1 (toBern1Aux (b :: rest')).2).length = (toBern1Aux (b :: rest')).2.length + 1 :=
        bernStep1_len _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [toBern1Aux, hlen, bernStep1_len]
      · simp only [toBern1Aux, ne_eq, List.eq_nil_iff_length_eq_zero, bernStep1_len]
        omega
      · simp only [toBern1Aux]
        rw [evalBern1_bernStep1 _ hne2 x, hone]
      · simp only [toBern1Aux]
        rw [evalBern1_zipWith_add _ _ (by simp [hlen, bernStep1_len]),
          evalBern1_zero_cons _ hne1 x, evalBern1_map_mul,
          evalBern1_bernStep1 _ hne2 x, hone, heval, mul_one]
        simp only [eval1]
        ring

private def toBern1 (p : List ℤ) : List ℤ := (toBern1Aux p).1

private lemma evalBern1_toBern1 (p : List ℤ) (x : ℝ) :
    evalBern1 (toBern1 p) x = eval1 p x :=
  (toBern1Aux_spec p x).2.2.2

private lemma evalBern1_nonneg (b : List ℤ) (hb : b.all (fun c => decide (0 ≤ c)) = true)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ evalBern1 b x := by
  induction b with
  | nil => simp [evalBern1]
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    cases rest with
    | nil => simp only [evalBern1]; exact_mod_cast hb.1
    | cons b' rest' =>
      simp only [evalBern1]
      have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hb.1
      have h1x : 0 ≤ 1 - x := by linarith
      have hrest : 0 ≤ evalBern1 (b' :: rest') x := ih hb.2
      positivity

private lemma evalBern1_pos_of_last_pos (b : List ℤ)
    (hb : b.all (fun c => decide (0 ≤ c)) = true)
    (hlast : (match b.getLast? with | some c => decide (0 < c) | none => false) = true)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < evalBern1 b x := by
  induction b with
  | nil => simp at hlast
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, decide_eq_true_eq] at hlast
      simp only [evalBern1]
      exact_mod_cast hlast
    | cons b' rest' =>
      simp only [List.getLast?_cons_cons] at hlast
      have hpos_rest : 0 < evalBern1 (b' :: rest') x := ih hb.2 hlast
      simp only [evalBern1]
      have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hb.1
      have h1x : 0 ≤ 1 - x := by linarith
      have hterm1 : 0 ≤ (a : ℝ) * (1 - x) ^ (b' :: rest').length := by positivity
      have hterm2 : 0 < x * evalBern1 (b' :: rest') x := mul_pos hx0 hpos_rest
      linarith

/-! ### 2D Outer Horner-Bernstein Conversion (`t` outer, `z` inner) -/

private noncomputable def evalBernOuter : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | [r], _, z => eval1 r z
  | r :: rest, t, z => eval1 r z * (1 - t) ^ rest.length + t * evalBernOuter rest t z

private lemma evalBernOuter_nil_cons (b : List (List ℤ)) (hb : b ≠ []) (t z : ℝ) :
    evalBernOuter ([] :: b) t z = t * evalBernOuter b t z := by
  cases b with
  | nil => exact absurd rfl hb
  | cons r rest => simp [evalBernOuter, eval1]

private lemma evalBernOuter_append_nil (b : List (List ℤ)) (hb : b ≠ []) (t z : ℝ) :
    evalBernOuter (b ++ [[]]) t z = (1 - t) * evalBernOuter b t z := by
  induction b with
  | nil => exact absurd rfl hb
  | cons r rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, evalBernOuter, List.length_singleton, pow_one,
        eval1, mul_zero, add_zero]
      ring
    | cons r' rest' =>
      have hne : (r' :: rest') ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      simp only [List.cons_append, evalBernOuter, List.length_append, List.length_cons,
        List.length_nil] at ih' ⊢
      rw [ih', pow_succ]
      ring

private lemma evalBernOuter_zipWith_add1 (u v : List (List ℤ)) (h : u.length = v.length) (t z : ℝ) :
    evalBernOuter (List.zipWith (fun a b => trim1 (add1 a b)) u v) t z =
      evalBernOuter u t z + evalBernOuter v t z := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [evalBernOuter]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases u with
      | nil =>
        cases v with
        | nil => simp [evalBernOuter, eval1_trim1, eval1_add1]
        | cons _ _ => simp at h
      | cons a' u' =>
        cases v with
        | nil => simp at h
        | cons b' v' =>
          have hlen : (List.zipWith (fun x y => trim1 (add1 x y)) (a' :: u') (b' :: v')).length =
              (a' :: u').length := by
            rw [List.length_zipWith, h, min_self]
          have hne : List.zipWith (fun x y => trim1 (add1 x y)) (a' :: u') (b' :: v') ≠ [] := by simp
          cases hzip : List.zipWith (fun x y => trim1 (add1 x y)) (a' :: u') (b' :: v') with
          | nil => exact absurd hzip hne
          | cons c rest =>
            rw [List.zipWith_cons_cons, hzip]
            change eval1 (trim1 (add1 a b)) z * (1 - t) ^ (c :: rest).length + t * evalBernOuter (c :: rest) t z =
              (eval1 a z * (1 - t) ^ (a' :: u').length + t * evalBernOuter (a' :: u') t z) +
              (eval1 b z * (1 - t) ^ (b' :: v').length + t * evalBernOuter (b' :: v') t z)
            rw [← hzip, hlen, eval1_trim1, eval1_add1, ih (b' :: v') h, h]
            ring

private lemma evalBernOuter_map_mul1 (r : List ℤ) (b : List (List ℤ)) (t z : ℝ) :
    evalBernOuter (b.map (fun s => trim1 (mul1 r s))) t z = eval1 r z * evalBernOuter b t z := by
  induction b with
  | nil => simp [evalBernOuter]
  | cons s rest ih =>
    cases rest with
    | nil => simp [evalBernOuter, eval1_trim1, eval1_mul1]
    | cons s' rest' =>
      have hne : (s' :: rest').map (fun s => trim1 (mul1 r s)) ≠ [] := by simp
      cases hmap : (s' :: rest').map (fun s => trim1 (mul1 r s)) with
      | nil => exact absurd hmap hne
      | cons d rest'' =>
        rw [List.map_cons, hmap]
        change eval1 (trim1 (mul1 r s)) z * (1 - t) ^ (d :: rest'').length + t * evalBernOuter (d :: rest'') t z =
          eval1 r z * (eval1 s z * (1 - t) ^ (s' :: rest').length + t * evalBernOuter (s' :: rest') t z)
        rw [← hmap, List.length_map, eval1_trim1, eval1_mul1, ih]
        ring

private def bernStepOuter (one : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (fun a b => trim1 (add1 a b)) ([] :: one) (one ++ [[]])

private lemma bernStepOuter_len (one : List (List ℤ)) : (bernStepOuter one).length = one.length + 1 := by
  simp [bernStepOuter]

private lemma evalBernOuter_bernStepOuter (one : List (List ℤ)) (hne : one ≠ []) (t z : ℝ) :
    evalBernOuter (bernStepOuter one) t z = evalBernOuter one t z := by
  dsimp [bernStepOuter]
  rw [evalBernOuter_zipWith_add1 _ _ (by simp), evalBernOuter_nil_cons one hne t z,
    evalBernOuter_append_nil one hne t z]
  ring

private def toBernOuterAux : List (List ℤ) → List (List ℤ) × List (List ℤ)
  | [] => ([[]], [[1]])
  | [r] => ([r], [[1]])
  | r :: rest =>
    let res := toBernOuterAux rest
    let one' := bernStepOuter res.2
    (List.zipWith (fun a b => trim1 (add1 a b)) ([] :: res.1) (one'.map (fun s => trim1 (mul1 r s))), one')

private lemma toBernOuterAux_spec (p : List (List ℤ)) (t z : ℝ) :
    (toBernOuterAux p).1.length = (toBernOuterAux p).2.length ∧
    (toBernOuterAux p).2 ≠ [] ∧
    evalBernOuter (toBernOuterAux p).2 t z = 1 ∧
    evalBernOuter (toBernOuterAux p).1 t z = eval2 p t z := by
  induction p with
  | nil => simp [toBernOuterAux, evalBernOuter, eval2, eval1]
  | cons r rest ih =>
    cases rest with
    | nil => simp [toBernOuterAux, evalBernOuter, eval2, eval1]
    | cons r' rest' =>
      rcases ih with ⟨hlen, hne2, hone, heval⟩
      have hne1 : (toBernOuterAux (r' :: rest')).1 ≠ [] := by
        intro h0; rw [h0, List.length_nil] at hlen; exact hne2 (List.eq_nil_of_length_eq_zero hlen.symm)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [toBernOuterAux, hlen, bernStepOuter_len]
      · simp only [toBernOuterAux, ne_eq, List.eq_nil_iff_length_eq_zero, bernStepOuter_len]
        omega
      · simp only [toBernOuterAux]
        rw [evalBernOuter_bernStepOuter _ hne2 t z, hone]
      · simp only [toBernOuterAux]
        rw [evalBernOuter_zipWith_add1 _ _ (by simp [hlen, bernStepOuter_len]),
          evalBernOuter_nil_cons _ hne1 t z, evalBernOuter_map_mul1,
          evalBernOuter_bernStepOuter _ hne2 t z, hone, heval, mul_one]
        simp only [eval2]
        ring

private def rowNonneg (r : List ℤ) : Bool :=
  (toBern1 r).all (fun c => decide (0 ≤ c))

private def rowPosOnIoc (r : List ℤ) : Bool :=
  let b := toBern1 r
  b.all (fun c => decide (0 ≤ c)) &&
    match b.getLast? with
    | some c => decide (0 < c)
    | none => false

private def bivBernCert (p : List (List ℤ)) : Bool :=
  let rows := (toBernOuterAux (trim2 p)).1
  rows.all rowNonneg &&
    match rows.getLast? with
    | some r => rowPosOnIoc r
    | none => false

private lemma evalBernOuter_pos_of_cert (rows : List (List ℤ))
    (hall : rows.all rowNonneg = true)
    (hlast : (match rows.getLast? with | some r => rowPosOnIoc r | none => false) = true)
    (t z : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < evalBernOuter rows t z := by
  induction rows with
  | nil => simp at hlast
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, rowPosOnIoc, Bool.and_eq_true] at hlast
      simp only [evalBernOuter]
      rw [← evalBern1_toBern1 r z]
      exact evalBern1_pos_of_last_pos (toBern1 r) hlast.1 hlast.2 z hz0 hz1
    | cons r' rest' =>
      simp only [List.getLast?_cons_cons] at hlast
      have hpos_rest : 0 < evalBernOuter (r' :: rest') t z := ih hall.2 hlast
      simp only [evalBernOuter]
      have hr_nn : 0 ≤ eval1 r z := by
        rw [← evalBern1_toBern1 r z]
        exact evalBern1_nonneg (toBern1 r) hall.1 z (le_of_lt hz0) hz1
      have h1t : 0 ≤ 1 - t := by linarith
      have hterm1 : 0 ≤ eval1 r z * (1 - t) ^ (r' :: rest').length := by positivity
      have hterm2 : 0 < t * evalBernOuter (r' :: rest') t z := mul_pos ht0 hpos_rest
      linarith

private lemma eval2_pos_of_bivBernCert (p : List (List ℤ)) (hcert : bivBernCert p = true)
    (t z : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < eval2 p t z := by
  rw [← eval2_trim2 p t z, ← (toBernOuterAux_spec (trim2 p) t z).2.2.2]
  simp only [bivBernCert, Bool.and_eq_true] at hcert
  exact evalBernOuter_pos_of_cert _ hcert.1 hcert.2 t z ht0 ht1 hz0 hz1

/-! ### Exact `BivPoly` Construction of the 8 Cleared Sign Polynomials (`n = 11`, `z = 20 η`) -/

private def pOne : List (List ℤ) := [[1]]
private def pT : List (List ℤ) := [[], [1]]
private def pZ : List (List ℤ) := [[0, 1]]
private def pV : List (List ℤ) := [[1], [], [-1]]
private def pV2 : List (List ℤ) := trim2 (mul2 pV pV)

private def pD : List (List ℤ) :=
  trim2 (sub2 (scale2 20 pOne) (scale2 11 (mul2 pZ (mul2 pT pV2))))

private def pGp : List (List ℤ) :=
  trim2 (add2 (scale2 2 (mul2 pT pD))
    (mul2 pZ (mul2 pV2 (sub2 (scale2 4 pOne) (scale2 11 (mul2 pT pT))))))

private def pD' : List (List ℤ) := trim2 (derivT2 pD)
private def pGp' : List (List ℤ) := trim2 (derivT2 pGp)

private def pCtr : List (List ℤ) :=
  trim2 (sub2 (scale2 5 (mul2 pT pD)) (mul2 pV pD'))

private def pCtr' : List (List ℤ) := trim2 (derivT2 pCtr)

private def pGnumDeriv : List (List ℤ) :=
  trim2 (sub2 (mul2 pGp' pD) (mul2 pGp pD'))

private def pHtr : List (List ℤ) :=
  trim2 (add2 (scale2 4 (mul2 pT (mul2 pCtr (mul2 pGp pD))))
    (mul2 pV (sub2 (mul2 pCtr pGnumDeriv) (mul2 pCtr' (mul2 pGp pD)))))

private def pBtot : List (List ℤ) :=
  trim2 (add2 (scale2 2 (mul2 pGp pD)) (mul2 pT pGnumDeriv))

private def pBtot' : List (List ℤ) := trim2 (derivT2 pBtot)

private def pCtotRaw : List (List ℤ) :=
  let Q := trim2 (mul2 pT (mul2 pD pD))
  let Q' := trim2 (derivT2 Q)
  trim2 (sub2 (scale2 5 (mul2 pT (mul2 pBtot Q)))
    (mul2 pV (sub2 (mul2 pBtot' Q) (mul2 pBtot Q'))))

-- Notice `Q = t * D²`, so `Btot' * Q - Btot * Q' = D * (Btot' * t * D - Btot * (D + 2 * t * D'))`!
-- So `pCtot` avoids division completely: `pCtotRaw = D * pCtot`!
private def pCtot : List (List ℤ) :=
  trim2 (sub2 (scale2 5 (mul2 pT (mul2 pBtot (mul2 pT pD))))
    (mul2 pV (sub2 (mul2 pBtot' (mul2 pT pD))
      (mul2 pBtot (add2 pD (scale2 2 (mul2 pT pD')))))))

private def pCtot' : List (List ℤ) := trim2 (derivT2 pCtot)

private def pHtot : List (List ℤ) :=
  trim2 (add2 (scale2 4 (mul2 pT (mul2 pCtot (mul2 pGp (mul2 pT pD)))))
    (mul2 pV (sub2 (mul2 pCtot (mul2 pT pGnumDeriv))
      (mul2 (sub2 (mul2 pCtot' (mul2 pT pD))
        (mul2 pCtot (add2 (scale2 2 pD) (scale2 3 (mul2 pT pD'))))) pGp))))

private def pRes : List (List ℤ) :=
  let t3 := trim2 (mul2 pT (mul2 pT pT))
  let D3 := trim2 (mul2 pD (mul2 pD pD))
  trim2 (sub2 (scale2 1000 pHtot) (mul2 t3 (mul2 D3 pHtr)))

/-! ### Kernel-Checked Bivariate Bernstein Certificates (pure kernel `decide`) -/

private lemma cert_pD : bivBernCert pD = true := by decide
private lemma cert_pGp : bivBernCert pGp = true := by decide
private lemma cert_pCtr : bivBernCert pCtr = true := by decide
private lemma cert_pHtr : bivBernCert pHtr = true := by decide
private lemma cert_pBtot : bivBernCert pBtot = true := by decide
private lemma cert_pCtot : bivBernCert pCtot = true := by decide
private lemma cert_pHtot : bivBernCert pHtot = true := by decide
private lemma cert_pRes : bivBernCert pRes = true := by decide

/-! ### Evaluation Identities Linking `Core.Basic` to `BivPoly` -/

private lemma eval_pBase (t z : ℝ) :
    eval2 pOne t z = 1 ∧ eval2 pT t z = t ∧ eval2 pZ t z = z ∧
    eval2 pV t z = 1 - t ^ 2 ∧ eval2 pV2 t z = (1 - t ^ 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pOne, eval2, eval1]
  · simp [pT, eval2, eval1]
  · simp [pZ, eval2, eval1]
  · simp [pV, eval2, eval1]; ring
  · simp [pV2, eval2_trim2, eval2_mul2, pV, eval2, eval1]; ring

private lemma eval_pD (η t : ℝ) :
    eval2 pD t (20 * η) = 20 * dTr η t := by
  have hb := eval_pBase t (20 * η)
  simp only [pD, eval2_trim2, eval2_sub2, eval2_scale2, eval2_mul2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2]
  dsimp [dTr]
  push_cast
  ring

private lemma eval_pGp (η t : ℝ) (hd : dTr η t ≠ 0) :
    eval2 pGp t (20 * η) = 40 * dTr η t * gCusp η t := by
  have hb := eval_pBase t (20 * η)
  have hD := eval_pD η t
  simp only [pGp, eval2_trim2, eval2_add2, eval2_sub2, eval2_scale2, eval2_mul2,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2, hD]
  dsimp [gCusp]
  push_cast
  field_simp
  ring

private lemma t05_part5_bernstein_all8 (η t : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 20)
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 < dTr η t ∧
    0 < gCusp η t ∧
    0 < eddyC (dTr η) t ∧
    0 < eddyH (dTr η) (gCusp η) t ∧
    0 < bTot η t ∧
    0 < eddyC (bTot η) t ∧
    0 < eddyH (bTot η) (gCusp η) t ∧
    0 < eddyH (bTot η) (gCusp η) t - (1 / 100 : ℝ) * eddyH (dTr η) (gCusp η) t := by
  set z : ℝ := 20 * η
  have hz0 : 0 < z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  have hposD : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < eval2 pD s z :=
    fun s hs => eval2_pos_of_bivBernCert pD cert_pD s z hs.1 hs.2 hz0 hz1
  have hD_pos : 0 < eval2 pD t z := hposD t ⟨ht0, ht1⟩
  have hGp_pos : 0 < eval2 pGp t z := eval2_pos_of_bivBernCert pGp cert_pGp t z ht0 ht1 hz0 hz1
  have hCtr_pos : 0 < eval2 pCtr t z := eval2_pos_of_bivBernCert pCtr cert_pCtr t z ht0 ht1 hz0 hz1
  have hHtr_pos : 0 < eval2 pHtr t z := eval2_pos_of_bivBernCert pHtr cert_pHtr t z ht0 ht1 hz0 hz1
  have hBtot_pos : 0 < eval2 pBtot t z := eval2_pos_of_bivBernCert pBtot cert_pBtot t z ht0 ht1 hz0 hz1
  have hCtot_pos : 0 < eval2 pCtot t z := eval2_pos_of_bivBernCert pCtot cert_pCtot t z ht0 ht1 hz0 hz1
  have hHtot_pos : 0 < eval2 pHtot t z := eval2_pos_of_bivBernCert pHtot cert_pHtot t z ht0 ht1 hz0 hz1
  have hRes_pos : 0 < eval2 pRes t z := eval2_pos_of_bivBernCert pRes cert_pRes t z ht0 ht1 hz0 hz1
  -- 1. dTr > 0 on (0, 1)
  have hdTr_eq : ∀ s : ℝ, dTr η s = eval2 pD s z / 20 := by
    intro s; dsimp [z]; rw [eval_pD η s]; ring
  have hdTr_pos_all : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < dTr η s := by
    intro s hs; rw [hdTr_eq s]; linarith [hposD s hs]
  have hdTr_pos : 0 < dTr η t := hdTr_pos_all t ⟨ht0, ht1⟩
  -- 2. gCusp = eval2 pGp / (2 * eval2 pD) on (0, 1)
  have hgCusp_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, gCusp η s = eval2 pGp s z / (2 * eval2 pD s z) := by
    intro s hs
    have hdne : dTr η s ≠ 0 := ne_of_gt (hdTr_pos_all s hs)
    have hD_s : eval2 pD s z = 20 * dTr η s := eval_pD η s
    have hG_s : eval2 pGp s z = 40 * dTr η s * gCusp η s := eval_pGp η s hdne
    rw [hD_s, hG_s]
    field_simp
    ring
  have hgCusp_pos : 0 < gCusp η t := by
    rw [hgCusp_eq t ⟨ht0, ht1⟩]; positivity
  -- Derivatives on (0, 1) via eval2_hasDerivAt_t
  have hdD : ∀ s : ℝ, HasDerivAt (fun x => eval2 pD x z) (eval2 pD' s z) s := by
    intro s; dsimp [pD']; rw [eval2_trim2]; exact eval2_hasDerivAt_t pD s z
  have hdGp : ∀ s : ℝ, HasDerivAt (fun x => eval2 pGp x z) (eval2 pGp' s z) s := by
    intro s; dsimp [pGp']; rw [eval2_trim2]; exact eval2_hasDerivAt_t pGp s z
  have hdCtr_p : ∀ s : ℝ, HasDerivAt (fun x => eval2 pCtr x z) (eval2 pCtr' s z) s := by
    intro s; dsimp [pCtr']; rw [eval2_trim2]; exact eval2_hasDerivAt_t pCtr s z
  have hdBtot_p : ∀ s : ℝ, HasDerivAt (fun x => eval2 pBtot x z) (eval2 pBtot' s z) s := by
    intro s; dsimp [pBtot']; rw [eval2_trim2]; exact eval2_hasDerivAt_t pBtot s z
  have hdCtot_p : ∀ s : ℝ, HasDerivAt (fun x => eval2 pCtot x z) (eval2 pCtot' s z) s := by
    intro s; dsimp [pCtot']; rw [eval2_trim2]; exact eval2_hasDerivAt_t pCtot s z
  -- 3. eddyC (dTr η) s = eval2 pCtr s z / 20 for all s
  have hCtr_eq : ∀ s : ℝ, eddyC (dTr η) s = eval2 pCtr s z / 20 := by
    intro s
    have hd : HasDerivAt (dTr η) (eval2 pD' s z / 20) s := by
      have hfun : dTr η = fun x => eval2 pD x z / 20 := funext hdTr_eq
      rw [hfun]; exact (hdD s).div_const 20
    have hb := eval_pBase s z
    dsimp [eddyC]
    rw [hdTr_eq s, hd.deriv]
    simp only [pCtr, eval2_trim2, eval2_sub2, eval2_scale2, eval2_mul2, hb.2.1, hb.2.2.2.1]
    push_cast; ring
  have hCtr_pos_t : 0 < eddyC (dTr η) t := by rw [hCtr_eq t]; linarith
  -- Derivative of gCusp η on (0, 1)
  have hdG : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (gCusp η) (eval2 pGnumDeriv s z / (2 * (eval2 pD s z) ^ 2)) s := by
    intro s hs
    have hDs_ne : eval2 pD s z ≠ 0 := ne_of_gt (hposD s hs)
    have hq := (hdGp s).div ((hdD s).const_mul 2) (mul_ne_zero two_ne_zero hDs_ne)
    have hq' : HasDerivAt (fun x => eval2 pGp x z / (2 * eval2 pD x z))
        (eval2 pGnumDeriv s z / (2 * (eval2 pD s z) ^ 2)) s := by
      convert hq using 1
      simp only [pGnumDeriv, eval2_trim2, eval2_sub2, eval2_mul2]
      field_simp
    refine hq'.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact hgCusp_eq x hx
  -- 4. eddyH (dTr η) (gCusp η) t = eval2 pHtr t z / (40 * (eval2 pD t z) ^ 2)
  have hHtr_eq : eddyH (dTr η) (gCusp η) t = eval2 pHtr t z / (40 * (eval2 pD t z) ^ 2) := by
    have hdC : HasDerivAt (eddyC (dTr η)) (eval2 pCtr' t z / 20) t := by
      have hfun : eddyC (dTr η) = fun x => eval2 pCtr x z / 20 := funext hCtr_eq
      rw [hfun]; exact (hdCtr_p t).div_const 20
    have hb := eval_pBase t z
    dsimp [eddyH]
    rw [hCtr_eq t, hgCusp_eq t ⟨ht0, ht1⟩, (hdG t ⟨ht0, ht1⟩).deriv, hdC.deriv]
    simp only [pHtr, eval2_trim2, eval2_add2, eval2_sub2, eval2_scale2, eval2_mul2,
      hb.2.1, hb.2.2.2.1]
    have hDne : eval2 pD t z ≠ 0 := ne_of_gt hD_pos
    push_cast
    field_simp
    ring
  have hHtr_pos_t : 0 < eddyH (dTr η) (gCusp η) t := by rw [hHtr_eq]; positivity
  -- 5. bTot η s = eval2 pBtot s z / (2 * s * (eval2 pD s z) ^ 2) on (0, 1)
  have hbTot_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      bTot η s = eval2 pBtot s z / (2 * s * (eval2 pD s z) ^ 2) := by
    intro s hs
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    have hDs_ne : eval2 pD s z ≠ 0 := ne_of_gt (hposD s hs)
    have hb := eval_pBase s z
    dsimp [bTot]
    rw [hgCusp_eq s hs, (hdG s hs).deriv]
    simp only [pBtot, eval2_trim2, eval2_add2, eval2_scale2, eval2_mul2, hb.2.1]
    push_cast
    field_simp
  have hbTot_pos_t : 0 < bTot η t := by rw [hbTot_eq t ⟨ht0, ht1⟩]; positivity
  -- 6. eddyC (bTot η) s = eval2 pCtot s z / (2 * s ^ 2 * (eval2 pD s z) ^ 3) on (0, 1)
  have hCtot_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      eddyC (bTot η) s = eval2 pCtot s z / (2 * s ^ 2 * (eval2 pD s z) ^ 3) := by
    intro s hs
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    have hDs_ne : eval2 pD s z ≠ 0 := ne_of_gt (hposD s hs)
    have hd_den : HasDerivAt (fun x => 2 * x * (eval2 pD x z) ^ 2)
        (2 * eval2 pD s z * (eval2 pD s z + 2 * s * eval2 pD' s z)) s := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x => (eval2 pD x z) ^ 2) (2 * eval2 pD s z * eval2 pD' s z) s := by
        have h := (hdD s).pow 2
        have hfun : ((fun x => eval2 pD x z) ^ 2) = fun x => (eval2 pD x z) ^ 2 := rfl
        rw [hfun] at h
        convert h using 1; ring
      have h3 := h1.mul h2
      convert h3 using 1; ring
    have hd_bTot_raw := (hdBtot_p s).div hd_den (by positivity)
    have hd_bTot : HasDerivAt (bTot η)
        ((eval2 pBtot' s z * (s * eval2 pD s z) -
          eval2 pBtot s z * (eval2 pD s z + 2 * s * eval2 pD' s z)) /
          (2 * s ^ 2 * (eval2 pD s z) ^ 3)) s := by
      have h1 : HasDerivAt (fun x => eval2 pBtot x z / (2 * x * (eval2 pD x z) ^ 2))
          ((eval2 pBtot' s z * (s * eval2 pD s z) -
            eval2 pBtot s z * (eval2 pD s z + 2 * s * eval2 pD' s z)) /
            (2 * s ^ 2 * (eval2 pD s z) ^ 3)) s := by
        convert hd_bTot_raw using 1
        field_simp
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
      exact hbTot_eq x hx
    have hb := eval_pBase s z
    dsimp [eddyC]
    rw [hbTot_eq s hs, hd_bTot.deriv]
    simp only [pCtot, eval2_trim2, eval2_add2, eval2_sub2, eval2_scale2, eval2_mul2,
      hb.2.1, hb.2.2.2.1]
    push_cast
    field_simp
  have hCtot_pos_t : 0 < eddyC (bTot η) t := by rw [hCtot_eq t ⟨ht0, ht1⟩]; positivity
  -- 7. eddyH (bTot η) (gCusp η) t = eval2 pHtot t z / (4 * t ^ 3 * (eval2 pD t z) ^ 5)
  have hHtot_eq : eddyH (bTot η) (gCusp η) t = eval2 pHtot t z / (4 * t ^ 3 * (eval2 pD t z) ^ 5) := by
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hD_ne : eval2 pD t z ≠ 0 := ne_of_gt hD_pos
    have hd_den : HasDerivAt (fun x => 2 * x ^ 2 * (eval2 pD x z) ^ 3)
        (2 * t * (eval2 pD t z) ^ 2 * (2 * eval2 pD t z + 3 * t * eval2 pD' t z)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
        have := (hasDerivAt_pow 2 t).const_mul (2 : ℝ); convert this using 1; ring
      have h2 : HasDerivAt (fun x => (eval2 pD x z) ^ 3) (3 * (eval2 pD t z) ^ 2 * eval2 pD' t z) t := by
        have h := (hdD t).pow 3
        have hfun : ((fun x => eval2 pD x z) ^ 3) = fun x => (eval2 pD x z) ^ 3 := rfl
        rw [hfun] at h
        convert h using 1
      have h3 := h1.mul h2
      convert h3 using 1; ring
    have hd_Ctot_raw := (hdCtot_p t).div hd_den (by positivity)
    have hd_Ctot : HasDerivAt (eddyC (bTot η))
        ((eval2 pCtot' t z * (t * eval2 pD t z) -
          eval2 pCtot t z * (2 * eval2 pD t z + 3 * t * eval2 pD' t z)) /
          (2 * t ^ 3 * (eval2 pD t z) ^ 4)) t := by
      have h1 : HasDerivAt (fun x => eval2 pCtot x z / (2 * x ^ 2 * (eval2 pD x z) ^ 3))
          ((eval2 pCtot' t z * (t * eval2 pD t z) -
            eval2 pCtot t z * (2 * eval2 pD t z + 3 * t * eval2 pD' t z)) /
            (2 * t ^ 3 * (eval2 pD t z) ^ 4)) t := by
        convert hd_Ctot_raw using 1
        field_simp
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with x hx
      exact hCtot_eq x hx
    have hb := eval_pBase t z
    dsimp [eddyH]
    rw [hCtot_eq t ⟨ht0, ht1⟩, hgCusp_eq t ⟨ht0, ht1⟩, (hdG t ⟨ht0, ht1⟩).deriv, hd_Ctot.deriv]
    simp only [pHtot, eval2_trim2, eval2_add2, eval2_sub2, eval2_scale2, eval2_mul2,
      hb.2.1, hb.2.2.2.1]
    push_cast
    field_simp
    ring
  have hHtot_pos_t : 0 < eddyH (bTot η) (gCusp η) t := by rw [hHtot_eq]; positivity
  -- 8. Residual curvature: eddyH (bTot η) - (1/100) eddyH (dTr η) = eval2 pRes / (4000 * t^3 * D^5)
  have hRes_eq : eddyH (bTot η) (gCusp η) t - (1 / 100 : ℝ) * eddyH (dTr η) (gCusp η) t =
      eval2 pRes t z / (4000 * t ^ 3 * (eval2 pD t z) ^ 5) := by
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hD_ne : eval2 pD t z ≠ 0 := ne_of_gt hD_pos
    have hb := eval_pBase t z
    rw [hHtot_eq, hHtr_eq]
    simp only [pRes, eval2_trim2, eval2_sub2, eval2_scale2, eval2_mul2, hb.2.1]
    push_cast
    field_simp
    ring
  have hRes_pos_t : 0 < eddyH (bTot η) (gCusp η) t - (1 / 100 : ℝ) * eddyH (dTr η) (gCusp η) t := by
    rw [hRes_eq]; positivity
  exact ⟨hdTr_pos, hgCusp_pos, hCtr_pos_t, hHtr_pos_t, hbTot_pos_t, hCtot_pos_t, hHtot_pos_t, hRes_pos_t⟩

/-! ### Parts 1–4 and 6 Helper Lemmas for Target 05 -/

private lemma t05_part1_moments (u r : ℝ) (_hu : 0 ≤ u) (_hr : 0 ≤ r) :
    2 * Real.pi ^ 2 * r * ∫ E in (0 : ℝ)..u, (u - E) * (990 / (2 * Real.pi ^ 2) * E ^ 8) =
      11 * r * u ^ 10 ∧
    Real.pi ^ 2 * r * ∫ E in (0 : ℝ)..u, (u - E) ^ 2 * (990 / (2 * Real.pi ^ 2) * E ^ 8) =
      r * u ^ 11 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · have hrew : (fun E : ℝ => (u - E) * (990 / (2 * Real.pi ^ 2) * E ^ 8)) =
        fun E : ℝ => (990 / (2 * Real.pi ^ 2)) * (u * E ^ 8 - E ^ 9) := by ext E; ring
    have hsub : ∫ E in (0 : ℝ)..u, (u * E ^ 8 - E ^ 9) =
        (∫ E in (0 : ℝ)..u, u * E ^ 8) - ∫ E in (0 : ℝ)..u, E ^ 9 :=
      intervalIntegral.integral_sub
        ((continuous_const.mul (continuous_pow 8)).intervalIntegrable _ _)
        ((continuous_pow 9).intervalIntegrable _ _)
    rw [hrew, intervalIntegral.integral_const_mul, hsub,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    field_simp
    ring
  · have hrew : (fun E : ℝ => (u - E) ^ 2 * (990 / (2 * Real.pi ^ 2) * E ^ 8)) =
        fun E : ℝ => (990 / (2 * Real.pi ^ 2)) * ((u ^ 2 * E ^ 8 - 2 * u * E ^ 9) + E ^ 10) := by
      ext E; ring
    have hadd : ∫ E in (0 : ℝ)..u, ((u ^ 2 * E ^ 8 - 2 * u * E ^ 9) + E ^ 10) =
        (∫ E in (0 : ℝ)..u, (u ^ 2 * E ^ 8 - 2 * u * E ^ 9)) + ∫ E in (0 : ℝ)..u, E ^ 10 :=
      intervalIntegral.integral_add
        (((continuous_const.mul (continuous_pow 8)).sub
          (continuous_const.mul (continuous_pow 9))).intervalIntegrable _ _)
        ((continuous_pow 10).intervalIntegrable _ _)
    have hsub : ∫ E in (0 : ℝ)..u, (u ^ 2 * E ^ 8 - 2 * u * E ^ 9) =
        (∫ E in (0 : ℝ)..u, u ^ 2 * E ^ 8) - ∫ E in (0 : ℝ)..u, 2 * u * E ^ 9 :=
      intervalIntegral.integral_sub
        ((continuous_const.mul (continuous_pow 8)).intervalIntegrable _ _)
        ((continuous_const.mul (continuous_pow 9)).intervalIntegrable _ _)
    rw [hrew, intervalIntegral.integral_const_mul, hadd, hsub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow]
    field_simp
    ring

private lemma t05_x9_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 9 * (1 - x) ≤ (9 / 10 : ℝ) ^ 9 * (1 / 10) := by
  let g : ℝ → ℝ := fun y => y ^ 9 * (1 - y)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (y ^ 8 * (9 - 10 * y)) y := by
    intro y
    have h1 := hasDerivAt_pow 9 y
    have h2 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
    have h3 := h1.mul h2
    convert h3 using 1; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (9 / 10)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by dsimp [g]; fun_prop)
      (fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(hg_deriv y).deriv]
    have h1 : 0 ≤ y ^ 8 := by positivity
    have h2 : 0 ≤ 9 - 10 * y := by linarith [hy.2]
    exact mul_nonneg h1 h2
  have hg_anti : AntitoneOn g (Set.Icc (9 / 10) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by dsimp [g]; fun_prop)
      (fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(hg_deriv y).deriv]
    have h1 : 0 ≤ y ^ 8 := by positivity
    have h2 : 9 - 10 * y ≤ 0 := by linarith [hy.1]
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hval : g (9 / 10) = (9 / 10 : ℝ) ^ 9 * (1 / 10) := by dsimp [g]; ring
  rw [← hval]
  by_cases hle : x ≤ 9 / 10
  · exact hg_mono ⟨hx0, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · exact hg_anti ⟨by norm_num, by norm_num⟩ ⟨le_of_not_ge hle, hx1⟩ (le_of_not_ge hle)

private lemma t05_part2_fCore_pos (η r E L : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 20)
    (hr : 0 ≤ r) (hE0 : 0 < E) (hEu : E < plummerU r)
    (hL0 : 0 ≤ L) (hL_le : L ≤ r * Real.sqrt (2 * (plummerU r - E))) :
    0 < fCore η E L ∧ 0 < deriv (fun e => fCore η e L) E := by
  set u : ℝ := plummerU r
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hu_pos : 0 < u := by dsimp [u, plummerU]; positivity
  set t : ℝ := compactT r
  have ht0 : 0 ≤ t := by dsimp [t, compactT]; positivity
  have hu2 : u ^ 2 = 1 / (1 + r ^ 2) := by
    dsimp [u, plummerU]; rw [one_div_pow, Real.sq_sqrt (le_of_lt h1r)]
  have ht2 : t ^ 2 = r ^ 2 / (1 + r ^ 2) := by
    dsimp [t, compactT]; rw [mul_pow, hu2]; ring
  have h1t2 : 1 - t ^ 2 = u ^ 2 := by rw [ht2, hu2]; field_simp; ring
  have ht2_le1 : t ^ 2 ≤ 1 := by rw [ht2]; exact (div_le_one h1r).mpr (by linarith)
  set x : ℝ := E / u
  have hx0 : 0 < x := div_pos hE0 hu_pos
  have hx1 : x < 1 := (div_lt_one hu_pos).mpr hEu
  -- Bound (L * E^(9/2))^2 ≤ 2 * (256 / 3125) * ((9/10)^9 / 10)
  have hLE_sq : (L * E ^ (9 / 2 : ℝ)) ^ 2 ≤ 2 * (256 / 3125 : ℝ) * ((9 / 10 : ℝ) ^ 9 * (1 / 10)) := by
    have hLsq : L ^ 2 ≤ 2 * r ^ 2 * (u - E) := by
      have h1 : L ^ 2 ≤ (r * Real.sqrt (2 * (u - E))) ^ 2 :=
        pow_le_pow_left₀ hL0 hL_le 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
      linarith
    have hE9 : (E ^ (9 / 2 : ℝ)) ^ 2 = E ^ 9 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hE0)]
      norm_num
    have hE_eq : E = u * x := (mul_div_cancel₀ E (ne_of_gt hu_pos)).symm
    have hr_eq : r * u = t := rfl
    have hrew : 2 * r ^ 2 * (u - E) * E ^ 9 = 2 * (t ^ 2 * (1 - t ^ 2) ^ 4) * (x ^ 9 * (1 - x)) := by
      rw [hE_eq, h1t2]
      have hr2u2 : r ^ 2 * u ^ 2 = t ^ 2 := by rw [← mul_pow, hr_eq]
      calc 2 * r ^ 2 * (u - u * x) * (u * x) ^ 9
          = 2 * (r ^ 2 * u ^ 2) * (u ^ 2) ^ 4 * (x ^ 9 * (1 - x)) := by ring
        _ = 2 * (t ^ 2 * (u ^ 2) ^ 4) * (x ^ 9 * (1 - x)) := by rw [hr2u2]; ring
    have hs_bd : t ^ 2 * (1 - t ^ 2) ^ 4 ≤ 256 / 3125 := by
      set s : ℝ := t ^ 2
      have hs0 : 0 ≤ s := sq_nonneg t
      have hs1 : s ≤ 1 := ht2_le1
      have hpoly : 256 / 3125 - s * (1 - s) ^ 4 =
          (1 / 3125 : ℝ) * (5 * s - 1) ^ 2 *
            (125 * (1 - s) ^ 3 + 75 * (1 - s) ^ 2 + 40 * (1 - s) + 16) := by ring
      have h1s : 0 ≤ 1 - s := by linarith
      have hnn : 0 ≤ (1 / 3125 : ℝ) * (5 * s - 1) ^ 2 *
          (125 * (1 - s) ^ 3 + 75 * (1 - s) ^ 2 + 40 * (1 - s) + 16) := by positivity
      linarith
    have hx_bd : x ^ 9 * (1 - x) ≤ (9 / 10 : ℝ) ^ 9 * (1 / 10) :=
      t05_x9_bound x (le_of_lt hx0) (le_of_lt hx1)
    calc (L * E ^ (9 / 2 : ℝ)) ^ 2 = L ^ 2 * (E ^ (9 / 2 : ℝ)) ^ 2 := by ring
      _ = L ^ 2 * E ^ 9 := by rw [hE9]
      _ ≤ 2 * r ^ 2 * (u - E) * E ^ 9 := mul_le_mul_of_nonneg_right hLsq (by positivity)
      _ = 2 * (t ^ 2 * (1 - t ^ 2) ^ 4) * (x ^ 9 * (1 - x)) := hrew
      _ ≤ 2 * (256 / 3125) * ((9 / 10 : ℝ) ^ 9 * (1 / 10)) := by
          have h1 : 0 ≤ t ^ 2 * (1 - t ^ 2) ^ 4 := mul_nonneg (sq_nonneg t) (by positivity)
          have h2 : 0 ≤ x ^ 9 * (1 - x) := mul_nonneg (by positivity) (by linarith)
          exact mul_le_mul (by linarith) hx_bd h2 (by norm_num)
  have hLE_nn : 0 ≤ L * E ^ (9 / 2 : ℝ) := mul_nonneg hL0 (Real.rpow_nonneg (le_of_lt hE0) _)
  have hbound_num : 3960 * η * (L * E ^ (9 / 2 : ℝ)) < 16 * Real.sqrt 2 := by
    have h1 : 3960 * η * (L * E ^ (9 / 2 : ℝ)) ≤ 198 * (L * E ^ (9 / 2 : ℝ)) := by nlinarith
    have hsq : (198 * (L * E ^ (9 / 2 : ℝ))) ^ 2 < (16 * Real.sqrt 2) ^ 2 := by
      have hsq2 : (16 * Real.sqrt 2) ^ 2 = 512 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hsq2, mul_pow]
      calc (198 : ℝ) ^ 2 * (L * E ^ (9 / 2 : ℝ)) ^ 2
          ≤ 198 ^ 2 * (2 * (256 / 3125 : ℝ) * ((9 / 10 : ℝ) ^ 9 * (1 / 10))) := by
            exact mul_le_mul_of_nonneg_left hLE_sq (by norm_num)
        _ < 512 := by norm_num
    have hlt : 198 * (L * E ^ (9 / 2 : ℝ)) < 16 * Real.sqrt 2 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hE8_split1 : E ^ 8 = E ^ (7 / 2 : ℝ) * E ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_add hE0, show (7 / 2 : ℝ) + 9 / 2 = (8 : ℝ) by norm_num,
      show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hE7_split2 : E ^ 7 = E ^ (5 / 2 : ℝ) * E ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_add hE0, show (5 / 2 : ℝ) + 9 / 2 = (7 : ℝ) by norm_num,
      show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · dsimp [fCore, plummerF0]
    rw [hE8_split1]
    have hfac : (32 * Real.sqrt 2 / (7 * Real.pi ^ 2)) * E ^ (7 / 2 : ℝ) -
        990 * η / (2 * Real.pi ^ 2) * L * (E ^ (7 / 2 : ℝ) * E ^ (9 / 2 : ℝ)) =
        (E ^ (7 / 2 : ℝ) / Real.pi ^ 2) *
          (32 * Real.sqrt 2 / 7 - 495 * η * (L * E ^ (9 / 2 : ℝ))) := by ring
    rw [hfac]
    have hpos1 : 0 < E ^ (7 / 2 : ℝ) / Real.pi ^ 2 := div_pos (Real.rpow_pos_of_pos hE0 _) hpi2
    have hpos2 : 0 < 32 * Real.sqrt 2 / 7 - 495 * η * (L * E ^ (9 / 2 : ℝ)) := by
      have : 495 * η * (L * E ^ (9 / 2 : ℝ)) < 2 * Real.sqrt 2 := by linarith
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    exact mul_pos hpos1 hpos2
  · have hd : HasDerivAt (fun e => fCore η e L)
        ((16 * Real.sqrt 2 / Real.pi ^ 2) * E ^ (5 / 2 : ℝ) -
          (3960 * η / Real.pi ^ 2) * L * E ^ 7) E := by
      dsimp [fCore, plummerF0]
      have hd1 : HasDerivAt (fun e : ℝ => (32 * Real.sqrt 2 / (7 * Real.pi ^ 2)) * e ^ (7 / 2 : ℝ))
          ((32 * Real.sqrt 2 / (7 * Real.pi ^ 2)) * ((7 / 2 : ℝ) * E ^ ((7 / 2 : ℝ) - 1))) E := by
        have h := (Real.hasDerivAt_rpow_const (p := (7 / 2 : ℝ)) (Or.inl (ne_of_gt hE0))).const_mul
          (32 * Real.sqrt 2 / (7 * Real.pi ^ 2))
        convert h using 1
      have hd2 : HasDerivAt (fun e : ℝ => (990 * η / (2 * Real.pi ^ 2)) * L * e ^ 8)
          ((990 * η / (2 * Real.pi ^ 2)) * L * (8 * E ^ 7)) E := by
        have h := (hasDerivAt_pow 8 E).const_mul ((990 * η / (2 * Real.pi ^ 2)) * L)
        convert h using 1
      have hsub := hd1.sub hd2
      convert hsub using 1
      have h52 : (7 / 2 : ℝ) - 1 = 5 / 2 := by norm_num
      rw [h52]; ring
    rw [hd.deriv, hE7_split2]
    have hfac : (16 * Real.sqrt 2 / Real.pi ^ 2) * E ^ (5 / 2 : ℝ) -
        (3960 * η / Real.pi ^ 2) * L * (E ^ (5 / 2 : ℝ) * E ^ (9 / 2 : ℝ)) =
        (E ^ (5 / 2 : ℝ) / Real.pi ^ 2) *
          (16 * Real.sqrt 2 - 3960 * η * (L * E ^ (9 / 2 : ℝ))) := by ring
    rw [hfac]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hE0 _) hpi2) (by linarith)

private lemma t05_plummerU_deriv (r : ℝ) :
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

private lemma t05_compactT_deriv (r : ℝ) :
    HasDerivAt compactT ((plummerU r) ^ 3) r := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (le_of_lt h1r)
  have hne : Real.sqrt (1 + r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
  have hd := (hasDerivAt_id r).mul (t05_plummerU_deriv r)
  have heq : (id * plummerU) = compactT := rfl
  rw [heq] at hd
  convert hd using 1
  dsimp [plummerU]
  rw [one_div_pow]
  field_simp
  rw [hsq]
  ring

private lemma t05_part3_eddington_chain (B G : ℝ → ℝ) (r : ℝ) (_hr : 0 < r)
    (hGne : G (compactT r) ≠ 0)
    (hB : ContDiffAt ℝ 2 B (compactT r)) (hG : ContDiffAt ℝ 1 G (compactT r)) :
    let F : ℝ → ℝ := fun s => (plummerU s) ^ 5 * B (compactT s)
    (-(deriv F r) = (plummerU r) ^ 6 * eddyC B (compactT r)) ∧
    (-(deriv (fun s => (plummerU s) ^ 4 * eddyC B (compactT s) / G (compactT s)) r) /
      ((plummerU r) ^ 2 * G (compactT r)) =
      (plummerU r) ^ 3 * eddyH B G (compactT r) / (G (compactT r)) ^ 3) := by
  set u : ℝ := plummerU r
  set t : ℝ := compactT r
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hu2 : u ^ 2 = 1 - t ^ 2 := by
    dsimp [u, t, plummerU, compactT]
    rw [mul_pow, one_div_pow, Real.sq_sqrt (le_of_lt h1r)]
    field_simp; ring
  have hru : r * u = t := rfl
  have hu_pos : 0 < u := by dsimp [u, plummerU]; positivity
  have hB1 : DifferentiableAt ℝ B t := (hB.of_le (by norm_num)).differentiableAt one_ne_zero
  have hG1 : DifferentiableAt ℝ G t := hG.differentiableAt one_ne_zero
  have hd_u5 : HasDerivAt (fun s => (plummerU s) ^ 5) (-(5 * r * u ^ 7)) r := by
    have h := (t05_plummerU_deriv r).pow 5
    have hfun : (plummerU ^ 5) = fun s => (plummerU s) ^ 5 := rfl
    rw [hfun] at h
    convert h using 1; dsimp [u]; ring
  have hd_Bt : HasDerivAt (fun s => B (compactT s)) (deriv B t * u ^ 3) r := by
    have h := hB1.hasDerivAt.comp r (t05_compactT_deriv r)
    exact h
  have hd_F : HasDerivAt (fun s => (plummerU s) ^ 5 * B (compactT s))
      (-(u ^ 6 * eddyC B t)) r := by
    have h := hd_u5.mul hd_Bt
    have hfun : ((fun s => (plummerU s) ^ 5) * fun s => B (compactT s)) =
        fun s => (plummerU s) ^ 5 * B (compactT s) := rfl
    rw [hfun] at h
    convert h using 1
    dsimp [eddyC]
    calc -(u ^ 6 * (5 * t * B t - (1 - t ^ 2) * deriv B t))
        = -(5 * (r * u) * u ^ 6 * B t) + u ^ 6 * (u ^ 2) * deriv B t := by rw [← hu2, ← hru]; ring
      _ = -(5 * r * u ^ 7) * B t + u ^ 5 * (deriv B t * u ^ 3) := by dsimp [u]; ring
  refine ⟨by rw [hd_F.deriv]; ring, ?_⟩
  -- Second Eddington derivative
  have hC1 : DifferentiableAt ℝ (eddyC B) t := by
    have hB' : DifferentiableAt ℝ (deriv B) t := by
      have hf : ContDiffAt ℝ 1 (fderiv ℝ B) t := hB.fderiv_right (by norm_num)
      have hfd : DifferentiableAt ℝ (fun x => fderiv ℝ B x 1) t :=
        (hf.differentiableAt one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ))
      simpa [fderiv_apply_one_eq_deriv] using hfd
    have h1 : DifferentiableAt ℝ (fun x : ℝ => 5 * x * B x) t :=
      (differentiableAt_const 5 |>.mul differentiableAt_id).mul hB1
    have h2 : DifferentiableAt ℝ (fun x : ℝ => (1 - x ^ 2) * deriv B x) t :=
      (differentiableAt_const 1 |>.sub (differentiableAt_id.pow 2)).mul hB'
    exact h1.sub h2
  have hd_u4 : HasDerivAt (fun s => (plummerU s) ^ 4) (-(4 * r * u ^ 6)) r := by
    have h := (t05_plummerU_deriv r).pow 4
    have hfun : (plummerU ^ 4) = fun s => (plummerU s) ^ 4 := rfl
    rw [hfun] at h
    convert h using 1; dsimp [u]; ring
  have hd_Ct : HasDerivAt (eddyC B ∘ compactT) (deriv (eddyC B) t * u ^ 3) r :=
    hC1.hasDerivAt.comp r (t05_compactT_deriv r)
  have hd_Gt : HasDerivAt (G ∘ compactT) (deriv G t * u ^ 3) r :=
    hG1.hasDerivAt.comp r (t05_compactT_deriv r)
  have hd_num : HasDerivAt (fun s => (plummerU s) ^ 4 * eddyC B (compactT s))
      (-(4 * r * u ^ 6) * eddyC B t + u ^ 4 * (deriv (eddyC B) t * u ^ 3)) r :=
    hd_u4.mul hd_Ct
  have hd_quot : HasDerivAt (fun s => (plummerU s) ^ 4 * eddyC B (compactT s) / G (compactT s))
      (((-(4 * r * u ^ 6) * eddyC B t + u ^ 4 * (deriv (eddyC B) t * u ^ 3)) * G t -
        u ^ 4 * eddyC B t * (deriv G t * u ^ 3)) / G t ^ 2) r :=
    hd_num.div hd_Gt hGne
  rw [hd_quot.deriv]
  dsimp [eddyH, u, t]
  have hu_ne : plummerU r ≠ 0 := ne_of_gt hu_pos
  field_simp [hGne, hu_ne]
  have hu2' : plummerU r ^ 2 = 1 - compactT r ^ 2 := hu2
  have hru' : r * plummerU r = compactT r := hru
  rw [← hu2', ← hru']
  ring

private lemma t05_part4_rational_gravity (η r : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 20) (hr : 0 < r) :
    let u : ℝ := plummerU r
    let t : ℝ := compactT r
    let Pr : ℝ → ℝ := fun s => (plummerU s) ^ 6 / 6 - η * s * (plummerU s) ^ 11
    let Pt : ℝ → ℝ := fun s => (plummerU s) ^ 6 / 6 - (3 / 2 : ℝ) * η * s * (plummerU s) ^ 11
    let w : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * η * ∫ x in Set.Ioi s, (plummerU x) ^ 11
    HasDerivAt w ((1 / 2 : ℝ) * η * u ^ 11) r ∧
    Pr r - Pt r = r * ((1 / 2 : ℝ) * η * u ^ 11) ∧
    -(deriv (fun s => Pt s - w s) r) / (u ^ 5 * dTr η t) = u ^ 2 * gCusp η t ∧
    gCusp η 1 = 1 := by
  dsimp only
  set u : ℝ := plummerU r
  set t : ℝ := compactT r
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hu_pos : 0 < u := by dsimp [u, plummerU]; positivity
  have hu2 : u ^ 2 = 1 - t ^ 2 := by
    dsimp [u, t, plummerU, compactT]
    rw [mul_pow, one_div_pow, Real.sq_sqrt (le_of_lt h1r)]
    field_simp; ring
  have hru : r * u = t := rfl
  have ht0 : 0 < t := by dsimp [t, compactT]; positivity
  have ht1 : t < 1 := by
    have hsq : t ^ 2 < 1 := by linarith [sq_pos_of_pos hu_pos]
    nlinarith
  have hdTr_pos : 0 < dTr η t := (t05_part5_bernstein_all8 η t hη0 hη1 ht0 ht1).1
  -- Differentiate w via FTC on Ioi (r / 2)
  have hcont_u11 : Continuous (fun x => (plummerU x) ^ 11) := by
    have hcont_u : Continuous plummerU :=
      continuous_const.div ((continuous_const.add (continuous_id.pow 2)).sqrt)
        (fun x => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    exact hcont_u.pow 11
  have hint_u11 : IntegrableOn (fun x => (plummerU x) ^ 11) (Set.Ioi (r / 2)) := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(11 : ℝ))) (Set.Ioi (r / 2)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
    refine hdom.mono' hcont_u11.aestronglyMeasurable ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hu_le : plummerU x ≤ x⁻¹ := by
        dsimp [plummerU]
        rw [one_div]
        refine inv_anti₀ hx_pos ?_
        calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq (le_of_lt hx_pos)).symm
          _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.norm_of_nonneg (pow_nonneg (by dsimp [plummerU]; positivity) 11),
        Real.rpow_neg (le_of_lt hx_pos), show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by dsimp [plummerU]; positivity) hu_le 11
  have hsplit : ∀ y : ℝ, r / 2 < y →
      ∫ x in Set.Ioi y, (plummerU x) ^ 11 =
        (∫ x in Set.Ioi (r / 2), (plummerU x) ^ 11) - ∫ x in (r / 2)..y, (plummerU x) ^ 11 := by
    intro y hy
    have hunion : Set.Ioi (r / 2) = Set.Ioc (r / 2) y ∪ Set.Ioi y :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hy)).symm
    have hdisj : Disjoint (Set.Ioc (r / 2) y) (Set.Ioi y) := Set.Ioc_disjoint_Ioi_same
    have hsum : ∫ x in Set.Ioi (r / 2), (plummerU x) ^ 11 =
        (∫ x in Set.Ioc (r / 2) y, (plummerU x) ^ 11) + ∫ x in Set.Ioi y, (plummerU x) ^ 11 := by
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_u11.mono_set Set.Ioc_subset_Ioi_self)
        (hint_u11.mono_set (Set.Ioi_subset_Ioi (le_of_lt hy)))]
    rw [intervalIntegral.integral_of_le (le_of_lt hy)]
    linarith
  have hftc : HasDerivAt (fun y => ∫ x in (r / 2)..y, (plummerU x) ^ 11) (u ^ 11) r :=
    intervalIntegral.integral_hasDerivAt_right (hcont_u11.intervalIntegrable _ _)
      (hcont_u11.stronglyMeasurableAtFilter _ _) hcont_u11.continuousAt
  have hd_w : HasDerivAt (fun s => -(1 / 2 : ℝ) * η * ∫ x in Set.Ioi s, (plummerU x) ^ 11)
      ((1 / 2 : ℝ) * η * u ^ 11) r := by
    have hd1 : HasDerivAt (fun y => ∫ x in Set.Ioi y, (plummerU x) ^ 11) (-(u ^ 11)) r := by
      have hd := (hasDerivAt_const r (∫ x in Set.Ioi (r / 2), (plummerU x) ^ 11)).sub hftc
      rw [zero_sub] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with y hy
      exact hsplit y hy
    have h := hd1.const_mul (-(1 / 2 : ℝ) * η)
    convert h using 1; ring
  -- Derivative of Pt
  have hd_u6 : HasDerivAt (fun s => (plummerU s) ^ 6 / 6) (-(r * u ^ 8)) r := by
    have h := ((t05_plummerU_deriv r).pow 6).div_const 6
    have hfun : (plummerU ^ 6) = fun s => (plummerU s) ^ 6 := rfl
    rw [hfun] at h
    convert h using 1; dsimp [u]; ring
  have hd_su11 : HasDerivAt (fun s => s * (plummerU s) ^ 11) (u ^ 11 - 11 * r ^ 2 * u ^ 13) r := by
    have hu11 : HasDerivAt (fun s => (plummerU s) ^ 11) (-(11 * r * u ^ 13)) r := by
      have h := (t05_plummerU_deriv r).pow 11
      have hfun : (plummerU ^ 11) = fun s => (plummerU s) ^ 11 := rfl
      rw [hfun] at h
      convert h using 1; dsimp [u]; ring
    have h := (hasDerivAt_id r).mul hu11
    have hfun : (id * fun s => (plummerU s) ^ 11) = fun s => s * (plummerU s) ^ 11 := rfl
    rw [hfun] at h
    convert h using 1; dsimp [u]; ring
  have hd_Pt : HasDerivAt (fun s => (plummerU s) ^ 6 / 6 - (3 / 2 : ℝ) * η * s * (plummerU s) ^ 11)
      (-(r * u ^ 8) - (3 / 2 : ℝ) * η * (u ^ 11 - 11 * r ^ 2 * u ^ 13)) r := by
    have h2 := hd_su11.const_mul ((3 / 2 : ℝ) * η)
    have hsub := hd_u6.sub h2
    have hfun : ((fun s => (plummerU s) ^ 6 / 6) - fun s => (3 / 2 : ℝ) * η * (s * (plummerU s) ^ 11)) =
        fun s => (plummerU s) ^ 6 / 6 - (3 / 2 : ℝ) * η * s * (plummerU s) ^ 11 := by
      ext s; simp only [Pi.sub_apply]; ring
    rw [hfun] at hsub
    exact hsub
  have hd_P : HasDerivAt
      (fun s => (plummerU s) ^ 6 / 6 - (3 / 2 : ℝ) * η * s * (plummerU s) ^ 11 -
        -(1 / 2 : ℝ) * η * ∫ x in Set.Ioi s, (plummerU x) ^ 11)
      (-(r * u ^ 8) - (3 / 2 : ℝ) * η * (u ^ 11 - 11 * r ^ 2 * u ^ 13) - (1 / 2 : ℝ) * η * u ^ 11) r :=
    hd_Pt.sub hd_w
  refine ⟨hd_w, by ring, ?_, by norm_num [gCusp, dTr]⟩
  rw [hd_P.deriv]
  dsimp [gCusp]
  have hdne : dTr η t ≠ 0 := ne_of_gt hdTr_pos
  have hune : u ≠ 0 := ne_of_gt hu_pos
  field_simp [hdne, hune]
  dsimp [dTr]
  rw [← hu2, ← hru]
  ring

private lemma t05_part6_ratio_and_cusp :
    gCusp (1 / 20) (1 / 10) / (1 / 10) = 7596967 / 3784378 ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 20 →
      gCusp η 0 = 2 * η ∧
      Tendsto (fun t => gCusp η t / t) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Tendsto (fun t => t * bTot η t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * η)) := by
  refine ⟨by norm_num [gCusp, dTr], ?_⟩
  intro η hη0 hη1
  refine ⟨by norm_num [gCusp, dTr]; ring, ?_, ?_⟩
  · -- gCusp η t / t → +∞ as t → 0⁺
    have hcont : ContinuousAt (gCusp η) 0 := by
      unfold gCusp dTr
      fun_prop (disch := norm_num)
    have hlim : Tendsto (gCusp η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * η)) := by
      have h0 : gCusp η 0 = 2 * η := by norm_num [gCusp, dTr]; ring
      have ht : Tendsto (gCusp η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (gCusp η 0)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
    have hinv : Tendsto (fun t : ℝ => t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero
    have hprod := hlim.pos_mul_atTop (by linarith : 0 < 2 * η) hinv
    simpa only [div_eq_mul_inv] using hprod
  · -- t * bTot η t → 4 * η as t → 0⁺
    set z : ℝ := 20 * η
    have hz0 : 0 < z := by dsimp [z]; linarith
    have hz1 : z ≤ 1 := by dsimp [z]; linarith
    have hrat_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        t * bTot η t = eval2 pBtot t z / (2 * (eval2 pD t z) ^ 2) := by
      intro t ht
      have hD_pos : 0 < eval2 pD t z := eval2_pos_of_bivBernCert pD cert_pD t z ht.1 ht.2 hz0 hz1
      have hdTr_eq : ∀ s : ℝ, dTr η s = eval2 pD s z / 20 := by
        intro s; dsimp [z]; rw [eval_pD η s]; ring
      have hdTr_pos_all : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < dTr η s := by
        intro s hs; rw [hdTr_eq s]; linarith [eval2_pos_of_bivBernCert pD cert_pD s z hs.1 hs.2 hz0 hz1]
      have hgCusp_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, gCusp η s = eval2 pGp s z / (2 * eval2 pD s z) := by
        intro s hs
        have hdne : dTr η s ≠ 0 := ne_of_gt (hdTr_pos_all s hs)
        have hD_s : eval2 pD s z = 20 * dTr η s := eval_pD η s
        have hG_s : eval2 pGp s z = 40 * dTr η s * gCusp η s := eval_pGp η s hdne
        rw [hD_s, hG_s]; field_simp; ring
      have hdD : HasDerivAt (fun x => eval2 pD x z) (eval2 pD' t z) t := by
        dsimp [pD']; rw [eval2_trim2]; exact eval2_hasDerivAt_t pD t z
      have hdGp : HasDerivAt (fun x => eval2 pGp x z) (eval2 pGp' t z) t := by
        dsimp [pGp']; rw [eval2_trim2]; exact eval2_hasDerivAt_t pGp t z
      have hDne : eval2 pD t z ≠ 0 := ne_of_gt hD_pos
      have hdG : HasDerivAt (gCusp η) (eval2 pGnumDeriv t z / (2 * (eval2 pD t z) ^ 2)) t := by
        have hq := hdGp.div (hdD.const_mul 2) (mul_ne_zero two_ne_zero hDne)
        have hq' : HasDerivAt (fun x => eval2 pGp x z / (2 * eval2 pD x z))
            (eval2 pGnumDeriv t z / (2 * (eval2 pD t z) ^ 2)) t := by
          convert hq using 1
          simp only [pGnumDeriv, eval2_trim2, eval2_sub2, eval2_mul2]; field_simp
        refine hq'.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
        exact hgCusp_eq x hx
      have hb := eval_pBase t z
      have htne : t ≠ 0 := ne_of_gt ht.1
      dsimp [bTot]
      rw [hgCusp_eq t ht, hdG.deriv]
      simp only [pBtot, eval2_trim2, eval2_add2, eval2_scale2, eval2_mul2, hb.2.1]
      push_cast; field_simp
    -- Limit of eval2 pBtot t z / (2 * (eval2 pD t z)^2) as t → 0⁺
    have hcont_eval2 : ∀ p : List (List ℤ), Continuous (fun x : ℝ => eval2 p x z) := by
      intro p
      induction p with
      | nil => simp [eval2]; exact continuous_const
      | cons r rest ih => simp only [eval2]; exact continuous_const.add (continuous_id.mul ih)
    have hD0 : eval2 pD 0 z = 20 := by
      dsimp [z]; rw [eval_pD η 0]; norm_num [dTr]
    have hB0 : eval2 pBtot 0 z = 160 * z := by
      have hconst : pBtot.headD [] = [0, 160] := by decide
      cases hp : pBtot with
      | nil => rw [hp] at hconst; simp at hconst
      | cons r rest =>
        rw [hp] at hconst
        simp only [List.headD_cons] at hconst
        simp only [eval2, zero_mul, add_zero, hconst, eval1]
        ring
    have hlim_rat : Tendsto (fun t : ℝ => eval2 pBtot t z / (2 * (eval2 pD t z) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * η)) := by
      have hcont : ContinuousAt (fun t : ℝ => eval2 pBtot t z / (2 * (eval2 pD t z) ^ 2)) 0 := by
        refine (hcont_eval2 pBtot).continuousAt.div
          (continuousAt_const.mul ((hcont_eval2 pD).continuousAt.pow 2)) ?_
        rw [hD0]; norm_num
      have ht : Tendsto (fun t : ℝ => eval2 pBtot t z / (2 * (eval2 pD t z) ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (eval2 pBtot 0 z / (2 * (eval2 pD 0 z) ^ 2))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hval : eval2 pBtot 0 z / (2 * (eval2 pD 0 z) ^ 2) = 4 * η := by
        rw [hB0, hD0]; dsimp [z]; ring
      rwa [hval] at ht
    refine hlim_rat.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hrat_eq t ht).symm

/-- Target 05 (Theorem 3 Part 3, Eqs. (5)–(7) & §7.1): Exact `n = 11` `L E⁸` velocity moments
and strict core DF positivity/monotonicity across `0 < η ≤ 1/20`, compactified Eddington chain
rule Eq. (7) and rational gravity derivation, kernel-checked bivariate integer tensor-Bernstein
positivity of all eight cleared sign functions on `(0, 1) × (0, 1/20]` (explicit light-to-mass
conversion `1/(400π)`), exact enclosed-mass ratio `7596967 / 3784378` at `t = 1/10, η = 1/20`,
and central `1/r`-cusp divergence. -/
theorem t05_rational_core_cusp_twins_and_bernstein_certificate :
    (∀ u r : ℝ, 0 ≤ u → 0 ≤ r →
      2 * Real.pi ^ 2 * r * ∫ E in (0 : ℝ)..u, (u - E) * (990 / (2 * Real.pi ^ 2) * E ^ 8) =
        11 * r * u ^ 10 ∧
      Real.pi ^ 2 * r * ∫ E in (0 : ℝ)..u, (u - E) ^ 2 * (990 / (2 * Real.pi ^ 2) * E ^ 8) =
        r * u ^ 11) ∧
    (∀ η r E L : ℝ, 0 < η → η ≤ 1 / 20 → 0 ≤ r → 0 < E → E < plummerU r →
      0 ≤ L → L ≤ r * Real.sqrt (2 * (plummerU r - E)) →
      0 < fCore η E L ∧ 0 < deriv (fun e => fCore η e L) E) ∧
    (∀ (B G : ℝ → ℝ) (r : ℝ), 0 < r → G (compactT r) ≠ 0 →
      ContDiffAt ℝ 2 B (compactT r) → ContDiffAt ℝ 1 G (compactT r) →
      let F : ℝ → ℝ := fun s => (plummerU s) ^ 5 * B (compactT s)
      (-(deriv F r) = (plummerU r) ^ 6 * eddyC B (compactT r)) ∧
      (-(deriv (fun s => (plummerU s) ^ 4 * eddyC B (compactT s) / G (compactT s)) r) /
        ((plummerU r) ^ 2 * G (compactT r)) =
        (plummerU r) ^ 3 * eddyH B G (compactT r) / (G (compactT r)) ^ 3)) ∧
    (∀ η r : ℝ, 0 < η → η ≤ 1 / 20 → 0 < r →
      let u : ℝ := plummerU r
      let t : ℝ := compactT r
      let Pr : ℝ → ℝ := fun s => (plummerU s) ^ 6 / 6 - η * s * (plummerU s) ^ 11
      let Pt : ℝ → ℝ := fun s => (plummerU s) ^ 6 / 6 - (3 / 2 : ℝ) * η * s * (plummerU s) ^ 11
      let w : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * η * ∫ x in Set.Ioi s, (plummerU x) ^ 11
      HasDerivAt w ((1 / 2 : ℝ) * η * u ^ 11) r ∧
      Pr r - Pt r = r * ((1 / 2 : ℝ) * η * u ^ 11) ∧
      -(deriv (fun s => Pt s - w s) r) / (u ^ 5 * dTr η t) = u ^ 2 * gCusp η t ∧
      gCusp η 1 = 1) ∧
    (∀ η t : ℝ, 0 < η → η ≤ 1 / 20 → 0 < t → t < 1 →
      0 < dTr η t ∧
      0 < gCusp η t ∧
      0 < eddyC (dTr η) t ∧
      0 < eddyH (dTr η) (gCusp η) t ∧
      0 < bTot η t ∧
      0 < eddyC (bTot η) t ∧
      0 < eddyH (bTot η) (gCusp η) t ∧
      0 < eddyH (bTot η) (gCusp η) t - (1 / 100 : ℝ) * eddyH (dTr η) (gCusp η) t) ∧
    (gCusp (1 / 20) (1 / 10) / (1 / 10) = 7596967 / 3784378 ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 / 20 →
        gCusp η 0 = 2 * η ∧
        Filter.Tendsto (fun t => gCusp η t / t) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
        Filter.Tendsto (fun t => t * bTot η t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * η))) := by
  exact ⟨t05_part1_moments, t05_part2_fCore_pos, t05_part3_eddington_chain,
    t05_part4_rational_gravity, t05_part5_bernstein_all8, t05_part6_ratio_and_cusp⟩

end GalaxyAstrometry
