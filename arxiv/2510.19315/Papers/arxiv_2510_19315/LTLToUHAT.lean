module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.Defs
public import Papers.arxiv_2510_19315.LTLSmallModel
import Papers.arxiv_2510_19315.LTLDecisionPSPACE
import Papers.arxiv_2510_19315.UHATToLTLPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Translation from LTL to UHAT (Proposition 15)

This module proves **Proposition 15 (`lem:ltl-uhat`)** of `arXiv:2510.19315v3`: given an LTL
recognizer `R`, one can construct in polynomial time a well-formed UHAT `ltlToUHAT R` recognizing
the exact same language as `R`.

For a formula `φ` with `m = φ.nodeCount` subformulas in Polish order, the constructed UHAT has
uniform dimension `d = m + 1`, where slot `i < m` stores the `{0, 1}` truth value of subformula `i`
and slot `m` is a scratch coordinate used to compute `ReLU(α - β)` for `S` and `U`. Each connective
is realized by at most 3 layers with rational weights in `{-1, 0, 1}`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Turing Turing.MultiTapeTM

/-! ### Elementary Affine-Map & Layer Gadgets of Uniform Dimension `d` -/

/-- Zero affine map `ℚ^d → ℚ^d`. -/
@[expose] def zeroAffineMap (d : ℕ) : AffineMap where
  inDim := d
  outDim := d
  matrix := (List.range d).map fun _ ↦ (List.range d).map fun _ ↦ (0 : ℚ)
  bias := (List.range d).map fun _ ↦ (0 : ℚ)

/-- Constant first-unit affine map `x ↦ (1, 0, ..., 0)` on `ℚ^d`. -/
@[expose] def const0AffineMap (d : ℕ) : AffineMap where
  inDim := d
  outDim := d
  matrix := (List.range d).map fun _ ↦ (List.range d).map fun _ ↦ (0 : ℚ)
  bias := (List.range d).map fun r ↦ if r = 0 then (1 : ℚ) else 0

/-- Key affine map `x ↦ (1 - x[s], 0, ..., 0)` on `ℚ^d`. -/
@[expose] def keyNegSlotAffineMap (d s : ℕ) : AffineMap where
  inDim := d
  outDim := d
  matrix := (List.range d).map fun r ↦
    (List.range d).map fun j ↦ if r = 0 ∧ j = s then (-1 : ℚ) else 0
  bias := (List.range d).map fun r ↦ if r = 0 then (1 : ℚ) else 0

/-- Output affine map `ℚ^(2d) → ℚ^d` preserving every coordinate `r ≠ i` from the first `d`-block
and setting coordinate `i` to `w₁ * z[c₁] + w₂ * z[c₂] + b`. -/
@[expose] def linUpdateOutMap (d i c₁ : ℕ) (w₁ : ℚ) (c₂ : ℕ) (w₂ : ℚ) (b : ℚ) : AffineMap where
  inDim := 2 * d
  outDim := d
  matrix := (List.range d).map fun r ↦
    (List.range (2 * d)).map fun j ↦
      if r = i then (if j = c₁ then w₁ else 0) + (if j = c₂ then w₂ else 0)
      else if j = r then (1 : ℚ) else 0
  bias := (List.range d).map fun r ↦ if r = i then b else 0

/-- Positionwise affine update layer on `ℚ^d` setting slot `i` to `w₁ * x[c₁] + w₂ * x[c₂] + b`
and leaving all other slots unchanged. -/
@[expose] def pureMapLayer (d i c₁ : ℕ) (w₁ : ℚ) (c₂ : ℕ) (w₂ : ℚ) (b : ℚ) : UHATLayer :=
  .attn
    { inDim := d
      outDim := d
      query := zeroAffineMap d
      key := zeroAffineMap d
      outMap := linUpdateOutMap d i c₁ w₁ c₂ w₂ b
      mask := .none
      tieBreak := .leftmost }

/-- Attention layer on `ℚ^d` scoring key `j` by `1 - x_j[s]` and copying `a_t[r]` into slot `i`. -/
@[expose] def temporalAttnLayer (d i s r : ℕ) (m : Mask) (τ : TieBreak) : UHATLayer :=
  .attn
    { inDim := d
      outDim := d
      query := const0AffineMap d
      key := keyNegSlotAffineMap d s
      outMap := linUpdateOutMap d i (d + r) 1 0 0 0
      mask := m
      tieBreak := τ }

/-- Layers implementing the single Polish token `q = ((kind, atomVal), i)` in `ltlToUHAT`. -/
@[expose] def ltlTokenLayers (toks : List (LTLFormula.Kind × ℕ))
    (q : (LTLFormula.Kind × ℕ) × ℕ) : List UHATLayer :=
  let m := toks.length
  let d := m + 1
  let i := q.2
  let l := i + 1
  let r := subEnd toks (i + 1)
  match q.1.1 with
  | .top | .bot | .atom => []
  | .neg => [pureMapLayer d i l (-1) 0 0 1]
  | .and => [pureMapLayer d i l 1 r 1 (-1), .relu d i]
  | .or => [pureMapLayer d i l (-1) r (-1) 1, .relu d i, pureMapLayer d i i (-1) 0 0 1]
  | .since =>
    [ pureMapLayer d m l 1 r (-1) 0,
      .relu d m,
      temporalAttnLayer d i m r .strictFuture .rightmost ]
  | .untilOp =>
    [ pureMapLayer d m l 1 r (-1) 0,
      .relu d m,
      temporalAttnLayer d i m r .strictPast .leftmost ]

/-- Initial letter embedding table for `ltlToUHAT R`. -/
@[expose] def ltlEmb (R : LTLRecognizer) : List (List ℚ) :=
  let toks := R.formula.tokens
  let d := toks.length + 1
  (List.range R.alphSize).map fun a ↦
    (List.range d).map fun k ↦
      match toks.getD k (.bot, 0) with
      | (.top, _) => 1
      | (.atom, c) => if a = min (R.alphSize + 1) c then 1 else 0
      | _ => 0

/-- Polynomial-time translation from an `LTLRecognizer` to an equivalent `UHAT` (Proposition 15,
`lem:ltl-uhat` of `arXiv:2510.19315v3`). -/
@[expose] def ltlToUHAT (R : LTLRecognizer) : UHAT :=
  let toks := R.formula.tokens
  let d := toks.length + 1
  { alphSize := R.alphSize
    embDim := d
    emb := ltlEmb R
    layers := toks.zipIdx.reverse.flatMap (ltlTokenLayers toks)
    accept := (List.range d).map fun k ↦ if k = 0 then (1 : ℚ) else 0
    outputPos := R.outputPos }

/-- `ltlToUHAT` preserves the alphabet size identically. -/
theorem ltlToUHAT_alphSize (R : LTLRecognizer) : (ltlToUHAT R).alphSize = R.alphSize := rfl

/-! ### Well-Formedness and Exact Evaluation of Gadgets -/

private theorem dotProd_zero_range (n : ℕ) (x : List ℚ) :
    dotProd ((List.range n).map fun _ ↦ (0 : ℚ)) x = 0 := by
  have hrep : ((List.range n).map fun _ ↦ (0 : ℚ)) = List.replicate n 0 := by
    apply List.ext_getElem (by simp); intro _ _ _; simp
  rw [hrep]
  clear hrep
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    cases x with
    | nil => simp
    | cons z zs =>
      simp only [List.replicate_succ, dotProd_cons, zero_mul, zero_add]
      exact ih zs

private theorem dotProd_range_ite {n k : ℕ} (hk : k < n) (w : ℚ) (x : List ℚ) (hx : x.length = n) :
    dotProd ((List.range n).map fun j ↦ if j = k then w else 0) x = w * x[k]'(hx.symm ▸ hk) := by
  have hzip : List.zipWith (· * ·) ((List.range n).map fun j ↦ if j = k then w else 0) x =
      (List.range n).map fun j ↦ if j = k then w * x[k]'(hx.symm ▸ hk) else 0 := by
    apply List.ext_getElem (by simp [hx])
    intro j h1 h2
    have hj : j < n := by simpa using h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    split_ifs with hjk
    · subst hjk; rfl
    · ring
  rw [dotProd_eq_sum_zipWith, hzip]
  have hsum : ∀ (m : ℕ), k < m →
      ((List.range m).map fun j ↦ if j = k then w * x[k]'(hx.symm ▸ hk) else 0).sum =
        w * x[k]'(hx.symm ▸ hk) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ihm =>
      intro hm
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hkm : m = k
      · have hzero : ((List.range m).map fun j ↦
            if j = k then w * x[k]'(hx.symm ▸ hk) else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro q hq
          simp only [List.mem_map, List.mem_range] at hq
          rcases hq with ⟨j, hj, rfl⟩
          have : j ≠ k := by omega
          simp [this]
        rw [hzero, zero_add]; simp [hkm]
      · rw [ihm (by omega)]; simp [hkm]
  exact hsum n hk

private theorem dotProd_range_two_ite {n c₁ c₂ : ℕ} (hc₁ : c₁ < n) (hc₂ : c₂ < n)
    (w₁ w₂ : ℚ) (x : List ℚ) (hx : x.length = n) :
    dotProd ((List.range n).map fun j ↦
        (if j = c₁ then w₁ else 0) + (if j = c₂ then w₂ else 0)) x =
      w₁ * x[c₁]'(hx.symm ▸ hc₁) + w₂ * x[c₂]'(hx.symm ▸ hc₂) := by
  have hsplit : ∀ (l₁ l₂ y : List ℚ), l₁.length = l₂.length →
      dotProd (List.zipWith (· + ·) l₁ l₂) y = dotProd l₁ y + dotProd l₂ y := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ y h; cases l₂ with | nil => simp | cons _ _ => simp at h
    | cons a as ih =>
      intro l₂ y h
      cases l₂ with
      | nil => simp at h
      | cons b bs =>
        cases y with
        | nil => simp
        | cons z zs =>
          simp only [List.zipWith_cons_cons, dotProd_cons]
          have := ih bs zs (by simpa using h)
          linarith
  have hmap : ((List.range n).map fun j ↦
        (if j = c₁ then w₁ else 0) + (if j = c₂ then w₂ else 0)) =
      List.zipWith (· + ·)
        ((List.range n).map fun j ↦ if j = c₁ then w₁ else 0)
        ((List.range n).map fun j ↦ if j = c₂ then w₂ else 0) := by
    apply List.ext_getElem (by simp)
    intro j _ _; simp
  rw [hmap, hsplit _ _ _ (by simp), dotProd_range_ite hc₁ w₁ x hx, dotProd_range_ite hc₂ w₂ x hx]

private theorem wellFormed_zeroAffineMap {d : ℕ} (hd : 0 < d) : (zeroAffineMap d).WellFormed := by
  refine ⟨hd, hd, by simp [zeroAffineMap], fun row hrow ↦ ?_, by simp [zeroAffineMap]⟩
  simp only [zeroAffineMap, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨_, _, rfl⟩
  simp [zeroAffineMap]

private theorem wellFormed_const0AffineMap {d : ℕ} (hd : 0 < d) :
    (const0AffineMap d).WellFormed := by
  refine ⟨hd, hd, by simp [const0AffineMap], fun row hrow ↦ ?_, by simp [const0AffineMap]⟩
  simp only [const0AffineMap, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨_, _, rfl⟩
  simp [const0AffineMap]

private theorem wellFormed_keyNegSlotAffineMap {d s : ℕ} (hd : 0 < d) :
    (keyNegSlotAffineMap d s).WellFormed := by
  refine ⟨hd, hd, by simp [keyNegSlotAffineMap], fun row hrow ↦ ?_,
    by simp [keyNegSlotAffineMap]⟩
  simp only [keyNegSlotAffineMap, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨_, _, rfl⟩
  simp [keyNegSlotAffineMap]

private theorem wellFormed_linUpdateOutMap {d i c₁ c₂ : ℕ} (hd : 0 < d)
    (w₁ w₂ b : ℚ) : (linUpdateOutMap d i c₁ w₁ c₂ w₂ b).WellFormed := by
  refine ⟨by change 0 < 2 * d; omega, hd, by simp [linUpdateOutMap], fun row hrow ↦ ?_,
    by simp [linUpdateOutMap]⟩
  simp only [linUpdateOutMap, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨_, _, rfl⟩
  simp [linUpdateOutMap]

private theorem eval_const0AffineMap {d : ℕ} (x : List ℚ) :
    (const0AffineMap d).eval x = (List.range d).map fun r ↦ if r = 0 then (1 : ℚ) else 0 := by
  apply List.ext_getElem (by simp [AffineMap.length_eval_eq_min, const0AffineMap])
  intro r h1 h2
  have hrd : r < d := by simpa using h2
  rw [AffineMap.eval_getElem _ _ (by simp [const0AffineMap, hrd]) (by simp [const0AffineMap, hrd])]
  simp only [const0AffineMap, List.getElem_map, List.getElem_range]
  rw [dotProd_zero_range, zero_add]

private theorem eval_keyNegSlotAffineMap {d s : ℕ} (hs : s < d) (x : List ℚ) (hx : x.length = d) :
    (keyNegSlotAffineMap d s).eval x =
      (List.range d).map fun r ↦ if r = 0 then 1 - x[s]'(hx.symm ▸ hs) else 0 := by
  apply List.ext_getElem (by simp [AffineMap.length_eval_eq_min, keyNegSlotAffineMap])
  intro r h1 h2
  have hrd : r < d := by simpa using h2
  rw [AffineMap.eval_getElem _ _ (by simp [keyNegSlotAffineMap, hrd])
    (by simp [keyNegSlotAffineMap, hrd])]
  simp only [keyNegSlotAffineMap, List.getElem_map, List.getElem_range]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [true_and, ↓reduceIte]
    rw [dotProd_range_ite hs (-1) x hx]
    ring
  · simp only [hr0, false_and, ↓reduceIte, add_zero]
    exact dotProd_zero_range d x

private theorem score_temporalAttnLayer {d i s r : ℕ} (hd : 0 < d) (hs : s < d)
    (m : Mask) (τ : TieBreak) (x y : List ℚ) (hy : y.length = d) :
    let A : UHALayer :=
      { inDim := d, outDim := d, query := const0AffineMap d, key := keyNegSlotAffineMap d s,
        outMap := linUpdateOutMap d i (d + r) 1 0 0 0, mask := m, tieBreak := τ }
    A.score x y = 1 - y[s]'(hy.symm ▸ hs) := by
  intro A
  simp only [A, UHALayer.score_eq_dotProd, eval_const0AffineMap, eval_keyNegSlotAffineMap hs y hy]
  rw [dotProd_range_ite hd (1 : ℚ) _ (by simp)]
  simp

private theorem eval_linUpdateOutMap {d i c₁ c₂ : ℕ} (hi : i < d) (hc₁ : c₁ < 2 * d)
    (hc₂ : c₂ < 2 * d) (w₁ w₂ b : ℚ) (v a : List ℚ) (hv : v.length = d) (ha : a.length = d) :
    let out := (linUpdateOutMap d i c₁ w₁ c₂ w₂ b).eval (v ++ a)
    out.length = d ∧
    out[i]'(by simp [out, AffineMap.length_eval_eq_min, linUpdateOutMap, hi]) =
      w₁ * (v ++ a)[c₁]'(by simp [hv, ha]; omega) +
      w₂ * (v ++ a)[c₂]'(by simp [hv, ha]; omega) + b ∧
    ∀ (k : ℕ) (hk : k < d), k ≠ i →
      out[k]'(by simp [out, AffineMap.length_eval_eq_min, linUpdateOutMap, hk]) =
        v[k]'(hv.symm ▸ hk) := by
  intro out
  have hva : (v ++ a).length = 2 * d := by simp [hv, ha]; omega
  refine ⟨by simp [out, AffineMap.length_eval_eq_min, linUpdateOutMap], ?_, fun k hk hki ↦ ?_⟩
  · dsimp only [out]
    rw [AffineMap.eval_getElem _ _ (by simp [linUpdateOutMap, hi]) (by simp [linUpdateOutMap, hi])]
    simp only [linUpdateOutMap, List.getElem_map, List.getElem_range, ↓reduceIte]
    rw [dotProd_range_two_ite hc₁ hc₂ w₁ w₂ (v ++ a) hva]
  · dsimp only [out]
    rw [AffineMap.eval_getElem _ _ (by simp [linUpdateOutMap, hk]) (by simp [linUpdateOutMap, hk])]
    simp only [linUpdateOutMap, List.getElem_map, List.getElem_range, hki, ↓reduceIte, add_zero]
    rw [dotProd_range_ite (by omega : k < 2 * d) (1 : ℚ) (v ++ a) hva, one_mul,
      List.getElem_append_left (hv.symm ▸ hk)]

private theorem eval_pureMapLayer {d i c₁ c₂ : ℕ} (hi : i < d) (hc₁ : c₁ < d) (hc₂ : c₂ < d)
    (w₁ w₂ b : ℚ) (xs : List (List ℚ)) (hxs : ∀ v ∈ xs, v.length = d) :
    let ys := (pureMapLayer d i c₁ w₁ c₂ w₂ b).eval xs
    ys.length = xs.length ∧
    (∀ v ∈ ys, v.length = d) ∧
    ∀ t < xs.length,
      (ys.getD t []).getD i 0 =
        w₁ * (xs.getD t []).getD c₁ 0 + w₂ * (xs.getD t []).getD c₂ 0 + b ∧
      ∀ k < d, k ≠ i → (ys.getD t []).getD k 0 = (xs.getD t []).getD k 0 := by
  intro ys
  have hlen : ys.length = xs.length := UHATLayer.length_eval _ _
  let A : UHALayer :=
    { inDim := d, outDim := d, query := zeroAffineMap d, key := zeroAffineMap d,
      outMap := linUpdateOutMap d i c₁ w₁ c₂ w₂ b, mask := .none, tieBreak := .leftmost }
  have hattn_len : ∀ t < xs.length, (A.attnVec xs t).length = d := by
    intro t _
    cases hsel : A.selectIndex xs t with
    | none => simp [UHALayer.attnVec_of_selectIndex_none hsel, A]
    | some j =>
      rw [UHALayer.attnVec_of_selectIndex_some hsel]
      have hj := ((UHALayer.selectIndex_eq_some_iff A xs t j).mp hsel).1
      rw [getD_eq_getElem _ _ hj]
      exact hxs _ (List.getElem_mem hj)
  have hyt_dim : ∀ (t : ℕ) (ht : t < xs.length), (ys[t]'(hlen.symm ▸ ht)).length = d ∧
      (ys.getD t []).getD i 0 =
        w₁ * (xs.getD t []).getD c₁ 0 + w₂ * (xs.getD t []).getD c₂ 0 + b ∧
      ∀ k < d, k ≠ i → (ys.getD t []).getD k 0 = (xs.getD t []).getD k 0 := by
    intro t ht
    have hxt : (xs[t]'ht).length = d := hxs _ (List.getElem_mem ht)
    have hyt_eq : ys[t]'(hlen.symm ▸ ht) =
        (linUpdateOutMap d i c₁ w₁ c₂ w₂ b).eval ((xs[t]'ht) ++ A.attnVec xs t) := by
      simp only [ys, pureMapLayer, UHATLayer.eval_attn]
      rw [UHALayer.eval_getElem _ _ ht, getD_eq_getElem _ _ ht]
    have hev := eval_linUpdateOutMap hi (by omega : c₁ < 2 * d) (by omega : c₂ < 2 * d) w₁ w₂ b
      (xs[t]'ht) _ hxt (hattn_len t ht)
    have hlenY : (ys[t]'(hlen.symm ▸ ht)).length = d := by rw [hyt_eq]; exact hev.1
    refine ⟨hlenY, ?_, fun k hk hki ↦ ?_⟩
    · rw [getD_eq_getElem _ [] (hlen.symm ▸ ht), getD_eq_getElem _ (0 : ℚ) (hlenY.symm ▸ hi),
        getD_eq_getElem _ [] ht, getD_eq_getElem _ (0 : ℚ) (hxt.symm ▸ hc₁),
        getD_eq_getElem _ (0 : ℚ) (hxt.symm ▸ hc₂)]
      simp only [hyt_eq, hev.2.1, List.getElem_append_left (hxt.symm ▸ hc₁),
        List.getElem_append_left (hxt.symm ▸ hc₂)]
    · rw [getD_eq_getElem _ [] (hlen.symm ▸ ht), getD_eq_getElem _ (0 : ℚ) (hlenY.symm ▸ hk),
        getD_eq_getElem _ [] ht, getD_eq_getElem _ (0 : ℚ) (hxt.symm ▸ hk)]
      simp only [hyt_eq, hev.2.2 k hk hki]
  refine ⟨hlen, fun v hv ↦ ?_, fun t ht ↦ (hyt_dim t ht).2⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact (hyt_dim t (hlen ▸ ht)).1

private theorem eval_reluLayer {d i : ℕ} (hi : i < d) (xs : List (List ℚ))
    (hxs : ∀ v ∈ xs, v.length = d) :
    let ys := (UHATLayer.relu d i).eval xs
    ys.length = xs.length ∧
    (∀ v ∈ ys, v.length = d) ∧
    ∀ t < xs.length,
      (ys.getD t []).getD i 0 = max 0 ((xs.getD t []).getD i 0) ∧
      ∀ k < d, k ≠ i → (ys.getD t []).getD k 0 = (xs.getD t []).getD k 0 := by
  intro ys
  have hlen : ys.length = xs.length := by simp [ys]
  have hstep : ∀ (t : ℕ) (ht : t < xs.length),
      (ys[t]'(hlen.symm ▸ ht)).length = d ∧
      (ys.getD t []).getD i 0 = max 0 ((xs.getD t []).getD i 0) ∧
      ∀ k < d, k ≠ i → (ys.getD t []).getD k 0 = (xs.getD t []).getD k 0 := by
    intro t ht
    have hxt : (xs[t]'ht).length = d := hxs _ (List.getElem_mem ht)
    have hlenY : (ys[t]'(hlen.symm ▸ ht)).length = d := by
      simp [ys, hxt]
    refine ⟨hlenY, ?_, fun k hk hki ↦ ?_⟩
    · rw [getD_eq_getElem _ [] (hlen.symm ▸ ht), getD_eq_getElem _ (0 : ℚ) (hlenY.symm ▸ hi),
        getD_eq_getElem _ [] ht]
      simp only [ys, UHATLayer.eval_relu, List.getElem_map]
      exact applyReLUAt_getElem_self i (xs[t]'ht) (hxt.symm ▸ hi)
    · rw [getD_eq_getElem _ [] (hlen.symm ▸ ht), getD_eq_getElem _ (0 : ℚ) (hlenY.symm ▸ hk),
        getD_eq_getElem _ [] ht, getD_eq_getElem _ (0 : ℚ) (hxt.symm ▸ hk)]
      simp only [ys, UHATLayer.eval_relu, List.getElem_map]
      exact applyReLUAt_getElem_ne (xs[t]'ht) (hxt.symm ▸ hk) hki.symm
  refine ⟨hlen, fun v hv ↦ ?_, fun t ht ↦ (hstep t ht).2⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact (hstep t (hlen ▸ ht)).1

/-- Well-formedness of `ltlToUHAT R` for every LTL recognizer over a non-empty alphabet. -/
theorem wellFormed_ltlToUHAT (R : LTLRecognizer) (hα : 0 < R.alphSize) :
    (ltlToUHAT R).WellFormed := by
  set toks := R.formula.tokens
  set d := toks.length + 1
  have hd : 0 < d := Nat.succ_pos _
  have hLayerWF : ∀ L ∈ toks.zipIdx.reverse.flatMap (ltlTokenLayers toks),
      L.WellFormed ∧ L.inDim = d ∧ L.outDim = d := by
    intro L hL
    simp only [List.mem_flatMap, List.mem_reverse] at hL
    obtain ⟨q, hq, hLq⟩ := hL
    have hi : q.2 < toks.length := by
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hq
      simp only [List.length_zipIdx] at hj
      have : q.2 = j := by
        have := congrArg Prod.snd hjeq
        simpa [List.getElem_zipIdx] using this.symm
      omega
    have hPure : ∀ i c₁ c₂ w₁ w₂ b,
        (pureMapLayer d i c₁ w₁ c₂ w₂ b).WellFormed ∧
        (pureMapLayer d i c₁ w₁ c₂ w₂ b).inDim = d ∧
        (pureMapLayer d i c₁ w₁ c₂ w₂ b).outDim = d := fun i c₁ c₂ w₁ w₂ b ↦
      ⟨⟨hd, hd, wellFormed_zeroAffineMap hd, rfl, rfl, wellFormed_zeroAffineMap hd, rfl, rfl,
        wellFormed_linUpdateOutMap hd w₁ w₂ b, rfl, rfl⟩, rfl, rfl⟩
    have hTemp : ∀ i s r m τ,
        (temporalAttnLayer d i s r m τ).WellFormed ∧
        (temporalAttnLayer d i s r m τ).inDim = d ∧
        (temporalAttnLayer d i s r m τ).outDim = d := fun i s r m τ ↦
      ⟨⟨hd, hd, wellFormed_const0AffineMap hd, rfl, rfl, wellFormed_keyNegSlotAffineMap hd,
        rfl, rfl, wellFormed_linUpdateOutMap hd 1 0 0, rfl, rfl⟩, rfl, rfl⟩
    unfold ltlTokenLayers at hLq
    dsimp only at hLq
    cases hkind : q.1.1 with
    | top | bot | atom => simp [hkind] at hLq
    | neg =>
      simp only [hkind, List.mem_cons, List.not_mem_nil, or_false] at hLq
      subst hLq; exact hPure _ _ _ _ _ _
    | and =>
      simp only [hkind, List.mem_cons, List.not_mem_nil, or_false] at hLq
      rcases hLq with rfl | rfl
      · exact hPure _ _ _ _ _ _
      · exact ⟨⟨hd, by omega⟩, rfl, rfl⟩
    | or =>
      simp only [hkind, List.mem_cons, List.not_mem_nil, or_false] at hLq
      rcases hLq with rfl | rfl | rfl
      · exact hPure _ _ _ _ _ _
      · exact ⟨⟨hd, by omega⟩, rfl, rfl⟩
      · exact hPure _ _ _ _ _ _
    | since =>
      simp only [hkind, List.mem_cons, List.not_mem_nil, or_false] at hLq
      rcases hLq with rfl | rfl | rfl
      · exact hPure _ _ _ _ _ _
      · exact ⟨⟨hd, Nat.lt_succ_self _⟩, rfl, rfl⟩
      · exact hTemp _ _ _ _ _
    | untilOp =>
      simp only [hkind, List.mem_cons, List.not_mem_nil, or_false] at hLq
      rcases hLq with rfl | rfl | rfl
      · exact hPure _ _ _ _ _ _
      · exact ⟨⟨hd, Nat.lt_succ_self _⟩, rfl, rfl⟩
      · exact hTemp _ _ _ _ _
  have hLayersWF : ∀ ls : List UHATLayer,
      (∀ L ∈ ls, L.WellFormed ∧ L.inDim = d ∧ L.outDim = d) →
      LayersWellFormed d ls ∧ layersOutDim d ls = d := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons L ls ih =>
      intro hls
      obtain ⟨hLwf, hLin, hLout⟩ := hls L List.mem_cons_self
      obtain ⟨hrest, hout⟩ := ih fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
      exact ⟨⟨hLwf, hLin, hLout.symm ▸ hrest⟩, by simp [hLout, hout]⟩
  obtain ⟨hLWF, hLOut⟩ := hLayersWF _ hLayerWF
  refine ⟨hα, hd, by simp [ltlToUHAT, ltlEmb], fun v hv ↦ ?_, hLWF, ?_⟩
  · simp only [ltlToUHAT, ltlEmb, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨_, _, rfl⟩
    simp [ltlToUHAT]
  · simp only [ltlToUHAT, UHAT.outDim_eq_layersOutDim, List.length_map, List.length_range]
    exact hLOut.symm

/-! ### Semantic Equivalence of `ltlToUHAT R` and `R` -/

private abbrev boolRat (b : Bool) : ℚ := if b then 1 else 0

private theorem length_getElem_temporalAttnLayer {d i s r : ℕ} (m : Mask) (τ : TieBreak)
    (xs : List (List ℚ)) {t : ℕ} (ht : t < xs.length) :
    (((temporalAttnLayer d i s r m τ).eval xs)[t]'(by
      rw [UHATLayer.length_eval]; exact ht)).length = d := by
  let A : UHALayer :=
    { inDim := d, outDim := d, query := const0AffineMap d, key := keyNegSlotAffineMap d s,
      outMap := linUpdateOutMap d i (d + r) 1 0 0 0, mask := m, tieBreak := τ }
  have h :
      ((temporalAttnLayer d i s r m τ).eval xs)[t]'(by rw [UHATLayer.length_eval]; exact ht) =
      A.outMap.eval (xs.getD t (List.replicate d 0) ++ A.attnVec xs t) := by
    simp only [temporalAttnLayer, UHATLayer.eval_attn]
    exact UHALayer.eval_getElem A xs ht
  rw [h, AffineMap.length_eval_eq_min]; simp [A, linUpdateOutMap]

private theorem eval_temporalAttnLayer_since {d i s r : ℕ} (hd : 0 < d) (hi : i < d)
    (hs : s < d) (hr : r < d) (wNat : List ℕ) (α β : LTLFormula ℕ)
    (xs : List (List ℚ)) (hlen : xs.length = wNat.length) (hdim : ∀ v ∈ xs, v.length = d)
    (hβ : ∀ t : Fin wNat.length,
      (xs[t.val]'(hlen.symm ▸ t.isLt))[r]'(by rw [hdim _ (List.getElem_mem _)]; exact hr) =
        boolRat (β.eval wNat t))
    (hscr : ∀ t : Fin wNat.length,
      (xs[t.val]'(hlen.symm ▸ t.isLt))[s]'(by rw [hdim _ (List.getElem_mem _)]; exact hs) =
        max 0 (boolRat (α.eval wNat t) - boolRat (β.eval wNat t))) :
    let ys := (temporalAttnLayer d i s r .strictFuture .rightmost).eval xs
    ys.length = wNat.length ∧
    (∀ v ∈ ys, v.length = d) ∧
    ∀ t : Fin wNat.length,
      (ys[t.val]'(by rw [UHATLayer.length_eval, hlen]; exact t.isLt))[i]'(by
          rw [length_getElem_temporalAttnLayer .strictFuture .rightmost xs (hlen.symm ▸ t.isLt)]
          exact hi) =
        boolRat ((α.since β).eval wNat t) ∧
      ∀ (k : ℕ) (hk : k < d), k ≠ i →
        (ys[t.val]'(by rw [UHATLayer.length_eval, hlen]; exact t.isLt))[k]'(by
            rw [length_getElem_temporalAttnLayer .strictFuture .rightmost xs (hlen.symm ▸ t.isLt)]
            exact hk) =
          (xs[t.val]'(hlen.symm ▸ t.isLt))[k]'(by rw [hdim _ (List.getElem_mem _)]; exact hk) := by
  let A : UHALayer :=
    { inDim := d, outDim := d, query := const0AffineMap d, key := keyNegSlotAffineMap d s,
      outMap := linUpdateOutMap d i (d + r) 1 0 0 0, mask := .strictFuture, tieBreak := .rightmost }
  intro ys
  have hys_len : ys.length = wNat.length := (UHATLayer.length_eval _ _).trans hlen
  have hscore_eq : ∀ (t j : Fin wNat.length),
      A.score (xs.getD t.val (List.replicate d 0)) (xs.getD j.val (List.replicate d 0)) =
        if α.eval wNat j = true ∧ β.eval wNat j = false then 0 else 1 := by
    intro t j
    have hj_lt : j.val < xs.length := hlen.symm ▸ j.isLt
    rw [getD_eq_getElem _ _ hj_lt]
    have hsc := score_temporalAttnLayer (i := i) (r := r) hd hs .strictFuture .rightmost
      (xs.getD t.val (List.replicate d 0)) (xs[j.val]'hj_lt) (hdim _ (List.getElem_mem hj_lt))
    change A.score _ _ = _
    rw [hsc, hscr j]
    cases h1 : α.eval wNat j <;> cases h2 : β.eval wNat j <;> norm_num [boolRat]
  have hattn_len : ∀ t : Fin wNat.length, (A.attnVec xs t.val).length = d := by
    intro t
    cases hsel : A.selectIndex xs t.val with
    | none => simp [UHALayer.attnVec_of_selectIndex_none hsel, A]
    | some j =>
      rw [UHALayer.attnVec_of_selectIndex_some hsel]
      have hj := ((UHALayer.selectIndex_eq_some_iff A xs t.val j).mp hsel).1
      rw [getD_eq_getElem _ _ hj]; exact hdim _ (List.getElem_mem hj)
  have hstep : ∀ t : Fin wNat.length,
      (ys[t.val]'(hys_len.symm ▸ t.isLt)).length = d ∧
      (ys[t.val]'(hys_len.symm ▸ t.isLt))[i]'(by
          rw [length_getElem_temporalAttnLayer .strictFuture .rightmost xs (hlen.symm ▸ t.isLt)]
          exact hi) =
        boolRat ((α.since β).eval wNat t) ∧
      ∀ (k : ℕ) (hk : k < d), k ≠ i →
        (ys[t.val]'(hys_len.symm ▸ t.isLt))[k]'(by
            rw [length_getElem_temporalAttnLayer .strictFuture .rightmost xs (hlen.symm ▸ t.isLt)]
            exact hk) =
          (xs[t.val]'(hlen.symm ▸ t.isLt))[k]'(by rw [hdim _ (List.getElem_mem _)]; exact hk) := by
    intro t
    have ht_lt : t.val < xs.length := hlen.symm ▸ t.isLt
    have hxt_dim : (xs[t.val]'ht_lt).length = d := hdim _ (List.getElem_mem ht_lt)
    have hyt_eq : ys[t.val]'(hys_len.symm ▸ t.isLt) =
        (linUpdateOutMap d i (d + r) 1 0 0 0).eval ((xs[t.val]'ht_lt) ++ A.attnVec xs t.val) := by
      simp only [ys, temporalAttnLayer, UHATLayer.eval_attn]
      rw [UHALayer.eval_getElem _ _ ht_lt, getD_eq_getElem _ _ ht_lt]
    have hev := eval_linUpdateOutMap hi (by omega : d + r < 2 * d) (by omega : 0 < 2 * d)
      1 0 0 (xs[t.val]'ht_lt) (A.attnVec xs t.val) hxt_dim (hattn_len t)
    refine ⟨by rw [hyt_eq]; exact hev.1, ?_, fun k hk hki ↦ ?_⟩
    · simp only [hyt_eq, hev.2.1, one_mul, zero_mul, add_zero]
      rw [List.getElem_append_right (by rw [hxt_dim]; omega)]
      simp only [hxt_dim, Nat.add_sub_cancel_left]
      cases hsel : A.selectIndex xs t.val with
      | none =>
        have hno : ∀ j : Fin wNat.length, ¬(j.val < t.val) := by
          intro j hjt
          have hfalse :=
            (UHALayer.selectIndex_eq_none_iff A xs t.val).mp hsel j.val (hlen.symm ▸ j.isLt)
          simp [A, hjt] at hfalse
        have hs_false : (α.since β).eval wNat t = false := by
          rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_since_eq_true]
          rintro ⟨j, hjt, _⟩; exact hno j hjt
        simp [UHALayer.attnVec_of_selectIndex_none hsel, A, hs_false, boolRat]
      | some jv =>
        obtain ⟨hjv_lt, hmask, hmax, _, htieR⟩ :=
          (UHALayer.selectIndex_eq_some_iff A xs t.val jv).mp hsel
        have hjt : jv < t.val := by simpa [A] using hmask
        let jStar : Fin wNat.length := ⟨jv, hlen ▸ hjv_lt⟩
        have hattn_eq : A.attnVec xs t.val = xs[jv]'hjv_lt := by
          rw [UHALayer.attnVec_of_selectIndex_some hsel]; exact getD_eq_getElem _ _ hjv_lt
        have hval_eq : (A.attnVec xs t.val)[r]'(by rw [hattn_len t]; exact hr) =
            boolRat (β.eval wNat jStar) := by
          have h1 := hβ jStar
          simpa only [hattn_eq, jStar] using h1
        rw [hval_eq]
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [LTLFormula.eval_since_eq_true]
        constructor
        · intro hβStar
          refine ⟨jStar, hjt, hβStar, fun k hjk hkt ↦ ?_⟩
          have hscStar : A.score (xs.getD t.val (List.replicate d 0))
              (xs.getD jStar.val (List.replicate d 0)) = 1 := by
            rw [hscore_eq t jStar]; simp [hβStar]
          cases hαk : α.eval wNat k with
          | true => rfl
          | false =>
            have hle := htieR rfl k.val (hlen.symm ▸ k.isLt)
              (by simpa [A] using hkt)
              (by change A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD k.val (List.replicate d 0)) =
                    A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD jStar.val (List.replicate d 0))
                  rw [hscStar, hscore_eq t k]; simp [hαk])
            dsimp only [jStar] at hjk
            omega
        · rintro ⟨j, hjt', hβj, hmid⟩
          have hscj : A.score (xs.getD t.val (List.replicate d 0))
              (xs.getD j.val (List.replicate d 0)) = 1 := by
            rw [hscore_eq t j]; simp [hβj]
          have hge := hmax j.val (hlen.symm ▸ j.isLt) (by simpa [A] using hjt')
          rw [hscj, hscore_eq t jStar] at hge
          have hnot : ¬(α.eval wNat jStar = true ∧ β.eval wNat jStar = false) := by
            intro hc; norm_num [hc] at hge
          have hj_le : j.val ≤ jStar.val :=
            htieR rfl j.val (hlen.symm ▸ j.isLt) (by simpa [A] using hjt')
              (by change A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD j.val (List.replicate d 0)) =
                    A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD jStar.val (List.replicate d 0))
                  rw [hscj, hscore_eq t jStar]; simp [hnot])
          by_cases heq : j.val = jStar.val
          · have : j = jStar := Fin.ext heq
            rwa [← this]
          · have hαStar : α.eval wNat jStar = true := hmid jStar (by omega) hjt
            cases hb : β.eval wNat jStar
            · exact absurd ⟨hαStar, hb⟩ hnot
            · rfl
    · simp only [hyt_eq, hev.2.2 k hk hki]
  refine ⟨hys_len, fun v hv ↦ ?_, fun t ↦ ⟨(hstep t).2.1, (hstep t).2.2⟩⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact (hstep ⟨t, hys_len ▸ ht⟩).1

private theorem eval_temporalAttnLayer_until {d i s r : ℕ} (hd : 0 < d) (hi : i < d)
    (hs : s < d) (hr : r < d) (wNat : List ℕ) (α β : LTLFormula ℕ)
    (xs : List (List ℚ)) (hlen : xs.length = wNat.length) (hdim : ∀ v ∈ xs, v.length = d)
    (hβ : ∀ t : Fin wNat.length,
      (xs[t.val]'(hlen.symm ▸ t.isLt))[r]'(by rw [hdim _ (List.getElem_mem _)]; exact hr) =
        boolRat (β.eval wNat t))
    (hscr : ∀ t : Fin wNat.length,
      (xs[t.val]'(hlen.symm ▸ t.isLt))[s]'(by rw [hdim _ (List.getElem_mem _)]; exact hs) =
        max 0 (boolRat (α.eval wNat t) - boolRat (β.eval wNat t))) :
    let ys := (temporalAttnLayer d i s r .strictPast .leftmost).eval xs
    ys.length = wNat.length ∧
    (∀ v ∈ ys, v.length = d) ∧
    ∀ t : Fin wNat.length,
      (ys[t.val]'(by rw [UHATLayer.length_eval, hlen]; exact t.isLt))[i]'(by
          rw [length_getElem_temporalAttnLayer .strictPast .leftmost xs (hlen.symm ▸ t.isLt)]
          exact hi) =
        boolRat ((α.untilOp β).eval wNat t) ∧
      ∀ (k : ℕ) (hk : k < d), k ≠ i →
        (ys[t.val]'(by rw [UHATLayer.length_eval, hlen]; exact t.isLt))[k]'(by
            rw [length_getElem_temporalAttnLayer .strictPast .leftmost xs (hlen.symm ▸ t.isLt)]
            exact hk) =
          (xs[t.val]'(hlen.symm ▸ t.isLt))[k]'(by rw [hdim _ (List.getElem_mem _)]; exact hk) := by
  let A : UHALayer :=
    { inDim := d, outDim := d, query := const0AffineMap d, key := keyNegSlotAffineMap d s,
      outMap := linUpdateOutMap d i (d + r) 1 0 0 0, mask := .strictPast, tieBreak := .leftmost }
  intro ys
  have hys_len : ys.length = wNat.length := (UHATLayer.length_eval _ _).trans hlen
  have hscore_eq : ∀ (t j : Fin wNat.length),
      A.score (xs.getD t.val (List.replicate d 0)) (xs.getD j.val (List.replicate d 0)) =
        if α.eval wNat j = true ∧ β.eval wNat j = false then 0 else 1 := by
    intro t j
    have hj_lt : j.val < xs.length := hlen.symm ▸ j.isLt
    rw [getD_eq_getElem _ _ hj_lt]
    have hsc := score_temporalAttnLayer (i := i) (r := r) hd hs .strictPast .leftmost
      (xs.getD t.val (List.replicate d 0)) (xs[j.val]'hj_lt) (hdim _ (List.getElem_mem hj_lt))
    change A.score _ _ = _
    rw [hsc, hscr j]
    cases h1 : α.eval wNat j <;> cases h2 : β.eval wNat j <;> norm_num [boolRat]
  have hattn_len : ∀ t : Fin wNat.length, (A.attnVec xs t.val).length = d := by
    intro t
    cases hsel : A.selectIndex xs t.val with
    | none => simp [UHALayer.attnVec_of_selectIndex_none hsel, A]
    | some j =>
      rw [UHALayer.attnVec_of_selectIndex_some hsel]
      have hj := ((UHALayer.selectIndex_eq_some_iff A xs t.val j).mp hsel).1
      rw [getD_eq_getElem _ _ hj]; exact hdim _ (List.getElem_mem hj)
  have hstep : ∀ t : Fin wNat.length,
      (ys[t.val]'(hys_len.symm ▸ t.isLt)).length = d ∧
      (ys[t.val]'(hys_len.symm ▸ t.isLt))[i]'(by
          rw [length_getElem_temporalAttnLayer .strictPast .leftmost xs (hlen.symm ▸ t.isLt)]
          exact hi) =
        boolRat ((α.untilOp β).eval wNat t) ∧
      ∀ (k : ℕ) (hk : k < d), k ≠ i →
        (ys[t.val]'(hys_len.symm ▸ t.isLt))[k]'(by
            rw [length_getElem_temporalAttnLayer .strictPast .leftmost xs (hlen.symm ▸ t.isLt)]
            exact hk) =
          (xs[t.val]'(hlen.symm ▸ t.isLt))[k]'(by rw [hdim _ (List.getElem_mem _)]; exact hk) := by
    intro t
    have ht_lt : t.val < xs.length := hlen.symm ▸ t.isLt
    have hxt_dim : (xs[t.val]'ht_lt).length = d := hdim _ (List.getElem_mem ht_lt)
    have hyt_eq : ys[t.val]'(hys_len.symm ▸ t.isLt) =
        (linUpdateOutMap d i (d + r) 1 0 0 0).eval ((xs[t.val]'ht_lt) ++ A.attnVec xs t.val) := by
      simp only [ys, temporalAttnLayer, UHATLayer.eval_attn]
      rw [UHALayer.eval_getElem _ _ ht_lt, getD_eq_getElem _ _ ht_lt]
    have hev := eval_linUpdateOutMap hi (by omega : d + r < 2 * d) (by omega : 0 < 2 * d)
      1 0 0 (xs[t.val]'ht_lt) (A.attnVec xs t.val) hxt_dim (hattn_len t)
    refine ⟨by rw [hyt_eq]; exact hev.1, ?_, fun k hk hki ↦ ?_⟩
    · simp only [hyt_eq, hev.2.1, one_mul, zero_mul, add_zero]
      rw [List.getElem_append_right (by rw [hxt_dim]; omega)]
      simp only [hxt_dim, Nat.add_sub_cancel_left]
      cases hsel : A.selectIndex xs t.val with
      | none =>
        have hno : ∀ j : Fin wNat.length, ¬(t.val < j.val) := by
          intro j htj
          have hfalse :=
            (UHALayer.selectIndex_eq_none_iff A xs t.val).mp hsel j.val (hlen.symm ▸ j.isLt)
          simp [A, htj] at hfalse
        have hu_false : (α.untilOp β).eval wNat t = false := by
          rw [Bool.eq_false_iff, ne_eq, LTLFormula.eval_untilOp_eq_true]
          rintro ⟨j, htj, _⟩; exact hno j htj
        simp [UHALayer.attnVec_of_selectIndex_none hsel, A, hu_false, boolRat]
      | some jv =>
        obtain ⟨hjv_lt, hmask, hmax, htieL, _⟩ :=
          (UHALayer.selectIndex_eq_some_iff A xs t.val jv).mp hsel
        have htj : t.val < jv := by simpa [A] using hmask
        let jStar : Fin wNat.length := ⟨jv, hlen ▸ hjv_lt⟩
        have hattn_eq : A.attnVec xs t.val = xs[jv]'hjv_lt := by
          rw [UHALayer.attnVec_of_selectIndex_some hsel]; exact getD_eq_getElem _ _ hjv_lt
        have hval_eq : (A.attnVec xs t.val)[r]'(by rw [hattn_len t]; exact hr) =
            boolRat (β.eval wNat jStar) := by
          have h1 := hβ jStar
          simpa only [hattn_eq, jStar] using h1
        rw [hval_eq]
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [LTLFormula.eval_untilOp_eq_true]
        constructor
        · intro hβStar
          refine ⟨jStar, htj, hβStar, fun k htk hkj ↦ ?_⟩
          have hscStar : A.score (xs.getD t.val (List.replicate d 0))
              (xs.getD jStar.val (List.replicate d 0)) = 1 := by
            rw [hscore_eq t jStar]; simp [hβStar]
          cases hαk : α.eval wNat k with
          | true => rfl
          | false =>
            have hle := htieL rfl k.val (hlen.symm ▸ k.isLt)
              (by simpa [A] using htk)
              (by change A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD k.val (List.replicate d 0)) =
                    A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD jStar.val (List.replicate d 0))
                  rw [hscStar, hscore_eq t k]; simp [hαk])
            dsimp only [jStar] at hkj
            omega
        · rintro ⟨j, htj', hβj, hmid⟩
          have hscj : A.score (xs.getD t.val (List.replicate d 0))
              (xs.getD j.val (List.replicate d 0)) = 1 := by
            rw [hscore_eq t j]; simp [hβj]
          have hge := hmax j.val (hlen.symm ▸ j.isLt) (by simpa [A] using htj')
          rw [hscj, hscore_eq t jStar] at hge
          have hnot : ¬(α.eval wNat jStar = true ∧ β.eval wNat jStar = false) := by
            intro hc; norm_num [hc] at hge
          have hj_ge : jStar.val ≤ j.val :=
            htieL rfl j.val (hlen.symm ▸ j.isLt) (by simpa [A] using htj')
              (by change A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD j.val (List.replicate d 0)) =
                    A.score (xs.getD t.val (List.replicate d 0))
                    (xs.getD jStar.val (List.replicate d 0))
                  rw [hscj, hscore_eq t jStar]; simp [hnot])
          by_cases heq : jStar.val = j.val
          · have : j = jStar := Fin.ext heq.symm
            rwa [← this]
          · have hαStar : α.eval wNat jStar = true := hmid jStar htj (by omega)
            cases hb : β.eval wNat jStar
            · exact absurd ⟨hαStar, hb⟩ hnot
            · rfl
    · simp only [hyt_eq, hev.2.2 k hk hki]
  refine ⟨hys_len, fun v hv ↦ ?_, fun t ↦ ⟨(hstep t).2.1, (hstep t).2.2⟩⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact (hstep ⟨t, hys_len ▸ ht⟩).1

/-- Exact language equivalence for **Proposition 15 (`lem:ltl-uhat`)**: for every `R`,
`ltlToUHAT R` recognizes the exact same language as `R`. -/
theorem language_ltlToUHAT (R : LTLRecognizer) (w : List (Fin R.alphSize)) :
    w ∈ R.language ↔ w.map (Fin.cast (ltlToUHAT_alphSize R).symm) ∈ (ltlToUHAT R).language := by
  set toks := R.formula.tokens
  set m := R.formula.nodeCount
  set d := m + 1
  have hm : toks.length = m := LTLFormula.length_tokens R.formula
  have hd : 0 < d := Nat.succ_pos m
  have hrev_len : toks.zipIdx.reverse.length = m := by simp [hm]
  have hrev_get : ∀ (k : ℕ) (hk : k < m),
      (toks.zipIdx.reverse)[k]'(by rw [hrev_len]; exact hk) =
        (toks[m - 1 - k]'(by rw [hm]; omega), m - 1 - k) := fun k hk ↦ by
    rw [List.getElem_reverse]
    simp only [List.length_zipIdx, hm, List.getElem_zipIdx, zero_add]
  let wNat : List ℕ := w.map Fin.val
  have hwNat_len : wNat.length = w.length := List.length_map _
  let xs0 : List (List ℚ) :=
    w.map fun a ↦ (ltlToUHAT R).emb.getD a.val (List.replicate (ltlToUHAT R).embDim 0)
  have hxs0_len : xs0.length = w.length := List.length_map _
  have hxs0_dim : ∀ v ∈ xs0, v.length = d := by
    intro v hv
    simp only [xs0, List.mem_map] at hv
    rcases hv with ⟨a, _, rfl⟩
    rw [getD_eq_getElem _ _ (by simp [ltlToUHAT, ltlEmb, a.isLt])]
    simp [ltlToUHAT, ltlEmb, d, m, LTLFormula.length_tokens]
  let isAtomLike (i : ℕ) (hi : i < m) : Prop :=
    R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) = .top ∨
    R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) = .bot ∨
    ∃ a : ℕ, R.formula.subformulas[i]'(by rw [LTLFormula.length_subformulas]; exact hi) = .atom a
  have hxs0_atom : ∀ (t : Fin w.length) (i : ℕ) (hi : i < m), isAtomLike i hi →
      (xs0[t.val]'(hxs0_len.symm ▸ t.isLt))[i]'(by
          rw [hxs0_dim _ (List.getElem_mem _)]; omega) =
        boolRat ((R.formula.subformulas[i]'(by
          rw [LTLFormula.length_subformulas]; exact hi)).eval wNat (t.cast hwNat_len.symm)) := by
    intro t i hi hbase
    have haLt : (w[t.val]'t.isLt).val < R.alphSize := (w[t.val]'t.isLt).isLt
    have hch := subformulas_tok_and_children R.formula i hi
    have hxt_eq : xs0[t.val]'(hxs0_len.symm ▸ t.isLt) =
        (ltlToUHAT R).emb[(w[t.val]'t.isLt).val]'(by simp [ltlToUHAT, ltlEmb, haLt]) := by
      simp only [xs0, List.getElem_map]
      exact getD_eq_getElem _ _ (by simp [ltlToUHAT, ltlEmb, haLt])
    simp only [hxt_eq, ltlToUHAT, ltlEmb, List.getElem_map, List.getElem_range]
    rw [getD_eq_getElem R.formula.tokens (.bot, 0) (by rw [LTLFormula.length_tokens]; exact hi)]
    rcases hbase with hψ | hψ | ⟨a, hψ⟩
    · rw [hψ] at hch ⊢; simp [hch, LTLFormula.eval_top, boolRat]
    · rw [hψ] at hch ⊢; simp [hch, LTLFormula.eval_bot, boolRat]
    · rw [hψ] at hch ⊢
      simp only [hch, LTLFormula.eval_atom, boolRat, wNat, Fin.getElem_fin, List.getElem_map]
      have hmin :
          ((w[t.val]'t.isLt).val = min (R.alphSize + 1) a) ↔ ((w[t.val]'t.isLt).val = a) := by
        omega
      by_cases hEq : (w[t.val]'t.isLt).val = a
      · have hminEq : min (R.alphSize + 1) a = a := by omega
        simp only [Fin.val_cast, hEq, hminEq, decide_true, ↓reduceIte]
      · simp only [mt hmin.mp hEq, Fin.val_cast, hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hInv : ∀ (k : ℕ) (hk : k ≤ m),
      let xs := ((toks.zipIdx.reverse.take k).flatMap (ltlTokenLayers toks)).foldl
        (fun acc L ↦ L.eval acc) xs0
      xs.length = w.length ∧ (∀ v ∈ xs, v.length = d) ∧
        ∀ (t : Fin w.length) (i : ℕ) (hi : i < m),
          (m - k ≤ i ∨ isAtomLike i hi) →
          (xs.getD t.val []).getD i 0 =
            boolRat ((R.formula.subformulas[i]'(by
              rw [LTLFormula.length_subformulas]; exact hi)).eval wNat
                (t.cast hwNat_len.symm)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hxs0_len, hxs0_dim, fun t i hi hcond ↦ ?_⟩
      rcases hcond with hge | hat
      · omega
      · rw [List.take_zero, List.flatMap_nil, List.foldl_nil,
          getD_eq_getElem _ [] (hxs0_len.symm ▸ t.isLt),
          getD_eq_getElem _ (0 : ℚ) (by rw [hxs0_dim _ (List.getElem_mem _)]; omega)]
        exact hxs0_atom t i hi hat
    | succ k ih =>
      intro hk
      obtain ⟨hlen, hdim, hval⟩ := ih (by omega)
      have hlt : k < toks.zipIdx.reverse.length := by rw [hrev_len]; omega
      dsimp only
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.foldl_append, hrev_get k (by omega)]
      revert hlen hdim hval
      generalize ((toks.zipIdx.reverse.take k).flatMap (ltlTokenLayers toks)).foldl
        (fun acc L ↦ L.eval acc) xs0 = xs
      intro hlen hdim hval
      set idx := m - 1 - k
      have hidx : idx < m := by omega
      have hidx_d : idx < d := by omega
      have hch := subformulas_tok_and_children R.formula idx hidx
      cases hψ : R.formula.subformulas[idx]'(by rw [LTLFormula.length_subformulas]; exact hidx) with
      | top | bot | atom a =>
        have hL0 : ltlTokenLayers toks (toks[idx]'(by rw [hm]; omega), idx) = [] := by
          rw [hψ] at hch; dsimp only at hch; unfold ltlTokenLayers; simp [toks, hch]
        rw [hL0, List.foldl_nil]
        refine ⟨hlen, hdim, fun t i hi hcond ↦ ?_⟩
        by_cases heq : i = idx
        · subst heq
          refine hval t idx hidx (Or.inr ?_)
          simp only [isAtomLike, hψ]; tauto
        · exact hval t i hi (hcond.imp (fun h ↦ by omega) id)
      | neg α =>
        rw [hψ] at hch; dsimp only at hch; obtain ⟨htok, h1, hα_eq⟩ := hch
        have hL1 : ltlTokenLayers toks (toks[idx]'(by rw [hm]; omega), idx) =
            [pureMapLayer d idx (idx + 1) (-1) 0 0 1] := by
          unfold ltlTokenLayers; simp [toks, d, hm, htok]
        rw [hL1, List.foldl_cons, List.foldl_nil]
        have hstep := eval_pureMapLayer hidx_d (by omega : idx + 1 < d) hd (-1) 0 1 xs hdim
        refine ⟨hstep.1.trans hlen, hstep.2.1, fun t i hi hcond ↦ ?_⟩
        have ht := hstep.2.2 t.val (hlen.symm ▸ t.isLt)
        by_cases heq : i = idx
        · subst heq
          rw [ht.1]
          have hL := hval t (idx + 1) h1 (Or.inl (by omega))
          rw [hα_eq] at hL; rw [hL, hψ, LTLFormula.eval_neg]
          cases α.eval wNat (t.cast hwNat_len.symm) <;> norm_num [boolRat]
        · rw [ht.2 i (by omega) heq]
          exact hval t i hi (hcond.imp (fun h ↦ by omega) id)
      | and α β =>
        rw [hψ] at hch; dsimp only at hch; obtain ⟨htok, h1, hα_eq, hr, hβ_eq⟩ := hch
        have hL2 : ltlTokenLayers toks (toks[idx]'(by rw [hm]; omega), idx) =
            [pureMapLayer d idx (idx + 1) 1 (subEnd R.formula.tokens (idx + 1)) 1 (-1),
              .relu d idx] := by
          unfold ltlTokenLayers; simp [toks, d, hm, htok]
        rw [hL2, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        have hrm : subEnd R.formula.tokens (idx + 1) < d := by omega
        have hr_gt : m - k ≤ subEnd R.formula.tokens (idx + 1) := by
          rw [subEnd_eq_add_nodeCount R.formula (idx + 1) h1]
          have := (R.formula.subformulas[idx + 1]'(by
            rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos; omega
        have hs1 := eval_pureMapLayer hidx_d (by omega : idx + 1 < d) hrm 1 1 (-1) xs hdim
        dsimp only at hs1
        generalize (pureMapLayer d idx (idx + 1) 1
          (subEnd R.formula.tokens (idx + 1)) 1 (-1)).eval xs = xs1 at hs1 ⊢
        have hs2 := eval_reluLayer hidx_d xs1 hs1.2.1
        dsimp only at hs2
        refine ⟨hs2.1.trans (hs1.1.trans hlen), hs2.2.1, fun t i hi hcond ↦ ?_⟩
        have ht1 := hs1.2.2 t.val (hlen.symm ▸ t.isLt)
        have ht2 := hs2.2.2 t.val (hs1.1.symm ▸ hlen.symm ▸ t.isLt)
        by_cases heq : i = idx
        · subst heq
          rw [ht2.1, ht1.1]
          have hL := hval t (idx + 1) h1 (Or.inl (by omega)); rw [hα_eq] at hL
          have hR := hval t (subEnd R.formula.tokens (idx + 1)) hr (Or.inl hr_gt); rw [hβ_eq] at hR
          rw [hL, hR, hψ, LTLFormula.eval_and]
          cases α.eval wNat (t.cast hwNat_len.symm) <;>
            cases β.eval wNat (t.cast hwNat_len.symm) <;> norm_num [boolRat]
        · rw [ht2.2 i (by omega) heq, ht1.2 i (by omega) heq]
          exact hval t i hi (hcond.imp (fun h ↦ by omega) id)
      | or α β =>
        rw [hψ] at hch; dsimp only at hch; obtain ⟨htok, h1, hα_eq, hr, hβ_eq⟩ := hch
        have hL3 : ltlTokenLayers toks (toks[idx]'(by rw [hm]; omega), idx) =
            [pureMapLayer d idx (idx + 1) (-1) (subEnd R.formula.tokens (idx + 1)) (-1) 1,
              .relu d idx, pureMapLayer d idx idx (-1) 0 0 1] := by
          unfold ltlTokenLayers; simp [toks, d, hm, htok]
        rw [hL3, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        have hrm : subEnd R.formula.tokens (idx + 1) < d := by omega
        have hr_gt : m - k ≤ subEnd R.formula.tokens (idx + 1) := by
          rw [subEnd_eq_add_nodeCount R.formula (idx + 1) h1]
          have := (R.formula.subformulas[idx + 1]'(by
            rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos; omega
        have hs1 := eval_pureMapLayer hidx_d (by omega : idx + 1 < d) hrm (-1) (-1) 1 xs hdim
        dsimp only at hs1
        generalize (pureMapLayer d idx (idx + 1) (-1)
          (subEnd R.formula.tokens (idx + 1)) (-1) 1).eval xs = xs1 at hs1 ⊢
        have hs2 := eval_reluLayer hidx_d xs1 hs1.2.1
        dsimp only at hs2
        generalize (UHATLayer.relu d idx).eval xs1 = xs2 at hs2 ⊢
        have hs3 := eval_pureMapLayer hidx_d hidx_d hd (-1) 0 1 xs2 hs2.2.1
        dsimp only at hs3
        refine ⟨hs3.1.trans (hs2.1.trans (hs1.1.trans hlen)), hs3.2.1, fun t i hi hcond ↦ ?_⟩
        have ht1 := hs1.2.2 t.val (hlen.symm ▸ t.isLt)
        have ht2 := hs2.2.2 t.val (hs1.1.symm ▸ hlen.symm ▸ t.isLt)
        have ht3 := hs3.2.2 t.val (hs2.1.symm ▸ hs1.1.symm ▸ hlen.symm ▸ t.isLt)
        by_cases heq : i = idx
        · subst heq
          rw [ht3.1, ht2.1, ht1.1]
          have hL := hval t (idx + 1) h1 (Or.inl (by omega)); rw [hα_eq] at hL
          have hR := hval t (subEnd R.formula.tokens (idx + 1)) hr (Or.inl hr_gt); rw [hβ_eq] at hR
          rw [hL, hR, hψ, LTLFormula.eval_or]
          cases α.eval wNat (t.cast hwNat_len.symm) <;>
            cases β.eval wNat (t.cast hwNat_len.symm) <;> norm_num [boolRat]
        · rw [ht3.2 i (by omega) heq, ht2.2 i (by omega) heq, ht1.2 i (by omega) heq]
          exact hval t i hi (hcond.imp (fun h ↦ by omega) id)
      | since α β =>
        rw [hψ] at hch; dsimp only at hch; obtain ⟨htok, h1, hα_eq, hr, hβ_eq⟩ := hch
        let rIdx := subEnd R.formula.tokens (idx + 1)
        have hLs : ltlTokenLayers toks (toks[idx]'(by rw [hm]; omega), idx) =
            [pureMapLayer d m (idx + 1) 1 rIdx (-1) 0, .relu d m,
              temporalAttnLayer d idx m rIdx .strictFuture .rightmost] := by
          unfold ltlTokenLayers; simp [toks, d, hm, htok, rIdx]
        rw [hLs, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        have hmd : m < d := Nat.lt_succ_self m
        have hrm : rIdx < d := by omega
        have hr_gt : m - k ≤ rIdx := by
          change m - k ≤ subEnd R.formula.tokens (idx + 1)
          rw [subEnd_eq_add_nodeCount R.formula (idx + 1) h1]
          have := (R.formula.subformulas[idx + 1]'(by
            rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos; omega
        have hs1 := eval_pureMapLayer hmd (by omega : idx + 1 < d) hrm 1 (-1) 0 xs hdim
        dsimp only at hs1
        generalize (pureMapLayer d m (idx + 1) 1 rIdx (-1) 0).eval xs = xs1 at hs1 ⊢
        have hs2 := eval_reluLayer hmd xs1 hs1.2.1
        dsimp only at hs2
        generalize (UHATLayer.relu d m).eval xs1 = xs2 at hs2 ⊢
        have hs2_len : xs2.length = wNat.length :=
          hs2.1.trans (hs1.1.trans (hlen.trans hwNat_len.symm))
        have hs3 := eval_temporalAttnLayer_since hd hidx_d hmd hrm wNat α β xs2 hs2_len hs2.2.1
          (fun t ↦ by
            have ht_xs : t.val < xs.length := hlen.symm ▸ hwNat_len ▸ t.isLt
            rw [← getD_eq_getElem _ (0 : ℚ), ← getD_eq_getElem _ []]
            rw [(hs2.2.2 t.val (hs1.1.symm ▸ ht_xs)).2 rIdx hrm (by omega),
              (hs1.2.2 t.val ht_xs).2 rIdx hrm (by omega)]
            have hR := hval (t.cast hwNat_len) rIdx hr (Or.inl hr_gt)
            rw [hβ_eq] at hR; simpa using hR)
          (fun t ↦ by
            have ht_xs : t.val < xs.length := hlen.symm ▸ hwNat_len ▸ t.isLt
            rw [← getD_eq_getElem _ (0 : ℚ), ← getD_eq_getElem _ []]
            rw [(hs2.2.2 t.val (hs1.1.symm ▸ ht_xs)).1, (hs1.2.2 t.val ht_xs).1]
            have hL := hval (t.cast hwNat_len) (idx + 1) h1 (Or.inl (by omega))
            have hR := hval (t.cast hwNat_len) rIdx hr (Or.inl hr_gt)
            rw [hα_eq] at hL; rw [hβ_eq] at hR
            have hL' : (xs.getD t.val []).getD (idx + 1) 0 = boolRat (α.eval wNat t) := by
              simpa using hL
            have hR' : (xs.getD t.val []).getD rIdx 0 = boolRat (β.eval wNat t) := by
              simpa using hR
            rw [hL', hR']; ring_nf)
        refine ⟨hs3.1.trans hwNat_len, hs3.2.1, fun t i hi hcond ↦ ?_⟩
        rw [getD_eq_getElem _ [] (by rw [hs3.1, hwNat_len]; exact t.isLt),
          getD_eq_getElem _ (0 : ℚ) (by rw [hs3.2.1 _ (List.getElem_mem _)]; omega)]
        have ht3 := hs3.2.2 (t.cast hwNat_len.symm)
        by_cases heq : i = idx
        · subst heq; rw [hψ]; simpa only [Fin.val_cast] using ht3.1
        · have ht3_ne := ht3.2 i (by omega) heq
          simp only [Fin.val_cast] at ht3_ne
          rw [ht3_ne, ← getD_eq_getElem _ (0 : ℚ), ← getD_eq_getElem _ [],
            (hs2.2.2 t.val (hs1.1.symm ▸ hlen.symm ▸ t.isLt)).2 i (by omega) (by omega),
            (hs1.2.2 t.val (hlen.symm ▸ t.isLt)).2 i (by omega) (by omega)]
          exact hval t i hi (hcond.imp (fun h ↦ by omega) id)
      | untilOp α β =>
        rw [hψ] at hch; dsimp only at hch; obtain ⟨htok, h1, hα_eq, hr, hβ_eq⟩ := hch
        let rIdx := subEnd R.formula.tokens (idx + 1)
        have hLu : ltlTokenLayers toks (toks[idx]'(by rw [hm]; omega), idx) =
            [pureMapLayer d m (idx + 1) 1 rIdx (-1) 0, .relu d m,
              temporalAttnLayer d idx m rIdx .strictPast .leftmost] := by
          unfold ltlTokenLayers; simp [toks, d, hm, htok, rIdx]
        rw [hLu, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        have hmd : m < d := Nat.lt_succ_self m
        have hrm : rIdx < d := by omega
        have hr_gt : m - k ≤ rIdx := by
          change m - k ≤ subEnd R.formula.tokens (idx + 1)
          rw [subEnd_eq_add_nodeCount R.formula (idx + 1) h1]
          have := (R.formula.subformulas[idx + 1]'(by
            rw [LTLFormula.length_subformulas]; exact h1)).nodeCount_pos; omega
        have hs1 := eval_pureMapLayer hmd (by omega : idx + 1 < d) hrm 1 (-1) 0 xs hdim
        dsimp only at hs1
        generalize (pureMapLayer d m (idx + 1) 1 rIdx (-1) 0).eval xs = xs1 at hs1 ⊢
        have hs2 := eval_reluLayer hmd xs1 hs1.2.1
        dsimp only at hs2
        generalize (UHATLayer.relu d m).eval xs1 = xs2 at hs2 ⊢
        have hs2_len : xs2.length = wNat.length :=
          hs2.1.trans (hs1.1.trans (hlen.trans hwNat_len.symm))
        have hs3 := eval_temporalAttnLayer_until hd hidx_d hmd hrm wNat α β xs2 hs2_len hs2.2.1
          (fun t ↦ by
            have ht_xs : t.val < xs.length := hlen.symm ▸ hwNat_len ▸ t.isLt
            rw [← getD_eq_getElem _ (0 : ℚ), ← getD_eq_getElem _ []]
            rw [(hs2.2.2 t.val (hs1.1.symm ▸ ht_xs)).2 rIdx hrm (by omega),
              (hs1.2.2 t.val ht_xs).2 rIdx hrm (by omega)]
            have hR := hval (t.cast hwNat_len) rIdx hr (Or.inl hr_gt)
            rw [hβ_eq] at hR; simpa using hR)
          (fun t ↦ by
            have ht_xs : t.val < xs.length := hlen.symm ▸ hwNat_len ▸ t.isLt
            rw [← getD_eq_getElem _ (0 : ℚ), ← getD_eq_getElem _ []]
            rw [(hs2.2.2 t.val (hs1.1.symm ▸ ht_xs)).1, (hs1.2.2 t.val ht_xs).1]
            have hL := hval (t.cast hwNat_len) (idx + 1) h1 (Or.inl (by omega))
            have hR := hval (t.cast hwNat_len) rIdx hr (Or.inl hr_gt)
            rw [hα_eq] at hL; rw [hβ_eq] at hR
            have hL' : (xs.getD t.val []).getD (idx + 1) 0 = boolRat (α.eval wNat t) := by
              simpa using hL
            have hR' : (xs.getD t.val []).getD rIdx 0 = boolRat (β.eval wNat t) := by
              simpa using hR
            rw [hL', hR']; ring_nf)
        refine ⟨hs3.1.trans hwNat_len, hs3.2.1, fun t i hi hcond ↦ ?_⟩
        rw [getD_eq_getElem _ [] (by rw [hs3.1, hwNat_len]; exact t.isLt),
          getD_eq_getElem _ (0 : ℚ) (by rw [hs3.2.1 _ (List.getElem_mem _)]; omega)]
        have ht3 := hs3.2.2 (t.cast hwNat_len.symm)
        by_cases heq : i = idx
        · subst heq; rw [hψ]; simpa only [Fin.val_cast] using ht3.1
        · have ht3_ne := ht3.2 i (by omega) heq
          simp only [Fin.val_cast] at ht3_ne
          rw [ht3_ne, ← getD_eq_getElem _ (0 : ℚ), ← getD_eq_getElem _ [],
            (hs2.2.2 t.val (hs1.1.symm ▸ hlen.symm ▸ t.isLt)).2 i (by omega) (by omega),
            (hs1.2.2 t.val (hlen.symm ▸ t.isLt)).2 i (by omega) (by omega)]
          exact hval t i hi (hcond.imp (fun h ↦ by omega) id)
  obtain ⟨hlenF, hdimF, hvalF⟩ := hInv m le_rfl
  have htake : toks.zipIdx.reverse.take m = toks.zipIdx.reverse :=
    List.take_of_length_le hrev_len.le
  simp only [htake] at hlenF hdimF hvalF
  have heval_eq : (ltlToUHAT R).eval (w.map (Fin.cast (ltlToUHAT_alphSize R).symm)) =
      (toks.zipIdx.reverse.flatMap (ltlTokenLayers toks)).foldl (fun acc L ↦ L.eval acc) xs0 := by
    rw [UHAT.eval_eq_foldl]
    simp only [ltlToUHAT, xs0, List.map_map, Function.comp_def, toks]
    rfl
  have hDotEq : ∀ (h : 0 < w.length)
      (h' : 0 < (w.map (Fin.cast (ltlToUHAT_alphSize R).symm)).length),
      dotProd (ltlToUHAT R).accept
        (((ltlToUHAT R).eval (w.map (Fin.cast (ltlToUHAT_alphSize R).symm))).getD
          ((ltlToUHAT R).outputPos.index _ h').val []) =
        boolRat (R.formula.eval wNat ((R.outputPos.index w.length h).cast hwNat_len.symm)) := by
    intro h h'
    rw [heval_eq]
    have hidx_eq :
        ((ltlToUHAT R).outputPos.index _ h').val = (R.outputPos.index w.length h).val := by
      rw [show (ltlToUHAT R).outputPos = R.outputPos from rfl]
      cases R.outputPos <;> simp
    rw [hidx_eq, getD_eq_getElem _ [] (by rw [hlenF]; exact (R.outputPos.index w.length h).isLt)]
    have hacc_eq :
        (ltlToUHAT R).accept = (List.range d).map fun k ↦ if k = 0 then (1 : ℚ) else 0 := by
      simp [ltlToUHAT, d, m, LTLFormula.length_tokens]
    rw [hacc_eq, dotProd_range_ite hd (1 : ℚ) _ (hdimF _ (List.getElem_mem _)), one_mul]
    have h0 := hvalF (R.outputPos.index w.length h) 0 R.formula.nodeCount_pos (Or.inl (by omega))
    rw [getD_eq_getElem _ [] (by rw [hlenF]; exact (R.outputPos.index w.length h).isLt),
      getD_eq_getElem _ (0 : ℚ) (by rw [hdimF _ (List.getElem_mem _)]; omega)] at h0
    simpa only [R.formula.head_subformulas] using h0
  change (∃ h : 0 < w.length,
      R.formula.eval wNat ((R.outputPos.index w.length h).cast hwNat_len.symm) = true) ↔
    (∃ h : 0 < (w.map (Fin.cast (ltlToUHAT_alphSize R).symm)).length,
      0 < dotProd (ltlToUHAT R).accept
        (((ltlToUHAT R).eval (w.map (Fin.cast (ltlToUHAT_alphSize R).symm))).getD
          ((ltlToUHAT R).outputPos.index _ h).val []))
  constructor
  · rintro ⟨h, hev⟩
    have h' : 0 < (w.map (Fin.cast (ltlToUHAT_alphSize R).symm)).length := by simpa using h
    refine ⟨h', ?_⟩; rw [hDotEq h h', hev]; norm_num [boolRat]
  · rintro ⟨h', hdot⟩
    have h : 0 < w.length := by simpa using h'
    refine ⟨h, ?_⟩; rw [hDotEq h h'] at hdot
    cases hb : R.formula.eval wNat ((R.outputPos.index w.length h).cast hwNat_len.symm)
    · simp [hb, boolRat] at hdot
    · rfl

/-! ### Polynomial-Time Computability of `ltlToUHAT` -/

private theorem polyTime_mkAffineMap :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List ℚ) × List ℚ) ↦
        ({ inDim := p.1.1, outDim := p.1.2, matrix := p.2.1, bias := p.2.2 } : AffineMap))
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat)) (encList encRat)))
      encAffineMap :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by simp [encAffineMap_apply]

private theorem polyTime_mkUHALayer :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((AffineMap × AffineMap) × (AffineMap × (Mask × TieBreak))) ↦
        ({ inDim := p.1.1, outDim := p.1.2, query := p.2.1.1, key := p.2.1.2,
           outMap := p.2.2.1, mask := p.2.2.2.1, tieBreak := p.2.2.2.2 } : UHALayer))
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encAffineMap encAffineMap)
          (encPair encAffineMap (encPair encMask encTieBreak))))
      encUHALayer :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by simp [encUHALayer_apply]

private theorem polyTime_mkAttnLayer :
    ComputableInPolyTime UHATLayer.attn encUHALayer encUHATLayer :=
  (ComputableInPolyTime.sumInl encUHALayer (encPair encUnary encUnary)).of_enc_eq fun _ ↦ by
    simp

private theorem polyTime_mkReluLayer :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ UHATLayer.relu p.1 p.2)
      (encPair encUnary encUnary) encUHATLayer :=
  (ComputableInPolyTime.sumInr encUHALayer (encPair encUnary encUnary)).of_enc_eq fun _ ↦ by
    simp

private theorem polyTime_zeroAffineMap :
    ComputableInPolyTime zeroAffineMap encUnary encAffineMap := by
  have hd := ComputableInPolyTime.id' (encIn := encUnary)
  have hrng := pt_comp ComputableInPolyTime.range hd fun _ ↦ rfl
  have hrow := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ℕ) (_ : ℕ) ↦ (0 : ℚ)) hrng
    (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))
  have hmat := ComputableInPolyTime.mapWithInput
    (f := fun (d : ℕ) (_ : ℕ) ↦ (List.range d).map fun _ ↦ (0 : ℚ)) hrng
    (pt_comp hrow (ComputableInPolyTime.fst encUnary encUnary) fun _ ↦ rfl)
  exact (pt_comp polyTime_mkAffineMap ((hd.prod hd).prod (hmat.prod hrow)) fun _ ↦ rfl).of_enc_eq
    fun _ ↦ rfl

private theorem polyTime_const0AffineMap :
    ComputableInPolyTime const0AffineMap encUnary encAffineMap := by
  have hd := ComputableInPolyTime.id' (encIn := encUnary)
  have hrng := pt_comp ComputableInPolyTime.range hd fun _ ↦ rfl
  have hrow0 := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ℕ) (_ : ℕ) ↦ (0 : ℚ)) hrng
    (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))
  have hmat := ComputableInPolyTime.mapWithInput
    (f := fun (d : ℕ) (_ : ℕ) ↦ (List.range d).map fun _ ↦ (0 : ℚ)) hrng
    (pt_comp hrow0 (ComputableInPolyTime.fst encUnary encUnary) fun _ ↦ rfl)
  have hbiasCell : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ if p.2 = 0 then (1 : ℚ) else 0) (encPair encUnary encUnary) encRat :=
    (ComputableInPolyTime.ite'
      (pt_eq (ComputableInPolyTime.snd encUnary encUnary)
        (ComputableInPolyTime.const (encOut := encUnary) 0))
      (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))
      (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))).of_enc_eq fun p ↦ by
        congr 1; by_cases h : p.2 = 0 <;> simp [h]
  have hbias := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ℕ) (r : ℕ) ↦ if r = 0 then (1 : ℚ) else 0) hrng hbiasCell
  exact (pt_comp polyTime_mkAffineMap ((hd.prod hd).prod (hmat.prod hbias)) fun _ ↦ rfl).of_enc_eq
    fun _ ↦ rfl

private theorem polyTime_keyNegSlotAffineMap :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ keyNegSlotAffineMap p.1 p.2)
      (encPair encUnary encUnary) encAffineMap := by
  have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encUnary)
  have hd := hp.fst'
  have hrng := pt_comp ComputableInPolyTime.range hd fun _ ↦ rfl
  have hr := ComputableInPolyTime.id' (encIn := encPair (encPair encUnary encUnary) encUnary)
  have hrngR := pt_comp ComputableInPolyTime.range hr.fst'.fst' fun _ ↦ rfl
  have hj := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hcond := pt_and
    (pt_eq hj.fst'.snd' (ComputableInPolyTime.const (encOut := encUnary) 0))
    (pt_eq hj.snd' hj.fst'.fst'.snd')
  have hentry : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ if x.1.2 = 0 ∧ x.2 = x.1.1.2 then (-1 : ℚ) else 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encRat :=
    (ComputableInPolyTime.ite' hcond
      (ComputableInPolyTime.const (encOut := encRat) (-1 : ℚ))
      (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))).of_enc_eq fun x ↦ by
        congr 1
        by_cases h : x.1.2 = 0 ∧ x.2 = x.1.1.2 <;> simp [h]
  have hrow := ComputableInPolyTime.mapWithInput
    (f := fun (x : (ℕ × ℕ) × ℕ) (j : ℕ) ↦ if x.2 = 0 ∧ j = x.1.2 then (-1 : ℚ) else 0)
    hrngR hentry
  have hmat := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ) (r : ℕ) ↦
      (List.range p.1).map fun j ↦ if r = 0 ∧ j = p.2 then (-1 : ℚ) else 0)
    hrng hrow
  have hbiasCell : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ if p.2 = 0 then (1 : ℚ) else 0)
      (encPair (encPair encUnary encUnary) encUnary) encRat :=
    (ComputableInPolyTime.ite'
      (pt_eq (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary)
        (ComputableInPolyTime.const (encOut := encUnary) 0))
      (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))
      (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))).of_enc_eq fun p ↦ by
        congr 1; by_cases h : p.2 = 0 <;> simp [h]
  have hbias := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ℕ × ℕ) (r : ℕ) ↦ if r = 0 then (1 : ℚ) else 0) hrng hbiasCell
  exact (pt_comp polyTime_mkAffineMap ((hd.prod hd).prod (hmat.prod hbias)) fun _ ↦ rfl).of_enc_eq
    fun _ ↦ rfl

private theorem polyTime_linUpdateOutMap (w₁ w₂ b : ℚ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ linUpdateOutMap p.1.1 p.1.2 p.2.1 w₁ p.2.2 w₂ b)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encAffineMap := by
  let encP := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hd := hp.fst'.fst'
  have h2d := pt_comp ComputableInPolyTime.unary_mul
    ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hd) fun _ ↦ rfl
  have hrngD := pt_comp ComputableInPolyTime.range hd fun _ ↦ rfl
  have hr := ComputableInPolyTime.id' (encIn := encPair encP encUnary)
  have hrng2D := pt_comp ComputableInPolyTime.range (pt_comp h2d hr.fst' fun _ ↦ rfl) fun _ ↦ rfl
  have hj := ComputableInPolyTime.id' (encIn := encPair (encPair encP encUnary) encUnary)
  have hr_eq_i := pt_eq hj.fst'.snd' hj.fst'.fst'.fst'.snd'
  have hj_eq_c1 := pt_eq hj.snd' hj.fst'.fst'.snd'.fst'
  have hj_eq_c2 := pt_eq hj.snd' hj.fst'.fst'.snd'.snd'
  have hj_eq_r := pt_eq hj.snd' hj.fst'.snd'
  have hlinCell : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ ↦
        if x.1.2 = x.1.1.1.2 then
          (if x.2 = x.1.1.2.1 then w₁ else 0) + (if x.2 = x.1.1.2.2 then w₂ else 0)
        else if x.2 = x.1.2 then (1 : ℚ) else 0)
      (encPair (encPair encP encUnary) encUnary) encRat := by
    have htbl := ComputableInPolyTime.of_finite
      (encIn := encPair encBool (encPair encBool (encPair encBool encBool))) (encOut := encRat)
      fun t : Bool × Bool × Bool × Bool ↦
        if t.1 then (if t.2.1 then w₁ else 0) + (if t.2.2.1 then w₂ else 0)
        else if t.2.2.2 then (1 : ℚ) else 0
    exact (pt_comp htbl (hr_eq_i.prod (hj_eq_c1.prod (hj_eq_c2.prod hj_eq_r)))
      fun _ ↦ rfl).of_enc_eq fun x ↦ by
        congr 1; by_cases h1 : x.1.2 = x.1.1.1.2 <;> by_cases h2 : x.2 = x.1.1.2.1 <;>
          by_cases h3 : x.2 = x.1.1.2.2 <;> by_cases h4 : x.2 = x.1.2 <;> simp [h1, h2, h3, h4]
  have hrow := ComputableInPolyTime.mapWithInput
    (f := fun (x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (j : ℕ) ↦
      if x.2 = x.1.1.2 then (if j = x.1.2.1 then w₁ else 0) + (if j = x.1.2.2 then w₂ else 0)
      else if j = x.2 then (1 : ℚ) else 0)
    hrng2D hlinCell
  have hmat := ComputableInPolyTime.mapWithInput
    (f := fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (r : ℕ) ↦
      (List.range (2 * p.1.1)).map fun j ↦
        if r = p.1.2 then (if j = p.2.1 then w₁ else 0) + (if j = p.2.2 then w₂ else 0)
        else if j = r then (1 : ℚ) else 0)
    hrngD hrow
  have hbiasCell : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ if x.2 = x.1.1.2 then b else 0)
      (encPair encP encUnary) encRat :=
    (ComputableInPolyTime.ite'
      (pt_eq hr.snd' hr.fst'.fst'.snd')
      (ComputableInPolyTime.const (encOut := encRat) b)
      (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))).of_enc_eq fun x ↦ by
        congr 1; by_cases h : x.2 = x.1.1.2 <;> simp [h]
  have hbias := ComputableInPolyTime.mapWithInput
    (f := fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (r : ℕ) ↦ if r = p.1.2 then b else 0) hrngD hbiasCell
  exact (pt_comp polyTime_mkAffineMap ((h2d.prod hd).prod (hmat.prod hbias)) fun _ ↦ rfl).of_enc_eq
    fun _ ↦ rfl

private theorem polyTime_pureMapLayer (w₁ w₂ b : ℚ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ pureMapLayer p.1.1 p.1.2 p.2.1 w₁ p.2.2 w₂ b)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUHATLayer := by
  let encP := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hd := hp.fst'.fst'
  have hz := pt_comp polyTime_zeroAffineMap hd fun _ ↦ rfl
  have hout := polyTime_linUpdateOutMap w₁ w₂ b
  have huha := pt_comp polyTime_mkUHALayer
    ((hd.prod hd).prod ((hz.prod hz).prod (hout.prod
      ((ComputableInPolyTime.const (encOut := encMask) Mask.none).prod
       (ComputableInPolyTime.const (encOut := encTieBreak) TieBreak.leftmost))))) fun _ ↦ rfl
  exact (pt_comp polyTime_mkAttnLayer huha fun _ ↦ rfl).of_enc_eq fun _ ↦ rfl

private theorem polyTime_temporalAttnLayer (m : Mask) (τ : TieBreak) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ temporalAttnLayer p.1.1 p.1.2 p.2.1 p.2.2 m τ)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUHATLayer := by
  let encP := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hd := hp.fst'.fst'
  have hi := hp.fst'.snd'
  have hs := hp.snd'.fst'
  have hr := hp.snd'.snd'
  have hq := pt_comp polyTime_const0AffineMap hd fun _ ↦ rfl
  have hk := pt_comp polyTime_keyNegSlotAffineMap (hd.prod hs) fun _ ↦ rfl
  have hdr := pt_comp ComputableInPolyTime.unary_add (hd.prod hr) fun _ ↦ rfl
  have hout := pt_comp (polyTime_linUpdateOutMap 1 0 0)
    ((hd.prod hi).prod (hdr.prod (ComputableInPolyTime.const (encOut := encUnary) 0))) fun _ ↦ rfl
  have huha := pt_comp polyTime_mkUHALayer
    ((hd.prod hd).prod ((hq.prod hk).prod (hout.prod
      ((ComputableInPolyTime.const (encOut := encMask) m).prod
       (ComputableInPolyTime.const (encOut := encTieBreak) τ))))) fun _ ↦ rfl
  exact (pt_comp polyTime_mkAttnLayer huha fun _ ↦ rfl).of_enc_eq fun _ ↦ rfl

private theorem polyTime_ltlTokenLayers :
    ComputableInPolyTime
      (fun p : List (LTLFormula.Kind × ℕ) × ((LTLFormula.Kind × ℕ) × ℕ) ↦
        ltlTokenLayers p.1 p.2)
      (encPair (encList encLTLToken) (encPair encLTLToken encUnary)) (encList encUHATLayer) := by
  let encP := encPair (encList encLTLToken) (encPair encLTLToken encUnary)
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hm := pt_comp (ComputableInPolyTime.length_list encLTLToken) hp.fst' fun _ ↦ rfl
  have hd := pt_comp ComputableInPolyTime.unary_add
    (hm.prod (ComputableInPolyTime.const (encOut := encUnary) 1)) fun _ ↦ rfl
  have hi := hp.snd'.snd'
  have hl := pt_comp ComputableInPolyTime.unary_add
    (hi.prod (ComputableInPolyTime.const (encOut := encUnary) 1)) fun _ ↦ rfl
  have hr := pt_comp polyTime_subEnd (hp.fst'.prod hl) fun _ ↦ rfl
  have h0 := ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) 0
  have hkind : ComputableInPolyTime
      (fun p : List (LTLFormula.Kind × ℕ) × ((LTLFormula.Kind × ℕ) × ℕ) ↦ p.2.1.1.toNat)
      encP encUnary :=
    hp.snd'.fst'.fst'.of_enc_eq fun _ ↦ rfl
  have hnil := ComputableInPolyTime.const (encIn := encP) (encOut := encList encUHATLayer)
    ([] : List UHATLayer)
  have hcons := fun {f : _ → UHATLayer} {g : _ → List UHATLayer}
      (hf : ComputableInPolyTime f encP encUHATLayer)
      (hg : ComputableInPolyTime g encP (encList encUHATLayer)) ↦
    pt_comp (ComputableInPolyTime.cons encUHATLayer) (hf.prod hg) fun _ ↦ rfl
  have hneg := hcons (pt_comp (polyTime_pureMapLayer (-1) 0 1)
    ((hd.prod hi).prod (hl.prod h0)) fun _ ↦ rfl) hnil
  have hand := hcons (pt_comp (polyTime_pureMapLayer 1 1 (-1))
    ((hd.prod hi).prod (hl.prod hr)) fun _ ↦ rfl)
    (hcons (pt_comp polyTime_mkReluLayer (hd.prod hi) fun _ ↦ rfl) hnil)
  have hor := hcons (pt_comp (polyTime_pureMapLayer (-1) (-1) 1)
    ((hd.prod hi).prod (hl.prod hr)) fun _ ↦ rfl)
    (hcons (pt_comp polyTime_mkReluLayer (hd.prod hi) fun _ ↦ rfl)
      (hcons (pt_comp (polyTime_pureMapLayer (-1) 0 1)
        ((hd.prod hi).prod (hi.prod h0)) fun _ ↦ rfl) hnil))
  have hscr1 := pt_comp (polyTime_pureMapLayer 1 (-1) 0)
    ((hd.prod hm).prod (hl.prod hr)) fun _ ↦ rfl
  have hscr2 := pt_comp polyTime_mkReluLayer (hd.prod hm) fun _ ↦ rfl
  have hsince := hcons hscr1 (hcons hscr2 (hcons
    (pt_comp (polyTime_temporalAttnLayer .strictFuture .rightmost)
      ((hd.prod hi).prod (hm.prod hr)) fun _ ↦ rfl) hnil))
  have huntil := hcons hscr1 (hcons hscr2 (hcons
    (pt_comp (polyTime_temporalAttnLayer .strictPast .leftmost)
      ((hd.prod hi).prod (hm.prod hr)) fun _ ↦ rfl) hnil))
  have hcomb :=
    ComputableInPolyTime.ite'
      (pt_eq hkind (ComputableInPolyTime.const (encOut := encUnary) 3)) hand
    (ComputableInPolyTime.ite'
      (pt_eq hkind (ComputableInPolyTime.const (encOut := encUnary) 4)) hor
    (ComputableInPolyTime.ite'
      (pt_eq hkind (ComputableInPolyTime.const (encOut := encUnary) 5)) hneg
    (ComputableInPolyTime.ite'
      (pt_eq hkind (ComputableInPolyTime.const (encOut := encUnary) 6)) hsince
    (ComputableInPolyTime.ite'
      (pt_eq hkind (ComputableInPolyTime.const (encOut := encUnary) 7)) huntil hnil))))
  exact hcomb.of_enc_eq fun p ↦ by
    congr 1; unfold ltlTokenLayers; dsimp only
    cases p.2.1.1 <;> simp

/-- Polynomial-time computability for **Proposition 15 (`lem:ltl-uhat`)**: `ltlToUHAT` is
computable in polynomial time. -/
theorem polyTime_ltlToUHAT : ComputableInPolyTime ltlToUHAT encLTL encUHAT := by
  have halph := polyTime_ltl_unpack.fst'
  have hpos := polyTime_ltl_unpack.snd'.fst'
  have htoks := polyTime_ltl_tokens
  have hm := pt_comp (ComputableInPolyTime.length_list encLTLToken) htoks fun _ ↦ rfl
  have hd := pt_comp ComputableInPolyTime.unary_add
    (hm.prod (ComputableInPolyTime.const (encOut := encUnary) 1)) fun _ ↦ rfl
  have hrngA := pt_comp ComputableInPolyTime.range halph fun _ ↦ rfl
  have hrngD := pt_comp ComputableInPolyTime.range hd fun _ ↦ rfl
  -- Embedding `ltlEmb R`
  have ha := ComputableInPolyTime.id' (encIn := encPair encLTL encUnary)
  have hrngD_a := pt_comp hrngD ha.fst' fun _ ↦ rfl
  have hk := ComputableInPolyTime.id' (encIn := encPair (encPair encLTL encUnary) encUnary)
  have htokK := ComputableInPolyTime.listGetDWithInput
    (pt_comp htoks hk.fst'.fst' fun _ ↦ rfl) hk.snd' (LTLFormula.Kind.bot, 0)
  have hkindK : ComputableInPolyTime
      (fun x : (LTLRecognizer × ℕ) × ℕ ↦ (x.1.1.formula.tokens.getD x.2 (.bot, 0)).1.toNat)
      (encPair (encPair encLTL encUnary) encUnary) encUnary :=
    htokK.fst'.of_enc_eq fun _ ↦ rfl
  have hA1 := pt_comp ComputableInPolyTime.unary_add
    ((pt_comp halph hk.fst'.fst' fun _ ↦ rfl).prod
      (ComputableInPolyTime.const (encOut := encUnary) 1)) fun _ ↦ rfl
  have hmin := ComputableInPolyTime.binary_min_unary' hA1 htokK.snd'
  have hcell : ComputableInPolyTime
      (fun x : (LTLRecognizer × ℕ) × ℕ ↦
        match x.1.1.formula.tokens.getD x.2 (.bot, 0) with
        | (.top, _) => (1 : ℚ)
        | (.atom, c) => if x.1.2 = min (x.1.1.alphSize + 1) c then 1 else 0
        | _ => 0)
      (encPair (encPair encLTL encUnary) encUnary) encRat :=
    (ComputableInPolyTime.ite'
      (pt_eq hkindK (ComputableInPolyTime.const (encOut := encUnary) 0))
      (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))
      (ComputableInPolyTime.ite'
        (pt_and (pt_eq hkindK (ComputableInPolyTime.const (encOut := encUnary) 2))
          (pt_eq hk.fst'.snd' hmin))
        (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))
        (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ)))).of_enc_eq fun x ↦ by
          congr 1
          cases ht : x.1.1.formula.tokens.getD x.2 (.bot, 0) with
          | mk kind c =>
            cases kind with
            | top => simp
            | atom =>
              simp only [LTLFormula.Kind.toNat_atom, show (2 : ℕ) ≠ 0 by decide, decide_false,
                Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_and]
              by_cases h : x.1.2 = min (x.1.1.alphSize + 1) c <;> simp [h]
            | bot | neg | and | or | since | untilOp => simp
  have hembRow := ComputableInPolyTime.mapWithInput
    (f := fun (p : LTLRecognizer × ℕ) (k : ℕ) ↦
      match p.1.formula.tokens.getD k (.bot, 0) with
      | (.top, _) => (1 : ℚ)
      | (.atom, c) => if p.2 = min (p.1.alphSize + 1) c then 1 else 0
      | _ => 0)
    hrngD_a hcell
  have hemb : ComputableInPolyTime ltlEmb encLTL (encList (encList encRat)) :=
    (ComputableInPolyTime.mapWithInput
      (f := fun (R : LTLRecognizer) (a : ℕ) ↦
        (List.range (R.formula.tokens.length + 1)).map fun k ↦
          match R.formula.tokens.getD k (.bot, 0) with
          | (.top, _) => (1 : ℚ)
          | (.atom, c) => if a = min (R.alphSize + 1) c then 1 else 0
          | _ => 0)
      hrngA hembRow).of_enc_eq fun _ ↦ rfl
  -- Layers
  have hrev := pt_comp (ComputableInPolyTime.listReverse (encPair encLTLToken encUnary))
    (pt_comp (ComputableInPolyTime.zipIdx encLTLToken) htoks fun _ ↦ rfl) fun _ ↦ rfl
  have hlayers := ComputableInPolyTime.flatMapWithInput
    (f := fun (R : LTLRecognizer) (q : (LTLFormula.Kind × ℕ) × ℕ) ↦
      ltlTokenLayers R.formula.tokens q)
    hrev
    (pt_comp polyTime_ltlTokenLayers
      ((pt_comp htoks
        (ComputableInPolyTime.fst encLTL (encPair encLTLToken encUnary)) fun _ ↦ rfl).prod
       (ComputableInPolyTime.snd encLTL (encPair encLTLToken encUnary))) fun _ ↦ rfl)
  -- Accept vector
  have haccCell : ComputableInPolyTime
      (fun p : LTLRecognizer × ℕ ↦ if p.2 = 0 then (1 : ℚ) else 0)
      (encPair encLTL encUnary) encRat :=
    (ComputableInPolyTime.ite'
      (pt_eq (ComputableInPolyTime.snd encLTL encUnary)
        (ComputableInPolyTime.const (encOut := encUnary) 0))
      (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))
      (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))).of_enc_eq fun p ↦ by
        congr 1; by_cases h : p.2 = 0 <;> simp [h]
  have hacc := ComputableInPolyTime.mapWithInput
    (f := fun (_ : LTLRecognizer) (k : ℕ) ↦ if k = 0 then (1 : ℚ) else 0) hrngD haccCell
  exact ((halph.prod hd).prod (hemb.prod (hlayers.prod (hacc.prod hpos)))).of_enc_eq fun _ ↦ by
    simp [encUHAT_apply, ltlToUHAT]

/-- **Proposition 15 (`lem:ltl-uhat`)**: given an LTL recognizer, one can construct in polynomial
time a well-formed UHAT recognizing the exact same language. -/
theorem ltl_to_uhat_polyTime :
    ∃ f : LTLRecognizer → UHAT,
      ComputableInPolyTime f encLTL encUHAT ∧
      ∀ R : LTLRecognizer, 0 < R.alphSize →
        (f R).WellFormed ∧
        ∃ hα : R.alphSize = (f R).alphSize,
          ∀ w : List (Fin R.alphSize),
            w ∈ R.language ↔ w.map (Fin.cast hα) ∈ (f R).language :=
  ⟨ltlToUHAT, polyTime_ltlToUHAT, fun R hα ↦
    ⟨wellFormed_ltlToUHAT R hα, (ltlToUHAT_alphSize R).symm, language_ltlToUHAT R⟩⟩

end Papers.arxiv_2510_19315
