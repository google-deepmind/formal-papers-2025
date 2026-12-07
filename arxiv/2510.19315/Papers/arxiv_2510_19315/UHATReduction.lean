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

public import Papers.arxiv_2510_19315.BRASPHelpers
public import Papers.arxiv_2510_19315.BinaryCounterTiling
public import Papers.arxiv_2510_19315.UHATReversal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Width UHAT Reduction from the `2^n`-Tiling Problem

This module constructs a polynomial-time reduction `tilingToUHAT (strictWalls : Bool)` from
`ExpTilingInstance` to well-formed `UHAT` recognizers using only `Mask.strictFuture` and
`TieBreak.rightmost`, with constant width `28`, linear depth `2n + O(1)`, and `O(1)`-bit layer
weights independent of `n` and `|T|`.

## Main definitions

* `linCombRow`, `mkAffine`: sparse builders for rational affine maps with exact dot-product
  evaluation lemmas.
* `tilingToUHAT`: maps an `ExpTilingInstance` to a constant-width strict-future rightmost `UHAT`
  recognizing encodings of valid `2^n`-tilings (with optional interior non-zero right-border check
  when `strictWalls = true`).
* `binaryCounterUHAT`: the `O(n)`-size UHAT family `tilingToUHAT true (binaryCounterTiling n)`
  used to witness exponential succinctness against LTL/RNNs and doubly exponential succinctness
  against finite automata.

## Main results

* `wellFormed_tilingToUHAT`, `usesOnlyMaskTie_tilingToUHAT`: structural invariants of
  `tilingToUHAT`.
* `polyTime_tilingToUHAT`, `polyTime_uhat_reverse`: polynomial-time computability of the reduction
  and word-reversal duality.
* `uhatSize_binaryCounterUHAT_le`, `le_uhatSize_binaryCounterUHAT`: linear size bounds `Θ(n)` on
  `binaryCounterUHAT n`.
* `getD_append_left_of_eq`: list-append indexing utility reused across the UHAT stage evaluators.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Sparse Linear Row & Affine Map Builders -/

/-- Dense rational row of length `d` representing `∑ (k, c) ∈ terms, c · e_k`. -/
@[expose] def linCombRow (d : ℕ) (terms : List (ℕ × ℚ)) : List ℚ :=
  (List.range d).map fun j ↦ (terms.map fun p ↦ if j = p.1 then p.2 else 0).sum

/-- Construct an `AffineMap` of shape `inD → rows.length` from sparse `(terms, bias)` rows. -/
@[expose, simps] def mkAffine (inD : ℕ) (rows : List (List (ℕ × ℚ) × ℚ)) : AffineMap where
  inDim := inD
  outDim := rows.length
  matrix := rows.map fun r ↦ linCombRow inD r.1
  bias := rows.map Prod.snd

/-- All-zero `AffineMap` of shape `d → d`. -/
@[expose] def zeroAffine (d : ℕ) : AffineMap where
  inDim := d
  outDim := d
  matrix := List.replicate d (List.replicate d 0)
  bias := List.replicate d 0

theorem length_linCombRow (d : ℕ) (terms : List (ℕ × ℚ)) :
    (linCombRow d terms).length = d := by
  simp [linCombRow]

theorem wellFormed_mkAffine (inD : ℕ) (rows : List (List (ℕ × ℚ) × ℚ))
    (hin : 0 < inD) (hout : 0 < rows.length) :
    (mkAffine inD rows).WellFormed := by
  refine ⟨hin, hout, by simp, ?_, by simp⟩
  intro row hrow
  simp only [mkAffine_matrix, List.mem_map] at hrow
  obtain ⟨r, _, rfl⟩ := hrow
  exact length_linCombRow inD r.1

theorem wellFormed_zeroAffine (d : ℕ) (hd : 0 < d) : (zeroAffine d).WellFormed := by
  refine ⟨hd, hd, by simp [zeroAffine], ?_, by simp [zeroAffine]⟩
  intro row hrow
  simp only [zeroAffine, List.mem_replicate] at hrow
  simp [zeroAffine, hrow.2]

private theorem dotProd_zero_left (l v : List ℚ) (h : ∀ x ∈ l, x = 0) :
    dotProd l v = 0 := by
  rw [dotProd_eq_sum_zipWith]
  induction l generalizing v with
  | nil => simp
  | cons a as ih =>
    cases v with
    | nil => simp
    | cons b bs =>
      have ha : a = 0 := h a List.mem_cons_self
      simp [ha, ih bs (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]

theorem dotProd_zero_replicate (d : ℕ) (v : List ℚ) :
    dotProd (List.replicate d 0) v = 0 :=
  dotProd_zero_left _ v (fun _ hx ↦ (List.mem_replicate.mp hx).2)

theorem eval_zeroAffine (d : ℕ) (x : List ℚ) :
    (zeroAffine d).eval x = List.replicate d 0 := by
  apply List.ext_getElem
  · simp [zeroAffine, AffineMap.length_eval_eq_min]
  · intro i hi1 hi2
    have hid : i < d := by simpa using hi2
    rw [AffineMap.eval_getElem _ _ (by simp [zeroAffine, hid]) (by simp [zeroAffine, hid])]
    simp only [zeroAffine, List.getElem_replicate]
    rw [dotProd_zero_replicate, zero_add]

private theorem zipWith_mul_eq_range (u v : List ℚ) (h : u.length = v.length) :
    (List.zipWith (· * ·) u v).sum =
      ((List.range u.length).map fun j ↦ u.getD j 0 * v.getD j 0).sum := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ => simp at h
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map, List.getD_cons_zero]
      congr 1
      rw [ih bs h]
      rfl

theorem dotProd_linCombRow (d : ℕ) (terms : List (ℕ × ℚ)) (x : List ℚ)
    (hx : x.length = d) (hbounds : ∀ p ∈ terms, p.1 < d) :
    dotProd (linCombRow d terms) x = (terms.map fun p ↦ p.2 * x.getD p.1 0).sum := by
  rw [dotProd_eq_sum_zipWith]
  rw [zipWith_mul_eq_range _ _ (by rw [length_linCombRow, hx]), length_linCombRow]
  induction terms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    apply List.sum_eq_zero
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [getD_eq_getElem _ _ (by rw [length_linCombRow]; exact hj)]
    simp [linCombRow]
  | cons p ps ih =>
    have hp : p.1 < d := hbounds p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.1 < d := fun q hq ↦ hbounds q (List.mem_cons_of_mem p hq)
    have hsplit : ((List.range d).map fun j ↦
          (linCombRow d (p :: ps)).getD j 0 * x.getD j 0).sum =
        ((List.range d).map fun j ↦
          (if j = p.1 then p.2 else 0) * x.getD j 0).sum +
        ((List.range d).map fun j ↦
          (linCombRow d ps).getD j 0 * x.getD j 0).sum := by
      have hpoint : ∀ j ∈ List.range d,
          (linCombRow d (p :: ps)).getD j 0 * x.getD j 0 =
          (if j = p.1 then p.2 else 0) * x.getD j 0 +
            (linCombRow d ps).getD j 0 * x.getD j 0 := by
        intro j hj
        rw [List.mem_range] at hj
        rw [getD_eq_getElem (linCombRow d (p :: ps)) 0 (by rw [length_linCombRow]; exact hj),
          getD_eq_getElem (linCombRow d ps) 0 (by rw [length_linCombRow]; exact hj)]
        simp only [linCombRow, List.getElem_map, List.getElem_range, List.map_cons, List.sum_cons,
          add_mul]
      clear ih
      suffices ∀ (l : List ℕ) (f g h : ℕ → ℚ),
          (∀ j ∈ l, f j = g j + h j) →
          (l.map f).sum = (l.map g).sum + (l.map h).sum from
        this (List.range d) _ _ _ hpoint
      intro l f g h hfg
      induction l with
      | nil => simp
      | cons a as ihl =>
        simp only [List.map_cons, List.sum_cons,
          hfg a List.mem_cons_self, ihl (fun j hj ↦ hfg j (List.mem_cons_of_mem a hj))]
        ring
    rw [hsplit, ih hps, List.map_cons, List.sum_cons]
    congr 1
    clear ih hsplit hps hbounds
    suffices ∀ (n : ℕ) (k : ℕ) (hk : k < n) (c : ℚ) (g : ℕ → ℚ),
        ((List.range n).map fun j ↦ (if j = k then c else 0) * g j).sum = c * g k from
      this d p.1 hp p.2 (fun j ↦ x.getD j 0)
    intro n
    induction n with
    | zero => intro _ hk; omega
    | succ n ihn =>
      intro k hk c g
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hkn : k = n
      · subst hkn
        have hzero : ((List.range k).map fun j ↦ (if j = k then c else 0) * g j).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          simp only [List.mem_map, List.mem_range] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          simp [Nat.ne_of_lt hj]
        rw [hzero, zero_add]
        simp
      · have hlt : k < n := by omega
        rw [ihn k hlt c g]
        simp [Ne.symm hkn]

theorem getD_eval_mkAffine (inD : ℕ) (rows : List (List (ℕ × ℚ) × ℚ)) (x : List ℚ)
    (hx : x.length = inD) (c : ℕ) (hc : c < rows.length)
    (hbounds : ∀ p ∈ rows[c].1, p.1 < inD) :
    ((mkAffine inD rows).eval x).getD c 0 =
      (rows[c].1.map fun p ↦ p.2 * x.getD p.1 0).sum + rows[c].2 := by
  have hlen : ((mkAffine inD rows).eval x).length = rows.length := by
    simp [AffineMap.length_eval_eq_min]
  rw [getD_eq_getElem _ _ (by omega),
    AffineMap.eval_getElem _ _ (by simp [hc]) (by simp [hc])]
  simp only [mkAffine_matrix, mkAffine_bias, List.getElem_map]
  rw [dotProd_linCombRow inD rows[c].1 x hx hbounds]

/-! ### Generic UHAT Layer Evaluation Helpers -/

theorem eval_layers_append (ls₁ ls₂ : List UHATLayer) (vs : List (List ℚ)) :
    (ls₁ ++ ls₂).foldl (fun acc L ↦ L.eval acc) vs =
      ls₂.foldl (fun acc L ↦ L.eval acc) (ls₁.foldl (fun acc L ↦ L.eval acc) vs) :=
  List.foldl_append

theorem length_eval_layers (ls : List UHATLayer) (vs : List (List ℚ)) :
    (ls.foldl (fun acc L ↦ L.eval acc) vs).length = vs.length := by
  induction ls generalizing vs with
  | nil => rfl
  | cons L ls ih => simp only [List.foldl_cons, ih, UHATLayer.length_eval]

theorem length_vec_uhaLayer_eval (L : UHALayer) (hL : L.WellFormed) (vs : List (List ℚ)) :
    ∀ v ∈ L.eval vs, v.length = L.outDim := by
  intro v hv
  rw [UHALayer.mem_eval_iff] at hv
  obtain ⟨_, _, rfl⟩ := hv
  rw [L.outMap.length_eval hL.2.2.2.2.2.2.2.2.1 _, hL.2.2.2.2.2.2.2.2.2.2]

theorem length_vec_relu_eval (d k : ℕ) (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = d) :
    ∀ v ∈ (UHATLayer.relu d k).eval vs, v.length = d := by
  intro v hv
  simp only [UHATLayer.eval_relu, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  simp [hvs u hu]

theorem length_vec_eval_layers (d : ℕ) (ls : List UHATLayer) (hWF : LayersWellFormed d ls)
    (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = d) :
    ∀ v ∈ ls.foldl (fun acc L ↦ L.eval acc) vs, v.length = layersOutDim d ls := by
  induction ls generalizing d vs with
  | nil => exact hvs
  | cons L ls ih =>
    rcases hWF with ⟨hL, hin, hls⟩
    simp only [List.foldl_cons, layersOutDim_cons]
    apply ih L.outDim hls (L.eval vs)
    cases L with
    | attn A => exact length_vec_uhaLayer_eval A hL vs
    | relu d' k =>
      simp only [UHATLayer.inDim_relu] at hin
      subst hin
      exact length_vec_relu_eval d' k vs hvs

theorem getD_applyReLUAt_eq (k : ℕ) (v : List ℚ) (hk : k < v.length) :
    (applyReLUAt k v).getD k 0 = max 0 (v.getD k 0) :=
  applyReLUAt_getD_self k v hk

theorem getD_applyReLUAt_ne (k c : ℕ) (v : List ℚ) (hne : c ≠ k) :
    (applyReLUAt k v).getD c 0 = v.getD c 0 :=
  applyReLUAt_getD_ne v hne.symm

theorem getD_relu_eval_eq (d k : ℕ) (vs : List (List ℚ)) (i : ℕ) (hi : i < vs.length)
    (hk : k < (vs.getD i []).length) :
    (((UHATLayer.relu d k).eval vs).getD i []).getD k 0 = max 0 ((vs.getD i []).getD k 0) := by
  have hlen : i < ((UHATLayer.relu d k).eval vs).length := by simp [hi]
  rw [getD_eq_getElem _ _ hlen]
  simp only [UHATLayer.eval_relu, List.getElem_map]
  rw [← getD_eq_getElem vs [] hi]
  exact getD_applyReLUAt_eq k _ hk

theorem getD_relu_eval_ne (d k c : ℕ) (vs : List (List ℚ)) (i : ℕ) (hi : i < vs.length)
    (hne : c ≠ k) :
    (((UHATLayer.relu d k).eval vs).getD i []).getD c 0 = (vs.getD i []).getD c 0 := by
  have hlen : i < ((UHATLayer.relu d k).eval vs).length := by simp [hi]
  rw [getD_eq_getElem _ _ hlen]
  simp only [UHATLayer.eval_relu, List.getElem_map]
  rw [← getD_eq_getElem vs [] hi]
  exact getD_applyReLUAt_ne k c _ hne

theorem getD_uhaLayer_eval (L : UHALayer) (vs : List (List ℚ)) (i : ℕ) (hi : i < vs.length) :
    (L.eval vs).getD i [] =
      L.outMap.eval (vs.getD i (List.replicate L.inDim 0) ++ L.attnVec vs i) :=
  UHALayer.eval_getD L vs hi []

theorem selectIndex_strictFuture_rightmost_zero (L : UHALayer) (vs : List (List ℚ))
    (hmask : L.mask = .strictFuture) (htb : L.tieBreak = .rightmost)
    (hzero : ∀ u v, L.score u v = 0) (i : ℕ) (hi : i < vs.length) :
    (i = 0 → L.selectIndex vs i = none) ∧
    (0 < i → L.selectIndex vs i = some (i - 1)) := by
  constructor
  · rintro rfl
    rw [L.selectIndex_eq_none_iff]
    intro j _
    simp [hmask]
  · intro hiPos
    rw [L.selectIndex_eq_some_iff]
    refine ⟨by omega, (by simp [hmask]; omega),
      (fun j _ _ ↦ by simp [hzero]),
      (fun h ↦ by rw [htb] at h; cases h),
      (fun _ j _ hj _ ↦ by simp [hmask] at hj; omega)⟩

theorem getD_append_left_of_eq {α : Type*} (u v : List α) (d : α) (k : ℕ) (hk : k < u.length) :
    (u ++ v).getD k d = u.getD k d := by
  rw [getD_eq_getElem _ _ (by simp; omega), getD_eq_getElem _ _ hk, List.getElem_append_left hk]

theorem getD_append_right_of_eq {α : Type*} (u v : List α) (d : α) (k : ℕ) (hu : u.length ≤ k) :
    (u ++ v).getD k d = v.getD (k - u.length) d := by
  by_cases hlt : k < (u ++ v).length
  · rw [getD_eq_getElem _ _ hlt, List.getElem_append_right hu,
      getD_eq_getElem _ _ (by simp at hlt; omega)]
  · simp only [List.length_append, not_lt] at hlt
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show (u ++ v).length ≤ k by simp; omega),
      List.getElem?_eq_none (show v.length ≤ k - u.length by omega)]

/-! ### Constant-Width (`D = 28`) Coordinate Map & Layer Definitions -/

/-- Constant vector width of `tilingToUHAT`. -/
abbrev uhatDim : ℕ := 28

/-- Coordinate `0`: `1` iff the token is `'0'` or `'1'`. -/
abbrev cIsBit : ℕ := 0
/-- Coordinate `1`: `1` iff the token is `'1'`. -/
abbrev cBit : ℕ := 1
/-- Coordinate `2`: `1` iff the token is `'#'`. -/
abbrev cIsHash : ℕ := 2
/-- Coordinate `3`: `1` iff the token is a tile `t ∈ T`. -/
abbrev cIsTile : ℕ := 3
/-- Coordinate `4`: tile `top` color (`0` on non-tiles; shifted to `#` in Stage 2). -/
abbrev cTop : ℕ := 4
/-- Coordinate `5`: tile `bottom` color. -/
abbrev cBot : ℕ := 5
/-- Coordinate `6`: tile `left` color. -/
abbrev cLeft : ℕ := 6
/-- Coordinate `7`: tile `right` color. -/
abbrev cRight : ℕ := 7
/-- Coordinate `8`: `1` iff `top ≠ 0`. -/
abbrev cTop01 : ℕ := 8
/-- Coordinate `9`: `1` iff `bottom ≠ 0`. -/
abbrev cBot01 : ℕ := 9
/-- Coordinate `10`: `1` iff `left ≠ 0`. -/
abbrev cLeft01 : ℕ := 10
/-- Coordinate `11`: `1` iff `right ≠ 0`. -/
abbrev cRight01 : ℕ := 11
/-- Coordinate `12`: `1` iff tile equals `finalTile`. -/
abbrev cIsFin : ℕ := 12
/-- Coordinate `13`: dyadic step `δ = 2^{-n}`. -/
abbrev cDelta : ℕ := 13
/-- Coordinate `14`: normalized binary counter value `u = X / 2^n`. -/
abbrev cU : ℕ := 14
/-- Coordinate `15`: Horner base part of `u^2`, then exact `u^2`. -/
abbrev cWBase : ℕ := 15
/-- Coordinate `16`: Horner ReLU product `u' · b'`, then masked `uHash`. -/
abbrev cProd : ℕ := 16
/-- Coordinate `17`: non-bit counter `badBit_n`, then masked `wHash`. -/
abbrev cBadBit : ℕ := 17
/-- Coordinate `18`: `1 - isHash` shifted `n + 1` steps. -/
abbrev cNotHashN : ℕ := 18
/-- Coordinate `19`: format / aggregate error accumulator. -/
abbrev cErrA : ℕ := 19
/-- Coordinate `20`: `#`-position constraint error accumulator. -/
abbrev cErrHash : ℕ := 20
/-- Coordinate `21`: scratch register 0. -/
abbrev cS0 : ℕ := 21
/-- Coordinate `22`: scratch register 1. -/
abbrev cS1 : ℕ := 22
/-- Coordinate `23`: scratch register 2. -/
abbrev cS2 : ℕ := 23
/-- Coordinate `24`: scratch register 3. -/
abbrev cS3 : ℕ := 24
/-- Coordinate `25`: scratch register 4. -/
abbrev cS4 : ℕ := 25
/-- Coordinate `26`: scratch register 5. -/
abbrev cS5 : ℕ := 26
/-- Coordinate `27`: scratch register 6. -/
abbrev cS6 : ℕ := 27

/-- Build a 28-row specification by overriding selected coordinates from the identity map on
`v_i` (indices `0..27`; attention vector `v'` occupies `28..55`). -/
@[expose] def mkRows28 (overrides : ℕ → Option (List (ℕ × ℚ) × ℚ)) :
    List (List (ℕ × ℚ) × ℚ) :=
  (List.range uhatDim).map fun c ↦
    match overrides c with
    | some spec => spec
    | none => ([(c, 1)], 0)

/-- Build a strict-future rightmost `UHALayer` of width `28 → 28` from query/key specs and
`outMap` row overrides. -/
@[expose, simps] def mkLayer28 (q k : AffineMap)
    (overrides : ℕ → Option (List (ℕ × ℚ) × ℚ)) : UHALayer where
  inDim := uhatDim
  outDim := uhatDim
  query := q
  key := k
  outMap := mkAffine (2 * uhatDim) (mkRows28 overrides)
  mask := .strictFuture
  tieBreak := .rightmost

/-- Build a pure position-wise (or previous-position shift) `UHALayer` with `Q = K = 0`. -/
@[expose] def mkShiftLayer28 (overrides : ℕ → Option (List (ℕ × ℚ) × ℚ)) : UHALayer :=
  mkLayer28 (zeroAffine uhatDim) (zeroAffine uhatDim) overrides

/-- Build a `28 → 28` `AffineMap` with nonzero entries only in the specified leading coordinates. -/
@[expose] def mkQK28 (overrides : ℕ → Option (List (ℕ × ℚ) × ℚ)) : AffineMap :=
  mkAffine uhatDim ((List.range uhatDim).map fun c ↦
    match overrides c with
    | some spec => spec
    | none => ([], 0))

/-- Helper: index of coordinate `c` inside the concatenated attention vector `v_i ++ attnVec_i`. -/
abbrev att (c : ℕ) : ℕ := uhatDim + c

/-- Embedding vector for bit `'0'`. -/
@[expose] def embZero : List ℚ :=
  [1, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 1, 0, 0,  0, 0, 1, 0,  0, 0, 0, 0,  0, 0, 0, 0]

/-- Embedding vector for bit `'1'`. -/
@[expose] def embOne : List ℚ :=
  [1, 1, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 1, 0, 0,  0, 0, 1, 0,  0, 0, 0, 0,  0, 0, 0, 0]

/-- Embedding vector for block delimiter `'#'`. -/
@[expose] def embHash : List ℚ :=
  [0, 0, 1, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 1, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0]

/-- Embedding vector for a Wang tile `t` relative to `tFin`. -/
@[expose] def embTile (tFin t : WangTile) : List ℚ :=
  [0, 0, 0, 1,
   (t.top : ℚ), (t.bottom : ℚ), (t.left : ℚ), (t.right : ℚ),
   if t.top = 0 then 0 else 1, if t.bottom = 0 then 0 else 1,
   if t.left = 0 then 0 else 1, if t.right = 0 then 0 else 1,
   if t = tFin then 1 else 0,
   1, 0, 0,  0, 0, 1, 0,  0, 0, 0, 0,  0, 0, 0, 0]

/-- Full token embedding table `[embZero, embOne, embHash] ++ inst.tiles.map (embTile ...)`. -/
@[expose] def tilingEmb (inst : ExpTilingInstance) : List (List ℚ) :=
  [embZero, embOne, embHash] ++ inst.tiles.map (embTile inst.finalTile)

/-- Stage 1 Horner + format shift attention layer (repeated identically `n` times). -/
@[expose] def hornerAttnLayer : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cDelta then some ([(cDelta, 1 / 2)], 0)
    else if c = cU then some ([(att cU, 1 / 2), (att cBit, 1 / 2)], 0)
    else if c = cWBase then
      some ([(att cWBase, 1 / 4), (att cProd, 1 / 8), (att cBit, 1 / 4)], 0)
    else if c = cProd then some ([(att cU, 1), (att cBit, 1)], -1)
    else if c = cBadBit then some ([(att cBadBit, 1), (att cIsBit, -1)], 1)
    else if c = cNotHashN then some ([(att cNotHashN, 1)], 0)
    else none

/-- One complete Stage 1 Horner iteration: attention shift followed by ReLU on `cProd`. -/
@[expose] def hornerStepLayers : List UHATLayer :=
  [.attn hornerAttnLayer, .relu uhatDim cProd]

/-- Stage 2: shift tile attributes and `(u_n, u_n^2, notHashN)` from `i - 1` onto `i` and prep
`uHash`, `wHash`, and `errA` ReLUs. -/
@[expose] def shiftToHashLayer : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cTop then some ([(att cTop, 1)], 0)
    else if c = cBot then some ([(att cBot, 1)], 0)
    else if c = cLeft then some ([(att cLeft, 1)], 0)
    else if c = cRight then some ([(att cRight, 1)], 0)
    else if c = cTop01 then some ([(att cTop01, 1)], 0)
    else if c = cBot01 then some ([(att cBot01, 1)], 0)
    else if c = cLeft01 then some ([(att cLeft01, 1)], 0)
    else if c = cRight01 then some ([(att cRight01, 1)], 0)
    else if c = cIsFin then some ([(att cIsFin, 1)], 0)
    else if c = cU then some ([(att cU, 1)], 0)
    else if c = cWBase then some ([(att cWBase, 1), (att cProd, 1 / 2)], 0)
    else if c = cProd then some ([(att cU, 1), (cIsHash, 1)], -1)
    else if c = cBadBit then some ([(att cWBase, 1), (att cProd, 1 / 2), (cIsHash, 1)], -1)
    else if c = cNotHashN then some ([(att cNotHashN, 1)], 0)
    else if c = cS0 then some ([(cIsHash, 1), (att cIsTile, -1)], 0)
    else if c = cS1 then some ([(cIsTile, 1), (att cNotHashN, 1)], -1)
    else if c = cS2 then some ([(cBadBit, -1)], 1)
    else none

/-- Stage 3A: attend to rightmost past `#` (score `v_j[cIsHash]`), accumulating `errA` and
preparing counter increment `Δ` and horizontal mismatch `|left - right_prev|`. -/
@[expose] def prevHashAttnLayer : UHALayer :=
  mkLayer28
    (mkQK28 fun c ↦ if c = 0 then some ([], 1) else none)
    (mkQK28 fun c ↦ if c = 0 then some ([(cIsHash, 1)], 0) else none)
    fun c ↦
      if c = cErrA then some ([(cS0, 1), (cS1, 1)], 0)
      else if c = cS0 then some ([(cIsTile, 1), (cS2, -1)], 0)
      else if c = cS1 then some ([(cDelta, 1), (att cIsHash, -1)], 0)
      else if c = cS2 then some ([(att cProd, 1), (att cIsHash, -1), (cDelta, 1), (cU, -1)], 1)
      else if c = cS3 then some ([(cLeft, 1), (att cRight, -1)], 0)
      else if c = cS4 then some ([(att cRight, 1), (cLeft, -1)], 0)
      else none

/-- Stage 3B: finalize `errA`, prepare `|Δ|`, `|Δ - 1|`, and `1 - errHoriz01`. -/
@[expose] def prevHashEval1Layer : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cErrA then some ([(cErrA, 1), (cS0, 1)], 0)
    else if c = cS0 then some ([(cS2, 1), (cS1, -1)], 0)
    else if c = cS1 then some ([(cS1, 1), (cS2, -1)], 0)
    else if c = cS2 then some ([(cS2, 1), (cS1, -1)], -1)
    else if c = cS3 then some ([(cS1, 1), (cS2, -1)], 1)
    else if c = cS4 then some ([(cS3, -1), (cS4, -1)], 1)
    else none

/-- Stage 3C: prepare `min(|Δ|, |Δ - 1|)` and `errHoriz_δ`. -/
@[expose] def prevHashEval2Layer : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cS0 then some ([(cS0, 1), (cS1, 1)], 0)
    else if c = cS1 then some ([(cS0, 1), (cS1, 1), (cS2, -1), (cS3, -1)], 0)
    else if c = cS2 then some ([(cDelta, 1), (cS4, -1)], 0)
    else none

/-- Stage 4A: vertical-match attention (score `4 · isHash(j) + 2 · u(i) · uHash(j) - wHash(j)`),
also recording `errC + errHoriz_δ` and prepping `errMleft`, `diffCol`, and `|bot - top_below|`. -/
@[expose] def vertMatchAttnLayer : UHALayer :=
  mkLayer28
    (mkQK28 fun c ↦
      if c = 0 then some ([], 4)
      else if c = 1 then some ([(cU, 2)], 0)
      else if c = 2 then some ([], -1)
      else none)
    (mkQK28 fun c ↦
      if c = 0 then some ([(cIsHash, 1)], 0)
      else if c = 1 then some ([(cProd, 1)], 0)
      else if c = 2 then some ([(cBadBit, 1)], 0)
      else none)
    fun c ↦
      if c = cErrHash then some ([(cS0, 1), (cS1, -1), (cS2, 1)], 0)
      else if c = cS0 then some ([(cS2, 1), (cU, -1)], 0)
      else if c = cS1 then some ([(att cIsHash, -1)], 1)
      else if c = cS2 then some ([(cU, 1), (att cU, -1)], 0)
      else if c = cS3 then some ([(att cU, 1), (cU, -1)], 0)
      else if c = cS4 then some ([(cBot, 1), (att cTop, -1)], 0)
      else if c = cS5 then some ([(att cTop, 1), (cBot, -1)], 0)
      else none

/-- Stage 4B: finalize `errC + errMleft`, sum `diffCol`, and scale vertical/border flags by `δ`. -/
@[expose] def vertBorderEval1Layer : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cErrHash then some ([(cErrHash, 1), (cS0, -1)], 0)
    else if c = cS0 then some ([(cS1, 1), (cS2, 1), (cS3, 1)], 0)
    else if c = cS1 then some ([(cS4, -1), (cS5, -1)], 1)
    else if c = cS2 then some ([(cDelta, 1), (cBot01, 1)], -1)
    else if c = cS3 then some ([(cDelta, 1), (cLeft01, 1)], -1)
    else if c = cS4 then some ([(cDelta, 1), (cRight01, 1)], -1)
    else if c = cS5 then some ([(cDelta, 1), (cRight01, -1)], 0)
    else none

/-- Stage 4C: evaluate border errors (`E_bot`, `E_left`, `E_right`, optional `strictRight`) and
`uIsZero_δ`. -/
@[expose] def vertBorderEval2Layer (strictWalls : Bool) : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cErrHash then
      some (if strictWalls then [(cErrHash, 1), (cS2, 1), (cS5, 1)]
            else [(cErrHash, 1), (cS2, 1)], 0)
    else if c = cS1 then some ([(cDelta, 1), (cS1, -1)], 0)
    else if c = cS2 then some ([(cS2, 1), (cS0, -1)], 0)
    else if c = cS3 then some ([(cS3, 1), (cU, -1)], 0)
    else if c = cS4 then some ([(cS4, 1), (cDelta, 1), (cU, 1)], -1)
    else if c = cS5 then some ([(cS5, 1), (cDelta, 1), (cU, 1)], -1)
    else if c = cS6 then some ([(cDelta, 1), (cU, -1)], 0)
    else none

/-- Stage 4D: finalize `errMdown` and compute masked `top01_hash` and `uZero_hash`. -/
@[expose] def vertFinishEtopPrep1Layer (strictWalls : Bool) : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cErrHash then
      some (if strictWalls then
              [(cErrHash, 1), (cS2, -1), (cS3, 1), (cS4, 1), (cS5, -1)]
            else [(cErrHash, 1), (cS2, -1), (cS3, 1), (cS4, 1)], 0)
    else if c = cS0 then some ([(cS1, 1), (cS0, -1)], 0)
    else if c = cS1 then some ([(cTop01, 1), (cIsHash, 1)], -1)
    else if c = cS2 then some ([(cS6, 1), (cIsHash, 1)], -1)
    else none

/-- Stage 4E: add `errMdown`, prep `min(errHash, isHash)`, and scale `top01_hash` to `δ`. -/
@[expose] def etopPrep2Layer : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cErrHash then some ([(cErrHash, 1), (cS0, 1)], 0)
    else if c = cS0 then some ([(cErrHash, 1), (cS0, 1), (cIsHash, -1)], 0)
    else if c = cS1 then some ([(cDelta, 1), (cS1, 1)], -1)
    else none

/-- Stage 4F: form `errAny = errA + min(errHash, isHash)` in `cErrA`, and prep equal-score
`max(top_δ_hash, uZero_hash)` in `cS1 + cS2`. -/
@[expose] def etopPrep3Layer : UHALayer :=
  mkShiftLayer28 fun c ↦
    if c = cErrA then some ([(cErrA, 1), (cErrHash, 1), (cS0, -1)], 0)
    else if c = cS2 then some ([(cS2, 1), (cS1, -1)], 0)
    else none

/-- Stage 5: attend to rightmost past `#` with `top ≠ 0 ∨ u = 0` (score `cS1 + cS2 ∈ {0, δ}`),
computing `errEtop = top01(j*) + top01(i)` in `cS0`. -/
@[expose] def etopAttnLayer : UHALayer :=
  mkLayer28
    (mkQK28 fun c ↦ if c = 0 ∨ c = 1 then some ([], 1) else none)
    (mkQK28 fun c ↦
      if c = 0 then some ([(cS1, 1)], 0)
      else if c = 1 then some ([(cS2, 1)], 0)
      else none)
    fun c ↦
      if c = cS0 then some ([(att cTop01, 1), (cTop01, 1)], 0)
      else none

/-- Stage 6: attend to maximum past `errAny(j)` and sum all error terms into `cErrA`. -/
@[expose] def finalAggAttnLayer : UHALayer :=
  mkLayer28
    (mkQK28 fun c ↦ if c = 0 then some ([], 1) else none)
    (mkQK28 fun c ↦ if c = 0 then some ([(cErrA, 1)], 0) else none)
    fun c ↦
      if c = cErrA then
        some ([(cErrA, 1), (att cErrA, 1), (cS0, 1),
               (cIsHash, -1), (cDelta, -1), (cU, -1), (cIsFin, -1)], 3)
      else none

/-- Constant tail of layers (Stages 2–6) appended after the `n` Horner iterations. -/
@[expose] def tilingTailLayers (strictWalls : Bool) : List UHATLayer :=
  [ .attn shiftToHashLayer,
    .relu uhatDim cProd, .relu uhatDim cBadBit,
    .relu uhatDim cS0, .relu uhatDim cS1, .relu uhatDim cS2,
    .attn prevHashAttnLayer,
    .relu uhatDim cS0, .relu uhatDim cS1, .relu uhatDim cS3, .relu uhatDim cS4,
    .attn prevHashEval1Layer,
    .relu uhatDim cS0, .relu uhatDim cS1, .relu uhatDim cS2,
    .relu uhatDim cS3, .relu uhatDim cS4,
    .attn prevHashEval2Layer,
    .relu uhatDim cS1, .relu uhatDim cS2,
    .attn vertMatchAttnLayer,
    .relu uhatDim cS0, .relu uhatDim cS2, .relu uhatDim cS3,
    .relu uhatDim cS4, .relu uhatDim cS5,
    .attn vertBorderEval1Layer,
    .relu uhatDim cS1, .relu uhatDim cS2, .relu uhatDim cS3,
    .relu uhatDim cS4, .relu uhatDim cS5,
    .attn (vertBorderEval2Layer strictWalls),
    .relu uhatDim cS1, .relu uhatDim cS2, .relu uhatDim cS3,
    .relu uhatDim cS4, .relu uhatDim cS5, .relu uhatDim cS6,
    .attn (vertFinishEtopPrep1Layer strictWalls),
    .relu uhatDim cS0, .relu uhatDim cS1, .relu uhatDim cS2,
    .attn etopPrep2Layer,
    .relu uhatDim cS0, .relu uhatDim cS1,
    .attn etopPrep3Layer,
    .relu uhatDim cS2,
    .attn etopAttnLayer,
    .attn finalAggAttnLayer ]

/-- Acceptance vector `(1/2) · δ - totalErr`. -/
@[expose] def tilingAccept : List ℚ :=
  linCombRow uhatDim [(cDelta, 1 / 2), (cErrA, -1)]

/-- Polynomial-time reduction from `ExpTilingInstance` to a constant-width strict-future rightmost
`UHAT` recognizer. When `strictWalls = true`, also requires `t.right ≠ 0` on every interior column
`col + 1 < 2^n`. -/
@[expose] def tilingToUHAT (strictWalls : Bool) (inst : ExpTilingInstance) : UHAT :=
  if decide (0 < inst.n) && decide (inst.finalTile ∈ inst.tiles) then
    { alphSize := inst.tiles.length + 3
      embDim := uhatDim
      emb := tilingEmb inst
      layers := (List.replicate inst.n hornerStepLayers).flatten ++ tilingTailLayers strictWalls
      accept := tilingAccept
      outputPos := .last }
  else
    emptyUHAT 1

/-- The `O(n)`-size strict-future rightmost UHAT family recognizing valid tilings of the
`2^n`-bit binary-counter tile set `binaryCounterTiling n`. -/
@[expose] def binaryCounterUHAT (n : ℕ) : UHAT :=
  tilingToUHAT true (binaryCounterTiling n)

/-! ### Public API Lemmas for Layer, Embedding, and Reduction Builders -/

/-- `mkRows28` always produces `uhatDim` rows. -/
@[simp] theorem length_mkRows28 (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) :
    (mkRows28 ov).length = uhatDim := by
  simp [mkRows28]

/-- Element specification for row `c` of `mkRows28 ov`. -/
theorem getElem_mkRows28 (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (c : ℕ)
    (hc : c < (mkRows28 ov).length) :
    (mkRows28 ov)[c] = match ov c with | some sp => sp | none => ([(c, 1)], 0) := by
  simp only [mkRows28, List.getElem_map, List.getElem_range]

/-- Query map of `mkShiftLayer28` is `zeroAffine uhatDim`. -/
@[simp] theorem mkShiftLayer28_query (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) :
    (mkShiftLayer28 ov).query = zeroAffine uhatDim := rfl

/-- Output length of evaluating `mkQK28 ov` is always `uhatDim`. -/
theorem length_eval_mkQK28_eq (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (u : List ℚ) :
    ((mkQK28 ov).eval u).length = uhatDim := by
  rw [AffineMap.length_eval_eq_min]; simp [mkQK28]

/-- Coordinate-level evaluation of `mkQK28 ov`. -/
theorem getD_eval_mkQK28_eq (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (u : List ℚ)
    (hu : u.length = uhatDim) (c : ℕ) (hc : c < uhatDim)
    (hb : match ov c with | some sp => ∀ p ∈ sp.1, p.1 < uhatDim | none => True) :
    ((mkQK28 ov).eval u).getD c 0 =
      match ov c with
      | some sp => (sp.1.map fun p ↦ p.2 * u.getD p.1 0).sum + sp.2
      | none => 0 := by
  unfold mkQK28
  let rows := (List.range uhatDim).map fun c ↦
    match ov c with | some spec => spec | none => ([], 0)
  have hcR : c < rows.length := by simp [rows, hc]
  change ((mkAffine uhatDim rows).eval u).getD c 0 = _
  rw [getD_eval_mkAffine uhatDim rows u hu c hcR (by
    simp only [rows, List.getElem_map, List.getElem_range]
    cases h : ov c with
    | some sp => simpa [h] using hb
    | none => simp)]
  simp only [rows, List.getElem_map, List.getElem_range]
  cases ov c <;> simp

/-- Input dimension of `hornerAttnLayer`. -/
@[simp] theorem hornerAttnLayer_inDim : hornerAttnLayer.inDim = uhatDim := rfl

/-- Input dimension of `shiftToHashLayer`. -/
@[simp] theorem shiftToHashLayer_inDim : shiftToHashLayer.inDim = uhatDim := rfl

/-- Query map of `prevHashAttnLayer`. -/
theorem prevHashAttnLayer_query :
    prevHashAttnLayer.query = mkQK28 fun c ↦ if c = 0 then some ([], 1) else none := rfl

/-- Key map of `prevHashAttnLayer`. -/
theorem prevHashAttnLayer_key :
    prevHashAttnLayer.key = mkQK28 fun c ↦ if c = 0 then some ([(cIsHash, 1)], 0) else none := rfl

/-- Query map of `vertMatchAttnLayer`. -/
theorem vertMatchAttnLayer_query :
    vertMatchAttnLayer.query = mkQK28 fun c ↦
      if c = 0 then some ([], 4)
      else if c = 1 then some ([(cU, 2)], 0)
      else if c = 2 then some ([], -1)
      else none := rfl

/-- Key map of `vertMatchAttnLayer`. -/
theorem vertMatchAttnLayer_key :
    vertMatchAttnLayer.key = mkQK28 fun c ↦
      if c = 0 then some ([(cIsHash, 1)], 0)
      else if c = 1 then some ([(cProd, 1)], 0)
      else if c = 2 then some ([(cBadBit, 1)], 0)
      else none := rfl

/-- Query map of `etopAttnLayer`. -/
theorem etopAttnLayer_query :
    etopAttnLayer.query = mkQK28 fun c ↦ if c = 0 ∨ c = 1 then some ([], 1) else none := rfl

/-- Key map of `etopAttnLayer`. -/
theorem etopAttnLayer_key :
    etopAttnLayer.key = mkQK28 fun c ↦
      if c = 0 then some ([(cS1, 1)], 0)
      else if c = 1 then some ([(cS2, 1)], 0)
      else none := rfl

/-- Query map of `finalAggAttnLayer`. -/
theorem finalAggAttnLayer_query :
    finalAggAttnLayer.query = mkQK28 fun c ↦ if c = 0 then some ([], 1) else none := rfl

/-- Key map of `finalAggAttnLayer`. -/
theorem finalAggAttnLayer_key :
    finalAggAttnLayer.key = mkQK28 fun c ↦ if c = 0 then some ([(cErrA, 1)], 0) else none := rfl

/-- Tile symbol lookup in `tilingEmb inst` at index `k + 3`. -/
theorem tilingEmb_getD_tile (inst : ExpTilingInstance) {k : ℕ} (hk : k < inst.tiles.length) :
    (tilingEmb inst).getD (k + 3) (List.replicate uhatDim 0) =
      embTile inst.finalTile (inst.tiles[k]'hk) := by
  rw [getD_eq_getElem _ _ (by simp [tilingEmb]; omega)]
  simp [tilingEmb]

/-- Coordinate specification of `embZero`. -/
theorem embZero_coords :
    embZero.length = uhatDim ∧ embZero.getD cIsBit 0 = 1 ∧ embZero.getD cBit 0 = 0 ∧
    embZero.getD cIsHash 0 = 0 ∧ embZero.getD cIsTile 0 = 0 ∧ embZero.getD cTop 0 = 0 ∧
    embZero.getD cBot 0 = 0 ∧ embZero.getD cLeft 0 = 0 ∧ embZero.getD cRight 0 = 0 ∧
    embZero.getD cTop01 0 = 0 ∧ embZero.getD cBot01 0 = 0 ∧ embZero.getD cLeft01 0 = 0 ∧
    embZero.getD cRight01 0 = 0 ∧ embZero.getD cIsFin 0 = 0 ∧ embZero.getD cDelta 0 = 1 ∧
    embZero.getD cU 0 = 0 ∧ embZero.getD cWBase 0 = 0 ∧ embZero.getD cProd 0 = 0 ∧
    embZero.getD cBadBit 0 = 0 ∧ embZero.getD cNotHashN 0 = 1 := by simp [embZero]

/-- Coordinate specification of `embOne`. -/
theorem embOne_coords :
    embOne.length = uhatDim ∧ embOne.getD cIsBit 0 = 1 ∧ embOne.getD cBit 0 = 1 ∧
    embOne.getD cIsHash 0 = 0 ∧ embOne.getD cIsTile 0 = 0 ∧ embOne.getD cTop 0 = 0 ∧
    embOne.getD cBot 0 = 0 ∧ embOne.getD cLeft 0 = 0 ∧ embOne.getD cRight 0 = 0 ∧
    embOne.getD cTop01 0 = 0 ∧ embOne.getD cBot01 0 = 0 ∧ embOne.getD cLeft01 0 = 0 ∧
    embOne.getD cRight01 0 = 0 ∧ embOne.getD cIsFin 0 = 0 ∧ embOne.getD cDelta 0 = 1 ∧
    embOne.getD cU 0 = 0 ∧ embOne.getD cWBase 0 = 0 ∧ embOne.getD cProd 0 = 0 ∧
    embOne.getD cBadBit 0 = 0 ∧ embOne.getD cNotHashN 0 = 1 := by simp [embOne]

/-- Coordinate specification of `embHash`. -/
theorem embHash_coords :
    embHash.length = uhatDim ∧ embHash.getD cIsBit 0 = 0 ∧ embHash.getD cBit 0 = 0 ∧
    embHash.getD cIsHash 0 = 1 ∧ embHash.getD cIsTile 0 = 0 ∧ embHash.getD cTop 0 = 0 ∧
    embHash.getD cBot 0 = 0 ∧ embHash.getD cLeft 0 = 0 ∧ embHash.getD cRight 0 = 0 ∧
    embHash.getD cTop01 0 = 0 ∧ embHash.getD cBot01 0 = 0 ∧ embHash.getD cLeft01 0 = 0 ∧
    embHash.getD cRight01 0 = 0 ∧ embHash.getD cIsFin 0 = 0 ∧ embHash.getD cDelta 0 = 1 ∧
    embHash.getD cU 0 = 0 ∧ embHash.getD cWBase 0 = 0 ∧ embHash.getD cProd 0 = 0 ∧
    embHash.getD cBadBit 0 = 0 ∧ embHash.getD cNotHashN 0 = 0 := by simp [embHash]

/-- Coordinate specification of `embTile tFin t`. -/
theorem embTile_coords (tFin t : WangTile) :
    (embTile tFin t).length = uhatDim ∧ (embTile tFin t).getD cIsBit 0 = 0 ∧
    (embTile tFin t).getD cBit 0 = 0 ∧ (embTile tFin t).getD cIsHash 0 = 0 ∧
    (embTile tFin t).getD cIsTile 0 = 1 ∧ (embTile tFin t).getD cTop 0 = (t.top : ℚ) ∧
    (embTile tFin t).getD cBot 0 = (t.bottom : ℚ) ∧ (embTile tFin t).getD cLeft 0 = (t.left : ℚ) ∧
    (embTile tFin t).getD cRight 0 = (t.right : ℚ) ∧
    (embTile tFin t).getD cTop01 0 = (if t.top = 0 then 0 else 1) ∧
    (embTile tFin t).getD cBot01 0 = (if t.bottom = 0 then 0 else 1) ∧
    (embTile tFin t).getD cLeft01 0 = (if t.left = 0 then 0 else 1) ∧
    (embTile tFin t).getD cRight01 0 = (if t.right = 0 then 0 else 1) ∧
    (embTile tFin t).getD cIsFin 0 = (if t = tFin then 1 else 0) ∧
    (embTile tFin t).getD cDelta 0 = 1 ∧ (embTile tFin t).getD cU 0 = 0 ∧
    (embTile tFin t).getD cWBase 0 = 0 ∧ (embTile tFin t).getD cProd 0 = 0 ∧
    (embTile tFin t).getD cBadBit 0 = 0 ∧ (embTile tFin t).getD cNotHashN 0 = 1 := by
  simp [embTile]

/-- Dot product with `tilingAccept` computes `(1 / 2) * v[cDelta] - v[cErrA]`. -/
theorem dotProd_tilingAccept {v : List ℚ} (hv : v.length = uhatDim) :
    dotProd tilingAccept v = (1 / 2 : ℚ) * v.getD cDelta 0 - v.getD cErrA 0 := by
  unfold tilingAccept
  rw [dotProd_linCombRow uhatDim _ _ hv (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

/-- Stage-by-stage decomposition of folding `tilingTailLayers strictWalls`. -/
theorem foldl_tilingTailLayers (strictWalls : Bool) (vs1 : List (List ℚ)) :
    (tilingTailLayers strictWalls).foldl (fun acc L ↦ L.eval acc) vs1 =
      let vs2 := [cProd, cBadBit, cS0, cS1, cS2].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (shiftToHashLayer.eval vs1)
      let vs3A := [cS0, cS1, cS3, cS4].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (prevHashAttnLayer.eval vs2)
      let vs3B := [cS0, cS1, cS2, cS3, cS4].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (prevHashEval1Layer.eval vs3A)
      let vs3C := [cS1, cS2].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (prevHashEval2Layer.eval vs3B)
      let vs4A := [cS0, cS2, cS3, cS4, cS5].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (vertMatchAttnLayer.eval vs3C)
      let vs4B := [cS1, cS2, cS3, cS4, cS5].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (vertBorderEval1Layer.eval vs4A)
      let vs4C := [cS1, cS2, cS3, cS4, cS5, cS6].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
        ((vertBorderEval2Layer strictWalls).eval vs4B)
      let vs4D := [cS0, cS1, cS2].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc)
        ((vertFinishEtopPrep1Layer strictWalls).eval vs4C)
      let vs4E := [cS0, cS1].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (etopPrep2Layer.eval vs4D)
      let vs4F := [cS2].foldl
        (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (etopPrep3Layer.eval vs4E)
      finalAggAttnLayer.eval (etopAttnLayer.eval vs4F) := by
  unfold tilingTailLayers
  simp only [List.foldl_cons, List.foldl_nil, UHATLayer.eval_attn, UHATLayer.eval_relu]

/-- Explicit structure of `tilingToUHAT strictWalls inst` on valid instances. -/
theorem tilingToUHAT_of_valid (strictWalls : Bool) (inst : ExpTilingInstance)
    (hn : 0 < inst.n) (hfin : inst.finalTile ∈ inst.tiles) :
    tilingToUHAT strictWalls inst =
      { alphSize := inst.tiles.length + 3
        embDim := uhatDim
        emb := tilingEmb inst
        layers := (List.replicate inst.n hornerStepLayers).flatten ++ tilingTailLayers strictWalls
        accept := tilingAccept
        outputPos := .last } := by
  unfold tilingToUHAT
  simp [hn, hfin]

/-- On invalid instances, `tilingToUHAT strictWalls inst` collapses to `emptyUHAT 1`. -/
theorem tilingToUHAT_of_invalid (strictWalls : Bool) (inst : ExpTilingInstance)
    (h : ¬(0 < inst.n ∧ inst.finalTile ∈ inst.tiles)) :
    tilingToUHAT strictWalls inst = emptyUHAT 1 := by
  have hcond : (decide (0 < inst.n) && decide (inst.finalTile ∈ inst.tiles)) = false := by
    rw [Bool.eq_false_iff]; intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact h hc
  unfold tilingToUHAT
  simp [hcond]

/-- Alphabet size of `tilingToUHAT strictWalls inst` on valid instances. -/
theorem tilingToUHAT_alphSize_of_valid (strictWalls : Bool) (inst : ExpTilingInstance)
    (hn : 0 < inst.n) (hfin : inst.finalTile ∈ inst.tiles) :
    (tilingToUHAT strictWalls inst).alphSize = inst.tiles.length + 3 := by
  rw [tilingToUHAT_of_valid strictWalls inst hn hfin]

/-- Acceptance vector of `tilingToUHAT strictWalls inst` on valid instances. -/
theorem tilingToUHAT_accept_of_valid (strictWalls : Bool) (inst : ExpTilingInstance)
    (hn : 0 < inst.n) (hfin : inst.finalTile ∈ inst.tiles) :
    (tilingToUHAT strictWalls inst).accept = tilingAccept := by
  rw [tilingToUHAT_of_valid strictWalls inst hn hfin]

/-- Output position of `tilingToUHAT strictWalls inst` on valid instances. -/
theorem tilingToUHAT_outputPos_of_valid (strictWalls : Bool) (inst : ExpTilingInstance)
    (hn : 0 < inst.n) (hfin : inst.finalTile ∈ inst.tiles) :
    (tilingToUHAT strictWalls inst).outputPos = .last := by
  rw [tilingToUHAT_of_valid strictWalls inst hn hfin]

/-! ### Structural Well-Formedness & Mask/Tie-Break Properties -/

private theorem layersWellFormed_append {d : ℕ} {ls₁ ls₂ : List UHATLayer}
    (h₁ : LayersWellFormed d ls₁) (h₂ : LayersWellFormed (layersOutDim d ls₁) ls₂) :
    LayersWellFormed d (ls₁ ++ ls₂) := by
  induction ls₁ generalizing d with
  | nil => exact h₂
  | cons L ls ih =>
    rcases h₁ with ⟨hL, hin, hrest⟩
    exact ⟨hL, hin, ih hrest h₂⟩

private theorem layersOutDim_append (d : ℕ) (ls₁ ls₂ : List UHATLayer) :
    layersOutDim d (ls₁ ++ ls₂) = layersOutDim (layersOutDim d ls₁) ls₂ := by
  induction ls₁ generalizing d with
  | nil => rfl
  | cons L ls ih => exact ih L.outDim

private theorem wellFormed_mkLayer28 (q k : AffineMap)
    (hq : q.WellFormed ∧ q.inDim = uhatDim ∧ q.outDim = uhatDim)
    (hk : k.WellFormed ∧ k.inDim = uhatDim ∧ k.outDim = uhatDim)
    (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) :
    (mkLayer28 q k ov).WellFormed := by
  refine ⟨show 0 < uhatDim by decide, show 0 < uhatDim by decide,
    hq.1, hq.2.1, hq.2.2, hk.1, hk.2.1, hk.2.2, ?_, rfl, ?_⟩
  · exact wellFormed_mkAffine (2 * uhatDim) (mkRows28 ov) (by decide) (by simp)
  · simp

private theorem wellFormed_mkShiftLayer28 (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) :
    (mkShiftLayer28 ov).WellFormed :=
  wellFormed_mkLayer28 _ _
    ⟨wellFormed_zeroAffine uhatDim (by decide), rfl, rfl⟩
    ⟨wellFormed_zeroAffine uhatDim (by decide), rfl, rfl⟩ ov

private theorem wellFormed_mkQK28 (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) :
    (mkQK28 ov).WellFormed ∧ (mkQK28 ov).inDim = uhatDim ∧ (mkQK28 ov).outDim = uhatDim :=
  ⟨wellFormed_mkAffine uhatDim _ (by decide) (by simp), rfl, by simp [mkQK28]⟩

private theorem lwf_attn {A : UHALayer} {ls : List UHATLayer}
    (hA : A.WellFormed) (hin : A.inDim = uhatDim) (hout : A.outDim = uhatDim)
    (hls : LayersWellFormed uhatDim ls) :
    LayersWellFormed uhatDim (.attn A :: ls) :=
  ⟨hA, hin, by simpa [hout] using hls⟩

private theorem lwf_relu {k : ℕ} {ls : List UHATLayer} (hk : k < uhatDim)
    (hls : LayersWellFormed uhatDim ls) :
    LayersWellFormed uhatDim (.relu uhatDim k :: ls) :=
  ⟨⟨by decide, hk⟩, rfl, hls⟩

private theorem layersWellFormed_hornerStep :
    LayersWellFormed uhatDim hornerStepLayers ∧
    layersOutDim uhatDim hornerStepLayers = uhatDim :=
  ⟨lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl (lwf_relu (by decide) trivial), rfl⟩

private theorem layersWellFormed_replicate_horner (n : ℕ) :
    LayersWellFormed uhatDim (List.replicate n hornerStepLayers).flatten ∧
    layersOutDim uhatDim (List.replicate n hornerStepLayers).flatten = uhatDim := by
  induction n with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    refine ⟨layersWellFormed_append layersWellFormed_hornerStep.1
      (by rw [layersWellFormed_hornerStep.2]; exact ih.1), ?_⟩
    rw [layersOutDim_append, layersWellFormed_hornerStep.2, ih.2]

private theorem layersWellFormed_tail (strictWalls : Bool) :
    LayersWellFormed uhatDim (tilingTailLayers strictWalls) ∧
    layersOutDim uhatDim (tilingTailLayers strictWalls) = uhatDim := by
  unfold tilingTailLayers
  refine ⟨?_, rfl⟩
  exact lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_relu (by decide) <| lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkLayer28 _ _ (wellFormed_mkQK28 _) (wellFormed_mkQK28 _) _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkLayer28 _ _ (wellFormed_mkQK28 _) (wellFormed_mkQK28 _) _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_relu (by decide) <| lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <| lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkShiftLayer28 _) rfl rfl <|
    lwf_relu (by decide) <|
    lwf_attn (wellFormed_mkLayer28 _ _ (wellFormed_mkQK28 _) (wellFormed_mkQK28 _) _) rfl rfl <|
    lwf_attn (wellFormed_mkLayer28 _ _ (wellFormed_mkQK28 _) (wellFormed_mkQK28 _) _) rfl rfl
      trivial

/-- Every `tilingToUHAT strictWalls inst` is well-formed. -/
theorem wellFormed_tilingToUHAT (strictWalls : Bool) (inst : ExpTilingInstance) :
    (tilingToUHAT strictWalls inst).WellFormed := by
  unfold tilingToUHAT
  split_ifs with hc
  · have hH := layersWellFormed_replicate_horner inst.n
    have hT := layersWellFormed_tail strictWalls
    refine ⟨Nat.add_pos_right _ (by decide), show 0 < uhatDim by decide, ?_, ?_, ?_, ?_⟩
    · simp [tilingEmb]
    · intro v hv
      simp only [tilingEmb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hv
      rcases hv with (rfl | rfl | rfl) | ⟨t, _, rfl⟩
      · rfl
      · rfl
      · rfl
      · rfl
    · exact layersWellFormed_append hH.1 (by rw [hH.2]; exact hT.1)
    · simp only [UHAT.outDim_eq_layersOutDim, layersOutDim_append, hH.2, hT.2, tilingAccept,
        length_linCombRow]
  · exact wellFormed_emptyUHAT Nat.one_pos

/-- Every attention layer of `tilingToUHAT strictWalls inst` uses `Mask.strictFuture` and
`TieBreak.rightmost`. -/
theorem usesOnlyMaskTie_tilingToUHAT (strictWalls : Bool) (inst : ExpTilingInstance) :
    (tilingToUHAT strictWalls inst).UsesOnlyMaskTie .strictFuture .rightmost := by
  unfold tilingToUHAT
  split_ifs
  · intro L hL A hEq
    subst hEq
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hL
    rcases hL with ⟨l, ⟨_, rfl⟩, hmem⟩ | hmem
    · simp only [hornerStepLayers, List.mem_cons, List.not_mem_nil, or_false,
        UHATLayer.attn.injEq, reduceCtorEq] at hmem
      rw [hmem]; exact ⟨rfl, rfl⟩
    · simp only [tilingTailLayers, List.mem_cons, List.not_mem_nil, or_false, false_or,
        UHATLayer.attn.injEq, reduceCtorEq] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl⟩
  · intro L hL A hEq
    simp [emptyUHAT_layers] at hL

/-- Every `binaryCounterUHAT n` is well-formed. -/
theorem wellFormed_binaryCounterUHAT (n : ℕ) : (binaryCounterUHAT n).WellFormed :=
  wellFormed_tilingToUHAT true (binaryCounterTiling n)

/-! ### Polynomial-Time Computability & Linear Size Bounds -/

private theorem pt_natToRat :
    ComputableInPolyTime (fun k : ℕ ↦ (k : ℚ)) encNat encRat := by
  have hbits : ComputableInPolyTime (fun k : ℕ ↦ encNat k) encNat encBits :=
    polyTime_of_enc_eq ComputableInPolyTime.id' (fun _ ↦ rfl)
  have hlist : ComputableInPolyTime (fun k : ℕ ↦ encNat k) encNat (encList encBool) :=
    comp_of_fun_eq ComputableInPolyTime.bitsToList hbits (fun _ ↦ rfl)
  have hcons : ComputableInPolyTime (fun k : ℕ ↦ false :: encNat k) encNat (encList encBool) :=
    comp_of_fun_eq (ComputableInPolyTime.cons encBool)
      ((ComputableInPolyTime.const false).prod hlist) (fun _ ↦ rfl)
  have hraw : ComputableInPolyTime (fun k : ℕ ↦ false :: encNat k) encNat encBits :=
    comp_of_fun_eq ComputableInPolyTime.listToBits hcons (fun _ ↦ rfl)
  have hpair : ComputableInPolyTime (fun k : ℕ ↦ (false :: encNat k, (1 : ℕ)))
      encNat (encPair encBits encNat) :=
    hraw.prod (ComputableInPolyTime.const (1 : ℕ))
  refine polyTime_of_enc_eq hpair (fun k ↦ ?_)
  simp only [encRat_apply, encRatData, Rat.num_natCast, Rat.den_natCast]
  rfl

private theorem pt_embTile :
    ComputableInPolyTime (fun p : WangTile × WangTile ↦ embTile p.1 p.2)
      (encPair encWangTile encWangTile) (encList encRat) := by
  let eWW := encPair encWangTile encWangTile
  have hTFin : ComputableInPolyTime (fun p : WangTile × WangTile ↦ p.1) eWW encWangTile :=
    ComputableInPolyTime.fst encWangTile encWangTile
  have hT : ComputableInPolyTime (fun p : WangTile × WangTile ↦ p.2) eWW encWangTile :=
    ComputableInPolyTime.snd encWangTile encWangTile
  have hUnpack : ComputableInPolyTime
      (fun t : WangTile ↦ (t.top, (t.bottom, (t.left, t.right))))
      encWangTile (encPair encNat (encPair encNat (encPair encNat encNat))) :=
    polyTime_of_enc_eq ComputableInPolyTime.id'
      (fun _ ↦ by simp [encWangTile_apply, Cslib.WangTile.equivProd])
  have hU : ComputableInPolyTime
      (fun p : WangTile × WangTile ↦ (p.2.top, (p.2.bottom, (p.2.left, p.2.right))))
      eWW (encPair encNat (encPair encNat (encPair encNat encNat))) :=
    comp_of_fun_eq hUnpack hT (fun _ ↦ rfl)
  have hTop : ComputableInPolyTime (fun p : WangTile × WangTile ↦ p.2.top) eWW encNat :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hU (fun _ ↦ rfl)
  have hR1 := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hU (fun _ ↦ rfl)
  have hBot : ComputableInPolyTime (fun p : WangTile × WangTile ↦ p.2.bottom) eWW encNat :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hR1 (fun _ ↦ rfl)
  have hR2 := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hR1 (fun _ ↦ rfl)
  have hLeft : ComputableInPolyTime (fun p : WangTile × WangTile ↦ p.2.left) eWW encNat :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hR2 (fun _ ↦ rfl)
  have hRight : ComputableInPolyTime (fun p : WangTile × WangTile ↦ p.2.right) eWW encNat :=
    comp_of_fun_eq (ComputableInPolyTime.snd _ _) hR2 (fun _ ↦ rfl)
  have mk01 : ∀ {f : WangTile × WangTile → ℕ},
      ComputableInPolyTime f eWW encNat →
      ComputableInPolyTime (fun p ↦ if f p = 0 then (0 : ℚ) else 1) eWW encRat := by
    intro f hf
    have hdec := hf.decide_eq' (ComputableInPolyTime.const (0 : ℕ))
    simpa [decide_eq_true_eq] using
      ComputableInPolyTime.ite' hdec (ComputableInPolyTime.const (0 : ℚ))
        (ComputableInPolyTime.const (1 : ℚ))
  have hIsFin : ComputableInPolyTime (fun p : WangTile × WangTile ↦
      if p.2 = p.1 then (1 : ℚ) else 0) eWW encRat := by
    have hdec := hT.decide_eq' hTFin
    simpa [decide_eq_true_eq] using
      ComputableInPolyTime.ite' hdec (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.const (0 : ℚ))
  have hcons {f : WangTile × WangTile → ℚ} {g : WangTile × WangTile → List ℚ}
      (hf : ComputableInPolyTime f eWW encRat)
      (hg : ComputableInPolyTime g eWW (encList encRat)) :
      ComputableInPolyTime (fun p ↦ f p :: g p) eWW (encList encRat) :=
    comp_of_fun_eq (ComputableInPolyTime.cons encRat) (hf.prod hg) (fun _ ↦ rfl)
  have htail : ComputableInPolyTime (fun _ : WangTile × WangTile ↦
      ([1, 0, 0,  0, 0, 1, 0,  0, 0, 0, 0,  0, 0, 0, 0] : List ℚ)) eWW (encList encRat) :=
    ComputableInPolyTime.const _
  exact hcons (ComputableInPolyTime.const 0) <|
    hcons (ComputableInPolyTime.const 0) <|
    hcons (ComputableInPolyTime.const 0) <|
    hcons (ComputableInPolyTime.const 1) <|
    hcons (comp_of_fun_eq pt_natToRat hTop fun _ ↦ rfl) <|
    hcons (comp_of_fun_eq pt_natToRat hBot fun _ ↦ rfl) <|
    hcons (comp_of_fun_eq pt_natToRat hLeft fun _ ↦ rfl) <|
    hcons (comp_of_fun_eq pt_natToRat hRight fun _ ↦ rfl) <|
    hcons (mk01 hTop) <|
    hcons (mk01 hBot) <|
    hcons (mk01 hLeft) <|
    hcons (mk01 hRight) <|
    hcons hIsFin htail

private theorem pt_flatten_replicate_const {α : Type} {eα : α ↪ List Bool} (blk : List α) :
    ComputableInPolyTime (fun n : ℕ ↦ (List.replicate n blk).flatten) encUnary (encList eα) := by
  have hrep : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n blk)
      encUnary (encList (encList eα)) :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id' (ComputableInPolyTime.const blk)
  have hflat : ComputableInPolyTime (fun ls : List (List α) ↦ ls.flatten)
      (encList (encList eα)) (encList eα) := by
    have h := ComputableInPolyTime.flatMapWithInput
      (f := fun (_ : List (List α)) (x : List α) ↦ x)
      (ComputableInPolyTime.id' (encIn := encList (encList eα)))
      (ComputableInPolyTime.snd (encList (encList eα)) (encList eα))
    refine polyTime_of_enc_eq h fun ls ↦ by simp
  exact comp_of_fun_eq hflat hrep (fun _ ↦ rfl)

/-- `tilingToUHAT strictWalls` is computable in polynomial time. -/
theorem polyTime_tilingToUHAT (strictWalls : Bool) :
    ComputableInPolyTime (tilingToUHAT strictWalls) encExpTilingInstance encUHAT := by
  have hUnpack : ComputableInPolyTime
      (fun I : ExpTilingInstance ↦ (I.n, (I.tiles, I.finalTile)))
      encExpTilingInstance (encPair encUnary (encPair (encList encWangTile) encWangTile)) :=
    polyTime_of_enc_eq ComputableInPolyTime.id'
      (fun _ ↦ by simp [encExpTilingInstance_apply])
  have hN : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.n)
      encExpTilingInstance encUnary :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hUnpack (fun _ ↦ rfl)
  have hR := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hUnpack (fun _ ↦ rfl)
  have hTiles : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles)
      encExpTilingInstance (encList encWangTile) :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hR (fun _ ↦ rfl)
  have hFin : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.finalTile)
      encExpTilingInstance encWangTile :=
    comp_of_fun_eq (ComputableInPolyTime.snd _ _) hR (fun _ ↦ rfl)
  have hCond : ComputableInPolyTime
      (fun I : ExpTilingInstance ↦ decide (0 < I.n) && decide (I.finalTile ∈ I.tiles))
      encExpTilingInstance encBool := by
    have hPos : ComputableInPolyTime (fun I : ExpTilingInstance ↦ decide (0 < I.n))
        encExpTilingInstance encBool :=
      ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hN
    have hMem : ComputableInPolyTime
        (fun I : ExpTilingInstance ↦ decide (I.finalTile ∈ I.tiles))
        encExpTilingInstance encBool := by
      have hany := ComputableInPolyTime.anyWithInput
        (test := fun (I : ExpTilingInstance) (t : WangTile) ↦ decide (t = I.finalTile))
        hTiles
        ((ComputableInPolyTime.snd encExpTilingInstance encWangTile).decide_eq'
          (comp_of_fun_eq hFin
            (ComputableInPolyTime.fst encExpTilingInstance encWangTile) fun _ ↦ rfl))
      exact polyTime_of_enc_eq hany fun I ↦ by
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.any_eq_true]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩
    exact comp_of_fun_eq ComputableInPolyTime.bool_and (hPos.prod hMem) (fun _ ↦ rfl)
  have hAlph : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles.length + 3)
      encExpTilingInstance encUnary := by
    have hlen : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles.length)
        encExpTilingInstance encUnary :=
      comp_of_fun_eq (ComputableInPolyTime.length_list encWangTile) hTiles (fun _ ↦ rfl)
    exact ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 3)
  have hEmb : ComputableInPolyTime tilingEmb encExpTilingInstance (encList (encList encRat)) := by
    have hmap : ComputableInPolyTime
        (fun I : ExpTilingInstance ↦ I.tiles.map (embTile I.finalTile))
        encExpTilingInstance (encList (encList encRat)) :=
      ComputableInPolyTime.mapWithInput hTiles
        (comp_of_fun_eq pt_embTile
          ((comp_of_fun_eq hFin (ComputableInPolyTime.fst _ _) fun _ ↦ rfl).prod
            (ComputableInPolyTime.snd _ _))
          (fun _ ↦ rfl))
    exact pt_listAppend (ComputableInPolyTime.const [embZero, embOne, embHash]) hmap
  have hLayers : ComputableInPolyTime
      (fun I : ExpTilingInstance ↦
        (List.replicate I.n hornerStepLayers).flatten ++ tilingTailLayers strictWalls)
      encExpTilingInstance (encList encUHATLayer) :=
    pt_listAppend (comp_of_fun_eq (pt_flatten_replicate_const hornerStepLayers) hN fun _ ↦ rfl)
      (ComputableInPolyTime.const (tilingTailLayers strictWalls))
  have hMain : ComputableInPolyTime
      (fun I : ExpTilingInstance ↦
        ({ alphSize := I.tiles.length + 3
           embDim := uhatDim
           emb := tilingEmb I
           layers := (List.replicate I.n hornerStepLayers).flatten ++ tilingTailLayers strictWalls
           accept := tilingAccept
           outputPos := .last } : UHAT))
      encExpTilingInstance encUHAT := by
    have hPack : ComputableInPolyTime
        (fun I : ExpTilingInstance ↦
          ((I.tiles.length + 3, uhatDim),
            (tilingEmb I,
              ((List.replicate I.n hornerStepLayers).flatten ++ tilingTailLayers strictWalls,
                (tilingAccept, OutputPos.last)))))
        encExpTilingInstance
        (encPair (encPair encUnary encUnary)
          (encPair (encList (encList encRat))
            (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))) :=
      (hAlph.prod (ComputableInPolyTime.const uhatDim)).prod
        (hEmb.prod (hLayers.prod
          ((ComputableInPolyTime.const tilingAccept).prod
            (ComputableInPolyTime.const OutputPos.last))))
    exact polyTime_of_enc_eq hPack (fun _ ↦ by simp [encUHAT_apply])
  exact ComputableInPolyTime.ite' hCond hMain (ComputableInPolyTime.const (emptyUHAT 1))

/-- `UHAT.reverse` is computable in polynomial time. -/
theorem polyTime_uhat_reverse : ComputableInPolyTime UHAT.reverse encUHAT encUHAT := by
  have hUnpack : ComputableInPolyTime
      (fun T : UHAT ↦ ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos)))))
      encUHAT
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat))
          (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))) :=
    polyTime_of_enc_eq ComputableInPolyTime.id' (fun _ ↦ by simp [encUHAT_apply])
  have hMaskFlip : ComputableInPolyTime Mask.flip encMask encMask := by
    have hId : ComputableInPolyTime (fun m : Mask ↦ m) encMask encMask :=
      ComputableInPolyTime.id'
    have h1 : ComputableInPolyTime
        (fun m : Mask ↦
          if decide (m = Mask.strictFuture) then Mask.strictPast
          else if decide (m = Mask.strictPast) then Mask.strictFuture
          else Mask.none) encMask encMask :=
      ComputableInPolyTime.ite'
        (hId.decide_eq' (ComputableInPolyTime.const Mask.strictFuture))
        (ComputableInPolyTime.const Mask.strictPast)
        (ComputableInPolyTime.ite'
          (hId.decide_eq' (ComputableInPolyTime.const Mask.strictPast))
          (ComputableInPolyTime.const Mask.strictFuture)
          (ComputableInPolyTime.const Mask.none))
    exact polyTime_of_enc_eq h1 (fun m ↦ by cases m <;> rfl)
  have hTbFlip : ComputableInPolyTime TieBreak.flip encTieBreak encTieBreak := by
    have hId : ComputableInPolyTime (fun tb : TieBreak ↦ tb) encTieBreak encTieBreak :=
      ComputableInPolyTime.id'
    have h1 : ComputableInPolyTime
        (fun tb : TieBreak ↦
          if decide (tb = TieBreak.leftmost) then TieBreak.rightmost else TieBreak.leftmost)
        encTieBreak encTieBreak :=
      ComputableInPolyTime.ite'
        (hId.decide_eq' (ComputableInPolyTime.const TieBreak.leftmost))
        (ComputableInPolyTime.const TieBreak.rightmost)
        (ComputableInPolyTime.const TieBreak.leftmost)
    exact polyTime_of_enc_eq h1 (fun tb ↦ by cases tb <;> rfl)
  have hPosFlip : ComputableInPolyTime OutputPos.flip encOutputPos encOutputPos := by
    have hId : ComputableInPolyTime (fun p : OutputPos ↦ p) encOutputPos encOutputPos :=
      ComputableInPolyTime.id'
    have h1 : ComputableInPolyTime
        (fun p : OutputPos ↦
          if decide (p = OutputPos.first) then OutputPos.last else OutputPos.first)
        encOutputPos encOutputPos :=
      ComputableInPolyTime.ite'
        (hId.decide_eq' (ComputableInPolyTime.const OutputPos.first))
        (ComputableInPolyTime.const OutputPos.last)
        (ComputableInPolyTime.const OutputPos.first)
    exact polyTime_of_enc_eq h1 (fun p ↦ by cases p <;> rfl)
  have hUhaRev : ComputableInPolyTime
      (fun L : UHALayer ↦ { L with mask := L.mask.flip, tieBreak := L.tieBreak.flip })
      encUHALayer encUHALayer := by
    have hU : ComputableInPolyTime
        (fun L : UHALayer ↦
          ((L.inDim, L.outDim), ((L.query, L.key), (L.outMap, (L.mask, L.tieBreak)))))
        encUHALayer
        (encPair (encPair encUnary encUnary)
          (encPair (encPair encAffineMap encAffineMap)
            (encPair encAffineMap (encPair encMask encTieBreak)))) :=
      polyTime_of_enc_eq ComputableInPolyTime.id'
        (fun _ ↦ by simp [encUHALayer_apply])
    have hDims := comp_of_fun_eq (ComputableInPolyTime.fst _ _) hU (fun _ ↦ rfl)
    have hR0 := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hU (fun _ ↦ rfl)
    have hQK := comp_of_fun_eq (ComputableInPolyTime.fst _ _) hR0 (fun _ ↦ rfl)
    have hRest := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hR0 (fun _ ↦ rfl)
    have hOut := comp_of_fun_eq (ComputableInPolyTime.fst _ _) hRest (fun _ ↦ rfl)
    have hMT := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hRest (fun _ ↦ rfl)
    have hM := comp_of_fun_eq hMaskFlip
      (comp_of_fun_eq (ComputableInPolyTime.fst _ _) hMT fun _ ↦ rfl) (fun _ ↦ rfl)
    have hTb := comp_of_fun_eq hTbFlip
      (comp_of_fun_eq (ComputableInPolyTime.snd _ _) hMT fun _ ↦ rfl) (fun _ ↦ rfl)
    exact polyTime_of_enc_eq (hDims.prod (hQK.prod (hOut.prod (hM.prod hTb))))
      (fun _ ↦ by simp [encUHALayer_apply])
  have hLayerRev : ComputableInPolyTime UHATLayer.reverse encUHATLayer encUHATLayer := by
    have hU : ComputableInPolyTime
        (fun L : UHATLayer ↦ match L with
          | .attn A => Sum.inl A
          | .relu d k => Sum.inr (d, k))
        encUHATLayer (encSum encUHALayer (encPair encUnary encUnary)) :=
      polyTime_of_enc_eq ComputableInPolyTime.id'
        (fun L ↦ by cases L <;> simp)
    have hLeft : ComputableInPolyTime
        (fun A : UHALayer ↦
          UHATLayer.attn { A with mask := A.mask.flip, tieBreak := A.tieBreak.flip })
        encUHALayer encUHATLayer :=
      polyTime_of_enc_eq
        (comp_of_fun_eq (ComputableInPolyTime.sumInl encUHALayer (encPair encUnary encUnary))
          hUhaRev fun _ ↦ rfl)
        (fun _ ↦ by simp)
    have hRight : ComputableInPolyTime (fun p : ℕ × ℕ ↦ UHATLayer.relu p.1 p.2)
        (encPair encUnary encUnary) encUHATLayer :=
      polyTime_of_enc_eq (ComputableInPolyTime.sumInr encUHALayer (encPair encUnary encUnary))
        (fun _ ↦ by simp)
    have hElim := ComputableInPolyTime.sumElim hLeft hRight
    exact comp_of_fun_eq hElim hU (fun L ↦ by cases L <;> rfl)
  have hDims := comp_of_fun_eq (ComputableInPolyTime.fst _ _) hUnpack (fun _ ↦ rfl)
  have hR1 := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hUnpack (fun _ ↦ rfl)
  have hEmb := comp_of_fun_eq (ComputableInPolyTime.fst _ _) hR1 (fun _ ↦ rfl)
  have hR2 := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hR1 (fun _ ↦ rfl)
  have hLayers := comp_of_fun_eq (ComputableInPolyTime.fst _ _) hR2 (fun _ ↦ rfl)
  have hTail := comp_of_fun_eq (ComputableInPolyTime.snd _ _) hR2 (fun _ ↦ rfl)
  have hAcc := comp_of_fun_eq (ComputableInPolyTime.fst _ _) hTail (fun _ ↦ rfl)
  have hPos := comp_of_fun_eq hPosFlip
    (comp_of_fun_eq (ComputableInPolyTime.snd _ _) hTail fun _ ↦ rfl) (fun _ ↦ rfl)
  have hLayersMap : ComputableInPolyTime (fun T : UHAT ↦ T.layers.map UHATLayer.reverse)
      encUHAT (encList encUHATLayer) :=
    ComputableInPolyTime.mapWithInput hLayers
      (comp_of_fun_eq hLayerRev (ComputableInPolyTime.snd encUHAT encUHATLayer) fun _ ↦ rfl)
  exact polyTime_of_enc_eq (hDims.prod (hEmb.prod (hLayersMap.prod (hAcc.prod hPos))))
    (fun _ ↦ by simp [encUHAT_apply])

private theorem length_encList_append_le {α : Type} (e : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList e (l₁ ++ l₂)).length ≤ (encList e l₁).length + (encList e l₂).length := by
  induction l₁ with
  | nil => simp [encList]
  | cons x xs ih =>
    simp only [List.cons_append, encList_cons, List.length_append]
    omega

private theorem length_encList_replicate_flatten_le {α : Type} (e : α ↪ List Bool)
    (n : ℕ) (blk : List α) :
    (encList e (List.replicate n blk).flatten).length ≤
      n * (encList e blk).length + 1 := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, encList_nil, List.length_nil]
    omega
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    have h1 := length_encList_append_le e blk (List.replicate n blk).flatten
    have h2 : (n + 1) * (encList e blk).length =
        (encList e blk).length + n * (encList e blk).length := by ring
    omega

private theorem length_le_length_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList]
  | cons x xs ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

/-- The encoding size of `binaryCounterUHAT n` grows linearly: `uhatSize (binaryCounterUHAT n) ≤
C * n + C` for a universal constant `C`. -/
theorem uhatSize_binaryCounterUHAT_le :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → uhatSize (binaryCounterUHAT n) ≤ C * n + C := by
  let cStep := (encList encUHATLayer hornerStepLayers).length
  let cTail := (encList encUHATLayer (tilingTailLayers true)).length
  let cEmb := (encList (encList encRat) (tilingEmb (binaryCounterTiling 1))).length
  let cAcc := (encList encRat tilingAccept).length
  let cPos := (encOutputPos OutputPos.last).length
  let cAlph := (encUnary (binaryCounterTiles.length + 3)).length
  let cDim := (encUnary uhatDim).length
  refine ⟨max (4 * cStep)
      (4 * cAlph + 4 * cDim + 4 * cEmb + 4 * cTail + 4 * cAcc + 4 * cPos + 40), fun n hn ↦ ?_⟩
  have hfin : binaryCounterFinalTile ∈ binaryCounterTiles := binaryCounterFinalTile_mem_tiles
  have hcond : (decide (0 < n) && decide (binaryCounterFinalTile ∈ binaryCounterTiles)) = true := by
    simp [hn, hfin]
  have hEmbEq : tilingEmb (binaryCounterTiling n) = tilingEmb (binaryCounterTiling 1) := rfl
  have hT : binaryCounterUHAT n =
      { alphSize := binaryCounterTiles.length + 3
        embDim := uhatDim
        emb := tilingEmb (binaryCounterTiling 1)
        layers := (List.replicate n hornerStepLayers).flatten ++ tilingTailLayers true
        accept := tilingAccept
        outputPos := .last } := by
    unfold binaryCounterUHAT tilingToUHAT
    simp only [binaryCounterTiling_n, binaryCounterTiling_tiles, binaryCounterTiling_finalTile,
      hcond, ↓reduceIte]
    rfl
  have hSize : uhatSize (binaryCounterUHAT n) =
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat))
          (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))
        ((binaryCounterTiles.length + 3, uhatDim),
          (tilingEmb (binaryCounterTiling 1),
            ((List.replicate n hornerStepLayers).flatten ++ tilingTailLayers true,
              (tilingAccept, OutputPos.last))))).length := by
    rw [uhatSize_eq_length, hT]; rfl
  rw [hSize]
  simp only [length_encPair]
  have hApp := length_encList_append_le encUHATLayer
    (List.replicate n hornerStepLayers).flatten (tilingTailLayers true)
  have hRep := length_encList_replicate_flatten_le encUHATLayer n hornerStepLayers
  set K := max (4 * cStep)
      (4 * cAlph + 4 * cDim + 4 * cEmb + 4 * cTail + 4 * cAcc + 4 * cPos + 40)
  have h1 : 4 * cStep ≤ K := le_max_left _ _
  have h2 : 4 * cAlph + 4 * cDim + 4 * cEmb + 4 * cTail + 4 * cAcc + 4 * cPos + 40 ≤ K :=
    le_max_right _ _
  have hmul : 4 * (n * cStep) ≤ K * n := by
    calc 4 * (n * cStep) = (4 * cStep) * n := by ring
      _ ≤ K * n := Nat.mul_le_mul_right n h1
  dsimp only [cStep, cTail, cEmb, cAcc, cPos, cAlph, cDim] at hmul h2 ⊢
  omega

/-- Lower bound: `n ≤ uhatSize (binaryCounterUHAT n)` for every `n > 0`. -/
theorem le_uhatSize_binaryCounterUHAT (n : ℕ) (hn : 0 < n) :
    n ≤ uhatSize (binaryCounterUHAT n) := by
  have hfin : binaryCounterFinalTile ∈ binaryCounterTiles := binaryCounterFinalTile_mem_tiles
  have hcond : (decide (0 < n) && decide (binaryCounterFinalTile ∈ binaryCounterTiles)) = true := by
    simp [hn, hfin]
  have hT : binaryCounterUHAT n =
      { alphSize := binaryCounterTiles.length + 3
        embDim := uhatDim
        emb := tilingEmb (binaryCounterTiling n)
        layers := (List.replicate n hornerStepLayers).flatten ++ tilingTailLayers true
        accept := tilingAccept
        outputPos := .last } := by
    unfold binaryCounterUHAT tilingToUHAT
    simp only [binaryCounterTiling_n, binaryCounterTiling_tiles, binaryCounterTiling_finalTile,
      hcond, ↓reduceIte]
  have hSize : uhatSize (binaryCounterUHAT n) =
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat))
          (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))
        ((binaryCounterTiles.length + 3, uhatDim),
          (tilingEmb (binaryCounterTiling n),
            ((List.replicate n hornerStepLayers).flatten ++ tilingTailLayers true,
              (tilingAccept, OutputPos.last))))).length := by
    rw [uhatSize_eq_length, hT]; rfl
  rw [hSize]
  simp only [length_encPair]
  have hL := length_le_length_encList encUHATLayer
    ((List.replicate n hornerStepLayers).flatten ++ tilingTailLayers true)
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul] at hL
  have hstep : hornerStepLayers.length = 2 := rfl
  rw [hstep] at hL
  omega

end Papers.arxiv_2510_19315
