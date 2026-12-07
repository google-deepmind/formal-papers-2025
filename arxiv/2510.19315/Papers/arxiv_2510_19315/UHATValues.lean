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
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Bit-Length Bounds for UHAT Computations (Proposition 11)

This module formalizes **Proposition 11 (`lem:UHAT-values`)** of `arXiv:2510.19315v3`:
every rational value occurring in the computation of a well-formed `UHAT` `T`—across all embedding
vectors, intermediate layer vectors, attention scores, and final acceptance dot products—has binary
encoding length bounded by a fixed quadratic polynomial in `uhatSize T`. Moreover, all intermediate
layer vector coordinates lie in an explicit fixed-precision rational grid `uhatValueGrid T` whose
common denominator `uhatCommonDen T` satisfies `uhatCommonDen T ≤ 2 ^ uhatSize T`.

## Main definitions

* `UHAT.evalUpTo`: sequence of vectors after the first `ℓ` layers of `T`.
* `uhatCommonDen`, `uhatNumBound`, `uhatValueGrid`: common denominator, numerator bound, and
  explicit finite rational grid containing all intermediate values of `T`.

## Main results

* `mem_uhatValueGrid_of_evalUpTo`: every intermediate vector coordinate belongs to
  `uhatValueGrid T`.
* `uhat_values_poly_bits` (**Proposition 11 `lem:UHAT-values`**): polynomial bit-length bound for
  all intermediate values, attention scores, and acceptance dot products of any well-formed `UHAT`.
-/

public section

namespace Papers.arxiv_2510_19315

open Turing.MultiTapeTM Polynomial

/-! ### Prefix Evaluation of UHAT Layers -/

/-- Sequence of rational vectors after evaluating the first `ℓ` layers of a `UHAT`. -/
@[expose] def UHAT.evalUpTo (T : UHAT) (w : List (Fin T.alphSize)) (ℓ : ℕ) : List (List ℚ) :=
  let vs₀ := w.map (fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0))
  (T.layers.take ℓ).foldl (fun vs L ↦ L.eval vs) vs₀

theorem UHAT.evalUpTo_zero (T : UHAT) (w : List (Fin T.alphSize)) :
    T.evalUpTo w 0 = w.map (fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0)) := rfl

theorem UHAT.evalUpTo_succ (T : UHAT) (w : List (Fin T.alphSize)) {ℓ : ℕ}
    (hℓ : ℓ < T.layers.length) :
    T.evalUpTo w (ℓ + 1) = (T.layers[ℓ]'hℓ).eval (T.evalUpTo w ℓ) := by
  unfold UHAT.evalUpTo
  rw [List.take_succ_eq_append_getElem hℓ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem UHAT.evalUpTo_length_layers (T : UHAT) (w : List (Fin T.alphSize)) :
    T.evalUpTo w T.layers.length = T.eval w := by
  simp [UHAT.evalUpTo, UHAT.eval_eq_foldl]

theorem UHAT.length_evalUpTo (T : UHAT) (w : List (Fin T.alphSize)) (ℓ : ℕ) :
    (T.evalUpTo w ℓ).length = w.length := by
  unfold UHAT.evalUpTo
  suffices h : ∀ (ls : List UHATLayer) (vs : List (List ℚ)),
      (ls.foldl (fun acc L ↦ L.eval acc) vs).length = vs.length by
    rw [h, List.length_map]
  intro ls
  induction ls with
  | nil => intro vs; rfl
  | cons L ls ih => intro vs; simp only [List.foldl_cons, ih, UHATLayer.length_eval]

private theorem layersWellFormed_take {d : ℕ} {ls : List UHATLayer}
    (h : LayersWellFormed d ls) (ℓ : ℕ) : LayersWellFormed d (ls.take ℓ) := by
  induction ls generalizing d ℓ with
  | nil => simp
  | cons L ls ih =>
    cases ℓ with
    | zero => trivial
    | succ ℓ =>
      rcases h with ⟨hL, hin, hrest⟩
      exact ⟨hL, hin, ih hrest ℓ⟩

private theorem layersWellFormed_getElem {d : ℕ} {ls : List UHATLayer}
    (h : LayersWellFormed d ls) {ℓ : ℕ} (hℓ : ℓ < ls.length) :
    (ls[ℓ]'hℓ).WellFormed ∧ (ls[ℓ]'hℓ).inDim = layersOutDim d (ls.take ℓ) := by
  induction ls generalizing d ℓ with
  | nil => simp at hℓ
  | cons L ls ih =>
    rcases h with ⟨hL, hin, hrest⟩
    cases ℓ with
    | zero => exact ⟨hL, hin⟩
    | succ ℓ =>
      simpa [List.take_succ_cons] using ih hrest (Nat.lt_of_succ_lt_succ hℓ)

private theorem layersOutDim_take_succ (d : ℕ) (ls : List UHATLayer) {ℓ : ℕ} (hℓ : ℓ < ls.length) :
    layersOutDim d (ls.take (ℓ + 1)) = (ls[ℓ]'hℓ).outDim := by
  induction ls generalizing d ℓ with
  | nil => simp at hℓ
  | cons L ls ih =>
    cases ℓ with
    | zero => simp
    | succ ℓ =>
      simpa [List.take_succ_cons] using ih L.outDim (Nat.lt_of_succ_lt_succ hℓ)

theorem UHAT.evalUpTo_vec_length (T : UHAT) (hT : T.WellFormed) (w : List (Fin T.alphSize))
    {ℓ : ℕ} (hℓ : ℓ ≤ T.layers.length) :
    ∀ v ∈ T.evalUpTo w ℓ, v.length = layersOutDim T.embDim (T.layers.take ℓ) := by
  rcases hT with ⟨_, _, hembLen, hembDim, hls, _⟩
  induction ℓ with
  | zero =>
    intro v hv
    simp only [UHAT.evalUpTo_zero, List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    have ha : a.val < T.emb.length := by omega
    rw [getD_eq_getElem _ _ ha]
    exact hembDim _ (List.getElem_mem ha)
  | succ ℓ ih =>
    have hlt : ℓ < T.layers.length := by omega
    rw [UHAT.evalUpTo_succ T w hlt, layersOutDim_take_succ T.embDim T.layers hlt]
    obtain ⟨hLwf, hLin⟩ := layersWellFormed_getElem hls hlt
    intro v hv
    cases hL : T.layers[ℓ]'hlt with
    | attn A =>
      rw [hL] at hv hLwf
      simp only [UHATLayer.eval_attn, A.mem_eval_iff] at hv
      obtain ⟨i, _, rfl⟩ := hv
      rw [AffineMap.length_eval A.outMap hLwf.2.2.2.2.2.2.2.2.1, hLwf.2.2.2.2.2.2.2.2.2.2]
      rfl
    | relu d k =>
      rw [hL] at hv hLwf hLin
      simp only [UHATLayer.eval_relu, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rw [applyReLUAt_length]
      exact (ih (by omega) u hu).trans hLin.symm

/-! ### Common Denominator and Encoding-Length Primitives -/

/-- Product of all denominators of a list of rational numbers. -/
@[expose] def prodDen (qs : List ℚ) : ℕ :=
  qs.foldl (fun acc q ↦ acc * q.den) 1

private theorem prodDen_foldl_mul (qs : List ℚ) (a : ℕ) :
    qs.foldl (fun acc q ↦ acc * q.den) a = a * prodDen qs := by
  induction qs generalizing a with
  | nil => simp [prodDen]
  | cons q qs ih =>
    simp only [prodDen, List.foldl_cons, Nat.one_mul]
    rw [ih (a * q.den), ih q.den, Nat.mul_assoc]

/-- Product of denominators of the empty list is `1`. -/
@[simp] theorem prodDen_nil : prodDen [] = 1 := rfl

theorem prodDen_cons (q : ℚ) (qs : List ℚ) : prodDen (q :: qs) = q.den * prodDen qs := by
  simp only [prodDen, List.foldl_cons, Nat.one_mul]
  exact prodDen_foldl_mul qs q.den

theorem prodDen_append (qs₁ qs₂ : List ℚ) : prodDen (qs₁ ++ qs₂) = prodDen qs₁ * prodDen qs₂ := by
  induction qs₁ with
  | nil => simp [prodDen]
  | cons q qs₁ ih => simp [prodDen_cons, ih, Nat.mul_assoc]

theorem prodDen_pos (qs : List ℚ) : 0 < prodDen qs := by
  induction qs with
  | nil => simp [prodDen]
  | cons q qs ih => rw [prodDen_cons]; exact Nat.mul_pos q.den_pos ih

theorem den_dvd_prodDen {q : ℚ} {qs : List ℚ} (hq : q ∈ qs) : q.den ∣ prodDen qs := by
  induction qs with
  | nil => simp at hq
  | cons x xs ih =>
    rw [prodDen_cons]
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hmem) _

theorem prodDen_le_two_pow_sum (qs : List ℚ) :
    prodDen qs ≤ 2 ^ (qs.map fun q ↦ (encRat q).length).sum := by
  induction qs with
  | nil => simp [prodDen]
  | cons q qs ih =>
    rw [prodDen_cons, List.map_cons, List.sum_cons, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt (den_lt_two_pow_length_encRat q)) ih

private theorem sum_length_le_encList {α : Type} (e : α ↪ List Bool) (xs : List α) :
    (xs.map fun x ↦ (e x).length).sum ≤ (encList e xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    omega

private theorem length_le_encList_of_mem {α : Type} (e : α ↪ List Bool) {x : α} {xs : List α}
    (hx : x ∈ xs) : (e x).length ≤ (encList e xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem length_le_encList {α : Type} (e : α ↪ List Bool) (xs : List α) :
    xs.length ≤ (encList e xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega

private theorem sum_encRat_flatten_le (xss : List (List ℚ)) :
    (xss.flatten.map fun q ↦ (encRat q).length).sum ≤ (encList (encList encRat) xss).length := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, encList_cons,
      List.length_append, length_frame]
    have h1 := sum_length_le_encList encRat xs
    omega

/-- All rational entries appearing in an `AffineMap` (matrix entries followed by bias entries). -/
@[expose] def affineRats (f : AffineMap) : List ℚ :=
  f.matrix.flatten ++ f.bias

/-- Product of all denominators appearing in an `AffineMap`. -/
@[expose] def affineDen (f : AffineMap) : ℕ :=
  prodDen (affineRats f)

theorem affineDen_pos (f : AffineMap) : 0 < affineDen f := prodDen_pos (affineRats f)

private theorem sum_encRat_affineRats_le (f : AffineMap) :
    ((affineRats f).map fun q ↦ (encRat q).length).sum ≤ (encAffineMap f).length := by
  have hlen : (encAffineMap f).length =
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat)) (encList encRat))
        ((f.inDim, f.outDim), (f.matrix, f.bias))).length := rfl
  rw [hlen]
  simp only [affineRats, List.map_append, List.sum_append, length_encPair]
  have h1 := sum_encRat_flatten_le f.matrix
  have h2 := sum_length_le_encList encRat f.bias
  omega

theorem affineDen_le_two_pow (f : AffineMap) : affineDen f ≤ 2 ^ (encAffineMap f).length :=
  (prodDen_le_two_pow_sum _).trans (Nat.pow_le_pow_right (by norm_num) (sum_encRat_affineRats_le f))

private theorem length_encRat_le_encAffineMap {q : ℚ} {f : AffineMap} (hq : q ∈ affineRats f) :
    (encRat q).length ≤ (encAffineMap f).length := by
  have hmem : (encRat q).length ∈ (affineRats f).map (fun r ↦ (encRat r).length) :=
    List.mem_map.mpr ⟨q, hq, rfl⟩
  exact (List.le_sum_of_mem hmem).trans (sum_encRat_affineRats_le f)

/-- Output-map rationals contributed by a single `UHATLayer`. -/
@[expose] def layerOutRats : UHATLayer → List ℚ
  | .attn A => affineRats A.outMap
  | .relu _ _ => []

/-- Common denominator of all embeddings and layer output affine maps of a `UHAT`. -/
@[expose] def uhatCommonDen (T : UHAT) : ℕ :=
  prodDen (T.emb.flatten ++ T.layers.flatMap layerOutRats)

/-- Running common denominator after the first `ℓ` layers of a `UHAT`. -/
@[expose] def uhatLayerDen (T : UHAT) (ℓ : ℕ) : ℕ :=
  prodDen (T.emb.flatten ++ (T.layers.take ℓ).flatMap layerOutRats)

/-- Common denominator equals the product of all denominators in `T`'s embeddings and output
maps. -/
theorem uhatCommonDen_eq_prod_den (T : UHAT) :
    uhatCommonDen T = ((T.emb.flatten ++ T.layers.flatMap layerOutRats).map Rat.den).prod := by
  cases T
  have h : ∀ qs : List ℚ, prodDen qs = (qs.map Rat.den).prod := fun qs ↦ by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [prodDen_cons, ih]
  exact h _

theorem uhatCommonDen_pos (T : UHAT) : 0 < uhatCommonDen T :=
  prodDen_pos (T.emb.flatten ++ T.layers.flatMap layerOutRats)

theorem uhatLayerDen_pos (T : UHAT) (ℓ : ℕ) : 0 < uhatLayerDen T ℓ :=
  prodDen_pos (T.emb.flatten ++ (T.layers.take ℓ).flatMap layerOutRats)

theorem uhatLayerDen_dvd_commonDen (T : UHAT) (ℓ : ℕ) :
    uhatLayerDen T ℓ ∣ uhatCommonDen T := by
  have hsplit : T.layers = T.layers.take ℓ ++ T.layers.drop ℓ := (List.take_append_drop ℓ _).symm
  unfold uhatCommonDen uhatLayerDen
  conv_rhs => rw [hsplit, List.flatMap_append, ← List.append_assoc, prodDen_append]
  exact dvd_mul_right _ _

private theorem sum_encRat_layerOutRats_le (L : UHATLayer) :
    ((layerOutRats L).map fun q ↦ (encRat q).length).sum ≤ (encUHATLayer L).length := by
  cases L with
  | relu d k => simp [layerOutRats]
  | attn A =>
    have h1 : (encUHATLayer (.attn A)).length = (encSum encUHALayer (encPair encUnary encUnary)
        (Sum.inl A)).length := rfl
    have h2 : (encUHALayer A).length =
        (encPair (encPair encUnary encUnary)
          (encPair (encPair encAffineMap encAffineMap)
            (encPair encAffineMap (encPair encMask encTieBreak)))
          ((A.inDim, A.outDim), ((A.query, A.key), (A.outMap, (A.mask, A.tieBreak))))).length :=
      rfl
    have hsum : (encSum encUHALayer (encPair encUnary encUnary) (Sum.inl A)).length =
        (encUHALayer A).length + 1 := by simp [encSum]
    rw [h1, hsum, h2]
    simp only [layerOutRats, length_encPair]
    have hA := sum_encRat_affineRats_le A.outMap
    omega

private theorem sum_encRat_flatMap_layers_le (ls : List UHATLayer) :
    ((ls.flatMap layerOutRats).map fun q ↦ (encRat q).length).sum ≤
      (encList encUHATLayer ls).length := by
  induction ls with
  | nil => simp
  | cons L ls ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, encList_cons,
      List.length_append, length_frame]
    have hL := sum_encRat_layerOutRats_le L
    omega

private theorem uhatSize_eq_encPair_length (T : UHAT) :
    uhatSize T =
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat))
          (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))
        ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos))))).length := rfl

theorem uhatCommonDen_le_two_pow (T : UHAT) : uhatCommonDen T ≤ 2 ^ uhatSize T := by
  refine (prodDen_le_two_pow_sum _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [uhatSize_eq_encPair_length T]
  simp only [List.map_append, List.sum_append, length_encPair]
  have h1 := sum_encRat_flatten_le T.emb
  have h2 := sum_encRat_flatMap_layers_le T.layers
  omega

private theorem layers_length_le_uhatSize (T : UHAT) : T.layers.length ≤ uhatSize T := by
  rw [uhatSize_eq_encPair_length T]; simp only [length_encPair]
  have := length_le_encList encUHATLayer T.layers; omega

private theorem uha_inDim_le_enc (A : UHALayer) : A.inDim ≤ (encUHALayer A).length := by
  have h2 : (encUHALayer A).length =
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encAffineMap encAffineMap)
          (encPair encAffineMap (encPair encMask encTieBreak)))
        ((A.inDim, A.outDim), ((A.query, A.key), (A.outMap, (A.mask, A.tieBreak))))).length := rfl
  rw [h2]; simp only [length_encPair, encUnary_apply, List.length_replicate]; omega

private theorem attn_layer_bounds {T : UHAT} {A : UHALayer} (hA : UHATLayer.attn A ∈ T.layers) :
    A.inDim ≤ uhatSize T ∧
    (encAffineMap A.query).length ≤ uhatSize T ∧
    (encAffineMap A.key).length ≤ uhatSize T ∧
    (encAffineMap A.outMap).length ≤ uhatSize T := by
  have hL : (encUHATLayer (.attn A)).length ≤ (encList encUHATLayer T.layers).length :=
    length_le_encList_of_mem encUHATLayer hA
  have hL_le_S : (encUHATLayer (.attn A)).length ≤ uhatSize T := by
    rw [uhatSize_eq_encPair_length T]; simp only [length_encPair]; omega
  have hA_eq : (encUHATLayer (.attn A)).length = (encUHALayer A).length + 1 := by
    change (encSum encUHALayer (encPair encUnary encUnary) (Sum.inl A)).length = _
    simp [encSum]
  have hU_eq : (encUHALayer A).length =
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encAffineMap encAffineMap)
          (encPair encAffineMap (encPair encMask encTieBreak)))
        ((A.inDim, A.outDim), ((A.query, A.key), (A.outMap, (A.mask, A.tieBreak))))).length := rfl
  have hdim := uha_inDim_le_enc A
  rw [hA_eq, hU_eq] at hL_le_S
  simp only [length_encPair] at hL_le_S
  refine ⟨by rw [hU_eq] at hdim; simp only [length_encPair] at hdim; omega,
    by omega, by omega, by omega⟩

private theorem emb_rat_le_uhatSize {T : UHAT} {v : List ℚ} {q : ℚ}
    (hv : v ∈ T.emb) (hq : q ∈ v) : (encRat q).length ≤ uhatSize T := by
  have hmem : q ∈ T.emb.flatten := List.mem_flatten.mpr ⟨v, hv, hq⟩
  have h1 : (encRat q).length ≤ (T.emb.flatten.map fun r ↦ (encRat r).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨q, hmem, rfl⟩)
  have h2 := sum_encRat_flatten_le T.emb
  rw [uhatSize_eq_encPair_length T]; simp only [length_encPair]; omega

private theorem accept_bounds (T : UHAT) :
    T.accept.length ≤ uhatSize T ∧
    prodDen T.accept ≤ 2 ^ uhatSize T ∧
    ∀ q ∈ T.accept, (encRat q).length ≤ uhatSize T := by
  have hsum := sum_length_le_encList encRat T.accept
  have hlen := length_le_encList encRat T.accept
  have hacc_le : (encList encRat T.accept).length ≤ uhatSize T := by
    rw [uhatSize_eq_encPair_length T]; simp only [length_encPair]; omega
  refine ⟨by omega,
    (prodDen_le_two_pow_sum _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
    fun q hq ↦ (length_le_encList_of_mem encRat hq).trans hacc_le⟩

/-! ### Fixed-Denominator Rational Arithmetic Bounds -/

/-- Predicate expressing that `q : ℚ` can be written as `z / D` for some integer `z`. -/
@[expose] def HasDen (D : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, q = (z : ℚ) / (D : ℚ)

private theorem hasDen_zero (D : ℕ) : HasDen D 0 := ⟨0, by simp⟩

private theorem hasDen_of_den_dvd {D : ℕ} (hD : 0 < D) {q : ℚ} (hd : q.den ∣ D) : HasDen D q := by
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hk; omega
  refine ⟨q.num * (k : ℤ), ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hkpos.ne'), Rat.num_div_den]

private theorem hasDen_dvd {D₁ D₂ : ℕ} (hD₂ : 0 < D₂) (hd : D₁ ∣ D₂) {q : ℚ}
    (hq : HasDen D₁ q) : HasDen D₂ q := by
  obtain ⟨z, rfl⟩ := hq
  obtain ⟨k, rfl⟩ := hd
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hD₂; omega
  refine ⟨z * (k : ℤ), ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hkpos.ne')]

private theorem hasDen_add {D : ℕ} {a b : ℚ} (ha : HasDen D a) (hb : HasDen D b) :
    HasDen D (a + b) := by
  obtain ⟨za, rfl⟩ := ha
  obtain ⟨zb, rfl⟩ := hb
  exact ⟨za + zb, by push_cast; ring⟩

private theorem hasDen_mul {D₁ D₂ : ℕ} {a b : ℚ} (ha : HasDen D₁ a) (hb : HasDen D₂ b) :
    HasDen (D₁ * D₂) (a * b) := by
  obtain ⟨za, rfl⟩ := ha
  obtain ⟨zb, rfl⟩ := hb
  exact ⟨za * zb, by push_cast; ring⟩

private theorem hasDen_max_zero {D : ℕ} {q : ℚ} (hq : HasDen D q) : HasDen D (max 0 q) := by
  rcases max_choice 0 q with h | h <;> rw [h]
  · exact hasDen_zero D
  · exact hq

private theorem hasDen_dotProd {D₁ D₂ : ℕ} {xs ys : List ℚ}
    (hx : ∀ a ∈ xs, HasDen D₁ a) (hy : ∀ b ∈ ys, HasDen D₂ b) :
    HasDen (D₁ * D₂) (dotProd xs ys) := by
  induction xs generalizing ys with
  | nil => simpa using hasDen_zero (D₁ * D₂)
  | cons a xs ih =>
    cases ys with
    | nil => simpa using hasDen_zero (D₁ * D₂)
    | cons b ys =>
      rw [dotProd_cons]
      exact hasDen_add
        (hasDen_mul (hx a (by simp)) (hy b (by simp)))
        (ih (fun x h ↦ hx x (by simp [h])) (fun y h ↦ hy y (by simp [h])))

private theorem abs_intCast_rat (z : ℤ) : |(z : ℚ)| = (z.natAbs : ℚ) := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.cast_negSucc, Int.natAbs_negSucc, Nat.cast_add, Nat.cast_one]
    have hnn : (0 : ℚ) ≤ (n : ℚ) + 1 := add_nonneg (Nat.cast_nonneg n) zero_le_one
    rw [abs_neg, abs_of_nonneg hnn]
    norm_cast

private theorem abs_rat_le_two_pow_enc (q : ℚ) : |q| ≤ (2 ^ (encRat q).length : ℚ) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (encRat q).length := ⟨_, rfl⟩
  have hnat : q.num.natAbs ≤ 2 ^ k := hk ▸ Nat.le_of_lt (natAbs_num_lt_two_pow_length_encRat q)
  rw [← hk]
  have hnum : (q.num.natAbs : ℚ) ≤ (2 ^ k : ℚ) := by
    have hq : ((q.num.natAbs : ℕ) : ℚ) ≤ ((2 ^ k : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hq
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := Nat.one_le_cast.mpr q.den_pos
  have hdenPos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  rw [← Rat.num_div_den q, abs_div, abs_of_pos hdenPos, abs_intCast_rat]
  exact (div_le_self (Nat.cast_nonneg _) hden).trans hnum

private theorem abs_dotProd_le {xs ys : List ℚ} {A B : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∀ a ∈ xs, |a| ≤ A) (hy : ∀ b ∈ ys, |b| ≤ B) :
    |dotProd xs ys| ≤ (xs.length : ℚ) * (A * B) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [dotProd_nil_right, abs_zero]
      positivity
    | cons b ys =>
      simp only [dotProd_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : |a * b| ≤ A * B := by
        rw [abs_mul]
        exact mul_le_mul (hx a (by simp)) (hy b (by simp)) (abs_nonneg _) hA
      have h2 := ih (ys := ys) (fun x h ↦ hx x (by simp [h])) (fun y h ↦ hy y (by simp [h]))
      calc |a * b + dotProd xs ys| ≤ |a * b| + |dotProd xs ys| := abs_add_le _ _
        _ ≤ A * B + (xs.length : ℚ) * (A * B) := add_le_add h1 h2
        _ = ((xs.length : ℚ) + 1) * (A * B) := by ring

private theorem den_le_and_num_le_of_hasDen {D M : ℕ} (hD : 0 < D) {q : ℚ}
    (hd : HasDen D q) (hm : |q| ≤ (M : ℚ)) :
    q.den ≤ D ∧ q.num.natAbs ≤ M * D := by
  obtain ⟨z, hz⟩ := hd
  have hqmul : (q.num : ℚ) * (D : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have h1 : (q.num : ℚ) / (q.den : ℚ) * (D : ℚ) = (z : ℚ) := by
      rw [Rat.num_div_den, hz, div_mul_cancel₀ _ hD0]
    calc (q.num : ℚ) * (D : ℚ)
        = (q.num : ℚ) / (q.den : ℚ) * (D : ℚ) * (q.den : ℚ) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hqd0]
      _ = (z : ℚ) * (q.den : ℚ) := by rw [h1]
  have hint : q.num * (D : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hqmul
  have hnat : q.num.natAbs * D = z.natAbs * q.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ q.num.natAbs * D := ⟨z.natAbs, by linarith⟩
  have hdvdD : q.den ∣ D := q.reduced.symm.dvd_of_dvd_mul_left hdvd
  have hdenLe : q.den ≤ D := Nat.le_of_dvd hD hdvdD
  have hnumLe : q.num.natAbs ≤ M * D := by
    have h1 : (q.num.natAbs : ℚ) / (q.den : ℚ) ≤ (M : ℚ) := by
      rwa [← Rat.num_div_den q, abs_div, abs_of_pos (show (0 : ℚ) < (q.den : ℚ) by positivity),
        abs_intCast_rat] at hm
    have h2 : (q.num.natAbs : ℚ) ≤ (M : ℚ) * (q.den : ℚ) :=
      (div_le_iff₀ (show (0 : ℚ) < (q.den : ℚ) by positivity)).mp h1
    have h3 : q.num.natAbs ≤ M * q.den := by exact_mod_cast h2
    exact h3.trans (Nat.mul_le_mul_left M hdenLe)
  exact ⟨hdenLe, hnumLe⟩

private theorem length_encRat_of_hasDen_two_pow {D eM eD : ℕ} (hD : 0 < D) (hDe : D ≤ 2 ^ eD)
    {q : ℚ} (hd : HasDen D q) (hm : |q| ≤ (2 ^ eM : ℚ)) :
    (encRat q).length ≤ 2 * eM + 3 * eD + 6 := by
  obtain ⟨hdenLe, hnumLe⟩ := den_le_and_num_le_of_hasDen (M := 2 ^ eM) hD hd
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm)
  have hnumPow : q.num.natAbs < 2 ^ (eM + eD + 1) := by
    calc q.num.natAbs ≤ 2 ^ eM * D := hnumLe
      _ ≤ 2 ^ eM * 2 ^ eD := Nat.mul_le_mul_left _ hDe
      _ = 2 ^ (eM + eD) := (Nat.pow_add 2 eM eD).symm
      _ < 2 ^ (eM + eD + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hdenPow : q.den < 2 ^ (eD + 1) :=
    (hdenLe.trans hDe).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self eD))
  have hns : q.num.natAbs.size ≤ eM + eD + 1 := Nat.size_le.mpr hnumPow
  have hds : q.den.size ≤ eD + 1 := Nat.size_le.mpr hdenPow
  rw [length_encRat]
  omega

private theorem two_mul_add_one_le_two_pow (n : ℕ) : 2 * n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.pow_succ]
    have : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n)
    omega

/-! ### Inductive Bound on All Layer Vectors, Scores, and Final Dot Product -/

private theorem affineMap_eval_hasDen_and_abs {f : AffineMap} {S D M : ℕ}
    (hfEnc : (encAffineMap f).length ≤ S) (hD : 0 < D) (hM : 1 ≤ M)
    (hRowLen : ∀ row ∈ f.matrix, row.length ≤ 2 * S)
    {x : List ℚ} (hxDen : ∀ a ∈ x, HasDen D a) (hxAbs : ∀ a ∈ x, |a| ≤ (M : ℚ)) :
    ∀ y ∈ f.eval x, HasDen (D * affineDen f) y ∧ |y| ≤ ((2 ^ (2 * S + 1) * M : ℕ) : ℚ) := by
  intro y hy
  simp only [AffineMap.eval_eq_zipWith, List.mem_iff_getElem] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  simp only [List.length_zipWith, lt_min_iff] at hk
  rw [List.getElem_zipWith]
  have hrowMem : f.matrix[k]'hk.1 ∈ f.matrix := List.getElem_mem hk.1
  have hbiasMem : f.bias[k]'hk.2 ∈ f.bias := List.getElem_mem hk.2
  have hrowDen : ∀ c ∈ f.matrix[k]'hk.1, HasDen (affineDen f) c := fun c hc ↦
    hasDen_of_den_dvd (affineDen_pos f)
      (den_dvd_prodDen (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, hrowMem, hc⟩)))
  have hbiasDen : HasDen (D * affineDen f) (f.bias[k]'hk.2) :=
    hasDen_dvd (Nat.mul_pos hD (affineDen_pos f)) (dvd_mul_left _ _)
      (hasDen_of_den_dvd (affineDen_pos f) (den_dvd_prodDen (List.mem_append_right _ hbiasMem)))
  have hrowAbs : ∀ c ∈ f.matrix[k]'hk.1, |c| ≤ (2 ^ S : ℚ) := fun c hc ↦
    (abs_rat_le_two_pow_enc c).trans (by
      have hle := (length_encRat_le_encAffineMap
        (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, hrowMem, hc⟩))).trans hfEnc
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle)
  have hbiasAbs : |f.bias[k]'hk.2| ≤ (2 ^ S : ℚ) :=
    (abs_rat_le_two_pow_enc _).trans (by
      have hle := (length_encRat_le_encAffineMap (List.mem_append_right _ hbiasMem)).trans hfEnc
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle)
  refine ⟨hasDen_add (by rw [mul_comm]; exact hasDen_dotProd hrowDen hxDen) hbiasDen, ?_⟩
  have hdot := abs_dotProd_le (show (0 : ℚ) ≤ 2 ^ S by positivity) (by positivity) hrowAbs hxAbs
  have hlen : ((f.matrix[k]'hk.1).length : ℚ) ≤ (2 * S : ℚ) := by
    exact_mod_cast hRowLen _ hrowMem
  have h1leM : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have h2S : ((2 * S + 1 : ℕ) : ℚ) ≤ ((2 ^ (S + 1) : ℕ) : ℚ) := by
    exact_mod_cast two_mul_add_one_le_two_pow S
  calc |dotProd (f.matrix[k]'hk.1) x + f.bias[k]'hk.2|
      ≤ |dotProd (f.matrix[k]'hk.1) x| + |f.bias[k]'hk.2| := abs_add_le _ _
    _ ≤ ((f.matrix[k]'hk.1).length : ℚ) * (2 ^ S * (M : ℚ)) + 2 ^ S := add_le_add hdot hbiasAbs
    _ ≤ (2 * S : ℚ) * (2 ^ S * (M : ℚ)) + 2 ^ S * (M : ℚ) := by
        have h2p : (0 : ℚ) ≤ 2 ^ S * (M : ℚ) := by positivity
        have h2s : (0 : ℚ) ≤ (2 : ℚ) ^ S := by positivity
        nlinarith only [hlen, h1leM, h2p, h2s]
    _ = ((2 * S + 1 : ℕ) : ℚ) * (2 ^ S : ℚ) * (M : ℚ) := by push_cast; ring
    _ ≤ ((2 ^ (S + 1) : ℕ) : ℚ) * (2 ^ S : ℚ) * (M : ℚ) := by
        have h2p : (0 : ℚ) ≤ (2 ^ S : ℚ) * (M : ℚ) := by positivity
        nlinarith only [h2S, h2p]
    _ = ((2 ^ (2 * S + 1) * M : ℕ) : ℚ) := by
        push_cast; rw [← pow_add]; congr 1; ring

/-- Magnitude exponent `S + ℓ * (2 * S + 1)` at layer `ℓ` of a `UHAT` of size `S`. -/
@[expose] def uhatLayerMagExp (S ℓ : ℕ) : ℕ :=
  S + ℓ * (2 * S + 1)

theorem evalUpTo_hasDen_and_abs (T : UHAT) (hT : T.WellFormed) (w : List (Fin T.alphSize))
    {ℓ : ℕ} (hℓ : ℓ ≤ T.layers.length) :
    ∀ v ∈ T.evalUpTo w ℓ, ∀ q ∈ v,
      HasDen (uhatLayerDen T ℓ) q ∧ |q| ≤ (2 ^ uhatLayerMagExp (uhatSize T) ℓ : ℚ) := by
  induction ℓ with
  | zero =>
    intro v hv q hq
    simp only [UHAT.evalUpTo_zero, List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    have ha : a.val < T.emb.length := by rw [hT.2.2.1]; exact a.isLt
    rw [getD_eq_getElem _ _ ha] at hq
    have hvMem : T.emb[a.val]'ha ∈ T.emb := List.getElem_mem ha
    refine ⟨hasDen_of_den_dvd (uhatLayerDen_pos T 0) (den_dvd_prodDen ?_), ?_⟩
    · simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      exact List.mem_flatten.mpr ⟨_, hvMem, hq⟩
    · have hle := emb_rat_le_uhatSize hvMem hq
      exact (abs_rat_le_two_pow_enc q).trans (by
        simp only [uhatLayerMagExp, Nat.zero_mul, Nat.add_zero]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle)
  | succ ℓ ih =>
    have hlt : ℓ < T.layers.length := by omega
    rw [UHAT.evalUpTo_succ T w hlt]
    have hprev := ih (by omega)
    obtain ⟨hLwf, _⟩ := layersWellFormed_getElem hT.2.2.2.2.1 hlt
    have hLmem : T.layers[ℓ]'hlt ∈ T.layers := List.getElem_mem hlt
    have hDenSucc : uhatLayerDen T (ℓ + 1) =
        uhatLayerDen T ℓ * prodDen (layerOutRats (T.layers[ℓ]'hlt)) := by
      unfold uhatLayerDen
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_singleton,
        ← List.append_assoc, prodDen_append]
    cases hL : T.layers[ℓ]'hlt with
    | relu d k =>
      intro v hv q hq
      rw [hL] at hDenSucc
      simp only [layerOutRats, prodDen, List.foldl_nil, Nat.mul_one] at hDenSucc
      rw [hDenSucc]
      simp only [UHATLayer.eval_relu, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have hMagLe : (2 ^ uhatLayerMagExp (uhatSize T) ℓ : ℚ) ≤
          (2 ^ uhatLayerMagExp (uhatSize T) (ℓ + 1) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num)
          (by simp only [uhatLayerMagExp]; nlinarith)
      simp only [applyReLUAt_eq_set, List.mem_iff_getElem, List.length_set] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        have huq : HasDen (uhatLayerDen T ℓ) (u.getD j 0) ∧
            |u.getD j 0| ≤ (2 ^ uhatLayerMagExp (uhatSize T) ℓ : ℚ) := by
          rw [getD_eq_getElem _ _ hj]; exact hprev u hu _ (List.getElem_mem hj)
        refine ⟨hasDen_max_zero huq.1, ?_⟩
        rcases max_choice 0 (u.getD j 0) with h | h <;> rw [h]
        · simp
        · exact huq.2.trans hMagLe
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        have huq := hprev u hu _ (List.getElem_mem hj)
        exact ⟨huq.1, huq.2.trans hMagLe⟩
    | attn A =>
      rw [hL] at hLwf hLmem hDenSucc
      obtain ⟨hdimS, _, _, houtS⟩ := attn_layer_bounds hLmem
      have hRowLen : ∀ row ∈ A.outMap.matrix, row.length ≤ 2 * uhatSize T := fun row hrow ↦ by
        rw [hLwf.2.2.2.2.2.2.2.2.1.2.2.2.1 row hrow, hLwf.2.2.2.2.2.2.2.2.2.1]; omega
      intro v hv q hq
      simp only [UHATLayer.eval_attn, A.mem_eval_iff] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      have hxDen : ∀ a ∈ (T.evalUpTo w ℓ).getD i (List.replicate A.inDim 0) ++
          A.attnVec (T.evalUpTo w ℓ) i, HasDen (uhatLayerDen T ℓ) a := by
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · rw [getD_eq_getElem _ _ hi] at ha1
          exact (hprev _ (List.getElem_mem hi) a ha1).1
        · cases hsel : A.selectIndex (T.evalUpTo w ℓ) i with
          | none =>
            rw [A.attnVec_of_selectIndex_none hsel] at ha2
            rw [(List.mem_replicate.mp ha2).2]; exact hasDen_zero _
          | some j =>
            rw [A.attnVec_of_selectIndex_some hsel] at ha2
            by_cases hj : j < (T.evalUpTo w ℓ).length
            · rw [getD_eq_getElem _ _ hj] at ha2
              exact (hprev _ (List.getElem_mem hj) a ha2).1
            · simp only [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none] at ha2
              rw [(List.mem_replicate.mp ha2).2]; exact hasDen_zero _
      have hxAbs : ∀ a ∈ (T.evalUpTo w ℓ).getD i (List.replicate A.inDim 0) ++
          A.attnVec (T.evalUpTo w ℓ) i,
          |a| ≤ ((2 ^ uhatLayerMagExp (uhatSize T) ℓ : ℕ) : ℚ) := by
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · rw [getD_eq_getElem _ _ hi] at ha1
          simpa using (hprev _ (List.getElem_mem hi) a ha1).2
        · cases hsel : A.selectIndex (T.evalUpTo w ℓ) i with
          | none =>
            rw [A.attnVec_of_selectIndex_none hsel] at ha2
            rw [(List.mem_replicate.mp ha2).2, abs_zero]; exact Nat.cast_nonneg _
          | some j =>
            rw [A.attnVec_of_selectIndex_some hsel] at ha2
            by_cases hj : j < (T.evalUpTo w ℓ).length
            · rw [getD_eq_getElem _ _ hj] at ha2
              simpa using (hprev _ (List.getElem_mem hj) a ha2).2
            · simp only [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none] at ha2
              rw [(List.mem_replicate.mp ha2).2, abs_zero]; exact Nat.cast_nonneg _
      have hres := affineMap_eval_hasDen_and_abs houtS (uhatLayerDen_pos T ℓ)
        (Nat.two_pow_pos _) hRowLen hxDen hxAbs q hq
      have hMagEq : 2 ^ (2 * uhatSize T + 1) * 2 ^ uhatLayerMagExp (uhatSize T) ℓ =
          2 ^ uhatLayerMagExp (uhatSize T) (ℓ + 1) := by
        rw [← Nat.pow_add]; congr 1; simp only [uhatLayerMagExp]; ring
      rw [hDenSucc]
      refine ⟨hres.1, ?_⟩
      simpa only [hMagEq, Nat.cast_pow, Nat.cast_ofNat] using hres.2

/-! ### Explicit Finite Rational Grid and Proposition 11 (`lem:UHAT-values`) -/

/-- Numerator magnitude bound `2 ^ (2 * |T|^2 + 3 * |T|)` over the common denominator
`uhatCommonDen T`. -/
@[expose] def uhatNumBound (T : UHAT) : ℕ :=
  2 ^ (2 * (uhatSize T) ^ 2 + 3 * uhatSize T)

/-- Explicit finite fixed-precision rational grid containing all intermediate vector coordinates
of a well-formed `UHAT` `T`. -/
@[expose] def uhatValueGrid (T : UHAT) : List ℚ :=
  let D := uhatCommonDen T
  let B := uhatNumBound T
  (List.range (2 * B + 1)).map fun k : ℕ ↦ (((k : ℤ) - (B : ℤ)) : ℚ) / (D : ℚ)

theorem length_uhatValueGrid (T : UHAT) :
    (uhatValueGrid T).length = 2 * uhatNumBound T + 1 := by
  cases T; simp [uhatValueGrid]

/-- Upper bound on the size of `uhatValueGrid T` as a power of two in `uhatSize T`. -/
theorem length_uhatValueGrid_le (T : UHAT) :
    (uhatValueGrid T).length ≤ 2 ^ (2 * (uhatSize T) ^ 2 + 3 * uhatSize T + 2) := by
  obtain ⟨S, hS⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
  rw [length_uhatValueGrid, uhatNumBound, ← hS]
  have h1 : 1 ≤ 2 ^ (2 * S ^ 2 + 3 * S) := Nat.one_le_two_pow
  have h2 : 2 ^ (2 * S ^ 2 + 3 * S + 2) = 4 * 2 ^ (2 * S ^ 2 + 3 * S) := by
    rw [Nat.pow_add]; ring
  omega

/-- Membership characterization for `uhatValueGrid T` via integer numerators bounded by
`uhatNumBound T`. -/
theorem mem_uhatValueGrid_iff (T : UHAT) (q : ℚ) :
    q ∈ uhatValueGrid T ↔
      ∃ z : ℤ, z.natAbs ≤ uhatNumBound T ∧ q = Rat.divInt z (uhatCommonDen T : ℤ) := by
  unfold uhatValueGrid
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(k : ℤ) - (uhatNumBound T : ℤ), by omega, ?_⟩
    rw [Rat.divInt_eq_div]; push_cast; rfl
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z + (uhatNumBound T : ℤ)).toNat, by omega, ?_⟩
    rw [Rat.divInt_eq_div]
    have hnn : 0 ≤ z + (uhatNumBound T : ℤ) := by omega
    have hcast : (((z + (uhatNumBound T : ℤ)).toNat : ℤ) : ℚ) =
        (z : ℚ) + (uhatNumBound T : ℚ) := by
      rw [Int.toNat_of_nonneg hnn]; push_cast; rfl
    congr 1; rw [hcast]; push_cast; ring

/-- Representation of `uhatValueGrid T` using `Rat.divInt`. -/
theorem uhatValueGrid_eq_map_divInt (T : UHAT) :
    uhatValueGrid T = (List.range (2 * uhatNumBound T + 1)).map fun k : ℕ ↦
      Rat.divInt ((k : ℤ) - (uhatNumBound T : ℤ)) (uhatCommonDen T : ℤ) := by
  cases T
  unfold uhatValueGrid
  apply List.map_congr_left
  intro k _
  rw [Rat.divInt_eq_div]; push_cast; rfl

/-- Bit-size bound for the numerator bound `uhatNumBound T`. -/
theorem uhatNumBound_lt_two_pow (T : UHAT) :
    uhatNumBound T < 2 ^ (2 * (uhatSize T) ^ 2 + 3 * uhatSize T + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self (2 * (uhatSize T) ^ 2 + 3 * uhatSize T))

theorem zero_mem_uhatValueGrid (T : UHAT) : (0 : ℚ) ∈ uhatValueGrid T := by
  unfold uhatValueGrid
  dsimp only
  obtain ⟨B, hB⟩ : ∃ B, B = uhatNumBound T := ⟨_, rfl⟩
  rw [← hB, List.mem_map]
  refine ⟨B, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · rw [sub_self, zero_div]

theorem mem_uhatValueGrid_of_evalUpTo (T : UHAT) (hT : T.WellFormed) (w : List (Fin T.alphSize))
    {ℓ : ℕ} (hℓ : ℓ ≤ T.layers.length) {v : List ℚ} (hv : v ∈ T.evalUpTo w ℓ)
    {q : ℚ} (hq : q ∈ v) : q ∈ uhatValueGrid T := by
  obtain ⟨S, hS⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = uhatNumBound T := ⟨_, rfl⟩
  have hBdef : B = 2 ^ (2 * S ^ 2 + 3 * S) := by rw [hB, uhatNumBound, hS]
  obtain ⟨hd, habs⟩ := evalUpTo_hasDen_and_abs T hT w hℓ v hv q hq
  rw [← hS] at habs
  have hdC : HasDen (uhatCommonDen T) q :=
    hasDen_dvd (uhatCommonDen_pos T) (uhatLayerDen_dvd_commonDen T ℓ) hd
  obtain ⟨z, hz⟩ := hdC
  have hℓS : ℓ ≤ S := hℓ.trans (hS ▸ layers_length_le_uhatSize T)
  have hExpLe : uhatLayerMagExp S ℓ ≤ 2 * S ^ 2 + 2 * S := by
    simp only [uhatLayerMagExp]
    have : ℓ * (2 * S + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul_right _ hℓS
    nlinarith only [this]
  have habsC : |q| ≤ ((2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ) :=
    habs.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hExpLe)
  have hDpos : (0 : ℚ) < (uhatCommonDen T : ℚ) := Nat.cast_pos.mpr (uhatCommonDen_pos T)
  have hzAbsQ : |(z : ℚ)| ≤ (B : ℚ) := by
    have hzEq : |(z : ℚ)| = |q| * (uhatCommonDen T : ℚ) := by
      rw [hz, abs_div, abs_of_pos hDpos, div_mul_cancel₀ _ hDpos.ne']
    have hDle : (uhatCommonDen T : ℚ) ≤ ((2 ^ S : ℕ) : ℚ) := by
      exact_mod_cast (hS ▸ uhatCommonDen_le_two_pow T)
    have hPowNat : 2 ^ (2 * S ^ 2 + 2 * S) * 2 ^ S = B := by
      rw [hBdef, ← Nat.pow_add]; congr 1; ring
    rw [hzEq]
    calc |q| * (uhatCommonDen T : ℚ)
        ≤ ((2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ) * ((2 ^ S : ℕ) : ℚ) :=
          mul_le_mul habsC hDle hDpos.le (Nat.cast_nonneg _)
      _ = (B : ℚ) := by exact_mod_cast hPowNat
  have hzAbsZ : |z| ≤ (B : ℤ) := by exact_mod_cast hzAbsQ
  have hlo : -(B : ℤ) ≤ z := (abs_le.mp hzAbsZ).1
  have hhi : z ≤ (B : ℤ) := (abs_le.mp hzAbsZ).2
  unfold uhatValueGrid
  dsimp only
  rw [← hB, List.mem_map]
  refine ⟨(z + (B : ℤ)).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · rw [hz]
    congr 1
    have hnn : 0 ≤ z + (B : ℤ) := by omega
    have hcast : (((z + (B : ℤ)).toNat : ℤ) : ℚ) = (z : ℚ) + (B : ℚ) := by
      rw [Int.toNat_of_nonneg hnn]; push_cast; rfl
    rw [hcast]; push_cast; ring

/-- Universal quadratic polynomial `8 * X^2 + 30 * X + 24` bounding bit-lengths of all rational
values occurring during any `UHAT` computation. -/
@[expose] noncomputable def uhatValueBitPoly : Polynomial ℕ :=
  C 8 * X ^ 2 + C 30 * X + C 24

/-- **Proposition 11 (`lem:UHAT-values`)**: every rational value occurring in the computation of a
well-formed UHAT `T`—across all layer vectors, attention scores, and final acceptance dot
products—can be represented with polynomially many bits in `uhatSize T` (bounded by
`uhatValueBitPoly.eval (uhatSize T)`), and all layer vector entries lie in the fixed-precision
rational grid `uhatValueGrid T`. -/
theorem uhat_values_poly_bits :
    ∃ p : Polynomial ℕ, ∀ (T : UHAT), T.WellFormed → ∀ (w : List (Fin T.alphSize)),
      (∀ ℓ ≤ T.layers.length, ∀ v ∈ T.evalUpTo w ℓ, ∀ q ∈ v,
        (encRat q).length ≤ p.eval (uhatSize T) ∧ q ∈ uhatValueGrid T) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ < T.layers.length) (A : UHALayer), T.layers[ℓ]'hℓ = .attn A →
        ∀ u ∈ T.evalUpTo w ℓ, ∀ v ∈ T.evalUpTo w ℓ,
          (encRat (A.score u v)).length ≤ p.eval (uhatSize T)) ∧
      (∀ v ∈ T.eval w, (encRat (dotProd T.accept v)).length ≤ p.eval (uhatSize T)) := by
  refine ⟨uhatValueBitPoly, fun T hT w ↦ ?_⟩
  obtain ⟨S, hSeq⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
  rw [← hSeq]
  have hLlen : T.layers.length ≤ S := hSeq ▸ layers_length_le_uhatSize T
  have hCDle : uhatCommonDen T ≤ 2 ^ S := hSeq ▸ uhatCommonDen_le_two_pow T
  have hpVal : uhatValueBitPoly.eval S = 8 * S ^ 2 + 30 * S + 24 := by
    simp [uhatValueBitPoly]
  have hLayerB : ∀ ℓ ≤ T.layers.length, ∀ v ∈ T.evalUpTo w ℓ, ∀ q ∈ v,
      HasDen (uhatCommonDen T) q ∧ |q| ≤ (2 ^ (2 * S ^ 2 + 2 * S) : ℚ) := by
    intro ℓ hℓ v hv q hq
    obtain ⟨hd, habs⟩ := evalUpTo_hasDen_and_abs T hT w hℓ v hv q hq
    rw [← hSeq] at habs
    have hℓS : ℓ ≤ S := hℓ.trans hLlen
    have hExpLe : uhatLayerMagExp S ℓ ≤ 2 * S ^ 2 + 2 * S := by
      simp only [uhatLayerMagExp]
      have : ℓ * (2 * S + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul_right _ hℓS
      nlinarith only [this]
    exact ⟨hasDen_dvd (uhatCommonDen_pos T) (uhatLayerDen_dvd_commonDen T ℓ) hd,
      habs.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hExpLe)⟩
  refine ⟨fun ℓ hℓ v hv q hq ↦ ?_, fun ℓ hℓ A hA u hu v hv ↦ ?_, fun v hv ↦ ?_⟩
  · -- Intermediate layer vector entry
    obtain ⟨hd, habs⟩ := hLayerB ℓ hℓ v hv q hq
    have hlen := length_encRat_of_hasDen_two_pow (uhatCommonDen_pos T) hCDle hd habs
    exact ⟨by rw [hpVal]; omega, mem_uhatValueGrid_of_evalUpTo T hT w hℓ hv hq⟩
  · -- Attention score `A.score u v = dotProd (A.query.eval u) (A.key.eval v)`
    have hAmem : UHATLayer.attn A ∈ T.layers := by rw [← hA]; exact List.getElem_mem hℓ
    obtain ⟨hLwf, _⟩ := layersWellFormed_getElem hT.2.2.2.2.1 hℓ
    rw [hA] at hLwf
    obtain ⟨hdimS, hqS, hkS, _⟩ := attn_layer_bounds hAmem
    rw [← hSeq] at hdimS hqS hkS
    have hqRow : ∀ row ∈ A.query.matrix, row.length ≤ 2 * S := fun row hrow ↦ by
      rw [hLwf.2.2.1.2.2.2.1 row hrow, hLwf.2.2.2.1]; omega
    have hkRow : ∀ row ∈ A.key.matrix, row.length ≤ 2 * S := fun row hrow ↦ by
      rw [hLwf.2.2.2.2.2.1.2.2.2.1 row hrow, hLwf.2.2.2.2.2.2.1]; omega
    have hqEval := affineMap_eval_hasDen_and_abs hqS (uhatCommonDen_pos T) (Nat.two_pow_pos _)
      hqRow (fun a ha ↦ (hLayerB ℓ (by omega) u hu a ha).1)
      (fun a ha ↦ by simpa using (hLayerB ℓ (by omega) u hu a ha).2)
    have hkEval := affineMap_eval_hasDen_and_abs hkS (uhatCommonDen_pos T) (Nat.two_pow_pos _)
      hkRow (fun a ha ↦ (hLayerB ℓ (by omega) v hv a ha).1)
      (fun a ha ↦ by simpa using (hLayerB ℓ (by omega) v hv a ha).2)
    have hScDen : HasDen ((uhatCommonDen T * affineDen A.query) *
        (uhatCommonDen T * affineDen A.key)) (A.score u v) :=
      hasDen_dotProd (fun a ha ↦ (hqEval a ha).1) (fun b hb ↦ (hkEval b hb).1)
    have hDpos : 0 < (uhatCommonDen T * affineDen A.query) * (uhatCommonDen T * affineDen A.key) :=
      Nat.mul_pos (Nat.mul_pos (uhatCommonDen_pos T) (affineDen_pos _))
        (Nat.mul_pos (uhatCommonDen_pos T) (affineDen_pos _))
    have hDle : (uhatCommonDen T * affineDen A.query) * (uhatCommonDen T * affineDen A.key) ≤
        2 ^ (4 * S) := by
      have h1 : uhatCommonDen T * affineDen A.query ≤ 2 ^ S * 2 ^ S :=
        Nat.mul_le_mul hCDle
          ((affineDen_le_two_pow A.query).trans (Nat.pow_le_pow_right (by norm_num) hqS))
      have h2 : uhatCommonDen T * affineDen A.key ≤ 2 ^ S * 2 ^ S :=
        Nat.mul_le_mul hCDle
          ((affineDen_le_two_pow A.key).trans (Nat.pow_le_pow_right (by norm_num) hkS))
      calc (uhatCommonDen T * affineDen A.query) * (uhatCommonDen T * affineDen A.key)
          ≤ (2 ^ S * 2 ^ S) * (2 ^ S * 2 ^ S) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (4 * S) := by
            simp only [← Nat.pow_add]; congr 1; ring
    have hScAbs : |A.score u v| ≤ (2 ^ (4 * S ^ 2 + 9 * S + 3) : ℚ) := by
      have hdot := abs_dotProd_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (fun a ha ↦ (hqEval a ha).2) (fun b hb ↦ (hkEval b hb).2)
      have hqLen : (A.query.eval u).length ≤ S := by
        rw [AffineMap.length_eval A.query hLwf.2.2.1, hLwf.2.2.2.2.1]; exact hdimS
      have hSle : (S : ℚ) ≤ (2 ^ (S + 1) : ℚ) := by
        have := two_mul_add_one_le_two_pow S
        exact_mod_cast (show S ≤ 2 ^ (S + 1) by omega)
      have hLenLe : ((A.query.eval u).length : ℚ) ≤ (2 ^ (S + 1) : ℚ) :=
        (show ((A.query.eval u).length : ℚ) ≤ (S : ℚ) by exact_mod_cast hqLen).trans hSle
      have hPowNat : 2 ^ (S + 1) *
          ((2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S)) *
           (2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S))) =
          2 ^ (4 * S ^ 2 + 9 * S + 3) := by
        simp only [← Nat.pow_add]; congr 1; ring
      have hnn : (0 : ℚ) ≤ ((2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ) *
          ((2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc |A.score u v| ≤ ((A.query.eval u).length : ℚ) *
            (((2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ) *
             ((2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ)) := hdot
        _ ≤ (2 ^ (S + 1) : ℚ) *
            (((2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ) *
             ((2 ^ (2 * S + 1) * 2 ^ (2 * S ^ 2 + 2 * S) : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_right hLenLe hnn
        _ = (2 ^ (4 * S ^ 2 + 9 * S + 3) : ℚ) := by
          exact_mod_cast hPowNat
    have hlen := length_encRat_of_hasDen_two_pow hDpos hDle hScDen hScAbs
    rw [hpVal]; omega
  · -- Final acceptance dot product `dotProd T.accept v`
    rw [← UHAT.evalUpTo_length_layers T w] at hv
    obtain ⟨hAccLen, hAccDen, hAccRat⟩ := accept_bounds T
    rw [← hSeq] at hAccLen hAccDen hAccRat
    have hAccD : ∀ c ∈ T.accept, HasDen (prodDen T.accept) c := fun c hc ↦
      hasDen_of_den_dvd (prodDen_pos _) (den_dvd_prodDen hc)
    have hAccA : ∀ c ∈ T.accept, |c| ≤ (2 ^ S : ℚ) := fun c hc ↦
      (abs_rat_le_two_pow_enc c).trans
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (hAccRat c hc))
    have hDotDen : HasDen (prodDen T.accept * uhatCommonDen T) (dotProd T.accept v) :=
      hasDen_dotProd hAccD (fun a ha ↦ (hLayerB T.layers.length le_rfl v hv a ha).1)
    have hDpos : 0 < prodDen T.accept * uhatCommonDen T :=
      Nat.mul_pos (prodDen_pos _) (uhatCommonDen_pos T)
    have hDle : prodDen T.accept * uhatCommonDen T ≤ 2 ^ (2 * S) := by
      calc prodDen T.accept * uhatCommonDen T ≤ 2 ^ S * 2 ^ S :=
            Nat.mul_le_mul hAccDen hCDle
        _ = 2 ^ (2 * S) := by rw [← Nat.pow_add]; congr 1; ring
    have hDotAbs : |dotProd T.accept v| ≤ (2 ^ (2 * S ^ 2 + 4 * S + 1) : ℚ) := by
      have h2Snn : (0 : ℚ) ≤ (2 ^ S : ℚ) := pow_nonneg (by norm_num) _
      have h2Mnn : (0 : ℚ) ≤ (2 ^ (2 * S ^ 2 + 2 * S) : ℚ) := pow_nonneg (by norm_num) _
      have hdot := abs_dotProd_le h2Snn h2Mnn hAccA
        (fun a ha ↦ (hLayerB T.layers.length le_rfl v hv a ha).2)
      have hLenLe : (T.accept.length : ℚ) ≤ (2 ^ (S + 1) : ℚ) := by
        have := two_mul_add_one_le_two_pow S
        exact_mod_cast (show T.accept.length ≤ 2 ^ (S + 1) by omega)
      have hPowNat : 2 ^ (S + 1) * (2 ^ S * 2 ^ (2 * S ^ 2 + 2 * S)) =
          2 ^ (2 * S ^ 2 + 4 * S + 1) := by
        simp only [← Nat.pow_add]; congr 1; ring
      calc |dotProd T.accept v|
          ≤ (T.accept.length : ℚ) * ((2 ^ S : ℚ) * (2 ^ (2 * S ^ 2 + 2 * S) : ℚ)) := hdot
        _ ≤ (2 ^ (S + 1) : ℚ) * ((2 ^ S : ℚ) * (2 ^ (2 * S ^ 2 + 2 * S) : ℚ)) :=
          mul_le_mul_of_nonneg_right hLenLe (mul_nonneg h2Snn h2Mnn)
        _ = (2 ^ (2 * S ^ 2 + 4 * S + 1) : ℚ) := by
          exact_mod_cast hPowNat
    have hlen := length_encRat_of_hasDen_two_pow hDpos hDle hDotDen hDotAbs
    rw [hpVal]; omega

end Papers.arxiv_2510_19315
