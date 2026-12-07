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

public import Papers.arxiv_2510_19315.BRASPBlockEval
public import Papers.arxiv_2510_19315.UHATReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 1–2 Evaluation Helpers for the Constant-Width UHAT Tiling Reduction

This module provides exact rational ReLU/counter arithmetic primitives, width-28 layer and score
evaluation lemmas, the Stage 1 Horner + format shift invariant (`horner_stage_spec`), and the
Stage 2 tile/hash alignment invariant (`tilingToUHAT_stage2_spec`) for `tilingToUHAT`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib

/-! ### Exact Rational ReLU & Counter-Error Primitives -/

/-- Exact product of `u ∈ [0, 1]` with a `{0, 1}` bit via `max 0 (u + b - 1)`. -/
theorem relu_prod_bit {u b : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb : b = 0 ∨ b = 1) :
    max 0 (u + b - 1) = u * b := by
  rcases hb with rfl | rfl
  · rw [mul_zero, max_eq_left (by linarith)]
  · rw [mul_one, max_eq_right (by linarith)]; ring

/-- Clamping a natural number to `{0, 1}` via `1 - max 0 (1 - k)`. -/
theorem clamp01_of_nat (k : ℕ) :
    1 - max 0 (1 - (k : ℚ)) = if k = 0 then 0 else 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have hle : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
    rw [max_eq_left (by linarith)]
    simp

/-- Absolute difference of two natural numbers expressed as a sum of two ReLUs. -/
theorem abs_nat_diff_spec (a b : ℕ) :
    ∃ k : ℕ, max 0 ((a : ℚ) - (b : ℚ)) + max 0 ((b : ℚ) - (a : ℚ)) = (k : ℚ) ∧
      (k = 0 ↔ a = b) := by
  by_cases h : a ≤ b
  · refine ⟨b - a, ?_, by omega⟩
    have hq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast h
    rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_add, Nat.cast_sub h]
  · refine ⟨a - b, ?_, by omega⟩
    have hq : (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast Nat.le_of_not_le h
    rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero,
      Nat.cast_sub (Nat.le_of_not_le h)]

/-- Scaling a `{0, 1}` bit by `δ ∈ (0, 1]` via `max 0 (δ + b - 1)`. -/
theorem delta_scale_bit {δ b : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hb : b = 0 ∨ b = 1) :
    max 0 (δ + b - 1) = δ * b := by
  rcases hb with rfl | rfl
  · rw [mul_zero, max_eq_left (by linarith)]
  · rw [mul_one, max_eq_right (by linarith)]; ring

/-- Scaling the negation of a `{0, 1}` bit by `δ ∈ (0, 1]` via `max 0 (δ - b)`. -/
theorem delta_scale_notBit {δ b : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hb : b = 0 ∨ b = 1) :
    max 0 (δ - b) = δ * (1 - b) := by
  rcases hb with rfl | rfl
  · rw [sub_zero, sub_zero, mul_one, max_eq_right (by linarith)]
  · rw [sub_self, mul_zero, max_eq_left (by linarith)]

/-- Expressing `min a b` via a single ReLU. -/
theorem min_via_relu (a b : ℚ) : a - max 0 (a - b) = min a b := by
  by_cases h : a ≤ b
  · rw [max_eq_left (by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_right (by linarith), min_eq_right (le_of_not_ge h)]; ring

/-- Expressing `max a b` via a single ReLU. -/
theorem max_via_relu (a b : ℚ) : a + max 0 (b - a) = max a b := by
  by_cases h : b ≤ a
  · rw [max_eq_left (by linarith), max_eq_left h, add_zero]
  · rw [max_eq_right (by linarith), max_eq_right (le_of_not_ge h)]; ring

/-- Expressing `|x|` as the sum of two ReLUs. -/
theorem abs_via_relu (x : ℚ) : max 0 x + max 0 (-x) = |x| := by
  by_cases h : 0 ≤ x
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_left (le_of_not_ge h), max_eq_right (by linarith),
      abs_of_neg (lt_of_not_ge h), zero_add]

/-- Every nonzero integer multiple of `δ > 0` has absolute value at least `δ`. -/
theorem int_mul_delta_abs {δ : ℚ} (hδ : 0 < δ) (z : ℤ) :
    |(z : ℚ) * δ| = 0 ∨ δ ≤ |(z : ℚ) * δ| := by
  by_cases hz : z = 0
  · left; simp [hz]
  · right
    have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      exact_mod_cast this
    rw [abs_mul, abs_of_pos hδ]
    nlinarith

/-- Modular counter increment error `min |Δ| |Δ - 1|` vanishes iff `y = (x + 1) % W`, and otherwise
is at least `δ`. -/
theorem counter_err_spec {δ : ℚ} (hδ : 0 < δ) {W : ℕ} (hW : (W : ℚ) * δ = 1)
    {x y : ℕ} (hx : x < W) (hy : y < W) :
    let Δ : ℚ := (x : ℚ) * δ + δ - (y : ℚ) * δ
    0 ≤ min |Δ| |Δ - 1| ∧
      (min |Δ| |Δ - 1| = 0 ↔ y = (x + 1) % W) ∧
      (min |Δ| |Δ - 1| ≠ 0 → δ ≤ min |Δ| |Δ - 1|) := by
  intro Δ
  have hΔ1 : Δ = (((x : ℤ) + 1 - y : ℤ) : ℚ) * δ := by push_cast [Δ]; ring
  have hΔ2 : Δ - 1 = (((x : ℤ) + 1 - y - W : ℤ) : ℚ) * δ := by
    rw [← hW]; push_cast [Δ]; ring
  have h0 : 0 ≤ min |Δ| |Δ - 1| := le_min (abs_nonneg _) (abs_nonneg _)
  have hzero : min |Δ| |Δ - 1| = 0 ↔ y = (x + 1) % W := by
    rw [min_eq_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · rw [abs_eq_zero, hΔ1, mul_eq_zero] at h1
        have hz : ((x : ℤ) + 1 - y : ℤ) = 0 := by exact_mod_cast h1.resolve_right hδ.ne'
        have hxy : y = x + 1 := by omega
        rw [hxy, Nat.mod_eq_of_lt (by omega)]
      · rw [abs_eq_zero, hΔ2, mul_eq_zero] at h2
        have hz : ((x : ℤ) + 1 - y - W : ℤ) = 0 := by exact_mod_cast h2.resolve_right hδ.ne'
        have hxw : x + 1 = W := by omega
        have hy0 : y = 0 := by omega
        rw [hxw, Nat.mod_self, hy0]
    · intro hmod
      by_cases hlast : x + 1 = W
      · right
        have hy0 : y = 0 := by rw [hmod, hlast, Nat.mod_self]
        have hz : ((x : ℤ) + 1 - y - W : ℤ) = 0 := by omega
        have h2 : |Δ - 1| = 0 := by rw [hΔ2, hz]; simp
        exact ⟨h2, h2.symm ▸ abs_nonneg _⟩
      · left
        have hxy : y = x + 1 := by rw [hmod, Nat.mod_eq_of_lt (by omega)]
        have hz : ((x : ℤ) + 1 - y : ℤ) = 0 := by omega
        have h1 : |Δ| = 0 := by rw [hΔ1, hz]; simp
        exact ⟨h1, h1.symm ▸ abs_nonneg _⟩
  refine ⟨h0, hzero, fun hne ↦ ?_⟩
  have h1 : |Δ| ≠ 0 := fun h ↦ hne (by rw [h, min_eq_left (abs_nonneg _)])
  have h2 : |Δ - 1| ≠ 0 := fun h ↦ hne (by rw [h, min_eq_right (abs_nonneg _)])
  rw [hΔ2] at h2 ⊢
  rw [hΔ1] at h1 ⊢
  exact le_min ((int_mul_delta_abs hδ _).resolve_left h1) ((int_mul_delta_abs hδ _).resolve_left h2)

/-! ### Layer Evaluation & Score Helpers for Width `28` -/

/-- Verify coordinate bounds for all `c < uhatDim` of an override function via `List.all`. -/
theorem ov_bounds_of_all (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (B : ℕ)
    (h : (List.range uhatDim).all (fun c ↦
      match ov c with | some sp => sp.1.all (fun p ↦ decide (p.1 < B)) | none => true) = true)
    (c : ℕ) (hc : c < uhatDim) :
    match ov c with | some sp => ∀ p ∈ sp.1, p.1 < B | none => True := by
  rw [List.all_eq_true] at h
  have h1 := h c (List.mem_range.mpr hc)
  cases h2 : ov c with
  | none => trivial
  | some sp =>
    rw [h2, List.all_eq_true] at h1
    intro p hp
    exact of_decide_eq_true (h1 p hp)

/-- Coordinate-level evaluation of `mkLayer28`. -/
theorem getD_eval_mkLayer28 (q k : AffineMap)
    (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length = uhatDim) (i : ℕ) (hi : i < vs.length)
    (c : ℕ) (hc : c < uhatDim)
    (hb : match ov c with | some sp => ∀ p ∈ sp.1, p.1 < 2 * uhatDim | none => True) :
    let L := mkLayer28 q k ov
    let x := vs.getD i (List.replicate uhatDim 0) ++ L.attnVec vs i
    ((L.eval vs).getD i []).getD c 0 =
      match ov c with
      | some sp => (sp.1.map fun p ↦ p.2 * x.getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0 := by
  intro L x
  have hvi : (vs.getD i (List.replicate uhatDim 0)).length = uhatDim := by
    rw [getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
  have hatt : (L.attnVec vs i).length = uhatDim := by
    cases hsel : L.selectIndex vs i with
    | none => rw [L.attnVec_of_selectIndex_none hsel]; simp [L]
    | some j =>
      have hj : j < vs.length := ((L.selectIndex_eq_some_iff vs i j).mp hsel).1
      rw [L.attnVec_of_selectIndex_some hsel, getD_eq_getElem _ _ hj]
      exact hvs _ (List.getElem_mem hj)
  have hxLen : x.length = 2 * uhatDim := by
    simp only [x, List.length_append, hvi, hatt]; omega
  rw [getD_uhaLayer_eval L vs i hi]
  change ((mkAffine (2 * uhatDim) (mkRows28 ov)).eval x).getD c 0 = _
  have hcRows : c < (mkRows28 ov).length := by simp [hc]
  have hrow : (mkRows28 ov)[c]'hcRows =
      match ov c with | some sp => sp | none => ([(c, 1)], 0) :=
    getElem_mkRows28 ov c hcRows
  rw [getD_eval_mkAffine (2 * uhatDim) (mkRows28 ov) x hxLen c hcRows (by
    rw [hrow]; cases h : ov c with
    | some sp => simpa [h] using hb
    | none => intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)]
  rw [hrow]
  cases h : ov c with
  | some sp => rfl
  | none =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [getD_append_left_of_eq _ _ 0 c (by rw [hvi]; exact hc),
      getD_eq_getElem vs _ hi, getD_eq_getElem vs _ hi]

/-- Every output vector of `mkLayer28` has length `uhatDim`. -/
theorem length_vec_eval_mkLayer28 (q k : AffineMap)
    (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (vs : List (List ℚ)) :
    ∀ v ∈ (mkLayer28 q k ov).eval vs, v.length = uhatDim := by
  intro v hv
  obtain ⟨_, _, rfl⟩ := ((mkLayer28 q k ov).mem_eval_iff vs v).mp hv
  have hwf : (mkAffine (2 * uhatDim) (mkRows28 ov)).WellFormed :=
    wellFormed_mkAffine (2 * uhatDim) (mkRows28 ov) (by decide) (by simp)
  simpa using (mkAffine (2 * uhatDim) (mkRows28 ov)).length_eval hwf _

/-- Length and vector-dimension invariance across a chain of coordinate ReLU layers. -/
theorem relu_chain_len (d : ℕ) (ks : List ℕ) (vs : List (List ℚ))
    (hvs : ∀ v ∈ vs, v.length = d) :
    (ks.foldl (fun acc k ↦ (UHATLayer.relu d k).eval acc) vs).length = vs.length ∧
    ∀ v ∈ ks.foldl (fun acc k ↦ (UHATLayer.relu d k).eval acc) vs, v.length = d := by
  induction ks generalizing vs with
  | nil => exact ⟨rfl, hvs⟩
  | cons k ks ih =>
    simp only [List.foldl_cons]
    have h1 := ih ((UHATLayer.relu d k).eval vs) (length_vec_relu_eval d k vs hvs)
    exact ⟨by rw [h1.1, UHATLayer.length_eval], h1.2⟩

/-- Coordinate-level evaluation of a chain of ReLU layers on width-28 vectors. -/
theorem getD_relu_chain_eq (ks : List ℕ) (vs : List (List ℚ))
    (hDim : ∀ v ∈ vs, v.length = uhatDim) (i : ℕ) (hi : i < vs.length)
    (c : ℕ) (hc : c < uhatDim) :
    ((ks.foldl (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) vs).getD i []).getD c 0 =
      if c ∈ ks then max 0 ((vs.getD i []).getD c 0) else (vs.getD i []).getD c 0 := by
  induction ks generalizing vs with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hDim' := length_vec_relu_eval uhatDim k vs hDim
    have hi' : i < ((UHATLayer.relu uhatDim k).eval vs).length := by
      simpa [UHATLayer.length_eval] using hi
    rw [ih _ hDim' hi']
    by_cases hck : c = k
    · subst hck
      have hlen : (vs.getD i []).length = uhatDim := by
        rw [getD_eq_getElem _ _ hi]; exact hDim _ (List.getElem_mem hi)
      rw [getD_relu_eval_eq uhatDim c vs i hi (by omega)]
      by_cases hmem : c ∈ ks
      · simp [hmem]
      · simp [hmem]
    · rw [getD_relu_eval_ne uhatDim k c vs i hi hck]
      simp [hck]

/-- Combined evaluation of `mkLayer28` followed by a chain of ReLU layers. -/
theorem getD_relu_mkLayer28 (q k : AffineMap)
    (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (ks : List ℕ)
    (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim)
    (i : ℕ) (hi : i < vs.length) (c : ℕ) (hc : c < uhatDim)
    (hb : match ov c with | some sp => ∀ p ∈ sp.1, p.1 < 2 * uhatDim | none => True) :
    let L := mkLayer28 q k ov
    let vs' := ks.foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc) (L.eval vs)
    let x := vs.getD i (List.replicate uhatDim 0) ++ L.attnVec vs i
    let raw := match ov c with
      | some sp => (sp.1.map fun p ↦ p.2 * x.getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    (vs'.getD i []).getD c 0 = if c ∈ ks then max 0 raw else raw := by
  intro L vs' x raw
  have hLdim := length_vec_eval_mkLayer28 q k ov vs
  have hi' : i < (L.eval vs).length := by simpa [UHALayer.length_eval] using hi
  rw [getD_relu_chain_eq ks (L.eval vs) hLdim i hi' c hc]
  rw [getD_eval_mkLayer28 q k ov vs hvs i hi c hc hb]

/-- Reading a self-coordinate `k < uhatDim` from `v_i ++ attV`. -/
theorem getD_self_of_concat {vs : List (List ℚ)} (hvs : ∀ v ∈ vs, v.length = uhatDim)
    {i : ℕ} (hi : i < vs.length) (attV : List ℚ) {k : ℕ} (hk : k < uhatDim) :
    (vs.getD i (List.replicate uhatDim 0) ++ attV).getD k 0 = (vs.getD i []).getD k 0 := by
  have hviLen : (vs.getD i (List.replicate uhatDim 0)).length = uhatDim := by
    rw [getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
  rw [getD_append_left_of_eq _ _ 0 k (by rw [hviLen]; exact hk),
    getD_eq_getElem vs _ hi, getD_eq_getElem vs _ hi]

/-- Reading an attended coordinate `att k` from `v_i ++ attV`. -/
theorem getD_att_of_concat {vs : List (List ℚ)} (hvs : ∀ v ∈ vs, v.length = uhatDim)
    {i : ℕ} (hi : i < vs.length) (attV : List ℚ) (k : ℕ) :
    (vs.getD i (List.replicate uhatDim 0) ++ attV).getD (att k) 0 = attV.getD k 0 := by
  have hviLen : (vs.getD i (List.replicate uhatDim 0)).length = uhatDim := by
    rw [getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
  rw [getD_append_right_of_eq _ _ 0 (att k) (by rw [hviLen]; exact Nat.le_add_right uhatDim k)]
  simp only [hviLen, Nat.add_sub_cancel_left]

/-- Coordinate-level evaluation of `mkQK28`. -/
theorem getD_eval_mkQK28 (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (u : List ℚ)
    (hu : u.length = uhatDim) (c : ℕ) (hc : c < uhatDim)
    (hb : match ov c with | some sp => ∀ p ∈ sp.1, p.1 < uhatDim | none => True) :
    ((mkQK28 ov).eval u).getD c 0 =
      match ov c with
      | some sp => (sp.1.map fun p ↦ p.2 * u.getD p.1 0).sum + sp.2
      | none => 0 :=
  getD_eval_mkQK28_eq ov u hu c hc hb

/-- Truncated dot product when the left vector vanishes from coordinate `k` onward. -/
theorem dotProd_prefix_eq (k : ℕ) (hk : k ≤ uhatDim) (u v : List ℚ)
    (hu : u.length = uhatDim) (hv : v.length = uhatDim)
    (hzero : ∀ j, k ≤ j → j < uhatDim → u.getD j 0 = 0) :
    dotProd u v = ((List.range k).map fun j ↦ u.getD j 0 * v.getD j 0).sum := by
  have h1 : dotProd u v = ((List.range uhatDim).map fun j ↦ u.getD j 0 * v.getD j 0).sum := by
    rw [dotProd_eq_sum_zipWith]
    have hzip : ∀ (a b : List ℚ), a.length = b.length →
        (List.zipWith (· * ·) a b).sum =
          ((List.range a.length).map fun j ↦ a.getD j 0 * b.getD j 0).sum := by
      intro a
      induction a with
      | nil => intro b hb; cases b <;> simp_all
      | cons x xs ih =>
        intro b hb; cases b with
        | nil => simp at hb
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hb
          simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons,
            List.range_succ_eq_map, List.map_cons, List.map_map, List.getD_cons_zero]
          congr 1; rw [ih ys hb]; rfl
    rw [hzip u v (by omega), hu]
  rw [h1]
  have hsplit : List.range uhatDim = List.range k ++ (List.range (uhatDim - k)).map (· + k) := by
    conv_lhs => rw [show uhatDim = k + (uhatDim - k) by omega, List.range_add]
    congr 1; apply List.map_congr_left; intro x _; omega
  rw [hsplit, List.map_append, List.sum_append]
  have htail : (((List.range (uhatDim - k)).map (· + k)).map
      fun j ↦ u.getD j 0 * v.getD j 0).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    rcases hy with ⟨j, ⟨x, hx, rfl⟩, rfl⟩
    rw [hzero (x + k) (by omega) (by omega), zero_mul]
  rw [htail, add_zero]

/-- Output length of `mkQK28` is always `uhatDim`. -/
theorem length_eval_mkQK28 (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (u : List ℚ) :
    ((mkQK28 ov).eval u).length = uhatDim :=
  length_eval_mkQK28_eq ov u

/-- Attention score formula for `prevHashAttnLayer`. -/
theorem score_prevHashAttnLayer {u v : List ℚ}
    (hu : u.length = uhatDim) (hv : v.length = uhatDim) :
    prevHashAttnLayer.score u v = v.getD cIsHash 0 := by
  rw [UHALayer.score_eq_dotProd, prevHashAttnLayer_query, prevHashAttnLayer_key]
  rw [dotProd_prefix_eq 1 (by decide) _ _ (length_eval_mkQK28 _ u) (length_eval_mkQK28 _ v)
    (fun j hj1 hj2 ↦ by
      have h0 : j ≠ 0 := by omega
      rw [getD_eval_mkQK28 _ u hu j hj2 (by simp [h0])]
      simp [h0])]
  simp only [List.range_one, List.map_singleton, List.sum_singleton]
  have hb0 : ∀ p ∈ ([(cIsHash, (1 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  rw [getD_eval_mkQK28 _ u hu 0 (by decide) (by simp),
    getD_eval_mkQK28 _ v hv 0 (by decide) hb0]
  simp

/-- Attention score formula for `vertMatchAttnLayer`. -/
theorem score_vertMatchAttnLayer {u v : List ℚ}
    (hu : u.length = uhatDim) (hv : v.length = uhatDim) :
    vertMatchAttnLayer.score u v =
      4 * v.getD cIsHash 0 + 2 * u.getD cU 0 * v.getD cProd 0 - v.getD cBadBit 0 := by
  rw [UHALayer.score_eq_dotProd, vertMatchAttnLayer_query, vertMatchAttnLayer_key]
  rw [dotProd_prefix_eq 3 (by decide) _ _ (length_eval_mkQK28 _ u) (length_eval_mkQK28 _ v)
    (fun j hj1 hj2 ↦ by
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      rw [getD_eval_mkQK28 _ u hu j hj2 (by simp [h0, h1, h2])]
      simp [h0, h1, h2])]
  have hr : List.range 3 = [0, 1, 2] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hb0 : ∀ p ∈ ([(cIsHash, (1 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  have hb1u : ∀ p ∈ ([(cU, (2 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  have hb1v : ∀ p ∈ ([(cProd, (1 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  have hb2v : ∀ p ∈ ([(cBadBit, (1 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  rw [getD_eval_mkQK28 _ u hu 0 (by decide) (by simp),
    getD_eval_mkQK28 _ v hv 0 (by decide) hb0,
    getD_eval_mkQK28 _ u hu 1 (by decide) hb1u,
    getD_eval_mkQK28 _ v hv 1 (by decide) hb1v,
    getD_eval_mkQK28 _ u hu 2 (by decide) (by simp),
    getD_eval_mkQK28 _ v hv 2 (by decide) hb2v]
  simp; ring

/-- Attention score formula for `etopAttnLayer`. -/
theorem score_etopAttnLayer {u v : List ℚ}
    (hu : u.length = uhatDim) (hv : v.length = uhatDim) :
    etopAttnLayer.score u v = v.getD cS1 0 + v.getD cS2 0 := by
  rw [UHALayer.score_eq_dotProd, etopAttnLayer_query, etopAttnLayer_key]
  rw [dotProd_prefix_eq 2 (by decide) _ _ (length_eval_mkQK28 _ u) (length_eval_mkQK28 _ v)
    (fun j hj1 hj2 ↦ by
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      rw [getD_eval_mkQK28 _ u hu j hj2 (by simp [h0, h1])]
      simp [h0, h1])]
  have hr : List.range 2 = [0, 1] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hb0 : ∀ p ∈ ([(cS1, (1 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  have hb1 : ∀ p ∈ ([(cS2, (1 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  rw [getD_eval_mkQK28 _ u hu 0 (by decide) (by simp),
    getD_eval_mkQK28 _ v hv 0 (by decide) hb0,
    getD_eval_mkQK28 _ u hu 1 (by decide) (by simp),
    getD_eval_mkQK28 _ v hv 1 (by decide) hb1]
  simp

/-- Attention score formula for `finalAggAttnLayer`. -/
theorem score_finalAggAttnLayer {u v : List ℚ}
    (hu : u.length = uhatDim) (hv : v.length = uhatDim) :
    finalAggAttnLayer.score u v = v.getD cErrA 0 := by
  rw [UHALayer.score_eq_dotProd, finalAggAttnLayer_query, finalAggAttnLayer_key]
  rw [dotProd_prefix_eq 1 (by decide) _ _ (length_eval_mkQK28 _ u) (length_eval_mkQK28 _ v)
    (fun j hj1 hj2 ↦ by
      have h0 : j ≠ 0 := by omega
      rw [getD_eval_mkQK28 _ u hu j hj2 (by simp [h0])]
      simp [h0])]
  simp only [List.range_one, List.map_singleton, List.sum_singleton]
  have hb0 : ∀ p ∈ ([(cErrA, (1 : ℚ))] : List (ℕ × ℚ)), p.1 < uhatDim := by
    simp only [List.mem_singleton, forall_eq]; decide
  rw [getD_eval_mkQK28 _ u hu 0 (by decide) (by simp),
    getD_eval_mkQK28 _ v hv 0 (by decide) hb0]
  simp

/-- Attention score of any shift layer `mkShiftLayer28` is identically `0`. -/
theorem score_mkShiftLayer28 (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (u v : List ℚ) :
    (mkShiftLayer28 ov).score u v = 0 := by
  rw [UHALayer.score_eq_dotProd, mkShiftLayer28_query, eval_zeroAffine, dotProd_zero_replicate]

/-! ### Stage 1 & Stage 2 Exact Invariants -/

/-- Token-level tile decoded from symbol `a : ℕ` (default `⟨0, 0, 0, 0⟩` on non-tiles). -/
@[expose] def symTile (T : List WangTile) (a : ℕ) : WangTile :=
  if 3 ≤ a then T.getD (a - 3) ⟨0, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩

/-- On any tile-alphabet symbol `a ≥ 3`, `symTile T a` reads entry `a - 3` from `T`. -/
theorem symTile_of_ge {T : List WangTile} {a : ℕ} (ha : 3 ≤ a) :
    symTile T a = T.getD (a - 3) ⟨0, 0, 0, 0⟩ := by
  simp [symTile, ha]

/-- For an in-bounds tile symbol `3 ≤ a < T.length + 3`, `symTile T a` lies in `T`. -/
theorem symTile_mem {T : List WangTile} {a : ℕ} (h3 : 3 ≤ a) (hlt : a < T.length + 3) :
    symTile T a ∈ T := by
  rw [symTile_of_ge h3, getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- Coordinate specification of `tilingEmb inst` on any alphabet symbol `a`. -/
theorem emb_getD_spec (inst : ExpTilingInstance) (a : Fin (inst.tiles.length + 3)) :
    let v := (tilingEmb inst).getD a.val (List.replicate uhatDim 0)
    let t := symTile inst.tiles a.val
    v.length = uhatDim ∧
    v.getD cIsBit 0 = (if a.val < 2 then 1 else 0) ∧
    v.getD cBit 0 = (if a.val = 1 then 1 else 0) ∧
    v.getD cIsHash 0 = (if a.val = 2 then 1 else 0) ∧
    v.getD cIsTile 0 = (if 3 ≤ a.val then 1 else 0) ∧
    v.getD cTop 0 = (t.top : ℚ) ∧
    v.getD cBot 0 = (t.bottom : ℚ) ∧
    v.getD cLeft 0 = (t.left : ℚ) ∧
    v.getD cRight 0 = (t.right : ℚ) ∧
    v.getD cTop01 0 = (if 3 ≤ a.val ∧ t.top ≠ 0 then 1 else 0) ∧
    v.getD cBot01 0 = (if 3 ≤ a.val ∧ t.bottom ≠ 0 then 1 else 0) ∧
    v.getD cLeft01 0 = (if 3 ≤ a.val ∧ t.left ≠ 0 then 1 else 0) ∧
    v.getD cRight01 0 = (if 3 ≤ a.val ∧ t.right ≠ 0 then 1 else 0) ∧
    v.getD cIsFin 0 = (if 3 ≤ a.val ∧ t = inst.finalTile then 1 else 0) ∧
    v.getD cDelta 0 = 1 ∧
    v.getD cU 0 = 0 ∧
    v.getD cWBase 0 = 0 ∧
    v.getD cProd 0 = 0 ∧
    v.getD cBadBit 0 = 0 ∧
    v.getD cNotHashN 0 = (if a.val = 2 then 0 else 1) := by
  rcases a with ⟨k, hk⟩
  rcases k with _ | _ | _ | k'
  · dsimp only
    have h0 : (tilingEmb inst).getD 0 (List.replicate uhatDim 0) = embZero := rfl
    rw [h0]
    simpa only [symTile, show ¬(3 ≤ (0 : ℕ)) by decide, show (0 : ℕ) < 2 by decide,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, false_and,
      Nat.cast_zero] using embZero_coords
  · dsimp only
    have h1 : (tilingEmb inst).getD 1 (List.replicate uhatDim 0) = embOne := rfl
    rw [h1]
    simpa only [symTile, show ¬(3 ≤ (1 : ℕ)) by decide, show (1 : ℕ) < 2 by decide,
      show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, false_and, Nat.cast_zero] using embOne_coords
  · dsimp only
    have h2 : (tilingEmb inst).getD 2 (List.replicate uhatDim 0) = embHash := rfl
    rw [h2]
    simpa only [symTile, show ¬(3 ≤ (2 : ℕ)) by decide, show ¬((2 : ℕ) < 2) by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, false_and, Nat.cast_zero] using embHash_coords
  · dsimp only
    have hk' : k' < inst.tiles.length := by omega
    have h3 := tilingEmb_getD_tile inst hk'
    have ht : symTile inst.tiles (k' + 3) = inst.tiles[k']'hk' := by
      simp only [symTile, show 3 ≤ k' + 3 by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact getD_eq_getElem _ _ hk'
    rw [h3, ht]
    have hc := embTile_coords inst.finalTile (inst.tiles[k']'hk')
    refine ⟨hc.1, ?_⟩
    simp only [hc.2, show ¬(k' + 3 < 2) by omega, show k' + 3 ≠ 1 by omega,
      show k' + 3 ≠ 2 by omega, show 3 ≤ k' + 3 by omega, ↓reduceIte, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h : (inst.tiles[k']'hk').top = 0 <;> simp [h]
    · by_cases h : (inst.tiles[k']'hk').bottom = 0 <;> simp [h]
    · by_cases h : (inst.tiles[k']'hk').left = 0 <;> simp [h]
    · by_cases h : (inst.tiles[k']'hk').right = 0 <;> simp [h]

/-- Exact Stage 1 invariant after `t` Horner + format shift iterations. -/
theorem horner_stage_spec (inst : ExpTilingInstance)
    (w : List (Fin (inst.tiles.length + 3))) (t : ℕ) :
    let vs₀ := w.map fun a ↦ (tilingEmb inst).getD a.val (List.replicate uhatDim 0)
    let vs := ((List.replicate t hornerStepLayers).flatten).foldl (fun acc L ↦ L.eval acc) vs₀
    vs.length = w.length ∧
    (∀ v ∈ vs, v.length = uhatDim) ∧
    ∀ i (hi : i < w.length),
      let v := vs.getD i []
      let v0 := vs₀.getD i []
      (∀ c ≤ 12, v.getD c 0 = v0.getD c 0) ∧
      v.getD cDelta 0 = (1 / 2 : ℚ) ^ t ∧
      (∃ x : ℕ, x < 2 ^ t ∧ v.getD cU 0 = (x : ℚ) * (1 / 2 : ℚ) ^ t ∧
        (t ≤ i → x = bitsVal t fun k ↦
          decide ((w.getD (i - t + k) ⟨0, by omega⟩).val = 1))) ∧
      v.getD cWBase 0 + (1 / 2 : ℚ) * v.getD cProd 0 = (v.getD cU 0) ^ 2 ∧
      (∃ bad : ℕ, v.getD cBadBit 0 = (bad : ℚ) ∧
        (bad = 0 ↔ t ≤ i ∧ ∀ r < t, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2)) ∧
      v.getD cNotHashN 0 =
        (if i < t ∨ (w.getD (i - t) ⟨0, by omega⟩).val = 2 then 0 else 1) := by
  intro vs₀
  have hvs0Len : vs₀.length = w.length := List.length_map _
  have hvs0Dim : ∀ v ∈ vs₀, v.length = uhatDim := by
    intro v hv
    simp only [vs₀, List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact (emb_getD_spec inst a).1
  induction t with
  | zero =>
    dsimp only [List.replicate_zero, List.flatten_nil, List.foldl_nil]
    refine ⟨hvs0Len, hvs0Dim, fun i hi ↦ ?_⟩
    have hv0 : vs₀.getD i [] = (tilingEmb inst).getD w[i].val (List.replicate uhatDim 0) := by
      rw [getD_eq_getElem _ _ (by omega)]; simp [vs₀]
    have hsp := emb_getD_spec inst w[i]
    rw [← hv0] at hsp
    refine ⟨fun _ _ ↦ rfl, by simpa using hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨0, Nat.one_pos,
        by rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp, fun _ ↦ rfl⟩,
      by rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; norm_num,
      ⟨0, by rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp, by simp⟩, ?_⟩
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    have hwi : w.getD (i - 0) ⟨0, by omega⟩ = w[i] := by
      simpa [Nat.sub_zero] using getD_eq_getElem w (⟨0, by omega⟩ : Fin (inst.tiles.length + 3)) hi
    rw [hwi]; simp
  | succ t ih =>
    obtain ⟨hLen, hDim, hSpec⟩ := ih
    let vs := ((List.replicate t hornerStepLayers).flatten).foldl (fun acc L ↦ L.eval acc) vs₀
    have hvsLen : vs.length = w.length := hLen
    have hvsDim : ∀ v ∈ vs, v.length = uhatDim := hDim
    have hRep : (List.replicate (t + 1) hornerStepLayers).flatten =
        (List.replicate t hornerStepLayers).flatten ++ hornerStepLayers := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    dsimp only
    rw [hRep, eval_layers_append]
    let vsA := hornerAttnLayer.eval vs
    let vsR := (UHATLayer.relu uhatDim cProd).eval vsA
    have hStepEq : hornerStepLayers.foldl (fun acc L ↦ L.eval acc) vs = vsR := rfl
    change (hornerStepLayers.foldl (fun acc L ↦ L.eval acc) vs).length = w.length ∧
      (∀ v ∈ hornerStepLayers.foldl (fun acc L ↦ L.eval acc) vs, v.length = uhatDim) ∧ _
    rw [hStepEq]
    have hALen : vsA.length = w.length := by rw [UHALayer.length_eval, hvsLen]
    have hADim : ∀ v ∈ vsA, v.length = uhatDim := length_vec_eval_mkLayer28 _ _ _ vs
    have hRLen : vsR.length = w.length := by simp [vsR, hALen]
    have hRDim : ∀ v ∈ vsR, v.length = uhatDim :=
      length_vec_relu_eval uhatDim cProd vsA hADim
    refine ⟨hRLen, hRDim, fun i hi ↦ ?_⟩
    have hiVs : i < vs.length := by omega
    have hiA : i < vsA.length := by omega
    have hAgetD : (vsA.getD i []).length = uhatDim := by
      rw [getD_eq_getElem _ _ hiA]; exact hADim _ (List.getElem_mem hiA)
    have hRne : ∀ c ≠ cProd, (vsR.getD i []).getD c 0 = (vsA.getD i []).getD c 0 :=
      fun c hne ↦ getD_relu_eval_ne uhatDim cProd c vsA i hiA hne
    have hReq : (vsR.getD i []).getD cProd 0 = max 0 ((vsA.getD i []).getD cProd 0) :=
      getD_relu_eval_eq uhatDim cProd vsA i hiA (by rw [hAgetD]; decide)
    have hAttn : ∀ c < uhatDim,
        (vsA.getD i []).getD c 0 =
          match (fun c ↦
            if c = cDelta then some ([(cDelta, 1 / 2)], 0)
            else if c = cU then some ([(att cU, 1 / 2), (att cBit, 1 / 2)], 0)
            else if c = cWBase then
              some ([(att cWBase, 1 / 4), (att cProd, 1 / 8), (att cBit, 1 / 4)], 0)
            else if c = cProd then some ([(att cU, 1), (att cBit, 1)], -1)
            else if c = cBadBit then some ([(att cBadBit, 1), (att cIsBit, -1)], 1)
            else if c = cNotHashN then some ([(att cNotHashN, 1)], 0)
            else none) c with
          | some sp =>
            (sp.1.map fun p ↦ p.2 *
              (vs.getD i (List.replicate uhatDim 0) ++
                hornerAttnLayer.attnVec vs i).getD p.1 0).sum + sp.2
          | none => (vs.getD i []).getD c 0 := by
      intro c hc
      apply getD_eval_mkLayer28 _ _ _ vs hvsDim i hiVs c hc
      apply ov_bounds_of_all _ (2 * uhatDim) _ c hc
      decide
    have hSel := selectIndex_strictFuture_rightmost_zero hornerAttnLayer vs rfl rfl
      (score_mkShiftLayer28 _) i hiVs
    have hviLen : (vs.getD i (List.replicate uhatDim 0)).length = uhatDim := by
      rw [getD_eq_getElem _ _ hiVs]; exact hvsDim _ (List.getElem_mem hiVs)
    have hPrev : ∀ k < uhatDim,
        (vs.getD i (List.replicate uhatDim 0) ++ hornerAttnLayer.attnVec vs i).getD (att k) 0 =
          if i = 0 then 0 else (vs.getD (i - 1) []).getD k 0 := by
      intro k hk
      rw [getD_append_right_of_eq _ _ 0 (att k) (by rw [hviLen]; exact Nat.le_add_right uhatDim k)]
      simp only [hviLen, Nat.add_sub_cancel_left]
      by_cases hi0 : i = 0
      · have hSel0 : hornerAttnLayer.selectIndex vs i = none := hSel.1 hi0
        simp only [hi0, ↓reduceIte]
        rw [hi0] at hSel0
        rw [hornerAttnLayer.attnVec_of_selectIndex_none hSel0,
          getD_eq_getElem _ _ (by simp [hk]),
          List.getElem_replicate]
      · have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
        simp only [hi0, ↓reduceIte]
        rw [hornerAttnLayer.attnVec_of_selectIndex_some (hSel.2 hiPos),
          getD_eq_getElem vs _ (by omega), getD_eq_getElem vs _ (by omega)]
    have hSelf : ∀ k < uhatDim,
        (vs.getD i (List.replicate uhatDim 0) ++ hornerAttnLayer.attnVec vs i).getD k 0 =
          (vs.getD i []).getD k 0 := fun k hk ↦ getD_self_of_concat hvsDim hiVs _ hk
    obtain ⟨h0_12, hDelta, ⟨x_i, hx_i_lt, hx_i_eq, hx_i_bits⟩, hSq,
      ⟨bad_i, hbad_i, hbad_iff⟩, hNH⟩ := hSpec i hi
    refine ⟨fun c hc ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRne c (by change c ≠ 16; omega), hAttn c (by change c < 28; omega)]
      have hne1 : c ≠ cDelta := by change c ≠ 13; omega
      have hne2 : c ≠ cU := by change c ≠ 14; omega
      have hne3 : c ≠ cWBase := by change c ≠ 15; omega
      have hne4 : c ≠ cProd := by change c ≠ 16; omega
      have hne5 : c ≠ cBadBit := by change c ≠ 17; omega
      have hne6 : c ≠ cNotHashN := by change c ≠ 18; omega
      simp only [hne1, hne2, hne3, hne4, hne5, hne6, ↓reduceIte]
      exact h0_12 c hc
    · rw [hRne cDelta (by decide), hAttn cDelta (by decide)]
      simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hSelf cDelta (by decide), hDelta, pow_succ']
    · by_cases hi0 : i = 0
      · refine ⟨0, Nat.two_pow_pos _, ?_, fun hle ↦ by omega⟩
        rw [hRne cU (by decide), hAttn cU (by decide)]
        simp only [show cU ≠ cDelta by decide, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        rw [hPrev cU (by decide), hPrev cBit (by decide)]
        simp [hi0]
      · have hi' : i - 1 < w.length := by omega
        obtain ⟨h0_12', _, ⟨x', hx'_lt, hx'_eq, hx'_bits⟩, _, _, _⟩ := hSpec (i - 1) hi'
        change (vs.getD (i - 1) []).getD cU 0 = (x' : ℚ) * (1 / 2 : ℚ) ^ t at hx'_eq
        have hv0' : vs₀.getD (i - 1) [] =
            (tilingEmb inst).getD (w[i - 1]'hi').val (List.replicate uhatDim 0) := by
          rw [getD_eq_getElem _ _ (by omega)]; simp [vs₀]
        have hBit' : (vs.getD (i - 1) []).getD cBit 0 =
            if (w[i - 1]'hi').val = 1 then 1 else 0 := by
          rw [h0_12' cBit (by decide), hv0']; exact (emb_getD_spec inst (w[i - 1]'hi')).2.2.1
        let bNat : ℕ := if (w[i - 1]'hi').val = 1 then 1 else 0
        refine ⟨x' + bNat * 2 ^ t, ?_, ?_, ?_⟩
        · have hb01 : bNat = 0 ∨ bNat = 1 := by simp only [bNat]; split_ifs <;> simp
          rw [pow_succ']
          have : bNat * 2 ^ t ≤ 2 ^ t := by rcases hb01 with h | h <;> simp [h]
          omega
        · rw [hRne cU (by decide), hAttn cU (by decide)]
          simp only [show cU ≠ cDelta by decide, ↓reduceIte, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          rw [hPrev cU (by decide), hPrev cBit (by decide)]
          simp only [hi0, ↓reduceIte, hx'_eq, hBit']
          have hbCast : (if (w[i - 1]'hi').val = 1 then (1 : ℚ) else 0) = (bNat : ℚ) := by
            simp only [bNat]; split_ifs <;> simp
          rw [hbCast, pow_succ']
          have hpow : (2 : ℚ) ^ t * (1 / 2 : ℚ) ^ t = 1 := by
            rw [← mul_pow]; norm_num
          push_cast; linear_combination -(bNat : ℚ) * (1 / 2 : ℚ) * hpow
        · intro hle
          have hle' : t ≤ i - 1 := by omega
          have hx'Eq := hx'_bits hle'
          have hbitsSucc : bitsVal (t + 1)
              (fun k ↦ decide ((w.getD (i - (t + 1) + k) ⟨0, by omega⟩).val = 1)) =
              bitsVal t (fun k ↦ decide ((w.getD (i - (t + 1) + k) ⟨0, by omega⟩).val = 1)) +
                if decide ((w.getD (i - (t + 1) + t) ⟨0, by omega⟩).val = 1) then
                  2 ^ t else 0 := rfl
          rw [hbitsSucc]
          have h1 : (fun k ↦ decide ((w.getD (i - 1 - t + k) ⟨0, by omega⟩).val = 1)) =
              (fun k ↦ decide ((w.getD (i - (t + 1) + k) ⟨0, by omega⟩).val = 1)) := by
            funext k
            have hidx : i - 1 - t + k = i - (t + 1) + k := by omega
            simp only [hidx]
          rw [← h1, ← hx'Eq]
          have h2 : i - (t + 1) + t = i - 1 := by omega
          rw [h2, getD_eq_getElem _ _ hi']
          simp only [bNat, decide_eq_true_eq]
          split_ifs <;> simp
    · rw [hRne cWBase (by decide), hReq, hRne cU (by decide),
        hAttn cWBase (by decide), hAttn cProd (by decide), hAttn cU (by decide)]
      simp only [show cWBase ≠ cDelta by decide, show cWBase ≠ cU by decide,
        show cProd ≠ cDelta by decide, show cProd ≠ cU by decide, show cProd ≠ cWBase by decide,
        show cU ≠ cDelta by decide, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [hPrev cWBase (by decide), hPrev cProd (by decide), hPrev cBit (by decide),
        hPrev cU (by decide)]
      by_cases hi0 : i = 0
      · simp [hi0]
      · have hi' : i - 1 < w.length := by omega
        obtain ⟨h0_12', _, ⟨x', hx'_lt, hx'_eq, _⟩, hSq', _, _⟩ := hSpec (i - 1) hi'
        change (vs.getD (i - 1) []).getD cU 0 = (x' : ℚ) * (1 / 2 : ℚ) ^ t at hx'_eq
        change (vs.getD (i - 1) []).getD cWBase 0 +
            (1 / 2 : ℚ) * (vs.getD (i - 1) []).getD cProd 0 =
          ((vs.getD (i - 1) []).getD cU 0) ^ 2 at hSq'
        have hv0' : vs₀.getD (i - 1) [] =
            (tilingEmb inst).getD (w[i - 1]'hi').val (List.replicate uhatDim 0) := by
          rw [getD_eq_getElem _ _ (by omega)]; simp [vs₀]
        have hBit' : (vs.getD (i - 1) []).getD cBit 0 =
            if (w[i - 1]'hi').val = 1 then 1 else 0 := by
          rw [h0_12' cBit (by decide), hv0']; exact (emb_getD_spec inst (w[i - 1]'hi')).2.2.1
        simp only [hi0, ↓reduceIte]
        set u' := (vs.getD (i - 1) []).getD cU 0
        set b' := (vs.getD (i - 1) []).getD cBit 0
        have hu'0 : 0 ≤ u' := by
          rw [show u' = (x' : ℚ) * (1 / 2 : ℚ) ^ t from hx'_eq]
          positivity
        have hu'1 : u' ≤ 1 := by
          rw [show u' = (x' : ℚ) * (1 / 2 : ℚ) ^ t from hx'_eq]
          have hltq : (x' : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast le_of_lt hx'_lt
          have hpow : (2 : ℚ) ^ t * (1 / 2 : ℚ) ^ t = 1 := by rw [← mul_pow]; norm_num
          nlinarith [pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) t]
        have hb' : b' = 0 ∨ b' = 1 := by rw [hBit']; split_ifs <;> simp
        have hprod : max 0 (1 * u' + 1 * b' + -1) = u' * b' := by
          simpa [one_mul, sub_eq_add_neg] using relu_prod_bit hu'0 hu'1 hb'
        rw [hprod]
        have hbSq : b' ^ 2 = b' := by rcases hb' with h | h <;> simp [h]
        linear_combination (1 / 4 : ℚ) * hSq' - (1 / 4 : ℚ) * hbSq
    · rw [hRne cBadBit (by decide), hAttn cBadBit (by decide)]
      simp only [show cBadBit ≠ cDelta by decide, show cBadBit ≠ cU by decide,
        show cBadBit ≠ cWBase by decide, show cBadBit ≠ cProd by decide, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [hPrev cBadBit (by decide), hPrev cIsBit (by decide), add_zero]
      by_cases hi0 : i = 0
      · refine ⟨1, by simp [hi0], by simp [hi0]⟩
      · have hi' : i - 1 < w.length := by omega
        obtain ⟨h0_12', _, _, _, ⟨bad', hbad', hbad'Iff⟩, _⟩ := hSpec (i - 1) hi'
        change (vs.getD (i - 1) []).getD cBadBit 0 = (bad' : ℚ) at hbad'
        have hv0' : vs₀.getD (i - 1) [] =
            (tilingEmb inst).getD (w[i - 1]'hi').val (List.replicate uhatDim 0) := by
          rw [getD_eq_getElem _ _ (by omega)]; simp [vs₀]
        have hIsBit' : (vs.getD (i - 1) []).getD cIsBit 0 =
            if (w[i - 1]'hi').val < 2 then 1 else 0 := by
          rw [h0_12' cIsBit (by decide), hv0']; exact (emb_getD_spec inst (w[i - 1]'hi')).2.1
        simp only [hi0, ↓reduceIte, hbad', hIsBit']
        refine ⟨bad' + if (w[i - 1]'hi').val < 2 then 0 else 1, ?_, ?_⟩
        · split_ifs <;> push_cast <;> ring
        · constructor
          · intro h0
            have hbad0 : bad' = 0 := by omega
            have hbitLt : (w[i - 1]'hi').val < 2 := by
              by_contra hge; simp [hge] at h0
            obtain ⟨htle, hr⟩ := hbad'Iff.mp hbad0
            refine ⟨by omega, fun r hrLt ↦ ?_⟩
            cases r with
            | zero => rw [getD_eq_getElem _ _ hi']; exact hbitLt
            | succ r' =>
              have := hr r' (by omega)
              have heq : i - 1 - (r' + 1) = i - (r' + 1 + 1) := by omega
              rwa [heq] at this
          · rintro ⟨htle, hr⟩
            have hbitLt : (w[i - 1]'hi').val < 2 := by
              have := hr 0 (Nat.succ_pos t); rwa [getD_eq_getElem _ _ hi'] at this
            have hbad0 : bad' = 0 := hbad'Iff.mpr ⟨by omega, fun r hrLt ↦ by
              have := hr (r + 1) (by omega)
              have heq : i - (r + 1 + 1) = i - 1 - (r + 1) := by omega
              rwa [heq] at this⟩
            simp [hbad0, hbitLt]
    · rw [hRne cNotHashN (by decide), hAttn cNotHashN (by decide)]
      simp only [show cNotHashN ≠ cDelta by decide, show cNotHashN ≠ cU by decide,
        show cNotHashN ≠ cWBase by decide, show cNotHashN ≠ cProd by decide,
        show cNotHashN ≠ cBadBit by decide, ↓reduceIte,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hPrev cNotHashN (by decide)]
      by_cases hi0 : i = 0
      · simp [hi0]
      · have hi' : i - 1 < w.length := by omega
        obtain ⟨_, _, _, _, _, hNH'⟩ := hSpec (i - 1) hi'
        change (vs.getD (i - 1) []).getD cNotHashN 0 = _ at hNH'
        simp only [hi0, ↓reduceIte, one_mul, hNH']
        have hsub : i - 1 - t = i - (t + 1) := by omega
        rw [hsub]
        have hiff : (i - 1 < t ∨ (w.getD (i - (t + 1)) ⟨0, by omega⟩).val = 2) ↔
            (i < t + 1 ∨ (w.getD (i - (t + 1)) ⟨0, by omega⟩).val = 2) := by omega
        simp only [hiff]

/-- Exact Stage 2 invariant after `shiftToHashLayer` and its five ReLUs. -/
theorem tilingToUHAT_stage2_spec (inst : ExpTilingInstance)
    (w : List (Fin (inst.tiles.length + 3))) :
    let vs₀ := w.map fun a ↦ (tilingEmb inst).getD a.val (List.replicate uhatDim 0)
    let vs1 := ((List.replicate inst.n hornerStepLayers).flatten).foldl
      (fun acc L ↦ L.eval acc) vs₀
    let vs2 := [cProd, cBadBit, cS0, cS1, cS2].foldl
      (fun acc k ↦ (UHATLayer.relu uhatDim k).eval acc) (shiftToHashLayer.eval vs1)
    let δ : ℚ := (1 / 2 : ℚ) ^ inst.n
    vs2.length = w.length ∧
    (∀ v ∈ vs2, v.length = uhatDim) ∧
    ∀ i (hi : i < w.length),
      let v := vs2.getD i []
      let pTile := if 0 < i then symTile inst.tiles (w[i - 1]'(by omega)).val else ⟨0, 0, 0, 0⟩
      let pIsTile : Bool := decide (0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val)
      v.getD cIsHash 0 = (if w[i].val = 2 then 1 else 0) ∧
      v.getD cIsTile 0 = (if 3 ≤ w[i].val then 1 else 0) ∧
      v.getD cDelta 0 = δ ∧
      v.getD cTop 0 = (pTile.top : ℚ) ∧
      v.getD cBot 0 = (pTile.bottom : ℚ) ∧
      v.getD cLeft 0 = (pTile.left : ℚ) ∧
      v.getD cRight 0 = (pTile.right : ℚ) ∧
      v.getD cTop01 0 = (if pIsTile ∧ pTile.top ≠ 0 then 1 else 0) ∧
      v.getD cBot01 0 = (if pIsTile ∧ pTile.bottom ≠ 0 then 1 else 0) ∧
      v.getD cLeft01 0 = (if pIsTile ∧ pTile.left ≠ 0 then 1 else 0) ∧
      v.getD cRight01 0 = (if pIsTile ∧ pTile.right ≠ 0 then 1 else 0) ∧
      v.getD cIsFin 0 = (if pIsTile ∧ pTile = inst.finalTile then 1 else 0) ∧
      (∃ x : ℕ, x < 2 ^ inst.n ∧ v.getD cU 0 = (x : ℚ) * δ ∧
        (0 < i → inst.n ≤ i - 1 → x = bitsVal inst.n fun k ↦
          decide ((w.getD (i - 1 - inst.n + k) ⟨0, by omega⟩).val = 1))) ∧
      v.getD cWBase 0 = (v.getD cU 0) ^ 2 ∧
      v.getD cProd 0 = (if w[i].val = 2 then v.getD cU 0 else 0) ∧
      v.getD cBadBit 0 = (if w[i].val = 2 then (v.getD cU 0) ^ 2 else 0) ∧
      v.getD cS0 0 =
        (if w[i].val = 2 ∧ ¬(0 < i ∧ 3 ≤ (w[i - 1]'(by omega)).val) then 1 else 0) ∧
      v.getD cS1 0 = (if 3 ≤ w[i].val ∧
          ¬(i ≤ inst.n ∨ (w.getD (i - (inst.n + 1)) ⟨0, by omega⟩).val = 2) then 1 else 0) ∧
      v.getD cS2 0 = (if inst.n ≤ i ∧ ∀ r < inst.n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2
          then 1 else 0) := by
  intro vs₀ vs1 vs2 δ
  set n := inst.n
  set W := 2 ^ n
  have hWpos : 0 < W := Nat.two_pow_pos n
  have hWδ : (W : ℚ) * δ = 1 := by
    dsimp only [W, δ]; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  obtain ⟨h1Len0, h1Dim0, h1Spec⟩ := horner_stage_spec inst w n
  have h1Len : vs1.length = w.length := h1Len0
  have h1Dim : ∀ v ∈ vs1, v.length = uhatDim := h1Dim0
  have hvs0Len : vs₀.length = w.length := List.length_map _
  let vs2A := shiftToHashLayer.eval vs1
  have h2ALen : vs2A.length = w.length := by rw [UHALayer.length_eval, h1Len]
  have h2ADim : ∀ v ∈ vs2A, v.length = uhatDim := length_vec_eval_mkLayer28 _ _ _ vs1
  have ⟨h2Len', h2Dim⟩ := relu_chain_len uhatDim [cProd, cBadBit, cS0, cS1, cS2] vs2A h2ADim
  have h2Len : vs2.length = w.length := h2Len'.trans h2ALen
  refine ⟨h2Len, h2Dim, fun i hi ↦ ?_⟩
  have hi1 : i < vs1.length := by omega
  have hi2A : i < vs2A.length := by omega
  have hSel := selectIndex_strictFuture_rightmost_zero shiftToHashLayer vs1 rfl rfl
    (score_mkShiftLayer28 _) i hi1
  have hvi1Len : (vs1.getD i (List.replicate uhatDim 0)).length = uhatDim := by
    rw [getD_eq_getElem _ _ hi1]; exact h1Dim _ (List.getElem_mem hi1)
  have hPrev : ∀ k < uhatDim,
      (vs1.getD i (List.replicate uhatDim 0) ++ shiftToHashLayer.attnVec vs1 i).getD (att k) 0 =
        if i = 0 then 0 else (vs1.getD (i - 1) []).getD k 0 := by
    intro k hk
    rw [getD_append_right_of_eq _ _ 0 (att k) (by rw [hvi1Len]; exact Nat.le_add_right uhatDim k)]
    simp only [hvi1Len, Nat.add_sub_cancel_left]
    by_cases hi0 : i = 0
    · have hSel0 : shiftToHashLayer.selectIndex vs1 i = none := hSel.1 hi0
      simp only [hi0, ↓reduceIte]
      rw [hi0] at hSel0
      rw [shiftToHashLayer.attnVec_of_selectIndex_none hSel0,
        getD_eq_getElem _ _ (by simp [hk]),
        List.getElem_replicate]
    · have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
      simp only [hi0, ↓reduceIte]
      rw [shiftToHashLayer.attnVec_of_selectIndex_some (hSel.2 hiPos),
        getD_eq_getElem vs1 _ (by omega), getD_eq_getElem vs1 _ (by omega)]
  have hSelf : ∀ k < uhatDim,
      (vs1.getD i (List.replicate uhatDim 0) ++ shiftToHashLayer.attnVec vs1 i).getD k 0 =
        (vs1.getD i []).getD k 0 := fun k hk ↦ getD_self_of_concat h1Dim hi1 _ hk
  have hA2 : ∀ c < uhatDim,
      (vs2A.getD i []).getD c 0 =
        match (fun c ↦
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
          else none) c with
        | some sp =>
          (sp.1.map fun p ↦ p.2 *
            (vs1.getD i (List.replicate uhatDim 0) ++
              shiftToHashLayer.attnVec vs1 i).getD p.1 0).sum + sp.2
        | none => (vs1.getD i []).getD c 0 := fun c hc ↦
    getD_eval_mkLayer28 _ _ _ vs1 h1Dim i hi1 c hc
      (by apply ov_bounds_of_all _ (2 * uhatDim) _ c hc; decide)
  obtain ⟨h0_12, hDelta1, _, _, ⟨bad_i, hbad_i, hbad_iff⟩, _⟩ := h1Spec i hi
  change ∀ c ≤ 12, (vs1.getD i []).getD c 0 = (vs₀.getD i []).getD c 0 at h0_12
  change (vs1.getD i []).getD cDelta 0 = (1 / 2 : ℚ) ^ n at hDelta1
  change (vs1.getD i []).getD cBadBit 0 = (bad_i : ℚ) at hbad_i
  have hv0i : vs₀.getD i [] = (tilingEmb inst).getD w[i].val (List.replicate uhatDim 0) := by
    rw [getD_eq_getElem _ _ (by omega)]; simp [vs₀]
  have hEmbI := emb_getD_spec inst w[i]
  rw [← hv0i] at hEmbI
  have hIsHashI : (vs1.getD i []).getD cIsHash 0 = if w[i].val = 2 then 1 else 0 := by
    rw [h0_12 cIsHash (by decide)]; exact hEmbI.2.2.2.1
  have hIsTileI : (vs1.getD i []).getD cIsTile 0 = if 3 ≤ w[i].val then 1 else 0 := by
    rw [h0_12 cIsTile (by decide)]; exact hEmbI.2.2.2.2.1
  have hPrevEmb : ∀ c ≤ 12,
      (if i = 0 then (0 : ℚ) else (vs1.getD (i - 1) []).getD c 0) =
        if 0 < i then ((tilingEmb inst).getD (w[i - 1]'(by omega)).val
          (List.replicate uhatDim 0)).getD c 0 else 0 := by
    intro c hc
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hi' : i - 1 < w.length := by omega
      have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
      simp only [hi0, hiPos, ↓reduceIte]
      have h0_12' : (vs1.getD (i - 1) []).getD c 0 = (vs₀.getD (i - 1) []).getD c 0 :=
        (h1Spec (i - 1) hi').1 c hc
      rw [h0_12', getD_eq_getElem vs₀ _ (by omega)]
      simp [vs₀]
  have hPrevU : ∃ x : ℕ, x < W ∧
      (if i = 0 then (0 : ℚ) else (vs1.getD (i - 1) []).getD cU 0) = (x : ℚ) * δ ∧
      (0 < i → n ≤ i - 1 → x = bitsVal n fun k ↦
        decide ((w.getD (i - 1 - n + k) ⟨0, by omega⟩).val = 1)) := by
    by_cases hi0 : i = 0
    · exact ⟨0, hWpos, by simp [hi0], fun h _ ↦ by omega⟩
    · have hi' : i - 1 < w.length := by omega
      obtain ⟨x, hx, hxeq, hxb⟩ := (h1Spec (i - 1) hi').2.2.1
      change (vs1.getD (i - 1) []).getD cU 0 = (x : ℚ) * (1 / 2 : ℚ) ^ n at hxeq
      exact ⟨x, hx, by simp only [hi0, ↓reduceIte, hxeq, δ, n], fun _ hle ↦ hxb hle⟩
  obtain ⟨xU, hxU_lt, hxU_eq, hxU_bits⟩ := hPrevU
  have hUval : (vs2.getD i []).getD cU 0 = (xU : ℚ) * δ := by
    rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cU (by decide)]
    simp only [show cU ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cU (by decide)]
    simp only [show cU ≠ cTop by decide, show cU ≠ cBot by decide, show cU ≠ cLeft by decide,
      show cU ≠ cRight by decide, show cU ≠ cTop01 by decide, show cU ≠ cBot01 by decide,
      show cU ≠ cLeft01 by decide, show cU ≠ cRight01 by decide, show cU ≠ cIsFin by decide,
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cU (by decide), hxU_eq]
  have hU0 : 0 ≤ (vs2.getD i []).getD cU 0 := by rw [hUval]; positivity
  have hU1 : (vs2.getD i []).getD cU 0 ≤ 1 := by
    rw [hUval]
    have hle : (xU : ℚ) ≤ (W : ℚ) := by exact_mod_cast le_of_lt hxU_lt
    have hδ0 : 0 ≤ δ := by positivity
    nlinarith
  have hPrevSq : (if i = 0 then (0 : ℚ) else (vs1.getD (i - 1) []).getD cWBase 0) +
      (1 / 2 : ℚ) * (if i = 0 then (0 : ℚ) else (vs1.getD (i - 1) []).getD cProd 0) =
      ((vs2.getD i []).getD cU 0) ^ 2 := by
    rw [hUval, ← hxU_eq]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]; exact (h1Spec (i - 1) (by omega)).2.2.2.1
  have hSq0 : 0 ≤ ((vs2.getD i []).getD cU 0) ^ 2 := sq_nonneg _
  have hSq1 : ((vs2.getD i []).getD cU 0) ^ 2 ≤ 1 := by nlinarith
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨xU, hxU_lt, hUval, hxU_bits⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cIsHash (by decide)]
    simp only [show cIsHash ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cIsHash (by decide)]
    simp only [show cIsHash ≠ cTop by decide, show cIsHash ≠ cBot by decide,
      show cIsHash ≠ cLeft by decide, show cIsHash ≠ cRight by decide,
      show cIsHash ≠ cTop01 by decide, show cIsHash ≠ cBot01 by decide,
      show cIsHash ≠ cLeft01 by decide, show cIsHash ≠ cRight01 by decide,
      show cIsHash ≠ cIsFin by decide, show cIsHash ≠ cU by decide,
      show cIsHash ≠ cWBase by decide, show cIsHash ≠ cProd by decide,
      show cIsHash ≠ cBadBit by decide, show cIsHash ≠ cNotHashN by decide,
      show cIsHash ≠ cS0 by decide, show cIsHash ≠ cS1 by decide,
      show cIsHash ≠ cS2 by decide, ↓reduceIte, hIsHashI]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cIsTile (by decide)]
    simp only [show cIsTile ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cIsTile (by decide)]
    simp only [show cIsTile ≠ cTop by decide, show cIsTile ≠ cBot by decide,
      show cIsTile ≠ cLeft by decide, show cIsTile ≠ cRight by decide,
      show cIsTile ≠ cTop01 by decide, show cIsTile ≠ cBot01 by decide,
      show cIsTile ≠ cLeft01 by decide, show cIsTile ≠ cRight01 by decide,
      show cIsTile ≠ cIsFin by decide, show cIsTile ≠ cU by decide,
      show cIsTile ≠ cWBase by decide, show cIsTile ≠ cProd by decide,
      show cIsTile ≠ cBadBit by decide, show cIsTile ≠ cNotHashN by decide,
      show cIsTile ≠ cS0 by decide, show cIsTile ≠ cS1 by decide,
      show cIsTile ≠ cS2 by decide, ↓reduceIte, hIsTileI]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cDelta (by decide)]
    simp only [show cDelta ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cDelta (by decide)]
    simp only [show cDelta ≠ cTop by decide, show cDelta ≠ cBot by decide,
      show cDelta ≠ cLeft by decide, show cDelta ≠ cRight by decide,
      show cDelta ≠ cTop01 by decide, show cDelta ≠ cBot01 by decide,
      show cDelta ≠ cLeft01 by decide, show cDelta ≠ cRight01 by decide,
      show cDelta ≠ cIsFin by decide, show cDelta ≠ cU by decide,
      show cDelta ≠ cWBase by decide, show cDelta ≠ cProd by decide,
      show cDelta ≠ cBadBit by decide, show cDelta ≠ cNotHashN by decide,
      show cDelta ≠ cS0 by decide, show cDelta ≠ cS1 by decide,
      show cDelta ≠ cS2 by decide, ↓reduceIte, hDelta1, δ, n]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cTop (by decide)]
    simp only [show cTop ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cTop (by decide)]
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_mul]
    rw [hPrev cTop (by decide), hPrevEmb cTop (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]; exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cBot (by decide)]
    simp only [show cBot ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cBot (by decide)]
    simp only [show cBot ≠ cTop by decide, ↓reduceIte, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cBot (by decide), hPrevEmb cBot (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]; exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cLeft (by decide)]
    simp only [show cLeft ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cLeft (by decide)]
    simp only [show cLeft ≠ cTop by decide, show cLeft ≠ cBot by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cLeft (by decide), hPrevEmb cLeft (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]; exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cRight (by decide)]
    simp only [show cRight ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cRight (by decide)]
    simp only [show cRight ≠ cTop by decide, show cRight ≠ cBot by decide,
      show cRight ≠ cLeft by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cRight (by decide), hPrevEmb cRight (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]
      exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cTop01 (by decide)]
    simp only [show cTop01 ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cTop01 (by decide)]
    simp only [show cTop01 ≠ cTop by decide, show cTop01 ≠ cBot by decide,
      show cTop01 ≠ cLeft by decide, show cTop01 ≠ cRight by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cTop01 (by decide), hPrevEmb cTop01 (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte, true_and, decide_eq_true_eq]
      exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cBot01 (by decide)]
    simp only [show cBot01 ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cBot01 (by decide)]
    simp only [show cBot01 ≠ cTop by decide, show cBot01 ≠ cBot by decide,
      show cBot01 ≠ cLeft by decide, show cBot01 ≠ cRight by decide,
      show cBot01 ≠ cTop01 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cBot01 (by decide), hPrevEmb cBot01 (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte, true_and, decide_eq_true_eq]
      exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cLeft01 (by decide)]
    simp only [show cLeft01 ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cLeft01 (by decide)]
    simp only [show cLeft01 ≠ cTop by decide, show cLeft01 ≠ cBot by decide,
      show cLeft01 ≠ cLeft by decide, show cLeft01 ≠ cRight by decide,
      show cLeft01 ≠ cTop01 by decide, show cLeft01 ≠ cBot01 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cLeft01 (by decide), hPrevEmb cLeft01 (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte, true_and, decide_eq_true_eq]
      exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cRight01 (by decide)]
    simp only [show cRight01 ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cRight01 (by decide)]
    simp only [show cRight01 ≠ cTop by decide, show cRight01 ≠ cBot by decide,
      show cRight01 ≠ cLeft by decide, show cRight01 ≠ cRight by decide,
      show cRight01 ≠ cTop01 by decide, show cRight01 ≠ cBot01 by decide,
      show cRight01 ≠ cLeft01 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cRight01 (by decide), hPrevEmb cRight01 (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte, true_and, decide_eq_true_eq]
      exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cIsFin (by decide)]
    simp only [show cIsFin ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cIsFin (by decide)]
    simp only [show cIsFin ≠ cTop by decide, show cIsFin ≠ cBot by decide,
      show cIsFin ≠ cLeft by decide, show cIsFin ≠ cRight by decide,
      show cIsFin ≠ cTop01 by decide, show cIsFin ≠ cBot01 by decide,
      show cIsFin ≠ cLeft01 by decide, show cIsFin ≠ cRight01 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cIsFin (by decide), hPrevEmb cIsFin (by decide)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte, true_and, decide_eq_true_eq]
      exact (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · simp [hi0]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cWBase (by decide)]
    simp only [show cWBase ∉ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cWBase (by decide)]
    simp only [show cWBase ≠ cTop by decide, show cWBase ≠ cBot by decide,
      show cWBase ≠ cLeft by decide, show cWBase ≠ cRight by decide,
      show cWBase ≠ cTop01 by decide, show cWBase ≠ cBot01 by decide,
      show cWBase ≠ cLeft01 by decide, show cWBase ≠ cRight01 by decide,
      show cWBase ≠ cIsFin by decide, show cWBase ≠ cU by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cWBase (by decide), hPrev cProd (by decide), hPrevSq]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cProd (by decide)]
    simp only [show cProd ∈ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cProd (by decide)]
    simp only [show cProd ≠ cTop by decide, show cProd ≠ cBot by decide,
      show cProd ≠ cLeft by decide, show cProd ≠ cRight by decide,
      show cProd ≠ cTop01 by decide, show cProd ≠ cBot01 by decide,
      show cProd ≠ cLeft01 by decide, show cProd ≠ cRight01 by decide,
      show cProd ≠ cIsFin by decide, show cProd ≠ cU by decide, show cProd ≠ cWBase by decide,
      ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cU (by decide), hSelf cIsHash (by decide), hxU_eq, ← hUval, hIsHashI]
    by_cases hh : w[i].val = 2
    · simp only [hh, ↓reduceIte]; rw [show _ + 1 + -1 = (vs2.getD i []).getD cU 0 by ring]
      exact max_eq_right hU0
    · simp only [hh, ↓reduceIte]; rw [max_eq_left]; linarith
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cBadBit (by decide)]
    simp only [show cBadBit ∈ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cBadBit (by decide)]
    simp only [show cBadBit ≠ cTop by decide, show cBadBit ≠ cBot by decide,
      show cBadBit ≠ cLeft by decide, show cBadBit ≠ cRight by decide,
      show cBadBit ≠ cTop01 by decide, show cBadBit ≠ cBot01 by decide,
      show cBadBit ≠ cLeft01 by decide, show cBadBit ≠ cRight01 by decide,
      show cBadBit ≠ cIsFin by decide, show cBadBit ≠ cU by decide,
      show cBadBit ≠ cWBase by decide, show cBadBit ≠ cProd by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hPrev cWBase (by decide), hPrev cProd (by decide), hSelf cIsHash (by decide), hIsHashI]
    have hsum : (if i = 0 then (0 : ℚ) else (vs1.getD (i - 1) []).getD cWBase 0) +
        (1 / 2 * (if i = 0 then 0 else (vs1.getD (i - 1) []).getD cProd 0) +
          (if w[i].val = 2 then 1 else 0)) + -1 =
        ((vs2.getD i []).getD cU 0) ^ 2 + (if w[i].val = 2 then 1 else 0) - 1 := by
      linear_combination hPrevSq
    rw [hsum]
    by_cases hh : w[i].val = 2
    · simp only [hh, ↓reduceIte]; rw [show _ + 1 - 1 = ((vs2.getD i []).getD cU 0) ^ 2 by ring]
      exact max_eq_right hSq0
    · simp only [hh, ↓reduceIte]; rw [max_eq_left]; linarith
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cS0 (by decide)]
    simp only [show cS0 ∈ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cS0 (by decide)]
    simp only [show cS0 ≠ cTop by decide, show cS0 ≠ cBot by decide,
      show cS0 ≠ cLeft by decide, show cS0 ≠ cRight by decide,
      show cS0 ≠ cTop01 by decide, show cS0 ≠ cBot01 by decide,
      show cS0 ≠ cLeft01 by decide, show cS0 ≠ cRight01 by decide,
      show cS0 ≠ cIsFin by decide, show cS0 ≠ cU by decide,
      show cS0 ≠ cWBase by decide, show cS0 ≠ cProd by decide,
      show cS0 ≠ cBadBit by decide, show cS0 ≠ cNotHashN by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hSelf cIsHash (by decide), hPrev cIsTile (by decide), hIsHashI,
      hPrevEmb cIsTile (by decide)]
    by_cases hi0 : 0 < i
    · have hpt := (emb_getD_spec inst (w[i - 1]'(by omega))).2.2.2.2.1
      simp only [hi0, ↓reduceIte, hpt, true_and]
      by_cases hh : w[i].val = 2 <;> by_cases ht : 3 ≤ (w[i - 1]'(by omega)).val <;>
        simp [hh, ht]
    · simp only [hi0, ↓reduceIte, false_and, not_false_eq_true, and_true]
      by_cases hh : w[i].val = 2 <;> simp [hh]
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cS1 (by decide)]
    simp only [show cS1 ∈ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cS1 (by decide)]
    simp only [show cS1 ≠ cTop by decide, show cS1 ≠ cBot by decide,
      show cS1 ≠ cLeft by decide, show cS1 ≠ cRight by decide,
      show cS1 ≠ cTop01 by decide, show cS1 ≠ cBot01 by decide,
      show cS1 ≠ cLeft01 by decide, show cS1 ≠ cRight01 by decide,
      show cS1 ≠ cIsFin by decide, show cS1 ≠ cU by decide,
      show cS1 ≠ cWBase by decide, show cS1 ≠ cProd by decide,
      show cS1 ≠ cBadBit by decide, show cS1 ≠ cNotHashN by decide,
      show cS1 ≠ cS0 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [hSelf cIsTile (by decide), hPrev cNotHashN (by decide), hIsTileI]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Nat.zero_le, true_or, not_true_eq_false, and_false, add_zero]
      split_ifs <;> norm_num
    · have hi' : i - 1 < w.length := by omega
      have hNH' : (vs1.getD (i - 1) []).getD cNotHashN 0 =
          if i - 1 < n ∨ (w.getD (i - 1 - n) ⟨0, by omega⟩).val = 2 then 0 else 1 :=
        (h1Spec (i - 1) hi').2.2.2.2.2
      have hsub : i - 1 - n = i - (n + 1) := by omega
      have hiff : (i - 1 < n ∨ (w.getD (i - (n + 1)) ⟨0, by omega⟩).val = 2) ↔
          (i ≤ n ∨ (w.getD (i - (n + 1)) ⟨0, by omega⟩).val = 2) := by omega
      simp only [hi0, ↓reduceIte, hNH', hsub, hiff]
      change max 0 ((if 3 ≤ w[i].val then (1 : ℚ) else 0) +
          (if i ≤ n ∨ (w.getD (i - (n + 1)) ⟨0, by omega⟩).val = 2 then 0 else 1) + -1) =
        if 3 ≤ w[i].val ∧ ¬(i ≤ n ∨ (w.getD (i - (n + 1)) ⟨0, by omega⟩).val = 2) then 1 else 0
      by_cases ht : 3 ≤ w[i].val <;>
        by_cases ho : i ≤ n ∨ (w.getD (i - (n + 1)) ⟨0, by omega⟩).val = 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ho),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.2 ho)]; norm_num
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_right_of_eq_false _ _ (eq_false ho),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨ht, ho⟩)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_left_of_eq_true _ _ (eq_true ho),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ht h.1)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ho),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ ht h.1)]; norm_num
  · rw [getD_relu_chain_eq _ vs2A h2ADim i hi2A cS2 (by decide)]
    simp only [show cS2 ∈ [cProd, cBadBit, cS0, cS1, cS2] by decide, ↓reduceIte]
    rw [hA2 cS2 (by decide)]
    simp only [show cS2 ≠ cTop by decide, show cS2 ≠ cBot by decide,
      show cS2 ≠ cLeft by decide, show cS2 ≠ cRight by decide,
      show cS2 ≠ cTop01 by decide, show cS2 ≠ cBot01 by decide,
      show cS2 ≠ cLeft01 by decide, show cS2 ≠ cRight01 by decide,
      show cS2 ≠ cIsFin by decide, show cS2 ≠ cU by decide,
      show cS2 ≠ cWBase by decide, show cS2 ≠ cProd by decide,
      show cS2 ≠ cBadBit by decide, show cS2 ≠ cNotHashN by decide,
      show cS2 ≠ cS0 by decide, show cS2 ≠ cS1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hSelf cBadBit (by decide), hbad_i]
    have h1 : max 0 (-1 * (bad_i : ℚ) + 1) = max 0 (1 - (bad_i : ℚ)) := by ring_nf
    rw [h1]
    change max 0 (1 - (bad_i : ℚ)) =
      if n ≤ i ∧ ∀ r < n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2 then 1 else 0
    by_cases hb0 : bad_i = 0
    · have hp := hbad_iff.mp hb0
      rw [hb0, ite_eq_left_of_eq_true _ _ (eq_true hp)]; norm_num
    · have hp : ¬(n ≤ i ∧ ∀ r < n, (w.getD (i - (r + 1)) ⟨0, by omega⟩).val < 2) :=
        fun h ↦ hb0 (hbad_iff.mpr h)
      have hge : (1 : ℚ) ≤ (bad_i : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      exact max_eq_left (by linarith)

/-- Evaluation of a purely position-wise `mkShiftLayer28` (reading only self coordinates
`< uhatDim`) followed by a chain of ReLU layers. -/
theorem getD_relu_mkShiftSelf (ov : ℕ → Option (List (ℕ × ℚ) × ℚ)) (ks : List ℕ)
    (vs : List (List ℚ)) (hvs : ∀ v ∈ vs, v.length = uhatDim) (i : ℕ) (hi : i < vs.length)
    (c : ℕ) (hc : c < uhatDim)
    (hb : match ov c with | some sp => ∀ p ∈ sp.1, p.1 < uhatDim | none => True) :
    let vs' := ks.foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      ((mkShiftLayer28 ov).eval vs)
    let raw := match ov c with
      | some sp => (sp.1.map fun p ↦ p.2 * (vs.getD i []).getD p.1 0).sum + sp.2
      | none => (vs.getD i []).getD c 0
    (vs'.getD i []).getD c 0 = if c ∈ ks then max 0 raw else raw := by
  intro vs' raw
  have hb2 : match ov c with | some sp => ∀ p ∈ sp.1, p.1 < 2 * uhatDim | none => True := by
    cases h : ov c with
    | none => trivial
    | some sp =>
      rw [h] at hb
      intro p hp
      have := hb p hp
      omega
  have h1 := getD_relu_mkLayer28 (zeroAffine uhatDim) (zeroAffine uhatDim) ov ks vs hvs i hi c hc
    hb2
  dsimp only at h1
  have hraw : (match ov c with
      | some sp => (sp.1.map fun p ↦
          p.2 * (vs.getD i (List.replicate uhatDim 0) ++
            (mkLayer28 (zeroAffine uhatDim) (zeroAffine uhatDim) ov).attnVec vs i).getD p.1 0).sum
          + sp.2
      | none => (vs.getD i []).getD c 0) = raw := by
    dsimp only [raw]
    cases h : ov c with
    | none => rfl
    | some sp =>
      rw [h] at hb
      dsimp only at hb ⊢
      congr 1
      congr 1
      apply List.map_congr_left
      intro p hp
      rw [getD_self_of_concat hvs hi _ (hb p hp)]
  change ((ks.foldl (fun acc r ↦ (UHATLayer.relu uhatDim r).eval acc)
      ((mkLayer28 (zeroAffine uhatDim) (zeroAffine uhatDim) ov).eval vs)).getD i []).getD c 0 = _
  rw [h1, hraw]

end Papers.arxiv_2510_19315
