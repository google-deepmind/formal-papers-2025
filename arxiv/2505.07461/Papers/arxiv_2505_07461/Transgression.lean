/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Ayberk Çakmak, Özgür Sarıoğlu,
   "Chern-Simons potentials of higher-dimensional Pontryagin densities", arXiv:2505.07461 (v3),
   https://arxiv.org/abs/2505.07461. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07461.PontryaginDensity

/-!
# All-Even-Dimension Chern-Simons Transgression Formula

This module establishes the general all-even-dimension Chern-Simons transgression formula
`\mathcal{P}_{2n} = \mathrm{d}\mathcal{K}_{2n-1}` for all `n ≥ 1` (`D = 2n ≥ 2`), together
with degree-transport, cyclic-trace, and exterior-derivative helper lemmas for differential
forms and connection powers.

## Main declarations

* `Papers.arxiv_2505_07461.countTrue` and `Papers.arxiv_2505_07461.allBoolWords`: combinatorial
  word enumeration over binary words `Vector Bool m` indexing expansions of
  `(\mathrm{d}\omega + \omega^2)^m`.
* `Papers.arxiv_2505_07461.csLetterForm` and `Papers.arxiv_2505_07461.csWordForm`: elementary
  `2`-form blocks (`\mathrm{d}\omega` and `\omega^2`) and ordered `2m`-form word products.
* `Papers.arxiv_2505_07461.csTransgressionForm` and
  `Papers.arxiv_2505_07461.mextDerivₗ_csTransgressionForm`: explicit `(2n - 1)`-form
  Chern-Simons potential `\mathcal{K}_{2n-1}` for arbitrary `n ≥ 1` (`D = 2n ≥ 2`) and proof
  that `\mathrm{d}\mathcal{K}_{2n-1} = \mathcal{P}_{2n}`.
* `Papers.arxiv_2505_07461.mextDerivₗ_csTransgressionForm_add_exact`: exact-form gauge freedom
  `\mathrm{d}(\mathcal{K}_{2n-1} + \mathrm{d}\eta) = \mathcal{P}_{2n}` for any smooth
  `(2n - 2)`-form `\eta`.

## Source correspondence

* Section 3: explicit binary-word expansion and
  transgression theorem `\mathrm{d}\mathcal{K}_{2n-1} = \mathcal{P}_{2n}` in all even dimensions.
* Section 4 (lines 719–720): Chern-Simons potentials in dimension `D = 2n` are determined up to
  addition of an exact `(D - 1)`-form.

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_07461

/-! ### 1. Degree Transport, Cyclicity, and Exterior Derivative Helpers -/

section Helpers

private theorem sub_add_sub_cancel_mid {G : Type*} [AddCommGroup G] (a b c : G) :
    (a - b) + (c - a) = c - b := by abel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem castForm_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k l : ℕ} (h : k = l) {ι : Type*} (s : Finset ι) (f : ι → SmoothForm I M F k) :
    (s.sum fun i ↦ castForm h (f i)) = castForm h (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem trForm_sum (τ : CyclicTrace A) {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SmoothForm I M A k) :
    trForm τ (s.sum f) = s.sum (fun i ↦ trForm τ (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Re-associate `(α ∧ β) ∧ γ` to `α ∧ (β ∧ γ)` with forward degree transport. -/
theorem wedge_assoc_num {k l m : ℕ} (α : SmoothForm I M A k)
    (β : SmoothForm I M A l) (γ : SmoothForm I M A m) :
    formWedge (formWedge α β) γ =
      castForm (Nat.add_assoc k l m).symm (formWedge α (formWedge β γ)) := by
  rw [← formWedge_assoc, castForm_castForm, castForm_rfl]

/-- Transport `formPow α m` along an equality of exponents `m = n`. -/
theorem formPow_cast {k : ℕ} (α : SmoothForm I M A k) {m n : ℕ} (h : m = n) :
    castForm (congrArg (k * ·) h) (formPow α m) = formPow α n := by subst h; rfl

/-- Multiplicative law `α^{∧ a} ∧ α^{∧ b} = α^{∧ (a + b)}` up to degree transport. -/
theorem formPow_add {k : ℕ} (α : SmoothForm I M A k) (a b : ℕ) :
    formWedge (formPow α a) (formPow α b) = castForm (by ring) (formPow α (a + b)) := by
  induction b with
  | zero =>
    rw [formPow_zero, formWedge_constOneForm_right]
    exact (castForm_rfl _).symm
  | succ b ih =>
    rw [formPow_succ, ← formWedge_assoc, ih, formWedge_castForm_left, castForm_castForm]
    rfl

private theorem formWedge_sum_left {k l : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SmoothForm I M A k) (γ : SmoothForm I M A l) :
    formWedge (s.sum f) γ = s.sum (fun i ↦ formWedge (f i) γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private theorem formWedge_listSum_left {k l : ℕ} (L : List (SmoothForm I M A k))
    (γ : SmoothForm I M A l) :
    formWedge L.sum γ = (L.map (fun α ↦ formWedge α γ)).sum := by
  induction L with | nil => simp | cons a L ih => simp [ih]

private theorem trForm_listSum (τ : CyclicTrace A) {k : ℕ} (L : List (SmoothForm I M A k)) :
    trForm τ L.sum = (L.map (trForm τ)).sum := by
  induction L with | nil => simp | cons a L ih => simp [ih]

/-- Cyclic permutation of a trace when the right factor has even degree. -/
theorem tr_cycle_even_right (τ : CyclicTrace A) {k m : ℕ} (hm : Even m)
    (α : SmoothForm I M A k) (γ : SmoothForm I M A m) :
    trForm τ (formWedge α γ) = castForm (Nat.add_comm m k) (trForm τ (formWedge γ α)) := by
  rw [trForm_wedge_comm, (hm.mul_left k).neg_one_pow, one_smul]

/-- Cyclic permutation of a trace when moving a `1`-form past an odd-degree form. -/
theorem tr_cycle_one_right_odd (τ : CyclicTrace A) {k : ℕ} (hk : Odd k)
    (α : SmoothForm I M A k) (conn : SmoothForm I M A 1) :
    trForm τ (formWedge α conn) =
      -castForm (Nat.add_comm 1 k) (trForm τ (formWedge conn α)) := by
  rw [trForm_wedge_comm, mul_one, hk.neg_one_pow, neg_one_smul]

/-- Re-associate `(α ∧ β) ∧ γ` under `trForm`. -/
theorem tr_assoc_rfl (τ : CyclicTrace A) {a b c : ℕ}
    (α : SmoothForm I M A a) (β : SmoothForm I M A b) (γ : SmoothForm I M A c) :
    trForm τ (formWedge (formWedge α β) γ) =
      castForm (Nat.add_assoc a b c).symm (trForm τ (formWedge α (formWedge β γ))) := by
  rw [wedge_assoc_num, trForm_castForm]

/-- Graded cyclic swap `\mathrm{Tr}(α ∧ β) = (-1)^{a b} \mathrm{Tr}(β ∧ α)`. -/
theorem tr_rot_right_rfl (τ : CyclicTrace A) {a b : ℕ}
    (α : SmoothForm I M A a) (β : SmoothForm I M A b) :
    trForm τ (formWedge α β) =
      ((-1 : ℝ) ^ (a * b)) • castForm (Nat.add_comm b a) (trForm τ (formWedge β α)) := by
  rw [trForm_wedge_comm]

/-- Leibniz rule `d(α ∧ β) = dα ∧ β + α ∧ dβ` when `deg α` is even. -/
theorem mextDerivₗ_formWedge_even_left {k l : ℕ} (hk : Even k)
    (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    mextDerivₗ I (k + l) (formWedge α β) =
      castForm (by omega) (formWedge (mextDerivₗ I k α) β) +
        castForm (by omega) (formWedge α (mextDerivₗ I l β)) := by
  rw [mextDerivₗ_formWedge, hk.neg_one_pow, one_smul]

/-- Graded Leibniz rule `d(α ∧ β) = dα ∧ β - α ∧ dβ` when `deg α` is odd. -/
theorem mextDerivₗ_formWedge_odd_left {k l : ℕ} (hk : Odd k)
    (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    mextDerivₗ I (k + l) (formWedge α β) =
      castForm (by omega) (formWedge (mextDerivₗ I k α) β) -
        castForm (by omega) (formWedge α (mextDerivₗ I l β)) := by
  rw [mextDerivₗ_formWedge, hk.neg_one_pow, neg_one_smul, sub_eq_add_neg]

/-- Exterior derivative of `\mathrm{Tr}(α ∧ β)`. -/
theorem d_tr_wedge (τ : CyclicTrace A) {a b : ℕ}
    (α : SmoothForm I M A a) (β : SmoothForm I M A b) :
    mextDerivₗ I (a + b) (trForm τ (formWedge α β)) =
      castForm (by omega) (trForm τ (formWedge (mextDerivₗ I a α) β)) +
        ((-1 : ℝ) ^ a) • castForm (by omega) (trForm τ (formWedge α (mextDerivₗ I b β))) := by
  rw [mextDerivₗ_trForm, mextDerivₗ_formWedge, trForm_add, trForm_smul,
    trForm_castForm, trForm_castForm]

/-- Exterior derivative `d(ω ∧ ω) = dω ∧ ω - ω ∧ dω` of a connection `1`-form square. -/
theorem mextDerivₗ_oneForm_sq (conn : SmoothForm I M A 1) :
    mextDerivₗ I (1 + 1) (formWedge conn conn) =
      castForm (show 2 + 1 = (1 + 1) + 1 by omega) (formWedge (mextDerivₗ I 1 conn) conn) -
        castForm (show 1 + 2 = (1 + 1) + 1 by omega) (formWedge conn (mextDerivₗ I 1 conn)) := by
  rw [mextDerivₗ_formWedge_odd_left (by decide : Odd 1)]

/-- Exterior derivative `d(ω^{∧ 2}) = dω ∧ ω - ω ∧ dω`. -/
theorem mextDerivₗ_formPow_conn_two (conn : SmoothForm I M A 1) :
    mextDerivₗ I (1 * 2) (formPow conn 2) =
      castForm (by omega) (formWedge (mextDerivₗ I 1 conn) conn) -
        castForm (by omega) (formWedge conn (mextDerivₗ I 1 conn)) := by
  rw [formPow_two, mextDerivₗ_castForm, mextDerivₗ_oneForm_sq, castForm_sub,
    castForm_castForm, castForm_castForm]

/-- Exterior derivative `d(ω^{∧ 3}) = dω ∧ ω^2 - (ω ∧ dω) ∧ ω + ω^2 ∧ dω`. -/
theorem mextDerivₗ_formPow_conn_three (conn : SmoothForm I M A 1) :
    mextDerivₗ I (1 * 3) (formPow conn 3) =
      castForm (by omega) (formWedge (mextDerivₗ I 1 conn) (formPow conn 2)) -
        castForm (by omega) (formWedge (formWedge conn (mextDerivₗ I 1 conn)) conn) +
      castForm (by omega) (formWedge (formPow conn 2) (mextDerivₗ I 1 conn)) := by
  have h2 : formWedge conn conn = formPow conn 2 := by rw [formPow_two, castForm_rfl]
  change mextDerivₗ I ((1 * 2) + 1) (formWedge (formPow conn 2) conn) = _
  rw [mextDerivₗ_formWedge_even_left (by decide : Even (1 * 2)), mextDerivₗ_formPow_conn_two,
    formWedge_sub_left, castForm_sub, formWedge_castForm_left,
    formWedge_castForm_left, castForm_castForm, castForm_castForm,
    wedge_assoc_num (mextDerivₗ I 1 conn) conn conn, h2, castForm_castForm]

/-- Exterior derivative `d(ω^{∧ 4})` expanded into four signed monomials. -/
theorem mextDerivₗ_formPow_conn_four (conn : SmoothForm I M A 1) :
    mextDerivₗ I (1 * 4) (formPow conn 4) =
      castForm (by omega) (formWedge (mextDerivₗ I 1 conn) (formPow conn 3)) -
        castForm (by omega) (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 2)) +
      (castForm (by omega) (formWedge (formWedge (formPow conn 2) (mextDerivₗ I 1 conn)) conn) -
        castForm (by omega) (formWedge (formPow conn 3) (mextDerivₗ I 1 conn))) := by
  have h4 : formPow conn 4 = castForm (by omega) (formWedge (formPow conn 2) (formPow conn 2)) := by
    rw [formPow_add conn 2 2, castForm_castForm, castForm_rfl]
  have h12 : formWedge conn (formPow conn 2) = castForm (by omega) (formPow conn 3) := by
    rw [← formWedge_self_formPow conn 2, castForm_castForm, castForm_rfl]
  rw [h4, mextDerivₗ_castForm, mextDerivₗ_formWedge_even_left (by decide : Even (1 * 2)),
    mextDerivₗ_formPow_conn_two, formWedge_sub_left, formWedge_sub_right]
  simp only [castForm_add, castForm_sub, formWedge_castForm_left, formWedge_castForm_right,
    castForm_castForm]
  rw [wedge_assoc_num (mextDerivₗ I 1 conn) conn (formPow conn 2), h12, formWedge_castForm_right,
    ← formWedge_assoc (formPow conn 2) (mextDerivₗ I 1 conn) conn,
    ← formWedge_assoc (formPow conn 2) conn (mextDerivₗ I 1 conn), ← formPow_succ]
  simp only [castForm_castForm]

/-- Exterior derivative `d(ω^{∧ 6})` expanded into six alternating monomials. -/
theorem mextDerivₗ_formPow_conn_six (conn : SmoothForm I M A 1) :
    mextDerivₗ I (1 * 6) (formPow conn 6) =
      (castForm (by omega) (formWedge (mextDerivₗ I 1 conn) (formPow conn 5)) -
        castForm (by omega) (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4)) +
      (castForm (by omega)
          (formWedge (formWedge (formPow conn 2) (mextDerivₗ I 1 conn)) (formPow conn 3)) -
        castForm (by omega)
          (formWedge (formWedge (formPow conn 3) (mextDerivₗ I 1 conn)) (formPow conn 2)))) +
      (castForm (by omega) (formWedge (formWedge (formPow conn 4) (mextDerivₗ I 1 conn)) conn) -
        castForm (by omega) (formWedge (formPow conn 5) (mextDerivₗ I 1 conn))) := by
  have h6 : formPow conn 6 = castForm (by omega) (formWedge (formPow conn 4) (formPow conn 2)) := by
    rw [formPow_add conn 4 2, castForm_castForm, castForm_rfl]
  have ht1 : formWedge (formWedge (mextDerivₗ I 1 conn) (formPow conn 3)) (formPow conn 2) =
      castForm (by omega) (formWedge (mextDerivₗ I 1 conn) (formPow conn 5)) := by
    rw [wedge_assoc_num, formPow_add conn 3 2, formWedge_castForm_right, castForm_castForm]
  have ht2 : formWedge (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 2))
      (formPow conn 2) =
      castForm (by omega) (formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4)) := by
    rw [wedge_assoc_num, formPow_add conn 2 2, formWedge_castForm_right, castForm_castForm]
  have ht3 : formWedge (formWedge (formWedge (formPow conn 2) (mextDerivₗ I 1 conn)) conn)
      (formPow conn 2) =
      castForm (by omega)
        (formWedge (formWedge (formPow conn 2) (mextDerivₗ I 1 conn)) (formPow conn 3)) := by
    have h12 : formWedge conn (formPow conn 2) = castForm (by omega) (formPow conn 3) := by
      rw [← formWedge_self_formPow conn 2, castForm_castForm, castForm_rfl]
    rw [wedge_assoc_num, h12, formWedge_castForm_right, castForm_castForm]
  have ht5 : formWedge (formPow conn 4) (formWedge (mextDerivₗ I 1 conn) conn) =
      castForm (by omega) (formWedge (formWedge (formPow conn 4) (mextDerivₗ I 1 conn)) conn) :=
    (formWedge_assoc (formPow conn 4) (mextDerivₗ I 1 conn) conn).symm
  have ht6 : formWedge (formPow conn 4) (formWedge conn (mextDerivₗ I 1 conn)) =
      castForm (by omega) (formWedge (formPow conn 5) (mextDerivₗ I 1 conn)) := by
    rw [← formWedge_assoc, ← formPow_succ]
  rw [h6, mextDerivₗ_castForm, mextDerivₗ_formWedge_even_left (by decide : Even (1 * 4))]
  simp only [mextDerivₗ_formPow_conn_four conn, mextDerivₗ_formPow_conn_two conn,
    formWedge_add_left, formWedge_sub_left, formWedge_sub_right, castForm_add, castForm_sub,
    formWedge_castForm_left, formWedge_castForm_right, ht1, ht2, ht3, ht5, ht6, castForm_castForm]

end Helpers

/-! ### 2. All-Even-Dimension Chern-Simons Transgression -/

section GeneralTransgression

/-- Number of `true` entries (`\omega^2` blocks) in a binary word `w : Vector Bool m`. -/
def countTrue {m : ℕ} (w : Vector Bool m) : ℕ := w.count true

/-- Unfolding lemma for `countTrue`. -/
theorem countTrue_def {m : ℕ} (w : Vector Bool m) : countTrue w = w.count true := by rfl

/-- The empty binary word has zero `true` entries. -/
@[simp]
theorem countTrue_empty : countTrue (#v[] : Vector Bool 0) = 0 := by rfl

/-- Appending a Boolean `b` increments `countTrue` by `1` when `b = true`. -/
@[simp]
theorem countTrue_push {m : ℕ} (w : Vector Bool m) (b : Bool) :
    countTrue (w.push b) = countTrue w + if b then 1 else 0 := by
  cases b <;> simp [countTrue]

/-- All `2^m` binary words of length `m`. -/
def allBoolWords : (m : ℕ) → List (Vector Bool m)
  | 0 => [#v[]]
  | m + 1 => (allBoolWords m).flatMap fun w ↦ [w.push false, w.push true]

/-- Base case: the unique binary word of length `0` is the empty vector. -/
@[simp]
theorem allBoolWords_zero : allBoolWords 0 = [#v[]] := by rfl

/-- Recursive step: binary words of length `m + 1` are formed by pushing `false` and `true`. -/
@[simp]
theorem allBoolWords_succ (m : ℕ) :
    allBoolWords (m + 1) = (allBoolWords m).flatMap fun w ↦ [w.push false, w.push true] := by
  rfl

private def consBool (b : Bool) {m : ℕ} (w : Vector Bool m) : Vector Bool (m + 1) :=
  Vector.ofFn fun i : Fin (m + 1) ↦ Fin.cases b (fun j ↦ w[j]) i

private def rotR {m : ℕ} (w : Vector Bool (m + 1)) : Vector Bool (m + 1) :=
  consBool w.back w.pop

private def rotL {m : ℕ} (w : Vector Bool (m + 1)) : Vector Bool (m + 1) :=
  Vector.ofFn fun i : Fin (m + 1) ↦
    if h : i.val < m then w[i.val + 1]'(by omega) else w[0]'(by omega)

private theorem vector_eq_pop_push {m : ℕ} (w : Vector Bool (m + 1)) :
    w.pop.push w.back = w := by
  ext i hi; by_cases h : i < m
  · simp
  · have him : i = m := by omega
    subst him; simp [Vector.back]

private theorem countTrue_le {m : ℕ} (w : Vector Bool m) : countTrue w ≤ m := by
  rcases w with ⟨a, ha⟩; simpa [countTrue, ha] using a.count_le_size (a := true)

private theorem countTrue_consBool (b : Bool) {m : ℕ} (w : Vector Bool m) :
    countTrue (consBool b w) = countTrue w + if b then 1 else 0 := by
  have hc : consBool b w = ⟨#[b] ++ w.toArray, by simp [Nat.add_comm]⟩ := by
    ext i hi; rcases i with _ | i' <;> simp [consBool]
  rcases w with ⟨a, ha⟩
  rw [hc]; cases b <;> simp [countTrue, Array.count_append, Nat.add_comm]

private theorem countTrue_rotR {m : ℕ} (w : Vector Bool (m + 1)) :
    countTrue (rotR w) = countTrue w := by
  rw [rotR, countTrue_consBool]; conv_rhs => rw [← vector_eq_pop_push w, countTrue_push]

private theorem rotL_rotR {m : ℕ} (w : Vector Bool (m + 1)) : rotL (rotR w) = w := by
  ext i hi; simp only [rotL, rotR, consBool, Vector.getElem_ofFn]
  split_ifs with h
  · simp
  · have him : i = m := by omega
    subst him; simp [Vector.back]

private theorem rotR_rotL {m : ℕ} (w : Vector Bool (m + 1)) : rotR (rotL w) = w := by
  ext i hi; simp only [rotR, rotL, consBool, Vector.getElem_ofFn]
  rcases i with _ | i' <;> simp [Vector.back]

private theorem push_false_ne_true {m : ℕ} (w₁ w₂ : Vector Bool m) :
    w₁.push false ≠ w₂.push true := by
  intro h; have hb := congrArg Vector.back h; simp [Vector.back] at hb

private theorem push_inj_pop {m : ℕ} {w₁ w₂ : Vector Bool m} {b : Bool}
    (h : w₁.push b = w₂.push b) : w₁ = w₂ := by
  simpa [Vector.pop_push] using congrArg Vector.pop h

private theorem allBoolWords_nodup : ∀ m : ℕ, (allBoolWords m).Nodup
  | 0 => List.nodup_singleton _
  | m + 1 => by
    refine List.nodup_flatMap.mpr ⟨fun w _ ↦ ?_, ?_⟩
    · simp [push_false_ne_true w w]
    · rw [List.pairwise_iff_get]
      intro i j hij
      have hne : (allBoolWords m)[i] ≠ (allBoolWords m)[j] :=
        (List.Nodup.get_inj_iff (allBoolWords_nodup m)).not.mpr
          (Fin.ext_iff.not.mpr (Nat.ne_of_lt hij))
      intro u hu₁ hu₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu₁ hu₂
      rcases hu₁ with rfl | rfl <;> rcases hu₂ with h | h
      · exact hne (push_inj_pop h)
      · exact push_false_ne_true _ _ h
      · exact push_false_ne_true _ _ h.symm
      · exact hne (push_inj_pop h)

private theorem mem_allBoolWords : ∀ {m : ℕ} (w : Vector Bool m), w ∈ allBoolWords m
  | 0, w => by
    have hw : w = #v[] := by ext i hi; omega
    simp [allBoolWords, hw]
  | m + 1, w => by
    simp only [allBoolWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨w.pop, mem_allBoolWords w.pop, ?_⟩
    cases hb : w.back <;> [left; right] <;> rw [← hb, vector_eq_pop_push]

section Forms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Elementary `2`-form block corresponding to a binary letter (`false ↦ d\omega`,
`true ↦ \omega^2`). -/
def csLetterForm (conn : SmoothForm I M A 1) (b : Bool) : SmoothForm I M A 2 :=
  if b then formWedge conn conn else mextDerivₗ I 1 conn

/-- A `false` letter evaluates to the exterior derivative `d\omega`. -/
@[simp]
theorem csLetterForm_false (conn : SmoothForm I M A 1) :
    csLetterForm conn false = mextDerivₗ I 1 conn := by rfl

/-- A `true` letter evaluates to the connection wedge square `\omega \wedge \omega`. -/
@[simp]
theorem csLetterForm_true (conn : SmoothForm I M A 1) :
    csLetterForm conn true = formWedge conn conn := by rfl

/-- Ordered `2m`-form product of `m` blocks (`d\omega` or `\omega^2`) indexed by
`w : Vector Bool m`. -/
def csWordForm (conn : SmoothForm I M A 1) :
    {m : ℕ} → Vector Bool m → SmoothForm I M A (2 * m)
  | 0, _ => constOneForm
  | _ + 1, w => formWedge (csWordForm conn w.pop) (csLetterForm conn w.back)

/-- The empty binary word evaluates to the constant unit `0`-form. -/
@[simp]
theorem csWordForm_empty (conn : SmoothForm I M A 1) :
    csWordForm conn (#v[] : Vector Bool 0) = constOneForm := by rfl

/-- Appending a letter `b` wedges `csWordForm conn w` on the right with `csLetterForm conn b`. -/
@[simp]
theorem csWordForm_push (conn : SmoothForm I M A 1) {m : ℕ}
    (w : Vector Bool m) (b : Bool) :
    csWordForm conn (w.push b) =
      castForm (by omega) (formWedge (csWordForm conn w) (csLetterForm conn b)) := by
  have hp : (w.push b).pop = w := Vector.pop_push
  have hb : (w.push b).back = b := by simp [Vector.back]
  simp only [csWordForm, hp, hb]; rfl

/-- Explicit `(2n - 1)`-form Chern-Simons potential `\mathcal{K}_{2n-1}` in dimension `D = 2n`,
obtained by expanding `\omega \wedge (t\,\mathrm{d}\omega + t^2\,\omega^2)^{n-1}` over binary
words `w : Vector Bool (n - 1)` with transgression weight `n / (n + countTrue w)`. -/
def csTransgressionForm (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (n : ℕ) :
    SmoothForm I M ℝ (2 * n - 1) :=
  if _ : 1 ≤ n then
    castForm (by omega)
      (((allBoolWords (n - 1)).map fun w ↦
        ((n : ℝ) / ((n + countTrue w : ℕ) : ℝ)) •
          trForm τ (formWedge conn (csWordForm conn w))).sum)
  else 0

/-- At `n = 0`, `csTransgressionForm` vanishes by convention. -/
@[simp]
theorem csTransgressionForm_zero (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csTransgressionForm τ conn 0 = 0 := by
  simp [csTransgressionForm]

/-- Explicit binary-word sum expansion of `csTransgressionForm τ conn (m + 1)` over all
`2^m` words `w ∈ allBoolWords m`. -/
theorem csTransgressionForm_succ_def (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) (m : ℕ) :
    csTransgressionForm τ conn (m + 1) =
      castForm (show 1 + 2 * m = 2 * (m + 1) - 1 by omega)
        (((allBoolWords m).map fun w ↦
          (((m + 1 : ℕ) : ℝ) / (((m + 1) + countTrue w : ℕ) : ℝ)) •
            trForm τ (formWedge conn (csWordForm conn w))).sum) := by
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  simp only [csTransgressionForm, hn, ↓reduceDIte]
  rfl

private def sectorSum (conn : SmoothForm I M A 1) : (m k : ℕ) → SmoothForm I M A (2 * m)
  | 0, 0 => constOneForm
  | 0, _ + 1 => 0
  | m + 1, 0 => formWedge (sectorSum conn m 0) (mextDerivₗ I 1 conn)
  | m + 1, k + 1 =>
    formWedge (sectorSum conn m (k + 1)) (mextDerivₗ I 1 conn) +
      formWedge (sectorSum conn m k) (formWedge conn conn)

private theorem sectorSum_gt_eq_zero (conn : SmoothForm I M A 1) :
    ∀ {m k : ℕ}, m < k → sectorSum conn m k = 0
  | 0, k + 1, _ => rfl
  | m + 1, k + 1, hlt => by
    simp only [sectorSum]
    rw [sectorSum_gt_eq_zero conn (by omega : m < k + 1),
      sectorSum_gt_eq_zero conn (by omega : m < k),
      formWedge_zero_left, formWedge_zero_left, add_zero]

private theorem sectorSum_diag_eq_formPow (conn : SmoothForm I M A 1) :
    ∀ m : ℕ, sectorSum conn m m = castForm (one_mul (2 * m)) (formPow conn (2 * m))
  | 0 => rfl
  | m + 1 => by
    simp only [sectorSum]
    rw [sectorSum_gt_eq_zero conn (Nat.lt_succ_self m), formWedge_zero_left, zero_add,
      sectorSum_diag_eq_formPow conn m, formWedge_castForm_left,
      ← formPow_cast conn (show (2 * m + 1) + 1 = 2 * (m + 1) by omega),
      formPow_succ, formPow_succ, castForm_castForm,
      wedge_assoc_num (formPow conn (2 * m)) conn conn, castForm_castForm]

private theorem sum_sectorSum_eq_formPow_curvature (conn : SmoothForm I M A 1) :
    ∀ m : ℕ,
      (Finset.range (m + 1)).sum (fun k ↦ sectorSum conn m k) =
        formPow (curvatureForm conn) m
  | 0 => by simp [sectorSum]
  | m + 1 => by
    rw [Finset.sum_range_succ']
    have hstep :
        (Finset.range (m + 1)).sum (fun k ↦ sectorSum conn (m + 1) (k + 1)) +
          sectorSum conn (m + 1) 0 =
        formWedge ((Finset.range (m + 1)).sum (fun k ↦ sectorSum conn m k))
          (mextDerivₗ I 1 conn + formWedge conn conn) := by
      simp only [sectorSum, Finset.sum_add_distrib]
      have hsum := Finset.sum_range_succ'
        (fun x ↦ formWedge (sectorSum conn m x) (mextDerivₗ I 1 conn)) m
      rw [Finset.sum_range_succ, sectorSum_gt_eq_zero conn (Nat.lt_succ_self m),
        formWedge_zero_left, add_zero, add_right_comm, ← hsum,
        formWedge_add_right, formWedge_sum_left, formWedge_sum_left]
    rw [hstep, sum_sectorSum_eq_formPow_curvature conn m, ← curvatureForm_def, formPow_succ]

private theorem mextDerivₗ_sectorSum_zero (conn : SmoothForm I M A 1) :
    ∀ m : ℕ, mextDerivₗ I (2 * m) (sectorSum conn m 0) = 0
  | 0 => mextDerivₗ_constOneForm
  | m + 1 => by
    have hdeg : mextDerivₗ I (2 * (m + 1)) (sectorSum conn (m + 1) 0) =
        castForm (show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega)
          (mextDerivₗ I (2 * m + 2) (formWedge (sectorSum conn m 0) (mextDerivₗ I 1 conn))) := by
      rw [sectorSum, ← mextDerivₗ_castForm (show 2 * m + 2 = 2 * (m + 1) by omega)]; congr 1
    rw [hdeg, mextDerivₗ_formWedge_even_left ⟨m, by ring⟩, mextDerivₗ_sectorSum_zero conn m,
      mextDerivₗ_twice, formWedge_zero_left, formWedge_zero_right (A := A),
      castForm_zero, add_zero, castForm_zero]

private theorem sectorSum_step_high (conn : SmoothForm I M A 1) (m j : ℕ) :
    castForm (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega)
        (formWedge
          (castForm (show 2 * m + 1 = 2 * m + 1 by omega)
              (formWedge (sectorSum conn m j) conn) -
            castForm (show 1 + 2 * m = 2 * m + 1 by omega)
              (formWedge conn (sectorSum conn m j)))
          (mextDerivₗ I 1 conn)) +
      castForm (show 2 * m + (1 + 1 + 1) = 2 * (m + 1) + 1 by omega)
        (formWedge (sectorSum conn m j)
          (castForm (show 2 + 1 = (1 + 1) + 1 by omega) (formWedge (mextDerivₗ I 1 conn) conn) -
            castForm (show 1 + 2 = (1 + 1) + 1 by omega)
              (formWedge conn (mextDerivₗ I 1 conn)))) =
      castForm (show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 by omega)
          (formWedge (formWedge (sectorSum conn m j) (mextDerivₗ I 1 conn)) conn) -
        castForm (show 1 + 2 * (m + 1) = 2 * (m + 1) + 1 by omega)
          (formWedge conn (formWedge (sectorSum conn m j) (mextDerivₗ I 1 conn))) := by
  rw [formWedge_sub_left, formWedge_sub_right, castForm_sub, castForm_sub,
    formWedge_castForm_left, formWedge_castForm_left, formWedge_castForm_right,
    formWedge_castForm_right, castForm_castForm, castForm_castForm, castForm_castForm,
    castForm_castForm,
    wedge_assoc_num (sectorSum conn m j) conn (mextDerivₗ I 1 conn),
    wedge_assoc_num conn (sectorSum conn m j) (mextDerivₗ I 1 conn),
    wedge_assoc_num (sectorSum conn m j) (mextDerivₗ I 1 conn) conn,
    castForm_castForm, castForm_castForm, castForm_castForm, sub_add_sub_cancel_mid]

private theorem sectorSum_step_low (conn : SmoothForm I M A 1) (m k : ℕ) :
    castForm (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega)
      (formWedge
        (castForm (show 2 * m + 1 = 2 * m + 1 by omega) (formWedge (sectorSum conn m k) conn) -
          castForm (show 1 + 2 * m = 2 * m + 1 by omega) (formWedge conn (sectorSum conn m k)))
        (formWedge conn conn)) =
    castForm (show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 by omega)
        (formWedge (formWedge (sectorSum conn m k) (formWedge conn conn)) conn) -
      castForm (show 1 + 2 * (m + 1) = 2 * (m + 1) + 1 by omega)
        (formWedge conn (formWedge (sectorSum conn m k) (formWedge conn conn))) := by
  rw [formWedge_sub_left, castForm_sub, formWedge_castForm_left, formWedge_castForm_left,
    castForm_castForm, castForm_castForm,
    wedge_assoc_num (sectorSum conn m k) conn (formWedge conn conn),
    wedge_assoc_num conn (sectorSum conn m k) (formWedge conn conn),
    wedge_assoc_num (sectorSum conn m k) (formWedge conn conn) conn,
    wedge_assoc_num conn conn conn, formWedge_castForm_right,
    castForm_castForm, castForm_castForm, castForm_castForm]

private theorem sectorSum_succ_ind_step (conn : SmoothForm I M A 1) (m k : ℕ)
    (ihk : mextDerivₗ I (2 * m) (sectorSum conn m (k + 1)) =
      castForm (show 2 * m + 1 = 2 * m + 1 by omega) (formWedge (sectorSum conn m k) conn) -
        castForm (show 1 + 2 * m = 2 * m + 1 by omega) (formWedge conn (sectorSum conn m k)))
    (ih0 : mextDerivₗ I (2 * m) (sectorSum conn m k) =
      if 1 ≤ k then
        castForm (show 2 * m + 1 = 2 * m + 1 by omega) (formWedge (sectorSum conn m (k - 1)) conn) -
          castForm (show 1 + 2 * m = 2 * m + 1 by omega)
            (formWedge conn (sectorSum conn m (k - 1)))
      else 0) :
    mextDerivₗ I (2 * (m + 1)) (sectorSum conn (m + 1) (k + 1)) =
      castForm (show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 by omega)
          (formWedge (sectorSum conn (m + 1) k) conn) -
        castForm (show 1 + 2 * (m + 1) = 2 * (m + 1) + 1 by omega)
          (formWedge conn (sectorSum conn (m + 1) k)) := by
  have hdeg : mextDerivₗ I (2 * (m + 1)) (sectorSum conn (m + 1) (k + 1)) =
      castForm (show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega)
        (mextDerivₗ I (2 * m + 2)
          (formWedge (sectorSum conn m (k + 1)) (mextDerivₗ I 1 conn) +
            formWedge (sectorSum conn m k) (formWedge conn conn))) := by
    rw [sectorSum, ← mextDerivₗ_castForm (show 2 * m + 2 = 2 * (m + 1) by omega)]; congr 1
  rw [hdeg, map_add, mextDerivₗ_formWedge_even_left ⟨m, by ring⟩,
    mextDerivₗ_formWedge_even_left ⟨m, by ring⟩,
    mextDerivₗ_twice, formWedge_zero_right (A := A), castForm_zero, add_zero,
    ihk, ih0, mextDerivₗ_oneForm_sq,
    castForm_add, castForm_add, castForm_castForm, castForm_castForm, castForm_castForm]
  rcases k with _ | k'
  · simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, formWedge_zero_left, castForm_zero,
      zero_add]
    rw [sectorSum, sectorSum_step_high conn m 0]
  · simp only [Nat.le_add_left, Nat.add_sub_cancel, ↓reduceIte]
    have hlow := sectorSum_step_low conn m k'
    have hhigh := sectorSum_step_high conn m (k' + 1)
    rw [hlow, ← add_assoc, add_right_comm, hhigh, sectorSum,
      formWedge_add_left, formWedge_add_right, castForm_add, castForm_add, sub_add_sub_comm]

private theorem mextDerivₗ_sectorSum_succ (conn : SmoothForm I M A 1) :
    ∀ m k : ℕ,
      mextDerivₗ I (2 * m) (sectorSum conn m (k + 1)) =
        castForm (show 2 * m + 1 = 2 * m + 1 by omega) (formWedge (sectorSum conn m k) conn) -
          castForm (show 1 + 2 * m = 2 * m + 1 by omega) (formWedge conn (sectorSum conn m k))
  | 0, 0 => by
    change mextDerivₗ I (2 * 0) 0 =
      castForm (show 0 + 1 = 0 + 1 by omega) (formWedge constOneForm conn) -
        castForm (show 1 + 0 = 0 + 1 by omega) (formWedge conn constOneForm)
    rw [map_zero, formWedge_constOneForm_left, formWedge_constOneForm_right, castForm_rfl,
      sub_self]
  | 0, k + 1 => by
    change mextDerivₗ I (2 * 0) 0 =
      castForm (show 0 + 1 = 0 + 1 by omega) (formWedge (0 : SmoothForm I M A 0) conn) -
        castForm (show 1 + 0 = 0 + 1 by omega) (formWedge conn (0 : SmoothForm I M A 0))
    rw [map_zero, formWedge_zero_left, formWedge_zero_right, castForm_zero, sub_zero]
  | m + 1, k =>
    sectorSum_succ_ind_step conn m k (mextDerivₗ_sectorSum_succ conn m k)
      (by rcases k with _ | k'
          · exact mextDerivₗ_sectorSum_zero conn m
          · exact mextDerivₗ_sectorSum_succ conn m k')

private theorem mextDerivₗ_tr_conn_sectorSum_succ (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) (m k : ℕ) :
    mextDerivₗ I (1 + 2 * m) (trForm τ (formWedge conn (sectorSum conn m (k + 1)))) =
      castForm (show 2 + 2 * m = (1 + 2 * m) + 1 by omega)
          (trForm τ (formWedge (mextDerivₗ I 1 conn) (sectorSum conn m (k + 1)))) +
        (2 : ℝ) • castForm (show (1 + 1) + 2 * m = (1 + 2 * m) + 1 by omega)
          (trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k))) := by
  rw [mextDerivₗ_trForm, mextDerivₗ_formWedge_odd_left (by decide : Odd 1),
    mextDerivₗ_sectorSum_succ conn m k, formWedge_sub_right]
  simp only [castForm_sub, trForm_sub, formWedge_castForm_right, trForm_castForm,
    castForm_castForm]
  have h1 : trForm τ (formWedge conn (formWedge (sectorSum conn m k) conn)) =
      -castForm (show (1 + 1) + 2 * m = 1 + (2 * m + 1) by omega)
        (trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k))) := by
    rw [← formWedge_assoc conn (sectorSum conn m k) conn, trForm_castForm,
      tr_cycle_one_right_odd τ ⟨m, by ring⟩ (formWedge conn (sectorSum conn m k)) conn,
      wedge_assoc_num conn conn (sectorSum conn m k), trForm_castForm,
      castForm_neg, castForm_castForm, castForm_castForm]
  have h2 : trForm τ (formWedge conn (formWedge conn (sectorSum conn m k))) =
      castForm (show (1 + 1) + 2 * m = 1 + (1 + 2 * m) by omega)
        (trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k))) := by
    rw [← formWedge_assoc conn conn (sectorSum conn m k), trForm_castForm]
  rw [h1, h2, castForm_neg, castForm_castForm, castForm_castForm, two_smul]
  abel

private theorem mextDerivₗ_tr_conn_sectorSum_zero (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) (m : ℕ) :
    mextDerivₗ I (1 + 2 * m) (trForm τ (formWedge conn (sectorSum conn m 0))) =
      castForm (show 2 + 2 * m = (1 + 2 * m) + 1 by omega)
        (trForm τ (formWedge (mextDerivₗ I 1 conn) (sectorSum conn m 0))) := by
  rw [mextDerivₗ_trForm, mextDerivₗ_formWedge_odd_left (by decide : Odd 1),
    mextDerivₗ_sectorSum_zero conn m, formWedge_zero_right (A := A), castForm_zero,
    sub_zero, trForm_castForm]

private theorem csWordForm_consBool (conn : SmoothForm I M A 1) (b : Bool) :
    ∀ {m : ℕ} (w : Vector Bool m),
      csWordForm conn (consBool b w) =
        castForm (by omega) (formWedge (csLetterForm conn b) (csWordForm conn w))
  | 0, w => by
    have hw : w = #v[] := by ext i hi; omega
    subst hw
    have hc : consBool b (#v[] : Vector Bool 0) = (#v[]).push b := by
      ext i hi; match i with | 0 => simp [consBool]
    rw [hc, csWordForm_push, csWordForm, formWedge_constOneForm_right,
      formWedge_constOneForm_left, castForm_rfl]
  | m + 1, w => by
    have hp : (consBool b w).pop = consBool b w.pop := by
      ext i hi; rcases i with _ | i' <;> simp [consBool]
    have hb : (consBool b w).back = w.back := by simp [consBool, Vector.back]
    change formWedge (csWordForm conn (consBool b w).pop)
      (csLetterForm conn (consBool b w).back) = _
    rw [hp, hb, csWordForm_consBool conn b w.pop, formWedge_castForm_left, csWordForm,
      wedge_assoc_num (csLetterForm conn b) (csWordForm conn w.pop) (csLetterForm conn w.back),
      castForm_castForm]

private theorem filter_flatMap_push_sum (conn : SmoothForm I M A 1) {m : ℕ}
    (l : List (Vector Bool m)) (k : ℕ) :
    ((l.flatMap fun w ↦ [w.push false, w.push true]).filter
      (fun u ↦ countTrue u == k) |>.map (csWordForm conn)).sum =
    formWedge ((l.filter (fun w ↦ countTrue w == k) |>.map (csWordForm conn)).sum)
      (mextDerivₗ I 1 conn) +
    (if 1 ≤ k then
      formWedge ((l.filter (fun w ↦ countTrue w == k - 1) |>.map (csWordForm conn)).sum)
        (formWedge conn conn)
    else 0) := by
  induction l with
  | nil => split_ifs <;> simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ih]
    rcases k with _ | k'
    · by_cases h0 : countTrue w == 0 <;>
        simp [h0, countTrue_push, csWordForm_push, csLetterForm]
    · by_cases h1 : countTrue w == k' + 1 <;> by_cases h0 : countTrue w == k'
      · simp at h1 h0; omega
      · simp [h1, h0, countTrue_push, csWordForm_push, csLetterForm]; abel
      · simp [h1, h0, countTrue_push, csWordForm_push, csLetterForm]; abel
      · simp [h1, h0, countTrue_push]

private theorem sectorSum_eq_filter_sum (conn : SmoothForm I M A 1) :
    ∀ m k : ℕ,
      sectorSum conn m k =
        ((allBoolWords m).filter (fun w ↦ countTrue w == k) |>.map (csWordForm conn)).sum
  | 0, 0 => by simp [sectorSum, allBoolWords, csWordForm, countTrue]
  | 0, k + 1 => by simp [sectorSum, allBoolWords, countTrue]
  | m + 1, 0 => by
    rw [sectorSum, sectorSum_eq_filter_sum conn m 0, allBoolWords, filter_flatMap_push_sum]; simp
  | m + 1, k + 1 => by
    rw [sectorSum, sectorSum_eq_filter_sum conn m (k + 1), sectorSum_eq_filter_sum conn m k,
      allBoolWords, filter_flatMap_push_sum]; simp

private theorem tr_csWordForm_rotR (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {m : ℕ} (w : Vector Bool (m + 1)) :
    trForm τ (csWordForm conn (rotR w)) = trForm τ (csWordForm conn w) := by
  rw [rotR, csWordForm_consBool, trForm_castForm]
  conv_rhs => rw [← vector_eq_pop_push w, csWordForm_push, trForm_castForm]
  rw [tr_cycle_even_right τ (by decide : Even 2) (csWordForm conn w.pop)
    (csLetterForm conn w.back), castForm_castForm]

private theorem tr_connSq_sectorSum_mul (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (m k : ℕ) :
    ((m + 1 : ℕ) : ℝ) •
        trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k)) =
      ((k + 1 : ℕ) : ℝ) •
        castForm (show 2 * (m + 1) = (1 + 1) + 2 * m by omega)
          (trForm τ (sectorSum conn (m + 1) (k + 1))) := by
  have hcyc : trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k)) =
      castForm (show 2 * m + (1 + 1) = (1 + 1) + 2 * m by omega)
        (trForm τ (formWedge (sectorSum conn m k) (formWedge conn conn))) :=
    tr_cycle_even_right τ ⟨m, by ring⟩ (formWedge conn conn) (sectorSum conn m k)
  rw [hcyc, sectorSum_eq_filter_sum conn m k, sectorSum_eq_filter_sum conn (m + 1) (k + 1),
    formWedge_listSum_left, trForm_listSum, trForm_listSum]
  have hiter_get : ∀ (r : ℕ) (w : Vector Bool (m + 1)) (j : ℕ) (hj : j ≤ m) (hr : r ≤ j + 1),
      ((rotR^[r]) w)[j]'(by omega) =
        if h : r ≤ j then w[j - r]'(by omega) else w[m]'(by omega) := by
    intro r; induction r with
    | zero => intro w j _ _; simp
    | succ r ih =>
      intro w j hj hr
      rw [Function.iterate_succ_apply', rotR, consBool, Vector.getElem_ofFn]
      rcases j with _ | j'
      · have hr0 : r = 0 := by omega
        subst hr0; simp [Vector.back]
      · change ((rotR^[r] w).pop)[j']'(by omega) = _
        rw [Vector.getElem_pop, ih w j' (by omega) (by omega)]
        by_cases h1 : r ≤ j' <;> by_cases h2 : r + 1 ≤ j' + 1 <;> simp [h1, h2] <;> omega
  have hiter_diag : ∀ (i : Fin (m + 1)) (w : Vector Bool (m + 1)),
      ((rotR^[i.val + 1]) w)[i.val] = w.back := by
    intro i w; rw [hiter_get (i.val + 1) w i.val (by omega) (by omega)]; simp [Vector.back]
  have hrot_bij : ∀ (r : ℕ) (w : Vector Bool (m + 1)),
      countTrue ((rotR^[r]) w) = countTrue w ∧
        trForm τ (csWordForm conn ((rotR^[r]) w)) = trForm τ (csWordForm conn w) := by
    intro r; induction r with
    | zero => intro w; exact ⟨rfl, rfl⟩
    | succ r ih =>
      intro w; rw [Function.iterate_succ_apply', countTrue_rotR, tr_csWordForm_rotR]; exact ih w
  have hsum_word : ∀ {r : ℕ} (w : Vector Bool r),
      (Finset.univ : Finset (Fin r)).sum (fun i ↦ if w[i] then (1 : ℝ) else 0) =
        (countTrue w : ℝ) := by
    intro r; induction r with
    | zero =>
      intro w; have hw : w = #v[] := by ext i hi; omega
      simp [hw, countTrue]
    | succ r ih =>
      intro w; rw [← vector_eq_pop_push w, Fin.sum_univ_castSucc, countTrue_push, Nat.cast_add]
      have hpop : ∀ i : Fin r, (w.pop.push w.back)[i.castSucc] = w.pop[i] := fun i ↦ by simp
      simp only [hpop, Fin.last, ih w.pop]; cases w.back <;> simp
  let Wk := (allBoolWords (m + 1)).filter (fun w ↦ countTrue w == k + 1)
  have hnodup : Wk.Nodup := (allBoolWords_nodup (m + 1)).filter _
  have hrhs : ((k + 1 : ℕ) : ℝ) • castForm (show 2 * (m + 1) = (1 + 1) + 2 * m by omega)
        (Wk.map (fun w ↦ trForm τ (csWordForm conn w))).sum =
      (Finset.univ : Finset (Fin (m + 1))).sum fun i ↦
        castForm (show 2 * (m + 1) = (1 + 1) + 2 * m by omega)
          (Wk.map fun w ↦ if w[i] then trForm τ (csWordForm conn w) else 0).sum := by
    rw [← castForm_smul, ← List.sum_toFinset _ hnodup, Finset.smul_sum]
    have hcomm := castForm_sum (show 2 * (m + 1) = (1 + 1) + 2 * m by omega)
      (Finset.univ : Finset (Fin (m + 1)))
      (fun i ↦ Wk.toFinset.sum fun w ↦ if w[i] then trForm τ (csWordForm conn w) else 0)
    simp only [← List.sum_toFinset _ hnodup]; rw [hcomm]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [List.mem_toFinset, Wk, List.mem_filter, beq_iff_eq] at hw
    have h1 : (Finset.univ : Finset (Fin (m + 1))).sum
        (fun i ↦ if w[i] then trForm τ (csWordForm conn w) else 0) =
        ((Finset.univ : Finset (Fin (m + 1))).sum (fun i ↦ if w[i] then (1 : ℝ) else 0)) •
          trForm τ (csWordForm conn w) := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
    rw [h1, hsum_word w, hw.2]
  have hterm : (((allBoolWords (m + 1)).filter (fun w ↦ countTrue w == k + 1)).map fun w ↦
        if w.back then trForm τ (csWordForm conn w) else 0).sum =
      (((allBoolWords m).filter (fun u ↦ countTrue u == k)).map fun u ↦
        castForm (show 2 * m + (1 + 1) = 2 * (m + 1) by omega)
          (trForm τ (formWedge (csWordForm conn u) (formWedge conn conn)))).sum := by
    simp only [allBoolWords, List.filter_flatMap, List.map_flatMap]
    induction (allBoolWords m) with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.sum_append, ih]
      simp only [List.filter_cons, List.filter_nil, countTrue_push]
      by_cases hu : countTrue u == k
      · simp [beq_iff_eq.mp hu, Vector.back]
      · have hu' : countTrue u ≠ k := by simpa using hu
        by_cases h1 : countTrue u = k + 1 <;> simp [hu', h1, Vector.back]
  have hlhs : ∀ i : Fin (m + 1),
      castForm (show 2 * (m + 1) = (1 + 1) + 2 * m by omega)
          (Wk.map fun w ↦ if w[i] then trForm τ (csWordForm conn w) else 0).sum =
        castForm (show 2 * m + (1 + 1) = (1 + 1) + 2 * m by omega)
          ((((allBoolWords m).filter (fun u ↦ countTrue u == k)).map fun u ↦
            formWedge (csWordForm conn u) (formWedge conn conn)).map (trForm τ)).sum := by
    intro i; congr 1
    let f : Vector Bool (m + 1) → Vector Bool (m + 1) := rotR^[i.val + 1]
    have hperm : Wk.Perm (Wk.map f) := by
      refine List.perm_of_nodup_nodup_toFinset_eq hnodup
        (hnodup.map (Function.LeftInverse.iterate rotL_rotR (i.val + 1)).injective) ?_
      ext u; simp only [List.mem_toFinset, List.mem_map, Wk, List.mem_filter, beq_iff_eq]
      refine ⟨fun ⟨_, hcnt⟩ ↦ ⟨(rotL^[i.val + 1]) u, ⟨mem_allBoolWords _, ?_⟩,
        Function.RightInverse.iterate rotR_rotL (i.val + 1) u⟩,
        fun ⟨w, ⟨_, hcnt⟩, hw_eq⟩ ↦ ⟨mem_allBoolWords _,
          by rw [← hw_eq]; exact (hrot_bij (i.val + 1) w).1.trans hcnt⟩⟩
      have h1 : f ((rotL^[i.val + 1]) u) = u :=
        Function.RightInverse.iterate rotR_rotL (i.val + 1) u
      dsimp only [f] at h1
      rw [← (hrot_bij (i.val + 1) ((rotL^[i.val + 1]) u)).1, h1, hcnt]
    rw [(hperm.map _).sum_eq]
    simp only [List.map_map, Function.comp_def, f, Fin.getElem_fin, hiter_diag i,
      (hrot_bij (i.val + 1) _).2]
    exact hterm
  simp only [List.map_map, Function.comp_def]
  change ((m + 1 : ℕ) : ℝ) •
      castForm (show 2 * m + (1 + 1) = (1 + 1) + 2 * m by omega)
        (((allBoolWords m).filter (fun u ↦ countTrue u == k)).map fun u ↦
          trForm τ (formWedge (csWordForm conn u) (formWedge conn conn))).sum =
    ((k + 1 : ℕ) : ℝ) •
      castForm (show 2 * (m + 1) = (1 + 1) + 2 * m by omega)
        (Wk.map (fun w ↦ trForm τ (csWordForm conn w))).sum
  rw [hrhs]
  simp only [hlhs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul,
    List.map_map, Function.comp_def]

private theorem csTransgressionForm_succ_eq_sectorSum (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) (m : ℕ) :
    csTransgressionForm τ conn (m + 1) =
      castForm (show 1 + 2 * m = 2 * (m + 1) - 1 by omega)
        ((Finset.range (m + 1)).sum fun k ↦
          (((m + 1 : ℕ) : ℝ) / (((m + 1) + k : ℕ) : ℝ)) •
            trForm τ (formWedge conn (sectorSum conn m k))) := by
  rw [csTransgressionForm_succ_def]; congr 1
  let L := allBoolWords m
  have hnodup : L.Nodup := allBoolWords_nodup m
  rw [← List.sum_toFinset _ hnodup]
  have hpart :
      L.toFinset.sum (fun w ↦
        (((m + 1 : ℕ) : ℝ) / (((m + 1) + countTrue w : ℕ) : ℝ)) •
          trForm τ (formWedge conn (csWordForm conn w))) =
      (Finset.range (m + 1)).sum fun k ↦
        (L.toFinset.filter (fun w ↦ countTrue w = k)).sum fun w ↦
          (((m + 1 : ℕ) : ℝ) / (((m + 1) + countTrue w : ℕ) : ℝ)) •
            trForm τ (formWedge conn (csWordForm conn w)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hw ↦ ⟨countTrue w, Nat.lt_succ_of_le (countTrue_le w), hw, rfl⟩,
        fun ⟨_, _, hw, _⟩ ↦ hw⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  rw [hpart]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_eq :
      ((L.toFinset.filter (fun w ↦ countTrue w = k)).sum fun w ↦
        (((m + 1 : ℕ) : ℝ) / (((m + 1) + countTrue w : ℕ) : ℝ)) •
          trForm τ (formWedge conn (csWordForm conn w))) =
      ((L.toFinset.filter (fun w ↦ countTrue w = k)).sum fun w ↦
        (((m + 1 : ℕ) : ℝ) / (((m + 1) + k : ℕ) : ℝ)) •
          trForm τ (formWedge conn (csWordForm conn w))) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  rw [hk_eq, ← Finset.smul_sum, sectorSum_eq_filter_sum conn m k,
    ← List.sum_toFinset _ (hnodup.filter _)]
  have htofin : (L.filter (fun w ↦ countTrue w == k)).toFinset =
      L.toFinset.filter (fun w ↦ countTrue w = k) := by ext w; simp
  rw [htofin, map_sum (formWedge conn), trForm_sum]

private theorem mextDerivₗ_csTransgressionForm_succ (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) (m : ℕ) :
    mextDerivₗ I (2 * (m + 1) - 1) (csTransgressionForm τ conn (m + 1)) =
      pontryaginDensity τ conn (m + 1) := by
  rw [csTransgressionForm_succ_eq_sectorSum, mextDerivₗ_castForm, map_sum, Finset.sum_range_succ']
  simp only [map_smul, mextDerivₗ_tr_conn_sectorSum_zero, mextDerivₗ_tr_conn_sectorSum_succ]
  have hterm : ∀ k ∈ Finset.range m,
      (((m + 1 : ℕ) : ℝ) / (((m + 1) + (k + 1) : ℕ) : ℝ)) •
        (castForm (show 2 + 2 * m = (1 + 2 * m) + 1 by omega)
            (trForm τ (formWedge (mextDerivₗ I 1 conn) (sectorSum conn m (k + 1)))) +
          (2 : ℝ) • castForm (show (1 + 1) + 2 * m = (1 + 2 * m) + 1 by omega)
            (trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k)))) =
      castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
        (trForm τ (sectorSum conn (m + 1) (k + 1))) := by
    intro k _
    have hc1 := tr_cycle_even_right τ ⟨m, by ring⟩ (mextDerivₗ I 1 conn)
      (sectorSum conn m (k + 1))
    have hc2 := tr_cycle_even_right τ ⟨m, by ring⟩ (formWedge conn conn) (sectorSum conn m k)
    rw [hc1, castForm_castForm, two_smul, ← add_assoc (castForm _
      (trForm τ (formWedge (sectorSum conn m (k + 1)) (mextDerivₗ I 1 conn))))]
    have hsec :
        castForm (show 2 * m + 2 = (1 + 2 * m) + 1 by omega)
            (trForm τ (formWedge (sectorSum conn m (k + 1)) (mextDerivₗ I 1 conn))) +
          castForm (show (1 + 1) + 2 * m = (1 + 2 * m) + 1 by omega)
            (trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k))) =
          castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
            (trForm τ (sectorSum conn (m + 1) (k + 1))) := by
      conv_lhs => arg 2; rw [hc2, castForm_castForm]
      rw [← castForm_add, ← trForm_add, sectorSum]
    have hsecond :
        (((m + 1 : ℕ) : ℝ) / (((m + 1) + (k + 1) : ℕ) : ℝ)) •
          castForm (show (1 + 1) + 2 * m = (1 + 2 * m) + 1 by omega)
            (trForm τ (formWedge (formWedge conn conn) (sectorSum conn m k))) =
        ((((m + 1) + (k + 1) : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)) •
          castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
            (trForm τ (sectorSum conn (m + 1) (k + 1))) := by
      rw [← castForm_smul, div_eq_inv_mul, mul_smul, tr_connSq_sectorSum_mul τ conn m k,
        ← mul_smul, castForm_smul, castForm_castForm]
    rw [hsec, smul_add, hsecond, ← add_smul]
    have hden : (((m + 1) + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hcoeff : ((m + 1 : ℕ) : ℝ) / (((m + 1) + (k + 1) : ℕ) : ℝ) +
        (((m + 1) + (k + 1) : ℕ) : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) = 1 := by
      field_simp [hden]; push_cast; ring
    rw [hcoeff, one_smul]
  rw [Finset.sum_congr rfl hterm]
  have h0 :
      (((m + 1 : ℕ) : ℝ) / (((m + 1) + 0 : ℕ) : ℝ)) •
        castForm (show 2 + 2 * m = (1 + 2 * m) + 1 by omega)
          (trForm τ (formWedge (mextDerivₗ I 1 conn) (sectorSum conn m 0))) =
      castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
        (trForm τ (sectorSum conn (m + 1) 0)) := by
    have hc := tr_cycle_even_right τ ⟨m, by ring⟩ (mextDerivₗ I 1 conn) (sectorSum conn m 0)
    have h1 : (((m + 1 : ℕ) : ℝ) / (((m + 1) + 0 : ℕ) : ℝ)) = 1 := by
      simp [div_self (Nat.cast_add_one_ne_zero (R := ℝ) m)]
    rw [h1, one_smul, hc, castForm_castForm, sectorSum]
  rw [h0, ← Finset.sum_range_succ' (fun k ↦ castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
    (trForm τ (sectorSum conn (m + 1) k))) m]
  have htop : castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
      (trForm τ (sectorSum conn (m + 1) (m + 1))) = 0 := by
    rw [sectorSum_diag_eq_formPow, trForm_castForm,
      trForm_formPow_oneForm_even_eq_zero τ conn (by omega), castForm_zero, castForm_zero]
  rw [← add_zero ((Finset.range (m + 1)).sum _), ← htop, ← Finset.sum_range_succ (n := m + 1)]
  have hcomm_sum :
      (Finset.range (m + 2)).sum (fun k ↦ castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
        (trForm τ (sectorSum conn (m + 1) k))) =
      castForm (show 2 * (m + 1) = (1 + 2 * m) + 1 by omega)
        (trForm τ ((Finset.range (m + 2)).sum (fun k ↦ sectorSum conn (m + 1) k))) := by
    rw [castForm_sum, ← trForm_sum]
  rw [hcomm_sum, sum_sectorSum_eq_formPow_curvature, ← pontryaginDensity_def,
    castForm_castForm, castForm_rfl]

/-- **All-even-dimension Chern-Simons transgression theorem**: for every `n ≥ 1` (`D = 2n ≥ 2`),
the exterior derivative of `csTransgressionForm τ conn n` equals the normalized Pontryagin density
`\mathcal{P}_{2n}`. -/
theorem mextDerivₗ_csTransgressionForm (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) {n : ℕ} (hn : 1 ≤ n) :
    mextDerivₗ I (2 * n - 1) (csTransgressionForm τ conn n) =
      castForm (by omega) (pontryaginDensity τ conn n) := by
  rcases n with _ | m
  · omega
  · rw [mextDerivₗ_csTransgressionForm_succ, castForm_rfl]

/-- Adding any exact `(2n - 1)`-form `d\eta` to `csTransgressionForm τ conn n` preserves the
transgression identity `d(\mathcal{K}_{2n-1} + d\eta) = \mathcal{P}_{2n}`, expressing the
exact-form gauge freedom of Chern-Simons potentials in dimension `D = 2n`. -/
theorem mextDerivₗ_csTransgressionForm_add_exact (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) {n : ℕ} (hn : 1 ≤ n)
    (η : SmoothForm I M ℝ (2 * n - 2)) :
    mextDerivₗ I (2 * n - 1)
        (csTransgressionForm τ conn n +
          castForm (by omega) (mextDerivₗ I (2 * n - 2) η)) =
      castForm (by omega) (pontryaginDensity τ conn n) := by
  rw [map_add, mextDerivₗ_csTransgressionForm τ conn hn, mextDerivₗ_castForm,
    mextDerivₗ_twice, castForm_zero, add_zero]

end Forms

end GeneralTransgression

end Papers.arxiv_2505_07461
