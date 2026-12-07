module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11797.LatticeReductions

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Korepin Pinching Recursion and Polynomial Uniqueness for Rank-One Boundary Twists

This module establishes arbitrary-index single-parameter polynomiality, the exact Korepin pinching
recursion at `u_i = v_j`, and Korepin's polynomial uniqueness characterization for the partition
function `partitionFn` of the inhomogeneous modified rational six-vertex (MR6V) model with rank-one
boundary twist matrices `B = |e⟩⟨w|` and `Ĉ = |s⟩⟨n|` under standard Lean axioms:

1. Arbitrary-index row and column polynomiality (`exists_poly_partitionFn_update_row`,
   `exists_poly_partitionFn_update_col`) and cobounded limits (`tendsto_partitionFn_update_row`,
   `tendsto_partitionFn_update_col`) obtained from `exists_poly_partitionFn_cons`,
   `partitionFn_perm_rows`, `partitionFn_perm_cols`, and `partitionFn_swap_duality`.
2. Corner spin-freezing tensor embedding `LatticeTensor n m →ₗ[ℂ] LatticeTensor (n + 1) (m + 1)`
   and the exact corner pinching identity (`partitionFn_rankOneTwist_pinch_last`) at
   `u_{n} = v_{m}`, transported by row and column permutation symmetry to arbitrary indices
   `(i, j)` (`partitionFn_rankOneTwist_pinch`).
3. Korepin's polynomial uniqueness characterization (`eq_partitionFn_rankOneTwist_of_korepin`),
   showing that when `c ≠ 0` and the column parameters `v` are pairwise distinct, `partitionFn`
   with rank-one boundary twists is uniquely determined by its `n = 0` base case, row-`0` degree
   bound and leading coefficient, and pinching values at `u_0 = v_j`.

## Main declarations

- `exists_poly_partitionFn_update_row`, `exists_poly_partitionFn_update_col`,
  `tendsto_partitionFn_update_row`, `tendsto_partitionFn_update_col`: polynomiality, leading
  coefficient, and cobounded removal limits in an arbitrary row or column parameter.
- `partitionFn_rankOneTwist_zero_left`, `partitionFn_rankOneTwist_zero_right`: explicit zero-row
  and zero-column evaluations for rank-one boundary twists.
- `partitionFn_rankOneTwist_pinch_last`, `partitionFn_rankOneTwist_pinch`: exact Korepin pinching
  recursion at `u_i = v_j` for rank-one boundary twists.
- `eq_partitionFn_rankOneTwist_of_korepin`: Korepin uniqueness theorem characterizing the rank-one
  twisted partition function on pairwise distinct column spectral parameters.

## Source correspondence

- Section 1.1–1.2 (`\label{defZ1}`, `arXiv:2509.11797`):
  `exists_poly_partitionFn_update_row`, `exists_poly_partitionFn_update_col`,
  `partitionFn_rankOneTwist_zero_left`, `partitionFn_rankOneTwist_zero_right`,
  `partitionFn_rankOneTwist_pinch`, `eq_partitionFn_rankOneTwist_of_korepin`.
- Section 1.3 (`\label{defZt}`, `arXiv:2509.11797`):
  `tendsto_partitionFn_update_row`, `tendsto_partitionFn_update_col`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct Topology

namespace Papers.arxiv_2509_11797

/-! ### Section 1: Arbitrary-index row and column polynomiality and cobounded limits -/

private noncomputable def moveToFirst {k : ℕ} (i : Fin (k + 1)) :
    Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.cases i i.succAbove)
    (Finite.injective_iff_bijective.mp fun a b ↦ by
      refine Fin.cases ?_ (fun r₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun r₂ ↦ ?_) b
      · intro _; rfl
      · intro h; simp only [Fin.cases_zero, Fin.cases_succ] at h
        exact absurd h.symm (Fin.succAbove_ne i r₂)
      · intro h; simp only [Fin.cases_succ, Fin.cases_zero] at h
        exact absurd h (Fin.succAbove_ne i r₁)
      · intro h; simp only [Fin.cases_succ] at h
        exact congrArg Fin.succ (Fin.succAbove_right_injective h))

private lemma moveToFirst_zero {k : ℕ} (i : Fin (k + 1)) :
    moveToFirst i 0 = i := by simp [moveToFirst]

private lemma moveToFirst_succ {k : ℕ} (i : Fin (k + 1)) (r : Fin k) :
    moveToFirst i r.succ = i.succAbove r := by simp [moveToFirst]

private lemma update_comp_moveToFirst {k : ℕ} (u : Fin (k + 1) → ℂ) (i : Fin (k + 1)) (z : ℂ) :
    Function.update u i z ∘ moveToFirst i = Fin.cons z (u ∘ i.succAbove) := by
  funext x
  exact Fin.cases (by simp [moveToFirst_zero]) (fun r ↦ by simp [moveToFirst_succ]) x

private lemma partitionFn_update_row_eq_cons (c : ℂ) {n m : ℕ} (u : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) (z : ℂ) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c (Function.update u i z) v B Chat =
      partitionFn c (Fin.cons z (u ∘ i.succAbove)) v B Chat := by
  rw [← partitionFn_perm_rows c (moveToFirst i) (Function.update u i z) v B Chat,
    update_comp_moveToFirst]

private lemma partitionFn_update_col_eq_cons (c : ℂ) {n m : ℕ} (u : Fin n → ℂ)
    (v : Fin (m + 1) → ℂ) (j : Fin (m + 1)) (z : ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    partitionFn c u (Function.update v j z) B Chat =
      partitionFn c u (Fin.cons z (v ∘ j.succAbove)) B Chat := by
  rw [← partitionFn_perm_cols c (moveToFirst j) u (Function.update v j z) B Chat,
    update_comp_moveToFirst]

/-- Polynomiality and leading coefficient of `partitionFn` in the `i`-th row parameter: for any
`i : Fin (n + 1)`, `z ↦ Z_{n+1, m}(Function.update u i z | v̄ | B | Ĉ)` is represented by a complex
polynomial `P` of degree at most `m` with `P.coeff m = c⁻¹ ^ m * tr(B) * Z_{nm}(u ∘ i.succAbove |
v̄ | B | Ĉ)`. -/
theorem exists_poly_partitionFn_update_row (c : ℂ) {n m : ℕ} (u : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) (v : Fin m → ℂ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ P : Polynomial ℂ,
      (∀ z : ℂ, P.eval z = partitionFn c (Function.update u i z) v B Chat) ∧
      P.natDegree ≤ m ∧
      P.coeff m = c⁻¹ ^ m * B.trace * partitionFn c (u ∘ i.succAbove) v B Chat := by
  obtain ⟨P, hP_eval, hP_deg, hP_top⟩ :=
    exists_poly_partitionFn_cons c (u ∘ i.succAbove) v B Chat
  exact ⟨P, fun z ↦ (hP_eval z).trans (partitionFn_update_row_eq_cons c u i z v B Chat).symm,
    hP_deg, hP_top⟩

private lemma neg_X_pow (k : ℕ) :
    (-Polynomial.X : Polynomial ℂ) ^ k = Polynomial.C ((-1 : ℂ) ^ k) * Polynomial.X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, map_mul, map_neg, map_one]
    ring

private lemma coeff_comp_neg_X (P : Polynomial ℂ) {N : ℕ} (hdeg : P.natDegree ≤ N) :
    (P.comp (-Polynomial.X)).natDegree ≤ N ∧
      (P.comp (-Polynomial.X)).coeff N = (-1 : ℂ) ^ N * P.coeff N := by
  have hNX : (-Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
  refine ⟨by
    simpa using (Polynomial.natDegree_comp_le (p := P) (q := -Polynomial.X)).trans
      (Nat.mul_le_mul hdeg hNX), ?_⟩
  rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
  have hterm : ∀ k : ℕ,
      (Polynomial.C (P.coeff k) * (-Polynomial.X : Polynomial ℂ) ^ k).coeff N =
        if N = k then (-1 : ℂ) ^ N * P.coeff N else 0 := by
    intro k
    rw [neg_X_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hNk
    · subst hNk; ring
    · ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq P.support N]
  by_cases hmem : N ∈ P.support
  · simp [hmem]
  · simp [hmem, Polynomial.notMem_support_iff.mp hmem]

/-- Polynomiality and leading coefficient of `partitionFn` in the `j`-th column parameter: for any
`j : Fin (m + 1)`, `z ↦ Z_{n, m+1}(ū | Function.update v j z | B | Ĉ)` is represented by a complex
polynomial `P` of degree at most `n` with `P.coeff n = (-c)⁻¹ ^ n * tr(Ĉ) * Z_{nm}(ū |
v ∘ j.succAbove | B | Ĉ)`. -/
theorem exists_poly_partitionFn_update_col (c : ℂ) {n m : ℕ} (u : Fin n → ℂ)
    (v : Fin (m + 1) → ℂ) (j : Fin (m + 1)) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ P : Polynomial ℂ,
      (∀ z : ℂ, P.eval z = partitionFn c u (Function.update v j z) B Chat) ∧
      P.natDegree ≤ n ∧
      P.coeff n = (-c)⁻¹ ^ n * Chat.trace * partitionFn c u (v ∘ j.succAbove) B Chat := by
  obtain ⟨Q, hQ_eval, hQ_deg, hQ_top⟩ :=
    exists_poly_partitionFn_update_row c (-v) j (-u) Chat B
  obtain ⟨hdeg, hcoeff⟩ := coeff_comp_neg_X Q hQ_deg
  refine ⟨Q.comp (-Polynomial.X), fun z ↦ ?_, hdeg, ?_⟩
  · rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hQ_eval (-z),
      partitionFn_swap_duality c u (Function.update v j z) B Chat]
    have hupd : -(Function.update v j z) = Function.update (-v) j (-z) := by
      funext k; by_cases hkj : k = j <;> simp [hkj]
    rw [hupd]
  · have hsub : (-v) ∘ j.succAbove = -(v ∘ j.succAbove) := rfl
    rw [hcoeff, hQ_top, hsub, ← partitionFn_swap_duality c u (v ∘ j.succAbove) B Chat]
    have hpow : (-1 : ℂ) ^ n * c⁻¹ ^ n = (-c)⁻¹ ^ n := by
      rw [← mul_pow, neg_one_mul, inv_neg]
    rw [← mul_assoc, ← mul_assoc, ← hpow, mul_assoc, mul_assoc]

/-- One-step cobounded row removal limit at an arbitrary row index `i : Fin (n + 1)` when
`c ≠ 0`. -/
theorem tendsto_partitionFn_update_row {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) (v : Fin m → ℂ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (c / z) ^ m * partitionFn c (Function.update u i z) v B Chat)
      (Bornology.cobounded ℂ) (𝓝 (B.trace * partitionFn c (u ∘ i.succAbove) v B Chat)) :=
  (tendsto_partitionFn_cons_row hc (u ∘ i.succAbove) v B Chat).congr fun z ↦ by
    rw [partitionFn_update_row_eq_cons]

/-- One-step cobounded column removal limit at an arbitrary column index `j : Fin (m + 1)` when
`c ≠ 0`. -/
theorem tendsto_partitionFn_update_col {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (u : Fin n → ℂ) (v : Fin (m + 1) → ℂ) (j : Fin (m + 1))
    (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (c / (-z)) ^ n * partitionFn c u (Function.update v j z) B Chat)
      (Bornology.cobounded ℂ) (𝓝 (Chat.trace * partitionFn c u (v ∘ j.succAbove) B Chat)) :=
  (tendsto_partitionFn_cons_col hc u (v ∘ j.succAbove) B Chat).congr fun z ↦ by
    rw [partitionFn_update_col_eq_cons]

/-! ### Section 2: Corner spin-freezing tensor embedding and equal-spin R-operator action -/

private lemma rowTransferOp_eq_foldr' {n m : ℕ} (c : ℂ) (i : Fin n) (ui : ℂ) (v : Fin m → ℂ) :
    rowTransferOp c i ui v =
      (List.finRange m).foldr (fun j acc ↦ vertexROp c i j (ui - v j) ∘ₗ acc) LinearMap.id := rfl

private lemma vertexROp_eq_slotROp' {n m : ℕ} (c : ℂ) (i : Fin n) (j : Fin m) (x : ℂ) :
    vertexROp c i j x = slotROp c (Sum.inl i) (Sum.inr j) x := rfl

private lemma slotSwapOp_eq_slotPermOp' {n m : ℕ} (i : Fin n) (j : Fin m) :
    slotSwapOp i j = slotPermOp (Sum.inl i) (Sum.inr j) := rfl

private lemma foldr_comp_eq_prod {M α : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : α → Module.End ℂ M) (l : List α) :
    l.foldr (fun a acc ↦ f a ∘ₗ acc) LinearMap.id = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.foldr_cons, List.map_cons, List.prod_cons, ih]; rfl

private lemma list_finRange_succ_snoc (k : ℕ) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_finRange]
  by_cases hik : i < k
  · rw [List.getElem_append_left (by simp [hik])]; simp
  · have hi_eq : i = k := by simp at h₁; omega
    subst hi_eq
    rw [List.getElem_append_right (by simp)]
    ext; simp

private lemma slotROp_tprod_of_eq {ι : Type*} [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    (p q : ι) (x y : ℂ) (f : ι → SpinSpace) (hf : f p = f q) :
    slotROp c p q (x - y) (PiTensorProduct.tprod ℂ f) =
      ratH c x y • PiTensorProduct.tprod ℂ f := by
  have hswap : (fun k ↦ f (Equiv.swap p q k)) = f := by
    funext k
    by_cases hkp : k = p
    · rw [hkp, Equiv.swap_apply_left, hf]
    by_cases hkq : k = q
    · rw [hkq, Equiv.swap_apply_right, hf]
    rw [Equiv.swap_apply_of_ne_of_ne hkp hkq]
  have hrat : (x - y) / c + 1 = ratH c x y := by rw [ratH_def, add_div, div_self hc]
  rw [slotROp_tprod, hswap, ← hrat, add_smul, one_smul]

private lemma list_prod_slotROp_tprod_of_eq {ι α : Type*} [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    (l : List α) (p : α → ι) (q : α → ι) (x y : α → ℂ) (f : ι → SpinSpace)
    (hf : ∀ a ∈ l, f (p a) = f (q a)) :
    ((l.map fun a ↦ slotROp c (p a) (q a) (x a - y a)).prod) (PiTensorProduct.tprod ℂ f) =
      (l.map fun a ↦ ratH c (x a) (y a)).prod • PiTensorProduct.tprod ℂ f := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      ih (fun b hb ↦ hf b (List.mem_cons_of_mem a hb)), map_smul,
      slotROp_tprod_of_eq hc (p a) (q a) (x a) (y a) f (hf a List.mem_cons_self),
      smul_smul, mul_comm]

private def extendCorner {n m : ℕ} (sCorner eCorner : SpinSpace)
    (g : Fin n ⊕ Fin m → SpinSpace) : Fin (n + 1) ⊕ Fin (m + 1) → SpinSpace :=
  Sum.elim (Fin.lastCases sCorner fun i ↦ g (Sum.inl i))
    (Fin.lastCases eCorner fun j ↦ g (Sum.inr j))

private lemma extendCorner_update {n m : ℕ} (sCorner eCorner : SpinSpace)
    (inst : DecidableEq (Fin n ⊕ Fin m))
    (g : Fin n ⊕ Fin m → SpinSpace) (idx : Fin n ⊕ Fin m) (x : SpinSpace) :
    extendCorner sCorner eCorner (@Function.update _ _ inst g idx x) =
      Function.update (extendCorner sCorner eCorner g)
        (Sum.map Fin.castSucc Fin.castSucc idx) x := by
  have hinst : inst = instDecidableEqSum := Subsingleton.elim _ _
  subst hinst
  funext k; rcases k with r | s <;> rcases idx with i₀ | j₀
  · exact Fin.lastCases
      (by simp [extendCorner, Function.update_apply, (Fin.castSucc_ne_last _).symm])
      (fun i ↦ by simp [extendCorner, Function.update_apply]) r
  · exact Fin.lastCases (by simp [extendCorner, Function.update_apply])
      (fun i ↦ by simp [extendCorner, Function.update_apply]) r
  · exact Fin.lastCases (by simp [extendCorner, Function.update_apply])
      (fun j ↦ by simp [extendCorner, Function.update_apply]) s
  · exact Fin.lastCases
      (by simp [extendCorner, Function.update_apply, (Fin.castSucc_ne_last _).symm])
      (fun j ↦ by simp [extendCorner, Function.update_apply]) s

private noncomputable def embedCorner {n m : ℕ} (sCorner eCorner : SpinSpace) :
    LatticeTensor n m →ₗ[ℂ] LatticeTensor (n + 1) (m + 1) :=
  PiTensorProduct.lift
    { toFun := fun g ↦ PiTensorProduct.tprod ℂ (extendCorner sCorner eCorner g)
      map_update_add' := fun {inst} g idx x y ↦ by
        rw [extendCorner_update sCorner eCorner inst, extendCorner_update sCorner eCorner inst,
          extendCorner_update sCorner eCorner inst, (PiTensorProduct.tprod ℂ).map_update_add]
      map_update_smul' := fun {inst} g idx r x ↦ by
        rw [extendCorner_update sCorner eCorner inst, extendCorner_update sCorner eCorner inst,
          (PiTensorProduct.tprod ℂ).map_update_smul] }

private lemma embedCorner_tprod {n m : ℕ} (sCorner eCorner : SpinSpace)
    (g : Fin n ⊕ Fin m → SpinSpace) :
    embedCorner sCorner eCorner (PiTensorProduct.tprod ℂ g) =
      PiTensorProduct.tprod ℂ (extendCorner sCorner eCorner g) :=
  PiTensorProduct.lift.tprod g

private lemma slotSwapOp_last_boundaryKet {n m : ℕ} (e s : SpinSpace) :
    slotSwapOp (Fin.last n) (Fin.last m) (boundaryKet (n := n + 1) (m := m + 1) e s) =
      embedCorner s e (boundaryKet (n := n) (m := m) e s) := by
  rw [slotSwapOp_eq_slotPermOp', boundaryKet_def, boundaryKet_def, slotPermOp_tprod,
    embedCorner_tprod]
  congr 1; funext k; rcases k with r | t
  · exact Fin.lastCases (by simp [extendCorner])
      (fun i ↦ by simp [extendCorner, Equiv.swap_apply_def, Fin.castSucc_ne_last]) r
  · exact Fin.lastCases (by simp [extendCorner])
      (fun j ↦ by simp [extendCorner, Equiv.swap_apply_def, Fin.castSucc_ne_last]) t

private lemma vertexROp_castSucc_comp_embedCorner {n m : ℕ} (c : ℂ) (sCorner eCorner : SpinSpace)
    (i : Fin n) (j : Fin m) (w : ℂ) :
    vertexROp c i.castSucc j.castSucc w ∘ₗ embedCorner sCorner eCorner =
      embedCorner sCorner eCorner ∘ₗ vertexROp c i j w := by
  rw [vertexROp_eq_slotROp', vertexROp_eq_slotROp']
  refine PiTensorProduct.ext <| MultilinearMap.ext fun g ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, embedCorner_tprod,
    slotROp_tprod, map_add, map_smul]
  congr 2; funext k; rcases k with r | t
  · exact Fin.lastCases
      (by simp [extendCorner, Equiv.swap_apply_def, (Fin.castSucc_ne_last _).symm])
      (fun i' ↦ by by_cases h : i' = i <;> simp [h, extendCorner, Equiv.swap_apply_def]) r
  · exact Fin.lastCases
      (by simp [extendCorner, Equiv.swap_apply_def, (Fin.castSucc_ne_last _).symm])
      (fun j' ↦ by by_cases h : j' = j <;> simp [h, extendCorner, Equiv.swap_apply_def]) t

private lemma list_prod_vertexROp_castSucc_embedCorner {n m : ℕ} (c : ℂ)
    (sCorner eCorner : SpinSpace) (i : Fin n) (ui : ℂ) (v : Fin (m + 1) → ℂ)
    (l : List (Fin m)) :
    (l.map fun j : Fin m ↦ vertexROp c i.castSucc j.castSucc (ui - v j.castSucc)).prod ∘ₗ
        embedCorner sCorner eCorner =
      embedCorner sCorner eCorner ∘ₗ
        (l.map fun j : Fin m ↦ vertexROp c i j (ui - (v ∘ Fin.castSucc) j)).prod := by
  induction l with
  | nil => rfl
  | cons j tl ih =>
    simp only [List.map_cons, List.prod_cons]
    change (vertexROp c i.castSucc j.castSucc (ui - v j.castSucc) ∘ₗ _) ∘ₗ _ =
      _ ∘ₗ (vertexROp c i j (ui - (v ∘ Fin.castSucc) j) ∘ₗ _)
    rw [LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
      vertexROp_castSucc_comp_embedCorner, LinearMap.comp_assoc]
    rfl

private lemma boundaryBra_embedCorner {n m : ℕ} (w nVec sCorner eCorner : SpinSpace)
    (X : LatticeTensor n m) :
    boundaryBra w nVec (embedCorner sCorner eCorner X) =
      (spinPair nVec eCorner * spinPair w sCorner) * boundaryBra w nVec X := by
  have H : boundaryBra (n := n + 1) (m := m + 1) w nVec ∘ₗ embedCorner sCorner eCorner =
      (spinPair nVec eCorner * spinPair w sCorner) • boundaryBra w nVec := by
    refine PiTensorProduct.ext <| MultilinearMap.ext fun g ↦ ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, embedCorner_tprod,
      boundaryBra_tprod, LinearMap.smul_apply, smul_eq_mul, Fin.prod_univ_castSucc]
    simp only [extendCorner, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    ring
  exact LinearMap.congr_fun H X

/-! ### Section 3: Exact Korepin pinching recursion and polynomial uniqueness -/

private lemma vertexROp_comm_disjoint {n m : ℕ} (c : ℂ) {i i' : Fin n} {j j' : Fin m}
    (hi : i ≠ i') (hj : j ≠ j') (x y : ℂ) :
    vertexROp c i j x * vertexROp c i' j' y =
      vertexROp c i' j' y * vertexROp c i j x := by
  have hperm : slotSwapOp i j ∘ₗ slotSwapOp i' j' = slotSwapOp i' j' ∘ₗ slotSwapOp i j := by
    rw [slotSwapOp_eq_slotPermOp', slotSwapOp_eq_slotPermOp']
    refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, slotPermOp_tprod]
    have hne1 : (Sum.inl i : Fin n ⊕ Fin m) ≠ Sum.inl i' := Sum.inl_injective.ne hi
    have hne2 : (Sum.inr j : Fin n ⊕ Fin m) ≠ Sum.inr j' := Sum.inr_injective.ne hj
    congr 1; funext k; congr 1; grind
  change vertexROp c i j x ∘ₗ vertexROp c i' j' y = vertexROp c i' j' y ∘ₗ vertexROp c i j x
  simp only [vertexROp_def, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id, hperm]
  module

private lemma single_comm_list_prod {R α : Type*} [Ring R] (A B : α → R)
    (hcomm : ∀ i i', i ≠ i' → B i * A i' = A i' * B i)
    (i : α) (l : List α) (hi : i ∉ l) :
    B i * (l.map A).prod = (l.map A).prod * B i := by
  induction l with
  | nil => simp
  | cons i' tl' ih' =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc,
      hcomm i i' (fun h ↦ hi (h ▸ List.mem_cons_self)), mul_assoc,
      ih' (fun h ↦ hi (List.mem_cons_of_mem i' h)), ← mul_assoc]

private lemma list_prod_mul_split_of_comm {R α : Type*} [Ring R] (A B : α → R)
    (hcomm : ∀ i i', i ≠ i' → B i * A i' = A i' * B i)
    (l : List α) (hnd : l.Nodup) :
    (l.map fun i ↦ A i * B i).prod = (l.map A).prod * (l.map B).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    obtain ⟨hi_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hB_prod := single_comm_list_prod A B hcomm i tl hi_tl
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, ih hnd_tl]
    calc
      (A i * B i) * ((tl.map A).prod * (tl.map B).prod)
        = A i * (B i * (tl.map A).prod) * (tl.map B).prod := by simp only [mul_assoc]
      _ = (A i * (tl.map A).prod) * (B i * (tl.map B).prod) := by
          rw [hB_prod]; simp only [mul_assoc]

/-- Corner Korepin pinching identity at `(Fin.last n, Fin.last m)`: when `c ≠ 0` and
`u (Fin.last n) = v (Fin.last m)`, the rank-one twisted `(n + 1) × (m + 1)` partition function
factors into `tr(B Ĉ)`, the row and column `ratH` products omitting the last indices, and the
`n × m` sub-lattice partition function. -/
theorem partitionFn_rankOneTwist_pinch_last {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) (u : Fin (n + 1) → ℂ) (v : Fin (m + 1) → ℂ)
    (huv : u (Fin.last n) = v (Fin.last m)) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w * rankOneTwist s nVec).trace *
        prodOmitRight (ratH c) (v (Fin.last m)) v (Fin.last m) *
        prodOmitLeft (ratH c) u (Fin.last n) (v (Fin.last m)) *
        partitionFn c (u ∘ (Fin.last n).succAbove) (v ∘ (Fin.last m).succAbove)
          (rankOneTwist e w) (rankOneTwist s nVec) := by
  rw [partitionFn_rankOneTwist, partitionFn_rankOneTwist]
  have hrow_last : rowTransferOp c (Fin.last n) (u (Fin.last n)) v
      (boundaryKet (n := n + 1) (m := m + 1) e s) =
      prodOmitRight (ratH c) (v (Fin.last m)) v (Fin.last m) •
        embedCorner s e (boundaryKet (n := n) (m := m) e s) := by
    rw [rowTransferOp_eq_foldr', foldr_comp_eq_prod (M := LatticeTensor (n + 1) (m + 1)),
      list_finRange_succ_snoc m, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, huv, sub_self, mul_apply_eq_comp]
    have hv0 : vertexROp c (Fin.last n) (Fin.last m) 0 = slotSwapOp (Fin.last n) (Fin.last m) := by
      rw [vertexROp_def, zero_div, zero_smul, zero_add]
    rw [hv0, slotSwapOp_last_boundaryKet, boundaryKet_def, embedCorner_tprod, List.map_map]
    have heq_s : ∀ j : Fin m, j ∈ List.finRange m →
        extendCorner s e (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s))
          (Sum.inl (Fin.last n)) =
        extendCorner s e (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s))
          (Sum.inr j.castSucc) := fun j _ ↦ by simp [extendCorner]
    have hact := list_prod_slotROp_tprod_of_eq hc (List.finRange m)
      (fun _ ↦ Sum.inl (Fin.last n)) (fun j : Fin m ↦ Sum.inr j.castSucc)
      (fun _ ↦ v (Fin.last m)) (fun j : Fin m ↦ v j.castSucc)
      (extendCorner s e (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s))) heq_s
    have hmap : List.map ((fun j ↦ vertexROp c (Fin.last n) j (v (Fin.last m) - v j)) ∘
        Fin.castSucc) (List.finRange m) =
        List.map (fun j : Fin m ↦ slotROp c (Sum.inl (Fin.last n)) (Sum.inr j.castSucc)
          (v (Fin.last m) - v j.castSucc)) (List.finRange m) := rfl
    rw [hmap, hact, prodOmitRight_eq_prod_succAbove]
    have hsc : (∏ j : Fin m, ratH c (v (Fin.last m)) (v ((Fin.last m).succAbove j))) =
        (List.map (fun a : Fin m ↦ ratH c (v (Fin.last m)) (v a.castSucc))
          (List.finRange m)).prod := by
      rw [Fin.prod_univ_def]; simp [Fin.succAbove_last]
    rw [hsc, ← embedCorner_tprod, ← boundaryKet_def]
  let A : Fin n → Module.End ℂ (LatticeTensor (n + 1) (m + 1)) := fun i ↦
    ((List.finRange m).map fun j : Fin m ↦
      vertexROp c i.castSucc j.castSucc (u i.castSucc - v j.castSucc)).prod
  let Bop : Fin n → Module.End ℂ (LatticeTensor (n + 1) (m + 1)) := fun i ↦
    vertexROp c i.castSucc (Fin.last m) (u i.castSucc - v (Fin.last m))
  have hrow_split : ∀ i : Fin n, rowTransferOp c i.castSucc (u i.castSucc) v = A i * Bop i := by
    intro i
    rw [rowTransferOp_eq_foldr', foldr_comp_eq_prod (M := LatticeTensor (n + 1) (m + 1)),
      list_finRange_succ_snoc m, List.map_append, List.prod_append, List.map_map,
      List.map_singleton, List.prod_singleton]
    rfl
  have hAB_comm : ∀ i i' : Fin n, i ≠ i' → Bop i * A i' = A i' * Bop i := by
    intro i i' hii'
    dsimp only [A, Bop]
    induction List.finRange m with
    | nil => simp
    | cons j tl ih =>
      have hc1 := vertexROp_comm_disjoint c ((Fin.castSucc_injective _).ne hii')
        (Fin.castSucc_ne_last j).symm (u i.castSucc - v (Fin.last m))
        (u i'.castSucc - v j.castSucc)
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hc1, mul_assoc, ih, ← mul_assoc]
  have hBop_act : ((List.finRange n).map Bop).prod
      (embedCorner s e (boundaryKet (n := n) (m := m) e s)) =
      prodOmitLeft (ratH c) u (Fin.last n) (v (Fin.last m)) •
        embedCorner s e (boundaryKet (n := n) (m := m) e s) := by
    rw [boundaryKet_def, embedCorner_tprod]
    have heq_e : ∀ i : Fin n, i ∈ List.finRange n →
        extendCorner s e (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s))
          (Sum.inl i.castSucc) =
        extendCorner s e (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s))
          (Sum.inr (Fin.last m)) := fun i _ ↦ by simp [extendCorner]
    have hact := list_prod_slotROp_tprod_of_eq hc (List.finRange n)
      (fun i : Fin n ↦ Sum.inl i.castSucc) (fun _ ↦ Sum.inr (Fin.last m))
      (fun i : Fin n ↦ u i.castSucc) (fun _ ↦ v (Fin.last m))
      (extendCorner s e (Sum.elim (fun _ : Fin n ↦ e) (fun _ : Fin m ↦ s))) heq_e
    have hmap : List.map Bop (List.finRange n) =
        List.map (fun i : Fin n ↦ slotROp c (Sum.inl i.castSucc) (Sum.inr (Fin.last m))
          (u i.castSucc - v (Fin.last m))) (List.finRange n) := rfl
    rw [hmap, hact, prodOmitLeft_eq_prod_succAbove]
    have hsc : (∏ i : Fin n, ratH c (u ((Fin.last n).succAbove i)) (v (Fin.last m))) =
        (List.map (fun i : Fin n ↦ ratH c (u i.castSucc) (v (Fin.last m)))
          (List.finRange n)).prod := by
      rw [Fin.prod_univ_def]; simp [Fin.succAbove_last]
    rw [hsc, ← embedCorner_tprod, ← boundaryKet_def]
  have hA_embed : ((List.finRange n).map A).prod ∘ₗ embedCorner s e =
      embedCorner s e ∘ₗ bulkTransferOp c (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) := by
    have hgen : ∀ l : List (Fin n),
        (l.map A).prod ∘ₗ embedCorner s e =
          embedCorner s e ∘ₗ
            (l.map fun i : Fin n ↦
              rowTransferOp c i (u i.castSucc) (v ∘ Fin.castSucc)).prod := by
      intro l
      induction l with
      | nil => rfl
      | cons i tl ih =>
        simp only [List.map_cons, List.prod_cons]
        change (A i ∘ₗ (tl.map A).prod) ∘ₗ embedCorner s e =
          embedCorner s e ∘ₗ (rowTransferOp c i (u i.castSucc) (v ∘ Fin.castSucc) ∘ₗ _)
        have hAi : A i ∘ₗ embedCorner s e =
            embedCorner s e ∘ₗ rowTransferOp c i (u i.castSucc) (v ∘ Fin.castSucc) := by
          rw [rowTransferOp_eq_foldr', foldr_comp_eq_prod (M := LatticeTensor n m)]
          exact list_prod_vertexROp_castSucc_embedCorner c s e i (u i.castSucc) v (List.finRange m)
        rw [LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, hAi, LinearMap.comp_assoc]
    have hbulk_sub : bulkTransferOp c (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) =
        ((List.finRange n).map fun i : Fin n ↦
          rowTransferOp c i (u i.castSucc) (v ∘ Fin.castSucc)).prod := by
      rw [bulkTransferOp_def, foldr_comp_eq_prod (M := LatticeTensor n m)]; rfl
    rw [hbulk_sub]
    exact hgen (List.finRange n)
  have hbulk_split : bulkTransferOp c u v =
      ((List.finRange n).map A).prod * ((List.finRange n).map Bop).prod *
        rowTransferOp c (Fin.last n) (u (Fin.last n)) v := by
    have h1 : bulkTransferOp c u v =
        ((List.finRange (n + 1)).map fun i ↦ rowTransferOp c i (u i) v).prod := by
      rw [bulkTransferOp_def, foldr_comp_eq_prod (M := LatticeTensor (n + 1) (m + 1))]; rfl
    rw [h1, list_finRange_succ_snoc n, List.map_append, List.prod_append, List.map_map,
      List.map_singleton, List.prod_singleton]
    congr 1
    have hmap_eq : List.map ((fun i ↦ rowTransferOp c i (u i) v) ∘ Fin.castSucc)
        (List.finRange n) = List.map (fun i ↦ A i * Bop i) (List.finRange n) := by
      congr 1; funext i; exact hrow_split i
    rw [hmap_eq]
    exact list_prod_mul_split_of_comm A Bop hAB_comm (List.finRange n) (List.nodup_finRange n)
  rw [hbulk_split, Fin.succAbove_last, Fin.succAbove_last]
  simp only [mul_apply_eq_comp, hrow_last, map_smul, hBop_act]
  have hA_ket : ((List.finRange n).map A).prod (embedCorner s e (boundaryKet e s)) =
      embedCorner s e
        (bulkTransferOp c (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) (boundaryKet e s)) :=
    LinearMap.congr_fun hA_embed (boundaryKet e s)
  rw [hA_ket, boundaryBra_embedCorner, trace_rankOneTwist_mul]
  simp only [smul_eq_mul]
  ring

private noncomputable def moveToLastPerm {k : ℕ} (i : Fin (k + 1)) :
    Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.lastCases i i.succAbove)
    (Finite.injective_iff_bijective.mp fun a b ↦ by
      refine Fin.lastCases ?_ (fun r₁ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun r₂ ↦ ?_) b
      · intro _; rfl
      · intro h; simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (Fin.succAbove_ne i r₂)
      · intro h; simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at h
        exact absurd h (Fin.succAbove_ne i r₁)
      · intro h; simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (Fin.succAbove_right_injective h))

private lemma moveToLastPerm_last {k : ℕ} (i : Fin (k + 1)) :
    moveToLastPerm i (Fin.last k) = i := by simp [moveToLastPerm]

private lemma moveToLastPerm_castSucc {k : ℕ} (i : Fin (k + 1)) (r : Fin k) :
    moveToLastPerm i r.castSucc = i.succAbove r := by simp [moveToLastPerm]

/-- Exact Korepin pinching recursion for rank-one boundary twists: when `c ≠ 0` and `u i = v j`,
`Z_{n+1, m+1}(ū | v̄ | |e⟩⟨w| | |s⟩⟨n|)` factors into `tr(|e⟩⟨w| |s⟩⟨n|)`, the omitted-index `ratH`
products along row `i` and column `j`, and the `n × m` partition function obtained by omitting
`u_i` and `v_j`. -/
theorem partitionFn_rankOneTwist_pinch {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) (u : Fin (n + 1) → ℂ) (v : Fin (m + 1) → ℂ)
    (i : Fin (n + 1)) (j : Fin (m + 1)) (huv : u i = v j) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      (rankOneTwist e w * rankOneTwist s nVec).trace *
        prodOmitRight (ratH c) (v j) v j *
        prodOmitLeft (ratH c) u i (v j) *
        partitionFn c (u ∘ i.succAbove) (v ∘ j.succAbove)
          (rankOneTwist e w) (rankOneTwist s nVec) := by
  let u' := u ∘ moveToLastPerm i
  let v' := v ∘ moveToLastPerm j
  have huv' : u' (Fin.last n) = v' (Fin.last m) := by
    simp [u', v', moveToLastPerm_last, huv]
  have hlast := partitionFn_rankOneTwist_pinch_last hc e w s nVec u' v' huv'
  have hlhs : partitionFn c u' v' (rankOneTwist e w) (rankOneTwist s nVec) =
      partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) := by
    dsimp only [u', v']
    rw [partitionFn_perm_rows, partitionFn_perm_cols]
  have hv_last : v' (Fin.last m) = v j := by simp [v', moveToLastPerm_last]
  have hu_sub : u' ∘ (Fin.last n).succAbove = u ∘ i.succAbove := by
    funext r; simp [u', Fin.succAbove_last, moveToLastPerm_castSucc]
  have hv_sub : v' ∘ (Fin.last m).succAbove = v ∘ j.succAbove := by
    funext r; simp [v', Fin.succAbove_last, moveToLastPerm_castSucc]
  have hprodR : prodOmitRight (ratH c) (v' (Fin.last m)) v' (Fin.last m) =
      prodOmitRight (ratH c) (v j) v j := by
    rw [hv_last, prodOmitRight_eq_prod_succAbove, prodOmitRight_eq_prod_succAbove]
    exact Finset.prod_congr rfl fun r _ ↦ by
      simp [v', Fin.succAbove_last, moveToLastPerm_castSucc]
  have hprodL : prodOmitLeft (ratH c) u' (Fin.last n) (v' (Fin.last m)) =
      prodOmitLeft (ratH c) u i (v j) := by
    rw [hv_last, prodOmitLeft_eq_prod_succAbove, prodOmitLeft_eq_prod_succAbove]
    exact Finset.prod_congr rfl fun r _ ↦ by
      simp [u', Fin.succAbove_last, moveToLastPerm_castSucc]
  rw [hlhs, hprodR, hprodL, hu_sub, hv_sub] at hlast
  exact hlast

/-- Zero-row base case of `partitionFn` for rank-one boundary twists:
`Z_{0, m}(∅ | v̄ | |e⟩⟨w| | |s⟩⟨n|) = ⟨n|s⟩^m`. -/
theorem partitionFn_rankOneTwist_zero_left (c : ℂ) {m : ℕ} (u : Fin 0 → ℂ) (v : Fin m → ℂ)
    (e w s nVec : SpinSpace) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) = spinPair nVec s ^ m := by
  rw [partitionFn_zero_left, trace_rankOneTwist]

/-- Zero-column base case of `partitionFn` for rank-one boundary twists:
`Z_{n, 0}(ū | ∅ | |e⟩⟨w| | |s⟩⟨n|) = ⟨w|e⟩^n`. -/
theorem partitionFn_rankOneTwist_zero_right (c : ℂ) {n : ℕ} (u : Fin n → ℂ) (v : Fin 0 → ℂ)
    (e w s nVec : SpinSpace) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) = spinPair w e ^ n := by
  rw [partitionFn_zero_right, trace_rankOneTwist]

/-- Korepin polynomial uniqueness characterization for rank-one boundary twists: when `c ≠ 0`, any
family `F : ∀ {n m : ℕ}, (Fin n → ℂ) → (Fin m → ℂ) → ℂ` satisfying
1. the `n = 0` base case `F u v = tr(|s⟩⟨n|)^m`,
2. row-`0` polynomiality of degree `≤ m` with `z^m` coefficient `c⁻¹ ^ m * tr(|e⟩⟨w|) * F u' v`,
   and
3. the Korepin pinching recursion at `u 0 = v j` for each `j : Fin m`
agrees with `partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec)` whenever `v` has pairwise
distinct entries (`Function.Injective v`). -/
theorem eq_partitionFn_rankOneTwist_of_korepin {c : ℂ} (hc : c ≠ 0)
    (e w s nVec : SpinSpace)
    (F : ∀ {n m : ℕ}, (Fin n → ℂ) → (Fin m → ℂ) → ℂ)
    (h_zero : ∀ {m : ℕ} (u : Fin 0 → ℂ) (v : Fin m → ℂ),
      F u v = (rankOneTwist s nVec).trace ^ m)
    (h_poly : ∀ {n m : ℕ} (u' : Fin n → ℂ) (v : Fin m → ℂ),
      Function.Injective v →
      ∃ P : Polynomial ℂ,
        (∀ z : ℂ, P.eval z = F (Fin.cons z u') v) ∧
        P.natDegree ≤ m ∧
        P.coeff m = c⁻¹ ^ m * (rankOneTwist e w).trace * F u' v)
    (h_pinch : ∀ {n m : ℕ} (u' : Fin n → ℂ) (v : Fin (m + 1) → ℂ) (j : Fin (m + 1)),
      Function.Injective v →
      F (Fin.cons (v j) u') v =
        (rankOneTwist e w * rankOneTwist s nVec).trace *
          prodOmitRight (ratH c) (v j) v j *
          prodOmitLeft (ratH c) (Fin.cons (v j) u') 0 (v j) *
          F u' (v ∘ j.succAbove)) :
    ∀ {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ),
      Function.Injective v →
      F u v = partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) := by
  intro n
  induction n with
  | zero =>
    intro m u v _
    rw [h_zero u v, partitionFn_zero_left]
  | succ n ih =>
    intro m u v hv
    have hu : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    rw [hu]
    obtain ⟨P, hP_eval, hP_deg, hP_top⟩ := h_poly (Fin.tail u) v hv
    obtain ⟨Q, hQ_eval, hQ_deg, hQ_top⟩ :=
      exists_poly_partitionFn_cons c (Fin.tail u) v (rankOneTwist e w) (rankOneTwist s nVec)
    have hPQ : P = Q := by
      cases m with
      | zero =>
        rw [Polynomial.eq_C_of_natDegree_le_zero hP_deg,
          Polynomial.eq_C_of_natDegree_le_zero hQ_deg, hP_top, hQ_top, ih (Fin.tail u) v hv]
      | succ m' =>
        by_contra hne
        have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
        have htop_eq : (P - Q).coeff (m' + 1) = 0 := by
          rw [Polynomial.coeff_sub, hP_top, hQ_top, ih (Fin.tail u) v hv, sub_self]
        have hdeg_lt : (P - Q).natDegree < m' + 1 := by
          have hle : (P - Q).natDegree ≤ m' + 1 :=
            (Polynomial.natDegree_sub_le P Q).trans (max_le hP_deg hQ_deg)
          exact lt_of_le_of_ne hle fun heq ↦ hsub_ne
            (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, htop_eq]))
        let S : Finset ℂ := Finset.univ.image v
        have hcard : S.card = m' + 1 := by
          rw [Finset.card_image_of_injective _ hv, Finset.card_fin]
        have hroots : S.val ≤ (P - Q).roots := by
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x ∈ S
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            have hnodup : S.val.Nodup := S.nodup
            rw [Multiset.count_eq_one_of_mem hnodup hx, Nat.one_le_iff_ne_zero, ne_eq,
              Multiset.count_eq_zero, Classical.not_not,
              Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub,
              hP_eval (v j), hQ_eval (v j), sub_eq_zero, h_pinch (Fin.tail u) v j hv]
            have htail : Fin.cons (v j) (Fin.tail u) ∘ (0 : Fin (n + 1)).succAbove = Fin.tail u :=
              funext fun r ↦ by simp
            have hp2 := partitionFn_rankOneTwist_pinch hc e w s nVec
              (Fin.cons (v j) (Fin.tail u)) v 0 j (Fin.cons_zero _ _)
            rw [htail] at hp2
            rw [hp2, ih (Fin.tail u) (v ∘ j.succAbove) (hv.comp Fin.succAbove_right_injective)]
          · rw [Multiset.count_eq_zero_of_notMem hx]
            exact Nat.zero_le _
        have hle_deg := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' (P - Q))
        have hscard : S.val.card = m' + 1 := hcard
        omega
    have hev := congrArg (Polynomial.eval (u 0)) hPQ
    rwa [hP_eval (u 0), hQ_eval (u 0)] at hev

end Papers.arxiv_2509_11797
