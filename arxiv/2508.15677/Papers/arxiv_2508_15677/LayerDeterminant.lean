module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import Papers.arxiv_2508_15677.SegmentalForests
public import Papers.arxiv_2508_15677.TowerMatrices

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Layer Laplacian Determinant Factorization and Segmental Forest Formula

Fourier block-diagonalization of the finite-layer reduced Laplacian `L_{X_n, v₀}` and unramified
Laplacian `M(X_n)` for totally ramified branched `ℤ_p`-towers, trivial-voltage sheet
decompositions (Remarks 5.16, 5.25), Proposition 6.1 (`F_t(X) = det(M(X))` for `1 ≤ |R| ≤ 2`),
and Corollary 6.7 (`F_t(X) = |UnramifiedDivisorQuotient Γ R|`).

## Main declarations

* `layerRamified`, `card_layerRamified_of_isTotallyRamified`,
  `det_unramifiedLaplacian_singleton_eq_spanningTreeCount`.
* `unramifiedCirculantGen`, `twistedUnramifiedLaplacian`,
  `det_unramifiedLaplacian_layerGraph_eq_prod_twisted`,
  `det_unramifiedLaplacian_mul_spanningTreeCount_layerGraph`.
* `det_unramifiedLaplacian_layerGraph_of_trivial_voltage`,
  `spanningTreeCount_layerGraph_of_trivial_voltage`,
  `segmentalForestCount_layerGraph_of_trivial_voltage`,
  `spanningTreeCount_layerGraph_pair_of_trivial_voltage`.
* `segmentalForestCount_pair_eq_det_unramifiedLaplacian`,
  `segmentalForestCount_eq_det_unramifiedLaplacian`,
  `segmentalForestCount_eq_natCard_unramifiedDivisorQuotient`.
-/

public section

open Matrix TauCeti

namespace Papers.arxiv_2508_15677

/-! ### 1. Layer Ramified Set and Kirchhoff Matrix--Tree Bridge -/

section LayerRamifiedAndKirchhoff

/-- The set of vertices in `T.layerGraph n` lying over `T.ramified`. -/
def layerRamified {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) : Set (T.layerGraph n).V :=
  {x | x.1 ∈ T.ramified}

/-- Unfolded definition of `layerRamified`. -/
theorem layerRamified_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    layerRamified T n = {x | x.1 ∈ T.ramified} := by rfl

/-- Membership characterization for `layerRamified`. -/
@[simp, grind =] theorem mem_layerRamified_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) (x : (T.layerGraph n).V) : x ∈ layerRamified T n ↔ x.1 ∈ T.ramified := by
  rw [layerRamified_def]; rfl

/-- Decidable membership in `layerRamified T n` inherited from `T.ramified`. -/
instance instDecidablePredLayerRamified {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    [DecidablePred (· ∈ T.ramified)] : DecidablePred (· ∈ layerRamified T n) :=
  fun x ↦ decidable_of_iff (x.1 ∈ T.ramified) (mem_layerRamified_iff T n x).symm

private lemma subsingleton_layerQuot_of_mem {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (htot : T.IsTotallyRamified) (n : ℕ) {v : T.base.V} (hv : v ∈ T.ramified) :
    Subsingleton (Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) := by
  rw [T.layerInertiaSubgroup_eq_top_of_zero n hv (htot v hv)]
  exact QuotientGroup.subsingleton_quotient_top

/-- In a totally ramified tower, `layerRamified T n` has the same cardinality as `T.ramified`. -/
theorem card_layerRamified_of_isTotallyRamified {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (htot : T.IsTotallyRamified) (n : ℕ) :
    Nat.card (layerRamified T n) = Nat.card T.ramified :=
  Nat.card_congr
    ⟨fun x ↦ ⟨x.1.1, (mem_layerRamified_iff T n x.1).mp x.2⟩,
     fun v ↦ ⟨⟨v.1, 1⟩, (mem_layerRamified_iff T n ⟨v.1, 1⟩).mpr v.2⟩,
     fun ⟨⟨v, q⟩, hv⟩ ↦ by
       let _ := subsingleton_layerQuot_of_mem T htot n ((mem_layerRamified_iff T n ⟨v, q⟩).mp hv)
       exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subsingleton.elim 1 q))),
     fun ⟨_, _⟩ ↦ rfl⟩

/-- Kirchhoff's matrix--tree theorem for `unramifiedLaplacian` at a singleton `{v₀}`: its
determinant equals the spanning-tree count of `Γ.toGraph`. -/
theorem det_unramifiedLaplacian_singleton_eq_spanningTreeCount (Γ : SerreGraph)
    [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Γ.E] (v₀ : Γ.V) :
    (unramifiedLaplacian Γ {v₀}).det = (Γ.toGraph.spanningTreeCount : ℤ) := by
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : Finite Γ.toGraph.edgeSet := Subtype.finite
  let eV : Γ.V ≃ Γ.toGraph.vertexSet :=
    ⟨fun v ↦ ⟨v, Γ.vertexSet_toGraph ▸ trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype Γ.toGraph.vertexSet := Fintype.ofEquiv Γ.V eV
  let eSub : {v : Γ.V // v ∉ ({v₀} : Set Γ.V)} ≃ {x : Γ.toGraph.vertexSet // x ≠ eV v₀} :=
    ⟨fun u ↦ ⟨eV u.1, fun h ↦ u.2 (Set.mem_singleton_iff.mpr (eV.injective h))⟩,
     fun x ↦ ⟨eV.symm x.1, fun h ↦ x.2 (eV.symm.injective
       ((Set.mem_singleton_iff.mp h).trans (eV.symm_apply_apply v₀).symm))⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hmat : unramifiedLaplacian Γ {v₀} =
      (Γ.toGraph.reducedLaplacian (fun _ ↦ (1 : ℤ)) (eV v₀)).submatrix eSub eSub := by
    ext u w; rw [unramifiedLaplacian_apply, laplacianMatrix_eq_weightedLaplacian]; rfl
  rw [hmat, Matrix.det_submatrix_equiv_self eSub, Γ.toGraph.det_reducedLaplacian_one (eV v₀)]

end LayerRamifiedAndKirchhoff

/-! ### 2. Abstract Fourier Block-Diagonalization Lemmas -/

section FourierBlockDiagonalization

variable {β : Type*} [DecidableEq β] {k : ℕ}

private def fourierBlock (F : Matrix (Fin k) (Fin k) ℂ) : Matrix (β × Fin k) (β × Fin k) ℂ :=
  Matrix.of fun (w, r) (u, j) ↦ if w = u then F r j else 0

private lemma fourierBlock_mul [Fintype β] (F₁ F₂ : Matrix (Fin k) (Fin k) ℂ) :
    fourierBlock (β := β) F₁ * fourierBlock (β := β) F₂ = fourierBlock (β := β) (F₁ * F₂) := by
  ext ⟨w, r⟩ ⟨u, j⟩
  simp only [Matrix.mul_apply, fourierBlock, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w]
  · by_cases hwu : w = u <;> [ (subst hwu; simp); simp [hwu] ]
  · exact fun _ _ hxw ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hxw]
  · exact fun hw ↦ absurd (Finset.mem_univ w) hw

private lemma fourierBlock_one : fourierBlock (β := β) (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  ext ⟨w, r⟩ ⟨u, j⟩; by_cases hwu : w = u <;> by_cases hrj : r = j <;>
    simp [fourierBlock, Matrix.one_apply, hwu, hrj]

private lemma fourierBlock_inv_mul_and_mul_inv [Fintype β] {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    fourierBlock (β := β) (PaperLib.Matrix.fourierVandermonde (k := k) ω)⁻¹ *
      fourierBlock (β := β) (PaperLib.Matrix.fourierVandermonde (k := k) ω) = 1 ∧
      fourierBlock (β := β) (PaperLib.Matrix.fourierVandermonde (k := k) ω) *
        fourierBlock (β := β) (PaperLib.Matrix.fourierVandermonde (k := k) ω)⁻¹ = 1 :=
  ⟨by rw [fourierBlock_mul,
      Matrix.nonsing_inv_mul _ (PaperLib.Matrix.isUnit_det_fourierVandermonde hω),
      fourierBlock_one],
   by rw [fourierBlock_mul,
      Matrix.mul_nonsing_inv _ (PaperLib.Matrix.isUnit_det_fourierVandermonde hω),
      fourierBlock_one]⟩

private lemma fourierBlock_conj_circulant [Fintype β] {ω : ℂ} (hω : IsPrimitiveRoot ω k)
    (c : β → β → Fin k → ℂ) :
    let F := PaperLib.Matrix.fourierVandermonde (k := k) ω
    fourierBlock (β := β) F⁻¹ *
        (Matrix.of fun (p q : β × Fin k) ↦ Matrix.circulant (c p.1 q.1) p.2 q.2) *
        fourierBlock (β := β) F =
      Matrix.blockDiagonal fun j : Fin k ↦
        Matrix.of fun w u : β ↦ PaperLib.Matrix.circulantEigenvalue (c w u) ω j := by
  intro F; let C : Matrix (β × Fin k) (β × Fin k) ℂ :=
    Matrix.of fun p q ↦ Matrix.circulant (c p.1 q.1) p.2 q.2
  change fourierBlock (β := β) F⁻¹ * C * fourierBlock (β := β) F = _
  ext ⟨w, j₁⟩ ⟨u, j₂⟩; rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w]
  · have hmul : ∀ r : Fin k,
        (C * fourierBlock (β := β) F) (w, r) (u, j₂) = (Matrix.circulant (c w u) * F) r j₂ := by
      intro r; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp [C, fourierBlock, Matrix.mul_apply]
      · exact fun _ _ hyu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [fourierBlock, hyu]
      · exact fun hu ↦ absurd (Finset.mem_univ u) hu
    simp_rw [hmul]; simp only [fourierBlock, Matrix.of_apply, ↓reduceIte]
    have hent := congrFun (congrFun
      (PaperLib.Matrix.inv_fourierVandermonde_mul_circulant_mul (c w u) hω) j₁) j₂
    rw [Matrix.mul_assoc, Matrix.mul_apply] at hent; rw [hent, Matrix.blockDiagonal_apply']
    by_cases hj : j₁ = j₂ <;> [ (subst hj; simp); simp [hj] ]
  · exact fun _ _ hxw ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [fourierBlock, Ne.symm hxw]
  · exact fun hw ↦ absurd (Finset.mem_univ w) hw

private lemma det_fromBlocks_circulant_conj {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [NeZero k] {ω : ℂ} (hω : IsPrimitiveRoot ω k)
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (C' : Matrix β α ℂ) (c : β → β → Fin k → ℂ) :
    (Matrix.fromBlocks ((k : ℂ) • A) (Matrix.of fun r (p : β × Fin k) ↦ B r p.1)
        (Matrix.of fun (p : β × Fin k) r ↦ C' p.1 r)
        (Matrix.of fun (p q : β × Fin k) ↦ Matrix.circulant (c p.1 q.1) p.2 q.2)).det =
      (k : ℂ) ^ Fintype.card α *
        (Matrix.fromBlocks A B C' (Matrix.of fun w u ↦ ∑ d : Fin k, c w u d)).det *
        ∏ j : {j : Fin k // j ≠ 0},
          (Matrix.of fun w u : β ↦ PaperLib.Matrix.circulantEigenvalue (c w u) ω j.1).det := by
  let F := PaperLib.Matrix.fourierVandermonde (k := k) ω
  let Q := fourierBlock (β := β) F; let Qinv := fourierBlock (β := β) F⁻¹
  obtain ⟨hQ1, hQ2⟩ := fourierBlock_inv_mul_and_mul_inv (β := β) hω
  let P : Matrix (α ⊕ (β × Fin k)) (α ⊕ (β × Fin k)) ℂ := Matrix.fromBlocks 1 0 0 Q
  let Pinv : Matrix (α ⊕ (β × Fin k)) (α ⊕ (β × Fin k)) ℂ := Matrix.fromBlocks 1 0 0 Qinv
  have hP1 : Pinv * P = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_one, Matrix.zero_mul, add_zero,
      Matrix.mul_zero, zero_add]; exact hQ1 ▸ Matrix.fromBlocks_one
  have hP2 : P * Pinv = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_one, Matrix.zero_mul, add_zero,
      Matrix.mul_zero, zero_add]; exact hQ2 ▸ Matrix.fromBlocks_one
  let D : Fin k → Matrix β β ℂ := fun j ↦
    Matrix.of fun w u ↦ PaperLib.Matrix.circulantEigenvalue (c w u) ω j
  let B' : Matrix α (β × Fin k) ℂ := Matrix.of fun r p ↦ B r p.1
  let C'' : Matrix (β × Fin k) α ℂ := Matrix.of fun p r ↦ C' p.1 r
  let K : Matrix (β × Fin k) (β × Fin k) ℂ :=
    Matrix.of fun p q ↦ Matrix.circulant (c p.1 q.1) p.2 q.2
  have hBQ : B' * Q = Matrix.of fun r (p : β × Fin k) ↦
      if p.2 = 0 then (k : ℂ) * B r p.1 else 0 := by
    ext r ⟨u, j⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [B', Q, fourierBlock, Matrix.of_apply, ↓reduceIte, ← Finset.mul_sum]
      by_cases hj : j = 0
      · subst hj; simp [F, mul_comm]
      · have h0 : ∑ s : Fin k, F s j = 0 := by
          simpa [F, PaperLib.Matrix.fourierVandermonde_apply,
            PaperLib.Matrix.fourierMode_apply] using
            PaperLib.Matrix.sum_fourierMode_eq_zero hω hj
        simp [hj, h0]
    · exact fun _ _ hxu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Q, fourierBlock, hxu]
    · exact fun hu ↦ absurd (Finset.mem_univ u) hu
  have hQC : Qinv * C'' = Matrix.of fun (p : β × Fin k) r ↦
      if p.2 = 0 then C' p.1 r else 0 := by
    have hF1 : F⁻¹ *ᵥ (fun _ : Fin k ↦ (1 : ℂ)) = Pi.single 0 1 := by
      have hF : F *ᵥ (Pi.single (0 : Fin k) (1 : ℂ)) = fun _ ↦ 1 := by
        ext r; simp [F, Matrix.mulVec_single, PaperLib.Matrix.fourierVandermonde_apply]
      rw [← hF, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (PaperLib.Matrix.isUnit_det_fourierVandermonde hω),
        Matrix.one_mulVec]
    ext ⟨w, j⟩ r; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [Qinv, C'', fourierBlock, Matrix.of_apply, ↓reduceIte]
      have hvec := congrFun hF1 j
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.single_apply] at hvec
      rw [← Finset.sum_mul, hvec]; by_cases hj : j = 0 <;> [ (subst hj; simp); simp [hj] ]
    · exact fun _ _ hxw ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Qinv, fourierBlock, Ne.symm hxw]
    · exact fun hw ↦ absurd (Finset.mem_univ w) hw
  have hconj : Pinv * Matrix.fromBlocks ((k : ℂ) • A) B' C'' K * P =
      Matrix.fromBlocks ((k : ℂ) • A) (B' * Q) (Qinv * C'') (Matrix.blockDiagonal D) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_zero,
      zero_add]; congr 1; exact fourierBlock_conj_circulant hω c
  let eSplit : (α ⊕ β) ⊕ (β × {j : Fin k // j ≠ 0}) ≃ α ⊕ (β × Fin k) :=
    ⟨fun | .inl (.inl r) => .inl r | .inl (.inr u) => .inr (u, 0) | .inr (u, j) => .inr (u, j.1),
     fun | .inl r => .inl (.inl r)
         | .inr (u, j) => if hj : j = 0 then .inl (.inr u) else .inr (u, ⟨j, hj⟩),
     fun | .inl (.inl _) => rfl | .inl (.inr _) => by simp | .inr (_, ⟨j, hj⟩) => by simp [hj],
     fun | .inl _ => rfl | .inr (_, j) => by by_cases hj : j = 0 <;> simp [hj]⟩
  let L0 : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks ((k : ℂ) • A) ((k : ℂ) • B) C' (D 0)
  have hsub : (Pinv * Matrix.fromBlocks ((k : ℂ) • A) B' C'' K * P).submatrix eSplit eSplit =
      Matrix.fromBlocks L0 0 0 (Matrix.blockDiagonal fun j : {j : Fin k // j ≠ 0} ↦ D j.1) := by
    rw [hconj, hBQ, hQC]; ext x y
    rcases x with (r₁ | w₁) | ⟨w₁, ⟨j₁, hj₁⟩⟩ <;> rcases y with (r₂ | u₂) | ⟨u₂, ⟨j₂, hj₂⟩⟩ <;>
      [simp [eSplit, L0]; simp [eSplit, L0]; simp [eSplit, hj₂];
       simp [eSplit, L0]; simp [eSplit, L0]; simp [eSplit, blockDiagonal_apply', Ne.symm hj₂];
       simp [eSplit, hj₁]; simp [eSplit, blockDiagonal_apply', hj₁];
       (simp only [Matrix.submatrix_apply, eSplit, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂,
          Matrix.blockDiagonal_apply']
        by_cases h12 : j₁ = j₂ <;> [ (subst h12; simp); simp [h12] ])]
  have hL0 : L0 = Matrix.fromBlocks ((k : ℂ) • (1 : Matrix α α ℂ)) 0 0 1 *
      Matrix.fromBlocks A B C' (Matrix.of fun w u ↦ ∑ d : Fin k, c w u d) := by
    rw [Matrix.fromBlocks_multiply]
    have hD0 : D 0 = Matrix.of fun w u ↦ ∑ d : Fin k, c w u d := by
      ext w u; simp [D, PaperLib.Matrix.circulantEigenvalue_zero]
    simp [L0, hD0]
  change (Matrix.fromBlocks ((k : ℂ) • A) B' C'' K).det = _
  rw [← Matrix.det_conj_of_mul_eq_one hP1 hP2, ← Matrix.det_submatrix_equiv_self eSplit,
    hsub, Matrix.det_fromBlocks_zero₂₁, hL0, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_one, Matrix.det_one, mul_one, mul_one, Matrix.det_blockDiagonal]

end FourierBlockDiagonalization

/-! ### 3. Twisted Unramified Laplacian and Exact Layer Determinant Identities -/

section LayerDeterminant

private noncomputable def layerVoltageFin {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (e : T.base.E) : Fin (p ^ n) :=
  (ZMod.finEquiv (p ^ n)).symm (Multiplicative.toAdd ((T.layerVoltage n).1 e))

/-- The circulant generator encoding the `(w, u)` unramified block of
`laplacianMatrix (T.layerGraph n)` as a `Fin (p ^ n) × Fin (p ^ n)` circulant matrix. -/
noncomputable def unramifiedCirculantGen {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (n : ℕ) (w u : {v : T.base.V // v ∉ T.ramified}) (d : Fin (p ^ n)) :
    ℤ := by
  classical
  exact (if w = u ∧ d = 0 then (valency T.base u.1 : ℤ) else 0) -
    (((incidentDarts T.base u.1).filter
      fun e ↦ T.base.tgt e = w.1 ∧ layerVoltageFin T n e = d).card : ℤ)

/-- The `j`-th Fourier-twisted unramified Laplacian block of `T` at layer `n` with root of unity
`ω : ℂ`. -/
noncomputable def twistedUnramifiedLaplacian {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (n : ℕ) (ω : ℂ) (j : Fin (p ^ n)) :
    Matrix {v : T.base.V // v ∉ T.ramified} {v : T.base.V // v ∉ T.ramified} ℂ :=
  Matrix.of fun w u ↦
    PaperLib.Matrix.circulantEigenvalue (fun d ↦ (unramifiedCirculantGen T n w u d : ℂ)) ω j

/-- Unfolded definition of `twistedUnramifiedLaplacian`. -/
theorem twistedUnramifiedLaplacian_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (n : ℕ) (ω : ℂ) (j : Fin (p ^ n)) :
    twistedUnramifiedLaplacian T n ω j =
      Matrix.of fun w u ↦ PaperLib.Matrix.circulantEigenvalue
        (fun d ↦ (unramifiedCirculantGen T n w u d : ℂ)) ω j := by
  unfold twistedUnramifiedLaplacian; rfl

private lemma laplacianMatrix_eq_valency_sub_card_darts (Γ : SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (w u : Γ.V) :
    laplacianMatrix Γ w u =
      (if w = u then (valency Γ u : ℤ) else 0) -
        (((incidentDarts Γ u).filter fun e ↦ Γ.tgt e = w).card : ℤ) := by
  rw [laplacianMatrix_def, Matrix.sub_apply, valencyMatrix_apply]
  by_cases hwu : w = u
  · subst hwu; simp only [↓reduceIte, adjMatrix_apply_self, valency_def]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := incidentDarts Γ w) (p := fun e ↦ Γ.tgt e = w)
    have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops Γ w
    change _ + ((incidentDarts Γ w).filter fun e ↦ Γ.tgt e ≠ w).card = _ at hsplit; omega
  · simp only [hwu, ↓reduceIte, adjMatrix_apply_of_ne Γ hwu, zero_sub, neg_inj, Nat.cast_inj]
    rw [card_darts_between_eq_undirectedEdgesBetween Γ (Ne.symm hwu), undirectedEdgesBetween_symm]

section LayerHelpers

variable {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)

private lemma sum_unramifiedCirculantGen [Fintype T.base.E]
    (w u : {v : T.base.V // v ∉ T.ramified}) :
    ∑ d : Fin (p ^ n), unramifiedCirculantGen T n w u d =
      unramifiedLaplacian T.base T.ramified w u := by
  classical
  have h1 : ∑ d : Fin (p ^ n), (if w = u ∧ d = 0 then (valency T.base u.1 : ℤ) else 0) =
      if w.1 = u.1 then (valency T.base u.1 : ℤ) else 0 := by
    rw [Finset.sum_eq_single (0 : Fin (p ^ n))]
    · by_cases hwu : w = u
      · subst hwu; simp
      · simp [hwu, show w.1 ≠ u.1 from fun h ↦ hwu (Subtype.ext h)]
    · exact fun _ _ hd ↦ by simp [hd]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  have h2 : ∑ d : Fin (p ^ n), (((incidentDarts T.base u.1).filter
        fun e ↦ T.base.tgt e = w.1 ∧ layerVoltageFin T n e = d).card : ℤ) =
      (((incidentDarts T.base u.1).filter fun e ↦ T.base.tgt e = w.1).card : ℤ) := by
    rw [← Nat.cast_sum, Nat.cast_inj, Finset.card_eq_sum_card_fiberwise
      (f := layerVoltageFin T n) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card (by ext e; simp [and_assoc])
  simp only [unramifiedCirculantGen, Finset.sum_sub_distrib, h1, h2, unramifiedLaplacian_apply,
    laplacianMatrix_eq_valency_sub_card_darts]

private noncomputable def finToMultZMod : Fin (p ^ n) ≃ Multiplicative (ZMod (p ^ n)) :=
  (ZMod.finEquiv (p ^ n)).toEquiv.trans Multiplicative.ofAdd

private lemma quotient_mk_eq_iff_of_notMem {v : T.base.V} (hv : v ∉ T.ramified)
    (g₁ g₂ : Multiplicative (ZMod (p ^ n))) :
    (QuotientGroup.mk g₁ : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) =
      QuotientGroup.mk g₂ ↔ g₁ = g₂ := by
  have hbot : T.layerInertiaSubgroup n v = ⊥ := by
    change (T.inertiaSubgroup v).map (padicQuotientProj p n) = ⊥
    rw [T.inertiaSubgroup_of_notMem hv, Subgroup.map_bot]
  rw [QuotientGroup.eq, hbot, Subgroup.mem_bot, inv_mul_eq_one]

private noncomputable def mkLayerV (v : T.base.V)
    (q : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) : (T.layerGraph n).V :=
  ⟨v, q⟩

private lemma mkLayerV_ext_of_subsingleton {v₁ v₂ : T.base.V} (hv : v₁ = v₂)
    {q₁ : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v₁}
    {q₂ : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v₂}
    (hsub : Subsingleton (Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v₂)) :
    mkLayerV T n v₁ q₁ = mkLayerV T n v₂ q₂ := by
  subst hv; exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim q₁ q₂))

private lemma mkLayerV_eq {v₁ v₂ : T.base.V} (hv : v₁ = v₂)
    {g₁ g₂ : Multiplicative (ZMod (p ^ n))} (hg : g₁ = g₂) :
    mkLayerV T n v₁ (QuotientGroup.mk g₁) = mkLayerV T n v₂ (QuotientGroup.mk g₂) := by
  subst hv; subst hg; rfl

private lemma layer_mkLayerV_snd_eq {v₁ v₂ : T.base.V} (hv₂ : v₂ ∉ T.ramified)
    {g₁ g₂ : Multiplicative (ZMod (p ^ n))}
    (h : mkLayerV T n v₁ (QuotientGroup.mk g₁) = mkLayerV T n v₂ (QuotientGroup.mk g₂)) :
    g₁ = g₂ := by
  obtain rfl : v₁ = v₂ := congrArg Sigma.fst h
  exact (quotient_mk_eq_iff_of_notMem T n hv₂ g₁ g₂).mp (eq_of_heq (Sigma.ext_iff.mp h).2)

private noncomputable def unramifiedLayerVertEquiv :
    {v : T.base.V // v ∉ T.ramified} × Fin (p ^ n) ≃
      {x : (T.layerGraph n).V // x ∉ layerRamified T n} :=
  Equiv.ofBijective
    (fun p' ↦ ⟨mkLayerV T n p'.1.1 (QuotientGroup.mk (finToMultZMod (p := p) n p'.2)),
      fun h ↦ p'.1.2 ((mem_layerRamified_iff T n _).mp h)⟩)
    ⟨fun ⟨⟨v₁, hv₁⟩, _⟩ ⟨⟨v₂, _⟩, _⟩ h ↦ by
      obtain rfl : v₁ = v₂ := congrArg (fun x ↦ x.1.1) h
      exact Prod.ext rfl ((finToMultZMod (p := p) n).injective
        (layer_mkLayerV_snd_eq T n hv₁ (congrArg Subtype.val h))),
     fun ⟨⟨v, q⟩, hv⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
      exact ⟨⟨⟨v, fun h ↦ hv ((mem_layerRamified_iff T n _).mpr h)⟩,
        (finToMultZMod (p := p) n).symm g⟩,
        Subtype.ext (mkLayerV_eq T n rfl ((finToMultZMod (p := p) n).apply_symm_apply g))⟩⟩

private lemma unramifiedLayerVertEquiv_apply (w : {v : T.base.V // v ∉ T.ramified})
    (h : Fin (p ^ n)) :
    (unramifiedLayerVertEquiv T n (w, h)).1 =
      mkLayerV T n w.1 (QuotientGroup.mk (finToMultZMod (p := p) n h)) := rfl

private lemma card_layer_incidentDarts_of_notMem [Finite T.base.E] {u : T.base.V}
    (hu : u ∉ T.ramified) (k : Fin (p ^ n)) (P : T.base.E → Prop) [DecidablePred P] :
    ((incidentDarts (T.layerGraph n)
        (mkLayerV T n u (QuotientGroup.mk (finToMultZMod (p := p) n k)))).filter
      fun e ↦ P e.1).card = ((incidentDarts T.base u).filter P).card :=
  Finset.card_bij (fun e _ ↦ e.1)
    (fun _ he ↦ by simp only [Finset.mem_filter, mem_incidentDarts] at he ⊢
                   exact ⟨congrArg Sigma.fst he.1, he.2⟩)
    (fun _ he₁ _ he₂ h ↦ Prod.ext h ((layer_mkLayerV_snd_eq T n hu
      (mem_incidentDarts.mp (Finset.mem_filter.mp he₁).1)).trans
      (layer_mkLayerV_snd_eq T n hu (mem_incidentDarts.mp (Finset.mem_filter.mp he₂).1)).symm))
    (fun e he ↦ by
      simp only [Finset.mem_filter, mem_incidentDarts] at he
      exact ⟨(e, finToMultZMod (p := p) n k), Finset.mem_filter.mpr
        ⟨mem_incidentDarts.mpr (mkLayerV_eq T n he.1 rfl), he.2⟩, rfl⟩)

private lemma laplacian_layerGraph_ram_ram [Fintype T.base.E] (htot : T.IsTotallyRamified)
    {r₁ r₂ : T.base.V} (hr₁ : r₁ ∈ T.ramified) (hr₂ : r₂ ∈ T.ramified) :
    laplacianMatrix (T.layerGraph n) (mkLayerV T n r₁ 1) (mkLayerV T n r₂ 1) =
      (p ^ n : ℤ) * laplacianMatrix T.base r₁ r₂ := by
  classical
  have hsub₁ := subsingleton_layerQuot_of_mem T htot n hr₁
  have hsub₂ := subsingleton_layerQuot_of_mem T htot n hr₂
  rw [laplacianMatrix_eq_valency_sub_card_darts (T.layerGraph n),
    laplacianMatrix_eq_valency_sub_card_darts T.base]
  have hcard : ∀ (P : T.base.E → Prop) [DecidablePred P],
      ((incidentDarts (T.layerGraph n) (mkLayerV T n r₂ 1)).filter fun e ↦ P e.1).card =
        p ^ n * ((incidentDarts T.base r₂).filter P).card := fun P _ ↦ by
    have hprod := Finset.card_bij (s := (incidentDarts (T.layerGraph n)
        (mkLayerV T n r₂ 1)).filter fun e ↦ P e.1)
      (t := ((incidentDarts T.base r₂).filter P) ×ˢ
        (Finset.univ : Finset (Multiplicative (ZMod (p ^ n)))))
      (fun e _ ↦ e)
      (fun _ he ↦ by simp only [Finset.mem_filter, mem_incidentDarts] at he
                     exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                       ⟨mem_incidentDarts.mpr (congrArg Sigma.fst he.1), he.2⟩,
                       Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ h)
      (fun e he ↦ by simp only [Finset.mem_product, Finset.mem_filter, mem_incidentDarts,
                       Finset.mem_univ, and_true] at he
                     exact ⟨e, Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr
                       (mkLayerV_ext_of_subsingleton T n he.1 hsub₂), he.2⟩, rfl⟩)
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
      mul_comm]
  have hval : valency (T.layerGraph n) (mkLayerV T n r₂ 1) = p ^ n * valency T.base r₂ := by
    simpa [valency_def] using hcard (fun _ ↦ True)
  have hdarts : ((incidentDarts (T.layerGraph n) (mkLayerV T n r₂ 1)).filter
      fun e ↦ (T.layerGraph n).tgt e = mkLayerV T n r₁ 1).card =
      p ^ n * ((incidentDarts T.base r₂).filter fun e ↦ T.base.tgt e = r₁).card := by
    convert hcard (fun e ↦ T.base.tgt e = r₁) using 2; ext e; simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦
      ⟨congrArg Sigma.fst, fun h ↦ mkLayerV_ext_of_subsingleton T n h hsub₁⟩
  rw [hval, hdarts]
  have heq : mkLayerV T n r₁ 1 = mkLayerV T n r₂ 1 ↔ r₁ = r₂ :=
    ⟨congrArg Sigma.fst, fun h ↦ by subst h; rfl⟩
  by_cases h12 : r₁ = r₂ <;> simp [heq, h12]; ring

private lemma laplacian_layerGraph_ram_unram [Fintype T.base.E] (htot : T.IsTotallyRamified)
    {r : T.base.V} (hr : r ∈ T.ramified) {u : T.base.V} (hu : u ∉ T.ramified) (k : Fin (p ^ n)) :
    laplacianMatrix (T.layerGraph n) (mkLayerV T n r 1)
        (mkLayerV T n u (QuotientGroup.mk (finToMultZMod (p := p) n k))) =
      laplacianMatrix T.base r u := by
  classical
  have hne : r ≠ u := fun h ↦ hu (h ▸ hr)
  have hne' : mkLayerV T n r 1 ≠
      mkLayerV T n u (QuotientGroup.mk (finToMultZMod (p := p) n k)) :=
    fun h ↦ hne (congrArg Sigma.fst h)
  rw [laplacianMatrix_eq_valency_sub_card_darts (T.layerGraph n),
    laplacianMatrix_eq_valency_sub_card_darts T.base]
  simp only [hne, hne', ↓reduceIte, zero_sub, neg_inj, Nat.cast_inj]
  convert card_layer_incidentDarts_of_notMem T n hu k (fun e ↦ T.base.tgt e = r) using 2
  ext e; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨congrArg Sigma.fst,
    fun h ↦ mkLayerV_ext_of_subsingleton T n h (subsingleton_layerQuot_of_mem T htot n hr)⟩

private lemma laplacian_layerGraph_unram_unram [Fintype T.base.E]
    (w u : {v : T.base.V // v ∉ T.ramified}) (h k : Fin (p ^ n)) :
    laplacianMatrix (T.layerGraph n)
        (mkLayerV T n w.1 (QuotientGroup.mk (finToMultZMod (p := p) n h)))
        (mkLayerV T n u.1 (QuotientGroup.mk (finToMultZMod (p := p) n k))) =
      unramifiedCirculantGen T n w u (h - k) := by
  classical
  have hval : valency (T.layerGraph n)
      (mkLayerV T n u.1 (QuotientGroup.mk (finToMultZMod (p := p) n k))) =
      valency T.base u.1 := by
    simpa [valency_def] using card_layer_incidentDarts_of_notMem T n u.2 k (fun _ ↦ True)
  rw [laplacianMatrix_eq_valency_sub_card_darts (T.layerGraph n), hval, unramifiedCirculantGen]
  have hv_eq : mkLayerV T n w.1 (QuotientGroup.mk (finToMultZMod (p := p) n h)) =
      mkLayerV T n u.1 (QuotientGroup.mk (finToMultZMod (p := p) n k)) ↔ w = u ∧ h - k = 0 :=
    ⟨fun heq ↦ ⟨Subtype.ext (congrArg Sigma.fst heq), sub_eq_zero.mpr
        ((finToMultZMod (p := p) n).injective (layer_mkLayerV_snd_eq T n u.2 heq))⟩,
     fun ⟨hwu, hhk⟩ ↦ by subst hwu; rw [sub_eq_zero.mp hhk]⟩
  congr 1; · simp [hv_eq]
  congr 1
  convert card_layer_incidentDarts_of_notMem T n u.2 k
    (fun e ↦ T.base.tgt e = w.1 ∧ layerVoltageFin T n e = h - k) using 2
  ext e; simp only [Finset.mem_filter, mem_incidentDarts]
  refine and_congr_right fun hsrc ↦ ⟨fun htgt ↦ ?_, fun ⟨htgt, hv⟩ ↦ ?_⟩
  · have htg : e.2 * (T.layerVoltage n).1 e.1 = finToMultZMod (p := p) n h :=
      layer_mkLayerV_snd_eq T n w.2 htgt
    rw [layer_mkLayerV_snd_eq T n u.2 hsrc] at htg
    have hadd : finToMultZMod (p := p) n (k + layerVoltageFin T n e.1) =
        finToMultZMod (p := p) n h := by
      simpa [finToMultZMod, layerVoltageFin, map_add, ofAdd_add] using htg
    exact ⟨congrArg Sigma.fst htgt, eq_sub_of_add_eq' ((finToMultZMod (p := p) n).injective hadd)⟩
  · have he2 := layer_mkLayerV_snd_eq T n u.2 hsrc
    have hmul : e.2 * (T.layerVoltage n).1 e.1 = finToMultZMod (p := p) n h := by
      have h1 : finToMultZMod (p := p) n (k + layerVoltageFin T n e.1) =
          finToMultZMod (p := p) n h := by rw [hv, add_sub_cancel]
      simpa [he2, finToMultZMod, layerVoltageFin, map_add, ofAdd_add] using h1
    exact mkLayerV_eq T n htgt hmul

end LayerHelpers

/-- Exact Fourier product factorization of `(unramifiedLaplacian (T.layerGraph n) _).det` over `ℂ`
for a branched `ℤ_p`-tower. -/
theorem det_unramifiedLaplacian_layerGraph_eq_prod_twisted {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] (n : ℕ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ n : ℕ))
    ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det : ℂ) =
      ∏ j : Fin (p ^ n), (twistedUnramifiedLaplacian T n ω j).det := by
  intro ω
  have hω : IsPrimitiveRoot ω (p ^ n) := Complex.isPrimitiveRoot_exp (p ^ n) (NeZero.ne (p ^ n))
  obtain ⟨hQ1, hQ2⟩ := fourierBlock_inv_mul_and_mul_inv (β := {v : T.base.V // v ∉ T.ramified}) hω
  let eU := unramifiedLayerVertEquiv T n
  have hsub : ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).submatrix eU eU).map
      (Int.castRingHom ℂ) =
      Matrix.of fun (p' q' : {v : T.base.V // v ∉ T.ramified} × Fin (p ^ n)) ↦
        Matrix.circulant (fun d ↦ (unramifiedCirculantGen T n p'.1 q'.1 d : ℂ)) p'.2 q'.2 := by
    ext ⟨w, h⟩ ⟨u, k⟩
    simp only [Matrix.map_apply, Matrix.submatrix_apply, unramifiedLaplacian_apply, eq_intCast,
      Matrix.of_apply, Matrix.circulant_apply, eU, unramifiedLayerVertEquiv_apply]
    exact_mod_cast laplacian_layerGraph_unram_unram T n w u h k
  have hmap := (Int.castRingHom ℂ).map_det
    ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).submatrix eU eU)
  rw [← Matrix.det_submatrix_equiv_self eU, show ((_ : ℤ) : ℂ) = _ from hmap,
    RingHom.mapMatrix_apply, hsub, ← Matrix.det_conj_of_mul_eq_one hQ1 hQ2,
    fourierBlock_conj_circulant hω (fun w u d ↦ (unramifiedCirculantGen T n w u d : ℂ)),
    Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [twistedUnramifiedLaplacian_def]

/-- Universal exact integer determinant identity for every totally ramified branched `ℤ_p`-tower:
`det(M(X)) · κ(X_n) = p^{n(|R|-1)} · κ(X) · det(M(X_n))`. -/
theorem det_unramifiedLaplacian_mul_spanningTreeCount_layerGraph {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)]
    (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified) (n : ℕ) :
    (unramifiedLaplacian T.base T.ramified).det *
        ((T.layerGraph n).toGraph.spanningTreeCount : ℤ) =
      (p : ℤ) ^ (n * (Nat.card T.ramified - 1)) *
        (T.base.toGraph.spanningTreeCount : ℤ) *
        (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det := by
  obtain ⟨v₀, hv₀⟩ := hR
  let N := p ^ n; let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  let R' := {v : T.base.V // v ∈ T.ramified ∧ v ≠ v₀}; let U := {v : T.base.V // v ∉ T.ramified}
  let v₀L : (T.layerGraph n).V := mkLayerV T n v₀ 1
  let eBase : R' ⊕ U ≃ {v : T.base.V // v ∉ ({v₀} : Set T.base.V)} :=
    ⟨fun | .inl r => ⟨r.1, fun h ↦ r.2.2 (Set.mem_singleton_iff.mp h)⟩
         | .inr u => ⟨u.1, fun h ↦ u.2 ((Set.mem_singleton_iff.mp h) ▸ hv₀)⟩,
     fun v ↦ if hv : v.1 ∈ T.ramified then
       .inl ⟨v.1, hv, fun h ↦ v.2 (Set.mem_singleton_iff.mpr h)⟩ else .inr ⟨v.1, hv⟩,
     fun | .inl ⟨_, hr, _⟩ => by simp [hr] | .inr ⟨_, hu⟩ => by simp [hu],
     fun ⟨v, _⟩ ↦ by by_cases hv : v ∈ T.ramified <;> simp [hv]⟩
  let eLayer : R' ⊕ (U × Fin N) ≃
      {x : (T.layerGraph n).V // x ∉ ({v₀L} : Set (T.layerGraph n).V)} :=
    Equiv.ofBijective
      (fun | .inl r => ⟨mkLayerV T n r.1 1,
              fun h ↦ r.2.2 (congrArg Sigma.fst (Set.mem_singleton_iff.mp h))⟩
           | .inr p' => ⟨(unramifiedLayerVertEquiv T n p').1, fun h ↦ p'.1.2 (by
              have hf : p'.1.1 = v₀ := congrArg Sigma.fst (Set.mem_singleton_iff.mp h)
              exact hf ▸ hv₀)⟩)
      ⟨fun x y h ↦ by
        rcases x with r₁ | p₁ <;> rcases y with r₂ | p₂
        · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
        · exact absurd ((congrArg (fun z ↦ z.1.1) h : r₁.1 = p₂.1.1) ▸ r₁.2.1) p₂.1.2
        · exact absurd ((congrArg (fun z ↦ z.1.1) h : p₁.1.1 = r₂.1).symm ▸ r₂.2.1) p₁.1.2
        · exact congrArg Sum.inr
            ((unramifiedLayerVertEquiv T n).injective (Subtype.ext (Subtype.mk.inj h))),
       fun ⟨⟨v, q⟩, hx⟩ ↦ by
        by_cases hv : v ∈ T.ramified
        · refine ⟨.inl ⟨v, hv, fun h ↦ hx (Set.mem_singleton_iff.mpr ?_)⟩,
            Subtype.ext (mkLayerV_ext_of_subsingleton T n rfl
              (subsingleton_layerQuot_of_mem T htot n hv))⟩
          subst h; exact mkLayerV_ext_of_subsingleton T n rfl
            (subsingleton_layerQuot_of_mem T htot n hv₀)
        · obtain ⟨p', hp'⟩ := (unramifiedLayerVertEquiv T n).surjective
            ⟨⟨v, q⟩, fun h ↦ hv ((mem_layerRamified_iff T n _).mp h)⟩
          exact ⟨.inr p', Subtype.ext (congrArg Subtype.val hp' : _ = _)⟩⟩
  let A : Matrix R' R' ℂ := Matrix.of fun r₁ r₂ ↦ (laplacianMatrix T.base r₁.1 r₂.1 : ℂ)
  let B : Matrix R' U ℂ := Matrix.of fun r u ↦ (laplacianMatrix T.base r.1 u.1 : ℂ)
  let C' : Matrix U R' ℂ := Matrix.of fun w r ↦ (laplacianMatrix T.base w.1 r.1 : ℂ)
  let c : U → U → Fin N → ℂ := fun w u d ↦ (unramifiedCirculantGen T n w u d : ℂ)
  have hMlayer : ((unramifiedLaplacian (T.layerGraph n) {v₀L}).submatrix eLayer eLayer).map
      (Int.castRingHom ℂ) =
      Matrix.fromBlocks ((N : ℂ) • A) (Matrix.of fun r (p' : U × Fin N) ↦ B r p'.1)
        (Matrix.of fun (p' : U × Fin N) r ↦ C' p'.1 r)
        (Matrix.of fun (p' q' : U × Fin N) ↦ Matrix.circulant (c p'.1 q'.1) p'.2 q'.2) := by
    ext x y; rcases x with r₁ | ⟨w, h⟩ <;> rcases y with r₂ | ⟨u, s⟩ <;>
      simp only [Matrix.map_apply, Matrix.submatrix_apply, unramifiedLaplacian_apply, eq_intCast,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, A, B, C', c, Matrix.of_apply]
    · exact_mod_cast laplacian_layerGraph_ram_ram T n htot r₁.2.1 r₂.2.1
    · exact_mod_cast laplacian_layerGraph_ram_unram T n htot r₁.2.1 u.2 s
    · have hsym : laplacianMatrix (T.layerGraph n)
          (mkLayerV T n w.1 (QuotientGroup.mk (finToMultZMod (p := p) n h)))
          (mkLayerV T n r₂.1 1) = laplacianMatrix T.base w.1 r₂.1 := by
        rw [Matrix.IsSymm.apply (laplacianMatrix_isSymm (T.layerGraph n)),
          Matrix.IsSymm.apply (laplacianMatrix_isSymm T.base)]
        exact laplacian_layerGraph_ram_unram T n htot r₂.2.1 w.2 h
      exact_mod_cast hsym
    · simp only [Matrix.circulant_apply]
      exact_mod_cast laplacian_layerGraph_unram_unram T n w u h s
  have hMbase :
      ((unramifiedLaplacian T.base {v₀}).submatrix eBase eBase).map (Int.castRingHom ℂ) =
      Matrix.fromBlocks A B C' (Matrix.of fun w u ↦ ∑ d : Fin N, c w u d) := by
    ext x y; rcases x with r₁ | w <;> rcases y with r₂ | u <;>
      [simp [A, eBase]; simp [B, eBase]; simp [C', eBase];
       (simp only [map_apply, submatrix_apply, unramifiedLaplacian_apply, eq_intCast,
          fromBlocks_apply₂₂, of_apply, c, eBase]
        have hsum := sum_unramifiedCirculantGen T n w u
        rw [unramifiedLaplacian_apply] at hsum; exact_mod_cast hsum.symm)]
  have hdetLayer : ((T.layerGraph n).toGraph.spanningTreeCount : ℂ) =
      (N : ℂ) ^ Fintype.card R' * (T.base.toGraph.spanningTreeCount : ℂ) *
        ∏ j : {j : Fin N // j ≠ 0}, (twistedUnramifiedLaplacian T n ω j.1).det := by
    have hdetEq : ∀ {Γ : SerreGraph.{0, 0}} [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Γ.E]
        {v : Γ.V} {ι : Type} [Fintype ι] [DecidableEq ι]
        (e : ι ≃ {x : Γ.V // x ∉ ({v} : Set Γ.V)}), (Γ.toGraph.spanningTreeCount : ℂ) =
          (((unramifiedLaplacian Γ {v}).submatrix e e).map (Int.castRingHom ℂ)).det := fun e ↦ by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_submatrix_equiv_self e,
        det_unramifiedLaplacian_singleton_eq_spanningTreeCount]; simp
    rw [hdetEq eLayer, hMlayer, det_fromBlocks_circulant_conj hω A B C' c, ← hMbase,
      ← hdetEq eBase]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by rw [twistedUnramifiedLaplacian_def])
  have hdetM : ((unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det : ℂ) =
      ((unramifiedLaplacian T.base T.ramified).det : ℂ) *
        ∏ j : {j : Fin N // j ≠ 0}, (twistedUnramifiedLaplacian T n ω j.1).det := by
    have hmat0 : twistedUnramifiedLaplacian T n ω 0 =
        (unramifiedLaplacian T.base T.ramified).map (Int.castRingHom ℂ) := by
      ext w u; rw [twistedUnramifiedLaplacian_def, Matrix.of_apply,
        PaperLib.Matrix.circulantEigenvalue_zero, Matrix.map_apply, eq_intCast]
      exact_mod_cast sum_unramifiedCirculantGen T n w u
    rw [det_unramifiedLaplacian_layerGraph_eq_prod_twisted T n,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (twistedUnramifiedLaplacian T n ω j).det)
        (Finset.mem_univ 0), hmat0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp only [Int.coe_castRingHom]
    exact congrArg _ (Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl))
  have hcardR' : Fintype.card R' = Nat.card T.ramified - 1 := by
    have hopt := Fintype.card_congr (α := Option R') (β := T.ramified)
      ⟨fun | none => ⟨v₀, hv₀⟩ | some r => ⟨r.1, r.2.1⟩,
       fun r ↦ if h : r.1 = v₀ then none else some ⟨r.1, r.2, h⟩,
       fun | none => by simp | some ⟨_, _, hne⟩ => by simp [hne],
       fun ⟨v, _⟩ ↦ by by_cases h : v = v₀ <;> [ (subst h; simp); simp [h] ]⟩
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card (α := T.ramified)] at hopt; omega
  apply Int.cast_injective (α := ℂ); simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hdetLayer, hdetM, hcardR',
    show ((N : ℂ) ^ (Nat.card T.ramified - 1)) = (p : ℂ) ^ (n * (Nat.card T.ramified - 1)) by
      simp only [N, Nat.cast_pow, pow_mul]]; ring

/-- For a branched tower with trivial voltages, `det(M(X_n)) = det(M(X)) ^ (p ^ n)`. -/
theorem det_unramifiedLaplacian_layerGraph_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] (htriv : ∀ e, T.voltage.1 e = 1) (n : ℕ) :
    (unramifiedLaplacian (T.layerGraph n) (layerRamified T n)).det =
      (unramifiedLaplacian T.base T.ramified).det ^ (p ^ n) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ n : ℕ))
  have hvolt : ∀ e, layerVoltageFin T n e = 0 := fun e ↦ (finToMultZMod (p := p) n).injective (by
    have h1 : finToMultZMod (p := p) n (layerVoltageFin T n e) = (T.layerVoltage n).1 e := by
      simp [finToMultZMod, layerVoltageFin]
    rw [h1]; change padicQuotientProj p n (T.voltage.1 e) = _; rw [htriv e, map_one]
    simp [finToMultZMod])
  have hgen0 : ∀ w u (d : Fin (p ^ n)), d ≠ 0 → unramifiedCirculantGen T n w u d = 0 := by
    intro w u d hd; classical
    simp only [unramifiedCirculantGen, hd, and_false, ↓reduceIte, zero_sub, neg_eq_zero,
      Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e _ ⟨_, hve⟩ ↦ hd ((hvolt e).symm.trans hve).symm
  have htwist : ∀ j : Fin (p ^ n), twistedUnramifiedLaplacian T n ω j =
      (unramifiedLaplacian T.base T.ramified).map (Int.castRingHom ℂ) := fun j ↦ by
    ext w u
    rw [twistedUnramifiedLaplacian_def, Matrix.of_apply, PaperLib.Matrix.circulantEigenvalue_def,
      Matrix.map_apply, Finset.sum_eq_single (0 : Fin (p ^ n))]
    · simp only [Fin.val_zero, zero_mul, pow_zero, mul_one, eq_intCast]
      have h0 : unramifiedCirculantGen T n w u (-0) =
          unramifiedLaplacian T.base T.ramified w u := by
        rw [neg_zero, ← sum_unramifiedCirculantGen T n w u,
          Finset.sum_eq_single (0 : Fin (p ^ n))]
        · exact fun d _ hd ↦ hgen0 w u d hd
        · exact fun h ↦ absurd (Finset.mem_univ 0) h
      exact_mod_cast h0
    · exact fun d _ hd ↦ by rw [hgen0 w u (-d) (neg_ne_zero.mpr hd), Int.cast_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ 0) h
  apply Int.cast_injective (α := ℂ); rw [det_unramifiedLaplacian_layerGraph_eq_prod_twisted T n]
  change ∏ j : Fin (p ^ n), (twistedUnramifiedLaplacian T n ω j).det = _; simp_rw [htwist]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, Int.cast_pow]; rfl

/-- For a connected totally ramified tower with trivial voltages and nonempty ramified set,
`κ(X_n) = p ^ (n * (|R| - 1)) * κ(X) * det(M(X)) ^ (p ^ n - 1)`. -/
theorem spanningTreeCount_layerGraph_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) (htot : T.IsTotallyRamified)
    (htriv : ∀ e, T.voltage.1 e = 1) (n : ℕ) :
    ((T.layerGraph n).toGraph.spanningTreeCount : ℤ) =
      (p : ℤ) ^ (n * (Nat.card T.ramified - 1)) * (T.base.toGraph.spanningTreeCount : ℤ) *
        (unramifiedLaplacian T.base T.ramified).det ^ (p ^ n - 1) := by
  have hpos := det_unramifiedLaplacian_pos T.base T.ramified hconn hR
  have hmul := det_unramifiedLaplacian_mul_spanningTreeCount_layerGraph T hR htot n
  rw [det_unramifiedLaplacian_layerGraph_of_trivial_voltage T htriv n] at hmul
  have hsplit : (unramifiedLaplacian T.base T.ramified).det ^ (p ^ n) =
      (unramifiedLaplacian T.base T.ramified).det *
        (unramifiedLaplacian T.base T.ramified).det ^ (p ^ n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n p (Fact.out : p.Prime).pos)]
  rw [hsplit] at hmul; exact mul_left_cancel₀ hpos.ne' (by linarith)

end LayerDeterminant

/-! ### 4. Trivial-Voltage Sheet Decomposition, Proposition 6.1, and Corollary 6.7 -/

section SheetDecompositionAndProp61

section Sheets

variable {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)

private noncomputable def sheetVerts (g : Multiplicative (ZMod (p ^ n))) :
    Set (T.layerGraph n).V := {x | x.1 ∈ T.ramified ∨ x.2 = QuotientGroup.mk g}

private noncomputable def sheetEdges (g : Multiplicative (ZMod (p ^ n))) :
    Set (T.layerGraph n).Edge := (T.layerGraph n).edge '' {e : (T.layerGraph n).E | e.2 = g}

private lemma sheetEdges_mem_iff (htriv : ∀ e, T.voltage.1 e = 1)
    (g : Multiplicative (ZMod (p ^ n))) (e : (T.layerGraph n).E) :
    (T.layerGraph n).edge e ∈ sheetEdges T n g ↔ e.2 = g := by
  refine ⟨fun ⟨d, hd, hEq⟩ ↦ ?_, fun he ↦ ⟨e, he, rfl⟩⟩
  rcases ((T.layerGraph n).edge_eq_iff d e).mp hEq with rfl | hrev
  · exact hd
  · have h2 : e.2 * padicQuotientProj p n (T.voltage.1 e.1) = d.2 := congrArg Prod.snd hrev.symm
    rw [htriv e.1, map_one, mul_one] at h2; exact h2.trans hd

private lemma sheet_endpoints_mem (htriv : ∀ e, T.voltage.1 e = 1)
    (g : Multiplicative (ZMod (p ^ n))) {e : (T.layerGraph n).E}
    (he : (T.layerGraph n).edge e ∈ sheetEdges T n g) :
    (T.layerGraph n).src e ∈ sheetVerts T n g ∧ (T.layerGraph n).tgt e ∈ sheetVerts T n g := by
  have hg : e.2 = g := (sheetEdges_mem_iff T n htriv g e).mp he
  refine ⟨Or.inr (by change QuotientGroup.mk e.2 = QuotientGroup.mk g; rw [hg]), Or.inr ?_⟩
  change QuotientGroup.mk (e.2 * padicQuotientProj p n (T.voltage.1 e.1)) = QuotientGroup.mk g
  rw [hg, htriv e.1, map_one, mul_one]

private noncomputable def sheetIso (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1)
    (g : Multiplicative (ZMod (p ^ n))) :
    SerreGraphIso T.base (inducedSubgraph (T.layerGraph n) (sheetVerts T n g) (sheetEdges T n g)
      (sheet_endpoints_mem T n htriv g)) where
  toHom := ⟨fun v ↦ ⟨mkLayerV T n v (QuotientGroup.mk g), Or.inr rfl⟩,
    fun e ↦ ⟨(e, g), (sheetEdges_mem_iff T n htriv g (e, g)).mpr rfl⟩, fun _ ↦ rfl,
    fun e ↦ Subtype.ext (Prod.ext rfl (by
      change g = g * padicQuotientProj p n (T.voltage.1 e); rw [htriv e, map_one, mul_one]))⟩
  invHom := ⟨fun x ↦ x.1.1, fun e ↦ e.1.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  left_inv := by
    ext x <;> simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV,
      SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE] <;> rfl
  right_inv := by
    ext x
    · simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
      rcases x with ⟨⟨v, q⟩, hvR | hq⟩
      · exact Subtype.ext (mkLayerV_ext_of_subsingleton T n rfl
          (subsingleton_layerQuot_of_mem T htot n hvR))
      · exact Subtype.ext (Sigma.ext rfl (heq_of_eq hq.symm))
    · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE, id_eq]
      rcases x with ⟨⟨e, h⟩, he⟩
      exact Subtype.ext (Prod.ext rfl ((sheetEdges_mem_iff T n htriv g (e, h)).mp he).symm)

private lemma sheet_segmentalForestCount (htot : T.IsTotallyRamified)
    (htriv : ∀ e, T.voltage.1 e = 1) (g : Multiplicative (ZMod (p ^ n))) :
    segmentalForestCount (inducedSubgraph (T.layerGraph n) (sheetVerts T n g) (sheetEdges T n g)
        (sheet_endpoints_mem T n htriv g)) {u | u.1 ∈ layerRamified T n} =
      segmentalForestCount T.base T.ramified := by
  have himg : (sheetIso T n htot htriv g).toHom.mapV '' T.ramified =
      {u : (inducedSubgraph (T.layerGraph n) (sheetVerts T n g) (sheetEdges T n g)
          (sheet_endpoints_mem T n htriv g)).V | u.1 ∈ layerRamified T n} := by
    ext ⟨⟨v, q⟩, hv⟩; refine ⟨fun ⟨w, hw, hEq⟩ ↦
      (mem_layerRamified_iff T n ⟨v, q⟩).mpr ((congrArg (fun x ↦ x.1.1) hEq : w = v) ▸ hw),
      fun hvR ↦ ?_⟩
    have hvR' := (mem_layerRamified_iff T n ⟨v, q⟩).mp hvR
    exact ⟨v, hvR', Subtype.ext
      (mkLayerV_ext_of_subsingleton T n rfl (subsingleton_layerQuot_of_mem T htot n hvR'))⟩
  rw [← himg, ← segmentalForestCount_congr_iso (sheetIso T n htot htriv g) T.ramified]

private lemma sheet_partition_props (htriv : ∀ e, T.voltage.1 e = 1) :
    (Pairwise fun g₁ g₂ ↦ Disjoint (sheetEdges T n g₁) (sheetEdges T n g₂)) ∧
      (∀ q : (T.layerGraph n).Edge, ∃ g, q ∈ sheetEdges T n g) ∧
      (∀ x : (T.layerGraph n).V, ∃ g, x ∈ sheetVerts T n g) ∧
      (∀ ⦃g₁ g₂ : Multiplicative (ZMod (p ^ n))⦄, g₁ ≠ g₂ →
        sheetVerts T n g₁ ∩ sheetVerts T n g₂ ⊆ layerRamified T n) := by
  refine ⟨fun g₁ g₂ hne ↦ Set.disjoint_left.mpr fun q h1 h2 ↦ ?_,
    fun q ↦ ?_, fun ⟨v, q⟩ ↦ ?_, fun g₁ g₂ hne ⟨v, q⟩ ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := (T.layerGraph n).edge_surjective q
    exact hne (((sheetEdges_mem_iff T n htriv g₁ e).mp h1).symm.trans
      ((sheetEdges_mem_iff T n htriv g₂ e).mp h2))
  · obtain ⟨e, rfl⟩ := (T.layerGraph n).edge_surjective q
    exact ⟨e.2, (sheetEdges_mem_iff T n htriv e.2 e).mpr rfl⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
    exact ⟨g, Or.inr rfl⟩
  · rcases h1 with hvR | hq1; · exact (mem_layerRamified_iff T n ⟨v, q⟩).mpr hvR
    rcases h2 with hvR | hq2; · exact (mem_layerRamified_iff T n ⟨v, q⟩).mpr hvR
    by_contra hvU; exact hne ((quotient_mk_eq_iff_of_notMem T n
      (fun h ↦ hvU ((mem_layerRamified_iff T n ⟨v, q⟩).mpr h)) g₁ g₂).mp (hq1.symm.trans hq2))

end Sheets

/-- Sheet-decomposition product formula (Remarks 5.16 and 5.25): for any totally ramified
trivial-voltage tower, `F_t(X_n) = F_t(X) ^ (p ^ n)`. -/
theorem segmentalForestCount_layerGraph_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (htot : T.IsTotallyRamified) (htriv : ∀ e, T.voltage.1 e = 1) (n : ℕ) :
    segmentalForestCount (T.layerGraph n) (layerRamified T n) =
      segmentalForestCount T.base T.ramified ^ (p ^ n) := by
  obtain ⟨hdisj, hEcov, hVcov, hVint⟩ := sheet_partition_props T n htriv
  rw [segmentalForestCount_eq_prod_of_edgePartition_same_ramified (T.layerGraph n)
    (layerRamified T n) (sheetVerts T n) (sheetEdges T n)
    (sheet_endpoints_mem T n htriv) hdisj hEcov hVcov hVint]
  simp_rw [sheet_segmentalForestCount T n htot htriv]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]

/-- Sheet-decomposition sum-product formula (Remark 5.25): for a totally ramified trivial-voltage
tower with two distinct ramified vertices, `κ(X_n) = p ^ n * κ(X) * F_2(X) ^ (p ^ n - 1)`. -/
theorem spanningTreeCount_layerGraph_pair_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.E] {v₁ v₂ : T.base.V} (hne : v₁ ≠ v₂)
    (hR : T.ramified = {v₁, v₂}) (htot : T.IsTotallyRamified)
    (htriv : ∀ e, T.voltage.1 e = 1) (n : ℕ) :
    (T.layerGraph n).toGraph.spanningTreeCount =
      p ^ n * T.base.toGraph.spanningTreeCount *
        segmentalForestCount T.base T.ramified ^ (p ^ n - 1) := by
  let _ : Finite (T.layerGraph n).E :=
    inferInstanceAs (Finite (T.base.E × Multiplicative (ZMod (p ^ n))))
  let _ : Finite (T.layerGraph n).Edge :=
    Finite.of_surjective (T.layerGraph n).edge (T.layerGraph n).edge_surjective
  obtain ⟨hdisj, hEcov, hVcov, hVint⟩ := sheet_partition_props T n htriv
  have hv₁ : v₁ ∈ T.ramified := hR ▸ Set.mem_insert v₁ {v₂}
  have hv₂ : v₂ ∈ T.ramified := hR ▸ Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂)
  let w₁ : (T.layerGraph n).V := mkLayerV T n v₁ 1
  let w₂ : (T.layerGraph n).V := mkLayerV T n v₂ 1
  have hlayerR : layerRamified T n = {w₁, w₂} := by
    ext x; rw [mem_layerRamified_iff, hR]; rcases x with ⟨v, q⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (mkLayerV_ext_of_subsingleton T n h1
        (subsingleton_layerQuot_of_mem T htot n hv₁))) (fun h2 ↦ Or.inr
        (mkLayerV_ext_of_subsingleton T n h2 (subsingleton_layerQuot_of_mem T htot n hv₂))),
      fun h ↦ h.imp (congrArg Sigma.fst) (congrArg Sigma.fst)⟩
  rw [spanningTreeCount_eq_sum_of_edgePartition_pair (T.layerGraph n)
    (fun h ↦ hne (congrArg Sigma.fst h)) (sheetVerts T n) (sheetEdges T n)
    (sheet_endpoints_mem T n htriv) hdisj hEcov hVcov (fun _ ↦ ⟨Or.inl hv₁, Or.inl hv₂⟩)
    (fun _ _ h ↦ hlayerR ▸ hVint h)]
  have htree : ∀ g, (inducedSubgraph (T.layerGraph n) (sheetVerts T n g) (sheetEdges T n g)
      (sheet_endpoints_mem T n htriv g)).toGraph.spanningTreeCount =
      T.base.toGraph.spanningTreeCount :=
    fun g ↦ (spanningTreeCount_congr_iso (sheetIso T n htot htriv g)).symm
  have hfor : ∀ g, segmentalForestCount (inducedSubgraph (T.layerGraph n) (sheetVerts T n g)
      (sheetEdges T n g) (sheet_endpoints_mem T n htriv g))
      {u | u.1 ∈ ({w₁, w₂} : Set (T.layerGraph n).V)} = segmentalForestCount T.base T.ramified :=
    fun g ↦ hlayerR ▸ sheet_segmentalForestCount T n htot htriv g
  simp only [htree, hfor, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_multiplicative, ZMod.card, Finset.sum_const, smul_eq_mul]; ring

private noncomputable def shrinkSerreGraph (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] :
    SerreGraph.{0, 0} where
  V := Fin (Fintype.card Γ.V); E := Fin (Fintype.card Γ.E)
  src e := Fintype.equivFin Γ.V (Γ.src ((Fintype.equivFin Γ.E).symm e))
  rev e := Fintype.equivFin Γ.E (Γ.rev ((Fintype.equivFin Γ.E).symm e))
  rev_rev e := by simp
  rev_ne e h := Γ.rev_ne ((Fintype.equivFin Γ.E).symm e)
    ((Fintype.equivFin Γ.E).injective (by simpa using h))

private lemma segmentalForestCount_pair_eq_det_zero (Γ : SerreGraph.{0, 0})
    [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Γ.E] {v₁ v₂ : Γ.V} (hne : v₁ ≠ v₂)
    (hconn : Γ.Connected) :
    (segmentalForestCount Γ {v₁, v₂} : ℤ) = (unramifiedLaplacian Γ {v₁, v₂}).det := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : BranchedTower 2 := ⟨Γ, {v₁, v₂}, fun _ ↦ 0, ⟨fun _ ↦ 1, fun _ ↦ by simp⟩⟩
  have hcardR : Nat.card T.ramified = 2 := by
    change Nat.card ({v₁, v₂} : Set Γ.V) = 2; rw [Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hf := spanningTreeCount_layerGraph_of_trivial_voltage T hconn
    ⟨v₁, Set.mem_insert _ _⟩ (fun _ _ ↦ rfl) (fun _ ↦ rfl) 1
  have hs := spanningTreeCount_layerGraph_pair_of_trivial_voltage T hne rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) 1
  rw [hcardR] at hf; simp only [pow_one, mul_one, show (2 : ℕ) - 1 = 1 from rfl] at hf hs
  have hκpos : (0 : ℤ) < (Γ.toGraph.spanningTreeCount : ℤ) := by
    let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
    let _ : Finite Γ.toGraph.edgeSet := Subtype.finite
    exact_mod_cast (Γ.connected_toGraph_iff.mpr hconn).spanningTreeCount_pos
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hκpos.ne')
    ((by exact_mod_cast hs.symm : (2 : ℤ) * (Γ.toGraph.spanningTreeCount : ℤ) *
      (segmentalForestCount Γ {v₁, v₂} : ℤ) =
        ((T.layerGraph 1).toGraph.spanningTreeCount : ℤ)).trans hf)

/-- Proposition 6.1 (`lemma-F2`) for a pair of distinct ramified vertices `{v₁, v₂}`:
`segmentalForestCount Γ {v₁, v₂} = (unramifiedLaplacian Γ {v₁, v₂}).det`. -/
theorem segmentalForestCount_pair_eq_det_unramifiedLaplacian (Γ : SerreGraph)
    [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Γ.E] {v₁ v₂ : Γ.V} (hne : v₁ ≠ v₂)
    (hconn : Γ.Connected) :
    (segmentalForestCount Γ {v₁, v₂} : ℤ) = (unramifiedLaplacian Γ {v₁, v₂}).det := by
  let _ : Fintype (shrinkSerreGraph Γ).V := inferInstanceAs (Fintype (Fin (Fintype.card Γ.V)))
  let _ : DecidableEq (shrinkSerreGraph Γ).V :=
    inferInstanceAs (DecidableEq (Fin (Fintype.card Γ.V)))
  let _ : Fintype (shrinkSerreGraph Γ).E := inferInstanceAs (Fintype (Fin (Fintype.card Γ.E)))
  let eV : Γ.V ≃ (shrinkSerreGraph Γ).V := Fintype.equivFin Γ.V
  let eE : Γ.E ≃ (shrinkSerreGraph Γ).E := Fintype.equivFin Γ.E
  let e : SerreGraphIso Γ (shrinkSerreGraph Γ) :=
    ⟨⟨eV, eE,
      fun d ↦ congrArg (fun x ↦ eV (Γ.src x)) (Equiv.symm_apply_apply (Fintype.equivFin Γ.E) d),
      fun d ↦
        congrArg (fun x ↦ eE (Γ.rev x)) (Equiv.symm_apply_apply (Fintype.equivFin Γ.E) d).symm⟩,
     ⟨eV.symm, eE.symm,
      fun d ↦ (Equiv.symm_apply_apply (Fintype.equivFin Γ.V) (Γ.src (eE.symm d))).symm,
      fun d ↦ Equiv.symm_apply_apply (Fintype.equivFin Γ.E) (Γ.rev (eE.symm d))⟩,
     by ext x <;> simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV,
          SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE] <;>
        [exact eV.symm_apply_apply x; exact eE.symm_apply_apply x],
     by ext x <;> simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV,
          SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE] <;>
        [exact eV.apply_symm_apply x; exact eE.apply_symm_apply x]⟩
  have hdet_iso : (unramifiedLaplacian Γ {v₁, v₂}).det =
      (unramifiedLaplacian (shrinkSerreGraph Γ) {eV v₁, eV v₂}).det := by
    let eU : {v : Γ.V // v ∉ ({v₁, v₂} : Set Γ.V)} ≃
        {w : (shrinkSerreGraph Γ).V // w ∉ ({eV v₁, eV v₂} : Set (shrinkSerreGraph Γ).V)} :=
      ⟨fun u ↦ ⟨eV u.1, fun h ↦ u.2 (h.imp (eV.injective ·) (eV.injective ·))⟩,
       fun w ↦ ⟨eV.symm w.1, fun h ↦ w.2 (h.imp
        (fun h1 ↦ (eV.apply_symm_apply w.1).symm.trans (congrArg eV h1))
        (fun h2 ↦ (eV.apply_symm_apply w.1).symm.trans (congrArg eV h2)))⟩,
       fun u ↦ Subtype.ext (eV.symm_apply_apply u.1),
       fun w ↦ Subtype.ext (eV.apply_symm_apply w.1)⟩
    have hcard : ∀ (w : Γ.V) (P : (shrinkSerreGraph Γ).E → Prop) [DecidablePred P],
        ((incidentDarts Γ w).filter fun d ↦ P (eE d)).card =
          ((incidentDarts (shrinkSerreGraph Γ) (eV w)).filter P).card := fun w P _ ↦
      Finset.card_bij (fun d _ ↦ eE d)
        (fun _ hd ↦ by simp only [Finset.mem_filter, mem_incidentDarts] at hd ⊢
                       exact ⟨by rw [e.toHom.map_src, hd.1], hd.2⟩)
        (fun _ _ _ _ h ↦ eE.injective h) (fun d' hd' ↦ by
          simp only [Finset.mem_filter, mem_incidentDarts] at hd'
          exact ⟨eE.symm d', Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr
            (by rw [e.invHom.map_src, hd'.1]; exact eV.symm_apply_apply w),
            by rw [eE.apply_symm_apply]; exact hd'.2⟩, eE.apply_symm_apply d'⟩)
    have hmat : unramifiedLaplacian Γ {v₁, v₂} =
        (unramifiedLaplacian (shrinkSerreGraph Γ) {eV v₁, eV v₂}).submatrix eU eU := by
      ext u w; rw [unramifiedLaplacian_apply, Matrix.submatrix_apply, unramifiedLaplacian_apply,
        laplacianMatrix_eq_valency_sub_card_darts Γ,
        laplacianMatrix_eq_valency_sub_card_darts (shrinkSerreGraph Γ)]
      have hval : valency Γ w.1 = valency (shrinkSerreGraph Γ) (eV w.1) := by
        simpa [valency_def] using hcard w.1 (fun _ ↦ True)
      have hdarts : ((incidentDarts Γ w.1).filter fun d ↦ Γ.tgt d = u.1).card =
          ((incidentDarts (shrinkSerreGraph Γ) (eV w.1)).filter
            fun d' ↦ (shrinkSerreGraph Γ).tgt d' = eV u.1).card := by
        convert hcard w.1 (fun d' ↦ (shrinkSerreGraph Γ).tgt d' = eV u.1) using 2
        ext d; simp only [Finset.mem_filter, show (shrinkSerreGraph Γ).tgt (eE d) = eV (Γ.tgt d)
          from hom_map_tgt e.toHom d, eV.injective.eq_iff]
      simp only [eU, Equiv.coe_fn_mk, hval, hdarts, eV.injective.eq_iff]
    rw [hmat, Matrix.det_submatrix_equiv_self eU]
  have hconn₀ : (shrinkSerreGraph Γ).Connected := by
    obtain ⟨⟨v₀⟩, hpre⟩ := (SerreGraph.connected_iff Γ).mp hconn
    refine (SerreGraph.connected_iff (shrinkSerreGraph Γ)).mpr
      ⟨⟨eV v₀⟩, (SerreGraph.preconnected_iff (shrinkSerreGraph Γ)).mpr fun a b ↦ ?_⟩
    obtain ⟨p⟩ := (SerreGraph.preconnected_iff Γ).mp hpre (eV.symm a) (eV.symm b)
    have hmap : ∀ {x y : Γ.V}, Γ.Path x y → Nonempty ((shrinkSerreGraph Γ).Path (eV x) (eV y)) :=
      fun q ↦ by
        induction q with
        | nil => exact ⟨Quiver.Path.nil⟩
        | @cons _ _ _ d ih =>
          obtain ⟨q'⟩ := ih; rcases d with ⟨d, rfl, rfl⟩
          exact ⟨q'.cons (((shrinkSerreGraph Γ).dart (eE d)).cast
            (e.toHom.map_src d) (hom_map_tgt e.toHom d))⟩
    obtain ⟨q'⟩ := hmap p; rw [eV.apply_symm_apply a, eV.apply_symm_apply b] at q'; exact ⟨q'⟩
  have himg : e.toHom.mapV '' ({v₁, v₂} : Set Γ.V) = {eV v₁, eV v₂} := by simp [e]
  rw [segmentalForestCount_congr_iso e {v₁, v₂}, himg, hdet_iso]
  exact segmentalForestCount_pair_eq_det_zero (shrinkSerreGraph Γ) (eV.injective.ne hne) hconn₀

/-- **Proposition 6.1** (`lemma-F2` / Introduction Proposition B): for every finite connected
Serre graph `Γ` and ramified vertex set `R` with `1 ≤ |R| ≤ 2`, the number of segmental spanning
forests `F_t(Γ)` equals `det(M(Γ))`, the determinant of the unramified Laplacian submatrix. -/
theorem segmentalForestCount_eq_det_unramifiedLaplacian (Γ : SerreGraph)
    [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Γ.E] (R : Set Γ.V) [DecidablePred (· ∈ R)]
    (hconn : Γ.Connected) (hR1 : 1 ≤ Nat.card R) (hR2 : Nat.card R ≤ 2) :
    (segmentalForestCount Γ R : ℤ) = (unramifiedLaplacian Γ R).det := by
  rcases (show Nat.card R = 1 ∨ Nat.card R = 2 by omega) with h1 | h2
  · rw [Nat.card_coe_set_eq] at h1; obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
    rw [segmentalForestCount_singleton]
    convert (det_unramifiedLaplacian_singleton_eq_spanningTreeCount Γ v).symm
  · rw [Nat.card_coe_set_eq] at h2; obtain ⟨v₁, v₂, hne, rfl⟩ := Set.ncard_eq_two.mp h2
    convert segmentalForestCount_pair_eq_det_unramifiedLaplacian Γ hne hconn

/-- **Corollary 6.7** (`cor-f2`): for every finite connected Serre graph `Γ` and ramified vertex
set `R` with `1 ≤ |R| ≤ 2`, the segmental spanning forest count equals the cardinality of the
unramified divisor quotient `UnramifiedDivisorQuotient Γ R`. -/
theorem segmentalForestCount_eq_natCard_unramifiedDivisorQuotient (Γ : SerreGraph)
    [Finite Γ.V] [Fintype Γ.E] (R : Set Γ.V) (hconn : Γ.Connected) (hR1 : 1 ≤ Nat.card R)
    (hR2 : Nat.card R ≤ 2) :
    segmentalForestCount Γ R = Nat.card (UnramifiedDivisorQuotient Γ R) := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  have hRne : R.Nonempty :=
    (Set.ncard_pos (Set.toFinite R)).mp (by rw [← Nat.card_coe_set_eq]; omega)
  exact_mod_cast (segmentalForestCount_eq_det_unramifiedLaplacian Γ R hconn hR1 hR2).trans
    (natCard_unramifiedDivisorQuotient_eq_det_unramifiedLaplacian Γ R hconn hRne).symm

end SheetDecompositionAndProp61

end Papers.arxiv_2508_15677
