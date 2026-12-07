module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Sufficiency of the counterfactual account of Lüders' rule to rule out ontological
   models of quantum mechanics", arXiv:2502.15615 (v3), https://arxiv.org/abs/2502.15615v3, DOI:
   https://doi.org/10.1103/65zd-1lys. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15615.SequentialMeasurement

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Observable Compatibility, Non-Disturbance, and Joint Functional Calculus

Formalization of the compatibility theory from Section 4 (`sec:compatibility`) and Appendix B
(`sec:proofs`, Proof of Lemma 1) of Tezzin, Amaral, and Hance (*Phys. Rev. A* 112, 052208,
`arXiv:2502.15615v3`).

## Main declarations

- `Papers.arxiv_2502_15615.Compatible`,
  `Papers.arxiv_2502_15615.PairwiseCompatibleSet`: commutativity of observables and pairwise
  compatibility of sets of observables.
- `Papers.arxiv_2502_15615.rehder_commute_of_sandwich`,
  `Papers.arxiv_2502_15615.compatible_iff_forall_commute_spectralProjVal`: Rehder's projection
  commutation criterion and spectral-projection characterization of compatibility.
- `Papers.arxiv_2502_15615.seqProjProd`,
  `Papers.arxiv_2502_15615.seqProbFin_eq_expectation_prod_of_pairwise_commute`,
  `Papers.arxiv_2502_15615.seqProbFin_comp_equiv_of_pairwise_commute`,
  `Papers.arxiv_2502_15615.seqProbFin_comp_embedding_of_pairwise_commute`: joint Born-rule
  product formula, permutation invariance, and marginalization (non-disturbance) for pairwise
  compatible observables.
- `Papers.arxiv_2502_15615.compatibility_iff`: Bayes-rule symmetry characterization of
  observable compatibility.
- `Papers.arxiv_2502_15615.seqProb_univ_left_of_compatible`,
  `Papers.arxiv_2502_15615.seqJointCondProb_eq_div`,
  `Papers.arxiv_2502_15615.seqCondProb_eq_seqJointCondProb_right`,
  `Papers.arxiv_2502_15615.seqCondProb_eq_seqJointCondProb_left`,
  `Papers.arxiv_2502_15615.seqCondProb_funcCalc`: non-disturbance, joint conditioning, and
  functional-calculus conditioning for compatible observables.
- `Papers.arxiv_2502_15615.jointFuncCalc`, `Papers.arxiv_2502_15615.jointFuncCalc_add`,
  `Papers.arxiv_2502_15615.jointFuncCalc_mul`,
  `Papers.arxiv_2502_15615.expectation_jointFuncCalc`: bivariate functional calculus $g(\hat{A},
  \hat{B})$ for compatible observables.

## Source correspondence

- `main.tex` (`arXiv:2502.15615v3`, Section 4 & Appendix B):
  - Eq. (32) (`eq:standardJoint`, `ll. 288–290`):
    `seqProbFin_eq_expectation_prod_of_pairwise_commute`.
  - Lemma 1 (`lemma:compatibility`, Eq. (33) `eq:bayesLemma`, `ll. 294–298`, `ll. 806–824`):
    `compatibility_iff`, `compatibility_iff_seqProb`, `compatibility_iff_seqProbVal`.
  - Eq. (34) (`eq:nondisturbanceA`, `ll. 302–304`):
    `seqProb_univ_right`, `seqProb_univ_left_of_compatible`.
  - Eqs. (35)–(37) (`eq:jointConditioningFormalLemma`, `eq:compatibleUpdateB`,
    `eq:compatibleUpdateA`, `ll. 308–315`):
    `seqJointCondProb`, `seqJointCondProb_eq_div`, `seqCondProb_eq_seqJointCondProb_right`,
    `seqCondProb_eq_seqJointCondProb_left`.
  - Eq. (38) (`eq:functionConditioning`, `ll. 318–322`):
    `seqCondProb_funcCalc`, `seqCondProb_funcCalc_eq_div`.
  - Bivariate functional calculus (Eq. (91), `ll. 859–862`):
    `jointFuncCalc`, `jointFuncCalc_add`, `jointFuncCalc_mul`, `expectation_jointFuncCalc`.

## Formalization Notes

None for the compatibility theorems in Section 4 and Appendix B.
-/

@[expose] public section

namespace Papers.arxiv_2502_15615

open scoped InnerProductSpace ComplexOrder

section CompatibilityDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two observables $\hat{A}$ and $\hat{B}$ are compatible when they commute:
$\hat{A}\hat{B} = \hat{B}\hat{A}$. -/
def Compatible (A B : Observable H) : Prop :=
  Commute A.1 B.1

@[simp]
lemma compatible_iff (A B : Observable H) : Compatible A B ↔ Commute A.1 B.1 :=
  Iff.rfl

@[symm]
lemma Compatible.symm {A B : Observable H} (h : Compatible A B) : Compatible B A :=
  Commute.symm h

@[refl]
lemma Compatible.refl (A : Observable H) : Compatible A A :=
  Commute.refl A.1

lemma Compatible.eq {A B : Observable H} (h : Compatible A B) : A.1 * B.1 = B.1 * A.1 :=
  Commute.eq h

lemma Compatible.isSelfAdjoint_mul {A B : Observable H} (h : Compatible A B) :
    IsSelfAdjoint (A.1 * B.1) := by
  rw [IsSelfAdjoint, star_mul, A.isSelfAdjoint.star_eq, B.isSelfAdjoint.star_eq, h.eq]

/-- A set $\mathcal{O}_S$ of observables is pairwise compatible when every pair of observables in
$\mathcal{O}_S$ commutes. -/
def PairwiseCompatibleSet (O_S : Set (Observable H)) : Prop :=
  O_S.Pairwise Compatible

@[simp]
lemma pairwiseCompatibleSet_iff (O_S : Set (Observable H)) :
    PairwiseCompatibleSet O_S ↔ ∀ A ∈ O_S, ∀ B ∈ O_S, Compatible A B := by
  constructor
  · intro h A hA B hB
    rcases eq_or_ne A B with rfl | hne
    · exact Compatible.refl A
    · exact h hA hB hne
  · intro h A hA B hB _
    exact h A hA B hB

end CompatibilityDefs

section RehderCommutation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Rehder's commutation lemma: if two orthogonal projections $P$ and $Q$ satisfy $PQP = QPQ$,
then $P$ and $Q$ commute. -/
theorem rehder_commute_of_sandwich {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (heq : P * Q * P = Q * P * Q) :
    Commute P Q := by
  let X : H →L[ℂ] H := P * Q - P * Q * P
  have hstarX : star X = Q * P - P * Q * P := by
    simp only [X, star_sub, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq,
      mul_assoc]
  have hXstarX : X * star X = 0 := by
    have ht1 : (P * Q) * (Q * P) = P * Q * P := by
      calc
        (P * Q) * (Q * P) = P * (Q * Q) * P := by simp only [mul_assoc]
        _ = P * Q * P := by rw [hQ.isIdempotentElem.eq]
    have ht2 : (P * Q) * (P * Q * P) = P * Q * P := by
      calc
        (P * Q) * (P * Q * P) = P * (Q * P * Q) * P := by simp only [mul_assoc]
        _ = P * (P * Q * P) * P := by rw [← heq]
        _ = (P * P) * Q * (P * P) := by simp only [mul_assoc]
        _ = P * Q * P := by rw [hP.isIdempotentElem.eq]
    have ht3 : (P * Q * P) * (Q * P) = P * Q * P := by
      calc
        (P * Q * P) * (Q * P) = P * (Q * P * Q) * P := by simp only [mul_assoc]
        _ = P * (P * Q * P) * P := by rw [← heq]
        _ = (P * P) * Q * (P * P) := by simp only [mul_assoc]
        _ = P * Q * P := by rw [hP.isIdempotentElem.eq]
    have ht4 : (P * Q * P) * (P * Q * P) = P * Q * P := by
      calc
        (P * Q * P) * (P * Q * P) = P * Q * (P * P) * Q * P := by simp only [mul_assoc]
        _ = (P * Q * P) * (Q * P) := by rw [hP.isIdempotentElem.eq]; simp only [mul_assoc]
        _ = P * Q * P := ht3
    rw [hstarX]
    calc
      (P * Q - P * Q * P) * (Q * P - P * Q * P)
          = (P * Q) * (Q * P) - (P * Q) * (P * Q * P) - (P * Q * P) * (Q * P) +
              (P * Q * P) * (P * Q * P) := by
            simp only [sub_mul, mul_sub]
            abel
      _ = P * Q * P - P * Q * P - P * Q * P + P * Q * P := by rw [ht1, ht2, ht3, ht4]
      _ = 0 := by abel
  have hstarX0 : star X = 0 := by
    ext v
    have hnorm : ⟪(star X) v, (star X) v⟫_ℂ = 0 := by
      calc
        ⟪(star X) v, (star X) v⟫_ℂ
            = ⟪v, (ContinuousLinearMap.adjoint (star X)) ((star X) v)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪v, (X * star X) v⟫_ℂ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, star_star]; rfl
        _ = 0 := by simp [hXstarX]
    exact inner_self_eq_zero.mp hnorm
  have hX0 : X = 0 := by
    simpa using congrArg star hstarX0
  have hPQ : P * Q = P * Q * P := sub_eq_zero.mp hX0
  have hQP : Q * P = P * Q * P := by
    have hs := congrArg star hPQ
    simpa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq, mul_assoc] using hs
  exact hPQ.trans hQP.symm

end RehderCommutation

section SpectralCommutation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Compatible observables have commuting spectral projections for all measurable spectral sets. -/
lemma commute_spectralProj_of_commute {A B : Observable H} (hAB : Compatible A B)
    (Δ : Set (Spectrum A)) (Γ' : Set (Spectrum B)) :
    Commute (spectralProj A Δ) (spectralProj B Γ') := by
  have hAB_lin : Commute (B.1 : H →ₗ[ℂ] H) (A.1 : H →ₗ[ℂ] H) := by
    rw [commute_iff_eq, ← ContinuousLinearMap.toLinearMap_mul,
      ← ContinuousLinearMap.toLinearMap_mul, hAB.symm.eq]
  have hPA : Commute (B.1 : H →ₗ[ℂ] H) (spectralProj A Δ : H →ₗ[ℂ] H) := by
    rw [spectralProj_toLinearMap_eq_cfc]
    exact A.isSymmetric.commute_cfc hAB_lin _
  have hPQ : Commute (spectralProj A Δ : H →ₗ[ℂ] H) (spectralProj B Γ' : H →ₗ[ℂ] H) := by
    rw [spectralProj_toLinearMap_eq_cfc B Γ']
    exact B.isSymmetric.commute_cfc hPA.symm _
  exact ContinuousLinearMap.coe_injective hPQ.eq

/-- Compatible observables have commuting single-eigenvalue spectral projections. -/
lemma commute_spectralProjVal_of_commute {A B : Observable H} (hAB : Compatible A B)
    (α : Spectrum A) (β : Spectrum B) :
    Commute (spectralProjVal A α) (spectralProjVal B β) := by
  simpa [spectralProj_singleton] using commute_spectralProj_of_commute hAB {α} {β}

/-- Two observables are compatible if and only if all of their single-eigenvalue spectral
projections commute. -/
theorem compatible_iff_forall_commute_spectralProjVal (A B : Observable H) :
    Compatible A B ↔ ∀ (α : Spectrum A) (β : Spectrum B),
      Commute (spectralProjVal A α) (spectralProjVal B β) := by
  constructor
  · intro hAB α β
    exact commute_spectralProjVal_of_commute hAB α β
  · intro hcomm
    rw [compatible_iff, commute_iff_eq]
    conv_lhs => rw [spectral_decomposition A, spectral_decomposition B, Finset.sum_mul]
    conv_rhs => rw [spectral_decomposition A, spectral_decomposition B, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_comm (α.val : ℂ) (β.val : ℂ), (hcomm α β).eq]

end SpectralCommutation

section TracePinchingAndProducts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Cyclicity trace identity: if $P$ commutes with every single-eigenvalue projection of $\hat{A}$,
then $\mathrm{tr}(L_{[\hat{A} \in \Delta]}(T) P) = \mathrm{tr}(T (\hat{\Pi}(\hat{A} \in \Delta)
P))$. -/
lemma trace_ludersOp_mul_of_commute (T P : H →L[ℂ] H) (A : Observable H) (Δ : Set (Spectrum A))
    (hcomm : ∀ α : Spectrum A, Commute (spectralProjVal A α) P) :
    LinearMap.trace ℂ H ((ludersOp A Δ T : H →ₗ[ℂ] H) * (P : H →ₗ[ℂ] H)) =
      LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) * ((spectralProj A Δ * P : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  classical
  rw [re_trace_ludersOp_mul, spectralProj_def, Finset.sum_mul, ContinuousLinearMap.toLinearMap_sum,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ
  · simp only [Set.indicator_of_mem hα]
    have hsand : spectralProjVal A α * P * spectralProjVal A α = spectralProjVal A α * P := by
      calc
        spectralProjVal A α * P * spectralProjVal A α
            = spectralProjVal A α * (P * spectralProjVal A α) := by rw [mul_assoc]
        _ = spectralProjVal A α * (spectralProjVal A α * P) := by rw [(hcomm α).eq]
        _ = (spectralProjVal A α * spectralProjVal A α) * P := by rw [mul_assoc]
        _ = spectralProjVal A α * P := by rw [(spectralProjVal_isIdempotentElem A α).eq]
    rw [hsand]
  · simp [hα]

/-- Ordered product $\prod_{i=0}^{m-1} \hat{\Pi}(\hat{A}_i \in \Delta_i)$ of spectral projections
along a finite sequence of observables. -/
noncomputable def seqProjProd : ∀ {m : ℕ} (A : Fin m → Observable H)
    (_Δ : ∀ i : Fin m, Set (Spectrum (A i))), H →L[ℂ] H
  | 0, _, _ => 1
  | _ + 1, A, Δ =>
      spectralProj (A 0) (Δ 0) * seqProjProd (fun i ↦ A i.succ) (fun i ↦ Δ i.succ)

@[simp]
lemma seqProjProd_zero (A : Fin 0 → Observable H) (Δ : ∀ i, Set (Spectrum (A i))) :
    seqProjProd A Δ = 1 :=
  rfl

lemma seqProjProd_succ_head {m : ℕ} (A : Fin (m + 1) → Observable H)
    (Δ : ∀ i, Set (Spectrum (A i))) :
    seqProjProd A Δ =
      spectralProj (A 0) (Δ 0) * seqProjProd (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) :=
  rfl

lemma commute_seqProjProd {m : ℕ} (A : Fin m → Observable H) (Δ : ∀ i, Set (Spectrum (A i)))
    {P : H →L[ℂ] H} (hP : ∀ i, Commute (spectralProj (A i) (Δ i)) P) :
    Commute (seqProjProd A Δ) P := by
  induction m with
  | zero => exact Commute.one_left P
  | succ m ih =>
    rw [seqProjProd_succ_head]
    exact (hP 0).mul_left (ih (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) fun i ↦ hP i.succ)

lemma seqProjProd_isStarProjection {m : ℕ} (A : Fin m → Observable H)
    (hA : Pairwise (fun i j ↦ Compatible (A i) (A j))) (Δ : ∀ i, Set (Spectrum (A i))) :
    IsStarProjection (seqProjProd A Δ) := by
  induction m with
  | zero =>
    rw [seqProjProd_zero]
    exact @IsStarProjection.one (H →L[ℂ] H) _ _
  | succ m ih =>
    rw [seqProjProd_succ_head]
    have hih : IsStarProjection (seqProjProd (fun i ↦ A i.succ) (fun i ↦ Δ i.succ)) :=
      ih (fun i ↦ A i.succ) (fun i j hij ↦ hA (Fin.succ_injective _ |>.ne hij))
        (fun i ↦ Δ i.succ)
    have hcomm : Commute (spectralProj (A 0) (Δ 0))
        (seqProjProd (fun i ↦ A i.succ) (fun i ↦ Δ i.succ)) := by
      refine (commute_seqProjProd (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) fun i ↦ ?_).symm
      exact (commute_spectralProj_of_commute (hA (Fin.succ_ne_zero i).symm) _ _).symm
    exact (spectralProj_isStarProjection (A 0) (Δ 0)).mul hih hcomm

lemma seqProjProd_isSelfAdjoint {m : ℕ} (A : Fin m → Observable H)
    (hA : Pairwise (fun i j ↦ Compatible (A i) (A j))) (Δ : ∀ i, Set (Spectrum (A i))) :
    IsSelfAdjoint (seqProjProd A Δ) :=
  (seqProjProd_isStarProjection A hA Δ).isSelfAdjoint

private lemma succAbove_succ_succ {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    j.succ.succAbove i.succ = (j.succAbove i).succ := by
  by_cases h : i.castSucc < j
  · have h' : i.succ.castSucc < j.succ := by
      simpa [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] using h
    rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
    exact Fin.ext (by simp)
  · have h' : j.succ ≤ i.succ.castSucc := by
      simpa [Fin.le_def, Fin.val_castSucc, Fin.val_succ] using not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]

private lemma seqProjProd_comp_congr {m n : ℕ} {A : Fin n → Observable H}
    {Δ : ∀ i, Set (Spectrum (A i))} {f g : Fin m → Fin n} (h : f = g) :
    seqProjProd (fun i ↦ A (f i)) (fun i ↦ Δ (f i)) =
      seqProjProd (fun i ↦ A (g i)) (fun i ↦ Δ (g i)) := by
  subst h
  rfl

private lemma spectralProj_index_congr {n : ℕ} {A : Fin n → Observable H}
    {Δ : ∀ i, Set (Spectrum (A i))} {i j : Fin n} (h : i = j) :
    spectralProj (A i) (Δ i) = spectralProj (A j) (Δ j) := by
  subst h
  rfl

private lemma seqProjProd_eq_mul_succAbove_aux :
    ∀ {m : ℕ} (A : Fin (m + 1) → Observable H),
      Pairwise (fun i j ↦ Compatible (A i) (A j)) →
      ∀ (Δ : ∀ i, Set (Spectrum (A i))) (k : Fin (m + 1)),
        seqProjProd A Δ =
          spectralProj (A k) (Δ k) *
            seqProjProd (fun i : Fin m ↦ A (k.succAbove i)) (fun i ↦ Δ (k.succAbove i))
  | 0, A, _, Δ, k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    rfl
  | m + 1, A, hA, Δ, k => by
    refine Fin.cases ?_ ?_ k
    · have hfn : (fun i : Fin (m + 1) ↦ (0 : Fin (m + 2)).succAbove i) = Fin.succ := by
        funext i; exact Fin.succAbove_zero_apply i
      rw [seqProjProd_comp_congr hfn]
      rfl
    · intro j
      rw [seqProjProd_succ_head]
      have hih := seqProjProd_eq_mul_succAbove_aux (fun i ↦ A i.succ)
        (fun i₁ i₂ hne ↦ hA (Fin.succ_injective _ |>.ne hne)) (fun i ↦ Δ i.succ) j
      rw [hih]
      have h0 : j.succ.succAbove 0 = 0 :=
        Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)
      have hsucc : (fun i : Fin m ↦ j.succ.succAbove i.succ) =
          fun i ↦ (j.succAbove i).succ := funext fun i ↦ succAbove_succ_succ j i
      rw [seqProjProd_succ_head (fun i : Fin (m + 1) ↦ A (j.succ.succAbove i))
        (fun i ↦ Δ (j.succ.succAbove i)), spectralProj_index_congr h0,
        seqProjProd_comp_congr hsucc]
      have hcomm : Commute (spectralProj (A 0) (Δ 0)) (spectralProj (A j.succ) (Δ j.succ)) :=
        commute_spectralProj_of_commute (hA (Fin.succ_ne_zero j).symm) _ _
      rw [← mul_assoc, hcomm.eq, mul_assoc]

/-- Factoring any coordinate $k$ out of `seqProjProd` when observables pairwise commute. -/
lemma seqProjProd_eq_mul_succAbove {m : ℕ} (A : Fin (m + 1) → Observable H)
    (hA : Pairwise (fun i j ↦ Compatible (A i) (A j))) (Δ : ∀ i, Set (Spectrum (A i)))
    (k : Fin (m + 1)) :
    seqProjProd A Δ =
      spectralProj (A k) (Δ k) *
        seqProjProd (fun i : Fin m ↦ A (k.succAbove i)) (fun i ↦ Δ (k.succAbove i)) :=
  seqProjProd_eq_mul_succAbove_aux A hA Δ k

private lemma seqProjProd_comp_equiv_aux :
    ∀ {m : ℕ} (A : Fin m → Observable H),
      Pairwise (fun i j ↦ Compatible (A i) (A j)) →
      ∀ (Δ : ∀ i, Set (Spectrum (A i))) (e : Fin m ≃ Fin m),
        seqProjProd (fun i ↦ A (e i)) (fun i ↦ Δ (e i)) = seqProjProd A Δ
  | 0, _, _, _, _ => rfl
  | m + 1, A, hA, Δ, e => by
    let k : Fin (m + 1) := e 0
    have hne : ∀ i : Fin m, e i.succ ≠ k :=
      fun i h ↦ Fin.succ_ne_zero i (e.injective h)
    let f : Fin m → Fin m := fun i ↦ (finSuccAboveEquiv k).symm ⟨e i.succ, hne i⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      have hsub := congrArg (finSuccAboveEquiv k) h
      simp only [f, Equiv.apply_symm_apply, Subtype.mk.injEq] at hsub
      exact Fin.succ_injective _ (e.injective hsub)
    let e' : Fin m ≃ Fin m :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hsucc_eq : (fun i : Fin m ↦ e i.succ) = fun i ↦ k.succAbove (e' i) := by
      funext i
      have hap : finSuccAboveEquiv k (e' i) = ⟨e i.succ, hne i⟩ :=
        (finSuccAboveEquiv k).apply_symm_apply _
      simpa [finSuccAboveEquiv_apply] using (congrArg Subtype.val hap).symm
    have hA_sub : Pairwise (fun i j ↦ Compatible (A (k.succAbove i)) (A (k.succAbove j))) :=
      fun i j hij ↦ hA (Fin.succAbove_right_injective.ne hij)
    have hih := seqProjProd_comp_equiv_aux (fun i ↦ A (k.succAbove i)) hA_sub
      (fun i ↦ Δ (k.succAbove i)) e'
    rw [seqProjProd_succ_head, seqProjProd_comp_congr hsucc_eq, hih,
      ← seqProjProd_eq_mul_succAbove A hA Δ k]

/-- Permutation invariance of `seqProjProd` for pairwise compatible observables. -/
lemma seqProjProd_comp_equiv {m : ℕ} (A : Fin m → Observable H)
    (hA : Pairwise (fun i j ↦ Compatible (A i) (A j))) (Δ : ∀ i, Set (Spectrum (A i)))
    (e : Fin m ≃ Fin m) :
    seqProjProd (fun i ↦ A (e i)) (fun i ↦ Δ (e i)) = seqProjProd A Δ :=
  seqProjProd_comp_equiv_aux A hA Δ e

private lemma seqProjProd_comp_embedding_aux :
    ∀ {n m : ℕ} (A : Fin n → Observable H),
      Pairwise (fun i j ↦ Compatible (A i) (A j)) →
      ∀ (Δ : ∀ i, Set (Spectrum (A i))) (f : Fin m ↪ Fin n),
        (∀ i : Fin n, i ∉ Set.range f → Δ i = Set.univ) →
        seqProjProd (fun j ↦ A (f j)) (fun j ↦ Δ (f j)) = seqProjProd A Δ
  | 0, m, A, hA, Δ, f, _ => by
    have hm : m = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using Fintype.card_le_of_injective f f.injective)
    subst hm
    rfl
  | n + 1, m, A, hA, Δ, f, hU => by
    by_cases hmn : m = n + 1
    · subst hmn
      let e : Fin (n + 1) ≃ Fin (n + 1) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
      exact seqProjProd_comp_equiv A hA Δ e
    · have hsub : (Finset.univ.image f : Finset (Fin (n + 1))) ≠ Finset.univ := by
        intro heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin] at hc
        exact hmn hc
      obtain ⟨k, _, hk⟩ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mp
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hsub⟩)
      have hk_range : k ∉ Set.range f := by
        rintro ⟨j, rfl⟩
        exact hk (Finset.mem_image_of_mem f (Finset.mem_univ j))
      have hΔk : Δ k = Set.univ := hU k hk_range
      have hne : ∀ j : Fin m, f j ≠ k := fun j hj ↦ hk_range ⟨j, hj⟩
      let f' : Fin m ↪ Fin n :=
        { toFun := fun j ↦ (finSuccAboveEquiv k).symm ⟨f j, hne j⟩
          inj' := fun j₁ j₂ h ↦ by
            have hsub' := congrArg (finSuccAboveEquiv k) h
            simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at hsub'
            exact f.injective hsub' }
      have hf_eq : (fun j : Fin m ↦ f j) = fun j ↦ k.succAbove (f' j) := by
        funext j
        have hap : finSuccAboveEquiv k (f' j) = ⟨f j, hne j⟩ :=
          (finSuccAboveEquiv k).apply_symm_apply _
        simpa [finSuccAboveEquiv_apply] using (congrArg Subtype.val hap).symm
      have hU' : ∀ i : Fin n, i ∉ Set.range f' → Δ (k.succAbove i) = Set.univ := by
        intro i hi
        refine hU (k.succAbove i) ?_
        rintro ⟨j, hj⟩
        apply hi
        refine ⟨j, ?_⟩
        apply Fin.succAbove_right_injective (p := k)
        have hap : finSuccAboveEquiv k (f' j) = ⟨f j, hne j⟩ :=
          (finSuccAboveEquiv k).apply_symm_apply _
        exact (congrArg Subtype.val hap).trans hj
      have hA_sub : Pairwise (fun i j ↦ Compatible (A (k.succAbove i)) (A (k.succAbove j))) :=
        fun i j hij ↦ hA (Fin.succAbove_right_injective.ne hij)
      have hih := seqProjProd_comp_embedding_aux (fun i ↦ A (k.succAbove i)) hA_sub
        (fun i ↦ Δ (k.succAbove i)) f' hU'
      rw [seqProjProd_comp_congr hf_eq, hih, seqProjProd_eq_mul_succAbove A hA Δ k, hΔk,
        spectralProj_univ, one_mul]

/-- Marginalization invariance of `seqProjProd`: dropping indices assigned `Set.univ` preserves
`seqProjProd` when observables pairwise commute. -/
lemma seqProjProd_comp_embedding {n m : ℕ} (A : Fin n → Observable H)
    (hA : Pairwise (fun i j ↦ Compatible (A i) (A j))) (Δ : ∀ i, Set (Spectrum (A i)))
    (f : Fin m ↪ Fin n) (hU : ∀ i : Fin n, i ∉ Set.range f → Δ i = Set.univ) :
    seqProjProd (fun j ↦ A (f j)) (fun j ↦ Δ (f j)) = seqProjProd A Δ :=
  seqProjProd_comp_embedding_aux A hA Δ f hU

private lemma trace_seqLudersOp_mul_of_commute_aux :
    ∀ {m : ℕ} (A : Fin m → Observable H),
      Pairwise (fun i j ↦ Compatible (A i) (A j)) →
      ∀ (Δ : ∀ i, Set (Spectrum (A i))) (T P : H →L[ℂ] H),
        (∀ i α, Commute (spectralProjVal (A i) α) P) →
        LinearMap.trace ℂ H ((seqLudersOp A Δ T : H →ₗ[ℂ] H) * (P : H →ₗ[ℂ] H)) =
          LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) * ((seqProjProd A Δ * P : H →L[ℂ] H) : H →ₗ[ℂ] H))
  | 0, _, _, _, T, P, _ => by simp
  | m + 1, A, hA, Δ, T, P, hcomm => by
    rw [seqLudersOp_succ_head, seqProjProd_succ_head, mul_assoc]
    have hih := trace_seqLudersOp_mul_of_commute_aux (fun i ↦ A i.succ)
      (fun i j hij ↦ hA (Fin.succ_injective _ |>.ne hij)) (fun i ↦ Δ i.succ)
      (ludersOp (A 0) (Δ 0) T) P (fun i α ↦ hcomm i.succ α)
    rw [hih]
    refine trace_ludersOp_mul_of_commute T _ (A 0) (Δ 0) fun α ↦ ?_
    refine Commute.mul_right ?_ (hcomm 0 α)
    refine (commute_seqProjProd (fun i ↦ A i.succ) (fun i ↦ Δ i.succ) fun i ↦ ?_).symm
    simpa [spectralProj_singleton] using
      (commute_spectralProj_of_commute (hA (Fin.succ_ne_zero i).symm) {α} (Δ i.succ)).symm

/-- Standard joint expectation formula: if $\hat{A}_0, \dots, \hat{A}_{m-1}$ are pairwise
compatible, then
$P_{\hat{\rho}}[\hat{A}_0 \in \Delta_0, \dots, \hat{A}_{m-1} \in \Delta_{m-1}] =
\langle \prod_{i=0}^{m-1} \hat{\Pi}(\hat{A}_i \in \Delta_i) \rangle_{\hat{\rho}}$. -/
theorem seqProbFin_eq_expectation_prod_of_pairwise_commute {m : ℕ} (ρ : QuantumState H)
    (A : Fin m → Observable H) (hA : Pairwise (fun i j ↦ Compatible (A i) (A j)))
    (Δ : ∀ i : Fin m, Set (Spectrum (A i))) :
    seqProbFin ρ A Δ = expectation ρ ⟨seqProjProd A Δ, seqProjProd_isSelfAdjoint A hA Δ⟩ := by
  rw [← Complex.ofReal_inj, coe_seqProbFin_eq_trace, coe_expectation, expectationC_def]
  have h := trace_seqLudersOp_mul_of_commute_aux A hA Δ ρ.1 1 fun _ _ ↦ Commute.one_right _
  simpa using h

/-- Permutation invariance of `seqProbFin` for pairwise compatible observables. -/
theorem seqProbFin_comp_equiv_of_pairwise_commute {m : ℕ} (ρ : QuantumState H)
    (A : Fin m → Observable H) (hA : Pairwise (fun i j ↦ Compatible (A i) (A j)))
    (Δ : ∀ i, Set (Spectrum (A i))) (e : Fin m ≃ Fin m) :
    seqProbFin ρ (fun i ↦ A (e i)) (fun i ↦ Δ (e i)) = seqProbFin ρ A Δ := by
  have hAe : Pairwise (fun i j ↦ Compatible (A (e i)) (A (e j))) :=
    fun i j hij ↦ hA (e.injective.ne hij)
  rw [seqProbFin_eq_expectation_prod_of_pairwise_commute ρ _ hAe,
    seqProbFin_eq_expectation_prod_of_pairwise_commute ρ A hA]
  simp only [expectation_def, seqProjProd_comp_equiv A hA Δ e]

/-- Marginalization (general non-disturbance) of `seqProbFin` along any coordinate embedding for
pairwise compatible observables. -/
theorem seqProbFin_comp_embedding_of_pairwise_commute {n m : ℕ} (ρ : QuantumState H)
    (A : Fin n → Observable H) (hA : Pairwise (fun i j ↦ Compatible (A i) (A j)))
    (Δ : ∀ i, Set (Spectrum (A i))) (f : Fin m ↪ Fin n)
    (hU : ∀ i : Fin n, i ∉ Set.range f → Δ i = Set.univ) :
    seqProbFin ρ (fun j ↦ A (f j)) (fun j ↦ Δ (f j)) = seqProbFin ρ A Δ := by
  have hAf : Pairwise (fun i j ↦ Compatible (A (f i)) (A (f j))) :=
    fun i j hij ↦ hA (f.injective.ne hij)
  rw [seqProbFin_eq_expectation_prod_of_pairwise_commute ρ _ hAf,
    seqProbFin_eq_expectation_prod_of_pairwise_commute ρ A hA]
  simp only [expectation_def, seqProjProd_comp_embedding A hA Δ f hU]

end TracePinchingAndProducts

section CompatibilityLemmaAndConsequences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- For compatible observables $\hat{A}$ and $\hat{B}$, the bivariate sequential probability equals
the product projection expectation
$\langle \hat{\Pi}(\hat{A}\in\Delta)\hat{\Pi}(\hat{B}\in\Gamma') \rangle_{\hat{\rho}}$. -/
lemma seqProb_eq_expectation_mul_of_compatible (ρ : QuantumState H) (A B : Observable H)
    (hAB : Compatible A B) (Δ : Set (Spectrum A)) (Γ' : Set (Spectrum B)) :
    seqProb ρ A Δ B Γ' =
      (expectationC ρ (spectralProj A Δ * spectralProj B Γ')).re := by
  have hpair : Pairwise (fun i j ↦ Compatible (twoObs A B i) (twoObs A B j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hAB
    · exact hAB.symm
    · exact absurd rfl hij
  rw [← seqProbFin_two, seqProbFin_eq_expectation_prod_of_pairwise_commute ρ _ hpair]
  have hprod : seqProjProd (twoObs A B) (twoSets Δ Γ') =
      spectralProj A Δ * spectralProj B Γ' := by
    change spectralProj A Δ * (spectralProj B Γ' * 1) = _
    rw [mul_one]
  simp [expectation_def, hprod]

/-- Sequential-probability symmetry characterization of compatibility: two observables $\hat{A}$
and $\hat{B}$ are compatible if and only if
$P_{\hat{\rho}}[\hat{A} \in \Delta, \hat{B} \in \Gamma'] =
P_{\hat{\rho}}[\hat{B} \in \Gamma', \hat{A} \in \Delta]$ for all $\hat{\rho}, \Delta, \Gamma'$. -/
theorem compatibility_iff_seqProb (A B : Observable H) :
    Compatible A B ↔ ∀ (ρ : QuantumState H) (Δ : Set (Spectrum A)) (Γ' : Set (Spectrum B)),
      seqProb ρ A Δ B Γ' = seqProb ρ B Γ' A Δ := by
  constructor
  · intro hAB ρ Δ Γ'
    rw [seqProb_eq_expectation_mul_of_compatible ρ A B hAB Δ Γ',
      seqProb_eq_expectation_mul_of_compatible ρ B A hAB.symm Γ' Δ,
      (commute_spectralProj_of_commute hAB Δ Γ').eq]
  · intro h
    rw [compatible_iff_forall_commute_spectralProjVal]
    intro α β
    have heq : ∀ ρ : QuantumState H,
        expectationC ρ (spectralProjVal A α * spectralProjVal B β * spectralProjVal A α) =
          expectationC ρ (spectralProjVal B β * spectralProjVal A α * spectralProjVal B β) := by
      intro ρ
      have hr := h ρ {α} {β}
      rw [seqProb_singleton, seqProb_singleton] at hr
      rw [← seqProbVal_eq_expectation, ← seqProbVal_eq_expectation, hr]
    have hop := clm_eq_of_forall_expectationC heq
    exact rehder_commute_of_sandwich (spectralProjVal_isStarProjection A α)
      (spectralProjVal_isStarProjection B β) hop

/-- Bayes-rule conditional-probability characterization of compatibility: two observables $\hat{A}$
and $\hat{B}$ are compatible if and only if
$P_{\hat{\rho}}[\hat{A} \in \Delta] P_{\hat{\rho}}[\hat{B} \in \Gamma' \mid \hat{A} \in \Delta] =
P_{\hat{\rho}}[\hat{B} \in \Gamma'] P_{\hat{\rho}}[\hat{A} \in \Delta \mid \hat{B} \in \Gamma']$
for every state $\hat{\rho}$ and sets $\Delta \subseteq \sigma(\hat{A})$,
$\Gamma' \subseteq \sigma(\hat{B})$. -/
theorem compatibility_iff (A B : Observable H) :
    Compatible A B ↔ ∀ (ρ : QuantumState H) (Δ : Set (Spectrum A)) (Γ' : Set (Spectrum B)),
      prob ρ A Δ * seqCondProb ρ A Δ B Γ' = prob ρ B Γ' * seqCondProb ρ B Γ' A Δ := by
  simpa only [← seqProb_eq_mul_seqCondProb] using compatibility_iff_seqProb A B

/-- Pointwise compatibility characterization: compatibility holds iff single-outcome sequential
probabilities $P_{\hat{\rho}}[\hat{A}=\alpha, \hat{B}=\beta]$ are symmetric for all
$\hat{\rho}, \alpha, \beta$. -/
theorem compatibility_iff_seqProbVal (A B : Observable H) :
    Compatible A B ↔ ∀ (ρ : QuantumState H) (α : Spectrum A) (β : Spectrum B),
      seqProbVal ρ A α B β = seqProbVal ρ B β A α := by
  constructor
  · intro hAB ρ α β
    have h := (compatibility_iff_seqProb A B).mp hAB ρ {α} {β}
    simpa [seqProb_singleton] using h
  · intro h
    classical
    rw [compatibility_iff_seqProb]
    intro ρ Δ Γ'
    rw [seqProb_eq_sum, seqProb_eq_sum]
    have hrewrite : ∀ (X Y : Observable H) (SX : Set (Spectrum X)) (SY : Set (Spectrum Y))
        (f : Spectrum X → Spectrum Y → ℝ),
        (∑ x : Spectrum X, SX.indicator (fun x ↦ ∑ y : Spectrum Y, SY.indicator (f x) y) x) =
          ∑ x : Spectrum X, ∑ y : Spectrum Y, if x ∈ SX ∧ y ∈ SY then f x y else 0 := by
      intro X Y SX SY f
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ SX
      · rw [Set.indicator_of_mem hx]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ SY <;> simp [hx, hy]
      · rw [Set.indicator_of_notMem hx]
        symm
        exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    rw [hrewrite, hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : α ∈ Δ <;> by_cases hβ : β ∈ Γ' <;> simp [hα, hβ, h ρ α β]

/-- Marginalizing over the second measurement in a sequence always recovers the first observable's
distribution: $P_{\hat{\rho}}[\hat{A} \in \Delta, \hat{B} \in \sigma(\hat{B})] =
P_{\hat{\rho}}[\hat{A} \in \Delta]$. -/
lemma seqProb_univ_right (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) :
    seqProb ρ A Δ B Set.univ = prob ρ A Δ := by
  rw [seqProb_eq_mul_seqCondProb]
  by_cases h : 0 < prob ρ A Δ
  · rw [seqCondProb_of_pos ρ A Δ B Set.univ h, prob_univ, mul_one]
  · have hz : prob ρ A Δ = 0 := le_antisymm (not_lt.mp h) (prob_nonneg _ _ _)
    rw [hz, zero_mul]

/-- Non-disturbance: for compatible observables $\hat{A}$ and $\hat{B}$, marginalizing over the
first observable recovers the second observable's distribution:
$P_{\hat{\rho}}[\hat{A} \in \sigma(\hat{A}), \hat{B} \in \Gamma'] = P_{\hat{\rho}}[\hat{B} \in
\Gamma']$. -/
theorem seqProb_univ_left_of_compatible (ρ : QuantumState H) (A B : Observable H)
    (hAB : Compatible A B) (Γ' : Set (Spectrum B)) :
    seqProb ρ A Set.univ B Γ' = prob ρ B Γ' := by
  rw [(compatibility_iff_seqProb A B).mp hAB ρ Set.univ Γ', seqProb_univ_right]

/-- Sequential conditional joint distribution
$P_{\hat{\rho}}[\hat{A}\in\Delta', \hat{B}\in\Gamma'' \mid \hat{A}\in\Delta, \hat{B}\in\Gamma']$
given sequential conditioning on $(\hat{A} \in \Delta, \hat{B} \in \Gamma')$, totalized to `0` when
$P_{\hat{\rho}}[\hat{A}\in\Delta, \hat{B}\in\Gamma'] = 0$. -/
noncomputable def seqJointCondProb (ρ : QuantumState H) (A : Observable H)
    (Δ : Set (Spectrum A)) (B : Observable H) (Γ' : Set (Spectrum B))
    (Δ' : Set (Spectrum A)) (Γ'' : Set (Spectrum B)) : ℝ :=
  if h : 0 < seqProb ρ A Δ B Γ' then
    seqProb (seqLudersUpdate ρ (twoObs A B) (twoSets Δ Γ') (by rwa [seqProbFin_two])) A Δ' B Γ''
  else 0

lemma seqJointCondProb_def (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (B : Observable H) (Γ' : Set (Spectrum B)) (Δ' : Set (Spectrum A))
    (Γ'' : Set (Spectrum B)) :
    seqJointCondProb ρ A Δ B Γ' Δ' Γ'' =
      if h : 0 < seqProb ρ A Δ B Γ' then
        seqProb (seqLudersUpdate ρ (twoObs A B) (twoSets Δ Γ') (by rwa [seqProbFin_two]))
          A Δ' B Γ''
      else 0 :=
  rfl

/-- Joint distribution conditioning formula: for compatible observables $\hat{A}, \hat{B}$ with
$P_{\hat{\rho}}[\hat{A}\in\Delta, \hat{B}\in\Gamma'] > 0$,
$P_{\hat{\rho}}[\hat{A}\in\Delta', \hat{B}\in\Gamma'' \mid \hat{A}\in\Delta, \hat{B}\in\Gamma']
= P_{\hat{\rho}}[\hat{A}\in\Delta'\cap\Delta, \hat{B}\in\Gamma''\cap\Gamma'] /
P_{\hat{\rho}}[\hat{A}\in\Delta, \hat{B}\in\Gamma']$. -/
theorem seqJointCondProb_eq_div (ρ : QuantumState H) (A B : Observable H)
    (hAB : Compatible A B) (Δ Δ' : Set (Spectrum A)) (Γ' Γ'' : Set (Spectrum B))
    (hpos : 0 < seqProb ρ A Δ B Γ') :
    seqJointCondProb ρ A Δ B Γ' Δ' Γ'' =
      seqProb ρ A (Δ' ∩ Δ) B (Γ'' ∩ Γ') / seqProb ρ A Δ B Γ' := by
  have hpos' : 0 < seqProbFin ρ (twoObs A B) (twoSets Δ Γ') := by rwa [seqProbFin_two]
  rw [seqJointCondProb_def, dite_eq_left hpos]
  apply eq_div_of_mul_eq hpos.ne'
  rw [← Complex.ofReal_inj, Complex.ofReal_mul]
  let ρ' := seqLudersUpdate ρ (twoObs A B) (twoSets Δ Γ') hpos'
  have h1 : (seqProb ρ' A Δ' B Γ'' : ℂ) =
      expectationC ρ' (spectralProj A Δ' * spectralProj B Γ'') := by
    have hsa : IsSelfAdjoint (spectralProj A Δ' * spectralProj B Γ'') := by
      rw [IsSelfAdjoint, star_mul, (spectralProj_isSelfAdjoint A Δ').star_eq,
        (spectralProj_isSelfAdjoint B Γ'').star_eq,
        (commute_spectralProj_of_commute hAB Δ' Γ'').eq]
    rw [seqProb_eq_expectation_mul_of_compatible ρ' A B hAB Δ' Γ'']
    exact coe_expectation ρ' ⟨spectralProj A Δ' * spectralProj B Γ'', hsa⟩
  rw [h1, expectationC_def, coe_seqLudersUpdate, ContinuousLinearMap.toLinearMap_smul,
    smul_mul_assoc, map_smul, smul_eq_mul, mul_comm _ (seqProb ρ A Δ B Γ' : ℂ), ← mul_assoc,
    seqProbFin_two, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
    Complex.ofReal_one, one_mul]
  have hpair : Pairwise (fun i j ↦ Compatible (twoObs A B i) (twoObs A B j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hAB
    · exact hAB.symm
    · exact absurd rfl hij
  have hcommP : ∀ (i : Fin 2) (α : Spectrum (twoObs A B i)),
      Commute (spectralProjVal (twoObs A B i) α) (spectralProj A Δ' * spectralProj B Γ'') := by
    intro i α
    fin_cases i
    · change Commute (spectralProjVal A α) (spectralProj A Δ' * spectralProj B Γ'')
      refine Commute.mul_right ?_ ?_
      · rw [← spectralProj_singleton A α]
        exact commute_spectralProj_of_commute (Compatible.refl A) {α} Δ'
      · rw [← spectralProj_singleton A α]
        exact commute_spectralProj_of_commute hAB {α} Γ''
    · change Commute (spectralProjVal B α) (spectralProj A Δ' * spectralProj B Γ'')
      refine Commute.mul_right ?_ ?_
      · rw [← spectralProj_singleton B α]
        exact commute_spectralProj_of_commute hAB.symm {α} Δ'
      · rw [← spectralProj_singleton B α]
        exact commute_spectralProj_of_commute (Compatible.refl B) {α} Γ''
  rw [trace_seqLudersOp_mul_of_commute_aux (twoObs A B) hpair (twoSets Δ Γ') ρ.1 _ hcommP]
  have hprod_eq : seqProjProd (twoObs A B) (twoSets Δ Γ') *
      (spectralProj A Δ' * spectralProj B Γ'') =
      spectralProj A (Δ' ∩ Δ) * spectralProj B (Γ'' ∩ Γ') := by
    have hsp : seqProjProd (twoObs A B) (twoSets Δ Γ') =
        spectralProj A Δ * (spectralProj B Γ' * 1) := rfl
    rw [hsp]
    calc
      (spectralProj A Δ * (spectralProj B Γ' * 1)) * (spectralProj A Δ' * spectralProj B Γ'')
          = (spectralProj A Δ * spectralProj A Δ') * (spectralProj B Γ' * spectralProj B Γ'') := by
            rw [mul_one, mul_assoc, ← mul_assoc (spectralProj B Γ') (spectralProj A Δ'),
              (commute_spectralProj_of_commute hAB Δ' Γ').symm.eq, mul_assoc, ← mul_assoc]
      _ = spectralProj A (Δ' ∩ Δ) * spectralProj B (Γ'' ∩ Γ') := by
            rw [← spectralProj_inter, ← spectralProj_inter, Set.inter_comm Δ Δ',
              Set.inter_comm Γ' Γ'']
  rw [hprod_eq]
  have h2 : (seqProb ρ A (Δ' ∩ Δ) B (Γ'' ∩ Γ') : ℂ) =
      expectationC ρ (spectralProj A (Δ' ∩ Δ) * spectralProj B (Γ'' ∩ Γ')) := by
    have hsa : IsSelfAdjoint (spectralProj A (Δ' ∩ Δ) * spectralProj B (Γ'' ∩ Γ')) := by
      rw [IsSelfAdjoint, star_mul, (spectralProj_isSelfAdjoint A _).star_eq,
        (spectralProj_isSelfAdjoint B _).star_eq,
        (commute_spectralProj_of_commute hAB (Δ' ∩ Δ) (Γ'' ∩ Γ')).eq]
    have hre : seqProb ρ A (Δ' ∩ Δ) B (Γ'' ∩ Γ') =
        expectation ρ ⟨spectralProj A (Δ' ∩ Δ) * spectralProj B (Γ'' ∩ Γ'), hsa⟩ :=
      seqProb_eq_expectation_mul_of_compatible ρ A B hAB (Δ' ∩ Δ) (Γ'' ∩ Γ')
    rw [hre]
    exact coe_expectation ρ _
  exact h2.symm

/-- Conditioning $\hat{B}$ on $[\hat{A} \in \Delta]$ for compatible observables agrees with
conditioning their joint distribution:
$P_{\hat{\rho}}[\hat{B} \in \Gamma' \mid \hat{A} \in \Delta] =
P_{\hat{\rho}}[\hat{A} \in \sigma(\hat{A}), \hat{B} \in \Gamma' \mid
\hat{A} \in \Delta, \hat{B} \in \sigma(\hat{B})]$. -/
theorem seqCondProb_eq_seqJointCondProb_right (ρ : QuantumState H) (A B : Observable H)
    (hAB : Compatible A B) (Δ : Set (Spectrum A)) (Γ' : Set (Spectrum B)) :
    seqCondProb ρ A Δ B Γ' =
      seqJointCondProb ρ A Δ B Set.univ Set.univ Γ' := by
  have huniv : seqProb ρ A Δ B Set.univ = prob ρ A Δ := seqProb_univ_right ρ A Δ B
  by_cases hpos : 0 < prob ρ A Δ
  · have hpos' : 0 < seqProb ρ A Δ B Set.univ := by rwa [huniv]
    rw [seqJointCondProb_eq_div ρ A B hAB Δ Set.univ Set.univ Γ' hpos', huniv, Set.univ_inter,
      Set.inter_univ, eq_div_iff hpos.ne', mul_comm, seqProb_eq_mul_seqCondProb]
  · have hz : prob ρ A Δ = 0 := le_antisymm (not_lt.mp hpos) (prob_nonneg _ _ _)
    have hz' : seqProb ρ A Δ B Set.univ = 0 := by rw [huniv, hz]
    rw [seqCondProb_of_eq_zero ρ A Δ B Γ' hz, seqJointCondProb_def, dite_eq_right (by linarith)]

/-- Conditioning $\hat{A}$ on $[\hat{B} \in \Gamma']$ for compatible observables agrees with
conditioning their joint distribution:
$P_{\hat{\rho}}[\hat{A} \in \Delta \mid \hat{B} \in \Gamma'] =
P_{\hat{\rho}}[\hat{A} \in \Delta, \hat{B} \in \sigma(\hat{B}) \mid
\hat{A} \in \sigma(\hat{A}), \hat{B} \in \Gamma']$. -/
theorem seqCondProb_eq_seqJointCondProb_left (ρ : QuantumState H) (A B : Observable H)
    (hAB : Compatible A B) (Δ : Set (Spectrum A)) (Γ' : Set (Spectrum B)) :
    seqCondProb ρ B Γ' A Δ =
      seqJointCondProb ρ A Set.univ B Γ' Δ Set.univ := by
  have huniv : seqProb ρ A Set.univ B Γ' = prob ρ B Γ' :=
    seqProb_univ_left_of_compatible ρ A B hAB Γ'
  by_cases hpos : 0 < prob ρ B Γ'
  · have hpos' : 0 < seqProb ρ A Set.univ B Γ' := by rwa [huniv]
    rw [seqJointCondProb_eq_div ρ A B hAB Set.univ Δ Γ' Set.univ hpos', huniv, Set.inter_univ,
      Set.univ_inter, (compatibility_iff_seqProb A B).mp hAB ρ Δ Γ',
      seqProb_eq_mul_seqCondProb, mul_div_cancel_left₀ _ hpos.ne']
  · have hz : prob ρ B Γ' = 0 := le_antisymm (not_lt.mp hpos) (prob_nonneg _ _ _)
    rw [seqCondProb_of_eq_zero ρ B Γ' A Δ hz, seqJointCondProb_def,
      dite_eq_right (by linarith [huniv])]

/-- Updating an observable $\hat{A}$ by a functional proposition $[g(\hat{A}) \in \Delta]$
conditions the distribution of $\hat{A}$ on $g^{-1}(\Delta)$:
$P_{\hat{\rho}}[\hat{A} \in \Gamma' \mid g(\hat{A}) \in \Delta] =
P_{\hat{\rho}}[\hat{A} \in \Gamma' \mid \hat{A} \in g^{-1}(\Delta)]$. -/
theorem seqCondProb_funcCalc (ρ : QuantumState H) (A : Observable H) (g : Spectrum A → ℝ)
    (Δ : Set (Spectrum (funcCalc A g))) (Γ' : Set (Spectrum A)) :
    seqCondProb ρ (funcCalc A g) Δ A Γ' =
      seqCondProb ρ A {α : Spectrum A | ∃ β ∈ Δ, g α = β.val} A Γ' := by
  let Δ₀ : Set (Spectrum A) := {α : Spectrum A | ∃ β ∈ Δ, g α = β.val}
  have hprob : prob ρ (funcCalc A g) Δ = prob ρ A Δ₀ := prob_funcCalc ρ A g Δ
  by_cases hpos : 0 < prob ρ A Δ₀
  · have hpos' : 0 < prob ρ (funcCalc A g) Δ := by rwa [hprob]
    rw [seqCondProb_of_pos ρ (funcCalc A g) Δ A Γ' hpos',
      seqCondProb_of_pos ρ A Δ₀ A Γ' hpos, prob_ludersUpdate_same ρ A Δ₀ Γ' hpos,
      condObsProb_def, ← hprob]
    apply eq_div_of_mul_eq hpos'.ne'
    rw [← Complex.ofReal_inj, Complex.ofReal_mul, coe_prob, expectationC_def, coe_ludersUpdate,
      ContinuousLinearMap.toLinearMap_smul, smul_mul_assoc, map_smul, smul_eq_mul,
      mul_comm _ (prob ρ (funcCalc A g) Δ : ℂ), ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hpos'.ne', Complex.ofReal_one, one_mul]
    have hcommg : Compatible (funcCalc A g) A := by
      rw [compatible_iff, commute_iff_eq, funcCalc_def, spectral_decomposition A, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_comm (g α : ℂ) (α'.val : ℂ),
        (commute_spectralProjVal_of_commute (Compatible.refl A) α α').eq]
    have hcommP : ∀ β : Spectrum (funcCalc A g),
        Commute (spectralProjVal (funcCalc A g) β) (spectralProj A Γ') :=
      fun β ↦ by
        rw [← spectralProj_singleton]
        exact commute_spectralProj_of_commute hcommg {β} Γ'
    rw [trace_ludersOp_mul_of_commute ρ.1 (spectralProj A Γ') (funcCalc A g) Δ hcommP,
      spectralProj_funcCalc A g Δ, ← spectralProj_inter, Set.inter_comm Δ₀ Γ', ← expectationC_def,
      ← coe_prob]
  · have hz : prob ρ A Δ₀ = 0 := le_antisymm (not_lt.mp hpos) (prob_nonneg _ _ _)
    have hz' : prob ρ (funcCalc A g) Δ = 0 := by rw [hprob, hz]
    rw [seqCondProb_of_eq_zero ρ (funcCalc A g) Δ A Γ' hz',
      seqCondProb_of_eq_zero ρ A Δ₀ A Γ' hz]

/-- Explicit ratio form of functional-calculus conditioning when
$P_{\hat{\rho}}[\hat{A} \in g^{-1}(\Delta)] > 0$. -/
theorem seqCondProb_funcCalc_eq_div (ρ : QuantumState H) (A : Observable H) (g : Spectrum A → ℝ)
    (Δ : Set (Spectrum (funcCalc A g))) (Γ' : Set (Spectrum A))
    (hpos : 0 < prob ρ A {α : Spectrum A | ∃ β ∈ Δ, g α = β.val}) :
    seqCondProb ρ (funcCalc A g) Δ A Γ' =
      prob ρ A (Γ' ∩ {α : Spectrum A | ∃ β ∈ Δ, g α = β.val}) /
        prob ρ A {α : Spectrum A | ∃ β ∈ Δ, g α = β.val} := by
  rw [seqCondProb_funcCalc, seqCondProb_of_pos ρ A _ A Γ' hpos,
    prob_ludersUpdate_same ρ A _ Γ' hpos, condObsProb_def]

end CompatibilityLemmaAndConsequences

section BivariateFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Joint functional calculus $g(\hat{A}, \hat{B}) \doteq \sum_{\alpha, \beta} g(\alpha, \beta)
\hat{\Pi}(\hat{A}=\alpha)\hat{\Pi}(\hat{B}=\beta)$ for compatible observables $\hat{A}$ and
$\hat{B}$. -/
noncomputable def jointFuncCalc (A B : Observable H) (hAB : Compatible A B)
    (g : Spectrum A → Spectrum B → ℝ) : Observable H :=
  ⟨∑ α : Spectrum A, ∑ β : Spectrum B,
      (g α β : ℂ) • (spectralProjVal A α * spectralProjVal B β), by
    refine Finset.sum_induction _ IsSelfAdjoint (fun _ _ ha hb ↦ ha.add hb)
      (by simp : IsSelfAdjoint (0 : H →L[ℂ] H))
      fun α _ ↦ Finset.sum_induction _ IsSelfAdjoint (fun _ _ ha hb ↦ ha.add hb)
        (by simp : IsSelfAdjoint (0 : H →L[ℂ] H)) fun β _ ↦ ?_
    refine IsSelfAdjoint.smul (Complex.conj_ofReal (g α β)) ?_
    rw [IsSelfAdjoint, star_mul, (spectralProjVal_isSelfAdjoint A α).star_eq,
      (spectralProjVal_isSelfAdjoint B β).star_eq,
      (commute_spectralProjVal_of_commute hAB α β).eq]⟩

lemma jointFuncCalc_def (A B : Observable H) (hAB : Compatible A B)
    (g : Spectrum A → Spectrum B → ℝ) :
    (jointFuncCalc A B hAB g).1 =
      ∑ α : Spectrum A, ∑ β : Spectrum B,
        (g α β : ℂ) • (spectralProjVal A α * spectralProjVal B β) :=
  rfl

/-- Representing the sum $\hat{A} + \hat{B}$ via `jointFuncCalc` with $g_+(\alpha, \beta) = \alpha
+ \beta$. -/
lemma jointFuncCalc_add (A B : Observable H) (hAB : Compatible A B) :
    (jointFuncCalc A B hAB (fun α β ↦ α.val + β.val)).1 = A.1 + B.1 := by
  rw [jointFuncCalc_def]
  simp_rw [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  have h1 :
      (∑ α : Spectrum A, ∑ β : Spectrum B,
        (α.val : ℂ) • (spectralProjVal A α * spectralProjVal B β)) = A.1 := by
    calc
      ∑ α : Spectrum A, ∑ β : Spectrum B,
          (α.val : ℂ) • (spectralProjVal A α * spectralProjVal B β)
          = (∑ α : Spectrum A, (α.val : ℂ) • spectralProjVal A α) *
              (∑ β : Spectrum B, spectralProjVal B β) := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, smul_mul_assoc]
      _ = A.1 * 1 := by rw [← spectral_decomposition A, spectralProj_sum_univ B]
      _ = A.1 := mul_one _
  have h2 :
      (∑ α : Spectrum A, ∑ β : Spectrum B,
        (β.val : ℂ) • (spectralProjVal A α * spectralProjVal B β)) = B.1 := by
    calc
      ∑ α : Spectrum A, ∑ β : Spectrum B,
          (β.val : ℂ) • (spectralProjVal A α * spectralProjVal B β)
          = (∑ α : Spectrum A, spectralProjVal A α) *
              (∑ β : Spectrum B, (β.val : ℂ) • spectralProjVal B β) := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, mul_smul_comm]
      _ = 1 * B.1 := by rw [spectralProj_sum_univ A, ← spectral_decomposition B]
      _ = B.1 := one_mul _
  rw [h1, h2]

/-- Representing the product $\hat{A}\hat{B}$ of compatible observables via `jointFuncCalc` with
$g_\circ(\alpha, \beta) = \alpha\beta$. -/
lemma jointFuncCalc_mul (A B : Observable H) (hAB : Compatible A B) :
    (jointFuncCalc A B hAB (fun α β ↦ α.val * β.val)).1 = A.1 * B.1 := by
  rw [jointFuncCalc_def]
  calc
    ∑ α : Spectrum A, ∑ β : Spectrum B,
        ((α.val * β.val : ℝ) : ℂ) • (spectralProjVal A α * spectralProjVal B β)
        = (∑ α : Spectrum A, (α.val : ℂ) • spectralProjVal A α) *
            (∑ β : Spectrum B, (β.val : ℂ) • spectralProjVal B β) := by
          rw [Finset.sum_mul]
          simp only [Complex.ofReal_mul]
          simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = A.1 * B.1 := by rw [← spectral_decomposition A, ← spectral_decomposition B]

/-- Expectation of a bivariate function of compatible observables:
$\langle g(\hat{A}, \hat{B}) \rangle_{\hat{\rho}} =
\sum_{\alpha, \beta} g(\alpha, \beta) P_{\hat{\rho}}[\hat{A} = \alpha, \hat{B} = \beta]$. -/
theorem expectation_jointFuncCalc (ρ : QuantumState H) (A B : Observable H)
    (hAB : Compatible A B) (g : Spectrum A → Spectrum B → ℝ) :
    expectation ρ (jointFuncCalc A B hAB g) =
      ∑ α : Spectrum A, ∑ β : Spectrum B, g α β * seqProbVal ρ A α B β := by
  rw [← Complex.ofReal_inj, coe_expectation, jointFuncCalc_def, expectationC_sum,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [expectationC_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [expectationC_smul, Complex.ofReal_mul, seqProbVal_eq_expectation]
  have hsand : spectralProjVal A α * spectralProjVal B β * spectralProjVal A α =
      spectralProjVal A α * spectralProjVal B β := by
    calc
      spectralProjVal A α * spectralProjVal B β * spectralProjVal A α
          = spectralProjVal A α * (spectralProjVal B β * spectralProjVal A α) := by rw [mul_assoc]
      _ = spectralProjVal A α * (spectralProjVal A α * spectralProjVal B β) := by
            rw [← (commute_spectralProjVal_of_commute hAB α β).eq]
      _ = (spectralProjVal A α * spectralProjVal A α) * spectralProjVal B β := by rw [mul_assoc]
      _ = spectralProjVal A α * spectralProjVal B β := by
            rw [(spectralProjVal_isIdempotentElem A α).eq]
  rw [hsand]

end BivariateFunctionalCalculus

end Papers.arxiv_2502_15615
