module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.Arborification
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Co-Associativity Proposition `co-asso`, Reduced Coproduct, and Proposition `partial_t_pi`

This module formalizes Proposition `co-asso` relating the Butcher–Connes–Kreimer coproduct
$\Delta_{\mathrm{BCK}}$ and the derivation adjoint $\curvearrowright^*$ under the middle-slot
letter projection $\mathrm{id} \otimes P_A \otimes \mathrm{id}$, together with a counterexample
to the printed `(F_2 \otimes \mathbf{1})` derivation typo in Section 3; the reduced coproduct
$\tilde{\Delta}_{\mathrm{BCK}}$, its graded-arborification sum identity and order-1 root-corolla
formula; and Proposition `partial_t_pi` differentiating oscillatory integrals $\Pi$ via
$(\mathrm{id} \otimes P_A)\Delta_{\mathrm{BCK}}$.

## Main declarations

- `midProjA`, `coassocLHS`, `coassocRHS`, `deltaBCK_coassoc_projA`: Proposition `co-asso`.
- `printed_graftAdj_violates_coassoc`: counterexample to the printed `(F_2 \otimes \mathbf{1})`
  derivation rule for $\curvearrowright^*$ in Section 3.
- `evalPair`, `reducedDeltaBCK`, `reducedDeltaBCK_apply`, `sum_lTensor_arboOrd_deltaBCK`:
  bilinear pairing, reduced BCK coproduct
  $\tilde{\Delta}_{\mathrm{BCK}} T = \Delta_{\mathrm{BCK}} T - T \otimes \mathbf{1}$,
  and graded-arborification sum identity from Corollary `main_corollary`.
- `lTensor_projA_deltaBCK_of_isAlternating`, `lTensor_arboOrd_one_deltaBCK`: root-corolla cut
  identity $(\mathrm{id} \otimes P_A)\Delta_{\mathrm{BCK}} T = \mathrm{upperForest}(T) \otimes T_r$
  and its order-1 arborification specialization
  $(\mathrm{id} \otimes \mathfrak{a}_1)\Delta_{\mathrm{BCK}} T =
  \mathrm{upperForest}(T) \otimes [T_r]$.
- `oscLin`, `corollaOscDerivLin`, `hasDerivAt_forestOsc_eq_deltaBCK`:
  Proposition `partial_t_pi`.

## Source correspondence

- Proposition `co-asso` (`arXiv:2511.07838`, Section 3): `deltaBCK_coassoc_projA`.
- Proposition `partial_t_pi` (`arXiv:2511.07838`, Section 5): `hasDerivAt_forestOsc_eq_deltaBCK`.
- Reduced coproduct arborification sum (`arXiv:2511.07838`, Section 5, proof of Corollary
  `main_corollary`): `reducedDeltaBCK`, `sum_lTensor_arboOrd_deltaBCK`.

## Formalization Notes

- Section 3 (`arXiv:2511.07838`, lines 3054–3055): the printed derivation rule for
  $\curvearrowright^*$ uses `(F_2 \otimes \mathbf{1})` instead of `(\mathbf{1} \otimes F_2)`;
  `printed_graftAdj_violates_coassoc` exhibits an explicit counterexample to Proposition `co-asso`
  under the printed formula.
- Section 5 (`arXiv:2511.07838`, line 3702): in the proof of Proposition `partial_t_pi`,
  `(1 \otimes \prod_{j \ne \ell} T_j)` is swapped and must be `(\prod_{j \ne \ell} T_j \otimes 1)`.
- Section 5 (`arXiv:2511.07838`, lines 3863–3865): $\tilde{\Delta}_{\mathrm{BCK}} T$ is printed as
  $\Delta_{\mathrm{BCK}} T - \mathbf{1} \otimes T$ instead of
  $\Delta_{\mathrm{BCK}} T - T \otimes \mathbf{1}$; `sum_lTensor_arboOrd_deltaBCK` establishes
  the exact identity used in the proof of Corollary `main_corollary` and Example
  `discretisation_int`.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Proposition `co-asso` and counterexample to the printed `(F_2 ⊗ 1)` typo -/

/-- Middle-slot letter projection $\mathrm{id} \otimes P_A \otimes \mathrm{id}$ on
$\mathcal{H} \otimes (\mathcal{H} \otimes \mathcal{H})$. -/
noncomputable def midProjA {ι : Type*} :
    ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι) →ₗ[ℂ]
      ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  TensorProduct.map LinearMap.id (TensorProduct.map projA LinearMap.id)

/-- Left-hand side $(\mathrm{id} \otimes P_A \otimes \mathrm{id})
(\Delta_{\mathrm{BCK}} \otimes \mathrm{id}) \Delta_{\mathrm{BCK}}$ of Proposition `co-asso`. -/
noncomputable def coassocLHS {ι : Type*} :
    ForestAlg ι →ₗ[ℂ] ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  midProjA ∘ₗ (TensorProduct.assoc ℂ (ForestAlg ι) (ForestAlg ι) (ForestAlg ι)).toLinearMap ∘ₗ
    LinearMap.rTensor (ForestAlg ι) deltaBCK ∘ₗ deltaBCK

/-- Right-hand side $(\mathrm{id} \otimes P_A \otimes \mathrm{id})
(\mathrm{id} \otimes \curvearrowright^*) \Delta_{\mathrm{BCK}}$ of Proposition `co-asso`. -/
noncomputable def coassocRHS {ι : Type*} :
    ForestAlg ι →ₗ[ℂ] ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  midProjA ∘ₗ LinearMap.lTensor (ForestAlg ι) graftAdj ∘ₗ deltaBCK

private noncomputable def insertOneMid {ι : Type*} :
    ForestAlg ι ⊗[ℂ] ForestAlg ι →ₗ[ℂ] ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  LinearMap.lTensor (ForestAlg ι)
    (TensorProduct.mk ℂ (ForestAlg ι) (ForestAlg ι) (1 : ForestAlg ι))

private lemma insertOneMid_tmul {ι : Type*} (a c : ForestAlg ι) :
    insertOneMid (a ⊗ₜ[ℂ] c) = a ⊗ₜ[ℂ] ((1 : ForestAlg ι) ⊗ₜ[ℂ] c) := by
  simp [insertOneMid]

private lemma tmul3_add_mul {ι : Type*}
    (x y z : ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :
    (x + y) * z = x * z + y * z :=
  NonUnitalNonAssocSemiring.right_distrib x y z

private lemma tmul3_mul_add {ι : Type*}
    (x y z : ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :
    x * (y + z) = x * y + x * z :=
  NonUnitalNonAssocSemiring.left_distrib x y z

private lemma tmul3_mul_zero {ι : Type*}
    (x : ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :
    x * 0 = 0 :=
  NonUnitalNonAssocSemiring.mul_zero x

private lemma tmul3_zero_mul {ι : Type*}
    (x : ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :
    0 * x = 0 :=
  NonUnitalNonAssocSemiring.zero_mul x

private lemma tmul3_smul_mul_assoc {ι : Type*} (c : ℂ)
    (x y : ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :
    (c • x) * y = c • (x * y) := by
  have : IsScalarTower ℂ (ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι))
      (ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :=
    Algebra.TensorProduct.isScalarTower_right
  exact smul_mul_assoc c x y

private lemma tmul3_mul_smul_comm {ι : Type*} (c : ℂ)
    (x y : ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :
    x * (c • y) = c • (x * y) := by
  have : SMulCommClass ℂ (ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι))
      (ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι)) :=
    Algebra.TensorProduct.sMulCommClass_right
  exact mul_smul_comm c x y

private noncomputable def spanLeftH2 (ι : Type*) : Submodule ℂ (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  Submodule.span ℂ {u | ∃ (F : Forest ι) (y : ForestAlg ι), IsForestH2 F ∧ u = forestBasis F ⊗ₜ y}

private lemma spanLeftH2_mul_mem {ι : Type*} {u v : ForestAlg ι ⊗[ℂ] ForestAlg ι}
    (hu : u ∈ spanLeftH2 ι) (hv : v ∈ spanLeftH2 ι) :
    u * v ∈ spanLeftH2 ι := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨F₁, y₁, hF₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨F₂, y₂, hF₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← forestBasis_add]
      exact Submodule.subset_span ⟨F₁ + F₂, y₁ * y₂, isForestH2_add.mpr ⟨hF₁, hF₂⟩, rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  · simp
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private lemma spanLeftH2_lTensor_mem {ι : Type*} (f : ForestAlg ι →ₗ[ℂ] ForestAlg ι)
    {u : ForestAlg ι ⊗[ℂ] ForestAlg ι} (hu : u ∈ spanLeftH2 ι) :
    LinearMap.lTensor (ForestAlg ι) f u ∈ spanLeftH2 ι := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨F, y, hF, rfl⟩
    exact Submodule.subset_span ⟨F, f y, hF, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma deltaBCK_mem_spanLeftH2 {ι : Type*} (x : ForestAlg ι) :
    deltaBCK x ∈ spanLeftH2 ι := by
  have htree : ∀ T : DecTree ι, deltaBCK (treeBasis T) ∈ spanLeftH2 ι := fun T ↦ by
    induction T using DecTree.induction with
    | hplant o k F ih =>
      have hF : deltaBCK (forestBasis F) ∈ spanLeftH2 ι := by
        induction F using Multiset.induction_on with
        | empty =>
          rw [forestBasis_zero, deltaBCK_one]
          exact Submodule.subset_span ⟨0, 1, isForestH2_zero, by rw [forestBasis_zero]⟩
        | cons c F' ihF =>
          rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, ← treeBasis_def]
          exact spanLeftH2_mul_mem (ih c (Multiset.mem_cons_self c F'))
            (ihF fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
      rcases o with ⟨ty, p⟩
      cases ty with
      | t1 =>
        rw [← plantT1_def, deltaBCK_plantT1]
        exact spanLeftH2_lTensor_mem _ hF
      | t2 =>
        rw [← plantT2_def, deltaBCK_plantT2]
        refine Submodule.add_mem _ (spanLeftH2_lTensor_mem _ hF) ?_
        refine Submodule.subset_span ⟨{plantT2 p k F}, 1, ?_, by rw [treeBasis_def]⟩
        rw [isForestH2_iff]
        intro u hu
        rw [Multiset.mem_singleton.mp hu, plantT2_def, DecTree.rootLabel_plant]
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul F c =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    induction F using Multiset.induction_on with
    | empty =>
      rw [forestBasis_zero, deltaBCK_one]
      exact Submodule.subset_span ⟨0, 1, isForestH2_zero, by rw [forestBasis_zero]⟩
    | cons T F' ihF =>
      rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, ← treeBasis_def]
      exact spanLeftH2_mul_mem (htree T) ihF

private lemma lTensor_projA_mul {ι : Type*} (p q : ForestAlg ι ⊗[ℂ] ForestAlg ι) :
    LinearMap.lTensor (ForestAlg ι) projA (p * q) =
      LinearMap.lTensor (ForestAlg ι) projA p * (rightEpsZero q ⊗ₜ[ℂ] (1 : ForestAlg ι)) +
        (rightEpsZero p ⊗ₜ[ℂ] (1 : ForestAlg ι)) * LinearMap.lTensor (ForestAlg ι) projA q := by
  refine TensorProduct.inductionOn p (fun x₁ y₁ ↦ ?_) (fun a b ha hb ↦ by
    rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, TensorProduct.add_tmul, add_mul]
    abel)
  refine TensorProduct.inductionOn q (fun x₂ y₂ ↦ ?_) (fun a b ha hb ↦ by
    rw [mul_add, map_add, ha, hb, map_add, map_add, TensorProduct.add_tmul, mul_add, mul_add]
    abel)
  simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, projA_mul,
    rightEpsZero_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul,
    mul_one, one_mul, mul_smul_comm, smul_mul_assoc]

private lemma coassocLHS_mul {ι : Type*} (x y : ForestAlg ι) :
    coassocLHS (x * y) =
      coassocLHS x * insertOneMid (deltaBCK y) + insertOneMid (deltaBCK x) * coassocLHS y := by
  have haux : ∀ u v : ForestAlg ι ⊗[ℂ] ForestAlg ι,
      u ∈ spanLeftH2 ι → v ∈ spanLeftH2 ι →
      midProjA (TensorProduct.assoc ℂ _ _ _ (LinearMap.rTensor (ForestAlg ι) deltaBCK (u * v))) =
        midProjA (TensorProduct.assoc ℂ _ _ _ (LinearMap.rTensor (ForestAlg ι) deltaBCK u)) *
          insertOneMid v +
        insertOneMid u *
          midProjA (TensorProduct.assoc ℂ _ _ _ (LinearMap.rTensor (ForestAlg ι) deltaBCK v)) := by
    intro u v hu hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨F₁, c₁, hF₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨F₂, c₂, hF₂, rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← forestBasis_add, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, forestBasis_add, deltaBCK_mul]
        have hstep : ∀ (p : ForestAlg ι ⊗[ℂ] ForestAlg ι) (c : ForestAlg ι),
            midProjA (TensorProduct.assoc ℂ _ _ _ (p ⊗ₜ[ℂ] c)) =
              TensorProduct.assoc ℂ _ _ _ ((LinearMap.lTensor (ForestAlg ι) projA p) ⊗ₜ[ℂ] c) := by
          intro p c
          refine TensorProduct.inductionOn p (fun a b ↦ by simp [midProjA])
            (fun a b ha hb ↦ by simp [TensorProduct.add_tmul, ha, hb])
        rw [hstep, hstep, hstep, lTensor_projA_mul,
          rightEpsZero_deltaBCK_of_isForestH2 hF₁, rightEpsZero_deltaBCK_of_isForestH2 hF₂,
          TensorProduct.add_tmul, map_add, insertOneMid_tmul, insertOneMid_tmul]
        congr 1
        · refine TensorProduct.inductionOn
              (LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (forestBasis F₁)))
            (fun a b ↦ by
              simp [Algebra.TensorProduct.tmul_mul_tmul])
            (fun a b ha hb ↦ by
              rw [add_mul, TensorProduct.add_tmul, map_add, ha, hb, TensorProduct.add_tmul,
                map_add, tmul3_add_mul])
        · refine TensorProduct.inductionOn
              (LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (forestBasis F₂)))
            (fun a b ↦ by
              simp [Algebra.TensorProduct.tmul_mul_tmul])
            (fun a b ha hb ↦ by
              rw [mul_add, TensorProduct.add_tmul, map_add, ha, hb, TensorProduct.add_tmul,
                map_add, tmul3_mul_add])
      · rw [show (forestBasis F₁ ⊗ₜ[ℂ] c₁) * (0 : ForestAlg ι ⊗[ℂ] ForestAlg ι) = 0 from
          mul_zero _]
        simp only [map_zero]
        rw [tmul3_mul_zero, tmul3_mul_zero, add_zero]
      · intro a b _ _ ha hb
        rw [mul_add, map_add, map_add, map_add, ha, hb, map_add, map_add, map_add, map_add,
          tmul3_mul_add, tmul3_mul_add]
        abel
      · intro c a _ ha
        rw [mul_smul_comm, map_smul, map_smul, map_smul, ha, map_smul, map_smul, map_smul,
          map_smul, tmul3_mul_smul_comm, tmul3_mul_smul_comm, smul_add]
    · rw [show (0 : ForestAlg ι ⊗[ℂ] ForestAlg ι) * v = 0 from zero_mul _]
      simp only [map_zero]
      rw [tmul3_zero_mul, tmul3_zero_mul, add_zero]
    · intro a b _ _ ha hb
      rw [add_mul, map_add, map_add, map_add, ha, hb, map_add, map_add, map_add, map_add,
        tmul3_add_mul, tmul3_add_mul]
      abel
    · intro c a _ ha
      rw [smul_mul_assoc, map_smul, map_smul, map_smul, ha, map_smul, map_smul, map_smul,
        map_smul, tmul3_smul_mul_assoc, tmul3_smul_mul_assoc, smul_add]
  simpa only [coassocLHS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, deltaBCK_mul] using
    haux (deltaBCK x) (deltaBCK y) (deltaBCK_mem_spanLeftH2 x) (deltaBCK_mem_spanLeftH2 y)

private lemma coassocRHS_mul {ι : Type*} (x y : ForestAlg ι) :
    coassocRHS (x * y) =
      coassocRHS x * insertOneMid (deltaBCK y) + insertOneMid (deltaBCK x) * coassocRHS y := by
  have haux : ∀ u v : ForestAlg ι ⊗[ℂ] ForestAlg ι,
      midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj (u * v)) =
        midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj u) * insertOneMid v +
          insertOneMid u * midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj v) := by
    intro u v
    refine TensorProduct.inductionOn u (fun a₁ c₁ ↦ ?_) (fun a b ha hb ↦ by
      rw [add_mul, map_add, map_add, ha, hb, map_add, map_add, map_add,
        tmul3_add_mul, tmul3_add_mul]
      abel)
    refine TensorProduct.inductionOn v (fun a₂ c₂ ↦ ?_) (fun a b ha hb ↦ by
      rw [mul_add, map_add, map_add, ha, hb, map_add, map_add, map_add,
        tmul3_mul_add, tmul3_mul_add]
      abel)
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, graftAdj_mul, TensorProduct.tmul_add, map_add, insertOneMid_tmul,
      insertOneMid_tmul]
    congr 1
    · refine TensorProduct.inductionOn (graftAdj c₁) (fun p q ↦ by
        simp [midProjA, Algebra.TensorProduct.tmul_mul_tmul])
        (fun a b ha hb ↦ by
          rw [add_mul, TensorProduct.tmul_add, map_add, ha, hb, TensorProduct.tmul_add,
            map_add, tmul3_add_mul])
    · refine TensorProduct.inductionOn (graftAdj c₂) (fun p q ↦ by
        simp [midProjA, Algebra.TensorProduct.tmul_mul_tmul])
        (fun a b ha hb ↦ by
          rw [mul_add, TensorProduct.tmul_add, map_add, ha, hb, TensorProduct.tmul_add,
            map_add, tmul3_mul_add])
  simpa only [coassocRHS, LinearMap.comp_apply, deltaBCK_mul] using
    haux (deltaBCK x) (deltaBCK y)

private lemma coassoc_plantStep {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι)
    (ih : coassocLHS (forestBasis F) = coassocRHS (forestBasis F)) :
    coassocLHS (treeBasis (DecTree.plant o k F)) =
      coassocRHS (treeBasis (DecTree.plant o k F)) := by
  let push : ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι) →ₗ[ℂ]
      ForestAlg ι ⊗[ℂ] (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (plantLin o k))
  have hL_lTensor : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
      midProjA (TensorProduct.assoc ℂ _ _ _
        (LinearMap.rTensor (ForestAlg ι) deltaBCK
          (LinearMap.lTensor (ForestAlg ι) (plantLin o k) u))) =
        push (midProjA (TensorProduct.assoc ℂ _ _ _
          (LinearMap.rTensor (ForestAlg ι) deltaBCK u))) := by
    intro u
    refine TensorProduct.inductionOn u (fun a b ↦ ?_)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    refine TensorProduct.inductionOn (deltaBCK a) (fun p q ↦ by simp [midProjA, push])
      (fun x y hx hy ↦ by simp only [TensorProduct.add_tmul, map_add, hx, hy])
  have hR_plantT1 : ∀ (p : EdgeParity) (u : ForestAlg ι ⊗[ℂ] ForestAlg ι),
      o = (.t1, p) →
      midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj
        (LinearMap.lTensor (ForestAlg ι) (plantLin o k) u)) =
        push (midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj u)) := by
    intro p u ho
    subst ho
    refine TensorProduct.inductionOn u (fun a b ↦ ?_)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    induction b using forestAlg_induction_linear with
    | h0 => simp
    | hadd b₁ b₂ hb₁ hb₂ =>
      simp only [map_add, TensorProduct.tmul_add, hb₁, hb₂]
    | hsmul G c =>
      rw [map_smul, map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        map_smul, map_smul, map_smul, plantLin_forestBasis, ← plantT1_def, graftAdj_plantT1]
      congr 1
      refine TensorProduct.inductionOn (graftAdj (forestBasis G))
        (fun x y ↦ by simp [midProjA, push])
        (fun x y hx hy ↦ by simp only [map_add, TensorProduct.tmul_add, hx, hy])
  have hR_plantT2 : ∀ (p : EdgeParity) (u : ForestAlg ι ⊗[ℂ] ForestAlg ι),
      o = (.t2, p) →
      midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj
        (LinearMap.lTensor (ForestAlg ι) (plantLin o k) u)) =
        push (midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj u)) +
          midProjA (TensorProduct.assoc ℂ _ _ _
            ((LinearMap.lTensor (ForestAlg ι) (plantLin o k) u) ⊗ₜ[ℂ] (1 : ForestAlg ι))) := by
    intro p u ho
    subst ho
    refine TensorProduct.inductionOn u (fun a b ↦ ?_)
      (fun x y hx hy ↦ by
        simp only [map_add, TensorProduct.add_tmul, hx, hy]; abel)
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    induction b using forestAlg_induction_linear with
    | h0 => simp
    | hadd b₁ b₂ hb₁ hb₂ =>
      simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hb₁, hb₂]; abel
    | hsmul G c =>
      rw [map_smul, map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
        map_smul, map_smul, ← smul_add, plantLin_forestBasis, ← plantT2_def, graftAdj_plantT2,
        TensorProduct.tmul_add, map_add]
      congr 1
      congr 1
      refine TensorProduct.inductionOn (graftAdj (forestBasis G))
        (fun x y ↦ by simp [midProjA, push])
        (fun x y hx hy ↦ by simp only [map_add, TensorProduct.tmul_add, hx, hy])
  rcases o with ⟨ty, p⟩
  cases ty with
  | t1 =>
    simp only [coassocLHS, coassocRHS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← plantT1_def, deltaBCK_plantT1]
    rw [hL_lTensor, hR_plantT1 p _ rfl]
    simpa only [coassocLHS, coassocRHS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      congrArg push ih
  | t2 =>
    simp only [coassocLHS, coassocRHS, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← plantT2_def, deltaBCK_plantT2, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      graftAdj_one, TensorProduct.tmul_zero, add_zero]
    rw [hL_lTensor, hR_plantT2 p _ rfl]
    rw [TensorProduct.add_tmul, map_add, map_add]
    have hkill : midProjA (TensorProduct.assoc ℂ _ _ _
        ((treeBasis (plantT2 p k F) ⊗ₜ[ℂ] (1 : ForestAlg ι)) ⊗ₜ[ℂ] (1 : ForestAlg ι))) = 0 := by
      simp [midProjA]
    rw [hkill, add_zero]
    have hih : midProjA (TensorProduct.assoc ℂ _ _ _
          (LinearMap.rTensor (ForestAlg ι) deltaBCK (deltaBCK (forestBasis F)))) =
        midProjA (LinearMap.lTensor (ForestAlg ι) graftAdj (deltaBCK (forestBasis F))) := by
      simpa only [coassocLHS, coassocRHS, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap] using ih
    exact congrArg (· + _) (congrArg push hih)

/-- **Proposition `co-asso`** (`arXiv:2511.07838`, Section 3):
$$(\mathrm{id} \otimes P_A \otimes \mathrm{id})(\Delta_{\mathrm{BCK}} \otimes \mathrm{id})
\Delta_{\mathrm{BCK}} = (\mathrm{id} \otimes P_A \otimes \mathrm{id})
(\mathrm{id} \otimes \curvearrowright^*) \Delta_{\mathrm{BCK}}.$$ -/
theorem deltaBCK_coassoc_projA {ι : Type*} :
    (coassocLHS (ι := ι)) = coassocRHS := by
  refine forestAlg_linearMap_ext fun F ↦ ?_
  have htree : ∀ T : DecTree ι, coassocLHS (treeBasis T) = coassocRHS (treeBasis T) := fun T ↦ by
    induction T using DecTree.induction with
    | hplant o k F' ih =>
      refine coassoc_plantStep o k F' ?_
      induction F' using Multiset.induction_on with
      | empty => simp [coassocLHS, coassocRHS, midProjA]
      | cons c G ihG =>
        rw [← Multiset.singleton_add, forestBasis_add, coassocLHS_mul, coassocRHS_mul,
          ← treeBasis_def, ih c (Multiset.mem_cons_self c G),
          ihG fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx)]
  induction F using Multiset.induction_on with
  | empty => simp [coassocLHS, coassocRHS, midProjA]
  | cons T F' ih =>
    rw [← Multiset.singleton_add, forestBasis_add, coassocLHS_mul, coassocRHS_mul,
      ← treeBasis_def, htree T, ih]

/-- Counterexample showing that the printed `(F_2 \otimes \mathbf{1})`-derivation rule for
$\curvearrowright^*$ (`arXiv:2511.07838`, lines 3054–3055) violates Proposition `co-asso` on the
forest $F = T \cdot T$ for the corolla letter $T = \mathrm{nlsCorolla}(0,0,0)$. -/
theorem printed_graftAdj_violates_coassoc :
    let T : DecTree (Fin 1) := nlsCorolla 0 0 0
    let printedDeriv : ForestAlg (Fin 1) ⊗[ℂ] ForestAlg (Fin 1) :=
      graftAdj (treeBasis T) * (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 1))) +
        (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 1))) * graftAdj (treeBasis T)
    midProjA ((1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] printedDeriv +
      treeBasis T ⊗ₜ[ℂ] graftAdj (treeBasis T) +
      treeBasis T ⊗ₜ[ℂ] graftAdj (treeBasis T)) ≠
    coassocLHS (forestBasis ({T, T} : Forest (Fin 1))) := by
  classical
  intro T printedDeriv
  have hT_let : IsLetter T := isLetter_nlsCorolla 0 0 0
  have hprint : midProjA ((1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] printedDeriv) = 0 := by
    dsimp only [printedDeriv]
    rw [graftAdj_of_isLetter hT_let, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← two_smul ℂ,
      TensorProduct.tmul_smul, map_smul, midProjA, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply]
    have hp : projA (treeBasis T * treeBasis T) = 0 := by
      rw [projA_mul, epsZero_treeBasis, zero_smul, add_zero]
    rw [hp, TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero]
  have hne_zero :
      (1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] (treeBasis T ⊗ₜ[ℂ] treeBasis T) ≠ 0 := by
    intro h0
    let ev1 : ForestAlg (Fin 1) →ₗ[ℂ] ℂ :=
      liftForestLin fun F ↦ by classical exact if F = 0 then 1 else 0
    let evT : ForestAlg (Fin 1) →ₗ[ℂ] ℂ :=
      liftForestLin fun F ↦ by classical exact if F = {T} then 1 else 0
    let evTT : ForestAlg (Fin 1) ⊗[ℂ] ForestAlg (Fin 1) →ₗ[ℂ] ℂ :=
      TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ evT evT)
    let evAll : ForestAlg (Fin 1) ⊗[ℂ] (ForestAlg (Fin 1) ⊗[ℂ] ForestAlg (Fin 1)) →ₗ[ℂ] ℂ :=
      TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ ev1 evTT)
    have hval : evAll ((1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] (treeBasis T ⊗ₜ[ℂ] treeBasis T)) = 1 := by
      classical
      simp [evAll, evTT, ev1, evT, ← forestBasis_zero, treeBasis_def]
    rw [h0, map_zero] at hval
    exact zero_ne_one hval
  intro heq
  rw [deltaBCK_coassoc_projA, show ({T, T} : Forest (Fin 1)) = {T} + {T} from rfl,
    forestBasis_add, coassocRHS_mul, ← treeBasis_def] at heq
  have hR_T : coassocRHS (treeBasis T) =
      (1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 1))) := by
    simp only [coassocRHS, LinearMap.comp_apply, show T = nlsCorolla 0 0 0 from rfl,
      deltaBCK_nlsCorolla, map_add, LinearMap.lTensor_tmul, graftAdj_one, TensorProduct.tmul_zero,
      zero_add]
    rw [show nlsCorolla (0 : SymFreq (Fin 1)) 0 0 = T from rfl, graftAdj_of_isLetter hT_let]
    simp [midProjA, projA_treeBasis, ite_eq_left hT_let]
  have hL_side :
      midProjA ((1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] printedDeriv +
        treeBasis T ⊗ₜ[ℂ] graftAdj (treeBasis T) +
        treeBasis T ⊗ₜ[ℂ] graftAdj (treeBasis T)) =
      (2 : ℂ) • (treeBasis T ⊗ₜ[ℂ] (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 1)))) := by
    rw [map_add, map_add, hprint, zero_add, graftAdj_of_isLetter hT_let]
    simp only [midProjA, TensorProduct.map_tmul, LinearMap.id_apply, projA_treeBasis,
      ite_eq_left hT_let]
    rw [← two_smul ℂ]
  have hR_side :
      coassocRHS (treeBasis T) * insertOneMid (deltaBCK (treeBasis T)) +
        insertOneMid (deltaBCK (treeBasis T)) * coassocRHS (treeBasis T) =
      (2 : ℂ) • (treeBasis T ⊗ₜ[ℂ] (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 1)))) +
        (2 : ℂ) • ((1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] (treeBasis T ⊗ₜ[ℂ] treeBasis T)) := by
    rw [hR_T, show T = nlsCorolla 0 0 0 from rfl, deltaBCK_nlsCorolla, map_add,
      insertOneMid_tmul, insertOneMid_tmul, show nlsCorolla (0 : SymFreq (Fin 1)) 0 0 = T from rfl,
      tmul3_mul_add, tmul3_add_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [two_smul ℂ, two_smul ℂ]
    abel
  rw [hL_side, hR_side] at heq
  have h20 : (2 : ℂ) • ((1 : ForestAlg (Fin 1)) ⊗ₜ[ℂ] (treeBasis T ⊗ₜ[ℂ] treeBasis T)) = 0 := by
    have hsub := congrArg (fun z ↦ z - (2 : ℂ) • (treeBasis T ⊗ₜ[ℂ]
      (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg (Fin 1))))) heq
    simpa using hsub.symm
  rcases smul_eq_zero.mp h20 with h2 | hzero
  · norm_num at h2
  · exact hne_zero hzero

/-! ### 2. Reduced coproduct $\tilde{\Delta}_{\mathrm{BCK}}$ and root-corolla cuts -/

/-- Bilinear pairing $\langle f \otimes g \rangle : \mathcal{H} \otimes \mathcal{H} \to \mathbb{C}$
sending $x \otimes y \mapsto f(x) g(y)$. -/
noncomputable def evalPair {ι : Type*} (f g : ForestAlg ι →ₗ[ℂ] ℂ) :
    ForestAlg ι ⊗[ℂ] ForestAlg ι →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ f g)

@[simp]
theorem evalPair_tmul {ι : Type*} (f g : ForestAlg ι →ₗ[ℂ] ℂ) (x y : ForestAlg ι) :
    evalPair f g (x ⊗ₜ[ℂ] y) = f x * g y := by
  simp [evalPair]

/-- Reduced BCK coproduct $\tilde{\Delta}_{\mathrm{BCK}} x = \Delta_{\mathrm{BCK}} x - x \otimes
\mathbf{1}$ (corrected from the typo $\Delta_{\mathrm{BCK}} T - \mathbf{1} \otimes T$ in
Corollary `main_corollary`). -/
noncomputable def reducedDeltaBCK {ι : Type*} :
    ForestAlg ι →ₗ[ℂ] ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  deltaBCK - (TensorProduct.mk ℂ (ForestAlg ι) (ForestAlg ι)).flip (1 : ForestAlg ι)

theorem reducedDeltaBCK_apply {ι : Type*} (x : ForestAlg ι) :
    reducedDeltaBCK x = deltaBCK x - x ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
  rfl

/-- Graded arborification sum identity (`arXiv:2511.07838`, Section 5, proof of Corollary
`main_corollary`): for any $\mathfrak{t}_2$-rooted tree $T$,
$\sum_{p=1}^{|T|_{\mathrm{ord}}} (\mathrm{id} \otimes \mathfrak{a}_p)\Delta_{\mathrm{BCK}} T =
(\mathrm{id} \otimes \mathfrak{a})\tilde{\Delta}_{\mathrm{BCK}} T$. -/
theorem sum_lTensor_arboOrd_deltaBCK {ι : Type*} {T : DecTree ι} (ht2 : T.rootLabel.1 = .t2) :
    ∑ p ∈ Finset.Icc 1 (treeOrd T),
        LinearMap.lTensor (ForestAlg ι) (arboOrd p) (deltaBCK (treeBasis T)) =
      LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)) := by
  have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
    rw [plantT2_def]
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
    conv_lhs => rw [← DecTree.plant_eta T, hlab]
  have hred : reducedDeltaBCK (treeBasis T) =
      LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, T.rootLabel.2) T.rootFreq)
        (deltaBCK (forestBasis T.children)) := by
    rw [reducedDeltaBCK_apply]
    conv_lhs => rw [hT_eq, deltaBCK_plantT2, ← hT_eq]
    abel
  have hkill : ∀ p ∈ Finset.Icc 1 (treeOrd T),
      LinearMap.lTensor (ForestAlg ι) (arboOrd p) (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι)) = 0 := by
    intro p hp
    rw [LinearMap.lTensor_tmul, ← forestBasis_zero,
      arboOrd_eq_zero_of_ne (by simp; have := (Finset.mem_Icc.mp hp).1; omega),
      TensorProduct.tmul_zero]
  have hdelta_split : deltaBCK (treeBasis T) =
      reducedDeltaBCK (treeBasis T) + treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
    rw [reducedDeltaBCK_apply]; abel
  rw [hdelta_split]
  calc
    ∑ p ∈ Finset.Icc 1 (treeOrd T),
        LinearMap.lTensor (ForestAlg ι) (arboOrd p)
          (reducedDeltaBCK (treeBasis T) + treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι))
      = ∑ p ∈ Finset.Icc 1 (treeOrd T),
          LinearMap.lTensor (ForestAlg ι) (arboOrd p) (reducedDeltaBCK (treeBasis T)) := by
        refine Finset.sum_congr rfl fun p hp ↦ by rw [map_add, hkill p hp, add_zero]
    _ = LinearMap.lTensor (ForestAlg ι) arbo (reducedDeltaBCK (treeBasis T)) := by
        rw [hred]
        have hordT : treeOrd T = 1 + forestOrd T.children := by
          conv_lhs => rw [hT_eq, plantT2_def, treeOrd_plant]; simp
        have hhom := deltaBCK_mem_ordHomog T.children
        rw [ordHomogSubmodule_def] at hhom
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hhom
        · rintro _ ⟨G₁, G₂, hord, rfl⟩
          rw [LinearMap.lTensor_tmul, plantLin_forestBasis, treeBasis_def]
          have hordS : forestOrd ({DecTree.plant (.t2, T.rootLabel.2) T.rootFreq G₂} : Forest ι) =
              1 + forestOrd G₂ := by simp
          have hmem : 1 + forestOrd G₂ ∈ Finset.Icc 1 (treeOrd T) := by
            rw [Finset.mem_Icc]; omega
          rw [Finset.sum_eq_single (1 + forestOrd G₂)]
          · rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, arboOrd_eq_ite, ite_eq_left hordS]
          · intro p _ hne
            rw [LinearMap.lTensor_tmul, arboOrd_eq_zero_of_ne (by omega), TensorProduct.tmul_zero]
          · intro hnot; exact (hnot hmem).elim
        · simp
        · intro a b _ _ ha hb
          simp only [map_add, Finset.sum_add_distrib, ha, hb]
        · intro c a _ ha
          simp only [map_smul, ← Finset.smul_sum, ha]

/-- Helper projection onto forests consisting exclusively of $\mathfrak{t}_1$-leaves. -/
private noncomputable def projLeaves {ι : Type*} : ForestAlg ι →ₗ[ℂ] ForestAlg ι :=
  liftForestLin fun F ↦ by
    classical
    exact if ∀ c ∈ F, c.rootLabel.1 = .t1 ∧ c.children = 0 then forestBasis F else 0

private lemma projLeaves_mul {ι : Type*} (x y : ForestAlg ι) :
    projLeaves (x * y) = projLeaves x * projLeaves y := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]
  | hsmul F₁ c₁ =>
    induction y using forestAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
    | hsmul F₂ c₂ =>
      classical
      rw [smul_mul_smul_comm, ← forestBasis_add, map_smul, map_smul, map_smul, projLeaves,
        liftForestLin_forestBasis, liftForestLin_forestBasis, liftForestLin_forestBasis]
      by_cases h1 : ∀ c ∈ F₁, c.rootLabel.1 = .t1 ∧ c.children = 0 <;>
        by_cases h2 : ∀ c ∈ F₂, c.rootLabel.1 = .t1 ∧ c.children = 0
      · have h12 : ∀ c ∈ F₁ + F₂, c.rootLabel.1 = .t1 ∧ c.children = 0 := fun c hc ↦
          (Multiset.mem_add.mp hc).elim (h1 c) (h2 c)
        rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, forestBasis_add, smul_mul_smul_comm]
      · have h12 : ¬ ∀ c ∈ F₁ + F₂, c.rootLabel.1 = .t1 ∧ c.children = 0 := fun h ↦
          h2 fun c hc ↦ h c (Multiset.mem_add.mpr (Or.inr hc))
        rw [ite_eq_right h12, ite_eq_left h1, ite_eq_right h2]; simp
      · have h12 : ¬ ∀ c ∈ F₁ + F₂, c.rootLabel.1 = .t1 ∧ c.children = 0 := fun h ↦
          h1 fun c hc ↦ h c (Multiset.mem_add.mpr (Or.inl hc))
        rw [ite_eq_right h12, ite_eq_right h1, ite_eq_left h2]; simp
      · have h12 : ¬ ∀ c ∈ F₁ + F₂, c.rootLabel.1 = .t1 ∧ c.children = 0 := fun h ↦
          h1 fun c hc ↦ h c (Multiset.mem_add.mpr (Or.inl hc))
        rw [ite_eq_right h12, ite_eq_right h1, ite_eq_right h2]; simp

private lemma projA_plantLin_t2 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (x : ForestAlg ι) :
    projA (plantLin (.t2, p) k x) = plantLin (.t2, p) k (projLeaves x) := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul F c =>
    classical
    rw [map_smul, map_smul, map_smul, map_smul, plantLin_forestBasis, projA_treeBasis,
      projLeaves, liftForestLin_forestBasis]
    have hlet : IsLetter (DecTree.plant (.t2, p) k F) ↔
        ∀ u ∈ F, u.rootLabel.1 = .t1 ∧ u.children = 0 := by
      rw [isLetter_iff, DecTree.rootLabel_plant, DecTree.children_plant]
      simp
    by_cases h : ∀ u ∈ F, u.rootLabel.1 = .t1 ∧ u.children = 0
    · rw [ite_eq_left (hlet.mpr h), ite_eq_left h, plantLin_forestBasis]
    · rw [ite_eq_right (fun hl ↦ h (hlet.mp hl)), ite_eq_right h, map_zero]

/-- Root-corolla cut identity (`arXiv:2511.07838`, Section 5, line 3722): for every alternating
$\mathfrak{t}_2$-rooted tree $T$,
$(\mathrm{id} \otimes P_A)\Delta_{\mathrm{BCK}} T = \mathrm{upperForest}(T) \otimes T_r$. -/
theorem lTensor_projA_deltaBCK_of_isAlternating {ι : Type*} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) :
    LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (treeBasis T)) =
      forestBasis (upperForest T) ⊗ₜ[ℂ] treeBasis (rootCorolla T) := by
  have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
    rw [plantT2_def]
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
    conv_lhs => rw [← DecTree.plant_eta T, hlab]
  have hch : ∀ c ∈ T.children, c.rootLabel.1 = .t1 ∧ IsAlternatingTree c := by
    rw [hT_eq, isAlternatingTree_plantT2] at halt
    exact halt
  have hchild : ∀ c ∈ T.children,
      LinearMap.lTensor (ForestAlg ι) projLeaves (deltaBCK (treeBasis c)) =
        forestBasis c.children ⊗ₜ[ℂ] treeBasis (leaf c.rootLabel.2 c.rootFreq) := by
    intro c hc
    obtain ⟨hc1, hcalt⟩ := hch c hc
    have hc_eq : c = plantT1 c.rootLabel.2 c.rootFreq c.children := by
      rw [plantT1_def]
      have hlab : c.rootLabel = (.t1, c.rootLabel.2) := Prod.ext hc1 rfl
      conv_lhs => rw [← DecTree.plant_eta c, hlab]
    rw [hc_eq, isAlternatingTree_plantT1] at hcalt
    rcases hcalt with h0 | ⟨S, hS, hSt2, _⟩
    · have hcl : c = leaf c.rootLabel.2 c.rootFreq := by
        rw [leaf_def, ← plantT1_def]; simpa [h0] using hc_eq
      rw [h0, forestBasis_zero]
      conv_lhs => rw [hcl, leaf_def, ← plantT1_def, deltaBCK_plantT1, forestBasis_zero,
        deltaBCK_one, LinearMap.lTensor_tmul, ← forestBasis_zero, plantLin_forestBasis,
        LinearMap.lTensor_tmul, projLeaves, liftForestLin_treeBasis]
      classical
      have hl : ∀ u ∈ ({DecTree.plant (.t1, c.rootLabel.2) c.rootFreq 0} : Forest ι),
          u.rootLabel.1 = .t1 ∧ u.children = 0 := by
        intro u hu; rw [Multiset.mem_singleton.mp hu]; simp
      rw [ite_eq_left hl, ← treeBasis_def, ← leaf_def, forestBasis_zero]
    · have hS_eq : S = plantT2 S.rootLabel.2 S.rootFreq S.children := by
        rw [plantT2_def]
        have hlab : S.rootLabel = (.t2, S.rootLabel.2) := Prod.ext hSt2 rfl
        conv_lhs => rw [← DecTree.plant_eta S, hlab]
      have hkill : LinearMap.lTensor (ForestAlg ι) projLeaves
          (LinearMap.lTensor (ForestAlg ι) (plantLin (.t1, c.rootLabel.2) c.rootFreq)
            (LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, S.rootLabel.2) S.rootFreq)
              (deltaBCK (forestBasis S.children)))) = 0 := by
        refine TensorProduct.inductionOn (deltaBCK (forestBasis S.children)) (fun a b ↦ ?_)
          (fun x y hx hy ↦ by simp only [map_add, hx, hy, add_zero])
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
        induction b using forestAlg_induction_linear with
        | h0 => simp
        | hadd b₁ b₂ hb₁ hb₂ =>
          simp only [map_add, TensorProduct.tmul_add, hb₁, hb₂, add_zero]
        | hsmul G d =>
          classical
          rw [map_smul, map_smul, map_smul, TensorProduct.tmul_smul, plantLin_forestBasis,
            treeBasis_def, plantLin_forestBasis, projLeaves, liftForestLin_treeBasis]
          let inner : Forest ι := {DecTree.plant (.t2, S.rootLabel.2) S.rootFreq G}
          let outer : Forest ι := {DecTree.plant (.t1, c.rootLabel.2) c.rootFreq inner}
          have hnot : ¬ ∀ u ∈ outer, u.rootLabel.1 = .t1 ∧ u.children = 0 := by
            intro h
            have hc0 := (h _ (Multiset.mem_singleton_self _)).2
            simp [inner] at hc0
          change d • (a ⊗ₜ[ℂ] (if ∀ u ∈ outer, u.rootLabel.1 = .t1 ∧ u.children = 0
            then forestBasis outer else 0)) = 0
          rw [ite_eq_right hnot, TensorProduct.tmul_zero, smul_zero]
      conv_lhs => rw [hc_eq, hS, deltaBCK_plantT1, ← treeBasis_def, hS_eq, deltaBCK_plantT2,
        map_add, map_add, hkill, zero_add, LinearMap.lTensor_tmul, ← forestBasis_zero,
        plantLin_forestBasis, ← leaf_def, ← hS_eq, LinearMap.lTensor_tmul, projLeaves,
        liftForestLin_treeBasis]
      classical
      have hl : ∀ u ∈ ({leaf c.rootLabel.2 c.rootFreq} : Forest ι),
          u.rootLabel.1 = .t1 ∧ u.children = 0 := by
        intro u hu; rw [Multiset.mem_singleton.mp hu]; simp [leaf_def]
      rw [ite_eq_left hl, ← treeBasis_def, hS, treeBasis_def]
  have hF : LinearMap.lTensor (ForestAlg ι) projLeaves (deltaBCK (forestBasis T.children)) =
      forestBasis (upperForest T) ⊗ₜ[ℂ]
        forestBasis (T.children.map fun c ↦ leaf c.rootLabel.2 c.rootFreq) := by
    rw [upperForest_def]
    generalize T.children = F at hchild
    induction F using Multiset.induction_on with
    | empty =>
      classical
      rw [forestBasis_zero, deltaBCK_one, LinearMap.lTensor_tmul, ← forestBasis_zero, projLeaves,
        liftForestLin_forestBasis]
      simp
    | cons c F' ih =>
      have hmul : ∀ u v : ForestAlg ι ⊗[ℂ] ForestAlg ι,
          LinearMap.lTensor (ForestAlg ι) projLeaves (u * v) =
            LinearMap.lTensor (ForestAlg ι) projLeaves u *
              LinearMap.lTensor (ForestAlg ι) projLeaves v := by
        intro u v
        refine TensorProduct.inductionOn u (fun a₁ b₁ ↦ ?_)
          (fun x y hx hy ↦ by rw [add_mul, map_add, hx, hy, map_add, add_mul])
        refine TensorProduct.inductionOn v (fun a₂ b₂ ↦ ?_)
          (fun x y hx hy ↦ by rw [mul_add, map_add, hx, hy, map_add, mul_add])
        simp [Algebra.TensorProduct.tmul_mul_tmul, projLeaves_mul]
      rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, hmul, ← treeBasis_def,
        hchild c (Multiset.mem_cons_self c F'),
        ih (fun x hx ↦ hchild x (Multiset.mem_cons_of_mem hx)),
        Algebra.TensorProduct.tmul_mul_tmul, Multiset.add_bind, Multiset.singleton_bind,
        Multiset.map_add, Multiset.map_singleton, ← forestBasis_add, treeBasis_def,
        ← forestBasis_add]
  conv_lhs => rw [hT_eq, deltaBCK_plantT2, map_add]
  rw [LinearMap.lTensor_tmul, projA_one, TensorProduct.tmul_zero, add_zero]
  have hpush : LinearMap.lTensor (ForestAlg ι) projA
      (LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, T.rootLabel.2) T.rootFreq)
        (deltaBCK (forestBasis T.children))) =
      LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, T.rootLabel.2) T.rootFreq)
        (LinearMap.lTensor (ForestAlg ι) projLeaves (deltaBCK (forestBasis T.children))) := by
    refine TensorProduct.inductionOn (deltaBCK (forestBasis T.children)) (fun a b ↦ by
      simp [projA_plantLin_t2])
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
  rw [hpush, hF, LinearMap.lTensor_tmul, plantLin_forestBasis, rootCorolla_def]
  have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
  rw [hlab]

/-- Order-1 arborification cut identity for alternating $\mathfrak{t}_2$-rooted trees
(`arXiv:2511.07838`, Section 5, base case $\ell = 1$ of Proposition `Taylor_phi`):
$(\mathrm{id} \otimes \mathfrak{a}_1)\Delta_{\mathrm{BCK}} T =
\mathrm{upperForest}(T) \otimes [T_r]$. -/
theorem lTensor_arboOrd_one_deltaBCK {ι : Type*} {T : DecTree ι}
    (ht2 : T.rootLabel.1 = .t2) (halt : IsAlternatingTree T) :
    LinearMap.lTensor (ForestAlg ι) (arboOrd 1) (deltaBCK (treeBasis T)) =
      forestBasis (upperForest T) ⊗ₜ[ℂ] wordBasis [rootCorolla T] := by
  let singleLetter : ForestAlg ι →ₗ[ℂ] WordAlg ι :=
    concatLin ∘ₗ (TensorProduct.mk ℂ (ForestAlg ι) (WordAlg ι)).flip emptyWord
  have hcomp : arboOrd (ι := ι) 1 = singleLetter ∘ₗ projA := by
    apply LinearMap.ext
    intro x
    exact arboOrd_one_eq_concat_projA x
  rw [hcomp, LinearMap.lTensor_comp, LinearMap.comp_apply,
    lTensor_projA_deltaBCK_of_isAlternating ht2 halt, LinearMap.lTensor_tmul]
  simp [singleLetter, emptyWord_def]

/-! ### 3. Proposition `partial_t_pi` for oscillatory integrals $\Pi$ -/

/-- Linear extension $(\Pi \cdot)(t) : \mathcal{H} \to \mathbb{C}$ of the oscillatory integral map
to `ForestAlg ι`. -/
noncomputable def oscLin {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (t : ℝ) : ForestAlg ι →ₗ[ℂ] ℂ :=
  liftForestLin fun F ↦ forestOsc ω μ F t

@[simp]
theorem oscLin_forestBasis {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (t : ℝ) (F : Forest ι) :
    oscLin ω μ t (forestBasis F) = forestOsc ω μ F t := by
  simp [oscLin]

/-- Linear map sending a single tree $T$ to $-i\,\mu(T)\, e^{i t \mathscr{F}(T)}$ (and $0$ on
empty or multi-tree forests), used in Proposition `partial_t_pi`. -/
noncomputable def corollaOscDerivLin {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (t : ℝ) : ForestAlg ι →ₗ[ℂ] ℂ :=
  liftForestLin fun F ↦ by
    classical
    exact if h : ∃ T : DecTree ι, F = {T} then
      -Complex.I * μ h.choose.rootLabel.2 h.choose.rootFreq *
        Complex.exp (Complex.I * (t : ℂ) * (evalTreePhase ω h.choose : ℂ))
    else 0

@[simp]
theorem corollaOscDerivLin_treeBasis {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (t : ℝ) (T : DecTree ι) :
    corollaOscDerivLin ω μ t (treeBasis T) =
      -Complex.I * μ T.rootLabel.2 T.rootFreq *
        Complex.exp (Complex.I * (t : ℂ) * (evalTreePhase ω T : ℂ)) := by
  classical
  rw [treeBasis_def, corollaOscDerivLin, liftForestLin_forestBasis]
  have hex : ∃ T' : DecTree ι, ({T} : Forest ι) = {T'} := ⟨T, rfl⟩
  rw [dite_eq_left hex]
  have hEq : hex.choose = T := (Multiset.singleton_inj.mp hex.choose_spec).symm
  rw [hEq]

/-- **Proposition `partial_t_pi`** (`arXiv:2511.07838`, Section 5): for every forest
$F \in \mathcal{H}_2$ of alternating trees,
$$\partial_t (\Pi F)(t) = -i \left( (\Pi \cdot)(t) \otimes |\nabla|^\alpha(\cdot)
e^{i t \mathscr{F}(\cdot)} \right) (\mathrm{id} \otimes P_A) \Delta_{\mathrm{BCK}} F.$$ -/
theorem hasDerivAt_forestOsc_eq_deltaBCK {ι : Type*}
    (ω : EdgeLabel → SymFreq ι → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {F : Forest ι} (hH2 : IsForestH2 F) (halt : ∀ T ∈ F, IsAlternatingTree T) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ forestOsc ω μ F s)
      (evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t)
        (LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (forestBasis F)))) t := by
  induction F using Multiset.induction_on with
  | empty =>
    simp only [forestOsc_zero, forestBasis_zero, deltaBCK_one, LinearMap.lTensor_tmul, projA_one,
      TensorProduct.tmul_zero, map_zero]
    exact hasDerivAt_const t (1 : ℂ)
  | cons T F' ih =>
    rw [← Multiset.singleton_add] at hH2 halt ⊢
    rcases isForestH2_add.mp hH2 with ⟨hT_H2, hF'_H2⟩
    have ht2 : T.rootLabel.1 = .t2 :=
      (isForestH2_iff _).mp hT_H2 T (Multiset.mem_singleton_self T)
    have hT_alt : IsAlternatingTree T := halt T (Multiset.mem_add.mpr (Or.inl (by simp)))
    have hF'_alt : ∀ S ∈ F', IsAlternatingTree S := fun S hS ↦
      halt S (Multiset.mem_add.mpr (Or.inr hS))
    have hT_ch : ∀ c ∈ T.children, c.rootLabel.1 = .t1 := by
      have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
        rw [plantT2_def]
        have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
        conv_lhs => rw [← DecTree.plant_eta T, hlab]
      rw [hT_eq, isAlternatingTree_plantT2] at hT_alt
      exact fun c hc ↦ (hT_alt c hc).1
    have hdT : HasDerivAt (fun s : ℝ ↦ treeOsc ω μ T s)
        (evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t)
          (LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (treeBasis T)))) t := by
      rw [lTensor_projA_deltaBCK_of_isAlternating ht2 hT_alt, evalPair_tmul, oscLin_forestBasis,
        corollaOscDerivLin_treeBasis]
      have hlab : (rootCorolla T).rootLabel = T.rootLabel := by simp [rootCorolla_def]
      have hfrq : (rootCorolla T).rootFreq = T.rootFreq := by simp [rootCorolla_def]
      rw [hlab, hfrq]
      convert hasDerivAt_treeOsc_of_t2 ω μ ht2 hT_ch t using 1
      ring
    have hdF' := ih hF'_H2 hF'_alt
    have hfun : (fun s : ℝ ↦ forestOsc ω μ ({T} + F') s) =
        fun s : ℝ ↦ treeOsc ω μ T s * forestOsc ω μ F' s := by
      ext s
      rw [forestOsc_add, forestOsc_singleton]
    rw [hfun]
    have hprod := hdT.mul hdF'
    have hmul_eq :
        evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t)
            (LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (forestBasis ({T} + F')))) =
          evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t)
              (LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (treeBasis T))) *
            forestOsc ω μ F' t +
          treeOsc ω μ T t *
            evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t)
              (LinearMap.lTensor (ForestAlg ι) projA (deltaBCK (forestBasis F'))) := by
      rw [forestBasis_add, deltaBCK_mul, lTensor_projA_mul,
        rightEpsZero_deltaBCK_of_isForestH2 hT_H2, rightEpsZero_deltaBCK_of_isForestH2 hF'_H2,
        map_add, ← treeBasis_def]
      have hpair_right : ∀ (u : ForestAlg ι ⊗[ℂ] ForestAlg ι) (G : Forest ι),
          evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t)
              (u * (forestBasis G ⊗ₜ[ℂ] (1 : ForestAlg ι))) =
            evalPair (oscLin ω μ t) (corollaOscDerivLin ω μ t) u * forestOsc ω μ G t := by
        intro u G
        refine TensorProduct.inductionOn u (fun a b ↦ ?_)
          (fun x y hx hy ↦ by rw [add_mul, map_add, map_add, hx, hy, add_mul])
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, evalPair_tmul, evalPair_tmul]
        have hosc_mul : oscLin ω μ t (a * forestBasis G) = oscLin ω μ t a * forestOsc ω μ G t := by
          induction a using forestAlg_induction_linear with
          | h0 => simp
          | hadd a₁ a₂ ha₁ ha₂ => rw [add_mul, map_add, ha₁, ha₂, map_add, add_mul]
          | hsmul H c =>
            rw [smul_mul_assoc, ← forestBasis_add, map_smul, map_smul, oscLin_forestBasis,
              oscLin_forestBasis, forestOsc_add, smul_eq_mul, smul_eq_mul, mul_assoc]
        rw [hosc_mul]; ring
      rw [hpair_right _ F', mul_comm (treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι)),
        treeBasis_def, hpair_right _ {T}, forestOsc_singleton, mul_comm _ (treeOsc ω μ T t)]
    rwa [← hmul_eq] at hprod

/-- Counterexample to the printed swapped tensor factor `(1 ⊗ ∏_{j ≠ ℓ} T_j)` in the proof of
Proposition `partial_t_pi` (`arXiv:2511.07838`, Section 5, line 3702): on the two-tree forest
`F = {T, T}` with `T = plantT2 .pos 0 0`, zero phases `ω ≡ 0`, and unit multiplier `μ ≡ 1`, the
true derivative of `forestOsc ω μ {T, T} t = -t^2` at `t = 1` equals `-2`, matching
`(id ⊗ P_A) Δ_BCK ({T, T}) = 2 • (T ⊗ T)`, whereas replacing `(T ⊗ 1)` by `(1 ⊗ T)` produces
`2 • (1 ⊗ {T, T})`, which both differs as a tensor and evaluates under
`evalPair (oscLin ω μ 1) (corollaOscDerivLin ω μ 1)` to `0 ≠ -2`. -/
theorem partial_t_pi_printed_swap_counterexample :
    let T : DecTree Unit := plantT2 .pos 0 0
    let F : Forest Unit := ({T} : Forest Unit) + {T}
    let ω : EdgeLabel → SymFreq Unit → ℝ := fun _ _ ↦ 0
    let μ : EdgeParity → SymFreq Unit → ℂ := fun _ _ ↦ 1
    let printedTensor : ForestAlg Unit ⊗[ℂ] ForestAlg Unit :=
      (LinearMap.lTensor (ForestAlg Unit) projA (deltaBCK (treeBasis T))) *
          ((1 : ForestAlg Unit) ⊗ₜ[ℂ] treeBasis T) +
        ((1 : ForestAlg Unit) ⊗ₜ[ℂ] treeBasis T) *
          (LinearMap.lTensor (ForestAlg Unit) projA (deltaBCK (treeBasis T)))
    HasDerivAt (fun s : ℝ ↦ forestOsc ω μ F s) (-2 : ℂ) 1 ∧
      evalPair (oscLin ω μ 1) (corollaOscDerivLin ω μ 1)
          (LinearMap.lTensor (ForestAlg Unit) projA (deltaBCK (forestBasis F))) = -2 ∧
      evalPair (oscLin ω μ 1) (corollaOscDerivLin ω μ 1) printedTensor = 0 ∧
      printedTensor ≠ LinearMap.lTensor (ForestAlg Unit) projA (deltaBCK (forestBasis F)) := by
  intro T F ω μ printedTensor
  have hT_t2 : T.rootLabel.1 = .t2 := by simp [T, plantT2_def]
  have hT_alt : IsAlternatingTree T := by simp [T, isAlternatingTree_plantT2]
  have hT_H2 : IsForestH2 ({T} : Forest Unit) := by
    rw [isForestH2_iff]; intro U hU; rw [Multiset.mem_singleton.mp hU]; exact hT_t2
  have hF_H2 : IsForestH2 F := isForestH2_add.mpr ⟨hT_H2, hT_H2⟩
  have hF_alt : ∀ U ∈ F, IsAlternatingTree U := fun U hU ↦ by
    rcases Multiset.mem_add.mp hU with h | h <;> rw [Multiset.mem_singleton.mp h] <;> exact hT_alt
  have hT_osc : ∀ s : ℝ, treeOsc ω μ T s = -Complex.I * (s : ℂ) := fun s ↦ by
    simp [T, treeOsc_plantT2, forestOsc_zero, ω, μ]
  have hT_phase : evalTreePhase ω T = 0 := by
    simp [T, plantT2_def, evalTreePhase_plant, ω]
  have hdeltaT : LinearMap.lTensor (ForestAlg Unit) projA (deltaBCK (treeBasis T)) =
      (1 : ForestAlg Unit) ⊗ₜ[ℂ] treeBasis T := by
    rw [lTensor_projA_deltaBCK_of_isAlternating hT_t2 hT_alt]
    have hu : upperForest T = 0 := by simp [T, plantT2_def, upperForest_def]
    have hr : rootCorolla T = T := by simp [T, plantT2_def, rootCorolla_def]
    rw [hu, hr, forestBasis_zero]
  have hdeltaF : LinearMap.lTensor (ForestAlg Unit) projA (deltaBCK (forestBasis F)) =
      treeBasis T ⊗ₜ[ℂ] treeBasis T + treeBasis T ⊗ₜ[ℂ] treeBasis T := by
    rw [show F = {T} + {T} from rfl, forestBasis_add, deltaBCK_mul, lTensor_projA_mul,
      rightEpsZero_deltaBCK_of_isForestH2 hT_H2, ← treeBasis_def, hdeltaT,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  have htrue : evalPair (oscLin ω μ 1) (corollaOscDerivLin ω μ 1)
      (LinearMap.lTensor (ForestAlg Unit) projA (deltaBCK (forestBasis F))) = -2 := by
    rw [hdeltaF, map_add, evalPair_tmul, treeBasis_def, oscLin_forestBasis, ← treeBasis_def,
      corollaOscDerivLin_treeBasis, forestOsc_singleton, hT_osc, hT_phase]
    simp only [μ, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero,
      mul_one]
    linear_combination 2 * Complex.I_sq
  have hprint_eval : evalPair (oscLin ω μ 1) (corollaOscDerivLin ω μ 1) printedTensor = 0 := by
    have hnot : ¬ ∃ U : DecTree Unit, F = {U} := by
      rintro ⟨U, hU⟩
      have hc := congrArg Multiset.card hU
      simp [F] at hc
    have hcorF : corollaOscDerivLin ω μ 1 (treeBasis T * treeBasis T) = 0 := by
      rw [treeBasis_def, ← forestBasis_add,
        show ({T} : Forest Unit) + {T} = F from rfl,
        corollaOscDerivLin, liftForestLin_forestBasis]
      exact dite_eq_right hnot
    dsimp only [printedTensor]
    rw [hdeltaT, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add, evalPair_tmul, hcorF,
      mul_zero, add_zero]
  refine ⟨?_, htrue, hprint_eval, fun heq ↦ by
    have hv := congrArg (evalPair (oscLin ω μ 1) (corollaOscDerivLin ω μ 1)) heq
    rw [hprint_eval, htrue] at hv; norm_num at hv⟩
  simpa only [htrue] using hasDerivAt_forestOsc_eq_deltaBCK ω μ hF_H2 hF_alt 1

end Papers.arxiv_2511_07838
