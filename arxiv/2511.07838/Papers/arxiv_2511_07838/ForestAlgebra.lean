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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2511_07838.DecoratedTrees
public import Papers.arxiv_2511_07838.OscillatoryIntegrals
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Forest Algebra $\mathcal{H}$, BCK Coproduct $\Delta_{\mathrm{BCK}}$, and Grafting Operators

This module formalizes the commutative forest algebra $\mathcal{H}$ (`ForestAlg`), the letter
projection $P_A$ (`projA`), the empty-forest counit (`epsZero`), the Butcher–Connes–Kreimer
coproduct $\Delta_{\mathrm{BCK}} : \mathcal{H} \to \mathcal{H}_2 \otimes \mathcal{H}$
(`\eqref{BCK_new}`, `\eqref{mult_Delta}`), the leaf-grafting product $\curvearrowright$
(`\eqref{grafting_a}`), its derivation adjoint $\curvearrowright^*$ (Section 3), and the concrete
Section 3 cubic NLS examples.

## Main declarations

- `ForestAlg`, `forestBasis`, `treeBasis`, `liftForestLin`, `plantLin`: commutative forest algebra
  $\mathcal{H} = \mathrm{AddMonoidAlgebra}\,\mathbb{C}\,(\mathrm{Forest}\,\iota)$ and linear
  grafting operators $\mathcal{I}_o(\lambda_k \cdot)$.
- `epsZero`, `projA`, `projA_mul`: empty-forest augmentation $\varepsilon_0$ and corolla-letter
  projection $P_A$ satisfying $P_A(uv) = \varepsilon_0(v) P_A(u) + \varepsilon_0(u) P_A(v)$.
- `deltaBCK`, `deltaBCK_plantT1`, `deltaBCK_plantT2`, `deltaBCK_mul`: BCK coproduct
  $\Delta_{\mathrm{BCK}}$ (`\eqref{BCK_new}`, `\eqref{mult_Delta}`), $\mathcal{H}_2$ left-factor
  invariance `deltaBCK_mem_leftH2`, and the counit identity
  `rightEpsZero_deltaBCK_of_isForestH2`.
- `graftAdj`, `graftAdj_plantT1`, `graftAdj_plantT2`, `graftAdj_mul`, `graftAdj_of_isLetter`:
  derivation adjoint $\curvearrowright^*$.
- `graftTree`, `graftForest`, `graftTree_leaf`, `graftTree_plantT2`: leaf-grafting product
  $\curvearrowright$ (`\eqref{grafting_a}`).
- `deltaBCK_nlsCorolla`, `deltaBCK_nlsT2Inner`, `graftTree_nlsCorolla`: Section 3 NLS examples.

## Source correspondence

- BCK coproduct `\eqref{BCK_new}`, `\eqref{mult_Delta}` and examples (`arXiv:2511.07838`,
  Section 3): `deltaBCK`, `deltaBCK_nlsCorolla`, `deltaBCK_nlsT2Inner`.
- Grafting product `\eqref{grafting_a}`, adjoint $\curvearrowright^*$, and example
  (`arXiv:2511.07838`, Section 3): `graftTree`, `graftForest`, `graftAdj`, `graftTree_nlsCorolla`.

## Formalization Notes

- In Section 3 (`arXiv:2511.07838`, lines 3054–3055), the derivation rule for $\curvearrowright^*$
  is printed with `(F_2 \otimes \mathbf{1})` and `(F_1 \otimes \mathbf{1})` instead of
  `(\mathbf{1} \otimes F_2)` and `(\mathbf{1} \otimes F_1)`. The right-factor convention
  `(\mathbf{1} \otimes F_2)` is required for grafting duality, Proposition `co-asso`, and the
  shuffle-morphism property of arborification $\mathfrak{a}$.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Forest algebra $\mathcal{H}$, augmentation $\varepsilon_0$, and projection $P_A$ -/

/-- Commutative $\mathbb{C}$-algebra $\mathcal{H}$ of unordered forests of decorated trees,
realized as `AddMonoidAlgebra ℂ (Forest ι)`. -/
abbrev ForestAlg (ι : Type*) := AddMonoidAlgebra ℂ (Forest ι)

/-- Basis vector of a forest $F \in H$ in `ForestAlg ι`. -/
noncomputable def forestBasis {ι : Type*} (F : Forest ι) : ForestAlg ι :=
  AddMonoidAlgebra.single F (1 : ℂ)

theorem forestBasis_def {ι : Type*} (F : Forest ι) :
    forestBasis F = AddMonoidAlgebra.single F (1 : ℂ) := by rfl

/-- Basis vector of a single decorated tree $T \in \mathcal{T}$ in `ForestAlg ι`. -/
noncomputable def treeBasis {ι : Type*} (T : DecTree ι) : ForestAlg ι :=
  forestBasis ({T} : Forest ι)

theorem treeBasis_def {ι : Type*} (T : DecTree ι) :
    treeBasis T = forestBasis ({T} : Forest ι) := by rfl

@[simp]
theorem forestBasis_zero {ι : Type*} : forestBasis (0 : Forest ι) = 1 := by
  rw [forestBasis_def]; rfl

@[simp]
theorem forestBasis_add {ι : Type*} (F₁ F₂ : Forest ι) :
    forestBasis (F₁ + F₂) = forestBasis F₁ * forestBasis F₂ := by
  simp [forestBasis_def, AddMonoidAlgebra.single_mul_single]

/-- Linear lift of a map `f : Forest ι → M` on basis forests to `ForestAlg ι →ₗ[ℂ] M`. -/
noncomputable def liftForestLin {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : Forest ι → M) : ForestAlg ι →ₗ[ℂ] M :=
  (Finsupp.lsum ℂ fun F : Forest ι ↦ LinearMap.toSpanSingleton ℂ M (f F)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp]
theorem liftForestLin_single {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : Forest ι → M) (F : Forest ι) (c : ℂ) :
    liftForestLin f (AddMonoidAlgebra.single F c) = c • f F := by
  simp [liftForestLin]

@[simp]
theorem liftForestLin_forestBasis {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : Forest ι → M) (F : Forest ι) :
    liftForestLin f (forestBasis F) = f F := by
  simp [forestBasis_def]

@[simp]
theorem liftForestLin_treeBasis {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : Forest ι → M) (T : DecTree ι) :
    liftForestLin f (treeBasis T) = f ({T} : Forest ι) := by
  simp [treeBasis_def]

/-- Linear induction principle on `ForestAlg ι`. -/
theorem forestAlg_induction_linear {ι : Type*} {P : ForestAlg ι → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (F : Forest ι) (c : ℂ), P (c • forestBasis F)) (x : ForestAlg ι) : P x := by
  rw [← AddMonoidAlgebra.ofCoeff_coeff x]
  induction x.coeff using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => simpa [AddMonoidAlgebra.ofCoeff_add] using hadd _ _ hf hg
  | single F c =>
    have hEq : AddMonoidAlgebra.ofCoeff (Finsupp.single F c) = c • forestBasis F := by
      rw [forestBasis_def, AddMonoidAlgebra.smul_single', mul_one]
      exact AddMonoidAlgebra.ofCoeff_single F c
    rw [hEq]
    exact hsmul F c

/-- Two `ℂ`-linear maps out of `ForestAlg ι` are equal if they agree on all `forestBasis F`. -/
theorem forestAlg_linearMap_ext {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : ForestAlg ι →ₗ[ℂ] M} (h : ∀ F : Forest ι, f (forestBasis F) = g (forestBasis F)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hsmul F c => simp [h F]

/-- Linear tree-planting operator $\mathcal{I}_o(\lambda_k \cdot) : \mathcal{H} \to \mathcal{H}$. -/
noncomputable def plantLin {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) :
    ForestAlg ι →ₗ[ℂ] ForestAlg ι :=
  liftForestLin fun F ↦ treeBasis (DecTree.plant o k F)

@[simp]
theorem plantLin_forestBasis {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (F : Forest ι) :
    plantLin o k (forestBasis F) = treeBasis (DecTree.plant o k F) := by
  simp [plantLin]

/-- Empty-forest augmentation $\varepsilon_0 : \mathcal{H} \to \mathbb{C}$ picking out the
coefficient of the empty forest $\mathbf{1}$. -/
noncomputable def epsZero {ι : Type*} : ForestAlg ι →ₗ[ℂ] ℂ :=
  liftForestLin fun F ↦ by
    classical exact if F = 0 then 1 else 0

@[simp]
theorem epsZero_one {ι : Type*} : epsZero (1 : ForestAlg ι) = 1 := by
  rw [← forestBasis_zero, epsZero, liftForestLin_forestBasis]
  simp

theorem epsZero_forestBasis {ι : Type*} (F : Forest ι) :
    epsZero (forestBasis F) = by classical exact if F = 0 then 1 else 0 := by
  simp [epsZero]

@[simp]
theorem epsZero_treeBasis {ι : Type*} (T : DecTree ι) : epsZero (treeBasis T) = 0 := by
  classical
  rw [treeBasis_def, epsZero_forestBasis]
  simp

@[simp]
theorem epsZero_plantLin {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) (x : ForestAlg ι) :
    epsZero (plantLin o k x) = 0 := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hsmul F c => simp

theorem epsZero_mul {ι : Type*} (x y : ForestAlg ι) :
    epsZero (x * y) = epsZero x * epsZero y := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]
  | hsmul F₁ c₁ =>
    induction y using forestAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
    | hsmul F₂ c₂ =>
      classical
      rw [smul_mul_smul_comm, ← forestBasis_add, map_smul, map_smul, map_smul,
        epsZero_forestBasis, epsZero_forestBasis, epsZero_forestBasis]
      by_cases h1 : F₁ = 0 <;> by_cases h2 : F₂ = 0 <;> simp [h1, h2]

/-- Projection $P_A : \mathcal{H} \to \mathcal{H}$ retaining single corolla letters $T \in A$ and
annihilating the empty forest, multi-tree forests, and non-letter trees. -/
noncomputable def projA {ι : Type*} : ForestAlg ι →ₗ[ℂ] ForestAlg ι :=
  liftForestLin fun F ↦ by
    classical
    exact if h : ∃ T : DecTree ι, F = {T} ∧ IsLetter T then forestBasis F else 0

/-- Action of `projA` on a basis forest `forestBasis F`. -/
theorem projA_forestBasis {ι : Type*} (F : Forest ι) :
    projA (forestBasis F) = by
      classical
      exact if ∃ T : DecTree ι, F = {T} ∧ IsLetter T then forestBasis F else 0 := by
  classical
  rw [projA, liftForestLin_forestBasis]
  by_cases h : ∃ T : DecTree ι, F = {T} ∧ IsLetter T
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

@[simp]
theorem projA_one {ι : Type*} : projA (1 : ForestAlg ι) = 0 := by
  classical
  rw [← forestBasis_zero, projA, liftForestLin_forestBasis]
  simp

theorem projA_treeBasis {ι : Type*} (T : DecTree ι) :
    projA (treeBasis T) = by classical exact if IsLetter T then treeBasis T else 0 := by
  classical
  rw [treeBasis_def, projA, liftForestLin_forestBasis]
  by_cases h : IsLetter T
  · rw [dite_eq_left ⟨T, rfl, h⟩, ite_eq_left h]
  · have hne : ¬ ∃ T' : DecTree ι, ({T} : Forest ι) = {T'} ∧ IsLetter T' := by
      rintro ⟨T', heq, hT'⟩
      have hEq : T = T' := by simpa using heq
      exact h (hEq ▸ hT')
    rw [dite_eq_right hne, ite_eq_right h]

/-- Key derivation law of $P_A$ with respect to $\varepsilon_0$:
$P_A(x y) = \varepsilon_0(y)\, P_A(x) + \varepsilon_0(x)\, P_A(y)$. -/
theorem projA_mul {ι : Type*} (x y : ForestAlg ι) :
    projA (x * y) = epsZero y • projA x + epsZero x • projA y := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ =>
    simp only [add_mul, map_add, hx₁, hx₂, smul_add, add_smul]
    abel
  | hsmul F₁ c₁ =>
    induction y using forestAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ =>
      simp only [mul_add, map_add, hy₁, hy₂, smul_add, add_smul]
      abel
    | hsmul F₂ c₂ =>
      classical
      rw [smul_mul_smul_comm, ← forestBasis_add, map_smul, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      have hsc1 : (c₂ * epsZero (forestBasis F₂)) • (c₁ • projA (forestBasis F₁)) =
          (c₁ * c₂) • (epsZero (forestBasis F₂) • projA (forestBasis F₁)) := by
        rw [smul_smul, smul_smul]; congr 1; ring
      have hsc2 : (c₁ * epsZero (forestBasis F₁)) • (c₂ • projA (forestBasis F₂)) =
          (c₁ * c₂) • (epsZero (forestBasis F₁) • projA (forestBasis F₂)) := by
        rw [smul_smul, smul_smul]; congr 1; ring
      rw [hsc1, hsc2, ← smul_add]
      congr 1
      by_cases h1 : F₁ = 0
      · subst h1
        rw [zero_add, forestBasis_zero, projA_one, epsZero_one]
        simp
      · by_cases h2 : F₂ = 0
        · subst h2
          rw [add_zero, forestBasis_zero, projA_one, epsZero_one]
          simp
        · have he1 : epsZero (forestBasis F₁) = 0 := by rw [epsZero_forestBasis]; simp [h1]
          have he2 : epsZero (forestBasis F₂) = 0 := by rw [epsZero_forestBasis]; simp [h2]
          rw [he1, he2, zero_smul, zero_smul, add_zero]
          rw [projA, liftForestLin_forestBasis]
          have hcard : 2 ≤ (F₁ + F₂).card := by
            rw [Multiset.card_add]
            have hc1 : 0 < F₁.card := Multiset.card_pos.mpr h1
            have hc2 : 0 < F₂.card := Multiset.card_pos.mpr h2
            omega
          have hne : ¬ ∃ T : DecTree ι, F₁ + F₂ = {T} ∧ IsLetter T := by
            rintro ⟨T, heq, _⟩
            have hc := congrArg Multiset.card heq
            rw [Multiset.card_singleton] at hc
            omega
          simp [hne]

/-! ### 2. Butcher–Connes–Kreimer coproduct $\Delta_{\mathrm{BCK}}$ -/

/-- Recursive BCK coproduct on a single decorated tree (`\eqref{BCK_new}`). -/
noncomputable def deltaBCKTree {ι : Type*} (T : DecTree ι) :
    ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  DecTree.fold
    (fun o k cs ↦
      let childProd : ForestAlg ι ⊗[ℂ] ForestAlg ι := (cs.map Prod.snd).prod
      let base := LinearMap.lTensor (ForestAlg ι) (plantLin o k) childProd
      match o.1 with
      | .t1 => base
      | .t2 => base + treeBasis (DecTree.plant o k (cs.map Prod.fst)) ⊗ₜ[ℂ] (1 : ForestAlg ι))
    T

/-- Multiplicative extension of `deltaBCKTree` to forests (`\eqref{mult_Delta}`). -/
noncomputable def deltaBCKForest {ι : Type*} (F : Forest ι) :
    ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  (F.map deltaBCKTree).prod

@[simp]
theorem deltaBCKForest_zero {ι : Type*} : deltaBCKForest (0 : Forest ι) = 1 := by
  simp [deltaBCKForest]

@[simp]
theorem deltaBCKForest_singleton {ι : Type*} (T : DecTree ι) :
    deltaBCKForest ({T} : Forest ι) = deltaBCKTree T := by
  simp [deltaBCKForest]

@[simp]
theorem deltaBCKForest_add {ι : Type*} (F₁ F₂ : Forest ι) :
    deltaBCKForest (F₁ + F₂) = deltaBCKForest F₁ * deltaBCKForest F₂ := by
  simp [deltaBCKForest]

/-- Butcher–Connes–Kreimer coproduct $\Delta_{\mathrm{BCK}} : \mathcal{H} \to
\mathcal{H} \otimes \mathcal{H}$ (`\eqref{BCK_new}`, `\eqref{mult_Delta}`). -/
noncomputable def deltaBCK {ι : Type*} :
    ForestAlg ι →ₗ[ℂ] ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  liftForestLin deltaBCKForest

@[simp]
theorem deltaBCK_forestBasis {ι : Type*} (F : Forest ι) :
    deltaBCK (forestBasis F) = deltaBCKForest F := by
  simp [deltaBCK]

@[simp]
theorem deltaBCK_treeBasis {ι : Type*} (T : DecTree ι) :
    deltaBCK (treeBasis T) = deltaBCKTree T := by
  simp [treeBasis_def]

@[simp]
theorem deltaBCK_one {ι : Type*} :
    deltaBCK (1 : ForestAlg ι) = (1 : ForestAlg ι) ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
  rw [← forestBasis_zero, deltaBCK_forestBasis, deltaBCKForest_zero]
  rfl

/-- Multiplicativity `\eqref{mult_Delta}` of $\Delta_{\mathrm{BCK}}$ on $\mathcal{H}$. -/
theorem deltaBCK_mul {ι : Type*} (x y : ForestAlg ι) :
    deltaBCK (x * y) = deltaBCK x * deltaBCK y := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]
  | hsmul F₁ c₁ =>
    induction y using forestAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
    | hsmul F₂ c₂ =>
      rw [smul_mul_smul_comm, ← forestBasis_add, map_smul, map_smul, map_smul,
        deltaBCK_forestBasis, deltaBCK_forestBasis, deltaBCK_forestBasis, deltaBCKForest_add,
        smul_mul_smul_comm]

/-- First recursive identity of `\eqref{BCK_new}`:
$\Delta_{\mathrm{BCK}} \mathcal{I}_{o_1}(\lambda_k F) =
(\mathrm{id} \otimes \mathcal{I}_{o_1}(\lambda_k \cdot)) \Delta_{\mathrm{BCK}} F$. -/
theorem deltaBCK_plantT1 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    deltaBCK (treeBasis (plantT1 p k F)) =
      LinearMap.lTensor (ForestAlg ι) (plantLin (.t1, p) k) (deltaBCK (forestBasis F)) := by
  rw [deltaBCK_treeBasis, deltaBCK_forestBasis, plantT1_def, deltaBCKTree, DecTree.fold_plant]
  simp only [Multiset.map_map, Function.comp_def, deltaBCKForest]
  rfl

/-- Second recursive identity of `\eqref{BCK_new}`:
$\Delta_{\mathrm{BCK}} \mathcal{I}_{o_2}(\lambda_k F) =
(\mathrm{id} \otimes \mathcal{I}_{o_2}(\lambda_k \cdot)) \Delta_{\mathrm{BCK}} F
+ \mathcal{I}_{o_2}(\lambda_k F) \otimes \mathbf{1}$. -/
theorem deltaBCK_plantT2 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    deltaBCK (treeBasis (plantT2 p k F)) =
      LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, p) k) (deltaBCK (forestBasis F)) +
        treeBasis (plantT2 p k F) ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
  rw [deltaBCK_treeBasis, deltaBCK_forestBasis, plantT2_def, deltaBCKTree, DecTree.fold_plant]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_id', deltaBCKForest]
  rfl

/-- Linear map $(\mathrm{id} \otimes \varepsilon_0) : \mathcal{H} \otimes \mathcal{H} \to
\mathcal{H}$ extracting the component with $\mathbf{1}$ in the right tensor slot. -/
noncomputable def rightEpsZero {ι : Type*} :
    ForestAlg ι ⊗[ℂ] ForestAlg ι →ₗ[ℂ] ForestAlg ι :=
  (TensorProduct.rid ℂ (ForestAlg ι)).toLinearMap ∘ₗ
    LinearMap.lTensor (ForestAlg ι) epsZero

@[simp]
theorem rightEpsZero_tmul {ι : Type*} (x y : ForestAlg ι) :
    rightEpsZero (x ⊗ₜ[ℂ] y) = epsZero y • x := by
  simp [rightEpsZero, TensorProduct.rid_tmul]

theorem rightEpsZero_mul {ι : Type*} (u v : ForestAlg ι ⊗[ℂ] ForestAlg ι) :
    rightEpsZero (u * v) = rightEpsZero u * rightEpsZero v := by
  refine TensorProduct.inductionOn u (fun a₁ b₁ ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ by
    rw [add_mul, map_add, hu₁, hu₂, map_add, add_mul])
  refine TensorProduct.inductionOn v (fun a₂ b₂ ↦ ?_) (fun v₁ v₂ hv₁ hv₂ ↦ by
    rw [mul_add, map_add, hv₁, hv₂, map_add, mul_add])
  simp only [Algebra.TensorProduct.tmul_mul_tmul, rightEpsZero_tmul, epsZero_mul,
    smul_mul_smul_comm]

/-- On every forest $F \in \mathcal{H}_2$, the $\mathbf{1}$-component of $\Delta_{\mathrm{BCK}} F$
is $F$ itself: $(\mathrm{id} \otimes \varepsilon_0)(\Delta_{\mathrm{BCK}} F) = F$. -/
theorem rightEpsZero_deltaBCK_of_isForestH2 {ι : Type*} {F : Forest ι} (hF : IsForestH2 F) :
    rightEpsZero (deltaBCK (forestBasis F)) = forestBasis F := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons T F' ih =>
    rw [← Multiset.singleton_add] at hF ⊢
    rcases isForestH2_add.mp hF with ⟨hT, hF'⟩
    have ht2 : T.rootLabel.1 = .t2 := (isForestH2_iff _).mp hT T (Multiset.mem_singleton_self T)
    have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
      rw [plantT2_def]
      have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
      conv_lhs => rw [← DecTree.plant_eta T, hlab]
    rw [forestBasis_add, deltaBCK_mul, rightEpsZero_mul, ih hF']
    congr 1
    change rightEpsZero (deltaBCK (treeBasis T)) = treeBasis T
    conv_lhs => rw [hT_eq, deltaBCK_plantT2]
    rw [map_add, rightEpsZero_tmul, epsZero_one, one_smul]
    have hkill : rightEpsZero
        (LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, T.rootLabel.2) T.rootFreq)
          (deltaBCK (forestBasis T.children))) = 0 := by
      refine TensorProduct.inductionOn (deltaBCK (forestBasis T.children))
        (fun a b ↦ by simp) (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero])
    rw [hkill, zero_add, ← hT_eq]

/-- Subspace $\mathcal{H}_2 \subseteq \mathcal{H}$ spanned by forests of $\mathfrak{t}_2$-rooted
trees. -/
noncomputable def forestH2Submodule (ι : Type*) : Submodule ℂ (ForestAlg ι) :=
  Submodule.span ℂ {x | ∃ F : Forest ι, IsForestH2 F ∧ x = forestBasis F}

theorem forestBasis_mem_forestH2 {ι : Type*} {F : Forest ι} (hF : IsForestH2 F) :
    forestBasis F ∈ forestH2Submodule ι :=
  Submodule.subset_span ⟨F, hF, rfl⟩

/-- Subspace $\mathcal{H}_2 \otimes \mathcal{H}$ inside $\mathcal{H} \otimes \mathcal{H}$. -/
noncomputable def leftH2Submodule (ι : Type*) : Submodule ℂ (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  Submodule.span ℂ {u | ∃ (F : Forest ι) (y : ForestAlg ι), IsForestH2 F ∧ u = forestBasis F ⊗ₜ y}

private lemma leftH2_mul_mem {ι : Type*} {u v : ForestAlg ι ⊗[ℂ] ForestAlg ι}
    (hu : u ∈ leftH2Submodule ι) (hv : v ∈ leftH2Submodule ι) :
    u * v ∈ leftH2Submodule ι := by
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

private lemma leftH2_lTensor_mem {ι : Type*} (f : ForestAlg ι →ₗ[ℂ] ForestAlg ι)
    {u : ForestAlg ι ⊗[ℂ] ForestAlg ι} (hu : u ∈ leftH2Submodule ι) :
    LinearMap.lTensor (ForestAlg ι) f u ∈ leftH2Submodule ι := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨F, y, hF, rfl⟩
    exact Submodule.subset_span ⟨F, f y, hF, rfl⟩
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Every element in the image of $\Delta_{\mathrm{BCK}}$ lies in $\mathcal{H}_2 \otimes
\mathcal{H}$ (`arXiv:2511.07838`, Section 3). -/
theorem deltaBCK_mem_leftH2 {ι : Type*} (x : ForestAlg ι) :
    deltaBCK x ∈ leftH2Submodule ι := by
  have htree : ∀ T : DecTree ι, deltaBCK (treeBasis T) ∈ leftH2Submodule ι := fun T ↦ by
    induction T using DecTree.induction with
    | hplant o k F ih =>
      have hF : deltaBCK (forestBasis F) ∈ leftH2Submodule ι := by
        induction F using Multiset.induction_on with
        | empty =>
          rw [forestBasis_zero, deltaBCK_one]
          exact Submodule.subset_span ⟨0, 1, isForestH2_zero, rfl⟩
        | cons c F' ihF =>
          rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul]
          exact leftH2_mul_mem (ih c (Multiset.mem_cons_self c F'))
            (ihF fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
      rcases o with ⟨ty, p⟩
      cases ty with
      | t1 =>
        rw [← plantT1_def, deltaBCK_plantT1]
        exact leftH2_lTensor_mem _ hF
      | t2 =>
        rw [← plantT2_def, deltaBCK_plantT2]
        refine Submodule.add_mem _ (leftH2_lTensor_mem _ hF) ?_
        refine Submodule.subset_span ⟨{plantT2 p k F}, 1, ?_, rfl⟩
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
      exact Submodule.subset_span ⟨0, 1, isForestH2_zero, rfl⟩
    | cons T F' ihF =>
      rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul]
      exact leftH2_mul_mem (htree T) ihF

/-! ### 3. Derivation adjoint $\curvearrowright^*$ and leaf-grafting product $\curvearrowright$ -/

private noncomputable def derivList {ι : Type*} :
    List (DecTree ι × (ForestAlg ι ⊗[ℂ] ForestAlg ι)) → ForestAlg ι ⊗[ℂ] ForestAlg ι
  | [] => 0
  | (c, δc) :: rest =>
      δc * ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (Multiset.ofList (rest.map Prod.fst))) +
        ((1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis c) * derivList rest

private lemma derivList_perm {ι : Type*}
    {l₁ l₂ : List (DecTree ι × (ForestAlg ι ⊗[ℂ] ForestAlg ι))} (h : l₁.Perm l₂) :
    derivList l₁ = derivList l₂ := by
  induction h with
  | nil => rfl
  | cons p h' ih =>
    rcases p with ⟨c, δc⟩
    simp only [derivList, ih]
    have hms : Multiset.ofList (List.map Prod.fst _) = Multiset.ofList (List.map Prod.fst _) :=
      Multiset.coe_eq_coe.mpr (h'.map Prod.fst)
    rw [hms]
  | swap p₁ p₂ l =>
    rcases p₁ with ⟨c₁, δ₁⟩
    rcases p₂ with ⟨c₂, δ₂⟩
    simp only [derivList, List.map_cons]
    have h1 : forestBasis (Multiset.ofList (c₁ :: l.map Prod.fst)) =
        treeBasis c₁ * forestBasis (Multiset.ofList (l.map Prod.fst)) := by
      rw [treeBasis_def, ← forestBasis_add]; rfl
    have h2 : forestBasis (Multiset.ofList (c₂ :: l.map Prod.fst)) =
        treeBasis c₂ * forestBasis (Multiset.ofList (l.map Prod.fst)) := by
      rw [treeBasis_def, ← forestBasis_add]; rfl
    have htm1 : ((1 : ForestAlg ι) ⊗ₜ[ℂ]
        (treeBasis c₁ * forestBasis (Multiset.ofList (l.map Prod.fst)))) =
        ((1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis c₁) *
          ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (Multiset.ofList (l.map Prod.fst))) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have htm2 : ((1 : ForestAlg ι) ⊗ₜ[ℂ]
        (treeBasis c₂ * forestBasis (Multiset.ofList (l.map Prod.fst)))) =
        ((1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis c₂) *
          ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (Multiset.ofList (l.map Prod.fst))) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h1, h2, htm1, htm2]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private noncomputable def derivMultiset {ι : Type*}
    (cs : Multiset (DecTree ι × (ForestAlg ι ⊗[ℂ] ForestAlg ι))) :
    ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  Quotient.liftOn cs derivList fun _ _ h ↦ derivList_perm h

private lemma derivMultiset_zero {ι : Type*} :
    derivMultiset (0 : Multiset (DecTree ι × (ForestAlg ι ⊗[ℂ] ForestAlg ι))) = 0 := rfl

private lemma derivMultiset_cons {ι : Type*} (c : DecTree ι) (δc : ForestAlg ι ⊗[ℂ] ForestAlg ι)
    (cs : Multiset (DecTree ι × (ForestAlg ι ⊗[ℂ] ForestAlg ι))) :
    derivMultiset ((c, δc) ::ₘ cs) =
      δc * ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (cs.map Prod.fst)) +
        ((1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis c) * derivMultiset cs :=
  Quotient.inductionOn cs fun _ ↦ rfl

private lemma derivMultiset_add {ι : Type*}
    (cs₁ cs₂ : Multiset (DecTree ι × (ForestAlg ι ⊗[ℂ] ForestAlg ι))) :
    derivMultiset (cs₁ + cs₂) =
      derivMultiset cs₁ * ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (cs₂.map Prod.fst)) +
        ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (cs₁.map Prod.fst)) * derivMultiset cs₂ := by
  induction cs₁ using Multiset.induction_on with
  | empty =>
    rw [zero_add, derivMultiset_zero, zero_mul, zero_add, Multiset.map_zero, forestBasis_zero,
      ← Algebra.TensorProduct.one_def, one_mul]
  | cons p cs ih =>
    rcases p with ⟨c, δc⟩
    rw [Multiset.cons_add, derivMultiset_cons, derivMultiset_cons, ih]
    simp only [Multiset.map_add, ← Multiset.singleton_add, Multiset.map_singleton, forestBasis_add]
    have htm1 : ((1 : ForestAlg ι) ⊗ₜ[ℂ]
        (forestBasis (cs.map Prod.fst) * forestBasis (cs₂.map Prod.fst))) =
        ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (cs.map Prod.fst)) *
          ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (cs₂.map Prod.fst)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have htm2 : ((1 : ForestAlg ι) ⊗ₜ[ℂ] (treeBasis c * forestBasis (cs.map Prod.fst))) =
        ((1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis c) *
          ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis (cs.map Prod.fst)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [treeBasis_def] at htm2 ⊢
    rw [htm1, htm2]
    ring

/-- Recursive derivation adjoint $\curvearrowright^*$ on a single decorated tree (Section 3). -/
noncomputable def graftAdjTree {ι : Type*} (T : DecTree ι) :
    ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  DecTree.fold
    (fun o k cs ↦
      let base := LinearMap.lTensor (ForestAlg ι) (plantLin o k) (derivMultiset cs)
      match o.1 with
      | .t1 => base
      | .t2 => base + treeBasis (DecTree.plant o k (cs.map Prod.fst)) ⊗ₜ[ℂ] (1 : ForestAlg ι))
    T

/-- Derivation extension of `graftAdjTree` to unordered forests. -/
noncomputable def graftAdjForest {ι : Type*} (F : Forest ι) :
    ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  derivMultiset (F.map fun c ↦ (c, graftAdjTree c))

@[simp]
theorem graftAdjForest_zero {ι : Type*} : graftAdjForest (0 : Forest ι) = 0 := by
  simp [graftAdjForest, derivMultiset_zero]

@[simp]
theorem graftAdjForest_singleton {ι : Type*} (T : DecTree ι) :
    graftAdjForest ({T} : Forest ι) = graftAdjTree T := by
  rw [graftAdjForest, Multiset.map_singleton, ← Multiset.cons_zero, derivMultiset_cons,
    derivMultiset_zero, mul_zero, add_zero, Multiset.map_zero, forestBasis_zero,
    ← Algebra.TensorProduct.one_def, mul_one]

/-- Adjoint grafting map $\curvearrowright^* : \mathcal{H} \to \mathcal{H} \otimes \mathcal{H}$
(Section 3, with the corrected right-factor derivation rule). -/
noncomputable def graftAdj {ι : Type*} :
    ForestAlg ι →ₗ[ℂ] ForestAlg ι ⊗[ℂ] ForestAlg ι :=
  liftForestLin graftAdjForest

@[simp]
theorem graftAdj_forestBasis {ι : Type*} (F : Forest ι) :
    graftAdj (forestBasis F) = graftAdjForest F := by
  simp [graftAdj]

@[simp]
theorem graftAdj_treeBasis {ι : Type*} (T : DecTree ι) :
    graftAdj (treeBasis T) = graftAdjTree T := by
  simp [treeBasis_def]

@[simp]
theorem graftAdj_one {ι : Type*} : graftAdj (1 : ForestAlg ι) = 0 := by
  rw [← forestBasis_zero, graftAdj_forestBasis, graftAdjForest_zero]

/-- Corrected derivation rule for $\curvearrowright^*$ on $\mathcal{H}$:
$\curvearrowright^*(xy) = (\curvearrowright^* x)(\mathbf{1} \otimes y)
+ (\mathbf{1} \otimes x)(\curvearrowright^* y)$. -/
theorem graftAdj_mul {ι : Type*} (x y : ForestAlg ι) :
    graftAdj (x * y) =
      graftAdj x * ((1 : ForestAlg ι) ⊗ₜ[ℂ] y) + ((1 : ForestAlg ι) ⊗ₜ[ℂ] x) * graftAdj y := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ =>
    simp only [add_mul, map_add, hx₁, hx₂, TensorProduct.tmul_add]
    ring
  | hsmul F₁ c₁ =>
    induction y using forestAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ =>
      simp only [mul_add, map_add, hy₁, hy₂, TensorProduct.tmul_add]
      ring
    | hsmul F₂ c₂ =>
      rw [smul_mul_smul_comm, ← forestBasis_add, map_smul, map_smul, map_smul,
        graftAdj_forestBasis, graftAdj_forestBasis, graftAdj_forestBasis,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_mul_smul_comm, smul_mul_smul_comm,
        ← smul_add]
      congr 1
      rw [graftAdjForest, Multiset.map_add, derivMultiset_add]
      simp [Multiset.map_map, graftAdjForest]

theorem graftAdj_plantT1 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    graftAdj (treeBasis (plantT1 p k F)) =
      LinearMap.lTensor (ForestAlg ι) (plantLin (.t1, p) k) (graftAdj (forestBasis F)) := by
  rw [graftAdj_treeBasis, graftAdj_forestBasis, plantT1_def, graftAdjTree, DecTree.fold_plant,
    graftAdjForest]
  rfl

theorem graftAdj_plantT2 {ι : Type*} (p : EdgeParity) (k : SymFreq ι) (F : Forest ι) :
    graftAdj (treeBasis (plantT2 p k F)) =
      LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, p) k) (graftAdj (forestBasis F)) +
        treeBasis (plantT2 p k F) ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
  rw [graftAdj_treeBasis, graftAdj_forestBasis, plantT2_def, graftAdjTree, DecTree.fold_plant,
    graftAdjForest]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_id']
  rfl

theorem graftAdj_leaf {ι : Type*} (p : EdgeParity) (k : SymFreq ι) :
    graftAdj (treeBasis (leaf p k)) = 0 := by
  rw [leaf_def, ← plantT1_def, graftAdj_plantT1, forestBasis_zero, graftAdj_one, map_zero]

/-- On every corolla letter $T \in A$, $\curvearrowright^* T = T \otimes \mathbf{1}$. -/
theorem graftAdj_of_isLetter {ι : Type*} {T : DecTree ι} (hT : IsLetter T) :
    graftAdj (treeBasis T) = treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
  rcases (isLetter_iff T).mp hT with ⟨ht2, hch⟩
  have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
    rw [plantT2_def]
    have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
    conv_lhs => rw [← DecTree.plant_eta T, hlab]
  have hzero : graftAdj (forestBasis T.children) = 0 := by
    generalize T.children = F at hch
    induction F using Multiset.induction_on with
    | empty => simp
    | cons c F' ih =>
      rw [← Multiset.singleton_add, forestBasis_add, graftAdj_mul]
      have ⟨hc1, hc0⟩ := hch c (Multiset.mem_cons_self c F')
      have hc_eq : c = leaf c.rootLabel.2 c.rootFreq := by
        rw [leaf_def]
        have hlab : c.rootLabel = (.t1, c.rootLabel.2) := Prod.ext hc1 rfl
        conv_lhs => rw [← DecTree.plant_eta c, hlab, hc0]
      change graftAdj (treeBasis c) * _ + _ * graftAdj (forestBasis F') = 0
      rw [hc_eq, graftAdj_leaf, ih (fun x hx ↦ hch x (Multiset.mem_cons_of_mem hx))]
      simp
  conv_lhs => rw [hT_eq, graftAdj_plantT2, hzero, map_zero, zero_add, ← hT_eq]

private noncomputable def graftChildList {ι : Type*} :
    List (DecTree ι × ForestAlg ι) → ForestAlg ι
  | [] => 0
  | (c, gc) :: rest =>
      gc * forestBasis (Multiset.ofList (rest.map Prod.fst)) +
        treeBasis c * graftChildList rest

private lemma graftChildList_perm {ι : Type*} {l₁ l₂ : List (DecTree ι × ForestAlg ι)}
    (h : l₁.Perm l₂) : graftChildList l₁ = graftChildList l₂ := by
  induction h with
  | nil => rfl
  | cons p h' ih =>
    rcases p with ⟨c, gc⟩
    simp only [graftChildList, ih]
    have hms : Multiset.ofList (List.map Prod.fst _) = Multiset.ofList (List.map Prod.fst _) :=
      Multiset.coe_eq_coe.mpr (h'.map Prod.fst)
    rw [hms]
  | swap p₁ p₂ l =>
    rcases p₁ with ⟨c₁, g₁⟩
    rcases p₂ with ⟨c₂, g₂⟩
    simp only [graftChildList, List.map_cons]
    have h1 : forestBasis (Multiset.ofList (c₁ :: l.map Prod.fst)) =
        treeBasis c₁ * forestBasis (Multiset.ofList (l.map Prod.fst)) := by
      rw [treeBasis_def, ← forestBasis_add]; rfl
    have h2 : forestBasis (Multiset.ofList (c₂ :: l.map Prod.fst)) =
        treeBasis c₂ * forestBasis (Multiset.ofList (l.map Prod.fst)) := by
      rw [treeBasis_def, ← forestBasis_add]; rfl
    rw [h1, h2]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private noncomputable def graftChildMultiset {ι : Type*}
    (cs : Multiset (DecTree ι × ForestAlg ι)) : ForestAlg ι :=
  Quotient.liftOn cs graftChildList fun _ _ h ↦ graftChildList_perm h

private lemma graftChildMultiset_zero {ι : Type*} :
    graftChildMultiset (0 : Multiset (DecTree ι × ForestAlg ι)) = 0 := rfl

private lemma graftChildMultiset_cons {ι : Type*} (c : DecTree ι) (gc : ForestAlg ι)
    (cs : Multiset (DecTree ι × ForestAlg ι)) :
    graftChildMultiset ((c, gc) ::ₘ cs) =
      gc * forestBasis (cs.map Prod.fst) + treeBasis c * graftChildMultiset cs :=
  Quotient.inductionOn cs fun _ ↦ rfl

private lemma graftChildMultiset_add {ι : Type*}
    (cs₁ cs₂ : Multiset (DecTree ι × ForestAlg ι)) :
    graftChildMultiset (cs₁ + cs₂) =
      graftChildMultiset cs₁ * forestBasis (cs₂.map Prod.fst) +
        forestBasis (cs₁.map Prod.fst) * graftChildMultiset cs₂ := by
  induction cs₁ using Multiset.induction_on with
  | empty => simp [graftChildMultiset_zero]
  | cons p cs ih =>
    rcases p with ⟨c, gc⟩
    rw [Multiset.cons_add, graftChildMultiset_cons, graftChildMultiset_cons, ih]
    simp only [Multiset.map_add, ← Multiset.singleton_add, Multiset.map_singleton, forestBasis_add,
      treeBasis_def]
    ring

/-- Leaf-grafting product $\sigma \curvearrowright \tau = \sum_{v \in L_\tau}
\sigma \curvearrowright_v \tau$ (`\eqref{grafting_a}`), attaching a $\mathfrak{t}_2$-rooted tree
$\sigma$ onto every leaf $\mathcal{I}_{(\mathfrak{t}_1, a)}(\lambda_k)$ of $\tau$ matching the
root parity and frequency of $\sigma$. -/
noncomputable def graftTree {ι : Type*} (σ τ : DecTree ι) : ForestAlg ι := by
  classical
  exact DecTree.fold
    (fun o k cs ↦
      if o.1 = .t1 ∧ cs = 0 then
        if σ.rootLabel = (.t2, o.2) ∧ σ.rootFreq = k then
          treeBasis (plantT1 o.2 k {σ})
        else 0
      else plantLin o k (graftChildMultiset cs))
    τ

/-- Derivation extension $\sigma \curvearrowright F$ of leaf grafting to unordered forests. -/
noncomputable def graftForest {ι : Type*} (σ : DecTree ι) (F : Forest ι) : ForestAlg ι :=
  graftChildMultiset (F.map fun c ↦ (c, graftTree σ c))

@[simp]
theorem graftForest_zero {ι : Type*} (σ : DecTree ι) : graftForest σ 0 = 0 := by
  simp [graftForest, graftChildMultiset_zero]

@[simp]
theorem graftForest_singleton {ι : Type*} (σ τ : DecTree ι) :
    graftForest σ ({τ} : Forest ι) = graftTree σ τ := by
  rw [graftForest, Multiset.map_singleton, ← Multiset.cons_zero, graftChildMultiset_cons,
    graftChildMultiset_zero, mul_zero, add_zero, Multiset.map_zero, forestBasis_zero, mul_one]

theorem graftForest_add {ι : Type*} (σ : DecTree ι) (F₁ F₂ : Forest ι) :
    graftForest σ (F₁ + F₂) =
      graftForest σ F₁ * forestBasis F₂ + forestBasis F₁ * graftForest σ F₂ := by
  rw [graftForest, Multiset.map_add, graftChildMultiset_add]
  simp [Multiset.map_map, graftForest]

theorem graftTree_leaf {ι : Type*} (σ : DecTree ι) (p : EdgeParity) (k : SymFreq ι) :
    graftTree σ (leaf p k) = by
      classical
      exact if σ.rootLabel = (.t2, p) ∧ σ.rootFreq = k then treeBasis (plantT1 p k {σ}) else 0 := by
  classical
  rw [leaf_def, graftTree, DecTree.fold_plant]
  simp

theorem graftTree_plantT2 {ι : Type*} (σ : DecTree ι) (p : EdgeParity) (k : SymFreq ι)
    (F : Forest ι) :
    graftTree σ (plantT2 p k F) = plantLin (.t2, p) k (graftForest σ F) := by
  classical
  rw [plantT2_def, graftTree, DecTree.fold_plant, graftForest]
  simp only [reduceCtorEq, false_and, ↓reduceIte]
  rfl

/-! ### 4. Section 3 concrete NLS examples -/

/-- Section 3 example 1: $\Delta_{\mathrm{BCK}}(\mathrm{nlsCorolla}) =
\mathrm{nlsCorolla} \otimes \mathbf{1} + \mathbf{1} \otimes \mathrm{nlsCorolla}$. -/
theorem deltaBCK_nlsCorolla {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    deltaBCK (treeBasis (nlsCorolla k₁ k₂ k₃)) =
      treeBasis (nlsCorolla k₁ k₂ k₃) ⊗ₜ[ℂ] (1 : ForestAlg ι) +
        (1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis (nlsCorolla k₁ k₂ k₃) := by
  have hleaf : ∀ (p : EdgeParity) (k : SymFreq ι),
      deltaBCK (treeBasis (leaf p k)) = (1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis (leaf p k) := by
    intro p k
    rw [leaf_def, ← plantT1_def, deltaBCK_plantT1, forestBasis_zero, deltaBCK_one,
      LinearMap.lTensor_tmul, ← forestBasis_zero, plantLin_forestBasis, ← plantT1_def]
  rw [nlsCorolla_def, deltaBCK_plantT2]
  have hF : deltaBCK (forestBasis ({leaf .conj k₁, leaf .pos k₂, leaf .pos k₃} : Forest ι)) =
      (1 : ForestAlg ι) ⊗ₜ[ℂ]
        forestBasis ({leaf .conj k₁, leaf .pos k₂, leaf .pos k₃} : Forest ι) := by
    have hsplit : ({leaf .conj k₁, leaf .pos k₂, leaf .pos k₃} : Forest ι) =
        {leaf .conj k₁} + ({leaf .pos k₂} + {leaf .pos k₃}) := rfl
    rw [hsplit, forestBasis_add, forestBasis_add, deltaBCK_mul, deltaBCK_mul]
    change deltaBCK (treeBasis _) * (deltaBCK (treeBasis _) * deltaBCK (treeBasis _)) = _
    rw [hleaf, hleaf, hleaf, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
    simp only [treeBasis_def]
  rw [hF, LinearMap.lTensor_tmul, plantLin_forestBasis, ← plantT2_def, add_comm]

/-- Section 3 example 2 (`arXiv:2511.07838`, lines 2918–3033): BCK coproduct on the order-2
$\mathfrak{t}_2$-rooted NLS tree $T$ yields the three admissible cuts
$T \otimes \mathbf{1} + \mathbf{1} \otimes T + S \otimes T_r$. -/
theorem deltaBCK_nlsT2Inner {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) :
    let ℓ₁ := -k₁ + k₂ + k₃
    let S := nlsCorolla k₁ k₂ k₃
    let Tr := nlsCorolla k₄ ℓ₁ k₅
    let T := plantT2 .pos (-k₄ + ℓ₁ + k₅) {leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅}
    deltaBCK (treeBasis T) =
      treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι) +
        (1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis T +
        treeBasis S ⊗ₜ[ℂ] treeBasis Tr := by
  intro ℓ₁ S Tr T
  have hleaf : ∀ (p : EdgeParity) (k : SymFreq ι),
      deltaBCK (treeBasis (leaf p k)) = (1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis (leaf p k) := by
    intro p k
    rw [leaf_def, ← plantT1_def, deltaBCK_plantT1, forestBasis_zero, deltaBCK_one,
      LinearMap.lTensor_tmul, ← forestBasis_zero, plantLin_forestBasis, ← plantT1_def]
  have hmid : deltaBCK (treeBasis (plantT1 .pos ℓ₁ {S})) =
      treeBasis S ⊗ₜ[ℂ] treeBasis (leaf .pos ℓ₁) +
        (1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis (plantT1 .pos ℓ₁ {S}) := by
    rw [deltaBCK_plantT1]
    change LinearMap.lTensor (ForestAlg ι) (plantLin (.t1, .pos) ℓ₁) (deltaBCK (treeBasis S)) = _
    rw [deltaBCK_nlsCorolla, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      ← forestBasis_zero, plantLin_forestBasis, ← leaf_def, treeBasis_def, plantLin_forestBasis,
      ← plantT1_def]
  have hF : deltaBCK (forestBasis ({leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅} : Forest ι)) =
      treeBasis S ⊗ₜ[ℂ] forestBasis ({leaf .conj k₄, leaf .pos ℓ₁, leaf .pos k₅} : Forest ι) +
        (1 : ForestAlg ι) ⊗ₜ[ℂ]
          forestBasis ({leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅} : Forest ι) := by
    have hsplit : ({leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅} : Forest ι) =
        {leaf .conj k₄} + ({plantT1 .pos ℓ₁ {S}} + {leaf .pos k₅}) := rfl
    have hsplit' : ({leaf .conj k₄, leaf .pos ℓ₁, leaf .pos k₅} : Forest ι) =
        {leaf .conj k₄} + ({leaf .pos ℓ₁} + {leaf .pos k₅}) := rfl
    rw [hsplit, hsplit', forestBasis_add, forestBasis_add, forestBasis_add, forestBasis_add,
      deltaBCK_mul, deltaBCK_mul]
    change deltaBCK (treeBasis _) * (deltaBCK (treeBasis _) * deltaBCK (treeBasis _)) = _
    rw [hleaf, hmid, hleaf, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul, mul_one, treeBasis_def]
  dsimp only [T]
  rw [deltaBCK_plantT2, hF, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    plantLin_forestBasis, plantLin_forestBasis, ← plantT2_def, ← plantT2_def, ← nlsCorolla_def]
  abel

/-- Section 3 grafting example (`arXiv:2511.07838`, lines 3058–3118): grafting `nlsCorolla k₁ k₂ k₃`
onto `nlsCorolla k₄ ℓ₁ k₅` (with `k₅ ≠ ℓ₁`) attaches exclusively to the `ℓ₁` leaf. -/
theorem graftTree_nlsCorolla {ι : Type*} {k₁ k₂ k₃ k₄ k₅ : SymFreq ι}
    (hne : k₅ ≠ -k₁ + k₂ + k₃) :
    let ℓ₁ := -k₁ + k₂ + k₃
    let S := nlsCorolla k₁ k₂ k₃
    let Tr := nlsCorolla k₄ ℓ₁ k₅
    let T := plantT2 .pos (-k₄ + ℓ₁ + k₅) {leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅}
    graftTree S Tr = treeBasis T := by
  classical
  intro ℓ₁ S Tr T
  have hS_lab : S.rootLabel = (.t2, .pos) := by
    rw [show S = nlsCorolla k₁ k₂ k₃ from rfl, nlsCorolla_def, plantT2_def, DecTree.rootLabel_plant]
  have hS_freq : S.rootFreq = ℓ₁ := by
    rw [show S = nlsCorolla k₁ k₂ k₃ from rfl, nlsCorolla_def, plantT2_def, DecTree.rootFreq_plant]
  have hg1 : graftTree S (leaf .conj k₄) = 0 := by
    rw [graftTree_leaf, hS_lab]; simp
  have hg2 : graftTree S (leaf .pos ℓ₁) = treeBasis (plantT1 .pos ℓ₁ {S}) := by
    rw [graftTree_leaf, hS_lab, hS_freq]; simp
  have hg3 : graftTree S (leaf .pos k₅) = 0 := by
    rw [graftTree_leaf, hS_lab, hS_freq, ite_eq_right (fun h ↦ hne h.2.symm)]
  rw [show Tr = nlsCorolla k₄ ℓ₁ k₅ from rfl, nlsCorolla_def, graftTree_plantT2]
  have hsplit : ({leaf .conj k₄, leaf .pos ℓ₁, leaf .pos k₅} : Forest ι) =
      {leaf .conj k₄} + ({leaf .pos ℓ₁} + {leaf .pos k₅}) := rfl
  rw [hsplit, graftForest_add, graftForest_add, graftForest_singleton, graftForest_singleton,
    graftForest_singleton, hg1, hg2, hg3]
  simp only [zero_mul, zero_add, mul_zero, add_zero, treeBasis_def, ← forestBasis_add,
    plantLin_forestBasis, ← plantT2_def]
  rfl

end Papers.arxiv_2511_07838
