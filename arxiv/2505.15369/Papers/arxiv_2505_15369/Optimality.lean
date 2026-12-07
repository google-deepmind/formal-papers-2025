module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Tanja Neder, "An adaptive
   proximal safeguarded augmented Lagrangian method for nonsmooth DC problems with convex
   constraints", arXiv:2505.15369 (arXiv:2505.15369v4), https://arxiv.org/abs/2505.15369v4, DOI:
   https://doi.org/10.46298/jnsao-2026-15731. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.MoreauRockafellar
public import PaperLib.Optimization.VariationalAnalysis.ScalarChainRule
public import Papers.arxiv_2505_15369.Defs
import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Nonsmooth Convex Analysis Preliminaries and DC Optimality Conditions

Section 2 of Kanzow and Neder, *An adaptive proximal safeguarded augmented Lagrangian method for
nonsmooth DC problems with convex constraints* (`arXiv:2505.15369v4`, JNSAO Vol. 6, 2026, DOI:
`10.46298/jnsao-2026-15731`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2505_15369`.

## Main declarations

* Nonsmooth convex analysis (`existsUnique_isMinOn_strongConvex`, `cvxSubdiff_dirDeriv`,
  `cvxSubdiff_sumRule`, `cvxSubdiff_max`, `cvxSubdiff_differentiable`, `cvxSubdiff_chainRule`,
  `cvxSubdiff_chainRule_convex`, `cvxSubdiff_localBounded_and_closedGraph`, `seqOuterLimit`,
  `seqOuterLimitWithin`, `normalCone_eq_polarCone_tangentCone`,
  `tangentCone_eq_polarCone_normalCone`, `normalCone_eq_subdifferential_indicator`,
  `normalCone_eq_seqOuterLimitWithin`, `cvx_optCond`, `separation_theorem`).
* DC optimality and KKT (`DCProblem.derivWithin_nonneg_on_tangentCone_iff_isDStationary`,
  `DCProblem.isLocalMinOn_imp_isDStationary`, `DCProblem.isDStationary_iff_subdifferential_subset`,
  `DCProblem.normalCone_feasibleSet_of_stCQ`, `DCProblem.optCondDC_generalizedKKT`,
  `DCProblem.isGeneralizedKKT_iff_vecMin`, `DCProblem.IsClarkeKKT`,
  `DCProblem.clarkeGradSubdiff_obj_subset`, `DCProblem.IsClarkeKKT.isGeneralizedKKT`).

## Source correspondence

`psALMDC_jnsao.tex` (`arXiv:2505.15369v4`), lines 179–354.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2505_15369

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation "cvxSub" => TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin _)))

/-! ### Nonsmooth Convex Analysis on `EuclideanSpace ℝ (Fin n)` -/

/-- Unique minimizer of a real-valued strongly convex function on a nonempty closed convex set. -/
theorem existsUnique_isMinOn_strongConvex {n : ℕ} {φ : Euc n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hφ : StrongConvexOn Set.univ μ φ) {C : Set (Euc n)} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) : ∃! x, x ∈ C ∧ IsMinOn φ C x :=
  VariationalAnalysis.existsUnique_isMinOn_of_strongConvexOn hμ hφ hC_ne hC_cl hC_conv

/-- Nonemptiness, convexity, and compactness of `∂φ(x)` at `x ∈ int(dom φ)`. -/
theorem cvxSubdiff_nonempty_convex_isCompact {n : ℕ} {φ : Euc n → EReal}
    (hφ : VariationalAnalysis.IsProperConvex φ) {x : Euc n} (hx : x ∈ interior {z | φ z ≠ ⊤}) :
    (cvxSub φ x).Nonempty ∧ Convex ℝ (cvxSub φ x) ∧ IsCompact (cvxSub φ x) :=
  VariationalAnalysis.subdifferential_nonempty_convex_isCompact hφ hx

/-- Support identity `φ'(x; d) = max_{s ∈ ∂φ(x)} ⟪s, d⟫` for proper convex `φ` at `x ∈ int(dom φ)`.
-/
theorem cvxSubdiff_dirDeriv_ereal {n : ℕ} {φ : Euc n → EReal}
    (hφ : VariationalAnalysis.IsProperConvex φ) {x : Euc n} (hx : x ∈ interior {z | φ z ≠ ⊤})
    (d : Euc n) : IsGreatest ((fun s ↦ ⟪s, d⟫_ℝ) '' cvxSub φ x)
      (TauCeti.rightDirDerivOn (fun z ↦ (φ z).toReal) {z | φ z ≠ ⊤} x d) :=
  VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDerivOn hφ hx d

/-- Support-function identity `φ'(x; d) = max_{s ∈ ∂φ(x)} ⟪s, d⟫` for convex `φ : ℝⁿ → ℝ`. -/
theorem cvxSubdiff_dirDeriv {n : ℕ} {φ : Euc n → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (x d : Euc n) :
    IsGreatest ((fun s ↦ ⟪s, d⟫_ℝ) '' cvxSub (fun z ↦ (φ z : EReal)) x)
      (TauCeti.rightDirDeriv φ x d) :=
  VariationalAnalysis.isGreatest_inner_subdifferential_eq_rightDirDeriv hφ x d

private lemma setOf_exists_finset_sum_smul_eq {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (I : Finset ι) (α : ι → ℝ) (S : ι → Set E) :
    {u : E | ∃ s : ι → E, (∀ i ∈ I, s i ∈ S i) ∧ u = ∑ i ∈ I, α i • s i} = ∑ i ∈ I, α i • S i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    ext u; simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty,
      true_and, mem_ofPred_eq, Set.mem_zero]
    exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨fun _ ↦ 0, hu⟩⟩
  | @insert a K ha ih =>
    ext u; rw [Finset.sum_insert ha, ← ih, Set.mem_add]; simp only [Set.mem_smul_set, mem_ofPred_eq]
    refine ⟨fun ⟨s, hs, hsum⟩ ↦ ⟨α a • s a, ⟨s a, hs a (Finset.mem_insert_self a K), rfl⟩,
      ∑ i ∈ K, α i • s i, ⟨s, fun i hi ↦ hs i (Finset.mem_insert_of_mem hi), rfl⟩,
      by rw [hsum, Finset.sum_insert ha]⟩, ?_⟩
    rintro ⟨_, ⟨sa, hsa, rfl⟩, _, ⟨sK, hsK, rfl⟩, rfl⟩
    refine ⟨fun i ↦ if i = a then sa else sK i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hiK
      · simp [hsa]
      · simp [show i ≠ a from fun h ↦ ha (h ▸ hiK), hsK i hiK]
    · rw [Finset.sum_insert ha]; simp only [ite_true]; congr 1
      exact Finset.sum_congr rfl fun i hiK ↦ by simp [show i ≠ a from fun h ↦ ha (h ▸ hiK)]

/-- **Moreau–Rockafellar sum rule** under either `⋂_i ri(dom φ_i) ≠ ∅` or continuity of all `φ_i`
with at most one exception at a common domain point. -/
theorem cvxSubdiff_sumRule {n r : ℕ} [NeZero r] {φ : Fin r → Euc n → EReal}
    (hφ : ∀ i, VariationalAnalysis.IsProperConvex (φ i)) {α : Fin r → ℝ} (hα : ∀ i, 0 < α i)
    (hcq : (⋂ i : Fin r, intrinsicInterior ℝ {z | φ i z ≠ ⊤}).Nonempty ∨
      (∃ xTilde ∈ ⋂ i : Fin r, {z | φ i z ≠ ⊤},
        {i : Fin r | ¬ ContinuousAt (φ i) xTilde}.Subsingleton)) (x : Euc n) :
    cvxSub (fun z ↦ ∑ i : Fin r, (α i : EReal) * φ i z) x = ∑ i : Fin r, α i • cvxSub (φ i) x := by
  rw [← setOf_exists_finset_sum_smul_eq Finset.univ α]
  rcases hcq with hri | ⟨xTilde, hxTilde, hsub⟩
  · simpa only [Finset.mem_univ, forall_true_left] using
      VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_intrinsicInterior Finset.univ
        Finset.univ_nonempty (fun i _ ↦ hφ i) (fun i _ ↦ hα i) (by simpa using hri) x
  · simpa only [Finset.mem_univ, forall_true_left] using
      VariationalAnalysis.subdifferential_finset_sum_pos_mul_of_subsingleton_not_continuousAt
        Finset.univ (fun i _ ↦ hφ i) (fun i _ ↦ hα i) (by simpa using hxTilde)
        (by simpa using hsub) x

/-- **Pointwise maximum subdifferential rule**: `Φ(x) := max_i φ_i(x)` is convex and
`∂Φ(x) = conv (⋃_{i : Φ(x) = φ_i(x)} ∂φ_i(x))`. -/
theorem cvxSubdiff_max {n r : ℕ} [NeZero r] {φ : Fin r → Euc n → ℝ}
    (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i)) :
    let Φ : Euc n → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i z)
    ConvexOn ℝ Set.univ Φ ∧ ∀ x : Euc n, cvxSub (fun z ↦ (Φ z : EReal)) x =
      convexHull ℝ (⋃ i ∈ {i : Fin r | Φ x = φ i x}, cvxSub (fun z ↦ (φ i z : EReal)) x) := by
  intro Φ; let P : Set ℕ := Set.range (Fin.val : Fin r → ℕ)
  have hP_ne : P.Nonempty := Set.range_nonempty _
  have hP_comp : IsCompact P := (Set.finite_range _).isCompact
  let Φnat : ℕ → Euc n → ℝ := fun k z ↦ if hk : k < r then φ ⟨k, hk⟩ z else 0
  have hΦnat_val : ∀ i : Fin r, Φnat i.val = φ i := fun i ↦ by ext z; simp [Φnat, i.isLt]
  have hconv_P : ∀ k ∈ P, ConvexOn ℝ Set.univ (Φnat k) := by
    rintro _ ⟨i, rfl⟩; rw [hΦnat_val]; exact hφ i
  have hcont_P : ∀ z, ContinuousOn (fun k ↦ Φnat k z) P :=
    fun _ ↦ continuous_of_discreteTopology.continuousOn
  have hsup_eq : Optimization.supEnvelope P Φnat = Φ := by
    ext z; refine le_antisymm ?_ ?_
    · rw [Optimization.supEnvelope_le_iff hP_ne hP_comp (hcont_P z)]
      rintro _ ⟨i, rfl⟩; rw [hΦnat_val]; exact Finset.le_sup' (fun j ↦ φ j z) (Finset.mem_univ i)
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ φ j z)
      dsimp only [Φ]; rw [hi₀, ← congr_fun (hΦnat_val i₀) z]
      exact Optimization.le_supEnvelope hP_comp (hcont_P z) ⟨i₀, rfl⟩
  refine ⟨hsup_eq ▸ Optimization.convexOn_supEnvelope convex_univ hP_ne hP_comp hconv_P
      (fun z _ ↦ hcont_P z), fun x ↦ ?_⟩
  have hsub := Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull
    hP_ne hP_comp hconv_P hcont_P x
  rw [hsup_eq] at hsub; rw [hsub]; congr 1; ext g
  simp only [Set.mem_iUnion, Optimization.mem_activeSupSet_iff, hsup_eq, mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨⟨i, rfl⟩, hact⟩, hg⟩ ↦
      ⟨i, by rw [hΦnat_val] at hact; exact hact.symm, by rwa [hΦnat_val] at hg⟩,
    fun ⟨i, hact, hg⟩ ↦
      ⟨i.val, ⟨⟨i, rfl⟩, by rw [hΦnat_val]; exact hact.symm⟩, by rwa [hΦnat_val]⟩⟩

/-- Subdifferential of proper convex `φ₁ : ℝⁿ → EReal` differentiable at `x ∈ int(dom φ₁)`. -/
theorem cvxSubdiff_differentiable_ereal {n : ℕ} {φ₁ : Euc n → EReal}
    (hφ₁ : VariationalAnalysis.IsProperConvex φ₁) {x : Euc n} (hx : x ∈ interior {z | φ₁ z ≠ ⊤})
    (hd : DifferentiableAt ℝ (fun z ↦ (φ₁ z).toReal) x) :
    cvxSub φ₁ x = {gradient (fun z ↦ (φ₁ z).toReal) x} :=
  VariationalAnalysis.subdifferential_eq_singleton_gradient_of_differentiableAt hφ₁ hx hd

/-- Subdifferential of convex `φ₁ : ℝⁿ → ℝ` differentiable at `x`: `∂φ₁(x) = {∇φ₁(x)}`. -/
theorem cvxSubdiff_differentiable {n : ℕ} {φ₁ : Euc n → ℝ} (hφ₁ : ConvexOn ℝ Set.univ φ₁)
    {x : Euc n} (hd : DifferentiableAt ℝ φ₁ x) :
    cvxSub (fun z ↦ (φ₁ z : EReal)) x = {gradient φ₁ x} :=
  VariationalAnalysis.subdifferential_coe_eq_singleton_gradient_of_differentiableAt hφ₁ hd

/-- **Clarke–convex scalar chain rule**: `∂_C(F ∘ φ₁)(x) = F'(φ₁(x)) • ∂φ₁(x)`. -/
theorem cvxSubdiff_chainRule {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {φ₁ : Euc n → ℝ}
    (hφ₁ : ConvexOn ℝ Set.univ φ₁) (x : Euc n) :
    VariationalAnalysis.clarkeGradSubdiff (F ∘ φ₁) x =
      deriv F (φ₁ x) • cvxSub (fun z ↦ (φ₁ z : EReal)) x :=
  VariationalAnalysis.clarkeGradSubdiff_comp_of_contDiff hF hφ₁ x

private lemma clarkeGradSubdiff_eq_cvxSubdiff {n : ℕ} {ψ : Euc n → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (x : Euc n) :
    VariationalAnalysis.clarkeGradSubdiff ψ x = cvxSub (fun z ↦ (ψ z : EReal)) x := by
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hψ
    (continuousOn_univ.mp (hψ.continuousOn isOpen_univ)).continuousAt]
  ext g; rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [mem_ofPred_eq, innerₗ_apply_apply, real_inner_comm]

/-- Pure convex specialization of `cvxSubdiff_chainRule` when `F ∘ φ₁` is convex on `ℝⁿ`. -/
theorem cvxSubdiff_chainRule_convex {n : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {φ₁ : Euc n → ℝ}
    (hφ₁ : ConvexOn ℝ Set.univ φ₁) (hcomp : ConvexOn ℝ Set.univ (F ∘ φ₁)) (x : Euc n) :
    cvxSub (fun z ↦ ((F ∘ φ₁) z : EReal)) x =
      deriv F (φ₁ x) • cvxSub (fun z ↦ (φ₁ z : EReal)) x := by
  rw [← clarkeGradSubdiff_eq_cvxSubdiff hcomp x, cvxSubdiff_chainRule hF hφ₁ x]

/-- Nonemptiness and compactness of `⋃_{x ∈ K} ∂φ(x)` for nonempty compact `K ⊆ int(dom φ)`. -/
theorem cvxSubdiff_localBounded {n : ℕ} {φ : Euc n → EReal}
    (hφ : VariationalAnalysis.IsProperConvex φ) {K : Set (Euc n)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hKD : K ⊆ interior {z | φ z ≠ ⊤}) :
    (⋃ x ∈ K, cvxSub φ x).Nonempty ∧ IsCompact (⋃ x ∈ K, cvxSub φ x) := by
  have himg : (⋃ x ∈ K, cvxSub φ x) = TauCeti.subgradientImage (innerₗ (Euc n)) φ K := by
    ext s; simp only [Set.mem_iUnion, exists_prop, TauCeti.mem_subgradientImage_iff]
  rw [himg]; exact VariationalAnalysis.subgradientImage_nonempty_and_isCompact hφ hK_ne hK_comp hKD

/-- Sequential closedness of the graph of `∂φ` for proper, lower semicontinuous, convex `φ`. -/
theorem cvxSubdiff_closedGraph {n : ℕ} {φ : Euc n → EReal}
    (hφ : VariationalAnalysis.IsProperConvex φ) (hlsc : LowerSemicontinuous φ)
    {xSeq sSeq : ℕ → Euc n} {x s : Euc n} (hx : Tendsto xSeq atTop (𝓝 x))
    (hs : Tendsto sSeq atTop (𝓝 s)) (hmem : ∀ k, sSeq k ∈ cvxSub φ (xSeq k)) :
    s ∈ cvxSub φ x :=
  VariationalAnalysis.mem_subdifferential_of_tendsto_seq_lsc hφ hlsc hx hs hmem

/-- Combined local compactness and graph closedness of `∂φ` for proper, lsc, convex `φ`. -/
theorem cvxSubdiff_localBounded_and_closedGraph {n : ℕ} {φ : Euc n → EReal}
    (hφ : VariationalAnalysis.IsProperConvex φ) (hlsc : LowerSemicontinuous φ) :
    (∀ K : Set (Euc n), K.Nonempty → IsCompact K → K ⊆ interior {z | φ z ≠ ⊤} →
      (⋃ x ∈ K, cvxSub φ x).Nonempty ∧ IsCompact (⋃ x ∈ K, cvxSub φ x)) ∧
    (∀ (xSeq sSeq : ℕ → Euc n) (x s : Euc n), Tendsto xSeq atTop (𝓝 x) →
      Tendsto sSeq atTop (𝓝 s) → (∀ k, sSeq k ∈ cvxSub φ (xSeq k)) → s ∈ cvxSub φ x) :=
  ⟨fun _ hK_ne hK_comp hKD ↦ cvxSubdiff_localBounded hφ hK_ne hK_comp hKD,
    fun _ _ _ _ hx hs hmem ↦ cvxSubdiff_closedGraph hφ hlsc hx hs hmem⟩

/-! ### Cones, Polarity, Indicator Function, Robustness, Optimality, and Separation -/

/-- Sequential Painlevé–Kuratowski outer (upper) limit `Limsup_{x → x̄} Φ(x)`. -/
def seqOuterLimit {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (Φ : E → Set F)
    (xBar : E) : Set F :=
  {y | ∃ (xSeq : ℕ → E) (ySeq : ℕ → F),
    Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k)}
lemma seqOuterLimit_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (Φ : E → Set F)
    (xBar : E) : seqOuterLimit Φ xBar = {y | ∃ (xSeq : ℕ → E) (ySeq : ℕ → F),
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k)} := (rfl)
@[simp, grind =]
lemma mem_seqOuterLimit_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {Φ : E → Set F}
    {xBar : E} {y : F} : y ∈ seqOuterLimit Φ xBar ↔ ∃ (xSeq : ℕ → E) (ySeq : ℕ → F),
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k) := Iff.rfl

/-- Restricted sequential Painlevé–Kuratowski outer limit `Limsup_{x →^C x̄} Φ(x)`. -/
def seqOuterLimitWithin {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (Φ : E → Set F)
    (C : Set E) (xBar : E) : Set F :=
  {y | ∃ (xSeq : ℕ → E) (ySeq : ℕ → F), (∀ k, xSeq k ∈ C) ∧
    Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k)}
lemma seqOuterLimitWithin_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (Φ : E → Set F) (C : Set E) (xBar : E) : seqOuterLimitWithin Φ C xBar =
      {y | ∃ (xSeq : ℕ → E) (ySeq : ℕ → F), (∀ k, xSeq k ∈ C) ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k)} := (rfl)
@[simp, grind =]
lemma mem_seqOuterLimitWithin_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Φ : E → Set F} {C : Set E} {xBar : E} {y : F} : y ∈ seqOuterLimitWithin Φ C xBar ↔
      ∃ (xSeq : ℕ → E) (ySeq : ℕ → F), (∀ k, xSeq k ∈ C) ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ Φ (xSeq k) := Iff.rfl

/-- For convex `C ⊆ ℝⁿ` and `x ∈ C`, the tangent cone `T_C(x)` is a closed convex cone. -/
theorem isClosed_and_convex_tangentCone {n : ℕ} {C : Set (Euc n)} (hC : Convex ℝ C)
    {x : Euc n} (hx : x ∈ C) :
    IsClosed (Optimization.bouligandTangentCone C x) ∧
      Convex ℝ (Optimization.bouligandTangentCone C x) ∧
      ∀ c : ℝ, 0 ≤ c → ∀ d ∈ Optimization.bouligandTangentCone C x,
        c • d ∈ Optimization.bouligandTangentCone C x :=
  ⟨Optimization.isClosed_bouligandTangentCone C x, Optimization.convex_bouligandTangentCone hC hx,
    fun _ hc _ hd ↦ Optimization.smul_mem_bouligandTangentCone hC hx hc hd⟩

/-- Polarity identity `N_C(x) = (T_C(x))°` for convex `C ⊆ ℝⁿ` and `x ∈ C`. -/
theorem normalCone_eq_polarCone_tangentCone {n : ℕ} {C : Set (Euc n)} (hC : Convex ℝ C)
    {x : Euc n} (hx : x ∈ C) :
    Optimization.normalCone C x = Optimization.polarCone (Optimization.bouligandTangentCone C x) :=
  (Optimization.polarCone_bouligandTangentCone_eq_normalCone hC hx).symm

/-- Polarity identity `T_C(x) = (N_C(x))°` for convex `C ⊆ ℝⁿ` and `x ∈ C`. -/
theorem tangentCone_eq_polarCone_normalCone {n : ℕ} {C : Set (Euc n)} (hC : Convex ℝ C)
    {x : Euc n} (hx : x ∈ C) :
    Optimization.bouligandTangentCone C x = Optimization.polarCone (Optimization.normalCone C x) :=
  (Optimization.polarCone_normalCone_eq_bouligandTangentCone hC hx).symm

/-- Normal cone as subdifferential of the indicator function: `N_C(x) = ∂δ_C(x)`. -/
theorem normalCone_eq_subdifferential_indicator {n : ℕ} (C : Set (Euc n)) (x : Euc n) :
    Optimization.normalCone C x = cvxSub (Optimization.erealIndicator C) x := by
  rw [← Optimization.erealSubdifferential_def,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone]

/-- Robustness of the normal cone at `xBar ∈ C`: `N_C(xBar) = Limsup_{x →^C xBar} N_C(x)`. -/
theorem normalCone_eq_seqOuterLimitWithin {n : ℕ} {C : Set (Euc n)} {xBar : Euc n}
    (hxBar : xBar ∈ C) :
    Optimization.normalCone C xBar = seqOuterLimitWithin (Optimization.normalCone C) C xBar := by
  ext s; rw [mem_seqOuterLimitWithin_iff, Optimization.mem_normalCone_iff]
  refine ⟨fun hs ↦ ⟨fun _ ↦ xBar, fun _ ↦ s, fun _ ↦ hxBar, tendsto_const_nhds, tendsto_const_nhds,
    fun _ ↦ Optimization.mem_normalCone_iff.mpr hs⟩, fun ⟨xSeq, ySeq, _, hx, hy, hmem⟩ ↦
    ⟨hxBar, fun y hyC ↦ le_of_tendsto (hy.inner (tendsto_const_nhds.sub hx))
      (Filter.Eventually.of_forall fun k ↦ (Optimization.mem_normalCone_iff.mp (hmem k)).2 y hyC)⟩⟩

/-- Global robustness of the normal cone for closed `C ⊆ ℝⁿ`. -/
theorem normalCone_eq_seqOuterLimitWithin_of_isClosed {n : ℕ} {C : Set (Euc n)} (hC : IsClosed C)
    (xBar : Euc n) :
    Optimization.normalCone C xBar = seqOuterLimitWithin (Optimization.normalCone C) C xBar := by
  by_cases hxBar : xBar ∈ C
  · exact normalCone_eq_seqOuterLimitWithin hxBar
  · rw [Optimization.normalCone_of_notMem hxBar]; ext s
    simp only [mem_empty_iff_false, mem_seqOuterLimitWithin_iff, false_iff]
    exact fun ⟨xSeq, _, hxC, hx, _, _⟩ ↦
      hxBar (hC.mem_of_tendsto hx (Filter.Eventually.of_forall hxC))

/-- **First-order optimality condition for convex optimization**: `x ∈ C ∧ IsMinOn φ C x` iff
`0 ∈ ∂φ(x) + N_C(x)` for convex `φ : ℝⁿ → ℝ` and convex `C ⊆ ℝⁿ`. -/
theorem cvx_optCond {n : ℕ} {φ : Euc n → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {C : Set (Euc n)}
    (hC : Convex ℝ C) (x : Euc n) : (x ∈ C ∧ IsMinOn φ C x) ↔
      (0 : Euc n) ∈ cvxSub (fun z ↦ (φ z : EReal)) x + Optimization.normalCone C x := by
  by_cases hx : x ∈ C
  · exact (and_iff_right hx).trans
      (Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
        hC hφ hx)
  · simp [hx, Optimization.normalCone_of_notMem hx]

/-- **Hyperplane separation**: nonempty convex disjoint `C₁, C₂ ⊆ ℝⁿ` admit separating `a ≠ 0`. -/
theorem separation_theorem {n : ℕ} {C₁ C₂ : Set (Euc n)} (hC₁_ne : C₁.Nonempty)
    (hC₁_conv : Convex ℝ C₁) (hC₂_ne : C₂.Nonempty) (hC₂_conv : Convex ℝ C₂)
    (hdisj : Disjoint C₁ C₂) : ∃ a : Euc n, a ≠ 0 ∧ ∀ x₁ ∈ C₁, ∀ x₂ ∈ C₂, ⟪a, x₁⟫_ℝ ≤ ⟪a, x₂⟫_ℝ :=
  VariationalAnalysis.exists_ne_zero_inner_le_of_disjoint hC₁_ne hC₁_conv hC₂_ne hC₂_conv hdisj

/-! ### Optimality Conditions for the Nonsmooth DC Problem `(P)` -/

namespace DCProblem

variable {n m p : ℕ} (P : DCProblem n m p)

private lemma add_smul_sub_mem_of_convex {S : Set (Euc n)} (hS : Convex ℝ S) {x y : Euc n}
    (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : x + t • (y - x) ∈ S := by
  rw [show x + t • (y - x) = (1 - t) • x + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
  exact hS hx hy (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t)

/-- Equivalence between `f'(x*; d) ≥ 0` on `T_X(x*)` and d-stationarity on the convex set `X`. -/
theorem derivWithin_nonneg_on_tangentCone_iff_isDStationary {xStar : Euc n}
    (hxStar : xStar ∈ P.feasibleSet) :
    (∀ d ∈ Optimization.bouligandTangentCone P.feasibleSet xStar,
      0 ≤ derivWithin (fun t : ℝ ↦ P.obj (xStar + t • d)) (Set.Ioi 0) 0) ↔
      P.IsDStationary xStar := by
  rw [P.isDStationary_def, and_iff_right hxStar]
  refine ⟨fun h x hx ↦ h (x - xStar) (Optimization.radialCone_subset_bouligandTangentCone
    P.convex_feasibleSet hxStar (Optimization.sub_mem_radialCone hxStar hx)), fun h ↦ ?_⟩
  let ψ := fun d ↦ TauCeti.rightDirDeriv P.g xStar d - TauCeti.rightDirDeriv P.h xStar d
  have hcg : Continuous (fun d ↦ TauCeti.rightDirDeriv P.g xStar d) := continuousOn_univ.mp
    ((VariationalAnalysis.convexOn_rightDirDeriv P.hg xStar).continuousOn isOpen_univ)
  have hch : Continuous (fun d ↦ TauCeti.rightDirDeriv P.h xStar d) := continuousOn_univ.mp
    ((VariationalAnalysis.convexOn_rightDirDeriv P.hh xStar).continuousOn isOpen_univ)
  have hrad : Optimization.radialCone P.feasibleSet xStar ⊆ {d | 0 ≤ ψ d} := by
    intro d hd; obtain ⟨_, t, ht, x, hx, rfl⟩ := Optimization.mem_radialCone_iff.mp hd
    change 0 ≤ TauCeti.rightDirDeriv P.g xStar _ - TauCeti.rightDirDeriv P.h xStar _
    rw [TauCeti.rightDirDeriv_smul_of_nonneg P.g xStar _ ht,
      TauCeti.rightDirDeriv_smul_of_nonneg P.h xStar _ ht, ← mul_sub]
    exact mul_nonneg ht (by simpa only [P.derivWithin_obj_Ioi, ψ] using h x hx)
  intro d hd; rw [P.derivWithin_obj_Ioi]
  exact closure_minimal hrad (isClosed_le continuous_const (hcg.sub hch))
    (Optimization.bouligandTangentCone_subset_closure_radialCone hxStar hd)

/-- Every local minimum `x* ∈ X` of `(P)` is a d-stationary point. -/
theorem isLocalMinOn_imp_isDStationary {xStar : Euc n} (hxStar : xStar ∈ P.feasibleSet)
    (hmin : IsLocalMinOn P.obj P.feasibleSet xStar) : P.IsDStationary xStar := by
  rw [P.isDStationary_def]; refine ⟨hxStar, fun x hx ↦ ?_⟩
  have hcont : Continuous (fun t : ℝ ↦ xStar + t • (x - xStar)) := by fun_prop
  have htend_w : Tendsto (fun t : ℝ ↦ xStar + t • (x - xStar)) (𝓝[>] 0) (𝓝[P.feasibleSet] xStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using
        add_smul_sub_mem_of_convex P.convex_feasibleSet hxStar hx ht⟩
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ slope (fun t : ℝ ↦ P.obj (xStar + t • (x - xStar))) 0 t := by
    filter_upwards [htend_w.eventually hmin, self_mem_nhdsWithin] with t hle ht
    simpa [slope_def_field] using div_nonneg (sub_nonneg.mpr hle) (mem_Ioi.mp ht).le
  rw [P.derivWithin_obj_Ioi]
  exact ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp
    (P.hasDerivWithinAt_obj_Ioi xStar (x - xStar))) hle_ev

/-- First-order directional necessary condition `f'(x*; d) ≥ 0` on `T_X(x*)` at a local minimum. -/
theorem isLocalMinOn_imp_derivWithin_nonneg_on_tangentCone {xStar : Euc n}
    (hxStar : xStar ∈ P.feasibleSet) (hmin : IsLocalMinOn P.obj P.feasibleSet xStar) :
    ∀ d ∈ Optimization.bouligandTangentCone P.feasibleSet xStar,
      0 ≤ derivWithin (fun t : ℝ ↦ P.obj (xStar + t • d)) (Set.Ioi 0) 0 :=
  (P.derivWithin_nonneg_on_tangentCone_iff_isDStationary hxStar).mpr
    (P.isLocalMinOn_imp_isDStationary hxStar hmin)

/-- Linearized minimization characterization of d-stationarity: `x* ∈ argmin_{x ∈ X} (g(x) - ⟪s,x⟫)`
for all `s ∈ ∂h(x*)`. -/
theorem isDStationary_iff_forall_subgradient_isMinOn (xStar : Euc n) :
    P.IsDStationary xStar ↔ xStar ∈ P.feasibleSet ∧
      ∀ s ∈ cvxSub (fun z ↦ (P.h z : EReal)) xStar,
        IsMinOn (fun x ↦ P.g x - ⟪s, x⟫_ℝ) P.feasibleSet xStar := by
  rw [P.isDStationary_iff]; refine and_congr_right fun hxStar ↦ ⟨fun hd s hs x hx ↦ ?_, ?_⟩
  · have hs_le : ⟪s, x - xStar⟫_ℝ ≤ TauCeti.rightDirDeriv P.g xStar (x - xStar) :=
      ((cvxSubdiff_dirDeriv P.hh xStar (x - xStar)).2 ⟨s, hs, rfl⟩).trans (hd x hx)
    have hsec : TauCeti.rightDirDeriv P.g xStar (x - xStar) ≤ P.g x - P.g xStar := by
      simpa [TauCeti.rightDirDerivOn_univ] using TauCeti.rightDirDerivOn_le_secant P.hg
        ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ (xStar + (1 : ℝ) • (x - xStar)))
    change P.g xStar - ⟪s, xStar⟫_ℝ ≤ P.g x - ⟪s, x⟫_ℝ; rw [inner_sub_right] at hs_le; linarith
  · intro hmin x hx
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := (cvxSubdiff_dirDeriv P.hh xStar (x - xStar)).1; rw [← hs₀_eq]
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ⟪s₀, x - xStar⟫_ℝ ≤ (P.g (xStar + t • (x - xStar)) - P.g xStar) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hm : P.g xStar - ⟪s₀, xStar⟫_ℝ ≤
          P.g (xStar + t • (x - xStar)) - ⟪s₀, xStar + t • (x - xStar)⟫_ℝ :=
        hmin s₀ hs₀ (add_smul_sub_mem_of_convex P.convex_feasibleSet hxStar hx ht)
      rw [inner_add_right, real_inner_smul_right] at hm; rw [le_div_iff₀ ht.1]; linarith
    have hlim := TauCeti.tendsto_rightDirDerivOn P.hg (mem_univ xStar) (u := x - xStar)
      ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
    rw [TauCeti.rightDirDerivOn_univ] at hlim; exact ge_of_tendsto hlim hle_ev

/-- Subdifferential inclusion characterization of d-stationarity: `∂h(x*) ⊆ ∂g(x*) + N_X(x*)`. -/
theorem isDStationary_iff_subdifferential_subset (xStar : Euc n) :
    P.IsDStationary xStar ↔ xStar ∈ P.feasibleSet ∧ cvxSub (fun z ↦ (P.h z : EReal)) xStar ⊆
      cvxSub (fun z ↦ (P.g z : EReal)) xStar + Optimization.normalCone P.feasibleSet xStar := by
  rw [P.isDStationary_iff_forall_subgradient_isMinOn]
  refine and_congr_right fun hxStar ↦ forall₂_congr fun s _ ↦ ?_
  have hconv_lin : ConvexOn ℝ Set.univ (fun x ↦ P.g x - ⟪s, x⟫_ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hgxy := P.hg.2 (mem_univ x) (mem_univ y) ha hb hab; simp only [smul_eq_mul] at hgxy
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]; linarith⟩
  rw [(and_iff_right hxStar).symm.trans (cvx_optCond hconv_lin P.convex_feasibleSet xStar)]
  have hsub_shift : cvxSub (fun z ↦ ((P.g z - ⟪s, z⟫_ℝ : ℝ) : EReal)) xStar =
      {u | u + s ∈ cvxSub (fun z ↦ (P.g z : EReal)) xStar} := by
    ext u; rw [TauCeti.mem_subdifferential_coe_iff, mem_ofPred_eq,
      TauCeti.mem_subdifferential_coe_iff]
    refine forall_congr' fun y ↦ ?_; simp only [innerₗ_apply_apply, inner_add_right]
    rw [inner_sub_left y xStar s, real_inner_comm y s, real_inner_comm xStar s]
    constructor <;> intro h <;> linarith
  rw [hsub_shift]; simp only [Set.mem_add, mem_ofPred_eq]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u + s, hu, v, hv, by rw [add_right_comm, huv, zero_add]⟩,
    fun ⟨ug, hug, v, hv, hs_eq⟩ ↦ ⟨ug - s, by simpa using hug, v, hv, by rw [← hs_eq]; abel⟩⟩

/-- Every d-stationary point of `(P)` is a critical point of `(P)`. -/
theorem IsDStationary.isCriticalPoint {xStar : Euc n} (hd : P.IsDStationary xStar) :
    P.IsCriticalPoint xStar := by
  obtain ⟨hxStar, hsub⟩ := (P.isDStationary_iff_subdifferential_subset xStar).mp hd
  obtain ⟨s, hs⟩ := (cvxSubdiff_nonempty_convex_isCompact
    (VariationalAnalysis.isProperConvex_coe_of_convexOn P.hh) (by simp)).1
  exact (P.isCriticalPoint_def xStar).mpr ⟨hxStar, s, hs, hsub hs⟩

/-- Every local minimum `x* ∈ X` of `(P)` is a critical point of `(P)`. -/
theorem isCriticalPoint_of_isLocalMinOn {xStar : Euc n} (hxStar : xStar ∈ P.feasibleSet)
    (hmin : IsLocalMinOn P.obj P.feasibleSet xStar) : P.IsCriticalPoint xStar :=
  (P.isLocalMinOn_imp_isDStationary hxStar hmin).isCriticalPoint

/-! ### Normal Cone Decomposition and Generalized KKT Characterization -/

/-- Normal cone to `ℓ⁻¹({0})` at feasible `x`: `N_{ℓ⁻¹({0})}(x) = {Aᵀ μ | μ ∈ ℝᵖ}`. -/
theorem normalCone_eqSet {x : Euc n} (hx : P.eqMap x = 0) :
    Optimization.normalCone {z | P.eqMap z = 0} x = Set.range P.eqMatTransposeVec := by
  let Tstar : Euc p →ₗ[ℝ] Euc n :=
    { toFun := P.eqMatTransposeVec, map_add' := P.eqMatTransposeVec_add,
      map_smul' := P.eqMatTransposeVec_smul }
  let R : Submodule ℝ (Euc n) := LinearMap.range Tstar
  ext v; rw [Optimization.mem_normalCone_iff]; constructor
  · rintro ⟨_, hv⟩
    have hv_orth : v ∈ Rᗮᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hw_ker : P.eqMatVec w = 0 := by
        have h := (Submodule.mem_orthogonal R w).mp hw
          (P.eqMatTransposeVec (P.eqMatVec w)) ⟨P.eqMatVec w, rfl⟩
        rw [P.inner_eqMatTransposeVec, real_inner_self_eq_norm_sq] at h
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P.eqMatVec w)])
      have hplus : P.eqMap (x + w) = 0 := by
        have h := P.eqMap_sub_eqMap (x + w) x; rwa [add_sub_cancel_left, hw_ker, hx, sub_zero] at h
      have hminus : P.eqMap (x - w) = 0 := by
        have h := P.eqMap_sub_eqMap (x - w) x
        have hneg : P.eqMatVec (x - w - x) = 0 := by
          rw [sub_sub_cancel_left, show -w = (-1 : ℝ) • w by simp, P.eqMatVec_smul, hw_ker,
            smul_zero]
        rwa [hneg, hx, sub_zero] at h
      have h1 : ⟪v, w⟫_ℝ ≤ 0 := by simpa using hv (x + w) hplus
      have h2 : ⟪v, -w⟫_ℝ ≤ 0 := by simpa [sub_eq_add_neg] using hv (x - w) hminus
      rw [inner_neg_right] at h2; rw [real_inner_comm]; linarith
    rwa [Submodule.orthogonal_orthogonal] at hv_orth
  · rintro ⟨μ, rfl⟩; refine ⟨hx, fun y hy ↦ ?_⟩
    rw [P.inner_eqMatTransposeVec, ← P.eqMap_sub_eqMap, hy, hx, sub_self, inner_zero_right]

private lemma convexHull_biUnion_active_subset_sum {S : Fin m → Set (Euc n)}
    (hS_ne : ∀ i, (S i).Nonempty) (hS_conv : ∀ i, Convex ℝ (S i)) (A : Set (Fin m)) {u : Euc n}
    (hu : u ∈ convexHull ℝ (⋃ i ∈ A, S i)) :
    ∃ θ : Fin m → ℝ, (∀ i, 0 ≤ θ i) ∧ (∀ i, i ∉ A → θ i = 0) ∧ u ∈ ∑ i : Fin m, θ i • S i := by
  classical
  obtain ⟨ι, _, w, z, hw_nn, _, hz_mem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hu
  choose idx hidxA hz_S using fun k : ι ↦ Set.mem_iUnion₂.mp (hz_mem k)
  let θ : Fin m → ℝ := fun i ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = i), w k
  have hθ_nn : ∀ i, 0 ≤ θ i := fun i ↦ Finset.sum_nonneg fun k _ ↦ hw_nn k
  have hθ_out : ∀ i, i ∉ A → θ i = 0 := fun i hiA ↦
    Finset.sum_eq_zero fun k hk ↦ absurd ((Finset.mem_filter.mp hk).2 ▸ hidxA k) hiA
  choose sDef hsDef using hS_ne
  let ω : Fin m → Euc n := fun i ↦
    if θ i = 0 then sDef i else ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = i), (w k / θ i) • z k
  have hω_mem : ∀ i, ω i ∈ S i := fun i ↦ by
    dsimp only [ω]; split_ifs with h0
    · exact hsDef i
    · exact (hS_conv i).sum_mem (fun k _ ↦ div_nonneg (hw_nn k) (hθ_nn i))
        (by rw [← Finset.sum_div]; exact div_self h0)
        (fun k hk ↦ (Finset.mem_filter.mp hk).2 ▸ hz_S k)
  have hsum_eq : (∑ k : ι, w k • z k) = ∑ i : Fin m, θ i • ω i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [ω]; split_ifs with h0
    · rw [h0, zero_smul]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [le_antisymm ((Finset.single_le_sum (fun j _ ↦ hw_nn j) hk).trans h0.le) (hw_nn k),
        zero_smul]
    · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_smul, mul_div_cancel₀ _ h0]
  refine ⟨θ, hθ_nn, hθ_out, ?_⟩; rw [← setOf_exists_finset_sum_smul_eq Finset.univ θ S]
  exact ⟨ω, fun i _ ↦ hω_mem i, hsum_eq⟩

private lemma sum_subdiff_mem_normalCone_ineqSet {x v : Euc n} (hx : ∀ i, P.c i x ≤ 0) {lam : Euc m}
    (hlam_nn : ∀ i, 0 ≤ lam i) (hcomp : ∀ i, lam i * P.c i x = 0)
    (hv_sum : v ∈ ∑ i : Fin m, lam i • cvxSub (fun z ↦ (P.c i z : EReal)) x) :
    v ∈ Optimization.normalCone {z | ∀ i, P.c i z ≤ 0} x := by
  have hv_sub : v ∈ cvxSub (fun z ↦ ((∑ i : Fin m, lam i * P.c i z : ℝ) : EReal)) x := by
    rwa [VariationalAnalysis.subdifferential_finset_sum_nonneg_mul Finset.univ (fun i _ ↦ P.hc i)
      (fun i _ ↦ hlam_nn i) x]
  rw [Optimization.mem_normalCone_iff]; refine ⟨hx, fun y hy ↦ ?_⟩
  have h := (TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc n))
    (fun z ↦ ∑ i : Fin m, lam i * P.c i z)).mp hv_sub y
  simp only [innerₗ_apply_apply] at h
  rw [Finset.sum_eq_zero fun i _ ↦ hcomp i, zero_add, real_inner_comm] at h
  exact h.trans (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hy i))

/-- Normal cone to `{z | ∀ i, c_i(z) ≤ 0}` under Slater's condition `∃ x̃, ∀ i, c_i(x̃) < 0`. -/
theorem normalCone_ineqSet_of_exists_lt (hsl : ∃ xTilde, ∀ i, P.c i xTilde < 0) {x : Euc n}
    (hx : ∀ i, P.c i x ≤ 0) : Optimization.normalCone {z | ∀ i, P.c i z ≤ 0} x =
      {v | ∃ lam : Euc m, (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * P.c i x = 0) ∧
        v ∈ ∑ i : Fin m, lam i • cvxSub (fun z ↦ (P.c i z : EReal)) x} := by
  ext v; refine ⟨fun hv ↦ ?_, fun ⟨lam, hnn, hc0, hv⟩ ↦
    P.sum_subdiff_mem_normalCone_ineqSet hx hnn hc0 hv⟩
  rcases isEmpty_or_nonempty (Fin m) with hempty | hne_m
  · have hv0 : v = 0 := by
      have h := (Optimization.mem_normalCone_iff.mp hv).2 (x + v) (fun i ↦ hempty.elim i)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    refine ⟨0, fun i ↦ hempty.elim i, fun i ↦ hempty.elim i, ?_⟩; subst hv0; simp
  · have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos hne_m.some)⟩
    let Φ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ P.c i z)
    obtain ⟨hΦ_conv, hΦ_sub⟩ := cvxSubdiff_max P.hc
    have hset_eq : {z | ∀ i, P.c i z ≤ 0} = {z | Φ z ≤ 0} := by ext z; simp [Φ, Finset.sup'_le_iff]
    have hxΦ : Φ x ≤ 0 :=
      (Finset.sup'_le_iff Finset.univ_nonempty (fun i ↦ P.c i x)).mpr fun i _ ↦ hx i
    have hvΦ : ∀ z, Φ z ≤ 0 → ⟪v, z - x⟫_ℝ ≤ 0 := fun z hz ↦
      (Optimization.mem_normalCone_iff.mp (hset_eq ▸ hv)).2 z hz
    have hSne : ∀ i, (cvxSub (fun z ↦ (P.c i z : EReal)) x).Nonempty := fun i ↦
      (cvxSubdiff_nonempty_convex_isCompact
        (VariationalAnalysis.isProperConvex_coe_of_convexOn (P.hc i)) (by simp)).1
    obtain ⟨xTilde, hxTilde⟩ := hsl
    have hxTildeΦ : Φ xTilde < 0 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hxTilde i
    let Q : Set ℝ := (fun w ↦ (-⟪v, w - x⟫_ℝ) / (-Φ w)) '' {w | Φ w < 0}
    have hQ_ne : Q.Nonempty := ⟨_, xTilde, hxTildeΦ, rfl⟩
    have hQ_nn : ∀ r ∈ Q, 0 ≤ r := fun _ ⟨w, hw, hr⟩ ↦ hr ▸
      div_nonneg (neg_nonneg.mpr (hvΦ w (le_of_lt hw))) (neg_pos.mpr hw).le
    let τ : ℝ := sInf Q
    have hτ_nn : 0 ≤ τ := Real.sInf_nonneg hQ_nn
    have hv_le_τΦ : ∀ z : Euc n, ⟪v, z - x⟫_ℝ ≤ τ * Φ z := by
      intro z; rcases lt_trichotomy (Φ z) 0 with hz_neg | hz_zero | hz_pos
      · have hmul := (le_div_iff₀ (neg_pos.mpr hz_neg)).mp (csInf_le ⟨0, hQ_nn⟩ ⟨z, hz_neg, rfl⟩)
        linarith
      · rw [hz_zero, mul_zero]; exact hvΦ z hz_zero.le
      · refine (div_le_iff₀ hz_pos).mp (le_csInf hQ_ne ?_)
        rintro _ ⟨w, hw, rfl⟩; change Φ w < 0 at hw
        have hden_pos : 0 < Φ z - Φ w := by linarith
        let θ : ℝ := (-Φ w) / (Φ z - Φ w)
        have hθ_pos : 0 < θ := div_pos (neg_pos.mpr hw) hden_pos
        have h1θ : 1 - θ = Φ z / (Φ z - Φ w) := by dsimp only [θ]; field_simp; ring
        have h1θ_pos : 0 < 1 - θ := by rw [h1θ]; exact div_pos hz_pos hden_pos
        have hcomb_Φ : Φ ((1 - θ) • w + θ • z) ≤ 0 :=
          ((hΦ_conv.2 (mem_univ w) (mem_univ z) h1θ_pos.le hθ_pos.le
            (sub_add_cancel 1 θ)).trans_eq (by rw [h1θ]; dsimp only [θ]; field_simp; ring))
        have hcomb_in := hvΦ ((1 - θ) • w + θ • z) hcomb_Φ
        have hexp : (1 - θ) • w + θ • z - x = (1 - θ) • (w - x) + θ • (z - x) := by
          rw [show (1 - θ) • w + θ • z - x = (1 - θ) • w + θ • z - ((1 - θ) + θ) • x by
            rw [sub_add_cancel, one_smul], add_smul, smul_sub, smul_sub]; abel
        rw [hexp, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1θ] at hcomb_in
        dsimp only [θ] at hcomb_in
        have hmul_den := mul_le_mul_of_nonneg_right hcomb_in hden_pos.le
        have hsimp : (Φ z / (Φ z - Φ w) * ⟪v, w - x⟫_ℝ +
            -Φ w / (Φ z - Φ w) * ⟪v, z - x⟫_ℝ) * (Φ z - Φ w) =
            Φ z * ⟪v, w - x⟫_ℝ + (-Φ w) * ⟪v, z - x⟫_ℝ := by field_simp
        rw [hsimp, zero_mul] at hmul_den; rw [div_le_div_iff₀ hz_pos (neg_pos.mpr hw)]; linarith
    rcases hτ_nn.eq_or_lt with hτ0 | hτ_pos
    · have hv0 : v = 0 := by
        have h := hv_le_τΦ (x + v)
        rw [← hτ0, zero_mul, add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
      refine ⟨0, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩; subst hv0
      rw [← setOf_exists_finset_sum_smul_eq Finset.univ (fun i ↦ (0 : Euc m) i)]
      choose s₀ hs₀ using hSne; exact ⟨s₀, fun i _ ↦ hs₀ i, by simp⟩
    · have hx_zero : Φ x = 0 := hxΦ.antisymm <| not_lt.mp fun hx_neg ↦ hτ_pos.not_ge <|
        csInf_le ⟨0, hQ_nn⟩ ⟨x, hx_neg, by simp⟩
      have hv_mem_τ : v ∈ τ • cvxSub (fun z ↦ (Φ z : EReal)) x := by
        rw [← Optimization.subdifferential_innerₗ_const_mul_pos hτ_pos Φ x,
          TauCeti.mem_subdifferential_coe_iff]
        intro z; simp only [innerₗ_apply_apply, hx_zero, mul_zero, zero_add]
        rw [real_inner_comm]; exact hv_le_τΦ z
      obtain ⟨u, hu_sub, hvu⟩ := Set.mem_smul_set.mp hv_mem_τ; rw [hΦ_sub x] at hu_sub
      obtain ⟨θ, hθ_nn, hθ_out, hu_sum⟩ := convexHull_biUnion_active_subset_sum
        hSne (fun i ↦ TauCeti.convex_subdifferential _ _ _) {i : Fin m | Φ x = P.c i x} hu_sub
      let lam : Euc m := WithLp.toLp 2 (fun i ↦ τ * θ i)
      refine ⟨lam, fun i ↦ mul_nonneg hτ_nn (hθ_nn i), fun i ↦ ?_, ?_⟩
      · change (τ * θ i) * P.c i x = 0
        by_cases hi : Φ x = P.c i x
        · rw [← hi, hx_zero, mul_zero]
        · rw [hθ_out i hi, mul_zero, zero_mul]
      · rw [← setOf_exists_finset_sum_smul_eq Finset.univ θ] at hu_sum
        obtain ⟨ω, hω, hu_eq⟩ := hu_sum
        rw [← setOf_exists_finset_sum_smul_eq Finset.univ (fun i ↦ lam i)]
        refine ⟨ω, hω, ?_⟩; rw [← hvu, hu_eq, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change τ • (θ i • ω i) = (τ * θ i) • ω i; rw [smul_smul]

private lemma erealIndicator_inter {X : Type*} (A B : Set X) :
    Optimization.erealIndicator (A ∩ B) =
      Optimization.erealIndicator A + Optimization.erealIndicator B := by
  ext z; by_cases hA : z ∈ A <;> by_cases hB : z ∈ B <;>
    simp [Optimization.erealIndicator_of_mem, Optimization.erealIndicator_of_notMem, hA, hB]

private lemma dom_erealIndicator_eq {X : Type*} (S : Set X) :
    {z : X | Optimization.erealIndicator S z ≠ ⊤} = S := by
  ext z; simp [Optimization.erealIndicator_eq_top_iff]

/-- Under StCQ, `N_X(x) = N_{c⁻¹((-∞, 0]ᵐ)}(x) + N_{ℓ⁻¹({0})}(x) + N_C(x)` at any `x ∈ X`. -/
theorem normalCone_feasibleSet_of_stCQ (hst : P.StCQ) {x : Euc n} (hx : x ∈ P.feasibleSet) :
    Optimization.normalCone P.feasibleSet x = Optimization.normalCone {z | ∀ i, P.c i z ≤ 0} x +
      Optimization.normalCone {z | P.eqMap z = 0} x + Optimization.normalCone P.C x := by
  obtain ⟨xTilde, hxTilde_riC, hxTilde_lt, hxTilde_eq⟩ := P.stCQ_def.mp hst
  obtain ⟨hxC, _, hxEq⟩ := (P.mem_feasibleSet_iff x).mp hx
  let Sineq : Set (Euc n) := {z | ∀ i, P.c i z ≤ 0}
  let Seq : Set (Euc n) := {z | P.eqMap z = 0}
  have hxTilde_Seq : xTilde ∈ Seq := (P.eqMap_eq_zero_iff xTilde).mpr hxTilde_eq
  have hxTilde_Sineq : xTilde ∈ Sineq := fun i ↦ (hxTilde_lt i).le
  have hSineq_conv : Convex ℝ Sineq := fun u hu w hw a b ha hb hab i ↦
    ((P.hc i).2 (mem_univ u) (mem_univ w) ha hb hab).trans
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu i))
        (mul_nonpos_of_nonneg_of_nonpos hb (hw i)))
  have hSeq_conv : Convex ℝ Seq := fun u hu w hw a b ha hb hab ↦ by
    change P.eqMap (a • u + b • w) = 0
    rw [P.eqMap_def, P.eqMatVec_add, P.eqMatVec_smul, P.eqMatVec_smul,
      (P.eqMap_eq_zero_iff u).mp hu, (P.eqMap_eq_zero_iff w).mp hw, ← add_smul, hab, one_smul,
      sub_self]
  have hxTilde_ri_Sineq : xTilde ∈ intrinsicInterior ℝ Sineq := by
    apply interior_subset_intrinsicInterior
    have hopen : IsOpen {z | ∀ i, P.c i z < 0} := by
      rw [show {z | ∀ i, P.c i z < 0} = ⋂ i, {z | P.c i z < 0} by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (P.continuous_c i) continuous_const
    exact interior_maximal (s := Sineq) (fun z hz i ↦ (hz i).le) hopen hxTilde_lt
  have hxTilde_ri_Seq : xTilde ∈ intrinsicInterior ℝ Seq := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    let Aeq : AffineSubspace ℝ (Euc n) :=
      { carrier := Seq
        smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change P.eqMap (r • (p₁ - p₂) + p₃) = 0
          rw [P.eqMap_def, P.eqMatVec_add, P.eqMatVec_smul, ← P.eqMap_sub_eqMap, hp₁, hp₂,
            sub_self, smul_zero, zero_add, (P.eqMap_eq_zero_iff p₃).mp hp₃, sub_self] }
    have hspan_le : affineSpan ℝ Seq ≤ Aeq := affineSpan_le.mpr (Subset.refl Seq)
    exact ⟨subset_affineSpan ℝ Seq hxTilde_Seq, Filter.Eventually.of_forall fun _ hy ↦ hspan_le hy⟩
  have hxTilde_ri_eqC : xTilde ∈ intrinsicInterior ℝ (Seq ∩ P.C) := by
    rw [TauCeti.intrinsicInterior_inter hSeq_conv P.hC_convex ⟨xTilde, hxTilde_ri_Seq, hxTilde_riC⟩]
    exact ⟨hxTilde_ri_Seq, hxTilde_riC⟩
  have hfeas_eq : P.feasibleSet = Sineq ∩ (Seq ∩ P.C) := by
    ext z; rw [P.mem_feasibleSet_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hprop_ineq := VariationalAnalysis.isProperConvex_erealIndicator (C := Sineq)
    ⟨xTilde, hxTilde_Sineq⟩ hSineq_conv
  have hprop_eqC := VariationalAnalysis.isProperConvex_erealIndicator (C := Seq ∩ P.C)
    ⟨x, hxEq, hxC⟩ (hSeq_conv.inter P.hC_convex)
  have hprop_eq := VariationalAnalysis.isProperConvex_erealIndicator (C := Seq)
    ⟨xTilde, hxTilde_Seq⟩ hSeq_conv
  have hprop_C := VariationalAnalysis.isProperConvex_erealIndicator P.hC_nonempty P.hC_convex
  rw [normalCone_eq_subdifferential_indicator, normalCone_eq_subdifferential_indicator Sineq,
    normalCone_eq_subdifferential_indicator Seq, normalCone_eq_subdifferential_indicator P.C,
    hfeas_eq, erealIndicator_inter Sineq (Seq ∩ P.C),
    VariationalAnalysis.subdifferential_add_eq_of_intrinsicInterior hprop_ineq hprop_eqC
      ⟨xTilde, by rwa [dom_erealIndicator_eq], by rwa [dom_erealIndicator_eq]⟩ x,
    erealIndicator_inter Seq P.C,
    VariationalAnalysis.subdifferential_add_eq_of_intrinsicInterior hprop_eq hprop_C
      ⟨xTilde, by rwa [dom_erealIndicator_eq], by rwa [dom_erealIndicator_eq]⟩ x, ← add_assoc]

/-- Every generalized KKT point `(x*, λ*, μ*)` yields a critical primal point `x*` of `(P)`. -/
theorem IsGeneralizedKKT.isCriticalPoint {xStar : Euc n} {lamStar : Euc m} {muStar : Euc p}
    (hkkt : P.IsGeneralizedKKT xStar lamStar muStar) : P.IsCriticalPoint xStar := by
  have hxStar : xStar ∈ P.feasibleSet := hkkt.mem_feasibleSet
  obtain ⟨⟨s, hs_h, hs_sum⟩, hcomp, heq_b, _⟩ :=
    (P.isGeneralizedKKT_def xStar lamStar muStar).mp hkkt
  rw [P.isCriticalPoint_def]; refine ⟨hxStar, s, hs_h, ?_⟩
  simp only [Set.mem_add, Set.mem_singleton_iff] at hs_sum ⊢
  obtain ⟨_, ⟨_, ⟨ug, hug, _, rfl, rfl⟩, vi, hvi, rfl⟩, vc, hvc, hs_eq⟩ := hs_sum
  have hmu_norm : P.eqMatTransposeVec muStar ∈ Optimization.normalCone P.feasibleSet xStar :=
    Optimization.mem_normalCone_iff.mpr ⟨hxStar, fun y hy ↦ by
      rw [P.inner_eqMatTransposeVec, ← P.eqMap_sub_eqMap, ((P.mem_feasibleSet_iff y).mp hy).2.2,
        (P.eqMap_eq_zero_iff xStar).mpr heq_b, sub_self, inner_zero_right]⟩
  have hvi_ineq := P.sum_subdiff_mem_normalCone_ineqSet
    (fun i ↦ (hcomp i).1) (fun i ↦ (hcomp i).2.1) (fun i ↦ (hcomp i).2.2) hvi
  have hvi_norm : vi ∈ Optimization.normalCone P.feasibleSet xStar :=
    Optimization.mem_normalCone_iff.mpr ⟨hxStar, fun y hy ↦
      (Optimization.mem_normalCone_iff.mp hvi_ineq).2 y ((P.mem_feasibleSet_iff y).mp hy).2.1⟩
  have hvc_norm : vc ∈ Optimization.normalCone P.feasibleSet xStar :=
    Optimization.mem_normalCone_iff.mpr ⟨hxStar, fun y hy ↦
      (Optimization.mem_normalCone_iff.mp hvc).2 y ((P.mem_feasibleSet_iff y).mp hy).1⟩
  exact ⟨ug, hug, P.eqMatTransposeVec muStar + vi + vc,
    Optimization.add_mem_normalCone (Optimization.add_mem_normalCone hmu_norm hvi_norm) hvc_norm,
    by rw [← hs_eq]; abel⟩

/-- **Generalized KKT characterization of criticality under StCQ**: under `P.StCQ`, `x*` is a
critical point of `(P)` iff `∃ λ* μ*, P.IsGeneralizedKKT x* λ* μ*`. -/
theorem optCondDC_generalizedKKT (hst : P.StCQ) (xStar : Euc n) :
    P.IsCriticalPoint xStar ↔ ∃ (lamStar : Euc m) (muStar : Euc p),
      P.IsGeneralizedKKT xStar lamStar muStar := by
  refine ⟨fun hcrit ↦ ?_, fun ⟨_, _, hkkt⟩ ↦ hkkt.isCriticalPoint⟩
  obtain ⟨hxStar, s, hs_h, hs_rhs⟩ := (P.isCriticalPoint_def xStar).mp hcrit
  obtain ⟨hxC, hx_ineq, hx_eq⟩ := (P.mem_feasibleSet_iff xStar).mp hxStar
  obtain ⟨_, _, hxTilde_lt, _⟩ := P.stCQ_def.mp hst
  rw [P.normalCone_feasibleSet_of_stCQ hst hxStar, P.normalCone_eqSet hx_eq,
    P.normalCone_ineqSet_of_exists_lt ⟨_, hxTilde_lt⟩ hx_ineq] at hs_rhs
  simp only [Set.mem_add, Set.mem_range, mem_ofPred_eq] at hs_rhs
  obtain ⟨ug, hug, _, ⟨_, ⟨vi, ⟨lamStar, hlam_nn, hcomp, hvi⟩, _, ⟨muStar, rfl⟩, rfl⟩, vc, hvc,
    rfl⟩, hs_eq⟩ := hs_rhs
  refine ⟨lamStar, muStar, (P.isGeneralizedKKT_def xStar lamStar muStar).mpr
    ⟨⟨s, hs_h, ?_⟩, fun i ↦ ⟨hx_ineq i, hlam_nn i, hcomp i⟩,
      (P.eqMap_eq_zero_iff xStar).mp hx_eq, hxC⟩⟩
  simp only [Set.mem_add, Set.mem_singleton_iff]
  exact ⟨ug + P.eqMatTransposeVec muStar + vi,
    ⟨ug + P.eqMatTransposeVec muStar, ⟨ug, hug, _, rfl, rfl⟩, vi, hvi, rfl⟩, vc, hvc,
    by rw [← hs_eq]; abel⟩

/-- Reformulation of `IsGeneralizedKKT` with complementarity written as `min {-c(x*), λ*} = 0`. -/
theorem isGeneralizedKKT_iff_vecMin (xStar : Euc n) (lamStar : Euc m) (muStar : Euc p) :
    P.IsGeneralizedKKT xStar lamStar muStar ↔
      (cvxSub (fun z ↦ (P.h z : EReal)) xStar ∩
        (cvxSub (fun z ↦ (P.g z : EReal)) xStar + {P.eqMatTransposeVec muStar} +
          (∑ i : Fin m, lamStar i • cvxSub (fun z ↦ (P.c i z : EReal)) xStar) +
          Optimization.normalCone P.C xStar)).Nonempty ∧
      vecMin (- P.ineqVec xStar) lamStar = 0 ∧ P.eqMatVec xStar = P.b ∧ xStar ∈ P.C := by
  rw [P.isGeneralizedKKT_def, P.vecMin_neg_eq_zero_iff]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩,
      fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩⟩

/-- Clarke KKT triple `(x*, λ*, μ*)` for `(P)` stated directly in terms of `∂_C f(x*)`. -/
def IsClarkeKKT (xStar : Euc n) (lamStar : Euc m) (muStar : Euc p) : Prop :=
  (0 : Euc n) ∈ VariationalAnalysis.clarkeGradSubdiff P.obj xStar + {P.eqMatTransposeVec muStar} +
    (∑ i : Fin m, lamStar i • cvxSub (fun z ↦ (P.c i z : EReal)) xStar) +
    Optimization.normalCone P.C xStar ∧
  (∀ i, P.c i xStar ≤ 0 ∧ 0 ≤ lamStar i ∧ lamStar i * P.c i xStar = 0) ∧
  P.eqMatVec xStar = P.b ∧ xStar ∈ P.C
lemma isClarkeKKT_def (xStar : Euc n) (lamStar : Euc m) (muStar : Euc p) :
    P.IsClarkeKKT xStar lamStar muStar ↔ (0 : Euc n) ∈
      VariationalAnalysis.clarkeGradSubdiff P.obj xStar + {P.eqMatTransposeVec muStar} +
      (∑ i : Fin m, lamStar i • cvxSub (fun z ↦ (P.c i z : EReal)) xStar) +
      Optimization.normalCone P.C xStar ∧
      (∀ i, P.c i xStar ≤ 0 ∧ 0 ≤ lamStar i ∧ lamStar i * P.c i xStar = 0) ∧
      P.eqMatVec xStar = P.b ∧ xStar ∈ P.C := Iff.rfl
@[simp, grind =]
lemma isClarkeKKT_iff (xStar : Euc n) (lamStar : Euc m) (muStar : Euc p) :
    P.IsClarkeKKT xStar lamStar muStar ↔ (0 : Euc n) ∈
      VariationalAnalysis.clarkeGradSubdiff P.obj xStar + {P.eqMatTransposeVec muStar} +
      (∑ i : Fin m, lamStar i • cvxSub (fun z ↦ (P.c i z : EReal)) xStar) +
      Optimization.normalCone P.C xStar ∧
      (∀ i, P.c i xStar ≤ 0 ∧ 0 ≤ lamStar i ∧ lamStar i * P.c i xStar = 0) ∧
      P.eqMatVec xStar = P.b ∧ xStar ∈ P.C := Iff.rfl

/-- Inclusion `∂_C f(x) ⊆ ∂g(x) - ∂h(x)` for the DC objective `f = g - h`. -/
theorem clarkeGradSubdiff_obj_subset (x : Euc n) : VariationalAnalysis.clarkeGradSubdiff P.obj x ⊆
    cvxSub (fun z ↦ (P.g z : EReal)) x - cvxSub (fun z ↦ (P.h z : EReal)) x := by
  have hobj_eq : P.obj = P.g + (-P.h) := by
    ext z; rw [P.obj_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  rw [hobj_eq, sub_eq_add_neg]
  refine (VariationalAnalysis.clarkeGradSubdiff_add_subset
    (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt P.hg
      P.continuous_g.continuousAt)
    (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt P.hh
      P.continuous_h.continuousAt).neg).trans ?_
  rw [VariationalAnalysis.clarkeGradSubdiff_neg,
    clarkeGradSubdiff_eq_cvxSubdiff P.hg x, clarkeGradSubdiff_eq_cvxSubdiff P.hh x]

/-- Every Clarke KKT triple `(x*, λ*, μ*)` of `(P)` is a generalized KKT triple of `(P)`. -/
theorem IsClarkeKKT.isGeneralizedKKT {xStar : Euc n} {lamStar : Euc m} {muStar : Euc p}
    (hckkt : P.IsClarkeKKT xStar lamStar muStar) : P.IsGeneralizedKKT xStar lamStar muStar := by
  obtain ⟨h0, hcomp, heq_b, hxC⟩ := (P.isClarkeKKT_def xStar lamStar muStar).mp hckkt
  rw [P.isGeneralizedKKT_def]; refine ⟨?_, hcomp, heq_b, hxC⟩
  simp only [Set.mem_add, Set.mem_singleton_iff] at h0
  obtain ⟨_, ⟨_, ⟨uf, huf, _, rfl, rfl⟩, vi, hvi, rfl⟩, vc, hvc, hsum0⟩ := h0
  obtain ⟨ug, hug, uh, huh, rfl⟩ := Set.mem_sub.mp (P.clarkeGradSubdiff_obj_subset xStar huf)
  refine ⟨uh, huh, ?_⟩; simp only [Set.mem_add, Set.mem_singleton_iff]
  exact ⟨ug + P.eqMatTransposeVec muStar + vi,
    ⟨ug + P.eqMatTransposeVec muStar, ⟨ug, hug, _, rfl, rfl⟩, vi, hvi, rfl⟩, vc, hvc, by
      calc ug + P.eqMatTransposeVec muStar + vi + vc
        _ = (ug - uh + P.eqMatTransposeVec muStar + vi + vc) + uh := by abel
        _ = uh := by rw [hsum0, zero_add]⟩

end DCProblem
end Papers.arxiv_2505_15369
end
