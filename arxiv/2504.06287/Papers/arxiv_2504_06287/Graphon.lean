module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v2), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06287.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Basic
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Dissociated
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Joint.Representation
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Process.Array.AldousHoover.Basic
import TauCeti.Probability.Process.Array.AldousHoover.NoiseSplit

/-!
# Graphon Functional Representations (Remark 3, Section 2.2)

Formalizes Remark 3 (Section 2.2) of `arXiv:2504.06287v2`:
* Forward construction (`rmk_graphon`, `rmk_graphon_dissociated`): graphon arrays
  `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ, ξ_i, ξ_j)}` (and `W(ξ_i, ξ_j)` in the dissociated case) are
  `{0, 1}`-valued, symmetric, jointly exchangeable, and (when `ξ` is omitted) jointly dissociated.
* Aldous–Hoover–Kallenberg representation converse (`rmk_graphon_repr`,
  `rmk_graphon_dissociated_repr`): every undirected `{0, 1}`-valued jointly exchangeable (resp.
  jointly dissociated) array admits a measurable symmetric graphon representation
  `W : ℝ → ℝ → ℝ → ℝ` (resp. `W : ℝ → ℝ → ℝ`) taking values in `[0, 1]`.

## Axioms

All definitions and theorems in this module use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section Helpers

private lemma indepFun_restrict_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Y : ∀ i, Ω → β i} (hY : iIndepFun Y P)
    (hYm : ∀ i, Measurable (Y i)) {S T : Set ι} (hST : Disjoint S T) :
    IndepFun (fun ω (i : S) ↦ Y i ω) (fun ω (i : T) ↦ Y i ω) P := by
  rw [IndepFun_iff_Indep, ← TauCeti.Probability.blockSigma_eq_comap_restrict,
    ← TauCeti.Probability.blockSigma_eq_comap_restrict]
  exact TauCeti.Probability.indep_blockSigma_of_disjoint hY hYm hST

private lemma jointlyExchangeable_of_iIndepFun_post {Ω ι β α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace α] {P : Measure Ω} {Y : ι → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ q, Measurable (Y q)) {X : ℕ × ℕ → Ω → α}
    (Φ : (ι → β) → ℕ × ℕ → α) (hΦ : Measurable Φ) (hX : ∀ p ω, X p ω = Φ (fun q ↦ Y q ω) p)
    (hperm : ∀ σ : Equiv.Perm ℕ, ∃ (τ : ι ≃ ι) (g : ι → β → β), (∀ q, Measurable (g q)) ∧
      (∀ q, IdentDistrib (fun ω ↦ g q (Y (τ q) ω)) (Y q) P P) ∧
      (∀ p ω, X (σ p.1, σ p.2) ω = Φ (fun q ↦ g q (Y (τ q) ω)) p)) :
    TauCeti.Probability.JointlyExchangeable P X := by
  rw [TauCeti.Probability.jointlyExchangeable_iff]; intro σ
  obtain ⟨τ, g, hg, hid, hσ⟩ := hperm σ
  have hY' : iIndepFun (fun q ω ↦ g q (Y (τ q) ω)) P := (hY.precomp τ.injective).comp g hg
  have hmap : P.map (fun ω q ↦ g q (Y (τ q) ω)) = P.map (fun ω q ↦ Y q ω) := by
    refine (hY'.map_fun_eq_infinitePi_map (fun q ↦ (hg q).comp (hYm (τ q)))).trans ?_
    rw [hY.map_fun_eq_infinitePi_map hYm]; congr 1; funext q; exact (hid q).map_eq
  have hm1 : Measurable (fun ω q ↦ g q (Y (τ q) ω)) :=
    Measurable.of_eval fun q ↦ (hg q).comp (hYm (τ q))
  have hm2 : Measurable (fun ω q ↦ Y q ω) := Measurable.of_eval hYm
  rw [show (fun ω p ↦ X (σ p.1, σ p.2) ω) = Φ ∘ fun ω q ↦ g q (Y (τ q) ω) from
      funext fun ω ↦ funext fun p ↦ hσ p ω,
    show (fun ω p ↦ X p ω) = Φ ∘ fun ω q ↦ Y q ω from funext fun ω ↦ funext fun p ↦ hX p ω,
    ← Measure.map_map hΦ hm1, ← Measure.map_map hΦ hm2, hmap]

private lemma jointlyDissociated_of_iIndepFun_factor {Ω ι β α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace α] {P : Measure Ω} {Y : ι → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ q, Measurable (Y q)) {X : ℕ × ℕ → Ω → α}
    (S : Set ℕ → Set ι) (hS_disj : ∀ A B : Set ℕ, Disjoint A B → Disjoint (S A) (S B))
    (ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → β) → ℕ × ℕ → α) (hψ : ∀ f, Measurable (ψ f))
    (hfac : ∀ f p ω, X (f p.1, f p.2) ω = ψ f (fun q : S (Set.range f) ↦ Y q ω) p) :
    TauCeti.Probability.JointlyDissociated P X := by
  rw [TauCeti.Probability.jointlyDissociated_iff]; intro e e' hdisj
  have hind := (indepFun_restrict_of_iIndepFun hY hYm (hS_disj _ _ hdisj)).comp (hψ e) (hψ e')
  rwa [show ψ e ∘ (fun ω (q : S (Set.range e)) ↦ Y q ω) =
        fun ω (p : ℕ × ℕ) ↦ X (e p.1, e p.2) ω from funext fun ω ↦ funext fun p ↦ (hfac e p ω).symm,
      show ψ e' ∘ (fun ω (q : S (Set.range e')) ↦ Y q ω) =
        fun ω (p : ℕ × ℕ) ↦ X (e' p.1, e' p.2) ω from
        funext fun ω ↦ funext fun p ↦ (hfac e' p ω).symm] at hind

private lemma disjoint_sum_image {α β : Type*} {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) :
    Disjoint (Sum.inl '' A₁ ∪ Sum.inr '' B₁ : Set (α ⊕ β)) (Sum.inl '' A₂ ∪ Sum.inr '' B₂) :=
  Disjoint.union_left
    (Disjoint.union_right (Set.disjoint_image_of_injective Sum.inl_injective hA)
      Set.disjoint_image_inl_image_inr)
    (Disjoint.union_right Set.disjoint_image_inl_image_inr.symm
      (Set.disjoint_image_of_injective Sum.inr_injective hB))

private lemma measurable_le_ite {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ if f ω ≤ g ω then (1 : ℕ) else 0) :=
  Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

private lemma sym2_subset_disjoint {A B : Set ℕ} (hdisj : Disjoint A B) :
    Disjoint {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A} {q : Sym2 ℕ | ∀ z ∈ q, z ∈ B} :=
  Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
    induction q using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisj (hq1 a (Sym2.mem_mk_left a b)) (hq2 a (Sym2.mem_mk_left a b))

end Helpers

/-! ## Remark 3 (Section 2.2): Graphon Functional Representations -/
section Graphon

variable {Ω : Type*}

/-- Undirected random graph indicator array `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ, ξ_i, ξ_j)}`. -/
noncomputable def graphonArray (W : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if ξₑ s(p.1, p.2) ω ≤ W (ξ ω) (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0

/-- Evaluation identity for `graphonArray`. -/
@[simp] theorem graphonArray_apply (W : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) :
    graphonArray W ξ ξᵥ ξₑ p ω =
      if ξₑ s(p.1, p.2) ω ≤ W (ξ ω) (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0 := by rfl

/-- Symmetry of `graphonArray` when `W` is symmetric in its last two arguments. -/
theorem graphonArray_symm {W : ℝ → ℝ → ℝ → ℝ} (hW : ∀ a b c : ℝ, W a b c = W a c b)
    (ξ : Ω → ℝ) (ξᵥ : ℕ → Ω → ℝ) (ξₑ : Sym2 ℕ → Ω → ℝ) (i j : ℕ) (ω : Ω) :
    graphonArray W ξ ξᵥ ξₑ (i, j) ω = graphonArray W ξ ξᵥ ξₑ (j, i) ω := by
  simp only [graphonArray_apply, Sym2.eq_swap, hW (ξ ω) (ξᵥ i ω) (ξᵥ j ω)]

/-- Dissociated undirected graphon array `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ_i, ξ_j)}`. -/
noncomputable def dissociatedGraphonArray (W : ℝ → ℝ → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if ξₑ s(p.1, p.2) ω ≤ W (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0

/-- Evaluation identity for `dissociatedGraphonArray`. -/
@[simp] theorem dissociatedGraphonArray_apply (W : ℝ → ℝ → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) :
    dissociatedGraphonArray W ξᵥ ξₑ p ω =
      if ξₑ s(p.1, p.2) ω ≤ W (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0 := by rfl

/-- Symmetry of `dissociatedGraphonArray` when `W` is symmetric. -/
theorem dissociatedGraphonArray_symm {W : ℝ → ℝ → ℝ} (hW : ∀ a b : ℝ, W a b = W b a)
    (ξᵥ : ℕ → Ω → ℝ) (ξₑ : Sym2 ℕ → Ω → ℝ) (i j : ℕ) (ω : Ω) :
    dissociatedGraphonArray W ξᵥ ξₑ (i, j) ω = dissociatedGraphonArray W ξᵥ ξₑ (j, i) ω := by
  simp only [dissociatedGraphonArray_apply, Sym2.eq_swap, hW (ξᵥ i ω) (ξᵥ j ω)]

/-- **Remark 3 (Section 2.2, general undirected case)**: `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ, ξ_i, ξ_j)}`
is `{0, 1}`-valued, symmetric, and jointly exchangeable. -/
theorem rmk_graphon [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → ℝ → ℝ → ℝ} (hWm : Measurable (fun x : ℝ × ℝ × ℝ ↦ W x.1 x.2.1 x.2.2))
    (hW_symm : ∀ a b c : ℝ, W a b c = W a c b)
    {ξ : Ω → ℝ} {ξᵥ : ℕ → Ω → ℝ} {ξₑ : Sym2 ℕ → Ω → ℝ}
    (hξm : Measurable ξ) (hξᵥm : ∀ i, Measurable (ξᵥ i)) (hξₑm : ∀ q, Measurable (ξₑ q))
    (hξ_law : HasLaw ξ (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξᵥ_law : ∀ i, HasLaw (ξᵥ i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξₑ_law : ∀ q, HasLaw (ξₑ q) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hindep : iIndepFun (Sum.elim (fun _ : Unit ↦ ξ) (Sum.elim ξᵥ ξₑ)) P) :
    IsLossIndicators (graphonArray W ξ ξᵥ ξₑ) ∧
      (∀ i j ω, graphonArray W ξ ξᵥ ξₑ (i, j) ω = graphonArray W ξ ξᵥ ξₑ (j, i) ω) ∧
      TauCeti.Probability.JointlyExchangeable P (graphonArray W ξ ξᵥ ξₑ) := by
  have := (inferInstance : IsProbabilityMeasure P)
  let ι := Unit ⊕ ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℝ := Sum.elim (fun _ : Unit ↦ ξ) (Sum.elim ξᵥ ξₑ)
  have hYm : ∀ q : ι, Measurable (Y q) := by rintro (⟨⟩ | i | q); exacts [hξm, hξᵥm i, hξₑm q]
  have hY_law : ∀ q : ι, HasLaw (Y q) (TauCeti.Probability.uniformMeasure 0 1) P := by
    rintro (⟨⟩ | i | q); exacts [hξ_law, hξᵥ_law i, hξₑ_law q]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ measurable_le_ite (hξₑm s(p.1, p.2))
    (hWm.comp (hξm.prodMk ((hξᵥm p.1).prodMk (hξᵥm p.2)))),
    fun p ω ↦ by simp only [graphonArray_apply]; split_ifs <;> simp⟩,
    graphonArray_symm hW_symm ξ ξᵥ ξₑ, ?_⟩
  let Φ : (ι → ℝ) → ℕ × ℕ → ℕ := fun y p ↦
    if y (Sum.inr (Sum.inr s(p.1, p.2))) ≤
        W (y (Sum.inl ())) (y (Sum.inr (Sum.inl p.1))) (y (Sum.inr (Sum.inl p.2)))
      then 1 else 0
  have coord : ∀ q : ι, Measurable fun y : ι → ℝ ↦ y q := measurable_pi_apply
  have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ measurable_le_ite (coord _)
    (hWm.comp ((coord _).prodMk ((coord _).prodMk (coord _))))
  refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
  let τ : ι ≃ ι := Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr σ (Sym2.equivCongr σ))
  exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, fun q ↦ (hY_law (τ q)).identDistrib (hY_law q),
    fun p ω ↦ by simp [Φ, τ]⟩

/-- **Remark 3 (Section 2.2, dissociated case)**: `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ_i, ξ_j)}` is
`{0, 1}`-valued, symmetric, jointly exchangeable, and jointly dissociated. -/
theorem rmk_graphon_dissociated [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → ℝ → ℝ} (hWm : Measurable (Function.uncurry W)) (hW_symm : ∀ a b : ℝ, W a b = W b a)
    {ξᵥ : ℕ → Ω → ℝ} {ξₑ : Sym2 ℕ → Ω → ℝ}
    (hξᵥm : ∀ i, Measurable (ξᵥ i)) (hξₑm : ∀ q, Measurable (ξₑ q))
    (hξᵥ_law : ∀ i, HasLaw (ξᵥ i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξₑ_law : ∀ q, HasLaw (ξₑ q) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hindep : iIndepFun (Sum.elim ξᵥ ξₑ) P) :
    IsLossIndicators (dissociatedGraphonArray W ξᵥ ξₑ) ∧
      (∀ i j ω, dissociatedGraphonArray W ξᵥ ξₑ (i, j) ω =
        dissociatedGraphonArray W ξᵥ ξₑ (j, i) ω) ∧
      TauCeti.Probability.JointlyExchangeable P (dissociatedGraphonArray W ξᵥ ξₑ) ∧
      TauCeti.Probability.JointlyDissociated P (dissociatedGraphonArray W ξᵥ ξₑ) := by
  have := (inferInstance : IsProbabilityMeasure P)
  let ι := ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℝ := Sum.elim ξᵥ ξₑ
  have hYm : ∀ q : ι, Measurable (Y q) := by rintro (i | q); exacts [hξᵥm i, hξₑm q]
  have hY_law : ∀ q : ι, HasLaw (Y q) (TauCeti.Probability.uniformMeasure 0 1) P := by
    rintro (i | q); exacts [hξᵥ_law i, hξₑ_law q]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ measurable_le_ite (hξₑm s(p.1, p.2))
    (hWm.comp ((hξᵥm p.1).prodMk (hξᵥm p.2))),
    fun p ω ↦ by simp only [dissociatedGraphonArray_apply]; split_ifs <;> simp⟩,
    dissociatedGraphonArray_symm hW_symm ξᵥ ξₑ, ?_, ?_⟩
  · let Φ : (ι → ℝ) → ℕ × ℕ → ℕ := fun y p ↦
      if y (Sum.inr s(p.1, p.2)) ≤ W (y (Sum.inl p.1)) (y (Sum.inl p.2)) then 1 else 0
    have coord : ∀ q : ι, Measurable fun y : ι → ℝ ↦ y q := measurable_pi_apply
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ measurable_le_ite (coord _)
      (hWm.comp ((coord _).prodMk (coord _)))
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr σ (Sym2.equivCongr σ)
    exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, fun q ↦ (hY_law (τ q)).identDistrib (hY_law q),
      fun p ω ↦ by simp [Φ, τ]⟩
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℝ) → ℕ × ℕ → ℕ := fun f v p ↦
      if v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨s(f p.1, f p.2), fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩, rfl⟩⟩ ≤
        W (v ⟨Sum.inl (f p.1), Or.inl ⟨f p.1, ⟨p.1, rfl⟩, rfl⟩⟩)
          (v ⟨Sum.inl (f p.2), Or.inl ⟨f p.2, ⟨p.2, rfl⟩, rfl⟩⟩)
      then 1 else 0
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦
      have coordS : ∀ q : S (Set.range f), Measurable fun v : S (Set.range f) → ℝ ↦ v q :=
        measurable_pi_apply
      Measurable.of_eval fun p ↦ measurable_le_ite (coordS _)
        (hWm.comp ((coordS _).prodMk (coordS _)))
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image h (sym2_subset_disjoint h)) ψ hψ fun _ _ _ ↦ rfl

private lemma map_val_unitInterval :
    (volume : Measure unitInterval).map (Subtype.val : unitInterval → ℝ) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  ext s hs
  rw [Measure.map_apply continuous_subtype_val.measurable hs,
    unitInterval.volume_def, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun t ht ↦ MeasurableSet.subtype_image
        (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) ht)
      _ (hs.preimage continuous_subtype_val.measurable),
    Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype,
    TauCeti.Probability.uniformMeasure_eq_smul, smul_apply, Measure.restrict_apply hs]
  have hrange : {x : ℝ | x ∈ unitInterval} = Set.Icc (0 : ℝ) 1 := rfl
  have hIoc : Set.Ioc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 \ {0} := by
    ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff,
      lt_iff_le_and_ne]
    tauto
  have hdiff : volume (s ∩ (Set.Icc (0 : ℝ) 1 \ {0})) = volume (s ∩ Set.Icc (0 : ℝ) 1) := by
    rw [← Set.inter_sdiff_assoc]
    exact measure_sdiff_null Real.volume_singleton
  rw [hrange, hIoc, hdiff, show (ENNReal.ofReal (1 - 0))⁻¹ = (1 : ℝ≥0∞) by norm_num, one_smul]

private lemma volume_unitInterval_Iic_val (w : ℝ) (hw1 : w ≤ 1) :
    (volume : Measure unitInterval) {s : unitInterval | (s : ℝ) ≤ w} = ENNReal.ofReal w := by
  have hpre : {s : unitInterval | (s : ℝ) ≤ w} =
      (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Iic w := rfl
  rw [hpre, ← Measure.map_apply continuous_subtype_val.measurable measurableSet_Iic,
    map_val_unitInterval, TauCeti.Probability.uniformMeasure_apply,
    show Set.Iic w ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 w by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨hxw, hx0, _⟩ ↦ ⟨hx0, hxw⟩, fun ⟨hx0, hxw⟩ ↦ ⟨hxw, hx0, hxw.trans hw1⟩⟩,
    Real.volume_Ioc, sub_zero]
  simp

private abbrev AHNoise :=
  TauCeti.Probability.AldousHoover.NoiseIndex Unit (Sym2 ℕ) → unitInterval

private noncomputable def ahNoiseMeasure : Measure AHNoise :=
  TauCeti.Probability.AldousHoover.noiseMeasure Unit (Sym2 ℕ)

private lemma ahNoiseMeasure_def :
    ahNoiseMeasure = TauCeti.Probability.AldousHoover.noiseMeasure Unit (Sym2 ℕ) := rfl

private instance : IsProbabilityMeasure ahNoiseMeasure := by
  rw [ahNoiseMeasure_def]; infer_instance

private noncomputable def canonicalF'
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (q : unitInterval × unitInterval × unitInterval × unitInterval) : ℕ :=
  let v := if q.2.1 ≤ q.2.2.1 then F q else F (q.1, q.2.2.1, q.2.1, q.2.2.2)
  if v = 1 then 1 else 0

private lemma canonicalF'_def
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (q : unitInterval × unitInterval × unitInterval × unitInterval) :
    canonicalF' F q =
      if (if q.2.1 ≤ q.2.2.1 then F q else F (q.1, q.2.2.1, q.2.1, q.2.2.2)) = 1
      then 1 else 0 := rfl

private lemma canonicalF'_zero_or_one
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (q : unitInterval × unitInterval × unitInterval × unitInterval) :
    canonicalF' F q = 0 ∨ canonicalF' F q = 1 := by
  dsimp [canonicalF']; split_ifs <;> simp

private noncomputable def canonicalW₀
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (t : unitInterval × unitInterval × unitInterval) : ℝ :=
  ∫ s : unitInterval, (if canonicalF' F (t.1, t.2.1, t.2.2, s) = 1 then (1 : ℝ) else 0) ∂volume

private noncomputable def canonicalW
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (a b c : ℝ) : ℝ :=
  canonicalW₀ F
    (Set.projIcc 0 1 zero_le_one a, Set.projIcc 0 1 zero_le_one b, Set.projIcc 0 1 zero_le_one c)

private lemma canonicalW_apply
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (a b c : unitInterval) :
    canonicalW F (a : ℝ) (b : ℝ) (c : ℝ) = canonicalW₀ F (a, b, c) := by
  simp [canonicalW, Set.projIcc_val]

private noncomputable def ahGlobal (u : AHNoise) : ℝ :=
  (u TauCeti.Probability.AldousHoover.NoiseIndex.global : ℝ)

private noncomputable def ahVertex (i : ℕ) (u : AHNoise) : ℝ :=
  (u (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () i) : ℝ)

private noncomputable def ahCell (q : Sym2 ℕ) (u : AHNoise) : ℝ :=
  (u (TauCeti.Probability.AldousHoover.NoiseIndex.cell q) : ℝ)

private lemma measurable_ahGlobal : Measurable ahGlobal :=
  continuous_subtype_val.measurable.comp
    (measurable_pi_apply TauCeti.Probability.AldousHoover.NoiseIndex.global)

private lemma measurable_ahVertex (i : ℕ) : Measurable (ahVertex i) :=
  continuous_subtype_val.measurable.comp
    (measurable_pi_apply (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () i))

private lemma measurable_ahCell (q : Sym2 ℕ) : Measurable (ahCell q) :=
  continuous_subtype_val.measurable.comp
    (measurable_pi_apply (TauCeti.Probability.AldousHoover.NoiseIndex.cell q))

private lemma hasLaw_eval_ahNoise
    (q : TauCeti.Probability.AldousHoover.NoiseIndex Unit (Sym2 ℕ)) :
    HasLaw (fun u : AHNoise ↦ (u q : ℝ)) (TauCeti.Probability.uniformMeasure 0 1)
      ahNoiseMeasure :=
  ⟨(continuous_subtype_val.measurable.comp (measurable_pi_apply q)).aemeasurable, by
    rw [ahNoiseMeasure_def,
      show (fun u : AHNoise ↦ (u q : ℝ)) = Subtype.val ∘ (fun u : AHNoise ↦ u q) from rfl,
      ← Measure.map_map continuous_subtype_val.measurable (measurable_pi_apply q),
      TauCeti.Probability.AldousHoover.map_eval_noiseMeasure, map_val_unitInterval]⟩

private lemma iIndepFun_ah_full :
    iIndepFun (Sum.elim (fun _ : Unit ↦ ahGlobal) (Sum.elim ahVertex ahCell))
      ahNoiseMeasure := by
  let idx : Unit ⊕ ℕ ⊕ Sym2 ℕ → TauCeti.Probability.AldousHoover.NoiseIndex Unit (Sym2 ℕ)
    | Sum.inl _ => .global
    | Sum.inr (Sum.inl i) => .vertex () i
    | Sum.inr (Sum.inr q) => .cell q
  have hinj : Function.Injective idx := by
    rintro (⟨⟩ | i | q) (⟨⟩ | j | r) h <;> cases h <;> rfl
  have h1 := ((TauCeti.Probability.AldousHoover.iIndepFun_eval_noiseMeasure Unit (Sym2 ℕ)).precomp
    hinj).comp (fun _ ↦ Subtype.val) (fun _ ↦ continuous_subtype_val.measurable)
  rw [ahNoiseMeasure_def]
  rwa [show (fun x ↦ Subtype.val ∘ fun u : AHNoise ↦ u (idx x)) =
      Sum.elim (fun _ : Unit ↦ ahGlobal) (Sum.elim ahVertex ahCell) by
    ext (⟨⟩ | i | q) u <;> rfl] at h1

private lemma iIndepFun_ah_dissociated :
    iIndepFun (Sum.elim ahVertex ahCell) ahNoiseMeasure := by
  let idx : ℕ ⊕ Sym2 ℕ → TauCeti.Probability.AldousHoover.NoiseIndex Unit (Sym2 ℕ)
    | Sum.inl i => .vertex () i
    | Sum.inr q => .cell q
  have hinj : Function.Injective idx := by
    rintro (i | q) (j | r) h <;> cases h <;> rfl
  have h1 := ((TauCeti.Probability.AldousHoover.iIndepFun_eval_noiseMeasure Unit (Sym2 ℕ)).precomp
    hinj).comp (fun _ ↦ Subtype.val) (fun _ ↦ continuous_subtype_val.measurable)
  rw [ahNoiseMeasure_def]
  rwa [show (fun x ↦ Subtype.val ∘ fun u : AHNoise ↦ u (idx x)) = Sum.elim ahVertex ahCell by
    ext (i | q) u <;> rfl] at h1

private lemma measurable_canonicalF'
    {F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ} (hFm : Measurable F) :
    Measurable (canonicalF' F) := by
  have hle : MeasurableSet {q : unitInterval × unitInterval × unitInterval × unitInterval |
      q.2.1 ≤ q.2.2.1} :=
    measurableSet_le (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hswap : Measurable fun q : unitInterval × unitInterval × unitInterval × unitInterval ↦
      (q.1, q.2.2.1, q.2.1, q.2.2.2) :=
    measurable_fst.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact Measurable.ite ((measurableSet_singleton 1).preimage
    (Measurable.ite hle hFm (hFm.comp hswap))) measurable_const measurable_const

private lemma canonicalF'_symm (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (a b c s : unitInterval) : canonicalF' F (a, b, c, s) = canonicalF' F (a, c, b, s) := by
  dsimp [canonicalF']
  rcases lt_trichotomy b c with h | rfl | h
  · simp [h.le, h.not_ge]
  · rfl
  · simp [h.le, h.not_ge]

private lemma canonicalW₀_mem_Icc
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ)
    (t : unitInterval × unitInterval × unitInterval) :
    canonicalW₀ F t ∈ Set.Icc (0 : ℝ) 1 := ⟨
  integral_nonneg fun s ↦ by split_ifs <;> norm_num,
  (integral_mono_of_nonneg (ae_of_all _ fun s ↦ by split_ifs <;> norm_num)
    (integrable_const 1) (ae_of_all _ fun s ↦ by split_ifs <;> norm_num)).trans_eq (by simp)⟩

private lemma canonicalW₀_eq_measure
    {F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ}
    (hF'm : Measurable (canonicalF' F)) (t : unitInterval × unitInterval × unitInterval) :
    (volume : Measure unitInterval) {s : unitInterval | canonicalF' F (t.1, t.2.1, t.2.2, s) = 1} =
      ENNReal.ofReal (canonicalW₀ F t) := by
  have hmS : MeasurableSet {s : unitInterval | canonicalF' F (t.1, t.2.1, t.2.2, s) = 1} :=
    (measurableSet_singleton 1).preimage (hF'm.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have hint : canonicalW₀ F t =
      ((volume : Measure unitInterval) {s : unitInterval |
        canonicalF' F (t.1, t.2.1, t.2.2, s) = 1}).toReal := by
    simp only [canonicalW₀]
    rw [show (fun s : unitInterval ↦ if canonicalF' F (t.1, t.2.1, t.2.2, s) = 1 then (1 : ℝ)
        else 0) = Set.indicator {s : unitInterval | canonicalF' F (t.1, t.2.1, t.2.2, s) = 1}
        (fun _ ↦ 1) by ext s; simp [Set.indicator],
      integral_indicator hmS, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [hint, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma measurable_canonicalW
    {F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ}
    (hF'm : Measurable (canonicalF' F)) :
    Measurable fun x : ℝ × ℝ × ℝ ↦ canonicalW F x.1 x.2.1 x.2.2 := by
  have hψm : Measurable fun r : (unitInterval × unitInterval × unitInterval) × unitInterval ↦
      if canonicalF' F (r.1.1, r.1.2.1, r.1.2.2, r.2) = 1 then (1 : ℝ) else 0 :=
    Measurable.ite ((measurableSet_singleton 1).preimage (hF'm.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))))
      measurable_const measurable_const
  have hW₀_m : Measurable (canonicalW₀ F) :=
    hψm.stronglyMeasurable.integral_prod_right'.measurable
  have hproj_m : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  exact hW₀_m.comp ((hproj_m.comp measurable_fst).prodMk
    ((hproj_m.comp (measurable_fst.comp measurable_snd)).prodMk
      (hproj_m.comp (measurable_snd.comp measurable_snd))))

private lemma canonicalW_symm
    (F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ) (a b c : ℝ) :
    canonicalW F a b c = canonicalW F a c b := by
  simp only [canonicalW, canonicalW₀, canonicalF'_symm]

private lemma canonicalW_indep_fst
    {F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ}
    (hF_ign : ∀ x x' y z s, F (x, y, z, s) = F (x', y, z, s)) (a a' b c : ℝ) :
    canonicalW F a b c = canonicalW F a' b c := by
  dsimp [canonicalW, canonicalW₀]; congr 1; funext s
  have hF'ign : ∀ x x' y z s, canonicalF' F (x, y, z, s) = canonicalF' F (x', y, z, s) := by
    intro x x' y z s; dsimp [canonicalF']; rw [hF_ign x x' y z s, hF_ign x x' z y s]
  rw [hF'ign (Set.projIcc 0 1 zero_le_one a) (Set.projIcc 0 1 zero_le_one a')]

attribute [local irreducible] ahNoiseMeasure canonicalF' canonicalW₀ canonicalW

private lemma slice_edge_measure_eq
    {F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ}
    (hF'm : Measurable (canonicalF' F))
    (hW_symm : ∀ a b c : ℝ, canonicalW F a b c = canonicalW F a c b)
    {I : Finset (ℕ × ℕ)} (f : I → ℕ) (v : unitInterval × (ℕ → unitInterval))
    {e : Sym2 ℕ} (he : e ∈ I.image fun p ↦ s(p.1, p.2)) :
    (volume : Measure unitInterval) {s : unitInterval | ∀ p : I, s(p.1.1, p.1.2) = e →
        (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p.1.1 : ℝ) (v.2 p.1.2 : ℝ) then (1 : ℕ)
          else 0) = f p} =
      (volume : Measure unitInterval) {s : unitInterval | ∀ p : I, s(p.1.1, p.1.2) = e →
        canonicalF' F (v.1, v.2 p.1.1, v.2 p.1.2, s) = f p} := by
  obtain ⟨p₀, hp₀I, hp₀e⟩ := Finset.mem_image.mp he
  let q₀ : I := ⟨p₀, hp₀I⟩
  have hF'_01 : ∀ q, canonicalF' F q = 0 ∨ canonicalF' F q = 1 := canonicalF'_zero_or_one F
  have hW_eq : canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ) (v.2 p₀.2 : ℝ) =
      canonicalW₀ F (v.1, v.2 p₀.1, v.2 p₀.2) := canonicalW_apply F v.1 (v.2 p₀.1) (v.2 p₀.2)
  have hsym_val₁ : ∀ q : I, s(q.1.1, q.1.2) = e → ∀ s : unitInterval,
      (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 q.1.1 : ℝ) (v.2 q.1.2 : ℝ) then (1 : ℕ) else 0) =
      (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ) (v.2 p₀.2 : ℝ) then (1 : ℕ) else 0) := by
    intro q hqe s
    rcases Sym2.eq_iff.mp (hqe.trans hp₀e.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hW_symm]
  have hsym_val₂ : ∀ q : I, s(q.1.1, q.1.2) = e → ∀ s : unitInterval,
      canonicalF' F (v.1, v.2 q.1.1, v.2 q.1.2, s) =
      canonicalF' F (v.1, v.2 p₀.1, v.2 p₀.2, s) := by
    intro q hqe s
    rcases Sym2.eq_iff.mp (hqe.trans hp₀e.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, canonicalF'_symm]
  by_cases hcons : ∀ q : I, s(q.1.1, q.1.2) = e → f q = f q₀
  · have hS₁_eq : {s : unitInterval | ∀ p : I, s(p.1.1, p.1.2) = e →
          (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p.1.1 : ℝ) (v.2 p.1.2 : ℝ) then (1 : ℕ)
            else 0) = f p} =
        {s : unitInterval |
          (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ) (v.2 p₀.2 : ℝ) then (1 : ℕ) else 0) =
            f q₀} := by
      ext s; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h q₀ hp₀e, fun h q hqe ↦ by rw [hsym_val₁ q hqe s, hcons q hqe]; exact h⟩
    have hS₂_eq : {s : unitInterval | ∀ p : I, s(p.1.1, p.1.2) = e →
          canonicalF' F (v.1, v.2 p.1.1, v.2 p.1.2, s) = f p} =
        {s : unitInterval | canonicalF' F (v.1, v.2 p₀.1, v.2 p₀.2, s) = f q₀} := by
      ext s; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h q₀ hp₀e, fun h q hqe ↦ by rw [hsym_val₂ q hqe s, hcons q hqe]; exact h⟩
    rw [hS₁_eq, hS₂_eq]
    have hvol₁ : (volume : Measure unitInterval) {s : unitInterval |
        (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ) (v.2 p₀.2 : ℝ) then (1 : ℕ) else 0) =
          1} = ENNReal.ofReal (canonicalW₀ F (v.1, v.2 p₀.1, v.2 p₀.2)) := by
      rw [show {s : unitInterval | (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ)
          (v.2 p₀.2 : ℝ) then (1 : ℕ) else 0) = 1} =
          {s : unitInterval | (s : ℝ) ≤ canonicalW₀ F (v.1, v.2 p₀.1, v.2 p₀.2)} by
        ext s; simp only [Set.mem_ofPred_eq, hW_eq]; split_ifs <;> simp_all]
      exact volume_unitInterval_Iic_val _ (canonicalW₀_mem_Icc F _).2
    have hvol₂ := canonicalW₀_eq_measure hF'm (v.1, v.2 p₀.1, v.2 p₀.2)
    rcases eq_or_ne (f q₀) 1 with h1 | hne1
    · simp only [h1, hvol₁, hvol₂]
    · rcases eq_or_ne (f q₀) 0 with h0 | hne0
      · have hmA : MeasurableSet {s : unitInterval |
            (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ) (v.2 p₀.2 : ℝ) then (1 : ℕ)
              else 0) = 1} :=
          (measurableSet_singleton 1).preimage
            (measurable_le_ite continuous_subtype_val.measurable measurable_const)
        have hmB : MeasurableSet {s : unitInterval |
            canonicalF' F (v.1, v.2 p₀.1, v.2 p₀.2, s) = 1} :=
          (measurableSet_singleton 1).preimage (hF'm.comp
            (measurable_const.prodMk (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))))
        rw [show {s : unitInterval | (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ)
              (v.2 p₀.2 : ℝ) then (1 : ℕ) else 0) = f q₀} =
              {s : unitInterval | (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ)
                (v.2 p₀.2 : ℝ) then (1 : ℕ) else 0) = 1}ᶜ by
              ext s; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, h0]
              split_ifs <;> simp,
            show {s : unitInterval | canonicalF' F (v.1, v.2 p₀.1, v.2 p₀.2, s) = f q₀} =
              {s : unitInterval | canonicalF' F (v.1, v.2 p₀.1, v.2 p₀.2, s) = 1}ᶜ by
              ext s; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, h0]
              rcases hF'_01 (v.1, v.2 p₀.1, v.2 p₀.2, s) with h | h <;> simp [h],
            measure_compl hmA (measure_ne_top _ _), measure_compl hmB (measure_ne_top _ _),
            hvol₁, hvol₂]
      · have hE₁ : {s : unitInterval | (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p₀.1 : ℝ)
            (v.2 p₀.2 : ℝ) then (1 : ℕ) else 0) = f q₀} = ∅ := by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          split_ifs <;> simp [hne1.symm, hne0.symm]
        have hE₂ : {s : unitInterval |
            canonicalF' F (v.1, v.2 p₀.1, v.2 p₀.2, s) = f q₀} = ∅ := by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rcases hF'_01 (v.1, v.2 p₀.1, v.2 p₀.2, s) with h | h <;>
            simp [h, hne1.symm, hne0.symm]
        rw [hE₁, hE₂, measure_empty]
  · push Not at hcons
    obtain ⟨q, hqe, hneq⟩ := hcons
    have hS₁_empty : {s : unitInterval | ∀ p : I, s(p.1.1, p.1.2) = e →
          (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p.1.1 : ℝ) (v.2 p.1.2 : ℝ) then (1 : ℕ)
            else 0) = f p} = ∅ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
      have h1 := h q hqe; rw [hsym_val₁ q hqe s] at h1; exact hneq (h1.symm.trans (h q₀ hp₀e))
    have hS₂_empty : {s : unitInterval | ∀ p : I, s(p.1.1, p.1.2) = e →
          canonicalF' F (v.1, v.2 p.1.1, v.2 p.1.2, s) = f p} = ∅ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
      have h1 := h q hqe; rw [hsym_val₂ q hqe s] at h1; exact hneq (h1.symm.trans (h q₀ hp₀e))
    rw [hS₁_empty, hS₂_empty, measure_empty]

private lemma graphon_eq_canonicalF'
    {F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ}
    (hF'm : Measurable (canonicalF' F))
    (hW_m : Measurable fun x : ℝ × ℝ × ℝ ↦ canonicalW F x.1 x.2.1 x.2.2)
    (hW_symm : ∀ a b c : ℝ, canonicalW F a b c = canonicalW F a c b)
    (hm_GW : Measurable fun u p ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p u) :
    ahNoiseMeasure.map (fun u p ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p u) =
      ahNoiseMeasure.map
        (fun u p ↦ TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p u) := by
  have hm_jF' :
      Measurable fun u p ↦ TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p u :=
    TauCeti.Probability.AldousHoover.measurable_jointArray (canonicalF' F) hF'm
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ × ℕ ↦ ℕ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun S hS ↦ ?_) (by simp)
  obtain ⟨I, T, hT, rfl⟩ := (mem_measurableCylinders _).mp hS
  have hres_m : Measurable (I.restrict : (ℕ × ℕ → ℕ) → I → ℕ) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply p.1
  rw [MeasureTheory.cylinder,
    ← Measure.map_apply hres_m hT, ← Measure.map_apply hres_m hT,
    Measure.map_map hres_m hm_GW, Measure.map_map hres_m hm_jF']
  suffices hcyl : ∀ f : ∀ p : I, ℕ,
      (ahNoiseMeasure.map
        (fun u (p : I) ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p.1 u)) {f} =
      (ahNoiseMeasure.map (fun u (p : I) ↦
        TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p.1 u)) {f} by
    have hmap_eq : ahNoiseMeasure.map (fun u (p : I) ↦
          graphonArray (canonicalW F) ahGlobal ahVertex ahCell p.1 u) =
        ahNoiseMeasure.map (fun u (p : I) ↦
          TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p.1 u) :=
      Measure.ext_of_singleton hcyl
    change (ahNoiseMeasure.map (fun u (p : I) ↦
          graphonArray (canonicalW F) ahGlobal ahVertex ahCell p.1 u)) T =
        (ahNoiseMeasure.map (fun u (p : I) ↦
          TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p.1 u)) T
    rw [hmap_eq]
  intro f
  have hm1I : Measurable fun u (p : I) ↦
      graphonArray (canonicalW F) ahGlobal ahVertex ahCell p.1 u :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.1).comp hm_GW
  have hm2I : Measurable fun u (p : I) ↦
      TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p.1 u :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.1).comp hm_jF'
  rw [Measure.map_apply hm1I (measurableSet_singleton f),
    Measure.map_apply hm2I (measurableSet_singleton f)]
  let split : AHNoise → (unitInterval × (ℕ → unitInterval)) × (Sym2 ℕ → unitInterval) :=
    fun u ↦ ((u TauCeti.Probability.AldousHoover.NoiseIndex.global,
      fun i ↦ u (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () i)),
      fun q ↦ u (TauCeti.Probability.AldousHoover.NoiseIndex.cell q))
  let νV : Measure (unitInterval × (ℕ → unitInterval)) :=
    (volume : Measure unitInterval).prod
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
  let νE : Measure (Sym2 ℕ → unitInterval) :=
    Measure.infinitePi fun _ : Sym2 ℕ ↦ (volume : Measure unitInterval)
  have hsplit : ahNoiseMeasure.map split = νV.prod νE := by
    rw [ahNoiseMeasure_def]
    exact TauCeti.Probability.AldousHoover.map_global_vertex_cell_noiseMeasure
      (κ := Unit) (ι := Sym2 ℕ) (v := fun i : ℕ ↦ ((), i)) (c := id)
      (fun a b h ↦ by simpa using h) Function.injective_id
  have hsplit_m : Measurable split :=
    ((measurable_pi_apply TauCeti.Probability.AldousHoover.NoiseIndex.global).prodMk
      (Measurable.of_eval fun i ↦
        measurable_pi_apply (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () i))).prodMk
      (Measurable.of_eval fun q ↦
        measurable_pi_apply (TauCeti.Probability.AldousHoover.NoiseIndex.cell q))
  let A₁ : Set ((unitInterval × (ℕ → unitInterval)) × (Sym2 ℕ → unitInterval)) :=
    {r | ∀ p : I, (if (r.2 s(p.1.1, p.1.2) : ℝ) ≤ canonicalW F (r.1.1 : ℝ) (r.1.2 p.1.1 : ℝ)
      (r.1.2 p.1.2 : ℝ) then (1 : ℕ) else 0) = f p}
  let A₂ : Set ((unitInterval × (ℕ → unitInterval)) × (Sym2 ℕ → unitInterval)) :=
    {r | ∀ p : I, canonicalF' F (r.1.1, r.1.2 p.1.1, r.1.2 p.1.2, r.2 s(p.1.1, p.1.2)) = f p}
  have hA₁_m : MeasurableSet A₁ := by
    rw [show A₁ = ⋂ p : I, {r : (unitInterval × (ℕ → unitInterval)) ×
        (Sym2 ℕ → unitInterval) | (if (r.2 s(p.1.1, p.1.2) : ℝ) ≤ canonicalW F (r.1.1 : ℝ)
        (r.1.2 p.1.1 : ℝ) (r.1.2 p.1.2 : ℝ) then (1 : ℕ) else 0) = f p} by ext r; simp [A₁]]
    refine MeasurableSet.iInter fun p ↦ ?_
    have hm_e :
        Measurable fun r : (unitInterval × (ℕ → unitInterval)) × (Sym2 ℕ → unitInterval) ↦
          (r.2 s(p.1.1, p.1.2) : ℝ) :=
      continuous_subtype_val.measurable.comp
        ((measurable_pi_apply s(p.1.1, p.1.2)).comp measurable_snd)
    have hm_w :
        Measurable fun r : (unitInterval × (ℕ → unitInterval)) × (Sym2 ℕ → unitInterval) ↦
          canonicalW F (r.1.1 : ℝ) (r.1.2 p.1.1 : ℝ) (r.1.2 p.1.2 : ℝ) :=
      hW_m.comp
        ((continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        ((continuous_subtype_val.measurable.comp ((measurable_pi_apply p.1.1).comp
          (measurable_snd.comp measurable_fst))).prodMk
          (continuous_subtype_val.measurable.comp ((measurable_pi_apply p.1.2).comp
            (measurable_snd.comp measurable_fst)))))
    exact (measurableSet_singleton (f p)).preimage (measurable_le_ite hm_e hm_w)
  have hA₂_m : MeasurableSet A₂ := by
    rw [show A₂ = ⋂ p : I, {r : (unitInterval × (ℕ → unitInterval)) ×
        (Sym2 ℕ → unitInterval) | canonicalF' F (r.1.1, r.1.2 p.1.1, r.1.2 p.1.2,
        r.2 s(p.1.1, p.1.2)) = f p} by ext r; simp [A₂]]
    refine MeasurableSet.iInter fun p ↦ ?_
    exact (measurableSet_singleton (f p)).preimage (hF'm.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_pi_apply p.1.1).comp (measurable_snd.comp measurable_fst)).prodMk
          (((measurable_pi_apply p.1.2).comp (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_pi_apply s(p.1.1, p.1.2)).comp measurable_snd)))))
  have hpre₁ :
      (fun u (p : I) ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p.1 u) ⁻¹' {f} =
      split ⁻¹' A₁ := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, A₁, Set.mem_ofPred_eq,
      split, graphonArray_apply, ahGlobal, ahVertex, ahCell]; rfl
  have hpre₂ : (fun u (p : I) ↦
        TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p.1 u) ⁻¹' {f} =
      split ⁻¹' A₂ := by
    ext u; simp [A₂, split, TauCeti.Probability.AldousHoover.jointArray_apply, funext_iff]
  rw [hpre₁, hpre₂, ← Measure.map_apply hsplit_m hA₁_m, ← Measure.map_apply hsplit_m hA₂_m,
    hsplit, Measure.prod_apply hA₁_m, Measure.prod_apply hA₂_m]
  refine lintegral_congr fun v ↦ ?_
  let E : Finset (Sym2 ℕ) := I.image fun p ↦ s(p.1, p.2)
  let S₁ : Sym2 ℕ → Set unitInterval := fun e ↦
    {s | ∀ p : I, s(p.1.1, p.1.2) = e →
      (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p.1.1 : ℝ) (v.2 p.1.2 : ℝ) then (1 : ℕ) else 0) =
        f p}
  let S₂ : Sym2 ℕ → Set unitInterval := fun e ↦
    {s | ∀ p : I, s(p.1.1, p.1.2) = e → canonicalF' F (v.1, v.2 p.1.1, v.2 p.1.2, s) = f p}
  have hS₁_m : ∀ e ∈ E, MeasurableSet (S₁ e) := fun e _ ↦ by
    rw [show S₁ e = ⋂ p : I, {s : unitInterval | s(p.1.1, p.1.2) = e →
        (if (s : ℝ) ≤ canonicalW F (v.1 : ℝ) (v.2 p.1.1 : ℝ) (v.2 p.1.2 : ℝ) then (1 : ℕ)
          else 0) = f p} by ext s; simp [S₁]]
    refine MeasurableSet.iInter fun p ↦ ?_
    by_cases hpe : s(p.1.1, p.1.2) = e
    · simp only [hpe, true_implies]
      exact (measurableSet_singleton (f p)).preimage
        (measurable_le_ite continuous_subtype_val.measurable measurable_const)
    · simp [hpe]
  have hS₂_m : ∀ e ∈ E, MeasurableSet (S₂ e) := fun e _ ↦ by
    rw [show S₂ e = ⋂ p : I, {s : unitInterval | s(p.1.1, p.1.2) = e →
        canonicalF' F (v.1, v.2 p.1.1, v.2 p.1.2, s) = f p} by ext s; simp [S₂]]
    refine MeasurableSet.iInter fun p ↦ ?_
    by_cases hpe : s(p.1.1, p.1.2) = e
    · simp only [hpe, true_implies]
      exact (measurableSet_singleton (f p)).preimage (hF'm.comp
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    · simp [hpe]
  have hslice₁ : Prod.mk v ⁻¹' A₁ = (E : Set (Sym2 ℕ)).pi S₁ := by
    ext uE; simp only [Set.mem_preimage, A₁, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, E,
      Finset.mem_image, S₁]
    exact ⟨fun h e ⟨p, hpI, _⟩ q hqe ↦ hqe ▸ h q, fun h p ↦ h s(p.1.1, p.1.2) ⟨p.1, p.2, rfl⟩ p rfl⟩
  have hslice₂ : Prod.mk v ⁻¹' A₂ = (E : Set (Sym2 ℕ)).pi S₂ := by
    ext uE; simp only [Set.mem_preimage, A₂, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, E,
      Finset.mem_image, S₂]
    exact ⟨fun h e ⟨p, hpI, _⟩ q hqe ↦ hqe ▸ h q, fun h p ↦ h s(p.1.1, p.1.2) ⟨p.1, p.2, rfl⟩ p rfl⟩
  rw [hslice₁, hslice₂]; dsimp only [νE]
  rw [Measure.infinitePi_pi _ hS₁_m, Measure.infinitePi_pi _ hS₂_m]
  exact Finset.prod_congr rfl fun e he ↦ slice_edge_measure_eq hF'm hW_symm f v he

private lemma graphon_repr_from_coding [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℕ} (hX : IsLossIndicators X)
    (hX_symm : ∀ i j ω, X (i, j) ω = X (j, i) ω)
    {F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ} (hFm : Measurable F)
    (hF_eq : ahNoiseMeasure.map
      (fun u p ↦ TauCeti.Probability.AldousHoover.jointArray F p u) = P.map fun ω p ↦ X p ω) :
    Measurable (fun x : ℝ × ℝ × ℝ ↦ canonicalW F x.1 x.2.1 x.2.2) ∧
      (∀ a b c : ℝ, canonicalW F a b c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a b c : ℝ, canonicalW F a b c = canonicalW F a c b) ∧
      (∀ a a' b c : ℝ, (∀ x x' y z s, F (x, y, z, s) = F (x', y, z, s)) →
        canonicalW F a b c = canonicalW F a' b c) ∧
      ahNoiseMeasure.map
        (fun u p ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p u) =
        P.map (fun ω p ↦ X p ω) := by
  have hF'm : Measurable (canonicalF' F) := measurable_canonicalF' hFm
  have hW_m : Measurable (fun x : ℝ × ℝ × ℝ ↦ canonicalW F x.1 x.2.1 x.2.2) :=
    measurable_canonicalW hF'm
  have hW_01 : ∀ a b c : ℝ, canonicalW F a b c ∈ Set.Icc (0 : ℝ) 1 := fun a b c ↦ by
    rw [canonicalW]; exact canonicalW₀_mem_Icc F _
  have hW_symm : ∀ a b c : ℝ, canonicalW F a b c = canonicalW F a c b := canonicalW_symm F
  have hW_indep_a : ∀ a a' b c : ℝ,
      (∀ x x' y z s, F (x, y, z, s) = F (x', y, z, s)) →
      canonicalW F a b c = canonicalW F a' b c :=
    fun a a' b c hF_ign ↦ canonicalW_indep_fst hF_ign a a' b c
  have hX_ae : ∀ᵐ u ∂ahNoiseMeasure, ∀ i j,
      (TauCeti.Probability.AldousHoover.jointArray F (i, j) u = 0 ∨
        TauCeti.Probability.AldousHoover.jointArray F (i, j) u = 1) ∧
      TauCeti.Probability.AldousHoover.jointArray F (i, j) u =
        TauCeti.Probability.AldousHoover.jointArray F (j, i) u := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    have hm_jF : Measurable fun u ↦ (fun p ↦ TauCeti.Probability.AldousHoover.jointArray F p u) :=
      TauCeti.Probability.AldousHoover.measurable_jointArray F hFm
    have hm_X : Measurable fun ω p ↦ X p ω := Measurable.of_eval hX.measurable
    let Sij : Set (ℕ × ℕ → ℕ) :=
      {x | (x (i, j) = 0 ∨ x (i, j) = 1) ∧ x (i, j) = x (j, i)}
    have hSij_m : MeasurableSet Sij :=
      (((measurableSet_singleton 0).preimage (measurable_pi_apply (i, j))).union
        ((measurableSet_singleton 1).preimage (measurable_pi_apply (i, j)))).inter
        (measurableSet_eq_fun (measurable_pi_apply (i, j)) (measurable_pi_apply (j, i)))
    have hP_Sij : P ((fun ω p ↦ X p ω) ⁻¹' Sij) = 1 := by
      rw [show (fun ω p ↦ X p ω) ⁻¹' Sij = Set.univ by
        ext ω; simp only [Set.mem_preimage, Sij, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨hX.zero_or_one (i, j) ω, hX_symm i j ω⟩]
      exact measure_univ
    have hν_Sij : ahNoiseMeasure
        ((fun u p ↦ TauCeti.Probability.AldousHoover.jointArray F p u) ⁻¹' Sij) = 1 := by
      rw [← Measure.map_apply hm_jF hSij_m, hF_eq, Measure.map_apply hm_X hSij_m, hP_Sij]
    rw [ae_iff]
    change ahNoiseMeasure
      ((fun u p ↦ TauCeti.Probability.AldousHoover.jointArray F p u) ⁻¹' Sij)ᶜ = 0
    rw [measure_compl (hSij_m.preimage hm_jF) (measure_ne_top ahNoiseMeasure _),
      hν_Sij, measure_univ, tsub_self]
  have hF'_eq :
      ahNoiseMeasure.map
          (fun u p ↦ TauCeti.Probability.AldousHoover.jointArray (canonicalF' F) p u) =
        P.map (fun ω p ↦ X p ω) := by
    rw [← hF_eq]
    refine Measure.map_congr ?_
    filter_upwards [hX_ae] with u hu
    funext ⟨i, j⟩
    obtain ⟨h01, hsym⟩ := hu i j
    let g := u TauCeti.Probability.AldousHoover.NoiseIndex.global
    let vi := u (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () i)
    let vj := u (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () j)
    let eij := u (TauCeti.Probability.AldousHoover.NoiseIndex.cell s(i, j))
    have hab : F (g, vi, vj, eij) = F (g, vj, vi, eij) := by
      simpa [TauCeti.Probability.AldousHoover.jointArray_apply, Sym2.eq_swap] using hsym
    have ha01 : F (g, vi, vj, eij) = 0 ∨ F (g, vi, vj, eij) = 1 := by
      simpa [TauCeti.Probability.AldousHoover.jointArray_apply] using h01
    rw [TauCeti.Probability.AldousHoover.jointArray_apply,
      TauCeti.Probability.AldousHoover.jointArray_apply, canonicalF'_def]
    change (if (if vi ≤ vj then F (g, vi, vj, eij) else F (g, vj, vi, eij)) = 1 then 1 else 0) =
      F (g, vi, vj, eij)
    by_cases hle : vi ≤ vj
    · simp only [hle, ite_true]; rcases ha01 with h | h <;> simp [h]
    · simp only [hle, ite_false, ← hab]; rcases ha01 with h | h <;> simp [h]
  have hm_GW : Measurable fun u p ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p u :=
    Measurable.of_eval fun p ↦ measurable_le_ite (measurable_ahCell s(p.1, p.2))
      (hW_m.comp (measurable_ahGlobal.prodMk
        ((measurable_ahVertex p.1).prodMk (measurable_ahVertex p.2))))
  exact ⟨hW_m, hW_01, hW_symm, hW_indep_a,
    (graphon_eq_canonicalF' hF'm hW_m hW_symm hm_GW).trans hF'_eq⟩

/-- **Remark 3 (Section 2.2, Aldous–Hoover–Kallenberg representation converse)**: every
`{0, 1}`-valued undirected jointly exchangeable array `X` has the same distribution as a graphon
array `graphonArray W ξ ξᵥ ξₑ` for a measurable `W : ℝ → ℝ → ℝ → ℝ` taking values in `[0, 1]`
and symmetric in its last two arguments. -/
theorem rmk_graphon_repr [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℕ} (hX : IsLossIndicators X)
    (hX_symm : ∀ i j ω, X (i, j) ω = X (j, i) ω)
    (hX_ex : TauCeti.Probability.JointlyExchangeable P X) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : ℝ → ℝ → ℝ → ℝ) (ξ : Ω' → ℝ) (ξᵥ : ℕ → Ω' → ℝ) (ξₑ : Sym2 ℕ → Ω' → ℝ),
      Measurable (fun x : ℝ × ℝ × ℝ ↦ W x.1 x.2.1 x.2.2) ∧
      (∀ a b c : ℝ, W a b c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a b c : ℝ, W a b c = W a c b) ∧
      Measurable ξ ∧ (∀ i, Measurable (ξᵥ i)) ∧ (∀ q, Measurable (ξₑ q)) ∧
      HasLaw ξ (TauCeti.Probability.uniformMeasure 0 1) P' ∧
      (∀ i, HasLaw (ξᵥ i) (TauCeti.Probability.uniformMeasure 0 1) P') ∧
      (∀ q, HasLaw (ξₑ q) (TauCeti.Probability.uniformMeasure 0 1) P') ∧
      iIndepFun (Sum.elim (fun _ : Unit ↦ ξ) (Sum.elim ξᵥ ξₑ)) P' ∧
      IdentDistrib (fun ω' p ↦ graphonArray W ξ ξᵥ ξₑ p ω') (fun ω p ↦ X p ω) P' P := by
  obtain ⟨F, hFm, hF_eq⟩ := (TauCeti.Probability.jointlyExchangeable_iff_exists_map_jointArray_eq
    (fun p ↦ (hX.measurable p).aemeasurable)).mp hX_ex
  rw [← ahNoiseMeasure_def] at hF_eq
  obtain ⟨hW_m, hW_01, hW_symm, _, hmap⟩ := graphon_repr_from_coding hX hX_symm hFm hF_eq
  have hm_lhs : Measurable fun ω' p ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p ω' :=
    Measurable.of_eval fun p ↦ measurable_le_ite (measurable_ahCell s(p.1, p.2))
      (hW_m.comp (measurable_ahGlobal.prodMk
        ((measurable_ahVertex p.1).prodMk (measurable_ahVertex p.2))))
  have hm_rhs : Measurable fun ω p ↦ X p ω := Measurable.of_eval hX.measurable
  exact ⟨AHNoise, inferInstance, ahNoiseMeasure, inferInstance, canonicalW F,
    ahGlobal, ahVertex, ahCell, hW_m, hW_01, hW_symm,
    measurable_ahGlobal, measurable_ahVertex, measurable_ahCell,
    hasLaw_eval_ahNoise TauCeti.Probability.AldousHoover.NoiseIndex.global,
    fun i ↦ hasLaw_eval_ahNoise (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () i),
    fun q ↦ hasLaw_eval_ahNoise (TauCeti.Probability.AldousHoover.NoiseIndex.cell q),
    iIndepFun_ah_full, ⟨hm_lhs.aemeasurable, hm_rhs.aemeasurable, hmap⟩⟩

/-- **Remark 3 (Section 2.2, dissociated Aldous–Hoover–Kallenberg representation converse)**:
every `{0, 1}`-valued undirected jointly exchangeable and jointly dissociated array `X` has the
same distribution as a dissociated graphon array `dissociatedGraphonArray W ξᵥ ξₑ` for a measurable
symmetric graphon `W : ℝ → ℝ → ℝ` taking values in `[0, 1]`. -/
theorem rmk_graphon_dissociated_repr [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ × ℕ → Ω → ℕ} (hX : IsLossIndicators X)
    (hX_symm : ∀ i j ω, X (i, j) ω = X (j, i) ω)
    (hX_ex : TauCeti.Probability.JointlyExchangeable P X)
    (hX_dis : TauCeti.Probability.JointlyDissociated P X) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : ℝ → ℝ → ℝ) (ξᵥ : ℕ → Ω' → ℝ) (ξₑ : Sym2 ℕ → Ω' → ℝ),
      Measurable (Function.uncurry W) ∧
      (∀ a b : ℝ, W a b ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a b : ℝ, W a b = W b a) ∧
      (∀ i, Measurable (ξᵥ i)) ∧ (∀ q, Measurable (ξₑ q)) ∧
      (∀ i, HasLaw (ξᵥ i) (TauCeti.Probability.uniformMeasure 0 1) P') ∧
      (∀ q, HasLaw (ξₑ q) (TauCeti.Probability.uniformMeasure 0 1) P') ∧
      iIndepFun (Sum.elim ξᵥ ξₑ) P' ∧
      IdentDistrib (fun ω' p ↦ dissociatedGraphonArray W ξᵥ ξₑ p ω') (fun ω p ↦ X p ω) P' P := by
  have hm_X : Measurable fun ω p ↦ X p ω := Measurable.of_eval hX.measurable
  obtain ⟨F₀, hF₀m, hF₀_eq⟩ := (TauCeti.Probability.jointlyExchangeable_iff_exists_map_jointArray_eq
    (fun p ↦ (hX.measurable p).aemeasurable)).mp hX_ex
  have hρ_dis : TauCeti.Probability.JointlyDissociated (P.map fun ω p ↦ X p ω) (fun p x ↦ x p) := by
    rw [TauCeti.Probability.jointlyDissociated_iff]
    intro e e' hee'
    have hdis := (TauCeti.Probability.jointlyDissociated_iff.mp hX_dis) e e' hee'
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hdis ⊢
    intro s t hs ht
    rw [Measure.map_apply hm_X (hs.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)),
      Measure.map_apply hm_X (ht.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)),
      Measure.map_apply hm_X ((hs.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).inter
        (ht.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))]
    exact hdis s t hs ht
  obtain ⟨g, hgm, hg_eq⟩ :=
    TauCeti.Probability.AldousHoover.exists_map_jointArray_snd_eq_of_jointlyDissociated
      hρ_dis hF₀m hF₀_eq
  rw [← ahNoiseMeasure_def] at hg_eq
  let F : unitInterval × unitInterval × unitInterval × unitInterval → ℕ := fun q ↦ g q.2
  have hFm : Measurable F := hgm.comp measurable_snd
  obtain ⟨hW_m, hW_01, hW_symm, hW_ign, hmap⟩ := graphon_repr_from_coding hX hX_symm hFm hg_eq
  let W : ℝ → ℝ → ℝ := canonicalW F 0
  have hW2_m : Measurable (Function.uncurry W) :=
    hW_m.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hW_eq_W3 : ∀ a b c : ℝ, W b c = canonicalW F a b c := fun a b c ↦
    hW_ign 0 a b c fun _ _ _ _ _ ↦ rfl
  have hdis_eq : (fun u p ↦ dissociatedGraphonArray W ahVertex ahCell p u) =
      (fun u p ↦ graphonArray (canonicalW F) ahGlobal ahVertex ahCell p u) := by
    ext u p; simp only [dissociatedGraphonArray_apply, graphonArray_apply, hW_eq_W3 (ahGlobal u)]
  have hm_lhs : Measurable fun ω' p ↦ dissociatedGraphonArray W ahVertex ahCell p ω' :=
    Measurable.of_eval fun p ↦ measurable_le_ite (measurable_ahCell s(p.1, p.2))
      (hW2_m.comp ((measurable_ahVertex p.1).prodMk (measurable_ahVertex p.2)))
  exact ⟨AHNoise, inferInstance, ahNoiseMeasure, inferInstance, W, ahVertex, ahCell, hW2_m,
    fun a b ↦ hW_01 0 a b, fun a b ↦ hW_symm 0 a b, measurable_ahVertex, measurable_ahCell,
    fun i ↦ hasLaw_eval_ahNoise (TauCeti.Probability.AldousHoover.NoiseIndex.vertex () i),
    fun q ↦ hasLaw_eval_ahNoise (TauCeti.Probability.AldousHoover.NoiseIndex.cell q),
    iIndepFun_ah_dissociated, ⟨hm_lhs.aemeasurable, hm_X.aemeasurable, hdis_eq ▸ hmap⟩⟩

end Graphon

end Papers.arxiv_2504_06287
