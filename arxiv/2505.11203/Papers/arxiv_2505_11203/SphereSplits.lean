module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Banecki, "Homotopy properties of
   regular mappings into real retract rational varieties", arXiv:2505.11203 (arXiv:2505.11203v1),
   https://arxiv.org/abs/2505.11203, DOI: https://doi.org/10.1112/blms.70335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Homotopy.WhiteheadProduct
public import Papers.arxiv_2505_11203.SphereBridge

import TauCeti.AlgebraicTopology.Sphere.Contractible

/-!
# Partial Multiplication Splits, Whitehead Splits, and Basepoint Transport

Topological and real-algebraic split-map, basepoint-transport, and non-vacuity lemmas (proved under
standard Lean axioms) for pointed continuous and regular maps out of `TauCeti.unitSphereLocus n`:

1. **Disjoint-support multiplication split**: `Papers.arxiv_2505_11203.partialMulLeft`,
   `Papers.arxiv_2505_11203.partialMulRight`, `Papers.arxiv_2505_11203.partialMulComp`, and
   `Papers.arxiv_2505_11203.exists_unitSphereMap_mul_split`.
2. **Whitehead product split-map lemma**: `Papers.arxiv_2505_11203.exists_whitehead_split` for
   any pointed space `(S, s₀)` homeomorphic to
   `(TauCeti.unitSphereLocus (p + q + 1), unitSphereNorthPole (p + q + 1))`.
3. **Basepoint-transport free-homotopy lemma**:
   `Papers.arxiv_2505_11203.homotopic_toUnitSphereMap_homotopyGroupEquivOfPath`.
4. **Non-vacuity witnesses**: positive nontrivial algebraic classes on `TauCeti.unitSphereLocus n`
   (including `n = 1`) and a negative witness on the graph of `|x₀|` over `S¹` in `ℝ³`.

## Main declarations

- `Papers.arxiv_2505_11203.partialMulLeft`, `Papers.arxiv_2505_11203.partialMulRight`,
  `Papers.arxiv_2505_11203.partialMulComp`, `Papers.arxiv_2505_11203.partialMul_basepoint`,
  `Papers.arxiv_2505_11203.exists_unitSphereMap_mul_split`
- `Papers.arxiv_2505_11203.exists_whitehead_split`
- `Papers.arxiv_2505_11203.homotopic_toUnitSphereMap_homotopyGroupEquivOfPath`
- `Papers.arxiv_2505_11203.exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus`,
  `Papers.arxiv_2505_11203.exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus_one`,
  `Papers.arxiv_2505_11203.exists_notMem_algebraicHomotopyClassSet_absGraphCircle`

## Source correspondence

Structured against Juliusz Banecki, *Homotopy properties of regular mappings into real retract
rational varieties*, `arXiv:2505.11203v1` (`v1.1.tex`):
- Section 1 (line 134, basepoint independence):
  `Papers.arxiv_2505_11203.homotopic_toUnitSphereMap_homotopyGroupEquivOfPath`.
- Section 3 (line 274, disjoint-support multiplication):
  `Papers.arxiv_2505_11203.exists_unitSphereMap_mul_split`.
- Section 3 (lines 278–301, Whitehead product split and exotic sphere model):
  `Papers.arxiv_2505_11203.exists_whitehead_split`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_11203

open MvPolynomial Metric Set Topology Topology.Homotopy
open scoped unitInterval

/-! ### 1. Partial H-space composition and disjoint-support multiplication split -/

section PartialMulAndSplit

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {y₀ : Y}

/-- Left slice `y ↦ μ(y, y₀)` of a continuous map `μ : C(A, Y)` defined on a subset
`A ⊆ Y × Y` containing `(univ ×ˢ {y₀}) ∪ ({y₀} ×ˢ univ)`. -/
def partialMulLeft {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) : C(Y, Y) :=
  μ.comp ⟨fun y ↦ ⟨(y, y₀), hA (Or.inl ⟨mem_univ y, mem_singleton y₀⟩)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- Definitional equality for `partialMulLeft`. -/
theorem partialMulLeft_def {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) :
    partialMulLeft hA μ =
      μ.comp ⟨fun y ↦ ⟨(y, y₀), hA (Or.inl ⟨mem_univ y, mem_singleton y₀⟩)⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩ := by rfl

/-- Pointwise evaluation of `partialMulLeft`. -/
@[simp, grind =]
theorem partialMulLeft_apply {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) (y : Y) :
    partialMulLeft hA μ y = μ ⟨(y, y₀), hA (Or.inl ⟨mem_univ y, mem_singleton y₀⟩)⟩ := by rfl

/-- Right slice `y ↦ μ(y₀, y)` of a continuous map `μ : C(A, Y)` defined on a subset
`A ⊆ Y × Y` containing `(univ ×ˢ {y₀}) ∪ ({y₀} ×ˢ univ)`. -/
def partialMulRight {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) : C(Y, Y) :=
  μ.comp ⟨fun y ↦ ⟨(y₀, y), hA (Or.inr ⟨mem_singleton y₀, mem_univ y⟩)⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

/-- Definitional equality for `partialMulRight`. -/
theorem partialMulRight_def {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) :
    partialMulRight hA μ =
      μ.comp ⟨fun y ↦ ⟨(y₀, y), hA (Or.inr ⟨mem_singleton y₀, mem_univ y⟩)⟩,
        (continuous_const.prodMk continuous_id).subtype_mk _⟩ := by rfl

/-- Pointwise evaluation of `partialMulRight`. -/
@[simp, grind =]
theorem partialMulRight_apply {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) (y : Y) :
    partialMulRight hA μ y = μ ⟨(y₀, y), hA (Or.inr ⟨mem_singleton y₀, mem_univ y⟩)⟩ := by rfl

/-- Composition `x ↦ μ(f₁ x, f₂ x)` for two continuous maps `f₁, f₂ : C(S, Y)` with disjoint
non-basepoint supports (`∀ x, f₁ x = y₀ ∨ f₂ x = y₀`). -/
def partialMulComp {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) (f₁ f₂ : C(S, Y)) (hdisj : ∀ x : S, f₁ x = y₀ ∨ f₂ x = y₀) : C(S, Y) :=
  μ.comp ⟨fun x ↦ ⟨(f₁ x, f₂ x),
      (hdisj x).elim
        (fun h₁ ↦ hA (Or.inr ⟨by simp [h₁], mem_univ _⟩))
        (fun h₂ ↦ hA (Or.inl ⟨mem_univ _, by simp [h₂]⟩))⟩,
    (f₁.continuous.prodMk f₂.continuous).subtype_mk _⟩

/-- Definitional equality for `partialMulComp`. -/
theorem partialMulComp_def {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) (f₁ f₂ : C(S, Y)) (hdisj : ∀ x : S, f₁ x = y₀ ∨ f₂ x = y₀) :
    partialMulComp hA μ f₁ f₂ hdisj =
      μ.comp ⟨fun x ↦ ⟨(f₁ x, f₂ x),
          (hdisj x).elim
            (fun h₁ ↦ hA (Or.inr ⟨by simp [h₁], mem_univ _⟩))
            (fun h₂ ↦ hA (Or.inl ⟨mem_univ _, by simp [h₂]⟩))⟩,
        (f₁.continuous.prodMk f₂.continuous).subtype_mk _⟩ := by rfl

/-- Pointwise evaluation of `partialMulComp`. -/
@[simp, grind =]
theorem partialMulComp_apply {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) (f₁ f₂ : C(S, Y)) (hdisj : ∀ x : S, f₁ x = y₀ ∨ f₂ x = y₀) (x : S) :
    partialMulComp hA μ f₁ f₂ hdisj x =
      μ ⟨(f₁ x, f₂ x),
        (hdisj x).elim
          (fun h₁ ↦ hA (Or.inr ⟨by simp [h₁], mem_univ _⟩))
          (fun h₂ ↦ hA (Or.inl ⟨mem_univ _, by simp [h₂]⟩))⟩ := by rfl

private lemma homotopyRel_id_apply_basepoint {f : C(Y, Y)}
    (H : f.HomotopyRel (ContinuousMap.id Y) {y₀}) (s : I) : H (s, y₀) = y₀ :=
  (H.eq_fst s (mem_singleton y₀)).trans
    ((H.eq_fst 1 (mem_singleton y₀)).symm.trans (H.apply_one y₀))

/-- If the left slice `y ↦ μ(y, y₀)` is homotopic to `id` relative to `{y₀}`, then
`μ(y₀, y₀) = y₀`. -/
theorem partialMul_basepoint {A : Set (Y × Y)} (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A)
    (μ : C(A, Y)) (hL : (partialMulLeft hA μ).HomotopicRel (ContinuousMap.id Y) {y₀}) :
    μ ⟨(y₀, y₀), hA (Or.inl ⟨mem_univ y₀, mem_singleton y₀⟩)⟩ = y₀ := by
  obtain ⟨H⟩ := hL
  exact (H.apply_zero y₀).symm.trans (homotopyRel_id_apply_basepoint H 0)

private lemma partialMulComp_basepoint {A : Set (Y × Y)}
    (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A) (μ : C(A, Y)) (f₁ f₂ : C(S, Y))
    (hdisj : ∀ x : S, f₁ x = y₀ ∨ f₂ x = y₀)
    (hL : (partialMulLeft hA μ).HomotopicRel (ContinuousMap.id Y) {y₀})
    {s₀ : S} (hf₁ : f₁ s₀ = y₀) (hf₂ : f₂ s₀ = y₀) :
    partialMulComp hA μ f₁ f₂ hdisj s₀ = y₀ := by
  rw [partialMulComp_apply]
  have harg : (⟨(f₁ s₀, f₂ s₀),
      (hdisj s₀).elim
        (fun h₁ ↦ hA (Or.inr ⟨by simp [h₁], mem_univ _⟩))
        (fun h₂ ↦ hA (Or.inl ⟨mem_univ _, by simp [h₂]⟩))⟩ : A) =
      ⟨(y₀, y₀), hA (Or.inl ⟨mem_univ y₀, mem_singleton y₀⟩)⟩ := by
    apply Subtype.ext; simp [hf₁, hf₂]
  rw [harg]; exact partialMul_basepoint hA μ hL

/-- Glued homotopy `partialMulComp hA μ f₁ f₂ ≃ h rel B` across a closed cover `C₁ ∪ C₂ = univ`
on which `(f₁ = y₀, f₂ = h)` on `C₁` and `(f₁ = h, f₂ = y₀)` on `C₂`, with `f₁ = f₂ = y₀` on `B`. -/
private lemma partialMulComp_homotopicRel_of_closed_cover {A : Set (Y × Y)}
    (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A) (μ : C(A, Y)) (f₁ f₂ h : C(S, Y))
    (hdisj : ∀ x : S, f₁ x = y₀ ∨ f₂ x = y₀)
    (hL : (partialMulLeft hA μ).HomotopicRel (ContinuousMap.id Y) {y₀})
    (hR : (partialMulRight hA μ).HomotopicRel (ContinuousMap.id Y) {y₀})
    {C₁ C₂ B : Set S} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hCov : C₁ ∪ C₂ = univ)
    (hf₁_1 : ∀ x ∈ C₁, f₁ x = y₀) (hf₂_1 : ∀ x ∈ C₁, f₂ x = h x)
    (hf₁_2 : ∀ x ∈ C₂, f₁ x = h x) (hf₂_2 : ∀ x ∈ C₂, f₂ x = y₀)
    (hB₁ : ∀ x ∈ B, f₁ x = y₀) (hB₂ : ∀ x ∈ B, f₂ x = y₀) :
    (partialMulComp hA μ f₁ f₂ hdisj).HomotopicRel h B := by
  classical
  obtain ⟨H₁⟩ := hL; obtain ⟨H₂⟩ := hR
  have hH₁0 : ∀ t : I, H₁ (t, y₀) = y₀ := homotopyRel_id_apply_basepoint H₁
  have hH₂0 : ∀ t : I, H₂ (t, y₀) = y₀ := homotopyRel_id_apply_basepoint H₂
  let KFun : I × S → Y := fun w ↦ if w.2 ∈ C₁ then H₂ (w.1, f₂ w.2) else H₁ (w.1, f₁ w.2)
  have hK_cont : Continuous KFun := by
    have hCA : ContinuousOn KFun (Prod.snd ⁻¹' C₁) :=
      (H₂.continuous.comp
        (continuous_fst.prodMk (f₂.continuous.comp continuous_snd))).continuousOn.congr
        fun w hw ↦ by
          change (if w.2 ∈ C₁ then H₂ (w.1, f₂ w.2) else H₁ (w.1, f₁ w.2)) = H₂ (w.1, f₂ w.2)
          exact ite_eq_left_of_eq_true _ _ (eq_true hw)
    have hCB : ContinuousOn KFun (Prod.snd ⁻¹' C₂) :=
      (H₁.continuous.comp
        (continuous_fst.prodMk (f₁.continuous.comp continuous_snd))).continuousOn.congr
        fun w hw ↦ by
          change (if w.2 ∈ C₁ then H₂ (w.1, f₂ w.2) else H₁ (w.1, f₁ w.2)) = H₁ (w.1, f₁ w.2)
          by_cases h1 : w.2 ∈ C₁
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), hf₂_2 w.2 hw, hf₁_1 w.2 h1, hH₁0, hH₂0]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    have hCov' : Prod.snd ⁻¹' C₁ ∪ Prod.snd ⁻¹' C₂ = (univ : Set (I × S)) := by
      rw [← preimage_union, hCov, preimage_univ]
    rw [← continuousOn_univ, ← hCov']
    exact hCA.union_of_isClosed hCB (hC₁.preimage continuous_snd) (hC₂.preimage continuous_snd)
  refine ⟨⟨⟨⟨KFun, hK_cont⟩, fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_⟩⟩
  · change (if x ∈ C₁ then H₂ (0, f₂ x) else H₁ (0, f₁ x)) = partialMulComp hA μ f₁ f₂ hdisj x
    by_cases h1 : x ∈ C₁
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), H₂.apply_zero, partialMulRight_apply,
        partialMulComp_apply]
      congr 1; apply Subtype.ext; exact Prod.ext (hf₁_1 x h1).symm rfl
    · have h2 : x ∈ C₂ := (mem_union _ _ _ |>.mp (hCov.symm ▸ mem_univ x)).resolve_left h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), H₁.apply_zero, partialMulLeft_apply,
        partialMulComp_apply]
      congr 1; apply Subtype.ext; exact Prod.ext rfl (hf₂_2 x h2).symm
  · change (if x ∈ C₁ then H₂ (1, f₂ x) else H₁ (1, f₁ x)) = h x
    by_cases h1 : x ∈ C₁
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), H₂.apply_one]; exact hf₂_1 x h1
    · have h2 : x ∈ C₂ := (mem_union _ _ _ |>.mp (hCov.symm ▸ mem_univ x)).resolve_left h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), H₁.apply_one]; exact hf₁_2 x h2
  · change (if x ∈ C₁ then H₂ (t, f₂ x) else H₁ (t, f₁ x)) = partialMulComp hA μ f₁ f₂ hdisj x
    rw [hB₁ x hx, hB₂ x hx, partialMulComp_basepoint hA μ f₁ f₂ hdisj ⟨H₁⟩ (hB₁ x hx) (hB₂ x hx)]
    split_ifs
    · exact hH₂0 t
    · exact hH₁0 t

private lemma transAt_apply_eq {n : ℕ} [NeZero n] (f g : Ω^ (Fin n) Y y₀) (t : I^(Fin n)) :
    GenLoop.transAt (0 : Fin n) f g t =
      if (t 0 : ℝ) ≤ 1 / 2
        then f (Function.update t 0 (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t 0 : ℝ))))
        else g (Function.update t 0 (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t 0 : ℝ) - 1))) :=
  rfl

/-- **Disjoint-support decomposition for group multiplication in `π_n(Y, y₀)`**: any two classes
`α₁, α₂ : HomotopyGroup (Fin n) Y y₀` (`n ≥ 1`) admit pointed unit-sphere representatives `f₁, f₂`
with `∀ x, f₁ x = y₀ ∨ f₂ x = y₀` such that composing them with any continuous partial H-space
multiplication `μ` on `A ⊇ (univ ×ˢ {y₀}) ∪ ({y₀} ×ˢ univ)` whose left and right slices are
homotopic to `id` relative to `{y₀}` yields a pointed representative of `α₁ * α₂`. -/
theorem exists_unitSphereMap_mul_split {n : ℕ} [NeZero n] (α₁ α₂ : HomotopyGroup (Fin n) Y y₀) :
    ∃ (f₁ f₂ : C(TauCeti.unitSphereLocus n, Y))
      (hf₁ : f₁ (unitSphereNorthPole n) = y₀)
      (hf₂ : f₂ (unitSphereNorthPole n) = y₀)
      (hdisj : ∀ x : TauCeti.unitSphereLocus n, f₁ x = y₀ ∨ f₂ x = y₀),
      (⟦(genLoopEquivUnitSphereMap n Y y₀).symm ⟨f₁, hf₁⟩⟧ : HomotopyGroup (Fin n) Y y₀) = α₁ ∧
      (⟦(genLoopEquivUnitSphereMap n Y y₀).symm ⟨f₂, hf₂⟩⟧ : HomotopyGroup (Fin n) Y y₀) = α₂ ∧
      ∀ (A : Set (Y × Y)) (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A) (μ : C(A, Y)),
        (partialMulLeft hA μ).HomotopicRel (ContinuousMap.id Y) {y₀} →
        (partialMulRight hA μ).HomotopicRel (ContinuousMap.id Y) {y₀} →
        ∃ hμ₀ : partialMulComp hA μ f₁ f₂ hdisj (unitSphereNorthPole n) = y₀,
          (⟦(genLoopEquivUnitSphereMap n Y y₀).symm
            ⟨partialMulComp hA μ f₁ f₂ hdisj, hμ₀⟩⟧ : HomotopyGroup (Fin n) Y y₀) =
            α₁ * α₂ := by
  obtain ⟨p₁, rfl⟩ := Quotient.exists_rep α₁
  obtain ⟨p₂, rfl⟩ := Quotient.exists_rep α₂
  let p₁' : Ω^ (Fin n) Y y₀ := GenLoop.transAt (0 : Fin n) GenLoop.const p₁
  let p₂' : Ω^ (Fin n) Y y₀ := GenLoop.transAt (0 : Fin n) p₂ GenLoop.const
  let p₁₂ : Ω^ (Fin n) Y y₀ := GenLoop.transAt (0 : Fin n) p₂ p₁
  have hp₁'_le : ∀ t : I^(Fin n), (t 0 : ℝ) ≤ 1 / 2 → p₁' t = y₀ := fun t ht ↦ by
    rw [show p₁' = GenLoop.transAt (0 : Fin n) GenLoop.const p₁ from rfl, transAt_apply_eq,
      ite_eq_left_of_eq_true _ _ (eq_true ht)]; rfl
  have hp₂'_ge : ∀ t : I^(Fin n), 1 / 2 ≤ (t 0 : ℝ) → p₂' t = y₀ := fun t ht ↦ by
    rw [show p₂' = GenLoop.transAt (0 : Fin n) p₂ GenLoop.const from rfl, transAt_apply_eq]
    by_cases hle : (t 0 : ℝ) ≤ 1 / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t 0 : ℝ)) = 1 := by
        rw [le_antisymm hle ht]; norm_num [Set.projIcc_right]
      rw [h1]; exact p₂.2 _ ⟨0, Or.inr (Function.update_self ..)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]; rfl
  have hp₁₂_le : ∀ t : I^(Fin n), (t 0 : ℝ) ≤ 1 / 2 → p₂' t = p₁₂ t := fun t ht ↦ by
    rw [show p₂' = GenLoop.transAt (0 : Fin n) p₂ GenLoop.const from rfl,
      show p₁₂ = GenLoop.transAt (0 : Fin n) p₂ p₁ from rfl, transAt_apply_eq, transAt_apply_eq,
      ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
  have hp₁₂_ge : ∀ t : I^(Fin n), 1 / 2 ≤ (t 0 : ℝ) → p₁' t = p₁₂ t := fun t ht ↦ by
    rw [show p₁' = GenLoop.transAt (0 : Fin n) GenLoop.const p₁ from rfl,
      show p₁₂ = GenLoop.transAt (0 : Fin n) p₂ p₁ from rfl, transAt_apply_eq, transAt_apply_eq]
    by_cases hle : (t 0 : ℝ) ≤ 1 / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hle)]
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t 0 : ℝ)) = 1 := by
        rw [le_antisymm hle ht]; norm_num [Set.projIcc_right]
      rw [h1]; exact (p₂.2 _ ⟨0, Or.inr (Function.update_self ..)⟩).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle),
        ite_eq_right_of_eq_false _ _ (eq_false hle)]
  have hdisj : ∀ x : TauCeti.unitSphereLocus n,
      toUnitSphereMap p₁' x = y₀ ∨ toUnitSphereMap p₂' x = y₀ := fun x ↦ by
    obtain ⟨t, ht⟩ := TauCeti.cubeToSphere_surjective n (unitSphereLocusHomeomorphSphere n x)
    rw [toUnitSphereMap_apply, toUnitSphereMap_apply, ← ht, GenLoop.toSphere_cubeToSphere,
      GenLoop.toSphere_cubeToSphere]
    exact (le_total (t 0 : ℝ) (1 / 2)).imp (hp₁'_le t) (hp₂'_ge t)
  refine ⟨toUnitSphereMap p₁', toUnitSphereMap p₂', toUnitSphereMap_northPole p₁',
    toUnitSphereMap_northPole p₂', hdisj, ?_, ?_, ?_⟩
  · let α₁' : HomotopyGroup (Fin n) Y y₀ := ⟦p₁⟧
    have hmul : α₁' * (1 : HomotopyGroup (Fin n) Y y₀) = ⟦p₁'⟧ :=
      HomotopyGroup.mul_spec (i := (0 : Fin n))
    have hEq : (genLoopEquivUnitSphereMap n Y y₀).symm
        ⟨toUnitSphereMap p₁', toUnitSphereMap_northPole p₁'⟩ = p₁' := by
      rw [← genLoopEquivUnitSphereMap_def]
      exact (genLoopEquivUnitSphereMap n Y y₀).symm_apply_apply p₁'
    rw [hEq]
    exact hmul.symm.trans (mul_one α₁')
  · let α₂' : HomotopyGroup (Fin n) Y y₀ := ⟦p₂⟧
    have hmul : (1 : HomotopyGroup (Fin n) Y y₀) * α₂' = ⟦p₂'⟧ :=
      HomotopyGroup.mul_spec (i := (0 : Fin n))
    have hEq : (genLoopEquivUnitSphereMap n Y y₀).symm
        ⟨toUnitSphereMap p₂', toUnitSphereMap_northPole p₂'⟩ = p₂' := by
      rw [← genLoopEquivUnitSphereMap_def]
      exact (genLoopEquivUnitSphereMap n Y y₀).symm_apply_apply p₂'
    rw [hEq]
    exact hmul.symm.trans (one_mul α₂')
  · intro A hA μ hL hR
    have hμ₀ := partialMulComp_basepoint hA μ _ _ hdisj hL (toUnitSphereMap_northPole p₁')
      (toUnitSphereMap_northPole p₂')
    refine ⟨hμ₀, ?_⟩
    set q : Ω^ (Fin n) Y y₀ := (genLoopEquivUnitSphereMap n Y y₀).symm
      ⟨partialMulComp hA μ (toUnitSphereMap p₁') (toUnitSphereMap p₂') hdisj, hμ₀⟩
    have hdisj_cube : ∀ t : I^(Fin n), p₁'.1 t = y₀ ∨ p₂'.1 t = y₀ :=
      fun t ↦ (le_total (t 0 : ℝ) (1 / 2)).imp (hp₁'_le t) (hp₂'_ge t)
    have hq_eq : q.1 = partialMulComp hA μ p₁'.1 p₂'.1 hdisj_cube := by
      ext t; rw [show q.1 t = q t from rfl, genLoopEquivUnitSphereMap_symm_apply,
        partialMulComp_apply, partialMulComp_apply]
      congr 1; apply Subtype.ext; simp [toUnitSphereMap_apply]
    have hhom : GenLoop.Homotopic q p₁₂ := by
      have hcoord : Continuous (fun t : I^(Fin n) ↦ (t 0 : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply (0 : Fin n))
      have hrel := partialMulComp_homotopicRel_of_closed_cover hA μ p₁'.1 p₂'.1 p₁₂.1
        hdisj_cube hL hR
        (C₁ := (fun t : I^(Fin n) ↦ (t 0 : ℝ)) ⁻¹' Iic (1 / 2))
        (C₂ := (fun t : I^(Fin n) ↦ (t 0 : ℝ)) ⁻¹' Ici (1 / 2))
        (isClosed_Iic.preimage hcoord) (isClosed_Ici.preimage hcoord)
        (by ext t; exact ⟨fun _ ↦ mem_univ t, fun _ ↦ le_total (t 0 : ℝ) (1 / 2)⟩)
        hp₁'_le hp₁₂_le hp₁₂_ge hp₂'_ge (fun t ht ↦ p₁'.2 t ht) (fun t ht ↦ p₂'.2 t ht)
      exact (show q.1.HomotopicRel p₁₂.1 (Cube.boundary (Fin n)) from hq_eq.symm ▸ hrel)
    have hmul : ((· * ·) : _ → _ → HomotopyGroup (Fin n) Y y₀) ⟦p₁⟧ ⟦p₂⟧ = ⟦p₁₂⟧ :=
      HomotopyGroup.mul_spec (i := (0 : Fin n))
    exact (Quotient.sound hhom).trans hmul.symm

end PartialMulAndSplit

/-! ### 2. Whitehead product split-map lemma -/

section WhiteheadSplit

/-- **Whitehead product split-map lemma**: given `α : π_{p+1}(Y, y₀)`, `β : π_{q+1}(Y, y₀)`, and
any pointed topological space `(S, s₀)` equipped with a pointed homeomorphism
`θ : S ≃ₜ TauCeti.unitSphereLocus (p + q + 1)` sending `s₀` to `unitSphereNorthPole (p + q + 1)`,
there exist pointed continuous maps `ψ, ξ, h : C(S, Y)` such that `h` represents
`HomotopyGroup.whiteheadProduct p q α β` pulled back along `θ`, `ψ` and `ξ` are freely
null-homotopic, every `x : S` satisfies `(ψ x = h x ∧ ξ x = y₀) ∨ (ψ x = y₀ ∧ ξ x = h x)`, and
any continuous partial H-space multiplication `μ` on `A ⊇ (univ ×ˢ {y₀}) ∪ ({y₀} ×ˢ univ)` sends
`(ψ, ξ)` to a pointed map homotopic to `h` relative to `{s₀}`. -/
theorem exists_whitehead_split {p q : ℕ} {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S]
    {y₀ : Y} {s₀ : S} (α : HomotopyGroup (Fin (p + 1)) Y y₀)
    (β : HomotopyGroup (Fin (q + 1)) Y y₀)
    (θ : S ≃ₜ TauCeti.unitSphereLocus (p + q + 1))
    (hθ : θ s₀ = unitSphereNorthPole (p + q + 1)) :
    ∃ (ψ ξ h : C(S, Y))
      (hsplit : ∀ x : S, (ψ x = h x ∧ ξ x = y₀) ∨ (ψ x = y₀ ∧ ξ x = h x)),
      ψ s₀ = y₀ ∧ ξ s₀ = y₀ ∧ h s₀ = y₀ ∧
      (∃ hh_sph : (h.comp ⟨θ.symm, θ.symm.continuous⟩) (unitSphereNorthPole (p + q + 1)) = y₀,
        (⟦(genLoopEquivUnitSphereMap (p + q + 1) Y y₀).symm
          ⟨h.comp ⟨θ.symm, θ.symm.continuous⟩, hh_sph⟩⟧ :
          HomotopyGroup (Fin (p + q + 1)) Y y₀) =
          HomotopyGroup.whiteheadProduct p q α β) ∧
      ψ.Homotopic (ContinuousMap.const S y₀) ∧
      ξ.Homotopic (ContinuousMap.const S y₀) ∧
      ∀ (A : Set (Y × Y)) (hA : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A) (μ : C(A, Y)),
        (partialMulLeft hA μ).HomotopicRel (ContinuousMap.id Y) {y₀} →
        (partialMulRight hA μ).HomotopicRel (ContinuousMap.id Y) {y₀} →
        let hdisj : ∀ x : S, ψ x = y₀ ∨ ξ x = y₀ :=
          fun x ↦ (hsplit x).elim (fun hx ↦ Or.inr hx.2) (fun hx ↦ Or.inl hx.1)
        partialMulComp hA μ ψ ξ hdisj s₀ = y₀ ∧
        (partialMulComp hA μ ψ ξ hdisj).HomotopicRel h {s₀} := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep α
  obtain ⟨g, rfl⟩ := Quotient.exists_rep β
  let e : S ≃ₜ TauCeti.cubeProdBoundary (p + 1) (q + 1) :=
    θ.trans ((unitSphereLocusHomeomorphSphere (p + q + 1)).trans
      (TauCeti.sphereHomeomorphCubeProdBoundary p q))
  have he₀ : e s₀ = ⟨(0, 0), TauCeti.zero_mem_cubeProdBoundary (p + 1) (q + 1)⟩ := by
    simp [e, hθ]
  let eM : C(S, TauCeti.cubeProdBoundary (p + 1) (q + 1)) := ⟨e, e.continuous⟩
  let h : C(S, Y) := (GenLoop.whiteheadBoundaryMap f g).comp eM
  let ψ : C(S, Y) := (GenLoop.whiteheadBoundaryMap f GenLoop.const).comp eM
  let ξ : C(S, Y) := (GenLoop.whiteheadBoundaryMap GenLoop.const g).comp eM
  have hψ₀ : ψ s₀ = y₀ := by
    change GenLoop.whiteheadBoundaryMap f GenLoop.const (e s₀) = y₀
    rw [he₀, GenLoop.whiteheadBoundaryMap_zero]
  have hξ₀ : ξ s₀ = y₀ := by
    change GenLoop.whiteheadBoundaryMap GenLoop.const g (e s₀) = y₀
    rw [he₀, GenLoop.whiteheadBoundaryMap_zero]
  have hh₀ : h s₀ = y₀ := by
    change GenLoop.whiteheadBoundaryMap f g (e s₀) = y₀
    rw [he₀, GenLoop.whiteheadBoundaryMap_zero]
  have hh_comp : h.comp ⟨θ.symm, θ.symm.continuous⟩ =
      toUnitSphereMap (GenLoop.whiteheadLoop f g) := by
    ext u
    rw [ContinuousMap.comp_apply, toUnitSphereMap_apply, GenLoop.toSphere_whiteheadLoop]
    change GenLoop.whiteheadBoundaryMap f g
        (TauCeti.sphereHomeomorphCubeProdBoundary p q
          (unitSphereLocusHomeomorphSphere (p + q + 1) (θ (θ.symm u)))) = _
    rw [θ.apply_symm_apply]; rfl
  have hψ_null : ψ.Homotopic (ContinuousMap.const S y₀) := by
    have hrel := (HomotopyGroup.whiteheadProduct_eq_one_iff_homotopicRel f GenLoop.const).mp
      (HomotopyGroup.whiteheadProduct_one_right p q ⟦f⟧)
    exact ((homotopicRel_comp_homeomorph_iff e he₀).mp hrel).homotopic
  have hξ_null : ξ.Homotopic (ContinuousMap.const S y₀) := by
    have hrel := (HomotopyGroup.whiteheadProduct_eq_one_iff_homotopicRel GenLoop.const g).mp
      (HomotopyGroup.whiteheadProduct_one_left p q ⟦g⟧)
    exact ((homotopicRel_comp_homeomorph_iff e he₀).mp hrel).homotopic
  have hψ_1 : ∀ x : S, (e x).1.1 ∈ Cube.boundary (Fin (p + 1)) → ψ x = y₀ := fun x hx ↦ by
    change GenLoop.whiteheadBoundaryMap f GenLoop.const (e x) = y₀
    rw [GenLoop.whiteheadBoundaryMap_of_left _ _ hx]; rfl
  have hξ_1 : ∀ x : S, (e x).1.1 ∈ Cube.boundary (Fin (p + 1)) → ξ x = h x := fun x hx ↦ by
    change GenLoop.whiteheadBoundaryMap GenLoop.const g (e x) =
      GenLoop.whiteheadBoundaryMap f g (e x)
    rw [GenLoop.whiteheadBoundaryMap_of_left _ _ hx, GenLoop.whiteheadBoundaryMap_of_left _ _ hx]
  have hψ_2 : ∀ x : S, (e x).1.2 ∈ Cube.boundary (Fin (q + 1)) → ψ x = h x := fun x hx ↦ by
    change GenLoop.whiteheadBoundaryMap f GenLoop.const (e x) =
      GenLoop.whiteheadBoundaryMap f g (e x)
    rw [GenLoop.whiteheadBoundaryMap_of_right _ _ hx, GenLoop.whiteheadBoundaryMap_of_right _ _ hx]
  have hξ_2 : ∀ x : S, (e x).1.2 ∈ Cube.boundary (Fin (q + 1)) → ξ x = y₀ := fun x hx ↦ by
    change GenLoop.whiteheadBoundaryMap GenLoop.const g (e x) = y₀
    rw [GenLoop.whiteheadBoundaryMap_of_right _ _ hx]; rfl
  have hsplit : ∀ x : S, (ψ x = h x ∧ ξ x = y₀) ∨ (ψ x = y₀ ∧ ξ x = h x) := fun x ↦
    (TauCeti.mem_cubeProdBoundary_iff.mp (e x).2).elim
      (fun h1 ↦ Or.inr ⟨hψ_1 x h1, hξ_1 x h1⟩) (fun h2 ↦ Or.inl ⟨hψ_2 x h2, hξ_2 x h2⟩)
  refine ⟨ψ, ξ, h, hsplit, hψ₀, hξ₀, hh₀, ?_, hψ_null, hξ_null, ?_⟩
  · refine ⟨by rw [hh_comp]; exact toUnitSphereMap_northPole _, ?_⟩
    have hEq : (⟨h.comp ⟨θ.symm, θ.symm.continuous⟩,
          by rw [hh_comp]; exact toUnitSphereMap_northPole _⟩ :
        {k : C(TauCeti.unitSphereLocus (p + q + 1), Y) //
          k (unitSphereNorthPole (p + q + 1)) = y₀}) =
        genLoopEquivUnitSphereMap (p + q + 1) Y y₀ (GenLoop.whiteheadLoop f g) := by
      apply Subtype.ext
      rw [coe_genLoopEquivUnitSphereMap_apply]
      exact hh_comp
    rw [hEq, Equiv.symm_apply_apply]
    exact (HomotopyGroup.whiteheadProduct_mk p q f g).symm
  · intro A hA μ hL hR
    refine ⟨partialMulComp_basepoint hA μ ψ ξ _ hL hψ₀ hξ₀, ?_⟩
    exact partialMulComp_homotopicRel_of_closed_cover hA μ ψ ξ h _ hL hR
      (C₁ := {x : S | (e x).1.1 ∈ Cube.boundary (Fin (p + 1))})
      (C₂ := {x : S | (e x).1.2 ∈ Cube.boundary (Fin (q + 1))})
      (Cube.isClosed_boundary.preimage
        (continuous_fst.comp (continuous_subtype_val.comp e.continuous)))
      (Cube.isClosed_boundary.preimage
        (continuous_snd.comp (continuous_subtype_val.comp e.continuous)))
      (by ext x; exact ⟨fun _ ↦ mem_univ x, fun _ ↦ TauCeti.mem_cubeProdBoundary_iff.mp (e x).2⟩)
      hψ_1 hξ_1 hψ_2 hξ_2 (fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ hψ₀)
      (fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ hξ₀)

end WhiteheadSplit

/-! ### 3. Basepoint-transport free-homotopy lemma -/

section BasepointTransport

/-- Basepoint transport along a path `φ : Path y₀ y₁` produces freely homotopic maps on
`TauCeti.unitSphereLocus n`. -/
theorem homotopic_toUnitSphereMap_homotopyGroupEquivOfPath {n : ℕ} [NeZero n] {Y : Type*}
    [TopologicalSpace Y] {y₀ y₁ : Y} (φ : Path y₀ y₁) (p : Ω^ (Fin n) Y y₀)
    (q : Ω^ (Fin n) Y y₁)
    (hq : (⟦q⟧ : HomotopyGroup (Fin n) Y y₁) = TauCeti.homotopyGroupEquivOfPath φ ⟦p⟧) :
    (toUnitSphereMap p).Homotopic (toUnitSphereMap q) := by
  rw [TauCeti.homotopyGroupEquivOfPath_mk] at hq
  have h1 : (GenLoop.toSphere p).Homotopic (GenLoop.toSphere (TauCeti.GenLoop.transport φ p)) :=
    (TauCeti.GenLoop.collarHomotopyAlong φ p).homotopic_toSphere
  have h2 : (GenLoop.toSphere (TauCeti.GenLoop.transport φ p)).Homotopic (GenLoop.toSphere q) :=
    (GenLoop.homotopic_iff_toSphere.mp (Quotient.exact hq).symm).homotopic
  obtain ⟨H⟩ := h1.trans h2
  rw [toUnitSphereMap_def, toUnitSphereMap_def]
  exact ⟨H.compContinuousMap
    ⟨unitSphereLocusHomeomorphSphere n, (unitSphereLocusHomeomorphSphere n).continuous⟩⟩

end BasepointTransport

/-! ### 4. Non-vacuity positive and negative witnesses -/

section NonVacuityWitnesses

/-- Positive nontrivial witness: for every `n ≥ 1`, the identity map on `TauCeti.unitSphereLocus n`
represents a nontrivial algebraic homotopy class in
`algebraicHomotopyClassSet n (TauCeti.unitSphereLocus n) (unitSphereNorthPole n)`. -/
theorem exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus (n : ℕ) [NeZero n] :
    ∃ α : HomotopyGroup (Fin n) (TauCeti.unitSphereLocus n) (unitSphereNorthPole n),
      α ≠ 1 ∧
      α ∈ algebraicHomotopyClassSet n (TauCeti.unitSphereLocus n) (unitSphereNorthPole n) := by
  let p : Ω^ (Fin n) (TauCeti.unitSphereLocus n) (unitSphereNorthPole n) :=
    (genLoopEquivUnitSphereMap n (TauCeti.unitSphereLocus n) (unitSphereNorthPole n)).symm
      ⟨ContinuousMap.id _, rfl⟩
  refine ⟨⟦p⟧, ?_, mem_algebraicHomotopyClassSet_iff.mpr
    ⟨id, IsRegularMap.id (TauCeti.unitSphereLocus n), rfl, rfl⟩⟩
  intro h1
  have hnull : (toUnitSphereMap p).Nullhomotopic :=
    (mk_eq_one_iff_nullhomotopic_toUnitSphereMap p).mp h1
  rw [toUnitSphereMap_genLoopEquivUnitSphereMap_symm] at hnull
  have : ContractibleSpace (TauCeti.unitSphereLocus n) :=
    (contractible_iff_id_nullhomotopic (TauCeti.unitSphereLocus n)).mpr hnull
  exact TauCeti.not_contractibleSpace_sphere
    ((unitSphereLocusHomeomorphSphere n).symm.contractibleSpace)

/-- Specialization of `exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus` to $S^1$. -/
theorem exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus_one :
    ∃ α : HomotopyGroup (Fin 1) (TauCeti.unitSphereLocus 1) (unitSphereNorthPole 1),
      α ≠ 1 ∧
      α ∈ algebraicHomotopyClassSet 1 (TauCeti.unitSphereLocus 1) (unitSphereNorthPole 1) :=
  exists_ne_one_mem_algebraicHomotopyClassSet_unitSphereLocus 1

private def absGraphCircle : Set (Fin 3 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = |v 0|}

private def absGraphBase : absGraphCircle := ⟨![1, 0, 1], by simp [absGraphCircle]⟩

private lemma nonneg_zero_of_isRegularMap_absGraphCircle
    {f : TauCeti.unitSphereLocus 1 → absGraphCircle} (hf : IsRegularMap f)
    (hf₀ : f (unitSphereNorthPole 1) = absGraphBase) (u : TauCeti.unitSphereLocus 1) :
    0 ≤ (f u).1 0 := by
  let γ : ↥(univ : Set (Fin 1 → ℝ)) → TauCeti.unitSphereLocus 1 :=
    fun x ↦ ⟨TauCeti.stereoSouthInv 1 x.1, TauCeti.stereoSouthInv_mem_unitSphereLocus 1 x.1⟩
  have hdenom : ∀ x : (univ : Set (Fin 1 → ℝ)),
      eval x.1 (X 0 ^ 2 + C 4 : MvPolynomial (Fin 1) ℝ) ≠ 0 := fun x ↦ by
    simp only [map_add, map_pow, eval_X, eval_C]; positivity
  have hγ : IsRegularMap γ := fun j ↦ by
    fin_cases j
    · exact (IsRegularFunction.div_mvPolynomial (P := C 4 - X 0 ^ 2) hdenom).congr
        fun x ↦ by simp [γ, TauCeti.stereoSouthInv_zero]
    · exact (IsRegularFunction.div_mvPolynomial (P := C 4 * X 0) hdenom).congr fun x ↦ by
        change _ = TauCeti.stereoSouthInv 1 x.1 (Fin.succ 0)
        rw [TauCeti.stereoSouthInv_succ]; simp
  obtain ⟨P, Q, hQne, hPQ⟩ := (hf.comp hγ).exists_common_denominator
  let toPoly : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  have htoPoly : ∀ (M : MvPolynomial (Fin 1) ℝ) (t : ℝ),
      (toPoly M).eval t = eval (fun _ ↦ t) M := fun M t ↦ by
    induction M using MvPolynomial.induction_on with
    | C c => simp [toPoly]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p j hp => rw [map_mul, Polynomial.eval_mul, map_mul, hp]; simp [toPoly]
  let A := toPoly (P 0); let B := toPoly (P 2); let C := toPoly Q
  have hCne : ∀ t : ℝ, C.eval t ≠ 0 := fun t ↦ by
    rw [show C = toPoly Q from rfl, htoPoly]; exact hQne ⟨fun _ ↦ t, mem_univ _⟩
  have hprod_eval : ∀ t : ℝ, ((B - A) * (B + A)).eval t = 0 := fun t ↦ by
    let x : ↥(univ : Set (Fin 1 → ℝ)) := ⟨fun _ ↦ t, mem_univ _⟩
    have h0 : (f (γ x)).1 0 = A.eval t / C.eval t := by rw [htoPoly, htoPoly]; exact hPQ x 0
    have h2 : (f (γ x)).1 2 = B.eval t / C.eval t := by rw [htoPoly, htoPoly]; exact hPQ x 2
    have hsq : (B.eval t / C.eval t) ^ 2 = (A.eval t / C.eval t) ^ 2 := by
      rw [← h2, (f (γ x)).2.2, h0, sq_abs]
    have hct := hCne t
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 hct) (pow_ne_zero 2 hct)] at hsq
    have hmul : B.eval t ^ 2 = A.eval t ^ 2 := mul_right_cancel₀ (pow_ne_zero 2 hct) hsq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add]; nlinarith
  have hprod_zero : (B - A) * (B + A) = 0 := by
    by_contra hne
    have huniv : (univ : Set ℝ) ⊆ (((B - A) * (B + A)).roots.toFinset : Set ℝ) := fun t _ ↦ by
      simp [Polynomial.mem_roots hne, hprod_eval t]
    exact Set.infinite_univ ((Finset.finite_toSet _).subset huniv)
  have hBA : B - A = 0 := (mul_eq_zero.mp hprod_zero).resolve_right fun hsum ↦ by
    have hγ0 : γ ⟨0, mem_univ 0⟩ = unitSphereNorthPole 1 := by
      apply Subtype.ext
      rw [coe_unitSphereNorthPole]
      exact TauCeti.stereoSouthInv_zero_vec 1
    have h0 : A.eval 0 / C.eval 0 = 1 := by
      rw [htoPoly, htoPoly, show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl,
        ← hPQ ⟨0, mem_univ 0⟩ 0, Function.comp_apply, hγ0, hf₀]; rfl
    have h2 : B.eval 0 / C.eval 0 = 1 := by
      rw [htoPoly, htoPoly, show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl,
        ← hPQ ⟨0, mem_univ 0⟩ 2, Function.comp_apply, hγ0, hf₀]; rfl
    have hev := congrArg (Polynomial.eval 0) hsum
    simp only [Polynomial.eval_add, Polynomial.eval_zero] at hev
    have hct := hCne 0
    have hA0 : A.eval 0 = C.eval 0 := (div_eq_one_iff_eq hct).mp h0
    have hB0 : B.eval 0 = C.eval 0 := (div_eq_one_iff_eq hct).mp h2
    exact hct (by linarith)
  have hne_neg : ∀ v : TauCeti.unitSphereLocus 1, v.1 ≠ -TauCeti.northPoleVec 1 →
      0 ≤ (f v).1 0 := fun v hv ↦ by
    have hv_mem : v ∈ range (fun w : Fin 1 → ℝ ↦
        (⟨TauCeti.stereoSouthInv 1 w, TauCeti.stereoSouthInv_mem_unitSphereLocus 1 w⟩ :
          TauCeti.unitSphereLocus 1)) := by
      rw [TauCeti.range_stereoSouthInv_unitSphereLocus]; exact hv
    obtain ⟨w, rfl⟩ := hv_mem
    have hw : w = fun _ ↦ w 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [hw]
    let x : ↥(univ : Set (Fin 1 → ℝ)) := ⟨fun _ ↦ w 0, mem_univ _⟩
    have hev := congrArg (Polynomial.eval (w 0)) hBA
    simp only [Polynomial.eval_sub, Polynomial.eval_zero] at hev
    have h0 : (f (γ x)).1 0 = A.eval (w 0) / C.eval (w 0) := by rw [htoPoly, htoPoly]; exact hPQ x 0
    have h2 : (f (γ x)).1 2 = B.eval (w 0) / C.eval (w 0) := by rw [htoPoly, htoPoly]; exact hPQ x 2
    have hEq : (f (γ x)).1 0 = |(f (γ x)).1 0| := by
      rw [← (f (γ x)).2.2, h0, h2, sub_eq_zero.mp hev]
    exact hEq.symm ▸ abs_nonneg _
  by_cases hu : u.1 = -TauCeti.northPoleVec 1
  · let ιN : ℝ → TauCeti.unitSphereLocus 1 := fun t ↦
      ⟨TauCeti.stereoNorthInv 1 (fun _ ↦ t), TauCeti.stereoNorthInv_mem_unitSphereLocus 1 _⟩
    have hι0 : ιN 0 = u := Subtype.ext ((TauCeti.stereoNorthInv_zero_vec 1).trans hu.symm)
    have hcont : Continuous (fun t : ℝ ↦ (f (ιN t)).1 0) :=
      ((continuous_apply 0).comp (continuous_subtype_val.comp hf.continuous)).comp
        ((TauCeti.isOpenEmbedding_stereoNorthInv_unitSphereLocus 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_id))
    by_contra hlt; push Not at hlt
    have hopen : IsOpen {t : ℝ | (f (ιN t)).1 0 < 0} := isOpen_Iio.preimage hcont
    have h0mem : (0 : ℝ) ∈ {t : ℝ | (f (ιN t)).1 0 < 0} := by
      change (f (ιN 0)).1 0 < 0; rwa [hι0]
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    have hmem : ε / 2 ∈ {t : ℝ | (f (ιN t)).1 0 < 0} := hεsub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]; linarith
    have hne : (ιN (ε / 2)).1 ≠ -TauCeti.northPoleVec 1 := fun h ↦ by
      have h0 : (fun _ : Fin 1 ↦ ε / 2) = 0 := TauCeti.stereoNorthInv_injective 1 <|
        h.trans (TauCeti.stereoNorthInv_zero_vec 1).symm
      exact (half_pos hεpos).ne' (congrFun h0 0)
    exact (not_le_of_gt hmem) (hne_neg (ιN (ε / 2)) hne)
  · exact hne_neg u hu

/-- Negative nontrivial witness: on `Y = {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 = 1 ∧ v 2 = |v 0|}`
based at `(1, 0, 1)`, there exists a homotopy class in `HomotopyGroup (Fin 1) Y y₀` outside
`algebraicHomotopyClassSet 1 Y y₀` (every pointed regular map from $S^1$ into `Y` maps into the
right closed hemisphere $v_0 \ge 0$ and is therefore null-homotopic, whereas `Y ≃ₜ S¹` is not
contractible). -/
theorem exists_notMem_algebraicHomotopyClassSet_absGraphCircle :
    ∃ (Y : Set (Fin 3 → ℝ)) (y₀ : Y) (α : HomotopyGroup (Fin 1) Y y₀),
      α ∉ algebraicHomotopyClassSet 1 Y y₀ := by
  let e : TauCeti.unitSphereLocus 1 ≃ₜ absGraphCircle :=
    { toFun u := ⟨![u.1 0, u.1 1, |u.1 0|],
        ⟨by have h := TauCeti.mem_unitSphereLocus_iff.mp u.2; rw [Fin.sum_univ_two] at h; exact h,
          rfl⟩⟩
      invFun v := ⟨![v.1 0, v.1 1], by
        rw [TauCeti.mem_unitSphereLocus_iff, Fin.sum_univ_two]; exact v.2.1⟩
      left_inv u := by apply Subtype.ext; funext i; fin_cases i <;> simp
      right_inv v := by
        apply Subtype.ext; funext i; fin_cases i
        · simp
        · simp
        · simpa using v.2.2.symm
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        fin_cases i
        · exact (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
        · exact (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
        · exact ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).abs
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        fin_cases i
        · exact (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
        · exact (continuous_apply (1 : Fin 3)).comp continuous_subtype_val }
  have he₀ : e (unitSphereNorthPole 1) = absGraphBase := by
    apply Subtype.ext; funext i
    have hnp1 : TauCeti.northPoleVec 1 1 = 0 := TauCeti.northPoleVec_succ 1 0
    fin_cases i <;> simp [e, absGraphBase, hnp1]
  let p : Ω^ (Fin 1) absGraphCircle absGraphBase :=
    (genLoopEquivUnitSphereMap 1 absGraphCircle absGraphBase).symm ⟨⟨e, e.continuous⟩, he₀⟩
  refine ⟨absGraphCircle, absGraphBase, ⟦p⟧, fun hmem ↦ ?_⟩
  obtain ⟨f, hf, hf₀, hfeq⟩ := mem_algebraicHomotopyClassSet_iff.mp hmem
  have hpos : ∀ u, 0 ≤ (f u).1 0 := nonneg_zero_of_isRegularMap_absGraphCircle hf hf₀
  let eS : C(absGraphCircle, TauCeti.unitSphereLocus 1) := ⟨e.symm, e.symm.continuous⟩
  let g : C(TauCeti.unitSphereLocus 1, TauCeti.unitSphereLocus 1) := eS.comp ⟨f, hf.continuous⟩
  have hg0 : ∀ u, (g u).1 0 = (f u).1 0 := fun _ ↦ rfl
  let chart : C(TauCeti.unitSphereLocus 1, Fin 1 → ℝ) :=
    ⟨fun u ↦ TauCeti.stereoSouthFwd 1 (g u).1, continuous_pi fun j ↦ by
      simp_rw [TauCeti.stereoSouthFwd_apply]
      exact (continuous_const.mul ((continuous_apply j.succ).comp
        (continuous_subtype_val.comp g.continuous))).div
        (continuous_const.add
          ((continuous_apply 0).comp (continuous_subtype_val.comp g.continuous)))
        fun u ↦ by change (1 : ℝ) + (g u).1 0 ≠ 0; rw [hg0]; linarith [hpos u]⟩
  let invC : C(Fin 1 → ℝ, TauCeti.unitSphereLocus 1) :=
    ⟨fun w ↦ ⟨TauCeti.stereoSouthInv 1 w, TauCeti.stereoSouthInv_mem_unitSphereLocus 1 w⟩,
      (TauCeti.isOpenEmbedding_stereoSouthInv_unitSphereLocus 1).continuous⟩
  have hg_null : g.Nullhomotopic := by
    have hfac : invC.comp chart = g := by
      ext u i
      exact congrFun (TauCeti.stereoSouthInv_stereoSouthFwd_of_ne_neg_one (g u).2
        (by rw [hg0]; linarith [hpos u])) i
    rw [← hfac]; exact ((id_nullhomotopic (Fin 1 → ℝ)).comp_right invC).comp_left chart
  have hf_null :
      (⟨f, hf.continuous⟩ : C(TauCeti.unitSphereLocus 1, absGraphCircle)).Nullhomotopic := by
    have hcomp : (⟨e, e.continuous⟩ : C(_, _)).comp g = ⟨f, hf.continuous⟩ := by
      apply ContinuousMap.ext; intro u; exact e.apply_symm_apply (f u)
    rw [← hcomp]; exact hg_null.comp_right ⟨e, e.continuous⟩
  have hfq1 : (⟦(genLoopEquivUnitSphereMap 1 absGraphCircle absGraphBase).symm
      ⟨⟨f, hf.continuous⟩, hf₀⟩⟧ : HomotopyGroup (Fin 1) absGraphCircle absGraphBase) =
      (1 : HomotopyGroup (Fin 1) absGraphCircle absGraphBase) := by
    rw [mk_eq_one_iff_nullhomotopic_toUnitSphereMap, toUnitSphereMap_genLoopEquivUnitSphereMap_symm]
    exact hf_null
  have he_null :
      (⟨e, e.continuous⟩ : C(TauCeti.unitSphereLocus 1, absGraphCircle)).Nullhomotopic := by
    have h := (mk_eq_one_iff_nullhomotopic_toUnitSphereMap p).mp (hfeq.symm.trans hfq1)
    rwa [toUnitSphereMap_genLoopEquivUnitSphereMap_symm] at h
  have hid_null : (ContinuousMap.id (TauCeti.unitSphereLocus 1)).Nullhomotopic := by
    have h := he_null.comp_right ⟨e.symm, e.symm.continuous⟩
    have hEq : (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id (TauCeti.unitSphereLocus 1) := by
      apply ContinuousMap.ext; intro u; exact e.left_inv u
    rwa [hEq] at h
  have : ContractibleSpace (TauCeti.unitSphereLocus 1) :=
    (contractible_iff_id_nullhomotopic (TauCeti.unitSphereLocus 1)).mpr hid_null
  exact TauCeti.not_contractibleSpace_sphere
    ((unitSphereLocusHomeomorphSphere 1).symm.contractibleSpace)

end NonVacuityWitnesses

end Papers.arxiv_2505_11203
