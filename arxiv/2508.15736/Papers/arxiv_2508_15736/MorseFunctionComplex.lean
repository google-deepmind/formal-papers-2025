module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong Zheng, "Connecting Discrete Morse
   Functions via Birth-Death Transitions", arXiv:2508.15736, https://arxiv.org/abs/2508.15736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15736.BirthDeathTransitions
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Complex of Discrete Morse Functions and Birth-Death Connectivity

Section 4 of Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions*
(`arXiv:2508.15736v2`): Definition 4.1 (`tildeMorseComplex`, `augMorseComplexEquiv`), Lemma 4.2
(`cover_birthDeathTransition`), Example 4.3 (`∂Δ²`), Lemma 4.4 (`singleton_birthDeathTransition`),
Example 4.5 (`Δ¹`), and Theorem 4.6 (`morse_birthDeathSequence`).
-/

public section
noncomputable section
open CategoryTheory AbstractSimplicialComplex
universe u v
namespace Papers.arxiv_2508_15736

/-! ### 1. Definition 4.1: The Complex of Discrete Morse Functions -/
section Definition41
variable {ι : Type u}

/-- **Definition 4.1**: Non-augmented complex of discrete Morse functions `M̃(K)` on `K`. -/
def tildeMorseComplex (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex K.PrimitiveVectorField where
  faces := {V : Finset K.PrimitiveVectorField | V.Nonempty ∧
    K.IsMatching (↑V : Set K.PrimitiveVectorField) ∧
    (K.hasseGradientDigraph (↑V : Set K.PrimitiveVectorField)).IsAcyclic}
  isRelLowerSet_faces := fun _ ⟨hV₂ne, hM₂, hA₂⟩ ↦ ⟨hV₂ne, fun _ hsub hV₁ne ↦
    ⟨hV₁ne, hM₂.anti (Finset.coe_subset.mpr hsub),
      K.isAcyclic_hasseGradientDigraph_of_subset (Finset.coe_subset.mpr hsub) hM₂ hA₂⟩⟩
  singleton_mem p := ⟨Finset.singleton_nonempty p,
    Finset.coe_singleton p ▸ K.isMatching_singleton p,
    Finset.coe_singleton p ▸ K.isAcyclic_hasseGradientDigraph_singleton p⟩

/-- Definitional characterization of `(tildeMorseComplex K).faces`. -/
theorem tildeMorseComplex_def (K : AbstractSimplicialComplex ι) :
    (tildeMorseComplex K).faces = {V : Finset K.PrimitiveVectorField | V.Nonempty ∧
      K.IsMatching (↑V : Set K.PrimitiveVectorField) ∧
      (K.hasseGradientDigraph (↑V : Set K.PrimitiveVectorField)).IsAcyclic} := by rfl

/-- Membership characterization for `tildeMorseComplex K`. -/
@[simp] theorem mem_tildeMorseComplex_iff {K : AbstractSimplicialComplex ι}
    {V : Finset K.PrimitiveVectorField} : V ∈ tildeMorseComplex K ↔
    V.Nonempty ∧ K.IsMatching (↑V : Set K.PrimitiveVectorField) ∧
      (K.hasseGradientDigraph (↑V : Set K.PrimitiveVectorField)).IsAcyclic := Iff.rfl

/-- Discrete gradient vector field associated to a simplex of `tildeMorseComplex K`. -/
def faceToDiscreteGradientField {K : AbstractSimplicialComplex ι}
    (σ : TauCeti.SetLike.Face (tildeMorseComplex K)) : K.DiscreteGradientField where
  pairs := (σ.1 : Set K.PrimitiveVectorField)
  isMatching := (mem_tildeMorseComplex_iff.mp σ.2).2.1
  isAcyclic := (mem_tildeMorseComplex_iff.mp σ.2).2.2

/-- The pair set of `faceToDiscreteGradientField σ` is `(σ.1 : Set K.PrimitiveVectorField)`. -/
@[simp] theorem faceToDiscreteGradientField_pairs {K : AbstractSimplicialComplex ι}
    (σ : TauCeti.SetLike.Face (tildeMorseComplex K)) :
    (faceToDiscreteGradientField σ).pairs = (σ.1 : Set K.PrimitiveVectorField) := by rfl

/-- Order-preserving characterization of `faceToDiscreteGradientField`. -/
theorem faceToDiscreteGradientField_le_iff {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)} :
    faceToDiscreteGradientField σ₁ ≤ faceToDiscreteGradientField σ₂ ↔ σ₁.1 ⊆ σ₂.1 := by
  rw [discreteGradientField_le_iff, faceToDiscreteGradientField_pairs,
    faceToDiscreteGradientField_pairs, Finset.coe_subset]

/-- Strict monotonicity of `faceToDiscreteGradientField` under face inclusion. -/
theorem faceToDiscreteGradientField_strictMono {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)} (h : σ₁.1 ⊂ σ₂.1) :
    faceToDiscreteGradientField σ₁ < faceToDiscreteGradientField σ₂ := by
  rwa [discreteGradientField_lt_iff, faceToDiscreteGradientField_pairs,
    faceToDiscreteGradientField_pairs, Finset.coe_ssubset]

/-- `faceToDiscreteGradientField` is injective. -/
theorem faceToDiscreteGradientField_injective {K : AbstractSimplicialComplex ι} :
    Function.Injective (faceToDiscreteGradientField (K := K)) := fun _ _ h ↦
  Subtype.ext (Finset.coe_injective (congrArg DiscreteGradientField.pairs h))

/-- Every simplex of `tildeMorseComplex K` determines a nonempty discrete gradient field. -/
theorem faceToDiscreteGradientField_ne_bot {K : AbstractSimplicialComplex ι}
    (σ : TauCeti.SetLike.Face (tildeMorseComplex K)) : faceToDiscreteGradientField σ ≠ ⊥ := fun h ↦
  (mem_tildeMorseComplex_iff.mp σ.2).1.ne_empty (Finset.coe_eq_empty.mp (by
    simpa [bot_pairs] using congrArg DiscreteGradientField.pairs h))

/-- On a finite simplicial complex `K`, `K.PrimitiveVectorField` is finite. -/
theorem primitiveVectorField_finite (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : Finite K.PrimitiveVectorField :=
  Finite.of_injective (fun p : K.PrimitiveVectorField ↦ (p.lower, p.upper))
    fun _ _ h ↦ PrimitiveVectorField.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Every nonempty discrete gradient field on finite `K` arises from `tildeMorseComplex K`. -/
theorem faceToDiscreteGradientField_surj_ne_bot {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V : K.DiscreteGradientField} (hV : V ≠ ⊥) :
    ∃ σ : TauCeti.SetLike.Face (tildeMorseComplex K), faceToDiscreteGradientField σ = V := by
  have : Finite K.PrimitiveVectorField := primitiveVectorField_finite K
  have hfin : V.pairs.Finite := Set.toFinite V.pairs; let S := hfin.toFinset
  have hS : (↑S : Set K.PrimitiveVectorField) = V.pairs := Set.Finite.coe_toFinset hfin
  have hne : S.Nonempty := by
    rw [← Finset.coe_nonempty, hS]
    exact Set.nonempty_iff_ne_empty.mpr fun he ↦
      hV (DiscreteGradientField.ext (by rw [he, bot_pairs]))
  exact ⟨⟨S, mem_tildeMorseComplex_iff.mpr ⟨hne, hS ▸ V.isMatching, hS ▸ V.isAcyclic⟩⟩,
    DiscreteGradientField.ext (by simp [hS])⟩

/-- **Definition 4.1 (`\M(K)`)**: Bijection `Option (Face (tildeMorseComplex K)) ≃
K.DiscreteGradientField`, sending `none` (`\tilde{\emptyset}`) to `⊥`. -/
def augMorseComplexEquiv (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] :
    Option (TauCeti.SetLike.Face (tildeMorseComplex K)) ≃ K.DiscreteGradientField where
  toFun | none => ⊥ | some σ => faceToDiscreteGradientField σ
  invFun V := by
    classical
    exact if h : V = ⊥ then none
      else some (Classical.choose (faceToDiscreteGradientField_surj_ne_bot h))
  left_inv
    | none => by simp
    | some σ => by
      classical
      have hne := faceToDiscreteGradientField_ne_bot σ
      simpa [hne] using faceToDiscreteGradientField_injective
        (Classical.choose_spec (faceToDiscreteGradientField_surj_ne_bot hne))
  right_inv V := by
    classical
    by_cases h : V = ⊥
    · simp [h]
    · simpa [h] using Classical.choose_spec (faceToDiscreteGradientField_surj_ne_bot h)

@[simp] theorem augMorseComplexEquiv_none (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : augMorseComplexEquiv K none = ⊥ := by rfl
@[simp] theorem augMorseComplexEquiv_some (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : TauCeti.SetLike.Face (tildeMorseComplex K)) :
    augMorseComplexEquiv K (some σ) = faceToDiscreteGradientField σ := by rfl
@[simp] theorem augMorseComplexEquiv_symm_bot (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : (augMorseComplexEquiv K).symm ⊥ = none :=
  (augMorseComplexEquiv K).symm_apply_eq.mpr (augMorseComplexEquiv_none K).symm
@[simp] theorem augMorseComplexEquiv_symm_faceToDiscreteGradientField
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (σ : TauCeti.SetLike.Face (tildeMorseComplex K)) :
    (augMorseComplexEquiv K).symm (faceToDiscreteGradientField σ) = some σ :=
  (augMorseComplexEquiv K).symm_apply_eq.mpr (augMorseComplexEquiv_some K σ).symm

/-- The dimension Morse function `f(σ) = dim σ` induces `⊥ = augMorseComplexEquiv K none`. -/
theorem augMorseComplexEquiv_none_eq_dimDiscreteMorse (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    augMorseComplexEquiv K none = K.gradientFieldOfMorse K.isDiscreteMorse_dimDiscreteMorse := by
  rw [augMorseComplexEquiv_none, K.gradientFieldOfMorse_dimDiscreteMorse]
end Definition41

/-! ### 2. Lemma 4.2: Adjacent Simplices in `M̃(K)` Yield Birth-Death Transitions -/
section Lemma42
variable {ι : Type u}

/-- Construct a `BirthDeathPair` from `V₂.pairs = insert p V₁.pairs` with `p ∉ V₁.pairs`. -/
def birthDeathPairOfInsert {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {p : K.PrimitiveVectorField}
    (hp₂ : p ∈ V₂.pairs) (hp₁ : p ∉ V₁.pairs) (heq : V₂.pairs = insert p V₁.pairs) :
    BirthDeathPair K V₂ V₁ (p.lower.1.card - 1) where
  pair := p; mem_fst := hp₂; notMem_snd := hp₁; pairs_eq := heq
  lower_card := by have := Finset.card_pos.mpr (K.isRelLowerSet_faces p.lower.2).1; omega

/-- A cover `σ₁ ⊂ σ₂` of cardinality difference `1` determines a unique `p ∈ σ₂ \ σ₁`. -/
theorem exists_unique_pair_of_cover {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)}
    (hsub : σ₁.1 ⊂ σ₂.1) (hcard : σ₂.1.card = σ₁.1.card + 1) :
    ∃! p : K.PrimitiveVectorField,
      p ∈ σ₂.1 ∧ p ∉ σ₁.1 ∧ (σ₂.1 : Set K.PrimitiveVectorField) = insert p (σ₁.1 : Set _) := by
  classical
  obtain ⟨p, hp₂, hp₁⟩ := Finset.exists_of_ssubset hsub
  have hins : insert p σ₁.1 = σ₂.1 := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hp₂ hsub.subset) (by rw [Finset.card_insert_of_notMem hp₁, hcard])
  exact ⟨p, ⟨hp₂, hp₁, by rw [← hins, Finset.coe_insert]⟩, fun p' ⟨hp'₂, hp'₁, _⟩ ↦
    (Finset.mem_insert.mp (hins.symm ▸ hp'₂)).resolve_right hp'₁⟩

/-- The unique primitive vector field `p ∈ σ₂ \ σ₁` associated to a cover `σ₁ ⊂ σ₂`. -/
def coverPair {K : AbstractSimplicialComplex ι} {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)}
    (hsub : σ₁.1 ⊂ σ₂.1) (hcard : σ₂.1.card = σ₁.1.card + 1) : K.PrimitiveVectorField :=
  Classical.choose (exists_unique_pair_of_cover hsub hcard).exists

/-- The covering pair `coverPair hs hc` belongs to `σ₂`. -/
theorem coverPair_mem_snd {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)} (hs : σ₁.1 ⊂ σ₂.1)
    (hc : σ₂.1.card = σ₁.1.card + 1) : coverPair hs hc ∈ σ₂.1 :=
  (Classical.choose_spec (exists_unique_pair_of_cover hs hc).exists).1

/-- The covering pair `coverPair hs hc` does not belong to `σ₁`. -/
theorem coverPair_notMem_fst {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)} (hs : σ₁.1 ⊂ σ₂.1)
    (hc : σ₂.1.card = σ₁.1.card + 1) : coverPair hs hc ∉ σ₁.1 :=
  (Classical.choose_spec (exists_unique_pair_of_cover hs hc).exists).2.1

/-- `σ₂` is obtained from `σ₁` by inserting `coverPair hs hc`. -/
theorem coverPair_insert_eq {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)} (hs : σ₁.1 ⊂ σ₂.1)
    (hc : σ₂.1.card = σ₁.1.card + 1) :
    (σ₂.1 : Set K.PrimitiveVectorField) = insert (coverPair hs hc) (σ₁.1 : Set _) :=
  (Classical.choose_spec (exists_unique_pair_of_cover hs hc).exists).2.2

/-- Constructive `BirthDeathPair` induced by a cover `σ₁ ⊂ σ₂` (`σ₂.card = σ₁.card + 1`). -/
def birthDeathPairOfCover {K : AbstractSimplicialComplex ι}
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)}
    (hsub : σ₁.1 ⊂ σ₂.1) (hcard : σ₂.1.card = σ₁.1.card + 1) :
    BirthDeathPair K (faceToDiscreteGradientField σ₂) (faceToDiscreteGradientField σ₁)
      ((coverPair hsub hcard).lower.1.card - 1) :=
  birthDeathPairOfInsert (coverPair_mem_snd hsub hcard) (coverPair_notMem_fst hsub hcard)
    (coverPair_insert_eq hsub hcard)

/-- `birthTransition bd R q` equals `connectednessLinear K R V₁ V₂ q`. -/
theorem birthTransition_eq_connectednessLinear {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] (q : ℕ) :
    birthTransition bd R q = connectednessLinear K R V₁ V₂ q := by
  rw [birthTransition_eq_projection_comp_inclusion,
    connectednessLinear_eq_projection_comp_inclusion_of_le K R bd.le q]

/-- When `m = 0`, `deathTransition` equals `connectednessLinear K R V₂ V₁ q` in all `q`. -/
theorem deathTransition_eq_connectednessLinear_of_zero {K : AbstractSimplicialComplex ι}
    [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField}
    (bd : BirthDeathPair K V₁ V₂ 0) (R : Type v) [Ring R] (q : ℕ) :
    deathTransition bd R q = connectednessLinear K R V₂ V₁ q := by
  cases q with
  | zero =>
    refine Finsupp.lhom_ext' fun δ₂ ↦ LinearMap.ext_ring ?_; ext δ₁
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      deathTransition_def, morseChainProjectionLinear_apply, morseChainInclusionLinear_zero_single,
      ← K.downUpCoeff_def, connectednessLinear_single_apply, connectednessCoeff_zero]
  | succ r => exact deathTransition_eq_connectednessLinear_of_ne bd R (Nat.succ_ne_zero r)

/-- **Lemma 4.2**: A cover `σ₁ ⊂ σ₂` (`σ₂.card = σ₁.card + 1`) yields a unique
`p ∈ V₂.pairs \ V₁.pairs` and `bd : BirthDeathPair K V₂ V₁ _`, chain maps `deathTransition bd R`
and `birthTransition bd R = connectednessLinear K R V₂ V₁`, and nonzero Morse coefficient
`n^{V₁}(σ, α) = bd.sign R` when `[Nontrivial R]`. -/
theorem cover_birthDeathTransition {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K)}
    (hsub : σ₁.1 ⊂ σ₂.1) (hcard : σ₂.1.card = σ₁.1.card + 1) :
    let V₁ := faceToDiscreteGradientField σ₁; let V₂ := faceToDiscreteGradientField σ₂
    ∃! p : K.PrimitiveVectorField, p ∈ V₂.pairs \ V₁.pairs ∧
      ∃ bd : BirthDeathPair K V₂ V₁ (p.lower.1.card - 1), bd.pair = p ∧
        (∀ q, (deathTransition bd R q).comp (K.morseBoundaryLinear R V₁ q) =
          (K.morseBoundaryLinear R V₂ q).comp (deathTransition bd R (q + 1))) ∧
        (∀ q, birthTransition bd R q = connectednessLinear K R V₂ V₁ q ∧
          (birthTransition bd R q).comp (K.morseBoundaryLinear R V₂ q) =
            (K.morseBoundaryLinear R V₁ q).comp (birthTransition bd R (q + 1))) ∧
        K.morseBoundaryCoeff R V₁ (p.lower.1.card - 1) bd.upperCell bd.lowerCell = bd.sign R ∧
        bd.sign R * bd.sign R = 1 ∧ (Nontrivial R →
          K.morseBoundaryCoeff R V₁ (p.lower.1.card - 1) bd.upperCell bd.lowerCell ≠ 0) := by
  dsimp only; let p := coverPair hsub hcard; let bd := birthDeathPairOfCover hsub hcard
  refine ⟨p, ⟨⟨coverPair_mem_snd hsub hcard, coverPair_notMem_fst hsub hcard⟩,
    bd, rfl, fun q ↦ deathTransition_chain bd R q,
    fun q ↦ ⟨birthTransition_eq_connectednessLinear bd R q, birthTransition_chain bd R q⟩,
    bd.morseBoundaryCoeff_pair R, bd.sign_mul_self R, fun _ hz ↦ ?_⟩, fun p' ⟨⟨hp'₂, hp'₁⟩, _⟩ ↦ ?_⟩
  · have hm := bd.sign_mul_self R
    rw [bd.morseBoundaryCoeff_pair R] at hz; rw [hz, zero_mul] at hm; exact zero_ne_one hm
  · have hm : p' ∈ (σ₂.1 : Set K.PrimitiveVectorField) := hp'₂
    rw [coverPair_insert_eq hsub hcard] at hm; exact (Set.mem_insert_iff.mp hm).resolve_right hp'₁
end Lemma42

/-! ### 3. Example 4.3: Complex of Discrete Morse Functions on `∂Δ²` -/
section Example43

/-- Primitive vector field `({0}, {0, 1})` (`(a, e₁)`) on `∂Δ²`. -/
def triangleBoundaryPairAE1 : (standardSuccSimplexBoundary 1).PrimitiveVectorField :=
  ⟨⟨{0}, mem_standardSuccSimplexBoundary_iff.mpr (by decide)⟩,
    ⟨{0, 1}, mem_standardSuccSimplexBoundary_iff.mpr (by decide)⟩, by decide, by decide⟩

/-- Primitive vector field `({1}, {1, 2})` (`(b, e₂)`) on `∂Δ²`. -/
def triangleBoundaryPairBE2 : (standardSuccSimplexBoundary 1).PrimitiveVectorField :=
  ⟨⟨{1}, mem_standardSuccSimplexBoundary_iff.mpr (by decide)⟩,
    ⟨{1, 2}, mem_standardSuccSimplexBoundary_iff.mpr (by decide)⟩, by decide, by decide⟩

private def tbLow : Fin 6 → Finset (Fin 3)
  | 0 => {0} | 1 => {0} | 2 => {1} | 3 => {1} | 4 => {2} | 5 => {2}
private def tbUp : Fin 6 → Finset (Fin 3)
  | 0 => {0, 1} | 1 => {0, 2} | 2 => {0, 1} | 3 => {1, 2} | 4 => {0, 2} | 5 => {1, 2}

private def tbPair (i : Fin 6) : (standardSuccSimplexBoundary 1).PrimitiveVectorField :=
  ⟨⟨tbLow i, mem_standardSuccSimplexBoundary_iff.mpr (by fin_cases i <;> decide)⟩,
    ⟨tbUp i, mem_standardSuccSimplexBoundary_iff.mpr (by fin_cases i <;> decide)⟩,
    by fin_cases i <;> decide, by fin_cases i <;> decide⟩

private lemma tbPair_injective : Function.Injective tbPair := fun i j h ↦
  (by decide : ∀ a b : Fin 6, tbLow a = tbLow b → tbUp a = tbUp b → a = b) i j
    (congrArg (fun p ↦ p.lower.1) h) (congrArg (fun p ↦ p.upper.1) h)

private lemma tb_face_card (x : TauCeti.SetLike.Face (standardSuccSimplexBoundary 1)) :
    x.1.card = 1 ∨ x.1.card = 2 := by
  have hx := mem_standardSuccSimplexBoundary_iff.mp x.2
  have hlt : x.1.card < 3 := by simpa [Fintype.card_fin] using Finset.card_lt_card hx.2
  have := Finset.card_pos.mpr hx.1; omega
private lemma tb_lower_card (r : (standardSuccSimplexBoundary 1).PrimitiveVectorField) :
    r.lower.1.card = 1 := by
  rcases tb_face_card r.lower with h | h <;> rcases tb_face_card r.upper with h' | h' <;>
    have := r.card_eq <;> omega

private lemma tbPair_surjective : Function.Surjective tbPair := fun p ↦ by
  have hlc := tb_lower_card p
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hlc
  have hxu : x ∈ p.upper.1 := p.subset (hx ▸ Finset.mem_singleton_self x)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxu, p.card_eq, hlc])
  have hyx : y ≠ x := (Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)).1
  have hue : p.upper.1 = {x, y} := by rw [← Finset.insert_erase hxu, hy, Finset.insert_eq]
  obtain ⟨i, hiL, hiU⟩ : ∃ i : Fin 6, tbLow i = {x} ∧ tbUp i = {x, y} := by
    fin_cases x <;> fin_cases y <;> first | exact (hyx rfl).elim | decide
  exact ⟨i, PrimitiveVectorField.ext
    (Subtype.ext (hiL.trans hx.symm)) (Subtype.ext (hiU.trans hue.symm))⟩

private def tbEquiv : (standardSuccSimplexBoundary 1).PrimitiveVectorField ≃ Fin 6 :=
  (Equiv.ofBijective tbPair ⟨tbPair_injective, tbPair_surjective⟩).symm
@[simp] private lemma tbPair_tbEquiv (p : (standardSuccSimplexBoundary 1).PrimitiveVectorField) :
    tbPair (tbEquiv p) = p :=
  (Equiv.ofBijective tbPair ⟨tbPair_injective, tbPair_surjective⟩).right_inv p

private def tbDisjoint (i j : Fin 6) : Bool := (tbLow i != tbLow j) && (tbUp i != tbUp j)
private lemma tbDisjoint_iff (i j : Fin 6) : tbDisjoint i j = true ↔
    (tbPair i).lower ≠ (tbPair j).lower ∧ (tbPair i).lower ≠ (tbPair j).upper ∧
    (tbPair i).upper ≠ (tbPair j).lower ∧ (tbPair i).upper ≠ (tbPair j).upper := by
  have h1 : ∀ a b : Fin 6, tbLow a ≠ tbUp b := by decide
  simp only [tbDisjoint, Bool.and_eq_true, bne_iff_ne, ne_eq, Subtype.ext_iff]
  exact ⟨fun ⟨hL, hU⟩ ↦ ⟨hL, h1 i j, (h1 j i).symm, hU⟩, fun h ↦ ⟨h.1, h.2.2.2⟩⟩

private lemma isAcyclic_two_pairs_aux {p q : (standardSuccSimplexBoundary 1).PrimitiveVectorField}
    (hd : p.lower ≠ q.lower ∧ p.lower ≠ q.upper ∧ p.upper ≠ q.lower ∧ p.upper ≠ q.upper)
    (hns : ¬ (p.lower.1 ⊆ q.upper.1)) :
    ((standardSuccSimplexBoundary 1).hasseGradientDigraph ({p, q} : Set _)).IsAcyclic := by
  classical
  have hpl := tb_lower_card p; have hql := tb_lower_card q
  have hpu : p.upper.1.card = 2 := by rw [p.card_eq, hpl]
  have hqu : q.upper.1.card = 2 := by rw [q.card_eq, hql]
  let rank : TauCeti.SetLike.Face (standardSuccSimplexBoundary 1) → ℕ := fun x ↦
    if x = q.upper then 1 else if x = q.lower then 2 else if x = p.upper then 3
    else if x = p.lower then 4 else if x.1.card = 2 then 5 else 0
  have hdrop : ∀ {x y}, ((standardSuccSimplexBoundary 1).hasseGradientDigraph {p, q}).Adj x y →
      rank y < rank x := fun {x y} hxy ↦ by
    rcases hasseGradientDigraph_adj.mp hxy with ⟨r, hr, rfl, rfl⟩ | ⟨hs, hc, hn⟩
    · rcases Set.mem_insert_iff.mp hr with rfl | hr'
      · simp [rank, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, r.lower_ne_upper]
      · rw [Set.mem_singleton_iff.mp hr']; simp [rank, q.lower_ne_upper]
    · have hxc : x.1.card = 2 := by
        rcases tb_face_card x with hx | hx <;> rcases tb_face_card y with hy | hy <;> omega
      have hyc : y.1.card = 1 := by omega
      have hy2 : y.1.card ≠ 2 := by omega
      have hyqu : y ≠ q.upper := fun h ↦ by rw [h, hqu] at hyc; omega
      have hypu : y ≠ p.upper := fun h ↦ by rw [h, hpu] at hyc; omega
      by_cases hxqu : x = q.upper
      · subst hxqu
        simp [rank, hyqu, show y ≠ q.lower from fun h ↦
          hn ⟨q, Set.mem_insert_of_mem _ (Set.mem_singleton _), h.symm, rfl⟩,
          hypu, show y ≠ p.lower from fun h ↦ hns (h ▸ hs), hy2]
      · by_cases hxpu : x = p.upper
        · subst hxpu
          have hypl : y ≠ p.lower := fun h ↦ hn ⟨p, Set.mem_insert _ _, h.symm, rfl⟩
          simp only [rank, hxqu, hd.2.2.1, ↓reduceIte, hyqu, hypu, hypl, hy2]
          split_ifs <;> omega
        · have hxql : x ≠ q.lower := fun h ↦ by rw [h, hql] at hxc; omega
          have hxpl : x ≠ p.lower := fun h ↦ by rw [h, hpl] at hxc; omega
          rw [show rank x = 5 by simp [rank, hxqu, hxql, hxpu, hxpl, hxc]]
          simp only [rank, hyqu, hypu, hy2, ↓reduceIte]; split_ifs <;> omega
  have ht : ∀ {x y}, Relation.TransGen
      ((standardSuccSimplexBoundary 1).hasseGradientDigraph {p, q}).Adj x y →
      rank y < rank x := fun h ↦ by
    induction h with | single h => exact hdrop h | tail _ h ih => exact (hdrop h).trans ih
  exact fun v hv ↦ lt_irrefl (rank v) (ht hv)

private lemma not_isAcyclic_triple {V : Set (standardSuccSimplexBoundary 1).PrimitiveVectorField}
    {a b c : Fin 6} (ha : tbPair a ∈ V) (hb : tbPair b ∈ V) (hc : tbPair c ∈ V)
    (hm : (standardSuccSimplexBoundary 1).IsMatching V)
    (h1 : tbLow b ⊆ tbUp a) (h2 : tbLow c ⊆ tbUp b) (h0 : tbLow a ⊆ tbUp c)
    (hu1 : tbUp b ≠ tbUp a) (hu2 : tbUp c ≠ tbUp b) (hu0 : tbUp a ≠ tbUp c) :
    ¬ ((standardSuccSimplexBoundary 1).hasseGradientDigraph V).IsAcyclic := fun hacyc ↦ by
  have downAdj : ∀ {x y : Fin 6}, tbPair y ∈ V → tbLow y ⊆ tbUp x → tbUp y ≠ tbUp x →
      ((standardSuccSimplexBoundary 1).hasseGradientDigraph V).Adj
        (tbPair x).upper (tbPair y).lower := fun {x y} hy hs hne ↦
    hasseGradientDigraph_adj_down hs (by rw [(tbPair x).card_eq, tb_lower_card, tb_lower_card])
      fun ⟨r, hr, hrl, hru⟩ ↦ hne (congrArg (fun f : TauCeti.SetLike.Face _ ↦ f.1)
        ((congrArg PrimitiveVectorField.upper (hm.eq_of_lower_eq hr hy hrl)).symm.trans hru))
  let w : TauCeti.ArrowWalk ((standardSuccSimplexBoundary 1).hasseGradientDigraph V).AdjHom
      (tbPair a).lower (tbPair a).lower :=
    ((((((TauCeti.ArrowWalk.nil (tbPair a).lower).cons ⟨hasseGradientDigraph_adj_of_mem ha⟩).cons
      ⟨downAdj hb h1 hu1⟩).cons ⟨hasseGradientDigraph_adj_of_mem hb⟩).cons
      ⟨downAdj hc h2 hu2⟩).cons ⟨hasseGradientDigraph_adj_of_mem hc⟩).cons ⟨downAdj ha h0 hu0⟩
  have hlen := (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hacyc) _ w
  simp [w] at hlen

private def tbIdx : Fin 6 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2

/-- **Example 4.3**: `∂Δ² = standardSuccSimplexBoundary 1` has `6` primitive vector fields. -/
theorem card_primitiveVectorField_triangleBoundary :
    Nat.card (standardSuccSimplexBoundary 1).PrimitiveVectorField = 6 := by
  rw [Nat.card_congr tbEquiv, Nat.card_fin]

/-- **Example 4.3**: Every simplex of `tildeMorseComplex ∂Δ²` has at most `2` pairs. -/
theorem card_le_two_of_mem_tildeMorseComplex_triangleBoundary
    {σ : Finset (standardSuccSimplexBoundary 1).PrimitiveVectorField}
    (hσ : σ ∈ tildeMorseComplex (standardSuccSimplexBoundary 1)) : σ.card ≤ 2 := by
  classical
  obtain ⟨-, hm, hacyc⟩ := mem_tildeMorseComplex_iff.mp hσ
  let S : Finset (Fin 6) := σ.image tbEquiv
  have hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → tbDisjoint a b = true := fun a ha b hb hab ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact (tbDisjoint_iff _ _).mpr (by
      rw [tbPair_tbEquiv, tbPair_tbEquiv]
      exact (isMatching_iff.mp hm) p hp q hq fun h ↦ hab (congrArg tbEquiv h))
  have hinj : Set.InjOn tbIdx S := fun a ha b hb hab ↦ by
    by_contra hne
    exact (by decide : ∀ x y : Fin 6, tbDisjoint x y = true → tbIdx x ≠ tbIdx y)
      a b (hdisj a ha b hb hne) hab
  have hle3 : S.card ≤ 3 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  by_contra hgt
  have hSc : σ.card = S.card := (Finset.card_image_of_injective σ tbEquiv.injective).symm
  have himg : S.image tbIdx = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, Fintype.card_fin]; omega)
  obtain ⟨a, ha, ha0⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ 0)
  obtain ⟨b, hb, hb1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ 1)
  obtain ⟨c, hc, hc2⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ 2)
  have hab := hdisj a ha b hb fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (ha0.symm.trans (h ▸ hb1))
  have hbc := hdisj b hb c hc fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hb1.symm.trans (h ▸ hc2))
  have hac := hdisj a ha c hc fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (ha0.symm.trans (h ▸ hc2))
  have hmp : ∀ k ∈ S, tbPair k ∈ σ := fun k hk ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk; rwa [tbPair_tbEquiv]
  rcases (by decide : ∀ x y z : Fin 6, tbIdx x = 0 → tbIdx y = 1 → tbIdx z = 2 →
      tbDisjoint x y = true → tbDisjoint y z = true → tbDisjoint x z = true →
      (x = 0 ∧ y = 3 ∧ z = 4) ∨ (x = 1 ∧ y = 2 ∧ z = 5)) a b c ha0 hb1 hc2 hab hbc hac with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact not_isAcyclic_triple (hmp 0 ha) (hmp 3 hb) (hmp 4 hc) hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc
  · exact not_isAcyclic_triple (hmp 1 ha) (hmp 5 hc) (hmp 2 hb) hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacyc

private def tbFacePair : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 0) | 1 => (1, 1) | 2 => (2, 2) | 3 => (3, 3) | 4 => (4, 4) | 5 => (5, 5)
  | 6 => (0, 3) | 7 => (0, 4) | 8 => (0, 5) | 9 => (1, 2) | 10 => (1, 3)
  | 11 => (1, 5) | 12 => (2, 4) | 13 => (2, 5) | 14 => (3, 4)

private def tbFaceSet (k : Fin 15) :
    Finset (standardSuccSimplexBoundary 1).PrimitiveVectorField :=
  ({(tbFacePair k).1, (tbFacePair k).2} : Finset (Fin 6)).map ⟨tbPair, tbPair_injective⟩

private lemma tbFaceSet_mem (k : Fin 15) :
    tbFaceSet k ∈ tildeMorseComplex (standardSuccSimplexBoundary 1) := by
  classical
  have hd : ∀ m : Fin 15, (tbFacePair m).1 ≠ (tbFacePair m).2 →
      tbDisjoint (tbFacePair m).1 (tbFacePair m).2 = true := by decide
  have hns : ∀ m : Fin 15, (tbFacePair m).1 ≠ (tbFacePair m).2 →
      ¬ (tbLow (tbFacePair m).1 ⊆ tbUp (tbFacePair m).2) ∨
      ¬ (tbLow (tbFacePair m).2 ⊆ tbUp (tbFacePair m).1) := by decide
  by_cases h : (tbFacePair k).1 = (tbFacePair k).2
  · rw [show tbFaceSet k = {tbPair (tbFacePair k).1} by simp [tbFaceSet, h]]
    exact (tildeMorseComplex _).singleton_mem _
  · have h' := (tbDisjoint_iff _ _).mp (hd k h)
    rw [show tbFaceSet k = {tbPair (tbFacePair k).1, tbPair (tbFacePair k).2} by simp [tbFaceSet]]
    refine mem_tildeMorseComplex_iff.mpr ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      exact isMatching_iff.mpr fun x hx y hy hxy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact (hxy rfl).elim | exact h' |
            exact ⟨h'.1.symm, h'.2.2.1.symm, h'.2.1.symm, h'.2.2.2.symm⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      rcases hns k h with h1 | h2
      · exact isAcyclic_two_pairs_aux h' h1
      · rw [Set.pair_comm]
        exact isAcyclic_two_pairs_aux ⟨h'.1.symm, h'.2.2.1.symm, h'.2.1.symm, h'.2.2.2.symm⟩ h2

private lemma tb_pair_eq_of_set_eq {a₁ b₁ a₂ b₂ : Fin 6} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (hs : ({a₁, b₁} : Finset (Fin 6)) = {a₂, b₂}) : (a₁, b₁) = (a₂, b₂) := by
  have m1 : a₁ = a₂ ∨ a₁ = b₂ := by simpa using hs.subset (Finset.mem_insert_self _ _)
  have m2 : b₁ = a₂ ∨ b₁ = b₂ := by simpa using hs.subset (by simp)
  have m3 : a₂ = a₁ ∨ a₂ = b₁ := by simpa using hs.symm.subset (Finset.mem_insert_self _ _)
  have m4 : b₂ = a₁ ∨ b₂ = b₁ := by simpa using hs.symm.subset (by simp)
  rw [Fin.le_def] at h1 h2; simp only [Fin.ext_iff] at m1 m2 m3 m4
  exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- **Example 4.3**: `tildeMorseComplex ∂Δ²` has `15` simplices (`6` vertices and `9` edges). -/
theorem card_tildeMorseComplex_triangleBoundary :
    Nat.card (TauCeti.SetLike.Face (tildeMorseComplex (standardSuccSimplexBoundary 1))) = 15 := by
  classical
  let f : Fin 15 → TauCeti.SetLike.Face (tildeMorseComplex (standardSuccSimplexBoundary 1)) :=
    fun k ↦ ⟨tbFaceSet k, tbFaceSet_mem k⟩
  have hle : ∀ k : Fin 15, (tbFacePair k).1 ≤ (tbFacePair k).2 := by decide
  have hex : ∀ a b : Fin 6, a ≤ b → (a ≠ b → tbDisjoint a b = true) →
      ∃ k : Fin 15, tbFacePair k = (a, b) := by decide
  have hinj : Function.Injective f := fun k₁ k₂ hk ↦
    (by decide : Function.Injective tbFacePair) (tb_pair_eq_of_set_eq (hle k₁) (hle k₂)
      (Finset.map_injective ⟨tbPair, tbPair_injective⟩ (congrArg Subtype.val hk)))
  have hsurj : Function.Surjective f := fun σ ↦ by
    obtain ⟨hne, hm, -⟩ := mem_tildeMorseComplex_iff.mp σ.2
    have := Finset.card_pos.mpr hne
    have := card_le_two_of_mem_tildeMorseComplex_triangleBoundary σ.2
    rcases (by omega : σ.1.card = 1 ∨ σ.1.card = 2) with h1 | h2
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      obtain ⟨k, hk⟩ := hex (tbEquiv p) (tbEquiv p) le_rfl (fun h ↦ (h rfl).elim)
      exact ⟨k, Subtype.ext (by simp [f, tbFaceSet, hk, hp])⟩
    · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
      wlog hij : tbEquiv p ≤ tbEquiv q generalizing p q
      · exact this q p hpq.symm (hpq_eq.trans (Finset.pair_comm p q)) (le_of_not_ge hij)
      obtain ⟨k, hk⟩ := hex (tbEquiv p) (tbEquiv q) hij fun _ ↦ (tbDisjoint_iff _ _).mpr (by
        rw [tbPair_tbEquiv, tbPair_tbEquiv]
        exact (isMatching_iff.mp hm) p (hpq_eq ▸ Finset.mem_insert_self _ _) q
          (hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hpq)
      exact ⟨k, Subtype.ext (by simp [f, tbFaceSet, hk, hpq_eq])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_fin]

/-- **Example 4.3**: `∂Δ²` has `16` discrete gradient fields (`15` in `M̃(∂Δ²)` plus `⊥`). -/
theorem card_discreteGradientField_triangleBoundary :
    Nat.card (standardSuccSimplexBoundary 1).DiscreteGradientField = 16 := by
  have : Finite (TauCeti.SetLike.Face (standardSuccSimplexBoundary 1)) := Subtype.finite
  have := primitiveVectorField_finite (standardSuccSimplexBoundary 1)
  let _ := Fintype.ofFinite
    (TauCeti.SetLike.Face (tildeMorseComplex (standardSuccSimplexBoundary 1)))
  rw [← Nat.card_congr (augMorseComplexEquiv (standardSuccSimplexBoundary 1)),
    Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
    card_tildeMorseComplex_triangleBoundary]

/-- **Example 4.3 (Figure 2)**: On `∂Δ²`, `V₁ = {triangleBoundaryPairAE1}` and
`V₂ = {triangleBoundaryPairAE1, triangleBoundaryPairBE2}` form a `BirthDeathPair` in degree `0`
with chain maps `deathTransition` (`V₁ → V₂`) and `birthTransition` (`V₂ → V₁`). -/
theorem example_4_3_triangleBoundary (R : Type v) [Ring R] [Nontrivial R] :
    let K := standardSuccSimplexBoundary 1
    let p₁ := triangleBoundaryPairAE1; let p₂ := triangleBoundaryPairBE2
    let V₁ : K.DiscreteGradientField := DiscreteGradientField.singleton p₁
    ∃ (V₂ : K.DiscreteGradientField) (bd : BirthDeathPair K V₂ V₁ 0),
      V₂.pairs = {p₁, p₂} ∧
      (∀ q, (deathTransition bd R q).comp (K.morseBoundaryLinear R V₁ q) =
        (K.morseBoundaryLinear R V₂ q).comp (deathTransition bd R (q + 1))) ∧
      (∀ q, birthTransition bd R q = connectednessLinear K R V₂ V₁ q ∧
        (birthTransition bd R q).comp (K.morseBoundaryLinear R V₂ q) =
          (K.morseBoundaryLinear R V₁ q).comp (birthTransition bd R (q + 1))) ∧
      K.morseBoundaryCoeff R V₁ 0 bd.upperCell bd.lowerCell ≠ 0 := by
  classical
  have : Finite (TauCeti.SetLike.Face (standardSuccSimplexBoundary 1)) := Subtype.finite
  let p₁ := triangleBoundaryPairAE1; let p₂ := triangleBoundaryPairBE2
  let V₁ := DiscreteGradientField.singleton p₁
  have hp0 : p₁ = tbPair 0 := PrimitiveVectorField.ext rfl rfl
  have hp3 : p₂ = tbPair 3 := PrimitiveVectorField.ext rfl rfl
  have hp12 : p₁ ≠ p₂ := fun h ↦
    (by decide : tbLow 0 ≠ tbLow 3) (congrArg (fun p ↦ p.lower.1) h)
  let σ₂ : TauCeti.SetLike.Face (tildeMorseComplex (standardSuccSimplexBoundary 1)) :=
    ⟨{p₁, p₂}, by simpa [tbFaceSet, tbFacePair, hp0, hp3] using tbFaceSet_mem 6⟩
  let V₂ := faceToDiscreteGradientField σ₂
  let bd : BirthDeathPair (standardSuccSimplexBoundary 1) V₂ V₁ 0 :=
    (by decide : p₂.lower.1.card - 1 = 0) ▸ birthDeathPairOfInsert (by simp [V₂, σ₂])
      (by rw [DiscreteGradientField.singleton_pairs, Set.mem_singleton_iff]; exact hp12.symm)
      (by ext q; simp [V₂, σ₂, V₁, DiscreteGradientField.singleton_pairs, or_comm])
  refine ⟨V₂, bd, by ext q; simp [V₂, σ₂, p₁, p₂], fun q ↦ deathTransition_chain bd R q,
    fun q ↦ ⟨birthTransition_eq_connectednessLinear bd R q, birthTransition_chain bd R q⟩, ?_⟩
  rw [bd.morseBoundaryCoeff_pair R]
  intro hz; have hm := bd.sign_mul_self R; rw [hz, zero_mul] at hm; exact zero_ne_one hm
end Example43

/-! ### 4. Lemma 4.4: Singletons and the Empty Gradient Field `⊥` -/
section Lemma44
variable {ι : Type u}

/-- **Lemma 4.4**: Any singleton `DiscreteGradientField.singleton p` forms a
`BirthDeathPair` with `⊥`. -/
def birthDeathPair_singleton {K : AbstractSimplicialComplex ι} (p : K.PrimitiveVectorField) :
    BirthDeathPair K (DiscreteGradientField.singleton p) ⊥ (p.lower.1.card - 1) where
  pair := p
  mem_fst := by rw [DiscreteGradientField.singleton_pairs]; exact Set.mem_singleton p
  notMem_snd := by rw [bot_pairs]; exact Set.notMem_empty p
  pairs_eq := by rw [DiscreteGradientField.singleton_pairs, bot_pairs]; simp
  lower_card := by have := Finset.card_pos.mpr (K.isRelLowerSet_faces p.lower.2).1; omega

/-- Any `0`-simplex (`card = 1`) of `tildeMorseComplex K` gives a singleton gradient field. -/
theorem faceToDiscreteGradientField_singleton_of_card_one {K : AbstractSimplicialComplex ι}
    {v : TauCeti.SetLike.Face (tildeMorseComplex K)} (hv : v.1.card = 1) :
    ∃ p : K.PrimitiveVectorField,
      v.1 = {p} ∧ faceToDiscreteGradientField v = DiscreteGradientField.singleton p := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hv
  exact ⟨p, hp, DiscreteGradientField.ext (by
    rw [faceToDiscreteGradientField_pairs, hp, Finset.coe_singleton,
      DiscreteGradientField.singleton_pairs])⟩

/-- **Lemma 4.4**: For `V = DiscreteGradientField.singleton p`,
`birthTransition` and `deathTransition` are chain maps between `V` and `⊥` with nonzero Morse
boundary coefficient `n^⊥(σ, α) = ±1` when `[Nontrivial R]`. -/
theorem singleton_birthDeathTransition {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (p : K.PrimitiveVectorField) :
    let bd := birthDeathPair_singleton p
    (∀ q, birthTransition bd R q = connectednessLinear K R (DiscreteGradientField.singleton p) ⊥ q ∧
      (birthTransition bd R q).comp
          (K.morseBoundaryLinear R (DiscreteGradientField.singleton p) q) =
        (K.morseBoundaryLinear R ⊥ q).comp (birthTransition bd R (q + 1))) ∧
    (∀ q, (deathTransition bd R q).comp (K.morseBoundaryLinear R ⊥ q) =
      (K.morseBoundaryLinear R (DiscreteGradientField.singleton p) q).comp
        (deathTransition bd R (q + 1))) ∧
    K.morseBoundaryCoeff R ⊥ (p.lower.1.card - 1) bd.upperCell bd.lowerCell = bd.sign R ∧
    (Nontrivial R →
      K.morseBoundaryCoeff R ⊥ (p.lower.1.card - 1) bd.upperCell bd.lowerCell ≠ 0) := by
  dsimp only; let bd := birthDeathPair_singleton p
  refine ⟨fun q ↦ ⟨birthTransition_eq_connectednessLinear bd R q, birthTransition_chain bd R q⟩,
    fun q ↦ deathTransition_chain bd R q, bd.morseBoundaryCoeff_pair R, fun _ hz ↦ ?_⟩
  have hm := bd.sign_mul_self R
  rw [bd.morseBoundaryCoeff_pair R] at hz; rw [hz, zero_mul] at hm; exact zero_ne_one hm
end Lemma44

/-! ### 5. Example 4.5: Disconnectedness of `M̃(Δ¹)` and Connection via `⊥` -/
section Example45
open TauCeti.AbstractSimplicialComplex

/-- Primitive vector field `({0}, {0, 1})` on `Δ¹ = (⊤ : AbstractSimplicialComplex (Fin 2))`. -/
def edgePair0 : (⊤ : AbstractSimplicialComplex (Fin 2)).PrimitiveVectorField :=
  ⟨⟨{0}, mem_top_iff.mpr (by decide)⟩, ⟨{0, 1}, mem_top_iff.mpr (by decide)⟩, by decide, by decide⟩

/-- Primitive vector field `({1}, {0, 1})` on `Δ¹ = (⊤ : AbstractSimplicialComplex (Fin 2))`. -/
def edgePair1 : (⊤ : AbstractSimplicialComplex (Fin 2)).PrimitiveVectorField :=
  ⟨⟨{1}, mem_top_iff.mpr (by decide)⟩, ⟨{0, 1}, mem_top_iff.mpr (by decide)⟩, by decide, by decide⟩

private lemma edgePair_eq_zero_or_one
    (p : (⊤ : AbstractSimplicialComplex (Fin 2)).PrimitiveVectorField) :
    p = edgePair0 ∨ p = edgePair1 := by
  have hlp := Finset.card_pos.mpr (mem_top_iff.mp p.lower.2)
  have hul : p.upper.1.card ≤ 2 := by simpa using Finset.card_le_univ p.upper.1
  have hlc : p.lower.1.card = 1 := by have := p.card_eq; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hlc
  have hue : p.upper.1 = ({0, 1} : Finset (Fin 2)) := Finset.eq_of_subset_of_card_le
    (fun z _ ↦ by fin_cases z <;> decide) (by rw [p.card_eq, hlc]; decide)
  fin_cases x <;> [left; right] <;>
    exact PrimitiveVectorField.ext (Subtype.ext hx) (Subtype.ext hue)

private lemma edgePair0_ne_edgePair1 : edgePair0 ≠ edgePair1 := fun h ↦
  (by decide : ({0} : Finset (Fin 2)) ≠ {1}) (congrArg (fun p ↦ p.lower.1) h)

/-- **Example 4.5**: Every simplex of `tildeMorseComplex Δ¹` has cardinality `1` (no edges). -/
theorem card_eq_one_of_mem_tildeMorseComplex_edge
    {σ : Finset (⊤ : AbstractSimplicialComplex (Fin 2)).PrimitiveVectorField}
    (hσ : σ ∈ tildeMorseComplex (⊤ : AbstractSimplicialComplex (Fin 2))) : σ.card = 1 := by
  obtain ⟨hne, hm, -⟩ := mem_tildeMorseComplex_iff.mp hσ
  by_contra hne1
  have hgt : 1 < σ.card := by have := Finset.card_pos.mpr hne; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
  have hd := (isMatching_iff.mp hm) p hp q hq hpq
  rcases edgePair_eq_zero_or_one p with rfl | rfl <;>
    rcases edgePair_eq_zero_or_one q with rfl | rfl <;> first | exact hpq rfl | exact hd.2.2.2 rfl

/-- **Example 4.5**: `tildeMorseComplex Δ¹` has `2` simplices (`edgePair0` and `edgePair1`). -/
theorem card_tildeMorseComplex_edge :
    Nat.card (TauCeti.SetLike.Face
      (tildeMorseComplex (⊤ : AbstractSimplicialComplex (Fin 2)))) = 2 := by
  classical
  let e : TauCeti.SetLike.Face
      (tildeMorseComplex (⊤ : AbstractSimplicialComplex (Fin 2))) ≃ Fin 2 :=
    ⟨fun σ ↦ if edgePair0 ∈ σ.1 then 0 else 1,
     fun | 0 => ⟨{edgePair0}, (tildeMorseComplex _).singleton_mem _⟩
         | 1 => ⟨{edgePair1}, (tildeMorseComplex _).singleton_mem _⟩,
     fun σ ↦ Subtype.ext (by
       obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (card_eq_one_of_mem_tildeMorseComplex_edge σ.2)
       rcases edgePair_eq_zero_or_one p with rfl | rfl <;> simp [hp, edgePair0_ne_edgePair1]),
     fun i ↦ by fin_cases i <;> simp [edgePair0_ne_edgePair1]⟩
  rw [Nat.card_congr e, Nat.card_fin]

/-- **Example 4.5 (Figure 4)**: On `Δ¹`, `V₀ = singleton edgePair0` and `V₁ = singleton edgePair1`
are not adjacent in `M̃(Δ¹)`, yet are linked through `⊥` via `BirthDeathPair`. -/
theorem example_4_5_edge_link (R : Type v) [Ring R] :
    let K : AbstractSimplicialComplex (Fin 2) := ⊤
    let V₀ := DiscreteGradientField.singleton edgePair0
    let V₁ := DiscreteGradientField.singleton edgePair1
    (¬ ∃ σ₁ σ₂ : TauCeti.SetLike.Face (tildeMorseComplex K), σ₁.1 ⊂ σ₂.1) ∧
    ∃ (bd₀ : BirthDeathPair K V₀ ⊥ 0) (bd₁ : BirthDeathPair K V₁ ⊥ 0),
      (∀ q, birthTransition bd₀ R q = connectednessLinear K R V₀ ⊥ q) ∧
      (∀ q, (deathTransition bd₁ R q).comp (K.morseBoundaryLinear R ⊥ q) =
        (K.morseBoundaryLinear R V₁ q).comp (deathTransition bd₁ R (q + 1))) := by
  have : Finite (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (Fin 2))) := Subtype.finite
  refine ⟨fun ⟨σ₁, σ₂, hsub⟩ ↦ ?_,
    (by decide : edgePair0.lower.1.card - 1 = 0) ▸ birthDeathPair_singleton edgePair0,
    (by decide : edgePair1.lower.1.card - 1 = 0) ▸ birthDeathPair_singleton edgePair1,
    fun q ↦ birthTransition_eq_connectednessLinear _ R q, fun q ↦ deathTransition_chain _ R q⟩
  have hlt := Finset.card_lt_card hsub
  rw [card_eq_one_of_mem_tildeMorseComplex_edge σ₁.2,
    card_eq_one_of_mem_tildeMorseComplex_edge σ₂.2] at hlt; omega
end Example45

/-! ### 6. Theorem 4.6: Connecting Any Two Discrete Morse Functions -/
section Theorem46
variable {ι : Type u}

/-- A single elementary birth (`V₁ = insert p V₂`) or death (`V₂ = insert p V₁`) step. -/
inductive BirthDeathStep (K : AbstractSimplicialComplex ι) :
    K.DiscreteGradientField → K.DiscreteGradientField → Type u
  | birth {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m) :
      BirthDeathStep K V₁ V₂
  | death {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₂ V₁ m) :
      BirthDeathStep K V₁ V₂

/-- Reversing a `BirthDeathStep` swaps birth and death transitions. -/
def BirthDeathStep.symm {K : AbstractSimplicialComplex ι} {V₁ V₂ : K.DiscreteGradientField} :
    BirthDeathStep K V₁ V₂ → BirthDeathStep K V₂ V₁
  | .birth bd => .death bd | .death bd => .birth bd

@[simp] theorem BirthDeathStep.symm_symm {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} (s : BirthDeathStep K V₁ V₂) :
    s.symm.symm = s := by cases s <;> rfl

/-- Chain-complex morphism associated to a single `BirthDeathStep`. -/
def BirthDeathStep.toChainHom {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] {V₁ V₂ : K.DiscreteGradientField} :
    BirthDeathStep K V₁ V₂ →
      (K.discreteMorseChainComplex R V₁ ⟶ K.discreteMorseChainComplex R V₂)
  | .birth bd => birthTransitionChainHom bd R | .death bd => deathTransitionChainHom bd R

/-- Finite sequence of birth-death steps connecting two discrete gradient fields on `K`. -/
inductive BirthDeathSequence (K : AbstractSimplicialComplex ι) :
    K.DiscreteGradientField → K.DiscreteGradientField → Type u
  | nil (V : K.DiscreteGradientField) : BirthDeathSequence K V V
  | cons {V₁ V₂ V₃ : K.DiscreteGradientField} (s : BirthDeathStep K V₁ V₂)
      (rest : BirthDeathSequence K V₂ V₃) : BirthDeathSequence K V₁ V₃

namespace BirthDeathSequence
variable {K : AbstractSimplicialComplex ι}

/-- Number of elementary birth-death steps in a `BirthDeathSequence`. -/
def length : ∀ {V₁ V₂ : K.DiscreteGradientField}, BirthDeathSequence K V₁ V₂ → ℕ
  | _, _, .nil _ => 0 | _, _, .cons _ rest => rest.length + 1

@[simp] theorem length_cons {V₁ V₂ V₃ : K.DiscreteGradientField}
    (s : BirthDeathStep K V₁ V₂) (r : BirthDeathSequence K V₂ V₃) :
    (cons s r).length = r.length + 1 := by rw [length]

/-- Concatenate two `BirthDeathSequence`s. -/
def append : ∀ {V₁ V₂ V₃ : K.DiscreteGradientField},
    BirthDeathSequence K V₁ V₂ → BirthDeathSequence K V₂ V₃ → BirthDeathSequence K V₁ V₃
  | _, _, _, .nil _, s₂ => s₂ | _, _, _, .cons s r, s₂ => .cons s (r.append s₂)

/-- Reverse a `BirthDeathSequence` by reversing each step and reversing the order. -/
def symm : ∀ {V₁ V₂ : K.DiscreteGradientField},
    BirthDeathSequence K V₁ V₂ → BirthDeathSequence K V₂ V₁
  | _, _, .nil V => .nil V | _, _, .cons s r => r.symm.append (.cons s.symm (.nil _))

/-- Compose the chain-complex morphisms along a `BirthDeathSequence`. -/
def toChainHom [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] :
    ∀ {V₁ V₂ : K.DiscreteGradientField}, BirthDeathSequence K V₁ V₂ →
      (K.discreteMorseChainComplex R V₁ ⟶ K.discreteMorseChainComplex R V₂)
  | _, _, .nil _ => 𝟙 _ | _, _, .cons s r => s.toChainHom R ≫ toChainHom R r

private lemma eq_bot_of_ncard_eq_zero [Finite (TauCeti.SetLike.Face K)]
    {V : K.DiscreteGradientField} (hc : V.pairs.ncard = 0) : V = ⊥ := by
  have : Finite K.PrimitiveVectorField := primitiveVectorField_finite K
  exact DiscreteGradientField.ext
    (by rw [(Set.ncard_eq_zero (Set.toFinite V.pairs)).mp hc, bot_pairs])

private def onlyBirthToBotAux [Finite (TauCeti.SetLike.Face K)] :
    ∀ (n : ℕ) (V : K.DiscreteGradientField), V.pairs.ncard = n → BirthDeathSequence K V ⊥
  | 0, V, hc => by have hb := eq_bot_of_ncard_eq_zero hc; subst hb; exact .nil ⊥
  | n + 1, V, hc => by
    have : Finite K.PrimitiveVectorField := primitiveVectorField_finite K
    have hne : V.pairs.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let p := Classical.choose hne; have hp : p ∈ V.pairs := Classical.choose_spec hne
    have hce : (V.erase p).pairs.ncard = n := by
      rw [DiscreteGradientField.erase_pairs, Set.ncard_sdiff_singleton_of_mem hp, hc]; simp
    exact .cons (.birth (BirthDeathPair.ofErase V hp)) (onlyBirthToBotAux n (V.erase p) hce)

/-- Construct a `BirthDeathSequence K V ⊥` using only birth transitions. -/
def onlyBirthToBot [Finite (TauCeti.SetLike.Face K)] (V : K.DiscreteGradientField) :
    BirthDeathSequence K V ⊥ := onlyBirthToBotAux V.pairs.ncard V rfl

private lemma onlyBirthToBotAux_length [Finite (TauCeti.SetLike.Face K)] :
    ∀ (n : ℕ) (V : K.DiscreteGradientField) (hc : V.pairs.ncard = n),
      (onlyBirthToBotAux n V hc).length = n
  | 0, V, hc => by
    have hb := eq_bot_of_ncard_eq_zero hc; subst hb; dsimp only [onlyBirthToBotAux]; rfl
  | n + 1, V, hc => by dsimp only [onlyBirthToBotAux]; rw [length_cons, onlyBirthToBotAux_length n]

/-- The number of steps in `onlyBirthToBot V` equals `V.pairs.ncard`. -/
theorem onlyBirthToBot_length [Finite (TauCeti.SetLike.Face K)] (V : K.DiscreteGradientField) :
    (onlyBirthToBot V).length = V.pairs.ncard := by rw [onlyBirthToBot, onlyBirthToBotAux_length]

end BirthDeathSequence

/-- Constructive `BirthDeathSequence` connecting `V₁` and `V₂` via `V₁ → ⊥ → V₂`. -/
def birthDeathSequenceOfFields {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (V₁ V₂ : K.DiscreteGradientField) :
    BirthDeathSequence K V₁ V₂ :=
  (BirthDeathSequence.onlyBirthToBot V₁).append (BirthDeathSequence.onlyBirthToBot V₂).symm

/-- **Theorem 4.6 (gradient-field form)**: Any two discrete gradient fields `V₁` and `V₂` on a
finite simplicial complex `K` are connected by a finite `BirthDeathSequence`. -/
theorem exists_birthDeathSequence {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (V₁ V₂ : K.DiscreteGradientField) :
    Nonempty (BirthDeathSequence K V₁ V₂) := ⟨birthDeathSequenceOfFields V₁ V₂⟩

/-- **Theorem 4.6**: Any two discrete Morse functions `f₁, f₂ : K → ℝ` on
a finite simplicial complex `K` can be connected by a finite sequence of birth-death transitions. -/
theorem morse_birthDeathSequence {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f₁ f₂ : TauCeti.SetLike.Face K → ℝ}
    (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂) :
    Nonempty (BirthDeathSequence K (K.gradientFieldOfMorse hf₁) (K.gradientFieldOfMorse hf₂)) :=
  exists_birthDeathSequence (K.gradientFieldOfMorse hf₁) (K.gradientFieldOfMorse hf₂)
end Theorem46

attribute [nolint defsWithUnderscore]
  tildeMorseComplex faceToDiscreteGradientField augMorseComplexEquiv birthDeathPairOfInsert
  coverPair birthDeathPairOfCover triangleBoundaryPairAE1 triangleBoundaryPairBE2
  birthDeathPair_singleton edgePair0 edgePair1 BirthDeathStep.symm BirthDeathStep.toChainHom
  BirthDeathSequence.length BirthDeathSequence.append BirthDeathSequence.symm
  BirthDeathSequence.toChainHom BirthDeathSequence.onlyBirthToBot birthDeathSequenceOfFields

end Papers.arxiv_2508_15736
