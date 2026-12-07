module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Compact.Character.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
import TauCeti.RepresentationTheory.Continuous.Schur

/-!
# Characters and `L²` Character Inner Product

This module formalizes the character and `L²` character inner product theory from Appendix IV
(`files/Appendix.tex:245-251`) of Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis,
and George Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning*, `arXiv:2501.01136v2`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): product and internal
direct sum representations, character additivity, the `L²(G)` character inner product, character
determination of compact-group representations (together with the non-semisimple `ℤ`
counterexample `unipotentZRep`), orthogonality of distinct irreducible characters, and the
irreducibility criterion `⟨χ, χ⟩ = 1`.

## Main declarations

* `Papers.arxiv_2501_01136.piRepresentation`,
  `Papers.arxiv_2501_01136.piRepresentation_def`,
  `Papers.arxiv_2501_01136.piRepresentation_apply`,
  `Papers.arxiv_2501_01136.internalDirectSumEquiv`,
  `Papers.arxiv_2501_01136.character_piRepresentation`,
  `Papers.arxiv_2501_01136.character_of_isInternal`.
* `Papers.arxiv_2501_01136.characterInnerProduct`,
  `Papers.arxiv_2501_01136.characterInnerProduct_def`,
  `Papers.arxiv_2501_01136.characterInnerProduct_apply`,
  `Papers.arxiv_2501_01136.characterInnerProduct_eq_inner_toLp`,
  `Papers.arxiv_2501_01136.characterInnerProduct_conj_symm`,
  `Papers.arxiv_2501_01136.characterInnerProduct_character_eq_inner_characterLp`,
  `Papers.arxiv_2501_01136.contCharacter_eq_of_equiv`,
  `Papers.arxiv_2501_01136.nonempty_equiv_iff_character_eq`,
  `Papers.arxiv_2501_01136.unipotentZRep`,
  `Papers.arxiv_2501_01136.unipotentZRep_def`,
  `Papers.arxiv_2501_01136.unipotentZRep_apply`,
  `Papers.arxiv_2501_01136.unipotentZRep_character_eq_trivial_and_not_equiv`,
  `Papers.arxiv_2501_01136.characterInnerProduct_eq_zero_of_isEmpty_equiv`,
  `Papers.arxiv_2501_01136.isIrreducible_iff_characterInnerProduct_self_eq_one`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`, `files/Appendix.tex:245-251`:
* `files/Appendix.tex:245-248` (Characters and character additivity):
  `piRepresentation`, `internalDirectSumEquiv`, `character_piRepresentation`,
  `character_of_isInternal`, `contCharacter_eq_of_equiv`.
* `files/Appendix.tex:249-251` (Character inner product properties 1--4):
  `characterInnerProduct`, `nonempty_equiv_iff_character_eq`,
  `unipotentZRep_character_eq_trivial_and_not_equiv`,
  `characterInnerProduct_eq_zero_of_isEmpty_equiv`,
  `isIrreducible_iff_characterInnerProduct_self_eq_one`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_01136

/-! ## Finite Direct Sums and Character Additivity -/

section DirectSum

variable {k G ι : Type*} [Field k] [Monoid G]

/-- Finite product (direct sum) of a family of `k`-linear representations of `G`. -/
def piRepresentation {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) : Representation k G (∀ i, V i) where
  toFun g := LinearMap.pi fun i ↦ (ρ i g).comp (LinearMap.proj i)
  map_one' := by ext f i; simp
  map_mul' g h := by ext f i; simp

theorem piRepresentation_def {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) : piRepresentation ρ =
      { toFun := fun g ↦ LinearMap.pi fun i ↦ (ρ i g).comp (LinearMap.proj i)
        map_one' := by ext f i; simp
        map_mul' := fun g h ↦ by ext f i; simp } := by rfl

@[simp]
theorem piRepresentation_apply {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (g : G) (v : ∀ i, V i) (i : ι) :
    piRepresentation ρ g v i = ρ i g (v i) := by rfl

private def piRepresentationCongrRight {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {τ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (τ i)) : (piRepresentation ρ).Equiv (piRepresentation τ) :=
  Representation.Equiv.mk (LinearEquiv.piCongrRight fun i ↦ (e i).toLinearEquiv) fun g ↦ by
    ext v i; exact LinearMap.congr_fun ((e i).isIntertwining' g) (v i)

private def piRepresentationFinOneEquiv {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) : (piRepresentation fun _ : Fin 1 ↦ ρ).Equiv ρ :=
  Representation.Equiv.mk (LinearEquiv.funUnique (Fin 1) k W) fun _ ↦ rfl

private theorem isIrreducible_iff_of_equiv {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : ρ.IsIrreducible ↔ σ.IsIrreducible :=
  ⟨Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
      (fun g v ↦ LinearMap.congr_fun (e.isIntertwining' g) v),
    Representation.isIrreducible_of_linearEquiv e.symm.toLinearEquiv
      (fun g w ↦ LinearMap.congr_fun (e.symm.isIntertwining' g) w)⟩

/-- Internal finite direct sum of subrepresentations is isomorphic to their external product. -/
noncomputable def internalDirectSumEquiv [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (U : ι → Subrepresentation ρ)
    (hU : DirectSum.IsInternal fun i ↦ (U i).toSubmodule) :
    (piRepresentation fun i ↦ (U i).toRepresentation).Equiv ρ :=
  let e := (DirectSum.linearEquivFunOnFintype k ι fun i ↦ (U i).toSubmodule).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (U i).toSubmodule) hU)
  Representation.Equiv.mk e fun g ↦ LinearMap.pi_ext' fun i ↦ LinearMap.ext fun x ↦ by
    have h1 : (piRepresentation fun j ↦ (U j).toRepresentation) g (Pi.single i x) =
        Pi.single i ((U i).toRepresentation g x) := by
      ext j; rcases eq_or_ne j i with rfl | hne <;> simp [*]
    have hlof : ∀ y : (U i).toSubmodule, e (Pi.single i y) = (y : V) := fun y ↦ by
      change (DirectSum.coeLinearMap fun j ↦ (U j).toSubmodule)
        ((DirectSum.linearEquivFunOnFintype k ι
          fun j ↦ (U j).toSubmodule).symm (Pi.single i y)) = (y : V)
      rw [DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.lof_eq_of,
        DirectSum.coeLinearMap_of]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_single, h1, hlof]; rfl

private theorem isIrreducible_of_isInternal_fin_one {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (U : Fin 1 → Subrepresentation ρ)
    (hirr : (U 0).toRepresentation.IsIrreducible)
    (hU : DirectSum.IsInternal fun i ↦ (U i).toSubmodule) : ρ.IsIrreducible := by
  have hU1 : (fun i ↦ (U i).toSubmodule) = fun _ ↦ (U 0).toSubmodule :=
    funext fun i ↦ congrArg (fun j ↦ (U j).toSubmodule) (Fin.eq_zero i)
  have hU' : DirectSum.IsInternal fun _ : Fin 1 ↦ (U 0).toSubmodule := hU1 ▸ hU
  have e0 : ρ.Equiv (piRepresentation fun _ : Fin 1 ↦ (U 0).toRepresentation) :=
    (internalDirectSumEquiv (fun _ : Fin 1 ↦ U 0) hU').symm
  exact (isIrreducible_iff_of_equiv (e0.trans (piRepresentationFinOneEquiv _))).mpr hirr

/-- Character of a finite product of representations equals the sum of their characters. -/
theorem character_piRepresentation [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)] (ρ : ∀ i, Representation k G (V i)) :
    (piRepresentation ρ).character = ∑ i : ι, (ρ i).character := by
  classical
  ext g; simp only [Representation.character, Finset.sum_apply]
  let b := fun i ↦ Module.finBasis k (V i)
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_eq_matrix_trace k (b i), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : piRepresentation ρ g (Pi.single i (b i j)) = Pi.single i (ρ i g (b i j)) := by
    ext i'; rcases eq_or_ne i' i with rfl | hne <;> simp [*]
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, hpi]

/-- Character of an internal direct sum of subrepresentations equals the sum of their characters. -/
theorem character_of_isInternal [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k G V}
    (U : ι → Subrepresentation ρ) (hU : DirectSum.IsInternal fun i ↦ (U i).toSubmodule) :
    ρ.character = ∑ i : ι, (U i).toRepresentation.character := by
  rw [← Representation.char_iso (internalDirectSumEquiv U hU), character_piRepresentation]

end DirectSum

/-! ## Character Inner Product and Properties 1--4 -/

section CharacterInnerProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Character inner product `⟨χ₁, χ₂⟩ = ∫_G χ₁(g) conj(χ₂(g)) dg` over `haarProb G`. -/
noncomputable def characterInnerProduct [MeasurableSpace G] [BorelSpace G]
    (χ₁ χ₂ : C(G, ℂ)) : ℂ := ∫ g : G, χ₁ g * star (χ₂ g) ∂TauCeti.haarProb G

theorem characterInnerProduct_def [MeasurableSpace G] [BorelSpace G] :
    characterInnerProduct (G := G) =
      fun χ₁ χ₂ ↦ ∫ g : G, χ₁ g * star (χ₂ g) ∂TauCeti.haarProb G := by rfl

theorem characterInnerProduct_apply [MeasurableSpace G] [BorelSpace G] (χ₁ χ₂ : C(G, ℂ)) :
    characterInnerProduct χ₁ χ₂ = ∫ g : G, χ₁ g * star (χ₂ g) ∂TauCeti.haarProb G := by rfl

/-- The character inner product `⟨χ₁, χ₂⟩` equals the `L²(G)` inner product `⟪χ₂, χ₁⟫_ℂ`. -/
theorem characterInnerProduct_eq_inner_toLp [MeasurableSpace G] [BorelSpace G]
    (χ₁ χ₂ : C(G, ℂ)) : characterInnerProduct χ₁ χ₂ =
      ⟪ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ χ₂,
        ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ χ₁⟫_ℂ := by
  rw [characterInnerProduct_apply, ContinuousMap.inner_toLp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by beta_reduce; simp)

/-- Conjugate symmetry of the character inner product: `⟨χ₂, χ₁⟩ = star ⟨χ₁, χ₂⟩`. -/
theorem characterInnerProduct_conj_symm [MeasurableSpace G] [BorelSpace G] (χ₁ χ₂ : C(G, ℂ)) :
    characterInnerProduct χ₂ χ₁ = star (characterInnerProduct χ₁ χ₂) := by
  rw [characterInnerProduct_eq_inner_toLp, characterInnerProduct_eq_inner_toLp,
    RCLike.star_def, inner_conj_symm]

/-- Bridge between `characterInnerProduct` and `⟪characterLp, characterLp⟫_ℂ` in `L²(G)`. -/
theorem characterInnerProduct_character_eq_inner_characterLp [MeasurableSpace G] [BorelSpace G]
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (π₁ : ContRepresentation ℂ G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation ℂ G V₂) (hπ₂ : Continuous π₂) :
    characterInnerProduct (π₁.character hπ₁) (π₂.character hπ₂) =
      ⟪π₂.characterLp hπ₂, π₁.characterLp hπ₁⟫_ℂ ∧
    characterInnerProduct (π₁.character hπ₁) (π₂.character hπ₂) =
      star ⟪π₁.characterLp hπ₁, π₂.characterLp hπ₂⟫_ℂ := by
  have h : characterInnerProduct (π₁.character hπ₁) (π₂.character hπ₂) =
      ⟪π₂.characterLp hπ₂, π₁.characterLp hπ₁⟫_ℂ := by
    rw [characterInnerProduct_eq_inner_toLp, ← ContRepresentation.characterLp_def,
      ← ContRepresentation.characterLp_def]
  exact ⟨h, by rw [h, RCLike.star_def, inner_conj_symm]⟩

/-- Isomorphic continuous finite-dimensional representations have equal continuous characters. -/
theorem contCharacter_eq_of_equiv {𝕜 H₀ V₁ V₂ : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid H₀] [TopologicalSpace H₀]
    [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [FiniteDimensional 𝕜 V₁]
    [NormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [FiniteDimensional 𝕜 V₂]
    {π₁ : ContRepresentation 𝕜 H₀ V₁} (hπ₁ : Continuous π₁)
    {π₂ : ContRepresentation 𝕜 H₀ V₂} (hπ₂ : Continuous π₂)
    (e : π₁.toRepresentation.Equiv π₂.toRepresentation) : π₁.character hπ₁ = π₂.character hπ₂ := by
  ext g; rw [congrFun (ContRepresentation.coe_character π₁ hπ₁) g,
    congrFun (ContRepresentation.coe_character π₂ hπ₂) g, Representation.char_iso e]

private def contEquivToRepEquiv {H₀ V W : Type*} [Monoid H₀]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {π₁ : ContRepresentation ℂ H₀ V} {π₂ : ContRepresentation ℂ H₀ W}
    (φ : π₁.Equiv π₂) : π₁.toRepresentation.Equiv π₂.toRepresentation :=
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ DFunLike.congr_fun (φ.isIntertwining g) v

private theorem exists_compl_subrepresentation_of_continuous {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) [MeasurableSpace G] [BorelSpace G]
    (W : Subrepresentation π.toRepresentation) :
    ∃ U : Subrepresentation π.toRepresentation, IsCompl W U := by
  obtain ⟨Q, hcompl⟩ := Submodule.exists_isCompl W.toSubmodule
  let P : V →L[ℂ] W.toSubmodule :=
    (W.toSubmodule.projectionOnto Q hcompl).toContinuousLinearMap
  let πW := π.subrepresentation W.toSubmodule (fun g _ hw ↦ W.apply_mem_toSubmodule g hw)
  have hπW : Continuous πW := π.continuous_subrepresentation hπ
  have : CompleteSpace W.toSubmodule := FiniteDimensional.completeSpace ℂ W.toSubmodule
  let A : V →L[ℂ] W.toSubmodule := ContRepresentation.averageOperator π hπ πW hπW P
  have hA_fix : ∀ w : W.toSubmodule, A (w : V) = w := fun w ↦ by
    dsimp only [A]
    rw [ContRepresentation.averageOperator_apply]
    have hconst : (fun g : G ↦ πW g⁻¹ (P (π g (w : V)))) = fun _ ↦ w := funext fun g ↦ by
      have hsub : π g (w : V) = ((πW g w : W.toSubmodule) : V) :=
        (ContRepresentation.coe_subrepresentation_apply g w).symm
      rw [hsub]
      have hP : P ((πW g w : W.toSubmodule) : V) = πW g w := by
        change W.toSubmodule.projectionOnto Q hcompl (πW g w : V) = πW g w
        exact Submodule.projectionOnto_apply_left hcompl (πW g w)
      rw [hP]
      exact Representation.inv_self_apply πW.toRepresentation g w
    rw [hconst, integral_const, probReal_univ, one_smul]
  let U : Subrepresentation π.toRepresentation :=
    { toSubmodule := LinearMap.ker (A : V →ₗ[ℂ] W.toSubmodule)
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
        dsimp only [A] at hv
        change ContRepresentation.averageOperator π hπ πW hπW P (π g v) = 0
        rw [ContRepresentation.averageOperator_isIntertwining π hπ πW hπW P g v, hv, map_zero] }
  refine ⟨U, Subrepresentation.isCompl_toSubmodule.mp ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxW, hxker⟩
    have hxA : A x = 0 := LinearMap.mem_ker.mp hxker
    exact congrArg Subtype.val ((hA_fix ⟨x, hxW⟩).symm.trans hxA)
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    have hmemU : v - (A v : V) ∈ U.toSubmodule := by
      change (A : V →ₗ[ℂ] W.toSubmodule) (v - (A v : V)) = 0
      rw [ContinuousLinearMap.coe_coe, map_sub, hA_fix (A v), sub_self]
    have hv : (A v : V) + (v - (A v : V)) = v := by abel
    exact hv ▸ Submodule.add_mem_sup (A v).2 hmemU

private theorem iSupIndep_fin_cons {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    {A : Submodule ℂ V} {f : Fin n → Submodule ℂ V}
    (hdisj : Disjoint A (⨆ i, f i)) (hindep : iSupIndep f) :
    iSupIndep (Fin.cons A f) := by
  intro k
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rw [Fin.cons_zero]
    refine hdisj.mono_right (iSup₂_le fun j hj ↦ ?_)
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact absurd rfl hj
    · exact le_iSup f i
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxi, hxsup⟩
    simp only [Fin.cons_succ] at hxi
    have hle : (⨆ (j : Fin (n + 1)) (_ : j ≠ i.succ), Fin.cons A f j) ≤
        A ⊔ ⨆ (j' : Fin n) (_ : j' ≠ i), f j' :=
      iSup₂_le fun j hj ↦ by
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact le_sup_left
        · exact le_sup_of_le_right
            (le_iSup₂_of_le j' (fun h ↦ hj (congrArg Fin.succ h)) le_rfl)
    have hx' : x ∈ A ⊔ ⨆ (j' : Fin n) (_ : j' ≠ i), f j' := hle hxsup
    obtain ⟨a, haA, y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
    have hy_sup : y ∈ ⨆ j, f j := (iSup₂_le fun j' _ ↦ le_iSup f j') hy
    have ha_sub : a ∈ ⨆ j, f j := by
      have hax : a = (a + y) - y := (add_sub_cancel_right a y).symm
      rw [hax]
      exact (⨆ j, f j).sub_mem (le_iSup f i hxi) hy_sup
    have ha0 : a = 0 := (Submodule.eq_bot_iff _).mp hdisj.eq_bot a ⟨haA, ha_sub⟩
    subst ha0
    rw [zero_add] at hxi ⊢
    exact (Submodule.eq_bot_iff _).mp (hindep i).eq_bot y ⟨hxi, hy⟩

private theorem iSup_fin_succ_submodule {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (f : Fin (n + 1) → Submodule ℂ V) : (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ := by
  refine le_antisymm (iSup_le fun i ↦ ?_)
    (sup_le (le_iSup f 0) (iSup_le fun i ↦ le_iSup f i.succ))
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup (fun j : Fin n ↦ f j.succ) j)

private theorem exists_atom_family_aux {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) [MeasurableSpace G] [BorelSpace G] :
    ∀ (m : ℕ) (σ : Subrepresentation π.toRepresentation),
      Module.finrank ℂ σ.toSubmodule ≤ m →
      ∃ (n : ℕ) (U : Fin n → Subrepresentation π.toRepresentation),
        (∀ a, IsAtom (U a)) ∧
        iSupIndep (fun a ↦ (U a).toSubmodule) ∧
        ⨆ a, (U a).toSubmodule = σ.toSubmodule := by
  intro m
  induction m with
  | zero =>
    intro σ hle
    refine ⟨0, Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, ?_⟩
    rw [iSup_of_empty, Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hle)]
  | succ m ih =>
    intro σ hle
    rcases eq_or_ne σ ⊥ with rfl | hσ
    · exact ⟨0, Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0,
        by rw [iSup_of_empty, Subrepresentation.toSubmodule_bot]⟩
    · obtain ⟨τ, hτσ, hτ⟩ := Representation.exists_isAtom_le hσ
      obtain ⟨K, hcompl⟩ := exists_compl_subrepresentation_of_continuous π hπ τ
      let ω : Subrepresentation π.toRepresentation := K ⊓ σ
      have hdisjK : Disjoint τ.toSubmodule K.toSubmodule :=
        (Subrepresentation.isCompl_toSubmodule.mpr hcompl).disjoint
      have hsupK : τ.toSubmodule ⊔ K.toSubmodule = ⊤ :=
        (Subrepresentation.isCompl_toSubmodule.mpr hcompl).sup_eq_top
      have hsup : τ.toSubmodule ⊔ ω.toSubmodule = σ.toSubmodule := by
        refine le_antisymm (sup_le (Subrepresentation.toSubmodule_le_toSubmodule.mpr hτσ)
          inf_le_right) fun x hx ↦ ?_
        obtain ⟨t, ht, k, hk, htk_eq⟩ := Submodule.mem_sup.mp
          (by rw [hsupK]; exact Submodule.mem_top (x := x))
        have hkσ : k ∈ σ.toSubmodule := by
          have htk : k = x - t := by rw [← htk_eq]; abel
          rw [htk]
          exact σ.toSubmodule.sub_mem hx (Subrepresentation.toSubmodule_le_toSubmodule.mpr hτσ ht)
        exact htk_eq ▸ Submodule.add_mem_sup ht (show k ∈ ω.toSubmodule from ⟨hk, hkσ⟩)
      have hω_lt : ω.toSubmodule < σ.toSubmodule := by
        refine lt_of_le_of_ne inf_le_right fun heq ↦ ?_
        refine hτ.1 (Subrepresentation.toSubmodule_injective ?_)
        rw [Subrepresentation.toSubmodule_bot, ← le_bot_iff]
        exact (le_inf le_rfl ((Subrepresentation.toSubmodule_le_toSubmodule.mpr hτσ).trans
          (heq.symm.trans_le inf_le_left))).trans hdisjK.le_bot
      have hω_le : Module.finrank ℂ ω.toSubmodule ≤ m := by
        have := Submodule.finrank_lt_finrank_of_lt hω_lt
        omega
      obtain ⟨n, U, hatom, hindep, hiSup⟩ := ih ω hω_le
      refine ⟨n + 1,
        Fin.cons (α := fun _ : Fin (n + 1) ↦ Subrepresentation π.toRepresentation) τ U,
        fun a ↦ ?_, ?_, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · rw [Fin.cons_zero]; exact hτ
        · rw [Fin.cons_succ]; exact hatom j
      · have hdisj_sup : Disjoint τ.toSubmodule (⨆ a, (U a).toSubmodule) :=
          hdisjK.mono_right (hiSup ▸ inf_le_left)
        have hcons : (fun a ↦
            (Fin.cons (α := fun _ : Fin (n + 1) ↦ Subrepresentation π.toRepresentation)
              τ U a).toSubmodule) =
            Fin.cons τ.toSubmodule fun a ↦ (U a).toSubmodule := funext fun a ↦ by
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;> rfl
        rw [hcons]
        exact iSupIndep_fin_cons hdisj_sup hindep
      · rw [iSup_fin_succ_submodule]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hiSup, hsup]

private theorem exists_irreducible_decomposition {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) [MeasurableSpace G] [BorelSpace G] :
    ∃ (n : ℕ) (U : Fin n → Subrepresentation π.toRepresentation),
      (∀ a, (U a).toRepresentation.IsIrreducible) ∧
      DirectSum.IsInternal fun a ↦ (U a).toSubmodule := by
  obtain ⟨n, U, hatom, hindep, hiSup⟩ := exists_atom_family_aux π hπ (Module.finrank ℂ V) ⊤
    (by rw [Subrepresentation.toSubmodule_top, finrank_top])
  exact ⟨n, U, fun a ↦ Representation.isIrreducible_toRepresentation_of_isAtom (hatom a),
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep
      (hiSup.trans Subrepresentation.toSubmodule_top)⟩

/-- **Orthogonality of distinct irreducible characters**: non-isomorphic continuous irreducible
finite-dimensional complex representations of a compact group satisfy `⟨χ₁, χ₂⟩ = 0`. -/
theorem characterInnerProduct_eq_zero_of_isEmpty_equiv [MeasurableSpace G] [BorelSpace G]
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (π₁ : ContRepresentation ℂ G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation ℂ G V₂) (hπ₂ : Continuous π₂)
    (hirr₁ : π₁.toRepresentation.IsIrreducible) (hirr₂ : π₂.toRepresentation.IsIrreducible)
    (hne : IsEmpty (π₁.toRepresentation.Equiv π₂.toRepresentation)) :
    characterInnerProduct (π₁.character hπ₁) (π₂.character hπ₂) = 0 := by
  rw [(characterInnerProduct_character_eq_inner_characterLp π₁ hπ₁ π₂ hπ₂).1]
  refine ContRepresentation.character_orthonormal_distinct π₂ hπ₂ π₁ hπ₁ fun f ↦ ?_
  have hne_cont : IsEmpty (π₁.Equiv π₂) := ⟨fun φ ↦ hne.false (contEquivToRepEquiv φ)⟩
  rw [ContRepresentation.eq_zero_of_isEmpty_equiv hirr₁ hirr₂ hne_cont f,
    ContIntertwiningMap.toContinuousLinearMap_zero]

private theorem characterInnerProduct_irreducible_eq_ite [MeasurableSpace G] [BorelSpace G]
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (π₁ : ContRepresentation ℂ G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation ℂ G V₂) (hπ₂ : Continuous π₂)
    (hirr₁ : π₁.toRepresentation.IsIrreducible) (hirr₂ : π₂.toRepresentation.IsIrreducible)
    [Decidable (Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation))] :
    characterInnerProduct (π₁.character hπ₁) (π₂.character hπ₂) =
      if Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    rw [contCharacter_eq_of_equiv hπ₁ hπ₂ e,
      (characterInnerProduct_character_eq_inner_characterLp π₂ hπ₂ π₂ hπ₂).1]
    exact ContRepresentation.character_orthonormal_self π₂ hπ₂ hirr₂
  · exact characterInnerProduct_eq_zero_of_isEmpty_equiv π₁ hπ₁ π₂ hπ₂ hirr₁ hirr₂
      (not_nonempty_iff.mp h)

private theorem characterInnerProduct_sum_subrep [MeasurableSpace G] [BorelSpace G]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    {n : ℕ} (U : Fin n → Subrepresentation π.toRepresentation)
    (hirrU : ∀ a, (U a).toRepresentation.IsIrreducible)
    (hinternal : DirectSum.IsInternal fun a ↦ (U a).toSubmodule)
    (σ : ContRepresentation ℂ G W) (hσ : Continuous σ) (hirrσ : σ.toRepresentation.IsIrreducible)
    [DecidablePred fun a : Fin n ↦ Nonempty ((U a).toRepresentation.Equiv σ.toRepresentation)] :
    characterInnerProduct (π.character hπ) (σ.character hσ) =
      (Fintype.card {a : Fin n // Nonempty ((U a).toRepresentation.Equiv σ.toRepresentation)} :
        ℂ) := by
  classical
  let πSub (a : Fin n) : ContRepresentation ℂ G (U a).toSubmodule :=
    π.subrepresentation (U a).toSubmodule (fun g _ hw ↦ (U a).apply_mem_toSubmodule g hw)
  have hπSub : ∀ a, Continuous (πSub a) := fun a ↦ π.continuous_subrepresentation hπ
  have hsub : ∀ a, (πSub a).toRepresentation = (U a).toRepresentation :=
    fun a ↦ Subrepresentation.toRepresentation_subrepresentation_toSubmodule (U a)
  have hirrSub : ∀ a, (πSub a).toRepresentation.IsIrreducible := fun a ↦ by
    rw [hsub a]; exact hirrU a
  have hchar : π.character hπ = ∑ a : Fin n, (πSub a).character (hπSub a) := by
    ext g
    rw [congrFun (ContRepresentation.coe_character π hπ) g,
      character_of_isInternal U hinternal, Finset.sum_apply, ContinuousMap.coe_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hsub a, congrFun (ContRepresentation.coe_character (πSub a) (hπSub a)) g]
  rw [hchar, characterInnerProduct_eq_inner_toLp, map_sum, inner_sum]
  simp_rw [← characterInnerProduct_eq_inner_toLp]
  have hterm : ∀ a : Fin n,
      characterInnerProduct ((πSub a).character (hπSub a)) (σ.character hσ) =
        if Nonempty ((U a).toRepresentation.Equiv σ.toRepresentation) then (1 : ℂ) else 0 :=
    fun a ↦ by
      rw [characterInnerProduct_irreducible_eq_ite (πSub a) (hπSub a) σ hσ (hirrSub a) hirrσ]
      by_cases h : Nonempty ((U a).toRepresentation.Equiv σ.toRepresentation)
      · have h' : Nonempty ((πSub a).toRepresentation.Equiv σ.toRepresentation) := by
          rw [hsub a]; exact h
        rw [ite_eq_left h', ite_eq_left h]
      · have h' : ¬ Nonempty ((πSub a).toRepresentation.Equiv σ.toRepresentation) := by
          rw [hsub a]; exact h
        rw [ite_eq_right h', ite_eq_right h]
  simp_rw [hterm]
  simp [Fintype.card_subtype]

/-- **Character determination of compact group representations**: two finite-dimensional continuous
complex representations of a compact group are `G`-isomorphic iff their characters agree. -/
theorem nonempty_equiv_iff_character_eq {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (π₁ : ContRepresentation ℂ G V₁) (hπ₁ : Continuous π₁)
    (π₂ : ContRepresentation ℂ G V₂) (hπ₂ : Continuous π₂) :
    Nonempty (π₁.toRepresentation.Equiv π₂.toRepresentation) ↔
      π₁.character hπ₁ = π₂.character hπ₂ := by
  refine ⟨fun ⟨e⟩ ↦ contCharacter_eq_of_equiv hπ₁ hπ₂ e, fun hchar ↦ ?_⟩
  classical
  borelize G
  obtain ⟨n₁, U₁, hirr₁, hinternal₁⟩ := exists_irreducible_decomposition π₁ hπ₁
  obtain ⟨n₂, U₂, hirr₂, hinternal₂⟩ := exists_irreducible_decomposition π₂ hπ₂
  let πSub₁ (a : Fin n₁) : ContRepresentation ℂ G (U₁ a).toSubmodule :=
    π₁.subrepresentation (U₁ a).toSubmodule (fun g _ hw ↦ (U₁ a).apply_mem_toSubmodule g hw)
  let πSub₂ (b : Fin n₂) : ContRepresentation ℂ G (U₂ b).toSubmodule :=
    π₂.subrepresentation (U₂ b).toSubmodule (fun g _ hw ↦ (U₂ b).apply_mem_toSubmodule g hw)
  have hπSub₁ : ∀ a, Continuous (πSub₁ a) := fun a ↦ π₁.continuous_subrepresentation hπ₁
  have hπSub₂ : ∀ b, Continuous (πSub₂ b) := fun b ↦ π₂.continuous_subrepresentation hπ₂
  have hsub₁ : ∀ a, (πSub₁ a).toRepresentation = (U₁ a).toRepresentation :=
    fun a ↦ Subrepresentation.toRepresentation_subrepresentation_toSubmodule (U₁ a)
  have hsub₂ : ∀ b, (πSub₂ b).toRepresentation = (U₂ b).toRepresentation :=
    fun b ↦ Subrepresentation.toRepresentation_subrepresentation_toSubmodule (U₂ b)
  have hirrSub₁ : ∀ a, (πSub₁ a).toRepresentation.IsIrreducible := fun a ↦ by
    rw [hsub₁ a]; exact hirr₁ a
  have hirrSub₂ : ∀ b, (πSub₂ b).toRepresentation.IsIrreducible := fun b ↦ by
    rw [hsub₂ b]; exact hirr₂ b
  have hexists₁ : ∀ b : Fin n₂, ∃ a : Fin n₁,
      Nonempty ((U₁ a).toRepresentation.Equiv (U₂ b).toRepresentation) := fun b ↦ by
    have hcard : Fintype.card {a : Fin n₁ //
          Nonempty ((U₁ a).toRepresentation.Equiv (πSub₂ b).toRepresentation)} =
        Fintype.card {b' : Fin n₂ //
          Nonempty ((U₂ b').toRepresentation.Equiv (πSub₂ b).toRepresentation)} :=
      Nat.cast_injective (R := ℂ) (by
        rw [← characterInnerProduct_sum_subrep π₁ hπ₁ U₁ hirr₁ hinternal₁ (πSub₂ b) (hπSub₂ b)
            (hirrSub₂ b),
          ← characterInnerProduct_sum_subrep π₂ hπ₂ U₂ hirr₂ hinternal₂ (πSub₂ b) (hπSub₂ b)
            (hirrSub₂ b),
          hchar])
    have hpos : 0 < Fintype.card {b' : Fin n₂ //
        Nonempty ((U₂ b').toRepresentation.Equiv (πSub₂ b).toRepresentation)} :=
      Fintype.card_pos_iff.mpr ⟨⟨b, by rw [hsub₂ b]; exact ⟨Representation.Equiv.refl _⟩⟩⟩
    rw [← hcard, Fintype.card_pos_iff] at hpos
    obtain ⟨⟨a, ha⟩⟩ := hpos
    rw [hsub₂ b] at ha
    exact ⟨a, ha⟩
  choose f hf using hexists₁
  let S : Setoid (Fin n₁) :=
    { r a₁ a₂ := Nonempty ((U₁ a₁).toRepresentation.Equiv (U₁ a₂).toRepresentation)
      iseqv :=
        { refl _ := ⟨Representation.Equiv.refl _⟩
          symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ } }
  have hmult : ∀ q : Quotient S,
      Fintype.card {a : Fin n₁ // Quotient.mk S a = q} =
      Fintype.card {b : Fin n₂ // Quotient.mk S (f b) = q} := fun q ↦ by
    let k := Quotient.out q
    have hk : Quotient.mk S k = q := Quotient.out_eq q
    have hcard : Fintype.card {a : Fin n₁ //
          Nonempty ((U₁ a).toRepresentation.Equiv (πSub₁ k).toRepresentation)} =
        Fintype.card {b : Fin n₂ //
          Nonempty ((U₂ b).toRepresentation.Equiv (πSub₁ k).toRepresentation)} :=
      Nat.cast_injective (R := ℂ) (by
        rw [← characterInnerProduct_sum_subrep π₁ hπ₁ U₁ hirr₁ hinternal₁ (πSub₁ k) (hπSub₁ k)
            (hirrSub₁ k),
          ← characterInnerProduct_sum_subrep π₂ hπ₂ U₂ hirr₂ hinternal₂ (πSub₁ k) (hπSub₁ k)
            (hirrSub₁ k),
          hchar])
    have he₁ : {a : Fin n₁ // Quotient.mk S a = q} ≃
        {a : Fin n₁ // Nonempty ((U₁ a).toRepresentation.Equiv (πSub₁ k).toRepresentation)} :=
      Equiv.subtypeEquivRight fun a ↦ by
        rw [← hk, hsub₁ k]
        exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
    have he₂ : {b : Fin n₂ // Quotient.mk S (f b) = q} ≃
        {b : Fin n₂ // Nonempty ((U₂ b).toRepresentation.Equiv (πSub₁ k).toRepresentation)} :=
      Equiv.subtypeEquivRight fun b ↦ by
        rw [← hk, hsub₁ k]
        obtain ⟨eb⟩ := hf b
        exact ⟨fun h ↦ let ⟨ea⟩ := Quotient.exact h; ⟨eb.symm.trans ea⟩,
          fun ⟨ec⟩ ↦ Quotient.sound ⟨eb.trans ec⟩⟩
    rw [Fintype.card_congr he₁, Fintype.card_congr he₂, hcard]
  let hfiber := fun q ↦ Fintype.equivOfCardEq (hmult q)
  let σ : Fin n₁ ≃ Fin n₂ := (Equiv.sigmaFiberEquiv (Quotient.mk S)).symm.trans
    ((Equiv.sigmaCongrRight hfiber).trans
      (Equiv.sigmaFiberEquiv (fun b ↦ Quotient.mk S (f b))))
  have ha : ∀ a, Quotient.mk S (f (σ a)) = Quotient.mk S a := fun a ↦
    (hfiber (Quotient.mk S a) ⟨a, rfl⟩).2
  have hb : ∀ b : Fin n₂,
      Nonempty ((U₁ (σ.symm b)).toRepresentation.Equiv (U₂ b).toRepresentation) := fun b ↦ by
    have hq := ha (σ.symm b)
    rw [σ.apply_symm_apply] at hq
    obtain ⟨e₁⟩ := Quotient.exact hq
    obtain ⟨e₂⟩ := hf b
    exact ⟨e₁.symm.trans e₂⟩
  let eSub (b : Fin n₂) : (U₁ (σ.symm b)).toRepresentation.Equiv (U₂ b).toRepresentation :=
    Classical.choice (hb b)
  let epi : (piRepresentation fun a ↦ (U₁ a).toRepresentation).Equiv
      (piRepresentation fun b ↦ (U₁ (σ.symm b)).toRepresentation) :=
    Representation.Equiv.mk (LinearEquiv.piCongrLeft' ℂ (fun a ↦ (U₁ a).toSubmodule) σ)
      fun _ ↦ rfl
  exact ⟨(internalDirectSumEquiv U₁ hinternal₁).symm.trans
    (epi.trans ((piRepresentationCongrRight eSub).trans (internalDirectSumEquiv U₂ hinternal₂)))⟩

/-- Unipotent two-dimensional representation of `ℤ` (`n ↦ [[1, n], [0, 1]]`). -/
def unipotentZRep : Representation ℂ (Multiplicative ℤ) (ℂ × ℂ) where
  toFun g :=
    { toFun := fun p ↦ (p.1 + ((Multiplicative.toAdd g : ℤ) : ℂ) * p.2, p.2)
      map_add' := fun p q ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) rfl
      map_smul' := fun c p ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring) rfl }
  map_one' := LinearMap.ext fun p ↦ Prod.ext (by
    simp only [one_apply_eq_self, LinearMap.coe_mk, AddHom.coe_mk, toAdd_one,
      Int.cast_zero, zero_mul, add_zero]) rfl
  map_mul' g h := LinearMap.ext fun p ↦ Prod.ext (by
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, toAdd_mul,
      Int.cast_add]; ring) rfl

theorem unipotentZRep_def : unipotentZRep =
    { toFun := fun g ↦
        { toFun := fun p ↦ (p.1 + ((Multiplicative.toAdd g : ℤ) : ℂ) * p.2, p.2)
          map_add' := fun p q ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) rfl
          map_smul' := fun c p ↦ Prod.ext
            (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring)
            rfl }
      map_one' := LinearMap.ext fun p ↦ Prod.ext (by
        simp only [one_apply_eq_self, LinearMap.coe_mk, AddHom.coe_mk, toAdd_one,
          Int.cast_zero, zero_mul, add_zero]) rfl
      map_mul' := fun g h ↦ LinearMap.ext fun p ↦ Prod.ext (by
        simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, toAdd_mul,
          Int.cast_add]; ring) rfl } := by rfl

@[simp]
theorem unipotentZRep_apply (g : Multiplicative ℤ) (p : ℂ × ℂ) :
    unipotentZRep g p = (p.1 + ((Multiplicative.toAdd g : ℤ) : ℂ) * p.2, p.2) := by rfl

/-- Non-semisimple counterexample: `unipotentZRep` shares the character of the trivial `2D`
representation of `ℤ`, is not semisimple, and is not isomorphic to the trivial representation. -/
theorem unipotentZRep_character_eq_trivial_and_not_equiv :
    unipotentZRep.character =
        (Representation.trivial ℂ (Multiplicative ℤ) (ℂ × ℂ)).character ∧
      ¬ unipotentZRep.IsSemisimpleRepresentation ∧
      IsEmpty (unipotentZRep.Equiv
        (Representation.trivial ℂ (Multiplicative ℤ) (ℂ × ℂ))) := by
  refine ⟨?_, ?_, ⟨fun e ↦ ?_⟩⟩
  · ext g
    let ePair : (Fin 2 → ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := fun f ↦ (f 0, f 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> simp }
    let b : Module.Basis (Fin 2) ℂ (ℂ × ℂ) := (Pi.basisFun ℂ (Fin 2)).map ePair
    rw [Representation.character, Representation.character,
      LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
    simp [Matrix.trace, Fin.sum_univ_two, b, ePair, LinearMap.toMatrix_apply]
  · intro hss
    let W : Subrepresentation unipotentZRep :=
      { toSubmodule := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
        apply_mem_toSubmodule := fun g p hp ↦ by
          simp only [unipotentZRep_apply, LinearMap.mem_ker, LinearMap.snd_apply] at hp ⊢
          exact hp }
    obtain ⟨U, hcompl⟩ := hss.exists_isCompl W
    have hcompl_sub := Subrepresentation.isCompl_toSubmodule.mpr hcompl
    obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp (by
      rw [hcompl_sub.sup_eq_top]; exact Submodule.mem_top (x := ((0 : ℂ), (1 : ℂ))))
    have hu2 : u.2 = 1 := by simpa [show w.2 = 0 from hw] using congrArg Prod.snd hwu
    let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    have hdiff := U.toSubmodule.sub_mem (U.apply_mem_toSubmodule g₁ hu) hu
    rw [show unipotentZRep g₁ u - u = ((1 : ℂ), (0 : ℂ)) by ext <;> simp [g₁, hu2]] at hdiff
    have he1_bot : ((1 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := by
      rw [← hcompl_sub.inf_eq_bot]; exact ⟨by simp [W], hdiff⟩
    simp at he1_bot
  · let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
    have h := LinearMap.congr_fun (e.isIntertwining' g₁) (0, 1)
    simp only [LinearMap.comp_apply, Representation.trivial_apply] at h
    have hg₁ : unipotentZRep g₁ (0, 1) = (1, 1) := by ext <;> simp [g₁]
    rw [hg₁] at h
    have h1 : e (1, 1) = e (0, 1) := h
    have hsub : e ((1 : ℂ), (0 : ℂ)) = 0 := by
      rw [show ((1 : ℂ), (0 : ℂ)) = (1, 1) - (0, 1) by ext <;> norm_num, map_sub, h1, sub_self]
    have hzero : ((1 : ℂ), (0 : ℂ)) = 0 := e.injective (by simp [hsub])
    simp at hzero

/-- **Irreducibility criterion via character inner product**: a finite-dimensional continuous
complex representation of a compact group is irreducible if and only if `⟨χ, χ⟩ = 1`. -/
theorem isIrreducible_iff_characterInnerProduct_self_eq_one [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    π.toRepresentation.IsIrreducible ↔
      characterInnerProduct (π.character hπ) (π.character hπ) = 1 := by
  refine ⟨fun hirr ↦ ?_, fun hone ↦ ?_⟩
  · rw [(characterInnerProduct_character_eq_inner_characterLp π hπ π hπ).1]
    exact ContRepresentation.character_orthonormal_self π hπ hirr
  · classical
    obtain ⟨n, U, hirrU, hinternal⟩ := exists_irreducible_decomposition π hπ
    let πSub (a : Fin n) : ContRepresentation ℂ G (U a).toSubmodule :=
      π.subrepresentation (U a).toSubmodule (fun g _ hw ↦ (U a).apply_mem_toSubmodule g hw)
    have hπSub : ∀ a, Continuous (πSub a) := fun a ↦ π.continuous_subrepresentation hπ
    have hsub : ∀ a, (πSub a).toRepresentation = (U a).toRepresentation :=
      fun a ↦ Subrepresentation.toRepresentation_subrepresentation_toSubmodule (U a)
    have hirrSub : ∀ a, (πSub a).toRepresentation.IsIrreducible := fun a ↦ by
      rw [hsub a]; exact hirrU a
    have hchar : π.character hπ = ∑ a : Fin n, (πSub a).character (hπSub a) := by
      ext g
      rw [congrFun (ContRepresentation.coe_character π hπ) g,
        character_of_isInternal U hinternal, Finset.sum_apply, ContinuousMap.coe_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hsub a, congrFun (ContRepresentation.coe_character (πSub a) (hπSub a)) g]
    have hite : ∀ a b : Fin n,
        characterInnerProduct ((πSub a).character (hπSub a)) ((πSub b).character (hπSub b)) =
          if Nonempty ((πSub a).toRepresentation.Equiv (πSub b).toRepresentation)
          then 1 else 0 :=
      fun a b ↦ characterInnerProduct_irreducible_eq_ite (πSub a) (hπSub a) (πSub b) (hπSub b)
        (hirrSub a) (hirrSub b)
    have hsum_nat : characterInnerProduct (π.character hπ) (π.character hπ) =
        ((∑ a : Fin n, ∑ b : Fin n,
          if Nonempty ((πSub a).toRepresentation.Equiv (πSub b).toRepresentation)
          then (1 : ℕ) else 0 : ℕ) : ℂ) := by
      rw [hchar, characterInnerProduct_eq_inner_toLp, map_sum]
      simp_rw [sum_inner, inner_sum, ← characterInnerProduct_eq_inner_toLp, hite]
      push_cast; rw [Finset.sum_comm]
    rw [hsum_nat] at hone
    have hnat : (∑ a : Fin n, ∑ b : Fin n,
        if Nonempty ((πSub a).toRepresentation.Equiv (πSub b).toRepresentation)
        then (1 : ℕ) else 0) = 1 :=
      Nat.cast_injective (by exact_mod_cast hone)
    have hn_ne : n ≠ 0 := by rintro rfl; simp at hnat
    have hn_le : n ≤ ∑ a : Fin n, ∑ b : Fin n,
        if Nonempty ((πSub a).toRepresentation.Equiv (πSub b).toRepresentation)
        then (1 : ℕ) else 0 := by
      calc n = ∑ _a : Fin n, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ ↦ by
          have hself : Nonempty ((πSub a).toRepresentation.Equiv (πSub a).toRepresentation) :=
            ⟨Representation.Equiv.refl _⟩
          have hle := Finset.single_le_sum
            (f := fun b : Fin n ↦
              if Nonempty ((πSub a).toRepresentation.Equiv (πSub b).toRepresentation)
              then (1 : ℕ) else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
          split_ifs at hle
          exact hle
    have hn1 : n = 1 := by omega
    subst hn1
    exact isIrreducible_of_isInternal_fin_one U (hirrU 0) hinternal

end CharacterInnerProduct

end Papers.arxiv_2501_01136
