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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.RepresentationTheory.Tensor.Power
import PaperLib.RepresentationTheory.Continuous.CharacterFaithfulness
import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Tensor Representations, Faithfulness, and the Burnside-Brauer Theorem

Formalizes the final part of Appendix IV (`Group Representation Theory`,
`files/Appendix.tex:227-242`) of Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis,
and George Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning*, `arXiv:2501.01136v2`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): tensor product
representations, Hom-tensor duality, faithful representations, and the Burnside-Brauer tensor-power
embedding theorem.

See `Papers.arxiv_2501_01136.GroupRepSchur` for basic representation definitions, Schur's Lemma,
and Krull-Schmidt uniqueness, and `Papers.arxiv_2501_01136.GroupRepMaschke` for unitarity and
Maschke's theorem.

## Main declarations

* `Papers.arxiv_2501_01136.tprod_apply_tmul`,
  `Papers.arxiv_2501_01136.dualTensorLinHomEquiv`,
  `Papers.arxiv_2501_01136.dualTensorLinHomEquiv_toLinearEquiv`,
  `Papers.arxiv_2501_01136.dualTensorLinHomEquiv_apply_tmul`,
  `Papers.arxiv_2501_01136.IsFaithfulRepresentation`,
  `Papers.arxiv_2501_01136.isFaithfulRepresentation_iff`,
  `Papers.arxiv_2501_01136.burnside_brauer_exists_injective_intertwiningMap_tensorPower`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`, `files/Appendix.tex:227-242`:
* `files/Appendix.tex:227-242` (Tensor product, Hom-tensor remark, faithfulness, Burnside-Brauer):
  `tprod_apply_tmul`, `dualTensorLinHomEquiv`, `IsFaithfulRepresentation`,
  `burnside_brauer_exists_injective_intertwiningMap_tensorPower`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2501_01136

/-! ### Tensor Product, Hom-Tensor Duality, Faithfulness & Burnside-Brauer Theorem -/

/-- Action of the tensor product representation `ρV.tprod ρW` on pure tensors `v ⊗ₜ w`. -/
theorem tprod_apply_tmul {k G V W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρV : Representation k G V) (ρW : Representation k G W) (g : G) (v : V) (w : W) :
    ρV.tprod ρW g (v ⊗ₜ[k] w) = ρV g v ⊗ₜ[k] ρW g w := by
  simp [Representation.tprod_apply]

section HomTensorDuality

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Canonical `G`-equivariant linear isomorphism `(Module.Dual k W) ⊗[k] V ≃ₗ[k] (W →ₗ[k] V)`
intertwining `(ρW.dual).tprod ρV` with `ρW.linHom ρV` when `W` is finite-dimensional. -/
noncomputable def dualTensorLinHomEquiv
    (ρW : Representation k G W) (ρV : Representation k G V) :
    (ρW.dual.tprod ρV).Equiv (ρW.linHom ρV) where
  toLinearEquiv := dualTensorHomEquiv k W V
  isIntertwining' g := by ext φ v w; simp [Module.Dual.transpose_apply]

/-- Underlying linear equivalence of `dualTensorLinHomEquiv`. -/
@[simp] theorem dualTensorLinHomEquiv_toLinearEquiv
    (ρW : Representation k G W) (ρV : Representation k G V) :
    (dualTensorLinHomEquiv ρW ρV).toLinearEquiv = dualTensorHomEquiv k W V := by rfl

/-- Evaluation of `dualTensorLinHomEquiv` on a pure tensor `φ ⊗ₜ v`. -/
@[simp] theorem dualTensorLinHomEquiv_apply_tmul
    (ρW : Representation k G W) (ρV : Representation k G V)
    (φ : Module.Dual k W) (v : V) (w : W) :
    dualTensorLinHomEquiv ρW ρV (φ ⊗ₜ[k] v) w = φ w • v :=
  dualTensorHomEquiv_tmul φ w v

end HomTensorDuality

/-- A representation is faithful when its underlying group homomorphism `G →* (V →ₗ[k] V)` is
injective as a map of sets. -/
def IsFaithfulRepresentation {k G V : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) : Prop := Function.Injective ρ

/-- Faithfulness of a representation unfolds to injectivity of `ρ`. -/
@[simp] theorem isFaithfulRepresentation_iff {k G V : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) :
    IsFaithfulRepresentation ρ ↔ Function.Injective ρ := Iff.rfl

private theorem character_ne_character_one_of_faithful {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (hfaith : IsFaithfulRepresentation ρ) {g : G} (hg : g ≠ 1) :
    ρ.character g ≠ ρ.character 1 := by
  let b := Module.finBasis ℂ V
  let E := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  let eLin : V ≃ₗ[ℂ] E := b.equivFun.trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv
  let π₀ : ContRepresentation ℂ G E := .ofMonoidHom
    { toFun := fun x ↦ (eLin.toLinearMap ∘ₗ ρ x ∘ₗ eLin.symm.toLinearMap).toContinuousLinearMap
      map_one' := by ext v; simp
      map_mul' := fun x y ↦ by ext v; simp }
  have hπ₀ : ∀ (x : G) (z : E), π₀ x z = eLin (ρ x (eLin.symm z)) := fun _ _ ↦ rfl
  obtain ⟨u, hu⟩ := ContRepresentation.exists_isUnitary_congr_of_finite π₀
  let π := ContinuousLinearEquiv.congr u π₀
  have hπ_inj : Function.Injective π := fun x y hxy ↦ hfaith <| LinearMap.ext fun v ↦ by
    have h1 := DFunLike.congr_fun hxy (u (eLin v))
    simp only [π, ContinuousLinearEquiv.congr_apply, ContinuousLinearEquiv.symm_apply_apply,
      hπ₀, LinearEquiv.symm_apply_apply] at h1
    exact eLin.injective (u.injective h1)
  have hchar_eq : π.toRepresentation.character = ρ.character := by
    refine Representation.char_iso (Representation.Equiv.mk (eLin.trans u.toLinearEquiv).symm ?_)
    intro x; ext w
    have h1 : π x w = u (eLin (ρ x (eLin.symm (u.symm w)))) := by simp [π, hπ₀]
    change eLin.symm (u.symm (π x w)) = ρ x (eLin.symm (u.symm w))
    simp [h1]
  have hfaith_char := hu.injective_iff_isFaithfulCharacter.mp hπ_inj
  rw [ContRepresentation.isFaithfulCharacter_iff, hchar_eq] at hfaith_char
  exact mt (hfaith_char g) hg

/-- **Burnside-Brauer Theorem for Finite Groups**: if `G` is a finite group and `ρ` is a
faithful finite-dimensional complex representation of `G`, then every irreducible
finite-dimensional complex representation `σ` of `G` embeds via an injective intertwiner into
some tensor power `ρ.tensorPower m`. -/
theorem burnside_brauer_exists_injective_intertwiningMap_tensorPower
    {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ G V} (hfaith : IsFaithfulRepresentation ρ)
    (σ : Representation ℂ G W) [hσ : σ.IsIrreducible] :
    ∃ (m : ℕ) (φ : σ.IntertwiningMap (ρ.tensorPower m)), Function.Injective φ := by
  classical
  cases nonempty_fintype G
  let P : Polynomial ℂ :=
    ∏ h ∈ Finset.univ.erase (1 : G), (Polynomial.X - Polynomial.C (ρ.character h))
  have heval_ne : ∀ g : G, g ≠ 1 → Polynomial.eval (ρ.character g) P = 0 := fun g hg ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩) (by simp)
  have heval_one : Polynomial.eval (ρ.character 1) P ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro h hh
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact (character_ne_character_one_of_faithful hfaith (Finset.mem_erase.mp hh).1).symm
  have hsum_ne : (∑ g : G, Polynomial.eval (ρ.character g) P * σ.character g⁻¹) ≠ 0 := by
    have hcollapse : (∑ g : G, Polynomial.eval (ρ.character g) P * σ.character g⁻¹) =
        Polynomial.eval (ρ.character 1) P * σ.character 1 := by
      rw [Fintype.sum_eq_single (1 : G) fun g hg ↦ by simp [heval_ne g hg], inv_one]
    rw [hcollapse, Representation.char_one σ]
    exact mul_ne_zero heval_one hσ.natCast_finrank_ne_zero
  have hexpand : (∑ g : G, Polynomial.eval (ρ.character g) P * σ.character g⁻¹) =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * (∑ g : G, (ρ.tensorPower m).character g * σ.character g⁻¹) := by
    calc (∑ g : G, Polynomial.eval (ρ.character g) P * σ.character g⁻¹)
        = ∑ g : G, (∑ m ∈ Finset.range (P.natDegree + 1),
            P.coeff m * ρ.character g ^ m) * σ.character g⁻¹ :=
          Finset.sum_congr rfl fun g _ ↦ by rw [Polynomial.eval_eq_sum_range]
      _ = ∑ g : G, ∑ m ∈ Finset.range (P.natDegree + 1),
            P.coeff m * ((ρ.tensorPower m).character g * σ.character g⁻¹) :=
          Finset.sum_congr rfl fun g _ ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Representation.char_tensorPower, mul_assoc]
      _ = ∑ m ∈ Finset.range (P.natDegree + 1),
            P.coeff m * (∑ g : G, (ρ.tensorPower m).character g * σ.character g⁻¹) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexpand] at hsum_ne
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard_ne
  have hfinrank_ne : (Module.finrank ℂ (σ.IntertwiningMap (ρ.tensorPower m)) : ℂ) ≠ 0 := by
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ (ρ.tensorPower m)]
    exact mul_ne_zero (inv_ne_zero hcard_ne) (right_ne_zero_of_mul hm)
  have hfinrank_pos : 0 < Module.finrank ℂ (σ.IntertwiningMap (ρ.tensorPower m)) :=
    Nat.pos_of_ne_zero fun h0 ↦ hfinrank_ne (by simp [h0])
  have _ : Nontrivial (σ.IntertwiningMap (ρ.tensorPower m)) :=
    Module.nontrivial_of_finrank_pos hfinrank_pos
  obtain ⟨φ, hφ⟩ := exists_ne (0 : σ.IntertwiningMap (ρ.tensorPower m))
  exact ⟨m, φ, (Representation.IsIrreducible.injective_or_eq_zero φ).resolve_right hφ⟩

end Papers.arxiv_2501_01136
