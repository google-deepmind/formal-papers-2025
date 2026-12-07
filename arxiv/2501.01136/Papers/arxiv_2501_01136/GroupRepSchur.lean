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
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.KrullSchmidt.Uniqueness

/-!
# Group Representations, Schur's Lemma, and Krull-Schmidt Uniqueness

Formalizes the first three parts of Appendix IV (`Group Representation Theory`,
`files/Appendix.tex:161-215`) of Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas Daniilidis,
and George Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning*, `arXiv:2501.01136v2`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Representations, intertwiners, subrepresentations, irreducibility, complete reducibility, and
  matrix similarity (`files/Appendix.tex:164-199`).
- Schur's Lemma in general and algebraically closed finite-dimensional forms, plus real and
  complex counterexamples (`files/Appendix.tex:200-211`).
- Krull-Schmidt uniqueness for irreducible decompositions (`files/Appendix.tex:213-215`).

## Main declarations

* `Papers.arxiv_2501_01136.exists_noncomm_group_pair`,
  `Papers.arxiv_2501_01136.representationDegree`, `Papers.arxiv_2501_01136.IsRepInvariant`,
  `Papers.arxiv_2501_01136.isIntertwiningMap_iff_equivariant`,
  `Papers.arxiv_2501_01136.isRepInvariant_linearMap_iff_isIntertwiningMap_trivial`,
  `Papers.arxiv_2501_01136.isIrreducible_iff_only_trivial_subrepresentations`,
  `Papers.arxiv_2501_01136.IsCompletelyReducibleRep`,
  `Papers.arxiv_2501_01136.nonempty_equiv_iff_exists_similarity_matrix`.
* `Papers.arxiv_2501_01136.schur_bijective_or_eq_zero`,
  `Papers.arxiv_2501_01136.schur_equiv_or_eq_zero`,
  `Papers.arxiv_2501_01136.schur_intertwiningMap_eq_zero_of_isEmpty_equiv`,
  `Papers.arxiv_2501_01136.schur_equiv_eq_unit_smul`,
  `Papers.arxiv_2501_01136.schur_intertwiningMap_eq_smul_id`,
  `Papers.arxiv_2501_01136.schur_intertwiningMap_eq_smul_id_complex`,
  `Papers.arxiv_2501_01136.realRotationZMod4Rep`,
  `Papers.arxiv_2501_01136.schur_scalar_uniqueness_counterexample_real`,
  `Papers.arxiv_2501_01136.complexSignZMod2Rep`,
  `Papers.arxiv_2501_01136.schur_isomorphic_spaces_nonisomorphic_reps_counterexample`.
* `Papers.arxiv_2501_01136.krull_schmidt_subrepresentations`.
* `Papers.arxiv_2501_01136.isCompletelyReducibleRep_iff_exists_internal_irreducible`,
  `Papers.arxiv_2501_01136.completelyReducible_exists_blockDiag_similarity_matrix`,
  `Papers.arxiv_2501_01136.reducible_not_completelyReducible_counterexample`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`, `files/Appendix.tex:161-215`:
* `files/Appendix.tex:164-199` (including block-diagonalization at `files/Appendix.tex:196`):
  `exists_noncomm_group_pair`, `representationDegree`, `IsRepInvariant`,
  `isIntertwiningMap_iff_equivariant`, `isRepInvariant_linearMap_iff_isIntertwiningMap_trivial`,
  `isIrreducible_iff_only_trivial_subrepresentations`, `IsCompletelyReducibleRep`,
  `nonempty_equiv_iff_exists_similarity_matrix`,
  `isCompletelyReducibleRep_iff_exists_internal_irreducible`,
  `completelyReducible_exists_blockDiag_similarity_matrix`,
  `reducible_not_completelyReducible_counterexample`.
* `files/Appendix.tex:200-211` (Lemma `Shur` and consequences 1--2):
  `schur_bijective_or_eq_zero`, `schur_equiv_or_eq_zero`, `schur_equiv_eq_unit_smul`,
  `schur_intertwiningMap_eq_zero_of_isEmpty_equiv`, `schur_intertwiningMap_eq_smul_id`,
  `schur_intertwiningMap_eq_smul_id_complex`, `schur_scalar_uniqueness_counterexample_real`,
  `schur_isomorphic_spaces_nonisomorphic_reps_counterexample`.
* `files/Appendix.tex:213-215` (Theorem `Krull-Schmidt`): `krull_schmidt_subrepresentations`.

## Formalization notes

* `files/Appendix.tex:196`: the text states that every reducible representation admits an
  invertible matrix $Q$ conjugating $\rho(g)$ to a direct sum of representations
  $Q^{-1}(\bigoplus_i \rho_i(g))Q$; over a field this block-diagonalization and decomposition into
  irreducibles holds under complete reducibility / semisimplicity
  (`isCompletelyReducibleRep_iff_exists_internal_irreducible`,
  `completelyReducible_exists_blockDiag_similarity_matrix`), whereas mere reducibility does not
  imply complete reducibility (`reducible_not_completelyReducible_counterexample` for
  $n \mapsto [[1, n], [0, 1]]$ on $\mathbb{C}^2$).
* `files/Appendix.tex:201`: scalar uniqueness $f_1 = k f_2$ in Schur's Lemma requires the ground
  field to be algebraically closed and finite dimensionality (`schur_equiv_eq_unit_smul`); over
  `ℝ`, `schur_scalar_uniqueness_counterexample_real` gives an irreducible 2D representation of
  `ℤ/4ℤ` with non-collinear equivariant automorphisms.
* `files/Appendix.tex:208`: Consequence 1 writes "If $V, W$ are not isomorphic spaces, then there
  exist no trivial intertwiners", conflating linear isomorphism of underlying spaces with
  equivalence of representations and writing "trivial" for "nontrivial";
  `schur_isomorphic_spaces_nonisomorphic_reps_counterexample` exhibits two non-isomorphic 1D
  complex representations of `ℤ/2ℤ` on the same space `ℂ` with only the zero intertwiner.
-/

public section

open scoped MonoidAlgebra

namespace Papers.arxiv_2501_01136

/-! ### Group Actions, Representations, Subrepresentations & Equivalence -/

/-- Witness that groups need not be commutative: `Equiv.Perm (Fin 3)` has non-commuting swaps. -/
theorem exists_noncomm_group_pair : ∃ g h : Equiv.Perm (Fin 3), g * h ≠ h * g :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩

/-- The degree of a linear representation is the dimension (`Module.finrank`) of its carrier. -/
noncomputable def representationDegree {k G V : Type*} [Ring k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (_ : Representation k G V) : ℕ :=
  let _ := ‹Module.Finite k V›
  Module.finrank k V

/-- Pointwise evaluation of `representationDegree` as `Module.finrank`. -/
theorem representationDegree_apply {k G V : Type*} [Ring k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k G V) :
    representationDegree ρ = Module.finrank k V := by rfl

/-- A map out of a representation space is invariant when constant along linear group orbits. -/
def IsRepInvariant {k G V Y : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) (f : V → Y) : Prop := ∀ (g : G) (v : V), f (ρ g v) = f v

/-- Characterization of `IsRepInvariant` by pointwise preservation along group orbits. -/
theorem isRepInvariant_iff {k G V Y : Type*} [Semiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) (f : V → Y) :
    IsRepInvariant ρ f ↔ ∀ (g : G) (v : V), f (ρ g v) = f v := Iff.rfl

/-- A linear map is an intertwiner (`G`-map) iff it is equivariant for the two actions. -/
theorem isIntertwiningMap_iff_equivariant {k G V W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρV : Representation k G V) (ρW : Representation k G W) (f : V →ₗ[k] W) :
    Representation.IsIntertwiningMap ρV ρW f ↔ ∀ (g : G) (v : V), f (ρV g v) = ρW g (f v) :=
  ⟨fun h ↦ h.isIntertwining, fun h ↦ ⟨h⟩⟩

/-- A linear map is `G`-invariant iff it intertwines with the trivial representation. -/
theorem isRepInvariant_linearMap_iff_isIntertwiningMap_trivial {k G V W : Type*}
    [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρ : Representation k G V) (f : V →ₗ[k] W) :
    IsRepInvariant ρ f ↔ Representation.IsIntertwiningMap ρ (Representation.trivial k G W) f := by
  simp only [IsRepInvariant, isIntertwiningMap_iff_equivariant, Representation.trivial_apply]

/-- A representation over a field is irreducible iff `V` is nontrivial and `⊥, ⊤` are its only
subrepresentations. -/
theorem isIrreducible_iff_only_trivial_subrepresentations {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    ρ.IsIrreducible ↔ Nontrivial V ∧ ∀ W : Subrepresentation ρ, W = ⊥ ∨ W = ⊤ :=
  ⟨fun h ↦ ⟨h.nontrivial, fun W ↦ h.eq_bot_or_eq_top W⟩, fun ⟨_, hsub⟩ ↦ ⟨hsub⟩⟩

/-- A representation is completely reducible when `ρ.asModule` is semisimple over `k[G]`. -/
def IsCompletelyReducibleRep {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) : Prop :=
  IsSemisimpleModule k[G] ρ.asModule

/-- Complete reducibility unfolds to semisimplicity of `ρ.asModule` over `k[G]`. -/
theorem isCompletelyReducibleRep_iff {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    IsCompletelyReducibleRep ρ ↔ IsSemisimpleModule k[G] ρ.asModule := Iff.rfl

/-- Two finite-dimensional representations equipped with `Fin n`-indexed bases are equivalent
(`Nonempty (ρV.Equiv ρW)`) if and only if their representation matrices are conjugate by a single
invertible similarity matrix across all group elements. -/
theorem nonempty_equiv_iff_exists_similarity_matrix {k G V W : Type*} {n : ℕ}
    [CommRing k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρV : Representation k G V) (ρW : Representation k G W)
    (bV : Module.Basis (Fin n) k V) (bW : Module.Basis (Fin n) k W) :
    Nonempty (ρV.Equiv ρW) ↔
      ∃ Q : (Matrix (Fin n) (Fin n) k)ˣ, ∀ g : G,
        LinearMap.toMatrix bV bV (ρV g) =
          Q⁻¹.val * LinearMap.toMatrix bW bW (ρW g) * Q.val := by
  constructor
  · rintro ⟨e⟩
    let qMat : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix bV bW e.toLinearMap
    let qInv : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix bW bV e.symm.toLinearMap
    have hcomp1 : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by ext; simp
    have hcomp2 : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by ext; simp
    have hmul1 : qMat * qInv = 1 := by
      rw [← LinearMap.toMatrix_comp bW bV bW e.toLinearMap e.symm.toLinearMap, hcomp1,
        LinearMap.toMatrix_id]
    have hmul2 : qInv * qMat = 1 := by
      rw [← LinearMap.toMatrix_comp bV bW bV e.symm.toLinearMap e.toLinearMap, hcomp2,
        LinearMap.toMatrix_id]
    refine ⟨⟨qMat, qInv, hmul1, hmul2⟩, fun g ↦ ?_⟩
    have hconj : ρV g = (e.symm.toLinearMap ∘ₗ ρW g) ∘ₗ e.toLinearMap := by
      ext v
      have h : e (ρV g v) = ρW g (e v) :=
        Representation.IntertwiningMap.isIntertwining ρV ρW e.toIntertwiningMap g v
      change ρV g v = e.symm (ρW g (e v))
      rw [← h]; simp
    rw [hconj, LinearMap.toMatrix_comp bV bW bV, LinearMap.toMatrix_comp bW bW bV]; rfl
  · rintro ⟨Q, hQ⟩
    let f : V →ₗ[k] W := Matrix.toLin bV bW Q.val
    let fInv : W →ₗ[k] V := Matrix.toLin bW bV Q⁻¹.val
    have hf1 : fInv ∘ₗ f = LinearMap.id := by
      rw [← Matrix.toLin_mul bV bW bV Q⁻¹.val Q.val, Units.inv_mul, Matrix.toLin_one]
    have hf2 : f ∘ₗ fInv = LinearMap.id := by
      rw [← Matrix.toLin_mul bW bV bW Q.val Q⁻¹.val, Units.mul_inv, Matrix.toLin_one]
    let e : V ≃ₗ[k] W := LinearEquiv.ofLinearMap f fInv hf2 hf1
    refine ⟨Representation.Equiv.mk e fun g ↦ ?_⟩
    apply (LinearMap.toMatrix bV bW).injective
    have he : LinearMap.toMatrix bV bW e.toLinearMap = Q.val := by
      change LinearMap.toMatrix bV bW (Matrix.toLin bV bW Q.val) = Q.val; simp
    rw [LinearMap.toMatrix_comp bV bV bW, LinearMap.toMatrix_comp bV bW bW, he, hQ g,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

/-! ### Schur's Lemma & Counterexamples -/

section SchurGeneral

variable {k G V W : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρV : Representation k G V} {ρW : Representation k G W}

/-- **Schur's Lemma (bijectivity dichotomy)**: over any field and in arbitrary dimension, every
intertwiner between two irreducible representations is either bijective or zero. -/
theorem schur_bijective_or_eq_zero [ρV.IsIrreducible] [ρW.IsIrreducible]
    (f : ρV.IntertwiningMap ρW) : Function.Bijective f ∨ f = 0 :=
  Representation.IsIrreducible.bijective_or_eq_zero f

/-- **Schur's Lemma (isomorphism dichotomy)**: every intertwiner between two irreducible
representations either upgrades to an equivalence of representations or is zero. -/
theorem schur_equiv_or_eq_zero [ρV.IsIrreducible] [ρW.IsIrreducible]
    (f : ρV.IntertwiningMap ρW) : (∃ e : ρV.Equiv ρW, e.toIntertwiningMap = f) ∨ f = 0 := by
  rcases schur_bijective_or_eq_zero f with hf | rfl
  · exact Or.inl ⟨Representation.IntertwiningMap.ofBijective f hf, by ext; rfl⟩
  · exact Or.inr rfl

/-- **Schur's Lemma, Consequence 1**: if two irreducible representations are not isomorphic as
representations (`IsEmpty (ρV.Equiv ρW)`), then every intertwiner between them is zero. -/
theorem schur_intertwiningMap_eq_zero_of_isEmpty_equiv
    [ρV.IsIrreducible] [ρW.IsIrreducible] (hempty : IsEmpty (ρV.Equiv ρW))
    (f : ρV.IntertwiningMap ρW) : f = 0 :=
  Subsingleton.elim f 0

/-- **Schur's Lemma (scalar uniqueness of isomorphisms)**: over an algebraically closed field,
any two `G`-equivariant linear isomorphisms out of a finite-dimensional irreducible
representation differ by a nonzero scalar unit. -/
theorem schur_equiv_eq_unit_smul [IsAlgClosed k] [FiniteDimensional k V] [ρV.IsIrreducible]
    (f₁ f₂ : ρV.Equiv ρW) : ∃ c : kˣ, f₁.toLinearMap = (c : k) • f₂.toLinearMap := by
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_unit_smul_of_intertwines
    (ρ := ρV) (σ := ρW) f₁.toLinearEquiv f₂.toLinearEquiv
    (fun g v ↦ Representation.IntertwiningMap.isIntertwining ρV ρW f₁.toIntertwiningMap g v)
    (fun g v ↦ Representation.IntertwiningMap.isIntertwining ρV ρW f₂.toIntertwiningMap g v)
  exact ⟨c, LinearMap.ext hc⟩

/-- **Schur's Lemma, Consequence 2 (general algebraically closed field)**: every self-intertwiner
of a finite-dimensional irreducible representation over an algebraically closed field is a scalar
multiple of the identity intertwiner. -/
theorem schur_intertwiningMap_eq_smul_id [IsAlgClosed k] [FiniteDimensional k V]
    [ρV.IsIrreducible] (f : ρV.IntertwiningMap ρV) :
    ∃ c : k, f = c • Representation.IntertwiningMap.id ρV := by
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul
    (ρ := ρV) f.toLinearMap (fun g v ↦ Representation.IntertwiningMap.isIntertwining ρV ρV f g v)
  exact ⟨c, by ext v; simpa using hc v⟩

end SchurGeneral

/-- **Schur's Lemma, Consequence 2 over `ℂ`**: every self-intertwiner of a finite-dimensional
irreducible complex representation is a complex scalar multiple of the identity intertwiner. -/
theorem schur_intertwiningMap_eq_smul_id_complex {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} [ρ.IsIrreducible] (f : ρ.IntertwiningMap ρ) :
    ∃ c : ℂ, f = c • Representation.IntertwiningMap.id ρ :=
  schur_intertwiningMap_eq_smul_id f

private def realQuarterTurn : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.2, p.1)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' r p := by ext <;> simp

private theorem realQuarterTurn_pow_four : realQuarterTurn ^ 4 = 1 :=
  LinearMap.ext fun ⟨x, y⟩ ↦ by ext <;> simp [pow_succ, realQuarterTurn]

private theorem realQuarterTurn_pow_mod_four (n : ℕ) :
    realQuarterTurn ^ (n % 4) = realQuarterTurn ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, realQuarterTurn_pow_four, one_pow, one_mul]

/-- The real 2D representation of `Multiplicative (ZMod 4)` acting on `ℝ × ℝ` by quarter-turn
rotations. -/
def realRotationZMod4Rep : Representation ℝ (Multiplicative (ZMod 4)) (ℝ × ℝ) where
  toFun g := realQuarterTurn ^ (Multiplicative.toAdd g).val
  map_one' := by change realQuarterTurn ^ (0 : ZMod 4).val = 1; simp
  map_mul' g h := by
    change realQuarterTurn ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val =
      realQuarterTurn ^ (Multiplicative.toAdd g).val *
        realQuarterTurn ^ (Multiplicative.toAdd h).val
    rw [ZMod.val_add, realQuarterTurn_pow_mod_four, pow_add]

/-- Action of `realRotationZMod4Rep` at the generator `Multiplicative.ofAdd 1`. -/
@[simp]
theorem realRotationZMod4Rep_ofAdd_one (p : ℝ × ℝ) :
    realRotationZMod4Rep (Multiplicative.ofAdd 1) p = (-p.2, p.1) := by
  have hval : (1 : ZMod 4).val = 1 := rfl
  change (realQuarterTurn ^ (1 : ZMod 4).val) p = (-p.2, p.1)
  rw [hval, pow_one]; rfl

/-- Real counterexample to scalar uniqueness in Schur's Lemma when the base field is not
algebraically closed: `realRotationZMod4Rep` is finite-dimensional and irreducible over `ℝ`, yet
admits two `G`-equivariant automorphisms that are not real scalar multiples of one another. -/
theorem schur_scalar_uniqueness_counterexample_real :
    FiniteDimensional ℝ (ℝ × ℝ) ∧
      realRotationZMod4Rep.IsIrreducible ∧
      ∃ f₁ f₂ : realRotationZMod4Rep.Equiv realRotationZMod4Rep,
        ¬ ∃ c : ℝ, f₂.toLinearMap = c • f₁.toLinearMap := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [isIrreducible_iff_only_trivial_subrepresentations]
    refine ⟨inferInstance, fun W ↦ ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · refine Or.inr ?_
      rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
        eq_top_iff]
      obtain ⟨⟨x, y⟩, hxyW, hxy0⟩ : ∃ v ∈ W.toSubmodule, v ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot
          (mt (fun h ↦ Subrepresentation.toSubmodule_injective h) hW)
      have hsq : x ^ 2 + y ^ 2 ≠ 0 := by
        intro h0
        have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact hxy0 (Prod.ext hx hy)
      have hrotW : (-y, x) ∈ W.toSubmodule := by
        simpa [realRotationZMod4Rep_ofAdd_one] using
          W.apply_mem_toSubmodule (Multiplicative.ofAdd 1) hxyW
      rintro ⟨a, b⟩ _
      have hlin : ((a * x + b * y) / (x ^ 2 + y ^ 2)) • (x, y) +
          ((b * x - a * y) / (x ^ 2 + y ^ 2)) • (-y, x) = (a, b) := by
        ext <;> simp <;> field_simp <;> ring
      exact hlin ▸ W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ hxyW)
        (W.toSubmodule.smul_mem _ hrotW)
  · let rotEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      LinearEquiv.ofLinearMap realQuarterTurn (-realQuarterTurn)
        (LinearMap.ext fun ⟨x, y⟩ ↦ by ext <;> simp [realQuarterTurn])
        (LinearMap.ext fun ⟨x, y⟩ ↦ by ext <;> simp [realQuarterTurn])
    let f₂ : realRotationZMod4Rep.Equiv realRotationZMod4Rep :=
      Representation.Equiv.mk rotEquiv fun g ↦ by
        change realQuarterTurn * realQuarterTurn ^ (Multiplicative.toAdd g).val =
          realQuarterTurn ^ (Multiplicative.toAdd g).val * realQuarterTurn
        exact Commute.pow_right (Commute.refl realQuarterTurn) _
    refine ⟨Representation.Equiv.refl realRotationZMod4Rep, f₂, ?_⟩
    rintro ⟨c, hc⟩
    have hsnd : (1 : ℝ) = 0 := by
      simpa [f₂, rotEquiv, realQuarterTurn] using
        congrArg Prod.snd (LinearMap.congr_fun hc (1, 0))
    exact one_ne_zero hsnd

/-- One-dimensional complex sign representation of `Multiplicative (ZMod 2)`. -/
def complexSignZMod2Rep : Representation ℂ (Multiplicative (ZMod 2)) ℂ where
  toFun g := ((-1 : ℂ) ^ (Multiplicative.toAdd g).val) • LinearMap.id
  map_one' := by
    change ((-1 : ℂ) ^ (0 : ZMod 2).val) • LinearMap.id = 1; simp [Module.End.one_eq_id]
  map_mul' g h := by
    change ((-1 : ℂ) ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val) • LinearMap.id =
      (((-1 : ℂ) ^ (Multiplicative.toAdd g).val) • LinearMap.id) *
        (((-1 : ℂ) ^ (Multiplicative.toAdd h).val) • LinearMap.id)
    have hmod : ∀ n : ℕ, (-1 : ℂ) ^ (n % 2) = (-1 : ℂ) ^ n := fun n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n 2]
      rw [pow_add, pow_mul]; norm_num
    refine LinearMap.ext fun z ↦ ?_
    simp only [ZMod.val_add, hmod, pow_add, LinearMap.smul_apply, LinearMap.id_apply,
      mul_apply_eq_comp, smul_eq_mul]
    ring

/-- Evaluation of `complexSignZMod2Rep` at `Multiplicative.ofAdd 1`. -/
@[simp]
theorem complexSignZMod2Rep_ofAdd_one (z : ℂ) :
    complexSignZMod2Rep (Multiplicative.ofAdd 1) z = -z := by
  have hval : (1 : ZMod 2).val = 1 := rfl
  change (((-1 : ℂ) ^ (1 : ZMod 2).val) • LinearMap.id) z = -z
  simp [hval]

/-- Complex counterexample clarifying Schur's Lemma Consequence 1: the trivial and sign
representations of `Multiplicative (ZMod 2)` on `ℂ` are both irreducible and have linearly
isomorphic underlying vector spaces (`ℂ ≃ₗ[ℂ] ℂ`), yet they are non-isomorphic as
representations and every intertwiner between them is zero. -/
theorem schur_isomorphic_spaces_nonisomorphic_reps_counterexample :
    (Representation.trivial ℂ (Multiplicative (ZMod 2)) ℂ).IsIrreducible ∧
      complexSignZMod2Rep.IsIrreducible ∧
      Nonempty (ℂ ≃ₗ[ℂ] ℂ) ∧
      IsEmpty ((Representation.trivial ℂ (Multiplicative (ZMod 2)) ℂ).Equiv complexSignZMod2Rep) ∧
      ∀ f : (Representation.trivial ℂ (Multiplicative (ZMod 2)) ℂ).IntertwiningMap
        complexSignZMod2Rep, f = 0 := by
  let ρ₁ := Representation.trivial ℂ (Multiplicative (ZMod 2)) ℂ
  have hirr1 : ρ₁.IsIrreducible := inferInstance
  have hirr2 : complexSignZMod2Rep.IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one complexSignZMod2Rep (Module.finrank_self ℂ)
  have hempty : IsEmpty (ρ₁.Equiv complexSignZMod2Rep) := by
    refine ⟨fun e ↦ ?_⟩
    have h := Representation.IntertwiningMap.isIntertwining ρ₁ complexSignZMod2Rep
      e.toIntertwiningMap (Multiplicative.ofAdd 1) (1 : ℂ)
    simp only [ρ₁, Representation.trivial_apply, complexSignZMod2Rep_ofAdd_one,
      Representation.Equiv.coe_toIntertwiningMap] at h
    have h2 : (2 : ℂ) * e 1 = 0 := by linear_combination h
    have he1 : e 1 = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact one_ne_zero (e.injective (by simp [he1]))
  exact ⟨hirr1, hirr2, ⟨LinearEquiv.refl ℂ ℂ⟩, hempty,
    fun f ↦ schur_intertwiningMap_eq_zero_of_isEmpty_equiv hempty f⟩

/-! ### Krull-Schmidt Uniqueness Theorem -/

section KrullSchmidt

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

private theorem toSubmodule_ofSubmodule'_iSup {α : Sort*} {ρ : Representation k G V}
    (F : α → Submodule k[G] ρ.asModule) :
    (Subrepresentation.ofSubmodule' (⨆ a, F a)).toSubmodule =
      ⨆ a, (Subrepresentation.ofSubmodule' (F a)).toSubmodule := by
  let oIso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have hmono : Monotone (fun N : Submodule k[G] ρ.asModule ↦ (oIso.symm N).toSubmodule) :=
    fun _ _ h ↦ Subrepresentation.toSubmodule_le_toSubmodule.mpr (oIso.symm.monotone h)
  refine le_antisymm ?_ (iSup_le fun a ↦ hmono (le_iSup F a))
  have hle_comap : ∀ g : G, (⨆ a, (Subrepresentation.ofSubmodule' (F a)).toSubmodule) ≤
      Submodule.comap (ρ g) (⨆ a, (Subrepresentation.ofSubmodule' (F a)).toSubmodule) :=
    fun g ↦ iSup_le fun a ↦ fun _ hw ↦ Submodule.mem_comap.mpr
      (le_iSup (fun b ↦ (Subrepresentation.ofSubmodule' (F b)).toSubmodule) a
        ((Subrepresentation.ofSubmodule' (F a)).apply_mem_toSubmodule g hw))
  let Wsup : Subrepresentation ρ :=
    { toSubmodule := ⨆ a, (Subrepresentation.ofSubmodule' (F a)).toSubmodule
      apply_mem_toSubmodule := fun g _ hv ↦ Submodule.mem_comap.mp (hle_comap g hv) }
  have hle : (⨆ a, F a) ≤ oIso Wsup := iSup_le fun a ↦ by
    have ha : oIso.symm (F a) ≤ Wsup :=
      Subrepresentation.toSubmodule_le_toSubmodule.mp
        (le_iSup (fun b ↦ (Subrepresentation.ofSubmodule' (F b)).toSubmodule) a)
    simpa using oIso.monotone ha
  have hres : (oIso.symm (⨆ a, F a)).toSubmodule ≤ (oIso.symm (oIso Wsup)).toSubmodule :=
    Subrepresentation.toSubmodule_le_toSubmodule.mpr (oIso.symm.monotone hle)
  rw [oIso.symm_apply_apply] at hres
  exact hres

private noncomputable def asModuleSubmoduleOrderEmbedding (ρ : Representation k G V) :
    Submodule k[G] ρ.asModule ↪o Submodule k V :=
  (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm.toOrderEmbedding.trans
    (OrderEmbedding.ofMapLEIff Subrepresentation.toSubmodule
      fun _ _ ↦ Subrepresentation.toSubmodule_le_toSubmodule)

private theorem isNoetherian_asModule_of_finiteDimensional [FiniteDimensional k V]
    (ρ : Representation k G V) : IsNoetherian k[G] ρ.asModule :=
  isNoetherian_iff.mpr (OrderEmbedding.wellFounded (asModuleSubmoduleOrderEmbedding ρ).dual
    (isNoetherian_iff.mp inferInstance))

private theorem isArtinian_asModule_of_finiteDimensional [FiniteDimensional k V]
    (ρ : Representation k G V) : IsArtinian k[G] ρ.asModule := by
  have hwfV : WellFounded (· < · : Submodule k V → Submodule k V → Prop) :=
    Subrelation.wf (fun {_ _} h ↦ Submodule.finrank_lt_finrank_of_lt h)
      (InvImage.wf (fun W : Submodule k V ↦ Module.finrank k W) Nat.lt_wfRel.wf)
  exact OrderEmbedding.wellFounded (asModuleSubmoduleOrderEmbedding ρ) hwfV

private theorem iSupIndep_asSubmodule_of_toSubmodule {ι : Type*} {ρ : Representation k G V}
    {P : ι → Subrepresentation ρ} (hP : iSupIndep (fun i ↦ (P i).toSubmodule)) :
    iSupIndep (fun i ↦ (P i).asSubmodule) := by
  let oIso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  rw [iSupIndep_def] at hP ⊢
  intro i; rw [disjoint_iff]
  apply Subrepresentation.toSubmodule_injective.comp oIso.symm.injective
  change (Subrepresentation.ofSubmodule'
      ((P i).asSubmodule ⊓ ⨆ (j) (_ : j ≠ i), (P j).asSubmodule)).toSubmodule =
    (oIso.symm ⊥).toSubmodule
  rw [map_bot, Subrepresentation.toSubmodule_bot, ← disjoint_iff.mp (hP i)]
  change (oIso.symm ((P i).asSubmodule ⊓ _)).toSubmodule = _
  rw [map_inf, Subrepresentation.toSubmodule_inf]
  refine congrArg₂ (· ⊓ ·)
    (congrArg Subrepresentation.toSubmodule (oIso.symm_apply_apply (P i))) ?_
  change (Subrepresentation.ofSubmodule'
    (⨆ j, ⨆ (_ : j ≠ i), (P j).asSubmodule)).toSubmodule = _
  rw [toSubmodule_ofSubmodule'_iSup]
  exact iSup_congr fun j ↦ (toSubmodule_ofSubmodule'_iSup _).trans
    (iSup_congr fun _ ↦ congrArg Subrepresentation.toSubmodule (oIso.symm_apply_apply (P j)))

private theorem iSup_asSubmodule_eq_top_of_toSubmodule {ι : Type*} {ρ : Representation k G V}
    {P : ι → Subrepresentation ρ} (hPt : (⨆ i, (P i).toSubmodule) = ⊤) :
    (⨆ i, (P i).asSubmodule) = ⊤ := by
  let oIso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  apply Subrepresentation.toSubmodule_injective.comp oIso.symm.injective
  change (Subrepresentation.ofSubmodule' (⨆ i, (P i).asSubmodule)).toSubmodule =
    (oIso.symm ⊤).toSubmodule
  rw [toSubmodule_ofSubmodule'_iSup, map_top, Subrepresentation.toSubmodule_top, ← hPt]
  exact iSup_congr fun i ↦ congrArg Subrepresentation.toSubmodule (oIso.symm_apply_apply (P i))

private theorem isIndecomposable_asSubmodule_of_isIrreducible {ρ : Representation k G V}
    {W : Subrepresentation ρ} (hW : W.toRepresentation.IsIrreducible) :
    TauCeti.IsIndecomposableModule k[G] W.asSubmodule := by
  have _ : IsSimpleModule k[G] W.toRepresentation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hW
  exact TauCeti.IsSimpleModule.isIndecomposableModule.of_linearEquiv W.asModuleEquivAsSubmodule

/-- **Krull-Schmidt Theorem for Group Representations**: any two internal direct-sum
decompositions of a finite-dimensional representation into irreducible subrepresentations have
bijective index sets with pairwise equivalent summands. -/
theorem krull_schmidt_subrepresentations {ι κ : Type*} [FiniteDimensional k V]
    {ρ : Representation k G V} {P : ι → Subrepresentation ρ} {Q : κ → Subrepresentation ρ}
    (hP : iSupIndep (fun i ↦ (P i).toSubmodule)) (hPt : (⨆ i, (P i).toSubmodule) = ⊤)
    (hPirr : ∀ i, (P i).toRepresentation.IsIrreducible)
    (hQ : iSupIndep (fun j ↦ (Q j).toSubmodule)) (hQt : (⨆ j, (Q j).toSubmodule) = ⊤)
    (hQirr : ∀ j, (Q j).toRepresentation.IsIrreducible) :
    ∃ e : ι ≃ κ, ∀ i, Nonempty ((P i).toRepresentation.Equiv (Q (e i)).toRepresentation) := by
  have _ : IsNoetherian k[G] ρ.asModule := isNoetherian_asModule_of_finiteDimensional ρ
  have _ : IsArtinian k[G] ρ.asModule := isArtinian_asModule_of_finiteDimensional ρ
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_linearEquiv_of_iSupIndep
    (iSupIndep_asSubmodule_of_toSubmodule hP) (iSup_asSubmodule_eq_top_of_toSubmodule hPt)
    (fun i ↦ isIndecomposable_asSubmodule_of_isIrreducible (hPirr i))
    (iSupIndep_asSubmodule_of_toSubmodule hQ) (iSup_asSubmodule_eq_top_of_toSubmodule hQt)
    (fun j ↦ isIndecomposable_asSubmodule_of_isIrreducible (hQirr j))
  refine ⟨e, fun i ↦ ?_⟩
  obtain ⟨φ⟩ := he i
  exact ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
    ((P i).asModuleEquivAsSubmodule.trans (φ.trans (Q (e i)).asModuleEquivAsSubmodule.symm))⟩

end KrullSchmidt

/-! ### Complete Reducibility, Block-Diagonalization & Reducible Counterexample -/

section CompleteReducibility

private theorem iSupIndep_fin_cons {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {n : ℕ} {A : Submodule k V} {f : Fin n → Submodule k V}
    (hdisj : Disjoint A (⨆ i, f i)) (hindep : iSupIndep f) :
    iSupIndep (Fin.cons A f) := by
  intro m
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨i, rfl⟩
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

private theorem iSup_fin_succ_submodule {k V : Type*} [Semiring k] [AddCommMonoid V]
    [Module k V] {n : ℕ} (f : Fin (n + 1) → Submodule k V) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ := by
  refine le_antisymm (iSup_le fun i ↦ ?_)
    (sup_le (le_iSup f 0) (iSup_le fun i ↦ le_iSup f i.succ))
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup (fun j : Fin n ↦ f j.succ) j)

private theorem exists_atom_family_of_complemented {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ComplementedLattice (Subrepresentation ρ)] :
    ∀ (m : ℕ) (σ : Subrepresentation ρ),
      Module.finrank k σ.toSubmodule ≤ m →
      ∃ (n : ℕ) (U : Fin n → Subrepresentation ρ),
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
      obtain ⟨K, hcompl⟩ := exists_isCompl τ
      let ω : Subrepresentation ρ := K ⊓ σ
      have hdisjK : Disjoint τ.toSubmodule K.toSubmodule :=
        (Subrepresentation.isCompl_toSubmodule.mpr hcompl).disjoint
      have hsupK : τ.toSubmodule ⊔ K.toSubmodule = ⊤ :=
        (Subrepresentation.isCompl_toSubmodule.mpr hcompl).sup_eq_top
      have hsup : τ.toSubmodule ⊔ ω.toSubmodule = σ.toSubmodule := by
        refine le_antisymm (sup_le (Subrepresentation.toSubmodule_le_toSubmodule.mpr hτσ)
          inf_le_right) fun x hx ↦ ?_
        obtain ⟨t, ht, k', hk', htk_eq⟩ := Submodule.mem_sup.mp
          (by rw [hsupK]; exact Submodule.mem_top (x := x))
        have hkσ : k' ∈ σ.toSubmodule := by
          have htk : k' = x - t := by rw [← htk_eq]; abel
          rw [htk]
          exact σ.toSubmodule.sub_mem hx (Subrepresentation.toSubmodule_le_toSubmodule.mpr hτσ ht)
        exact htk_eq ▸ Submodule.add_mem_sup ht (show k' ∈ ω.toSubmodule from ⟨hk', hkσ⟩)
      have hω_lt : ω.toSubmodule < σ.toSubmodule := by
        refine lt_of_le_of_ne inf_le_right fun heq ↦ ?_
        refine hτ.1 (Subrepresentation.toSubmodule_injective ?_)
        rw [Subrepresentation.toSubmodule_bot, ← le_bot_iff]
        exact (le_inf le_rfl ((Subrepresentation.toSubmodule_le_toSubmodule.mpr hτσ).trans
          (heq.symm.trans_le inf_le_left))).trans hdisjK.le_bot
      have hω_le : Module.finrank k ω.toSubmodule ≤ m := by
        have := Submodule.finrank_lt_finrank_of_lt hω_lt
        omega
      obtain ⟨n, U, hatom, hindep, hiSup⟩ := ih ω hω_le
      refine ⟨n + 1,
        Fin.cons (α := fun _ : Fin (n + 1) ↦ Subrepresentation ρ) τ U,
        fun a ↦ ?_, ?_, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · rw [Fin.cons_zero]; exact hτ
        · rw [Fin.cons_succ]; exact hatom j
      · have hdisj_sup : Disjoint τ.toSubmodule (⨆ a, (U a).toSubmodule) :=
          hdisjK.mono_right (hiSup ▸ inf_le_left)
        have hcons : (fun a ↦
            (Fin.cons (α := fun _ : Fin (n + 1) ↦ Subrepresentation ρ)
              τ U a).toSubmodule) =
            Fin.cons τ.toSubmodule fun a ↦ (U a).toSubmodule := funext fun a ↦ by
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩ <;> rfl
        rw [hcons]
        exact iSupIndep_fin_cons hdisj_sup hindep
      · rw [iSup_fin_succ_submodule]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hiSup, hsup]

/-- Over a field, a finite-dimensional representation is completely reducible if and only if it
decomposes as an internal direct sum of finitely many irreducible subrepresentations. -/
theorem isCompletelyReducibleRep_iff_exists_internal_irreducible
    {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    IsCompletelyReducibleRep ρ ↔
      ∃ (n : ℕ) (U : Fin n → Subrepresentation ρ),
        (∀ i, (U i).toRepresentation.IsIrreducible) ∧
        DirectSum.IsInternal (fun i ↦ (U i).toSubmodule) := by
  constructor
  · intro hcr
    have _ : ComplementedLattice (Subrepresentation ρ) :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
        ((isCompletelyReducibleRep_iff ρ).mp hcr)
    obtain ⟨n, U, hatom, hindep, hiSup⟩ :=
      exists_atom_family_of_complemented ρ (Module.finrank k V) ⊤
        (by rw [Subrepresentation.toSubmodule_top, finrank_top])
    exact ⟨n, U, fun a ↦ Representation.isIrreducible_toRepresentation_of_isAtom (hatom a),
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep
        (hiSup.trans Subrepresentation.toSubmodule_top)⟩
  · rintro ⟨n, U, hirr, hint⟩
    have hss_i : ∀ i : Fin n, IsSemisimpleModule k[G] (U i).asSubmodule := fun i ↦ by
      have : IsSimpleModule k[G] (U i).asSubmodule :=
        ((U i).asModuleEquivAsSubmodule.isSimpleModule_iff).mp
          ((Representation.irreducible_iff_isSimpleModule_asModule _).mp (hirr i))
      exact inferInstance
    exact (isCompletelyReducibleRep_iff ρ).mpr
      (isSemisimpleModule_of_isSemisimpleModule_submodule' hss_i
        (iSup_asSubmodule_eq_top_of_toSubmodule hint.submodule_iSup_eq_top))

/-- **Block-diagonalization of completely reducible representations**: if `ρ` is a
finite-dimensional completely reducible representation over a field `k`, then relative to any finite
basis `bV` of `V`, the matrices `LinearMap.toMatrix bV bV (ρ g)` are simultaneously conjugate to a
block-diagonal matrix whose diagonal blocks represent irreducible subrepresentations `U i`. -/
theorem completelyReducible_exists_blockDiag_similarity_matrix
    {k G V : Type*} {m : ℕ} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : Representation k G V} (hcr : IsCompletelyReducibleRep ρ)
    (bV : Module.Basis (Fin m) k V) :
    ∃ (n : ℕ) (U : Fin n → Subrepresentation ρ)
      (bU : ∀ i, Module.Basis (Fin (Module.finrank k (U i).toSubmodule)) k (U i).toSubmodule)
      (eIdx : (Σ i, Fin (Module.finrank k (U i).toSubmodule)) ≃ Fin m)
      (Q : (Matrix (Fin m) (Fin m) k)ˣ),
      (∀ i, (U i).toRepresentation.IsIrreducible) ∧
      DirectSum.IsInternal (fun i ↦ (U i).toSubmodule) ∧
      ∀ g : G, LinearMap.toMatrix bV bV (ρ g) =
        Q⁻¹.val * Matrix.reindex eIdx eIdx
          (Matrix.blockDiagonal' fun i ↦
            LinearMap.toMatrix (bU i) (bU i) ((U i).toRepresentation g)) * Q.val := by
  obtain ⟨n, U, hirr, hint⟩ :=
    (isCompletelyReducibleRep_iff_exists_internal_irreducible ρ).mp hcr
  let bU : ∀ i : Fin n, Module.Basis (Fin (Module.finrank k (U i).toSubmodule)) k
      (U i).toSubmodule := fun i ↦ Module.finBasis k (U i).toSubmodule
  let eSum : (∀ i : Fin n, (U i).toSubmodule) ≃ₗ[k] V :=
    (DirectSum.linearEquivFunOnFintype k (Fin n) fun i ↦ (U i).toSubmodule).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ (U i).toSubmodule) hint)
  have heSum_single : ∀ (i : Fin n) (x : (U i).toSubmodule),
      eSum (Pi.single i x) = (x : V) := fun i x ↦ by
    change (DirectSum.coeLinearMap fun j ↦ (U j).toSubmodule)
      ((DirectSum.linearEquivFunOnFintype k (Fin n)
        fun j ↦ (U j).toSubmodule).symm (Pi.single i x)) = (x : V)
    rw [DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.lof_eq_of,
      DirectSum.coeLinearMap_of]
  let bSigma : Module.Basis (Σ i : Fin n, Fin (Module.finrank k (U i).toSubmodule)) k V :=
    (Pi.basis bU).map eSum
  let eIdx : (Σ i : Fin n, Fin (Module.finrank k (U i).toSubmodule)) ≃ Fin m :=
    bSigma.indexEquiv bV
  let bDiag : Module.Basis (Fin m) k V := bSigma.reindex eIdx
  have hMat : ∀ g : G, LinearMap.toMatrix bDiag bDiag (ρ g) =
      Matrix.reindex eIdx eIdx (Matrix.blockDiagonal' fun i ↦
        LinearMap.toMatrix (bU i) (bU i) ((U i).toRepresentation g)) := by
    intro g
    ext a b
    obtain ⟨⟨i₁, j₁⟩, hs₁⟩ : ∃ s, eIdx.symm a = s := ⟨_, rfl⟩
    obtain ⟨⟨i₂, j₂⟩, hs₂⟩ : ∃ s, eIdx.symm b = s := ⟨_, rfl⟩
    dsimp only [bDiag]
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, hs₁, hs₂]
    have hb : bSigma ⟨i₂, j₂⟩ = ((bU i₂ j₂ : (U i₂).toSubmodule) : V) := by
      dsimp only [bSigma]
      rw [Module.Basis.map_apply, Pi.basis_apply]
      exact heSum_single i₂ (bU i₂ j₂)
    have hact : ρ g ((bU i₂ j₂ : (U i₂).toSubmodule) : V) =
        eSum (Pi.single i₂ ((U i₂).toRepresentation g (bU i₂ j₂))) :=
      (heSum_single i₂ ((U i₂).toRepresentation g (bU i₂ j₂))).symm
    have hrepr : bSigma.repr
        (eSum (Pi.single i₂ ((U i₂).toRepresentation g (bU i₂ j₂)))) ⟨i₁, j₁⟩ =
        (bU i₁).repr (Pi.single (M := fun i : Fin n ↦ (U i).toSubmodule) i₂
          ((U i₂).toRepresentation g (bU i₂ j₂)) i₁) j₁ := by
      change (Pi.basis bU).repr
        (eSum.symm (eSum (Pi.single i₂ ((U i₂).toRepresentation g (bU i₂ j₂))))) ⟨i₁, j₁⟩ = _
      rw [LinearEquiv.symm_apply_apply, Pi.basis_repr]
    rw [hb, hact, hrepr]
    rcases eq_or_ne i₁ i₂ with rfl | hne
    · rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq, LinearMap.toMatrix_apply]
    · rw [Pi.single_eq_of_ne hne, map_zero, Finsupp.zero_apply,
        Matrix.blockDiagonal'_apply_ne _ _ _ hne]
  obtain ⟨Q, hQ⟩ :=
    (nonempty_equiv_iff_exists_similarity_matrix ρ ρ bV bDiag).mp ⟨Representation.Equiv.refl ρ⟩
  refine ⟨n, U, bU, eIdx, Q, hirr, hint, fun g ↦ ?_⟩
  rw [hQ g, hMat g]

private def shearZRep : Representation ℂ (Multiplicative ℤ) (ℂ × ℂ) where
  toFun g :=
    { toFun := fun p ↦ (p.1 + ((Multiplicative.toAdd g : ℤ) : ℂ) * p.2, p.2)
      map_add' := fun p q ↦ Prod.ext (by simp; ring) rfl
      map_smul' := fun c p ↦ Prod.ext (by simp; ring) rfl }
  map_one' := LinearMap.ext fun p ↦ Prod.ext (by simp) rfl
  map_mul' g h := LinearMap.ext fun p ↦ Prod.ext (by simp; ring) rfl

private theorem shearZRep_apply (g : Multiplicative ℤ) (p : ℂ × ℂ) :
    shearZRep g p = (p.1 + ((Multiplicative.toAdd g : ℤ) : ℂ) * p.2, p.2) := rfl

/-- Counterexample showing that reducibility does not imply complete reducibility:
`n ↦ [[1, n], [0, 1]]` defines a finite-dimensional complex representation of `ℤ` admitting a
proper nontrivial subrepresentation `W` (`W ≠ ⊥ ∧ W ≠ ⊤`) that is not completely reducible. -/
theorem reducible_not_completelyReducible_counterexample :
    ∃ ρ : Representation ℂ (Multiplicative ℤ) (ℂ × ℂ),
      FiniteDimensional ℂ (ℂ × ℂ) ∧
      (∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤) ∧
      ¬ IsCompletelyReducibleRep ρ := by
  let W : Subrepresentation shearZRep :=
    { toSubmodule := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
      apply_mem_toSubmodule := fun g p hp ↦ by
        simp only [shearZRep_apply, LinearMap.mem_ker, LinearMap.snd_apply] at hp ⊢
        exact hp }
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hmem : ((1 : ℂ), (0 : ℂ)) ∈ W.toSubmodule := by
      simp only [W, LinearMap.mem_ker, LinearMap.snd_apply]
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hmem : ((0 : ℂ), (1 : ℂ)) ∈ W.toSubmodule := by
      rw [htop, Subrepresentation.toSubmodule_top]; trivial
    simp only [W, LinearMap.mem_ker, LinearMap.snd_apply] at hmem
    exact one_ne_zero hmem
  refine ⟨shearZRep, inferInstance, ⟨W, hW_ne_bot, hW_ne_top⟩, fun hcr ↦ ?_⟩
  have hss : shearZRep.IsSemisimpleRepresentation :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
      ((isCompletelyReducibleRep_iff _).mp hcr)
  obtain ⟨U, hcompl⟩ := hss.exists_isCompl W
  have hcompl_sub := Subrepresentation.isCompl_toSubmodule.mpr hcompl
  obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp (by
    rw [hcompl_sub.sup_eq_top]; exact Submodule.mem_top (x := ((0 : ℂ), (1 : ℂ))))
  have hu2 : u.2 = 1 := by simpa [show w.2 = 0 from hw] using congrArg Prod.snd hwu
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hdiff := U.toSubmodule.sub_mem (U.apply_mem_toSubmodule g₁ hu) hu
  rw [show shearZRep g₁ u - u = ((1 : ℂ), (0 : ℂ)) by
    ext <;> simp [shearZRep_apply, g₁, hu2]] at hdiff
  have he1_bot : ((1 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := by
    rw [← hcompl_sub.inf_eq_bot]
    exact ⟨by simp [W], hdiff⟩
  rw [Submodule.mem_bot] at he1_bot
  exact one_ne_zero (congrArg Prod.fst he1_bot)

end CompleteReducibility

end Papers.arxiv_2501_01136
