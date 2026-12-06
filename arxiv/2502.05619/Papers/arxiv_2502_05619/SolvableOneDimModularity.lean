module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Pilar Páez-Guillán, Andrés
   Pérez-Rodríguez, "On the subalgebra lattice of solvable evolution algebras",
   arXiv:2502.05619, https://arxiv.org/abs/2502.05619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import Papers.arxiv_2502_05619.Families
public import Papers.arxiv_2502_05619.MaxIndexSolvable
public import Papers.arxiv_2502_05619.NilpotentMaxIndex
public import Papers.arxiv_2502_05619.SupersolvableClassification

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modularity and Distributivity of Solvable Evolution Algebras

Formalization of the first half of Section 6 (`\label{solvablecase}`, lines 691–789) of Ladra,
Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras*
(`arXiv:2502.05619`):

- **Lemma 6.1**: `solvable_finrank_derivedSeries_one_modularity_tfae` —
  characterization of distributivity and modularity for solvable non-nilpotent evolution algebras
  with one-dimensional derived subalgebra (`dim A = 2` and `A ≃ₙₐ[K] E₂(1, -1)`).
- **Corollary 6.2**:
  `not_isModularLattice_pi_solvable_finrank_derivedSeries_one` — non-modularity of direct products
  of `r ≥ 2` solvable non-nilpotent evolution algebras with one-dimensional derived subalgebras.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

private theorem derivedSeries_antitone_local {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {m k : ℕ} (hmk : m ≤ k) :
    derivedSeries K A k ≤ derivedSeries K A m := by
  have hstep : ∀ d : ℕ, derivedSeries K A (d + 1) ≤ derivedSeries K A d := fun d ↦ by
    induction d with
    | zero => simp [derivedSeries_succ, derivedSeries_zero]
    | succ d ih =>
      rw [derivedSeries_succ (R := K) (A := A) (d + 1), derivedSeries_succ (R := K) (A := A) d]
      exact mulSubmodule_mono ih ih
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction r with
  | zero => exact le_rfl
  | succ r ihr => exact le_trans (hstep _) (ihr (by omega))

/-! ### 1. Lattice transfer helpers and `Lemma 6.1` -/

section Lemma61

/-- Order isomorphism between subalgebra lattices induced by a non-unital algebra isomorphism. -/
def subalgebraOrderIsoOfAlgEquiv {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocSemiring B] [Module R B]
    (e : A ≃ₙₐ[R] B) : NonUnitalSubalgebra R A ≃o NonUnitalSubalgebra R B where
  toFun U := U.map e.toNonUnitalAlgHom
  invFun V := V.map e.symm.toNonUnitalAlgHom
  left_inv U := by
    ext x
    simp only [NonUnitalSubalgebra.mem_map, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom]
    exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ by
      have : x = z := by rw [← hyx, ← hzy, e.symm_apply_apply]
      rwa [this], fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv V := by
    ext y
    simp only [NonUnitalSubalgebra.mem_map, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom]
    exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by
      have : y = z := by rw [← hxy, ← hzx, e.apply_symm_apply]
      rwa [this], fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  map_rel_iff' {U₁ U₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h y ⟨x, hx, hxy⟩ ↦ ⟨x, h hx, hxy⟩⟩
    obtain ⟨z, hz, hzx⟩ := h ⟨x, hx, rfl⟩
    rwa [← e.injective hzx]

theorem isModularLattice_of_orderIso {α β : Type*} [Lattice α] [Lattice β]
    (e : α ≃o β) [IsModularLattice β] : IsModularLattice α :=
  ⟨fun {x y z} hxz ↦ by
    rw [← e.le_iff_le, map_sup, map_inf, map_sup, e.map_inf]
    exact sup_inf_le_assoc_of_le (e y) (e.monotone hxz)⟩

theorem isModularLattice_Iic {α : Type*} [Lattice α] [IsModularLattice α] (a : α) :
    IsModularLattice (Set.Iic a) :=
  ⟨fun {_ y _} hxz ↦ sup_inf_le_assoc_of_le (y : α) hxz⟩

theorem isModularLattice_subalgebra_of_nonUnitalAlgHom_injective {R A B : Type*}
    [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalNonAssocSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (f : A →ₙₐ[R] B) (hf : Function.Injective f)
    [IsModularLattice (NonUnitalSubalgebra R B)] :
    IsModularLattice (NonUnitalSubalgebra R A) := by
  let S : NonUnitalSubalgebra R B :=
    { carrier := Set.range f
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul f x y⟩
      zero_mem' := ⟨0, map_zero f⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add f x y⟩
      smul_mem' := by rintro r _ ⟨x, rfl⟩; exact ⟨r • x, map_smul f r x⟩ }
  let e : NonUnitalSubalgebra R A ≃o Set.Iic S :=
    { toFun := fun U ↦ ⟨U.map f, fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
      invFun := fun V ↦ V.1.comap f
      left_inv := fun U ↦ by
        ext x; simp only [NonUnitalSubalgebra.mem_comap, NonUnitalSubalgebra.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hf hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      right_inv := fun V ↦ Subtype.ext <| by
        ext y; simp only [NonUnitalSubalgebra.mem_map, NonUnitalSubalgebra.mem_comap]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ by
          rcases V.2 hy with ⟨x, rfl⟩; exact ⟨x, hy, rfl⟩⟩
      map_rel_iff' := fun {U₁ U₂} ↦ by
        refine ⟨fun h x hx ↦ ?_, fun h _ ⟨x, hx, hxy⟩ ↦ ⟨x, h hx, hxy⟩⟩
        obtain ⟨z, hz, hzx⟩ := h ⟨x, hx, rfl⟩
        rwa [← hf hzx] }
  have : IsModularLattice (Set.Iic S) := isModularLattice_Iic S
  exact isModularLattice_of_orderIso e

private theorem isSolvable_of_nonUnitalAlgHom_injective {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocSemiring B] [Module R B]
    (f : A →ₙₐ[R] B) (hf : Function.Injective f) (hsolv : IsSolvable R B) :
    IsSolvable R A := by
  have hmap : ∀ k : ℕ, (derivedSeries R A k).map (f : A →ₗ[R] B) ≤ derivedSeries R B k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [derivedSeries_succ, derivedSeries_succ, Submodule.map_le_iff_le_comap,
        mulSubmodule_le_iff]
      intro x hx y hy
      rw [Submodule.mem_comap]
      change f (x * y) ∈ mulSubmodule R (derivedSeries R B k) (derivedSeries R B k)
      rw [map_mul]
      exact mul_mem_mulSubmodule (ih (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
        (ih (Submodule.mem_map.mpr ⟨y, hy, rfl⟩))
  obtain ⟨k, hk⟩ := hsolv
  refine ⟨k, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hm := hmap k (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [hk, Submodule.mem_bot] at hm
  exact (Submodule.mem_bot R).mpr (hf (hm.trans (map_zero f).symm))

private theorem exists_generator_mul_self_eq_zero_of_finrank_eq_one_local
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hsolv : IsSolvable K A) {U : NonUnitalSubalgebra K A} (hU : Module.finrank K ↥U = 1) :
    ∃ v : A, v ≠ 0 ∧ v * v = 0 ∧ U.toSubmodule = Submodule.span K {v} := by
  obtain ⟨u, hu0⟩ : ∃ u : U, u ≠ 0 := by
    by_contra h0; push Not at h0
    have : Subsingleton U := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    have := Module.finrank_zero_of_subsingleton (R := K) (M := U); omega
  have hu_ne : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have : FiniteDimensional K ↥U :=
    FiniteDimensional.of_injective U.toSubmodule.subtype Subtype.val_injective
  have hsp_top : Submodule.span K ({u} : Set U) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, hU])
  have hspan_eq : Submodule.span K {u.1} = U.toSubmodule := by
    apply le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u.2))
    intro x hx
    have hx' : (⟨x, hx⟩ : U) ∈ Submodule.span K ({u} : Set U) := hsp_top ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hx' with ⟨a, ha⟩
    exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
  have hmul_in : u.1 * u.1 ∈ U.toSubmodule := U.mul_mem u.2 u.2
  rcases Submodule.mem_span_singleton.mp (hspan_eq ▸ hmul_in) with ⟨c, hc⟩
  have hc0 : c = 0 := by
    by_contra hc_ne
    refine not_isSolvable_of_isNonzeroIdempotent (R := K) (u := c⁻¹ • u.1)
      ⟨smul_ne_zero (inv_ne_zero hc_ne) hu_ne, ?_⟩ hsolv
    rw [smul_mul_assoc, mul_smul_comm, ← hc, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
  exact ⟨u.1, hu_ne, by rw [← hc, hc0, zero_smul], hspan_eq.symm⟩

private theorem maxIndexTwoDim_basis_mul {K : Type*} [Field K] :
    let e₀ := stdBasis (maxIndexTwoDimMatrix K) 0
    let e₁ := stdBasis (maxIndexTwoDimMatrix K) 1
    e₀ * e₀ = e₀ + e₁ ∧ e₁ * e₁ = -(e₀ + e₁) ∧ e₀ * e₁ = 0 ∧ e₁ * e₀ = 0 ∧
      (e₀ + e₁) * (e₀ + e₁) = 0 ∧ (e₀ - e₁) * (e₀ - e₁) = 0 := by
  intro e₀ e₁
  have h01 : e₀ * e₁ = 0 := isNaturalBasis_stdBasis (maxIndexTwoDimMatrix K) 0 1 (by decide)
  have h10 : e₁ * e₀ = 0 := isNaturalBasis_stdBasis (maxIndexTwoDimMatrix K) 1 0 (by decide)
  have h00 : e₀ * e₀ = e₀ + e₁ := ofMatrix_ext fun j ↦ by
    change (stdBasis (maxIndexTwoDimMatrix K) 0 * stdBasis (maxIndexTwoDimMatrix K) 0) j =
      (stdBasis (maxIndexTwoDimMatrix K) 0 + stdBasis (maxIndexTwoDimMatrix K) 1) j
    rw [stdBasis_mul_self, ofMatrix_add_apply, stdBasis_apply, stdBasis_apply]
    fin_cases j <;> simp [maxIndexTwoDimMatrix_apply]
  have h11 : e₁ * e₁ = -(e₀ + e₁) := ofMatrix_ext fun j ↦ by
    change (stdBasis (maxIndexTwoDimMatrix K) 1 * stdBasis (maxIndexTwoDimMatrix K) 1) j =
      (-(stdBasis (maxIndexTwoDimMatrix K) 0 + stdBasis (maxIndexTwoDimMatrix K) 1)) j
    rw [stdBasis_mul_self, ofMatrix_neg_apply, ofMatrix_add_apply, stdBasis_apply,
      stdBasis_apply]
    fin_cases j <;> simp [maxIndexTwoDimMatrix_apply]
  have hp : (e₀ + e₁) * (e₀ + e₁) = 0 := by
    rw [add_mul, mul_add, mul_add, h00, h01, h10, h11]; abel
  have hm : (e₀ - e₁) * (e₀ - e₁) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, h00, h01, h10, h11]; abel
  exact ⟨h00, h11, h01, h10, hp, hm⟩

theorem subalgebra_maxIndexTwoDimMatrix_cases {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) (U : NonUnitalSubalgebra K (OfMatrix (maxIndexTwoDimMatrix K))) :
    let e₀ := stdBasis (maxIndexTwoDimMatrix K) 0
    let e₁ := stdBasis (maxIndexTwoDimMatrix K) 1
    U = ⊥ ∨ U.toSubmodule = Submodule.span K {e₀ + e₁} ∨
      U.toSubmodule = Submodule.span K {e₀ - e₁} ∨ U = ⊤ := by
  intro e₀ e₁
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let M₂ := OfMatrix (maxIndexTwoDimMatrix K)
  have : FiniteDimensional K M₂ := Module.Finite.equiv (ofMatrixEquiv _).symm
  have : FiniteDimensional K ↥U :=
    FiniteDimensional.of_injective U.toSubmodule.subtype Subtype.val_injective
  have hfin2 : Module.finrank K M₂ = 2 := by
    rw [Module.finrank_eq_card_basis (stdBasis (maxIndexTwoDimMatrix K)), Fintype.card_fin]
  have hU_le : Module.finrank K ↥U ≤ 2 := (Submodule.finrank_le U.toSubmodule).trans_eq hfin2
  obtain ⟨h00, h11, h01, h10, _, _⟩ := maxIndexTwoDim_basis_mul (K := K)
  have hsolv : IsSolvable K M₂ := by
    refine ⟨2, eq_bot_iff.mpr ?_⟩
    rw [derivedSeries_succ, derivedSeries_one, mulSubmodule_le_iff]
    intro x hx y hy
    have hsq : squareSubmodule K M₂ ≤ Submodule.span K {e₀ + e₁} := by
      rw [squareSubmodule_eq_span_mul_self (stdBasis _) (isNaturalBasis_stdBasis _),
        Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact h00 ▸ Submodule.subset_span (Set.mem_singleton _)
      · change (stdBasis (maxIndexTwoDimMatrix K) 1) * (stdBasis (maxIndexTwoDimMatrix K) 1) ∈
          Submodule.span K {e₀ + e₁}
        rw [h11]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
    rcases Submodule.mem_span_singleton.mp (hsq hx) with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp (hsq hy) with ⟨b, rfl⟩
    have hp : (e₀ + e₁) * (e₀ + e₁) = 0 := by
      rw [add_mul, mul_add, mul_add, h00, h01, h10, h11]; abel
    rw [smul_mul_assoc, mul_smul_comm, hp, smul_zero, smul_zero, Submodule.mem_bot]
  rcases Nat.lt_or_eq_of_le hU_le with hlt2 | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
    · left
      have h0 : Module.finrank K ↥U = 0 := by omega
      have hsub : Subsingleton U := (Module.finrank_zero_iff (R := K)).mp h0
      exact eq_bot_iff.mpr fun x hx ↦ NonUnitalAlgebra.mem_bot.mpr
        (congrArg Subtype.val (@Subsingleton.elim U hsub ⟨x, hx⟩ 0))
    · right
      obtain ⟨v, hv0, hvsq, hvspan⟩ :=
        exists_generator_mul_self_eq_zero_of_finrank_eq_one_local hsolv heq1
      let α := v 0; let β := v 1
      have hv_exp : v = α • e₀ + β • e₁ := ofMatrix_ext fun i ↦ by
        rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply]
        fin_cases i <;> simp [e₀, e₁, stdBasis_apply, α, β]
      have hvsq_calc : v * v = (α ^ 2 - β ^ 2) • (e₀ + e₁) := by
        rw [hv_exp, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul, h00, h01, h10, h11]
        dsimp only [e₀, e₁]
        simp only [smul_zero, add_zero, zero_add, smul_neg]
        rw [sq, sq, sub_smul, sub_eq_add_neg]
      rw [hvsq_calc, smul_eq_zero] at hvsq
      have hp_ne : e₀ + e₁ ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun x : OfMatrix _ ↦ x 0) h
        dsimp only [e₀, e₁] at h0
        rw [ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply, stdBasis_apply] at h0
        simp at h0
      have hdiff0 : α ^ 2 - β ^ 2 = 0 := hvsq.resolve_right hp_ne
      have hsq_eq : α ^ 2 = β ^ 2 := sub_eq_zero.mp hdiff0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hab | hab
      · left
        have hα0 : α ≠ 0 := fun h ↦ hv0 (by simp [hv_exp, ← hab, h])
        have hv_eq : v = α • (e₀ + e₁) := by rw [hv_exp, hab, smul_add]
        rw [hvspan, hv_eq]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 α hα0) (e₀ + e₁)
      · right; left
        have hα0 : α ≠ 0 := fun h ↦ hv0 (by
          have hβ : β = 0 := by linear_combination hab - h
          simp [hv_exp, h, hβ])
        have hv_eq : v = α • (e₀ - e₁) := by rw [hv_exp, hab, neg_smul]; module
        rw [hvspan, hv_eq]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 α hα0) (e₀ - e₁)
  · right; right; right
    apply NonUnitalSubalgebra.toSubmodule_injective
    exact (Submodule.eq_top_of_finrank_eq (heq2.trans hfin2.symm)).trans
      NonUnitalAlgebra.top_toSubmodule.symm

theorem isDistributiveLattice_subalgebra_maxIndexTwoDimMatrix {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) :
    IsDistribLattice (NonUnitalSubalgebra K (OfMatrix (maxIndexTwoDimMatrix K))) := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let M₂ := OfMatrix (maxIndexTwoDimMatrix K)
  let e₀ := stdBasis (maxIndexTwoDimMatrix K) 0
  let e₁ := stdBasis (maxIndexTwoDimMatrix K) 1
  obtain ⟨_, _, _, _, hp_sq, hm_sq⟩ := maxIndexTwoDim_basis_mul (K := K)
  let Up : NonUnitalSubalgebra K M₂ := oneDimSubalgebra (e₀ + e₁) hp_sq
  let Um : NonUnitalSubalgebra K M₂ := oneDimSubalgebra (e₀ - e₁) hm_sq
  have hp_Up : e₀ + e₁ ∈ Up := by
    change e₀ + e₁ ∈ Up.toSubmodule
    rw [toSubmodule_oneDimSubalgebra]
    exact Submodule.subset_span rfl
  have hm_Um : e₀ - e₁ ∈ Um := by
    change e₀ - e₁ ∈ Um.toSubmodule
    rw [toSubmodule_oneDimSubalgebra]
    exact Submodule.subset_span rfl
  have hp_not_Um : e₀ + e₁ ∉ Um := by
    change e₀ + e₁ ∈ Um.toSubmodule → False
    rw [toSubmodule_oneDimSubalgebra, Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have h0 := congrArg (fun x : OfMatrix _ ↦ x 0) hc
    have h1 := congrArg (fun x : OfMatrix _ ↦ x 1) hc
    dsimp only [e₀, e₁] at h0 h1
    rw [ofMatrix_smul_apply, ofMatrix_sub_apply, ofMatrix_add_apply, stdBasis_apply,
      stdBasis_apply] at h0 h1
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_one, sub_zero, zero_sub, add_zero,
      zero_add] at h0 h1
    apply h2ne; linear_combination -h0 - h1
  have hm_not_Up : e₀ - e₁ ∉ Up := by
    change e₀ - e₁ ∈ Up.toSubmodule → False
    rw [toSubmodule_oneDimSubalgebra, Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have h0 := congrArg (fun x : OfMatrix _ ↦ x 0) hc
    have h1 := congrArg (fun x : OfMatrix _ ↦ x 1) hc
    dsimp only [e₀, e₁] at h0 h1
    rw [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, stdBasis_apply,
      stdBasis_apply] at h0 h1
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_one, sub_zero, zero_sub, add_zero,
      zero_add] at h0 h1
    apply h2ne; linear_combination -h0 + h1
  have hp_not_bot : e₀ + e₁ ∉ (⊥ : NonUnitalSubalgebra K M₂) := by
    rw [NonUnitalAlgebra.mem_bot]; intro h0
    have h := congrFun h0 0
    dsimp [e₀, e₁] at h
    rw [ofMatrix_add_apply, ofMatrix_zero_apply, stdBasis_apply, stdBasis_apply] at h
    simp at h
  have hm_not_bot : e₀ - e₁ ∉ (⊥ : NonUnitalSubalgebra K M₂) := by
    rw [NonUnitalAlgebra.mem_bot]; intro h0
    have h := congrFun h0 0
    dsimp [e₀, e₁] at h
    rw [ofMatrix_sub_apply, ofMatrix_zero_apply, stdBasis_apply, stdBasis_apply] at h
    simp at h
  classical
  let φ : NonUnitalSubalgebra K M₂ → Bool × Bool := fun U ↦
    (decide (e₀ + e₁ ∈ U), decide (e₀ - e₁ ∈ U))
  let ψ : Bool × Bool → NonUnitalSubalgebra K M₂ := fun p ↦
    match p with
    | (false, false) => ⊥
    | (true, false) => Up
    | (false, true) => Um
    | (true, true) => ⊤
  have hleft : Function.LeftInverse ψ φ := fun U ↦ by
    rcases subalgebra_maxIndexTwoDimMatrix_cases hchar U with rfl | hUp | hUm | rfl
    · simp [φ, ψ, hp_not_bot, hm_not_bot]
    · have hU : U = Up := NonUnitalSubalgebra.toSubmodule_injective
        (hUp.trans (toSubmodule_oneDimSubalgebra _ _).symm)
      subst hU; simp [φ, ψ, hp_Up, hm_not_Up]
    · have hU : U = Um := NonUnitalSubalgebra.toSubmodule_injective
        (hUm.trans (toSubmodule_oneDimSubalgebra _ _).symm)
      subst hU; simp [φ, ψ, hm_Um, hp_not_Um]
    · simp [φ, ψ]
  have hright : Function.RightInverse ψ φ := fun p ↦ by
    rcases p with ⟨a, b⟩; cases a <;> cases b <;>
      simp [φ, ψ, hp_not_bot, hm_not_bot, hm_not_Up, hp_not_Um, hp_Up, hm_Um]
  let e : NonUnitalSubalgebra K M₂ ≃o Bool × Bool :=
    { toFun := φ
      invFun := ψ
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {U V} ↦ by
        refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
        · rcases subalgebra_maxIndexTwoDimMatrix_cases hchar U with rfl | hUp | hUm | rfl
          · exact bot_le
          · have hU : U = Up := NonUnitalSubalgebra.toSubmodule_injective
              (hUp.trans (toSubmodule_oneDimSubalgebra _ _).symm)
            subst hU
            have hpV : e₀ + e₁ ∈ V := by
              by_contra hnot
              have h1 : decide (e₀ + e₁ ∈ Up) ≤ decide (e₀ + e₁ ∈ V) := hle.1
              simp only [hp_Up, hnot, decide_true, decide_false] at h1
              exact absurd h1 (by decide)
            intro x hx
            change x ∈ Up.toSubmodule at hx
            rw [toSubmodule_oneDimSubalgebra] at hx
            rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
            exact V.smul_mem c hpV
          · have hU : U = Um := NonUnitalSubalgebra.toSubmodule_injective
              (hUm.trans (toSubmodule_oneDimSubalgebra _ _).symm)
            subst hU
            have hmV : e₀ - e₁ ∈ V := by
              by_contra hnot
              have h2 : decide (e₀ - e₁ ∈ Um) ≤ decide (e₀ - e₁ ∈ V) := hle.2
              simp only [hm_Um, hnot, decide_true, decide_false] at h2
              exact absurd h2 (by decide)
            intro x hx
            change x ∈ Um.toSubmodule at hx
            rw [toSubmodule_oneDimSubalgebra] at hx
            rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
            exact V.smul_mem c hmV
          · have hpV : e₀ + e₁ ∈ V := by
              by_contra hnot
              have h1 : decide (e₀ + e₁ ∈ (⊤ : NonUnitalSubalgebra K M₂)) ≤
                  decide (e₀ + e₁ ∈ V) := hle.1
              simp only [NonUnitalAlgebra.mem_top, hnot, decide_true, decide_false] at h1
              exact absurd h1 (by decide)
            have hmV : e₀ - e₁ ∈ V := by
              by_contra hnot
              have h2 : decide (e₀ - e₁ ∈ (⊤ : NonUnitalSubalgebra K M₂)) ≤
                  decide (e₀ - e₁ ∈ V) := hle.2
              simp only [NonUnitalAlgebra.mem_top, hnot, decide_true, decide_false] at h2
              exact absurd h2 (by decide)
            have he₀V : e₀ ∈ V := by
              have hsum := V.add_mem hpV hmV
              have heq : (2 : K) • e₀ = (e₀ + e₁) + (e₀ - e₁) := by
                rw [two_smul]; abel
              rw [← heq] at hsum
              have h := V.smul_mem (2 : K)⁻¹ hsum
              rwa [smul_smul, inv_mul_cancel₀ h2ne, one_smul] at h
            have he₁V : e₁ ∈ V := by
              have hdiff := V.sub_mem hpV hmV
              have heq : (2 : K) • e₁ = (e₀ + e₁) - (e₀ - e₁) := by
                rw [two_smul]; abel
              rw [← heq] at hdiff
              have h := V.smul_mem (2 : K)⁻¹ hdiff
              rwa [smul_smul, inv_mul_cancel₀ h2ne, one_smul] at h
            intro x _
            have hx_exp : x = x 0 • e₀ + x 1 • e₁ := ofMatrix_ext fun i ↦ by
              rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply]
              fin_cases i <;> simp [e₀, e₁, stdBasis_apply]
            rw [hx_exp]
            exact V.add_mem (V.smul_mem (x 0) he₀V) (V.smul_mem (x 1) he₁V)
        · exact ⟨by
            by_cases hp : e₀ + e₁ ∈ U
            · simp [φ, hp, hle hp]
            · simp [φ, hp],
            by
            by_cases hm : e₀ - e₁ ∈ U
            · simp [φ, hm, hle hm]
            · simp [φ, hm]⟩ }
  exact e.symm.isDistribLattice

private theorem not_isModularLattice_solvableOneDimDerived_of_three_le {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {n k : ℕ} (hn3 : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (lam : Fin n → K) (hpos : ∃ j : Fin n, j.val < k ∧ lam j ≠ 0)
    (hsum : ∑ j : Fin n with j.val < k, lam j = 0) :
    ¬ IsModularLattice (NonUnitalSubalgebra K (solvableOneDimDerived k hk1 hkn lam)) := by
  intro hmod
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let e := stdBasis (solvableOneDimDerivedMatrix k hk1 hkn lam)
  have hb : IsNaturalBasis e := isNaturalBasis_stdBasis _
  let w := solvableOneDimDerivedSpanVec k hk1 hkn lam
  have hw_ne : w ≠ 0 := solvableOneDimDerivedSpanVec_ne_zero k hk1 hkn lam
  have he_sq : ∀ i : Fin n, e i * e i = lam i • w := fun i ↦ by
    rw [solvableOneDimDerived_stdBasis_mul_self, ← solvableOneDimDerivedSpanVec_def]
  have hsolv : IsSolvable K (solvableOneDimDerived k hk1 hkn lam) :=
    isSolvable_solvableOneDimDerived k hk1 hkn lam hsum
  have hfin : FiniteDimensional K (solvableOneDimDerived k hk1 hkn lam) :=
    Module.Finite.of_basis e
  have hqi : ∀ U : NonUnitalSubalgebra K (solvableOneDimDerived k hk1 hkn lam),
      IsQuasiIdeal K U :=
    ((isModularLattice_subalgebra_tfae K (solvableOneDimDerived k hk1 hkn lam) hsolv).out 1 3).mp
      hmod
  have hnot_qi : ∀ u v : solvableOneDimDerived k hk1 hkn lam, u * u = 0 → v * v = 0 →
      (∀ α β : K, α • u + β • v ≠ u * v) → False := by
    intro u v hu hv hno
    let U := oneDimSubalgebra (K := K) u hu
    let V := oneDimSubalgebra (K := K) v hv
    have hu_U : u ∈ U := by
      change u ∈ U.toSubmodule; rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    have hv_V : v ∈ V := by
      change v ∈ V.toSubmodule; rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    have hu_sup : u ∈ U ⊔ V := NonUnitalAlgebra.mem_sup_left hu_U
    have hv_sup : v ∈ U ⊔ V := NonUnitalAlgebra.mem_sup_right hv_V
    have hmul_in : u * v ∈ (U ⊔ V).toSubmodule := (U ⊔ V).mul_mem hu_sup hv_sup
    rw [hqi U V, toSubmodule_oneDimSubalgebra, toSubmodule_oneDimSubalgebra,
      Submodule.mem_sup] at hmul_in
    obtain ⟨_, hx, _, hy, hxy⟩ := hmul_in
    rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨β, rfl⟩
    exact hno α β hxy
  obtain ⟨j₀, hj₀_lt, hlam₀⟩ := hpos
  have hex_j₁ : ∃ j₁ : Fin n, j₁.val < k ∧ j₁ ≠ j₀ ∧ lam j₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum_eq : ∑ j : Fin n with j.val < k, lam j = lam j₀ := by
      rw [Finset.sum_eq_single j₀]
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hall j hj hne
      · intro hni; exfalso; apply hni; simp [hj₀_lt]
    rw [hsum_eq] at hsum
    exact hlam₀ hsum
  obtain ⟨j₁, hj₁_lt, hj₁_ne, hlam₁⟩ := hex_j₁
  have hk2 : 2 ≤ k := by
    have : j₀.val ≠ j₁.val := fun h ↦ hj₁_ne (Fin.ext h).symm
    omega
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    have hsum01 : lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ = 0 := by
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val < 2) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hsum
      exact hsum
    have hlam0_ne : lam ⟨0, by omega⟩ ≠ 0 := by
      intro h0
      have h1 : lam ⟨1, by omega⟩ = 0 := by linear_combination hsum01 - h0
      have hj₀_cases : j₀.val = 0 ∨ j₀.val = 1 := by omega
      rcases hj₀_cases with h | h
      · exact hlam₀ (by convert h0 using 2; exact Fin.ext h)
      · exact hlam₀ (by convert h1 using 2; exact Fin.ext h)
    have hlam1_eq : lam ⟨1, by omega⟩ = -lam ⟨0, by omega⟩ := by linear_combination hsum01
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
    have hi02 : i₀ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₀, i₂] at this
    have hi12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₁, i₂] at this
    let u := e i₀ - e i₁
    let a0 : K := (lam i₀ - lam i₂) / 2
    let a1 : K := (lam i₀ + lam i₂) / 2
    let v := a0 • e i₀ + a1 • e i₁ + lam i₀ • e i₂
    have hu_sq : u * u = 0 := by
      dsimp [u]
      rw [sub_mul, mul_sub, mul_sub, hb i₀ i₁ hi01, hb i₁ i₀ hi01.symm, he_sq i₀, he_sq i₁]
      change lam i₀ • w - 0 - (0 - lam i₁ • w) = 0
      rw [hlam1_eq]; module
    have hv_sq : v * v = 0 := by
      have hv_split : v = (a0 • e i₀ + a1 • e i₁) + lam i₀ • e i₂ := rfl
      rw [hv_split]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hb i₀ i₁ hi01,
        hb i₁ i₀ hi01.symm, hb i₀ i₂ hi02, hb i₂ i₀ hi02.symm, hb i₁ i₂ hi12, hb i₂ i₁ hi12.symm,
        smul_zero, zero_add, add_zero, smul_smul, he_sq]
      rw [← add_smul, ← add_smul]
      have hcoeff : a0 * (a0 * lam i₀) + a1 * (a1 * lam i₁) + lam i₀ * (lam i₀ * lam i₂) = 0 := by
        dsimp [a0, a1]; rw [hlam1_eq]; field_simp [h2ne]; ring
      rw [hcoeff, zero_smul]
    have huv_mul : u * v = (lam i₀ ^ 2) • w := by
      dsimp [u, v]
      rw [sub_mul, mul_add, mul_add, mul_add, mul_add]
      simp only [mul_smul_comm, hb i₀ i₁ hi01, hb i₁ i₀ hi01.symm,
        hb i₀ i₂ hi02, hb i₁ i₂ hi12, smul_zero, zero_add, add_zero, smul_smul, he_sq]
      rw [← sub_smul]
      have hcoeff : a0 * lam i₀ - a1 * lam i₁ = lam i₀ ^ 2 := by
        dsimp [a0, a1]; rw [hlam1_eq]; field_simp [h2ne]; ring
      rw [hcoeff]
    refine hnot_qi u v hu_sq hv_sq fun α β heq ↦ ?_
    rw [huv_mul] at heq
    have hc2 := congrFun heq i₂
    rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply, ofMatrix_smul_apply] at hc2
    have hw2 : w i₂ = 0 := by simp [w, solvableOneDimDerivedSpanVec_apply, i₂]
    have hu2 : u i₂ = 0 := by simp [u, e, ofMatrix_sub_apply, hi02.symm, hi12.symm]
    have hv2 : v i₂ = lam i₀ := by
      simp [v, e, ofMatrix_add_apply, ofMatrix_smul_apply, hi02.symm, hi12.symm]
    rw [hw2, hu2, hv2, mul_zero, mul_zero, zero_add] at hc2
    have hβ0 : β = 0 := (mul_eq_zero.mp hc2).resolve_right hlam0_ne
    rw [hβ0, zero_smul, add_zero] at heq
    have hc0 := congrFun heq i₀
    have hc1 := congrFun heq i₁
    have hw0 : w i₀ = 1 := by simp [w, solvableOneDimDerivedSpanVec_apply, i₀]
    have hw1 : w i₁ = 1 := by simp [w, solvableOneDimDerivedSpanVec_apply, i₁]
    have hu0 : u i₀ = 1 := by simp [u, e, ofMatrix_sub_apply, hi01]
    have hu1 : u i₁ = -1 := by simp [u, e, ofMatrix_sub_apply, hi01.symm]
    rw [ofMatrix_smul_apply, ofMatrix_smul_apply, hu0, hw0, mul_one, mul_one] at hc0
    rw [ofMatrix_smul_apply, ofMatrix_smul_apply, hu1, hw1, mul_one] at hc1
    have h2lam : (2 : K) * lam i₀ ^ 2 = 0 := by linear_combination -hc0 - hc1
    exact mul_ne_zero h2ne (pow_ne_zero 2 hlam0_ne) h2lam
  · classical
    have hk3 : 3 ≤ k := by omega
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < k ∧ lam j ≠ 0)
    have hsumS : ∑ j ∈ S, lam j = 0 := by
      rw [← hsum]; dsimp [S]
      rw [Finset.sum_filter]; symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hlt : j.val < k <;> by_cases h0 : lam j = 0 <;> simp [hlt, h0]
    have hj₀S : j₀ ∈ S := by simp [S, hj₀_lt, hlam₀]
    have hj₁S : j₁ ∈ S := by simp [S, hj₁_lt, hlam₁]
    let u := (∑ j ∈ S, e j) - (2 : K) • e j₀
    let v := (∑ j ∈ S, e j) - (2 : K) • e j₁
    have hu_apply : ∀ i : Fin n,
        u i = if i ∈ S then (if i = j₀ then -1 else 1) else 0 := fun i ↦ by
      dsimp [u]
      rw [ofMatrix_sub_apply, ofMatrix_sum_apply, ofMatrix_smul_apply]
      by_cases hiS : i ∈ S
      · simp only [hiS, ite_true]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j₀
          · subst hij; simp [e]; ring
          · simp [e, hij]
        · intro j _ hji; simp [e, hji.symm]
        · intro hni; exact (hni hiS).elim
      · simp only [hiS, ite_false]
        have hij : i ≠ j₀ := fun h ↦ hiS (h ▸ hj₀S)
        rw [Finset.sum_eq_zero]
        · simp [e, hij]
        · intro j hjS; have hji : i ≠ j := fun h ↦ hiS (h ▸ hjS)
          simp [e, hji]
    have hv_apply : ∀ i : Fin n,
        v i = if i ∈ S then (if i = j₁ then -1 else 1) else 0 := fun i ↦ by
      dsimp [v]
      rw [ofMatrix_sub_apply, ofMatrix_sum_apply, ofMatrix_smul_apply]
      by_cases hiS : i ∈ S
      · simp only [hiS, ite_true]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j₁
          · subst hij; simp [e]; ring
          · simp [e, hij]
        · intro j _ hji; simp [e, hji.symm]
        · intro hni; exact (hni hiS).elim
      · simp only [hiS, ite_false]
        have hij : i ≠ j₁ := fun h ↦ hiS (h ▸ hj₁S)
        rw [Finset.sum_eq_zero]
        · simp [e, hij]
        · intro j hjS; have hji : i ≠ j := fun h ↦ hiS (h ▸ hjS)
          simp [e, hji]
    have hmul_expand : ∀ x y : solvableOneDimDerived k hk1 hkn lam,
        x * y = (∑ i : Fin n, x i * y i * lam i) • w := fun x y ↦ by
      have hx : x = ∑ i : Fin n, x i • e i := ofMatrix_ext fun l ↦ by
        rw [ofMatrix_sum_apply, Finset.sum_eq_single l]
        · rw [ofMatrix_smul_apply]; simp [e]
        · intro j _ hjl; rw [ofMatrix_smul_apply]; simp [e, Ne.symm hjl]
        · intro hni; exact (hni (Finset.mem_univ l)).elim
      have hy : y = ∑ i : Fin n, y i • e i := ofMatrix_ext fun l ↦ by
        rw [ofMatrix_sum_apply, Finset.sum_eq_single l]
        · rw [ofMatrix_smul_apply]; simp [e]
        · intro j _ hjl; rw [ofMatrix_smul_apply]; simp [e, Ne.symm hjl]
        · intro hni; exact (hni (Finset.mem_univ l)).elim
      conv_lhs => rw [hx, hy]
      rw [Finset.sum_mul]
      have hterm : ∀ i : Fin n, (x i • e i) * (∑ j : Fin n, y j • e j) =
          (x i * y i * lam i) • w := fun i ↦ by
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul, he_sq i, smul_smul]
        · intro j _ hji
          rw [smul_mul_assoc, mul_smul_comm, hb i j hji.symm, smul_zero, smul_zero]
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      simp_rw [hterm, ← Finset.sum_smul]
    have hu_sq : u * u = 0 := by
      rw [hmul_expand]
      have hsum_u : ∑ i : Fin n, u i * u i * lam i = ∑ i ∈ S, lam i := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun i hiS ↦ ?_
          rw [hu_apply i]; simp only [hiS, ite_true]
          by_cases hij : i = j₀ <;> simp [hij]
        · intro i _ hiS; rw [hu_apply i]; simp [hiS]
      rw [hsum_u, hsumS, zero_smul]
    have hv_sq : v * v = 0 := by
      rw [hmul_expand]
      have hsum_v : ∑ i : Fin n, v i * v i * lam i = ∑ i ∈ S, lam i := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun i hiS ↦ ?_
          rw [hv_apply i]; simp only [hiS, ite_true]
          by_cases hij : i = j₁ <;> simp [hij]
        · intro i _ hiS; rw [hv_apply i]; simp [hiS]
      rw [hsum_v, hsumS, zero_smul]
    have huv_mul : u * v = (-2 * (lam j₀ + lam j₁)) • w := by
      rw [hmul_expand]; congr 1
      have hsum_uv : ∑ i : Fin n, u i * v i * lam i =
          (∑ i ∈ S, lam i) - 2 * (lam j₀ + lam j₁) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · have hsub : ∀ i ∈ S, u i * v i * lam i - lam i =
              (if i = j₀ then -2 * lam j₀ else 0) + (if i = j₁ then -2 * lam j₁ else 0) := by
            intro i hiS
            rw [hu_apply i, hv_apply i]; simp only [hiS, ite_true]
            by_cases hi0 : i = j₀
            · subst hi0; simp [hj₁_ne.symm]; ring
            · by_cases hi1 : i = j₁
              · subst hi1; simp [hi0]; ring
              · simp [hi0, hi1]
          have hfin : ∑ i ∈ S, (u i * v i * lam i - lam i) = -2 * (lam j₀ + lam j₁) := by
            rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib,
              Finset.sum_ite_eq' S j₀, Finset.sum_ite_eq' S j₁]
            simp only [hj₀S, hj₁S, ite_true]; ring
          rw [Finset.sum_sub_distrib] at hfin
          linear_combination hfin
        · intro i _ hiS; rw [hu_apply i, hv_apply i]; simp [hiS]
      rw [hsum_uv, hsumS, zero_sub, neg_mul]
    by_cases hsum01 : lam j₀ + lam j₁ ≠ 0
    · refine hnot_qi u v hu_sq hv_sq fun α β heq ↦ ?_
      have hc_ne : -2 * (lam j₀ + lam j₁) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr h2ne) hsum01
      let α' := (-2 * (lam j₀ + lam j₁))⁻¹ * α
      let β' := (-2 * (lam j₀ + lam j₁))⁻¹ * β
      have hw_comb : α' • u + β' • v = w := by
        calc α' • u + β' • v
            = (-2 * (lam j₀ + lam j₁))⁻¹ • (α • u + β • v) := by
              dsimp [α', β']; rw [smul_add, smul_smul, smul_smul]
          _ = (-2 * (lam j₀ + lam j₁))⁻¹ • ((-2 * (lam j₀ + lam j₁)) • w) := by
              rw [heq, huv_mul]
          _ = w := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      have hca := congrFun hw_comb j₀
      have hcb := congrFun hw_comb j₁
      rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
        hu_apply j₀, hv_apply j₀] at hca
      rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
        hu_apply j₁, hv_apply j₁] at hcb
      simp only [hj₀S, hj₁S, hj₁_ne, hj₁_ne.symm, ite_true, ite_false,
        w, solvableOneDimDerivedSpanVec_apply, hj₀_lt, hj₁_lt] at hca hcb
      apply h2ne; linear_combination -hca - hcb
    · push Not at hsum01
      let z := e j₀ + e j₁
      have hz_sq : z * z = 0 := by
        dsimp [z]
        rw [add_mul, mul_add, mul_add, hb j₀ j₁ hj₁_ne.symm, hb j₁ j₀ hj₁_ne,
          he_sq j₀, he_sq j₁, zero_add, add_zero, ← add_smul, hsum01, zero_smul]
      have huz_mul : u * z = (-2 * lam j₀) • w := by
        dsimp [z]
        rw [mul_add]
        have hu_mul_basis : ∀ i : Fin n, u * e i = (u i * lam i) • w := fun i ↦ by
          rw [hb.mul_basis_eq_smul_mul_self u i, he_sq i, smul_smul]; rfl
        rw [hu_mul_basis j₀, hu_mul_basis j₁, hu_apply j₀, hu_apply j₁]
        simp only [hj₀S, hj₁S, hj₁_ne, ite_true, ite_false, ← add_smul]
        congr 1; linear_combination hsum01
      refine hnot_qi u z hu_sq hz_sq fun α β heq ↦ ?_
      have hc_ne : -2 * lam j₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2ne) hlam₀
      let α' := (-2 * lam j₀)⁻¹ * α
      let β' := (-2 * lam j₀)⁻¹ * β
      have hw_comb : α' • u + β' • z = w := by
        calc α' • u + β' • z
            = (-2 * lam j₀)⁻¹ • (α • u + β • z) := by dsimp [α', β', z]; module
          _ = (-2 * lam j₀)⁻¹ • ((-2 * lam j₀) • w) := by rw [heq, huz_mul]
          _ = w := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      have hex_c : ∃ c : Fin n, c.val < k ∧ c ≠ j₀ ∧ c ≠ j₁ := by
        let T3 : Finset ℕ := {0, 1, 2}
        have hcard3 : T3.card = 3 := by decide
        let Tsub := (T3.erase j₀.val).erase j₁.val
        have hpos : 1 ≤ Tsub.card := by
          have h1 : (T3.erase j₀.val).card ≥ 2 := by
            by_cases hm : j₀.val ∈ T3
            · rw [Finset.card_erase_of_mem hm, hcard3]
            · rw [Finset.erase_eq_of_notMem hm, hcard3]; omega
          dsimp [Tsub]
          by_cases hm : j₁.val ∈ T3.erase j₀.val
          · rw [Finset.card_erase_of_mem hm]; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
        simp only [Tsub, T3, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hm
        have hm3 : m < 3 := by rcases hm.2.2 with rfl | rfl | rfl <;> omega
        refine ⟨⟨m, by omega⟩, show m < k by omega, ?_, ?_⟩
        · intro h; exact hm.2.1 (congrArg Fin.val h)
        · intro h; exact hm.1 (congrArg Fin.val h)
      obtain ⟨c, hck, hcj₀, hcj₁⟩ := hex_c
      have hcc := congrFun hw_comb c
      rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply, hu_apply c] at hcc
      have hzc : z c = 0 := by
        simp [z, e, ofMatrix_add_apply, hcj₀, hcj₁]
      rw [hzc, mul_zero, add_zero] at hcc
      simp only [w, solvableOneDimDerivedSpanVec_apply, hck, ite_true] at hcc
      by_cases hcS : c ∈ S
      · simp only [hcS, ite_true, hcj₀, ite_false, mul_one] at hcc
        have hca := congrFun hw_comb j₀
        have hcb := congrFun hw_comb j₁
        rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply, hu_apply j₀] at hca
        rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply, hu_apply j₁] at hcb
        have hza : z j₀ = 1 := by
          simp [z, e, ofMatrix_add_apply, hj₁_ne.symm]
        have hzb : z j₁ = 1 := by
          simp [z, e, ofMatrix_add_apply, hj₁_ne]
        rw [hza] at hca; rw [hzb] at hcb
        simp only [hj₀S, hj₁S, hj₁_ne, ite_true, ite_false, w,
          solvableOneDimDerivedSpanVec_apply, hj₀_lt, hj₁_lt] at hca hcb
        apply h2ne; linear_combination hcb - hca - 2 * hcc
      · simp only [hcS, ite_false, mul_zero] at hcc
        exact zero_ne_one hcc

/-- **Lemma 6.1**: let `A` be a finite-dimensional
(`2 ≤ Module.finrank K A`) solvable non-nilpotent evolution algebra over a field `K`
(`ringChar K ≠ 2`) with `Module.finrank K (derivedSeries K A 1) = 1`.
Then the following are equivalent:
(i) `NonUnitalSubalgebra K A` is distributive;
(ii) `NonUnitalSubalgebra K A` is modular;
(iii) `Module.finrank K A = 2` and `A ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)`. -/
theorem solvable_finrank_derivedSeries_one_modularity_tfae
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2) (hdim2 : 2 ≤ Module.finrank K A)
    (hEvo : IsEvolutionAlgebra K A) (hsolv : IsSolvable K A)
    (hnonnil : ¬ IsNilpotent K A)
    (hder1 : Module.finrank K (derivedSeries K A 1) = 1) :
    List.TFAE [
      IsDistribLattice (NonUnitalSubalgebra K A),
      IsModularLattice (NonUnitalSubalgebra K A),
      Module.finrank K A = 2 ∧ Nonempty (A ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K))
    ] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 3 → 1 := by
    rintro ⟨_, ⟨e⟩⟩
    have : IsDistribLattice (NonUnitalSubalgebra K (OfMatrix (maxIndexTwoDimMatrix K))) :=
      isDistributiveLattice_subalgebra_maxIndexTwoDimMatrix hchar
    exact (subalgebraOrderIsoOfAlgEquiv e).symm.isDistribLattice
  tfae_have 2 → 3 := by
    intro hmod
    have hder2 : derivedSeries K A 2 = ⊥ := by
      by_contra hne2
      have hle21 : derivedSeries K A 2 ≤ derivedSeries K A 1 :=
        derivedSeries_antitone_local (by omega : 1 ≤ 2)
      have hpos2 : 0 < Module.finrank K (derivedSeries K A 2) := by
        by_contra h0; push Not at h0
        have hsub : Subsingleton (derivedSeries K A 2) :=
          (Module.finrank_zero_iff (R := K)).mp (by omega)
        exact hne2 (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr
          (congrArg Subtype.val (@Subsingleton.elim (derivedSeries K A 2) hsub ⟨x, hx⟩ 0)))
      have hfin21 : Module.finrank K (derivedSeries K A 2) =
          Module.finrank K (derivedSeries K A 1) := by
        have := Submodule.finrank_mono hle21; omega
      have heq21 : derivedSeries K A 2 = derivedSeries K A 1 :=
        Submodule.eq_of_le_of_finrank_eq hle21 hfin21
      have hconst : ∀ d : ℕ, derivedSeries K A (1 + d) = derivedSeries K A 1 := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show 1 + (d + 1) = (1 + d) + 1 by omega, derivedSeries_succ, ih,
            ← derivedSeries_succ, heq21]
      obtain ⟨m, hm⟩ := hsolv
      rcases m with _ | m
      · rw [derivedSeries_zero] at hm
        have hle := hle21.trans (hm ▸ le_top)
        exact hne2 (le_bot_iff.mp hle)
      · rw [show m + 1 = 1 + m by omega, hconst m] at hm
        exact hne2 (le_bot_iff.mp (hm ▸ hle21))
    obtain ⟨n, k, hk1, hkn, lam, _, hsum, ⟨e⟩⟩ :=
      (exists_algEquiv_solvableOneDimDerived_of_finrank_derivedSeries_one
        hchar hEvo hder1).mp hder2
    have hn_eq : Module.finrank K A = n := by
      rw [(LinearEquiv.finrank_eq (toLinearEquiv e)),
        Module.finrank_eq_card_basis (stdBasis _), Fintype.card_fin]
    have hpos : ∃ j : Fin n, j.val < k ∧ lam j ≠ 0 := by
      by_contra hall; push Not at hall
      have hnilE := (isNilpotent_solvableOneDimDerived_iff k hk1 hkn lam).mpr hall
      exact hnonnil ((isNilpotent_congr e).mpr hnilE)
    by_cases hn2 : n = 2
    · subst hn2
      refine ⟨hn_eq, ?_⟩
      have ⟨j₀, hj₀_lt, hlam₀⟩ := hpos
      have hex_j₁ : ∃ j₁ : Fin 2, j₁.val < k ∧ j₁ ≠ j₀ ∧ lam j₁ ≠ 0 := by
        by_contra hall; push Not at hall
        have hsum_eq : ∑ j : Fin 2 with j.val < k, lam j = lam j₀ := by
          rw [Finset.sum_eq_single j₀]
          · intro j hj hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hall j hj hne
          · intro hni; exfalso; apply hni; simp [hj₀_lt]
        rw [hsum_eq] at hsum; exact hlam₀ hsum
      obtain ⟨j₁, _, hj₁_ne, _⟩ := hex_j₁
      have hk_eq2 : k = 2 := by
        have : j₀.val ≠ j₁.val := fun h ↦ hj₁_ne (Fin.ext h).symm
        omega
      subst hk_eq2
      obtain ⟨lam', hlam'0, hsum', ⟨e'⟩⟩ :=
        exists_algEquiv_solvableOneDimDerived_first_eq_one 2 (by omega) le_rfl lam hsum hpos
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 2) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
      change lam' 0 = 1 at hlam'0
      rw [hfilt, Fin.sum_univ_two, hlam'0] at hsum'
      have hlam'1 : lam' 1 = -1 := by linear_combination hsum'
      have hmat_eq : solvableOneDimDerivedMatrix 2 (by omega) le_rfl lam' =
          maxIndexTwoDimMatrix K := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [solvableOneDimDerivedMatrix_apply, maxIndexTwoDimMatrix_apply, hlam'0, hlam'1]
      exact ⟨(e.trans e').trans (hmat_eq ▸ NonUnitalAlgEquiv.refl K _)⟩
    · exfalso
      have hn3 : 3 ≤ n := by omega
      exact not_isModularLattice_solvableOneDimDerived_of_three_le
        hchar hn3 hk1 hkn lam hpos hsum
        (by
          have : IsModularLattice (NonUnitalSubalgebra K A) := hmod
          exact isModularLattice_of_orderIso (subalgebraOrderIsoOfAlgEquiv e).symm)
  tfae_finish

end Lemma61

/-! ### 2. Direct sums of solvable non-nilpotent evolution algebras (`Corollary 6.2`) -/

section Corollary62

/-- **Corollary 6.2**: the direct product (direct sum) of `r ≥ 2`
finite-dimensional solvable non-nilpotent evolution algebras over a field `K` (`ringChar K ≠ 2`)
with one-dimensional derived subalgebras does not have a modular subalgebra lattice. -/
theorem not_isModularLattice_pi_solvable_finrank_derivedSeries_one
    {K : Type*} [Field K] (hchar : ringChar K ≠ 2)
    {r : ℕ} (hr : 2 ≤ r) (E : Fin r → Type*)
    [∀ s, NonUnitalNonAssocRing (E s)] [∀ s, Module K (E s)]
    [∀ s, IsScalarTower K (E s) (E s)] [∀ s, SMulCommClass K (E s) (E s)]
    [∀ s, FiniteDimensional K (E s)]
    (hEvo : ∀ s, IsEvolutionAlgebra K (E s))
    (hsolv : ∀ s, IsSolvable K (E s))
    (hnonnil : ∀ s, ¬ IsNilpotent K (E s))
    (hder1 : ∀ s, Module.finrank K (derivedSeries K (E s) 1) = 1) :
    ¬ IsModularLattice (NonUnitalSubalgebra K ((s : Fin r) → E s)) := by
  intro hmod
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let P := (s : Fin r) → E s
  let hsingle_hom : ∀ s : Fin r, E s →ₙₐ[K] P := fun s ↦
    { toFun := Pi.single s
      map_add' := Pi.single_add s
      map_mul' := fun x y ↦ by
        ext t
        change Pi.single s (x * y) t = Pi.single s x t * Pi.single s y t
        by_cases ht : t = s
        · subst ht; simp
        · simp [ht]
      map_zero' := Pi.single_zero s
      map_smul' := fun c x ↦ Pi.single_smul s c x }
  have hsingle_inj : ∀ s : Fin r, Function.Injective (hsingle_hom s) :=
    fun s _ _ h ↦ Pi.single_injective s h
  have hE_iso : ∀ s : Fin r, Nonempty (E s ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)) := by
    intro s
    have hmod_s : IsModularLattice (NonUnitalSubalgebra K (E s)) := by
      have : IsModularLattice (NonUnitalSubalgebra K P) := hmod
      exact isModularLattice_subalgebra_of_nonUnitalAlgHom_injective
        (hsingle_hom s) (hsingle_inj s)
    have hdim2 : 2 ≤ Module.finrank K (E s) := by
      by_contra hlt2
      have hle1 : Module.finrank K (derivedSeries K (E s) 1) ≤ Module.finrank K (E s) :=
        Submodule.finrank_le (derivedSeries K (E s) 1)
      have := hder1 s
      have hfin1 : Module.finrank K (E s) = 1 := by omega
      have htop1 : derivedSeries K (E s) 1 = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hder1 s, hfin1])
      have hall : ∀ k : ℕ, derivedSeries K (E s) k = ⊤ := fun k ↦ by
        induction k with
        | zero => exact derivedSeries_zero K (E s)
        | succ k ih =>
          conv_lhs =>
            rw [derivedSeries_succ, ih, ← derivedSeries_zero (R := K) (A := E s),
              ← derivedSeries_succ, htop1]
      obtain ⟨m, hm⟩ := hsolv s
      have h1 := hall m; rw [hm] at h1
      have hne := congrArg (fun S : Submodule K (E s) ↦ Module.finrank K S) h1
      rw [finrank_bot, finrank_top, hfin1] at hne; omega
    have hdim_pair : Module.finrank K (E s) = 2 ∧
        Nonempty (E s ≃ₙₐ[K] OfMatrix (maxIndexTwoDimMatrix K)) :=
      ((solvable_finrank_derivedSeries_one_modularity_tfae
        hchar hdim2 (hEvo s) (hsolv s) (hnonnil s) (hder1 s)).out 2 3).mp hmod_s
    exact hdim_pair.2
  let s₀ : Fin r := ⟨0, by omega⟩
  let s₁ : Fin r := ⟨1, by omega⟩
  have hs01 : s₀ ≠ s₁ := by intro h; have := congrArg Fin.val h; simp [s₀, s₁] at this
  obtain ⟨φ₀⟩ := hE_iso s₀
  obtain ⟨φ₁⟩ := hE_iso s₁
  let M₂ := OfMatrix (maxIndexTwoDimMatrix K)
  let e₀ := stdBasis (maxIndexTwoDimMatrix K) 0
  let e₁ := stdBasis (maxIndexTwoDimMatrix K) 1
  obtain ⟨h00, h11, h01, h10, _, _⟩ := maxIndexTwoDim_basis_mul (K := K)
  let x₁ : P := hsingle_hom s₀ (φ₀.symm e₀)
  let x₂ : P := hsingle_hom s₀ (φ₀.symm e₁)
  let x₃ : P := hsingle_hom s₁ (φ₁.symm e₀)
  let x₄ : P := hsingle_hom s₁ (φ₁.symm e₁)
  have hx1_sq : x₁ * x₁ = x₁ + x₂ := by
    dsimp [x₁, x₂]
    rw [← map_mul (hsingle_hom s₀), ← map_mul φ₀.symm, h00, map_add, map_add]
  have hx2_sq : x₂ * x₂ = -(x₁ + x₂) := by
    dsimp [x₁, x₂]
    rw [← map_mul (hsingle_hom s₀), ← map_mul φ₀.symm, h11, map_neg, map_add, map_neg, map_add]
  have hx3_sq : x₃ * x₃ = x₃ + x₄ := by
    dsimp [x₃, x₄]
    rw [← map_mul (hsingle_hom s₁), ← map_mul φ₁.symm, h00, map_add, map_add]
  have hx4_sq : x₄ * x₄ = -(x₃ + x₄) := by
    dsimp [x₃, x₄]
    rw [← map_mul (hsingle_hom s₁), ← map_mul φ₁.symm, h11, map_neg, map_add, map_neg, map_add]
  have hx12 : x₁ * x₂ = 0 := by
    dsimp [x₁, x₂]; rw [← map_mul (hsingle_hom s₀), ← map_mul φ₀.symm, h01, map_zero, map_zero]
  have hx21 : x₂ * x₁ = 0 := by
    dsimp [x₁, x₂]; rw [← map_mul (hsingle_hom s₀), ← map_mul φ₀.symm, h10, map_zero, map_zero]
  have hx34 : x₃ * x₄ = 0 := by
    dsimp [x₃, x₄]; rw [← map_mul (hsingle_hom s₁), ← map_mul φ₁.symm, h01, map_zero, map_zero]
  have hx43 : x₄ * x₃ = 0 := by
    dsimp [x₃, x₄]; rw [← map_mul (hsingle_hom s₁), ← map_mul φ₁.symm, h10, map_zero, map_zero]
  have hdisj : ∀ (a : E s₀) (b : E s₁), hsingle_hom s₀ a * hsingle_hom s₁ b = 0 := fun a b ↦ by
    ext t; rw [Pi.zero_apply]; dsimp only [hsingle_hom]
    change Pi.single s₀ a t * Pi.single s₁ b t = 0
    by_cases ht : t = s₀
    · subst ht; simp [hs01]
    · simp [ht]
  have hdisj' : ∀ (b : E s₁) (a : E s₀), hsingle_hom s₁ b * hsingle_hom s₀ a = 0 := fun b a ↦ by
    ext t; rw [Pi.zero_apply]; dsimp only [hsingle_hom]
    change Pi.single s₁ b t * Pi.single s₀ a t = 0
    by_cases ht : t = s₁
    · subst ht; simp [hs01.symm]
    · simp [ht]
  have hx13 : x₁ * x₃ = 0 := hdisj _ _
  have hx14 : x₁ * x₄ = 0 := hdisj _ _
  have hx23 : x₂ * x₃ = 0 := hdisj _ _
  have hx24 : x₂ * x₄ = 0 := hdisj _ _
  have hx31 : x₃ * x₁ = 0 := hdisj' _ _
  have hx32 : x₃ * x₂ = 0 := hdisj' _ _
  have hx41 : x₄ * x₁ = 0 := hdisj' _ _
  have hx42 : x₄ * x₂ = 0 := hdisj' _ _
  let u : P := (x₁ - x₂) + (x₃ + x₄)
  let v : P := (x₁ + x₂) + (x₃ - x₄)
  have hu_sq : u * u = 0 := by
    dsimp [u]
    simp only [add_mul, mul_add, sub_mul, mul_sub,
      hx1_sq, hx12, hx21, hx2_sq, hx3_sq, hx34, hx43, hx4_sq,
      hx13, hx14, hx23, hx24, hx31, hx32, hx41, hx42]
    abel
  have hv_sq : v * v = 0 := by
    dsimp [v]
    simp only [add_mul, mul_add, sub_mul, mul_sub,
      hx1_sq, hx12, hx21, hx2_sq, hx3_sq, hx34, hx43, hx4_sq,
      hx13, hx14, hx23, hx24, hx31, hx32, hx41, hx42]
    abel
  have huv_mul : u * v = (2 : K) • ((x₁ + x₂) + (x₃ + x₄)) := by
    dsimp [u, v]
    simp only [add_mul, mul_add, sub_mul, mul_sub,
      hx1_sq, hx12, hx21, hx2_sq, hx3_sq, hx34, hx43, hx4_sq,
      hx13, hx14, hx23, hx24, hx31, hx32, hx41, hx42, two_smul]
    abel
  have hP_solv : IsSolvable K P := by
    have hcomp : ∀ (s : Fin r) (k : ℕ),
        (derivedSeries K P k).map (LinearMap.proj s) ≤ derivedSeries K (E s) k := by
      intro s k; induction k with
      | zero => simp
      | succ k ih =>
        rw [derivedSeries_succ, derivedSeries_succ, Submodule.map_le_iff_le_comap,
          mulSubmodule_le_iff]
        intro a ha b hb
        exact mul_mem_mulSubmodule (ih (Submodule.mem_map.mpr ⟨a, ha, rfl⟩))
          (ih (Submodule.mem_map.mpr ⟨b, hb, rfl⟩))
    choose m hm using hsolv
    let N := Finset.univ.sup m
    refine ⟨N, eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr (funext fun s ↦ ?_)⟩
    have hle : m s ≤ N := Finset.le_sup (Finset.mem_univ s)
    have hmem_s : x s ∈ derivedSeries K (E s) N :=
      hcomp s N (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    have hanti : derivedSeries K (E s) N ≤ derivedSeries K (E s) (m s) :=
      derivedSeries_antitone_local hle
    have hbot := hanti hmem_s
    rwa [hm s, Submodule.mem_bot] at hbot
  let U := oneDimSubalgebra (K := K) u hu_sq
  let V := oneDimSubalgebra (K := K) v hv_sq
  have hu_mem : u ∈ U := by
    change u ∈ U.toSubmodule
    rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
  have hv_mem : v ∈ V := by
    change v ∈ V.toSubmodule
    rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
  have hqi : ∀ W : NonUnitalSubalgebra K P, IsQuasiIdeal K W :=
    ((isModularLattice_subalgebra_tfae K P hP_solv).out 1 3).mp hmod
  have hu_sup : u ∈ U ⊔ V := NonUnitalAlgebra.mem_sup_left hu_mem
  have hv_sup : v ∈ U ⊔ V := NonUnitalAlgebra.mem_sup_right hv_mem
  have hmul_in : u * v ∈ (U ⊔ V).toSubmodule := (U ⊔ V).mul_mem hu_sup hv_sup
  rw [hqi U V, toSubmodule_oneDimSubalgebra, toSubmodule_oneDimSubalgebra,
    Submodule.mem_sup] at hmul_in
  obtain ⟨_, hx, _, hy, hxy⟩ := hmul_in
  rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨β, rfl⟩
  rw [huv_mul] at hxy
  have hu_s0 : u s₀ = φ₀.symm e₀ - φ₀.symm e₁ := by
    change (Pi.single s₀ (φ₀.symm e₀) s₀ - Pi.single s₀ (φ₀.symm e₁) s₀) +
      (Pi.single s₁ (φ₁.symm e₀) s₀ + Pi.single s₁ (φ₁.symm e₁) s₀) = _
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hs01,
      Pi.single_eq_of_ne hs01, add_zero, add_zero]
  have hv_s0 : v s₀ = φ₀.symm e₀ + φ₀.symm e₁ := by
    change (Pi.single s₀ (φ₀.symm e₀) s₀ + Pi.single s₀ (φ₀.symm e₁) s₀) +
      (Pi.single s₁ (φ₁.symm e₀) s₀ - Pi.single s₁ (φ₁.symm e₁) s₀) = _
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hs01,
      Pi.single_eq_of_ne hs01, sub_zero, add_zero]
  have hu_s1 : u s₁ = φ₁.symm e₀ + φ₁.symm e₁ := by
    change (Pi.single s₀ (φ₀.symm e₀) s₁ - Pi.single s₀ (φ₀.symm e₁) s₁) +
      (Pi.single s₁ (φ₁.symm e₀) s₁ + Pi.single s₁ (φ₁.symm e₁) s₁) = _
    rw [Pi.single_eq_of_ne hs01.symm, Pi.single_eq_of_ne hs01.symm, Pi.single_eq_same,
      Pi.single_eq_same, sub_zero, zero_add]
  have hv_s1 : v s₁ = φ₁.symm e₀ - φ₁.symm e₁ := by
    change (Pi.single s₀ (φ₀.symm e₀) s₁ + Pi.single s₀ (φ₀.symm e₁) s₁) +
      (Pi.single s₁ (φ₁.symm e₀) s₁ - Pi.single s₁ (φ₁.symm e₁) s₁) = _
    rw [Pi.single_eq_of_ne hs01.symm, Pi.single_eq_of_ne hs01.symm, Pi.single_eq_same,
      Pi.single_eq_same, add_zero, zero_add]
  have hrhs_s0 : ((x₁ + x₂) + (x₃ + x₄)) s₀ = φ₀.symm e₀ + φ₀.symm e₁ := by
    change (Pi.single s₀ (φ₀.symm e₀) s₀ + Pi.single s₀ (φ₀.symm e₁) s₀) +
      (Pi.single s₁ (φ₁.symm e₀) s₀ + Pi.single s₁ (φ₁.symm e₁) s₀) = _
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hs01,
      Pi.single_eq_of_ne hs01, add_zero, add_zero]
  have hrhs_s1 : ((x₁ + x₂) + (x₃ + x₄)) s₁ = φ₁.symm e₀ + φ₁.symm e₁ := by
    change (Pi.single s₀ (φ₀.symm e₀) s₁ + Pi.single s₀ (φ₀.symm e₁) s₁) +
      (Pi.single s₁ (φ₁.symm e₀) s₁ + Pi.single s₁ (φ₁.symm e₁) s₁) = _
    rw [Pi.single_eq_of_ne hs01.symm, Pi.single_eq_of_ne hs01.symm, Pi.single_eq_same,
      Pi.single_eq_same, add_zero, zero_add]
  have hs0_eq := congrArg φ₀ (congrFun hxy s₀)
  have hs1_eq := congrArg φ₁ (congrFun hxy s₁)
  change φ₀ (α • u s₀ + β • v s₀) = φ₀ ((2 : K) • ((x₁ + x₂) + (x₃ + x₄)) s₀) at hs0_eq
  change φ₁ (α • u s₁ + β • v s₁) = φ₁ ((2 : K) • ((x₁ + x₂) + (x₃ + x₄)) s₁) at hs1_eq
  rw [hu_s0, hv_s0, hrhs_s0, map_add, map_smul, map_smul, map_sub, map_add,
    φ₀.apply_symm_apply, φ₀.apply_symm_apply, map_smul, map_add,
    φ₀.apply_symm_apply, φ₀.apply_symm_apply] at hs0_eq
  rw [hu_s1, hv_s1, hrhs_s1, map_add, map_smul, map_smul, map_add, map_sub,
    φ₁.apply_symm_apply, φ₁.apply_symm_apply, map_smul, map_add,
    φ₁.apply_symm_apply, φ₁.apply_symm_apply] at hs1_eq
  have hc01 := congrFun hs0_eq 1
  have hc11 := congrArg (fun f ↦ f 1) hs1_eq
  simp only [ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply,
    e₀, e₁, stdBasis_apply, one_ne_zero, ↓reduceIte] at hc01 hc11
  have h4 : (2 : K) * 2 = 0 := by linear_combination -hc01 - hc11
  exact mul_ne_zero h2ne h2ne h4

end Corollary62


end Papers.arxiv_2502_05619
