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
public import Papers.arxiv_2502_05619.NilpotentMaxIndex
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Subalgebra Lattice of Nilpotent Evolution Algebras

Formalization of Section 5 (`\label{nilpotentcase}`, lines 355–689) of Ladra, Páez-Guillán, and
Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`):

- **Theorem 5.1**: `isDistributiveLattice_subalgebra_tfae`, four-way
  equivalence for a finite-dimensional (`1 ≤ Module.finrank K A`) nilpotent evolution algebra `A`
  between maximum nilpotency index `2^(dim A - 1) + 1`, the subalgebra lattice being a chain of
  length `dim A`, distributivity of `NonUnitalSubalgebra K A`, and `A` being spanned by the
  principal powers of a single element.
- **Example 5.2**: `example52Matrix`, `hasMaxSolvabilityIndex_example52Matrix`,
  `finrank_one_subalgebra_example52Matrix_iff`, `finrank_two_subalgebra_example52Matrix_iff`,
  `not_isDistributiveLattice_example52Matrix`, and the characteristic-`3` boundary counterexample
  `exists_extra_twoDimSubalgebra_example52Matrix_of_ringChar_eq_three`.
- **Example 5.3**: `example53Matrix`, `hasMaxSolvabilityIndex_example53Matrix`,
  `isSupersolvable_example53Matrix`, `finrank_one_subalgebra_example53Matrix_iff`,
  `finrank_two_subalgebra_example53Matrix_iff`, `isDistributiveLattice_example53Matrix`, and
  `not_subalgebra_total_example53Matrix`.
- **Proposition 5.4**:
  `mul_self_eq_zero_mem_annihilator_of_isModularLattice`, showing that in a finite-dimensional
  nilpotent evolution algebra over a field of characteristic `≠ 2`, modularity of the subalgebra
  lattice forces every absolute nilpotent element (`u * u = 0`) to lie in `annihilator K A`.
- **Example 5.5 (L502–507)**: `example55Matrix`, `isNilpotent_example55Matrix`,
  `mul_self_eq_zero_mem_annihilator_example55Matrix`, `not_isUpperModularLattice_example55Matrix`,
  and `not_isModularLattice_example55Matrix`.
- **Example 5.6**: `example56Matrix`, `isNilpotent_example56Matrix`,
  `not_isModularLattice_example56Matrix_complex`, and `isModularLattice_example56Matrix_real`.
- **Corollary 5.7**:
  `isModularLattice_iff_isDistributiveLattice_of_finrank_annihilator_eq_one`, equivalence of
  modularity and distributivity over quadratically closed fields of characteristic `≠ 2` when
  `Module.finrank K (annihilator K A) = 1`.
- **Example 5.8 (L631–689)**: `example58Matrix`, `isNilpotent_example58Matrix`,
  `finrank_annihilator_example58Matrix_complex`, `isModularLattice_example58Matrix_complex`, and
  `not_isDistributiveLattice_example58Matrix_complex`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open NonAssocAlgebra EvolutionAlgebra

/-! ### 0. Shared Helpers -/

section Helpers

private theorem three_ne_zero_of_ringChar_ne_three {K : Type*} [Field K] (hchar : ringChar K ≠ 3) :
    (3 : K) ≠ 0 := by
  intro h3
  have hdvd : ringChar K ∣ 3 := (CharP.cast_eq_zero_iff K (ringChar K) 3).mp (by norm_cast)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hz
  · have hle := Nat.le_of_dvd (by decide) hdvd
    have h2 := hp.two_le
    rcases (by omega : ringChar K = 2 ∨ ringChar K = 3) with hrc | hrc
    · rw [hrc] at hdvd; exact absurd hdvd (by decide)
    · exact hchar hrc
  · rw [hz] at hdvd; exact absurd hdvd (by decide)

/-- One-dimensional subalgebra spanned by an element `u` satisfying `u * u = 0`. -/
def spanSingletonSubalg {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] {u : A} (hu : u * u = 0) :
    NonUnitalSubalgebra K A :=
  (Submodule.span K {u}).toNonUnitalSubalgebra fun x y hx hy ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hu, smul_zero]
    exact Submodule.zero_mem _

/-- Underlying submodule of `spanSingletonSubalg hu`. -/
theorem toSubmodule_spanSingletonSubalg {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {u : A} (hu : u * u = 0) :
    (spanSingletonSubalg hu).toSubmodule = Submodule.span K {u} :=
  SetLike.coe_injective rfl

private theorem finrank_spanSingletonSubalg {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {u : A} (hu0 : u ≠ 0)
    (hu : u * u = 0) : Module.finrank K ↥(spanSingletonSubalg (K := K) hu) = 1 := by
  change Module.finrank K ↥(Submodule.span K {u}) = 1
  exact finrank_span_singleton hu0

/-- Every subalgebra whose underlying submodule is a two-sided ideal submodule is a quasi-ideal. -/
theorem isQuasiIdeal_of_isTwoSidedIdealSubmodule {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {U : NonUnitalSubalgebra K A} (hI : IsTwoSidedIdealSubmodule K U.toSubmodule) :
    IsQuasiIdeal K U := by
  intro V
  let S : NonUnitalSubalgebra K A :=
    { carrier := (U.toSubmodule ⊔ V.toSubmodule : Submodule K A)
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r _ hx ↦ (U.toSubmodule ⊔ V.toSubmodule).smul_mem r hx
      mul_mem' := fun {x y} hx hy ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
        rw [show (u₁ + v₁) * (u₂ + v₂) =
            (u₁ * u₂ + u₁ * v₂ + v₁ * u₂) + v₁ * v₂ by rw [add_mul, mul_add, mul_add]; abel]
        exact Submodule.mem_sup.mpr ⟨u₁ * u₂ + u₁ * v₂ + v₁ * u₂,
          U.add_mem (U.add_mem (U.mul_mem hu₁ hu₂) (hI.2 u₁ hu₁ v₂)) (hI.1 v₁ u₂ hu₂),
          v₁ * v₂, V.mul_mem hv₁ hv₂, rfl⟩ }
  exact le_antisymm (fun _ hx ↦ (sup_le (fun _ h ↦ Submodule.mem_sup_left h)
    (fun _ h ↦ Submodule.mem_sup_right h) : U ⊔ V ≤ S) hx)
    (sup_le (fun _ h ↦ NonUnitalAlgebra.mem_sup_left h)
      (fun _ h ↦ NonUnitalAlgebra.mem_sup_right h))

/-- Existence of a natural basis of `A` indexed by `Fin (Module.finrank K A)` whose structure
matrix is strictly upper triangular, for any finite-dimensional nilpotent evolution algebra. -/
theorem exists_strictlyUpperTriangular_fin_basis {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hEvo : IsEvolutionAlgebra K A) (hnil : IsNilpotent K A) :
    ∃ (b : Module.Basis (Fin (Module.finrank K A)) K A),
      IsNaturalBasis b ∧
      ∀ i j : Fin (Module.finrank K A), j ≤ i → structureMatrix b i j = 0 := by
  obtain ⟨s, b₀, hb₀⟩ := hEvo
  have : Finite s := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite s
  have hcard : Fintype.card s = Module.finrank K A := (Module.finrank_eq_card_basis b₀).symm
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b₀ hb₀).mp hnil
  let φ := e.trans (finCongr hcard)
  refine ⟨b₀.reindex φ, fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  · simp only [Module.Basis.reindex_apply]
    exact hb₀ _ _ fun h ↦ hij (φ.symm.injective h)
  · by_contra hne
    have hlt := he (φ.symm i) (φ.symm j) (by simpa [φ, structureMatrix_apply] using hne)
    have hlt' : i < j := by
      have : φ (φ.symm i) < φ (φ.symm j) := hlt
      simpa using this
    exact not_lt_of_ge hji hlt'

/-- Coordinatewise extensionality for `OfMatrix` on `Fin 3`. -/
theorem ofMatrix_ext3 {K : Type*} {ω : Matrix (Fin 3) (Fin 3) K}
    {x y : OfMatrix ω} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i; fin_cases i <;> assumption

/-- Coordinatewise extensionality for `OfMatrix` on `Fin 6`. -/
theorem ofMatrix_ext6 {K : Type*} {ω : Matrix (Fin 6) (Fin 6) K}
    {x y : OfMatrix ω} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) : x = y := by
  funext i; fin_cases i <;> assumption

end Helpers

/-! ### 1. Theorem 5.1 -/

section Theorem51
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private def tailSubmod {n : ℕ} (b : Module.Basis (Fin n) K A) (k : ℕ) : Submodule K A :=
  Submodule.span K {x : A | ∃ j : Fin n, k ≤ j.val ∧ x = b j}

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem mem_tailSubmod_iff {n : ℕ} (b : Module.Basis (Fin n) K A)
    (k : ℕ) (x : A) : x ∈ tailSubmod b k ↔ ∀ j : Fin n, j.val < k → b.repr x j = 0 := by
  refine ⟨fun hx j hj ↦ (Submodule.span_le.mpr fun _ ⟨l, hl, hxl⟩ ↦ by
    rw [hxl]; change b.coord j (b l) = 0
    rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne]
    intro h; have := congrArg Fin.val h; omega : tailSubmod b k ≤ LinearMap.ker (b.coord j)) hx,
    fun h0 ↦ ?_⟩
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hjk : k ≤ j.val
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjk, rfl⟩)
  · rw [h0 j (by omega), zero_smul]; exact Submodule.zero_mem _

private def tailSubalg {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) (k : ℕ) :
    NonUnitalSubalgebra K A :=
  (tailSubmod b k).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
    rw [mem_tailSubmod_iff] at hx hy ⊢
    intro j hj; rw [hb.mul_eq_sum_repr, map_sum]
    change Finsupp.applyAddHom j
      (∑ i ∈ (b.repr x).support, b.repr ((b.repr x i * b.repr y i) • (b i * b i))) = 0
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hik : i.val < k
    · simp [hx i hik]
    · simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
        ← structureMatrix_apply]
      rw [hup i j (Fin.le_def.mpr (by omega)), mul_zero]

private theorem tailSubalg_zero {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) :
    tailSubalg b hb hup 0 = ⊤ :=
  NonUnitalSubalgebra.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
    (mem_tailSubmod_iff b 0 x).mpr fun _ h ↦ by omega⟩

private theorem tailSubalg_eq_bot {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) {k : ℕ} (hk : n ≤ k) :
    tailSubalg b hb hup k = ⊥ :=
  le_bot_iff.mp fun x hx ↦ NonUnitalAlgebra.mem_bot.mpr (b.repr.injective (Finsupp.ext fun j ↦ by
    rw [map_zero, Finsupp.zero_apply]; exact (mem_tailSubmod_iff b k x).mp hx j (by omega)))

private theorem tailSubalg_succ_covBy {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) {k : ℕ} (hk : k < n) :
    tailSubalg b hb hup (k + 1) ⋖ tailSubalg b hb hup k := by
  have hle : tailSubalg b hb hup (k + 1) ≤ tailSubalg b hb hup k := fun x hx ↦
    (mem_tailSubmod_iff b k x).mpr fun j hj ↦ (mem_tailSubmod_iff b (k + 1) x).mp hx j (by omega)
  have hnot_mem : b ⟨k, hk⟩ ∉ tailSubalg b hb hup (k + 1) := fun hm ↦ by
    have h0 := (mem_tailSubmod_iff b (k + 1) (b ⟨k, hk⟩)).mp hm ⟨k, hk⟩ (by simp)
    simp [b.repr_self] at h0
  refine ⟨lt_of_le_of_ne hle fun heq ↦ hnot_mem (heq ▸
    (mem_tailSubmod_iff b k (b ⟨k, hk⟩)).mpr fun j hj ↦ by
      rw [b.repr_self, Finsupp.single_eq_of_ne]
      intro h; have := congrArg Fin.val h; simp at this; omega), fun Z h1 h2 ↦ ?_⟩
  obtain ⟨z, hzZ, hz_not⟩ : ∃ z ∈ Z, z ∉ tailSubalg b hb hup (k + 1) := by
    by_contra hall; push Not at hall; exact h1.ne (le_antisymm h1.le hall)
  have hz_k := (mem_tailSubmod_iff b k z).mp (h2.le hzZ)
  have hzk_ne : b.repr z ⟨k, hk⟩ ≠ 0 := fun h0 ↦ hz_not ((mem_tailSubmod_iff b (k + 1) z).mpr
    fun j hj ↦ if hjk : j.val = k then
      (by rw [show j = ⟨k, hk⟩ from Fin.ext hjk]; exact h0)
    else hz_k j (by omega))
  have hbk_mem : b ⟨k, hk⟩ ∈ Z := by
    have hdiff : z - b.repr z ⟨k, hk⟩ • b ⟨k, hk⟩ ∈ tailSubalg b hb hup (k + 1) := by
      change z - b.repr z ⟨k, hk⟩ • b ⟨k, hk⟩ ∈ tailSubmod b (k + 1)
      rw [mem_tailSubmod_iff]; intro j hj
      rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk; simp
      · have hjlt : j.val < k := by
          have : j.val ≠ k := fun h ↦ hjk (Fin.ext h); omega
        simp [hz_k j hjlt, Finsupp.single_eq_of_ne hjk]
    have hsmul : b.repr z ⟨k, hk⟩ • b ⟨k, hk⟩ ∈ Z := by
      have : b.repr z ⟨k, hk⟩ • b ⟨k, hk⟩ = z - (z - b.repr z ⟨k, hk⟩ • b ⟨k, hk⟩) := by abel
      rw [this]; exact Z.sub_mem hzZ (h1.le hdiff)
    simpa [inv_smul_smul₀ hzk_ne] using Z.smul_mem (b.repr z ⟨k, hk⟩)⁻¹ hsmul
  refine h2.ne (le_antisymm h2.le fun x hx ↦ ?_)
  have hx_k := (mem_tailSubmod_iff b k x).mp hx
  have hdiff : x - b.repr x ⟨k, hk⟩ • b ⟨k, hk⟩ ∈ tailSubalg b hb hup (k + 1) := by
    change x - b.repr x ⟨k, hk⟩ • b ⟨k, hk⟩ ∈ tailSubmod b (k + 1)
    rw [mem_tailSubmod_iff]; intro j hj
    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp
    · have hjlt : j.val < k := by
        have : j.val ≠ k := fun h ↦ hjk (Fin.ext h); omega
      simp [hx_k j hjlt, Finsupp.single_eq_of_ne hjk]
  have := Z.add_mem (h1.le hdiff) (Z.smul_mem (b.repr x ⟨k, hk⟩) hbk_mem)
  rwa [sub_add_cancel] at this

private theorem principalPow_tail_and_diag {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) (u : A) :
    ∀ r : ℕ, (hr : r < n) →
      principalPow u (r + 1) ∈ tailSubmod b r ∧
      b.repr (principalPow u (r + 1)) ⟨r, hr⟩ =
        if r = 0 then b.repr u ⟨0, hn⟩
        else (b.repr u ⟨0, hn⟩) ^ 2 *
          (∏ j : Fin (r - 1),
            b.repr u ⟨j.val + 1, by omega⟩ *
              structureMatrix b ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) *
          structureMatrix b ⟨r - 1, by omega⟩ ⟨r, hr⟩ := by
  intro r; induction r with
  | zero =>
    intro hr
    refine ⟨(mem_tailSubmod_iff b 0 u).mpr fun _ h ↦ by omega, ?_⟩
    simp [principalPow_one]
  | succ r ih =>
    intro hr
    obtain ⟨htail, hdiag⟩ := ih (by omega)
    rw [principalPow_succ u (by omega)]
    have hmem : principalPow u (r + 1) * u ∈ tailSubmod b (r + 1) := by
      rw [mem_tailSubmod_iff]; intro j hj
      rw [hb.mul_eq_sum_repr, map_sum]
      change Finsupp.applyAddHom j
        (∑ i ∈ (b.repr (principalPow u (r + 1))).support,
          b.repr ((b.repr (principalPow u (r + 1)) i * b.repr u i) • (b i * b i))) = 0
      rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hir : i.val < r
      · simp [(mem_tailSubmod_iff b r _).mp htail i hir]
      · simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
          ← structureMatrix_apply]
        rw [hup i j (Fin.le_def.mpr (by omega)), mul_zero]
    refine ⟨hmem, ?_⟩
    rw [hb.mul_eq_sum_repr, map_sum]
    change Finsupp.applyAddHom ⟨r + 1, hr⟩
      (∑ i ∈ (b.repr (principalPow u (r + 1))).support,
        b.repr ((b.repr (principalPow u (r + 1)) i * b.repr u i) • (b i * b i))) = _
    rw [map_sum]
    have hsingle : ∀ i ∈ (b.repr (principalPow u (r + 1))).support, i ≠ ⟨r, by omega⟩ →
        Finsupp.applyAddHom ⟨r + 1, hr⟩
          (b.repr ((b.repr (principalPow u (r + 1)) i * b.repr u i) • (b i * b i))) = 0 := by
      intro i _ hne
      by_cases hir : i.val < r
      · simp [(mem_tailSubmod_iff b r _).mp htail i hir]
      · have hgt : r < i.val := by have : i.val ≠ r := fun h ↦ hne (Fin.ext h); omega
        simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
          ← structureMatrix_apply]
        rw [hup i ⟨r + 1, hr⟩ (Fin.le_def.mpr (by dsimp; omega)), mul_zero]
    have hsum_eq : ∑ i ∈ (b.repr (principalPow u (r + 1))).support,
        Finsupp.applyAddHom ⟨r + 1, hr⟩
          (b.repr ((b.repr (principalPow u (r + 1)) i * b.repr u i) • (b i * b i))) =
        b.repr (principalPow u (r + 1)) ⟨r, by omega⟩ * b.repr u ⟨r, by omega⟩ *
          structureMatrix b ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by
      by_cases hsupp : (⟨r, by omega⟩ : Fin n) ∈ (b.repr (principalPow u (r + 1))).support
      · rw [Finset.sum_eq_single ⟨r, by omega⟩ hsingle (fun h ↦ (h hsupp).elim)]
        simp [structureMatrix_apply, mul_assoc]
      · rw [Finset.sum_eq_zero fun i hi ↦ hsingle i hi fun heq ↦ hsupp (heq ▸ hi)]
        have h0 := Finsupp.notMem_support_iff.mp hsupp
        simp [h0]
    rw [hsum_eq, hdiag]
    rcases r with _ | r
    · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_right_iff.mpr fun h ↦ by simp at h]
      have hprod0 : (∏ j : Fin (0 + 1 - 1),
          b.repr u ⟨j.val + 1, by omega⟩ *
            structureMatrix b ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) = 1 :=
        Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
      rw [hprod0, mul_one]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ by simp at h,
        ite_eq_right_iff.mpr fun h ↦ by simp at h]
      have hprod : (∏ j : Fin (r + 1 + 1 - 1),
          b.repr u ⟨j.val + 1, by omega⟩ *
            structureMatrix b ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) =
          (∏ j : Fin (r + 1 - 1),
            b.repr u ⟨j.val + 1, by omega⟩ *
              structureMatrix b ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) *
            (b.repr u ⟨r + 1, by omega⟩ *
              structureMatrix b ⟨r, by omega⟩ ⟨r + 1, by omega⟩) := by
        change (∏ j : Fin (r + 1),
            b.repr u ⟨j.val + 1, by omega⟩ *
              structureMatrix b ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) = _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rfl
      have h1 : (⟨r + 1 - 1, by omega⟩ : Fin n) = ⟨r, by omega⟩ := Fin.ext rfl
      have h2 : (⟨r + 1 + 1 - 1, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ := Fin.ext rfl
      rw [hprod, h1, h2]; ring

private theorem principalPow_eq_zero_of_ge {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) (u : A)
    {k : ℕ} (hk : n + 1 ≤ k) : principalPow u k = 0 := by
  have hn1 : principalPow u (n + 1) = 0 := by
    have hr := (principalPow_tail_and_diag hn b hb hup u (n - 1) (by omega)).1
    rw [show n - 1 + 1 = n by omega] at hr
    apply b.repr.injective; ext j; rw [map_zero, Finsupp.zero_apply]
    rw [principalPow_succ u (by omega), hb.mul_eq_sum_repr, map_sum]
    change Finsupp.applyAddHom j
      (∑ i ∈ (b.repr (principalPow u n)).support,
        b.repr ((b.repr (principalPow u n) i * b.repr u i) • (b i * b i))) = 0
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hin : i.val < n - 1
    · simp [(mem_tailSubmod_iff b (n - 1) _).mp hr i hin]
    · simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
        ← structureMatrix_apply]
      rw [hup i j (Fin.le_def.mpr (by omega)), mul_zero]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hn1
  | succ d ih =>
    rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega, principalPow_succ u (by omega),
      ih (by omega), zero_mul]

/-- **Theorem 5.1**: for an `n`-dimensional (`1 ≤ n`) nilpotent
evolution algebra `A` over a field `K`, maximum index of nilpotency, having a chain subalgebra
lattice of length `n`, distributivity of `NonUnitalSubalgebra K A`, and being spanned by the
principal powers of a single element are pairwise equivalent. -/
theorem isDistributiveLattice_subalgebra_tfae [FiniteDimensional K A]
    (hn : 1 ≤ Module.finrank K A) (hEvo : IsEvolutionAlgebra K A) (hnil : IsNilpotent K A) :
    List.TFAE [
      HasMaxNilpotencyIndex K A,
      (∀ U V : NonUnitalSubalgebra K A, U ≤ V ∨ V ≤ U) ∧
        ∃ c : List (NonUnitalSubalgebra K A),
          c.IsChain (· ⋖ ·) ∧ c.head? = some ⊥ ∧ c.getLast? = some ⊤ ∧
            c.length = Module.finrank K A + 1,
      IsDistribLattice (NonUnitalSubalgebra K A),
      ∃ u : A, Submodule.span K {x : A | ∃ k ≥ 1, x = principalPow u k} = ⊤
    ] := by
  set n := Module.finrank K A
  obtain ⟨b, hb, hup⟩ := exists_strictlyUpperTriangular_fin_basis (K := K) (A := A) hEvo hnil
  tfae_have 1 → 2 := fun hmax ↦ by
    refine ⟨fun U V ↦ ?_, ?_⟩
    · by_cases hU : U = ⊥
      · exact Or.inl (hU ▸ bot_le)
      · by_cases hV : V = ⊥
        · exact Or.inr (hV ▸ bot_le)
        · obtain ⟨k₁, hk₁⟩ := subalgebra_eq_span_tail_of_hasMaxNilpotencyIndex hn b hb hup hmax hU
          obtain ⟨k₂, hk₂⟩ := subalgebra_eq_span_tail_of_hasMaxNilpotencyIndex hn b hb hup hmax hV
          rcases le_total k₁ k₂ with h12 | h21
          · right; intro x hx
            change x ∈ V.toSubmodule at hx; rw [hk₂] at hx
            change x ∈ U.toSubmodule; rw [hk₁]
            refine Submodule.span_mono ?_ hx
            rintro _ ⟨j, hj, hy⟩; exact ⟨j, le_trans h12 hj, hy⟩
          · left; intro x hx
            change x ∈ U.toSubmodule at hx; rw [hk₁] at hx
            change x ∈ V.toSubmodule; rw [hk₂]
            refine Submodule.span_mono ?_ hx
            rintro _ ⟨j, hj, hy⟩; exact ⟨j, le_trans h21 hj, hy⟩
    · have hchain : ∀ m : ℕ, m ≤ n →
          ∃ c : List (NonUnitalSubalgebra K A),
            c.IsChain (· ⋖ ·) ∧ c.head? = some ⊥ ∧
              c.getLast? = some (tailSubalg b hb hup (n - m)) ∧ c.length = m + 1 := by
        intro m; induction m with
        | zero =>
          intro _
          refine ⟨[⊥], List.isChain_singleton ⊥, rfl, ?_, rfl⟩
          rw [Nat.sub_zero, tailSubalg_eq_bot b hb hup le_rfl]; rfl
        | succ m ih =>
          intro hm
          obtain ⟨c₀, hc₀, hh₀, hl₀, hlen₀⟩ := ih (by omega)
          have hcov := tailSubalg_succ_covBy b hb hup (k := n - (m + 1)) (by omega)
          rw [show n - (m + 1) + 1 = n - m by omega] at hcov
          refine ⟨c₀ ++ [tailSubalg b hb hup (n - (m + 1))],
            hc₀.append (List.isChain_singleton _) fun x hx y hy ↦ ?_,
            ?_, by simp, by simp [hlen₀]⟩
          · rw [hl₀, Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx hy; exact hcov
          · cases c₀ with
            | nil => simp at hh₀
            | cons _ _ => simpa using hh₀
      obtain ⟨c, hc, hh, hl, hlen⟩ := hchain n le_rfl
      rw [Nat.sub_self, tailSubalg_zero] at hl
      exact ⟨c, hc, hh, hl, hlen⟩
  tfae_have 2 → 3 := fun ⟨htot, _⟩ ↦
    { le_sup_inf := fun U V W ↦ by
        rcases htot V W with hVW | hWV
        · rw [inf_eq_left.mpr hVW]; exact inf_le_left
        · rw [inf_eq_right.mpr hWV]; exact inf_le_right }
  tfae_have 3 → 1 := fun hdist ↦ by
    rw [hasMaxNilpotencyIndex_iff_superdiag_ne_zero hn b hb hup]
    intro k hzero
    let k0 : Fin n := ⟨k.val, by omega⟩
    let k1 : Fin n := ⟨k.val + 1, by omega⟩
    have hsq_k0 : b k0 * b k0 ∈ tailSubmod b (k.val + 2) := by
      rw [mem_tailSubmod_iff]; intro j hj
      rw [mul_self_eq_sum_structureMatrix, map_sum]
      change Finsupp.applyAddHom j (∑ m : Fin n, b.repr (structureMatrix b k0 m • b m)) = 0
      rw [map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
      by_cases hmj : m = j
      · subst hmj
        by_cases hmk : m.val ≤ k.val
        · rw [hup k0 m (Fin.le_def.mpr hmk), zero_mul]
        · have hm1 : m = k1 := Fin.ext (by simp [k1]; omega)
          subst hm1; rw [hzero, zero_mul]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hmj), mul_zero]
    have hsq_k1 : b k1 * b k1 ∈ tailSubmod b (k.val + 2) := by
      rw [mem_tailSubmod_iff]; intro j hj
      rw [mul_self_eq_sum_structureMatrix, map_sum]
      change Finsupp.applyAddHom j (∑ m : Fin n, b.repr (structureMatrix b k1 m • b m)) = 0
      rw [map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
      by_cases hmj : m = j
      · subst hmj; rw [hup k1 m (Fin.le_def.mpr (by simp [k1]; omega)), zero_mul]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hmj), mul_zero]
    let T := tailSubmod b (k.val + 2)
    have hT_mul : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T := fun x hx y hy ↦
      (tailSubalg b hb hup (k.val + 2)).mul_mem hx hy
    have hT_left : ∀ x ∈ T, b k0 * x = 0 := fun x hx ↦ by
      rw [hb.mul_eq_sum_repr]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hik : i = k0
      · subst hik; rw [(mem_tailSubmod_iff b (k.val + 2) x).mp hx k0 (by simp [k0]),
          mul_zero, zero_smul]
      · simp [b.repr_self, Ne.symm hik]
    have hT_left1 : ∀ x ∈ T, b k1 * x = 0 := fun x hx ↦ by
      rw [hb.mul_eq_sum_repr]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hik : i = k1
      · subst hik; rw [(mem_tailSubmod_iff b (k.val + 2) x).mp hx k1 (by simp [k1]),
          mul_zero, zero_smul]
      · simp [b.repr_self, Ne.symm hik]
    let mkExt (v : A) (hv_sq : v * v ∈ T) (hvT : ∀ x ∈ T, v * x = 0) :
        NonUnitalSubalgebra K A :=
      (Submodule.span K {v} ⊔ T).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨_, hx1, t1, ht1, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨_, hy1, t2, ht2, rfl⟩
        rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy1 with ⟨c, rfl⟩
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, hvT t2 ht2, smul_zero, mul_smul_comm, hb.comm t1 v, hvT t1 ht1,
          smul_zero]
        exact Submodule.mem_sup_right
          (T.add_mem (T.add_mem (T.smul_mem _ hv_sq) (T.zero_mem))
            (T.add_mem (T.zero_mem) (hT_mul t1 ht1 t2 ht2)))
    let U := mkExt (b k0) hsq_k0 hT_left
    let V := mkExt (b k1) hsq_k1 hT_left1
    let W := mkExt (b k0 + b k1)
      (by rw [add_mul, mul_add, mul_add, hb k0 k1 (by simp [k0, k1, Fin.ext_iff]),
            hb k1 k0 (by simp [k0, k1, Fin.ext_iff]), add_zero, zero_add]
          exact T.add_mem hsq_k0 hsq_k1)
      (fun x hx ↦ by rw [add_mul, hT_left x hx, hT_left1 x hx, add_zero])
    have hVW : V ⊓ W ≤ U := by
      intro x ⟨hxV, hxW⟩
      rcases Submodule.mem_sup.mp hxV with ⟨_, hx1, t1, ht1, hx_eq1⟩
      rcases Submodule.mem_sup.mp hxW with ⟨_, hx2, t2, ht2, hx_eq2⟩
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx2 with ⟨c, rfl⟩
      have hne01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
      have ht1_0 : b.repr t1 k0 = 0 :=
        (mem_tailSubmod_iff b (k.val + 2) t1).mp ht1 k0 (by simp [k0])
      have ht2_0 : b.repr t2 k0 = 0 :=
        (mem_tailSubmod_iff b (k.val + 2) t2).mp ht2 k0 (by simp [k0])
      have hcoord0 := congrArg (fun z ↦ b.repr z k0) (hx_eq1.trans hx_eq2.symm)
      simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, ht1_0, ht2_0, Finsupp.single_eq_of_ne hne01,
        Finsupp.single_eq_same, mul_zero, mul_one, add_zero] at hcoord0
      rw [← hx_eq2, ← hcoord0, zero_smul, zero_add]
      exact Submodule.mem_sup_right ht2
    have hU_sup : U ⊔ (V ⊓ W) = U := sup_eq_left.mpr hVW
    have hk1_UV : b k1 ∈ U ⊔ V :=
      NonUnitalAlgebra.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    have hk1_UW : b k1 ∈ U ⊔ W := by
      have hk0_mem : b k0 ∈ U ⊔ W :=
        NonUnitalAlgebra.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      have hk01_mem : b k0 + b k1 ∈ U ⊔ W :=
        NonUnitalAlgebra.mem_sup_right
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      simpa using (U ⊔ W).sub_mem hk01_mem hk0_mem
    have hk1_in_U : b k1 ∈ U := by
      have hmem : b k1 ∈ (U ⊔ V) ⊓ (U ⊔ W) := ⟨hk1_UV, hk1_UW⟩
      have hle := hdist.le_sup_inf U V W hmem
      rwa [hU_sup] at hle
    rcases Submodule.mem_sup.mp hk1_in_U with ⟨_, hx1, t1, ht1, hk1_eq⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, rfl⟩
    have hne10 : k1 ≠ k0 := by simp [k0, k1, Fin.ext_iff]
    have ht1_1 : b.repr t1 k1 = 0 :=
      (mem_tailSubmod_iff b (k.val + 2) t1).mp ht1 k1 (by simp [k1])
    have hcoord1 := congrArg (fun z ↦ b.repr z k1) hk1_eq
    simp only [map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, ht1_1, Finsupp.single_eq_of_ne hne10,
      Finsupp.single_eq_same, mul_zero, add_zero] at hcoord1
    exact zero_ne_one hcoord1
  tfae_have 4 → 1 := fun ⟨u, hspan⟩ ↦ by
    rw [hasMaxNilpotencyIndex_iff_superdiag_ne_zero hn b hb hup]
    intro i hi0
    have hpn_zero : principalPow u n = 0 := by
      obtain ⟨_, hdiag⟩ := principalPow_tail_and_diag hn b hb hup u (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at hdiag
      have hcoord_n : b.repr (principalPow u n) ⟨n - 1, by omega⟩ = 0 := by
        rw [hdiag]
        have hi_lt := i.isLt
        rcases (show n - 1 = 0 ∨ 1 ≤ n - 1 by omega) with h0 | h1
        · omega
        · simp only [show n - 1 ≠ 0 by omega, ↓reduceIte]
          by_cases hilast : i.val = n - 2
          · have hidx : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hidx2 : (⟨n - 1, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hidx, hidx2, hi0, mul_zero]
          · have hprod0 : (∏ j : Fin (n - 1 - 1),
                b.repr u ⟨j.val + 1, by omega⟩ *
                  structureMatrix b ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ ⟨i.val, by omega⟩)
                (by dsimp only; rw [hi0, mul_zero])
            rw [hprod0, mul_zero, zero_mul]
      have htail_n := (principalPow_tail_and_diag hn b hb hup u (n - 1) (by omega)).1
      rw [show n - 1 + 1 = n by omega] at htail_n
      apply b.repr.injective; ext j; rw [map_zero, Finsupp.zero_apply]
      by_cases hj : j = ⟨n - 1, by omega⟩
      · exact hj ▸ hcoord_n
      · exact (mem_tailSubmod_iff b (n - 1) _).mp htail_n j
          (by have : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext h); omega)
    have hsub_le : Submodule.span K {x : A | ∃ k ≥ 1, x = principalPow u k} ≤
        Submodule.span K (Set.range fun r : Fin (n - 1) ↦ principalPow u (r.val + 1)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      by_cases hkn : k < n
      · exact Submodule.subset_span ⟨⟨k - 1, by omega⟩, by simp [Nat.sub_add_cancel hk]⟩
      · have hge : ∀ d : ℕ, principalPow u (n + d) = 0 := by
          intro d; induction d with
          | zero => simpa using hpn_zero
          | succ d ih =>
            rw [show n + (d + 1) = (n + d) + 1 by omega, principalPow_succ u (by omega), ih,
              zero_mul]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
        rw [hge d]; exact Submodule.zero_mem _
    rw [hspan] at hsub_le
    have hle_dim := Submodule.finrank_mono hsub_le
    rw [finrank_top] at hle_dim
    classical
    have hspan_le := finrank_span_le_card (R := K)
      (s := Set.range fun r : Fin (n - 1) ↦ principalPow u (r.val + 1))
    rw [Set.toFinset_card] at hspan_le
    have hcard_le : Fintype.card
        (Set.range fun r : Fin (n - 1) ↦ principalPow u (r.val + 1)) ≤ n - 1 := by
      simpa using Fintype.card_range_le (fun r : Fin (n - 1) ↦ principalPow u (r.val + 1))
    have hi_lt := i.isLt
    omega
  tfae_have 1 → 4 := fun hmax ↦ by
    have hsup := (hasMaxNilpotencyIndex_iff_superdiag_ne_zero hn b hb hup).mp hmax
    let u : A := ∑ j : Fin n, b j
    refine ⟨u, eq_top_iff.mpr fun x _ ↦ ?_⟩
    rw [← b.sum_repr x]
    suffices hbasis : ∀ d : ℕ, d < n →
        b ⟨n - 1 - d, by omega⟩ ∈ Submodule.span K {y : A | ∃ k ≥ 1, y = principalPow u k} by
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      have hj_eq : j = ⟨n - 1 - (n - 1 - j.val), by omega⟩ := Fin.ext (by simp; omega)
      rw [hj_eq]; exact hbasis (n - 1 - j.val) (by omega)
    intro d
    refine Nat.strong_induction_on (motive := fun d ↦ d < n →
      b ⟨n - 1 - d, by omega⟩ ∈ Submodule.span K {y : A | ∃ k ≥ 1, y = principalPow u k}) d
      fun d ih hd ↦ ?_
    rcases d with _ | d
    · let r := n - 1
      obtain ⟨htail, hdiag⟩ := principalPow_tail_and_diag hn b hb hup u r (by omega)
      have hcoord_ne : b.repr (principalPow u (r + 1)) ⟨r, by omega⟩ ≠ 0 := by
        rw [hdiag]
        have hu_coord : ∀ m : Fin n, b.repr u m = 1 := fun m ↦ by
          simp [u, b.repr_self, Finsupp.single_apply]
        rcases (show r = 0 ∨ 1 ≤ r by omega) with hr0 | hr1
        · simp [hr0, hu_coord]
        · simp only [show r ≠ 0 by omega, ↓reduceIte, hu_coord, one_pow, one_mul]
          have hlast := hsup ⟨r - 1, by omega⟩
          rw [show (⟨(⟨r - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) =
            ⟨r, by omega⟩ from Fin.ext (by dsimp; omega)] at hlast
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hsup ⟨j.val, by omega⟩) hlast
      have hvec : principalPow u (r + 1) =
          b.repr (principalPow u (r + 1)) ⟨r, by omega⟩ • b ⟨r, by omega⟩ := by
        apply b.repr.injective; ext j
        rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul]
        by_cases hj : j = ⟨r, by omega⟩
        · subst hj; simp
        · have hjlt : j.val < r := by
            have : j.val ≠ r := fun h ↦ hj (Fin.ext h); omega
          simp [(mem_tailSubmod_iff b r _).mp htail j hjlt, Finsupp.single_eq_of_ne hj]
      have hmem : principalPow u (r + 1) ∈
          Submodule.span K {y : A | ∃ k ≥ 1, y = principalPow u k} :=
        Submodule.subset_span ⟨r + 1, by omega, rfl⟩
      rw [hvec] at hmem
      have hres := (Submodule.span K {y : A | ∃ k ≥ 1, y = principalPow u k}).smul_mem
        (b.repr (principalPow u (r + 1)) ⟨r, by omega⟩)⁻¹ hmem
      rw [inv_smul_smul₀ hcoord_ne] at hres
      simpa [r] using hres
    · let r := n - 1 - (d + 1)
      obtain ⟨htail, hdiag⟩ := principalPow_tail_and_diag hn b hb hup u r (by omega)
      have hcoord_ne : b.repr (principalPow u (r + 1)) ⟨r, by omega⟩ ≠ 0 := by
        rw [hdiag]
        have hu_coord : ∀ m : Fin n, b.repr u m = 1 := fun m ↦ by
          simp [u, b.repr_self, Finsupp.single_apply]
        rcases (show r = 0 ∨ 1 ≤ r by omega) with hr0 | hr1
        · simp [hr0, hu_coord]
        · simp only [show r ≠ 0 by omega, ↓reduceIte, hu_coord, one_pow, one_mul]
          have hlast := hsup ⟨r - 1, by omega⟩
          rw [show (⟨(⟨r - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) =
            ⟨r, by omega⟩ from Fin.ext (by dsimp; omega)] at hlast
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hsup ⟨j.val, by omega⟩) hlast
      let S := Submodule.span K {y : A | ∃ k ≥ 1, y = principalPow u k}
      have hmem_pow : principalPow u (r + 1) ∈ S :=
        Submodule.subset_span ⟨r + 1, by omega, rfl⟩
      let rem := ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ r < m.val),
        b.repr (principalPow u (r + 1)) m • b m
      have hrem_mem : rem ∈ S := by
        refine Submodule.sum_mem S fun m hm ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, r] at hm
        let d' := n - 1 - m.val
        have hm_eq : m = ⟨n - 1 - d', by omega⟩ := Fin.ext (by simp [d']; omega)
        rw [hm_eq]; exact S.smul_mem _ (ih d' (by omega) (by omega))
      have hdecomp : principalPow u (r + 1) =
          b.repr (principalPow u (r + 1)) ⟨r, by omega⟩ • b ⟨r, by omega⟩ + rem := by
        conv_lhs => rw [← b.sum_repr (principalPow u (r + 1))]
        have huniv : Finset.univ =
            insert (⟨r, by omega⟩ : Fin n) (Finset.univ.filter (fun m : Fin n ↦ r < m.val)) ∪
            Finset.univ.filter (fun m : Fin n ↦ m.val < r) := by
          ext m; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
            Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
        rw [huniv, Finset.sum_union, Finset.sum_insert, add_assoc]
        · have hlt0 : ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m.val < r),
              b.repr (principalPow u (r + 1)) m • b m = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rw [(mem_tailSubmod_iff b r _).mp htail m hm, zero_smul]
          rw [hlt0, add_zero]
        · simp
        · rw [Finset.disjoint_left]; intro m hm1 hm2
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff] at hm1 hm2; omega
      have hsmul : b.repr (principalPow u (r + 1)) ⟨r, by omega⟩ • b ⟨r, by omega⟩ ∈ S := by
        have : b.repr (principalPow u (r + 1)) ⟨r, by omega⟩ • b ⟨r, by omega⟩ =
            principalPow u (r + 1) - rem := eq_sub_of_add_eq hdecomp.symm
        rw [this]; exact S.sub_mem hmem_pow hrem_mem
      have hres := S.smul_mem (b.repr (principalPow u (r + 1)) ⟨r, by omega⟩)⁻¹ hsmul
      rwa [inv_smul_smul₀ hcoord_ne] at hres
  tfae_finish

end Theorem51

/-! ### 2. Example 5.2 -/

section Example52

/-- Structure matrix of **Example 5.2**: `e₁² = 2e₁ + 2e₂ + 4e₃`,
`e₂² = 2e₁ + 2e₂`, `e₃² = -4e₁ - 4e₂ - 4e₃`. -/
def example52Matrix (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 2 | 0, 1 => 2 | 0, 2 => 4
    | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 0
    | 2, 0 => -4 | 2, 1 => -4 | 2, 2 => -4
    | _, _ => 0

private theorem example52_mul_apply {K : Type*} [CommRing K]
    (x y : OfMatrix (example52Matrix K)) :
    (x * y) 0 = 2 * (x 0 * y 0) + 2 * (x 1 * y 1) - 4 * (x 2 * y 2) ∧
    (x * y) 1 = 2 * (x 0 * y 0) + 2 * (x 1 * y 1) - 4 * (x 2 * y 2) ∧
    (x * y) 2 = 4 * (x 0 * y 0) - 4 * (x 2 * y 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [ofMatrix_mul_apply, Fin.sum_univ_three]; simp [example52Matrix]; ring)

private theorem example52_mul_eq {K : Type*} [CommRing K]
    (x y : OfMatrix (example52Matrix K)) :
    let e := stdBasis (example52Matrix K)
    x * y = (x * y) 0 • (e 0 + e 1) + (x * y) 2 • e 2 := by
  intro e
  obtain ⟨h0, h1, _⟩ := example52_mul_apply x y
  apply ofMatrix_ext3
  · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
  · rw [h0, h1]; simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
  · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]

private theorem example52_isSolvable {K : Type*} [Field K] :
    IsSolvable K (OfMatrix (example52Matrix K)) := by
  refine ⟨3, le_bot_iff.mp ?_⟩
  let e := stdBasis (example52Matrix K)
  have h1 : derivedSeries K (OfMatrix (example52Matrix K)) 1 ≤
      Submodule.span K {e 0 + e 1, e 2} := by
    rw [derivedSeries_succ, derivedSeries_zero, mulSubmodule_le_iff]
    intro x _ y _
    rw [example52_mul_eq x y]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have h2 : derivedSeries K (OfMatrix (example52Matrix K)) 2 ≤
      Submodule.span K ({e 0 + e 1 + e 2} : Set _) := by
    rw [derivedSeries_succ]
    refine le_trans (mulSubmodule_mono h1 h1) (mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)
    rw [Submodule.mem_span_pair] at hx hy
    rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
    obtain ⟨h0, h1', h2'⟩ := example52_mul_apply
      (a₁ • (e 0 + e 1) + b₁ • e 2) (a₂ • (e 0 + e 1) + b₂ • e 2)
    simp only [ofMatrix_add_apply, ofMatrix_smul_apply, e, stdBasis_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1' h2'
    have heq02 : ((a₁ • (e 0 + e 1) + b₁ • e 2) * (a₂ • (e 0 + e 1) + b₂ • e 2)) 0 =
        ((a₁ • (e 0 + e 1) + b₁ • e 2) * (a₂ • (e 0 + e 1) + b₂ • e 2)) 2 := by
      rw [h0, h2']; ring
    rw [Submodule.mem_span_singleton]
    refine ⟨((a₁ • (e 0 + e 1) + b₁ • e 2) * (a₂ • (e 0 + e 1) + b₂ • e 2)) 0, ?_⟩
    apply ofMatrix_ext3
    · simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
    · rw [h0, h1']
      simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
    · rw [← heq02]
      simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
  rw [derivedSeries_succ]
  refine le_trans (mulSubmodule_mono h2 h2) (mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [Submodule.mem_bot, smul_mul_assoc, mul_smul_comm]
  obtain ⟨h0, h1', h2'⟩ := example52_mul_apply (e 0 + e 1 + e 2) (e 0 + e 1 + e 2)
  have hzero : (e 0 + e 1 + e 2) * (e 0 + e 1 + e 2) = 0 := by
    apply ofMatrix_ext3
    · rw [h0]; simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring
    · rw [h1']; simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring
    · rw [h2']; simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq]
  rw [hzero, smul_zero, smul_zero]

/-- **Example 5.2, part 1**: over any field `K` with `ringChar K ≠ 2`,
`OfMatrix (example52Matrix K)` has maximum index of solvability (`4`). -/
theorem hasMaxSolvabilityIndex_example52Matrix {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    HasMaxSolvabilityIndex K (OfMatrix (example52Matrix K)) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have : FiniteDimensional K (OfMatrix (example52Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  rw [hasMaxSolvabilityIndex_iff_finrank_squareSubmodule (isEvolutionAlgebra_ofMatrix _)
    example52_isSolvable (by rw [finrank_ofMatrix, Fintype.card_fin]; decide),
    finrank_ofMatrix, Fintype.card_fin]
  let e := stdBasis (example52Matrix K)
  have hsq : squareSubmodule K (OfMatrix (example52Matrix K)) =
      Submodule.span K {e 0 + e 1, e 2} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [squareSubmodule_def, mulSubmodule_le_iff]; intro x _ y _
      rw [example52_mul_eq x y, Submodule.mem_span_pair]
      exact ⟨(x * y) 0, (x * y) 2, rfl⟩
    · have h11 : e 1 * e 1 = (2 : K) • (e 0 + e 1) := by
        apply ofMatrix_ext3 <;>
          (dsimp only [e]; rw [stdBasis_mul_self]
           simp [ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
           simp [example52Matrix])
      have h00 : e 0 * e 0 = (2 : K) • (e 0 + e 1) + (4 : K) • e 2 := by
        apply ofMatrix_ext3 <;>
          (dsimp only [e]; rw [stdBasis_mul_self]
           simp [ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
           simp [example52Matrix])
      rintro _ (rfl | rfl)
      · have hmem := mul_mem_squareSubmodule (R := K) (e 1) (e 1)
        rw [h11] at hmem
        simpa [inv_smul_smul₀ h2] using
          (squareSubmodule K (OfMatrix (example52Matrix K))).smul_mem (2 : K)⁻¹ hmem
      · have hdiff : e 0 * e 0 - e 1 * e 1 = (4 : K) • e 2 := by rw [h00, h11]; abel
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by ring
          rw [this]; exact mul_ne_zero h2 h2
        have hmem := (squareSubmodule K (OfMatrix (example52Matrix K))).sub_mem
          (mul_mem_squareSubmodule (R := K) (e 0) (e 0))
          (mul_mem_squareSubmodule (R := K) (e 1) (e 1))
        rw [hdiff] at hmem
        simpa [inv_smul_smul₀ h4] using
          (squareSubmodule K (OfMatrix (example52Matrix K))).smul_mem (4 : K)⁻¹ hmem
  have hli : LinearIndependent K ![e 0 + e 1, e 2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ofMatrix_add_apply,
      ofMatrix_smul_apply, e, stdBasis_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, mul_one, mul_zero, ofMatrix_zero_apply] at hc0 hc2
    intro i; fin_cases i <;> assumption
  have hdim2 : Module.finrank K ↥(Submodule.span K {e 0 + e 1, e 2}) = 2 := by
    have hrng : Set.range ![e 0 + e 1, e 2] = {e 0 + e 1, e 2} := by ext x; simp [or_comm]
    have h := finrank_span_eq_card hli
    rwa [hrng, Fintype.card_fin] at h
  rw [hsq, hdim2]

/-- **Example 5.2, part 2**: classification of all one-dimensional subalgebras of
`OfMatrix (example52Matrix K)` over any field `K` with `ringChar K ≠ 2`. -/
theorem finrank_one_subalgebra_example52Matrix_iff {K : Type*} [Field K] (hchar : ringChar K ≠ 2)
    (U : NonUnitalSubalgebra K (OfMatrix (example52Matrix K))) :
    Module.finrank K ↥U = 1 ↔
      let e := stdBasis (example52Matrix K)
      U.toSubmodule = Submodule.span K {e 0 + e 1 + e 2} ∨
      U.toSubmodule = Submodule.span K {e 0 - e 1 + e 2} ∨
      U.toSubmodule = Submodule.span K {e 0 + e 1 - e 2} ∨
      U.toSubmodule = Submodule.span K {e 0 - e 1 - e 2} := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  dsimp only
  let e := stdBasis (example52Matrix K)
  constructor
  · intro hdim1
    have : FiniteDimensional K (OfMatrix (example52Matrix K)) :=
      Module.Finite.equiv (ofMatrixEquiv _).symm
    have : FiniteDimensional K ↥U :=
      FiniteDimensional.of_injective U.toSubmodule.subtype Subtype.val_injective
    have : Nontrivial ↥U := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank K ↥U)
    obtain ⟨⟨u, huU⟩, hu_ne⟩ := exists_ne (0 : ↥U)
    have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    have hdim1' : Module.finrank K ↥U.toSubmodule = 1 := hdim1
    have hspan_u : U.toSubmodule = Submodule.span K {u} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU))
        (by rw [finrank_span_singleton hu0]; exact hdim1'.symm)).symm
    have huu : u * u ∈ U.toSubmodule := U.mul_mem huU huU
    rw [hspan_u] at huu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp huu
    obtain ⟨m0, m1, m2⟩ := example52_mul_apply u u
    have hc0 : c * u 0 = 2 * (u 0 * u 0) + 2 * (u 1 * u 1) - 4 * (u 2 * u 2) := by
      simpa [ofMatrix_smul_apply, m0] using congrFun hc 0
    have hc1 : c * u 1 = 2 * (u 0 * u 0) + 2 * (u 1 * u 1) - 4 * (u 2 * u 2) := by
      simpa [ofMatrix_smul_apply, m1] using congrFun hc 1
    have hc2 : c * u 2 = 4 * (u 0 * u 0) - 4 * (u 2 * u 2) := by
      simpa [ofMatrix_smul_apply, m2] using congrFun hc 2
    by_cases hc_zero : c = 0
    · rw [hc_zero, zero_mul] at hc0 hc1 hc2
      have hxz : (u 0 - u 2) * (u 0 + u 2) = 0 := by
        have h : 4 * ((u 0 - u 2) * (u 0 + u 2)) = 0 := by linear_combination -hc2
        exact (mul_eq_zero.mp h).resolve_left h4
      have hyz : (u 1 - u 2) * (u 1 + u 2) = 0 := by
        have h : 2 * ((u 1 - u 2) * (u 1 + u 2)) + 2 * ((u 0 - u 2) * (u 0 + u 2)) = 0 := by
          linear_combination -hc0
        rw [hxz, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      have hu2_ne : u 2 ≠ 0 := by
        intro hz2
        rw [hz2, sub_zero, add_zero, mul_self_eq_zero] at hxz hyz
        exact hu0 (ofMatrix_ext3 hxz hyz hz2)
      have mk_span (v : OfMatrix (example52Matrix K)) (k : K) (hk : k ≠ 0) (hv : u = k • v) :
          U.toSubmodule = Submodule.span K {v} := by
        rw [hspan_u, hv]
        refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        simpa [inv_smul_smul₀ hk] using
          (Submodule.span K {k • v}).smul_mem k⁻¹ (Submodule.mem_span_singleton_self _)
      rcases mul_eq_zero.mp hxz with h0m | h0p <;> rcases mul_eq_zero.mp hyz with h1m | h1p
      · left; exact mk_span (e 0 + e 1 + e 2) (u 2) hu2_ne (ofMatrix_ext3
          (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
              linear_combination h0m)
          (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
              linear_combination h1m)
          (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]))
      · right; left; exact mk_span (e 0 - e 1 + e 2) (u 2) hu2_ne (ofMatrix_ext3
          (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
              linear_combination h0m)
          (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
              linear_combination h1p)
          (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]))
      · right; right; right; exact mk_span (e 0 - e 1 - e 2) (-u 2) (neg_ne_zero.mpr hu2_ne)
          (ofMatrix_ext3
            (by simp [e, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
                linear_combination h0p)
            (by simp [e, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
                linear_combination h1m)
            (by simp [e, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]))
      · right; right; left; exact mk_span (e 0 + e 1 - e 2) (-u 2) (neg_ne_zero.mpr hu2_ne)
          (ofMatrix_ext3
            (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
                linear_combination h0p)
            (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
                linear_combination h1p)
            (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply,
                  Fin.reduceEq]))
    · exfalso
      have hu01 : u 0 = u 1 := by
        have h : c * (u 0 - u 1) = 0 := by linear_combination hc0 - hc1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc_zero)
      have hu02 : u 0 = u 2 := by
        have h : c * (u 0 - u 2) = 0 := by
          rw [← hu01] at hc0; linear_combination hc0 - hc2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc_zero)
      rw [← hu02] at hc2
      have hcu0 : c * u 0 = 0 := by linear_combination hc2
      have hz0 : u 0 = 0 := (mul_eq_zero.mp hcu0).resolve_left hc_zero
      exact hu0 (ofMatrix_ext3 hz0 (hu01.symm.trans hz0) (hu02.symm.trans hz0))
  · have h_of_span (v : OfMatrix (example52Matrix K)) (hv0 : v 0 ≠ 0) (hvsq : v * v = 0)
        (hU : U.toSubmodule = Submodule.span K {v}) : Module.finrank K ↥U = 1 := by
      have hv_ne : v ≠ 0 := fun h ↦ hv0 (by simp [h, ofMatrix_zero_apply])
      have hdim_span : Module.finrank K ↥(Submodule.span K {v}) = 1 := finrank_span_singleton hv_ne
      rw [← hU] at hdim_span; exact hdim_span
    rintro (h1 | h2' | h3 | h4')
    · exact h_of_span (e 0 + e 1 + e 2) (by simp [e, ofMatrix_add_apply, Fin.reduceEq])
        (ofMatrix_ext3
          (by rw [(example52_mul_apply _ _).1]
              simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
          (by rw [(example52_mul_apply _ _).2.1]
              simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
          (by rw [(example52_mul_apply _ _).2.2]
              simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq])) h1
    · exact h_of_span (e 0 - e 1 + e 2)
        (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, Fin.reduceEq])
        (ofMatrix_ext3
          (by rw [(example52_mul_apply _ _).1]
              simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]
              ring)
          (by rw [(example52_mul_apply _ _).2.1]
              simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]
              ring)
          (by rw [(example52_mul_apply _ _).2.2]
              simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply,
                Fin.reduceEq])) h2'
    · exact h_of_span (e 0 + e 1 - e 2)
        (by simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, Fin.reduceEq])
        (ofMatrix_ext3
          (by rw [(example52_mul_apply _ _).1]
              simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]
              ring)
          (by rw [(example52_mul_apply _ _).2.1]
              simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]
              ring)
          (by rw [(example52_mul_apply _ _).2.2]
              simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply,
                Fin.reduceEq])) h3
    · exact h_of_span (e 0 - e 1 - e 2)
        (by simp [e, ofMatrix_sub_apply, Fin.reduceEq])
        (ofMatrix_ext3
          (by rw [(example52_mul_apply _ _).1]
              simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
          (by rw [(example52_mul_apply _ _).2.1]
              simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
          (by rw [(example52_mul_apply _ _).2.2]
              simp [e, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq])) h4'

/-- **Example 5.2, part 3**: characterization of the unique two-dimensional
subalgebra `span {e₁ + e₂, e₃}` over any field `K` with `ringChar K ≠ 2` and `ringChar K ≠ 3`. -/
theorem finrank_two_subalgebra_example52Matrix_iff {K : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) (hchar3 : ringChar K ≠ 3)
    (U : NonUnitalSubalgebra K (OfMatrix (example52Matrix K))) :
    Module.finrank K ↥U = 2 ↔
      let e := stdBasis (example52Matrix K)
      U.toSubmodule = Submodule.span K {e 0 + e 1, e 2} := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar2
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_ringChar_ne_three hchar3
  have : FiniteDimensional K (OfMatrix (example52Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  dsimp only
  let e := stdBasis (example52Matrix K)
  let M : Submodule K (OfMatrix (example52Matrix K)) := Submodule.span K {e 0 + e 1, e 2}
  have hli : LinearIndependent K ![e 0 + e 1, e 2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congrFun hg 0; have hc2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ofMatrix_add_apply,
      ofMatrix_smul_apply, e, stdBasis_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, mul_one, mul_zero, ofMatrix_zero_apply] at hc0 hc2
    intro i; fin_cases i <;> assumption
  have hM_dim : Module.finrank K ↥M = 2 := by
    have hrng : Set.range ![e 0 + e 1, e 2] = {e 0 + e 1, e 2} := by ext x; simp [or_comm]
    have h := finrank_span_eq_card hli
    change Module.finrank K ↥(Submodule.span K {e 0 + e 1, e 2}) = 2
    rwa [hrng, Fintype.card_fin] at h
  constructor
  · intro hdim2
    have hU_dim : Module.finrank K ↥U.toSubmodule = 2 := hdim2
    by_contra hne
    have hnot_le : ¬ (M ≤ U.toSubmodule) := fun hle ↦
      hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hM_dim, hU_dim])).symm
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule M
    have hsup_le : Module.finrank K ↥(U.toSubmodule ⊔ M) ≤ 3 := by
      have := Submodule.finrank_le (U.toSubmodule ⊔ M)
      rwa [finrank_ofMatrix, Fintype.card_fin] at this
    have hinf_lt : Module.finrank K ↥(U.toSubmodule ⊓ M) < 2 := by
      by_contra hge
      exact hnot_le ((Submodule.eq_of_le_of_finrank_eq (inf_le_right : U.toSubmodule ⊓ M ≤ M)
        (by have := Submodule.finrank_mono (inf_le_right : U.toSubmodule ⊓ M ≤ M); omega)) ▸
        inf_le_left)
    have hinf_dim : Module.finrank K ↥(U.toSubmodule ⊓ M) = 1 := by omega
    let W : NonUnitalSubalgebra K (OfMatrix (example52Matrix K)) :=
      (U.toSubmodule ⊓ M).toNonUnitalSubalgebra fun {x y} hx hy ↦
        ⟨U.mul_mem hx.1 hy.1, by
          change x * y ∈ Submodule.span K {e 0 + e 1, e 2}
          rw [example52_mul_eq x y, Submodule.mem_span_pair]; exact ⟨(x * y) 0, (x * y) 2, rfl⟩⟩
    obtain ⟨v, hvU, hv_not_M⟩ : ∃ v ∈ U, v ∉ M := by
      by_contra hall; push Not at hall
      exact hne (Submodule.eq_of_le_of_finrank_eq hall (by rw [hU_dim, hM_dim]))
    have hv01 : v 0 ≠ v 1 := fun heq ↦ hv_not_M (Submodule.mem_span_pair.mpr ⟨v 0, v 2,
      ofMatrix_ext3
        (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq])
        (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq, heq])
        (by simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq])⟩)
    have hW1 : W.toSubmodule = Submodule.span K {e 0 + e 1 + e 2} ∨
        W.toSubmodule = Submodule.span K {e 0 - e 1 + e 2} ∨
        W.toSubmodule = Submodule.span K {e 0 + e 1 - e 2} ∨
        W.toSubmodule = Submodule.span K {e 0 - e 1 - e 2} :=
      (finrank_one_subalgebra_example52Matrix_iff hchar2 W).mp hinf_dim
    have hW_sub_M : ∀ x ∈ W, x 0 = x 1 := fun x hx ↦ by
      rcases Submodule.mem_span_pair.mp hx.2 with ⟨a, b, rfl⟩
      simp [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
    have hvv_in_W : v * v ∈ W := ⟨U.mul_mem hvU hvU, by
      change v * v ∈ Submodule.span K {e 0 + e 1, e 2}
      rw [example52_mul_eq v v, Submodule.mem_span_pair]; exact ⟨(v * v) 0, (v * v) 2, rfl⟩⟩
    have hcase_pm1 (s : K) (hs : s = 1 ∨ s = -1)
        (hW_eq : W.toSubmodule = Submodule.span K {e 0 + e 1 + s • e 2}) : False := by
      have hw_mem_W : e 0 + e 1 + s • e 2 ∈ W := by
        change e 0 + e 1 + s • e 2 ∈ W.toSubmodule
        rw [hW_eq]; exact Submodule.mem_span_singleton_self _
      have hw_mem : e 0 + e 1 + s • e 2 ∈ U := hw_mem_W.1
      have hvw : v * (e 0 + e 1 + s • e 2) ∈ W := ⟨U.mul_mem hvU hw_mem, by
        change v * (e 0 + e 1 + s • e 2) ∈ Submodule.span K {e 0 + e 1, e 2}
        rw [example52_mul_eq v (e 0 + e 1 + s • e 2), Submodule.mem_span_pair]
        exact ⟨_, _, rfl⟩⟩
      rw [show (v * (e 0 + e 1 + s • e 2) ∈ W) ↔
        v * (e 0 + e 1 + s • e 2) ∈ W.toSubmodule from Iff.rfl,
        hW_eq, Submodule.mem_span_singleton] at hvw
      rcases hvw with ⟨μ, hμ⟩
      obtain ⟨p0, _, p2⟩ := example52_mul_apply v (e 0 + e 1 + s • e 2)
      have hμ0 : μ = 2 * v 0 + 2 * v 1 - 4 * (v 2 * s) := by
        have h := congrFun hμ 0
        rw [p0] at h
        simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq] using h
      have hμ2 : μ * s = 4 * v 0 - 4 * (v 2 * s) := by
        have h := congrFun hμ 2
        rw [p2] at h
        simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq] using h
      rcases hs with rfl | rfl
      · have hdiff : 2 * (v 0 - v 1) = 0 := by linear_combination hμ0 - hμ2
        exact hv01 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2))
      · have hlin : 6 * v 0 + 2 * v 1 + 8 * v 2 = 0 := by linear_combination -hμ0 - hμ2
        rw [show (v * v ∈ W) ↔ v * v ∈ W.toSubmodule from Iff.rfl,
          hW_eq, Submodule.mem_span_singleton] at hvv_in_W
        rcases hvv_in_W with ⟨ν, hν⟩
        obtain ⟨q0, _, q2⟩ := example52_mul_apply v v
        have hν0 : ν = 2 * (v 0 * v 0) + 2 * (v 1 * v 1) - 4 * (v 2 * v 2) := by
          have h := congrFun hν 0
          rw [q0] at h
          simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_neg_apply,
            Fin.reduceEq] using h
        have hν2 : -ν = 4 * (v 0 * v 0) - 4 * (v 2 * v 2) := by
          have h := congrFun hν 2
          rw [q2] at h
          simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_neg_apply,
            Fin.reduceEq] using h
        have hquad : 6 * (v 0 * v 0) + 2 * (v 1 * v 1) - 8 * (v 2 * v 2) = 0 := by
          linear_combination -hν0 - hν2
        have h24 : 24 * ((v 0 + v 2) * (v 0 + v 2)) = 0 := by
          linear_combination hquad + (3 * v 0 - v 1 + 4 * v 2) * hlin
        have h24_ne : (24 : K) ≠ 0 := by
          have : (24 : K) = 2 * 2 * 2 * 3 := by ring
          rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3
        have hv02 : v 0 + v 2 = 0 :=
          mul_self_eq_zero.mp ((mul_eq_zero.mp h24).resolve_left h24_ne)
        have hv01' : 2 * (v 0 - v 1) = 0 := by linear_combination -hlin + 8 * hv02
        exact hv01 (sub_eq_zero.mp ((mul_eq_zero.mp hv01').resolve_left h2))
    rcases hW1 with h1 | h2' | h3' | h4'
    · exact hcase_pm1 1 (Or.inl rfl) (by simpa using h1)
    · exfalso
      have hmem : e 0 - e 1 + e 2 ∈ W := by
        change e 0 - e 1 + e 2 ∈ W.toSubmodule
        rw [h2']; exact Submodule.mem_span_singleton_self _
      have heq : (1 : K) = -1 := by
        simpa [e, ofMatrix_add_apply, ofMatrix_sub_apply, Fin.reduceEq] using hW_sub_M _ hmem
      exact h2 (by linear_combination heq)
    · exact hcase_pm1 (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using h3')
    · exfalso
      have hmem : e 0 - e 1 - e 2 ∈ W := by
        change e 0 - e 1 - e 2 ∈ W.toSubmodule
        rw [h4']; exact Submodule.mem_span_singleton_self _
      have heq : (1 : K) = -1 := by
        simpa [e, ofMatrix_sub_apply, Fin.reduceEq] using hW_sub_M _ hmem
      exact h2 (by linear_combination heq)
  · intro hU; rw [← hM_dim]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofEq U.toSubmodule M hU)

/-- **Example 5.2, part 4**: over any field `K` with `ringChar K ≠ 2`, the
subalgebra lattice of `OfMatrix (example52Matrix K)` is not distributive. -/
theorem not_isDistributiveLattice_example52Matrix {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    ¬ IsDistribLattice (NonUnitalSubalgebra K (OfMatrix (example52Matrix K))) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let e := stdBasis (example52Matrix K)
  have hsq1 : (e 0 + e 1 + e 2) * (e 0 + e 1 + e 2) = 0 := ofMatrix_ext3
    (by rw [(example52_mul_apply _ _).1]
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
    (by rw [(example52_mul_apply _ _).2.1]
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
    (by rw [(example52_mul_apply _ _).2.2]
        simp [e, ofMatrix_add_apply, ofMatrix_zero_apply, Fin.reduceEq])
  have hsq2 : (e 0 - e 1 + e 2) * (e 0 - e 1 + e 2) = 0 := ofMatrix_ext3
    (by rw [(example52_mul_apply _ _).1]
        simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
    (by rw [(example52_mul_apply _ _).2.1]
        simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
    (by rw [(example52_mul_apply _ _).2.2]
        simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq])
  have hsq3 : (e 0 + e 1 - e 2) * (e 0 + e 1 - e 2) = 0 := ofMatrix_ext3
    (by rw [(example52_mul_apply _ _).1]
        simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
    (by rw [(example52_mul_apply _ _).2.1]
        simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq]; ring)
    (by rw [(example52_mul_apply _ _).2.2]
        simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_zero_apply, Fin.reduceEq])
  let U := spanSingletonSubalg (K := K) hsq1
  let V := spanSingletonSubalg (K := K) hsq2
  let W := spanSingletonSubalg (K := K) hsq3
  intro hdist
  have hVW : V ⊓ W ≤ U := by
    intro x ⟨hxV, hxW⟩
    rcases Submodule.mem_span_singleton.mp hxV with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp hxW with ⟨b, hb⟩
    have hc0 : a = b := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e, Fin.reduceEq]
        using congrFun (ha.trans hb.symm) 0
    have hc1 : -a = b := by
      simpa [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, e, Fin.reduceEq]
        using congrFun (ha.trans hb.symm) 1
    have ha0 : a = 0 := by
      have : 2 * a = 0 := by linear_combination hc0 - hc1
      exact (mul_eq_zero.mp this).resolve_left h2
    rw [← ha, ha0, zero_smul]; exact zero_mem U
  have hU_sup : U ⊔ (V ⊓ W) = U := sup_eq_left.mpr hVW
  have he2_UV : e 2 ∈ U ⊔ V := by
    have h1 : e 0 + e 1 + e 2 ∈ U ⊔ V :=
      NonUnitalAlgebra.mem_sup_left (Submodule.mem_span_singleton_self _)
    have h2' : e 0 - e 1 + e 2 ∈ U ⊔ V :=
      NonUnitalAlgebra.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hsum : (e 0 + e 1 + e 2) + (e 0 - e 1 + e 2) = (2 : K) • (e 0 + e 2) := by
      apply ofMatrix_ext3
      · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]; ring
      · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
      · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]; ring
    have h02 : e 0 + e 2 ∈ U ⊔ V := by
      have hm := (U ⊔ V).add_mem h1 h2'
      rw [hsum] at hm
      simpa [inv_smul_smul₀ h2] using (U ⊔ V).smul_mem (2 : K)⁻¹ hm
    have he1_mem : e 1 ∈ U ⊔ V := by
      have : e 1 = (e 0 + e 1 + e 2) - (e 0 + e 2) := by abel
      rw [this]; exact (U ⊔ V).sub_mem h1 h02
    have he1_sq : e 1 * e 1 = (2 : K) • (e 0 + e 1) := by
      apply ofMatrix_ext3 <;>
        (dsimp only [e]; rw [stdBasis_mul_self]
         simp [ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq]
         simp [example52Matrix])
    have he01 : e 0 + e 1 ∈ U ⊔ V := by
      have hm := (U ⊔ V).mul_mem he1_mem he1_mem
      rw [he1_sq] at hm
      simpa [inv_smul_smul₀ h2] using (U ⊔ V).smul_mem (2 : K)⁻¹ hm
    have : e 2 = (e 0 + e 1 + e 2) - (e 0 + e 1) := by abel
    rw [this]; exact (U ⊔ V).sub_mem h1 he01
  have he2_UW : e 2 ∈ U ⊔ W := by
    have h1 : e 0 + e 1 + e 2 ∈ U ⊔ W :=
      NonUnitalAlgebra.mem_sup_left (Submodule.mem_span_singleton_self _)
    have h3 : e 0 + e 1 - e 2 ∈ U ⊔ W :=
      NonUnitalAlgebra.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hdiff : (e 0 + e 1 + e 2) - (e 0 + e 1 - e 2) = (2 : K) • e 2 := by
      apply ofMatrix_ext3
      · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
      · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
      · simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]; ring
    have hm := (U ⊔ W).sub_mem h1 h3
    rw [hdiff] at hm
    simpa [inv_smul_smul₀ h2] using (U ⊔ W).smul_mem (2 : K)⁻¹ hm
  have he2_in_U : e 2 ∈ U := by
    have hle := hdist.le_sup_inf U V W ⟨he2_UV, he2_UW⟩
    rwa [hU_sup] at hle
  rcases Submodule.mem_span_singleton.mp he2_in_U with ⟨c, hc⟩
  have hc0 : c = 0 := by
    simpa [ofMatrix_smul_apply, ofMatrix_add_apply, e, Fin.reduceEq] using congrFun hc 0
  have hc2 : c = 1 := by
    simpa [ofMatrix_smul_apply, ofMatrix_add_apply, e, Fin.reduceEq] using congrFun hc 2
  rw [hc0] at hc2; exact zero_ne_one hc2

/-- **Boundary counterexample for Example 5.2 in characteristic `3`**: over a field `K` with
`ringChar K = 3`, `span {e₁, e₂ - e₃}` is a second two-dimensional subalgebra besides
`span {e₁ + e₂, e₃}`. -/
theorem exists_extra_twoDimSubalgebra_example52Matrix_of_ringChar_eq_three {K : Type*} [Field K]
    (hchar3 : ringChar K = 3) :
    ∃ U : NonUnitalSubalgebra K (OfMatrix (example52Matrix K)),
      Module.finrank K ↥U = 2 ∧
      let e := stdBasis (example52Matrix K)
      U.toSubmodule ≠ Submodule.span K {e 0 + e 1, e 2} := by
  have h3 : (3 : K) = 0 := by
    simpa using (CharP.cast_eq_zero_iff K (ringChar K) 3).mpr (by rw [hchar3])
  let e := stdBasis (example52Matrix K)
  let S : Submodule K (OfMatrix (example52Matrix K)) := Submodule.span K {e 0, e 1 - e 2}
  have hli : LinearIndependent K ![e 0, e 1 - e 2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 : g 0 = 0 := by
      simpa [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq,
        ofMatrix_zero_apply] using congrFun hg 0
    have hc1 : g 1 = 0 := by
      simpa [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq,
        ofMatrix_zero_apply] using congrFun hg 1
    intro i; fin_cases i <;> assumption
  have hx_val (a b : K) :
      (a • e 0 + b • (e 1 - e 2)) 0 = a ∧
      (a • e 0 + b • (e 1 - e 2)) 1 = b ∧
      (a • e 0 + b • (e 1 - e 2)) 2 = -b := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [e, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, Fin.reduceEq]
  let U : NonUnitalSubalgebra K (OfMatrix (example52Matrix K)) :=
    S.toNonUnitalSubalgebra fun {x y} hx hy ↦ by
      rw [Submodule.mem_span_pair] at hx hy ⊢
      rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
      refine ⟨-a₁ * a₂ - 2 * b₁ * b₂, -a₁ * a₂ - 2 * b₁ * b₂, ?_⟩
      obtain ⟨p0, p1, p2⟩ := example52_mul_apply
        (a₁ • e 0 + b₁ • (e 1 - e 2)) (a₂ • e 0 + b₂ • (e 1 - e 2))
      rw [(hx_val a₁ b₁).1, (hx_val a₁ b₁).2.1, (hx_val a₁ b₁).2.2,
        (hx_val a₂ b₂).1, (hx_val a₂ b₂).2.1, (hx_val a₂ b₂).2.2] at p0 p1
      rw [(hx_val a₁ b₁).1, (hx_val a₁ b₁).2.2,
        (hx_val a₂ b₂).1, (hx_val a₂ b₂).2.2] at p2
      apply ofMatrix_ext3
      · rw [(hx_val _ _).1, p0]; linear_combination -(a₁ * a₂) * h3
      · rw [(hx_val _ _).2.1, p1]; linear_combination -(a₁ * a₂) * h3
      · rw [(hx_val _ _).2.2, p2]; linear_combination -(a₁ * a₂ - 2 * b₁ * b₂) * h3
  refine ⟨U, ?_, fun heq ↦ ?_⟩
  · have hrng : Set.range ![e 0, e 1 - e 2] = {e 0, e 1 - e 2} := by ext x; simp [or_comm]
    have h := finrank_span_eq_card hli
    change Module.finrank K ↥S = 2
    dsimp only [S]
    rwa [hrng, Fintype.card_fin] at h
  · have he0_in : e 0 ∈ Submodule.span K {e 0 + e 1, e 2} :=
      heq ▸ Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩
    rcases Submodule.mem_span_pair.mp he0_in with ⟨a, b, hab⟩
    have hc0 : a = 1 := by
      simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq] using congrFun hab 0
    have hc1 : a = 0 := by
      simpa [e, ofMatrix_add_apply, ofMatrix_smul_apply, Fin.reduceEq] using congrFun hab 1
    rw [hc1] at hc0; exact zero_ne_one hc0

end Example52


end Papers.arxiv_2502_05619
