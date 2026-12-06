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

public import Papers.arxiv_2502_05619.SolvableDerivedCriteria

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Necessary Condition for Modularity of Solvable Evolution Algebras (`Proposition 6.6`)

Formalization of Proposition 6.6 of Ladra, Páez-Guillán, and
Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`):

- `isBasicIdeal_derivedSeries_penultimate_or_last_of_isModularLattice`: if `A` is a
  finite-dimensional solvable evolution algebra over a field `K` (`ringChar K ≠ 2`) with maximum
  index of solvability and modular subalgebra lattice, then relative to any natural basis `b₀`,
  either `A^{(n)}` (`derivedSeries K A (n - 1)`) or `A^{(n - 1)}` (`derivedSeries K A (n - 2)`)
  is a basic ideal.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

section Proposition66

private theorem prop66_signed_mid_zero {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (f : Module.Basis (Fin n) K A) (ε : Fin m → Bool) (j : Fin (n - 1 - m)) :
    f.repr (normalizedSignedVec hn hm f ε) ⟨m + j.val, by omega⟩ = 0 := by
  rw [repr_normalizedSignedVec]
  have h1 : (⟨m + j.val, by omega⟩ : Fin n).val ≠ n - 1 := by dsimp only; omega
  have h2 : ¬ ((⟨m + j.val, by omega⟩ : Fin n).val < m) := by dsimp only; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), dite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

private theorem prop66_ann_mid_zero_mem_span {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    (f : Module.Basis (Fin n) K A) (hf : IsNaturalBasis f)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsq_last : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩))
    (hgen : ∀ ε : Fin m → Bool,
      let v := normalizedSignedVec hn hm f ε
      v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1)
    {x : A} {εy : Fin m → Bool}
    (hx_mid : ∀ j : Fin (n - 1 - m), f.repr x ⟨m + j.val, by omega⟩ = 0)
    (hmul0 : x * normalizedSignedVec hn hm f εy = 0) :
    x ∈ Submodule.span K {normalizedSignedVec hn hm f εy} := by
  let y := normalizedSignedVec hn hm f εy
  have hy_dim1 : Module.finrank K ↥(Submodule.span K {y}) = 1 := (hgen εy).2
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    rw [h0, Submodule.span_zero_singleton, finrank_bot] at hy_dim1; omega
  have hy_sq : y * y = 0 := (hgen εy).1
  have hann := annihilator_element_eq_span_of_hasMaxSolvabilityIndex hchar
    hn hm f hf hsolv hmax hsq_last hy_ne hy_sq
  have hx_in : x ∈ ({z : A | z * y = 0} : Set A) := hmul0
  rw [hann, SetLike.mem_coe, Submodule.mem_span_insert] at hx_in
  obtain ⟨α, z, hz_span, hx_eq⟩ := hx_in
  have hz0 : z = 0 := by
    apply f.repr.injective; ext k; rw [map_zero, Finsupp.zero_apply]
    by_cases hk_mid : m ≤ k.val ∧ k.val < n - 1
    · have hk_eq : k = ⟨m + (k.val - m), by omega⟩ := Fin.ext (by simp; omega)
      have hxk : f.repr x k = 0 := hk_eq ▸ hx_mid ⟨k.val - m, by omega⟩
      have hyk : f.repr y k = 0 := hk_eq ▸ prop66_signed_mid_zero hn hm f εy ⟨k.val - m, by omega⟩
      have hsum_k : f.repr x k = α * f.repr y k + f.repr z k := by
        rw [hx_eq, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [hxk, hyk, mul_zero, zero_add] at hsum_k; exact hsum_k.symm
    · have hker : Submodule.span K
          ((fun j : Fin (n - 1 - m) ↦ f ⟨m + j.val, by omega⟩) '' Set.univ) ≤
          LinearMap.ker (f.coord k) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, _, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, f.coord_apply, f.repr_self,
          Finsupp.single_eq_of_ne]
        intro h; apply hk_mid; have := congrArg Fin.val h; dsimp only at this; omega
      exact hker hz_span
  rw [hz0, add_zero] at hx_eq
  exact Submodule.mem_span_singleton.mpr ⟨α, hx_eq.symm⟩

private theorem prop66_case_m_eq_zero {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {n : ℕ} (hn : 1 ≤ n)
    (hm : 0 ≤ n - 1) (f : Module.Basis (Fin n) K A) (hf : IsNaturalBasis f)
    (hsq_last : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
      -∑ i : Fin 0, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩))
    {L : Submodule K A} {εV : Fin 0 → Bool}
    (hL_span : Submodule.span K {normalizedSignedVec hn hm f εV} = L) :
    IsBasicIdeal f L := by
  have hv_eq : normalizedSignedVec hn hm f εV = f ⟨n - 1, by omega⟩ := by
    rw [normalizedSignedVec_def, Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i), zero_add]
  have hL_eq : L = Submodule.span K (f '' ({⟨n - 1, by omega⟩} : Set (Fin n))) := by
    rw [← hL_span, hv_eq, Set.image_singleton]
  rw [hL_eq]
  refine isBasicIdeal_span_image_of_closed f hf ?_
  rintro i hi
  simp only [Set.mem_singleton_iff] at hi; subst hi
  have h0 : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ = 0 := by
    rw [hsq_last, Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 j), neg_zero]
  rw [h0]; exact Submodule.zero_mem _

private theorem prop66_case_m_eq_one_and_two_subalgs {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (h2ne : (2 : K) ≠ 0) {n : ℕ} (hn3 : 3 ≤ n) (hm : 1 ≤ n - 1)
    (f : Module.Basis (Fin n) K A) (hf : IsNaturalBasis f)
    (hsq_last : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
      -∑ i : Fin 1, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩))
    {P L : Submodule K A} (hdim_P : Module.finrank K P = 2) (hL_le_P : L ≤ P)
    (hPL : mulSubmodule K P P ≤ L) {V W : NonUnitalSubalgebra K A} {εV εW : Fin 1 → Bool}
    (hV_span : V.toSubmodule = Submodule.span K {normalizedSignedVec (by omega) hm f εV})
    (hW_span : W.toSubmodule = Submodule.span K {normalizedSignedVec (by omega) hm f εW})
    (hV_le : V.toSubmodule ≤ P) (hW_le : W.toSubmodule ≤ P) (hWV : W ≠ V) :
    IsBasicIdeal f P := by
  let v := normalizedSignedVec (by omega : 1 ≤ n) hm f εV
  let w := normalizedSignedVec (by omega : 1 ≤ n) hm f εW
  have hv_mem_P : v ∈ P := hV_le (hV_span ▸ Submodule.subset_span rfl)
  have hw_mem_P : w ∈ P := hW_le (hW_span ▸ Submodule.subset_span rfl)
  have hε_ne : εW ≠ εV := fun heq ↦ hWV (by
    apply NonUnitalSubalgebra.toSubmodule_injective
    rw [hW_span, hV_span, heq])
  have hε0 : εW 0 ≠ εV 0 := fun h ↦ hε_ne (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h])
  have hf_last_mem : f ⟨n - 1, by omega⟩ ∈ P := by
    have hsum : v + w = (2 : K) • f ⟨n - 1, by omega⟩ := by
      dsimp only [v, w]
      rw [normalizedSignedVec_def, normalizedSignedVec_def, Fin.sum_univ_one, Fin.sum_univ_one]
      cases h1 : εV 0 <;> cases h2 : εW 0
      · exact absurd (h2.trans h1.symm) hε0
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
        calc -f ⟨0, by omega⟩ + f ⟨n - 1, by omega⟩ + (f ⟨0, by omega⟩ + f ⟨n - 1, by omega⟩)
            = (1 : K) • f ⟨n - 1, by omega⟩ + (1 : K) • f ⟨n - 1, by omega⟩ := by
                rw [one_smul]; abel
          _ = (2 : K) • f ⟨n - 1, by omega⟩ := by rw [← add_smul, one_add_one_eq_two]
      · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
        calc f ⟨0, by omega⟩ + f ⟨n - 1, by omega⟩ + (-f ⟨0, by omega⟩ + f ⟨n - 1, by omega⟩)
            = (1 : K) • f ⟨n - 1, by omega⟩ + (1 : K) • f ⟨n - 1, by omega⟩ := by
                rw [one_smul]; abel
          _ = (2 : K) • f ⟨n - 1, by omega⟩ := by rw [← add_smul, one_add_one_eq_two]
      · exact absurd (h2.trans h1.symm) hε0
    have hadd_mem : v + w ∈ P := Submodule.add_mem P hv_mem_P hw_mem_P
    rw [hsum] at hadd_mem
    have h2mem := P.smul_mem (2 : K)⁻¹ hadd_mem
    rwa [inv_smul_smul₀ h2ne] at h2mem
  have hf0_mem : f ⟨0, by omega⟩ ∈ P := by
    have hdiff : (if εV 0 then (1 : K) else -1) • f ⟨0, by omega⟩ =
        v - f ⟨n - 1, by omega⟩ := by
      dsimp only [v]
      rw [normalizedSignedVec_def, Fin.sum_univ_one]
      abel
    have hmem := Submodule.sub_mem P hv_mem_P hf_last_mem
    rw [← hdiff] at hmem
    have hc_ne : (if εV 0 then (1 : K) else -1) ≠ 0 := by
      cases εV 0 <;> simp [one_ne_zero]
    have hmem2 := P.smul_mem ((if εV 0 then (1 : K) else -1)⁻¹) hmem
    rwa [inv_smul_smul₀ hc_ne] at hmem2
  let idx : Fin 2 → Fin n := fun i ↦ if i = 0 then ⟨0, by omega⟩ else ⟨n - 1, by omega⟩
  have hli0n : LinearIndependent K (f ∘ idx) :=
    f.linearIndependent.comp idx fun a b h ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso; have hv := congrArg Fin.val h; dsimp [idx] at hv; omega
      · exfalso; have hv := congrArg Fin.val h; dsimp [idx] at hv; omega
      · rfl
  have hsp_le : Submodule.span K {f ⟨0, by omega⟩, f ⟨n - 1, by omega⟩} ≤ P :=
    Submodule.span_le.mpr (Set.insert_subset hf0_mem (Set.singleton_subset_iff.mpr hf_last_mem))
  have hsp_eq : Submodule.span K {f ⟨0, by omega⟩, f ⟨n - 1, by omega⟩} = P :=
    Submodule.eq_of_le_of_finrank_eq hsp_le (by
      have hrng : Set.range (f ∘ idx) = {f ⟨0, by omega⟩, f ⟨n - 1, by omega⟩} := by
        ext x
        simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff,
          Set.mem_singleton_iff, Fin.exists_fin_two, Fin.isValue, ↓reduceIte,
          Fin.one_eq_zero_iff, idx]
        exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm),
          fun h ↦ h.elim (fun h0 ↦ Or.inl h0.symm) (fun h1 ↦ Or.inr h1.symm)⟩
      rw [← hrng, finrank_span_eq_card hli0n, Fintype.card_fin, hdim_P])
  have hP_eq : P = Submodule.span K
      (f '' ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))) :=
    hsp_eq.symm.trans (by rw [Set.image_pair])
  have hf0_sq_mem : f ⟨0, by omega⟩ * f ⟨0, by omega⟩ ∈ P :=
    hL_le_P (hPL (mul_mem_mulSubmodule hf0_mem hf0_mem))
  rw [hP_eq]
  refine isBasicIdeal_span_image_of_closed f hf fun i hi ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl
  · rw [← hP_eq]; exact hf0_sq_mem
  · rw [← hP_eq, hsq_last, Fin.sum_univ_one]; exact Submodule.neg_mem _ hf0_sq_mem

private theorem prop66_exists_subalg_not_le_P {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (h2ne : (2 : K) ≠ 0) {n m : ℕ} (hn3 : 3 ≤ n) (hm : m ≤ n - 1)
    (hm1 : 1 ≤ m) (hn_eq : Module.finrank K A = n)
    (f : Module.Basis (Fin n) K A) (hf : IsNaturalBasis f)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsq_last : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩))
    (hgen : ∀ ε : Fin m → Bool,
      let v := normalizedSignedVec (by omega : 1 ≤ n) hm f ε
      v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1)
    (huniq : ∀ U : NonUnitalSubalgebra K A, Module.finrank K ↥U = 1 →
      ∃! ε : Fin m → Bool,
        U.toSubmodule = Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f ε})
    (hnotP : ¬ IsBasicIdeal f (derivedSeries K A (n - 2)))
    {V : NonUnitalSubalgebra K A} (hV_dim : Module.finrank K ↥V = 1) {εV : Fin m → Bool}
    (hV_span : V.toSubmodule = Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f εV})
    (hV_le : V.toSubmodule ≤ derivedSeries K A (n - 2)) :
    ∃ ε₀ : Fin m → Bool,
      ¬ ((oneDimSubalgebra (normalizedSignedVec (by omega : 1 ≤ n) hm f ε₀)
        (hgen ε₀).1).toSubmodule ≤ derivedSeries K A (n - 2)) := by
  classical
  let P := derivedSeries K A (n - 2)
  by_cases hex : ∃ W : NonUnitalSubalgebra K A,
      Module.finrank K ↥W = 1 ∧ W.toSubmodule ≤ P ∧ W ≠ V
  · rcases hex with ⟨W, hW1, hWP, hWV⟩
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      obtain ⟨εW, hW_span, _⟩ := huniq W hW1
      have hdim_P : Module.finrank K P = 2 := by
        have h := hmax.finrank_derivedSeries (k := n - 2) (by omega); dsimp only [P]; omega
      have hL_le_P : derivedSeries K A (n - 1) ≤ P := derivedSeries_antitone_crit (by omega)
      have hPL : mulSubmodule K P P ≤ derivedSeries K A (n - 1) := by
        rw [show n - 1 = (n - 2) + 1 by omega, derivedSeries_succ]
      exact hnotP (prop66_case_m_eq_one_and_two_subalgs h2ne hn3 hm f hf hsq_last
        hdim_P hL_le_P hPL hV_span hW_span hV_le hWP hWV)
    have hn2 : 2 ≤ Module.finrank K A := by omega
    obtain ⟨U₁, U₂, hU₁₂⟩ :=
      derivedSeries_penultimate_oneDimSubalgebras_le_two hn2 (IsEvolutionAlgebra.of_basis f hf)
        hsolv hmax
    let φ : (Fin m → Bool) → NonUnitalSubalgebra K A := fun ε ↦
      oneDimSubalgebra (normalizedSignedVec (by omega : 1 ≤ n) hm f ε) (hgen ε).1
    have hφ_inj : Function.Injective φ := fun ε₁ ε₂ h ↦ by
      have hsp : (φ ε₁).toSubmodule = (φ ε₂).toSubmodule := congrArg (·.toSubmodule) h
      dsimp [φ] at hsp
      rw [toSubmodule_oneDimSubalgebra, toSubmodule_oneDimSubalgebra] at hsp
      obtain ⟨ε', _, huniq'⟩ := huniq (φ ε₁) (by
        change Module.finrank K ↥(φ ε₁).toSubmodule = 1
        rw [toSubmodule_oneDimSubalgebra]; exact (hgen ε₁).2)
      have h1 := huniq' ε₁ (toSubmodule_oneDimSubalgebra _ _)
      have h2 := huniq' ε₂ ((toSubmodule_oneDimSubalgebra _ _).trans hsp)
      exact h1.trans h2.symm
    by_contra hall; push Not at hall
    have hsub : Finset.univ.image φ ⊆ ({U₁, U₂} : Finset (NonUnitalSubalgebra K A)) := by
      intro Z hZ
      rcases Finset.mem_image.mp hZ with ⟨ε, _, rfl⟩
      have hZ1 : Module.finrank K ↥(φ ε) = 1 := by
        change Module.finrank K ↥(φ ε).toSubmodule = 1
        rw [toSubmodule_oneDimSubalgebra]; exact (hgen ε).2
      have hZ_le : (φ ε).toSubmodule ≤ derivedSeries K A (Module.finrank K A - 2) := by
        rw [hn_eq]; exact hall ε
      rcases hU₁₂ (φ ε) hZ1 hZ_le with rfl | rfl <;> simp
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at hcard_le
    have h2le : (4 : ℕ) ≤ 2 ^ m := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm2
    have hcard_pair : ({U₁, U₂} : Finset (NonUnitalSubalgebra K A)).card ≤ 2 := Finset.card_le_two
    omega
  · push Not at hex
    let ε₀ : Fin m → Bool := fun i ↦ !εV i
    have hne : ε₀ ≠ εV := fun h ↦ by
      have h0 := congrFun h ⟨0, hm1⟩
      dsimp only [ε₀] at h0
      cases h1 : εV ⟨0, hm1⟩ <;> rw [h1] at h0 <;> simp at h0
    refine ⟨ε₀, fun hle ↦ hne ?_⟩
    have h1 : Module.finrank K
        ↥(oneDimSubalgebra (K := K) (normalizedSignedVec (by omega : 1 ≤ n) hm f ε₀)
          (hgen ε₀).1) = 1 := by
      change Module.finrank K
        ↥(oneDimSubalgebra (K := K) (normalizedSignedVec (by omega : 1 ≤ n) hm f ε₀)
          (hgen ε₀).1).toSubmodule = 1
      rw [toSubmodule_oneDimSubalgebra]; exact (hgen ε₀).2
    have heq := hex _ h1 hle
    have hsp := congrArg (·.toSubmodule) heq
    rw [toSubmodule_oneDimSubalgebra (K := K), hV_span] at hsp
    obtain ⟨ε', _, huniq'⟩ := huniq V hV_dim
    exact (huniq' ε₀ (hV_span.trans hsp.symm)).trans (huniq' εV hV_span).symm

private theorem prop66_case_two_subalgs_in_P {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2) {n m : ℕ} (hn3 : 3 ≤ n) (hm : m ≤ n - 1)
    (hn_eq : Module.finrank K A = n)
    (f : Module.Basis (Fin n) K A) (hf : IsNaturalBasis f)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsq_last : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩))
    (hgen : ∀ ε : Fin m → Bool,
      let v := normalizedSignedVec (by omega : 1 ≤ n) hm f ε
      v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1)
    (_huniq : ∀ U : NonUnitalSubalgebra K A, Module.finrank K ↥U = 1 →
      ∃! ε : Fin m → Bool,
        U.toSubmodule = Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f ε})
    {V W : NonUnitalSubalgebra K A} {εV εU εW : Fin m → Bool}
    (hV_span :
      V.toSubmodule = Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f εV})
    (hW_span :
      W.toSubmodule = Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f εW})
    (hV_dim : Module.finrank K ↥V = 1) (hW_dim : Module.finrank K ↥W = 1)
    (hV_le : V.toSubmodule ≤ derivedSeries K A (n - 2))
    (hW_le : W.toSubmodule ≤ derivedSeries K A (n - 2))
    (hWV : W ≠ V) (hV_eq_L : V.toSubmodule = derivedSeries K A (n - 1))
    (hU_notP : ¬ ((oneDimSubalgebra (K := K) (normalizedSignedVec (by omega : 1 ≤ n) hm f εU)
      (hgen εU).1).toSubmodule ≤ derivedSeries K A (n - 2)))
    (huv_in_sup :
      normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
        normalizedSignedVec (by omega : 1 ≤ n) hm f εV ∈
        Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f εU} ⊔
          Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f εV})
    (huv_sq :
      (normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
        normalizedSignedVec (by omega : 1 ≤ n) hm f εV) *
      (normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
        normalizedSignedVec (by omega : 1 ≤ n) hm f εV) = 0)
    (huv_ne :
      normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
        normalizedSignedVec (by omega : 1 ≤ n) hm f εV ≠ 0)
    (hZ_le_P :
      (oneDimSubalgebra (K := K)
        (normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
          normalizedSignedVec (by omega : 1 ≤ n) hm f εV) huv_sq).toSubmodule ≤
        derivedSeries K A (n - 2)) :
    False := by
  let P := derivedSeries K A (n - 2)
  let L := derivedSeries K A (n - 1)
  let u := normalizedSignedVec (by omega : 1 ≤ n) hm f εU
  let v := normalizedSignedVec (by omega : 1 ≤ n) hm f εV
  let w := normalizedSignedVec (by omega : 1 ≤ n) hm f εW
  let Z := oneDimSubalgebra (K := K) (u * v) huv_sq
  have hv_dim1 : Module.finrank K ↥(Submodule.span K {v}) = 1 := (hgen εV).2
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, Submodule.span_zero_singleton, finrank_bot] at hv_dim1; omega
  have hw_dim1 : Module.finrank K ↥(Submodule.span K {w}) = 1 := (hgen εW).2
  have hv_mem_P : v ∈ P := hV_le (hV_span ▸ Submodule.subset_span rfl)
  have hw_mem_P : w ∈ P := hW_le (hW_span ▸ Submodule.subset_span rfl)
  have hZ_dim : Module.finrank K ↥Z = 1 := by
    change Module.finrank K ↥Z.toSubmodule = 1
    rw [toSubmodule_oneDimSubalgebra]; exact finrank_span_singleton huv_ne
  have hvw_li : LinearIndependent K ![v, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hw_in_V : w ∈ Submodule.span K {v} := by
        rw [Submodule.mem_span_singleton]; refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
        have h1' : c 1 • w = (-c 0) • v := by
          have := congrArg (· - c 0 • v) hc
          simpa [neg_smul] using this
        calc (-(c 1)⁻¹ * c 0) • v = (c 1)⁻¹ • ((-c 0) • v) := by rw [smul_smul]; ring_nf
          _ = (c 1)⁻¹ • (c 1 • w) := by rw [h1']
          _ = w := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
      apply hWV; apply NonUnitalSubalgebra.toSubmodule_injective
      rw [hW_span, hV_span]
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_in_V))
        (by rw [hw_dim1, hv_dim1])
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc
      exact hc.resolve_right hv_ne
    intro i; fin_cases i <;> assumption
  have huvw_li : LinearIndependent K ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      apply hU_notP
      rw [toSubmodule_oneDimSubalgebra (K := K), Submodule.span_singleton_le_iff_mem]
      change u ∈ derivedSeries K A (n - 2)
      have hu_eq : u = (-(c 0)⁻¹ * c 1) • v + (-(c 0)⁻¹ * c 2) • w := by
        change c 0 • u + c 1 • v + c 2 • w = 0 at hc
        have h1 : c 0 • u = -(c 1 • v + c 2 • w) :=
          eq_neg_of_add_eq_zero_left (by rw [← add_assoc, hc])
        calc u = (c 0)⁻¹ • (c 0 • u) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (c 0)⁻¹ • -(c 1 • v + c 2 • w) := by rw [h1]
          _ = (-(c 0)⁻¹ * c 1) • v + (-(c 0)⁻¹ * c 2) • w := by module
      rw [hu_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv_mem_P) (Submodule.smul_mem _ _ hw_mem_P)
    have h12 : c 1 • v + c 2 • w = 0 := by rwa [hc0, zero_smul, zero_add] at hc
    have h12' := Fintype.linearIndependent_iff.mp hvw_li ![c 1, c 2] (by
      rw [Fin.sum_univ_two]; exact h12)
    intro i; fin_cases i
    · exact hc0
    · exact h12' 0
    · exact h12' 1
  have hn2 : 2 ≤ Module.finrank K A := by omega
  obtain ⟨U₁, U₂, hU₁₂⟩ :=
    derivedSeries_penultimate_oneDimSubalgebras_le_two hn2 (IsEvolutionAlgebra.of_basis f hf)
      hsolv hmax
  have hZ_VW : Z = V ∨ Z = W := by
    have hV12 := hU₁₂ V hV_dim (by rw [hn_eq]; exact hV_le)
    have hW12 := hU₁₂ W hW_dim (by rw [hn_eq]; exact hW_le)
    have hZ12 := hU₁₂ Z hZ_dim (by rw [hn_eq]; exact hZ_le_P)
    rcases hV12 with hV1 | hV2 <;> rcases hW12 with hW1 | hW2
    · exact absurd (hW1.trans hV1.symm) hWV
    · rcases hZ12 with hZ1 | hZ2
      · exact Or.inl (hZ1.trans hV1.symm)
      · exact Or.inr (hZ2.trans hW2.symm)
    · rcases hZ12 with hZ1 | hZ2
      · exact Or.inr (hZ1.trans hW1.symm)
      · exact Or.inl (hZ2.trans hV2.symm)
    · exact absurd (hW2.trans hV2.symm) hWV
  have hZ_eq_V : Z = V := hZ_VW.resolve_right fun hZW ↦ by
    have hw_in_Z : w ∈ Z.toSubmodule := by
      rw [hZW, hW_span]; exact Submodule.subset_span rfl
    rw [toSubmodule_oneDimSubalgebra] at hw_in_Z
    rcases Submodule.mem_span_singleton.mp hw_in_Z with ⟨k, hk⟩
    have huv_sp := huv_in_sup
    rw [Submodule.mem_sup] at huv_sp
    obtain ⟨_, hx, _, hy, hxy⟩ := huv_sp
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    have hdep : (k * a) • u + (k * b) • v + (-1 : K) • w = 0 := by
      calc (k * a) • u + (k * b) • v + (-1 : K) • w
          = k • (a • u + b • v) - w := by module
        _ = k • (u * v) - w := by rw [hxy]
        _ = 0 := by rw [hk, sub_self]
    have hc0 := Fintype.linearIndependent_iff.mp huvw_li ![k * a, k * b, -1]
      (by rw [Fin.sum_univ_three]; exact hdep) 2
    simp at hc0
  have huv_in_V : u * v ∈ Submodule.span K {v} := by
    have hmem : u * v ∈ Z.toSubmodule := by
      rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    rw [hZ_eq_V, hV_span] at hmem; exact hmem
  rcases Submodule.mem_span_singleton.mp huv_in_V with ⟨c₁, hc₁⟩
  have hwv_mem_L : w * v ∈ Submodule.span K {v} := by
    have h1 : w * v ∈ L := by
      dsimp only [L]
      rw [show n - 1 = (n - 2) + 1 by omega, derivedSeries_succ]
      exact mul_mem_mulSubmodule hw_mem_P hv_mem_P
    have h2 : L ≤ Submodule.span K {v} := by
      have hL_eq : L = Submodule.span K {v} := by
        dsimp only [L]; rw [← hV_eq_L, hV_span]
      exact hL_eq.le
    exact h2 h1
  rcases Submodule.mem_span_singleton.mp hwv_mem_L with ⟨c₂, hc₂⟩
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by
    have hwv0 : w * v = 0 := by rw [← hc₂, h0, zero_smul]
    have hw_in_V : w ∈ Submodule.span K {v} :=
      prop66_ann_mid_zero_mem_span hchar (by omega : 1 ≤ n) hm f hf hsolv hmax
        hsq_last hgen (prop66_signed_mid_zero (by omega) hm f εW) hwv0
    rcases Submodule.mem_span_singleton.mp hw_in_V with ⟨r, hr⟩
    have hdep := Fintype.linearIndependent_iff.mp hvw_li ![r, -1] (by
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← hr]; module) 1
    simp at hdep
  have hmul_zero : (c₂ • u - c₁ • w) * v = 0 := by
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, ← hc₁, ← hc₂]; module
  have hcomb_in_V : c₂ • u - c₁ • w ∈ Submodule.span K {v} :=
    prop66_ann_mid_zero_mem_span hchar (by omega : 1 ≤ n) hm f hf hsolv hmax hsq_last hgen
      (fun j ↦ by
        rw [map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          prop66_signed_mid_zero (by omega) hm f εU j,
          prop66_signed_mid_zero (by omega) hm f εW j, smul_zero, smul_zero, sub_zero])
      hmul_zero
  rcases Submodule.mem_span_singleton.mp hcomb_in_V with ⟨c₃, hc₃⟩
  have hdep : c₂ • u + (-c₃) • v + (-c₁) • w = 0 := by
    calc c₂ • u + (-c₃) • v + (-c₁) • w = (c₂ • u - c₁ • w) - c₃ • v := by module
      _ = 0 := by rw [hc₃, sub_self]
  have h0 := Fintype.linearIndependent_iff.mp huvw_li ![c₂, -c₃, -c₁]
    (by rw [Fin.sum_univ_three]; exact hdep) 0
  exact hc₂_ne h0

private theorem prop66_case_unique_subalg_in_P {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2) (h2ne : (2 : K) ≠ 0)
    {n m : ℕ} (hn3 : 3 ≤ n) (hm : m ≤ n - 1)
    (f : Module.Basis (Fin n) K A) (hf : IsNaturalBasis f)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsq_last : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩))
    (hli_sq : LinearIndependent K
      (fun j : Fin (n - 1) ↦ f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩))
    (hgen : ∀ ε : Fin m → Bool,
      let v := normalizedSignedVec (by omega : 1 ≤ n) hm f ε
      v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1)
    {V : NonUnitalSubalgebra K A} {εV εU : Fin m → Bool}
    (hV_span :
      V.toSubmodule = Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f εV})
    (hV_dim : Module.finrank K ↥V = 1)
    (hV_le : V.toSubmodule ≤ derivedSeries K A (n - 2))
    (hdim_P : Module.finrank K (derivedSeries K A (n - 2)) = 2)
    (hPL : mulSubmodule K (derivedSeries K A (n - 2)) (derivedSeries K A (n - 2)) ≤
      V.toSubmodule)
    (huniqP : ∀ Z : NonUnitalSubalgebra K A, Module.finrank K ↥Z = 1 →
      Z.toSubmodule ≤ derivedSeries K A (n - 2) → Z = V)
    (huv_sq :
      (normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
        normalizedSignedVec (by omega : 1 ≤ n) hm f εV) *
      (normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
        normalizedSignedVec (by omega : 1 ≤ n) hm f εV) = 0)
    (huv_ne :
      normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
        normalizedSignedVec (by omega : 1 ≤ n) hm f εV ≠ 0)
    (hZ_le_P :
      (oneDimSubalgebra
        (normalizedSignedVec (by omega : 1 ≤ n) hm f εU *
          normalizedSignedVec (by omega : 1 ≤ n) hm f εV) huv_sq).toSubmodule ≤
        derivedSeries K A (n - 2)) :
    False := by
  let P := derivedSeries K A (n - 2)
  let u := normalizedSignedVec (by omega : 1 ≤ n) hm f εU
  let v := normalizedSignedVec (by omega : 1 ≤ n) hm f εV
  let Z := oneDimSubalgebra (K := K) (u * v) huv_sq
  have hv_sq : v * v = 0 := (hgen εV).1
  have hv_dim1 : Module.finrank K ↥(Submodule.span K {v}) = 1 := (hgen εV).2
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, Submodule.span_zero_singleton, finrank_bot] at hv_dim1; omega
  have hv_mem_P : v ∈ P := hV_le (hV_span ▸ Submodule.subset_span rfl)
  have hZ_dim : Module.finrank K ↥Z = 1 := by
    change Module.finrank K ↥Z.toSubmodule = 1
    rw [toSubmodule_oneDimSubalgebra]; exact finrank_span_singleton huv_ne
  have hZ_eq_V : Z = V := huniqP Z hZ_dim hZ_le_P
  have huv_in_V : u * v ∈ Submodule.span K {v} := by
    have hmem : u * v ∈ Z.toSubmodule := by
      rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    rw [hZ_eq_V, hV_span] at hmem; exact hmem
  rcases Submodule.mem_span_singleton.mp huv_in_V with ⟨γ, hγ⟩
  have hγ_ne : γ ≠ 0 := fun h0 ↦ huv_ne (by rw [← hγ, h0, zero_smul])
  have hv_in_low : v ∈ Submodule.span K
      (Set.range fun i : Fin m ↦ f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩) := by
    have huv_expand : u * v = ∑ i : Fin m,
        ((if εU i then (1 : K) else -1) * (if εV i then (1 : K) else -1) - 1) •
          (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩) := by
      rw [hf.mul_eq_sum_repr]
      have hsupp : (∑ i ∈ (f.repr u).support,
          (f.repr u i * f.repr v i) • (f i * f i)) =
          ∑ i : Fin n, (f.repr u i * f.repr v i) • (f i * f i) :=
        Finset.sum_subset (Finset.subset_univ _) fun _ _ hni ↦ by
          simp [Finsupp.notMem_support_iff.mp hni]
      rw [hsupp, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
      dsimp only [u, v]
      rw [repr_normalizedSignedVec (by omega : 1 ≤ n) hm f εU ⟨n - 1, by omega⟩,
        repr_normalizedSignedVec (by omega : 1 ≤ n) hm f εV ⟨n - 1, by omega⟩]
      simp only [↓reduceIte, mul_one, one_smul, hsq_last, smul_neg]
      have herase : Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n) =
          Finset.univ.image (fun j : Fin (n - 1) ↦ (⟨j.val, by omega⟩ : Fin n)) := by
        ext k; simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true,
          Finset.mem_image]
        exact ⟨fun hk ↦ ⟨⟨k.val, by omega⟩, trivial, rfl⟩, fun ⟨j, _, hj⟩ ↦ by omega⟩
      rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
        have := congrArg Fin.val h; simpa using this)),
        ← Finset.sum_subset
          (s₁ := Finset.univ.image (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (n - 1))))
          (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; simpa using this)),
          add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_ne_last : (⟨i.val, by omega⟩ : Fin n).val ≠ n - 1 := by dsimp; omega
        rw [repr_normalizedSignedVec (by omega : 1 ≤ n) hm f εU ⟨i.val, by omega⟩,
          repr_normalizedSignedVec (by omega : 1 ≤ n) hm f εV ⟨i.val, by omega⟩]
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne_last), i.isLt, ↓reduceDIte,
          Fin.eta]
        rw [sub_smul, one_smul]
      · intro j _ hnj
        have hnot : ¬ (j.val < m) := fun hlt ↦
          hnj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hj_ne_last : (⟨j.val, by omega⟩ : Fin n).val ≠ n - 1 := by dsimp; omega
        rw [repr_normalizedSignedVec (by omega : 1 ≤ n) hm f εU ⟨j.val, by omega⟩,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne_last)]
        simp only [hnot, ↓reduceDIte, zero_mul, zero_smul]
    have hv_eq : v = γ⁻¹ • (u * v) := by
      rw [← hγ, smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
    rw [hv_eq, huv_expand]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨w₀, hw₀_mem, hw₀_notV⟩ : ∃ w₀ ∈ P, w₀ ∉ V.toSubmodule := by
    by_contra hall; push Not at hall
    have hfin := Submodule.finrank_mono (hall : P ≤ V.toSubmodule)
    change Module.finrank K ↥P ≤ Module.finrank K ↥V at hfin
    rw [hdim_P, hV_dim] at hfin; omega
  have hmul_L : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ Submodule.span K {v} := fun x hx y hy ↦
    hV_span ▸ hPL (mul_mem_mulSubmodule hx hy)
  obtain ⟨k₁, hk₁⟩ := Submodule.mem_span_singleton.mp (hmul_L w₀ hw₀_mem w₀ hw₀_mem)
  obtain ⟨k₂, hk₂⟩ := Submodule.mem_span_singleton.mp (hmul_L v hv_mem_P w₀ hw₀_mem)
  have hk₁_ne : k₁ ≠ 0 := by
    intro hk₁0; have hw₀_sq : w₀ * w₀ = 0 := by rw [← hk₁, hk₁0, zero_smul]
    have hdim_w₀ : Module.finrank K ↥(oneDimSubalgebra (K := K) w₀ hw₀_sq) = 1 :=
      finrank_oneDimSubalgebra hw₀_sq fun h0 ↦ hw₀_notV (h0 ▸ zero_mem V)
    have heq := huniqP (oneDimSubalgebra (K := K) w₀ hw₀_sq) hdim_w₀
      (by rw [toSubmodule_oneDimSubalgebra, Submodule.span_singleton_le_iff_mem]; exact hw₀_mem)
    have hw₀_in : w₀ ∈ (oneDimSubalgebra (K := K) w₀ hw₀_sq).toSubmodule := by
      rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    exact hw₀_notV (heq ▸ hw₀_in)
  have hk₂_eq : k₂ = 0 := by
    by_contra hk₂_ne
    let z₀ := (-k₁) • v + (2 * k₂) • w₀
    have hz₀_sq : z₀ * z₀ = 0 := by
      have hvw_comm : w₀ * v = v * w₀ := hf.comm w₀ v
      calc z₀ * z₀
          = ((-k₁) * (-k₁)) • (v * v) + ((-k₁) * (2 * k₂)) • (v * w₀) +
            (((2 * k₂) * (-k₁)) • (w₀ * v) + ((2 * k₂) * (2 * k₂)) • (w₀ * w₀)) := by
              dsimp [z₀]
              rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
                smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm,
                smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 0 := by
              rw [hv_sq, hvw_comm, ← hk₂, ← hk₁, smul_zero, zero_add, smul_smul, smul_smul,
                smul_smul, ← add_smul, ← add_smul]
              have hzero : (-k₁) * (2 * k₂) * k₂ +
                  ((2 * k₂) * (-k₁) * k₂ + (2 * k₂) * (2 * k₂) * k₁) = 0 := by ring
              rw [hzero, zero_smul]
    have hz₀_notV : z₀ ∉ V.toSubmodule := by
      intro hmem
      have h1 : (2 * k₂) • w₀ = z₀ - (-k₁) • v := by dsimp [z₀]; abel
      have hv_in_V : v ∈ V.toSubmodule := hV_span ▸ Submodule.subset_span rfl
      have hw2_in_V := h1 ▸ V.sub_mem hmem (V.smul_mem (-k₁) hv_in_V)
      have hw_in_V := V.smul_mem (2 * k₂)⁻¹ hw2_in_V
      rw [inv_smul_smul₀ (mul_ne_zero h2ne hk₂_ne)] at hw_in_V
      exact hw₀_notV hw_in_V
    have hdim_z₀ : Module.finrank K ↥(oneDimSubalgebra (K := K) z₀ hz₀_sq) = 1 :=
      finrank_oneDimSubalgebra hz₀_sq fun h0 ↦ hz₀_notV (h0 ▸ zero_mem V)
    have hz₀_le_P : (oneDimSubalgebra (K := K) z₀ hz₀_sq).toSubmodule ≤ P := by
      rw [toSubmodule_oneDimSubalgebra, Submodule.span_singleton_le_iff_mem]
      exact Submodule.add_mem P (Submodule.smul_mem P _ hv_mem_P) (Submodule.smul_mem P _ hw₀_mem)
    have heq := huniqP (oneDimSubalgebra (K := K) z₀ hz₀_sq) hdim_z₀ hz₀_le_P
    have hz₀_in : z₀ ∈ (oneDimSubalgebra (K := K) z₀ hz₀_sq).toSubmodule := by
      rw [toSubmodule_oneDimSubalgebra]; exact Submodule.subset_span rfl
    exact hz₀_notV (heq ▸ hz₀_in)
  have hw₀v : w₀ * v = 0 := by rw [hf.comm w₀ v, ← hk₂, hk₂_eq, zero_smul]
  have hann := annihilator_element_eq_span_of_hasMaxSolvabilityIndex hchar
    (by omega : 1 ≤ n) hm f hf hsolv hmax hsq_last hv_ne hv_sq
  have hw₀_in : w₀ ∈ ({z : A | z * v = 0} : Set A) := hw₀v
  rw [hann, SetLike.mem_coe, Submodule.mem_span_insert] at hw₀_in
  obtain ⟨α, w', hw'_span, hw₀_eq⟩ := hw₀_in
  have hw'_sq : w' * w' = k₁ • v := by
    have hw'_sub : w' = w₀ - α • v := eq_sub_of_add_eq' hw₀_eq.symm
    rw [hw'_sub, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, ← hk₁, hw₀v, hf.comm v w₀, hw₀v, hv_sq]
    simp only [smul_zero, sub_zero]
  have hw'_in_mid : w' * w' ∈ Submodule.span K
      (Set.range fun j : Fin (n - 1 - m) ↦
        f ⟨m + j.val, by omega⟩ * f ⟨m + j.val, by omega⟩) := by
    have hker : Submodule.span K
        ((fun j : Fin (n - 1 - m) ↦ f ⟨m + j.val, by omega⟩) '' Set.univ) ≤
        Submodule.span K (Set.range fun j : Fin (n - 1 - m) ↦ f ⟨m + j.val, by omega⟩) := by
      simp [Set.image_univ]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hker hw'_span)
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j₂ _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    by_cases h12 : j₁ = j₂
    · subst h12; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j₁, rfl⟩)
    · have hne : (⟨m + j₁.val, by omega⟩ : Fin n) ≠ ⟨m + j₂.val, by omega⟩ := by
        intro h; apply h12; ext; have := congrArg Fin.val h; simp at this; omega
      rw [hf _ _ hne, smul_zero]; exact Submodule.zero_mem _
  have hv_in_mid : v ∈ Submodule.span K
      (Set.range fun j : Fin (n - 1 - m) ↦
        f ⟨m + j.val, by omega⟩ * f ⟨m + j.val, by omega⟩) := by
    have hv_eq : v = k₁⁻¹ • (w' * w') := by
      rw [hw'_sq, smul_smul, inv_mul_cancel₀ hk₁_ne, one_smul]
    rw [hv_eq]; exact Submodule.smul_mem _ _ hw'_in_mid
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_in_low hv_in_mid
  obtain ⟨c_low, hc_low⟩ := hv_in_low
  obtain ⟨c_mid, hc_mid⟩ := hv_in_mid
  let g : Fin (n - 1) → K := fun j ↦
    if hj : j.val < m then c_low ⟨j.val, hj⟩ else -c_mid ⟨j.val - m, by omega⟩
  have hg_sum : ∑ j : Fin (n - 1), g j • (f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩) = 0 := by
    have h1 : ∑ j : Fin (n - 1), g j • (f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩) =
        (∑ i : Fin m, c_low i • (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩)) -
        (∑ j : Fin (n - 1 - m),
          c_mid j • (f ⟨m + j.val, by omega⟩ * f ⟨m + j.val, by omega⟩)) := by
      let e_sp : Fin m ⊕ Fin (n - 1 - m) ≃ Fin (n - 1) :=
        (Equiv.sumCongr (Equiv.refl (Fin m))
          (finCongr (by omega : n - 1 - m = (n - 1) - m))).trans (blockSplitEquiv hm)
      rw [← Equiv.sum_comp e_sp, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_eq : e_sp (Sum.inl i) = ⟨i.val, by omega⟩ := by
          ext; simp [e_sp, blockSplitEquiv_inl_val]
        rw [hi_eq]; simp [g, i.isLt]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_eq : e_sp (Sum.inr j) = ⟨m + j.val, by omega⟩ := by
          ext; simp [e_sp, blockSplitEquiv_inr_val]
        rw [hj_eq]
        have hnot : ¬ (m + j.val < m) := by omega
        simp [g, hnot, neg_smul]
    rw [h1, hc_low, hc_mid, sub_self]
  have hc_low0 : ∀ i : Fin m, c_low i = 0 := fun i ↦ by
    have h0 := Fintype.linearIndependent_iff.mp hli_sq g hg_sum ⟨i.val, by omega⟩
    simpa [g, i.isLt] using h0
  have hv0 : v = 0 := by
    rw [← hc_low]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [hc_low0 i, zero_smul]
  exact hv_ne hv0

private theorem isBasicIdeal_derivedSeries_of_normalizedBasis {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hchar : ringChar K ≠ 2) {n m : ℕ} (hn2 : 2 ≤ n) (hm : m ≤ n - 1)
    (hn_eq : Module.finrank K A = n)
    (f : Module.Basis (Fin n) K A) (hf : IsNaturalBasis f)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hmod : IsModularLattice (NonUnitalSubalgebra K A))
    (hsq_last : f ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ =
      -∑ i : Fin m, (f ⟨i.val, by omega⟩ * f ⟨i.val, by omega⟩))
    (hli_sq : LinearIndependent K
      (fun j : Fin (n - 1) ↦ f ⟨j.val, by omega⟩ * f ⟨j.val, by omega⟩))
    (hgen : ∀ ε : Fin m → Bool,
      let v := normalizedSignedVec (by omega : 1 ≤ n) hm f ε
      v * v = 0 ∧ Module.finrank K ↥(Submodule.span K {v}) = 1)
    (huniq : ∀ U : NonUnitalSubalgebra K A, Module.finrank K ↥U = 1 →
      ∃! ε : Fin m → Bool,
        U.toSubmodule = Submodule.span K {normalizedSignedVec (by omega : 1 ≤ n) hm f ε}) :
    IsBasicIdeal f (derivedSeries K A (n - 2)) ∨
      IsBasicIdeal f (derivedSeries K A (n - 1)) := by
  classical
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let P := derivedSeries K A (n - 2)
  let L := derivedSeries K A (n - 1)
  have hdim_P : Module.finrank K P = 2 := by
    have h := hmax.finrank_derivedSeries (k := n - 2) (by omega)
    dsimp only [P]; omega
  have hdim_L : Module.finrank K L = 1 := by
    have h := hmax.finrank_derivedSeries (k := n - 1) (by omega)
    dsimp only [L]; omega
  have hL_le_P : L ≤ P := derivedSeries_antitone_crit (by omega)
  have hL_bot : derivedSeries K A n = ⊥ := by
    have h := hmax.2.1; rw [hn_eq, Nat.add_sub_cancel] at h; exact h
  let V : NonUnitalSubalgebra K A :=
    { carrier := L
      mul_mem' := fun {x y} hx hy ↦ by
        have hmem : x * y ∈ derivedSeries K A n := by
          rw [show n = (n - 1) + 1 by omega, derivedSeries_succ]
          exact mul_mem_mulSubmodule hx hy
        rw [hL_bot, Submodule.mem_bot] at hmem; rw [hmem]; exact Submodule.zero_mem L
      zero_mem' := Submodule.zero_mem L
      add_mem' := Submodule.add_mem L
      smul_mem' := fun r {x} hx ↦ L.smul_mem r hx }
  have hV_dim : Module.finrank K ↥V = 1 := hdim_L
  obtain ⟨εV, hV_span, _⟩ := huniq V hV_dim
  by_cases hm0 : m = 0
  · subst hm0; right
    exact prop66_case_m_eq_zero (by omega) hm f hf hsq_last (show Submodule.span K _ = L from
      hV_span.symm)
  · have hm1 : 1 ≤ m := by omega
    by_contra hnot; push Not at hnot
    obtain ⟨hnotP, _⟩ := hnot
    have hn3 : 3 ≤ n := by
      by_contra hn_lt
      have hn2_eq : n = 2 := by omega
      apply hnotP
      have hP_top : P = ⊤ := by dsimp only [P]; rw [hn2_eq, derivedSeries_zero]
      change IsBasicIdeal f P; rw [hP_top]; exact isBasicIdeal_top f
    have hqi : ∀ S : NonUnitalSubalgebra K A, IsQuasiIdeal K S :=
      ((isModularLattice_subalgebra_tfae K A hsolv).out 1 3).mp hmod
    have hex_notP := prop66_exists_subalg_not_le_P h2ne hn3 hm hm1 hn_eq f hf hsolv hmax hsq_last
      hgen huniq hnotP hV_dim hV_span hL_le_P
    let S_max : Finset ((Fin m → Bool) × Fin (n - 2)) :=
      Finset.univ.filter fun p ↦
        ¬ ((oneDimSubalgebra (K := K) (normalizedSignedVec (by omega : 1 ≤ n) hm f p.1)
            (hgen p.1).1).toSubmodule ≤ P) ∧
        (oneDimSubalgebra (K := K) (normalizedSignedVec (by omega : 1 ≤ n) hm f p.1)
            (hgen p.1).1).toSubmodule ≤ derivedSeries K A p.2.val
    have hS_ne : S_max.Nonempty := by
      obtain ⟨ε₀, hε₀⟩ := hex_notP
      refine ⟨(ε₀, ⟨0, by omega⟩), ?_⟩
      simp only [S_max, Finset.mem_filter, Finset.mem_univ, true_and, derivedSeries_zero]
      exact ⟨hε₀, le_top⟩
    obtain ⟨⟨εU, l₀_fin⟩, hmax_mem, hmax_prop⟩ :=
      Finset.exists_max_image S_max (fun p ↦ p.2.val) hS_ne
    simp only [S_max, Finset.mem_filter, Finset.mem_univ, true_and] at hmax_mem
    obtain ⟨hU_notP, hU_le⟩ := hmax_mem
    let l₀ := l₀_fin.val
    let u := normalizedSignedVec (by omega : 1 ≤ n) hm f εU
    let v := normalizedSignedVec (by omega : 1 ≤ n) hm f εV
    let U := oneDimSubalgebra (K := K) u (hgen εU).1
    have hu_sq : u * u = 0 := (hgen εU).1
    have hv_sq : v * v = 0 := (hgen εV).1
    have hu_mem_l0 : u ∈ derivedSeries K A l₀ := by
      refine hU_le ?_
      rw [toSubmodule_oneDimSubalgebra (K := K)]
      exact Submodule.subset_span rfl
    have hv_in_V : v ∈ V.toSubmodule := hV_span ▸ Submodule.subset_span rfl
    have hv_mem_P : v ∈ P := hL_le_P hv_in_V
    have hv_mem_l0 : v ∈ derivedSeries K A l₀ :=
      derivedSeries_antitone_crit (by dsimp [l₀]; omega : l₀ ≤ n - 2) hv_mem_P
    have huv_mem_succ : u * v ∈ derivedSeries K A (l₀ + 1) := by
      rw [derivedSeries_succ]; exact mul_mem_mulSubmodule hu_mem_l0 hv_mem_l0
    have huv_in_sup : u * v ∈ Submodule.span K {u} ⊔ Submodule.span K {v} := by
      have hsup := (isQuasiIdeal_iff K U).mp (hqi U) V
      have hu_sup : u ∈ (U ⊔ V).toSubmodule :=
        (le_sup_left : U ≤ U ⊔ V) (by
          change u ∈ U.toSubmodule
          rw [toSubmodule_oneDimSubalgebra (K := K)]
          exact Submodule.subset_span rfl)
      have hv_sup : v ∈ (U ⊔ V).toSubmodule := (le_sup_right : V ≤ U ⊔ V) hv_in_V
      have hmem : u * v ∈ (U ⊔ V).toSubmodule := (U ⊔ V).mul_mem hu_sup hv_sup
      rwa [hsup, toSubmodule_oneDimSubalgebra (K := K), hV_span] at hmem
    have huv_sq : (u * v) * (u * v) = 0 := by
      have huv_sp := huv_in_sup
      rw [Submodule.mem_sup] at huv_sp
      obtain ⟨_, hx, _, hy, hxy⟩ := huv_sp
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      have huv_comm : v * u = u * v := hf.comm v u
      have hmul_eq : (u * v) * (u * v) = (2 * a * b) • (u * v) := by
        calc (u * v) * (u * v) = (a • u + b • v) * (a • u + b • v) := by rw [← hxy]
          _ = (a * a) • (u * u) + (a * b) • (u * v) +
              ((b * a) • (v * u) + (b * b) • (v * v)) := by
                rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
                  smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm,
                  smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = (2 * a * b) • (u * v) := by
                rw [hu_sq, hv_sq, huv_comm]
                simp only [smul_zero, zero_add, add_zero, ← add_smul]
                congr 1; ring
      by_contra hnz
      have h2ab : (2 : K) * a * b ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at hmul_eq; exact hnz hmul_eq
      have huv_ne : u * v ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hnz; exact hnz rfl
      refine not_isSolvable_of_isNonzeroIdempotent (R := K) (u := ((2 * a * b)⁻¹) • (u * v))
        ⟨smul_ne_zero (inv_ne_zero h2ab) huv_ne, ?_⟩ hsolv
      rw [smul_mul_assoc, mul_smul_comm, hmul_eq, smul_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ h2ab, mul_one]
    have huv_ne : u * v ≠ 0 := fun h0 ↦ by
      have hu_in_V : u ∈ Submodule.span K {v} :=
        prop66_ann_mid_zero_mem_span hchar (by omega : 1 ≤ n) hm f hf hsolv hmax hsq_last hgen
          (prop66_signed_mid_zero (by omega) hm f εU) h0
      have hu_in_L : u ∈ L := by
        change u ∈ V.toSubmodule; rw [hV_span]; exact hu_in_V
      apply hU_notP
      rw [toSubmodule_oneDimSubalgebra (K := K), Submodule.span_singleton_le_iff_mem]
      exact hL_le_P hu_in_L
    let Z := oneDimSubalgebra (K := K) (u * v) huv_sq
    have hZ_dim : Module.finrank K ↥Z = 1 := by
      change Module.finrank K ↥Z.toSubmodule = 1
      rw [toSubmodule_oneDimSubalgebra]; exact finrank_span_singleton huv_ne
    have hZ_le_P : Z.toSubmodule ≤ P := by
      by_cases hl : l₀ + 1 = n - 2
      · rw [toSubmodule_oneDimSubalgebra, Submodule.span_singleton_le_iff_mem]
        change u * v ∈ derivedSeries K A (n - 2); rw [← hl]; exact huv_mem_succ
      · by_contra hZ_notP
        obtain ⟨εZ, hZ_span, _⟩ := huniq Z hZ_dim
        have hZ_le_succ : Z.toSubmodule ≤ derivedSeries K A (l₀ + 1) := by
          rw [toSubmodule_oneDimSubalgebra, Submodule.span_singleton_le_iff_mem]
          exact huv_mem_succ
        have hmem_S : (εZ, ⟨l₀ + 1, by have := l₀_fin.isLt; omega⟩) ∈ S_max := by
          simp only [S_max, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hle ↦ hZ_notP ?_, fun x hx ↦ hZ_le_succ ?_⟩
          · rw [toSubmodule_oneDimSubalgebra (K := K), ← hZ_span] at hle; exact hle
          · rw [toSubmodule_oneDimSubalgebra (K := K), ← hZ_span] at hx; exact hx
        have hlt := hmax_prop _ hmem_S
        dsimp only [l₀] at hlt; omega
    by_cases hex : ∃ W : NonUnitalSubalgebra K A,
        Module.finrank K ↥W = 1 ∧ W.toSubmodule ≤ P ∧ W ≠ V
    · rcases hex with ⟨W, hW1, hWP, hWV⟩
      obtain ⟨εW, hW_span, _⟩ := huniq W hW1
      exact prop66_case_two_subalgs_in_P hchar hn3 hm hn_eq f hf hsolv hmax hsq_last hgen huniq
        hV_span hW_span hV_dim hW1 hL_le_P hWP hWV rfl hU_notP huv_in_sup huv_sq huv_ne hZ_le_P
    · push Not at hex
      have hPL : mulSubmodule K P P ≤ V.toSubmodule := by
        change mulSubmodule K (derivedSeries K A (n - 2)) (derivedSeries K A (n - 2)) ≤
          derivedSeries K A (n - 1)
        rw [show n - 1 = (n - 2) + 1 by omega, derivedSeries_succ]
      exact prop66_case_unique_subalg_in_P hchar h2ne hn3 hm f hf hsolv hmax hsq_last hli_sq hgen
        hV_span hV_dim hL_le_P hdim_P hPL hex huv_sq huv_ne hZ_le_P

/-- **Proposition 6.6**: if a finite-dimensional solvable evolution
algebra `A` over a field `K` (`ringChar K ≠ 2`) with maximum index of solvability has a modular
subalgebra lattice, then relative to any natural basis `b₀`, either `derivedSeries K A (n - 2)` or
`derivedSeries K A (n - 1)` is a basic ideal. -/
theorem isBasicIdeal_derivedSeries_penultimate_or_last_of_isModularLattice
    {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hchar : ringChar K ≠ 2)
    (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hmod : IsModularLattice (NonUnitalSubalgebra K A)) :
    IsBasicIdeal b₀ (derivedSeries K A (Module.finrank K A - 2)) ∨
      IsBasicIdeal b₀ (derivedSeries K A (Module.finrank K A - 1)) := by
  by_cases hn1 : Module.finrank K A ≤ 1
  · have hn0 : Module.finrank K A - 1 = 0 := by omega
    right; rw [hn0, derivedSeries_zero]; exact isBasicIdeal_top b₀
  · have hn2 : 2 ≤ Module.finrank K A := by omega
    obtain ⟨m, hm, e, u, hf, hsq_last, hli_sq, hgen, huniq⟩ :=
      exists_normalized_basis_from_basis hchar (by omega : 1 ≤ Module.finrank K A)
        b₀ hb₀ hsolv hmax
    rw [← isBasicIdeal_reindex_unitsSMul_iff b₀ e u
        (derivedSeries K A (Module.finrank K A - 2)),
      ← isBasicIdeal_reindex_unitsSMul_iff b₀ e u
        (derivedSeries K A (Module.finrank K A - 1))]
    exact isBasicIdeal_derivedSeries_of_normalizedBasis hchar hn2 hm rfl
      ((b₀.reindex e.symm).unitsSMul u) hf hsolv hmax hmod hsq_last hli_sq hgen huniq

end Proposition66

end Papers.arxiv_2502_05619
end
