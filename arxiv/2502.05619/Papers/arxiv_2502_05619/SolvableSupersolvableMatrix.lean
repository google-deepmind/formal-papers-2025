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

public import Papers.arxiv_2502_05619.SolvableMatrixNormalForm

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characterization of Supersolvability for Maximum-Index Solvable Evolution Algebras

Formalization of **Theorem 6.10** of Ladra, Páez-Guillán, and
Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`,
`main.tex:833–859`).

For a finite-dimensional solvable evolution algebra `A` with maximum index of solvability over a
field `K` (and relative to any natural basis `b₀`), the following are equivalent (`List.TFAE`):
1. `IsSupersolvable K A`;
2. there exists a natural basis `b` (moreover, a permutation and scaling of `b₀`) whose
   `structureMatrix b` is block lower triangular with `1 × 1` zero blocks and `2 × 2` blocks
   `[[1, 1], [-1, -1]]` along its diagonal and rank `dim A - 1`; and
3. the derived series does not have two consecutive terms that are not basic ideals.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and hold over an arbitrary field `K` (including `ringChar K = 2`).
-/

public section

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Implication `(i) → (ii)` of Theorem 6.10 -/

section ImplicationOneToTwo

private theorem exists_perm_unitsSMul_isSupersolvableMaxIndexMatrix_aux
    {K : Type*} [Field K] :
    ∀ (n : ℕ) {A ι : Type*} [NonUnitalNonAssocRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A = n →
      (b₀ : Module.Basis ι K A) → IsNaturalBasis b₀ →
      IsSolvable K A → HasMaxSolvabilityIndex K A → IsSupersolvable K A →
      ∃ (e : Fin n ≃ ι) (u : Fin n → Kˣ),
        IsSupersolvableMaxIndexMatrix
          (structureMatrix ((b₀.reindex e.symm).unitsSMul u)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A ι _ _ _ _ _ hdim b₀ hb₀ hsolv hmax hsuper
    have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
    have := Fintype.ofFinite ι
    by_cases hn0 : n = 0
    · subst hn0
      have hcard0 : Fintype.card ι = 0 := by rw [← Module.finrank_eq_card_basis b₀, hdim]
      let e : Fin 0 ≃ ι := (Fintype.equivFinOfCardEq hcard0).symm
      let u : Fin 0 → Kˣ := fun i ↦ Fin.elim0 i
      refine ⟨e, u, ?_, ∅, ?_⟩
      · simp [Matrix.rank_eq_finrank_span_row]
      · refine ⟨fun _ h ↦ by simp at h, fun i _ _ ↦ Fin.elim0 i, fun s _ ↦ Fin.elim0 s,
          fun i _ _ ↦ Fin.elim0 i⟩
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hdim_n : Module.finrank K A = n := hdim
      have hcard_n : Fintype.card ι = n := (Module.finrank_eq_card_basis b₀).symm.trans hdim_n
      by_cases hnd : IsNonDegenerate K A
      · have hnt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
        have hEvo : IsEvolutionAlgebra K A := IsEvolutionAlgebra.of_basis b₀ hb₀
        have hexJ₁ :
            ∃ J₁ : Submodule K A, IsTwoSidedIdealSubmodule K J₁ ∧ Module.finrank K ↥J₁ = 1 := by
          rcases hsuper with ⟨r, F, hF0, hFtop, hFstep, hFideal⟩
          rcases r with _ | r'
          · exfalso
            have : Subsingleton A := ⟨fun x y ↦ by
              have hx : x ∈ F 0 := hFtop ▸ Submodule.mem_top
              have hy : y ∈ F 0 := hFtop ▸ Submodule.mem_top
              rw [hF0, Submodule.mem_bot] at hx hy; rw [hx, hy]⟩
            exact false_of_nontrivial_of_subsingleton A
          · refine ⟨F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r')⟩,
              hFideal ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ r')⟩, ?_⟩
            have h := (hFstep 0).2
            rw [show F (0 : Fin (r' + 1)).castSucc = ⊥ from hF0, finrank_bot] at h
            exact h
        obtain ⟨I, hI_basic, k, hk1, lam, hlam_ne, hlam_sum, ⟨eI⟩⟩ :=
          (exists_finrank_one_ideal_iff b₀ hb₀ hsolv hnd).mp hexJ₁
        obtain ⟨hI_ideal, S, hI_span⟩ := (isBasicIdeal_iff b₀ I).mp hI_basic
        let S_fin : Finset ι := Finset.univ.filter (· ∈ S)
        have hS_eq : (S_fin : Set ι) = S := by ext i; simp [S_fin]
        have hI_finspan : I = Submodule.span K (b₀ '' (S_fin : Set ι)) := by
          rw [hS_eq]; exact hI_span
        have hdimI_card : Module.finrank K ↥I = S_fin.card := by
          have hli : LinearIndependent K (fun x : S_fin ↦ b₀ x.1) :=
            b₀.linearIndependent.comp (fun x : S_fin ↦ x.1) Subtype.val_injective
          have hrng : Set.range (fun x : S_fin ↦ b₀ x.1) = b₀ '' (S_fin : Set ι) := by
            ext y; simp
          rw [hI_finspan, ← hrng, finrank_span_eq_card hli, Fintype.card_coe]
        have hk_eq_dim : Module.finrank K ↥I = k := by
          have := LinearEquiv.finrank_eq (toLinearEquiv eI)
          change Module.finrank K ↥I = Module.finrank K (OfMatrix _) at this
          rwa [finrank_ofMatrix, Fintype.card_fin] at this
        have hScard_eq_k : S_fin.card = k := hdimI_card.symm.trans hk_eq_dim
        have hk2_le : 2 ≤ k := by
          by_contra hlt
          have hk1_eq : k = 1 := by omega
          subst hk1_eq
          obtain ⟨j, hj⟩ := hlam_ne
          rw [Fin.sum_univ_one] at hlam_sum
          exact hj (by simpa [Fin.fin_one_eq_zero j] using hlam_sum)
        let incl : idealSubalgebra hI_ideal →ₗ[K] A :=
          { toFun := Subtype.val
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let I₂ : Submodule K A := (squareSubmodule K (idealSubalgebra hI_ideal)).map incl
        have hdim_I2 : Module.finrank K ↥I₂ = 1 := by
          let M_lam := Matrix.of fun i _ : Fin k ↦ lam i
          have hmap_eq : (squareSubmodule K (idealSubalgebra hI_ideal)).map
              (toLinearEquiv eI).toLinearMap = squareSubmodule K (OfMatrix M_lam) := by
            ext y
            rw [Submodule.mem_map]
            constructor
            · rintro ⟨x, hx, rfl⟩
              change eI.toNonUnitalAlgHom x ∈ squareSubmodule K (OfMatrix M_lam)
              rw [squareSubmodule_def] at hx ⊢
              refine Submodule.span_induction
                (p := fun z _ ↦ eI z ∈ squareSubmodule K (OfMatrix M_lam))
                ?_ (by simp)
                (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
                (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hx
              rintro _ ⟨a, _, b', _, rfl⟩
              rw [map_mul]
              exact mul_mem_squareSubmodule (eI a) (eI b')
            · intro hy
              refine ⟨eI.symm y, ?_, eI.apply_symm_apply y⟩
              rw [squareSubmodule_def] at hy ⊢
              refine Submodule.span_induction
                (p := fun z _ ↦ eI.symm z ∈ squareSubmodule K (idealSubalgebra hI_ideal))
                ?_ (by simp)
                (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
                (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hy
              rintro _ ⟨a, _, b', _, rfl⟩
              rw [map_mul]
              exact mul_mem_squareSubmodule (eI.symm a) (eI.symm b')
          have hfin_eq : Module.finrank K (squareSubmodule K (idealSubalgebra hI_ideal)) =
              Module.finrank K (squareSubmodule K (OfMatrix M_lam)) := by
            rw [← LinearEquiv.finrank_map_eq (toLinearEquiv eI)
              (squareSubmodule K (idealSubalgebra hI_ideal)), hmap_eq]
          have hMlam_dim : Module.finrank K (squareSubmodule K (OfMatrix M_lam)) = 1 := by
            let v : OfMatrix M_lam := ∑ j : Fin k, stdBasis M_lam j
            have hv_ne : v ≠ 0 := fun h0 ↦ by
              have hv0 := congrFun h0 ⟨0, hk1⟩
              simp only [v, ofMatrix_sum_apply, stdBasis_apply, ofMatrix_zero_apply] at hv0
              rw [Finset.sum_eq_single ⟨0, hk1⟩] at hv0
              · simp at hv0
              · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj
              · intro hni; exact (hni (Finset.mem_univ _)).elim
            have hsp_eq : squareSubmodule K (OfMatrix M_lam) = Submodule.span K {v} := by
              rw [squareSubmodule_eq_span_mul_self (stdBasis M_lam) (isNaturalBasis_stdBasis _)]
              refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
              · rintro _ ⟨i, rfl⟩
                dsimp only
                have hi_sq : stdBasis M_lam i * stdBasis M_lam i = lam i • v :=
                  ofMatrix_ext fun t ↦ by
                    rw [stdBasis_mul_self]
                    simp only [v, M_lam, Matrix.of_apply, ofMatrix_smul_apply,
                      ofMatrix_sum_apply, stdBasis_apply]
                    rw [Finset.sum_eq_single t]
                    · simp
                    · intro j _ hjt; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjt
                    · intro hni; exact (hni (Finset.mem_univ _)).elim
                rw [hi_sq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
              · rintro _ rfl
                obtain ⟨j₀, hj₀⟩ := hlam_ne
                have hj₀_sq : stdBasis M_lam j₀ * stdBasis M_lam j₀ = lam j₀ • v :=
                  ofMatrix_ext fun t ↦ by
                    rw [stdBasis_mul_self]
                    simp only [v, M_lam, Matrix.of_apply, ofMatrix_smul_apply,
                      ofMatrix_sum_apply, stdBasis_apply]
                    rw [Finset.sum_eq_single t]
                    · simp
                    · intro j _ hjt; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjt
                    · intro hni; exact (hni (Finset.mem_univ _)).elim
                have hv_eq : v = (lam j₀)⁻¹ • (stdBasis M_lam j₀ * stdBasis M_lam j₀) := by
                  rw [hj₀_sq, smul_smul, inv_mul_cancel₀ hj₀, one_smul]
                rw [hv_eq]
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j₀, rfl⟩)
            rw [hsp_eq, finrank_span_singleton hv_ne]
          have hsq_I_dim : Module.finrank K (squareSubmodule K (idealSubalgebra hI_ideal)) = 1 :=
            hfin_eq.trans hMlam_dim
          have hI2_eq := LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective incl
              Subtype.val_injective (squareSubmodule K (idealSubalgebra hI_ideal))).symm
          exact hI2_eq.trans hsq_I_dim
        have hk_le2 : k ≤ 2 := by
          let O := Finset.univ.filter (fun i : ι ↦ i ∉ S_fin)
          let gen : Finset A := O.image (fun i ↦ b₀ i * b₀ i)
          let I_out : Submodule K A := Submodule.span K (gen : Set A)
          have hsq_le : squareSubmodule K A ≤ I₂ ⊔ I_out := by
            rw [squareSubmodule_eq_span_mul_self b₀ hb₀, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            by_cases hiS : i ∈ S_fin
            · have hiI : b₀ i ∈ I := hI_finspan ▸ Submodule.subset_span ⟨i, hiS, rfl⟩
              have hmem : (⟨b₀ i, hiI⟩ : idealSubalgebra hI_ideal) *
                  ⟨b₀ i, hiI⟩ ∈ squareSubmodule K (idealSubalgebra hI_ideal) :=
                mul_mem_squareSubmodule _ _
              exact Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨_, hmem, rfl⟩)
            · exact Submodule.mem_sup_right (Submodule.subset_span
                (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, by simp [O, hiS], rfl⟩)))
          have hdim_out : Module.finrank K ↥I_out ≤ O.card := by
            have hle : Module.finrank K ↥I_out ≤ (gen : Set A).toFinset.card :=
              finrank_span_le_card (gen : Set A)
            have htf : (gen : Set A).toFinset = gen := by ext x; simp
            rw [htf] at hle
            exact hle.trans Finset.card_image_le
          have hO_card : O.card = n - k := by
            have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
              (· ∈ S_fin)
            rw [Finset.card_univ, hcard_n] at hpart
            have hS_filt : (Finset.univ.filter (· ∈ S_fin)).card = S_fin.card := by
              congr 1; ext i; simp
            rw [hS_filt, hScard_eq_k] at hpart
            change k + O.card = n at hpart; omega
          have hsq_dim : Module.finrank K (squareSubmodule K A) = n - 1 := by
            have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv
              (by rw [hdim_n]; exact hn_pos : 1 ≤ Module.finrank K A)).mp hmax
            omega
          have hk_le_n : k ≤ n := by
            have h := Finset.card_le_univ S_fin
            rw [hScard_eq_k, hcard_n] at h; exact h
          have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq I₂ I_out
          have hmono := Submodule.finrank_mono hsq_le
          omega
        have hk_eq2 : k = 2 := by omega
        have hScard2 : S_fin.card = 2 := hScard_eq_k.trans hk_eq2
        obtain ⟨a, b_idx, hab, hS_pair⟩ := Finset.card_eq_two.mp hScard2
        have hI_pair : I = Submodule.span K {b₀ a, b₀ b_idx} := by
          rw [hI_finspan, hS_pair]; simp
        have ha_sq : b₀ a * b₀ a ≠ 0 :=
          (isNonDegenerate_iff_forall_mul_self_ne_zero b₀ hb₀).mp hnd a
        have hb_sq : b₀ b_idx * b₀ b_idx ≠ 0 :=
          (isNonDegenerate_iff_forall_mul_self_ne_zero b₀ hb₀).mp hnd b_idx
        have ha_mem_I : b₀ a * b₀ a ∈ I := by
          have haI : b₀ a ∈ I := hI_pair ▸ Submodule.subset_span (Set.mem_insert _ _)
          exact hI_ideal.1 (b₀ a) (b₀ a) haI
        have hb_mem_I : b₀ b_idx * b₀ b_idx ∈ I := by
          have hbI : b₀ b_idx ∈ I := hI_pair ▸ Submodule.subset_span (Or.inr rfl)
          exact hI_ideal.1 (b₀ b_idx) (b₀ b_idx) hbI
        have hcol_sq : ∃ c : K, b₀ b_idx * b₀ b_idx = c • (b₀ a * b₀ a) := by
          have haI : b₀ a ∈ I := hI_pair ▸ Submodule.subset_span (Set.mem_insert _ _)
          have hbI : b₀ b_idx ∈ I := hI_pair ▸ Submodule.subset_span (Or.inr rfl)
          let b_a : idealSubalgebra hI_ideal := ⟨b₀ a, haI⟩
          let b_b : idealSubalgebra hI_ideal := ⟨b₀ b_idx, hbI⟩
          have ha_in_J : b₀ a * b₀ a ∈ I₂ :=
            Submodule.mem_map.mpr ⟨b_a * b_a, mul_mem_squareSubmodule _ _, rfl⟩
          have hb_in_J : b₀ b_idx * b₀ b_idx ∈ I₂ :=
            Submodule.mem_map.mpr ⟨b_b * b_b, mul_mem_squareSubmodule _ _, rfl⟩
          have hJ_sp : Submodule.span K {b₀ a * b₀ a} = I₂ :=
            Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_in_J))
              (by rw [finrank_span_singleton ha_sq, hdim_I2])
          exact (Submodule.mem_span_singleton.mp (hJ_sp ▸ hb_in_J)).imp fun c hc ↦ hc.symm
        obtain ⟨u₀, u₁, hu0_sq, hu1_sq⟩ := twoDim_normalize_basis_pair hsolv ha_sq hb_sq
          (hb₀ a b_idx hab) (hb₀ b_idx a hab.symm) (hI_pair ▸ ha_mem_I) hcol_sq
        have hn2_le : 2 ≤ n := by
          have hle := Finset.card_le_univ S_fin
          rw [hScard2, hcard_n] at hle
          exact hle
        have hI_der : derivedSeries K A (n - 2) = I := by
          rw [← hdim_n]
          exact eq_derivedSeries_of_finrank_ideal hmax hI_ideal (by omega)
            (by rw [hdim_n]; omega) (hk_eq_dim.trans hk_eq2)
        have hI_eq_span_pair : I = Submodule.span K (b₀ '' ({a, b_idx} : Set ι)) := by
          rw [hI_pair, Set.image_pair]
        have hI_sp_ideal : IsTwoSidedIdealSubmodule K
            (Submodule.span K (b₀ '' ({a, b_idx} : Set ι))) :=
          hI_eq_span_pair ▸ hI_ideal
        by_cases hn2 : n = 2
        · have : IsEmpty (Fin (n - 2)) := ⟨fun i ↦ by have := i.isLt; omega⟩
          have he_Q_eq : IsEmpty {i : ι // i ∉ ({a, b_idx} : Set ι)} := by
            refine ⟨fun i ↦ ?_⟩
            have hS_univ : ({a, b_idx} : Finset ι) = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab, hcard_n, hn2])
            have hi_in : i.1 ∈ ({a, b_idx} : Finset ι) := hS_univ ▸ Finset.mem_univ i.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
            exact i.2 hi_in
          let e_Q : Fin (n - 2) ≃ {i : ι // i ∉ ({a, b_idx} : Set ι)} :=
            Equiv.equivOfIsEmpty _ _
          let e : Fin n ≃ ι := prependTwoEquiv hab e_Q (by omega)
          let u : Fin n → Kˣ := fun k ↦ if k.val = 0 then u₀ else u₁
          let f := (b₀.reindex e.symm).unitsSMul u
          have hf_nat : IsNaturalBasis f := fun i j hij ↦ by
            simp only [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
              Equiv.symm_symm, Units.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]
            rw [hb₀ _ _ (fun h ↦ hij (e.injective h)), smul_zero]
          have hf0 : f ⟨0, by omega⟩ = (u₀ : K) • b₀ a := by
            rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
              Units.smul_def]
            change (u ⟨0, by omega⟩ : K) • b₀ (prependTwoEquiv hab e_Q (by omega) ⟨0, by omega⟩) = _
            rw [prependTwoEquiv_zero]; simp [u]
          have hf1 : f ⟨1, by omega⟩ = (u₁ : K) • b₀ b_idx := by
            rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
              Units.smul_def]
            change (u ⟨1, by omega⟩ : K) • b₀ (prependTwoEquiv hab e_Q (by omega) ⟨1, by omega⟩) = _
            rw [prependTwoEquiv_one]; simp [u]
          have hf0_sq : f ⟨0, by omega⟩ * f ⟨0, by omega⟩ =
              f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
            rw [hf0, hf1]; exact hu0_sq
          have hf1_sq : f ⟨1, by omega⟩ * f ⟨1, by omega⟩ =
              -(f ⟨0, by omega⟩ + f ⟨1, by omega⟩) := by
            rw [hf0, hf1]; exact hu1_sq
          have hrk : (structureMatrix f).rank = n - 1 := by
            rw [rank_structureMatrix_eq_finrank_squareSubmodule f hf_nat]
            have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule hEvo hsolv
              (by rw [hdim_n]; omega : 1 ≤ Module.finrank K A)).mp hmax
            omega
          refine ⟨e, u, hrk, {0}, ?_⟩
          refine ⟨fun s hs ↦ by
            simp only [Finset.mem_singleton] at hs; subst hs; exact ⟨by omega, by simp⟩,
            fun i j hij ↦ by
              left; refine ⟨0, Finset.mem_singleton_self 0, by omega, by omega⟩,
            fun s hs ↦ by
              simp only [Finset.mem_singleton] at hs
              have hs0 : s = ⟨0, by omega⟩ := Fin.ext hs
              have hs1 : (⟨s.val + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              refine ⟨by omega, ?_, ?_, ?_, ?_⟩
              · rw [hs0, structureMatrix_apply, hf0_sq, map_add, f.repr_self, f.repr_self]
                simp [Fin.ext_iff]
              · rw [hs1, hs0, structureMatrix_apply, hf0_sq, map_add, f.repr_self, f.repr_self]
                simp [Fin.ext_iff]
              · rw [hs1, hs0, structureMatrix_apply, hf1_sq, map_neg, map_add, f.repr_self,
                  f.repr_self]
                simp [Fin.ext_iff]
              · rw [hs1, structureMatrix_apply, hf1_sq, map_neg, map_add, f.repr_self, f.repr_self]
                simp [Fin.ext_iff],
            fun i hi_not hprev_not ↦ by
              exfalso
              by_cases hi0 : i.val = 0
              · exact hi_not (by rw [hi0]; exact Finset.mem_singleton_self 0)
              · have hi1 : i.val = 1 := by omega
                exact hprev_not ⟨by omega, by rw [hi1]; exact Finset.mem_singleton_self 0⟩⟩
        · have hn3 : 3 ≤ n := by omega
          let Q := IdealQuotient hI_sp_ideal
          have : FiniteDimensional K Q :=
            Module.Finite.of_surjective (idealQuotientMk hI_sp_ideal : A →ₗ[K] Q)
              (idealQuotientMk_surjective hI_sp_ideal)
          have hdim_I_sp :
              Module.finrank K ↥(Submodule.span K (b₀ '' ({a, b_idx} : Set ι))) = 2 := by
            rw [← hI_eq_span_pair]; exact hk_eq_dim.trans hk_eq2
          have hdim_Q : Module.finrank K Q = n - 2 := by
            have htot := Submodule.finrank_quotient_add_finrank
              (Submodule.span K (b₀ '' ({a, b_idx} : Set ι)))
            change Module.finrank K Q + _ = Module.finrank K A at htot
            omega
          have hI_der_eq : derivedSeries K A (n - 2) =
              Submodule.span K (b₀ '' ({a, b_idx} : Set ι)) :=
            hI_der.trans hI_eq_span_pair
          have hI_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 2)) :=
            hI_der_eq ▸ hI_sp_ideal
          have hmax_n : IsSolvableOfIndex K A (n + 1) := by
            have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdim_n] at h
          have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
            (by omega : 1 ≤ n - 1) (by omega : n - 1 < n + 1) hI_der_ideal
          have hQ_max : HasMaxSolvabilityIndex K Q := by
            rw [hasMaxSolvabilityIndex_iff, hdim_Q, show n - 2 + 1 = n - 1 by omega]
            exact (isSolvableOfIndex_idealQuotient_eq_iff hI_der_eq hI_der_ideal
              hI_sp_ideal).mp hQ_crit.2
          have hQ_super : IsSupersolvable K Q := isSupersolvable_idealQuotient hsuper hI_sp_ideal
          let q₀ := quotientNaturalBasis b₀ hI_sp_ideal
          have hq₀ := isNaturalBasis_quotientNaturalBasis b₀ hb₀ hI_sp_ideal
          obtain ⟨e_Q, u_Q, _, starts_Q, hblocks_Q⟩ :=
            ih (n - 2) (by omega) hdim_Q q₀ hq₀ hQ_max.isSolvable hQ_max hQ_super
          let e : Fin n ≃ ι := prependTwoEquiv hab e_Q (by omega)
          let u : Fin n → Kˣ := fun k ↦
            if h0 : k.val = 0 then u₀
            else if h1 : k.val = 1 then u₁
            else u_Q ⟨k.val - 2, by omega⟩
          let f := (b₀.reindex e.symm).unitsSMul u
          have hf_nat : IsNaturalBasis f := fun i j hij ↦ by
            simp only [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
              Equiv.symm_symm, Units.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]
            rw [hb₀ _ _ (fun h ↦ hij (e.injective h)), smul_zero]
          have hf0 : f ⟨0, by omega⟩ = (u₀ : K) • b₀ a := by
            rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
              Units.smul_def]
            change (u ⟨0, by omega⟩ : K) • b₀ (prependTwoEquiv hab e_Q (by omega) ⟨0, by omega⟩) = _
            rw [prependTwoEquiv_zero]; simp [u]
          have hf1 : f ⟨1, by omega⟩ = (u₁ : K) • b₀ b_idx := by
            rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
              Units.smul_def]
            change (u ⟨1, by omega⟩ : K) • b₀ (prependTwoEquiv hab e_Q (by omega) ⟨1, by omega⟩) = _
            rw [prependTwoEquiv_one]; simp [u]
          have hf0_sq : f ⟨0, by omega⟩ * f ⟨0, by omega⟩ =
              f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
            rw [hf0, hf1]; exact hu0_sq
          have hf1_sq : f ⟨1, by omega⟩ * f ⟨1, by omega⟩ =
              -(f ⟨0, by omega⟩ + f ⟨1, by omega⟩) := by
            rw [hf0, hf1]; exact hu1_sq
          have hMQ : ∀ j k : Fin (n - 2),
              structureMatrix ((q₀.reindex e_Q.symm).unitsSMul u_Q) j k =
                structureMatrix f ⟨j.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ :=
            structureMatrix_tailTwo_unitsSMul_eq (by omega) b₀ hab hI_sp_ideal e_Q u_Q u₀ u₁
          have h00 : structureMatrix f ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
            rw [structureMatrix_apply, hf0_sq, map_add, f.repr_self, f.repr_self]
            simp [Fin.ext_iff]
          have h01 : structureMatrix f ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
            rw [structureMatrix_apply, hf0_sq, map_add, f.repr_self, f.repr_self]
            simp [Fin.ext_iff]
          have h10 : structureMatrix f ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by
            rw [structureMatrix_apply, hf1_sq, map_neg, map_add, f.repr_self, f.repr_self]
            simp [Fin.ext_iff]
          have h11 : structureMatrix f ⟨1, by omega⟩ ⟨1, by omega⟩ = -1 := by
            rw [structureMatrix_apply, hf1_sq, map_neg, map_add, f.repr_self, f.repr_self]
            simp [Fin.ext_iff]
          have h0_tail : ∀ j : Fin n, 2 ≤ j.val → structureMatrix f ⟨0, by omega⟩ j = 0 := by
            intro j hj
            rw [structureMatrix_apply, hf0_sq, map_add, f.repr_self, f.repr_self,
              Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega),
              Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega), add_zero]
          have h1_tail : ∀ j : Fin n, 2 ≤ j.val → structureMatrix f ⟨1, by omega⟩ j = 0 := by
            intro j hj
            rw [structureMatrix_apply, hf1_sq, map_neg, map_add, f.repr_self, f.repr_self,
              Finsupp.neg_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega),
              Finsupp.single_eq_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega), add_zero, neg_zero]
          have hrk : (structureMatrix f).rank = n - 1 := by
            rw [rank_structureMatrix_eq_finrank_squareSubmodule f hf_nat]
            have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
              (IsEvolutionAlgebra.of_basis b₀ hb₀) hsolv
              (by omega : 1 ≤ Module.finrank K A)).mp hmax
            omega
          exact ⟨e, u, hrk, insert 0 (starts_Q.image (· + 2)),
            isBlockLowerTriangularWithBlocks_tailTwo_bwd (by omega) h00 h01 h10 h11
              h0_tail h1_tail hMQ hblocks_Q⟩
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, b₀ i₀ * b₀ i₀ = 0 := by
          by_contra hall; push Not at hall
          exact hnd ((isNonDegenerate_iff_forall_mul_self_ne_zero b₀ hb₀).mpr hall)
        let I : Submodule K A := Submodule.span K (b₀ '' ({i₀} : Set ι))
        have hI_ideal : IsTwoSidedIdealSubmodule K I :=
          isTwoSidedIdealSubmodule_span_image_of_closed b₀ hb₀ fun i hi ↦ by
            simp only [Set.mem_singleton_iff] at hi; subst hi; rw [hi₀]; exact Submodule.zero_mem _
        by_cases hn1 : n = 1
        · have : IsEmpty (Fin (n - 1)) := ⟨fun i ↦ by have := i.isLt; omega⟩
          have he_Q_eq : IsEmpty {i : ι // i ∉ ({i₀} : Set ι)} := by
            refine ⟨fun i ↦ ?_⟩
            have h1 : ({i₀} : Finset ι) = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [Finset.card_singleton, hcard_n, hn1])
            exact i.2 (Finset.mem_singleton.mp (h1 ▸ Finset.mem_univ i.1))
          let e_Q : Fin (n - 1) ≃ {i : ι // i ∉ ({i₀} : Set ι)} := Equiv.equivOfIsEmpty _ _
          let e : Fin n ≃ ι := prependOneEquiv i₀ e_Q (by omega)
          let u : Fin n → Kˣ := fun _ ↦ 1
          let f := (b₀.reindex e.symm).unitsSMul u
          have hf0 : f ⟨0, by omega⟩ = b₀ i₀ := by
            rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
            change (1 : Kˣ) • b₀ (prependOneEquiv i₀ e_Q (by omega) ⟨0, by omega⟩) = _
            rw [prependOneEquiv_zero, one_smul]
          have hf0_sq : f ⟨0, by omega⟩ * f ⟨0, by omega⟩ = 0 := by rw [hf0, hi₀]
          have hrk : (structureMatrix f).rank = n - 1 := by
            rw [rank_structureMatrix_eq_finrank_squareSubmodule f (fun i j hij ↦ by
              simp only [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
                Equiv.symm_symm, u, one_smul]
              exact hb₀ _ _ fun h ↦ hij (e.injective h))]
            have hn_pos' : 1 ≤ Module.finrank K A := by rw [hdim_n]; exact hn_pos
            have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
              (IsEvolutionAlgebra.of_basis b₀ hb₀) hsolv hn_pos').mp hmax
            omega
          refine ⟨e, u, hrk, ∅, ?_⟩
          refine ⟨fun _ h ↦ by simp at h, fun i j hij ↦ by omega,
            fun s hs ↦ by simp at hs, fun i _ _ ↦ ?_⟩
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hi0, structureMatrix_apply, hf0_sq, map_zero, Finsupp.zero_apply]
        · have hn2 : 2 ≤ n := by omega
          let Q := IdealQuotient hI_ideal
          have : FiniteDimensional K Q :=
            Module.Finite.of_surjective (idealQuotientMk hI_ideal : A →ₗ[K] Q)
              (idealQuotientMk_surjective hI_ideal)
          have hI_dim : Module.finrank K ↥I = 1 := by
            rw [show I = Submodule.span K {b₀ i₀} by simp [I],
              finrank_span_singleton (b₀.ne_zero i₀)]
          have hI_der : derivedSeries K A (n - 1) = I := by
            rw [← hdim_n]
            exact eq_derivedSeries_of_finrank_ideal hmax hI_ideal (by omega)
              (by rw [hdim_n]; omega) hI_dim
          have hI_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 1)) :=
            hI_der ▸ hI_ideal
          have hdim_Q : Module.finrank K Q = n - 1 := by
            have htot := Submodule.finrank_quotient_add_finrank I
            change Module.finrank K Q + Module.finrank K ↥I = Module.finrank K A at htot
            omega
          have hmax_n : IsSolvableOfIndex K A (n + 1) := by
            have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdim_n] at h
          have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
            (by omega : 1 ≤ n) (by omega : n < n + 1) hI_der_ideal
          have hQ_max : HasMaxSolvabilityIndex K Q := by
            rw [hasMaxSolvabilityIndex_iff, hdim_Q, show n - 1 + 1 = n by omega]
            exact (isSolvableOfIndex_idealQuotient_eq_iff hI_der hI_der_ideal
              hI_ideal).mp hQ_crit.2
          have hQ_super : IsSupersolvable K Q := isSupersolvable_idealQuotient hsuper hI_ideal
          let q₀ := quotientNaturalBasis b₀ hI_ideal
          have hq₀ := isNaturalBasis_quotientNaturalBasis b₀ hb₀ hI_ideal
          obtain ⟨e_Q, u_Q, _, starts_Q, hblocks_Q⟩ :=
            ih (n - 1) (by omega) hdim_Q q₀ hq₀ hQ_max.isSolvable hQ_max hQ_super
          let e : Fin n ≃ ι := prependOneEquiv i₀ e_Q (by omega)
          let u : Fin n → Kˣ := fun k ↦ if h0 : k.val = 0 then 1 else u_Q ⟨k.val - 1, by omega⟩
          let f := (b₀.reindex e.symm).unitsSMul u
          have hf_nat : IsNaturalBasis f := fun i j hij ↦ by
            simp only [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
              Equiv.symm_symm, Units.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]
            rw [hb₀ _ _ (fun h ↦ hij (e.injective h)), smul_zero]
          have hf0 : f ⟨0, by omega⟩ = b₀ i₀ := by
            rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
              Units.smul_def]
            change ((u ⟨0, by omega⟩ : K) •
              b₀ (prependOneEquiv i₀ e_Q (by omega) ⟨0, by omega⟩)) = _
            rw [prependOneEquiv_zero]; simp [u]
          have h0_row : ∀ j : Fin n, structureMatrix f ⟨0, by omega⟩ j = 0 := fun j ↦ by
            rw [structureMatrix_apply, hf0, hi₀, map_zero, Finsupp.zero_apply]
          have hMQ : ∀ j k : Fin (n - 1),
              structureMatrix ((q₀.reindex e_Q.symm).unitsSMul u_Q) j k =
                structureMatrix f ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ :=
            structureMatrix_tailOne_unitsSMul_eq (by omega) b₀ i₀ hI_ideal e_Q u_Q 1
          have hrk : (structureMatrix f).rank = n - 1 := by
            rw [rank_structureMatrix_eq_finrank_squareSubmodule f hf_nat]
            have h := (hasMaxSolvabilityIndex_iff_finrank_squareSubmodule
              (IsEvolutionAlgebra.of_basis b₀ hb₀) hsolv
              (by omega : 1 ≤ Module.finrank K A)).mp hmax
            omega
          exact ⟨e, u, hrk, starts_Q.image (· + 1),
            isBlockLowerTriangularWithBlocks_tailOne_bwd (by omega) h0_row hMQ hblocks_Q⟩

/-- Implication `(i) → (ii)` of **Theorem 6.10**: if a
finite-dimensional solvable evolution algebra with maximum index of solvability is supersolvable,
then any natural basis `b₀` can be permuted and rescaled to a natural basis whose structure matrix
is block lower triangular with `1 × 1` zero blocks and `2 × 2` blocks `[[1, 1], [-1, -1]]` on its
diagonal and rank `dim A - 1`. -/
theorem exists_perm_unitsSMul_isSupersolvableMaxIndexMatrix_of_isSupersolvable
    {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hsuper : IsSupersolvable K A) :
    ∃ (e : Fin (Module.finrank K A) ≃ ι) (u : Fin (Module.finrank K A) → Kˣ),
      IsSupersolvableMaxIndexMatrix
        (structureMatrix ((b₀.reindex e.symm).unitsSMul u)) := by
  have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
  have := Fintype.ofFinite ι
  classical
  exact exists_perm_unitsSMul_isSupersolvableMaxIndexMatrix_aux (Module.finrank K A) rfl
    b₀ hb₀ hsolv hmax hsuper

end ImplicationOneToTwo

/-! ### 2. Implication `(ii) → (iii)` of Theorem 6.10 -/

section ImplicationTwoToThree

private def derivedSeriesSubalg {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (j : ℕ) : NonUnitalSubalgebra K A where
  carrier := derivedSeries K A j
  mul_mem' {x y} hx hy :=
    derivedSeries_antitone_crit (Nat.le_succ j) (by
      rw [derivedSeries_succ]; exact mul_mem_mulSubmodule hx hy)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' r _ hx := (derivedSeries K A j).smul_mem r hx

private theorem isBasicIdeal_of_reindex_iff {K A ι ι' : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A]
    (b : Module.Basis ι K A) (e : ι ≃ ι') (I : Submodule K A) :
    IsBasicIdeal (b.reindex e) I ↔ IsBasicIdeal b I :=
  isBasicIdeal_reindex_iff b e I

private theorem not_two_consecutive_not_isBasicIdeal_of_blockNormalForm_aux
    {K : Type*} [Field K] :
    ∀ (n : ℕ) {A : Type*} [NonUnitalNonAssocRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A = n →
      (b : Module.Basis (Fin n) K A) → IsNaturalBasis b →
      HasMaxSolvabilityIndex K A →
      (∃ starts : Finset ℕ, IsBlockLowerTriangularWithBlocks (structureMatrix b) starts) →
      ∀ k : ℕ, IsBasicIdeal b (derivedSeries K A k) ∨
        IsBasicIdeal b (derivedSeries K A (k + 1)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ _ hdim b hb hmax ⟨starts, hblocks⟩ k
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : Subsingleton A := (Module.finrank_zero_iff (R := K)).mp hdim
      rcases k with _ | k'
      · left; rw [derivedSeries_zero]; exact isBasicIdeal_top b
      · right
        have hbot : derivedSeries K A (k' + 2) = ⊥ :=
          eq_bot_iff.mpr fun x _ ↦ (Submodule.mem_bot K).mpr (Subsingleton.elim x 0)
        rw [hbot]; exact isBasicIdeal_bot b
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hkn : n - 1 ≤ k
      · right
        have hbot_n : derivedSeries K A n = ⊥ := by
          have h := hmax.2.1; rw [hdim] at h; rwa [Nat.add_sub_cancel] at h
        have hbot : derivedSeries K A (k + 1) = ⊥ :=
          le_bot_iff.mp (hbot_n ▸ derivedSeries_antitone_crit (by omega))
        rw [hbot]; exact isBasicIdeal_bot b
      · have hk_lt : k + 1 < n := by omega
        rcases hblocks with ⟨h1, h2, h3, h4⟩
        by_cases h0_in : 0 ∈ starts
        · obtain ⟨hn2_lt, h1_not⟩ := h1 0 h0_in
          have hn2 : 2 ≤ n := by omega
          obtain ⟨h_lt0, hm00, hm01, hm10, hm11⟩ := h3 ⟨0, hn_pos⟩ h0_in
          have hm0_tail : ∀ j : Fin n, 2 ≤ j.val →
              structureMatrix b ⟨0, hn_pos⟩ j = 0 := fun j hj ↦ by
            rcases h2 ⟨0, hn_pos⟩ j (by dsimp; omega) with ⟨s, _, hs0, hj1⟩ | hzero
            · exfalso; dsimp at hs0 hj1; omega
            · exact hzero
          have hm1_tail : ∀ j : Fin n, 2 ≤ j.val →
              structureMatrix b ⟨1, hn2_lt⟩ j = 0 := fun j hj ↦ by
            rcases h2 ⟨1, hn2_lt⟩ j (by dsimp; omega) with ⟨s, hs, hs1, _⟩ | hzero
            · exfalso; dsimp at hs1; rw [← hs1] at hs; exact h1_not hs
            · exact hzero
          let I : Submodule K A :=
            Submodule.span K (b '' ({⟨0, hn_pos⟩, ⟨1, hn2_lt⟩} : Set (Fin n)))
          have hb0_sq : b ⟨0, hn_pos⟩ * b ⟨0, hn_pos⟩ = b ⟨0, hn_pos⟩ + b ⟨1, hn2_lt⟩ := by
            rw [mul_self_eq_sum_structureMatrix b ⟨0, hn_pos⟩]
            have hsub_eq : (∑ j : Fin n, structureMatrix b ⟨0, hn_pos⟩ j • b j) =
                structureMatrix b ⟨0, hn_pos⟩ ⟨0, hn_pos⟩ • b ⟨0, hn_pos⟩ +
                structureMatrix b ⟨0, hn_pos⟩ ⟨1, hn2_lt⟩ • b ⟨1, hn2_lt⟩ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))]
              have h1_mem : (⟨1, hn2_lt⟩ : Fin n) ∈
                  (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩ :=
                Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ h1_mem, ← add_assoc]
              have hrest : (∑ j ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩).erase
                  ⟨1, hn2_lt⟩, structureMatrix b ⟨0, hn_pos⟩ j • b j) = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  rcases Finset.mem_erase.mp hj with ⟨hj1, hj0'⟩
                  have hj0 := (Finset.mem_erase.mp hj0').1
                  have hj_ge2 : 2 ≤ j.val := by
                    have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                    have hne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
                    omega
                  rw [hm0_tail j hj_ge2, zero_smul]
              rw [hrest, add_zero]
            rw [hsub_eq, hm00, show (⟨0 + 1, h_lt0⟩ : Fin n) = ⟨1, hn2_lt⟩ from rfl, hm01,
              one_smul, one_smul]
          have hb1_sq : b ⟨1, hn2_lt⟩ * b ⟨1, hn2_lt⟩ = -(b ⟨0, hn_pos⟩ + b ⟨1, hn2_lt⟩) := by
            rw [mul_self_eq_sum_structureMatrix b ⟨1, hn2_lt⟩]
            have hsub_eq : (∑ j : Fin n, structureMatrix b ⟨1, hn2_lt⟩ j • b j) =
                structureMatrix b ⟨1, hn2_lt⟩ ⟨0, hn_pos⟩ • b ⟨0, hn_pos⟩ +
                structureMatrix b ⟨1, hn2_lt⟩ ⟨1, hn2_lt⟩ • b ⟨1, hn2_lt⟩ := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn_pos⟩ : Fin n))]
              have h1_mem : (⟨1, hn2_lt⟩ : Fin n) ∈
                  (Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩ :=
                Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ h1_mem, ← add_assoc]
              have hrest : (∑ j ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, hn_pos⟩).erase
                  ⟨1, hn2_lt⟩, structureMatrix b ⟨1, hn2_lt⟩ j • b j) = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  rcases Finset.mem_erase.mp hj with ⟨hj1, hj0'⟩
                  have hj0 := (Finset.mem_erase.mp hj0').1
                  have hj_ge2 : 2 ≤ j.val := by
                    have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                    have hne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
                    omega
                  rw [hm1_tail j hj_ge2, zero_smul]
              rw [hrest, add_zero]
            rw [hsub_eq, show (⟨0 + 1, h_lt0⟩ : Fin n) = ⟨1, hn2_lt⟩ from rfl, hm10, hm11,
              neg_one_smul, neg_one_smul, ← neg_add]
          have hI_basic : IsBasicIdeal b I :=
            isBasicIdeal_span_image_of_closed b hb fun i hi ↦ by
              rcases hi with rfl | rfl
              · rw [hb0_sq]
                exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨0, hn_pos⟩, Or.inl rfl, rfl⟩)
                  (Submodule.subset_span ⟨⟨1, hn2_lt⟩, Or.inr rfl, rfl⟩)
              · rw [hb1_sq]
                exact Submodule.neg_mem _ (Submodule.add_mem _
                  (Submodule.subset_span ⟨⟨0, hn_pos⟩, Or.inl rfl, rfl⟩)
                  (Submodule.subset_span ⟨⟨1, hn2_lt⟩, Or.inr rfl, rfl⟩))
          let hI_ideal := hI_basic.1
          have hI_dim : Module.finrank K ↥I = 2 := by
            let idx : Fin 2 → Fin n := fun r ↦ if r = 0 then ⟨0, hn_pos⟩ else ⟨1, hn2_lt⟩
            have hli : LinearIndependent K (b ∘ idx) :=
              b.linearIndependent.comp idx fun a c h ↦ by
                fin_cases a <;> fin_cases c <;> simp [idx] at h ⊢
            have hrng : Set.range (b ∘ idx) = b '' ({⟨0, hn_pos⟩, ⟨1, hn2_lt⟩} : Set (Fin n)) := by
              ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_image,
                Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two, idx]
              exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨_, Or.inl rfl, h0⟩) (fun h1 ↦ ⟨_, Or.inr rfl, h1⟩),
                fun ⟨i, hi, hx⟩ ↦ hi.elim (fun h0 ↦ Or.inl (by simpa [h0] using hx))
                  (fun h1 ↦ Or.inr (by simpa [h1] using hx))⟩
            change Module.finrank K ↥(Submodule.span K _) = 2
            rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin]
          have hI_der : derivedSeries K A (n - 2) = I := by
            rw [← hdim]
            exact eq_derivedSeries_of_finrank_ideal hmax hI_ideal (by omega)
              (by rw [hdim]; omega) hI_dim
          by_cases hk2 : k = n - 2
          · left; rw [hk2, hI_der]; exact hI_basic
          · by_cases hk3 : k + 1 = n - 2
            · right; rw [hk3, hI_der]; exact hI_basic
            · have hk1_le : k + 1 ≤ n - 2 := by omega
              let Q := IdealQuotient hI_ideal
              have : FiniteDimensional K Q :=
                Module.Finite.of_surjective (idealQuotientMk hI_ideal : A →ₗ[K] Q)
                  (idealQuotientMk_surjective hI_ideal)
              have hQ_dim : Module.finrank K Q = n - 2 := by
                have htot := Submodule.finrank_quotient_add_finrank I
                change Module.finrank K Q + Module.finrank K ↥I = Module.finrank K A at htot
                omega
              have hmax_n : IsSolvableOfIndex K A (n + 1) := by
                have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdim] at h
              have hI_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 2)) :=
                hI_der ▸ hI_ideal
              have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
                (by omega : 1 ≤ n - 1) (by omega : n - 1 < n + 1) hI_der_ideal
              have hQ_max : HasMaxSolvabilityIndex K Q := by
                rw [hasMaxSolvabilityIndex_iff, hQ_dim, show n - 2 + 1 = n - 1 by omega]
                exact (isSolvableOfIndex_idealQuotient_eq_iff hI_der hI_der_ideal
                  hI_ideal).mp hQ_crit.2
              let q₀ := quotientNaturalBasis b hI_ideal
              let q := q₀.reindex (tailTwoEquiv hn2)
              have hq : IsNaturalBasis q := fun i j hij ↦ by
                simp only [q, Module.Basis.reindex_apply]
                exact isNaturalBasis_quotientNaturalBasis b hb hI_ideal _ _
                  fun h ↦ hij ((tailTwoEquiv hn2).symm.injective h)
              have hMQ : ∀ j r : Fin (n - 2),
                  structureMatrix q j r =
                    structureMatrix b ⟨j.val + 2, by omega⟩ ⟨r.val + 2, by omega⟩ :=
                structureMatrix_quotientNaturalBasis_tailTwo hn2 b hI_ideal
              have hq_blocks : IsBlockLowerTriangularWithBlocks (structureMatrix q)
                  ((starts.erase 0).image (· - 2)) :=
                isBlockLowerTriangularWithBlocks_tailTwo_fwd hn2
                  ⟨h1, h2, h3, h4⟩ h0_in (structureMatrix q) hMQ
              have hIH := ih (n - 2) (by omega) hQ_dim q hq hQ_max ⟨_, hq_blocks⟩ k
              have hIH' : IsBasicIdeal q₀ (derivedSeries K Q k) ∨
                  IsBasicIdeal q₀ (derivedSeries K Q (k + 1)) := by
                rwa [isBasicIdeal_of_reindex_iff, isBasicIdeal_of_reindex_iff] at hIH
              have hI_le : ∀ j : ℕ, j ≤ n - 2 →
                  idealSubalgebra hI_ideal ≤ derivedSeriesSubalg (K := K) (A := A) j :=
                fun j hj x hx ↦ derivedSeries_antitone_crit hj (by rw [hI_der]; exact hx)
              rcases hIH' with hQk | hQk1
              · left
                rw [derivedSeries_idealQuotient_eq_map hI_ideal k] at hQk
                exact (isBasicIdeal_quotient_iff b hI_ideal (hI_le k (by omega))).mp hQk
              · right
                rw [derivedSeries_idealQuotient_eq_map hI_ideal (k + 1)] at hQk1
                exact (isBasicIdeal_quotient_iff b hI_ideal (hI_le (k + 1) hk1_le)).mp hQk1
        · have hm00 : structureMatrix b ⟨0, hn_pos⟩ ⟨0, hn_pos⟩ = 0 :=
            h4 ⟨0, hn_pos⟩ h0_in (by rintro ⟨hpos, _⟩; dsimp at hpos; omega)
          have hm0_tail : ∀ j : Fin n, 0 < j.val →
              structureMatrix b ⟨0, hn_pos⟩ j = 0 := fun j hj ↦ by
            rcases h2 ⟨0, hn_pos⟩ j hj with ⟨s, hs, hs0, _⟩ | hzero
            · exfalso; dsimp at hs0; exact h0_in (hs0 ▸ hs)
            · exact hzero
          have hb0_sq : b ⟨0, hn_pos⟩ * b ⟨0, hn_pos⟩ = 0 := by
            rw [mul_self_eq_sum_structureMatrix b ⟨0, hn_pos⟩]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj0 : j.val = 0
            · rw [show j = ⟨0, hn_pos⟩ from Fin.ext hj0, hm00, zero_smul]
            · rw [hm0_tail j (Nat.pos_of_ne_zero hj0), zero_smul]
          let I : Submodule K A := Submodule.span K (b '' ({⟨0, hn_pos⟩} : Set (Fin n)))
          have hI_basic : IsBasicIdeal b I :=
            isBasicIdeal_span_image_of_closed b hb fun i hi ↦ by
              simp only [Set.mem_singleton_iff] at hi; subst hi; rw [hb0_sq]
              exact Submodule.zero_mem _
          let hI_ideal := hI_basic.1
          have hI_dim : Module.finrank K ↥I = 1 := by
            rw [show I = Submodule.span K {b ⟨0, hn_pos⟩} by simp [I],
              finrank_span_singleton (b.ne_zero _)]
          have hI_der : derivedSeries K A (n - 1) = I := by
            rw [← hdim]
            exact eq_derivedSeries_of_finrank_ideal hmax hI_ideal (by omega)
              (by rw [hdim]; omega) hI_dim
          by_cases hk1 : k + 1 = n - 1
          · right; rw [hk1, hI_der]; exact hI_basic
          · have hk1_le : k + 1 ≤ n - 1 := by omega
            let Q := IdealQuotient hI_ideal
            have : FiniteDimensional K Q :=
              Module.Finite.of_surjective (idealQuotientMk hI_ideal : A →ₗ[K] Q)
                (idealQuotientMk_surjective hI_ideal)
            have hQ_dim : Module.finrank K Q = n - 1 := by
              have htot := Submodule.finrank_quotient_add_finrank I
              change Module.finrank K Q + Module.finrank K ↥I = Module.finrank K A at htot
              omega
            have hmax_n : IsSolvableOfIndex K A (n + 1) := by
              have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdim] at h
            have hI_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 1)) :=
              hI_der ▸ hI_ideal
            have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
              (by omega : 1 ≤ n) (by omega : n < n + 1) hI_der_ideal
            have hQ_max : HasMaxSolvabilityIndex K Q := by
              rw [hasMaxSolvabilityIndex_iff, hQ_dim, show n - 1 + 1 = n by omega]
              exact (isSolvableOfIndex_idealQuotient_eq_iff hI_der hI_der_ideal
                hI_ideal).mp hQ_crit.2
            let q₀ := quotientNaturalBasis b hI_ideal
            let q := q₀.reindex (tailOneEquiv hn_pos)
            have hq : IsNaturalBasis q := fun i j hij ↦ by
              simp only [q, Module.Basis.reindex_apply]
              exact isNaturalBasis_quotientNaturalBasis b hb hI_ideal _ _
                fun h ↦ hij ((tailOneEquiv hn_pos).symm.injective h)
            have hMQ : ∀ j r : Fin (n - 1),
                structureMatrix q j r =
                  structureMatrix b ⟨j.val + 1, by omega⟩ ⟨r.val + 1, by omega⟩ :=
              structureMatrix_quotientNaturalBasis_tailOne hn_pos b hI_ideal
            have hq_blocks : IsBlockLowerTriangularWithBlocks (structureMatrix q)
                (starts.image (· - 1)) :=
              isBlockLowerTriangularWithBlocks_tailOne_fwd ⟨h1, h2, h3, h4⟩
                h0_in (structureMatrix q) hMQ
            have hIH := ih (n - 1) (by omega) hQ_dim q hq hQ_max ⟨_, hq_blocks⟩ k
            have hIH' : IsBasicIdeal q₀ (derivedSeries K Q k) ∨
                IsBasicIdeal q₀ (derivedSeries K Q (k + 1)) := by
              rwa [isBasicIdeal_of_reindex_iff, isBasicIdeal_of_reindex_iff] at hIH
            have hI_le : ∀ j : ℕ, j ≤ n - 1 →
                idealSubalgebra hI_ideal ≤ derivedSeriesSubalg (K := K) (A := A) j :=
              fun j hj x hx ↦ derivedSeries_antitone_crit hj (by rw [hI_der]; exact hx)
            rcases hIH' with hQk | hQk1
            · left
              rw [derivedSeries_idealQuotient_eq_map hI_ideal k] at hQk
              exact (isBasicIdeal_quotient_iff b hI_ideal (hI_le k (by omega))).mp hQk
            · right
              rw [derivedSeries_idealQuotient_eq_map hI_ideal (k + 1)] at hQk1
              exact (isBasicIdeal_quotient_iff b hI_ideal (hI_le (k + 1) hk1_le)).mp hQk1

end ImplicationTwoToThree

/-! ### 3. Implication `(iii) → (i)` of Theorem 6.10 -/

section ImplicationThreeToOne

private theorem finrank_map_mkQ_add_self_sub {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    {J P : Submodule K A} (hJP : J ≤ P) :
    Module.finrank K ↥(P.map J.mkQ) + Module.finrank K ↥J = Module.finrank K ↥P := by
  let f := J.mkQ.domRestrict P
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrng : LinearMap.range f = P.map J.mkQ := by ext q; simp [f, Submodule.mem_map]
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K ↥J := by
    have hker_eq : LinearMap.ker f = J.comap P.subtype := by ext x; simp [f, Submodule.mem_comap]
    rw [hker_eq, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hJP)]
  rw [hrng, hker] at hrk; exact hrk

private theorem exists_oneDim_ideal_inside_basic_twoDim_penultimate
    {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A)
    (hn2 : 2 ≤ Module.finrank K A)
    {S : Set ι} (hP : IsTwoSidedIdealSubmodule K (Submodule.span K (b₀ '' S)))
    (hP_eq : derivedSeries K A (Module.finrank K A - 2) = Submodule.span K (b₀ '' S)) :
    ∃ J : Submodule K A, IsTwoSidedIdealSubmodule K J ∧ Module.finrank K ↥J = 1 ∧
      J ≤ Submodule.span K (b₀ '' S) := by
  classical
  let P := Submodule.span K (b₀ '' S)
  let P_alg := idealSubalgebra hP
  let S_ty := {i : ι // i ∈ S}
  have hP_dim : Module.finrank K ↥P = 2 := by
    have h := hmax.finrank_derivedSeries (k := Module.finrank K A - 2) (by omega)
    change Module.finrank K ↥(Submodule.span K (b₀ '' S)) = 2
    rw [← hP_eq]; omega
  have : FiniteDimensional K P_alg :=
    FiniteDimensional.of_injective (idealSubalgebra hP).toSubmodule.subtype Subtype.val_injective
  have hP_alg_dim : Module.finrank K P_alg = 2 := hP_dim
  have hc_li : LinearIndependent K
      (fun i : S_ty ↦ (⟨b₀ i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : P_alg)) := by
    rw [linearIndependent_iff]; intro l hl
    have hl' : Finsupp.linearCombination K (fun i : S_ty ↦ b₀ i.1) l = 0 := by
      rw [Finsupp.linearCombination_apply]
      have hval := congrArg Subtype.val hl
      rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_sum_subalg] at hval
      simpa [Finsupp.sum] using hval
    have hcomp := b₀.linearIndependent.comp (fun i : S_ty ↦ i.1) Subtype.val_injective
    exact linearIndependent_iff.mp hcomp l hl'
  have hc_span : ⊤ ≤ Submodule.span K
      (Set.range fun i : S_ty ↦ (⟨b₀ i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : P_alg)) := by
    rintro ⟨x, hx⟩ _
    change x ∈ Submodule.span K (b₀ '' S) at hx
    rw [Submodule.mem_span_image_iff_exists_fun] at hx
    rcases hx with ⟨t, ht, c_fun, rfl⟩
    have hsum : (⟨∑ i : t, c_fun i • b₀ i.1, hx⟩ : P_alg) =
        ∑ i : t, c_fun i • (⟨b₀ i.1, Submodule.subset_span ⟨i.1, ht i.2, rfl⟩⟩ : P_alg) :=
      Subtype.ext (by simp)
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, ht i.2⟩, rfl⟩)
  let c : Module.Basis S_ty K P_alg := Module.Basis.mk hc_li hc_span
  have hc_nat : IsNaturalBasis c := fun i j hij ↦ by
    apply Subtype.ext
    change (c i : A) * (c j : A) = 0
    simp only [c, Module.Basis.mk_apply]
    exact hb₀ i.1 j.1 (fun h ↦ hij (Subtype.ext h))
  have hP_evo : IsEvolutionAlgebra K P_alg := IsEvolutionAlgebra.of_basis c hc_nat
  have hP_solv : IsSolvable K P_alg := by
    rcases hsolv with ⟨m, hm⟩
    refine ⟨m, eq_bot_iff.mpr fun x hx ↦ ?_⟩
    have hincl : ∀ r : ℕ, ∀ y ∈ derivedSeries K P_alg r, (y : A) ∈ derivedSeries K A r := by
      intro r; induction r with
      | zero => intro y _; trivial
      | succ r ihr =>
        intro y hy
        rw [derivedSeries_succ] at hy ⊢
        rw [mulSubmodule_def] at hy
        refine Submodule.span_induction (p := fun (z : P_alg) _ ↦
            (z : A) ∈ mulSubmodule K (derivedSeries K A r) (derivedSeries K A r))
          ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun k _ _ ha ↦ Submodule.smul_mem _ _ ha) hy
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact mul_mem_mulSubmodule (ihr u hu) (ihr v hv)
    have hxA := hincl m x hx
    rw [hm, Submodule.mem_bot] at hxA
    exact (Submodule.mem_bot K).mpr (Subtype.ext hxA)
  have hP_nonab : squareSubmodule K P_alg ≠ ⊥ := by
    intro hsq0
    have hlast_dim : Module.finrank K (derivedSeries K A (Module.finrank K A - 1)) = 1 := by
      have h := hmax.finrank_derivedSeries (k := Module.finrank K A - 1) (by omega); omega
    have hbot : derivedSeries K A (Module.finrank K A - 1) = ⊥ := by
      rw [show Module.finrank K A - 1 = (Module.finrank K A - 2) + 1 by omega,
        derivedSeries_succ, hP_eq, eq_bot_iff, mulSubmodule_le_iff]
      intro x hx y hy
      have hxy : (⟨x, hx⟩ : P_alg) * ⟨y, hy⟩ ∈ squareSubmodule K P_alg :=
        mul_mem_squareSubmodule _ _
      rw [hsq0, Submodule.mem_bot] at hxy
      exact (Submodule.mem_bot K).mpr (congrArg Subtype.val hxy)
    rw [hbot, finrank_bot] at hlast_dim; omega
  obtain ⟨v, hv_ne, hv_ideal_P⟩ : ∃ v : P_alg, v ≠ 0 ∧
      ∀ a : P_alg, v * a ∈ Submodule.span K {v} := by
    rcases twoDim_solvable_evolutionAlgebra_classification hP_alg_dim hP_evo hP_solv with
      hsq0 | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact absurd hsq0 hP_nonab
    · let bM := stdBasis (maxIndexTwoDimMatrix K)
      let v0 := bM 0 + bM 1
      have hv0_ne : v0 ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0
        simp [v0, bM, ofMatrix_add_apply, ofMatrix_zero_apply] at h0
      have hbM0_sq : bM 0 * bM 0 = v0 := ofMatrix_ext fun t ↦ by
        rw [stdBasis_mul_self]; fin_cases t <;> simp [v0, bM, ofMatrix_add_apply]
      have hbM1_sq : bM 1 * bM 1 = -v0 := ofMatrix_ext fun t ↦ by
        rw [stdBasis_mul_self]
        fin_cases t <;> simp [v0, bM, ofMatrix_add_apply, ofMatrix_neg_apply]
      have hv0_mul : ∀ w : OfMatrix (maxIndexTwoDimMatrix K),
          v0 * w ∈ Submodule.span K {v0} := fun w ↦ by
        have hw : w = w 0 • bM 0 + w 1 • bM 1 := ofMatrix_ext fun t ↦ by
          fin_cases t <;> simp [bM, ofMatrix_add_apply, ofMatrix_smul_apply]
        have hnat := isNaturalBasis_stdBasis (maxIndexTwoDimMatrix K)
        rw [hw]
        have hcalc : v0 * (w 0 • bM 0 + w 1 • bM 1) = (w 0 - w 1) • v0 := by
          simp only [v0]
          rw [add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
            mul_smul_comm, hnat 0 1 (by decide), hnat 1 0 (by decide), hbM0_sq, hbM1_sq]
          module
        rw [hcalc]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      refine ⟨e.symm v0, fun h ↦ hv0_ne (by simpa using congrArg e h), fun a ↦ ?_⟩
      rcases Submodule.mem_span_singleton.mp (hv0_mul (e a)) with ⟨k, hk⟩
      refine Submodule.mem_span_singleton.mpr ⟨k, ?_⟩
      have h1 : e (k • e.symm v0) = k • v0 := by rw [map_smul, e.apply_symm_apply]
      have h2 : e (e.symm v0 * a) = v0 * e a := by rw [map_mul, e.apply_symm_apply]
      exact e.injective (h1.trans (hk.trans h2.symm))
    · let bM := stdBasis (nilpotentTwoDimMatrix K)
      let v0 := bM 1
      have hv0_ne : v0 ≠ 0 := fun h ↦ by
        have h1 := congrFun h 1
        simp [v0, bM, ofMatrix_zero_apply] at h1
      have hbM1_sq : bM 1 * bM 1 = 0 := ofMatrix_ext fun t ↦ by
        rw [stdBasis_mul_self]; fin_cases t <;> simp [ofMatrix_zero_apply]
      have hv0_mul : ∀ w : OfMatrix (nilpotentTwoDimMatrix K),
          v0 * w ∈ Submodule.span K {v0} := fun w ↦ by
        have hw : w = w 0 • bM 0 + w 1 • bM 1 := ofMatrix_ext fun t ↦ by
          fin_cases t <;> simp [bM, ofMatrix_add_apply, ofMatrix_smul_apply]
        have hnat := isNaturalBasis_stdBasis (nilpotentTwoDimMatrix K)
        rw [hw, mul_add, mul_smul_comm, mul_smul_comm, show v0 = bM 1 from rfl,
          hnat 1 0 (by decide), hbM1_sq, smul_zero, smul_zero, add_zero]
        exact Submodule.zero_mem _
      refine ⟨e.symm v0, fun h ↦ hv0_ne (by simpa using congrArg e h), fun a ↦ ?_⟩
      rcases Submodule.mem_span_singleton.mp (hv0_mul (e a)) with ⟨k, hk⟩
      refine Submodule.mem_span_singleton.mpr ⟨k, ?_⟩
      have h1 : e (k • e.symm v0) = k • v0 := by rw [map_smul, e.apply_symm_apply]
      have h2 : e (e.symm v0 * a) = v0 * e a := by rw [map_mul, e.apply_symm_apply]
      exact e.injective (h1.trans (hk.trans h2.symm))
  let J : Submodule K A := Submodule.span K {(v : A)}
  have hvA_ne : (v : A) ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hJ_ideal : IsTwoSidedIdealSubmodule K J := by
    rw [hb₀.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule, isRightIdealSubmodule_iff]
    intro x hx a
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [smul_mul_assoc, hb₀.comm (v : A) a, hb₀.mul_eq_sum_support]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    rw [mul_smul, ← hb₀.mul_basis_eq_smul_mul_self (v : A) i]
    by_cases hiS : i ∈ S
    · let bi : P_alg := ⟨b₀ i, Submodule.subset_span ⟨i, hiS, rfl⟩⟩
      rcases Submodule.mem_span_singleton.mp (hv_ideal_P bi) with ⟨k, hk⟩
      have hval : (v : A) * b₀ i = k • (v : A) := (congrArg Subtype.val hk).symm
      rw [hval, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have hnot_supp : i ∉ support b₀ (v : A) := fun hi ↦
        hiS ((mem_span_image_iff_support_subset b₀ S (v : A)).mp v.2 (Finset.mem_coe.mpr hi))
      have hmul0 : (v : A) * b₀ i = 0 := by
        rw [hb₀.mul_basis_eq_smul_mul_self (v : A) i,
          Finsupp.notMem_support_iff.mp hnot_supp, zero_smul]
      rw [hmul0, smul_zero]; exact Submodule.zero_mem _
  refine ⟨J, hJ_ideal, finrank_span_singleton hvA_ne, ?_⟩
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)

private theorem isSupersolvable_of_not_two_consecutive_not_isBasicIdeal_aux
    {K : Type*} [Field K] :
    ∀ (n : ℕ) {A ι : Type*} [NonUnitalNonAssocRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A = n →
      (b₀ : Module.Basis ι K A) → IsNaturalBasis b₀ →
      HasMaxSolvabilityIndex K A →
      (∀ k : ℕ, IsBasicIdeal b₀ (derivedSeries K A k) ∨
        IsBasicIdeal b₀ (derivedSeries K A (k + 1))) →
      IsSupersolvable K A := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A ι _ _ _ _ _ hdim b₀ hb₀ hmax hiii
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : Subsingleton A := (Module.finrank_zero_iff (R := K)).mp hdim
      exact ⟨0, fun _ ↦ ⊥, rfl, Subsingleton.elim _ _, fun i ↦ Fin.elim0 i,
        fun _ ↦ isTwoSidedIdealSubmodule_bot K⟩
    · by_cases hn1 : n = 1
      · subst hn1
        have hnt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
        let F : Fin 2 → Submodule K A := Fin.cases ⊥ (fun _ ↦ ⊤)
        have hF0 : F 0 = ⊥ := rfl
        have hF1 : F 1 = ⊤ := rfl
        refine ⟨1, F, hF0, hF1, fun k ↦ ?_, fun k ↦ ?_⟩
        · rw [Fin.fin_one_eq_zero k, Fin.castSucc_zero, Fin.succ_zero_eq_one', hF0, hF1]
          exact ⟨bot_lt_top, by simp [hdim]⟩
        · fin_cases k
          · change IsTwoSidedIdealSubmodule K ⊥; exact isTwoSidedIdealSubmodule_bot K
          · change IsTwoSidedIdealSubmodule K ⊤; exact ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
      · have hn2 : 2 ≤ n := by omega
        have hn2' : 2 ≤ Module.finrank K A := by rw [hdim]; exact hn2
        rcases hiii (n - 2) with h2 | h1
        · obtain ⟨hP_ideal, S, hP_span⟩ := (isBasicIdeal_iff b₀ _).mp h2
          let P := Submodule.span K (b₀ '' S)
          have hP : IsTwoSidedIdealSubmodule K P := by
            dsimp [P]; rw [← hP_span]; exact hP_ideal
          have hP_eq : derivedSeries K A (Module.finrank K A - 2) = P := by
            rw [hdim]; exact hP_span
          obtain ⟨J, hJ_ideal, hJ_dim, hJP⟩ := exists_oneDim_ideal_inside_basic_twoDim_penultimate
            b₀ hb₀ hmax.isSolvable hmax hn2' hP hP_eq
          let Q_J := IdealQuotient hJ_ideal
          have : FiniteDimensional K Q_J :=
            Module.Finite.of_surjective (idealQuotientMk hJ_ideal : A →ₗ[K] Q_J)
              (idealQuotientMk_surjective hJ_ideal)
          have hQJ_dim : Module.finrank K Q_J = n - 1 := by
            have htot := Submodule.finrank_quotient_add_finrank J
            change Module.finrank K Q_J + Module.finrank K ↥J = Module.finrank K A at htot
            omega
          by_cases hn2_eq : n = 2
          · have hQJ_dim1 : Module.finrank K Q_J = 1 := by omega
            have hntQ : Nontrivial Q_J := Module.nontrivial_of_finrank_pos (R := K) (by omega)
            let FQ : Fin 2 → Submodule K Q_J := Fin.cases ⊥ (fun _ ↦ ⊤)
            have hFQ0 : FQ 0 = ⊥ := rfl
            have hFQ1 : FQ 1 = ⊤ := rfl
            have hQJ_super : IsSupersolvable K Q_J :=
              ⟨1, FQ, hFQ0, hFQ1, fun k ↦ by
                rw [Fin.fin_one_eq_zero k, Fin.castSucc_zero, Fin.succ_zero_eq_one', hFQ0, hFQ1]
                exact ⟨bot_lt_top, by simp [hQJ_dim1]⟩, fun k ↦ by
                fin_cases k
                · change IsTwoSidedIdealSubmodule K ⊥; exact isTwoSidedIdealSubmodule_bot K
                · change IsTwoSidedIdealSubmodule K ⊤
                  exact ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩⟩
            exact isSupersolvable_of_oneDim_ideal_quotient hJ_ideal hJ_dim hQJ_super
          · have hn3 : 3 ≤ n := by omega
            let Q_P := IdealQuotient hP
            have : FiniteDimensional K Q_P :=
              Module.Finite.of_surjective (idealQuotientMk hP : A →ₗ[K] Q_P)
                (idealQuotientMk_surjective hP)
            have hP_dim : Module.finrank K ↥P = 2 := by
              have h := hmax.finrank_derivedSeries (k := Module.finrank K A - 2) (by omega)
              rw [hP_eq] at h; omega
            have hQP_dim : Module.finrank K Q_P = n - 2 := by
              have htot := Submodule.finrank_quotient_add_finrank P
              change Module.finrank K Q_P + Module.finrank K ↥P = Module.finrank K A at htot
              omega
            have hmax_n : IsSolvableOfIndex K A (n + 1) := by
              have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdim] at h
            have hP_der_eq : derivedSeries K A (n - 2) = P := by rw [← hdim]; exact hP_eq
            have hP_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 2)) :=
              hP_der_eq ▸ hP
            have hQP_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
              (by omega : 1 ≤ n - 1) (by omega : n - 1 < n + 1) hP_der_ideal
            have hQP_max : HasMaxSolvabilityIndex K Q_P := by
              rw [hasMaxSolvabilityIndex_iff, hQP_dim, show n - 2 + 1 = n - 1 by omega]
              exact (isSolvableOfIndex_idealQuotient_eq_iff hP_der_eq hP_der_ideal hP).mp
                hQP_crit.2
            let qP := quotientNaturalBasis b₀ hP
            have hqP := isNaturalBasis_quotientNaturalBasis b₀ hb₀ hP
            have hQP_iii : ∀ k : ℕ, IsBasicIdeal qP (derivedSeries K Q_P k) ∨
                IsBasicIdeal qP (derivedSeries K Q_P (k + 1)) := fun k ↦ by
              by_cases hkn : n - 2 ≤ k + 1
              · right
                have hbot_n : derivedSeries K Q_P (n - 2) = ⊥ := by
                  have h := hQP_max.2.1; rw [hQP_dim] at h; rwa [Nat.add_sub_cancel] at h
                have hbot : derivedSeries K Q_P (k + 1) = ⊥ :=
                  le_bot_iff.mp (hbot_n ▸ derivedSeries_antitone_crit hkn)
                rw [hbot]; exact isBasicIdeal_bot qP
              · have hk1_le : k + 1 ≤ n - 2 := by omega
                have hP_le : ∀ j : ℕ, j ≤ n - 2 →
                    idealSubalgebra hP ≤ derivedSeriesSubalg (K := K) (A := A) j :=
                  fun j hj x hx ↦ derivedSeries_antitone_crit hj (by rw [hP_der_eq]; exact hx)
                rcases hiii k with hAk | hAk1
                · left
                  rw [derivedSeries_idealQuotient_eq_map hP k]
                  exact (isBasicIdeal_quotient_iff b₀ hP (hP_le k (by omega))).mpr hAk
                · right
                  rw [derivedSeries_idealQuotient_eq_map hP (k + 1)]
                  exact (isBasicIdeal_quotient_iff b₀ hP (hP_le (k + 1) hk1_le)).mpr hAk1
            have hQP_super : IsSupersolvable K Q_P :=
              ih (n - 2) (by omega) hQP_dim qP hqP hQP_max hQP_iii
            let π_J : A →ₗ[K] Q_J := (idealQuotientMk hJ_ideal : A →ₗ[K] Q_J)
            let P_bar : Submodule K Q_J := P.map π_J
            have hP_bar_ideal : IsTwoSidedIdealSubmodule K P_bar := by
              refine ⟨fun q y hy ↦ ?_, fun y hy q ↦ ?_⟩
              · obtain ⟨a, rfl⟩ := idealQuotientMk_surjective hJ_ideal q
                rcases Submodule.mem_map.mp hy with ⟨p, hp, rfl⟩
                exact Submodule.mem_map.mpr
                  ⟨a * p, hP.1 a p hp, map_mul (idealQuotientMk hJ_ideal) a p⟩
              · obtain ⟨a, rfl⟩ := idealQuotientMk_surjective hJ_ideal q
                rcases Submodule.mem_map.mp hy with ⟨p, hp, rfl⟩
                exact Submodule.mem_map.mpr
                  ⟨p * a, hP.2 p hp a, map_mul (idealQuotientMk hJ_ideal) p a⟩
            have hP_bar_dim : Module.finrank K ↥P_bar = 1 := by
              have hfin := finrank_map_mkQ_add_self_sub hJP
              have hmap_eq : P.map J.mkQ = P_bar := by
                change P.map J.mkQ = P.map (idealQuotientMk hJ_ideal : A →ₗ[K] Q_J)
                rw [toLinearMap_idealQuotientMk]
              rw [hmap_eq, hJ_dim, hP_dim] at hfin
              exact Nat.succ.inj hfin
            let e_iso := thirdIsoQuotientEquiv hJ_ideal hP hJP hP_bar_ideal
            have hQ_Pbar_super : IsSupersolvable K (IdealQuotient hP_bar_ideal) :=
              isSupersolvable_of_algEquiv e_iso.symm hQP_super
            have hQJ_super : IsSupersolvable K Q_J :=
              isSupersolvable_of_oneDim_ideal_quotient hP_bar_ideal hP_bar_dim hQ_Pbar_super
            exact isSupersolvable_of_oneDim_ideal_quotient hJ_ideal hJ_dim hQJ_super
        · rw [show n - 2 + 1 = n - 1 by omega] at h1
          obtain ⟨h1_ideal, S, h1_span⟩ := (isBasicIdeal_iff b₀ _).mp h1
          let J := Submodule.span K (b₀ '' S)
          have hJ_ideal : IsTwoSidedIdealSubmodule K J := by
            dsimp [J]; rw [← h1_span]; exact h1_ideal
          have hJ_eq : derivedSeries K A (n - 1) = J := h1_span
          have hJ_dim : Module.finrank K ↥J = 1 := by
            have h := hmax.finrank_derivedSeries (k := Module.finrank K A - 1) (by omega)
            rw [hdim] at h; rw [← hJ_eq]; omega
          let Q := IdealQuotient hJ_ideal
          have : FiniteDimensional K Q :=
            Module.Finite.of_surjective (idealQuotientMk hJ_ideal : A →ₗ[K] Q)
              (idealQuotientMk_surjective hJ_ideal)
          have hQ_dim : Module.finrank K Q = n - 1 := by
            have htot := Submodule.finrank_quotient_add_finrank J
            change Module.finrank K Q + Module.finrank K ↥J = Module.finrank K A at htot
            omega
          have hmax_n : IsSolvableOfIndex K A (n + 1) := by
            have h := hmax; rwa [hasMaxSolvabilityIndex_iff, hdim] at h
          have hJ_der_ideal : IsTwoSidedIdealSubmodule K (derivedSeries K A (n - 1)) :=
            hJ_eq ▸ hJ_ideal
          have hQ_crit := isSolvableOfIndex_idealQuotient_derivedSeries hmax_n
            (by omega : 1 ≤ n) (by omega : n < n + 1) hJ_der_ideal
          have hQ_max : HasMaxSolvabilityIndex K Q := by
            rw [hasMaxSolvabilityIndex_iff, hQ_dim, show n - 1 + 1 = n by omega]
            exact (isSolvableOfIndex_idealQuotient_eq_iff hJ_eq hJ_der_ideal hJ_ideal).mp
              hQ_crit.2
          let q₀ := quotientNaturalBasis b₀ hJ_ideal
          have hq₀ := isNaturalBasis_quotientNaturalBasis b₀ hb₀ hJ_ideal
          have hQ_iii : ∀ k : ℕ, IsBasicIdeal q₀ (derivedSeries K Q k) ∨
              IsBasicIdeal q₀ (derivedSeries K Q (k + 1)) := fun k ↦ by
            by_cases hkn : n - 1 ≤ k + 1
            · right
              have hbot_n : derivedSeries K Q (n - 1) = ⊥ := by
                have h := hQ_max.2.1; rw [hQ_dim] at h; rwa [Nat.add_sub_cancel] at h
              have hbot : derivedSeries K Q (k + 1) = ⊥ :=
                le_bot_iff.mp (hbot_n ▸ derivedSeries_antitone_crit hkn)
              rw [hbot]; exact isBasicIdeal_bot q₀
            · have hk1_le : k + 1 ≤ n - 1 := by omega
              have hJ_le : ∀ j : ℕ, j ≤ n - 1 →
                  idealSubalgebra hJ_ideal ≤ derivedSeriesSubalg (K := K) (A := A) j :=
                fun j hj x hx ↦ derivedSeries_antitone_crit hj (by rw [hJ_eq]; exact hx)
              rcases hiii k with hAk | hAk1
              · left
                rw [derivedSeries_idealQuotient_eq_map hJ_ideal k]
                exact (isBasicIdeal_quotient_iff b₀ hJ_ideal (hJ_le k (by omega))).mpr hAk
              · right
                rw [derivedSeries_idealQuotient_eq_map hJ_ideal (k + 1)]
                exact (isBasicIdeal_quotient_iff b₀ hJ_ideal (hJ_le (k + 1) hk1_le)).mpr hAk1
          have hQ_super : IsSupersolvable K Q :=
            ih (n - 1) (by omega) hQ_dim q₀ hq₀ hQ_max hQ_iii
          exact isSupersolvable_of_oneDim_ideal_quotient hJ_ideal hJ_dim hQ_super

end ImplicationThreeToOne

/-! ### 4. Main equivalence (`Theorem 6.10`) -/

section Theorem610

/-- **Theorem 6.10**: for a finite-dimensional solvable evolution
algebra `A` with maximum index of solvability over any field `K` (and any natural basis `b₀`),
the following are equivalent:
1. `IsSupersolvable K A`;
2. there exists a natural basis `b` of `A` (moreover, a permutation and scaling of `b₀`) whose
   structure matrix has rank `dim A - 1` and is block lower triangular with `1 × 1` zero blocks
   and `2 × 2` blocks `[[1, 1], [-1, -1]]` along its diagonal; and
3. the derived series of `A` does not have two consecutive terms that fail to be basic ideals
   relative to `b₀`. -/
theorem isSupersolvable_maxIndex_solvable_tfae
    {K A ι : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (b₀ : Module.Basis ι K A) (hb₀ : IsNaturalBasis b₀)
    (hsolv : IsSolvable K A) (hmax : HasMaxSolvabilityIndex K A) :
    List.TFAE [
      IsSupersolvable K A,
      ∃ (b : Module.Basis (Fin (Module.finrank K A)) K A),
        IsNaturalBasis b ∧ IsSupersolvableMaxIndexMatrix (structureMatrix b),
      ∀ k : ℕ, IsBasicIdeal b₀ (derivedSeries K A k) ∨
        IsBasicIdeal b₀ (derivedSeries K A (k + 1))
    ] := by
  have := b₀.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K A)
  have := Fintype.ofFinite ι
  classical
  tfae_have 1 → 2 := by
    intro hsuper
    obtain ⟨e, u, hmat⟩ :=
      exists_perm_unitsSMul_isSupersolvableMaxIndexMatrix_of_isSupersolvable
        b₀ hb₀ hsolv hmax hsuper
    let f := (b₀.reindex e.symm).unitsSMul u
    have hf : IsNaturalBasis f := fun i j hij ↦ by
      simp only [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
        Equiv.symm_symm, Units.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hb₀ _ _ (fun h ↦ hij (e.injective h)), smul_zero]
    exact ⟨f, hf, hmat⟩
  tfae_have 2 → 3 := by
    rintro ⟨b, hb, _, starts, hblocks⟩
    have hiii_b : ∀ k : ℕ, IsBasicIdeal b (derivedSeries K A k) ∨
        IsBasicIdeal b (derivedSeries K A (k + 1)) :=
      not_two_consecutive_not_isBasicIdeal_of_blockNormalForm_aux (Module.finrank K A) rfl
        b hb hmax ⟨starts, hblocks⟩
    have hsuper : IsSupersolvable K A :=
      isSupersolvable_of_not_two_consecutive_not_isBasicIdeal_aux (Module.finrank K A) rfl
        b hb hmax hiii_b
    obtain ⟨e, u, _, starts', hblocks'⟩ :=
      exists_perm_unitsSMul_isSupersolvableMaxIndexMatrix_of_isSupersolvable
        b₀ hb₀ hsolv hmax hsuper
    let f := (b₀.reindex e.symm).unitsSMul u
    have hf : IsNaturalBasis f := fun i j hij ↦ by
      simp only [f, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
        Equiv.symm_symm, Units.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hb₀ _ _ (fun h ↦ hij (e.injective h)), smul_zero]
    intro k
    have hk := not_two_consecutive_not_isBasicIdeal_of_blockNormalForm_aux (Module.finrank K A) rfl
      f hf hmax ⟨starts', hblocks'⟩ k
    rwa [isBasicIdeal_reindex_unitsSMul_iff, isBasicIdeal_reindex_unitsSMul_iff] at hk
  tfae_have 3 → 1 := by
    intro hiii
    exact isSupersolvable_of_not_two_consecutive_not_isBasicIdeal_aux (Module.finrank K A) rfl
      b₀ hb₀ hmax hiii
  tfae_finish

end Theorem610

end Papers.arxiv_2502_05619
end
