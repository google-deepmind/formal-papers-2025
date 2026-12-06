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

public import PaperLib.Algebra.EvolutionAlgebra.SubalgebraLattice
public import Papers.arxiv_2502_05619.Families

import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.Tactic.FinCases

/-!
# Supersolvable Evolution Algebras

Formalization of Section 4 of Ladra, Páez-Guillán, and
Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras* (`arXiv:2502.05619`):

- Nilpotent evolution algebras are supersolvable (`isSupersolvable_of_isNilpotent`).
- **Proposition 4.1**: solvable evolution algebras of the family `F(E₁, …, Eᵣ)`
  (`InSolvableBlockFamily`) and those admitting a block lower triangular structure matrix
  (`IsBlockLowerTriangularSolvable`) are supersolvable (`InSolvableBlockFamily.isSupersolvable`,
  `isSupersolvable_of_blockLowerTriangularSolvable`).
- **Remark 4.2**: `OfMatrix (diagMatrix (Fin n) K)` is supersolvable
  (`isSupersolvable_diagMatrix`) yet not solvable for `1 ≤ n` (`not_isSolvable_diagMatrix`).
- **Proposition 4.3**: every maximal subalgebra of a finite-dimensional
  supersolvable non-associative algebra has codimension `1`
  (`finrank_covBy_top_of_isSupersolvable`), and its subalgebra lattice is lower semimodular
  (`isLowerModularLattice_subalgebra_of_isSupersolvable`).
- **Theorem 4.4**: characterization of supersolvable solvable evolution
  algebras over any field `K` (`exists_finrank_one_ideal_iff`,
  `isSupersolvable_solvable_evolutionAlgebra_iff`).
- **Remark 4.5**: explicit 3-dimensional solvable evolution algebra (`remark45Matrix`) admitting a
  non-basic ideal isomorphic to $\mathcal{E}_2(1, -1)$ (`remark45IdealEquiv`) yet no
  1-dimensional ideal (`not_exists_finrank_one_ideal_remark45Matrix`) and hence not supersolvable
  (`not_isSupersolvable_remark45Matrix`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2502_05619

open EvolutionAlgebra NonAssocAlgebra

public section

/-! ### 1. General supersolvability transport and quotient lifting -/

section SupersolvableHelpers
variable {K A B : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [NonUnitalNonAssocRing B] [Module K B]

/-- Componentwise extensionality for `OfMatrix ω`. -/
theorem ofMatrix_ext {ι R : Type*} [Semiring R] {ω : Matrix ι ι R}
    {x y : OfMatrix ω} (h : ∀ j : ι, x j = y j) : x = y :=
  (ofMatrixEquiv ω).injective (funext h)

/-- Coercion of a finite sum in a non-unital subalgebra to the ambient algebra. -/
theorem coe_sum_subalg {R A ι : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (S : NonUnitalSubalgebra R A) (s : Finset ι) (g : ι → S) :
    ((∑ i ∈ s, g i : S) : A) = ∑ i ∈ s, (g i : A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Image of a two-sided ideal under a non-unital algebra equivalence is a two-sided ideal. -/
theorem isTwoSidedIdealSubmodule_map_equiv (e : A ≃ₙₐ[K] B)
    {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) :
    IsTwoSidedIdealSubmodule K (I.map (toLinearEquiv e).toLinearMap) := by
  refine ⟨fun b y hy ↦ ?_, fun y hy b ↦ ?_⟩
  · rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    refine Submodule.mem_map.mpr ⟨e.symm b * x, hI.1 (e.symm b) x hx, ?_⟩
    change e (e.symm b * x) = b * e x; rw [map_mul, e.apply_symm_apply]
  · rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    refine Submodule.mem_map.mpr ⟨x * e.symm b, hI.2 x hx (e.symm b), ?_⟩
    change e (x * e.symm b) = e x * b; rw [map_mul, e.apply_symm_apply]

private theorem isSupersolvable_of_equiv (e : A ≃ₙₐ[K] B) (hA : IsSupersolvable K A) :
    IsSupersolvable K B := by
  rcases hA with ⟨n, I, h0, htop, hstep, hideal⟩
  let f : A →ₗ[K] B := (toLinearEquiv e).toLinearMap
  refine ⟨n, fun k ↦ (I k).map f, by simp [h0], ?_, fun k ↦ ?_,
    fun k ↦ isTwoSidedIdealSubmodule_map_equiv e (hideal k)⟩
  · dsimp only; rw [htop, Submodule.map_top]; exact LinearEquiv.range (toLinearEquiv e)
  · have hdim0 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective f (toLinearEquiv e).injective (I k.castSucc))
    have hdim1 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective f (toLinearEquiv e).injective (I k.succ))
    have hdim : Module.finrank K ↥((I k.succ).map f) =
        Module.finrank K ↥((I k.castSucc).map f) + 1 := by
      rw [← hdim0, ← hdim1]; exact (hstep k).2
    refine ⟨lt_of_le_of_ne (Submodule.map_mono (hstep k).1.le) fun heq ↦ ?_, hdim⟩
    have := congrArg (fun S : Submodule K B ↦ Module.finrank K ↥S) heq
    dsimp only at this; omega

private theorem finrank_map_mkQ_add_self [FiniteDimensional K A]
    {J S : Submodule K A} (hJS : J ≤ S) :
    Module.finrank K ↥(S.map J.mkQ) + Module.finrank K ↥J = Module.finrank K ↥S := by
  let f := J.mkQ.domRestrict S
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrng : LinearMap.range f = S.map J.mkQ := by ext q; simp [f, Submodule.mem_map]
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K ↥J := by
    have hker_eq : LinearMap.ker f = J.comap S.subtype := by ext x; simp [f, Submodule.mem_comap]
    rw [hker_eq, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hJS)]
  rw [hrng, hker] at hrk; exact hrk

/-- Quotient of a finite-dimensional supersolvable algebra by a two-sided ideal is
supersolvable. -/
theorem isSupersolvable_idealQuotient [FiniteDimensional K A]
    (hsuper : IsSupersolvable K A) {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) :
    IsSupersolvable K (IdealQuotient hI) := by
  classical
  rcases hsuper with ⟨n, F, h0, htop, hstep, hideal⟩
  let Q := IdealQuotient hI
  let π : A →ₗ[K] Q := (idealQuotientMk hI : A →ₗ[K] Q)
  have hprefix : ∀ k : ℕ, (hk : k ≤ n) → ∃ (r : ℕ) (G : Fin (r + 1) → Submodule K Q),
      G 0 = ⊥ ∧ G ⟨r, Nat.lt_succ_self r⟩ = (F ⟨k, Nat.lt_succ_of_le hk⟩).map π ∧
      (∀ i : Fin r, G i.castSucc < G i.succ ∧
        Module.finrank K ↥(G i.succ) = Module.finrank K ↥(G i.castSucc) + 1) ∧
      (∀ i : Fin (r + 1), IsTwoSidedIdealSubmodule K (G i)) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨0, fun _ ↦ ⊥, rfl, ?_, fun i ↦ Fin.elim0 i,
        fun _ ↦ isTwoSidedIdealSubmodule_bot K⟩
      change ⊥ = (F 0).map π; rw [h0, Submodule.map_bot]
    | succ k ih =>
      intro hk; obtain ⟨r, G, hG0, hGr, hGstep, hGideal⟩ := ih (Nat.le_of_succ_le hk)
      let Fk := F ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      let Fk1 := F ⟨k + 1, Nat.lt_succ_of_le hk⟩
      let P := Fk.map π
      let R := Fk1.map π
      have hPR : P ≤ R := Submodule.map_mono (hstep ⟨k, hk⟩).1.le
      by_cases heq : P = R
      · exact ⟨r, G, hG0, hGr.trans heq, hGstep, hGideal⟩
      · have hdim_lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hPR heq)
        have hsup_map : ∀ W : Submodule K A, W.map π = (W ⊔ I).map I.mkQ := fun W ↦ by
          ext q; obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI q
          simp only [π, Submodule.mem_map, Submodule.mem_sup]
          refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, ⟨y, hy, 0, zero_mem I, add_zero y⟩, hyx⟩, ?_⟩
          rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, hyzx⟩
          exact ⟨y, hy, hyzx.symm ▸
            (Submodule.Quotient.eq (p := I)).mpr (by simpa using neg_mem hz)⟩
        have hP_dim : Module.finrank K ↥P + Module.finrank K ↥I = Module.finrank K ↥(Fk ⊔ I) := by
          rw [congrArg (fun S : Submodule K Q ↦ Module.finrank K ↥S) (hsup_map Fk)]
          exact finrank_map_mkQ_add_self le_sup_right
        have hR_dim :
            Module.finrank K ↥R + Module.finrank K ↥I = Module.finrank K ↥(Fk1 ⊔ I) := by
          rw [congrArg (fun S : Submodule K Q ↦ Module.finrank K ↥S) (hsup_map Fk1)]
          exact finrank_map_mkQ_add_self le_sup_right
        have hgr1 := Submodule.finrank_sup_add_finrank_inf_eq Fk I
        have hgr2 := Submodule.finrank_sup_add_finrank_inf_eq Fk1 I
        have hinf_le := Submodule.finrank_mono
          (inf_le_inf_right I (hstep ⟨k, hk⟩).1.le : Fk ⊓ I ≤ Fk1 ⊓ I)
        have hstep_dim := (hstep ⟨k, hk⟩).2
        change Module.finrank K ↥Fk1 = Module.finrank K ↥Fk + 1 at hstep_dim
        have hdim_succ : Module.finrank K ↥R = Module.finrank K ↥P + 1 := by omega
        let G' : Fin (r + 2) → Submodule K Q := fun i ↦
          if h : i.val < r + 1 then G ⟨i.val, h⟩ else R
        refine ⟨r + 1, G', by simp [G', hG0], dite_eq_right (Nat.lt_irrefl _),
          fun i ↦ ?_, fun i ↦ ?_⟩
        · rw [show G' i.castSucc = G i from dite_eq_left i.isLt]
          by_cases hi : i.val + 1 < r + 1
          · rw [show G' i.succ = G ⟨i.val + 1, hi⟩ from dite_eq_left hi]
            exact hGstep ⟨i.val, by omega⟩
          · have hGi : G i = P :=
              (congrArg G (Fin.ext (by change (i : ℕ) = r; have := i.isLt; omega))).trans hGr
            rw [show G' i.succ = R from dite_eq_right hi, hGi]
            exact ⟨lt_of_le_of_ne hPR heq, hdim_succ⟩
        · dsimp only [G']; split_ifs
          · exact hGideal _
          · refine ⟨fun a q hq ↦ ?_, fun q hq a ↦ ?_⟩
            · obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI a
              rcases Submodule.mem_map.mp hq with ⟨y, hy, rfl⟩
              exact Submodule.mem_map.mpr
                ⟨x * y, (hideal _).1 x y hy, map_mul (idealQuotientMk hI) x y⟩
            · obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI a
              rcases Submodule.mem_map.mp hq with ⟨y, hy, rfl⟩
              exact Submodule.mem_map.mpr
                ⟨y * x, (hideal _).2 y hy x, map_mul (idealQuotientMk hI) y x⟩
  obtain ⟨r, G, hG0, hGr, hGstep, hGideal⟩ := hprefix n le_rfl
  refine ⟨r, G, hG0, ?_, hGstep, hGideal⟩
  rw [hGr, htop, Submodule.map_top, LinearMap.range_eq_top]
  exact idealQuotientMk_surjective hI

/-- Extension of a supersolvable quotient by a 1-dimensional two-sided ideal is
supersolvable. -/
theorem isSupersolvable_of_oneDim_ideal_quotient [FiniteDimensional K A]
    {J : Submodule K A} (hJ : IsTwoSidedIdealSubmodule K J) (hJ_dim : Module.finrank K ↥J = 1)
    (hQ : IsSupersolvable K (IdealQuotient hJ)) :
    IsSupersolvable K A := by
  classical
  rcases hQ with ⟨r, G, hG0, hGtop, hGstep, hGideal⟩
  let Q := IdealQuotient hJ
  let π : A →ₗ[K] Q := (idealQuotientMk hJ : A →ₗ[K] Q)
  let F : Fin (r + 2) → Submodule K A := Fin.cases ⊥ (fun k ↦ (G k).comap π)
  have hF_succ_map : ∀ k : Fin (r + 1), (F k.succ).map π = G k := fun k ↦ by
    change ((G k).comap π).map π = G k; ext q; obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ q
    simp only [Submodule.mem_map, Submodule.mem_comap]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hJ_le_F_succ : ∀ k : Fin (r + 1), J ≤ F k.succ := fun k x hx ↦ by
    change π x ∈ G k
    have h0 : π x = 0 := (idealQuotientMk_eq_zero_iff hJ x).mpr hx
    rw [h0]; exact zero_mem _
  have hF_succ_dim : ∀ k : Fin (r + 1),
      Module.finrank K ↥(F k.succ) = Module.finrank K ↥(G k) + 1 := fun k ↦ by
    have h := finrank_map_mkQ_add_self (hJ_le_F_succ k)
    change Module.finrank K ↥((F k.succ).map π) + Module.finrank K ↥J =
      Module.finrank K ↥(F k.succ) at h
    have hmap_dim : Module.finrank K ↥((F k.succ).map π) = Module.finrank K ↥(G k) :=
      congrArg (fun S : Submodule K Q ↦ Module.finrank K ↥S) (hF_succ_map k)
    rw [hmap_dim, hJ_dim] at h
    exact h.symm
  refine ⟨r + 1, F, rfl, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · change (G ⟨r, Nat.lt_succ_self r⟩).comap π = ⊤; rw [hGtop, Submodule.comap_top]
  · rcases k with ⟨_ | k, hk⟩
    · have hF1 : F (0 : Fin (r + 1)).succ = J := by
        change (G 0).comap π = J; ext x
        change π x ∈ G 0 ↔ x ∈ J
        rw [hG0, Submodule.mem_bot]; exact idealQuotientMk_eq_zero_iff hJ x
      rw [show (⟨0, hk⟩ : Fin (r + 1)).castSucc = 0 from Fin.ext rfl,
        show (⟨0, hk⟩ : Fin (r + 1)).succ = (0 : Fin (r + 1)).succ from Fin.ext rfl, hF1]
      change ⊥ < J ∧ Module.finrank K ↥J = Module.finrank K ↥(⊥ : Submodule K A) + 1
      have hne : J ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hJ_dim; omega
      exact ⟨bot_lt_iff_ne_bot.mpr hne, by simp [hJ_dim]⟩
    · have hcast_eq : (⟨k + 1, hk⟩ : Fin (r + 1)).castSucc = (⟨k, by omega⟩ : Fin (r + 1)).succ :=
        Fin.ext rfl
      have hle : F (⟨k + 1, hk⟩ : Fin (r + 1)).castSucc ≤
          F (⟨k + 1, hk⟩ : Fin (r + 1)).succ := by
        rw [hcast_eq]; intro x hx; exact (hGstep ⟨k, by omega⟩).1.le hx
      have hd0 := hF_succ_dim ⟨k, by omega⟩
      have hd1 := hF_succ_dim ⟨k + 1, hk⟩
      have hs := (hGstep ⟨k, by omega⟩).2
      rw [show (⟨k, by omega⟩ : Fin r).castSucc = ⟨k, by omega⟩ from Fin.ext rfl,
        show (⟨k, by omega⟩ : Fin r).succ = ⟨k + 1, hk⟩ from Fin.ext rfl] at hs
      have hdim : Module.finrank K ↥(F (⟨k + 1, hk⟩ : Fin (r + 1)).succ) =
          Module.finrank K ↥(F (⟨k + 1, hk⟩ : Fin (r + 1)).castSucc) + 1 := by
        rw [hcast_eq]; omega
      refine ⟨lt_of_le_of_ne hle fun heq ↦ ?_, hdim⟩
      have := congrArg (fun S : Submodule K A ↦ Module.finrank K ↥S) heq; omega
  · refine Fin.cases (isTwoSidedIdealSubmodule_bot K) (fun j ↦ ?_) k
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · change idealQuotientMk hJ (a * x) ∈ G j; rw [map_mul]; exact (hGideal j).1 _ _ hx
    · change idealQuotientMk hJ (x * a) ∈ G j; rw [map_mul]; exact (hGideal j).2 _ hx _

end SupersolvableHelpers

/-! ### 2. Nilpotent evolution algebras and Proposition 4.1 -/

section NilpotentAndProp41
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private theorem isSupersolvable_of_coordinateFlag [FiniteDimensional K A] {n : ℕ}
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (S : Fin (n + 1) → Set (Fin n)) (hS0 : S 0 = ∅) (hSn : S ⟨n, Nat.lt_succ_self n⟩ = Set.univ)
    (hstep : ∀ k : Fin n, ∃ idx : Fin n, idx ∉ S k.castSucc ∧ S k.succ = insert idx (S k.castSucc))
    (hclosed : ∀ (k : Fin (n + 1)) (i : Fin n), i ∈ S k → ∀ j : Fin n,
      structureMatrix b i j ≠ 0 → j ∈ S k) :
    IsSupersolvable K A := by
  let I : Fin (n + 1) → Submodule K A := fun k ↦ Submodule.span K (b '' S k)
  refine ⟨n, I, by simp [I, hS0], by simp [I, hSn, b.span_eq], fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨idx, hidx_not, hS_succ⟩ := hstep k
    have hnot_mem : b idx ∉ I k.castSucc := by
      rw [show I k.castSucc = Submodule.span K (b '' S k.castSucc) from rfl,
        mem_span_image_iff_support_subset b, support_basis]
      simpa using hidx_not
    have hI_succ : I k.succ = (K ∙ b idx) ⊔ I k.castSucc := by
      simp only [I, hS_succ, Set.image_insert_eq, Submodule.span_insert]
    have hdisj : Disjoint (K ∙ b idx) (I k.castSucc) :=
      (Submodule.disjoint_span_singleton.mpr fun h ↦ absurd h hnot_mem).symm
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ b idx) (I k.castSucc)
    rw [← hI_succ, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (b.ne_zero idx)]
      at hgrass
    have hle : I k.castSucc ≤ I k.succ := by rw [hI_succ]; exact le_sup_right
    refine ⟨lt_of_le_of_ne hle fun heq ↦ ?_, by omega⟩
    have := congrArg (fun W : Submodule K A ↦ Module.finrank K ↥W) heq; omega
  · refine isTwoSidedIdealSubmodule_span_image_of_closed b hb fun i hi ↦ ?_
    rw [mul_self_eq_sum_structureMatrix b i]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases h0 : structureMatrix b i j = 0
    · rw [h0, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hclosed k i hi j h0, rfl⟩)

/-- Every finite-dimensional nilpotent evolution algebra over a field `K` is supersolvable
(`arXiv:2502.05619`, Section 4, lines 315–319). -/
theorem isSupersolvable_of_isNilpotent [FiniteDimensional K A]
    (hEvo : IsEvolutionAlgebra K A) (hnil : IsNilpotent K A) :
    IsSupersolvable K A := by
  obtain ⟨s, b, hb⟩ := hEvo
  have : Finite s := Module.Finite.finite_basis b
  let _ : Fintype s := Fintype.ofFinite s
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b hb).mp hnil
  let c : Module.Basis (Fin (Fintype.card s)) K A := b.reindex e
  have hc : IsNaturalBasis c := fun i j hij ↦ by
    simp only [c, Module.Basis.reindex_apply]; exact hb _ _ (fun h ↦ hij (e.symm.injective h))
  refine isSupersolvable_of_coordinateFlag c hc (fun k ↦ {j | Fintype.card s - k.val ≤ j.val})
    (by ext j; simp only [Set.mem_ofPred_eq, Fin.val_zero, Nat.sub_zero,
      Set.mem_empty_iff_false, iff_false, not_le]; exact j.isLt)
    (by ext j; simp only [Set.mem_ofPred_eq, Nat.sub_self, zero_le, Set.mem_univ])
    (fun k ↦ ⟨⟨Fintype.card s - 1 - k.val, by omega⟩,
      by simp only [Set.mem_ofPred_eq, Fin.val_castSucc, not_le]; omega,
      by ext j; simp only [Fin.val_succ, Fin.val_castSucc, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Fin.ext_iff]; omega⟩)
    (fun k i hi j hne ↦ ?_)
  have hst : structureMatrix c i j = structureMatrix b (e.symm i) (e.symm j) := by
    simp [c, structureMatrix_apply]
  rw [hst] at hne
  have hij : i < j := by simpa using he (e.symm i) (e.symm j) hne
  simp only [Set.mem_ofPred_eq] at hi ⊢; omega

end NilpotentAndProp41

section BlockLowerTriangularSolvable

/-- Inductive block lower triangular structure matrix predicate for Proposition 4.1
(`\eqref{matriz_solv}`): a matrix `M : Matrix (Fin n) (Fin n) K` built from $1 \times 1$ zero
diagonal blocks (with arbitrary lower entries) and $s \times s$ diagonal blocks of the form
`M i j = if j < k then lam i else 0` (`1 ≤ k ≤ s`, `∑ j < k, lam j = 0`, arbitrary entries below
the block). -/
def IsBlockLowerTriangularSolvable {K : Type*} [Field K] :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) K → Prop
  | 0, _ => True
  | n + 1, M =>
      ((∀ j : Fin (n + 1), M 0 j = 0) ∧
        IsBlockLowerTriangularSolvable (M.submatrix Fin.succ Fin.succ)) ∨
      ∃ (s k : ℕ) (_hs1 : 1 ≤ s) (_hsn : s ≤ n + 1) (_hk1 : 1 ≤ k) (hks : k ≤ s)
        (lam : Fin s → K),
        (∑ j : Fin k, lam (Fin.castLE hks j) = 0) ∧
        (∀ (i : Fin (n + 1)) (hi : i.val < s) (j : Fin (n + 1)),
          M i j = if j.val < k then lam ⟨i.val, hi⟩ else 0) ∧
        IsBlockLowerTriangularSolvable
          (M.submatrix (fun i : Fin (n + 1 - s) ↦ ⟨s + i.val, by omega⟩)
            (fun j : Fin (n + 1 - s) ↦ ⟨s + j.val, by omega⟩))

private theorem isBlockLowerTriangularSolvable_cast {K : Type*} [Field K]
    {m n : ℕ} (h : m = n) (M : Matrix (Fin m) (Fin m) K) :
    IsBlockLowerTriangularSolvable (M.submatrix (Fin.cast h.symm) (Fin.cast h.symm)) ↔
      IsBlockLowerTriangularSolvable M := by
  subst h; simp

private theorem isBlockLowerTriangularSolvable_prepend_zero_rows {K : Type*} [Field K] :
    ∀ {d m : ℕ} (M : Matrix (Fin (d + m)) (Fin (d + m)) K),
      (∀ (i : Fin (d + m)), i.val < d → ∀ j : Fin (d + m), M i j = 0) →
      IsBlockLowerTriangularSolvable
        (M.submatrix (fun i : Fin m ↦ ⟨d + i.val, by omega⟩)
          (fun j : Fin m ↦ ⟨d + j.val, by omega⟩)) →
      IsBlockLowerTriangularSolvable M
  | 0, m, M, _, hrem => by
    have heq : M.submatrix (fun i : Fin m ↦ ⟨0 + i.val, by omega⟩)
        (fun j : Fin m ↦ ⟨0 + j.val, by omega⟩) =
        M.submatrix (Fin.cast (Nat.zero_add m).symm) (Fin.cast (Nat.zero_add m).symm) := by
      ext i j; simp only [Matrix.submatrix_apply]; congr 1 <;> ext <;> simp
    rw [heq, isBlockLowerTriangularSolvable_cast (Nat.zero_add m)] at hrem; exact hrem
  | d + 1, m, M, hzero, hrem => by
    have hcomm : d + 1 + m = (d + m) + 1 := by omega
    rw [← isBlockLowerTriangularSolvable_cast hcomm M]
    simp only [IsBlockLowerTriangularSolvable]
    refine Or.inl ⟨fun j : Fin ((d + m) + 1) ↦
      hzero (Fin.cast hcomm.symm 0) (by simp) (Fin.cast hcomm.symm j), ?_⟩
    refine isBlockLowerTriangularSolvable_prepend_zero_rows (d := d) (m := m)
      ((M.submatrix (Fin.cast hcomm.symm) (Fin.cast hcomm.symm)).submatrix Fin.succ Fin.succ)
      (fun i hi j ↦ hzero _ (by simp; omega) _) ?_
    have hsub : ((M.submatrix (Fin.cast hcomm.symm) (Fin.cast hcomm.symm)).submatrix
        Fin.succ Fin.succ).submatrix
        (fun i : Fin m ↦ ⟨d + i.val, by omega⟩) (fun j : Fin m ↦ ⟨d + j.val, by omega⟩) =
        M.submatrix (fun i : Fin m ↦ ⟨d + 1 + i.val, by omega⟩)
          (fun j : Fin m ↦ ⟨d + 1 + j.val, by omega⟩) := by
      ext i j; simp only [Matrix.submatrix_apply, Fin.succ_mk, Fin.cast_mk]
      congr 1 <;> ext <;> simp <;> omega
    rw [hsub]; exact hrem

private noncomputable def quotientDropZeroBasis {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {v : OfMatrix M} (hv0 : v 0 = 1)
    (hJ1 : IsTwoSidedIdealSubmodule K (Submodule.span K {v})) :
    Module.Basis (Fin n) K (IdealQuotient hJ1) :=
  let π := idealQuotientMk hJ1
  Module.Basis.mk
    (v := fun i : Fin n ↦ π (stdBasis M i.succ))
    (by
      rw [linearIndependent_iff]; intro l hl
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_fintype l (fun i x ↦ x • π (stdBasis M i.succ)) (fun _ ↦ zero_smul _ _)] at hl
      have hmem : (∑ i : Fin n, l i • stdBasis M i.succ) ∈ Submodule.span K {v} := by
        rw [← idealQuotientMk_eq_zero_iff hJ1, map_sum]; simp only [map_smul]; exact hl
      rcases Submodule.mem_span_singleton.mp hmem with ⟨r, hr⟩
      have hr0 : r = 0 := by
        have h0 := congrArg (fun x : OfMatrix M ↦ x 0) hr
        have hne0 : ∀ a : Fin n, (0 : Fin (n + 1)) ≠ a.succ := fun a h ↦ Fin.succ_ne_zero a h.symm
        simp only [ofMatrix_sum_apply, ofMatrix_smul_apply, hv0, stdBasis_apply, hne0,
          ↓reduceIte, mul_zero, Finset.sum_const_zero, mul_one] at h0
        exact h0
      subst hr0; simp only [zero_smul] at hr
      ext i
      have hi := congrArg (fun x : OfMatrix M ↦ x i.succ) hr
      simp only [ofMatrix_sum_apply, ofMatrix_smul_apply, stdBasis_apply, ofMatrix_zero_apply]
        at hi
      rw [Finset.sum_eq_single i] at hi
      · simp only [↓reduceIte, mul_one] at hi; exact hi.symm
      · intro j _ hji
        have : i.succ ≠ j.succ := fun h ↦ hji (Fin.succ_injective n h.symm)
        simp [this]
      · intro hni; exact (hni (Finset.mem_univ _)).elim)
    (by
      intro q _; obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ1 q
      rw [← sum_support_smul_basis (stdBasis M) x, map_sum]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      rcases m with ⟨_ | i, hm⟩
      · have hv_eq : stdBasis M 0 = v - ∑ j : Fin n, v j.succ • stdBasis M j.succ := by
          refine ofMatrix_ext fun r ↦ ?_
          rw [ofMatrix_sub_apply, ofMatrix_sum_apply]
          rcases r with ⟨_ | j, hj⟩
          · rw [show (⟨0, hj⟩ : Fin (n + 1)) = 0 from Fin.ext rfl]
            have hne0 : ∀ a : Fin n, (0 : Fin (n + 1)) ≠ a.succ :=
              fun a h ↦ Fin.succ_ne_zero a h.symm
            simp [hv0, ofMatrix_smul_apply, stdBasis_apply, hne0]
          · rw [show (⟨j + 1, hj⟩ : Fin (n + 1)) =
              (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin n).succ from Fin.ext rfl]
            simp only [ofMatrix_smul_apply, stdBasis_apply, Fin.succ_ne_zero, ↓reduceIte,
              Fin.succ_inj]
            rw [Finset.sum_eq_single ⟨j, Nat.lt_of_succ_lt_succ hj⟩]
            · simp
            · intro b _ hbj
              have hne : (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin n) ≠ b := hbj.symm
              simp [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
            · intro hni; exact (hni (Finset.mem_univ _)).elim
        change π (stdBasis M 0) ∈ _
        rw [hv_eq, map_sub,
          (idealQuotientMk_eq_zero_iff hJ1 v).mpr (Submodule.subset_span rfl),
          zero_sub, map_sum]
        refine neg_mem (Submodule.sum_mem _ fun j _ ↦ ?_)
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · exact Submodule.subset_span ⟨⟨i, Nat.lt_of_succ_lt_succ hm⟩, rfl⟩)

private theorem quotientDropZeroBasis_apply {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {v : OfMatrix M} (hv0 : v 0 = 1)
    (hJ1 : IsTwoSidedIdealSubmodule K (Submodule.span K {v})) (i : Fin n) :
    quotientDropZeroBasis hv0 hJ1 i = idealQuotientMk hJ1 (stdBasis M i.succ) := by
  simp [quotientDropZeroBasis, Module.Basis.mk_apply]

private theorem isNaturalBasis_quotientDropZeroBasis {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {v : OfMatrix M} (hv0 : v 0 = 1)
    (hJ1 : IsTwoSidedIdealSubmodule K (Submodule.span K {v})) :
    IsNaturalBasis (quotientDropZeroBasis hv0 hJ1) := fun i j hij ↦ by
  rw [quotientDropZeroBasis_apply, quotientDropZeroBasis_apply, ← map_mul,
    isNaturalBasis_stdBasis M i.succ j.succ (Fin.succ_inj.ne.mpr hij), map_zero]

private theorem isSupersolvable_ofMatrix_blockLowerTriangularSolvable {K : Type*} [Field K] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) K),
      IsBlockLowerTriangularSolvable M → IsSupersolvable K (OfMatrix M)
  | 0, M, _ =>
    ⟨0, fun _ ↦ ⊥, rfl, Submodule.ext fun x ↦ by
        have hx0 : x = 0 := (ofMatrixEquiv M).injective (funext fun i ↦ Fin.elim0 i)
        simp [hx0],
      fun i ↦ Fin.elim0 i, fun _ ↦ isTwoSidedIdealSubmodule_bot K⟩
  | n + 1, M, hM => by
    have : FiniteDimensional K (OfMatrix M) := Module.Finite.equiv (ofMatrixEquiv M).symm
    have stepZeroRow0 :
        (∀ j : Fin (n + 1), M 0 j = 0) →
        IsBlockLowerTriangularSolvable (M.submatrix Fin.succ Fin.succ) →
        IsSupersolvable K (OfMatrix M) := by
      intro hrow0 hsub
      let e0 := stdBasis M 0
      have he00 : e0 0 = 1 := by simp [e0, stdBasis_apply]
      have he0_ne : e0 ≠ 0 := (stdBasis M).ne_zero 0
      have he0_sq : e0 * e0 = 0 := ofMatrix_ext fun j ↦ by
        rw [stdBasis_mul_self M 0 j, hrow0 j, ofMatrix_zero_apply]
      let J1 : Submodule K (OfMatrix M) := Submodule.span K {e0}
      have hJ1_ideal : IsTwoSidedIdealSubmodule K J1 := by
        rw [(isNaturalBasis_stdBasis M).isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule,
          isRightIdealSubmodule_iff]
        intro x hx a; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
        rw [smul_mul_assoc, (isNaturalBasis_stdBasis M).comm e0 a,
          (isNaturalBasis_stdBasis M).mul_basis_eq_smul_mul_self a 0, he0_sq, smul_zero, smul_zero]
        exact zero_mem J1
      let c := quotientDropZeroBasis he00 hJ1_ideal
      have hst_c : structureMatrix c = M.submatrix Fin.succ Fin.succ := by
        ext i j; simp only [structureMatrix_apply, Matrix.submatrix_apply]
        have hmul : c i * c i = ∑ m : Fin n, M i.succ m.succ • c m := by
          rw [quotientDropZeroBasis_apply, ← map_mul,
            mul_self_eq_sum_structureMatrix (stdBasis M) i.succ, structureMatrix_stdBasis,
            Fin.sum_univ_succ, map_add, map_smul,
            (idealQuotientMk_eq_zero_iff hJ1_ideal _).mpr (Submodule.subset_span rfl),
            smul_zero, zero_add, map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_smul, quotientDropZeroBasis_apply]
        rw [hmul, map_sum]; simp [c.repr_self, Finsupp.single_apply]
      exact isSupersolvable_of_oneDim_ideal_quotient hJ1_ideal (finrank_span_singleton he0_ne)
        (isSupersolvable_of_equiv
          (equivOfMatrix c (isNaturalBasis_quotientDropZeroBasis he00 hJ1_ideal)).symm
          (hst_c ▸ isSupersolvable_ofMatrix_blockLowerTriangularSolvable _ hsub))
    simp only [IsBlockLowerTriangularSolvable] at hM
    rcases hM with ⟨hrow0, hsub⟩ | ⟨s, k, hs1, hsn, hk1, hks, lam, hsum, hblock, hsub⟩
    · exact stepZeroRow0 hrow0 hsub
    · by_cases hlam0 : ∀ i : Fin s, lam i = 0
      · refine stepZeroRow0
          (fun j ↦ by rw [hblock 0 (by simp; omega) j]; split_ifs <;> simp [hlam0]) ?_
        by_cases hs_eq : s = 1
        · subst hs_eq
          have heq : M.submatrix Fin.succ Fin.succ =
              M.submatrix (fun i : Fin (n + 1 - 1) ↦ ⟨1 + i.val, by omega⟩)
                (fun j : Fin (n + 1 - 1) ↦ ⟨1 + j.val, by omega⟩) := by
            ext i j; simp only [Matrix.submatrix_apply]
            congr 1 <;> ext <;> simp <;> omega
          rw [heq]; exact hsub
        · rcases n with _ | m
          · exfalso; omega
          · simp only [IsBlockLowerTriangularSolvable]
            refine Or.inr ⟨s - 1, 1, by omega, by omega, le_rfl, by omega, fun _ ↦ 0,
              by simp, fun i hi j ↦ ?_, ?_⟩
            · simp only [Matrix.submatrix_apply]
              rw [hblock i.succ (by simp; omega) j.succ]; split_ifs <;> simp [hlam0]
            · have hdim : m + 1 - (s - 1) = m + 1 + 1 - s := by omega
              rw [← isBlockLowerTriangularSolvable_cast hdim]
              have heq : ((M.submatrix Fin.succ Fin.succ).submatrix
                    (fun i : Fin (m + 1 - (s - 1)) ↦ ⟨(s - 1) + i.val, by omega⟩)
                    (fun j : Fin (m + 1 - (s - 1)) ↦ ⟨(s - 1) + j.val, by omega⟩)).submatrix
                    (Fin.cast hdim.symm) (Fin.cast hdim.symm) =
                  M.submatrix (fun i : Fin (m + 1 + 1 - s) ↦ ⟨s + i.val, by omega⟩)
                    (fun j : Fin (m + 1 + 1 - s) ↦ ⟨s + j.val, by omega⟩) := by
                ext i j; simp only [Matrix.submatrix_apply, Fin.succ_mk]
                congr 1 <;> ext <;> simp <;> omega
              rw [heq]; exact hsub
      · let v : OfMatrix M := ∑ j : Fin k, stdBasis M (Fin.castLE (by omega) j)
        have hv0 : v 0 = 1 := by
          simp only [v, ofMatrix_sum_apply, stdBasis_apply, Fin.ext_iff, Fin.val_castLE,
            Fin.val_zero]
          rw [Finset.sum_eq_single ⟨0, hk1⟩]
          · simp
          · intro j _ hj0; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj0 (Fin.ext h.symm))
          · intro hni; exact (hni (Finset.mem_univ _)).elim
        have hv_ne : v ≠ 0 := fun h ↦ by rw [h, ofMatrix_zero_apply] at hv0; exact zero_ne_one hv0
        have hbasis_mul_v : ∀ (r : Fin (n + 1)) (hr : r.val < s),
            stdBasis M r * stdBasis M r = lam ⟨r.val, hr⟩ • v := fun r hr ↦
          ofMatrix_ext fun m ↦ by
            rw [stdBasis_mul_self, hblock r hr m]
            simp only [v, ofMatrix_smul_apply, ofMatrix_sum_apply, stdBasis_apply, Fin.ext_iff,
              Fin.val_castLE]
            by_cases hm : m.val < k
            · simp only [hm, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨m.val, hm⟩]
              · simp
              · intro t _ htm; exact ite_eq_right_iff.mpr fun h ↦ False.elim (htm (Fin.ext h.symm))
              · intro hni; exact (hni (Finset.mem_univ _)).elim
            · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hm h')), Finset.sum_eq_zero]
              · simp
              · intro t _; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hm (h ▸ t.isLt))
        have hv_sq : v * v = 0 := by
          simp only [v, Finset.sum_mul, Finset.mul_sum]
          have hdiag : ∀ j : Fin k,
              (∑ i : Fin k, stdBasis M (Fin.castLE (by omega) i) *
                stdBasis M (Fin.castLE (by omega) j)) = lam (Fin.castLE hks j) • v := fun j ↦ by
            rw [Finset.sum_eq_single j]
            · exact hbasis_mul_v (Fin.castLE (by omega) j) (by simp; omega)
            · intro i _ hij
              exact isNaturalBasis_stdBasis M _ _ (fun h ↦ hij (Fin.castLE_injective _ h))
            · intro hni; exact (hni (Finset.mem_univ _)).elim
          have hsum_eq : (∑ j : Fin k, ∑ i : Fin k,
              stdBasis M (Fin.castLE (by omega) i) * stdBasis M (Fin.castLE (by omega) j)) =
              ∑ j : Fin k, lam (Fin.castLE hks j) • v :=
            Finset.sum_congr rfl fun j _ ↦ hdiag j
          rw [hsum_eq, ← Finset.sum_smul, hsum, zero_smul]
        let J1 : Submodule K (OfMatrix M) := Submodule.span K {v}
        have hJ1_ideal : IsTwoSidedIdealSubmodule K J1 := by
          rw [(isNaturalBasis_stdBasis M).isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule,
            isRightIdealSubmodule_iff]
          intro x hx a; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
          rw [smul_mul_assoc, (isNaturalBasis_stdBasis M).comm v a,
            (isNaturalBasis_stdBasis M).mul_eq_sum_support]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ ↦ ?_)
          by_cases hm : m.val < k
          · have hv_m : v * stdBasis M m = lam ⟨m.val, by omega⟩ • v := by
              simp only [v, Finset.sum_mul]
              rw [Finset.sum_eq_single ⟨m.val, hm⟩]
              · exact hbasis_mul_v m (by omega)
              · intro j _ hjm
                refine isNaturalBasis_stdBasis M _ _ fun h ↦ hjm (Fin.ext ?_)
                simpa using congrArg Fin.val h
              · intro hni; exact (hni (Finset.mem_univ _)).elim
            rw [mul_smul, ← (isNaturalBasis_stdBasis M).mul_basis_eq_smul_mul_self v m,
              hv_m, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · have hv_m : v * stdBasis M m = 0 := by
              simp only [v, Finset.sum_mul]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              refine isNaturalBasis_stdBasis M _ _ fun h ↦ hm ?_
              have hval := congrArg Fin.val h; simp at hval; omega
            rw [mul_smul, ← (isNaturalBasis_stdBasis M).mul_basis_eq_smul_mul_self v m,
              hv_m, smul_zero]
            exact zero_mem J1
        let c := quotientDropZeroBasis hv0 hJ1_ideal
        let N := structureMatrix c
        have hN_zero : ∀ i : Fin n, i.val < s - 1 → ∀ j : Fin n, N i j = 0 := by
          intro i hi j
          have hmul_in : stdBasis M i.succ * stdBasis M i.succ ∈ J1 := by
            rw [hbasis_mul_v i.succ (by simp; omega)]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          have hci : c i * c i = 0 := by
            rw [quotientDropZeroBasis_apply, ← map_mul]
            exact (idealQuotientMk_eq_zero_iff hJ1_ideal _).mpr hmul_in
          simp [N, structureMatrix_apply, hci]
        have hN_rem : N.submatrix
            (fun i : Fin (n + 1 - s) ↦ ⟨(s - 1) + i.val, by omega⟩)
            (fun j : Fin (n + 1 - s) ↦ ⟨(s - 1) + j.val, by omega⟩) =
            M.submatrix (fun i : Fin (n + 1 - s) ↦ ⟨s + i.val, by omega⟩)
              (fun j : Fin (n + 1 - s) ↦ ⟨s + j.val, by omega⟩) := by
          ext i j; simp only [Matrix.submatrix_apply, N, structureMatrix_apply]
          let idx_i : Fin n := ⟨(s - 1) + i.val, by omega⟩
          let idx_j : Fin n := ⟨(s - 1) + j.val, by omega⟩
          have hi_eq : idx_i.succ = ⟨s + i.val, by omega⟩ := Fin.ext (by simp [idx_i]; omega)
          have hj_eq : idx_j.succ = ⟨s + j.val, by omega⟩ := Fin.ext (by simp [idx_j]; omega)
          have hci : c idx_i * c idx_i =
              idealQuotientMk hJ1_ideal (stdBasis M idx_i.succ * stdBasis M idx_i.succ) := by
            rw [quotientDropZeroBasis_apply, ← map_mul]
          have hsum_eq : idealQuotientMk hJ1_ideal
              (∑ m : Fin (n + 1), M ⟨s + i.val, by omega⟩ m • stdBasis M m) =
              M ⟨s + i.val, by omega⟩ 0 • (- ∑ r : Fin (k - 1), c ⟨r.val, by omega⟩) +
              ∑ m : Fin n, M ⟨s + i.val, by omega⟩ m.succ • c m := by
            rw [Fin.sum_univ_succ, map_add, map_smul, map_sum]
            congr 1
            · congr 1
              have hv_eq : stdBasis M 0 =
                  v - ∑ r : Fin (k - 1), stdBasis M ⟨r.val + 1, by omega⟩ := by
                have hv_split : v = stdBasis M 0 +
                    ∑ r : Fin (k - 1), stdBasis M ⟨r.val + 1, by omega⟩ := by
                  have hk_eq : k = (k - 1) + 1 := by omega
                  let eK : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq.symm
                  calc v = ∑ j : Fin ((k - 1) + 1), stdBasis M (Fin.castLE (by omega) (eK j)) :=
                        (Equiv.sum_comp eK
                          (fun j : Fin k ↦ stdBasis M (Fin.castLE (by omega) j))).symm
                    _ = stdBasis M 0 + ∑ r : Fin (k - 1), stdBasis M ⟨r.val + 1, by omega⟩ := by
                        rw [Fin.sum_univ_succ]; congr 1
                rw [hv_split, add_sub_cancel_right]
              rw [hv_eq, map_sub,
                (idealQuotientMk_eq_zero_iff hJ1_ideal v).mpr (Submodule.subset_span rfl),
                zero_sub, map_sum]
              refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ ↦ ?_)
              rw [quotientDropZeroBasis_apply]; rfl
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [map_smul, quotientDropZeroBasis_apply]
          have hci' : c idx_i * c idx_i =
              M ⟨s + i.val, by omega⟩ 0 • (- ∑ r : Fin (k - 1), c ⟨r.val, by omega⟩) +
              ∑ m : Fin n, M ⟨s + i.val, by omega⟩ m.succ • c m := by
            rw [hci, hi_eq, mul_self_eq_sum_structureMatrix (stdBasis M) ⟨s + i.val, by omega⟩,
              structureMatrix_stdBasis]
            exact hsum_eq
          have hemp :
              ({x : Fin (k - 1) | (x : ℕ) = s - 1 + j.val} : Finset (Fin (k - 1))) = ∅ := by
            ext x; simp; omega
          have hidx_eq : (⟨s - 1 + j.val + 1, by omega⟩ : Fin (n + 1)) = ⟨s + j.val, by omega⟩ :=
            Fin.ext (by simp; omega)
          suffices -(M ⟨s + i.val, by omega⟩ 0 *
              ↑({x : Fin (k - 1) | (x : ℕ) = s - 1 + j.val} : Finset (Fin (k - 1))).card) +
              M ⟨s + i.val, by omega⟩ ⟨s - 1 + j.val + 1, by omega⟩ =
              M ⟨s + i.val, by omega⟩ ⟨s + j.val, by omega⟩ by
            simpa [idx_i, hci', c.repr_self, Finsupp.single_apply] using this
          rw [hemp, hidx_eq]; simp
        have hN_sub : IsBlockLowerTriangularSolvable N := by
          have hn_eq : n = (s - 1) + (n + 1 - s) := by omega
          let N' : Matrix (Fin ((s - 1) + (n + 1 - s))) (Fin ((s - 1) + (n + 1 - s))) K :=
            N.submatrix (Fin.cast hn_eq.symm) (Fin.cast hn_eq.symm)
          have hN'_sub : IsBlockLowerTriangularSolvable N' :=
            isBlockLowerTriangularSolvable_prepend_zero_rows N'
              (fun i hi j ↦
                hN_zero (Fin.cast hn_eq.symm i) (by simpa using hi) (Fin.cast hn_eq.symm j))
              (by
                have heq : N'.submatrix (fun i : Fin (n + 1 - s) ↦ ⟨(s - 1) + i.val, by omega⟩)
                    (fun j : Fin (n + 1 - s) ↦ ⟨(s - 1) + j.val, by omega⟩) =
                    N.submatrix (fun i : Fin (n + 1 - s) ↦ ⟨(s - 1) + i.val, by omega⟩)
                      (fun j : Fin (n + 1 - s) ↦ ⟨(s - 1) + j.val, by omega⟩) := by
                  ext i j; simp only [N', Matrix.submatrix_apply]; congr 1
                rw [heq, hN_rem]; exact hsub)
          exact (isBlockLowerTriangularSolvable_cast hn_eq N).mp hN'_sub
        exact isSupersolvable_of_oneDim_ideal_quotient hJ1_ideal (finrank_span_singleton hv_ne)
          (isSupersolvable_of_equiv
            (equivOfMatrix c (isNaturalBasis_quotientDropZeroBasis hv0 hJ1_ideal)).symm
            (isSupersolvable_ofMatrix_blockLowerTriangularSolvable N hN_sub))

/-- **Proposition 4.1** (`arXiv:2502.05619`, Section 4): every finite-dimensional evolution algebra
over a field `K` admitting a natural basis whose structure matrix is block lower triangular with
$1 \times 1$ zero diagonal blocks and $k \times k$ balanced blocks
(`IsBlockLowerTriangularSolvable`) is supersolvable. -/
theorem isSupersolvable_of_blockLowerTriangularSolvable {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n : ℕ} (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b)
    (hM : IsBlockLowerTriangularSolvable (structureMatrix b)) :
    IsSupersolvable K A :=
  isSupersolvable_of_equiv (equivOfMatrix b hb).symm
    (isSupersolvable_ofMatrix_blockLowerTriangularSolvable (structureMatrix b) hM)

private theorem isBlockLowerTriangularSolvable_of_strictlyLower {K : Type*} [Field K] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) K),
      (∀ i j : Fin n, i ≤ j → M i j = 0) → IsBlockLowerTriangularSolvable M
  | 0, M, _ => by simp [IsBlockLowerTriangularSolvable]
  | _ + 1, M, hM => by
    simp only [IsBlockLowerTriangularSolvable]
    exact Or.inl ⟨fun j ↦ hM 0 j (Fin.zero_le j),
      isBlockLowerTriangularSolvable_of_strictlyLower (M.submatrix Fin.succ Fin.succ)
        fun i j hij ↦ hM i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)⟩

private theorem finSigmaFinEquiv_succ_val {r : ℕ} (d : Fin (r + 1) → ℕ)
    (s : Fin r) (a : Fin (d s.succ)) :
    (finSigmaFinEquiv (n := d) ⟨s.succ, a⟩ : ℕ) =
      d 0 + (finSigmaFinEquiv (n := fun t : Fin r ↦ d t.succ) ⟨s, a⟩ : ℕ) := by
  simp only [finSigmaFinEquiv_apply]
  have hsum : (∑ i : Fin (s.val + 1), d (Fin.castLE s.succ.isLt.le i)) =
      d 0 + ∑ i : Fin s, d (Fin.castLE s.isLt.le i).succ := by
    rw [Fin.sum_univ_succ]
    congr 1
  change (∑ i : Fin (s.val + 1), d (Fin.castLE s.succ.isLt.le i)) + a.val = _
  rw [hsum, add_assoc]

private theorem isBlockLowerTriangularSolvable_of_solvableBlockTail {K : Type*} [Field K] :
    ∀ (r : ℕ) {n : ℕ} (d k : Fin r → ℕ)
      (_hk1 : ∀ s, 1 ≤ k s) (hkd : ∀ s, k s ≤ d s) (lam : ∀ s, Fin (d s) → K)
      (_hsum : ∀ s, ∑ j : Fin (k s), lam s (Fin.castLE (hkd s) j) = 0)
      (hm : ∑ s, d s ≤ n) (M : Matrix (Fin n) (Fin n) K),
      (∀ (s t : Fin r) (a : Fin (d s)) (b : Fin (d t)),
        M (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s, a⟩)))
          (blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨t, b⟩))) =
          if s = t then (if b.val < k s then lam s a else 0) else 0) →
      (∀ (i : Fin (∑ s, d s)) (v : Fin (n - ∑ s, d s)),
        M (blockSplitEquiv hm (Sum.inl i)) (blockSplitEquiv hm (Sum.inr v)) = 0) →
      (∀ u v : Fin (n - ∑ s, d s), u ≤ v →
        M (blockSplitEquiv hm (Sum.inr u)) (blockSplitEquiv hm (Sum.inr v)) = 0) →
      IsBlockLowerTriangularSolvable M
  | 0, n, d, _, _, _, _, _, hm, M, _, _, hlower => by
    have hm0 : ∑ s : Fin 0, d s = 0 := rfl
    refine isBlockLowerTriangularSolvable_of_strictlyLower M fun i j hij ↦ ?_
    have hi : blockSplitEquiv hm
        (Sum.inr ⟨i.val, by rw [hm0, Nat.sub_zero]; exact i.isLt⟩) = i := by
      ext; simp [blockSplitEquiv_inr_val]
    have hj : blockSplitEquiv hm
        (Sum.inr ⟨j.val, by rw [hm0, Nat.sub_zero]; exact j.isLt⟩) = j := by
      ext; simp [blockSplitEquiv_inr_val]
    rw [← hi, ← hj]
    exact hlower _ _ (Fin.le_def.mpr (Fin.le_def.mp hij))
  | r + 1, n, d, k, hk1, hkd, lam, hsum, hm, M, hdiag, hupper, hlower => by
    have hs1 : 1 ≤ d 0 := le_trans (hk1 0) (hkd 0)
    have hsum_succ : ∑ s : Fin (r + 1), d s = d 0 + ∑ s : Fin r, d s.succ :=
      Fin.sum_univ_succ d
    have hsn : d 0 ≤ n := le_trans (by rw [hsum_succ]; omega) hm
    have hn_eq : (n - 1) + 1 = n := by omega
    rw [← isBlockLowerTriangularSolvable_cast hn_eq.symm M]
    let M' : Matrix (Fin ((n - 1) + 1)) (Fin ((n - 1) + 1)) K :=
      M.submatrix (Fin.cast hn_eq) (Fin.cast hn_eq)
    change IsBlockLowerTriangularSolvable M'
    simp only [IsBlockLowerTriangularSolvable]
    refine Or.inr ⟨d 0, k 0, hs1, by omega, hk1 0, hkd 0, lam 0, hsum 0, ?_, ?_⟩
    · intro i hi j
      let i_fin : Fin (d 0) := ⟨i.val, hi⟩
      have hi_idx : Fin.cast hn_eq i =
          blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨0, i_fin⟩)) := by
        ext; simp [blockSplitEquiv_inl_val, finSigmaFinEquiv_apply, i_fin]
      by_cases hj_s : j.val < d 0
      · have hj_idx : Fin.cast hn_eq j =
            blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨0, ⟨j.val, hj_s⟩⟩)) := by
          ext; simp [blockSplitEquiv_inl_val, finSigmaFinEquiv_apply]
        simp only [M', Matrix.submatrix_apply, hi_idx, hj_idx, hdiag, ↓reduceIte]; rfl
      · by_cases hj_m : j.val < ∑ s, d s
        · obtain ⟨⟨t, b⟩, htb⟩ := finSigmaFinEquiv.surjective (⟨j.val, hj_m⟩ : Fin (∑ s, d s))
          have ht_ne : (0 : Fin (r + 1)) ≠ t := by
            intro ht0; subst ht0
            have hval := congrArg Fin.val htb
            have h0 : (finSigmaFinEquiv (n := d) ⟨0, b⟩ : ℕ) = b.val := by
              simp [finSigmaFinEquiv_apply]
            have hb_lt : b.val < d 0 := b.isLt
            dsimp at hval; omega
          have hj_idx : Fin.cast hn_eq j =
              blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨t, b⟩)) := by
            ext; rw [Fin.val_cast, blockSplitEquiv_inl_val]; exact (congrArg Fin.val htb).symm
          have hnot_k : ¬ (j.val < k 0) := by have := hkd 0; omega
          simp only [M', Matrix.submatrix_apply, hi_idx, hj_idx, hdiag, ht_ne, ↓reduceIte, hnot_k]
        · have hj_idx : Fin.cast hn_eq j =
              blockSplitEquiv hm (Sum.inr ⟨j.val - ∑ s, d s, by omega⟩) := by
            ext; rw [Fin.val_cast, blockSplitEquiv_inr_val]; dsimp; omega
          have hnot_k : ¬ (j.val < k 0) := by
            have := hkd 0; rw [hsum_succ] at hj_m; omega
          simp only [M', Matrix.submatrix_apply, hi_idx, hj_idx, hupper, hnot_k, ↓reduceIte]
    · let d' : Fin r → ℕ := fun s ↦ d s.succ
      let k' : Fin r → ℕ := fun s ↦ k s.succ
      let lam' : ∀ s : Fin r, Fin (d' s) → K := fun s ↦ lam s.succ
      have hm' : ∑ s : Fin r, d' s ≤ (n - 1) + 1 - d 0 := by dsimp [d']; omega
      let M'' : Matrix (Fin ((n - 1) + 1 - d 0)) (Fin ((n - 1) + 1 - d 0)) K :=
        M'.submatrix (fun i ↦ ⟨d 0 + i.val, by omega⟩) (fun j ↦ ⟨d 0 + j.val, by omega⟩)
      refine isBlockLowerTriangularSolvable_of_solvableBlockTail r d' k'
        (fun s ↦ hk1 s.succ) (fun s ↦ hkd s.succ) lam' (fun s ↦ hsum s.succ) hm' M''
        (fun s t a b ↦ ?_) (fun i v ↦ ?_) (fun u v huv ↦ ?_)
      · have hi_idx : Fin.cast hn_eq
            ⟨d 0 + (blockSplitEquiv hm' (Sum.inl (finSigmaFinEquiv ⟨s, a⟩))).val, by omega⟩ =
            blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s.succ, a⟩)) := by
          ext; rw [Fin.val_cast, Fin.val_mk, blockSplitEquiv_inl_val, blockSplitEquiv_inl_val,
            finSigmaFinEquiv_succ_val]
        have hj_idx : Fin.cast hn_eq
            ⟨d 0 + (blockSplitEquiv hm' (Sum.inl (finSigmaFinEquiv ⟨t, b⟩))).val, by omega⟩ =
            blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨t.succ, b⟩)) := by
          ext; rw [Fin.val_cast, Fin.val_mk, blockSplitEquiv_inl_val, blockSplitEquiv_inl_val,
            finSigmaFinEquiv_succ_val]
        simp only [M'', M', Matrix.submatrix_apply, hi_idx, hj_idx, hdiag]
        simp [k', lam']
      · obtain ⟨⟨s, a⟩, hsa⟩ := finSigmaFinEquiv.surjective i
        have hi_idx : Fin.cast hn_eq
            ⟨d 0 + (blockSplitEquiv hm' (Sum.inl i)).val, by omega⟩ =
            blockSplitEquiv hm (Sum.inl (finSigmaFinEquiv ⟨s.succ, a⟩)) := by
          ext; rw [Fin.val_cast, Fin.val_mk, blockSplitEquiv_inl_val, blockSplitEquiv_inl_val,
            ← hsa, finSigmaFinEquiv_succ_val]
        have hv_lt : v.val < n - ∑ s, d s := by
          have hv' := v.isLt; dsimp [d'] at hv'; rw [hsum_succ]; omega
        have hv_idx : Fin.cast hn_eq
            ⟨d 0 + (blockSplitEquiv hm' (Sum.inr v)).val, by omega⟩ =
            blockSplitEquiv hm (Sum.inr ⟨v.val, hv_lt⟩) := by
          ext; rw [Fin.val_cast, Fin.val_mk, blockSplitEquiv_inr_val, blockSplitEquiv_inr_val]
          change d 0 + (∑ s, d' s + v.val) = ∑ s, d s + v.val
          rw [hsum_succ]; dsimp [d']; omega
        simp only [M'', M', Matrix.submatrix_apply, hi_idx, hv_idx]
        exact hupper _ _
      · have hu_lt : u.val < n - ∑ s, d s := by
          have hu' := u.isLt; dsimp [d'] at hu'; rw [hsum_succ]; omega
        have hv_lt : v.val < n - ∑ s, d s := by
          have hv' := v.isLt; dsimp [d'] at hv'; rw [hsum_succ]; omega
        have hu_idx : Fin.cast hn_eq
            ⟨d 0 + (blockSplitEquiv hm' (Sum.inr u)).val, by omega⟩ =
            blockSplitEquiv hm (Sum.inr ⟨u.val, hu_lt⟩) := by
          ext; rw [Fin.val_cast, Fin.val_mk, blockSplitEquiv_inr_val, blockSplitEquiv_inr_val]
          change d 0 + (∑ s, d' s + u.val) = ∑ s, d s + u.val
          rw [hsum_succ]; dsimp [d']; omega
        have hv_idx : Fin.cast hn_eq
            ⟨d 0 + (blockSplitEquiv hm' (Sum.inr v)).val, by omega⟩ =
            blockSplitEquiv hm (Sum.inr ⟨v.val, hv_lt⟩) := by
          ext; rw [Fin.val_cast, Fin.val_mk, blockSplitEquiv_inr_val, blockSplitEquiv_inr_val]
          change d 0 + (∑ s, d' s + v.val) = ∑ s, d s + v.val
          rw [hsum_succ]; dsimp [d']; omega
        simp only [M'', M', Matrix.submatrix_apply, hu_idx, hv_idx]
        exact hlower _ _ (Fin.le_def.mpr (Fin.le_def.mp huv))

/-- **Proposition 4.1** (`arXiv:2502.05619`, Section 4): every finite-dimensional solvable
evolution algebra in the block lower-triangular family `F(E₁, …, Eᵣ)` (`InSolvableBlockFamily`,
`Definition 2.2`) is supersolvable. -/
theorem InSolvableBlockFamily.isSupersolvable {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {r : ℕ} {hr : 1 ≤ r} {d k : Fin r → ℕ}
    {hd : ∀ s, 1 ≤ d s} {hk1 : ∀ s, 1 ≤ k s} {hkd : ∀ s, k s ≤ d s}
    {lam : ∀ s, Fin (d s) → K}
    {hlam : ∀ s, (∃ j, lam s j ≠ 0) ∧ ∑ j : Fin (d s) with j.val < k s, lam s j = 0}
    (hF : InSolvableBlockFamily K A hr d k hd hk1 hkd lam hlam) :
    IsSupersolvable K A := by
  obtain ⟨n, hm, b, C, L, hb, hL_tri, hmat⟩ := hF
  refine isSupersolvable_of_blockLowerTriangularSolvable b hb ?_
  rw [hmat]
  refine isBlockLowerTriangularSolvable_of_solvableBlockTail r d k hk1 hkd lam
    (fun s ↦ by
      have hsum := (hlam s).2
      have hmap : ∑ j : Fin (k s), lam s (Fin.castLE (hkd s) j) =
          ∑ j : Fin (d s) with j.val < k s, lam s j := by
        refine Finset.sum_nbij'
          (fun j : Fin (k s) ↦ Fin.castLE (hkd s) j)
          (fun j : Fin (d s) ↦ if hj : j.val < k s then ⟨j.val, hj⟩ else ⟨0, hk1 s⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro j _; exact Finset.mem_univ _
        · intro j _; ext; simp
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          ext; simp [hj]
        · intro j _; rfl
      rw [hmap]; exact hsum)
    hm (solvableBlockLowerMatrix d k hk1 hkd lam hm C L)
    (fun s t a b ↦ by
      rw [solvableBlockLowerMatrix_inl_inl, solvableBlockDiagMatrix_apply_sigma])
    (fun i v ↦ solvableBlockLowerMatrix_inl_inr d k hk1 hkd lam hm C L i v)
    (fun u v huv ↦ by
      rw [solvableBlockLowerMatrix_inr_inr]
      exact hL_tri u v huv)

end BlockLowerTriangularSolvable

/-! ### 3. Remark 4.2 and Proposition 4.3 -/

section Remark42AndProp43

/-- **Remark 4.2 (part 1)** (`arXiv:2502.05619`, Section 4): for any `n : ℕ` and field `K`, the
regular diagonal evolution algebra `OfMatrix (diagMatrix (Fin n) K)` is supersolvable. -/
theorem isSupersolvable_diagMatrix (n : ℕ) (K : Type*) [Field K] :
    IsSupersolvable K (OfMatrix (diagMatrix (Fin n) K)) := by
  have : FiniteDimensional K (OfMatrix (diagMatrix (Fin n) K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  refine isSupersolvable_of_coordinateFlag (stdBasis (diagMatrix (Fin n) K))
    (isNaturalBasis_stdBasis _) (fun k ↦ {j | j.val < k.val})
    (by ext j; simp) (by ext j; simp)
    (fun k ↦ ⟨⟨k.val, k.isLt⟩, by simp, by ext j; simp only [Fin.val_succ, Fin.val_castSucc,
      Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]; omega⟩)
    (fun k i hi j hne ↦ ?_)
  rw [structureMatrix_stdBasis, diagMatrix_apply] at hne
  split_ifs at hne with hij
  · subst hij; exact hi
  · exact (hne rfl).elim

/-- **Remark 4.2 (part 2)** (`arXiv:2502.05619`, Section 4): for `1 ≤ n` and any field `K`,
`OfMatrix (diagMatrix (Fin n) K)` is not solvable. -/
theorem not_isSolvable_diagMatrix {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    ¬ IsSolvable K (OfMatrix (diagMatrix (Fin n) K)) := by
  let e0 := stdBasis (diagMatrix (Fin n) K) ⟨0, hn⟩
  have hsq : e0 * e0 = e0 := ofMatrix_ext fun j ↦ by
    dsimp only [e0]; rw [stdBasis_mul_self, diagMatrix_apply, stdBasis_apply]
    by_cases hij : j = ⟨0, hn⟩ <;> simp [hij, eq_comm]
  exact not_isSolvable_of_isNonzeroIdempotent
    ⟨(stdBasis (diagMatrix (Fin n) K)).ne_zero ⟨0, hn⟩, hsq⟩

private theorem sup_toSubmodule_eq_of_ideal {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (U : NonUnitalSubalgebra K A) {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) :
    (U ⊔ idealSubalgebra hI).toSubmodule = U.toSubmodule ⊔ I := by
  let S : NonUnitalSubalgebra K A :=
    { carrier := (U.toSubmodule ⊔ I : Submodule K A)
      add_mem' := Submodule.add_mem _, zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r _ hx ↦ (U.toSubmodule ⊔ I).smul_mem r hx
      mul_mem' := fun {x y} hx hy ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, i₁, hi₁, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, i₂, hi₂, rfl⟩
        rw [show (u₁ + i₁) * (u₂ + i₂) = u₁ * u₂ + (u₁ * i₂ + i₁ * u₂ + i₁ * i₂) by
          rw [add_mul, mul_add, mul_add]; abel]
        exact Submodule.mem_sup.mpr ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, u₁ * i₂ + i₁ * u₂ + i₁ * i₂,
          I.add_mem (I.add_mem (hI.1 u₁ i₂ hi₂) (hI.2 i₁ hi₁ u₂)) (hI.2 i₁ hi₁ i₂), rfl⟩ }
  exact le_antisymm (fun _ hx ↦ (sup_le (fun _ h ↦ Submodule.mem_sup_left h)
    (fun _ h ↦ Submodule.mem_sup_right h) : U ⊔ idealSubalgebra hI ≤ S) hx)
    (sup_le (fun _ h ↦ NonUnitalAlgebra.mem_sup_left h)
      (fun _ h ↦ NonUnitalAlgebra.mem_sup_right h))

/-- **Proposition 4.3 (codimension-1 step)**: every maximal subalgebra `M` of
a finite-dimensional supersolvable non-associative `K`-algebra `A` has codimension `1`. -/
theorem finrank_covBy_top_of_isSupersolvable {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hsuper : IsSupersolvable K A) {M : NonUnitalSubalgebra K A} (hM : M ⋖ ⊤) :
    Module.finrank K A = Module.finrank K ↥M + 1 := by
  induction hn : Module.finrank K A using Nat.strong_induction_on generalizing A M with
  | ind n ih =>
    rw [← hn]
    rcases hsuper with ⟨r, I, h0, htop, hstep, hideal⟩
    rcases r with _ | m
    · exfalso
      have hsub : Subsingleton A := ⟨fun x y ↦ by
        have hx : x ∈ I 0 := htop ▸ Submodule.mem_top
        have hy : y ∈ I 0 := htop ▸ Submodule.mem_top
        rw [h0, Submodule.mem_bot] at hx hy; rw [hx, hy]⟩
      exact hM.ne (Subsingleton.elim M ⊤)
    · let I₁ := I ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
      have hI₁_ideal : IsTwoSidedIdealSubmodule K I₁ :=
        hideal ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
      have hI₁_dim : Module.finrank K ↥I₁ = 1 := by
        have h := (hstep 0).2
        rw [show I (0 : Fin (m + 1)).castSucc = ⊥ from h0, finrank_bot] at h
        exact h
      let J₁ := idealSubalgebra hI₁_ideal
      by_cases hJM : J₁ ≤ M
      · let Q := IdealQuotient hI₁_ideal
        let π := idealQuotientMk hI₁_ideal
        have : FiniteDimensional K Q :=
          Module.Finite.of_surjective (π : A →ₗ[K] Q) (idealQuotientMk_surjective hI₁_ideal)
        let eQ := subalgebraQuotientOrderIso hI₁_ideal
        let Mq : NonUnitalSubalgebra K Q := eQ.symm ⟨M, hJM⟩
        have hMq_cov : Mq ⋖ ⊤ := by
          have htop_eq : eQ (⊤ : NonUnitalSubalgebra K Q) =
              ⟨(⊤ : NonUnitalSubalgebra K A), (le_top : idealSubalgebra hI₁_ideal ≤ ⊤)⟩ :=
            Subtype.ext (NonUnitalSubalgebra.ext fun _ ↦ by
              rw [subalgebraQuotientOrderIso_apply]; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
          refine ⟨lt_of_le_of_ne le_top fun heq ↦ hM.ne ?_, fun Z hMqZ hZtop ↦ ?_⟩
          · have h1 := congrArg (fun S : Set.Ici (idealSubalgebra hI₁_ideal) ↦ S.1)
              (congrArg eQ heq)
            rw [OrderIso.apply_symm_apply, htop_eq] at h1; exact h1
          · have hZ' := eQ.lt_iff_lt.mpr hMqZ
            rw [OrderIso.apply_symm_apply] at hZ'
            have hZ'' := eQ.lt_iff_lt.mpr hZtop
            rw [htop_eq] at hZ''
            exact hM.2 hZ' hZ''
        have hQ_tot := Submodule.finrank_quotient_add_finrank I₁
        change Module.finrank K Q + Module.finrank K ↥I₁ = Module.finrank K A at hQ_tot
        have hQ_super : IsSupersolvable K Q :=
          isSupersolvable_idealQuotient ⟨m + 1, I, h0, htop, hstep, hideal⟩ hI₁_ideal
        have hQ_dim := ih (Module.finrank K Q) (by omega) hQ_super hMq_cov rfl
        have hMq_map : Mq.toSubmodule = M.toSubmodule.map (π : A →ₗ[K] Q) := by
          ext q; obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI₁_ideal q
          dsimp only [Mq]; rw [subalgebraQuotientOrderIso_symm_apply]; rfl
        have hM_tot := finrank_map_mkQ_add_self (show I₁ ≤ M.toSubmodule from hJM)
        rw [← toLinearMap_idealQuotientMk hI₁_ideal,
          congrArg (fun S : Submodule K Q ↦ Module.finrank K ↥S) hMq_map.symm] at hM_tot
        change Module.finrank K ↥Mq + Module.finrank K ↥I₁ = Module.finrank K ↥M at hM_tot
        omega
      · have hMJ_top : M ⊔ J₁ = ⊤ :=
          (hM.eq_or_eq le_sup_left le_top).resolve_left fun heq ↦ hJM (heq ▸ le_sup_right)
        have hsup_sub : M.toSubmodule ⊔ I₁ = ⊤ := by
          have h1 := sup_toSubmodule_eq_of_ideal M hI₁_ideal
          rw [hMJ_top, NonUnitalAlgebra.top_toSubmodule] at h1; exact h1.symm
        have hinf_bot : M.toSubmodule ⊓ I₁ = ⊥ := by
          by_contra hne
          have hpos : 0 < Module.finrank K ↥(M.toSubmodule ⊓ I₁) := by
            by_contra h0'; push Not at h0'
            have hsub : Subsingleton ↥(M.toSubmodule ⊓ I₁) :=
              (Module.finrank_zero_iff (R := K)).mp (by omega)
            exact hne (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr
              (congrArg Subtype.val (@Subsingleton.elim ↥(M.toSubmodule ⊓ I₁) hsub ⟨x, hx⟩ 0)))
          have hle_dim := Submodule.finrank_mono (s := M.toSubmodule ⊓ I₁) (t := I₁) inf_le_right
          have heq_I₁ :=
            Submodule.eq_of_le_of_finrank_le (inf_le_right : M.toSubmodule ⊓ I₁ ≤ I₁) (by omega)
          exact hJM fun x (hx : x ∈ I₁) ↦ ((heq_I₁.symm ▸ hx : x ∈ M.toSubmodule ⊓ I₁)).1
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule I₁
        rw [hsup_sub, hinf_bot, finrank_top, finrank_bot, hI₁_dim] at hgrass
        change Module.finrank K A + 0 = Module.finrank K ↥M + 1 at hgrass; omega

/-- **Proposition 4.3**: every finite-dimensional supersolvable non-associative
`K`-algebra has a lower semimodular subalgebra lattice. -/
theorem isLowerModularLattice_subalgebra_of_isSupersolvable {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hsuper : IsSupersolvable K A) :
    IsLowerModularLattice (NonUnitalSubalgebra K A) :=
  hsuper.isLowerModularLattice_subalgebra

end Remark42AndProp43

end
end Papers.arxiv_2502_05619
