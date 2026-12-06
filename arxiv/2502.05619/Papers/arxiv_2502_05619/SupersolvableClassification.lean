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

public import Papers.arxiv_2502_05619.Supersolvable
import PaperLib.Algebra.EvolutionAlgebra.Structure
import Mathlib.Tactic.FinCases

/-!
# Classification of Supersolvable Solvable Evolution Algebras

Formalization of Theorem 4.4 and Remark 4.5 of Section 4 of Ladra,
Páez-Guillán, and Pérez-Rodríguez, *On the subalgebra lattice of solvable evolution algebras*
(`arXiv:2502.05619`), building on `Papers.arxiv_2502_05619.Supersolvable`:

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

/-! ### 4. Characterization of supersolvable solvable evolution algebras (`Theorem 4.4`) -/

section Theorem44
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private theorem exists_finrank_one_ideal_of_basicIdeal {ι : Type*}
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {I : Submodule K A} (hI : IsBasicIdeal b I)
    {k : ℕ} (hk1 : 1 ≤ k) {lam : Fin k → K}
    (e : idealSubalgebra ((isBasicIdeal_iff b I).mp hI).1 ≃ₙₐ[K]
      OfMatrix (Matrix.of fun i _ : Fin k ↦ lam i)) :
    ∃ J : Submodule K A, IsTwoSidedIdealSubmodule K J ∧ Module.finrank K ↥J = 1 := by
  let hI' := (isBasicIdeal_iff b I).mp hI
  let M := Matrix.of fun i _ : Fin k ↦ lam i
  let v : OfMatrix M := ∑ j : Fin k, stdBasis M j
  have hv0 : v ⟨0, hk1⟩ = 1 := by
    simp only [v, ofMatrix_sum_apply, stdBasis_apply]
    rw [Finset.sum_eq_single ⟨0, hk1⟩]
    · simp
    · intro j _ hj0'; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj0' h.symm)
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  have hv_ne : v ≠ 0 := fun h ↦ by rw [h, ofMatrix_zero_apply] at hv0; exact zero_ne_one hv0
  have hbasis_sq : ∀ i : Fin k, stdBasis M i * stdBasis M i = lam i • v := fun i ↦
    ofMatrix_ext fun m ↦ by
      rw [stdBasis_mul_self M i m]
      simp only [v, M, Matrix.of_apply, ofMatrix_smul_apply, ofMatrix_sum_apply, stdBasis_apply]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hjm h.symm)
      · intro hni; exact (hni (Finset.mem_univ _)).elim
  have hv_mul : ∀ m : Fin k, v * stdBasis M m = lam m • v := fun m ↦ by
    simp only [v, Finset.sum_mul]
    rw [Finset.sum_eq_single m]
    · exact hbasis_sq m
    · intro j _ hjm; exact isNaturalBasis_stdBasis M j m hjm
    · intro hni; exact (hni (Finset.mem_univ _)).elim
  let J0 : Submodule K (OfMatrix M) := Submodule.span K {v}
  have hJ0_ideal : IsTwoSidedIdealSubmodule K J0 := by
    rw [(isNaturalBasis_stdBasis M).isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule,
      isRightIdealSubmodule_iff]
    intro x hx a; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [smul_mul_assoc, (isNaturalBasis_stdBasis M).comm v a,
      (isNaturalBasis_stdBasis M).mul_eq_sum_support]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ ↦ ?_)
    rw [mul_smul, ← (isNaturalBasis_stdBasis M).mul_basis_eq_smul_mul_self v m, hv_mul m,
      smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let w : idealSubalgebra hI'.1 := e.symm v
  have hw_ne : (w : A) ≠ 0 := fun h ↦ hv_ne (by
    have hw0 : w = 0 := Subtype.ext h
    simpa [w] using congrArg e hw0)
  let J : Submodule K A := Submodule.span K {(w : A)}
  obtain ⟨S, hIS⟩ := hI'.2
  have hJ_ideal : IsTwoSidedIdealSubmodule K J := by
    rw [hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule, isRightIdealSubmodule_iff]
    intro x hx a; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [smul_mul_assoc, hb.comm (w : A) a, hb.mul_eq_sum_support]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    rw [mul_smul, ← hb.mul_basis_eq_smul_mul_self (w : A) i]
    by_cases hiS : i ∈ S
    · let bi : idealSubalgebra hI'.1 := ⟨b i, hIS ▸ Submodule.subset_span ⟨i, hiS, rfl⟩⟩
      have hmem_J0 : v * e bi ∈ J0 := hJ0_ideal.2 v (Submodule.subset_span rfl) (e bi)
      rcases Submodule.mem_span_singleton.mp hmem_J0 with ⟨c, hc⟩
      have hmul_w : w * bi = c • w := by
        apply (toLinearEquiv e).injective
        rw [toLinearEquiv_apply, toLinearEquiv_apply, map_mul, ← toLinearEquiv_apply, map_smul]
        rw [toLinearEquiv_apply]; change e (e.symm v) * e bi = c • e (e.symm v)
        rw [e.apply_symm_apply, ← hc]
      have hval : (w : A) * b i = c • (w : A) := congrArg Subtype.val hmul_w
      rw [hval, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have hnot_supp : i ∉ support b (w : A) := fun hi ↦
        hiS ((mem_span_image_iff_support_subset b S (w : A)).mp (hIS ▸ w.2)
          (Finset.mem_coe.mpr hi))
      have hmul0 : (w : A) * b i = 0 := by
        rw [hb.mul_basis_eq_smul_mul_self (w : A) i,
          Finsupp.notMem_support_iff.mp hnot_supp, zero_smul]
      rw [hmul0, smul_zero]; exact zero_mem J
  exact ⟨J, hJ_ideal, finrank_span_singleton hw_ne⟩

private theorem exists_finrank_one_ideal_of_not_isNonDegenerate
    (hEvo : IsEvolutionAlgebra K A) (hnd : ¬ IsNonDegenerate K A) :
    ∃ J : Submodule K A, IsTwoSidedIdealSubmodule K J ∧ Module.finrank K ↥J = 1 := by
  obtain ⟨t, b, hb⟩ := hEvo
  have hex0 : ∃ i : t, b i * b i = 0 := by
    by_contra hall; push Not at hall
    exact hnd ((isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mpr hall)
  rcases hex0 with ⟨i, hi0⟩
  refine ⟨Submodule.span K {b i}, ?_, finrank_span_singleton (b.ne_zero i)⟩
  rw [hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule, isRightIdealSubmodule_iff]
  intro x hx a; rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
  rw [smul_mul_assoc, hb.comm (b i) a, hb.mul_basis_eq_smul_mul_self a i, hi0,
    smul_zero, smul_zero]
  exact zero_mem _

/-- **Theorem 4.4 (key equivalence)**: a finite-dimensional solvable
non-degenerate evolution algebra `A` over any field `K` admits a 1-dimensional two-sided ideal if
and only if it admits a basic ideal relative to `b` isomorphic to `OfMatrix (fun i _ ↦ lam i)` for
some `k ≥ 1` and `lam : Fin k → K` with `∃ j, lam j ≠ 0` and `∑ j, lam j = 0`. -/
theorem exists_finrank_one_ideal_iff {ι : Type*} [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hsolv : IsSolvable K A) (hnd : IsNonDegenerate K A) :
    (∃ J : Submodule K A, IsTwoSidedIdealSubmodule K J ∧ Module.finrank K ↥J = 1) ↔
      ∃ (J : Submodule K A) (hJ : IsBasicIdeal b J)
        (k : ℕ) (_hk : 1 ≤ k) (lam : Fin k → K),
        (∃ j : Fin k, lam j ≠ 0) ∧ (∑ j : Fin k, lam j = 0) ∧
        Nonempty (idealSubalgebra ((isBasicIdeal_iff b J).mp hJ).1 ≃ₙₐ[K]
          OfMatrix (Matrix.of fun i _ : Fin k ↦ lam i)) := by
  classical
  constructor
  · rintro ⟨J, hJ_ideal, hJ_dim⟩
    have hJ_ne : J ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hJ_dim; omega
    obtain ⟨v, hvJ, hv0⟩ : ∃ v ∈ J, v ≠ 0 := by
      by_contra h0; push Not at h0
      exact hJ_ne (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr (h0 x hx))
    have hJ_span : Submodule.span K {v} = J :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvJ))
        (by rw [finrank_span_singleton hv0, hJ_dim])
    let Λ : Finset ι := support b v
    have hΛ_nonempty : Λ.Nonempty := (support_nonempty_iff (b := b)).mpr hv0
    let k := Λ.card
    have hk1 : 1 ≤ k := Finset.Nonempty.card_pos hΛ_nonempty
    let α : ι → K := fun i ↦ b.repr v i
    have hv_sum : v = ∑ i ∈ Λ, α i • b i := (sum_support_smul_basis b v).symm
    have hα_ne : ∀ i ∈ Λ, α i ≠ 0 := fun i hi ↦ (mem_support_iff (b := b)).mp hi
    have hv_sq : v * v = 0 := by
      by_contra hsq0
      have hmem : v * v ∈ Submodule.span K {v} := hJ_span ▸ hJ_ideal.1 v v hvJ
      rcases Submodule.mem_span_singleton.mp hmem with ⟨γ, hγ⟩
      have hγ0 : γ ≠ 0 := fun h0 ↦ hsq0 (by rw [← hγ, h0, zero_smul])
      let u := γ⁻¹ • v
      have hu0 : u ≠ 0 := smul_ne_zero (inv_ne_zero hγ0) hv0
      have husq : u * u = u := by
        simp only [u, smul_mul_assoc, mul_smul_comm, ← hγ, smul_smul]
        rw [inv_mul_cancel₀ hγ0, mul_one]
      exact not_isSolvable_of_isNonzeroIdempotent ⟨hu0, husq⟩ hsolv
    have hbi_col : ∀ i ∈ Λ, ∃ μ : K, b i * b i = μ • v := fun i hi ↦ by
      have hmem : v * b i ∈ Submodule.span K {v} := hJ_span ▸ hJ_ideal.2 v hvJ (b i)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      rw [hb.mul_basis_eq_smul_mul_self v i] at hc
      refine ⟨(α i)⁻¹ * c, ?_⟩
      calc b i * b i = (α i)⁻¹ • (α i • (b i * b i)) := by
            rw [smul_smul, inv_mul_cancel₀ (hα_ne i hi), one_smul]
        _ = (α i)⁻¹ • (c • v) := by rw [← hc]
        _ = ((α i)⁻¹ * c) • v := smul_smul _ _ _
    choose μ hμ using hbi_col
    have hμ_ne : ∀ (i : ι) (hi : i ∈ Λ), μ i hi ≠ 0 := fun i hi h0 ↦ by
      have hsq0 : b i * b i = 0 := by rw [hμ i hi, h0, zero_smul]
      exact (isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd i hsq0
    have hsum_αμ : ∑ i ∈ Λ.attach, α i.1 ^ 2 * μ i.1 i.2 = 0 := by
      have hterm : ∀ x : Λ, (α x.1 * α x.1) • (b x.1 * b x.1) = (α x.1 ^ 2 * μ x.1 x.2) • v :=
        fun x ↦ by rw [hμ x.1 x.2, smul_smul, sq]
      have hv_sq_expand : v * v = (∑ i ∈ Λ.attach, α i.1 ^ 2 * μ i.1 i.2) • v := by
        nth_rw 1 [hb.mul_eq_sum_support v v]
        change (∑ i ∈ Λ, (α i * α i) • (b i * b i)) = _
        rw [← Finset.sum_attach Λ fun i ↦ (α i * α i) • (b i * b i)]
        simp_rw [hterm, ← Finset.sum_smul]
      rw [hv_sq_expand] at hv_sq
      exact (smul_eq_zero.mp hv_sq).resolve_right hv0
    let I : Submodule K A := Submodule.span K (b '' (Λ : Set ι))
    have hI_basic : IsBasicIdeal b I :=
      isBasicIdeal_span_image_of_closed b hb fun i hi ↦ by
        rw [hμ i hi]; refine Submodule.smul_mem _ _ ?_
        rw [hv_sum]; exact Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    let eIdx : Fin k ≃ Λ := (Finset.equivFinOfCardEq rfl).symm
    let lam : Fin k → K := fun r ↦ α (eIdx r).1 ^ 2 * μ (eIdx r).1 (eIdx r).2
    have hlam_sum : ∑ r : Fin k, lam r = 0 :=
      (Equiv.sum_comp eIdx (fun x : Λ ↦ α x.1 ^ 2 * μ x.1 x.2)).trans hsum_αμ
    have hlam_ne : ∃ r : Fin k, lam r ≠ 0 :=
      ⟨⟨0, hk1⟩, mul_ne_zero (pow_ne_zero 2 (hα_ne _ (eIdx ⟨0, hk1⟩).2))
        (hμ_ne _ (eIdx ⟨0, hk1⟩).2)⟩
    let Ialg := idealSubalgebra ((isBasicIdeal_iff b I).mp hI_basic).1
    let f : Fin k → Ialg := fun r ↦
      ⟨α (eIdx r).1 • b (eIdx r).1,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eIdx r).1, (eIdx r).2, rfl⟩)⟩
    have hf_li : LinearIndependent K f := by
      rw [linearIndependent_iff]; intro l hl
      have hl' : (∑ r : Fin k, (l r * α (eIdx r).1) • b (eIdx r).1) = 0 := by
        have hval := congrArg Subtype.val hl
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype l (fun r x ↦ x • f r) (fun _ ↦ zero_smul _ _),
          coe_sum_subalg] at hval
        simpa [f, smul_smul] using hval
      ext r
      have hcoord : (∑ x : Fin k,
          (Finsupp.single (eIdx x).1 (l x * α (eIdx x).1)) (eIdx r).1) = 0 := by
        simpa [map_sum, map_smul] using congrArg (b.repr · (eIdx r).1) hl'
      rw [Finset.sum_eq_single r] at hcoord
      · simp only [Finsupp.single_eq_same] at hcoord
        exact (mul_eq_zero.mp hcoord).resolve_right (hα_ne _ (eIdx r).2)
      · intro s _ hsr
        have hne_idx : (eIdx s).1 ≠ (eIdx r).1 := fun h ↦ hsr (eIdx.injective (Subtype.ext h))
        simp [hne_idx]
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    have hf_span : ⊤ ≤ Submodule.span K (Set.range f) := by
      rintro ⟨x, hx⟩ _
      have hsupp : support b x ⊆ Λ := (mem_span_coe_finset_iff_support_subset b Λ x).mp hx
      have hx_eq : (⟨x, hx⟩ : Ialg) =
          ∑ r : Fin k, (b.repr x (eIdx r).1 * (α (eIdx r).1)⁻¹) • f r := by
        apply Subtype.ext; rw [coe_sum_subalg]
        calc x = ∑ i ∈ support b x, b.repr x i • b i := (sum_support_smul_basis b x).symm
          _ = ∑ i ∈ Λ, b.repr x i • b i :=
              Finset.sum_subset hsupp fun i _ hni ↦ by
                rw [Finsupp.notMem_support_iff.mp hni, zero_smul]
          _ = ∑ u ∈ Λ.attach, b.repr x u.1 • b u.1 :=
              (Finset.sum_attach Λ fun i ↦ b.repr x i • b i).symm
          _ = ∑ r : Fin k, b.repr x (eIdx r).1 • b (eIdx r).1 :=
              (Equiv.sum_comp eIdx (fun u : Λ ↦ b.repr x u.1 • b u.1)).symm
          _ = ∑ r : Fin k, (b.repr x (eIdx r).1 * (α (eIdx r).1)⁻¹) •
                (α (eIdx r).1 • b (eIdx r).1) :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hα_ne _ (eIdx r).2), mul_one]
      rw [hx_eq]; exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    let c : Module.Basis (Fin k) K Ialg := Module.Basis.mk hf_li hf_span
    have hc_nat : IsNaturalBasis c := fun r s hrs ↦ by
      apply Subtype.ext; change ((c r * c s : Ialg) : A) = 0
      simp only [c, Module.Basis.mk_apply, f, MulMemClass.coe_mul, smul_mul_assoc, mul_smul_comm]
      rw [hb _ _ (fun h ↦ hrs (eIdx.injective (Subtype.ext h))), smul_zero, smul_zero]
    have hv_eq_sum : (⟨v, by
        rw [hv_sum]; exact Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)⟩ : Ialg) =
        ∑ s : Fin k, c s := by
      apply Subtype.ext; rw [coe_sum_subalg]
      calc v = ∑ i ∈ Λ, α i • b i := hv_sum
        _ = ∑ u ∈ Λ.attach, α u.1 • b u.1 := (Finset.sum_attach Λ fun i ↦ α i • b i).symm
        _ = ∑ s : Fin k, α (eIdx s).1 • b (eIdx s).1 :=
            (Equiv.sum_comp eIdx (fun u : Λ ↦ α u.1 • b u.1)).symm
        _ = ∑ s : Fin k, (c s : A) :=
            Finset.sum_congr rfl fun s _ ↦ by simp [c, Module.Basis.mk_apply, f]
    have hst_c : structureMatrix c = Matrix.of fun i _ : Fin k ↦ lam i := by
      ext r s
      have hcr_sq : c r * c r = lam r • ∑ t : Fin k, c t := by
        rw [← hv_eq_sum]; apply Subtype.ext
        change ((c r * c r : Ialg) : A) = lam r • v
        simp only [c, Module.Basis.mk_apply, f, MulMemClass.coe_mul, smul_mul_assoc, mul_smul_comm]
        rw [hμ _ (eIdx r).2, smul_smul, smul_smul]; dsimp only [lam]; rw [sq, mul_assoc]
      simp only [structureMatrix_apply, hcr_sq, map_smul, map_sum, c.repr_self,
        Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.single_apply, smul_eq_mul, Matrix.of_apply]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hts h)
      · intro hni; exact (hni (Finset.mem_univ _)).elim
    exact ⟨I, hI_basic, k, hk1, lam, hlam_ne, hlam_sum, ⟨hst_c ▸ equivOfMatrix c hc_nat⟩⟩
  · rintro ⟨I, hI, k, hk1, lam, _, _, ⟨e⟩⟩
    exact exists_finrank_one_ideal_of_basicIdeal b hb hI hk1 e

end Theorem44

section TransportBasicIdeal
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private theorem isSolvable_idealQuotient (hsolv : IsSolvable K A)
    {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) :
    IsSolvable K (IdealQuotient hI) := by
  rcases hsolv with ⟨m, hm⟩
  refine ⟨m, le_bot_iff.mp fun q hq ↦ ?_⟩
  let π : A →ₗ[K] IdealQuotient hI := (idealQuotientMk hI : A →ₗ[K] IdealQuotient hI)
  have hmap : ∀ k : ℕ,
      derivedSeries K (IdealQuotient hI) k ≤ (derivedSeries K A k).map π := fun k ↦ by
    induction k with
    | zero =>
      intro z _; obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI z
      exact Submodule.mem_map.mpr ⟨x, trivial, rfl⟩
    | succ k ih =>
      rw [derivedSeries_succ, derivedSeries_succ, mulSubmodule_le_iff]
      intro u hu v hv
      rcases Submodule.mem_map.mp (ih hu) with ⟨x, hx, rfl⟩
      rcases Submodule.mem_map.mp (ih hv) with ⟨y, hy, rfl⟩
      exact Submodule.mem_map.mpr
        ⟨x * y, mul_mem_mulSubmodule hx hy, map_mul (idealQuotientMk hI) x y⟩
  rcases Submodule.mem_map.mp (hmap m hq) with ⟨x, hx, rfl⟩
  have hx0 : x = 0 := (Submodule.mem_bot K).mp (hm ▸ hx)
  rw [hx0, map_zero]; exact (Submodule.mem_bot K).mpr rfl

private noncomputable def idealQuotientBotEquiv :
    IdealQuotient (isTwoSidedIdealSubmodule_bot K (A := A)) ≃ₙₐ[K] A where
  toFun := Quotient.lift id fun x y hxy ↦
    sub_eq_zero.mp ((Submodule.mem_bot K).mp
      ((Submodule.Quotient.eq (p := ⊥)).mp (Quotient.sound hxy)))
  invFun := idealQuotientMk (isTwoSidedIdealSubmodule_bot K)
  left_inv q := by obtain ⟨x, rfl⟩ := idealQuotientMk_surjective _ q; rfl
  right_inv _ := rfl
  map_mul' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective _ q₁
    obtain ⟨y, rfl⟩ := idealQuotientMk_surjective _ q₂; rfl
  map_add' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective _ q₁
    obtain ⟨y, rfl⟩ := idealQuotientMk_surjective _ q₂; rfl
  map_smul' r q := by obtain ⟨x, rfl⟩ := idealQuotientMk_surjective _ q; rfl

private theorem transport_basicIdeal_equiv {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B)
    {s : Set A} (c : Module.Basis s K A) (hc : IsNaturalBasis c)
    {J : Submodule K A} (hJ : IsBasicIdeal c J)
    {k : ℕ} {lam : Fin k → K}
    (eJ : idealSubalgebra ((isBasicIdeal_iff c J).mp hJ).1 ≃ₙₐ[K]
      OfMatrix (Matrix.of fun i _ : Fin k ↦ lam i)) :
    ∃ (s' : Set B) (c' : Module.Basis s' K B) (_hc' : IsNaturalBasis c')
      (J' : Submodule K B) (hJ' : IsBasicIdeal c' J'),
      Nonempty (idealSubalgebra ((isBasicIdeal_iff c' J').mp hJ').1 ≃ₙₐ[K]
        OfMatrix (Matrix.of fun i _ : Fin k ↦ lam i)) := by
  let f := (toLinearEquiv e).toLinearMap
  let e_s : s ≃ (e '' s : Set B) := Equiv.Set.image e s e.injective
  let c' : Module.Basis (e '' s : Set B) K B := (c.map (toLinearEquiv e)).reindex e_s
  have hc' : IsNaturalBasis c' := fun i j hij ↦ by
    simp only [c', Module.Basis.reindex_apply, Module.Basis.map_apply, toLinearEquiv_apply]
    rw [← map_mul e, hc _ _ (fun h ↦ hij (e_s.symm.injective h)), map_zero]
  let J' : Submodule K B := J.map f
  have hJ'_ideal : IsTwoSidedIdealSubmodule K J' :=
    isTwoSidedIdealSubmodule_map_equiv e ((isBasicIdeal_iff c J).mp hJ).1
  obtain ⟨S, hJS⟩ := ((isBasicIdeal_iff c J).mp hJ).2
  have hJ'_basic : IsBasicIdeal c' J' := by
    rw [isBasicIdeal_iff]; refine ⟨hJ'_ideal, e_s '' S, ?_⟩
    have himg : c' '' (e_s '' S) = f '' (c '' S) := by
      ext z; simp only [Set.mem_image, f]
      refine ⟨fun ⟨_, ⟨u, huS, rfl⟩, hzu⟩ ↦ ⟨c u, ⟨u, huS, rfl⟩, ?_⟩,
        fun ⟨_, ⟨u, huS, rfl⟩, hzu⟩ ↦ ⟨e_s u, ⟨u, huS, rfl⟩, ?_⟩⟩
      · have hc'u : c' (e_s u) = e (c u) := by
          simp only [c', Module.Basis.reindex_apply, Module.Basis.map_apply, toLinearEquiv_apply]
          rw [e_s.symm_apply_apply]
        rwa [hc'u] at hzu
      · have hc'u : c' (e_s u) = e (c u) := by
          simp only [c', Module.Basis.reindex_apply, Module.Basis.map_apply, toLinearEquiv_apply]
          rw [e_s.symm_apply_apply]
        rwa [hc'u]
    rw [show J' = J.map f from rfl, hJS, Submodule.map_span, himg]
  let eJJ' : idealSubalgebra ((isBasicIdeal_iff c J).mp hJ).1 ≃ₙₐ[K]
      idealSubalgebra ((isBasicIdeal_iff c' J').mp hJ'_basic).1 :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e y, Submodule.mem_map.mpr ⟨y, hy, rfl⟩⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, by
        rcases Submodule.mem_map.mp hz with ⟨y, hy, hyz⟩
        have hzy : e.symm z = y := by
          have h1 : e y = z := hyz
          rw [← h1]; exact e.symm_apply_apply y
        rwa [hzy]⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.symm_apply_apply y)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.apply_symm_apply z)
      map_mul' := fun ⟨y₁, _⟩ ⟨y₂, _⟩ ↦ Subtype.ext (map_mul e y₁ y₂)
      map_add' := fun ⟨y₁, _⟩ ⟨y₂, _⟩ ↦ Subtype.ext (map_add e y₁ y₂)
      map_smul' := fun r ⟨y, _⟩ ↦ Subtype.ext (map_smul e r y) }
  exact ⟨e '' s, c', hc', J', hJ'_basic, ⟨eJJ'.symm.trans eJ⟩⟩

end TransportBasicIdeal

section Theorem44Part2
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Theorem 4.4** (`\label{th:ssolv}`, `arXiv:2502.05619`, Section 4): a finite-dimensional
solvable evolution algebra `A` over any field `K` is supersolvable if and only if every quotient
by a proper two-sided ideal is degenerate or admits a basic ideal isomorphic to
$\mathcal{E}_k(\lambda_1, \dots, \lambda_k)$ for some `k ≥ 1` and
$\lambda_1, \dots, \lambda_k \in K$ with $\sum \lambda_j = 0$ and some $\lambda_j \neq 0$. -/
theorem isSupersolvable_solvable_evolutionAlgebra_iff [FiniteDimensional K A]
    (hEvo : IsEvolutionAlgebra K A) (hsolv : IsSolvable K A) :
    IsSupersolvable K A ↔
      ∀ (I : Submodule K A) (hI : IsTwoSidedIdealSubmodule K I),
        I ≠ ⊤ →
          ¬ IsNonDegenerate K (IdealQuotient hI) ∨
          ∃ (s : Set (IdealQuotient hI)) (c : Module.Basis s K (IdealQuotient hI))
            (_hc : IsNaturalBasis c)
            (J : Submodule K (IdealQuotient hI)) (hJ : IsBasicIdeal c J)
            (k : ℕ) (_hk : 1 ≤ k) (lam : Fin k → K),
            (∃ j : Fin k, lam j ≠ 0) ∧ (∑ j : Fin k, lam j = 0) ∧
            Nonempty (idealSubalgebra ((isBasicIdeal_iff c J).mp hJ).1 ≃ₙₐ[K]
              OfMatrix (Matrix.of fun i _ : Fin k ↦ lam i)) := by
  constructor
  · intro hsuper I hI hIne
    let Q := IdealQuotient hI
    have : FiniteDimensional K Q :=
      Module.Finite.of_surjective (idealQuotientMk hI : A →ₗ[K] Q) (idealQuotientMk_surjective hI)
    have hQ_evo : IsEvolutionAlgebra K Q := isEvolutionAlgebra_idealQuotient hEvo hI
    have hQ_solv : IsSolvable K Q := isSolvable_idealQuotient hsolv hI
    have hQ_super : IsSupersolvable K Q := isSupersolvable_idealQuotient hsuper hI
    have hQ_nontriv : Nontrivial Q := by
      have hex : ∃ x : A, x ∉ I := by
        by_contra h0; push Not at h0
        exact hIne (eq_top_iff.mpr fun x _ ↦ h0 x)
      rcases hex with ⟨x, hxI⟩
      exact ⟨⟨idealQuotientMk hI x, 0, fun h0 ↦ hxI ((idealQuotientMk_eq_zero_iff hI x).mp h0)⟩⟩
    by_cases hQ_nd : IsNonDegenerate K Q
    · right
      obtain ⟨s, c, hc⟩ := hQ_evo
      have hexJ₁ :
          ∃ J₁ : Submodule K Q, IsTwoSidedIdealSubmodule K J₁ ∧ Module.finrank K ↥J₁ = 1 := by
        rcases hQ_super with ⟨r, F, hF0, hFtop, hFstep, hFideal⟩
        rcases r with _ | m
        · exfalso
          have hsub : Subsingleton Q := ⟨fun x y ↦ by
            have hx : x ∈ F 0 := hFtop ▸ Submodule.mem_top
            have hy : y ∈ F 0 := hFtop ▸ Submodule.mem_top
            rw [hF0, Submodule.mem_bot] at hx hy; rw [hx, hy]⟩
          exact false_of_nontrivial_of_subsingleton Q
        · refine ⟨F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩,
            hFideal ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩, ?_⟩
          have h := (hFstep 0).2
          rw [show F (0 : Fin (m + 1)).castSucc = ⊥ from hF0, finrank_bot] at h
          exact h
      obtain ⟨J, hJ, k, hk1, lam, hlam_ne, hlam_sum, he⟩ :=
        (exists_finrank_one_ideal_iff c hc hQ_solv hQ_nd).mp hexJ₁
      exact ⟨s, c, hc, J, hJ, k, hk1, lam, hlam_ne, hlam_sum, he⟩
    · exact Or.inl hQ_nd
  · intro hcond
    induction hd : Module.finrank K A using Nat.strong_induction_on generalizing A with
    | ind d ih =>
      rcases d with _ | m
      · have hsub : Subsingleton A := Module.finrank_zero_iff.mp hd
        exact ⟨0, fun _ ↦ ⊥, rfl, Subsingleton.elim _ _, fun i ↦ Fin.elim0 i,
          fun _ ↦ isTwoSidedIdealSubmodule_bot K⟩
      · have : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K A)
        let e0 := idealQuotientBotEquiv (K := K) (A := A)
        have hexJ₁ :
            ∃ J₁ : Submodule K A, IsTwoSidedIdealSubmodule K J₁ ∧ Module.finrank K ↥J₁ = 1 := by
          rcases hcond ⊥ (isTwoSidedIdealSubmodule_bot K) bot_ne_top with hdeg |
            ⟨s, c, hc, J, hJ, k, hk1, lam, _, _, ⟨eJ⟩⟩
          · exact exists_finrank_one_ideal_of_not_isNonDegenerate hEvo
              (fun hnd ↦ hdeg ((isNonDegenerate_congr e0).mpr hnd))
          · let f := (toLinearEquiv e0).toLinearMap
            obtain ⟨JQ1, hJQ1, hJQ1_dim⟩ := exists_finrank_one_ideal_of_basicIdeal c hc hJ hk1 eJ
            refine ⟨JQ1.map f, isTwoSidedIdealSubmodule_map_equiv e0 hJQ1, ?_⟩
            rw [← LinearEquiv.finrank_eq
              (Submodule.equivMapOfInjective f (toLinearEquiv e0).injective JQ1)]
            exact hJQ1_dim
        obtain ⟨J₁, hJ₁, hJ₁_dim⟩ := hexJ₁
        let Q₁ := IdealQuotient hJ₁
        have : FiniteDimensional K Q₁ :=
          Module.Finite.of_surjective (idealQuotientMk hJ₁ : A →ₗ[K] Q₁)
            (idealQuotientMk_surjective hJ₁)
        have hQ₁_tot := Submodule.finrank_quotient_add_finrank J₁
        change Module.finrank K Q₁ + Module.finrank K ↥J₁ = Module.finrank K A at hQ₁_tot
        have hQ₁_super : IsSupersolvable K Q₁ := by
          refine ih (Module.finrank K Q₁) (by omega)
            (isEvolutionAlgebra_idealQuotient hEvo hJ₁) (isSolvable_idealQuotient hsolv hJ₁)
            (fun L hL hLne ↦ ?_) rfl
          let π₁ : A →ₗ[K] Q₁ := (idealQuotientMk hJ₁ : A →ₗ[K] Q₁)
          let L_A : Submodule K A := L.comap π₁
          have hLA_ideal : IsTwoSidedIdealSubmodule K L_A :=
            ⟨fun a x hx ↦ by
              change idealQuotientMk hJ₁ (a * x) ∈ L; rw [map_mul]; exact hL.1 _ _ hx,
             fun x hx a ↦ by
              change idealQuotientMk hJ₁ (x * a) ∈ L; rw [map_mul]; exact hL.2 _ hx _⟩
          have hLA_ne : L_A ≠ ⊤ := fun htop ↦ hLne (eq_top_iff.mpr fun q _ ↦ by
            obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ₁ q
            have hx : x ∈ L_A := htop ▸ trivial; exact hx)
          let eQL : IdealQuotient hLA_ideal ≃ₙₐ[K] IdealQuotient hL :=
            { toFun := Quotient.lift (fun x : A ↦ idealQuotientMk hL (idealQuotientMk hJ₁ x))
                fun x y hxy ↦ by
                  have hsub : x - y ∈ L_A :=
                    (Submodule.mem_comap).mp
                      ((Submodule.Quotient.eq (p := L_A)).mp (Quotient.sound hxy))
                  simp only [L_A, Submodule.mem_comap] at hsub
                  exact (idealQuotientMk_eq_iff hL _ _).mpr hsub
              invFun := Quotient.lift
                (Quotient.lift (fun x : A ↦ idealQuotientMk hLA_ideal x) fun x y hxy ↦ by
                  have hsub : x - y ∈ J₁ :=
                    (Submodule.Quotient.eq (p := J₁)).mp (Quotient.sound hxy)
                  refine (idealQuotientMk_eq_iff hLA_ideal x y).mpr ?_
                  change idealQuotientMk hJ₁ (x - y) ∈ L
                  rw [(idealQuotientMk_eq_zero_iff hJ₁ (x - y)).mpr hsub]; exact zero_mem L)
                fun q₁ q₂ hq ↦ by
                  obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ₁ q₁
                  obtain ⟨y, rfl⟩ := idealQuotientMk_surjective hJ₁ q₂
                  have hsub : idealQuotientMk hJ₁ x - idealQuotientMk hJ₁ y ∈ L :=
                    (Submodule.Quotient.eq (p := L)).mp (Quotient.sound hq)
                  rw [← map_sub (idealQuotientMk hJ₁)] at hsub
                  exact (idealQuotientMk_eq_iff hLA_ideal x y).mpr hsub
              left_inv := fun z ↦ by obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hLA_ideal z; rfl
              right_inv := fun z ↦ by
                obtain ⟨q, rfl⟩ := idealQuotientMk_surjective hL z
                obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hJ₁ q; rfl
              map_mul' := fun z₁ z₂ ↦ by
                obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hLA_ideal z₁
                obtain ⟨y, rfl⟩ := idealQuotientMk_surjective hLA_ideal z₂; rfl
              map_add' := fun z₁ z₂ ↦ by
                obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hLA_ideal z₁
                obtain ⟨y, rfl⟩ := idealQuotientMk_surjective hLA_ideal z₂; rfl
              map_smul' := fun r z ↦ by
                obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hLA_ideal z; rfl }
          rcases hcond L_A hLA_ideal hLA_ne with hdeg |
            ⟨s, c, hc, J, hJ, k, hk1, lam, hlam_ne, hlam_sum, ⟨eJ⟩⟩
          · exact Or.inl fun hndL ↦ hdeg ((isNonDegenerate_congr eQL).mpr hndL)
          · obtain ⟨s', c', hc', J', hJ', he'⟩ := transport_basicIdeal_equiv eQL c hc hJ eJ
            exact Or.inr ⟨s', c', hc', J', hJ', k, hk1, lam, hlam_ne, hlam_sum, he'⟩
        exact isSupersolvable_of_oneDim_ideal_quotient hJ₁ hJ₁_dim hQ₁_super

end Theorem44Part2

/-! ### 5. Counterexample showing the ideal in Theorem 4.4 must be basic (`Remark 4.5`) -/

section Remark45
variable (K : Type*) [Field K]

/-- Structure matrix for **Remark 4.5** (`arXiv:2502.05619`, Section 4):
`e₁² = e₁ + e₂`, `e₂² = e₃`, `e₃² = -e₁ - e₂ - e₃`. -/
def remark45Matrix : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => -1
    | _, _ => 0

/-- Structure matrix of the 2-dimensional evolution algebra $\mathcal{E}_2(1, -1)$ appearing as a
non-basic ideal in **Remark 4.5**. -/
def remark45IdealMatrix : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i _ : Fin 2 ↦ if i = 0 then 1 else -1

private theorem remark45_e0_sq :
    stdBasis (remark45Matrix K) 0 * stdBasis (remark45Matrix K) 0 =
      stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]
    simp only [ofMatrix_add_apply, stdBasis_apply]
    fin_cases j <;> simp [remark45Matrix]

private theorem remark45_e1_sq :
    stdBasis (remark45Matrix K) 1 * stdBasis (remark45Matrix K) 1 =
      stdBasis (remark45Matrix K) 2 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]
    simp only [stdBasis_apply]
    fin_cases j <;> simp [remark45Matrix]

private theorem remark45_e2_sq :
    stdBasis (remark45Matrix K) 2 * stdBasis (remark45Matrix K) 2 =
      -stdBasis (remark45Matrix K) 0 - stdBasis (remark45Matrix K) 1 -
        stdBasis (remark45Matrix K) 2 :=
  ofMatrix_ext fun j ↦ by
    rw [stdBasis_mul_self]
    simp only [ofMatrix_sub_apply, ofMatrix_neg_apply, stdBasis_apply]
    fin_cases j <;> simp [remark45Matrix]

private theorem remark45_e_sq (i : Fin 3) :
    stdBasis (remark45Matrix K) i * stdBasis (remark45Matrix K) i =
      match i.val with
      | 0 => stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1
      | 1 => stdBasis (remark45Matrix K) 2
      | _ => -stdBasis (remark45Matrix K) 0 - stdBasis (remark45Matrix K) 1 -
          stdBasis (remark45Matrix K) 2 := by
  fin_cases i
  · exact remark45_e0_sq K
  · exact remark45_e1_sq K
  · exact remark45_e2_sq K

private theorem remark45_f1_sq :
    (stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1) *
      (stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1) =
      (stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1) +
        stdBasis (remark45Matrix K) 2 := by
  have hb := isNaturalBasis_stdBasis (remark45Matrix K)
  rw [add_mul, mul_add, mul_add, hb 0 1 (by decide), hb 1 0 (by decide),
    remark45_e0_sq, remark45_e1_sq]; abel

private theorem remark45_f1_mul_f2 :
    (stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1) *
      stdBasis (remark45Matrix K) 2 = 0 := by
  have hb := isNaturalBasis_stdBasis (remark45Matrix K)
  rw [add_mul, hb 0 2 (by decide), hb 1 2 (by decide), add_zero]

private theorem remark45_f2_mul_f1 :
    stdBasis (remark45Matrix K) 2 *
      (stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1) = 0 := by
  rw [(isNaturalBasis_stdBasis (remark45Matrix K)).comm, remark45_f1_mul_f2]

private theorem remark45_f2_sq :
    stdBasis (remark45Matrix K) 2 * stdBasis (remark45Matrix K) 2 =
      -(stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1) -
        stdBasis (remark45Matrix K) 2 := by
  rw [remark45_e2_sq]; abel

/-- The 3-dimensional algebra of **Remark 4.5** has vanishing third derived power `E^{(3)} = ⊥`. -/
theorem derivedSeries_remark45Matrix_three :
    derivedSeries K (OfMatrix (remark45Matrix K)) 3 = ⊥ := by
  let E := OfMatrix (remark45Matrix K)
  let f1 : E := stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1
  let f2 : E := stdBasis (remark45Matrix K) 2
  have h1 : derivedSeries K E 1 ≤ Submodule.span K {f1, f2} := by
    rw [derivedSeries_one,
      squareSubmodule_eq_span_mul_self (stdBasis (remark45Matrix K)) (isNaturalBasis_stdBasis _),
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩; dsimp only; rw [remark45_e_sq]
    fin_cases i <;> dsimp only
    · exact Submodule.subset_span (by simp [f1])
    · exact Submodule.subset_span (by simp [f2])
    · have heq : -stdBasis (remark45Matrix K) 0 - stdBasis (remark45Matrix K) 1 -
          stdBasis (remark45Matrix K) 2 = -f1 - f2 := by simp [f1, f2]; abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp [f1])))
        (Submodule.subset_span (by simp [f2]))
  have h2 : derivedSeries K E 2 ≤ Submodule.span K {f1 + f2} := by
    rw [show derivedSeries K E 2 = derivedSeries K E (1 + 1) from rfl,
      derivedSeries_succ (R := K) (A := E) (m := 1), mulSubmodule_le_iff]
    intro x hx y hy
    rcases Submodule.mem_span_pair.mp (h1 hx) with ⟨a1, b1, rfl⟩
    rcases Submodule.mem_span_pair.mp (h1 hy) with ⟨a2, b2, rfl⟩
    have hmul : (a1 • f1 + b1 • f2) * (a2 • f1 + b2 • f2) =
        (a1 * a2 - b1 * b2) • (f1 + f2) := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        remark45_f1_sq K, remark45_f1_mul_f2 K, remark45_f2_mul_f1 K, remark45_f2_sq K]
      module
    rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [show derivedSeries K (OfMatrix (remark45Matrix K)) 3 =
      derivedSeries K (OfMatrix (remark45Matrix K)) (2 + 1) from rfl,
    derivedSeries_succ (R := K) (A := OfMatrix (remark45Matrix K)) (m := 2),
    eq_bot_iff, mulSubmodule_le_iff]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp (h2 hx) with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp (h2 hy) with ⟨b, rfl⟩
  have hsq0 : (f1 + f2) * (f1 + f2) = 0 := by
    have hdist : (f1 + f2) * (f1 + f2) = f1 * f1 + f1 * f2 + f2 * f1 + f2 * f2 := by
      rw [add_mul, mul_add, mul_add, mul_add]; abel
    dsimp only [f1, f2] at hdist
    rw [hdist, remark45_f1_sq K, remark45_f1_mul_f2 K, remark45_f2_mul_f1 K, remark45_f2_sq K]
    abel
  rw [smul_mul_assoc, mul_smul_comm, hsq0, smul_zero, smul_zero, Submodule.mem_bot]

/-- The 3-dimensional algebra of **Remark 4.5** is solvable over any field `K`. -/
theorem isSolvable_remark45Matrix :
    IsSolvable K (OfMatrix (remark45Matrix K)) :=
  ⟨3, derivedSeries_remark45Matrix_three K⟩

/-- The 2-dimensional submodule `I = span {e₁ + e₂, e₃}` in **Remark 4.5**. -/
noncomputable def remark45Ideal : Submodule K (OfMatrix (remark45Matrix K)) :=
  Submodule.span K {stdBasis (remark45Matrix K) 0 + stdBasis (remark45Matrix K) 1,
    stdBasis (remark45Matrix K) 2}

/-- `remark45Ideal K` is a two-sided ideal of `OfMatrix (remark45Matrix K)`. -/
theorem isTwoSidedIdealSubmodule_remark45Ideal :
    IsTwoSidedIdealSubmodule K (remark45Ideal K) := by
  let b := stdBasis (remark45Matrix K)
  have hb := isNaturalBasis_stdBasis (remark45Matrix K)
  rw [hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule, isRightIdealSubmodule_iff]
  intro x hx a; rw [hb.mul_eq_sum_support]
  rcases Submodule.mem_span_pair.mp hx with ⟨c1, c2, rfl⟩
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [remark45_e_sq]; fin_cases i <;> dsimp only
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · have heq : -b 0 - b 1 - b 2 = -(b 0 + b 1) - b 2 := by abel
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp [b])))
      (Submodule.subset_span (by simp [b]))

/-- `remark45Ideal K` is **not** a basic ideal relative to `stdBasis (remark45Matrix K)`. -/
theorem not_isBasicIdeal_remark45Ideal :
    ¬ IsBasicIdeal (stdBasis (remark45Matrix K)) (remark45Ideal K) := by
  rw [isBasicIdeal_iff]; rintro ⟨_, S, hS⟩
  let b := stdBasis (remark45Matrix K)
  have hf1_mem : b 0 + b 1 ∈ Submodule.span K (b '' S) :=
    hS ▸ Submodule.subset_span (by simp [b])
  have hsupp := (mem_span_image_iff_support_subset b S (b 0 + b 1)).mp hf1_mem
  have h0_supp : (0 : Fin 3) ∈ support b (b 0 + b 1) := by
    rw [mem_support_iff, map_add, b.repr_self, b.repr_self]; simp
  have h0S : (0 : Fin 3) ∈ S := hsupp (Finset.mem_coe.mpr h0_supp)
  have hb0_mem : b 0 ∈ remark45Ideal K := hS ▸ Submodule.subset_span ⟨0, h0S, rfl⟩
  rcases Submodule.mem_span_pair.mp hb0_mem with ⟨c1, c2, hc⟩
  have h0 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 0) hc
  have h1 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 1) hc
  simp only [ofMatrix_add_apply, ofMatrix_smul_apply, b, stdBasis_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  rw [h0] at h1; exact one_ne_zero h1

/-- `remark45Ideal K` is isomorphic as a non-unital `K`-algebra to $\mathcal{E}_2(1, -1)$
(`OfMatrix (remark45IdealMatrix K)`). -/
noncomputable def remark45IdealEquiv :
    idealSubalgebra (isTwoSidedIdealSubmodule_remark45Ideal K) ≃ₙₐ[K]
      OfMatrix (remark45IdealMatrix K) := by
  let Ialg := idealSubalgebra (isTwoSidedIdealSubmodule_remark45Ideal K)
  let b := stdBasis (remark45Matrix K)
  let f : Fin 2 → Ialg := ![⟨b 0 + b 1, Submodule.subset_span (by simp [b])⟩,
    ⟨b 2, Submodule.subset_span (by simp [b])⟩]
  have hf_li : LinearIndependent K f := by
    rw [linearIndependent_iff]; intro l hl
    have hval := congrArg Subtype.val hl
    have hcoe : ((l 0 • f 0 + l 1 • f 1 : Ialg) : OfMatrix (remark45Matrix K)) =
        l 0 • (f 0 : OfMatrix (remark45Matrix K)) +
          l 1 • (f 1 : OfMatrix (remark45Matrix K)) := rfl
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype l (fun i x ↦ x • f i) (fun _ ↦ zero_smul _ _),
      Fin.sum_univ_two, hcoe] at hval
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, ZeroMemClass.coe_zero] at hval
    ext i; fin_cases i
    · have h0 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 0) hval
      simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, stdBasis_apply]
        using h0
    · have h2 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 2) hval
      simpa [b, ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_zero_apply, stdBasis_apply]
        using h2
  have hf_span : ⊤ ≤ Submodule.span K (Set.range f) := by
    rintro ⟨x, hx⟩ _
    rcases Submodule.mem_span_pair.mp hx with ⟨c1, c2, rfl⟩
    have heq : (⟨c1 • (b 0 + b 1) + c2 • b 2, hx⟩ : Ialg) = c1 • f 0 + c2 • f 1 := by
      apply Subtype.ext; simp [f]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let c : Module.Basis (Fin 2) K Ialg := Module.Basis.mk hf_li hf_span
  have hc_nat : IsNaturalBasis c := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    · apply Subtype.ext
      simp only [c, Module.Basis.mk_apply, f, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, ZeroMemClass.coe_zero]
      exact remark45_f1_mul_f2 K
    · apply Subtype.ext
      simp only [c, Module.Basis.mk_apply, f, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, ZeroMemClass.coe_zero]
      exact remark45_f2_mul_f1 K
  have h00 : c 0 * c 0 = c 0 + c 1 := by
    apply Subtype.ext
    simp only [c, Module.Basis.mk_apply, f, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact remark45_f1_sq K
  have h11 : c 1 * c 1 = -c 0 - c 1 := by
    apply Subtype.ext
    simp only [c, Module.Basis.mk_apply, f, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact remark45_f2_sq K
  have hst : structureMatrix c = remark45IdealMatrix K := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [structureMatrix_apply, h00, h11, c.repr_self, remark45IdealMatrix]
  exact hst ▸ equivOfMatrix c hc_nat

/-- `OfMatrix (remark45Matrix K)` admits no 1-dimensional two-sided ideal over any field `K`. -/
theorem not_exists_finrank_one_ideal_remark45Matrix :
    ¬ ∃ J : Submodule K (OfMatrix (remark45Matrix K)),
      IsTwoSidedIdealSubmodule K J ∧ Module.finrank K ↥J = 1 := by
  have : FiniteDimensional K (OfMatrix (remark45Matrix K)) :=
    Module.Finite.equiv (ofMatrixEquiv _).symm
  rintro ⟨J, hJ_ideal, hJ_dim⟩
  have hJ_ne : J ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hJ_dim; omega
  obtain ⟨v, hvJ, hv0⟩ : ∃ v ∈ J, v ≠ 0 := by
    by_contra h0; push Not at h0
    exact hJ_ne (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr (h0 x hx))
  have hJ_span : Submodule.span K {v} = J :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvJ))
      (by rw [finrank_span_singleton hv0, hJ_dim])
  let b := stdBasis (remark45Matrix K)
  have hb := isNaturalBasis_stdBasis (remark45Matrix K)
  have hm0 : v * b 0 ∈ Submodule.span K {v} := hJ_span ▸ hJ_ideal.2 v hvJ (b 0)
  have hm1 : v * b 1 ∈ Submodule.span K {v} := hJ_span ▸ hJ_ideal.2 v hvJ (b 1)
  have hm2 : v * b 2 ∈ Submodule.span K {v} := hJ_span ▸ hJ_ideal.2 v hvJ (b 2)
  rcases Submodule.mem_span_singleton.mp hm0 with ⟨r0, hr0⟩
  rcases Submodule.mem_span_singleton.mp hm1 with ⟨r1, hr1⟩
  rcases Submodule.mem_span_singleton.mp hm2 with ⟨r2, hr2⟩
  rw [hb.mul_basis_eq_smul_mul_self v 0, remark45_e0_sq K] at hr0
  rw [hb.mul_basis_eq_smul_mul_self v 1, remark45_e1_sq K] at hr1
  rw [hb.mul_basis_eq_smul_mul_self v 2, remark45_e2_sq K] at hr2
  have hv_exp : v = ∑ j : Fin 3, v j • b j := ofMatrix_ext fun r ↦ by
    rw [ofMatrix_sum_apply, Fin.sum_univ_three]
    fin_cases r <;> simp [ofMatrix_smul_apply, b, stdBasis_apply]
  have hb_repr : ∀ i : Fin 3, b.repr v i = v i := fun i ↦ by
    conv_lhs => rw [hv_exp, map_sum]
    rw [Fin.sum_univ_three]; fin_cases i <;> simp [b.repr_self]
  rw [hb_repr] at hr0 hr1 hr2
  have h00 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 0) hr0
  have h01 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 1) hr0
  have h02 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 2) hr0
  have h12 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 2) hr1
  have h20 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 0) hr2
  have h22 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 2) hr2
  simp only [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_sub_apply, ofMatrix_neg_apply,
    stdBasis_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
    at h00 h01 h02 h12 h20 h22
  have hv2 : v 2 = 0 := by
    by_contra hv2_ne
    have hr2_eq : r2 = -1 := by
      have hmul : (r2 + 1) * v 2 = 0 := by linear_combination h22
      exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hmul).resolve_right hv2_ne)
    rw [hr2_eq] at h20
    have hv0_eq : v 0 = v 2 := by linear_combination -h20
    rw [hv0_eq] at h00
    have hr0_eq : r0 = 1 := by
      have hmul : (r0 - 1) * v 2 = 0 := by linear_combination h00
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv2_ne)
    rw [hr0_eq, one_mul] at h02
    exact hv2_ne h02
  have hv1 : v 1 = 0 := by rw [hv2, mul_zero] at h12; exact h12.symm
  have hv0' : v 0 = 0 := by rw [hv1, mul_zero] at h01; exact h01.symm
  exact hv0 (ofMatrix_ext fun i ↦ by fin_cases i <;> assumption)

/-- Consequently, `OfMatrix (remark45Matrix K)` is **not** supersolvable over any field `K`
(**Remark 4.5**). -/
theorem not_isSupersolvable_remark45Matrix :
    ¬ IsSupersolvable K (OfMatrix (remark45Matrix K)) := by
  rintro ⟨r, I, h0, htop, hstep, hideal⟩
  rcases r with _ | m
  · have hsub : Subsingleton (OfMatrix (remark45Matrix K)) := ⟨fun x y ↦ by
      have hx : x ∈ I 0 := htop ▸ Submodule.mem_top
      have hy : y ∈ I 0 := htop ▸ Submodule.mem_top
      rw [h0, Submodule.mem_bot] at hx hy; rw [hx, hy]⟩
    have h01 := congrArg (fun x : OfMatrix (remark45Matrix K) ↦ x 0)
      (Subsingleton.elim (stdBasis (remark45Matrix K) 0) 0)
    simp [stdBasis_apply, ofMatrix_zero_apply] at h01
  · refine not_exists_finrank_one_ideal_remark45Matrix K
      ⟨I ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩,
        hideal ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩, ?_⟩
    have h := (hstep 0).2
    rw [show I (0 : Fin (m + 1)).castSucc = ⊥ from h0, finrank_bot] at h
    exact h

end Remark45

end
end Papers.arxiv_2502_05619
