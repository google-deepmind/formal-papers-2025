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
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Compact.Finite
import Papers.arxiv_2501_01136.GroupRepSchur

/-!
# Unitary Representations and Maschke's Theorem

Formalizes the unitary-representation characterization and Maschke's theorem from Appendix IV
(`Group Representation Theory`, `files/Appendix.tex:175-182, 218-224`) of Nikolaos Bousias,
Stefanos Pertigkiozoglou, Kostas Daniilidis, and George Pappas, *Symmetries-enhanced Multi-Agent
Reinforcement Learning*, `arXiv:2501.01136v2`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Unitary representations via Hermitian inner-product preservation (`files/Appendix.tex:175-182`).
- Maschke's complement lemma, categorical complete reducibility over `ℂ`, Burnside's
  dimension-square identity over simple isomorphism classes, unitary orthogonal irreducible
  decomposition, and the `S₃` dimension-square counterexample (`files/Appendix.tex:218-224`).

## Main declarations

* `Papers.arxiv_2501_01136.isUnitary_iff_hermitian_preserved`.
* `Papers.arxiv_2501_01136.isUnit_card_iff_not_ringChar_dvd`,
  `Papers.arxiv_2501_01136.maschke_exists_compl_subrepresentation`,
  `Papers.arxiv_2501_01136.maschke_fdRep_biproduct_simples`,
  `Papers.arxiv_2501_01136.maschke_sum_finrank_sq_simpleFDRepClasses`,
  `Papers.arxiv_2501_01136.maschke_unitary_orthogonal_irreducible_decomposition`,
  `Papers.arxiv_2501_01136.maschke_sum_dim_sq_counterexample_perm3`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`, `files/Appendix.tex:175-182, 218-224`:
* `files/Appendix.tex:175-182`: `isUnitary_iff_hermitian_preserved`.
* `files/Appendix.tex:218-224` (Maschke complement lemma and Theorem `Maschke`):
  `isUnit_card_iff_not_ringChar_dvd`, `maschke_exists_compl_subrepresentation`,
  `maschke_fdRep_biproduct_simples`, `maschke_sum_finrank_sq_simpleFDRepClasses`,
  `maschke_unitary_orthogonal_irreducible_decomposition`,
  `maschke_sum_dim_sq_counterexample_perm3`.

## Formalization notes

* `files/Appendix.tex:223`: Maschke's Theorem writes $|G| = \sum_i \dim(V_i)^2$ over the summands
  $V = \bigoplus_i V_i$ of a representation; `maschke_sum_dim_sq_counterexample_perm3` shows this
  fails both for general $V$ and when summing over the summands of $\mathbb{C}[S_3]$ with
  multiplicity, whereas summing over distinct simple isomorphism classes gives $|G|$
  (`maschke_sum_finrank_sq_simpleFDRepClasses`).
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_01136

/-! ### Unitary Representations -/

/-- Unitarity is equivalent to preservation of the first-slot-linear Hermitian form. -/
theorem isUnitary_iff_hermitian_preserved {G V : Type*} [Monoid G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : ContRepresentation ℂ G V) :
    π.IsUnitary ↔ ∀ (g : G) (v w : V), ⟪π g w, π g v⟫_ℂ = ⟪w, v⟫_ℂ :=
  ⟨fun h g v w ↦ h.inner_map_map g w v, fun h ↦
    (ContRepresentation.isUnitary_iff_norm_map π).mpr fun g ↦
      (LinearMap.norm_map_iff_inner_map_map (π g).toLinearMap).mpr fun x y ↦ h g y x⟩

/-! ### Maschke's Complement Lemma, Maschke's Theorem & `S₃` Counterexample -/

/-- Over any field `k`, the group order `|G|` casts to a unit in `k` iff `ringChar k` does not
divide `|G|`. -/
theorem isUnit_card_iff_not_ringChar_dvd (k G : Type*) [Field k] [Fintype G] :
    IsUnit (Fintype.card G : k) ↔ ¬ ringChar k ∣ Fintype.card G := by
  rw [isUnit_iff_ne_zero, Ne, ringChar.spec]

/-- **Maschke's Complement Lemma**: if `G` is a finite group whose order is not divisible by
`ringChar k`, then every subrepresentation `W` of `ρ` admits a complementary subrepresentation
`U` decomposing `V = W ⊕ U`. -/
theorem maschke_exists_compl_subrepresentation {k G V : Type*} [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] (hchar : ¬ ringChar k ∣ Fintype.card G)
    {ρ : Representation k G V} (W : Subrepresentation ρ) :
    ∃ U : Subrepresentation ρ, IsCompl W.toSubmodule U.toSubmodule ∧
      Nonempty (ρ.Equiv (W.toRepresentation.prod U.toRepresentation)) := by
  have hunit : IsUnit (Nat.card G : k) := by
    rw [← Fintype.card_eq_nat_card, isUnit_card_iff_not_ringChar_dvd]; exact hchar
  let _ : Invertible (Nat.card G : k) := hunit.invertible
  obtain ⟨q, hq⟩ := MonoidAlgebra.Submodule.exists_isCompl W.asSubmodule
  let oIso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let U : Subrepresentation ρ := oIso.symm q
  have hWU : IsCompl (oIso W) (oIso U) := by rw [oIso.apply_symm_apply]; exact hq
  have hcompl : IsCompl W U := by
    simpa only [OrderIso.symm_apply_apply] using oIso.symm.isCompl hWU
  exact ⟨U, Subrepresentation.isCompl_toSubmodule.mpr hcompl,
    ⟨Subrepresentation.equivProdOfIsCompl hcompl⟩⟩

/-- **Maschke's Theorem (complete reducibility over `ℂ`)**: every finite-dimensional complex
representation of a finite group is isomorphic to a finite biproduct of simple representations
whose dimensions sum to `dim V`. -/
theorem maschke_fdRep_biproduct_simples {G : Type*} [Group G] [Finite G] (V : FDRep ℂ G) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → FDRep ℂ G) (_ : ∀ i, Simple (f i))
      (_ : Limits.HasBiproduct f),
      Nonempty (V ≅ ⨁ f) ∧ ∑ i, Module.finrank ℂ (f i) = Module.finrank ℂ V := by
  obtain ⟨ι, hfin, f, hS, hB, ⟨e⟩⟩ := FDRep.exists_biproduct_simples V
  let _ := hfin; let _ := hB
  let toPi : (⨁ f : FDRep ℂ G) →ₗ[ℂ] ∀ i, f i :=
    LinearMap.pi fun i ↦ (Limits.biproduct.π f i).hom.hom.hom
  let fromPi : (∀ i, f i) →ₗ[ℂ] (⨁ f : FDRep ℂ G) :=
    ∑ i, (Limits.biproduct.ι f i).hom.hom.hom ∘ₗ LinearMap.proj i
  have h1 : fromPi ∘ₗ toPi = LinearMap.id := by
    classical
    refine LinearMap.ext fun x ↦ ?_
    have hsum : ∀ (s : Finset ι) (g : ι → (⨁ f ⟶ ⨁ f)),
        (∑ i ∈ s, g i).hom.hom.hom x = ∑ i ∈ s, (g i).hom.hom.hom x := by
      intro s g
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg _ ih
    have htot := congrArg (fun t : ⨁ f ⟶ ⨁ f ↦ t.hom.hom.hom x) (Limits.biproduct.total (f := f))
    rw [hsum] at htot
    simp only [fromPi, toPi, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
      LinearMap.proj_apply, LinearMap.id_apply]
    exact htot
  have h2 : toPi ∘ₗ fromPi = LinearMap.id := by
    classical
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simp only [toPi, fromPi, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, map_sum, LinearMap.id_apply]
    rw [Finset.sum_eq_single i]
    · change ((Limits.biproduct.ι f i ≫ Limits.biproduct.π f i).hom.hom.hom) (x i) = x i
      rw [Limits.biproduct.ι_π_self]; rfl
    · intro j _ hji
      change ((Limits.biproduct.ι f j ≫ Limits.biproduct.π f i).hom.hom.hom) (x j) = 0
      rw [Limits.biproduct.ι_π_ne _ hji]; rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨ι, hfin, f, hS, hB, ⟨e⟩, ?_⟩
  rw [(FDRep.isoToLinearEquiv e).finrank_eq,
    (LinearEquiv.ofLinearMap toPi fromPi h2 h1).finrank_eq, Module.finrank_pi_fintype]

/-- **Maschke's Theorem (Burnside dimension-square formula)**: for any finite group `G`, the sum
of the squared dimensions over the distinct isomorphism classes of irreducible complex
representations equals `|G|`. -/
theorem maschke_sum_finrank_sq_simpleFDRepClasses (G : Type*) [Group G] [Finite G]
    [Fintype (TauCeti.SimpleFDRepClasses ℂ G)] :
    ∑ c : TauCeti.SimpleFDRepClasses ℂ G, c.finrank ^ 2 = Nat.card G :=
  TauCeti.sum_finrank_sq_simpleFDRepClasses (k := ℂ) (G := G)

/-- **Maschke's Theorem (unitary complete reducibility)**: every finite-dimensional unitary
continuous representation of a group (in particular, of any compact group) decomposes as an
orthogonal internal direct sum of finitely many unitary irreducible subrepresentations whose
dimensions sum to `dim H`. -/
theorem maschke_unitary_orthogonal_irreducible_decomposition {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {π : ContRepresentation ℂ G H} (hunit : π.IsUnitary) :
    ∃ (n : ℕ) (U : Fin n → Subrepresentation π.toRepresentation),
      (∀ i, (U i).toRepresentation.IsIrreducible) ∧
      (∀ i, (π.subrepresentation (U i).toSubmodule
        (fun g _ hv ↦ (U i).apply_mem_toSubmodule g hv)).IsUnitary) ∧
      OrthogonalFamily ℂ (fun i ↦ (U i).toSubmodule) (fun i ↦ ((U i).toSubmodule).subtypeₗᵢ) ∧
      DirectSum.IsInternal (fun i ↦ (U i).toSubmodule) ∧
      Module.finrank ℂ H = ∑ i, Module.finrank ℂ (U i).toSubmodule := by
  obtain ⟨n, U, hirr, horth, hint, hdim⟩ := hunit.exists_orthogonal_irreducible_decomposition
  exact ⟨n, U, hirr, fun i ↦ hunit.subrepresentation _, horth, hint, hdim⟩

/-- `S₃` counterexample clarifying the dimension-square identity in Maschke's Theorem:
(1) for the 1D trivial representation of `Equiv.Perm (Fin 3)`, `dim(V)^2 = 1 ≠ 6 = |S₃|`; and
(2) even for the regular representation `ℂ[S₃]`, any internal direct-sum decomposition into
irreducible subrepresentations (counting summands with multiplicity) satisfies
`∑_i dim(U_i)^2 ≠ |S₃|`, whereas summing over distinct isomorphism classes gives `|S₃| = 6`. -/
theorem maschke_sum_dim_sq_counterexample_perm3 :
    let G := Equiv.Perm (Fin 3)
    let V₀ : FDRep ℂ G := 𝟙_ (FDRep ℂ G)
    Simple V₀ ∧
      Module.finrank ℂ V₀ ^ 2 ≠ Nat.card G ∧
      ∀ (n : ℕ) (U : Fin n → Subrepresentation (Representation.leftRegular ℂ G)),
        (∀ i, (U i).toRepresentation.IsIrreducible) →
        DirectSum.IsInternal (fun i ↦ (U i).toSubmodule) →
        ∑ i, Module.finrank ℂ (U i).toSubmodule ^ 2 ≠ Nat.card G := by
  intro G V₀
  have hcard : Nat.card G = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  refine ⟨inferInstance, ?_, ?_⟩
  · have hdim0 : Module.finrank ℂ V₀ = 1 := Module.finrank_self ℂ
    rw [hdim0, hcard]; decide
  · intro n U hirr hint hsq
    have hsum : ∑ i, Module.finrank ℂ (U i).toSubmodule = 6 := by
      have hreg : Module.finrank ℂ (MonoidAlgebra ℂ G) = 6 := by
        rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Fintype.card_perm,
          Fintype.card_fin]; decide
      exact hreg ▸ (TauCeti.finrank_eq_sum_finrank_of_isInternal hint).symm
    have hcard' : ∑ i, Module.finrank ℂ (U i).toSubmodule ^ 2 =
        ∑ i, Module.finrank ℂ (U i).toSubmodule := by omega
    have hd1 : ∀ i, Module.finrank ℂ (U i).toSubmodule = 1 := fun i ↦ by
      have hpos : 0 < Module.finrank ℂ (U i).toSubmodule := (hirr i).finrank_pos
      have hle : ∀ j, Module.finrank ℂ (U j).toSubmodule ≤
          Module.finrank ℂ (U j).toSubmodule ^ 2 := fun j ↦ Nat.le_self_pow two_ne_zero _
      have heq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hcard'.symm
        i (Finset.mem_univ i)
      nlinarith [heq]
    have hcomm_sub : ∀ (i : Fin n) (g h : G) (u : (U i).toSubmodule),
        (U i).toRepresentation g ((U i).toRepresentation h u) =
          (U i).toRepresentation h ((U i).toRepresentation g u) := fun i g h u ↦ by
      let b := Module.finBasisOfFinrankEq ℂ (U i).toSubmodule (hd1 i)
      have hscalar : ∀ (r : G), ∃ c : ℂ, ∀ x : (U i).toSubmodule,
          (U i).toRepresentation r x = c • x := fun r ↦ by
        let c : ℂ := b.repr ((U i).toRepresentation r (b 0)) 0
        refine ⟨c, fun x ↦ ?_⟩
        have hx : x = b.repr x 0 • b 0 := by simpa [Finset.univ_unique] using (b.sum_repr x).symm
        have hrb : (U i).toRepresentation r (b 0) = c • b 0 := by
          simpa [c, Finset.univ_unique] using (b.sum_repr ((U i).toRepresentation r (b 0))).symm
        calc (U i).toRepresentation r x = (U i).toRepresentation r (b.repr x 0 • b 0) :=
              congrArg _ hx
          _ = b.repr x 0 • (c • b 0) := by rw [map_smul, hrb]
          _ = c • x := by rw [smul_smul, mul_comm, ← smul_smul, ← hx]
      obtain ⟨cg, hcg⟩ := hscalar g; obtain ⟨ch, hch⟩ := hscalar h
      rw [hch, hcg, hcg, hch, smul_smul, smul_smul, mul_comm]
    have hcomm_all : ∀ (g h : G) (x : MonoidAlgebra ℂ G),
        Representation.leftRegular ℂ G g (Representation.leftRegular ℂ G h x) =
          Representation.leftRegular ℂ G h (Representation.leftRegular ℂ G g x) := by
      intro g h x
      have hx : x ∈ ⨆ i, (U i).toSubmodule := by rw [hint.submodule_iSup_eq_top]; trivial
      refine Submodule.iSup_induction (fun i ↦ (U i).toSubmodule)
        (motive := fun z ↦ Representation.leftRegular ℂ G g
          (Representation.leftRegular ℂ G h z) =
            Representation.leftRegular ℂ G h (Representation.leftRegular ℂ G g z))
        hx (fun i z hz ↦ congrArg Subtype.val (hcomm_sub i g h ⟨z, hz⟩))
        (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    obtain ⟨g, h, hgh⟩ := exists_noncomm_group_pair
    have heval := hcomm_all g h (MonoidAlgebra.single 1 1)
    simp only [Representation.ofMulAction_single, smul_eq_mul, mul_one] at heval
    exact hgh (MonoidAlgebra.single_left_injective one_ne_zero heval)

end Papers.arxiv_2501_01136
