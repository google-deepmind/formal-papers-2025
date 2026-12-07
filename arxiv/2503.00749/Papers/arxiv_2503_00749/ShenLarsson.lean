module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Santanu Tantubay,
   "Representations of Hamiltonian Lie algebras", arXiv:2503.00749,
   https://arxiv.org/abs/2503.00749, DOI: https://doi.org/10.1016/j.jalgebra.2026.03.026.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00749.Defs

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Shen–Larsson Functor, Shift Equivalence, Weight Slices, and Jet Module Instances

This module formalizes Sections 2.3 and 2.4 of Vyacheslav Futorny and Santanu Tantubay,
*Representations of Hamiltonian Lie algebras* (`arXiv:2503.00749v3`,
`Type_H.tex`), together with the weight-slice decomposition of
submodules of `ShenLarsson n α β V` used throughout Sections 3 and 4, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_00749.shenLarssonRep`,
  `Papers.arxiv_2503_00749.instLieRingModuleShenLarsson`,
  `Papers.arxiv_2503_00749.instLieModuleShenLarsson`,
  `Papers.arxiv_2503_00749.lie_hamGen_tmulMonomial`,
  `Papers.arxiv_2503_00749.lie_degGen_tmulMonomial`: `HamiltonianLie n`-module action on
  `ShenLarsson n α β V`.
* `Papers.arxiv_2503_00749.shenLarssonMap`, `Papers.arxiv_2503_00749.shenLarssonEquivOfEquiv`,
  `Papers.arxiv_2503_00749.shenLarssonShiftEquiv`: functoriality of `F^{α, β}` and Remark
  `\label{Rmk1}` (`F^{α, β}(V) ≃ F^{α + γ, β + γ}(V)`).
* `Papers.arxiv_2503_00749.weightSlice`,
  `Papers.arxiv_2503_00749.coord_mem_weightSlice_of_mem`,
  `Papers.arxiv_2503_00749.eq_top_of_forall_weightSlice_eq_top`,
  `Papers.arxiv_2503_00749.exists_ne_zero_weightSlice_of_ne_bot`: weight-slice decomposition of
  `HamiltonianLie n`-submodules of `ShenLarsson n α β V`.
* `Papers.arxiv_2503_00749.instIsGeneralizedJetModuleShenLarsson`,
  `Papers.arxiv_2503_00749.instIsJetModuleShenLarsson`: Section 2.4 jet module instances.

## Source correspondence

In `Type_H.tex` (`arXiv:2503.00749v3`):
* Section 2.3 (lines 122–135): `shenLarssonRep`, `lie_hamGen_tmulMonomial`,
  `lie_degGen_tmulMonomial`, `shenLarssonMap`, `shenLarssonEquivOfEquiv`, and Remark `\label{Rmk1}`
  (`shenLarssonShiftEquiv`).
* Section 2.4 (lines 145–153): `instIsGeneralizedJetModuleShenLarsson`,
  `instIsJetModuleShenLarsson`.
* Section 3 (line 235): `weightSlice`, `coord_mem_weightSlice_of_mem`,
  `eq_top_of_forall_weightSlice_eq_top`, `exists_ne_zero_weightSlice_of_ne_bot`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_00749

open Matrix TensorProduct

section ShenLarssonAction

variable {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

private noncomputable def degOpTensor (i : Fin n ⊕ Fin n) :
    (V ⊗[ℂ] LaurentRing n) →ₗ[ℂ] (V ⊗[ℂ] LaurentRing n) :=
  TensorProduct.lift
    { toFun := fun v ↦ (laurentMonomialBasis n).constr ℂ fun s ↦
        ((s i : ℂ) + β i) • (v ⊗ₜ[ℂ] laurentMonomial n s)
      map_add' := fun v₁ v₂ ↦ by
        apply (laurentMonomialBasis n).ext
        intro s
        simp only [LinearMap.add_apply, Module.Basis.constr_basis, add_tmul, smul_add]
      map_smul' := fun c v ↦ by
        apply (laurentMonomialBasis n).ext
        intro s
        simp only [LinearMap.smul_apply, RingHom.id_apply, Module.Basis.constr_basis, smul_tmul',
          smul_comm c] }

private noncomputable def degOp (i : Fin n ⊕ Fin n) :
    Module.End ℂ (ShenLarsson n α β V) :=
  (shenLarssonEquiv.symm.toLinearMap.comp (degOpTensor (n := n) (β := β) i)).comp
    shenLarssonEquiv.toLinearMap

private lemma degOp_tmulMonomial (i : Fin n ⊕ Fin n) (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    degOp (n := n) (α := α) (β := β) i (tmulMonomial v s) =
      ((s i : ℂ) + β i) • tmulMonomial v s := by
  apply ShenLarsson.ext
  simp only [degOp, LinearMap.comp_apply, LinearEquiv.coe_coe, shenLarssonEquiv_apply,
    toTensor_tmulMonomial, shenLarssonEquiv_symm_apply]
  rw [degOpTensor, TensorProduct.lift.tmul, ← laurentMonomialBasis_apply]
  exact ((Module.Basis.constr_basis (laurentMonomialBasis n) ℂ _ s).trans
    (by rw [ShenLarsson.toTensor_smul, toTensor_tmulMonomial]))

private lemma comm_degOp_degOp (i j : Fin n ⊕ Fin n) :
    degOp (n := n) (α := α) (β := β) (V := V) i * degOp j - degOp j * degOp i = 0 := by
  apply shenLarsson_linearMap_ext
  intro v s
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, degOp_tmulMonomial,
    map_smul, smul_smul, ← sub_smul]
  have h : ((s j : ℂ) + β j) * ((s i : ℂ) + β i) - ((s i : ℂ) + β i) * ((s j : ℂ) + β j) = 0 := by
    ring
  rw [h, zero_smul]

section LieModuleStructure

attribute [local instance 100] LieRing.ofAssociativeRing

variable [LieRingModule (LieAlgebra.Symplectic.sp (Fin n) ℂ) V]
variable [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) V]

private noncomputable def hamOpTensor (r : Fin n ⊕ Fin n → ℤ) :
    (V ⊗[ℂ] LaurentRing n) →ₗ[ℂ] (V ⊗[ℂ] LaurentRing n) :=
  TensorProduct.lift
    { toFun := fun v ↦ (laurentMonomialBasis n).constr ℂ fun s ↦
        (((intToComplex (sympBar r) ⬝ᵥ (intToComplex s + α)) • v) +
          ⁅spRankOne n (intToComplex r), v⁆) ⊗ₜ[ℂ] laurentMonomial n (r + s)
      map_add' := fun v₁ v₂ ↦ by
        apply (laurentMonomialBasis n).ext
        intro s
        simp only [LinearMap.add_apply, Module.Basis.constr_basis, smul_add, lie_add, add_tmul]
        abel
      map_smul' := fun c v ↦ by
        apply (laurentMonomialBasis n).ext
        intro s
        simp only [LinearMap.smul_apply, RingHom.id_apply, Module.Basis.constr_basis, lie_smul]
        rw [smul_comm (intToComplex (sympBar r) ⬝ᵥ (intToComplex s + α)) c v, ← smul_add,
          smul_tmul'] }

private noncomputable def hamOp (r : Fin n ⊕ Fin n → ℤ) :
    Module.End ℂ (ShenLarsson n α β V) :=
  (shenLarssonEquiv.symm.toLinearMap.comp (hamOpTensor (n := n) (α := α) r)).comp
    shenLarssonEquiv.toLinearMap

private lemma hamOp_tmulMonomial (r : Fin n ⊕ Fin n → ℤ) (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    hamOp (n := n) (α := α) (β := β) r (tmulMonomial v s) =
      tmulMonomial (((intToComplex (sympBar r) ⬝ᵥ (intToComplex s + α)) • v) +
        ⁅spRankOne n (intToComplex r), v⁆) (r + s) := by
  apply ShenLarsson.ext
  simp only [hamOp, LinearMap.comp_apply, LinearEquiv.coe_coe, shenLarssonEquiv_apply,
    toTensor_tmulMonomial, shenLarssonEquiv_symm_apply]
  rw [hamOpTensor, TensorProduct.lift.tmul, ← laurentMonomialBasis_apply]
  exact Module.Basis.constr_basis (laurentMonomialBasis n) ℂ _ s

private lemma hamOp_zero : hamOp (n := n) (α := α) (β := β) (V := V) 0 = 0 := by
  apply shenLarsson_linearMap_ext
  intro v s
  rw [hamOp_tmulMonomial]
  simp

private lemma comm_hamOp_hamOp (r s : Fin n ⊕ Fin n → ℤ) :
    hamOp (n := n) (α := α) (β := β) (V := V) r * hamOp s - hamOp s * hamOp r =
      ((sympBar r ⬝ᵥ s : ℤ) : ℂ) • hamOp (r + s) := by
  apply shenLarsson_linearMap_ext
  intro v u
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hamOp_tmulMonomial,
    tmulMonomial_add, tmulMonomial_smul, map_add, map_smul]
  have h1 : r + (s + u) = r + s + u := (add_assoc r s u).symm
  have h2 : s + (r + u) = r + s + u := by abel
  rw [h1, h2]
  simp only [← tmulMonomial_smul, ← tmulMonomial_add, ← tmulMonomial_sub]
  congr 1
  set cr : ℂ := intToComplex (sympBar r) ⬝ᵥ (intToComplex u + α)
  set cs : ℂ := intToComplex (sympBar s) ⬝ᵥ (intToComplex u + α)
  set crs : ℂ := ((sympBar r ⬝ᵥ s : ℤ) : ℂ)
  have hsr : ((sympBar s ⬝ᵥ r : ℤ) : ℂ) = -crs := by
    rw [dotProduct_sympBar_skew s r, Int.cast_neg]
  have hr_shift : intToComplex (sympBar r) ⬝ᵥ (intToComplex (s + u) + α) = crs + cr := by
    rw [intToComplex_add, add_assoc, dotProduct_add, intToComplex_dotProduct]
  have hs_shift : intToComplex (sympBar s) ⬝ᵥ (intToComplex (r + u) + α) = -crs + cs := by
    rw [intToComplex_add, add_assoc, dotProduct_add, intToComplex_dotProduct, hsr]
  have hsum_dot : intToComplex (sympBar (r + s)) ⬝ᵥ (intToComplex u + α) = cr + cs := by
    rw [sympBar_add, intToComplex_add, add_dotProduct]
  rw [hr_shift, hs_shift, hsum_dot]
  have hlie : ⁅spRankOne n (intToComplex r), ⁅spRankOne n (intToComplex s), v⁆⁆ -
      ⁅spRankOne n (intToComplex s), ⁅spRankOne n (intToComplex r), v⁆⁆ =
        crs • (⁅spRankOne n (intToComplex (r + s)), v⁆ -
          ⁅spRankOne n (intToComplex r), v⁆ - ⁅spRankOne n (intToComplex s), v⁆) := by
    have hjac := leibniz_lie (spRankOne n (intToComplex r)) (spRankOne n (intToComplex s)) v
    have hsub : ⁅spRankOne n (intToComplex r), ⁅spRankOne n (intToComplex s), v⁆⁆ -
        ⁅spRankOne n (intToComplex s), ⁅spRankOne n (intToComplex r), v⁆⁆ =
          ⁅⁅spRankOne n (intToComplex r), spRankOne n (intToComplex s)⁆, v⁆ := by
      rw [hjac]; abel
    rw [hsub, lie_spRankOne]
    have hbar : sympBar (intToComplex r) ⬝ᵥ intToComplex s = crs := by
      rw [← intToComplex_sympBar, intToComplex_dotProduct]
    rw [hbar, smul_lie, sub_lie, sub_lie, ← intToComplex_add]
  have hcomb : (cs * (crs + cr) - cr * (-crs + cs)) • v = (crs * (cr + cs)) • v := by
    congr 1; ring
  have hmat1 : (crs + cr) • ⁅spRankOne n (intToComplex s), v⁆ -
      cr • ⁅spRankOne n (intToComplex s), v⁆ = crs • ⁅spRankOne n (intToComplex s), v⁆ := by
    rw [← sub_smul]; congr 1; ring
  have hmat2 : cs • ⁅spRankOne n (intToComplex r), v⁆ -
      (-crs + cs) • ⁅spRankOne n (intToComplex r), v⁆ =
        crs • ⁅spRankOne n (intToComplex r), v⁆ := by
    rw [← sub_smul]; congr 1; ring
  simp only [smul_add, smul_smul]
  calc
    (cs * (crs + cr)) • v + cs • ⁅spRankOne n (intToComplex r), v⁆ +
        ((crs + cr) • ⁅spRankOne n (intToComplex s), v⁆ +
          ⁅spRankOne n (intToComplex r), ⁅spRankOne n (intToComplex s), v⁆⁆) -
      ((cr * (-crs + cs)) • v + cr • ⁅spRankOne n (intToComplex s), v⁆ +
        ((-crs + cs) • ⁅spRankOne n (intToComplex r), v⁆ +
          ⁅spRankOne n (intToComplex s), ⁅spRankOne n (intToComplex r), v⁆⁆))
      = (cs * (crs + cr) - cr * (-crs + cs)) • v +
          ((crs + cr) • ⁅spRankOne n (intToComplex s), v⁆ -
            cr • ⁅spRankOne n (intToComplex s), v⁆) +
          (cs • ⁅spRankOne n (intToComplex r), v⁆ -
            (-crs + cs) • ⁅spRankOne n (intToComplex r), v⁆) +
          (⁅spRankOne n (intToComplex r), ⁅spRankOne n (intToComplex s), v⁆⁆ -
            ⁅spRankOne n (intToComplex s), ⁅spRankOne n (intToComplex r), v⁆⁆) := by
          rw [sub_smul]; abel
    _ = (crs * (cr + cs)) • v + crs • ⁅spRankOne n (intToComplex s), v⁆ +
          crs • ⁅spRankOne n (intToComplex r), v⁆ +
          crs • (⁅spRankOne n (intToComplex (r + s)), v⁆ -
            ⁅spRankOne n (intToComplex r), v⁆ - ⁅spRankOne n (intToComplex s), v⁆) := by
          rw [hcomb, hmat1, hmat2, hlie]
    _ = (crs * (cr + cs)) • v + crs • ⁅spRankOne n (intToComplex (r + s)), v⁆ := by
          simp only [smul_sub]; abel

private lemma comm_degOp_hamOp (i : Fin n ⊕ Fin n) (r : Fin n ⊕ Fin n → ℤ) :
    degOp (n := n) (α := α) (β := β) (V := V) i * hamOp r - hamOp r * degOp i =
      (r i : ℂ) • hamOp r := by
  apply shenLarsson_linearMap_ext
  intro v s
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hamOp_tmulMonomial,
    degOp_tmulMonomial, map_smul, Pi.add_apply, Int.cast_add, ← sub_smul]
  congr 1; ring

private noncomputable def shenLarssonLinear :
    HamiltonianLie n →ₗ[ℂ] Module.End ℂ (ShenLarsson n α β V) :=
  (hamiltonianBasis n).constr ℂ fun b ↦
    match b with
    | .inl r => hamOp (n := n) (α := α) (β := β) r.1
    | .inr i => degOp (n := n) (α := α) (β := β) i

private lemma shenLarssonLinear_hamGen (r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonLinear (n := n) (α := α) (β := β) (V := V) (hamGen n r) = hamOp r := by
  by_cases hr : r = 0
  · subst hr
    rw [hamGen_zero, map_zero, hamOp_zero]
  · rw [← hamiltonianBasis_inl n ⟨r, hr⟩, shenLarssonLinear, Module.Basis.constr_basis]

private lemma shenLarssonLinear_degGen (i : Fin n ⊕ Fin n) :
    shenLarssonLinear (n := n) (α := α) (β := β) (V := V) (degGen n i) = degOp i := by
  rw [← hamiltonianBasis_inr n i, shenLarssonLinear, Module.Basis.constr_basis]

/-- The Lie algebra representation `HamiltonianLie n →ₗ⁅ℂ⁆ Module.End ℂ (ShenLarsson n α β V)`
defining the Shen–Larsson functor `F^{α, β}(V)`. -/
noncomputable def shenLarssonRep :
    HamiltonianLie n →ₗ⁅ℂ⁆ Module.End ℂ (ShenLarsson n α β V) :=
  { shenLarssonLinear (n := n) (α := α) (β := β) (V := V) with
    map_lie' := fun {x y} ↦ by
      have hx : x ∈ Submodule.span ℂ (Set.range (hamiltonianBasis n)) := by
        rw [(hamiltonianBasis n).span_eq]; trivial
      have hy : y ∈ Submodule.span ℂ (Set.range (hamiltonianBasis n)) := by
        rw [(hamiltonianBasis n).span_eq]; trivial
      refine Submodule.span_induction (p := fun x _ ↦
        shenLarssonLinear (n := n) (α := α) (β := β) (V := V) ⁅x, y⁆ =
          ⁅shenLarssonLinear x, shenLarssonLinear y⁆) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦
          shenLarssonLinear (n := n) (α := α) (β := β) (V := V) ⁅hamiltonianBasis n a, y⁆ =
            ⁅shenLarssonLinear (hamiltonianBasis n a), shenLarssonLinear y⁆) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨b, rfl⟩
          rcases a with ⟨r, hr⟩ | i <;> rcases b with ⟨s, hs⟩ | j
          · simp only [hamiltonianBasis_inl, lie_hamGen, map_smul, shenLarssonLinear_hamGen,
              Ring.lie_def]
            exact (comm_hamOp_hamOp (n := n) (α := α) (β := β) (V := V) r s).symm
          · simp only [hamiltonianBasis_inl, hamiltonianBasis_inr, shenLarssonLinear_hamGen,
              shenLarssonLinear_degGen, Ring.lie_def]
            rw [← lie_skew, lie_degGen_hamGen, map_neg, map_smul, shenLarssonLinear_hamGen,
              ← comm_degOp_hamOp (n := n) (α := α) (β := β) (V := V) j r, neg_sub]
          · simp only [hamiltonianBasis_inr, hamiltonianBasis_inl, lie_degGen_hamGen, map_smul,
              shenLarssonLinear_degGen, shenLarssonLinear_hamGen, Ring.lie_def]
            exact (comm_degOp_hamOp (n := n) (α := α) (β := β) (V := V) i s).symm
          · simp only [hamiltonianBasis_inr, lie_degGen_degGen, map_zero,
              shenLarssonLinear_degGen, Ring.lie_def]
            exact (comm_degOp_degOp (n := n) (α := α) (β := β) (V := V) i j).symm
        · simp
        · intro _ _ _ _ h₁ h₂; simp [lie_add, h₁, h₂]
        · intro c _ _ h₁; simp [lie_smul, h₁]
      · simp
      · intro _ _ _ _ h₁ h₂; simp [add_lie, h₁, h₂]
      · intro c _ _ h₁; simp [smul_lie, h₁] }

/-- Canonical `LieRingModule (HamiltonianLie n)` structure on `ShenLarsson n α β V`. -/
noncomputable instance instLieRingModuleShenLarsson :
    LieRingModule (HamiltonianLie n) (ShenLarsson n α β V) :=
  LieRingModule.compLieHom (ShenLarsson n α β V)
    (shenLarssonRep (n := n) (α := α) (β := β) (V := V))

/-- Canonical `LieModule ℂ (HamiltonianLie n)` structure on `ShenLarsson n α β V`. -/
noncomputable instance instLieModuleShenLarsson :
    LieModule ℂ (HamiltonianLie n) (ShenLarsson n α β V) :=
  LieModule.compLieHom (ShenLarsson n α β V)
    (shenLarssonRep (n := n) (α := α) (β := β) (V := V))

/-- Action of a Hamiltonian generator `hᵣ` on `v ⊗ tˢ` in `ShenLarsson n α β V`:
`⁅hᵣ, v ⊗ tˢ⁆ = ((\bar{r}, s + α) • v + ⁅r \bar{r}ᵀ, v⁆) ⊗ t^{r + s}`. -/
@[simp] theorem lie_hamGen_tmulMonomial (r s : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n r, tmulMonomial (n := n) (α := α) (β := β) v s⁆ =
      tmulMonomial (((intToComplex (sympBar r) ⬝ᵥ (intToComplex s + α)) • v) +
        ⁅spRankOne n (intToComplex r), v⁆) (r + s) := by
  change (shenLarssonLinear (n := n) (α := α) (β := β) (V := V) (hamGen n r))
    (tmulMonomial v s) = _
  rw [shenLarssonLinear_hamGen, hamOp_tmulMonomial]

/-- Action of a degree generator `dᵢ` on `v ⊗ tˢ` in `ShenLarsson n α β V`:
`⁅dᵢ, v ⊗ tˢ⁆ = (sᵢ + βᵢ) • (v ⊗ tˢ)`. -/
@[simp] theorem lie_degGen_tmulMonomial (i : Fin n ⊕ Fin n) (s : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅degGen n i, tmulMonomial (n := n) (α := α) (β := β) v s⁆ =
      ((s i : ℂ) + β i) • tmulMonomial v s := by
  change (shenLarssonLinear (n := n) (α := α) (β := β) (V := V) (degGen n i))
    (tmulMonomial v s) = _
  rw [shenLarssonLinear_degGen, degOp_tmulMonomial]

/-! ### Functoriality and Shift Equivalence (Remark `\label{Rmk1}`) -/

section Functoriality

private lemma lieModuleHom_map_lie_of_basis {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (HamiltonianLie n) M₁]
    [LieModule ℂ (HamiltonianLie n) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (HamiltonianLie n) M₂]
    [LieModule ℂ (HamiltonianLie n) M₂]
    (f : M₁ →ₗ[ℂ] M₂)
    (hham : ∀ (r : Fin n ⊕ Fin n → ℤ) (m : M₁), f ⁅hamGen n r, m⁆ = ⁅hamGen n r, f m⁆)
    (hdeg : ∀ (i : Fin n ⊕ Fin n) (m : M₁), f ⁅degGen n i, m⁆ = ⁅degGen n i, f m⁆)
    (D : HamiltonianLie n) (m : M₁) :
    f ⁅D, m⁆ = ⁅D, f m⁆ := by
  have hD : D ∈ Submodule.span ℂ (Set.range (hamiltonianBasis n)) := by
    rw [(hamiltonianBasis n).span_eq]; trivial
  refine Submodule.span_induction (p := fun D _ ↦ f ⁅D, m⁆ = ⁅D, f m⁆) ?_ ?_ ?_ ?_ hD
  · rintro _ ⟨b, rfl⟩
    rcases b with ⟨r, hr⟩ | i
    · rw [hamiltonianBasis_inl]; exact hham r m
    · rw [hamiltonianBasis_inr]; exact hdeg i m
  · simp
  · intro _ _ _ _ h₁ h₂; simp [add_lie, h₁, h₂]
  · intro c _ _ h₁; simp [smul_lie, h₁]

section FunctorMaps

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable [LieRingModule (LieAlgebra.Symplectic.sp (Fin n) ℂ) W]
variable [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) W]

/-- Functorial action of `F^{α, β}` on `sp_{2n}(ℂ)`-module homomorphisms. -/
noncomputable def shenLarssonMap (α β : Fin n ⊕ Fin n → ℂ)
    (f : V →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ W) :
    ShenLarsson n α β V →ₗ⁅ℂ,HamiltonianLie n⁆ ShenLarsson n α β W :=
  let g : ShenLarsson n α β V →ₗ[ℂ] ShenLarsson n α β W :=
    (shenLarssonEquiv.symm.toLinearMap.comp
      (TensorProduct.map f.toLinearMap LinearMap.id)).comp
      shenLarssonEquiv.toLinearMap
  have hg_tmul : ∀ (v : V) (s : Fin n ⊕ Fin n → ℤ),
      g (tmulMonomial v s) = tmulMonomial (f v) s := fun _ _ ↦ by
    apply ShenLarsson.ext
    simp [g]
  { g with
    map_lie' := fun {D x} ↦ by
      refine lieModuleHom_map_lie_of_basis g ?_ ?_ D x
      · intro r m
        refine shenLarsson_induction (p := fun m ↦ g ⁅hamGen n r, m⁆ = ⁅hamGen n r, g m⁆)
          (by simp) ?_ (fun _ _ hx hy ↦ by simp [lie_add, hx, hy]) m
        intro v s
        rw [lie_hamGen_tmulMonomial, hg_tmul, hg_tmul, lie_hamGen_tmulMonomial, map_add, map_smul,
          LieModuleHom.map_lie]
      · intro i m
        refine shenLarsson_induction (p := fun m ↦ g ⁅degGen n i, m⁆ = ⁅degGen n i, g m⁆)
          (by simp) ?_ (fun _ _ hx hy ↦ by simp [lie_add, hx, hy]) m
        intro v s
        rw [lie_degGen_tmulMonomial, map_smul, hg_tmul, lie_degGen_tmulMonomial] }

@[simp] lemma shenLarssonMap_tmulMonomial (α β : Fin n ⊕ Fin n → ℂ)
    (f : V →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ W) (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    shenLarssonMap α β f (tmulMonomial v s) = tmulMonomial (f v) s := by
  apply ShenLarsson.ext
  change (((shenLarssonEquiv.symm.toLinearMap.comp
    (TensorProduct.map f.toLinearMap LinearMap.id)).comp
    shenLarssonEquiv.toLinearMap) (tmulMonomial v s)).toTensor = _
  simp

lemma shenLarssonMap_comp {U : Type*} [AddCommGroup U] [Module ℂ U]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin n) ℂ) U]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) U]
    (α β : Fin n ⊕ Fin n → ℂ)
    (g : W →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ U)
    (f : V →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ W) :
    shenLarssonMap α β (g.comp f) = (shenLarssonMap α β g).comp (shenLarssonMap α β f) :=
  LieModuleHom.ext fun x ↦ shenLarsson_induction (p := fun x ↦
    shenLarssonMap α β (g.comp f) x = ((shenLarssonMap α β g).comp (shenLarssonMap α β f)) x)
    (by simp) (fun _ _ ↦ by simp [LieModuleHom.comp_apply]) (fun _ _ hx hy ↦ by simp [hx, hy]) x

/-- Functorial action of `F^{α, β}` on `sp_{2n}(ℂ)`-module equivalences. -/
noncomputable def shenLarssonEquivOfEquiv (α β : Fin n ⊕ Fin n → ℂ)
    (e : V ≃ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ W) :
    ShenLarsson n α β V ≃ₗ⁅ℂ,HamiltonianLie n⁆ ShenLarsson n α β W :=
  { shenLarssonMap α β (e : V →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ W) with
    invFun := shenLarssonMap α β (e.symm : W →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ V)
    left_inv := fun x ↦ shenLarsson_induction (p := fun x ↦
      shenLarssonMap α β e.symm.toLieModuleHom (shenLarssonMap α β e.toLieModuleHom x) = x)
      (by simp) (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) x
    right_inv := fun y ↦ shenLarsson_induction (p := fun y ↦
      shenLarssonMap α β e.toLieModuleHom (shenLarssonMap α β e.symm.toLieModuleHom y) = y)
      (by simp) (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) y }

@[simp] lemma shenLarssonEquivOfEquiv_tmulMonomial (α β : Fin n ⊕ Fin n → ℂ)
    (e : V ≃ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ W) (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    shenLarssonEquivOfEquiv α β e (tmulMonomial v s) = tmulMonomial (e v) s :=
  shenLarssonMap_tmulMonomial α β e.toLieModuleHom v s

@[simp] lemma shenLarssonEquivOfEquiv_symm_tmulMonomial (α β : Fin n ⊕ Fin n → ℂ)
    (e : V ≃ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin n) ℂ⁆ W) (w : W) (s : Fin n ⊕ Fin n → ℤ) :
    (shenLarssonEquivOfEquiv α β e).symm (tmulMonomial w s) = tmulMonomial (e.symm w) s :=
  shenLarssonMap_tmulMonomial α β e.symm.toLieModuleHom w s

end FunctorMaps

@[simp] lemma shenLarssonMap_id (α β : Fin n ⊕ Fin n → ℂ) :
    shenLarssonMap α β (LieModuleHom.id (R := ℂ) (L := LieAlgebra.Symplectic.sp (Fin n) ℂ)
      (M := V)) = LieModuleHom.id :=
  LieModuleHom.ext fun x ↦ shenLarsson_induction (p := fun x ↦
    shenLarssonMap α β LieModuleHom.id x = x) (by simp) (fun _ _ ↦ by simp)
    (fun _ _ hx hy ↦ by simp [hx, hy]) x

/-- Transport of irreducibility along a `HamiltonianLie n`-module equivalence (in particular,
along `shenLarssonEquivOfEquiv` and `shenLarssonShiftEquiv`). -/
theorem isIrreducible_iff_of_lieModuleEquiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [LieRingModule (HamiltonianLie n) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (HamiltonianLie n) M₂]
    (e : M₁ ≃ₗ⁅ℂ,HamiltonianLie n⁆ M₂) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) M₁ ↔
      LieModule.IsIrreducible ℂ (HamiltonianLie n) M₂ := by
  let iso := LieSubmodule.orderIsoMapComap e
  constructor <;> intro h
  · have : Nontrivial (LieSubmodule ℂ (HamiltonianLie n) M₂) := iso.symm.toEquiv.nontrivial
    exact ⟨fun P ↦ by
      rcases h.eq_bot_or_eq_top (iso.symm P) with hb | ht
      · left; exact (iso.apply_symm_apply P).symm.trans ((congrArg iso hb).trans (map_bot iso))
      · right; exact (iso.apply_symm_apply P).symm.trans ((congrArg iso ht).trans (map_top iso))⟩
  · have : Nontrivial (LieSubmodule ℂ (HamiltonianLie n) M₁) := iso.toEquiv.nontrivial
    exact ⟨fun P ↦ by
      rcases h.eq_bot_or_eq_top (iso P) with hb | ht
      · left
        exact (iso.symm_apply_apply P).symm.trans ((congrArg iso.symm hb).trans (map_bot iso.symm))
      · right
        exact (iso.symm_apply_apply P).symm.trans
          ((congrArg iso.symm ht).trans (map_top iso.symm))⟩

/-- **Remark `\label{Rmk1}`** (generalized to any `sp_{2n}(ℂ)`-module `V`):
for any integer shift `γ : Fin n ⊕ Fin n → ℤ` and parameters `α, β : Fin n ⊕ Fin n → ℂ`,
the map `v ⊗ tʳ ↦ v ⊗ t^{r - γ}` is an isomorphism of `HamiltonianLie n`-modules
`F^{α, β}(V) ≃ₗ⁅ℂ, 𝔿_{2n}⁆ F^{α + γ, β + γ}(V)`. -/
noncomputable def shenLarssonShiftEquiv (γ : Fin n ⊕ Fin n → ℤ) (α β : Fin n ⊕ Fin n → ℂ) :
    ShenLarsson n α β V ≃ₗ⁅ℂ,HamiltonianLie n⁆
      ShenLarsson n (α + intToComplex γ) (β + intToComplex γ) V :=
  let shiftFwd : LaurentRing n ≃ₗ[ℂ] LaurentRing n :=
    AddMonoidAlgebra.mapDomainLinearEquiv ℂ ℂ (Equiv.subRight γ)
  let eLin : ShenLarsson n α β V ≃ₗ[ℂ]
      ShenLarsson n (α + intToComplex γ) (β + intToComplex γ) V :=
    shenLarssonEquiv.trans ((LinearEquiv.lTensor V shiftFwd).trans shenLarssonEquiv.symm)
  have he_tmul : ∀ (v : V) (s : Fin n ⊕ Fin n → ℤ),
      eLin (tmulMonomial v s) = tmulMonomial v (s - γ) := fun v s ↦ by
    apply ShenLarsson.ext
    simp only [eLin, LinearEquiv.trans_apply, shenLarssonEquiv_apply, toTensor_tmulMonomial,
      LinearEquiv.lTensor_tmul, shenLarssonEquiv_symm_apply, laurentMonomial_def, shiftFwd]
    simp
  { eLin with
    map_lie' := fun {D x} ↦ by
      refine lieModuleHom_map_lie_of_basis eLin.toLinearMap ?_ ?_ D x
      · intro r m
        refine shenLarsson_induction (p := fun m ↦
          eLin ⁅hamGen n r, m⁆ = ⁅hamGen n r, eLin m⁆)
          (by simp) ?_ (fun _ _ hx hy ↦ by simp [lie_add, hx, hy]) m
        intro v s
        rw [lie_hamGen_tmulMonomial, he_tmul, he_tmul, lie_hamGen_tmulMonomial]
        have harg : intToComplex (s - γ) + (α + intToComplex γ) = intToComplex s + α := by
          rw [intToComplex_sub]; abel
        have hexp : r + s - γ = r + (s - γ) := by abel
        rw [harg, hexp]
      · intro i m
        refine shenLarsson_induction (p := fun m ↦
          eLin ⁅degGen n i, m⁆ = ⁅degGen n i, eLin m⁆)
          (by simp) ?_ (fun _ _ hx hy ↦ by simp [lie_add, hx, hy]) m
        intro v s
        rw [lie_degGen_tmulMonomial, map_smul, he_tmul, lie_degGen_tmulMonomial]
        congr 1
        simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, intToComplex_apply]
        ring }

@[simp] lemma shenLarssonShiftEquiv_tmulMonomial (γ : Fin n ⊕ Fin n → ℤ)
    (α β : Fin n ⊕ Fin n → ℂ) (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    shenLarssonShiftEquiv (n := n) (V := V) γ α β (tmulMonomial v s) =
      tmulMonomial v (s - γ) := by
  apply ShenLarsson.ext
  change ((shenLarssonEquiv.trans
    ((LinearEquiv.lTensor V (AddMonoidAlgebra.mapDomainLinearEquiv ℂ ℂ (Equiv.subRight γ))).trans
      shenLarssonEquiv.symm)) (tmulMonomial v s)).toTensor = _
  simp [laurentMonomial_def]

@[simp] lemma shenLarssonShiftEquiv_symm_tmulMonomial (γ : Fin n ⊕ Fin n → ℤ)
    (α β : Fin n ⊕ Fin n → ℂ) (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    (shenLarssonShiftEquiv (n := n) (V := V) γ α β).symm (tmulMonomial v s) =
      tmulMonomial v (s + γ) := by
  apply (shenLarssonShiftEquiv (n := n) (V := V) γ α β).injective
  simp

end Functoriality

/-! ### Weight-Space Decomposition of Submodules of `ShenLarsson n α β V` -/

section WeightSlice

/-- The `r`-th weight slice `Pᵣ = {v ∈ V | v ⊗ tʳ ∈ P}` of a `HamiltonianLie n`-submodule
`P ≤ ShenLarsson n α β V`. -/
def weightSlice (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V))
    (r : Fin n ⊕ Fin n → ℤ) : Submodule ℂ V where
  carrier := {v : V | tmulMonomial (n := n) (α := α) (β := β) v r ∈ P}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by simpa [tmulMonomial_add] using P.add_mem ha hb
  smul_mem' := fun c {a} ha ↦ by simpa [tmulMonomial_smul] using P.smul_mem c ha

@[simp] lemma mem_weightSlice {P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)}
    {r : Fin n ⊕ Fin n → ℤ} {v : V} :
    v ∈ weightSlice P r ↔ tmulMonomial (n := n) (α := α) (β := β) v r ∈ P := by rfl

/-- Every homogeneous component `vᵣ ⊗ tʳ` of an element `x ∈ P` lies in `P`. -/
theorem tmulMonomial_coord_mem_of_mem
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V))
    {x : ShenLarsson n α β V} (hx : x ∈ P) (r : Fin n ⊕ Fin n → ℤ) :
    tmulMonomial (n := n) (α := α) (β := β) (shenLarssonCoord x r) r ∈ P := by
  classical
  have hmain : ∀ k : ℕ, ∀ (S : Finset (Fin n ⊕ Fin n → ℤ)) (v : (Fin n ⊕ Fin n → ℤ) → V),
      S.card = k → r ∈ S →
      (∑ s ∈ S, tmulMonomial (n := n) (α := α) (β := β) (v s) s) ∈ P →
      tmulMonomial (n := n) (α := α) (β := β) (v r) r ∈ P := by
    intro k
    induction k with
    | zero => intro S _ hcard hr; rw [Finset.card_eq_zero.mp hcard] at hr; simp at hr
    | succ k ih =>
      intro S v hcard hr hsum
      by_cases hsingleton : S = {r}
      · subst hsingleton; simpa using hsum
      · obtain ⟨b, hbS, hbr⟩ : ∃ b ∈ S, b ≠ r := by
          by_contra hall
          push Not at hall
          apply hsingleton
          ext s
          simp only [Finset.mem_singleton]
          exact ⟨hall s, fun hs ↦ hs ▸ hr⟩
        obtain ⟨i, hi⟩ : ∃ i, b i ≠ r i := Function.ne_iff.mp hbr
        let c : ℂ := (b i : ℂ) + β i
        have hstep :
            ⁅degGen n i, ∑ s ∈ S, tmulMonomial (n := n) (α := α) (β := β) (v s) s⁆ -
              c • ∑ s ∈ S, tmulMonomial (n := n) (α := α) (β := β) (v s) s ∈ P :=
          P.sub_mem (P.lie_mem hsum) (P.smul_mem c hsum)
        have hrew :
            ⁅degGen n i, ∑ s ∈ S, tmulMonomial (n := n) (α := α) (β := β) (v s) s⁆ -
              c • ∑ s ∈ S, tmulMonomial (n := n) (α := α) (β := β) (v s) s =
            ∑ s ∈ S.erase b,
              tmulMonomial (n := n) (α := α) (β := β) (((s i : ℂ) - (b i : ℂ)) • v s) s := by
          rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          have hterm : ∀ s : Fin n ⊕ Fin n → ℤ,
              ⁅degGen n i, tmulMonomial (n := n) (α := α) (β := β) (v s) s⁆ -
                c • tmulMonomial (n := n) (α := α) (β := β) (v s) s =
              tmulMonomial (((s i : ℂ) - (b i : ℂ)) • v s) s := fun s ↦ by
            rw [lie_degGen_tmulMonomial, ← sub_smul, tmulMonomial_smul]
            congr 1; simp only [c]; ring
          simp_rw [hterm]
          rw [← Finset.add_sum_erase S _ hbS]; simp
        rw [hrew] at hstep
        have hcard' : (S.erase b).card = k := by rw [Finset.card_erase_of_mem hbS, hcard]; rfl
        have hr' : r ∈ S.erase b := Finset.mem_erase.mpr ⟨hbr.symm, hr⟩
        have hscaled := ih (S.erase b) (fun s ↦ ((s i : ℂ) - (b i : ℂ)) • v s) hcard' hr' hstep
        rw [tmulMonomial_smul] at hscaled
        have hne : ((r i : ℂ) - (b i : ℂ)) ≠ 0 := fun h0 ↦
          hi (Int.cast_injective (sub_eq_zero.mp h0).symm)
        have hinv := P.smul_mem (((r i : ℂ) - (b i : ℂ))⁻¹) hscaled
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
  by_cases hr : r ∈ (shenLarssonCoordEquiv x).support
  · refine hmain (shenLarssonCoordEquiv x).support.card (shenLarssonCoordEquiv x).support
      (shenLarssonCoord x) rfl hr ?_
    rwa [sum_tmulMonomial_shenLarssonCoord]
  · have hzero : shenLarssonCoord x r = 0 := by
      rw [shenLarssonCoord_def]; exact Finsupp.notMem_support_iff.mp hr
    rw [hzero, tmulMonomial_zero]; exact P.zero_mem

/-- Every homogeneous coordinate `shenLarssonCoord x r` of `x ∈ P` lies in `weightSlice P r`. -/
theorem coord_mem_weightSlice_of_mem
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V))
    {x : ShenLarsson n α β V} (hx : x ∈ P) (r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonCoord x r ∈ weightSlice P r :=
  mem_weightSlice.mpr (tmulMonomial_coord_mem_of_mem P hx r)

/-- A submodule `P ≤ ShenLarsson n α β V` equals `⊤` if all of its weight slices equal `⊤`. -/
theorem eq_top_of_forall_weightSlice_eq_top
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V))
    (h : ∀ r : Fin n ⊕ Fin n → ℤ, weightSlice P r = ⊤) :
    P = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← sum_tmulMonomial_shenLarssonCoord x]
  refine P.sum_mem fun r _ ↦ mem_weightSlice.mp ?_
  rw [h r]; trivial

/-- Any nonzero submodule `P ≤ ShenLarsson n α β V` contains a nonzero vector in some weight slice
`weightSlice P k`. -/
theorem exists_ne_zero_weightSlice_of_ne_bot
    (P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)) (hP : P ≠ ⊥) :
    ∃ (k : Fin n ⊕ Fin n → ℤ) (v : V), v ≠ 0 ∧ v ∈ weightSlice P k := by
  have hx_ex : ∃ x ∈ P, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP
    rw [eq_bot_iff]
    intro x hx
    rw [hall x hx]
    exact LieSubmodule.zero_mem ⊥
  obtain ⟨x, hxP, hx0⟩ := hx_ex
  have hne : shenLarssonCoordEquiv x ≠ 0 := fun h0 ↦
    hx0 (shenLarssonCoordEquiv.injective (by simpa using h0))
  obtain ⟨k, hk⟩ : ∃ k, shenLarssonCoord x k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (Finsupp.ext fun k ↦ by simpa [← shenLarssonCoord_def] using hall k)
  exact ⟨k, shenLarssonCoord x k, hk, coord_mem_weightSlice_of_mem P hxP k⟩

end WeightSlice

/-! ### Jet Module Instances (Section 2.4) -/

section JetInstances

private lemma shenLarsson_lie_laurent_smul
    (D : HamiltonianLie n) (f : LaurentRing n) (x : ShenLarsson n α β V) :
    ⁅D, f • x⁆ = ((D : WittLie n) f) • x + f • ⁅D, x⁆ := by
  have hD : D ∈ Submodule.span ℂ (Set.range (hamiltonianBasis n)) := by
    rw [(hamiltonianBasis n).span_eq]; trivial
  refine Submodule.span_induction (p := fun (D : HamiltonianLie n) _ ↦
    ∀ (f : LaurentRing n) (x : ShenLarsson n α β V),
      ⁅D, f • x⁆ = ((D : WittLie n) f) • x + f • ⁅D, x⁆) ?_ ?_ ?_ ?_ hD f x
  · rintro _ ⟨b, rfl⟩ f x
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => simp only [add_smul, lie_add, map_add, hf₁, hf₂]; abel
    | single r c =>
      have hrc : AddMonoidAlgebra.single r c = c • laurentMonomial n r := by
        simp [laurentMonomial_def]
      rw [hrc]
      refine shenLarsson_induction (p := fun x ↦
        ⁅hamiltonianBasis n b, (c • laurentMonomial n r) • x⁆ =
          ((hamiltonianBasis n b : WittLie n) (c • laurentMonomial n r)) • x +
            (c • laurentMonomial n r) • ⁅hamiltonianBasis n b, x⁆) (by simp) ?_
        (fun _ _ hx₁ hx₂ ↦ by simp only [smul_add, lie_add, hx₁, hx₂]; abel) x
      intro v s
      rw [smul_assoc, lie_smul, Derivation.map_smul, smul_assoc, smul_assoc, ← smul_add]
      congr 1
      rcases b with ⟨p, hp⟩ | i
      · rw [hamiltonianBasis_inl, coe_hamGen, laurentMonomial_smul_tmulMonomial,
          lie_hamGen_tmulMonomial, hamElem_laurentMonomial, lie_hamGen_tmulMonomial,
          laurentMonomial_smul_tmulMonomial, smul_assoc, laurentMonomial_smul_tmulMonomial,
          ← tmulMonomial_smul]
        have h1 : p + (r + s) = p + r + s := (add_assoc p r s).symm
        have h2 : r + (p + s) = p + r + s := by abel
        rw [h1, h2, ← tmulMonomial_add]
        congr 1
        rw [intToComplex_add, add_assoc, dotProduct_add, intToComplex_dotProduct, add_smul]
        abel
      · rw [hamiltonianBasis_inr, coe_degGen, laurentMonomial_smul_tmulMonomial,
          lie_degGen_tmulMonomial, degDeriv_laurentMonomial, lie_degGen_tmulMonomial,
          smul_comm (laurentMonomial n r), laurentMonomial_smul_tmulMonomial, smul_assoc,
          laurentMonomial_smul_tmulMonomial, ← add_smul]
        congr 1
        simp only [Pi.add_apply, Int.cast_add]; ring
  · intro f x; simp
  · intro D₁ D₂ _ _ h₁ h₂ f x
    have hcoe : ((D₁ + D₂ : HamiltonianLie n) : WittLie n) = (D₁ : WittLie n) + (D₂ : WittLie n) :=
      rfl
    rw [add_lie, add_lie, h₁ f x, h₂ f x, hcoe, add_apply, add_smul, smul_add]
    abel
  · intro c D₁ _ h₁ f x
    have hcoe : ((c • D₁ : HamiltonianLie n) : WittLie n) = c • (D₁ : WittLie n) := rfl
    rw [smul_lie, smul_lie, h₁ f x, smul_add, hcoe, smul_apply, smul_assoc,
      smul_comm c f ⁅D₁, x⁆]

/-- Every Shen–Larsson module `ShenLarsson n α β V` is a generalized jet module over
`HamiltonianLie n`. -/
instance instIsGeneralizedJetModuleShenLarsson :
    IsGeneralizedJetModule n (ShenLarsson n α β V) where
  degGen_diagonalizable i := by
    rw [eq_top_iff]
    intro x _
    refine shenLarsson_induction (p := fun x ↦
      x ∈ ⨆ μ : ℂ, (LieModule.toEnd ℂ (HamiltonianLie n)
        (ShenLarsson n α β V) (degGen n i)).eigenspace μ)
      (Submodule.zero_mem _) ?_ (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb) x
    intro v s
    refine Submodule.mem_iSup_of_mem ((s i : ℂ) + β i) ?_
    rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
    exact lie_degGen_tmulMonomial i s v
  lie_laurent_smul := shenLarsson_lie_laurent_smul

/-- When `V` is finite-dimensional over `ℂ`, `ShenLarsson n α β V` is a jet module over
`HamiltonianLie n`. -/
instance instIsJetModuleShenLarsson [FiniteDimensional ℂ V] :
    IsJetModule n (ShenLarsson n α β V) where
  free_laurent := inferInstance
  finite_laurent := inferInstance

end JetInstances

end LieModuleStructure

end ShenLarssonAction

end Papers.arxiv_2503_00749
