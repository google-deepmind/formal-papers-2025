module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import Papers.arxiv_2508_15677.TowerMatrices
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
public import TauCeti.RingTheory.QuotSMulTop

import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Iwasawa Modules for Branched `ℤ_p`-Towers of Graphs

This module constructs the finitely presented Iwasawa modules attached to a branched `ℤ_p`-tower
`T` of finite graphs from Sections 6.2 and 6.3 of `arXiv:2508.15677` (the canonical equivalence
with the projective-limit modules `picardProjLim T` and `jacobianProjLim T` lives in
`Papers.arxiv_2508_15677.ProjectiveLimitEquiv`):

1. **Weierstrass and square-presentation helpers**: `addVal_padicInt_natCast`, product formulas
   for `PowerSeries.muInvariant` and `PowerSeries.lambdaInvariant`, and characteristic ideal /
   Iwasawa invariant identification for square `Λ`-matrix cokernels.
2. **Tower Iwasawa modules**: `UnramifiedIwasawaDivisor`, `iwasawaPrincipalGen`,
   `iwasawaPrincipalSubmodule`, `iwasawaLevelSubmodule`, `unramifiedIwasawaModule` (`ℱ(T)`),
   `picardIwasawaModule` (`Λ^{|V|} / (D' - B) Λ^{|V|}`), `picardDegreeMap`, and
   `jacobianIwasawaModule`, together with their torsion properties, characteristic ideals,
   Weierstrass factorization, and `μ`- and `λ`-invariants.

## Source correspondence

Debanjana Kundu and Katharina Mueller, "Understanding ramification of branched `ℤ_p`-covers"
(`arXiv:2508.15677`): Sections 6.2 and 6.3 (`main.tex:3095-3215`, `main.tex:3235-3257`,
`main.tex:3346`).
-/

public section

open IsLocalRing Matrix PowerSeries TauCeti
open scoped Pointwise PowerSeries TensorProduct

namespace Papers.arxiv_2508_15677

/-! ### 1. Square Matrix Presentations and Weierstrass Invariant Helpers -/

section SquarePresentationHelpers

/-- The additive valuation on `ℤ_[p]` of a nonzero natural number `m` equals `padicValNat p m`. -/
theorem addVal_padicInt_natCast {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    IsDiscreteValuationRing.addVal ℤ_[p] (m : ℤ_[p]) = (padicValNat p m : ℕ∞) := by
  rw [Nat.padicValNat_def]
  have hfac : m = p ^ multiplicity p m * (m / p ^ multiplicity p m) :=
    (Nat.mul_div_cancel' (pow_multiplicity_dvd p m)).symm
  have hndvd : ¬ p ∣ (m / p ^ multiplicity p m) := fun hdvd ↦ by
    have hpow : p ^ (multiplicity p m + 1) ∣ m := by
      rw [pow_succ]
      conv_rhs => rw [hfac]
      exact mul_dvd_mul_left _ hdvd
    exact absurd ((multiplicity_dvd_iff_le hm).mp hpow) (Nat.not_succ_le_self _)
  have hu : IsUnit ((m / p ^ multiplicity p m : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_natCast_iff.mpr hndvd
  have hcast : (m : ℤ_[p]) = (p : ℤ_[p]) ^ multiplicity p m *
      ((m / p ^ multiplicity p m : ℕ) : ℤ_[p]) := by
    calc (m : ℤ_[p]) = ((p ^ multiplicity p m * (m / p ^ multiplicity p m) : ℕ) : ℤ_[p]) := by
          rw [← hfac]
      _ = (p : ℤ_[p]) ^ multiplicity p m * ((m / p ^ multiplicity p m : ℕ) : ℤ_[p]) := by
          push_cast; rfl
  rw [hcast, AddValuation.map_mul, PadicInt.irreducible_p.addVal_pow,
    (IsDiscreteValuationRing.addVal_eq_zero_iff (R := ℤ_[p])).mpr hu, add_zero]

private lemma powerSeries_muInvariant_X {p : ℕ} [Fact p.Prime] :
    (PowerSeries.X : ℤ_[p]⟦X⟧).muInvariant = 0 :=
  le_antisymm (le_trans (PowerSeries.muInvariant_le_addVal_coeff PowerSeries.X 1) (by simp))
    zero_le

private lemma powerSeries_lambdaInvariant_X {p : ℕ} [Fact p.Prime] :
    (PowerSeries.X : ℤ_[p]⟦X⟧).lambdaInvariant = 1 := by
  rw [PowerSeries.lambdaInvariant_eq_iff, powerSeries_muInvariant_X]
  exact ⟨by simp, fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp⟩

private lemma powerSeries_muInvariant_X_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((PowerSeries.X : ℤ_[p]⟦X⟧) ^ k).muInvariant = 0 := by
  induction k with
  | zero => rw [pow_zero]; exact PowerSeries.muInvariant_eq_zero_of_isUnit isUnit_one
  | succ n ih => rw [pow_succ, PowerSeries.muInvariant_mul, ih, powerSeries_muInvariant_X, add_zero]

private lemma powerSeries_lambdaInvariant_X_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((PowerSeries.X : ℤ_[p]⟦X⟧) ^ k).lambdaInvariant = k := by
  induction k with
  | zero => rw [pow_zero]; exact PowerSeries.lambdaInvariant_eq_zero_of_isUnit isUnit_one
  | succ n ih =>
    rw [pow_succ, PowerSeries.lambdaInvariant_mul (pow_ne_zero n PowerSeries.X_ne_zero)
      PowerSeries.X_ne_zero, ih, powerSeries_lambdaInvariant_X]

/-- Additivity of `PowerSeries.muInvariant` over finite products. -/
theorem powerSeries_muInvariant_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℤ_[p]⟦X⟧) :
    (∏ i ∈ s, f i).muInvariant = ∑ i ∈ s, (f i).muInvariant := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.muInvariant_mul, ih]

/-- Additivity of `PowerSeries.lambdaInvariant` over finite products of nonzero power series. -/
theorem powerSeries_lambdaInvariant_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℤ_[p]⟦X⟧) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).lambdaInvariant = ∑ i ∈ s, (f i).lambdaInvariant := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hprod : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      PowerSeries.lambdaInvariant_mul (hf a (Finset.mem_insert_self a s)) hprod,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Principal ideal generated by a finite product equals the product of principal ideals. -/
theorem ideal_span_singleton_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R) : Ideal.span {∏ i ∈ s, f i} = ∏ i ∈ s, Ideal.span {f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Ideal.span_singleton_mul_span_singleton]

private lemma mu_lambda_of_charIdeal_eq_span_singleton {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧} (hf : f ≠ 0)
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f}) :
    (TauCeti.Iwasawa.muInvariant ℤ_[p] M : ℕ∞) = f.muInvariant ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = f.lambdaInvariant := by
  obtain ⟨m, P, u, hm, hdeg, hP, hf_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit PadicInt.irreducible_p hf
  have hchar_eq : Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M) *
      (TauCeti.Iwasawa.charPoly ℤ_[p] M : ℤ_[p]⟦X⟧)} = Ideal.span {f} := by
    rw [← TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly PadicInt.irreducible_p hM, hchar]
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hchar_eq
  have hv_eq : PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M) *
      (v : ℤ_[p]⟦X⟧) * (TauCeti.Iwasawa.charPoly ℤ_[p] M : ℤ_[p]⟦X⟧) =
      PowerSeries.C ((p : ℤ_[p]) ^ m) * (u : ℤ_[p]⟦X⟧) * (P : ℤ_[p]⟦X⟧) := by
    calc PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M) *
          (v : ℤ_[p]⟦X⟧) * (TauCeti.Iwasawa.charPoly ℤ_[p] M : ℤ_[p]⟦X⟧)
        = (PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] M) *
            (TauCeti.Iwasawa.charPoly ℤ_[p] M : ℤ_[p]⟦X⟧)) * (v : ℤ_[p]⟦X⟧) := by ring
      _ = f := hv
      _ = PowerSeries.C ((p : ℤ_[p]) ^ m) * (u : ℤ_[p]⟦X⟧) * (P : ℤ_[p]⟦X⟧) := hf_eq
  obtain ⟨hmu, _, hpoly⟩ :=
    (PowerSeries.C_pow_mul_unit_mul_inj PadicInt.irreducible_p
      (TauCeti.Iwasawa.isDistinguishedAt_charPoly (O := ℤ_[p]) (M := M)) hP).mp hv_eq
  exact ⟨by rw [hmu, ← hm], by rw [TauCeti.Iwasawa.lambdaInvariant_def, hpoly, hdeg]⟩

private lemma square_coker_iwasawa_invariants {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι ℤ_[p]⟦X⟧) (hdet : B.det ≠ 0) :
    let M := (ι → ℤ_[p]⟦X⟧) ⧸ LinearMap.range B.mulVecLin
    Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {B.det} ∧
      (TauCeti.Iwasawa.muInvariant ℤ_[p] M : ℕ∞) = B.det.muInvariant ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = B.det.lambdaInvariant := by
  intro M
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℤ_[p]⟦X⟧ :=
    B.submatrix e.symm e.symm
  let eL : (Fin (Fintype.card ι) → ℤ_[p]⟦X⟧) ≃ₗ[ℤ_[p]⟦X⟧] (ι → ℤ_[p]⟦X⟧) :=
    LinearEquiv.funCongrLeft ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ e
  let Φ : (Fin (Fintype.card ι) → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] (Fin (Fintype.card ι) → ℤ_[p]⟦X⟧) :=
    B'.mulVecLin
  let π : (Fin (Fintype.card ι) → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] M :=
    (Submodule.mkQ (LinearMap.range B.mulVecLin)).comp eL.toLinearMap
  have hdet' : B'.det = B.det := Matrix.det_submatrix_equiv_self e.symm B
  have hΦ_comm : ∀ x, eL (Φ x) = B.mulVecLin (eL x) := fun x ↦ by
    funext i
    simp only [eL, Φ, B', LinearEquiv.funCongrLeft_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct]
    exact Fintype.sum_equiv e.symm (fun j ↦ B (e.symm (e i)) (e.symm j) * x j)
      (fun k ↦ B i k * x (e k)) fun j ↦ by simp
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
    have h0 : B' *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy
    have hmul : B'.det • (x - y) = 0 := by
      have h1 := congrArg B'.adjugate.mulVec h0
      rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    funext j
    have hj := congrFun hmul j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj
    exact sub_eq_zero.mp (hj.resolve_left (hdet'.symm ▸ hdet))
  have hΦπ_exact : Function.Exact Φ π := by
    rw [LinearMap.exact_iff]; ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, π, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero (LinearMap.range B.mulVecLin)]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eL.symm y, eL.injective (by rw [hΦ_comm, eL.apply_symm_apply, hy])⟩,
      fun ⟨y, hy⟩ ↦ ⟨eL y, by rw [← hy, hΦ_comm]⟩⟩
  obtain ⟨hTors, _, hchar⟩ :=
    TauCeti.Iwasawa.isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution
      hΦ_inj hΦπ_exact ((Submodule.mkQ_surjective _).comp eL.surjective)
  have hdetΦ : LinearMap.det Φ = B.det := by
    change LinearMap.det (Matrix.toLin' B') = B.det
    rw [LinearMap.det_toLin', hdet']
  rw [hdetΦ] at hchar
  obtain ⟨hmu, hlam⟩ := mu_lambda_of_charIdeal_eq_span_singleton hTors hdet hchar
  exact ⟨hTors, hchar, hmu, hlam⟩

end SquarePresentationHelpers

/-! ### 2. Iwasawa Modules `ℱ(T)`, `Pic_Λ(T)`, and `Jac_Λ(T)` -/

section IwasawaModules

/-- The free `ℤ_[p]⟦X⟧`-module `Div_Λ(X_∞^ur)` on the unramified base vertices
`{v : T.base.V // v ∉ T.ramified}` (`main.tex:3191`). -/
abbrev UnramifiedIwasawaDivisor {p : ℕ} [Fact p.Prime] (T : BranchedTower p) :=
  {v : T.base.V // v ∉ T.ramified} → ℤ_[p]⟦X⟧

/-- The principal generator `P_{v_i} ∈ Div_Λ(X_∞^ur)` associated to an unramified vertex `u`
(`main.tex:3195`). -/
noncomputable def iwasawaPrincipalGen {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (u : {v : T.base.V // v ∉ T.ramified}) : UnramifiedIwasawaDivisor T := by
  classical
  exact Pi.single u (valency T.base u.1 : ℤ_[p]⟦X⟧) -
    ∑ e ∈ incidentDarts T.base u.1,
      if h : T.base.tgt e ∉ T.ramified then
        Pi.single (⟨T.base.tgt e, h⟩ : {v : T.base.V // v ∉ T.ramified})
          (padicGroupToPowerSeries p (T.voltage.1 e))
      else 0

/-- Unfolded definition of `iwasawaPrincipalGen`. -/
theorem iwasawaPrincipalGen_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (u : {v : T.base.V // v ∉ T.ramified}) :
    iwasawaPrincipalGen T u = by
      classical
      exact Pi.single u (valency T.base u.1 : ℤ_[p]⟦X⟧) -
        ∑ e ∈ incidentDarts T.base u.1,
          if h : T.base.tgt e ∉ T.ramified then
            Pi.single (⟨T.base.tgt e, h⟩ : {v : T.base.V // v ∉ T.ramified})
              (padicGroupToPowerSeries p (T.voltage.1 e))
          else 0 := by rfl

/-- Evaluating `iwasawaPrincipalGen T u` at `w` gives `iwasawaUnramifiedMatrix T w u`. -/
@[simp] theorem iwasawaPrincipalGen_apply {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (u w : {v : T.base.V // v ∉ T.ramified}) :
    iwasawaPrincipalGen T u w = iwasawaUnramifiedMatrix T w u := by
  classical
  rw [iwasawaPrincipalGen_def, Pi.sub_apply, Finset.sum_apply, iwasawaUnramifiedMatrix_apply,
    iwasawaMatrix_apply, ramifiedVoltageAdj_apply_of_notMem T w.1 u.2]
  congr 1
  · by_cases huw : u = w
    · subst huw; rw [Pi.single_eq_same, ramifiedValencyMatrix_apply_self_of_notMem T u.2]
    · rw [Pi.single_eq_of_ne (Ne.symm huw),
        ramifiedValencyMatrix_apply_of_ne T (fun h ↦ huw (Subtype.ext h.symm))]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with h htw htw
    · exact absurd (htw ▸ h) w.2
    · rfl
    · rw [show (⟨T.base.tgt e, h⟩ : {v : T.base.V // v ∉ T.ramified}) = w from Subtype.ext htw,
        Pi.single_eq_same]
    · have hne : w ≠ (⟨T.base.tgt e, h⟩ : {v : T.base.V // v ∉ T.ramified}) :=
        fun heq ↦ htw (congrArg Subtype.val heq.symm)
      simp [hne]

/-- `iwasawaPrincipalGen T u` equals the `u`-th column of `iwasawaUnramifiedMatrix T`. -/
theorem iwasawaPrincipalGen_eq_mulVec_single {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)]
    (u : {v : T.base.V // v ∉ T.ramified}) :
    iwasawaPrincipalGen T u =
      (iwasawaUnramifiedMatrix T).mulVecLin (Pi.single u (1 : ℤ_[p]⟦X⟧)) := by
  funext w
  rw [iwasawaPrincipalGen_apply T u w, Matrix.mulVecLin_apply, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply]

/-- The principal submodule `N(X) = ∑_u Λ P_u ⊆ Div_Λ(X_∞^ur)` (`main.tex:3203`). -/
noncomputable def iwasawaPrincipalSubmodule {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : Submodule ℤ_[p]⟦X⟧ (UnramifiedIwasawaDivisor T) :=
  Submodule.span ℤ_[p]⟦X⟧ (Set.range (iwasawaPrincipalGen T))

/-- Unfolded definition of `iwasawaPrincipalSubmodule`. -/
theorem iwasawaPrincipalSubmodule_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] :
    iwasawaPrincipalSubmodule T =
      Submodule.span ℤ_[p]⟦X⟧ (Set.range (iwasawaPrincipalGen T)) := by rfl

/-- `iwasawaPrincipalSubmodule T` coincides with `range (iwasawaUnramifiedMatrix T).mulVecLin`. -/
theorem iwasawaPrincipalSubmodule_eq_range {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] :
    iwasawaPrincipalSubmodule T = LinearMap.range (iwasawaUnramifiedMatrix T).mulVecLin := by
  classical
  rw [iwasawaPrincipalSubmodule_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨Pi.single u 1, (iwasawaPrincipalGen_eq_mulVec_single T u).symm⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x = ∑ u : {v : T.base.V // v ∉ T.ramified}, x u • Pi.single u (1 : ℤ_[p]⟦X⟧) := by
      funext w; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    rw [LinearMap.map_smul, ← iwasawaPrincipalGen_eq_mulVec_single T u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))

/-- The level-`n` relation submodule `N_n(X) = ω_n Div_Λ(X_∞^ur) + N(X)` (`main.tex:3199`). -/
noncomputable def iwasawaLevelSubmodule {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (n : ℕ) : Submodule ℤ_[p]⟦X⟧ (UnramifiedIwasawaDivisor T) :=
  (Iwasawa.omegaSeries p ℤ_[p] n • (⊤ : Submodule ℤ_[p]⟦X⟧ (UnramifiedIwasawaDivisor T))) ⊔
    iwasawaPrincipalSubmodule T

/-- Unfolded definition of `iwasawaLevelSubmodule`. -/
theorem iwasawaLevelSubmodule_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (n : ℕ) :
    iwasawaLevelSubmodule T n =
      (Iwasawa.omegaSeries p ℤ_[p] n • (⊤ : Submodule ℤ_[p]⟦X⟧ (UnramifiedIwasawaDivisor T))) ⊔
        iwasawaPrincipalSubmodule T := by rfl

/-- The unramified Iwasawa module `ℱ(T) = Div_Λ(X_∞^ur) / range (iwasawaUnramifiedMatrix T)`
(`main.tex:3204-3206`). -/
abbrev unramifiedIwasawaModule {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] :=
  UnramifiedIwasawaDivisor T ⧸ LinearMap.range (iwasawaUnramifiedMatrix T).mulVecLin

/-- Canonical `Λ`-linear equivalence between `Div_Λ(X_∞^ur) / N(X)` and
`unramifiedIwasawaModule T`. -/
noncomputable def unramifiedIwasawaModuleEquivDivQuot {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] :
    (UnramifiedIwasawaDivisor T ⧸ iwasawaPrincipalSubmodule T) ≃ₗ[ℤ_[p]⟦X⟧]
      unramifiedIwasawaModule T :=
  Submodule.quotEquivOfEq _ _ (iwasawaPrincipalSubmodule_eq_range T)

/-- Canonical `Λ`-linear equivalence `ℱ(T) ≃ₗ[Λ] (T.base.V → Λ) / M_α (T.base.V → Λ)`
(`main.tex:3206`). -/
noncomputable def unramifiedIwasawaModuleEquivFullCoker {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] :
    unramifiedIwasawaModule T ≃ₗ[ℤ_[p]⟦X⟧]
      ((T.base.V → ℤ_[p]⟦X⟧) ⧸ LinearMap.range (iwasawaMatrix T).mulVecLin) := by
  classical
  let res : (T.base.V → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] UnramifiedIwasawaDivisor T :=
    { toFun := fun f u ↦ f u.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ : (T.base.V → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] unramifiedIwasawaModule T :=
    (Submodule.mkQ (LinearMap.range (iwasawaUnramifiedMatrix T).mulVecLin)).comp res
  have hres_mul : ∀ x : T.base.V → ℤ_[p]⟦X⟧,
      res ((iwasawaMatrix T).mulVecLin x) = (iwasawaUnramifiedMatrix T).mulVecLin (res x) := by
    intro x; funext u
    simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, iwasawaUnramifiedMatrix_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∉ T.ramified)]
    have hram : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ v ∉ T.ramified),
        iwasawaMatrix T u.1 v * x v = 0 := Finset.sum_eq_zero fun v hv ↦ by
      have hvR : v ∈ T.ramified := not_not.mp (Finset.mem_filter.mp hv).2
      have hne : u.1 ≠ v := fun h ↦ u.2 (h ▸ hvR)
      rw [iwasawaMatrix_apply, ramifiedValencyMatrix_apply_of_ne T hne,
        ramifiedVoltageAdj_apply_of_mem T u.1 hvR, sub_self, zero_mul]
    rw [hram, add_zero]
    refine Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ :
        {v : T.base.V // v ∉ T.ramified}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w _ ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨fun v ↦ if hv : v ∉ T.ramified then g ⟨v, hv⟩ else 0,
      congrArg Submodule.Quotient.mk (funext fun u ↦ by simp [res, u.2])⟩
  have hker : LinearMap.ker φ = LinearMap.range (iwasawaMatrix T).mulVecLin := by
    ext y
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨fun ⟨xU, hxU⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨res x, by rw [← hx, hres_mul]⟩⟩
    let x0 : T.base.V → ℤ_[p]⟦X⟧ := fun v ↦ if hv : v ∉ T.ramified then xU ⟨v, hv⟩ else 0
    let d : T.base.V → ℤ_[p]⟦X⟧ :=
      fun v ↦ if v ∈ T.ramified then y v - ((iwasawaMatrix T) *ᵥ x0) v else 0
    refine ⟨x0 + d, ?_⟩
    funext v
    have hmul_d : (iwasawaMatrix T) *ᵥ d = d := by
      funext w
      rw [Matrix.mulVec, dotProduct]
      by_cases hw : w ∈ T.ramified
      · rw [Finset.sum_eq_single w]
        · rw [iwasawaMatrix_apply, ramifiedValencyMatrix_apply_self_of_mem T hw,
            ramifiedVoltageAdj_apply_of_mem T w hw, sub_zero, one_mul]
        · intro j _ hjw
          by_cases hj : j ∈ T.ramified
          · rw [iwasawaMatrix_apply, ramifiedValencyMatrix_apply_of_ne T (Ne.symm hjw),
              ramifiedVoltageAdj_apply_of_mem T w hj, sub_self, zero_mul]
          · simp [d, hj]
        · intro h; exact absurd (Finset.mem_univ w) h
      · simp only [d, hw, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j ∈ T.ramified
          · have hne : w ≠ j := fun h ↦ hw (h ▸ hj)
            rw [iwasawaMatrix_apply, ramifiedValencyMatrix_apply_of_ne T hne,
              ramifiedVoltageAdj_apply_of_mem T w hj, sub_self, zero_mul]
          · simp [hj]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, hmul_d, Pi.add_apply]
    by_cases hv : v ∈ T.ramified
    · simp [d, hv]
    · have hrx0 : res x0 = xU := funext fun u ↦ by simp [res, x0, u.2]
      have hv1 := congrFun (hres_mul x0) ⟨v, hv⟩
      rw [hrx0, hxU] at hv1
      simp only [d, hv, ↓reduceIte, add_zero]
      exact hv1
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)).symm

/-- Canonical `Λ`-linear equivalence `Div_Λ(X_∞^ur) / N_n(X) ≃ₗ[Λ] ℱ(T) / ω_n ℱ(T)`
(`main.tex:3213`). -/
noncomputable def levelSubmoduleQuotEquivQuotSMulTop {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidablePred (· ∈ T.ramified)] (n : ℕ) :
    (UnramifiedIwasawaDivisor T ⧸ iwasawaLevelSubmodule T n) ≃ₗ[ℤ_[p]⟦X⟧]
      QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (unramifiedIwasawaModule T) := by
  let ω : ℤ_[p]⟦X⟧ := Iwasawa.omegaSeries p ℤ_[p] n
  let π₁ : UnramifiedIwasawaDivisor T →ₗ[ℤ_[p]⟦X⟧] unramifiedIwasawaModule T :=
    Submodule.mkQ (LinearMap.range (iwasawaUnramifiedMatrix T).mulVecLin)
  let π₂ : unramifiedIwasawaModule T →ₗ[ℤ_[p]⟦X⟧] QuotSMulTop ω (unramifiedIwasawaModule T) :=
    Submodule.mkQ (ω • (⊤ : Submodule ℤ_[p]⟦X⟧ (unramifiedIwasawaModule T)))
  let π := π₂.comp π₁
  have hker : LinearMap.ker π = iwasawaLevelSubmodule T n := by
    rw [iwasawaLevelSubmodule_def, iwasawaPrincipalSubmodule_eq_range T]
    ext x
    simp only [LinearMap.mem_ker, π, π₁, π₂, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_sup, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [Submodule.mkQ_apply] at hq
      have hsub : x - ω • y ∈ LinearMap.range (iwasawaUnramifiedMatrix T).mulVecLin := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_smul, hq, sub_self]
      exact ⟨ω • y, ⟨y, rfl⟩, x - ω • y, hsub, add_sub_cancel _ _⟩
    · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
      refine ⟨Submodule.Quotient.mk y, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero _).mpr hz, add_zero]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (π.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)))

/-- The Picard Iwasawa module `Pic_Λ(T) = Λ^{|V|} / (D' - B) Λ^{|V|}` (`main.tex:3235, 3257`). -/
abbrev picardIwasawaModule {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] :=
  (T.base.V → ℤ_[p]⟦X⟧) ⧸ LinearMap.range (modifiedIwasawaMatrix T).mulVecLin

/-- Degree-modulo-`X` augmentation homomorphism `Pic_Λ(T) →ₗ[Λ] Λ / (X)`. -/
noncomputable def picardDegreeMap {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] :
    picardIwasawaModule T →ₗ[ℤ_[p]⟦X⟧] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) := by
  let sumLin : (T.base.V → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ :=
    { toFun := fun f ↦ ∑ v : T.base.V, f v
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun r f ↦ by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] }
  let aug : (T.base.V → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) :=
    (Ideal.Quotient.mkₐ ℤ_[p]⟦X⟧ (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})).toLinearMap.comp sumLin
  refine Submodule.liftQ (LinearMap.range (modifiedIwasawaMatrix T).mulVecLin) aug ?_
  rintro _ ⟨x, rfl⟩
  classical
  simp only [LinearMap.mem_ker, aug, sumLin, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, Matrix.mulVecLin_apply]
  have hsum : ∑ i : T.base.V, ((modifiedIwasawaMatrix T) *ᵥ x) i =
      ∑ j : T.base.V, (∑ i : T.base.V, modifiedIwasawaMatrix T i j) * x j := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_mul]
  suffices hcol : PowerSeries.constantCoeff (∑ i : T.base.V, modifiedIwasawaMatrix T i j) = 0 by
    rw [hcol, zero_mul]
  by_cases hj : j ∈ T.ramified
  · have hcol_eq : ∑ i : T.base.V, modifiedIwasawaMatrix T i j = PowerSeries.X := by
      rw [Finset.sum_eq_single j]
      · rw [modifiedIwasawaMatrix_apply, modifiedDegreeMatrix_apply_self_of_mem T hj,
          ramifiedVoltageAdj_apply_of_mem T j hj, sub_zero]
      · intro i _ hij
        rw [modifiedIwasawaMatrix_apply, modifiedDegreeMatrix_apply_of_ne T hij,
          ramifiedVoltageAdj_apply_of_mem T i hj, sub_self]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hcol_eq, PowerSeries.constantCoeff_X]
  · simp_rw [modifiedIwasawaMatrix_apply, ramifiedVoltageAdj_apply_of_notMem T _ hj,
      Finset.sum_sub_distrib]
    have hdiag : ∑ i : T.base.V, modifiedDegreeMatrix T i j = (valency T.base j : ℤ_[p]⟦X⟧) := by
      rw [Finset.sum_eq_single j]
      · exact modifiedDegreeMatrix_apply_self_of_notMem T hj
      · intro i _ hij; exact modifiedDegreeMatrix_apply_of_ne T hij
      · intro h; exact absurd (Finset.mem_univ j) h
    have hadj : ∑ i : T.base.V, ∑ e ∈ (incidentDarts T.base j).filter (fun e ↦ T.base.tgt e = i),
        padicGroupToPowerSeries p (T.voltage.1 e) =
        ∑ e ∈ incidentDarts T.base j, padicGroupToPowerSeries p (T.voltage.1 e) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hdiag, hadj, map_sub, map_natCast, map_sum]
    simp [constantCoeff_padicGroupToPowerSeries, valency_def]

/-- The Jacobian Iwasawa module `Jac_Λ(T) = ker (picardDegreeMap T)` (`main.tex:3346`). -/
noncomputable abbrev jacobianIwasawaModule {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] :=
  LinearMap.ker (picardDegreeMap T)

/-- `picardDegreeMap T` is surjective whenever `T.base.V` is nonempty. -/
theorem picardDegreeMap_surjective {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [Nonempty T.base.V] :
    Function.Surjective (picardDegreeMap T) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty T.base.V›
  intro q
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨Submodule.Quotient.mk (Pi.single v₀ f : T.base.V → ℤ_[p]⟦X⟧), ?_⟩
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
    (∑ v : T.base.V, (Pi.single v₀ f : T.base.V → ℤ_[p]⟦X⟧) v) = Ideal.Quotient.mk _ f
  simp

theorem picardDegreeMap_mk_single {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [Fintype T.base.E] [DecidableEq T.base.V] (v : T.base.V) (f : ℤ_[p]⟦X⟧) :
    picardDegreeMap T (Submodule.Quotient.mk (Pi.single v f)) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) f := by
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
    (∑ w : T.base.V, (Pi.single v f : T.base.V → ℤ_[p]⟦X⟧) w) = Ideal.Quotient.mk _ f
  simp

/-- When `T.base` is connected and `T.ramified` is nonempty, `unramifiedIwasawaModule T` is
`Λ`-torsion with characteristic ideal generated by `(iwasawaMatrix T).det`, and its `μ`- and
`λ`-invariants match the Weierstrass invariants of `(iwasawaMatrix T).det`. -/
theorem unramifiedIwasawaModule_torsion_and_charIdeal {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (unramifiedIwasawaModule T) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (unramifiedIwasawaModule T) =
        Ideal.span {(iwasawaMatrix T).det} ∧
      (TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) : ℕ∞) =
        (iwasawaMatrix T).det.muInvariant ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) =
        (iwasawaMatrix T).det.lambdaInvariant := by
  have hdet : (iwasawaUnramifiedMatrix T).det ≠ 0 := by
    rw [← det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix]
    exact det_iwasawaMatrix_ne_zero T hconn hR
  simpa only [← det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix] using
    square_coker_iwasawa_invariants (iwasawaUnramifiedMatrix T) hdet

/-- Weierstrass factorization `det(M_α) = p ^ μ * U(X) * f(X)` matching `main.tex:3095-3098`. -/
theorem det_iwasawaMatrix_weierstrass_factorization {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) :
    ∃ (f : Polynomial ℤ_[p]) (u : ℤ_[p]⟦X⟧ˣ),
      f.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      f.natDegree = TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) ∧
      (iwasawaMatrix T).det =
        PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p]
          (unramifiedIwasawaModule T)) * (u : ℤ_[p]⟦X⟧) * (f : ℤ_[p]⟦X⟧) := by
  obtain ⟨_, _, hmu, hlam⟩ := unramifiedIwasawaModule_torsion_and_charIdeal T hconn hR
  obtain ⟨m, f, u, hm, hdeg, hf, heq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit PadicInt.irreducible_p
      (det_iwasawaMatrix_ne_zero T hconn hR)
  have hm_eq : m = TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) := by
    exact_mod_cast (hm.symm.trans hmu.symm)
  exact ⟨f, u, hf, hdeg.trans hlam.symm, hm_eq ▸ heq⟩

/-- When `T.base` is connected and `T.ramified` is nonempty, `picardIwasawaModule T` is `Λ`-torsion
with characteristic ideal `(det(D' - B)) = (X ^ |R| * det(M_α))`. -/
theorem picardIwasawaModule_torsion_and_charIdeal {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (picardIwasawaModule T) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardIwasawaModule T) =
        Ideal.span {(modifiedIwasawaMatrix T).det} ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardIwasawaModule T) =
        Ideal.span {PowerSeries.X ^ T.ramified.ncard * (iwasawaMatrix T).det} := by
  have hdet_eq : (modifiedIwasawaMatrix T).det =
      PowerSeries.X ^ T.ramified.ncard * (iwasawaMatrix T).det := by
    rw [det_modifiedIwasawaMatrix_eq_X_pow_mul, Nat.card_coe_set_eq]
  have hdet_ne : (modifiedIwasawaMatrix T).det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (det_iwasawaMatrix_ne_zero T hconn hR)
  obtain ⟨hTors, hchar, _, _⟩ := square_coker_iwasawa_invariants (modifiedIwasawaMatrix T) hdet_ne
  exact ⟨hTors, hchar, hdet_eq ▸ hchar⟩

/-- Exact relation `Char_Λ(Pic_Λ(T)) = (X) * Char_Λ(Jac_Λ(T))` and Iwasawa invariants of
`Jac_Λ(T)` (`main.tex:3346`). -/
theorem jacobianIwasawaModule_charIdeal_and_invariants {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) :
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (picardIwasawaModule T) =
        Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} *
          TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (jacobianIwasawaModule T) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (jacobianIwasawaModule T) =
        Ideal.span {PowerSeries.X ^ (T.ramified.ncard - 1) * (iwasawaMatrix T).det} ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (jacobianIwasawaModule T) =
        TauCeti.Iwasawa.muInvariant ℤ_[p] (unramifiedIwasawaModule T) ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (jacobianIwasawaModule T) =
        TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (unramifiedIwasawaModule T) +
          (T.ramified.ncard - 1) := by
  have : Nonempty T.base.V := ⟨hR.some⟩
  obtain ⟨hPicTors, _, hPicChar⟩ := picardIwasawaModule_torsion_and_charIdeal T hconn hR
  obtain ⟨_, _, hUmu, hUlam⟩ := unramifiedIwasawaModule_torsion_and_charIdeal T hconn hR
  have hex : Function.Exact (jacobianIwasawaModule T).subtype (picardDegreeMap T) :=
    LinearMap.exact_subtype_ker_map (picardDegreeMap T)
  have hchar_mul := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hPicTors hex
    (Submodule.subtype_injective _) (picardDegreeMap_surjective T)
  rw [TauCeti.Iwasawa.charIdeal_quotient_span_singleton PowerSeries.X_ne_zero,
    mul_comm] at hchar_mul
  have hRpos : 1 ≤ T.ramified.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite T.ramified)).mpr hR)
  have hJacChar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (jacobianIwasawaModule T) =
      Ideal.span {PowerSeries.X ^ (T.ramified.ncard - 1) * (iwasawaMatrix T).det} := by
    have hEq : Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} *
          TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (jacobianIwasawaModule T) =
        Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} *
          Ideal.span {PowerSeries.X ^ (T.ramified.ncard - 1) * (iwasawaMatrix T).det} := by
      rw [← hchar_mul, hPicChar, Ideal.span_singleton_mul_span_singleton, ← mul_assoc,
        ← pow_succ', Nat.sub_add_cancel hRpos]
    obtain ⟨g, hg⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal (A := ℤ_[p]⟦X⟧)
      (M := jacobianIwasawaModule T)).principal
    rw [hg, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton] at hEq
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hEq
    rw [hg, Ideal.span_singleton_eq_span_singleton]
    exact ⟨v, mul_left_cancel₀ PowerSeries.X_ne_zero (by simpa [mul_assoc] using hv)⟩
  have hJacTors : Module.IsTorsion ℤ_[p]⟦X⟧ (jacobianIwasawaModule T) := fun ⟨x, _⟩ ↦ by
    obtain ⟨a, ha⟩ := @hPicTors x
    exact ⟨a, Subtype.ext ha⟩
  have hf_ne : PowerSeries.X ^ (T.ramified.ncard - 1) * (iwasawaMatrix T).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (det_iwasawaMatrix_ne_zero T hconn hR)
  obtain ⟨hJmu, hJlam⟩ := mu_lambda_of_charIdeal_eq_span_singleton hJacTors hf_ne hJacChar
  rw [PowerSeries.muInvariant_mul, powerSeries_muInvariant_X_pow, zero_add] at hJmu
  rw [PowerSeries.lambdaInvariant_mul (pow_ne_zero _ PowerSeries.X_ne_zero)
    (det_iwasawaMatrix_ne_zero T hconn hR), powerSeries_lambdaInvariant_X_pow] at hJlam
  exact ⟨hchar_mul, hJacChar, by exact_mod_cast hJmu.trans hUmu.symm,
    by rw [hJlam, hUlam, add_comm]⟩

end IwasawaModules

end Papers.arxiv_2508_15677
