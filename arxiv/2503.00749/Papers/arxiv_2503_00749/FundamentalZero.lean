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

public import PaperLib.Algebra.Lie.SymplecticCartan
public import Papers.arxiv_2503_00749.ShenLarsson
public import TauCeti.Algebra.Lie.HighestWeight.Verma

import PaperLib.Algebra.MvPolynomial.SubspaceEval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.HighestWeight.Trivial

/-!
# Shen–Larsson Extensions of the Trivial Fundamental Module

This module formalizes Section 4.1 (`Proposition \label{prop1}` and its proof) of
Vyacheslav Futorny and Santanu Tantubay, *Representations of Hamiltonian Lie algebras*
(`arXiv:2503.00749v3`, `Type_H.tex`, lines 282–305), under standard
Lean axioms.

For a trivial `sp (Fin n) ℂ`-module `V` of dimension `1` (in particular, the zeroth fundamental
representation `V(δ₀) = TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)`), we
determine when the Shen–Larsson `HamiltonianLie n`-module `F^{α, β}(V) = ShenLarsson n α β V` is
irreducible:

1. **Lattice case (`α = intToComplex m ∈ ℤ^{2n}`)**: the homogeneous subspace
   `trivialLatticeSubmodule hα` concentrated in degree `-m` (`ℂ(1 ⊗ t^{-α})`) is a nonzero proper
   `HamiltonianLie n`-submodule when `0 < n`, proving reducibility of `F^{α, β}(V)`, and the
   quotient `ShenLarsson n α β V ⧸ trivialLatticeSubmodule hα` is irreducible.
2. **Non-lattice case (`α ∉ Set.range intToComplex`)**: combining first-order Hamiltonian shifts
   `hᵣ` when `(r̄, k + α) ≠ 0` with second-order polynomial operators `h_{r - s} hₛ` (`g₂(s)`) and
   Vandermonde coefficient extraction when `(r̄, k + α) = 0`, every nonzero submodule contains
   every weight slice, proving irreducibility of `F^{α, β}(V)`.
3. **Complete criterion (`Proposition \label{prop1}`)**: for `0 < n`, `F^{α, β}(V(δ₀))` is
   irreducible over `HamiltonianLie n` if and only if `α ∉ Set.range intToComplex`.

## Main declarations

* `Papers.arxiv_2503_00749.lie_hamGen_tmulMonomial_of_isTrivial`: simplified action of
  `hamGen n r` on `tmulMonomial v s` when `V` is a trivial `sp (Fin n) ℂ`-module.
* `Papers.arxiv_2503_00749.trivialLatticeSubmodule`,
  `Papers.arxiv_2503_00749.mem_trivialLatticeSubmodule_iff`,
  `Papers.arxiv_2503_00749.tmulMonomial_neg_mem_trivialLatticeSubmodule`,
  `Papers.arxiv_2503_00749.weightSlice_trivialLatticeSubmodule_neg`,
  `Papers.arxiv_2503_00749.weightSlice_trivialLatticeSubmodule_of_ne`,
  `Papers.arxiv_2503_00749.trivialLatticeSubmodule_ne_bot`,
  `Papers.arxiv_2503_00749.trivialLatticeSubmodule_ne_top`,
  `Papers.arxiv_2503_00749.not_isIrreducible_shenLarsson_of_isTrivial_of_mem_range`,
  `Papers.arxiv_2503_00749.isIrreducible_quotient_trivialLatticeSubmodule`: the `1`-dimensional
  lattice submodule `ℂ(1 ⊗ t^{-m})` for `α = intToComplex m`, reducibility of `F^{α, β}(V)`, and
  irreducibility of the quotient module.
* `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_of_isTrivial_of_notMem_range`,
  `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_of_isTrivial_iff`: irreducibility for
  `α ∉ Set.range intToComplex` and the necessary and sufficient criterion on `1`-dimensional
  trivial `sp (Fin n) ℂ`-modules.
* `Papers.arxiv_2503_00749.isTrivial_irreducibleQuotient_fundWeightZero`,
  `Papers.arxiv_2503_00749.instIsTrivialIrreducibleQuotientFundWeightZero`,
  `Papers.arxiv_2503_00749.finrank_irreducibleQuotient_fundWeightZero`,
  `Papers.arxiv_2503_00749.nonempty_equiv_fundWeightZero_iff`,
  `Papers.arxiv_2503_00749.isIrreducible_quotient_trivialLatticeSubmodule_fundWeightZero`,
  `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_fundWeightZero_iff`,
  `Papers.arxiv_2503_00749.isIrreducible_shenLarsson_of_equiv_fundWeightZero_iff`:
  specialization to `V(δ₀)` and transport along `sp (Fin n) ℂ`-module isomorphisms.

## Source correspondence

In `Type_H.tex` (`arXiv:2503.00749v3`):
* Section 4.1, Proposition `\label{prop1}` (lines 285–292):
  `isIrreducible_shenLarsson_of_isTrivial_iff`, `isIrreducible_shenLarsson_fundWeightZero_iff`,
  `isIrreducible_shenLarsson_of_equiv_fundWeightZero_iff`.
* Proof of Proposition `\label{prop1}`, lattice case and irreducible quotient (line 294):
  `trivialLatticeSubmodule`, `trivialLatticeSubmodule_ne_bot`, `trivialLatticeSubmodule_ne_top`,
  `not_isIrreducible_shenLarsson_of_isTrivial_of_mem_range`,
  `isIrreducible_quotient_trivialLatticeSubmodule`,
  `isIrreducible_quotient_trivialLatticeSubmodule_fundWeightZero`.
* Proof of Proposition `\label{prop1}`, non-lattice irreducibility via `g₂(s)` and Lemma
  `\label{la}` (lines 295–304): `isIrreducible_shenLarsson_of_isTrivial_of_notMem_range`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_00749

open Matrix LieAlgebra.Symplectic

/-! ### 1. Shen–Larsson Action and Quadratic Polynomial Extraction on Trivial `sp`-Modules -/

section TrivialAction

variable {n : ℕ} {α β : Fin n ⊕ Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]

/-- On a trivial `sp (Fin n) ℂ`-module `V`, the rank-one symplectic matrix term vanishes and
`hamGen n r` acts on `v ⊗ tˢ` purely by scalar multiplication by `(r̄, s + α)` and degree shift
`r + s`. -/
theorem lie_hamGen_tmulMonomial_of_isTrivial [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    (r s : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n r, tmulMonomial (n := n) (α := α) (β := β) v s⁆ =
      (intToComplex (sympBar r) ⬝ᵥ (intToComplex s + α)) • tmulMonomial v (r + s) := by
  rw [lie_hamGen_tmulMonomial, LieModule.IsTrivial.trivial, add_zero, tmulMonomial_smul]

/-- Iterated action `⁅h_{r - s}, ⁅hₛ, v ⊗ tᵏ⁆⁆` on a trivial `sp (Fin n) ℂ`-module when
`(r̄, k + α) = 0`, realizing the quadratic scalar operator
`g₂(s) · v = -(s̄, k + r + α)(s̄, k + α) • v` in degree `k + r`. -/
private lemma lie_hamGen_sub_lie_hamGen_of_isTrivial [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    {k r : Fin n ⊕ Fin n → ℤ}
    (horth : intToComplex (sympBar r) ⬝ᵥ (intToComplex k + α) = 0)
    (s : Fin n ⊕ Fin n → ℤ) (v : V) :
    ⁅hamGen n (r - s), ⁅hamGen n s, tmulMonomial (n := n) (α := α) (β := β) v k⁆⁆ =
      (-((intToComplex (sympBar s) ⬝ᵥ (intToComplex (k + r) + α)) *
        (intToComplex (sympBar s) ⬝ᵥ (intToComplex k + α)))) • tmulMonomial v (k + r) := by
  rw [lie_hamGen_tmulMonomial_of_isTrivial, lie_smul, lie_hamGen_tmulMonomial_of_isTrivial,
    smul_smul]
  have hexp : r - s + (s + k) = k + r := by abel
  rw [hexp]
  congr 1
  have hfirst :
      intToComplex (sympBar (r - s)) ⬝ᵥ (intToComplex (s + k) + α) =
        -(intToComplex (sympBar s) ⬝ᵥ (intToComplex (k + r) + α)) := by
    have hskew : sympBar (intToComplex r) ⬝ᵥ intToComplex s =
        -(sympBar (intToComplex s) ⬝ᵥ intToComplex r) :=
      dotProduct_sympBar_skew (intToComplex r) (intToComplex s)
    simp only [sympBar_sub, intToComplex_sub, intToComplex_add, intToComplex_sympBar,
      sub_dotProduct, dotProduct_add, hskew, dotProduct_sympBar_self]
    rw [intToComplex_sympBar r, dotProduct_add] at horth
    linear_combination horth
  rw [hfirst]
  ring

/-- Homogeneous linear polynomial `∑ᵢ -(ūᵢ) Xᵢ` whose evaluation at `intToComplex s` equals
`(s̄, u)`. -/
private noncomputable def sympLinearPoly (u : Fin n ⊕ Fin n → ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ i : Fin n ⊕ Fin n, MvPolynomial.monomial (Finsupp.single i 1) (-(sympBar u i))

private lemma eval_sympLinearPoly (u : Fin n ⊕ Fin n → ℂ) (s : Fin n ⊕ Fin n → ℤ) :
    MvPolynomial.eval (fun j ↦ (s j : ℂ)) (sympLinearPoly u) =
      intToComplex (sympBar s) ⬝ᵥ u := by
  have hx : (fun j : Fin n ⊕ Fin n ↦ (s j : ℂ)) = intToComplex s :=
    funext fun j ↦ (intToComplex_apply s j).symm
  rw [hx, sympLinearPoly, map_sum]
  have hterm : ∀ i : Fin n ⊕ Fin n,
      MvPolynomial.eval (intToComplex s) (MvPolynomial.monomial (Finsupp.single i 1)
        (-(sympBar u i))) = -(sympBar u i * intToComplex s i) := fun i ↦ by
    simp [MvPolynomial.eval_monomial]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← dotProduct, ← dotProduct_sympBar_skew, ← intToComplex_sympBar]

private lemma sympLinearPoly_ne_zero {u : Fin n ⊕ Fin n → ℂ} (hu : u ≠ 0) :
    sympLinearPoly u ≠ 0 := by
  have hbar : sympBar u ≠ 0 := fun h0 ↦ hu (sympBar_eq_zero_iff.mp h0)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hbar
  intro hp
  have hc : (sympLinearPoly u).coeff (Finsupp.single j 1) = 0 := by rw [hp]; rfl
  rw [sympLinearPoly, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hc
  have hterm : ∀ i : Fin n ⊕ Fin n,
      (MvPolynomial.monomial (Finsupp.single i 1) (-(sympBar u i))).coeff
        (Finsupp.single j 1) =
        if i = j then -(sympBar u i) else 0 := fun i ↦ by
    rw [MvPolynomial.coeff_monomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦
        hij (Finsupp.single_left_inj one_ne_zero |>.mp h)
      simp [hij, hne]
  simp_rw [hterm] at hc
  rw [Finset.sum_ite_eq' Finset.univ j,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h), neg_eq_zero] at hc
  exact hj hc

/-- **Weight-slice propagation on trivial `sp`-modules**: if `v ∈ weightSlice P k` for a
`HamiltonianLie n`-submodule `P ≤ ShenLarsson n α β V`, and both `k + α ≠ 0` and `k' + α ≠ 0`,
then `v ∈ weightSlice P k'`. -/
private lemma mem_weightSlice_of_mem_weightSlice_of_isTrivial
    [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    {P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)}
    {k k' : Fin n ⊕ Fin n → ℤ} {v : V} (hv : v ∈ weightSlice P k)
    (hk : intToComplex k + α ≠ 0) (hk' : intToComplex k' + α ≠ 0) :
    v ∈ weightSlice P k' := by
  let r : Fin n ⊕ Fin n → ℤ := k' - k
  have hkr : k + r = k' := add_sub_cancel k k'
  have hrk : r + k = k' := sub_add_cancel k' k
  by_cases horth : intToComplex (sympBar r) ⬝ᵥ (intToComplex k + α) = 0
  · let p : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
      -(sympLinearPoly (intToComplex (k + r) + α) * sympLinearPoly (intToComplex k + α))
    have hp_ne : p ≠ 0 := neg_ne_zero.mpr <| mul_ne_zero
      (sympLinearPoly_ne_zero (hkr.symm ▸ hk')) (sympLinearPoly_ne_zero hk)
    have hex_coeff : ∃ a : (Fin n ⊕ Fin n) →₀ ℕ, p.coeff a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp_ne (AddMonoidAlgebra.ext (Finsupp.ext hall))
    obtain ⟨a, ha⟩ := hex_coeff
    have heval_mem : ∀ s : Fin n ⊕ Fin n → ℤ,
        (∑ _i ∈ ({()} : Finset Unit),
          MvPolynomial.eval (fun j ↦ (s j : ℂ)) p • v) ∈ weightSlice P (k + r) := by
      intro s
      rw [Finset.sum_singleton]
      have hpeval : MvPolynomial.eval (fun j ↦ (s j : ℂ)) p =
          -((intToComplex (sympBar s) ⬝ᵥ (intToComplex (k + r) + α)) *
            (intToComplex (sympBar s) ⬝ᵥ (intToComplex k + α))) := by
        simp only [p, map_neg, map_mul, eval_sympLinearPoly]
      rw [hpeval, mem_weightSlice, tmulMonomial_smul,
        ← lie_hamGen_sub_lie_hamGen_of_isTrivial horth s v]
      exact P.lie_mem (P.lie_mem (mem_weightSlice.mp hv))
    have hcoeff_mem : p.coeff a • v ∈ weightSlice P (k + r) := by
      simpa using MvPolynomial.sum_coeff_smul_mem_of_forall_eval_int_mem
        ({()} : Finset Unit) (fun _ ↦ p) (fun _ ↦ v) heval_mem a
    have hv_mem := (weightSlice P (k + r)).smul_mem (p.coeff a)⁻¹ hcoeff_mem
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul, hkr] at hv_mem
  · have h1 : ⁅hamGen n r, tmulMonomial (n := n) (α := α) (β := β) v k⁆ ∈ P :=
      P.lie_mem (mem_weightSlice.mp hv)
    rw [lie_hamGen_tmulMonomial_of_isTrivial, hrk, ← tmulMonomial_smul] at h1
    have h2 : (intToComplex (sympBar r) ⬝ᵥ (intToComplex k + α)) • v ∈ weightSlice P k' :=
      mem_weightSlice.mpr h1
    have h3 := (weightSlice P k').smul_mem
      (intToComplex (sympBar r) ⬝ᵥ (intToComplex k + α))⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ horth, one_smul] at h3

private lemma submodule_eq_top_of_ne_zero_mem_of_finrank_eq_one
    (hdim : Module.finrank ℂ V = 1) {S : Submodule ℂ V} {v : V} (hv0 : v ≠ 0) (hvS : v ∈ S) :
    S = ⊤ := by
  have : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by omega)
  have hle₁ : 1 ≤ Module.finrank ℂ S := by
    rw [← finrank_span_singleton (K := ℂ) hv0]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem v S).mpr hvS)
  have hle₂ : Module.finrank ℂ S ≤ 1 := hdim ▸ Submodule.finrank_le S
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-! ### 2. Lattice Case (`α ∈ ℤ^{2n}`): Proper Submodule and Irreducible Quotient -/

private noncomputable def trivialLatticeSubspace (m : Fin n ⊕ Fin n → ℤ) :
    Submodule ℂ (ShenLarsson n α β V) where
  carrier := {x | ∀ r ≠ -m, shenLarssonCoord x r = 0}
  zero_mem' := fun r _ ↦ shenLarssonCoord_zero r
  add_mem' := fun {x y} hx hy r hr ↦ by rw [shenLarssonCoord_add, hx r hr, hy r hr, add_zero]
  smul_mem' := fun c {x} hx r hr ↦ by rw [shenLarssonCoord_smul, hx r hr, smul_zero]

/-- For `α = intToComplex m` and a trivial `sp (Fin n) ℂ`-module `V`, the homogeneous subspace
`{x | ∀ r ≠ -m, shenLarssonCoord x r = 0}` (`V ⊗ t^{-m}`) is a `HamiltonianLie n`-submodule of
`ShenLarsson n α β V`, annihilated by every `hamGen n r` and preserved by every `degGen n i`. -/
noncomputable def trivialLatticeSubmodule [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) :
    LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V) where
  toSubmodule := trivialLatticeSubspace m
  lie_mem := fun {D x} hx ↦ by
    have hx_eq : x = tmulMonomial (shenLarssonCoord x (-m)) (-m) := by
      conv_lhs => rw [← sum_tmulMonomial_shenLarssonCoord x]
      classical
      by_cases hmem : -m ∈ (shenLarssonCoordEquiv x).support
      · exact Finset.sum_eq_single (-m)
          (fun r _ hrm ↦ by rw [hx r hrm, tmulMonomial_zero])
          (fun hnot ↦ absurd hmem hnot)
      · rw [Finset.sum_eq_zero fun r hr ↦ by
          rw [hx r (fun h ↦ hmem (h ▸ hr)), tmulMonomial_zero]]
        have h0 : shenLarssonCoord x (-m) = 0 :=
          shenLarssonCoord_def x (-m) ▸ Finsupp.notMem_support_iff.mp hmem
        rw [h0, tmulMonomial_zero]
    rw [hx_eq]
    set v := shenLarssonCoord x (-m)
    change ⁅D, tmulMonomial v (-m)⁆ ∈ trivialLatticeSubspace (α := α) (β := β) m
    have hD : D ∈ Submodule.span ℂ (Set.range (hamiltonianBasis n)) := by
      rw [(hamiltonianBasis n).span_eq]; trivial
    refine Submodule.span_induction (p := fun D _ ↦
      ⁅D, tmulMonomial v (-m)⁆ ∈ trivialLatticeSubspace (α := α) (β := β) m) ?_ ?_ ?_ ?_ hD
    · rintro _ ⟨b, rfl⟩
      rcases b with ⟨r, _⟩ | i
      · have hzero : intToComplex (-m) + α = 0 := by
          rw [hα, ← intToComplex_add, neg_add_cancel, intToComplex_zero]
        rw [hamiltonianBasis_inl, lie_hamGen_tmulMonomial_of_isTrivial, hzero,
          dotProduct_zero, zero_smul]
        exact (trivialLatticeSubspace m).zero_mem
      · rw [hamiltonianBasis_inr, lie_degGen_tmulMonomial]
        refine (trivialLatticeSubspace m).smul_mem _ fun r hr ↦ ?_
        rw [shenLarssonCoord_tmulMonomial, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr]
    · simp only [zero_lie]; exact (trivialLatticeSubspace m).zero_mem
    · intro _ _ _ _ h₁ h₂; rw [add_lie]; exact (trivialLatticeSubspace m).add_mem h₁ h₂
    · intro c _ _ h₁; rw [smul_lie]; exact (trivialLatticeSubspace m).smul_mem c h₁

/-- Membership in `trivialLatticeSubmodule hα` is equivalent to vanishing of all coordinates
outside degree `-m`. -/
@[simp] theorem mem_trivialLatticeSubmodule_iff [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) {x : ShenLarsson n α β V} :
    x ∈ trivialLatticeSubmodule (V := V) (β := β) hα ↔ ∀ r ≠ -m, shenLarssonCoord x r = 0 :=
  Iff.rfl

/-- Every homogeneous element `v ⊗ t^{-m}` of degree `-m` belongs to
`trivialLatticeSubmodule hα`. -/
theorem tmulMonomial_neg_mem_trivialLatticeSubmodule [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) (v : V) :
    tmulMonomial (n := n) (α := α) (β := β) v (-m) ∈ trivialLatticeSubmodule hα := by
  rw [mem_trivialLatticeSubmodule_iff]
  intro r hr
  rw [shenLarssonCoord_tmulMonomial, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr]

/-- The `-m`-th weight slice of `trivialLatticeSubmodule hα` is all of `V`. -/
@[simp] theorem weightSlice_trivialLatticeSubmodule_neg [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) :
    weightSlice (trivialLatticeSubmodule (V := V) (β := β) hα) (-m) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  exact mem_weightSlice.mpr (tmulMonomial_neg_mem_trivialLatticeSubmodule hα v)

/-- Every weight slice of `trivialLatticeSubmodule hα` away from `-m` is trivial (`⊥`). -/
theorem weightSlice_trivialLatticeSubmodule_of_ne [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    {m r : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) (hr : r ≠ -m) :
    weightSlice (trivialLatticeSubmodule (V := V) (β := β) hα) r = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have h0 := (mem_trivialLatticeSubmodule_iff hα).mp (mem_weightSlice.mp hv) r hr
  simpa using h0

/-- When `V` is nontrivial, `trivialLatticeSubmodule hα` is nonzero. -/
theorem trivialLatticeSubmodule_ne_bot [LieModule.IsTrivial (sp (Fin n) ℂ) V] [Nontrivial V]
    {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) :
    trivialLatticeSubmodule (V := V) (β := β) hα ≠ ⊥ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  intro hbot
  have hmem : tmulMonomial (n := n) (α := α) (β := β) v (-m) ∈
      trivialLatticeSubmodule hα :=
    tmulMonomial_neg_mem_trivialLatticeSubmodule hα v
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have hc := congrArg (fun y ↦ shenLarssonCoord y (-m)) hmem
  simpa using hv (by simpa using hc)

/-- When `0 < n` and `V` is nontrivial, `trivialLatticeSubmodule hα` is a proper submodule of
`ShenLarsson n α β V`. -/
theorem trivialLatticeSubmodule_ne_top (hn : 0 < n) [LieModule.IsTrivial (sp (Fin n) ℂ) V]
    [Nontrivial V] {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) :
    trivialLatticeSubmodule (V := V) (β := β) hα ≠ ⊤ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let r₀ : Fin n ⊕ Fin n → ℤ := Pi.single (.inl ⟨0, hn⟩) 1 - m
  have hr₀ : r₀ ≠ -m := fun h ↦ by
    have hval := congrFun h (.inl ⟨0, hn⟩)
    simp [r₀] at hval
  intro htop
  have hmem : tmulMonomial (n := n) (α := α) (β := β) v r₀ ∈
      trivialLatticeSubmodule hα := by
    rw [htop]; trivial
  have hc := (mem_trivialLatticeSubmodule_iff hα).mp hmem r₀ hr₀
  simp only [shenLarssonCoord_tmulMonomial, ↓reduceIte] at hc
  exact hv hc

/-- When `0 < n` and `α ∈ Set.range intToComplex`, `ShenLarsson n α β V` is reducible (not
irreducible) for every trivial `sp (Fin n) ℂ`-module `V`. -/
theorem not_isIrreducible_shenLarsson_of_isTrivial_of_mem_range (hn : 0 < n)
    [LieModule.IsTrivial (sp (Fin n) ℂ) V] (hα : α ∈ Set.range intToComplex) :
    ¬ LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) := by
  by_cases hV : Nontrivial V
  · rcases hα with ⟨m, hm⟩
    intro hirr
    rcases hirr.eq_bot_or_eq_top (trivialLatticeSubmodule (V := V) (β := β) hm.symm) with hb | ht
    · exact trivialLatticeSubmodule_ne_bot hm.symm hb
    · exact trivialLatticeSubmodule_ne_top hn hm.symm ht
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    intro hirr
    have : Subsingleton (ShenLarsson n α β V) :=
      ⟨fun x y ↦ shenLarssonCoordEquiv.injective (Finsupp.ext fun _ ↦ Subsingleton.elim _ _)⟩
    exact hirr.bot_ne_top (Subsingleton.elim _ _)

/-- When `0 < n`, `V` is a `1`-dimensional trivial `sp (Fin n) ℂ`-module, and
`α = intToComplex m`, the quotient `ShenLarsson n α β V ⧸ trivialLatticeSubmodule hα` is an
irreducible `HamiltonianLie n`-module. -/
theorem isIrreducible_quotient_trivialLatticeSubmodule (hn : 0 < n)
    [LieModule.IsTrivial (sp (Fin n) ℂ) V] (hdim : Module.finrank ℂ V = 1)
    {m : Fin n ⊕ Fin n → ℤ} (hα : α = intToComplex m) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n)
      (ShenLarsson n α β V ⧸ trivialLatticeSubmodule (V := V) (β := β) hα) := by
  let L₀ := trivialLatticeSubmodule (V := V) (β := β) hα
  let π := LieSubmodule.Quotient.mk' L₀
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
  have hne_top : L₀ ≠ ⊤ := trivialLatticeSubmodule_ne_top hn hα
  have hquot_nontriv : Nontrivial (ShenLarsson n α β V ⧸ L₀) := by
    have hex : ∃ x : ShenLarsson n α β V, x ∉ L₀ := by
      by_contra hall; push Not at hall
      exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨x, hx⟩ := hex
    exact ⟨π x, 0, fun h0 ↦ hx ((LieSubmodule.Quotient.mk_eq_zero L₀).mp h0)⟩
  have hsub_nontriv :
      Nontrivial (LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V ⧸ L₀)) := by
    obtain ⟨y, hy⟩ := exists_ne (0 : ShenLarsson n α β V ⧸ L₀)
    refine ⟨⊥, ⊤, fun hbt ↦ hy ?_⟩
    have hy_top : y ∈ (⊤ : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V ⧸ L₀)) :=
      trivial
    rwa [← hbt, LieSubmodule.mem_bot] at hy_top
  have hshift_ne : ∀ s : Fin n ⊕ Fin n → ℤ, s ≠ -m → intToComplex s + α ≠ 0 := fun s hsm h0 ↦
    hsm <| eq_neg_of_add_eq_zero_left <| intToComplex_injective <| by
      rw [intToComplex_add, ← hα, h0, intToComplex_zero]
  refine ⟨fun Q ↦ ?_⟩
  by_cases hQ : Q = ⊥
  · exact .inl hQ
  · right
    let P : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V) := Q.comap π
    have hL₀P : L₀ ≤ P := fun x hx ↦ by
      change π x ∈ Q
      rw [(LieSubmodule.Quotient.mk_eq_zero L₀).mpr hx]
      exact Q.zero_mem
    have hnot_PL₀ : ¬ (P ≤ L₀) := fun hle ↦ hQ <| eq_bot_iff.mpr fun y hy ↦ by
      obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' L₀ y
      rw [(LieSubmodule.Quotient.mk_eq_zero L₀).mpr (hle hy)]
      exact LieSubmodule.zero_mem ⊥
    have hex_outside : ∃ x ∈ P, x ∉ L₀ := by
      by_contra hall; push Not at hall
      exact hnot_PL₀ fun x hx ↦ hall x hx
    obtain ⟨x, hxP, hxL₀⟩ := hex_outside
    rw [mem_trivialLatticeSubmodule_iff hα] at hxL₀
    push Not at hxL₀
    obtain ⟨k, hkm, hcoord⟩ := hxL₀
    have hvk : shenLarssonCoord x k ∈ weightSlice P k := coord_mem_weightSlice_of_mem P hxP k
    have hP_top : P = ⊤ := eq_top_of_forall_weightSlice_eq_top P fun k' ↦ by
      by_cases hk'm : k' = -m
      · subst hk'm
        exact eq_top_iff.mpr fun v _ ↦
          mem_weightSlice.mpr (hL₀P (tmulMonomial_neg_mem_trivialLatticeSubmodule hα v))
      · exact submodule_eq_top_of_ne_zero_mem_of_finrank_eq_one hdim hcoord
          (mem_weightSlice_of_mem_weightSlice_of_isTrivial hvk
            (hshift_ne k hkm) (hshift_ne k' hk'm))
    rw [eq_top_iff]
    intro y _
    obtain ⟨z, rfl⟩ := LieSubmodule.Quotient.surjective_mk' L₀ y
    have hzP : z ∈ P := by rw [hP_top]; trivial
    exact hzP

/-! ### 3. Non-Lattice Irreducibility (`α ∉ ℤ^{2n}`) and Complete Criterion -/

/-- When `V` is a `1`-dimensional trivial `sp (Fin n) ℂ`-module and `α ∉ Set.range intToComplex`,
`ShenLarsson n α β V` is an irreducible `HamiltonianLie n`-module. -/
theorem isIrreducible_shenLarsson_of_isTrivial_of_notMem_range
    [LieModule.IsTrivial (sp (Fin n) ℂ) V] (hdim : Module.finrank ℂ V = 1)
    (hα : α ∉ Set.range intToComplex) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
  have hsub_nontriv : Nontrivial (LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)) := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    refine ⟨⊥, ⊤, fun hbt ↦ hv₀ ?_⟩
    have hmem : tmulMonomial (n := n) (α := α) (β := β) v₀ 0 ∈
        (⊤ : LieSubmodule ℂ (HamiltonianLie n) (ShenLarsson n α β V)) := trivial
    rw [← hbt, LieSubmodule.mem_bot] at hmem
    have hc := congrArg (fun y ↦ shenLarssonCoord y 0) hmem
    simpa using hc
  have hshift_ne : ∀ s : Fin n ⊕ Fin n → ℤ, intToComplex s + α ≠ 0 := fun s h0 ↦
    hα ⟨-s, by rw [intToComplex_neg]; exact neg_eq_iff_add_eq_zero.mpr (add_comm α _ ▸ h0)⟩
  refine ⟨fun P ↦ ?_⟩
  by_cases hP : P = ⊥
  · exact .inl hP
  · right
    obtain ⟨k, v, hv0, hvk⟩ := exists_ne_zero_weightSlice_of_ne_bot P hP
    refine eq_top_of_forall_weightSlice_eq_top P fun k' ↦ ?_
    have hvk' : v ∈ weightSlice P k' :=
      mem_weightSlice_of_mem_weightSlice_of_isTrivial hvk (hshift_ne k) (hshift_ne k')
    exact submodule_eq_top_of_ne_zero_mem_of_finrank_eq_one hdim hv0 hvk'

/-- Necessary and sufficient irreducibility criterion for `ShenLarsson n α β V` when `0 < n` and
`V` is a `1`-dimensional trivial `sp (Fin n) ℂ`-module: `F^{α, β}(V)` is irreducible if and only
if `α ∉ Set.range intToComplex`. -/
theorem isIrreducible_shenLarsson_of_isTrivial_iff (hn : 0 < n)
    [LieModule.IsTrivial (sp (Fin n) ℂ) V] (hdim : Module.finrank ℂ V = 1) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) ↔
      α ∉ Set.range intToComplex :=
  ⟨fun hirr hmem ↦ not_isIrreducible_shenLarsson_of_isTrivial_of_mem_range hn hmem hirr,
   isIrreducible_shenLarsson_of_isTrivial_of_notMem_range hdim⟩

end TrivialAction

/-! ### 4. Specialization to the Zeroth Fundamental Module `V(δ₀)` -/

section FundamentalZeroModule

/-- The zeroth fundamental module `V(δ₀) = L(fundWeightOrZero n ℂ 0)` is a trivial
`sp (Fin n) ℂ`-module. -/
theorem isTrivial_irreducibleQuotient_fundWeightZero (n : ℕ) :
    LieModule.IsTrivial (sp (Fin n) ℂ)
      (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)) := by
  rw [fundWeightOrZero_zero]
  exact TauCeti.isTrivial_of_isHighestWeightVector_weight_zero_of_isIrreducible
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ) 0)

/-- Scoped `LieModule.IsTrivial` instance on the zeroth fundamental `sp (Fin n) ℂ`-module
`V(δ₀) = L(fundWeightOrZero n ℂ 0)`. -/
scoped instance instIsTrivialIrreducibleQuotientFundWeightZero (n : ℕ) :
    LieModule.IsTrivial (sp (Fin n) ℂ)
      (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)) :=
  isTrivial_irreducibleQuotient_fundWeightZero n

/-- The zeroth fundamental module `V(δ₀) = L(fundWeightOrZero n ℂ 0)` has `ℂ`-dimension `1`. -/
theorem finrank_irreducibleQuotient_fundWeightZero (n : ℕ) :
    Module.finrank ℂ
      (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)) = 1 := by
  rw [fundWeightOrZero_zero]
  let V₀ := TauCeti.irreducibleQuotient (spBase n ℂ) (0 : Module.Dual ℂ (diagCartan n ℂ))
  let v₀ : V₀ := TauCeti.irreducibleQuotientGenerator (spBase n ℂ) 0
  have hv₀ : v₀ ≠ 0 :=
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ) 0).ne_zero
  have : LieModule.IsTrivial (sp (Fin n) ℂ) V₀ :=
    TauCeti.isTrivial_of_isHighestWeightVector_weight_zero_of_isIrreducible
      (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (spBase n ℂ) 0)
  let Lline : LieSubmodule ℂ (sp (Fin n) ℂ) V₀ :=
    { toSubmodule := ℂ ∙ v₀
      lie_mem := fun {x m} _ ↦ by
        rw [LieModule.IsTrivial.trivial]
        exact Submodule.zero_mem _ }
  have hne_bot : Lline ≠ ⊥ := fun hb ↦ hv₀ <| by
    have hmem : v₀ ∈ Lline := Submodule.mem_span_singleton_self v₀
    rwa [hb, LieSubmodule.mem_bot] at hmem
  have htop_lie : Lline = ⊤ :=
    (eq_bot_or_eq_top Lline).resolve_left hne_bot
  have htop_sub : (ℂ ∙ v₀ : Submodule ℂ V₀) = ⊤ :=
    congrArg LieSubmodule.toSubmodule htop_lie
  rw [← finrank_top ℂ V₀, ← htop_sub, finrank_span_singleton hv₀]

/-- An `sp (Fin n) ℂ`-module `V` is isomorphic to `V(δ₀)` if and only if the action of
`sp (Fin n) ℂ` on `V` is trivial and `Module.finrank ℂ V = 1`. -/
theorem nonempty_equiv_fundWeightZero_iff {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] :
    Nonempty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)) ↔
      LieModule.IsTrivial (sp (Fin n) ℂ) V ∧ Module.finrank ℂ V = 1 := by
  let V₀ := TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)
  have hdim₀ : Module.finrank ℂ V₀ = 1 := finrank_irreducibleQuotient_fundWeightZero n
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨fun X v ↦ e.injective ?_⟩, e.toLinearEquiv.finrank_eq.trans hdim₀⟩
    have hmap := e.toLieModuleHom.map_lie X v
    change e ⁅X, v⁆ = ⁅X, e v⁆ at hmap
    rw [hmap, LieModule.IsTrivial.trivial, map_zero]
  · rintro ⟨htriv, hdim⟩
    have : Module.Finite ℂ V := FiniteDimensional.of_finrank_pos (by omega)
    have : Module.Finite ℂ V₀ := FiniteDimensional.of_finrank_pos (by omega)
    let eLin : V ≃ₗ[ℂ] V₀ := LinearEquiv.ofFinrankEq V V₀ (hdim.trans hdim₀.symm)
    exact ⟨{ eLin with
      map_lie' := fun {X v} ↦ by
        change eLin ⁅X, v⁆ = ⁅X, eLin v⁆
        rw [LieModule.IsTrivial.trivial, LieModule.IsTrivial.trivial, map_zero] }⟩

/-- For `0 < n` and `α = intToComplex m`, the quotient of `F^{α, β}(V(δ₀))` by its `1`-dimensional
submodule `ℂ(1 ⊗ t^{-m})` is an irreducible `HamiltonianLie n`-module. -/
theorem isIrreducible_quotient_trivialLatticeSubmodule_fundWeightZero {n : ℕ} (hn : 0 < n)
    {α : Fin n ⊕ Fin n → ℂ} (β : Fin n ⊕ Fin n → ℂ) {m : Fin n ⊕ Fin n → ℤ}
    (hα : α = intToComplex m) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n)
      (ShenLarsson n α β
        (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0)) ⧸
        trivialLatticeSubmodule
          (V := TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0))
          (β := β) hα) :=
  isIrreducible_quotient_trivialLatticeSubmodule hn
    (finrank_irreducibleQuotient_fundWeightZero n) hα

/-- For `0 < n`, the Shen–Larsson module `F^{α, β}(V(δ₀))` of the zeroth fundamental
`sp (Fin n) ℂ`-module is irreducible over `HamiltonianLie n` if and only if
`α ∉ Set.range intToComplex`. -/
theorem isIrreducible_shenLarsson_fundWeightZero_iff {n : ℕ} (hn : 0 < n)
    (α β : Fin n ⊕ Fin n → ℂ) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n)
      (ShenLarsson n α β
        (TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0))) ↔
      α ∉ Set.range intToComplex :=
  isIrreducible_shenLarsson_of_isTrivial_iff hn
    (finrank_irreducibleQuotient_fundWeightZero n)

/-- Transported irreducibility criterion for `F^{α, β}(V)` whenever `V` is isomorphic as an
`sp (Fin n) ℂ`-module to `V(δ₀)`. -/
theorem isIrreducible_shenLarsson_of_equiv_fundWeightZero_iff {n : ℕ} (hn : 0 < n)
    {α β : Fin n ⊕ Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sp (Fin n) ℂ) V] [LieModule ℂ (sp (Fin n) ℂ) V]
    (hV : Nonempty (V ≃ₗ⁅ℂ,sp (Fin n) ℂ⁆
      TauCeti.irreducibleQuotient (spBase n ℂ) (fundWeightOrZero n ℂ 0))) :
    LieModule.IsIrreducible ℂ (HamiltonianLie n) (ShenLarsson n α β V) ↔
      α ∉ Set.range intToComplex := by
  rcases hV with ⟨e⟩
  exact (isIrreducible_iff_of_lieModuleEquiv (shenLarssonEquivOfEquiv α β e)).trans
    (isIrreducible_shenLarsson_fundWeightZero_iff hn α β)

end FundamentalZeroModule

end Papers.arxiv_2503_00749
