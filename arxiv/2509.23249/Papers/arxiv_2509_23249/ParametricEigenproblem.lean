module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2509_23249.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Parametric Dirichlet Eigenproblem Basis and Theorem 3 Part 1

This module verifies the Dirichlet sine eigenbasis and elliptic PDE on `[0, 1]^D`, establishes
box exclusion and eigenvalue non-tie locus openness/density, and formalizes Theorem 3 Part 1 of
`arXiv:2509.23249v4` (`subreg.tex`) under standard Lean axioms.

## Main declarations

* PDE verification (`subreg.tex:151-155`): `eigenfun_eq_zero_on_boundary`, `eigenfun_pde`,
  `integral_eigenfun_mul_eigenfun_unitCube`, `linearIndependent_eigenfun`.
* Box exclusion and lowest mode (`subreg.tex:547-592`): `modeBox`, `mem_modeBox_iff`,
  `card_modeBox`, `eigenEnergy_lt_of_mem_modeBox_ne`, `eigenEnergy_lt_of_notMem_eligibleModes`,
  `prod_le_of_pos_le`, `ord_zero_eq_oneMode`.
* Theorem 3 Part 1 (`subreg.tex:160`): `finite_setFk`, `finite_setGk`, `countFk_le_divisorSum`,
  `unionBasisModes_subset_eligibleModes`, `finite_unionBasisModes`, `countFk_eq_modeSet_ncard`,
  `finrank_unionSubspaceW_eq`, `nonTieLocus`, `nonTieLocus_def`, `mem_nonTieLocus_iff`,
  `open_nonTieLocus`, `isPosCoeffs_subset_closure_nonTieLocus`, `dense_nonTieLocus`,
  `ord_eq_on_nonTieLocus`, `locallyConstant_eigenvectorAt_on_nonTieLocus`,
  `locallyConstant_eigenspaceUpTo_on_nonTieLocus`.

## Source correspondence

- Section 2.3 (`subreg.tex:149-160`) and Appendix D (`subreg.tex:534-594`).
- Bounds (Part 4, Part 5), asymptotics (Part 6), and Parts 2–3 refutations live in
  `ParametricEigenproblemBounds.lean`, `ParametricEigenproblemAsymptotics.lean`, and
  `ParametricEigenproblemRefutations.lean`.

## Formalization notes

None in this module; Parts 2 and 3 of Theorem 3 are refuted in
`ParametricEigenproblemRefutations.lean` and logged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_23249

open MeasureTheory

/-! ### 1. Dirichlet Eigenbasis and PDE Verification -/

section PDEVerification

/-- The eigenfunction `eigenfun D i` vanishes whenever any coordinate lies on `{0, 1}`. -/
theorem eigenfun_eq_zero_on_boundary {D : ℕ} (i : ModeIndex D) (x : Fin D → ℝ)
    (hx : ∃ j : Fin D, x j = 0 ∨ x j = 1) : eigenfun D i x = 0 := by
  rw [eigenfun_def]
  rcases hx with ⟨j, hj | hj⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hj, show Real.pi * (i j : ℝ) * 1 = ((i j : ℕ) : ℝ) * Real.pi by ring,
      Real.sin_nat_mul_pi]

private lemma eigenfun_update_eq {D : ℕ} (i : ModeIndex D) (x : Fin D → ℝ) (j : Fin D) (t : ℝ) :
    eigenfun D i (Function.update x j t) =
      Real.sin (Real.pi * (i j : ℝ) * t) *
        ∏ r ∈ Finset.univ.erase j, Real.sin (Real.pi * (i r : ℝ) * x r) := by
  rw [eigenfun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

/-- Pointwise second-order elliptic eigenvalue identity `- ∑ a_j ∂_j^2 φ_i = λ_i(a) φ_i`. -/
theorem eigenfun_pde {D : ℕ} (a : Fin D → ℝ) (i : ModeIndex D) (x : Fin D → ℝ) :
    - ∑ j : Fin D, a j *
        deriv (fun s ↦ deriv (fun t ↦ eigenfun D i (Function.update x j t)) s) (x j) =
      eigenEnergy D a i * eigenfun D i x := by
  have hterm : ∀ j : Fin D,
      deriv (fun s ↦ deriv (fun t ↦ eigenfun D i (Function.update x j t)) s) (x j) =
        - ((Real.pi * (i j : ℝ)) ^ 2 * eigenfun D i x) := fun j ↦ by
    let ω : ℝ := Real.pi * (i j : ℝ)
    let C : ℝ := ∏ r ∈ Finset.univ.erase j, Real.sin (Real.pi * (i r : ℝ) * x r)
    have hfun : (fun t ↦ eigenfun D i (Function.update x j t)) = fun t ↦ Real.sin (ω * t) * C :=
      funext (eigenfun_update_eq i x j)
    have hderiv1 : ∀ s : ℝ,
        deriv (fun t ↦ eigenfun D i (Function.update x j t)) s = Real.cos (ω * s) * ω * C :=
      fun s ↦ by
        rw [hfun]
        exact (((by simpa using (hasDerivAt_id s).const_mul ω :
          HasDerivAt (fun t ↦ ω * t) ω s).sin).mul_const C).deriv
    have hd3 : HasDerivAt (fun s ↦ Real.cos (ω * s) * ω * C)
        ((-Real.sin (ω * x j) * ω) * ω * C) (x j) :=
      (((by simpa using (hasDerivAt_id (x j)).const_mul ω :
        HasDerivAt (fun s ↦ ω * s) ω (x j)).cos).mul_const ω).mul_const C
    rw [funext hderiv1, hd3.deriv]
    have hprod : Real.sin (ω * x j) * C = eigenfun D i x := by
      simpa [ω, C, Function.update_eq_self] using (eigenfun_update_eq i x j (x j)).symm
    calc (-Real.sin (ω * x j) * ω) * ω * C = -(ω ^ 2 * (Real.sin (ω * x j) * C)) := by ring
      _ = -((Real.pi * (i j : ℝ)) ^ 2 * eigenfun D i x) := by rw [hprod]
  simp_rw [hterm]
  rw [eigenEnergy_def, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_sin_mul_sin_Icc (m n : ℕ+) :
    ∫ t in Set.Icc (0 : ℝ) 1,
        Real.sin (Real.pi * (m : ℝ) * t) * Real.sin (Real.pi * (n : ℝ) * t) =
      if m = n then (1 / 2 : ℝ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hint : IntervalIntegrable
      (fun t ↦ Real.sin (Real.pi * (m : ℝ) * t) * Real.sin (Real.pi * (n : ℝ) * t)) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    let α : ℝ := Real.pi * (m : ℝ)
    have hα : α ≠ 0 := mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr m.ne_zero)
    let F : ℝ → ℝ := fun t ↦ t / 2 - Real.sin (2 * α * t) / (4 * α)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.sin (α * t) * Real.sin (α * t)) t := fun t _ ↦ by
      have ha : HasDerivAt (fun s ↦ 2 * α * s) (2 * α) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * α)
      have hsub : HasDerivAt F (1 / 2 - Real.cos (2 * α * t) * (2 * α) / (4 * α)) t :=
        ((hasDerivAt_id t).div_const 2).sub ((ha.sin).div_const (4 * α))
      convert hsub using 1
      have hcos : Real.cos (2 * α * t) = 1 - 2 * Real.sin (α * t) ^ 2 := by
        rw [show 2 * α * t = 2 * (α * t) by ring, Real.cos_two_mul',
          ← Real.sin_sq_add_cos_sq (α * t)]
        ring
      rw [hcos]; field_simp [hα]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hsin1 : Real.sin (2 * α * 1) = 0 := by
      rw [show 2 * α * 1 = ((2 * (m : ℕ) : ℕ) : ℝ) * Real.pi by
        simp only [α, Nat.cast_mul, Nat.cast_ofNat]; ring, Real.sin_nat_mul_pi]
    simp [F, show Real.sin (2 * α) = 0 by simpa using hsin1]
  · simp only [hmn, ↓reduceIte]
    let α : ℝ := Real.pi * ((m : ℝ) - (n : ℝ))
    let β : ℝ := Real.pi * ((m : ℝ) + (n : ℝ))
    have hα : α ≠ 0 := mul_ne_zero Real.pi_ne_zero fun h ↦
      hmn (PNat.coe_inj.mp (Nat.cast_injective (sub_eq_zero.mp h)))
    have hβ : β ≠ 0 := mul_ne_zero Real.pi_ne_zero (by positivity)
    let F : ℝ → ℝ := fun t ↦ Real.sin (α * t) / (2 * α) - Real.sin (β * t) / (2 * β)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.sin (Real.pi * (m : ℝ) * t) * Real.sin (Real.pi * (n : ℝ) * t)) t :=
      fun t _ ↦ by
        have ha : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
        have hb : HasDerivAt (fun s ↦ β * s) β t := by simpa using (hasDerivAt_id t).const_mul β
        have hsub : HasDerivAt F
            (Real.cos (α * t) * α / (2 * α) - Real.cos (β * t) * β / (2 * β)) t :=
          ((ha.sin).div_const (2 * α)).sub ((hb.sin).div_const (2 * β))
        convert hsub using 1
        have h := Real.two_mul_sin_mul_sin (Real.pi * (m : ℝ) * t) (Real.pi * (n : ℝ) * t)
        rw [show Real.pi * (m : ℝ) * t - Real.pi * (n : ℝ) * t = α * t by simp [α]; ring,
          show Real.pi * (m : ℝ) * t + Real.pi * (n : ℝ) * t = β * t by simp [β]; ring] at h
        have hprod : Real.sin (Real.pi * (m : ℝ) * t) * Real.sin (Real.pi * (n : ℝ) * t) =
            (Real.cos (α * t) - Real.cos (β * t)) / 2 := by linarith
        rw [hprod]; field_simp [hα, hβ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hsinα : Real.sin α = 0 := by
      rw [show α = (((((m : ℕ) : ℤ) - ((n : ℕ) : ℤ)) : ℤ) : ℝ) * Real.pi by
        simp only [α, Int.cast_sub, Int.cast_natCast]; ring, Real.sin_int_mul_pi]
    have hsinβ : Real.sin β = 0 := by
      rw [show β = (((m : ℕ) + (n : ℕ) : ℕ) : ℝ) * Real.pi by
        simp only [β, Nat.cast_add]; ring, Real.sin_nat_mul_pi]
    simp [F, hsinα, hsinβ]

/-- `L²([0, 1]^D)` orthogonality of the Dirichlet sine eigenbasis `eigenfun D`. -/
theorem integral_eigenfun_mul_eigenfun_unitCube {D : ℕ} (i i' : ModeIndex D) :
    ∫ x in Set.univ.pi (fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1),
      eigenfun D i x * eigenfun D i' x =
      if i = i' then (1 / 2 : ℝ) ^ D else 0 := by
  have hrestr : (volume : Measure (Fin D → ℝ)).restrict
      (Set.univ.pi (fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1)) =
      Measure.pi (fun _ : Fin D ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have : ∀ _ : Fin D, IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ ⟨by simp [Real.volume_Icc]⟩
  have heq : (fun x : Fin D → ℝ ↦ eigenfun D i x * eigenfun D i' x) =
      fun x ↦ ∏ j : Fin D,
        (Real.sin (Real.pi * (i j : ℝ) * x j) * Real.sin (Real.pi * (i' j : ℝ) * x j)) :=
    funext fun x ↦ by simp only [eigenfun_def, Finset.prod_mul_distrib]
  rw [heq, hrestr, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j t ↦ Real.sin (Real.pi * (i j : ℝ) * t) * Real.sin (Real.pi * (i' j : ℝ) * t))]
  simp_rw [integral_sin_mul_sin_Icc]
  by_cases hii' : i = i'
  · subst hii'; simp
  · simp only [hii', ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hii'
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The family `eigenfun D : ModeIndex D → (Fin D → ℝ) → ℝ` is `ℝ`-linearly independent. -/
theorem linearIndependent_eigenfun (D : ℕ) : LinearIndependent ℝ (eigenfun D) := by
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  let cube : Set (Fin D → ℝ) := Set.univ.pi (fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1)
  have hint : ∀ i : ModeIndex D,
      IntegrableOn (fun x ↦ g i * (eigenfun D i x * eigenfun D i₀ x)) cube volume := fun i ↦ by
    have heig : ∀ u : ModeIndex D, Continuous (fun x : Fin D → ℝ ↦ eigenfun D u x) := fun u ↦ by
      rw [funext (eigenfun_def D u)]; fun_prop
    exact (continuous_const.mul ((heig i).mul (heig i₀))).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hzero : (∫ x in cube, ∑ i ∈ s, g i * (eigenfun D i x * eigenfun D i₀ x)) = 0 := by
    have hfun : (fun x ↦ ∑ i ∈ s, g i * (eigenfun D i x * eigenfun D i₀ x)) = 0 := by
      ext x
      have hx := congrFun hg x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      calc ∑ i ∈ s, g i * (eigenfun D i x * eigenfun D i₀ x)
          = (∑ i ∈ s, g i * eigenfun D i x) * eigenfun D i₀ x := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hx, zero_mul]
    rw [hfun]; exact integral_zero _ _
  rw [MeasureTheory.integral_finsetSum s fun i _ ↦ hint i] at hzero
  have hsum : (∑ i ∈ s, ∫ x in cube, g i * (eigenfun D i x * eigenfun D i₀ x)) =
      g i₀ * (1 / 2 : ℝ) ^ D := by
    calc ∑ i ∈ s, ∫ x in cube, g i * (eigenfun D i x * eigenfun D i₀ x)
        = ∑ i ∈ s, g i * (if i = i₀ then (1 / 2 : ℝ) ^ D else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [MeasureTheory.integral_const_mul, integral_eigenfun_mul_eigenfun_unitCube i i₀]
      _ = g i₀ * (1 / 2 : ℝ) ^ D := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hi₀, ↓reduceIte]
  rw [hsum] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero D (by norm_num))

end PDEVerification

/-! ### 2. Box Exclusion and Theorem 3 Part 1 -/

section BoxExclusionAndPart1

private def pnatOfMemIcc (n : ℕ) (x : ↥(Finset.Icc 1 n)) : ℕ+ :=
  ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩

private lemma pnatOfMemIcc_injective (n : ℕ) : Function.Injective (pnatOfMemIcc n) :=
  fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)

/-- Rectangular box `{j : ModeIndex D | ∀ r, (j r : ℕ) ≤ (i r : ℕ)}` bounded above by `i`. -/
def modeBox {D : ℕ} (i : ModeIndex D) : Finset (ModeIndex D) :=
  Fintype.piFinset fun j ↦
    (Finset.Icc 1 (i j : ℕ)).attach.image fun x ↦ (⟨x.1, (Finset.mem_Icc.mp x.2).1⟩ : ℕ+)

/-- Membership characterization of `modeBox`. -/
@[simp] theorem mem_modeBox_iff {D : ℕ} {i j : ModeIndex D} :
    j ∈ modeBox i ↔ ∀ r : Fin D, (j r : ℕ) ≤ (i r : ℕ) := by
  rw [modeBox, Fintype.mem_piFinset]
  refine ⟨fun hj r ↦ ?_, fun hj r ↦ Finset.mem_image.mpr
    ⟨⟨(j r : ℕ), Finset.mem_Icc.mpr ⟨(j r).pos, hj r⟩⟩, Finset.mem_attach _ _,
      PNat.coe_inj.mp rfl⟩⟩
  rcases Finset.mem_image.mp (hj r) with ⟨x, _, hxr⟩
  simpa [← hxr] using (Finset.mem_Icc.mp x.2).2

/-- Cardinality of `modeBox i` equals `∏ r, (i r : ℕ)`. -/
theorem card_modeBox {D : ℕ} (i : ModeIndex D) :
    (modeBox i).card = ∏ r : Fin D, (i r : ℕ) := by
  have hbox : modeBox i = Fintype.piFinset fun j ↦
      (Finset.Icc 1 (i j : ℕ)).attach.image (pnatOfMemIcc (i j : ℕ)) := rfl
  rw [hbox, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Finset.card_image_of_injective _ (pnatOfMemIcc_injective (i r : ℕ)),
    Finset.card_attach, Nat.card_Icc]
  omega

/-- Any mode strictly dominated by `i` in `modeBox i` has strictly smaller eigenvalue. -/
theorem eigenEnergy_lt_of_mem_modeBox_ne {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    {i j : ModeIndex D} (hj : j ∈ modeBox i) (hne : j ≠ i) :
    eigenEnergy D a j < eigenEnergy D a i := by
  have ha' := (isPosCoeffs_def a).mp ha
  rw [eigenEnergy_lt_iff_latticeEnergy_lt, latticeEnergy_def, latticeEnergy_def]
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hne
  have hr₀_lt : ((j r₀ : ℕ) : ℝ) < ((i r₀ : ℕ) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (mem_modeBox_iff.mp hj r₀) (fun h ↦ hr₀ (PNat.coe_inj.mp h))
  refine Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast mem_modeBox_iff.mp hj r) 2)
      (ha' r).le)
    ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left
      (by nlinarith [show (0 : ℝ) ≤ (j r₀ : ℝ) by positivity]) (ha' r₀)⟩

/-- If `i ∉ eligibleModes k D`, then `i` has strictly larger eigenvalue than the first `k`
eigenmodes of any eigenvalue-valid ordering `σ`. -/
theorem eigenEnergy_lt_of_notMem_eligibleModes {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    {σ : ℕ → ModeIndex D} (hσ : IsEigenOrdering D a σ) {k : ℕ} {i : ModeIndex D}
    (hi : i ∉ eligibleModes k D) :
    ∀ m < k, eigenEnergy D a (σ m) < eigenEnergy D a i := by
  have hσ' := (isEigenOrdering_def D a σ).mp hσ
  intro m hm
  by_contra hnot
  rw [not_lt] at hnot
  let e : ℕ ≃ ModeIndex D := Equiv.ofBijective σ hσ'.1
  have himage : ((modeBox i).erase i).image e.symm ⊆ Finset.range m := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    rw [Finset.mem_erase] at hj
    have hσj : σ (e.symm j) = j := e.apply_symm_apply j
    have hlt_j : eigenEnergy D a (σ (e.symm j)) < eigenEnergy D a (σ m) := by
      rw [hσj]; exact lt_of_lt_of_le (eigenEnergy_lt_of_mem_modeBox_ne ha hj.2 hj.1) hnot
    rw [Finset.mem_range]
    by_contra hge
    exact (not_le_of_gt hlt_j) (hσ'.2 (not_lt.mp hge))
  have hcard1 : ((modeBox i).erase i).card ≤ m := by
    calc ((modeBox i).erase i).card
        = (((modeBox i).erase i).image e.symm).card :=
          (Finset.card_image_of_injective _ e.symm.injective).symm
      _ ≤ (Finset.range m).card := Finset.card_le_card himage
      _ = m := Finset.card_range m
  have hprod : k < ∏ r : Fin D, (i r : ℕ) := by rwa [mem_eligibleModes_iff, not_le] at hi
  rw [Finset.card_erase_of_mem (mem_modeBox_iff.mpr fun _ ↦ le_rfl), card_modeBox] at hcard1
  omega

/-- Box exclusion lemma (`Theorem 3 Part 1`): every eigenmode appearing in position `m < k` under
an eigenvalue-valid ordering satisfies `∏ j, (σ m j : ℕ) ≤ k`. -/
theorem prod_le_of_pos_le {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    {σ : ℕ → ModeIndex D} (hσ : IsEigenOrdering D a σ) {k m : ℕ} (hm : m < k) :
    σ m ∈ eligibleModes k D := by
  by_contra hnot
  exact lt_irrefl _ (eigenEnergy_lt_of_notMem_eligibleModes ha hσ hnot m hm)

/-- For every eigenvalue-valid ordering `σ` on positive coefficients `a`, position `0` is always
occupied by the fundamental mode `fun _ ↦ 1`. -/
theorem ord_zero_eq_oneMode {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    {σ : ℕ → ModeIndex D} (hσ : IsEigenOrdering D a σ) :
    σ 0 = fun _ ↦ 1 := by
  have hσ' := (isEigenOrdering_def D a σ).mp hσ
  by_contra hne
  obtain ⟨m, hm⟩ := hσ'.1.surjective (fun _ ↦ 1)
  have hbox : (fun _ : Fin D ↦ (1 : ℕ+)) ∈ modeBox (σ 0) :=
    mem_modeBox_iff.mpr fun r ↦ Nat.succ_le_of_lt ((σ 0 r).pos)
  have hlt := eigenEnergy_lt_of_mem_modeBox_ne ha hbox (Ne.symm hne)
  exact not_le_of_gt hlt (hm ▸ hσ'.2 (Nat.zero_le m))

/-- For any valid ordering selector `ord`, `setFk ord k` is finite. -/
theorem finite_setFk {D : ℕ} {ord : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord : IsValidOrderingSelector D ord) (k : ℕ) : (setFk ord k).Finite := by
  have hord' := (isValidOrderingSelector_def D ord).mp hord
  refine ((eligibleModes (max k 1) D).finite_toSet.image (eigenfun D)).subset fun φ hφ ↦ ?_
  rw [setFk_def] at hφ
  rcases hφ with ⟨a, ha, rfl⟩
  exact ⟨ord a (k - 1), Finset.mem_coe.mpr (prod_le_of_pos_le ha (hord' a ha) (by omega)),
    (eigenvectorAt_def ord k a).symm⟩

/-- For any valid ordering selector `ord`, `setGk ord k` is finite. -/
theorem finite_setGk {D : ℕ} {ord : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord : IsValidOrderingSelector D ord) (k : ℕ) : (setGk ord k).Finite := by
  have hord' := (isValidOrderingSelector_def D ord).mp hord
  let mapSpan : Finset (ModeIndex D) → Submodule ℝ ((Fin D → ℝ) → ℝ) :=
    fun s ↦ Submodule.span ℝ ((eigenfun D) '' (s : Set (ModeIndex D)))
  refine ((eligibleModes k D).powerset.finite_toSet.image mapSpan).subset fun V hV ↦ ?_
  rw [setGk_def] at hV
  rcases hV with ⟨a, ha, rfl⟩
  let s : Finset (ModeIndex D) := (Finset.range k).image (ord a)
  refine ⟨s, Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun i hi ↦ ?_), ?_⟩
  · rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
    exact prod_le_of_pos_le ha (hord' a ha) (Finset.mem_range.mp hm)
  · dsimp only [mapSpan]; rw [eigenspaceUpTo_def]; congr 2; ext i; simp [s]

/-- Upper bound `#_F(k, D) ≤ D_D(k)` for `1 ≤ k` and every valid selector `ord`. -/
theorem countFk_le_divisorSum {D : ℕ} {ord : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord : IsValidOrderingSelector D ord) {k : ℕ} (hk : 1 ≤ k) :
    countFk ord k ≤ divisorSum D k := by
  have hord' := (isValidOrderingSelector_def D ord).mp hord
  rw [countFk_def, divisorSum_def]
  have hsub : setFk ord k ⊆
      (eigenfun D) '' ((eligibleModes k D : Finset (ModeIndex D)) : Set (ModeIndex D)) := by
    intro φ hφ; rw [setFk_def] at hφ; rcases hφ with ⟨a, ha, rfl⟩
    exact ⟨ord a (k - 1), Finset.mem_coe.mpr (prod_le_of_pos_le ha (hord' a ha) (by omega)),
      (eigenvectorAt_def ord k a).symm⟩
  calc (setFk ord k).ncard
      ≤ ((eigenfun D) '' ((eligibleModes k D : Finset (ModeIndex D)) : Set (ModeIndex D))).ncard :=
        Set.ncard_le_ncard hsub ((eligibleModes k D).finite_toSet.image _)
    _ ≤ ((eligibleModes k D : Finset (ModeIndex D)) : Set (ModeIndex D)).ncard :=
        Set.ncard_image_le (eligibleModes k D).finite_toSet
    _ = (eligibleModes k D).card := Set.ncard_coe_finset _

/-- Every mode appearing in `unionBasisModes ord l` belongs to `eligibleModes l D`. -/
theorem unionBasisModes_subset_eligibleModes {D : ℕ} {ord : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord : IsValidOrderingSelector D ord) (l : ℕ) :
    unionBasisModes ord l ⊆ (eligibleModes l D : Set (ModeIndex D)) := by
  have hord' := (isValidOrderingSelector_def D ord).mp hord
  intro i hi; rw [unionBasisModes_def] at hi; rcases hi with ⟨a, ha, m, hm, rfl⟩
  exact Finset.mem_coe.mpr (prod_le_of_pos_le ha (hord' a ha) hm)

/-- For any valid ordering selector `ord`, `unionBasisModes ord l` is finite. -/
theorem finite_unionBasisModes {D : ℕ} {ord : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord : IsValidOrderingSelector D ord) (l : ℕ) : (unionBasisModes ord l).Finite :=
  (eligibleModes l D).finite_toSet.subset (unionBasisModes_subset_eligibleModes hord l)

/-- `#_F(k, D)` equals the cardinality of the set of mode indices occurring at position `k - 1`. -/
theorem countFk_eq_modeSet_ncard {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) :
    countFk ord k =
      {i : ModeIndex D | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ ord a (k - 1) = i}.ncard := by
  rw [countFk_def]
  have heq : setFk ord k =
      (eigenfun D) '' {i : ModeIndex D | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ ord a (k - 1) = i} := by
    rw [setFk_def]; ext φ; simp only [eigenvectorAt_def, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨ord a (k - 1), ⟨a, ha, rfl⟩, h.symm⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h.symm⟩⟩
  rw [heq]
  exact Set.ncard_image_of_injective _ (linearIndependent_eigenfun D).injective

/-- The dimension of `unionSubspaceW ord l` equals `(unionBasisModes ord l).ncard`. -/
theorem finrank_unionSubspaceW_eq {D : ℕ} {ord : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord : IsValidOrderingSelector D ord) (l : ℕ) :
    Module.finrank ℝ (unionSubspaceW ord l) = (unionBasisModes ord l).ncard := by
  have hspan : unionSubspaceW ord l =
      Submodule.span ℝ ((eigenfun D) '' unionBasisModes ord l) := by
    rw [unionSubspaceW_def]; simp_rw [eigenspaceUpTo_def]; rw [← Submodule.span_iUnion]
    congr 1; ext φ
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
      unionBasisModes_def]
    exact ⟨fun ⟨a, ha, _, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨ord a m, ⟨a, ha, m, hm, rfl⟩, h⟩,
      fun ⟨_, ⟨a, ha, m, hm, rfl⟩, h⟩ ↦ ⟨a, ha, ord a m, ⟨m, hm, rfl⟩, h⟩⟩
  have hfin : (unionBasisModes ord l).Finite := finite_unionBasisModes hord l
  let s : Finset (ModeIndex D) := hfin.toFinset
  have hs : (s : Set (ModeIndex D)) = unionBasisModes ord l := hfin.coe_toFinset
  have hspan' : unionSubspaceW ord l = Submodule.span ℝ (Set.range fun x : s ↦ eigenfun D x.1) := by
    rw [hspan, ← hs]; congr 1; ext φ; simp
  have hli : LinearIndependent ℝ (fun x : s ↦ eigenfun D x.1) :=
    (linearIndependent_eigenfun D).comp Subtype.val Subtype.val_injective
  rw [hspan', finrank_span_eq_card hli, Fintype.card_coe, ← hs, Set.ncard_coe_finset]

/-- The open dense non-tie locus where all eligible modes in `eligibleModes k D` have pairwise
distinct eigenvalues. -/
def nonTieLocus (k D : ℕ) : Set (Fin D → ℝ) :=
  {a : Fin D → ℝ | IsPosCoeffs a ∧
    ∀ i₁ ∈ eligibleModes k D, ∀ i₂ ∈ eligibleModes k D, i₁ ≠ i₂ →
      eigenEnergy D a i₁ ≠ eigenEnergy D a i₂}

/-- Definitional expansion of `nonTieLocus`. -/
theorem nonTieLocus_def (k D : ℕ) :
    nonTieLocus k D =
      {a : Fin D → ℝ | IsPosCoeffs a ∧
        ∀ i₁ ∈ eligibleModes k D, ∀ i₂ ∈ eligibleModes k D, i₁ ≠ i₂ →
          eigenEnergy D a i₁ ≠ eigenEnergy D a i₂} := (rfl)

/-- Membership characterization for `nonTieLocus`. -/
@[simp] theorem mem_nonTieLocus_iff {k D : ℕ} {a : Fin D → ℝ} :
    a ∈ nonTieLocus k D ↔ IsPosCoeffs a ∧
      ∀ i₁ ∈ eligibleModes k D, ∀ i₂ ∈ eligibleModes k D, i₁ ≠ i₂ →
        eigenEnergy D a i₁ ≠ eigenEnergy D a i₂ := Iff.rfl

private lemma isOpen_isPosCoeffs (D : ℕ) : IsOpen {a : Fin D → ℝ | IsPosCoeffs a} := by
  rw [show {a : Fin D → ℝ | IsPosCoeffs a} =
      ⋂ j : Fin D, (fun a : Fin D → ℝ ↦ a j) ⁻¹' Set.Ioi 0 by ext a; simp [isPosCoeffs_def]]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)

private lemma continuous_eigenEnergy (D : ℕ) (i : ModeIndex D) :
    Continuous (fun a : Fin D → ℝ ↦ eigenEnergy D a i) := by
  simp only [eigenEnergy_def]; fun_prop

/-- `nonTieLocus k D` is open in `Fin D → ℝ`. -/
theorem open_nonTieLocus (k D : ℕ) : IsOpen (nonTieLocus k D) := by
  let pairs : Finset (ModeIndex D × ModeIndex D) :=
    (eligibleModes k D ×ˢ eligibleModes k D).filter fun p ↦ p.1 ≠ p.2
  have heq : nonTieLocus k D = {a : Fin D → ℝ | IsPosCoeffs a} ∩
      ⋂ p ∈ pairs, {a : Fin D → ℝ | eigenEnergy D a p.1 ≠ eigenEnergy D a p.2} := by
    ext a
    simp only [mem_nonTieLocus_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_product, pairs]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun p ⟨⟨h1, h2⟩, hne⟩ ↦ h p.1 h1 p.2 h2 hne⟩,
      fun ⟨ha, h⟩ ↦ ⟨ha, fun i₁ h1 i₂ h2 hne ↦ h (i₁, i₂) ⟨⟨h1, h2⟩, hne⟩⟩⟩
  rw [heq]
  refine (isOpen_isPosCoeffs D).inter (isOpen_biInter_finset fun p _ ↦ ?_)
  have hset : {a : Fin D → ℝ | eigenEnergy D a p.1 ≠ eigenEnergy D a p.2} =
      (fun a : Fin D → ℝ ↦ eigenEnergy D a p.1 - eigenEnergy D a p.2) ⁻¹' ({(0 : ℝ)}ᶜ) := by
    ext a; simp [sub_ne_zero]
  rw [hset]
  exact isClosed_singleton.isOpen_compl.preimage
    ((continuous_eigenEnergy D p.1).sub (continuous_eigenEnergy D p.2))

private lemma basePerturb_latticeEnergy_ne {D B : ℕ} (hB : 2 ≤ B) {i₁ i₂ : ModeIndex D}
    (hne : i₁ ≠ i₂) (hi₁ : ∀ j : Fin D, (i₁ j : ℕ) ^ 2 < B)
    (hi₂ : ∀ j : Fin D, (i₂ j : ℕ) ^ 2 < B) :
    latticeEnergy D (fun j : Fin D ↦ (B : ℝ) ^ (j : ℕ)) i₁ ≠
      latticeEnergy D (fun j : Fin D ↦ (B : ℝ) ^ (j : ℕ)) i₂ := by
  let d : Fin D → ℤ := fun j ↦ ((i₁ j : ℕ) : ℤ) ^ 2 - ((i₂ j : ℕ) : ℤ) ^ 2
  have hd_ne : ∃ j : Fin D, d j ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨j, fun h0 ↦ hj (PNat.coe_inj.mp ?_)⟩
    have hnat : (i₁ j : ℕ) ^ 2 = (i₂ j : ℕ) ^ 2 := by exact_mod_cast sub_eq_zero.mp h0
    nlinarith
  have hd_bd : ∀ j : Fin D, |d j| ≤ (B : ℤ) - 1 := fun j ↦ by
    have h1 : ((i₁ j : ℕ) : ℤ) ^ 2 < (B : ℤ) := by exact_mod_cast hi₁ j
    have h2 : ((i₂ j : ℕ) : ℤ) ^ 2 < (B : ℤ) := by exact_mod_cast hi₂ j
    have h1n : (0 : ℤ) ≤ ((i₁ j : ℕ) : ℤ) ^ 2 := sq_nonneg _
    have h2n : (0 : ℤ) ≤ ((i₂ j : ℕ) : ℤ) ^ 2 := sq_nonneg _
    dsimp [d]; rw [abs_le]; omega
  let S : Finset (Fin D) := Finset.univ.filter fun j ↦ d j ≠ 0
  have hS : S.Nonempty := let ⟨j, hj⟩ := hd_ne; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let jmax : Fin D := S.max' hS
  have hjmax_mem : jmax ∈ S := Finset.max'_mem S hS
  have hjmax_ne : d jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
  have hB_pos : (0 : ℤ) < (B : ℤ) := by omega
  have hsplit : ∑ j : Fin D, d j * (B : ℤ) ^ (j : ℕ) =
      d jmax * (B : ℤ) ^ (jmax : ℕ) + ∑ j ∈ S.erase jmax, d j * (B : ℤ) ^ (j : ℕ) := by
    have hsub : ∑ j ∈ S, d j * (B : ℤ) ^ (j : ℕ) = ∑ j : Fin D, d j * (B : ℤ) ^ (j : ℕ) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
        have h0 : d j = 0 := by by_contra h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp [h0]
    rw [← hsub, Finset.add_sum_erase S (fun j ↦ d j * (B : ℤ) ^ (j : ℕ)) hjmax_mem]
  have htail : |∑ j ∈ S.erase jmax, d j * (B : ℤ) ^ (j : ℕ)| ≤ (B : ℤ) ^ (jmax : ℕ) - 1 := by
    have h1 : |∑ j ∈ S.erase jmax, d j * (B : ℤ) ^ (j : ℕ)| ≤
        ∑ j ∈ S.erase jmax, ((B : ℤ) - 1) * (B : ℤ) ^ (j : ℕ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hB_pos.le _)]
        exact mul_le_mul_of_nonneg_right (hd_bd j) (pow_nonneg hB_pos.le _))
    have h2 : ∑ j ∈ S.erase jmax, ((B : ℤ) - 1) * (B : ℤ) ^ (j : ℕ) =
        ∑ n ∈ (S.erase jmax).image Fin.val, ((B : ℤ) - 1) * (B : ℤ) ^ n :=
      (Finset.sum_image (f := fun n ↦ ((B : ℤ) - 1) * (B : ℤ) ^ n)
        (fun _ _ _ _ h ↦ Fin.ext h)).symm
    have h3 : ∑ n ∈ (S.erase jmax).image Fin.val, ((B : ℤ) - 1) * (B : ℤ) ^ n ≤
        ∑ n ∈ Finset.range (jmax : ℕ), ((B : ℤ) - 1) * (B : ℤ) ^ n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
        (fun _ _ _ ↦ mul_nonneg (by omega) (pow_nonneg hB_pos.le _))
      rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr (lt_of_le_of_ne
        (Finset.le_max' S r (Finset.erase_subset _ _ hr))
        fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h))
    have h4 : ∑ n ∈ Finset.range (jmax : ℕ), ((B : ℤ) - 1) * (B : ℤ) ^ n =
        (B : ℤ) ^ (jmax : ℕ) - 1 := by
      rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
    linarith
  have hsum_int : (∑ j : Fin D, d j * (B : ℤ) ^ (j : ℕ)) ≠ 0 := fun h0 ↦ by
    rw [hsplit] at h0
    have hpow : (0 : ℤ) < (B : ℤ) ^ (jmax : ℕ) := pow_pos hB_pos _
    have h1 : (1 : ℤ) ≤ |d jmax| := Int.one_le_abs hjmax_ne
    have h2 : (B : ℤ) ^ (jmax : ℕ) ≤ |d jmax * (B : ℤ) ^ (jmax : ℕ)| := by
      rw [abs_mul, abs_of_pos hpow]; nlinarith
    have h3 : |d jmax * (B : ℤ) ^ (jmax : ℕ)| ≤ (B : ℤ) ^ (jmax : ℕ) - 1 := by
      rw [eq_neg_of_add_eq_zero_left h0, abs_neg]; exact htail
    omega
  intro heq
  apply hsum_int
  apply Int.cast_injective (α := ℝ)
  push_cast
  have hsub := sub_eq_zero.mpr heq
  simp only [latticeEnergy_def, ← Finset.sum_sub_distrib] at hsub
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsub
  simp only [d, Int.cast_sub, Int.cast_pow, Int.cast_natCast]; ring

/-- Base-`B` energy perturbation `a r + t * B^r` producing positive coefficients that separate
all eigenvalues on a finite mode set `S`. -/
theorem exists_basePerturb_injOn {D B : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (S : Finset (ModeIndex D)) (hB : 2 ≤ B) (hbd : ∀ i ∈ S, ∀ j : Fin D, (i j : ℕ) ^ 2 < B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ,
      let v : Fin D → ℝ := fun r ↦ (B : ℝ) ^ (r : ℕ)
      let a' : Fin D → ℝ := fun r ↦ a r + t * v r
      IsPosCoeffs a' ∧ Set.InjOn (latticeEnergy D a') S ∧
        (∀ i : ModeIndex D,
          latticeEnergy D a' i = latticeEnergy D a i + t * latticeEnergy D v i) := by
  have ha' := (isPosCoeffs_def a).mp ha
  let v : Fin D → ℝ := fun r ↦ (B : ℝ) ^ (r : ℕ)
  have hv_pos : ∀ r : Fin D, 0 < v r := fun r ↦ by positivity
  let pairs : Finset (ModeIndex D × ModeIndex D) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  let badT : Finset ℝ := pairs.image fun p ↦
    -(latticeEnergy D a p.1 - latticeEnergy D a p.2) /
      (latticeEnergy D v p.1 - latticeEnergy D v p.2)
  obtain ⟨t, ht_mem, ht_not⟩ := ((Set.Ioo_infinite hδ).sdiff badT.finite_toSet).nonempty
  have hlin : ∀ i : ModeIndex D,
      latticeEnergy D (fun r ↦ a r + t * v r) i = latticeEnergy D a i + t * latticeEnergy D v i :=
    fun i ↦ by
      simp only [latticeEnergy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
  refine ⟨t, ht_mem,
    (isPosCoeffs_def _).mpr fun r ↦ by linarith [ha' r, mul_pos ht_mem.1 (hv_pos r)],
    fun i₁ hi₁ i₂ hi₂ heq ↦ ?_, hlin⟩
  by_contra hne
  have hv_ne : latticeEnergy D v i₁ - latticeEnergy D v i₂ ≠ 0 :=
    sub_ne_zero.mpr (basePerturb_latticeEnergy_ne hB hne (hbd i₁ hi₁) (hbd i₂ hi₂))
  have he0 : (latticeEnergy D a i₁ - latticeEnergy D a i₂) +
      t * (latticeEnergy D v i₁ - latticeEnergy D v i₂) = 0 := by linarith [hlin i₁, hlin i₂, heq]
  have ht_eq : t = -(latticeEnergy D a i₁ - latticeEnergy D a i₂) /
      (latticeEnergy D v i₁ - latticeEnergy D v i₂) := by field_simp [hv_ne]; linarith
  exact ht_not (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₁, hi₂⟩, hne⟩, ht_eq.symm⟩))

/-- `{a | IsPosCoeffs a}` is contained in the closure of `nonTieLocus k D`. -/
theorem isPosCoeffs_subset_closure_nonTieLocus (k D : ℕ) :
    {a : Fin D → ℝ | IsPosCoeffs a} ⊆ closure (nonTieLocus k D) := by
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  let B : ℕ := k ^ 2 + 2
  let v : Fin D → ℝ := fun j ↦ (B : ℝ) ^ (j : ℕ)
  let δ : ℝ := ε / (∑ j : Fin D, v j + 1)
  have hv_pos : ∀ j : Fin D, 0 < v j := fun j ↦ by positivity
  have hδ : 0 < δ := by positivity
  have hbd : ∀ i ∈ eligibleModes k D, ∀ j : Fin D, (i j : ℕ) ^ 2 < B := fun i hi j ↦ by
    have hj : (i j : ℕ) ≤ k := (Nat.le_of_dvd (Finset.prod_pos fun r _ ↦ (i r).pos)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).trans (mem_eligibleModes_iff.mp hi)
    change (i j : ℕ) ^ 2 < k ^ 2 + 2; nlinarith
  obtain ⟨t, ht_mem, ha', hinj, _⟩ :=
    exists_basePerturb_injOn ha (eligibleModes k D) (by omega) hbd hδ
  refine ⟨fun j ↦ a j + t * v j, ?_, ?_⟩
  · refine mem_nonTieLocus_iff.mpr ⟨ha', fun i₁ h1 i₂ h2 hne heq ↦ hne (hinj h1 h2 ?_)⟩
    rw [eigenEnergy_eq_pi_sq_mul_latticeEnergy, eigenEnergy_eq_pi_sq_mul_latticeEnergy] at heq
    exact (mul_eq_mul_left_iff.mp heq).resolve_right (pow_ne_zero 2 Real.pi_ne_zero)
  · rw [dist_comm, dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos ht_mem.1 (hv_pos j))]
    have hv_le := Finset.single_le_sum (fun r _ ↦ (hv_pos r).le) (Finset.mem_univ j)
    calc t * v j < δ * v j := mul_lt_mul_of_pos_right ht_mem.2 (hv_pos j)
      _ ≤ δ * (∑ r : Fin D, v r + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := by dsimp [δ]; rw [div_mul_cancel₀ _ (by positivity)]

/-- `nonTieLocus k D` is dense inside `{a : Fin D → ℝ // IsPosCoeffs a}`. -/
theorem dense_nonTieLocus (k D : ℕ) :
    Dense {a : {a : Fin D → ℝ // IsPosCoeffs a} | a.1 ∈ nonTieLocus k D} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨⟨a, ha⟩, haU⟩
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  obtain ⟨b, hbV, hbL⟩ := mem_closure_iff.mp
    (isPosCoeffs_subset_closure_nonTieLocus k D ha) V hV haU
  exact ⟨⟨b, hbL.1⟩, hbV, hbL⟩

private lemma ord_eq_on_nonTie_nbhd {D : ℕ}
    {ord₁ ord₂ : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord₁ : IsValidOrderingSelector D ord₁) (hord₂ : IsValidOrderingSelector D ord₂)
    {k : ℕ} {a₀ a : Fin D → ℝ} (ha₀ : a₀ ∈ nonTieLocus k D) (ha : IsPosCoeffs a)
    (hord_pres : ∀ i₁ ∈ eligibleModes k D, ∀ i₂ ∈ eligibleModes k D,
      eigenEnergy D a₀ i₁ < eigenEnergy D a₀ i₂ → eigenEnergy D a i₁ < eigenEnergy D a i₂) :
    ∀ m < k, ord₁ a₀ m = ord₂ a m := by
  have h1_eig := (isValidOrderingSelector_def D ord₁).mp hord₁ a₀ ha₀.1
  have h2_eig := (isValidOrderingSelector_def D ord₂).mp hord₂ a ha
  have h1 := (isEigenOrdering_def D a₀ (ord₁ a₀)).mp h1_eig
  have h2 := (isEigenOrdering_def D a (ord₂ a)).mp h2_eig
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm1 := prod_le_of_pos_le ha₀.1 h1_eig hm
    have hm2 := prod_le_of_pos_le ha h2_eig hm
    by_contra hne
    obtain ⟨n, hn⟩ := h1.1.surjective (ord₂ a m)
    have hn_ne_m : n ≠ m := fun heq ↦ hne (heq ▸ hn)
    have hm_lt_n : m < n := by
      rcases lt_trichotomy n m with hlt | heq | hgt
      · exfalso; rw [ih n hlt (lt_trans hlt hm)] at hn; exact hlt.ne (h2.1.injective hn)
      · exact absurd heq hn_ne_m
      · exact hgt
    have hE0 : eigenEnergy D a₀ (ord₁ a₀ m) < eigenEnergy D a₀ (ord₂ a m) := by
      rw [← hn]
      exact lt_of_le_of_ne (h1.2 hm_lt_n.le)
        (ha₀.2 _ hm1 _ (hn ▸ hm2) fun heq ↦ hn_ne_m.symm (h1.1.injective heq))
    have hEa := hord_pres _ hm1 _ hm2 hE0
    obtain ⟨p, hp⟩ := h2.1.surjective (ord₁ a₀ m)
    have hp_ge_m : m ≤ p := by
      by_contra hlt; rw [not_le] at hlt
      rw [← ih p hlt (lt_trans hlt hm)] at hp; exact hlt.ne (h1.1.injective hp)
    exact not_le_of_gt hEa (hp ▸ h2.2 hp_ge_m)

/-- On `nonTieLocus k D`, any two valid ordering selectors agree on the first `k` modes. -/
theorem ord_eq_on_nonTieLocus {D : ℕ} {ord₁ ord₂ : (Fin D → ℝ) → ℕ → ModeIndex D}
    (hord₁ : IsValidOrderingSelector D ord₁) (hord₂ : IsValidOrderingSelector D ord₂)
    {k : ℕ} {a : Fin D → ℝ} (ha : a ∈ nonTieLocus k D) :
    ∀ m < k, ord₁ a m = ord₂ a m :=
  ord_eq_on_nonTie_nbhd hord₁ hord₂ ha ha.1 (fun _ _ _ _ h ↦ h)

private lemma exists_open_nbhd_ord_const {D : ℕ}
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord)
    (k : ℕ) (a₀ : nonTieLocus k D) :
    ∃ U : Set (nonTieLocus k D), IsOpen U ∧ a₀ ∈ U ∧
      ∀ a ∈ U, ∀ m < k, ord a.1 m = ord a₀.1 m := by
  let pairs : Finset (ModeIndex D × ModeIndex D) :=
    (eligibleModes k D ×ˢ eligibleModes k D).filter fun p ↦
      eigenEnergy D a₀.1 p.1 < eigenEnergy D a₀.1 p.2
  let V : Set (Fin D → ℝ) := {a : Fin D → ℝ | IsPosCoeffs a} ∩
    ⋂ p ∈ pairs, {a : Fin D → ℝ | eigenEnergy D a p.1 < eigenEnergy D a p.2}
  have hV_open : IsOpen V := by
    refine (isOpen_isPosCoeffs D).inter (isOpen_biInter_finset fun p _ ↦ ?_)
    have hset : {a : Fin D → ℝ | eigenEnergy D a p.1 < eigenEnergy D a p.2} =
        (fun a : Fin D → ℝ ↦ eigenEnergy D a p.1 - eigenEnergy D a p.2) ⁻¹' Set.Iio 0 := by
      ext a; simp
    rw [hset]
    exact isOpen_Iio.preimage ((continuous_eigenEnergy D p.1).sub (continuous_eigenEnergy D p.2))
  refine ⟨Subtype.val ⁻¹' V, hV_open.preimage continuous_subtype_val,
    ⟨a₀.2.1, Set.mem_iInter₂.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2⟩, fun a ha m hm ↦ ?_⟩
  exact (ord_eq_on_nonTie_nbhd hord hord a₀.2 ha.1 (fun i₁ h1 i₂ h2 hlt ↦
    Set.mem_iInter₂.mp ha.2 (i₁, i₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hlt⟩))
    m hm).symm

/-- On `nonTieLocus k D`, `eigenvectorAt ord k` is locally constant for every valid `ord`. -/
theorem locallyConstant_eigenvectorAt_on_nonTieLocus {D : ℕ}
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) (k : ℕ) :
    IsLocallyConstant (fun a : nonTieLocus k D ↦ eigenvectorAt ord k a.1) := by
  have hord' := (isValidOrderingSelector_def D ord).mp hord
  rw [IsLocallyConstant.iff_exists_open]
  intro a₀
  by_cases hk : 1 ≤ k
  · obtain ⟨U, hU, ha₀U, hconst⟩ := exists_open_nbhd_ord_const hord k a₀
    exact ⟨U, hU, ha₀U, fun a ha ↦ by simp only [eigenvectorAt_def, hconst a ha (k - 1) (by omega)]⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun a _ ↦ ?_⟩
    simp only [eigenvectorAt_def, Nat.zero_sub]
    have h_eq1 : ∀ i ∈ eligibleModes 1 D, i = (fun _ ↦ 1) := fun i hi ↦ by
      rw [mem_eligibleModes_iff] at hi; ext j
      have hle := Nat.le_of_dvd (Finset.prod_pos fun r _ ↦ (i r).pos)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      have hpos := (i j).pos
      have : (i j : ℕ) = 1 := by omega
      simpa using this
    rw [h_eq1 _ (prod_le_of_pos_le a.2.1 (hord' a.1 a.2.1) Nat.zero_lt_one),
      h_eq1 _ (prod_le_of_pos_le a₀.2.1 (hord' a₀.1 a₀.2.1) Nat.zero_lt_one)]

/-- On `nonTieLocus k D`, `eigenspaceUpTo ord k` is locally constant for every valid `ord`. -/
theorem locallyConstant_eigenspaceUpTo_on_nonTieLocus {D : ℕ}
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) (k : ℕ) :
    IsLocallyConstant (fun a : nonTieLocus k D ↦ eigenspaceUpTo ord k a.1) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro a₀
  obtain ⟨U, hU, ha₀U, hconst⟩ := exists_open_nbhd_ord_const hord k a₀
  refine ⟨U, hU, ha₀U, fun a ha ↦ ?_⟩
  simp only [eigenspaceUpTo_def]; congr 2; ext i
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, hconst a ha m hm ▸ h⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, hm, (hconst a ha m hm).symm ▸ h⟩⟩

end BoxExclusionAndPart1

end Papers.arxiv_2509_23249
