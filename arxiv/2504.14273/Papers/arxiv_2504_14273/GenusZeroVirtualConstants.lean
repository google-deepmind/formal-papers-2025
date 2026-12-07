module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Jinzenji, Ken Kuwata, "Elliptic
   Virtual Structure Constants and Gromov-Witten Invariants for Complete Intersections in
   Weighted Projective Space", arXiv:2504.14273v5, https://arxiv.org/abs/2504.14273, DOI:
   https://doi.org/10.3842/SIGMA.2026.023. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2504_14273.ResidueFoundations
public import Papers.arxiv_2504_14273.WeightedCompleteIntersection

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Genus-0 Multi-Point Virtual Structure Constants and Residue Helpers

This module formalizes under standard Lean axioms the genus-$0$ multi-point virtual structure
constants $w(\mathcal{O}_{h^\alpha} \mathcal{O}_{h^\beta} \mid \prod_p
(\mathcal{O}_{h^p})^{n_p})_{0, d}$ of weighted complete intersections
$P(a_1, \dots, a_N \mid k_1, \dots, k_m)$, their selection rule, string and divisor reduction
identities, degree-$1$ closed-form reduction, the $P(1, 1, 1, 1, 2 \mid 6)$ degree-$1$
evaluation ($8316$), and an algebraic pole-residue congruence helper.

## Main declarations

- **Algebraic residue evaluation helper**: `residue_div_pow_mul_of_sub_eq`,
  `residue_div_pow_mul_of_sub_eq_sum`.
- **Genus-$0$ multi-point virtual structure constants**: `genusZeroPrevVar`,
  `genusZeroIntegrand`, `genusZeroIntegrand_def`, `genusZeroIntegrand_prod_cancel`,
  `genusZeroVirtualConst`, `genusZeroVirtualConst_selectionRule`, `stripZeroOne`,
  `genusZeroVirtualConst_string_divisor`, `genusZeroVirtualConst_one_eq_of_sel`,
  `genusZeroVirtualConst_P11112_6_two_zero_one`.
- **Erratum 3 witness**: `genusZeroPrintedSpuriousIntegrand`,
  `genusZeroPrintedSpuriousIntegrand_homog`, `genusZeroPrintedSpurious_one_eq_zero`.

## Source correspondence

Source file: `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22
(2026), 023).

- Section 3, lines 174–207: `genusZeroIntegrand`,
  `genusZeroVirtualConst`, `genusZeroVirtualConst_selectionRule`,
  `genusZeroVirtualConst_string_divisor`, `genusZeroVirtualConst_one_eq_of_sel`.
- Section 5.2, lines 602–603: `genusZeroVirtualConst_P11112_6_two_zero_one`.

## Formalization Notes

- **Genus-$0$ integrand product upper bound (Section 3, line 188)**: The displayed product
  $\prod_{j=1}^d \frac{\prod_{p=1}^m e_{k_p}(z_{j-1}, z_j)}{(\prod_{p=1}^m k_p z_j)(2 z_j -
  z_{j-1} - z_{j+1})}$ multiplies by $\prod_{p=1}^m k_p z_d$, canceling the $j = d$ factor
  $\prod_{p=1}^m k_p z_d$, while leaving an unbound propagator factor $2 z_d - z_{d-1} - z_{d+1}$
  at $j = d$ where line 193 defines $z_d$ as the terminal vertex with residue only at $z_d = 0$.
  Including a $j = d$ propagator $(2 z_d - z_{d-1} - 0)$ shifts complex homogeneity degree by
  $-1$, contradicting the genus-$0$ selection rule (`genusZeroPrintedSpuriousIntegrand_homog`)
  and giving $0$ at $d = 1$ on $P(1, 1, 1, 1, 2 \mid 6)$ (`genusZeroPrintedSpurious_one_eq_zero`),
  whereas the true interior product $1 \le j \le d - 1$ recovers
  `genusZeroVirtualConst weightsP11112 ![6] 2 0 1 0 = 8316` (`2772 q` in the mirror map).
-/

@[expose] public section


open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

/-! ### 1. Fast Algebraic Pole-Residue Congruence Helper -/

section ResidueAlgebraicHelper

/-- **Fast algebraic pole-residue congruence formula.** If `P, Q, S, R : ℂ → ℂ` are analytic at `0`
with `Q 0 ≠ 0` and `P t - Q t * S t = t ^ (M + 1) * R t` identically, then the residue at any
pole `p : ℂ` of `P (z - p) / ((z - p) ^ (M + 1) * Q (z - p))` equals
`iteratedDeriv M S 0 / M!`. -/
theorem residue_div_pow_mul_of_sub_eq {P Q S R : ℂ → ℂ} {M : ℕ} (p : ℂ)
    (_hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hS : AnalyticAt ℂ S 0)
    (hR : AnalyticAt ℂ R 0) (hQ0 : Q 0 ≠ 0)
    (hcong : ∀ t : ℂ, P t - Q t * S t = t ^ (M + 1) * R t) :
    TauCeti.Contour.residue (fun z ↦ P (z - p) / ((z - p) ^ (M + 1) * Q (z - p))) p =
      iteratedDeriv M S 0 / (M.factorial : ℂ) := by
  have hQne : ∀ᶠ z in 𝓝[≠] p, Q (z - p) ≠ 0 := by
    have hcont : ContinuousAt (fun z ↦ Q (z - p)) p :=
      hQ.continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self p)
    have hQp : Q (p - p) ≠ 0 := by rwa [sub_self]
    exact (hcont.eventually_ne hQp).filter_mono nhdsWithin_le_nhds
  have hsplit : (fun z ↦ P (z - p) / ((z - p) ^ (M + 1) * Q (z - p))) =ᶠ[𝓝[≠] p]
      (fun z ↦ S (z - p) / (z - p) ^ (M + 1)) + fun z ↦ R (z - p) / Q (z - p) := by
    filter_upwards [hQne, self_mem_nhdsWithin] with z hQz hzp
    have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
    have hpow : (z - p) ^ (M + 1) ≠ 0 := pow_ne_zero _ hzp'
    have hc := hcong (z - p)
    have hPeq : P (z - p) = Q (z - p) * S (z - p) + (z - p) ^ (M + 1) * R (z - p) := by
      linear_combination hc
    simp only [Pi.add_apply, hPeq]
    field_simp [hQz, hpow]
  have hSsub : AnalyticAt ℂ (fun z ↦ S (z - p)) p :=
    hS.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self p)
  have hRQ : AnalyticAt ℂ (fun z ↦ R (z - p) / Q (z - p)) p :=
    (hR.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self p)).div
      (hQ.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self p))
      (by rwa [sub_self])
  have hmero1 : MeromorphicAt (fun z ↦ S (z - p) / (z - p) ^ (M + 1)) p :=
    hSsub.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow (M + 1)).meromorphicAt
  rw [TauCeti.Contour.residue_congr_nhdsNE hsplit,
    TauCeti.Contour.residue_add hmero1 hRQ.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hRQ, add_zero,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hSsub M]
  have hshift : iteratedDeriv M (fun z ↦ S (z - p)) p = iteratedDeriv M S 0 := by
    rw [iteratedDeriv_comp_sub_const M S p]
    dsimp only
    rw [sub_self]
  rw [hshift]

/-- Specialization of `residue_div_pow_mul_of_sub_eq` to a finite Taylor polynomial
`S t = ∑ r ∈ Finset.range (M + 1), c r * t ^ r`, directly extracting `c M`. -/
theorem residue_div_pow_mul_of_sub_eq_sum {P Q R : ℂ → ℂ} {M : ℕ} (c : ℕ → ℂ) (p : ℂ)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0) (hQ0 : Q 0 ≠ 0)
    (hcong : ∀ t : ℂ,
      P t - Q t * (∑ r ∈ Finset.range (M + 1), c r * t ^ r) = t ^ (M + 1) * R t) :
    TauCeti.Contour.residue (fun z ↦ P (z - p) / ((z - p) ^ (M + 1) * Q (z - p))) p =
      c M := by
  let S : ℂ → ℂ := fun t ↦ ∑ r ∈ Finset.range (M + 1), c r * t ^ r
  have hS : AnalyticAt ℂ S 0 := by
    refine Finset.analyticAt_fun_sum _ fun r _ ↦ analyticAt_const.mul (analyticAt_id.pow r)
  rw [residue_div_pow_mul_of_sub_eq p hP hQ hS hR hQ0 hcong]
  have hcont : ∀ r ∈ Finset.range (M + 1), ContDiffAt ℂ M (fun t : ℂ ↦ c r * t ^ r) 0 :=
    fun r _ ↦ by fun_prop
  change iteratedDeriv M (fun t ↦ ∑ r ∈ Finset.range (M + 1), c r * t ^ r) 0 /
      (M.factorial : ℂ) = c M
  rw [iteratedDeriv_fun_sum hcont]
  have hterm : ∀ r ∈ Finset.range (M + 1),
      iteratedDeriv M (fun t : ℂ ↦ c r * t ^ r) 0 =
        if r = M then c M * (M.factorial : ℂ) else 0 := fun r _ ↦ by
    rw [iteratedDeriv_const_mul_field (c r) (fun t : ℂ ↦ t ^ r), iteratedDeriv_pow]
    rcases lt_trichotomy r M with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero,
        zero_mul, mul_zero]
    · rw [ite_eq_left rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    · rw [ite_eq_right hgt.ne', zero_pow (Nat.sub_ne_zero_of_lt hgt), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  have hfac : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  exact mul_div_cancel_right₀ (c M) hfac

end ResidueAlgebraicHelper

/-! ### 2. Genus-0 Multi-Point Virtual Structure Constants -/

section GenusZeroVirtualConstants

noncomputable section

/-- Previous vertex variable along a degree-`d` genus-`0` chain `(z₀, zs 0, ..., zs (d-1))`:
equals `z₀` at `j = 0` and `zs ⟨j - 1, _⟩` for `j ≥ 1`. -/
def genusZeroPrevVar {d : ℕ} (z₀ : ℂ) (zs : Fin d → ℂ) (j : Fin d) : ℂ :=
  if hj : j.val = 0 then z₀ else zs ⟨j.val - 1, by omega⟩

@[simp, grind =]
lemma genusZeroPrevVar_zero {d : ℕ} (hd : 0 < d) (z₀ : ℂ) (zs : Fin d → ℂ) :
    genusZeroPrevVar z₀ zs ⟨0, hd⟩ = z₀ := by
  simp [genusZeroPrevVar]

@[simp, grind =]
lemma genusZeroPrevVar_succ {d : ℕ} (z₀ : ℂ) (zs : Fin d → ℂ) (j : ℕ) (hj : j + 1 < d) :
    genusZeroPrevVar z₀ zs ⟨j + 1, hj⟩ = zs ⟨j, by omega⟩ := by
  simp [genusZeroPrevVar]

private lemma genusZeroPrevVar_scale {d : ℕ} (c z₀ : ℂ) (zs : Fin d → ℂ) (j : Fin d) :
    genusZeroPrevVar (c * z₀) (fun i ↦ c * zs i) j = c * genusZeroPrevVar z₀ zs j := by
  unfold genusZeroPrevVar; split_ifs <;> rfl

/-- Integrand of the genus-`0` multi-point virtual structure constant
$w(\mathcal{O}_{h^\alpha}\mathcal{O}_{h^\beta} \mid \prod_p (\mathcal{O}_{h^p})^{n_p})_{0, d}$
for $d \ge 1$ (`hd : 1 ≤ d`). Interior propagators and $(\prod_l k_l z_j)^{-1}$ run strictly over
interior vertices $1 \le j \le d - 1$ (`j.val + 1 < d`). -/
def genusZeroIntegrand {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β d : ℕ) (hd : 1 ≤ d)
    (n : Fin (N - m) → ℕ) (z₀ : ℂ) (zs : Fin d → ℂ) : ℂ :=
  ((z₀ ^ α * (zs ⟨d - 1, by omega⟩) ^ β) /
      (((∏ i : Fin N, (a i : ℂ)) ^ (d + 1)) * (z₀ ^ N * ∏ j : Fin d, (zs j) ^ N))) *
    (∏ j : Fin d,
      (∏ l : Fin m, polyE (k l) (genusZeroPrevVar z₀ zs j) (zs j)) /
        polyQ a (genusZeroPrevVar z₀ zs j) (zs j)) *
    (∏ j ∈ (Finset.univ : Finset (Fin d)).attach,
      if hj : j.val.val + 1 < d then
        1 / ((∏ l : Fin m, (k l : ℂ) * zs j.val) *
          (2 * zs j.val - genusZeroPrevVar z₀ zs j.val - zs ⟨j.val.val + 1, hj⟩))
      else 1) *
    (∏ p : Fin (N - m),
      (∑ j : Fin d, polyW p.val (genusZeroPrevVar z₀ zs j) (zs j)) ^ (n p))

/-- Explicit product-over-`Fin (d - 1)` formulation of `genusZeroIntegrand`. -/
theorem genusZeroIntegrand_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β d : ℕ)
    (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) (z₀ : ℂ) (zs : Fin d → ℂ) :
    genusZeroIntegrand a k α β d hd n z₀ zs =
      ((z₀ ^ α * (zs ⟨d - 1, by omega⟩) ^ β) /
          (((∏ i : Fin N, (a i : ℂ)) ^ (d + 1)) * (z₀ ^ N * ∏ j : Fin d, (zs j) ^ N))) *
        (∏ j : Fin d,
          (∏ l : Fin m, polyE (k l) (genusZeroPrevVar z₀ zs j) (zs j)) /
            polyQ a (genusZeroPrevVar z₀ zs j) (zs j)) *
        (∏ j : Fin (d - 1),
          1 / ((∏ l : Fin m, (k l : ℂ) * zs ⟨j.val, by omega⟩) *
            (2 * zs ⟨j.val, by omega⟩ - genusZeroPrevVar z₀ zs ⟨j.val, by omega⟩ -
              zs ⟨j.val + 1, by omega⟩))) *
        (∏ p : Fin (N - m),
          (∑ j : Fin d, polyW p.val (genusZeroPrevVar z₀ zs j) (zs j)) ^ (n p)) := by
  unfold genusZeroIntegrand
  congr 1; congr 1
  rw [Finset.prod_attach (Finset.univ : Finset (Fin d))
    (fun j ↦ if hj : j.val + 1 < d then
      1 / ((∏ l : Fin m, (k l : ℂ) * zs j) *
        (2 * zs j - genusZeroPrevVar z₀ zs j - zs ⟨j.val + 1, hj⟩)) else 1)]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun j : Fin d ↦ j.val + 1 < d)]
  have hrest : (∏ x ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val + 1 < d),
      if hj : x.val + 1 < d then
        1 / ((∏ l : Fin m, (k l : ℂ) * zs x) *
          (2 * zs x - genusZeroPrevVar z₀ zs x - zs ⟨x.val + 1, hj⟩))
      else 1) = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    simp [(Finset.mem_filter.mp hx).2]
  rw [hrest, mul_one]
  refine Finset.prod_bij
    (fun j hj ↦ (⟨j.val, Nat.lt_sub_of_add_lt (Finset.mem_filter.mp hj).2⟩ : Fin (d - 1)))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _
    have hb' : b.val + 1 < d := by omega
    exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩, Fin.ext rfl⟩
  · intro j hj
    have hjlt : j.val + 1 < d := (Finset.mem_filter.mp hj).2
    simp [hjlt]

/-- Algebraic cancellation identity showing that multiplying the naive `1 ≤ j ≤ d` product
`∏ j : Fin d, 1 / ∏ l, (k l * zs j)` by the terminal factor `∏ l, k l * zs ⟨d - 1, hd⟩` yields the
interior product `1 ≤ j ≤ d - 1` whenever `(∏ l, k l) * zs ⟨d - 1, hd⟩ ≠ 0`. -/
theorem genusZeroIntegrand_prod_cancel {m d : ℕ} (k : Fin m → ℕ) (hd : 1 ≤ d) (zs : Fin d → ℂ)
    (hne : ∏ l : Fin m, (k l : ℂ) * zs ⟨d - 1, by omega⟩ ≠ 0) :
    (∏ j : Fin d, (1 / ∏ l : Fin m, (k l : ℂ) * zs j)) *
        (∏ l : Fin m, (k l : ℂ) * zs ⟨d - 1, by omega⟩) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val + 1 < d),
        (1 / ∏ l : Fin m, (k l : ℂ) * zs j) := by
  let last : Fin d := ⟨d - 1, by omega⟩
  rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ 1 / ∏ l : Fin m, (k l : ℂ) * zs j)
    (Finset.mem_univ last), mul_assoc, one_div_mul_cancel hne, mul_one]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, last]
  change j ≠ (⟨d - 1, by omega⟩ : Fin d) ↔ j.val + 1 < d
  rw [ne_eq, Fin.ext_iff]
  dsimp only
  omega

/-- Genus-$0$ multi-point virtual structure constant
$w(\mathcal{O}_{h^\alpha} \mathcal{O}_{h^\beta} \mid \prod_p (\mathcal{O}_{h^p})^{n_p})_{0, d}$. -/
def genusZeroVirtualConst {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β d : ℕ)
    (n : Fin (N - m) → ℕ) : ℂ :=
  if hd : d = 0 then
    if ∃ c : Fin (N - m), n = Pi.single c 1 ∧ α + β + c.val = N - m - 1 then
      (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))
    else 0
  else
    seqChainResidue d 0 fun zs ↦
      TauCeti.Contour.residue
        (fun z₀ ↦ genusZeroIntegrand a k α β d (Nat.one_le_iff_ne_zero.mpr hd) n z₀ zs) 0

@[simp, grind =]
theorem genusZeroVirtualConst_zero {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β : ℕ)
    (n : Fin (N - m) → ℕ) :
    genusZeroVirtualConst a k α β 0 n =
      if ∃ c : Fin (N - m), n = Pi.single c 1 ∧ α + β + c.val = N - m - 1 then
        (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))
      else 0 := by
  simp [genusZeroVirtualConst]

theorem genusZeroVirtualConst_of_pos {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β : ℕ)
    {d : ℕ} (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) :
    genusZeroVirtualConst a k α β d n =
      seqChainResidue d 0 fun zs ↦
        TauCeti.Contour.residue
          (fun z₀ ↦ genusZeroIntegrand a k α β d hd n z₀ zs) 0 := by
  simp [genusZeroVirtualConst, Nat.ne_of_gt hd]

/-- Classical $d = 0$ single-insertion evaluation. -/
theorem genusZeroVirtualConst_zero_single {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (α β : ℕ) (c : Fin (N - m)) :
    genusZeroVirtualConst a k α β 0 (Pi.single c 1) =
      if α + β + c.val = N - m - 1 then
        (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))
      else 0 := by
  rw [genusZeroVirtualConst_zero]
  by_cases hsum : α + β + c.val = N - m - 1
  · have hex : ∃ c' : Fin (N - m),
        (Pi.single c 1 : Fin (N - m) → ℕ) = Pi.single c' 1 ∧ α + β + c'.val = N - m - 1 :=
      ⟨c, rfl, hsum⟩
    rw [ite_eq_left hex, ite_eq_left hsum]
  · rw [ite_eq_right hsum, ite_eq_right]
    rintro ⟨c', hc', hc'sum⟩
    have hc_eq : c' = c := by
      have h1 : (Pi.single c 1 : Fin (N - m) → ℕ) c' = (Pi.single c' 1 : Fin (N - m) → ℕ) c' :=
        congr_fun hc' c'
      rw [Pi.single_eq_same] at h1
      by_contra hne
      have h0 : (Pi.single c 1 : Fin (N - m) → ℕ) c' = 0 := Pi.single_eq_of_ne hne 1
      rw [h0] at h1
      exact zero_ne_one h1
    subst hc_eq; exact hsum hc'sum

private lemma genusZeroIntegrand_homog {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (α β d : ℕ) (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) (ha : ∀ i, 1 ≤ a i) :
    IsComplexHomogeneous
      ((α : ℤ) + (β : ℤ) - firstChernCoeff a k * (d : ℤ) - ((N : ℤ) - m - 1) - (d : ℤ) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1))
      (fun v : Fin (d + 1) → ℂ ↦
        genusZeroIntegrand a k α β d hd n (v 0) (fun j ↦ v j.succ)) := by
  have h1 : IsComplexHomogeneous ((α : ℤ) + (β : ℤ) - ((N : ℤ) * (d + 1 : ℤ)))
      (fun v : Fin (d + 1) → ℂ ↦
        ((v 0) ^ α * (v (Fin.succ ⟨d - 1, by omega⟩)) ^ β) /
          (((∏ i : Fin N, (a i : ℂ)) ^ (d + 1)) *
            ((v 0) ^ N * ∏ j : Fin d, (v j.succ) ^ N))) := by
    intro c hc v
    have hprod_pow : (∏ j : Fin d, (c * v j.succ) ^ N) =
        c ^ (d * N) * ∏ j : Fin d, (v j.succ) ^ N := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, mul_comm N d]
    dsimp only
    rw [mul_pow, mul_pow, mul_pow, hprod_pow]
    have hcz : c ^ ((α : ℤ) + (β : ℤ) - (N : ℤ) * ((d : ℤ) + 1)) *
        ((c : ℂ) ^ N * c ^ (d * N)) = c ^ α * c ^ β := by
      rw [← zpow_natCast c N, ← zpow_natCast c (d * N), ← zpow_add₀ hc, ← zpow_add₀ hc,
        ← zpow_natCast c α, ← zpow_natCast c β, ← zpow_add₀ hc]
      congr 1; push_cast; ring
    have hden_ne : c ^ N * c ^ (d * N) ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc)
    have hnum : (c ^ α * v 0 ^ α * (c ^ β * v (Fin.succ ⟨d - 1, by omega⟩) ^ β)) =
        (c ^ α * c ^ β) * (v 0 ^ α * v (Fin.succ ⟨d - 1, by omega⟩) ^ β) := by ring
    have hden : ((∏ i : Fin N, (a i : ℂ)) ^ (d + 1) *
          (c ^ N * v 0 ^ N * (c ^ (d * N) * ∏ j : Fin d, v j.succ ^ N))) =
        (c ^ N * c ^ (d * N)) * ((∏ i : Fin N, (a i : ℂ)) ^ (d + 1) *
          (v 0 ^ N * ∏ j : Fin d, v j.succ ^ N)) := by ring
    rw [hnum, hden, ← hcz]
    field_simp [hden_ne]
  have hprev : ∀ j : Fin d, IsComplexHomogeneous 1
      (fun v : Fin (d + 1) → ℂ ↦ genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) := fun j c hc v ↦ by
    simpa only [zpow_one] using genusZeroPrevVar_scale c (v 0) (fun i ↦ v i.succ) j
  have h2 : IsComplexHomogeneous
      ((d : ℤ) * (∑ l : Fin m, ((k l : ℤ) + 1) - ∑ i : Fin N, ((a i : ℤ) - 1)))
      (fun v : Fin (d + 1) → ℂ ↦
        ∏ j : Fin d,
          (∏ l : Fin m, polyE (k l) (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) /
            polyQ a (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) := by
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin d)), IsComplexHomogeneous
        (∑ l : Fin m, ((k l : ℤ) + 1) - ∑ i : Fin N, ((a i : ℤ) - 1))
        (fun v : Fin (d + 1) → ℂ ↦
          (∏ l : Fin m, polyE (k l) (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) /
            polyQ a (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) := fun j _ ↦ by
      refine IsComplexHomogeneous.div
        (IsComplexHomogeneous.prod Finset.univ fun l _ ↦
          (hprev j).polyE (k l) (IsComplexHomogeneous.coord j.succ)) ?_
      have hq := (hprev j).polyQ a (IsComplexHomogeneous.coord j.succ)
      have hdeg : (∑ i : Fin N, ((a i - 1 : ℕ) : ℤ)) = ∑ i : Fin N, ((a i : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := ha i; omega
      rwa [hdeg] at hq
    have hprod := IsComplexHomogeneous.prod Finset.univ hfac
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hprod
    exact hprod
  have h3 : IsComplexHomogeneous (-((d : ℤ) - 1) * ((m : ℤ) + 1))
      (fun v : Fin (d + 1) → ℂ ↦
        ∏ j : Fin (d - 1),
          1 / ((∏ l : Fin m, (k l : ℂ) * v (Fin.succ ⟨j.val, by omega⟩)) *
            (2 * v (Fin.succ ⟨j.val, by omega⟩) -
              genusZeroPrevVar (v 0) (fun i ↦ v i.succ) ⟨j.val, by omega⟩ -
              v (Fin.succ ⟨j.val + 1, by omega⟩)))) := by
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin (d - 1))),
        IsComplexHomogeneous (-((m : ℤ) + 1))
          (fun v : Fin (d + 1) → ℂ ↦
            1 / ((∏ l : Fin m, (k l : ℂ) * v (Fin.succ ⟨j.val, by omega⟩)) *
              (2 * v (Fin.succ ⟨j.val, by omega⟩) -
                genusZeroPrevVar (v 0) (fun i ↦ v i.succ) ⟨j.val, by omega⟩ -
                v (Fin.succ ⟨j.val + 1, by omega⟩)))) := fun j _ c hc v ↦ by
      dsimp only
      have hkm : (∏ l : Fin m, (k l : ℂ) * (c * v (Fin.succ ⟨j.val, by omega⟩))) =
          c ^ m * (∏ l : Fin m, (k l : ℂ) * v (Fin.succ ⟨j.val, by omega⟩)) := by
        have hmul : ∀ l : Fin m, (k l : ℂ) * (c * v (Fin.succ ⟨j.val, by omega⟩)) =
            c * ((k l : ℂ) * v (Fin.succ ⟨j.val, by omega⟩)) := fun l ↦ by ring
        simp_rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hprop : 2 * (c * v (Fin.succ ⟨j.val, by omega⟩)) -
          genusZeroPrevVar (c * v 0) (fun i ↦ c * v i.succ) ⟨j.val, by omega⟩ -
          c * v (Fin.succ ⟨j.val + 1, by omega⟩) =
          c * (2 * v (Fin.succ ⟨j.val, by omega⟩) -
            genusZeroPrevVar (v 0) (fun i ↦ v i.succ) ⟨j.val, by omega⟩ -
            v (Fin.succ ⟨j.val + 1, by omega⟩)) := by
        rw [genusZeroPrevVar_scale]; ring
      rw [hkm, hprop, zpow_neg, zpow_add_one₀ hc, zpow_natCast]
      have hcm1 : c ^ m * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) hc
      set A : ℂ := ∏ l : Fin m, (k l : ℂ) * v (Fin.succ ⟨j.val, by omega⟩)
      set B : ℂ := 2 * v (Fin.succ ⟨j.val, by omega⟩) -
        genusZeroPrevVar (v 0) (fun i ↦ v i.succ) ⟨j.val, by omega⟩ -
        v (Fin.succ ⟨j.val + 1, by omega⟩)
      change 1 / ((c ^ m * A) * (c * B)) = (c ^ m * c)⁻¹ * (1 / (A * B))
      field_simp [hcm1]
    have hprod := IsComplexHomogeneous.prod Finset.univ hfac
    have hdeg3 : (∑ _ : Fin (d - 1), -((m : ℤ) + 1)) = -((d : ℤ) - 1) * ((m : ℤ) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      rw [hd1]; ring
    rwa [hdeg3] at hprod
  have h4 : IsComplexHomogeneous (∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1))
      (fun v : Fin (d + 1) → ℂ ↦
        ∏ p : Fin (N - m),
          (∑ j : Fin d, polyW p.val (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) ^
            (n p)) := by
    refine IsComplexHomogeneous.prod Finset.univ fun p _ ↦ ?_
    refine IsComplexHomogeneous.pow (IsComplexHomogeneous.sum Finset.univ fun j _ ↦ ?_) (n p)
    exact (hprev j).polyW p.val (IsComplexHomogeneous.coord j.succ)
  have hfn : (fun v : Fin (d + 1) → ℂ ↦
        genusZeroIntegrand a k α β d hd n (v 0) (fun j ↦ v j.succ)) =
      fun v ↦ (((v 0) ^ α * (v (Fin.succ ⟨d - 1, by omega⟩)) ^ β) /
        (((∏ i : Fin N, (a i : ℂ)) ^ (d + 1)) * ((v 0) ^ N * ∏ j : Fin d, (v j.succ) ^ N))) *
      (∏ j : Fin d,
        (∏ l : Fin m, polyE (k l) (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) /
          polyQ a (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) *
      (∏ j : Fin (d - 1),
        1 / ((∏ l : Fin m, (k l : ℂ) * v (Fin.succ ⟨j.val, by omega⟩)) *
          (2 * v (Fin.succ ⟨j.val, by omega⟩) -
            genusZeroPrevVar (v 0) (fun i ↦ v i.succ) ⟨j.val, by omega⟩ -
            v (Fin.succ ⟨j.val + 1, by omega⟩)))) *
      (∏ p : Fin (N - m),
        (∑ j : Fin d, polyW p.val (genusZeroPrevVar (v 0) (fun i ↦ v i.succ) j) (v j.succ)) ^
          (n p)) := by
    funext v
    exact genusZeroIntegrand_def a k α β d hd n (v 0) (fun j ↦ v j.succ)
  have hprod := ((h1.mul h2).mul h3).mul h4
  have hdeg_eq :
      ((α : ℤ) + (β : ℤ) - ((N : ℤ) * ((d : ℤ) + 1)) +
        (d : ℤ) * (∑ l : Fin m, ((k l : ℤ) + 1) - ∑ i : Fin N, ((a i : ℤ) - 1)) +
        -((d : ℤ) - 1) * ((m : ℤ) + 1) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) =
      (α : ℤ) + (β : ℤ) - firstChernCoeff a k * (d : ℤ) - ((N : ℤ) - m - 1) - (d : ℤ) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) := by
    have hsum_k : (∑ l : Fin m, ((k l : ℤ) + 1)) = (∑ l : Fin m, (k l : ℤ)) + m := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hsum_a : (∑ i : Fin N, ((a i : ℤ) - 1)) = (∑ i : Fin N, (a i : ℤ)) - N := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hsum_k, hsum_a, firstChernCoeff_def]
    ring
  rw [hdeg_eq] at hprod
  rwa [hfn]

/-- **Genus-0 Multi-Point Selection Rule**: for $1 \le d$ and positive weights $a_i \ge 1$, if
`genusZeroVirtualConst a k α β d n ≠ 0`, then
`firstChernCoeff a k * d + (N - m - 2) = α + β + ∑ p, n p * (p - 1)`. -/
theorem genusZeroVirtualConst_selectionRule {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {α β d : ℕ} {n : Fin (N - m) → ℕ} (ha : ∀ i, 1 ≤ a i) (hd : 1 ≤ d)
    (hne : genusZeroVirtualConst a k α β d n ≠ 0) :
    firstChernCoeff a k * (d : ℤ) + ((N : ℤ) - m - 2) =
      (α : ℤ) + (β : ℤ) + ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) := by
  let F : (Fin (d + 1) → ℂ) → ℂ := fun v ↦
    genusZeroIntegrand a k α β d hd n (v 0) (fun j ↦ v j.succ)
  have hF : IsComplexHomogeneous
      ((α : ℤ) + (β : ℤ) - firstChernCoeff a k * (d : ℤ) - ((N : ℤ) - m - 1) - (d : ℤ) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) F :=
    genusZeroIntegrand_homog a k α β d hd n ha
  have hres : IsComplexHomogeneous
      (((α : ℤ) + (β : ℤ) - firstChernCoeff a k * (d : ℤ) - ((N : ℤ) - m - 1) - (d : ℤ) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) + 1)
      (fun zs : Fin d → ℂ ↦
        TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) :=
    hF.residue_linearPole (L := fun _ ↦ 0) (fun _ _ ↦ by ring)
  by_contra hneq
  have hsum_ne :
      (((α : ℤ) + (β : ℤ) - firstChernCoeff a k * (d : ℤ) - ((N : ℤ) - m - 1) - (d : ℤ) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) + 1) + (d : ℤ) ≠ 0 := by
    intro h0; apply hneq; linear_combination -h0
  have hzero := hres.seqChainResidue_eq_zero 0 hsum_ne
  apply hne
  rw [genusZeroVirtualConst_of_pos a k α β hd]
  have hfun : (fun zs : Fin d → ℂ ↦
        TauCeti.Contour.residue (fun z₀ ↦ genusZeroIntegrand a k α β d hd n z₀ zs) 0) =
      fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0 := by
    funext zs; congr 1
  rw [hfun, hzero]

/-- Truncate multiplicities at indices `p = 0` and `p = 1`. -/
def stripZeroOne {D : ℕ} (n : Fin D → ℕ) : Fin D → ℕ :=
  fun p ↦ if p.val < 2 then 0 else n p

@[simp, grind =]
lemma stripZeroOne_apply {D : ℕ} (n : Fin D → ℕ) (p : Fin D) :
    stripZeroOne n p = if p.val < 2 then 0 else n p := rfl

@[simp, grind =]
lemma stripZeroOne_idempotent {D : ℕ} (n : Fin D → ℕ) :
    stripZeroOne (stripZeroOne n) = stripZeroOne n := by
  ext p; simp only [stripZeroOne]; split_ifs <;> rfl

/-- **Genus-0 String and Divisor Reduction**: for `2 ≤ N - m` and `1 ≤ d`, inserting $\mathcal{O}_1$
forces $n_0 = 0$ and inserting $\mathcal{O}_h$ multiplies by $d^{n_1}$. -/
theorem genusZeroVirtualConst_string_divisor {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (α β d : ℕ) (hmN : m + 2 ≤ N) (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) :
    genusZeroVirtualConst a k α β d n =
      (if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) * (d : ℂ) ^ (n ⟨1, by omega⟩) *
        genusZeroVirtualConst a k α β d (stripZeroOne n) := by
  have hint : ∀ z₀ zs,
      genusZeroIntegrand a k α β d hd n z₀ zs =
        ((if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) * (d : ℂ) ^ (n ⟨1, by omega⟩)) *
          genusZeroIntegrand a k α β d hd (stripZeroOne n) z₀ zs := by
    intro z₀ zs
    unfold genusZeroIntegrand
    have hsplit : ∀ f : Fin (N - m) → ℂ,
        (∏ p : Fin (N - m), f p) =
          f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
            ∏ p ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, f p := fun f ↦ by
      have h0mem : (⟨0, by omega⟩ : Fin (N - m)) ∈ Finset.univ := Finset.mem_univ _
      have h1mem : (⟨1, by omega⟩ : Fin (N - m)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      rw [← Finset.mul_prod_erase _ f h0mem, ← Finset.mul_prod_erase _ f h1mem]
      ring
    have hpow0 : ((∑ j : Fin d, polyW (0 : ℕ) (genusZeroPrevVar z₀ zs j) (zs j)) ^
          n ⟨0, by omega⟩) = if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0 := by
      simp [polyW_zero, zero_pow_eq]
    have hpow1 : ((∑ j : Fin d, polyW (1 : ℕ) (genusZeroPrevVar z₀ zs j) (zs j)) ^
          n ⟨1, by omega⟩) = (d : ℂ) ^ n ⟨1, by omega⟩ := by
      simp [polyW_one]
    have hpow0s : ((∑ j : Fin d, polyW (0 : ℕ) (genusZeroPrevVar z₀ zs j) (zs j)) ^
          stripZeroOne n ⟨0, by omega⟩) = 1 := by
      simp [stripZeroOne]
    have hpow1s : ((∑ j : Fin d, polyW (1 : ℕ) (genusZeroPrevVar z₀ zs j) (zs j)) ^
          stripZeroOne n ⟨1, by omega⟩) = 1 := by
      simp [stripZeroOne]
    have hrest :
        (∏ p ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          (∑ j : Fin d, polyW p.val (genusZeroPrevVar z₀ zs j) (zs j)) ^ n p) =
        (∏ p ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
          (∑ j : Fin d, polyW p.val (genusZeroPrevVar z₀ zs j) (zs j)) ^ stripZeroOne n p) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hp
      have hp2 : ¬ p.val < 2 := by
        have hne0 : p.val ≠ 0 := fun h ↦ hp.2.1 (Fin.ext h)
        have hne1 : p.val ≠ 1 := fun h ↦ hp.1 (Fin.ext h)
        omega
      simp [stripZeroOne, hp2]
    rw [hsplit (fun p ↦ (∑ j : Fin d, polyW p.val (genusZeroPrevVar z₀ zs j) (zs j)) ^ n p),
      hsplit (fun p ↦
        (∑ j : Fin d, polyW p.val (genusZeroPrevVar z₀ zs j) (zs j)) ^ stripZeroOne n p),
      hpow0, hpow1, hpow0s, hpow1s, one_mul, one_mul, hrest]
    ring
  rw [genusZeroVirtualConst_of_pos a k α β hd n,
    genusZeroVirtualConst_of_pos a k α β hd (stripZeroOne n)]
  have hfun : (fun zs ↦ TauCeti.Contour.residue
        (fun z₀ ↦ genusZeroIntegrand a k α β d hd n z₀ zs) 0) =
      fun zs ↦ ((if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) * (d : ℂ) ^ n ⟨1, by omega⟩) *
        TauCeti.Contour.residue
          (fun z₀ ↦ genusZeroIntegrand a k α β d hd (stripZeroOne n) z₀ zs) 0 := by
    funext zs
    have hres_fun : (fun z₀ ↦ genusZeroIntegrand a k α β d hd n z₀ zs) =
        fun z₀ ↦ ((if n ⟨0, by omega⟩ = 0 then (1 : ℂ) else 0) * (d : ℂ) ^ n ⟨1, by omega⟩) *
          genusZeroIntegrand a k α β d hd (stripZeroOne n) z₀ zs :=
      funext fun z₀ ↦ hint z₀ zs
    rw [hres_fun, TauCeti.Contour.residue_const_mul]
  rw [hfun, seqChainResidue_const_mul]

/-- **Degree-1 closed-form reduction**: when $d = 1$ and the selection rule holds, the outer
residue in `z₁` is of homogeneity degree `-1`, reducing `genusZeroVirtualConst a k α β 1 n` to a
single univariate residue at `z₀ = 0` with `z₁ = 1`. -/
theorem genusZeroVirtualConst_one_eq_of_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {α β : ℕ} {n : Fin (N - m) → ℕ} (ha : ∀ i, 1 ≤ a i)
    (hsel : firstChernCoeff a k + ((N : ℤ) - m - 2) =
      (α : ℤ) + (β : ℤ) + ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) :
    genusZeroVirtualConst a k α β 1 n =
      TauCeti.Contour.residue (fun z₀ ↦
        (z₀ ^ α / (((∏ i : Fin N, (a i : ℂ)) ^ 2) * z₀ ^ N)) *
          ((∏ l : Fin m, polyE (k l) z₀ 1) / polyQ a z₀ 1) *
          (∏ p : Fin (N - m), (polyW p.val z₀ 1) ^ (n p))) 0 := by
  rw [genusZeroVirtualConst_of_pos a k α β le_rfl n, seqChainResidue_one]
  let F : (Fin 2 → ℂ) → ℂ := fun v ↦
    genusZeroIntegrand a k α β 1 le_rfl n (v 0) (fun j ↦ v j.succ)
  have hF : IsComplexHomogeneous (-2 : ℤ) F := by
    have hhom := genusZeroIntegrand_homog a k α β 1 le_rfl n ha
    have hdeg : ((α : ℤ) + (β : ℤ) - firstChernCoeff a k * ((1 : ℕ) : ℤ) -
        ((N : ℤ) - m - 1) - ((1 : ℕ) : ℤ) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) = -2 := by
      simp only [Nat.cast_one, mul_one]; linear_combination -hsel
    rwa [hdeg] at hhom
  have hres : IsComplexHomogeneous (-1 : ℤ)
      (fun zs : Fin 1 → ℂ ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) :=
    hF.residue_linearPole (L := fun _ ↦ 0) (fun _ _ ↦ by ring)
  have hhom1 : ∀ c : ℂ, c ≠ 0 →
      (fun z ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ (fun _ ↦ z))) 0) c =
        c⁻¹ * (fun z ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ (fun _ ↦ z))) 0) 1 := by
    intro c hc
    have hc' := hres c hc (fun _ ↦ 1)
    simpa [zpow_neg_one] using hc'
  have hrewrite :
      (fun z ↦ TauCeti.Contour.residue
        (fun z₀ ↦ genusZeroIntegrand a k α β 1 le_rfl n z₀ (fun _ ↦ z)) 0) =
      fun z ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ (fun _ ↦ z))) 0 := by
    funext z; congr 1
  rw [hrewrite, residue_zero_of_homog_neg_one hhom1]
  congr 1; funext z₀
  change genusZeroIntegrand a k α β 1 le_rfl n z₀ (fun _ ↦ 1) = _
  rw [genusZeroIntegrand_def]
  have hp0 : genusZeroPrevVar z₀ (fun _ : Fin 1 ↦ (1 : ℂ)) (0 : Fin 1) = z₀ :=
    genusZeroPrevVar_zero Nat.zero_lt_one z₀ _
  have h10 : (∏ j : Fin (1 - 1),
      1 / ((∏ l : Fin m, (k l : ℂ) * (fun _ : Fin 1 ↦ (1 : ℂ)) ⟨j.val, by omega⟩) *
        (2 * (fun _ : Fin 1 ↦ (1 : ℂ)) ⟨j.val, by omega⟩ -
          genusZeroPrevVar z₀ (fun _ : Fin 1 ↦ (1 : ℂ)) ⟨j.val, by omega⟩ -
          (fun _ : Fin 1 ↦ (1 : ℂ)) ⟨j.val + 1, by omega⟩))) = 1 :=
    Finset.prod_eq_one fun j _ ↦ absurd j.isLt (by omega)
  rw [h10]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.prod_singleton, Finset.sum_singleton, hp0, mul_one, one_pow]

/-- Sanity benchmark: on $P(1, 1, 1, 1, 2 \mid 6)$, `w(O_{h^2} O_1)_{0, 1} = 8316`
(giving the degree-$1$ mirror map coefficient `(2 / 6) * 8316 = 2772`). -/
theorem genusZeroVirtualConst_P11112_6_two_zero_one :
    genusZeroVirtualConst weightsP11112 ![6] 2 0 1 0 = 8316 := by
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i := fun i ↦ by fin_cases i <;> decide
  have hsel : firstChernCoeff weightsP11112 ![6] + ((5 : ℤ) - 1 - 2) =
      (2 : ℤ) + (0 : ℤ) + ∑ p : Fin (5 - 1), ((0 : Fin (5 - 1) → ℕ) p : ℤ) * ((p.val : ℤ) - 1) := by
    rw [firstChernCoeff_def]
    decide
  rw [genusZeroVirtualConst_one_eq_of_sel ha hsel]
  have hfun : (fun z₀ : ℂ ↦
      (z₀ ^ 2 / (((∏ i : Fin 5, (weightsP11112 i : ℂ)) ^ 2) * z₀ ^ 5)) *
        ((∏ l : Fin 1, polyE (![6] l) z₀ 1) / polyQ weightsP11112 z₀ 1) *
        (∏ p : Fin (5 - 1), (polyW p.val z₀ 1) ^ ((0 : Fin (5 - 1) → ℕ) p))) =
      fun z₀ : ℂ ↦ (polyE 6 z₀ 1 / 4) / ((z₀ - 0) ^ (2 + 1) * (z₀ + 1)) := by
    funext z₀
    have hprod_a_nat : (∏ i : Fin 5, weightsP11112 i) = 2 := by decide
    have hprod_a : (∏ i : Fin 5, (weightsP11112 i : ℂ)) = 2 := by
      exact_mod_cast hprod_a_nat
    have ha_vals :
        weightsP11112 0 = 1 ∧ weightsP11112 1 = 1 ∧ weightsP11112 2 = 1 ∧
          weightsP11112 3 = 1 ∧ weightsP11112 4 = 2 := by
      decide
    have hq : polyQ weightsP11112 z₀ 1 = z₀ + 1 := by
      rw [polyQ_def, Fin.prod_univ_five, ha_vals.1, ha_vals.2.1, ha_vals.2.2.1,
        ha_vals.2.2.2.1, ha_vals.2.2.2.2]
      simp
    have he : (∏ l : Fin 1, polyE (![6] l) z₀ 1) = polyE 6 z₀ 1 := by simp
    rw [hprod_a, hq, he]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, sub_zero]
    by_cases hz : z₀ = 0
    · subst hz; simp [polyE]
    · by_cases hz1 : z₀ + 1 = 0
      · have hz' : z₀ = -1 := eq_neg_of_add_eq_zero_left hz1
        subst hz'; simp [hz1]
      · field_simp [hz, hz1]; ring
  rw [hfun]
  let P : ℂ → ℂ := fun t ↦ polyE 6 t 1 / 4
  let Q : ℂ → ℂ := fun t ↦ t + 1
  let c : ℕ → ℂ := fun
    | 0 => 0
    | 1 => 1080
    | 2 => 8316
    | _ => 0
  let R : ℂ → ℂ := fun t ↦ 1080 * t ^ 3 + 9396 * t ^ 2 + 24516 * t + 16200
  have hP : AnalyticAt ℂ P 0 :=
    (analyticAt_polyE_left 6 1 0).div_const
  have hQ : AnalyticAt ℂ Q 0 := analyticAt_id.add analyticAt_const
  have hR : AnalyticAt ℂ R 0 := by
    change AnalyticAt ℂ (fun t : ℂ ↦ 1080 * t ^ 3 + 9396 * t ^ 2 + 24516 * t + 16200) 0
    fun_prop
  have hcong : ∀ t : ℂ,
      P t - Q t * (∑ r ∈ Finset.range (2 + 1), c r * t ^ r) = t ^ (2 + 1) * R t := by
    intro t
    have hpe : polyE 6 t 1 =
        (0 * t + 6 * 1) * (1 * t + 5 * 1) * (2 * t + 4 * 1) * (3 * t + 3 * 1) *
          (4 * t + 2 * 1) * (5 * t + 1 * 1) * (6 * t + 0 * 1) := by
      simp [polyE, Finset.prod_range_succ, mul_assoc]
    simp only [P, Q, R, c, hpe, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hres := residue_div_pow_mul_of_sub_eq_sum c 0 hP hQ hR (by norm_num [Q]) hcong
  simpa only [sub_zero, P, Q, c] using hres

/-! ### 3. Erratum 3: Spurious `j = d` Propagator Degree Mismatch -/

/-- Spurious variant of `genusZeroIntegrand` including the `j = d` propagator `(2 z_d - z_{d-1})`
(with `z_{d+1} = 0`) corresponding to taking the naive upper limit `∏_{j=1}^d` before canceling
at `j = d`. -/
def genusZeroPrintedSpuriousIntegrand {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β d : ℕ)
    (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) (z₀ : ℂ) (zs : Fin d → ℂ) : ℂ :=
  genusZeroIntegrand a k α β d hd n z₀ zs /
    (2 * zs ⟨d - 1, by omega⟩ - genusZeroPrevVar z₀ zs ⟨d - 1, by omega⟩)

/-- **Spurious terminal-propagator homogeneity discrepancy**: including the spurious `j = d`
propagator shifts the complex homogeneity degree by `-1`, violating the genus-$0$ selection rule.
-/
theorem genusZeroPrintedSpuriousIntegrand_homog {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (α β d : ℕ) (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) (ha : ∀ i, 1 ≤ a i) :
    IsComplexHomogeneous
      (((α : ℤ) + (β : ℤ) - firstChernCoeff a k * (d : ℤ) - ((N : ℤ) - m - 1) - (d : ℤ) +
        ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) - 1)
      (fun v : Fin (d + 1) → ℂ ↦
        genusZeroPrintedSpuriousIntegrand a k α β d hd n (v 0) (fun j ↦ v j.succ)) := by
  have hmain := genusZeroIntegrand_homog a k α β d hd n ha
  have hden : IsComplexHomogeneous 1
      (fun v : Fin (d + 1) → ℂ ↦
        2 * v (Fin.succ ⟨d - 1, by omega⟩) -
          genusZeroPrevVar (v 0) (fun i ↦ v i.succ) ⟨d - 1, by omega⟩) := by
    intro c hc v
    dsimp only
    rw [zpow_one, genusZeroPrevVar_scale]
    ring
  exact hmain.div hden

/-- On $P(1, 1, 1, 1, 2 \mid 6)$ at $d = 1$ with $(\alpha, \beta) = (2, 0)$ and $n = 0$, the
spurious $j = d$ propagator gives sequential residue $0$, whereas `genusZeroVirtualConst` gives
$8316$. -/
theorem genusZeroPrintedSpurious_one_eq_zero :
    seqChainResidue 1 0 (fun zs ↦ TauCeti.Contour.residue (fun z₀ ↦
      genusZeroPrintedSpuriousIntegrand weightsP11112 ![6] 2 0 1 le_rfl 0 z₀ zs) 0) = 0 := by
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i := fun i ↦ by fin_cases i <;> decide
  let F : (Fin 2 → ℂ) → ℂ := fun v ↦
    genusZeroPrintedSpuriousIntegrand weightsP11112 ![6] 2 0 1 le_rfl 0 (v 0) (fun j ↦ v j.succ)
  have hF : IsComplexHomogeneous (-3 : ℤ) F := by
    have hhom := genusZeroPrintedSpuriousIntegrand_homog weightsP11112 ![6] 2 0 1 le_rfl 0 ha
    have hdeg : (((2 : ℤ) + (0 : ℤ) - firstChernCoeff weightsP11112 ![6] * ((1 : ℕ) : ℤ) -
        ((5 : ℤ) - ((1 : ℕ) : ℤ) - 1) - ((1 : ℕ) : ℤ) +
        ∑ p : Fin (5 - 1), ((0 : Fin (5 - 1) → ℕ) p : ℤ) * ((p.val : ℤ) - 1)) - 1) = -3 := by
      rw [firstChernCoeff_def]
      decide
    have hhom' : IsComplexHomogeneous
        (((2 : ℤ) + (0 : ℤ) - firstChernCoeff weightsP11112 ![6] * ((1 : ℕ) : ℤ) -
          ((5 : ℤ) - ((1 : ℕ) : ℤ) - 1) - ((1 : ℕ) : ℤ) +
          ∑ p : Fin (5 - 1), ((0 : Fin (5 - 1) → ℕ) p : ℤ) * ((p.val : ℤ) - 1)) - 1) F := hhom
    rwa [hdeg] at hhom'
  have hres : IsComplexHomogeneous (-2 : ℤ)
      (fun zs : Fin 1 → ℂ ↦ TauCeti.Contour.residue (fun z₀ ↦ F (Fin.cons z₀ zs)) 0) :=
    hF.residue_linearPole (L := fun _ ↦ 0) (fun _ _ ↦ by ring)
  exact hres.seqChainResidue_eq_zero 0 (by decide)

end

end GenusZeroVirtualConstants

end Papers.arxiv_2504_14273

end
