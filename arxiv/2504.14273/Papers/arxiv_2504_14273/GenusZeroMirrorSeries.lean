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


public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2504_14273.GenusZeroVirtualConstants

import Mathlib.Tactic.FieldSimp

/-!
# Perturbed Two-Point Series and Mirror Maps

This module formalizes under standard Lean axioms the B-model perturbed two-point generating
series, the mirror coordinate series $t_p(x; q)$, the Novikov exponential $e^{t_1(x; q)}$, the
forward mirror substitution map `mirrorSubstMap`, and the Novikov-weighted substitution bounds
used for formal mirror-map inversion.

## Main declarations

- `MirrorVar`, `novikovWeight`, `mirrorExponent`, `multiFactorial`.
- `perturbedTwoPointBCoeff`, `perturbedTwoPointB`, `perturbedTwoPointB_classical_sum`,
  `perturbedTwoPointB_classical_p1112_4_ne_sq`.
- `mirrorCoordSeries`, `mirrorCoordTail`, `mvExp`, `mvLogOneAdd`, `mirrorNovikovSeries`,
  `mirrorSubstMap`.
- `one_le_weightedOrder_mirrorCoordTail`, `constantCoeff_mirrorCoordTail`,
  `hasSubst_mirrorSubstMap`, `two_le_weightedOrder_mirrorNovikov_sub_X`,
  `weightedOrder_sub_subst_of_agree`, `weightedOrder_sub_subst_of_novikov_gt`,
  `weightedOrder_sub_subst_none_tail`.

## Source correspondence

Source file: `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22
(2026), 023).

- Section 3, lines 208–235: `perturbedTwoPointB`, `mirrorCoordSeries`,
  `mirrorNovikovSeries`, `mirrorSubstMap`.

## Formalization Notes

- **Classical term exponent in `wstr` (Section 3, line 216)**: Line 216 prints
  $(x^1)^{N - m - 1 - a - b}$, whereas `\label{wch2}` (line 206) and the mirror-map expansion
  (line 236) show that the variable index is the superscript $x^{N - m - 1 - a - b}$ to degree $1$
  (`perturbedTwoPointB_classical_sum`, `perturbedTwoPointB_classical_p1112_4_ne_sq`).
-/

@[expose] public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

/-! ### 1. Perturbed Two-Point Generating Series, Mirror Maps, and Constructive Inversion -/

section MirrorMapAndInversion

noncomputable section

/-- Formal coordinates for the B-model and mirror A-model generating series on a complete
intersection of codimension `m` in `ℙ(a₁, ..., aₙ)`: `none` is the Novikov / Kähler variable `q`
(or `e^{t_1}`), and `some p` is the insertion parameter `x_p` (or `t_p`) for `p : Fin (N - m)`.
-/
abbrev MirrorVar (N m : ℕ) := Option (Fin (N - m))

/-- Graded weight on `MirrorVar N m` assigning weight `1` to every coordinate so that
`Finsupp.weight` equals total monomial degree, and a Novikov-weighted variant `novikovWeight`
giving weight `1` to `none` (`q`) and `0` to `some p` (`x_p`). -/
def novikovWeight (N m : ℕ) : MirrorVar N m → ℕ
  | none => 1
  | some _ => 0

@[simp, grind =]
lemma novikovWeight_none (N m : ℕ) : novikovWeight N m none = 1 := rfl

@[simp, grind =]
lemma novikovWeight_some (N m : ℕ) (p : Fin (N - m)) : novikovWeight N m (some p) = 0 := rfl

/-- Exponent vector `(d, n)` in `MirrorVar N m →₀ ℕ` representing `q ^ d * ∏ p, x_p ^ (n p)`. -/
def mirrorExponent {N m : ℕ} (d : ℕ) (n : Fin (N - m) → ℕ) : MirrorVar N m →₀ ℕ :=
  Finsupp.single none d + ∑ p : Fin (N - m), Finsupp.single (some p) (n p)

theorem mirrorExponent_def {N m : ℕ} (d : ℕ) (n : Fin (N - m) → ℕ) :
    mirrorExponent d n =
      Finsupp.single none d + ∑ p : Fin (N - m), Finsupp.single (some p) (n p) := rfl

@[simp, grind =]
lemma mirrorExponent_none {N m : ℕ} (d : ℕ) (n : Fin (N - m) → ℕ) :
    mirrorExponent d n none = d := by
  simp [mirrorExponent]

@[simp, grind =]
lemma mirrorExponent_some {N m : ℕ} (d : ℕ) (n : Fin (N - m) → ℕ) (p : Fin (N - m)) :
    mirrorExponent d n (some p) = n p := by
  simp [mirrorExponent, Finsupp.single_apply, Finset.sum_ite_eq']

@[simp, grind =]
lemma weight_novikovWeight_mirrorExponent {N m : ℕ} (d : ℕ) (n : Fin (N - m) → ℕ) :
    Finsupp.weight (novikovWeight N m) (mirrorExponent d n) = d := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp

/-- Inverse extraction of `(d, n)` from an exponent `e : MirrorVar N m →₀ ℕ`. -/
lemma eq_mirrorExponent {N m : ℕ} (e : MirrorVar N m →₀ ℕ) :
    e = mirrorExponent (e none) (fun p ↦ e (some p)) := by
  ext v
  cases v with
  | none => simp
  | some p => simp

/-- Monomial factorial product `∏ p, (n p)!` for multi-index `n : Fin (N - m) → ℕ`. -/
def multiFactorial {D : ℕ} (n : Fin D → ℕ) : ℕ :=
  ∏ p : Fin D, (n p).factorial

theorem multiFactorial_def {D : ℕ} (n : Fin D → ℕ) :
    multiFactorial n = ∏ p : Fin D, (n p).factorial := rfl

@[simp, grind =]
lemma multiFactorial_zero {D : ℕ} : multiFactorial (0 : Fin D → ℕ) = 1 := by
  simp [multiFactorial]

lemma multiFactorial_pos {D : ℕ} (n : Fin D → ℕ) : 0 < multiFactorial n :=
  Finset.prod_pos fun p _ ↦ Nat.factorial_pos (n p)

/-- Coefficient of the B-model perturbed two-point function
$\langle \mathcal{O}_{h^\alpha} \mathcal{O}_{h^\beta} \rangle_0^{\mathrm{B}}$ at exponent
`e = q^d ∏_p x_p^{n_p}` (with `X none` representing $q = e^{x^1}$, so $d \ge 1$ terms carry
$n_0 = n_1 = 0$ matching Equation (`wstr`), line 216, and Section 5, line 398). -/
def perturbedTwoPointBCoeff {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β : ℕ)
    (e : MirrorVar N m →₀ ℕ) : ℂ :=
  if e none = 0 ∨ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0 then
    genusZeroVirtualConst a k α β (e none) (fun p ↦ e (some p)) /
      ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
  else 0

/-- B-model perturbed two-point generating series
$\langle \mathcal{O}_{h^\alpha} \mathcal{O}_{h^\beta} \rangle_0^{\mathrm{B}}(x; q)$
in `MvPowerSeries (MirrorVar N m) ℂ`. -/
def perturbedTwoPointB {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β : ℕ) :
    MvPowerSeries (MirrorVar N m) ℂ :=
  fun e ↦ perturbedTwoPointBCoeff a k α β e

@[simp, grind =]
theorem coeff_perturbedTwoPointB {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β : ℕ)
    (e : MirrorVar N m →₀ ℕ) :
    MvPowerSeries.coeff e (perturbedTwoPointB a k α β) =
      if e none = 0 ∨ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0 then
        genusZeroVirtualConst a k α β (e none) (fun p ↦ e (some p)) /
          ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
      else 0 := rfl

/-- Classical `d = 0` term of `perturbedTwoPointB` (linear in `x_c` where
`α + β + c = N - m - 1`, not `(x_1)^{N - m - 1 - α - β}`). -/
theorem perturbedTwoPointB_classical_sum {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (α β : ℕ)
    (e : MirrorVar N m →₀ ℕ) (he0 : e none = 0) :
    MvPowerSeries.coeff e (perturbedTwoPointB a k α β) =
      if ∃ c : Fin (N - m), (fun p ↦ e (some p)) = Pi.single c 1 ∧ α + β + c.val = N - m - 1 then
        (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))
      else 0 := by
  rw [coeff_perturbedTwoPointB, ite_eq_left (Or.inl he0), he0, genusZeroVirtualConst_zero]
  by_cases h : ∃ c : Fin (N - m),
      (fun p ↦ e (some p)) = Pi.single c 1 ∧ α + β + c.val = N - m - 1
  · obtain ⟨c, hc, hsum⟩ := h
    have hex : ∃ c' : Fin (N - m),
        (fun p ↦ e (some p)) = Pi.single c' 1 ∧ α + β + c'.val = N - m - 1 := ⟨c, hc, hsum⟩
    have hfac : multiFactorial (fun p ↦ e (some p)) = 1 := by
      rw [hc]
      refine Finset.prod_eq_one fun p _ ↦ ?_
      by_cases hp : p = c
      · subst hp; simp
      · simp [Pi.single_eq_of_ne hp]
    rw [ite_eq_left hex, hfac, Nat.cast_one, div_one]
  · rw [ite_eq_right h, zero_div]

/-- Mirror coordinate series $t_p(x; q)$ for $0 \le p < N - m$ extracted from
`perturbedTwoPointB a k (N - m - 1 - p) 0`. -/
def mirrorCoordSeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (_hmN : m + 1 ≤ N)
    (p : Fin (N - m)) : MvPowerSeries (MirrorVar N m) ℂ :=
  ((∏ i : Fin N, (a i : ℂ)) / (∏ l : Fin m, (k l : ℂ))) •
    perturbedTwoPointB a k (N - m - 1 - p.val) 0

theorem mirrorCoordSeries_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 1 ≤ N)
    (p : Fin (N - m)) :
    mirrorCoordSeries a k hmN p =
      ((∏ i : Fin N, (a i : ℂ)) / (∏ l : Fin m, (k l : ℂ))) •
        perturbedTwoPointB a k (N - m - 1 - p.val) 0 := rfl

/-- Pure higher-order tail $t_p(x; q) - x_p$ (vanishing on all `d = 0` exponents). -/
def mirrorCoordTail {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 1 ≤ N)
    (p : Fin (N - m)) : MvPowerSeries (MirrorVar N m) ℂ :=
  mirrorCoordSeries a k hmN p - MvPowerSeries.X (some p)

@[simp, grind =]
theorem mirrorCoordTail_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 1 ≤ N)
    (p : Fin (N - m)) :
    mirrorCoordTail a k hmN p = mirrorCoordSeries a k hmN p - MvPowerSeries.X (some p) := rfl

private lemma mirrorCoordSeries_coeff_zero_q {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 1 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    (p : Fin (N - m)) (e : MirrorVar N m →₀ ℕ) (he0 : e none = 0) :
    MvPowerSeries.coeff e (mirrorCoordSeries a k hmN p) =
      if e = Finsupp.single (some p) 1 then 1 else 0 := by
  have hprod_a : (∏ i : Fin N, (a i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega)
  have hprod_k : (∏ l : Fin m, (k l : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (by have := hk l; omega)
  rw [mirrorCoordSeries, MvPowerSeries.coeff_smul, perturbedTwoPointB_classical_sum _ _ _ _ e he0]
  have hp_lt : p.val ≤ N - m - 1 := by omega
  by_cases hep : e = Finsupp.single (some p) 1
  · subst hep
    have hex : ∃ c : Fin (N - m),
        (fun r ↦ (Finsupp.single (some p) 1 : MirrorVar N m →₀ ℕ) (some r)) = Pi.single c 1 ∧
          (N - m - 1 - p.val) + 0 + c.val = N - m - 1 := by
      refine ⟨p, ?_, by omega⟩
      ext r; by_cases hr : r = p
      · subst hr; simp
      · simp [hr]
    rw [ite_eq_left rfl, ite_eq_left hex]
    change ((∏ i : Fin N, (a i : ℂ)) / (∏ l : Fin m, (k l : ℂ))) *
        ((∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ))) = 1
    field_simp [hprod_a, hprod_k]
  · rw [ite_eq_right hep, ite_eq_right]
    · simp
    · rintro ⟨c, hc, hsum⟩
      apply hep
      have hc_eq : c = p := Fin.ext (by omega)
      subst hc_eq
      ext v
      cases v with
      | none => simp [he0]
      | some r =>
        have hcr := congr_fun hc r
        rw [hcr]
        by_cases hr : r = c
        · subst hr; simp
        · simp [hr]

/-- At `q = 0` (`e none = 0`), `mirrorCoordTail a k hmN p` has zero coefficient, so its
Novikov-weighted order is at least `1`. -/
theorem one_le_weightedOrder_mirrorCoordTail {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 1 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (p : Fin (N - m)) :
    1 ≤ (mirrorCoordTail a k hmN p).weightedOrder (novikovWeight N m) := by
  refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
  have hw0 : Finsupp.weight (novikovWeight N m) e = 0 := by omega
  have he0 : e none = 0 := by
    have hle : e none ≤ Finsupp.weight (novikovWeight N m) e := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hmem : (none : MirrorVar N m) ∈ Finset.univ := Finset.mem_univ _
      have := Finset.single_le_sum (f := fun v : MirrorVar N m ↦ e v * novikovWeight N m v)
        (fun _ _ ↦ Nat.zero_le _) hmem
      simp only [novikovWeight_none, mul_one] at this
      exact this
    omega
  rw [mirrorCoordTail, map_sub, mirrorCoordSeries_coeff_zero_q a k hmN ha hk p e he0,
    MvPowerSeries.coeff_X]
  by_cases hep : e = Finsupp.single (some p) 1
  · subst hep; simp
  · simp [hep]

/-- Constant coefficient of `mirrorCoordTail` vanishes (`HasSubst` holds). -/
theorem constantCoeff_mirrorCoordTail {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 1 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) (p : Fin (N - m)) :
    MvPowerSeries.constantCoeff (mirrorCoordTail a k hmN p) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
  exact MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder (novikovWeight N m)
    (lt_of_lt_of_le (by simp) (one_le_weightedOrder_mirrorCoordTail a k hmN ha hk p))

/-- Multivariate exponential series `exp(f) = ∑_{k ≥ 0} f^k / k!` over `ℂ`, defined by
substituting `f` into `PowerSeries.exp ℂ` when `f.constantCoeff = 0` (via `PowerSeries.subst`).
-/
def mvExp {σ : Type*} (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  PowerSeries.subst f (PowerSeries.exp ℂ)

theorem mvExp_def {σ : Type*} (f : MvPowerSeries σ ℂ) :
    mvExp f = PowerSeries.subst f (PowerSeries.exp ℂ) := rfl

/-- Multivariate logarithm series `log(1 + f) = ∑_{k ≥ 1} (-1)^{k-1} f^k / k` over `ℂ`, defined
via `PowerSeries.subst` into the formal logarithmic power series `∑_{k ≥ 1} (-1)^{k-1} X^k / k`.
-/
def mvLogOneAdd {σ : Type*} (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  PowerSeries.subst f (PowerSeries.mk fun n : ℕ ↦
    if n = 0 then (0 : ℂ) else ((-1 : ℂ) ^ (n - 1)) / (n : ℂ))

/-- Mirror Novikov coordinate $e^{t_1(x; q)} = q \cdot \exp(t_1(x; q) - x_1)$ (assuming `2 ≤ N - m`
so index `1` exists in `Fin (N - m)`). -/
def mirrorNovikovSeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    MvPowerSeries (MirrorVar N m) ℂ :=
  MvPowerSeries.X none * mvExp (mirrorCoordTail a k (by omega) ⟨1, by omega⟩)

theorem mirrorNovikovSeries_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    mirrorNovikovSeries a k hmN =
      MvPowerSeries.X none * mvExp (mirrorCoordTail a k (by omega) ⟨1, by omega⟩) := rfl

/-- Mirror-map substitution tuple `(e^{t_1(x; q)}, t_0(x; q), ..., t_{N-m-1}(x; q))`. -/
def mirrorSubstMap {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ
  | none => mirrorNovikovSeries a k hmN
  | some p => mirrorCoordSeries a k (by omega) p

@[simp, grind =]
theorem mirrorSubstMap_none {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    mirrorSubstMap a k hmN none = mirrorNovikovSeries a k hmN := rfl

@[simp, grind =]
theorem mirrorSubstMap_some {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (p : Fin (N - m)) :
    mirrorSubstMap a k hmN (some p) = mirrorCoordSeries a k (by omega) p := rfl

theorem hasSubst_mirrorSubstMap {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) :
    MvPowerSeries.HasSubst (mirrorSubstMap a k hmN) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  cases v with
  | none =>
    simp [mirrorSubstMap, mirrorNovikovSeries]
  | some p =>
    simp only [mirrorSubstMap, mirrorCoordSeries, MvPowerSeries.constantCoeff_smul,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_perturbedTwoPointB,
      Finsupp.coe_zero, Pi.zero_apply, genusZeroVirtualConst_zero]
    have hneg : ¬ ∃ c : Fin (N - m),
        (0 : Fin (N - m) → ℕ) = Pi.single c 1 ∧ N - m - 1 - p.val + 0 + c.val = N - m - 1 := by
      rintro ⟨c, hc, _⟩
      have h1 := congr_fun hc c
      simp only [Pi.zero_apply, Pi.single_eq_same] at h1
      exact zero_ne_one h1
    change ((∏ i : Fin N, (a i : ℂ)) / (∏ l : Fin m, (k l : ℂ))) •
        ((if ∃ c : Fin (N - m),
            (0 : Fin (N - m) → ℕ) = Pi.single c 1 ∧ N - m - 1 - p.val + 0 + c.val = N - m - 1 then
          (∏ l : Fin m, (k l : ℂ)) / (∏ i : Fin N, (a i : ℂ)) else 0) /
          ((multiFactorial (0 : Fin (N - m) → ℕ) : ℕ) : ℂ)) = 0
    rw [ite_eq_right hneg, zero_div, smul_zero]

theorem novikovWeight_eq_none {N m : ℕ} (e : MirrorVar N m →₀ ℕ) :
    Finsupp.weight (novikovWeight N m) e = e none := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    cases b with
    | none => exact absurd rfl hb
    | some _ => simp
  · intro hmem; exact absurd (Finset.mem_univ none) hmem

theorem coeff_eq_zero_of_novikov_lt {N m : ℕ} {f : MvPowerSeries (MirrorVar N m) ℂ}
    {d : ℕ} (hf : (d : ℕ∞) ≤ f.weightedOrder (novikovWeight N m))
    {e : MirrorVar N m →₀ ℕ} (he : e none < d) :
    MvPowerSeries.coeff e f = 0 := by
  apply MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder (novikovWeight N m)
  refine lt_of_lt_of_le ?_ hf
  rw [novikovWeight_eq_none]
  exact_mod_cast he

theorem one_le_weightedOrder_X_none {N m : ℕ} :
    1 ≤ (MvPowerSeries.X (none : MirrorVar N m) :
      MvPowerSeries (MirrorVar N m) ℂ).weightedOrder (novikovWeight N m) := by
  rw [MvPowerSeries.X, MvPowerSeries.weightedOrder_monomial_of_ne_zero _ one_ne_zero,
    novikovWeight_eq_none]
  simp

theorem one_le_weightedOrder_mirrorNovikov {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) :
    1 ≤ (mirrorNovikovSeries a k hmN).weightedOrder (novikovWeight N m) := by
  rw [mirrorNovikovSeries]
  refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
  simpa using le_trans one_le_weightedOrder_X_none le_self_add

theorem two_le_weightedOrder_mirrorNovikov_sub_X {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    2 ≤ (mirrorNovikovSeries a k hmN - MvPowerSeries.X none).weightedOrder
      (novikovWeight N m) := by
  have htail : 1 ≤ (mirrorCoordTail a k (by omega) ⟨1, by omega⟩).weightedOrder
      (novikovWeight N m) :=
    one_le_weightedOrder_mirrorCoordTail a k (by omega) ha hk ⟨1, by omega⟩
  have h0 : MvPowerSeries.constantCoeff (mirrorCoordTail a k (by omega) ⟨1, by omega⟩) = 0 :=
    constantCoeff_mirrorCoordTail a k (by omega) ha hk ⟨1, by omega⟩
  have hexp_tail : 1 ≤ (mvExp (mirrorCoordTail a k (by omega) ⟨1, by omega⟩) - 1).weightedOrder
      (novikovWeight N m) := by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
    rw [novikovWeight_eq_none, Nat.lt_one_iff] at he
    rw [map_sub, mvExp, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0)]
    rw [finsum_eq_sum _ (PowerSeries.coeff_subst_finite
      (PowerSeries.HasSubst.of_constantCoeff_zero h0) _ _)]
    have hsplit : (∑ d ∈ (PowerSeries.coeff_subst_finite
          (PowerSeries.HasSubst.of_constantCoeff_zero h0) (PowerSeries.exp ℂ) e).toFinset,
        PowerSeries.coeff d (PowerSeries.exp ℂ) •
          MvPowerSeries.coeff e (mirrorCoordTail a k (by omega) ⟨1, by omega⟩ ^ d)) =
        if e = 0 then 1 else 0 := by
      have hterm : ∀ d : ℕ, d ≠ 0 →
          MvPowerSeries.coeff e (mirrorCoordTail a k (by omega) ⟨1, by omega⟩ ^ d) = 0 := by
        intro d hd
        apply coeff_eq_zero_of_novikov_lt (d := 1) _ (by omega)
        calc (1 : ℕ∞) ≤ (d : ℕ∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
          _ = d • (1 : ℕ∞) := by simp
          _ ≤ d • (mirrorCoordTail a k (by omega) ⟨1, by omega⟩).weightedOrder
                (novikovWeight N m) :=
            nsmul_le_nsmul_right htail d
          _ ≤ (mirrorCoordTail a k (by omega) ⟨1, by omega⟩ ^ d).weightedOrder
                (novikovWeight N m) :=
            MvPowerSeries.le_weightedOrder_pow (novikovWeight N m) d
      rw [Finset.sum_eq_single 0]
      · simp [MvPowerSeries.coeff_one]
      · intro d _ hd0
        rw [hterm d hd0, smul_zero]
      · intro h0mem
        by_cases he0 : e = 0
        · exfalso; apply h0mem
          simp [he0]
        · simp [pow_zero, MvPowerSeries.coeff_one, he0]
    rw [hsplit, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  have hrew : mirrorNovikovSeries a k hmN - MvPowerSeries.X none =
      MvPowerSeries.X none * (mvExp (mirrorCoordTail a k (by omega) ⟨1, by omega⟩) - 1) := by
    rw [mirrorNovikovSeries]; ring
  rw [hrew]
  refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
  have hadd : (2 : ℕ∞) = 1 + 1 := rfl
  rw [hadd]
  exact add_le_add one_le_weightedOrder_X_none hexp_tail

theorem weightedOrder_one_le_of_weightedOrder_none {N m : ℕ}
    {g : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hg_none : 1 ≤ (g none).weightedOrder (novikovWeight N m))
    {f : MvPowerSeries (MirrorVar N m) ℂ}
    (hf : 1 ≤ f.weightedOrder (novikovWeight N m)) (hg : MvPowerSeries.HasSubst g) :
    1 ≤ (MvPowerSeries.subst g f).weightedOrder (novikovWeight N m) := by
  refine MvPowerSeries.le_weightedOrder_subst (novikovWeight N m) hg f |>.trans' ?_
  refine le_iInf₂ fun d hdf ↦ ?_
  have hd_pos : 1 ≤ d none := by
    by_contra! hd0
    have hd_zero : d none = 0 := by omega
    have := coeff_eq_zero_of_novikov_lt hf (by omega : d none < 1)
    exact hdf this
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hmem : (none : MirrorVar N m) ∈ Finset.univ := Finset.mem_univ _
  have hle := Finset.single_le_sum
    (f := fun v : MirrorVar N m ↦ (d v • (g v).weightedOrder (novikovWeight N m)))
    (fun _ _ ↦ bot_le) hmem
  calc (1 : ℕ∞) = 1 * 1 := by simp
    _ ≤ (d none : ℕ∞) * (g none).weightedOrder (novikovWeight N m) :=
      mul_le_mul' (by exact_mod_cast hd_pos) hg_none
    _ = d none • (g none).weightedOrder (novikovWeight N m) := by simp [nsmul_eq_mul]
    _ ≤ ∑ x : MirrorVar N m, d x • (g x).weightedOrder (novikovWeight N m) := hle

private lemma weightedOrder_sub_subst_of_prod_le {N m : ℕ} (k : ℕ)
    {g₁ g₂ : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hg₁ : MvPowerSeries.HasSubst g₁) (hg₂ : MvPowerSeries.HasSubst g₂)
    (f : MvPowerSeries (MirrorVar N m) ℂ)
    (hprod : ∀ d : MirrorVar N m →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 →
      (k : ℕ∞) ≤ (d.prod (fun s n ↦ g₁ s ^ n) - d.prod (fun s n ↦ g₂ s ^ n)).weightedOrder
        (novikovWeight N m)) :
    (k : ℕ∞) ≤ (MvPowerSeries.subst g₁ f - MvPowerSeries.subst g₂ f).weightedOrder
      (novikovWeight N m) := by
  refine MvPowerSeries.nat_le_weightedOrder (novikovWeight N m) fun e he ↦ ?_
  rw [novikovWeight_eq_none] at he
  rw [map_sub, MvPowerSeries.coeff_subst hg₁, MvPowerSeries.coeff_subst hg₂]
  have hfin₁ := MvPowerSeries.coeff_subst_finite hg₁ f e
  have hfin₂ := MvPowerSeries.coeff_subst_finite hg₂ f e
  rw [finsum_eq_sum_of_support_subset _ (fun d hd ↦ Finset.mem_union_left _
      (hfin₁.mem_toFinset.mpr hd)),
    finsum_eq_sum_of_support_subset _ (fun d hd ↦ Finset.mem_union_right _
      (hfin₂.mem_toFinset.mpr hd)),
    ← Finset.sum_sub_distrib, Finset.sum_eq_zero]
  intro d _
  by_cases hdf : MvPowerSeries.coeff d f = 0
  · simp [hdf]
  rw [← smul_sub, ← map_sub, coeff_eq_zero_of_novikov_lt (hprod d hdf) he, smul_zero]

theorem weightedOrder_sub_subst_of_agree {N m : ℕ} (k : ℕ)
    {g₁ g₂ : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hg₁ : MvPowerSeries.HasSubst g₁) (hg₂ : MvPowerSeries.HasSubst g₂)
    (hagree : ∀ v, ((k : ℕ∞) ≤ (g₁ v - g₂ v).weightedOrder (novikovWeight N m)))
    (f : MvPowerSeries (MirrorVar N m) ℂ) :
    (k : ℕ∞) ≤ (MvPowerSeries.subst g₁ f - MvPowerSeries.subst g₂ f).weightedOrder
      (novikovWeight N m) := by
  refine weightedOrder_sub_subst_of_prod_le k hg₁ hg₂ f fun d _ ↦ ?_
  have hsub_prod : ∀ (s : Finset (MirrorVar N m)) (u₁ u₂ : MirrorVar N m →
        MvPowerSeries (MirrorVar N m) ℂ),
      (∀ v ∈ s, (k : ℕ∞) ≤ (u₁ v - u₂ v).weightedOrder (novikovWeight N m)) →
      (k : ℕ∞) ≤ (∏ v ∈ s, u₁ v - ∏ v ∈ s, u₂ v).weightedOrder (novikovWeight N m) := by
    classical
    intro s u₁ u₂ hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hsplit : u₁ a * ∏ v ∈ s, u₁ v - u₂ a * ∏ v ∈ s, u₂ v =
          (u₁ a - u₂ a) * ∏ v ∈ s, u₁ v + u₂ a * (∏ v ∈ s, u₁ v - ∏ v ∈ s, u₂ v) := by ring
      rw [hsplit]
      refine le_trans (le_min ?_ ?_) (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
      · refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        exact le_trans (hs a (Finset.mem_insert_self a s)) le_self_add
      · refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        exact le_trans (ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)) le_add_self
  have hsub_pow : ∀ (v : MirrorVar N m) (n : ℕ),
      (k : ℕ∞) ≤ (g₁ v ^ n - g₂ v ^ n).weightedOrder (novikovWeight N m) := by
    intro v n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have hsplit : g₁ v ^ n * g₁ v - g₂ v ^ n * g₂ v =
          (g₁ v ^ n - g₂ v ^ n) * g₁ v + g₂ v ^ n * (g₁ v - g₂ v) := by ring
      rw [hsplit]
      refine le_trans (le_min ?_ ?_) (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
      · exact le_trans (le_trans ih le_self_add)
          (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
      · exact le_trans (le_trans (hagree v) le_add_self)
          (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
  exact hsub_prod d.support (fun v ↦ g₁ v ^ d v) (fun v ↦ g₂ v ^ d v)
    fun v _ ↦ hsub_pow v (d v)

theorem prod_erase_none_eq_fin {N m : ℕ}
    (f : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ) :
    (∏ v ∈ Finset.univ.erase (none : MirrorVar N m), f v) = ∏ p : Fin (N - m), f (some p) := by
  refine (Finset.prod_bij (fun (p : Fin (N - m)) _ ↦ some p) ?_ ?_ ?_ ?_).symm
  · intro p _; simp
  · intro p₁ _ p₂ _ h; exact Option.some.inj h
  · intro v hv
    rcases v with _ | p
    · simp at hv
    · exact ⟨p, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

theorem weightedOrder_sub_subst_of_novikov_gt {N m : ℕ} (k : ℕ)
    {g₁ g₂ : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hg₁ : MvPowerSeries.HasSubst g₁) (hg₂ : MvPowerSeries.HasSubst g₂)
    (_hg₁_none : 1 ≤ (g₁ none).weightedOrder (novikovWeight N m))
    (hg₂_none : 1 ≤ (g₂ none).weightedOrder (novikovWeight N m))
    (hagree_none : g₁ none = g₂ none)
    (hagree_some : ∀ p, (k : ℕ∞) ≤ (g₁ (some p) - g₂ (some p)).weightedOrder (novikovWeight N m))
    {f : MvPowerSeries (MirrorVar N m) ℂ}
    (hf : 1 ≤ f.weightedOrder (novikovWeight N m)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.subst g₁ f - MvPowerSeries.subst g₂ f).weightedOrder
      (novikovWeight N m) := by
  refine weightedOrder_sub_subst_of_prod_le (k + 1) hg₁ hg₂ f fun d hdf ↦ ?_
  have hd_pos : 1 ≤ d none := by
    by_contra! hd0
    exact hdf (coeff_eq_zero_of_novikov_lt hf (by omega : d none < 1))
  have hprod_split : ∀ (g : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ),
      d.prod (fun s n ↦ g s ^ n) =
        g none ^ d none * ∏ p : Fin (N - m), g (some p) ^ d (some p) := fun g ↦ by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · have hmem : (none : MirrorVar N m) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hmem, prod_erase_none_eq_fin]
    · intro v _; simp
  rw [hprod_split g₁, hprod_split g₂, hagree_none, ← mul_sub]
  refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
  have hg₂_pow : 1 ≤ (g₂ none ^ d none).weightedOrder (novikovWeight N m) := by
    calc (1 : ℕ∞) ≤ (d none : ℕ∞) := by exact_mod_cast hd_pos
      _ = d none • (1 : ℕ∞) := by simp
      _ ≤ d none • (g₂ none).weightedOrder (novikovWeight N m) :=
        nsmul_le_nsmul_right hg₂_none _
      _ ≤ (g₂ none ^ d none).weightedOrder (novikovWeight N m) :=
        MvPowerSeries.le_weightedOrder_pow _ _
  have hsub_prod : (k : ℕ∞) ≤
      (∏ p : Fin (N - m), g₁ (some p) ^ d (some p) -
        ∏ p : Fin (N - m), g₂ (some p) ^ d (some p)).weightedOrder (novikovWeight N m) := by
    have hsub_fin : ∀ (s : Finset (Fin (N - m))) (u₁ u₂ : Fin (N - m) →
          MvPowerSeries (MirrorVar N m) ℂ),
        (∀ p ∈ s, (k : ℕ∞) ≤ (u₁ p - u₂ p).weightedOrder (novikovWeight N m)) →
        (k : ℕ∞) ≤ (∏ p ∈ s, u₁ p - ∏ p ∈ s, u₂ p).weightedOrder (novikovWeight N m) := by
      classical
      intro s u₁ u₂ hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hsplit : u₁ a * ∏ v ∈ s, u₁ v - u₂ a * ∏ v ∈ s, u₂ v =
            (u₁ a - u₂ a) * ∏ v ∈ s, u₁ v + u₂ a * (∏ v ∈ s, u₁ v - ∏ v ∈ s, u₂ v) := by ring
        rw [hsplit]
        refine le_trans (le_min ?_ ?_) (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
        · exact le_trans (le_trans (hs a (Finset.mem_insert_self a s)) le_self_add)
            (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        · exact le_trans (le_trans (ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)) le_add_self)
            (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
    have hsub_pow : ∀ (p : Fin (N - m)) (n : ℕ),
        (k : ℕ∞) ≤ (g₁ (some p) ^ n - g₂ (some p) ^ n).weightedOrder (novikovWeight N m) := by
      intro p n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ]
        have hsplit : g₁ (some p) ^ n * g₁ (some p) - g₂ (some p) ^ n * g₂ (some p) =
            (g₁ (some p) ^ n - g₂ (some p) ^ n) * g₁ (some p) +
              g₂ (some p) ^ n * (g₁ (some p) - g₂ (some p)) := by ring
        rw [hsplit]
        refine le_trans (le_min ?_ ?_) (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
        · exact le_trans (le_trans ih le_self_add)
            (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        · exact le_trans (le_trans (hagree_some p) le_add_self)
            (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
    exact hsub_fin Finset.univ (fun p ↦ g₁ (some p) ^ d (some p))
      (fun p ↦ g₂ (some p) ^ d (some p)) fun p _ ↦ hsub_pow p (d (some p))
  have hadd : ((k + 1 : ℕ) : ℕ∞) = 1 + k := by push_cast; ring
  rw [hadd]
  exact add_le_add hg₂_pow hsub_prod

theorem weightedOrder_sub_subst_none_tail {N m : ℕ} (k : ℕ)
    {g₁ g₂ : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ}
    (hg₁ : MvPowerSeries.HasSubst g₁) (hg₂ : MvPowerSeries.HasSubst g₂)
    (hg₁_none : 1 ≤ (g₁ none).weightedOrder (novikovWeight N m))
    (hg₂_none : 1 ≤ (g₂ none).weightedOrder (novikovWeight N m))
    (hagree_none : (k : ℕ∞) ≤ (g₁ none - g₂ none).weightedOrder (novikovWeight N m))
    (hagree_some : ∀ p, g₁ (some p) = g₂ (some p))
    {f : MvPowerSeries (MirrorVar N m) ℂ}
    (hf2 : 2 ≤ f.weightedOrder (novikovWeight N m)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.subst g₁ f - MvPowerSeries.subst g₂ f).weightedOrder
      (novikovWeight N m) := by
  refine weightedOrder_sub_subst_of_prod_le (k + 1) hg₁ hg₂ f fun d hdf ↦ ?_
  have hd_ge2 : 2 ≤ d none := by
    by_contra! hd2
    exact hdf (coeff_eq_zero_of_novikov_lt hf2 (by omega : d none < 2))
  have hprod_split : ∀ (g : MirrorVar N m → MvPowerSeries (MirrorVar N m) ℂ),
      d.prod (fun s n ↦ g s ^ n) =
        g none ^ d none * ∏ p : Fin (N - m), g (some p) ^ d (some p) := fun g ↦ by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · have hmem : (none : MirrorVar N m) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hmem, prod_erase_none_eq_fin]
    · intro v _; simp
  have hsome_eq : (∏ p : Fin (N - m), g₁ (some p) ^ d (some p)) =
      ∏ p : Fin (N - m), g₂ (some p) ^ d (some p) :=
    Finset.prod_congr rfl fun p _ ↦ by rw [hagree_some p]
  rw [hprod_split g₁, hprod_split g₂, hsome_eq, ← sub_mul]
  refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
  refine le_trans ?_ le_self_add
  have hpow_diff : ∀ n : ℕ, 2 ≤ n →
      ((k + 1 : ℕ) : ℕ∞) ≤ (g₁ none ^ n - g₂ none ^ n).weightedOrder (novikovWeight N m) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hsq : g₁ none ^ 2 - g₂ none ^ 2 =
          (g₁ none - g₂ none) * g₁ none + g₂ none * (g₁ none - g₂ none) := by ring
      rw [hsq]
      refine le_trans (le_min ?_ ?_) (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
      · refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        have hadd : ((k + 1 : ℕ) : ℕ∞) = k + 1 := by push_cast; ring
        rw [hadd]; exact add_le_add hagree_none hg₁_none
      · refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        have hadd : ((k + 1 : ℕ) : ℕ∞) = 1 + k := by push_cast; ring
        rw [hadd]; exact add_le_add hg₂_none hagree_none
    | succ n hn ih =>
      rw [pow_succ, pow_succ]
      have hsplit : g₁ none ^ n * g₁ none - g₂ none ^ n * g₂ none =
          (g₁ none ^ n - g₂ none ^ n) * g₁ none + g₂ none ^ n * (g₁ none - g₂ none) := by ring
      rw [hsplit]
      refine le_trans (le_min ?_ ?_) (MvPowerSeries.min_weightedOrder_le_add (novikovWeight N m))
      · exact le_trans (le_trans ih le_self_add)
          (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
      · have hg2n : (1 : ℕ∞) ≤ (g₂ none ^ n).weightedOrder (novikovWeight N m) := by
          calc (1 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
            _ = n • (1 : ℕ∞) := by simp
            _ ≤ n • (g₂ none).weightedOrder (novikovWeight N m) := nsmul_le_nsmul_right hg₂_none n
            _ ≤ (g₂ none ^ n).weightedOrder (novikovWeight N m) :=
              MvPowerSeries.le_weightedOrder_pow _ _
        refine le_trans ?_ (MvPowerSeries.le_weightedOrder_mul (novikovWeight N m))
        have hadd : ((k + 1 : ℕ) : ℕ∞) = 1 + k := by push_cast; ring
        rw [hadd]; exact add_le_add hg2n hagree_none
  exact hpow_diff (d none) hd_ge2

/-- On $P(1, 1, 1, 2 \mid 4)$ at $\alpha = \beta = 0$ ($N - m - 1 - \alpha - \beta = 2$), the
classical $d = 0$ term of `perturbedTwoPointB weightsP1112 ![4] 0 0` has coefficient $2$ at the
linear coordinate $x^2$ and $0$ at $(x^1)^2$, confirming that the superscript in Section 3,
line 216 is a variable index rather than an exponent of $x^1$. -/
theorem perturbedTwoPointB_classical_p1112_4_ne_sq :
    IsAdmissibleAmbient weightsP1112 ![4] ∧
      MvPowerSeries.coeff (Finsupp.single (some (2 : Fin (4 - 1))) 1)
        (perturbedTwoPointB weightsP1112 ![4] 0 0) = 2 ∧
      MvPowerSeries.coeff (Finsupp.single (some (1 : Fin (4 - 1))) 2)
        (perturbedTwoPointB weightsP1112 ![4] 0 0) = 0 := by
  refine ⟨⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide, ⟨by decide, rfl, by decide⟩,
    fun l ↦ by fin_cases l; decide, fun l i ↦ by fin_cases l; fin_cases i <;> decide⟩, ?_, ?_⟩
  · rw [perturbedTwoPointB_classical_sum weightsP1112 ![4] 0 0 _ (by simp)]
    have hex : ∃ c : Fin (4 - 1),
        (fun p ↦ (Finsupp.single (some (2 : Fin (4 - 1))) 1 : MirrorVar 4 1 →₀ ℕ) (some p)) =
          Pi.single c 1 ∧ 0 + 0 + c.val = 4 - 1 - 1 :=
      ⟨2, by ext p; fin_cases p <;> simp, by decide⟩
    rw [ite_eq_left hex, weightsP1112_def, Fin.prod_univ_one, Fin.prod_univ_four]
    norm_num
  · rw [perturbedTwoPointB_classical_sum weightsP1112 ![4] 0 0 _ (by simp), ite_eq_right]
    rintro ⟨c, hc, _⟩
    have h1 := congr_fun hc 1
    fin_cases c <;> simp at h1

end

end MirrorMapAndInversion

end Papers.arxiv_2504_14273

end
