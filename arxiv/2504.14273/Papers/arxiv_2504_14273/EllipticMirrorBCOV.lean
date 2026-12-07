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

public import Papers.arxiv_2504_14273.EllipticVirtualConstants
public import Papers.arxiv_2504_14273.EllipticVirtualStructureProperties
public import Papers.arxiv_2504_14273.GenusZeroMirrorMap

/-!
# Elliptic Mirror Series and BCOV Curve Extraction

This module formalizes under standard Lean axioms the genus-$1$ generating series $F_1^B$ and
$F_1^A$, the mirror inversion extraction of genus-$1$ Gromov–Witten invariants together with the
two-way equivalence and unconditional satisfiability of Conjecture 3.2 (`EllipticMirrorIdentity`)
by `mirrorGWOne`, and the BCOV elliptic curve extraction bijection and formal logarithmic
power-series identity (Equation (5.5)).

## Main declarations

- **Elliptic mirror generating series and identity**: `ellipticBSeries`,
  `coeff_ellipticBSeries`, `mirrorEllipticASeries`, `mirrorGWOne`, `ellipticASeries`,
  `coeff_ellipticASeries`, `EllipticMirrorIdentity`, `ellipticMirrorIdentity_def`,
  `gwOne_stripZeroOne_eq_mirrorGWOne_of_mirrorIdentity`, `ellipticASeries_mirrorGWOne`,
  `ellipticMirrorIdentity_mirrorGWOne`, `ellipticMirrorIdentity_iff`.
- **BCOV elliptic curve extraction**: `bcovDivisorHarmonic`, `bcovDivisorHarmonic_zero`,
  `bcovDivisorHarmonic_one`, `bcovDivisorHarmonic_pos`, `bcovToGenusOneGW`,
  `bcovToGenusOneGW_zero`, `genusOneGWToBcov`, `genusOneGWToBcov_zero`, `genusOneGWToBcov_succ`,
  `bcovToGenusOneGW_genusOneGWToBcov`, `genusOneGWToBcov_bcovToGenusOneGW`,
  `mirrorEllipticCurveCount`, `mirrorEllipticCurveCount_one`, `mirrorEllipticCurveCount_two`,
  `bcovToGenusOneGW_mirrorEllipticCurveCount`, `bcov_powerSeries_log_identity`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):

- Section 3, lines 276–288 (Conjecture 3.2): `ellipticBSeries`, `ellipticASeries`,
  `EllipticMirrorIdentity`, `gwOne_stripZeroOne_eq_mirrorGWOne_of_mirrorIdentity`,
  `ellipticMirrorIdentity_mirrorGWOne`, `ellipticMirrorIdentity_iff`.
- Section 5.2, lines 644–648: `bcovDivisorHarmonic`, `bcovToGenusOneGW`, `genusOneGWToBcov`,
  `bcovToGenusOneGW_genusOneGWToBcov`, `genusOneGWToBcov_bcovToGenusOneGW`,
  `mirrorEllipticCurveCount`, `mirrorEllipticCurveCount_one`, `mirrorEllipticCurveCount_two`,
  `bcov_powerSeries_log_identity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Elliptic Generating Series $F_1^B$, $F_1^A$, and Conjecture 3.2 -/

section EllipticMirrorSeries

/-- B-model genus-$1$ generating series
$F_1^B(x; q) = c_0 x^1 + \sum_{d = 1}^\infty \sum_{n_2, \dots, n_{N-m-1}}
w(\prod_{p \ge 2} (\mathcal{O}_{h^p})^{n_p})_{1, d} q^d \prod_{p \ge 2} \frac{(x^p)^{n_p}}{n_p!}$
in `MvPowerSeries (MirrorVar N m) ℂ`. -/
def ellipticBSeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    MvPowerSeries (MirrorVar N m) ℂ :=
  (genusOneDegreeZeroConst a k : ℂ) • MvPowerSeries.X (some ⟨1, by omega⟩) +
    fun e ↦
      if e none = 0 then 0
      else if e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0 then
        ellipticVirtualConst a k (e none) (stripZeroOne (fun p ↦ e (some p))) /
          ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
      else 0

@[simp, grind =]
theorem coeff_ellipticBSeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (e : MirrorVar N m →₀ ℕ) :
    MvPowerSeries.coeff e (ellipticBSeries a k hmN) =
      if e none = 0 then
        if e = Finsupp.single (some ⟨1, by omega⟩) 1 then
          (genusOneDegreeZeroConst a k : ℂ)
        else 0
      else if e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0 then
        ellipticVirtualConst a k (e none) (stripZeroOne (fun p ↦ e (some p))) /
          ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
      else 0 := by
  let g : MvPowerSeries (MirrorVar N m) ℂ := fun e' ↦
    if e' none = 0 then 0
    else if e' (some ⟨0, by omega⟩) = 0 ∧ e' (some ⟨1, by omega⟩) = 0 then
      ellipticVirtualConst a k (e' none) (stripZeroOne (fun p ↦ e' (some p))) /
        ((multiFactorial (fun p ↦ e' (some p)) : ℕ) : ℂ)
    else 0
  have hdef : ellipticBSeries a k hmN =
      (genusOneDegreeZeroConst a k : ℂ) • MvPowerSeries.X (some ⟨1, by omega⟩) + g := rfl
  rw [hdef, map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X]
  change (genusOneDegreeZeroConst a k : ℂ) • (if e = Finsupp.single (some ⟨1, by omega⟩) 1
      then (1 : ℂ) else 0) + g e = _
  dsimp only [g]
  by_cases he0 : e none = 0
  · rw [ite_eq_left he0, ite_eq_left he0, add_zero]; split_ifs <;> simp
  · have hne : e ≠ Finsupp.single (some ⟨1, by omega⟩) 1 := fun heq ↦ he0 <| by
      rw [heq, Finsupp.single_eq_of_ne (by simp)]
    rw [ite_eq_right hne, smul_zero, zero_add, ite_eq_right he0, ite_eq_right he0]

/-- Mirror-inverted genus-$1$ series
`subst (mirrorInvSubstMap a k hmN) (ellipticBSeries a k hmN)`. -/
def mirrorEllipticASeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    MvPowerSeries (MirrorVar N m) ℂ :=
  MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (ellipticBSeries a k hmN)

theorem mirrorEllipticASeries_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N) :
    mirrorEllipticASeries a k hmN =
      MvPowerSeries.subst (mirrorInvSubstMap a k hmN) (ellipticBSeries a k hmN) := rfl

/-- Mirror-predicted genus-$1$ Gromov–Witten invariant
$\langle \prod_{p=2}^{N-m-1} (\mathcal{O}_{h^p})^{n_p} \rangle_{1, d}$ extracted from
`mirrorEllipticASeries` with factorial normalization. -/
def mirrorGWOne {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (d : ℕ) (n : Fin (N - m) → ℕ) : ℂ :=
  ((multiFactorial n : ℕ) : ℂ) *
    MvPowerSeries.coeff (mirrorExponent d n) (mirrorEllipticASeries a k hmN)

theorem mirrorGWOne_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (d : ℕ) (n : Fin (N - m) → ℕ) :
    mirrorGWOne a k hmN d n =
      ((multiFactorial n : ℕ) : ℂ) *
        MvPowerSeries.coeff (mirrorExponent d n) (mirrorEllipticASeries a k hmN) := rfl

/-- A-model genus-$1$ generating series $F_1^A(t; Q)$ constructed from genus-$1$ Gromov–Witten
invariants `gw1 : ℕ → (Fin (N - m) → ℕ) → ℂ` (with `Q = e^{t_1}` at `none` and `t_p` at `some p`).
-/
def ellipticASeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (gw1 : ℕ → (Fin (N - m) → ℕ) → ℂ) : MvPowerSeries (MirrorVar N m) ℂ :=
  (genusOneDegreeZeroConst a k : ℂ) • MvPowerSeries.X (some ⟨1, by omega⟩) +
    fun e ↦
      if e none = 0 then 0
      else if e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0 then
        gw1 (e none) (stripZeroOne (fun p ↦ e (some p))) /
          ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
      else 0

@[simp, grind =]
theorem coeff_ellipticASeries {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (gw1 : ℕ → (Fin (N - m) → ℕ) → ℂ) (e : MirrorVar N m →₀ ℕ) :
    MvPowerSeries.coeff e (ellipticASeries a k hmN gw1) =
      if e none = 0 then
        if e = Finsupp.single (some ⟨1, by omega⟩) 1 then
          (genusOneDegreeZeroConst a k : ℂ)
        else 0
      else if e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0 then
        gw1 (e none) (stripZeroOne (fun p ↦ e (some p))) /
          ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ)
      else 0 := by
  let g : MvPowerSeries (MirrorVar N m) ℂ := fun e' ↦
    if e' none = 0 then 0
    else if e' (some ⟨0, by omega⟩) = 0 ∧ e' (some ⟨1, by omega⟩) = 0 then
      gw1 (e' none) (stripZeroOne (fun p ↦ e' (some p))) /
        ((multiFactorial (fun p ↦ e' (some p)) : ℕ) : ℂ)
    else 0
  have hdef : ellipticASeries a k hmN gw1 =
      (genusOneDegreeZeroConst a k : ℂ) • MvPowerSeries.X (some ⟨1, by omega⟩) + g := rfl
  rw [hdef, map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X]
  change (genusOneDegreeZeroConst a k : ℂ) • (if e = Finsupp.single (some ⟨1, by omega⟩) 1
      then (1 : ℂ) else 0) + g e = _
  dsimp only [g]
  by_cases he0 : e none = 0
  · rw [ite_eq_left he0, ite_eq_left he0, add_zero]; split_ifs <;> simp
  · have hne : e ≠ Finsupp.single (some ⟨1, by omega⟩) 1 := fun heq ↦ he0 <| by
      rw [heq, Finsupp.single_eq_of_ne (by simp)]
    rw [ite_eq_right hne, smul_zero, zero_add, ite_eq_right he0, ite_eq_right he0]

/-- **Genus-$1$ Mirror Identity (Conjecture 3.2)**: under `mirrorSubstMap a k hmN`, the B-model
elliptic generating series `ellipticBSeries a k hmN` equals the A-model series
`ellipticASeries a k hmN gw1`. -/
def EllipticMirrorIdentity {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (gw1 : ℕ → (Fin (N - m) → ℕ) → ℂ) : Prop :=
  ellipticBSeries a k hmN =
    MvPowerSeries.subst (mirrorSubstMap a k hmN) (ellipticASeries a k hmN gw1)

/-- Unfolding lemma for `EllipticMirrorIdentity`. -/
theorem ellipticMirrorIdentity_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (gw1 : ℕ → (Fin (N - m) → ℕ) → ℂ) :
    EllipticMirrorIdentity a k hmN gw1 ↔
      ellipticBSeries a k hmN =
        MvPowerSeries.subst (mirrorSubstMap a k hmN) (ellipticASeries a k hmN gw1) :=
  Iff.rfl

/-- **Exact extraction of genus-$1$ Gromov–Witten invariants from the elliptic mirror identity**:
if `EllipticMirrorIdentity a k hmN gw1` holds (and `a, k ≥ 1`), then for every `d ≥ 1` and
every multiplicity tuple `n`, `gw1 d (stripZeroOne n)` equals
`mirrorGWOne a k hmN d (stripZeroOne n)`. -/
theorem gwOne_stripZeroOne_eq_mirrorGWOne_of_mirrorIdentity {N m : ℕ} {a : Fin N → ℕ}
    {k : Fin m → ℕ} {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    {gw1 : ℕ → (Fin (N - m) → ℕ) → ℂ} (hconj : EllipticMirrorIdentity a k hmN gw1)
    {d : ℕ} (hd : 1 ≤ d) (n : Fin (N - m) → ℕ) :
    gw1 d (stripZeroOne n) = mirrorGWOne a k hmN d (stripZeroOne n) := by
  have hhas_sub := hasSubst_mirrorSubstMap a k hmN
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  have hid := congrArg (MvPowerSeries.subst (mirrorInvSubstMap a k hmN)) hconj
  rw [MvPowerSeries.subst_comp_subst_apply hhas_sub hhas_inv] at hid
  have hcomp : (fun s ↦ MvPowerSeries.subst (mirrorInvSubstMap a k hmN)
        (mirrorSubstMap a k hmN s)) = MvPowerSeries.X :=
    funext fun s ↦ subst_mirrorInvSubstMap_mirrorSubstMap a k hmN ha hk s
  rw [hcomp, MvPowerSeries.subst_self, id_eq] at hid
  have hcoeff := congrArg (MvPowerSeries.coeff (mirrorExponent d (stripZeroOne n))) hid
  change MvPowerSeries.coeff (mirrorExponent d (stripZeroOne n))
      (mirrorEllipticASeries a k hmN) =
      MvPowerSeries.coeff (mirrorExponent d (stripZeroOne n))
        (ellipticASeries a k hmN gw1) at hcoeff
  rw [mirrorGWOne, hcoeff, coeff_ellipticASeries, mirrorExponent_none]
  have hd0 : d ≠ 0 := by omega
  have hs0 : (mirrorExponent d (stripZeroOne n)) (some ⟨0, by omega⟩) = 0 := by
    rw [mirrorExponent_some, stripZeroOne_apply]; simp
  have hs1 : (mirrorExponent d (stripZeroOne n)) (some ⟨1, by omega⟩) = 0 := by
    rw [mirrorExponent_some, stripZeroOne_apply]; simp
  have hsn : (fun p ↦ (mirrorExponent d (stripZeroOne n)) (some p)) = stripZeroOne n := by
    ext p; exact mirrorExponent_some d (stripZeroOne n) p
  rw [ite_eq_right hd0, ite_eq_left ⟨hs0, hs1⟩, hsn, stripZeroOne_idempotent]
  have hfac : ((multiFactorial (stripZeroOne n) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_pos (stripZeroOne n)).ne'
  field_simp [hfac]

/-- Assembling `ellipticASeries` from `mirrorGWOne` reproduces `mirrorEllipticASeries`
identically. -/
theorem ellipticASeries_mirrorGWOne {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    ellipticASeries a k hmN (mirrorGWOne a k hmN) = mirrorEllipticASeries a k hmN := by
  have hhas_inv := hasSubst_mirrorInvSubstMap a k hmN ha hk
  let p₁ : Fin (N - m) := ⟨1, by omega⟩
  let c₀ : ℂ := (genusOneDegreeZeroConst a k : ℂ)
  let P₀ : MvPowerSeries (MirrorVar N m) ℂ := c₀ • MvPowerSeries.X (some p₁)
  let H : MvPowerSeries (MirrorVar N m) ℂ := ellipticBSeries a k hmN - P₀
  have hH0 : ∀ e : MirrorVar N m →₀ ℕ, e none = 0 → MvPowerSeries.coeff e H = 0 := by
    intro e he0
    dsimp [H, P₀, c₀, p₁]
    rw [map_sub, coeff_ellipticBSeries, ite_eq_left he0, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_X]
    split_ifs <;> simp
  have hH2 : ∀ e : MirrorVar N m →₀ ℕ,
      (¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0) → MvPowerSeries.coeff e H = 0 := by
    intro e he2
    rcases Nat.eq_zero_or_pos (e none) with he0 | hepos
    · exact hH0 e he0
    · have h01 : ¬ (e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0) := by
        rintro ⟨h0, h1⟩; apply he2; intro p hp
        rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
        · exact (Fin.ext hp0 : p = ⟨0, by omega⟩) ▸ h0
        · exact (Fin.ext (show p.val = 1 by omega) : p = ⟨1, by omega⟩) ▸ h1
      have hXP : MvPowerSeries.coeff e P₀ = 0 := by
        dsimp only [P₀]
        rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X, ite_eq_right, mul_zero]
        intro h; subst h; simp at hepos
      dsimp [H]; rw [map_sub, hXP, sub_zero, coeff_ellipticBSeries,
        ite_eq_right (by omega), ite_eq_right h01]
  obtain ⟨hSH0, hSH2⟩ := subst_mirrorInvSubstMap_vanishes_zero_and_lt_two ha hk hH0 hH2
  have hsplit : mirrorEllipticASeries a k hmN =
      MvPowerSeries.subst (mirrorInvSubstMap a k hmN) P₀ +
        MvPowerSeries.subst (mirrorInvSubstMap a k hmN) H := by
    rw [mirrorEllipticASeries_def, ← MvPowerSeries.subst_add hhas_inv]
    congr 1; dsimp [H]; ring
  ext e
  rw [coeff_ellipticASeries]
  by_cases he0 : e none = 0
  · rw [ite_eq_left he0, hsplit, map_add, hSH0 e he0, add_zero]
    dsimp [P₀, c₀, p₁]
    rw [MvPowerSeries.subst_smul hhas_inv, MvPowerSeries.subst_X hhas_inv,
      MvPowerSeries.coeff_smul, mirrorInvSubstMap_coeff_eq_of_mod_novikov a k hmN ha hk _ he0,
      MvPowerSeries.coeff_X]
    split_ifs <;> simp
  · rw [ite_eq_right he0]
    by_cases h01 : e (some ⟨0, by omega⟩) = 0 ∧ e (some ⟨1, by omega⟩) = 0
    · rw [ite_eq_left h01]
      have hstrip : stripZeroOne (fun p ↦ e (some p)) = fun p ↦ e (some p) := by
        ext p; rw [stripZeroOne_apply]; split_ifs with hp2
        · rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
          · exact (Fin.ext hp0 : p = ⟨0, by omega⟩) ▸ h01.1.symm
          · exact (Fin.ext (show p.val = 1 by omega) : p = ⟨1, by omega⟩) ▸ h01.2.symm
        · rfl
      rw [hstrip, mirrorGWOne_def, ← eq_mirrorExponent e]
      have hfac : ((multiFactorial (fun p ↦ e (some p)) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiFactorial_pos _).ne'
      field_simp [hfac]
    · rw [ite_eq_right h01, hsplit, map_add]
      have hlt2 : ¬ ∀ p : Fin (N - m), p.val < 2 → e (some p) = 0 := fun hall ↦
        h01 ⟨hall ⟨0, by omega⟩ (by simp), hall ⟨1, by omega⟩ (by simp)⟩
      have hSP0 : MvPowerSeries.coeff e (MvPowerSeries.subst (mirrorInvSubstMap a k hmN) P₀) =
          0 := by
        dsimp only [P₀]
        rw [MvPowerSeries.subst_smul hhas_inv, MvPowerSeries.subst_X hhas_inv,
          MvPowerSeries.coeff_smul]
        have hsub := coeff_mirrorInvSubstMap_some_sub_X_eq_zero_of_lt_two (a := a) (k := k)
          (hmN := hmN) ha hk p₁ hlt2
        have hX0 : MvPowerSeries.coeff e
            (MvPowerSeries.X (some p₁) : MvPowerSeries (MirrorVar N m) ℂ) = 0 := by
          rw [MvPowerSeries.coeff_X, ite_eq_right]
          intro h; subst h; simp at he0
        rw [map_sub, hX0, sub_zero] at hsub
        rw [hsub, mul_zero]
      rw [hSP0, hSH2 e hlt2, add_zero]

/-- **Unconditional satisfiability (non-vacuity) of Conjecture 3.2 (`EllipticMirrorIdentity`)**:
for any weights `a ≥ 1` and degrees `k ≥ 1`, `mirrorGWOne a k hmN` satisfies
`EllipticMirrorIdentity a k hmN (mirrorGWOne a k hmN)`. -/
theorem ellipticMirrorIdentity_mirrorGWOne {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l) :
    EllipticMirrorIdentity a k hmN (mirrorGWOne a k hmN) := by
  rw [ellipticMirrorIdentity_def, ellipticASeries_mirrorGWOne ha hk, mirrorEllipticASeries_def,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_mirrorInvSubstMap a k hmN ha hk)
      (hasSubst_mirrorSubstMap a k hmN),
    funext (subst_mirrorSubstMap_mirrorInvSubstMap a k hmN ha hk),
    MvPowerSeries.subst_self, id_eq]

/-- **Two-way characterization of Conjecture 3.2 (`EllipticMirrorIdentity`)**:
`EllipticMirrorIdentity a k hmN gw1` holds if and only if for every `d ≥ 1` and every
multiplicity tuple `n`, `gw1 d (stripZeroOne n)` equals
`mirrorGWOne a k hmN d (stripZeroOne n)`. -/
theorem ellipticMirrorIdentity_iff {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {hmN : m + 2 ≤ N} (ha : ∀ i, 1 ≤ a i) (hk : ∀ l, 1 ≤ k l)
    (gw1 : ℕ → (Fin (N - m) → ℕ) → ℂ) :
    EllipticMirrorIdentity a k hmN gw1 ↔
      ∀ {d : ℕ}, 1 ≤ d → ∀ n : Fin (N - m) → ℕ,
        gw1 d (stripZeroOne n) = mirrorGWOne a k hmN d (stripZeroOne n) := by
  refine ⟨fun h _ hd n ↦ gwOne_stripZeroOne_eq_mirrorGWOne_of_mirrorIdentity ha hk h hd n,
    fun h ↦ ?_⟩
  have hbase : ellipticBSeries a k hmN =
      MvPowerSeries.subst (mirrorSubstMap a k hmN)
        (ellipticASeries a k hmN (mirrorGWOne a k hmN)) :=
    ellipticMirrorIdentity_mirrorGWOne ha hk
  rw [ellipticMirrorIdentity_def, hbase]
  congr 1
  ext e
  rw [coeff_ellipticASeries, coeff_ellipticASeries]
  by_cases he0 : e none = 0
  · rw [ite_eq_left he0, ite_eq_left he0]
  · rw [ite_eq_right he0, ite_eq_right he0]
    split_ifs with h01
    · rw [h (Nat.one_le_iff_ne_zero.mpr he0)]
    · rfl

end EllipticMirrorSeries

/-! ### 2. BCOV Elliptic Curve Extraction (Equation (5.5)) -/

section BCOVExtraction

/-- Harmonic divisor sum $\sigma_{-1}(q) = \sum_{r \mid q} \frac{1}{r} \in \mathbb{Q}$ (`0` at
`q = 0`, `1` at `q = 1`, $3/2$ at `q = 2`, etc.). -/
def bcovDivisorHarmonic (q : ℕ) : ℚ :=
  ∑ r ∈ q.divisors, 1 / (r : ℚ)

theorem bcovDivisorHarmonic_def (q : ℕ) :
    bcovDivisorHarmonic q = ∑ r ∈ q.divisors, 1 / (r : ℚ) := rfl

@[simp, grind =]
theorem bcovDivisorHarmonic_zero : bcovDivisorHarmonic 0 = 0 := by simp [bcovDivisorHarmonic]

@[simp, grind =]
theorem bcovDivisorHarmonic_one : bcovDivisorHarmonic 1 = 1 := by simp [bcovDivisorHarmonic]

theorem bcovDivisorHarmonic_pos {q : ℕ} (hq : 1 ≤ q) : 0 < bcovDivisorHarmonic q := by
  rw [bcovDivisorHarmonic]
  refine Finset.sum_pos' (fun r _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg r)) ?_
  refine ⟨1, Nat.one_mem_divisors.mpr (by omega), by norm_num⟩

/-- BCOV genus-$1$ multiple-cover map sending rational-curve counts `nSeq` and elliptic-curve
counts `mSeq` to the degree-`D` coefficient of $F_1^A(Q)$:
$F_{1, D}^A = \sum_{d \mid D} \bigl(m_d\,\sigma_{-1}(D/d) + \frac{n_d}{12(D/d)}\bigr)$
for `D ≥ 1` (`0` at `D = 0`). -/
def bcovToGenusOneGW (nSeq mSeq : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ d ∈ D.divisors,
    (mSeq d * (bcovDivisorHarmonic (D / d) : ℂ) +
      (1 / 12 : ℂ) * nSeq d / ((D / d : ℕ) : ℂ))

@[simp, grind =]
theorem bcovToGenusOneGW_zero (nSeq mSeq : ℕ → ℂ) : bcovToGenusOneGW nSeq mSeq 0 = 0 := by
  simp [bcovToGenusOneGW]

/-- Exact recursive inversion of `bcovToGenusOneGW`: recovers the degree-`D` elliptic curve
count `m_D` from rational-curve counts `nSeq` and genus-$1$ Gromov–Witten invariants `f1ASeq`
via strong recursion on `D` (`0` at `D = 0`). -/
def genusOneGWToBcov (nSeq f1ASeq : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | D + 1 =>
    f1ASeq (D + 1) - (1 / 12 : ℂ) * nSeq (D + 1) -
      ∑ d ∈ (D + 1).properDivisors.attach,
        (genusOneGWToBcov nSeq f1ASeq d.1 * (bcovDivisorHarmonic ((D + 1) / d.1) : ℂ) +
          (1 / 12 : ℂ) * nSeq d.1 / (((D + 1) / d.1 : ℕ) : ℂ))
decreasing_by
  exact (Nat.mem_properDivisors.mp d.2).2

@[simp, grind =]
theorem genusOneGWToBcov_zero (nSeq f1ASeq : ℕ → ℂ) : genusOneGWToBcov nSeq f1ASeq 0 = 0 := by
  rw [genusOneGWToBcov]

theorem genusOneGWToBcov_succ (nSeq f1ASeq : ℕ → ℂ) (D : ℕ) :
    genusOneGWToBcov nSeq f1ASeq (D + 1) =
       f1ASeq (D + 1) - (1 / 12 : ℂ) * nSeq (D + 1) -
        ∑ d ∈ (D + 1).properDivisors,
          (genusOneGWToBcov nSeq f1ASeq d * (bcovDivisorHarmonic ((D + 1) / d) : ℂ) +
            (1 / 12 : ℂ) * nSeq d / (((D + 1) / d : ℕ) : ℂ)) := by
  rw [genusOneGWToBcov, Finset.sum_attach (D + 1).properDivisors
    (fun d ↦ genusOneGWToBcov nSeq f1ASeq d * (bcovDivisorHarmonic ((D + 1) / d) : ℂ) +
      (1 / 12 : ℂ) * nSeq d / (((D + 1) / d : ℕ) : ℂ))]

/-- **Right inverse of BCOV extraction**: for every `nSeq`, `f1ASeq : ℕ → ℂ` and every `D ≥ 1`,
`bcovToGenusOneGW nSeq (genusOneGWToBcov nSeq f1ASeq) D = f1ASeq D`. -/
theorem bcovToGenusOneGW_genusOneGWToBcov (nSeq f1ASeq : ℕ → ℂ) {D : ℕ} (hD : 1 ≤ D) :
    bcovToGenusOneGW nSeq (genusOneGWToBcov nSeq f1ASeq) D = f1ASeq D := by
  obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  rw [bcovToGenusOneGW, ← Nat.insert_self_properDivisors (Nat.succ_ne_zero D'),
    Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self (Nat.succ_pos D'),
    bcovDivisorHarmonic_one, Rat.cast_one, mul_one, Nat.cast_one, div_one,
    genusOneGWToBcov_succ]; ring

/-- **Left inverse of BCOV extraction**: for every `nSeq`, `mSeq : ℕ → ℂ` and every `D ≥ 1`,
`genusOneGWToBcov nSeq (bcovToGenusOneGW nSeq mSeq) D = mSeq D`. -/
theorem genusOneGWToBcov_bcovToGenusOneGW (nSeq mSeq : ℕ → ℂ) {D : ℕ} (hD : 1 ≤ D) :
    genusOneGWToBcov nSeq (bcovToGenusOneGW nSeq mSeq) D = mSeq D := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    rw [genusOneGWToBcov_succ]
    have hprev : ∀ d ∈ (D' + 1).properDivisors,
        genusOneGWToBcov nSeq (bcovToGenusOneGW nSeq mSeq) d = mSeq d := fun d hd ↦ by
      rcases Nat.mem_properDivisors.mp hd with ⟨hdvd, hlt⟩
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp at hdvd
      · exact ih d hlt hdpos
    have hsum : (∑ d ∈ (D' + 1).properDivisors,
        (genusOneGWToBcov nSeq (bcovToGenusOneGW nSeq mSeq) d *
            (bcovDivisorHarmonic ((D' + 1) / d) : ℂ) +
          (1 / 12 : ℂ) * nSeq d / (((D' + 1) / d : ℕ) : ℂ))) =
        ∑ d ∈ (D' + 1).properDivisors,
          (mSeq d * (bcovDivisorHarmonic ((D' + 1) / d) : ℂ) +
            (1 / 12 : ℂ) * nSeq d / (((D' + 1) / d : ℕ) : ℂ)) :=
      Finset.sum_congr rfl fun d hd ↦ by rw [hprev d hd]
    rw [hsum, bcovToGenusOneGW, ← Nat.insert_self_properDivisors (Nat.succ_ne_zero D'),
      Finset.sum_insert Nat.self_notMem_properDivisors, Nat.div_self (Nat.succ_pos D'),
      bcovDivisorHarmonic_one, Rat.cast_one, mul_one, Nat.cast_one, div_one]; ring

/-- Mirror-predicted degree-`D` elliptic curve count $m_D$ extracted via BCOV inversion from
`mirrorRationalCurveCount` and `mirrorGWOne a k hmN · 0`. -/
def mirrorEllipticCurveCount {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    (D : ℕ) : ℂ :=
  genusOneGWToBcov (mirrorRationalCurveCount a k hmN) (fun D' ↦ mirrorGWOne a k hmN D' 0) D

theorem mirrorEllipticCurveCount_def {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) (D : ℕ) :
    mirrorEllipticCurveCount a k hmN D =
      genusOneGWToBcov (mirrorRationalCurveCount a k hmN)
        (fun D' ↦ mirrorGWOne a k hmN D' 0) D := rfl

/-- Degree-$1$ BCOV elliptic curve count formula
$m_1 = \langle \cdot \rangle_{1, 1} - \frac{1}{12} n_1$. -/
theorem mirrorEllipticCurveCount_one {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) :
    mirrorEllipticCurveCount a k hmN 1 =
      mirrorGWOne a k hmN 1 0 - (1 / 12 : ℂ) * mirrorRationalCurveCount a k hmN 1 := by
  rw [mirrorEllipticCurveCount_def, genusOneGWToBcov_succ]
  have hp1 : (1 : ℕ).properDivisors = ∅ := by decide
  rw [hp1, Finset.sum_empty, sub_zero]

/-- Degree-$2$ BCOV elliptic curve count formula
$m_2 = \langle \cdot \rangle_{1, 2} - \frac{1}{12} n_2 - \frac{3}{2} m_1 - \frac{1}{24} n_1$. -/
theorem mirrorEllipticCurveCount_two {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) :
    mirrorEllipticCurveCount a k hmN 2 =
      mirrorGWOne a k hmN 2 0 - (1 / 12 : ℂ) * mirrorRationalCurveCount a k hmN 2 -
        (3 / 2 : ℂ) * mirrorEllipticCurveCount a k hmN 1 -
        (1 / 24 : ℂ) * mirrorRationalCurveCount a k hmN 1 := by
  rw [mirrorEllipticCurveCount_def, genusOneGWToBcov_succ]
  have hp2 : (2 : ℕ).properDivisors = {1} := by decide
  have hb2 : bcovDivisorHarmonic 2 = 3 / 2 := by
    rw [bcovDivisorHarmonic_def, show (2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    norm_num
  rw [hp2, Finset.sum_singleton, show 2 / 1 = 2 by rfl, hb2, ← mirrorEllipticCurveCount_def]
  push_cast
  ring

/-- Exact BCOV divisor-sum identity for `mirrorEllipticCurveCount`: for every `D ≥ 1`,
`mirrorGWOne a k hmN D 0` equals the BCOV multiple-cover sum of `mirrorRationalCurveCount` and
`mirrorEllipticCurveCount`. -/
theorem bcovToGenusOneGW_mirrorEllipticCurveCount {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ)
    (hmN : m + 2 ≤ N) {D : ℕ} (hD : 1 ≤ D) :
    bcovToGenusOneGW (mirrorRationalCurveCount a k hmN)
        (mirrorEllipticCurveCount a k hmN) D = mirrorGWOne a k hmN D 0 :=
  bcovToGenusOneGW_genusOneGWToBcov _ _ hD

private lemma coeff_neg_log_one_sub_X_pow (r : ℕ) (hr : 1 ≤ r) (D : ℕ) :
    PowerSeries.coeff D (-((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ r))) =
      if D ≠ 0 ∧ r ∣ D then (1 : ℂ) / ((D / r : ℕ) : ℂ) else 0 := by
  have hhas : PowerSeries.HasSubst (-(PowerSeries.X : PowerSeries ℂ) ^ r) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [show r ≠ 0 by omega])
  have hneg_pow : ∀ d : ℕ, (-(PowerSeries.X : PowerSeries ℂ) ^ r) ^ d =
      PowerSeries.C ((-1 : ℂ) ^ d) * (PowerSeries.X : PowerSeries ℂ) ^ (r * d) := fun d ↦ by
    rw [neg_pow, ← pow_mul, ← map_one PowerSeries.C, ← map_neg PowerSeries.C, ← map_pow]
  rw [map_neg, PowerSeries.coeff_subst' hhas]
  by_cases hcond : D ≠ 0 ∧ r ∣ D
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨hD0, hdvd⟩
    let q : ℕ := D / r
    have hq0 : q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hdvd) hr).ne'
    have hqr : r * q = D := Nat.mul_div_cancel' hdvd
    have hterm : ∀ d : ℕ, d ≠ q →
        PowerSeries.coeff d (PowerSeries.log ℂ) •
          PowerSeries.coeff D ((-(PowerSeries.X : PowerSeries ℂ) ^ r) ^ d) = 0 := by
      intro d hdq; rw [hneg_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases hrd : r * d = D
      · exfalso; exact hdq (Nat.eq_of_mul_eq_mul_left hr (hrd.trans hqr.symm))
      · rw [ite_eq_right (fun h ↦ hrd h.symm), mul_zero, smul_zero]
    rw [finsum_eq_single _ q hterm, PowerSeries.coeff_log, ite_eq_right hq0, hneg_pow,
      PowerSeries.coeff_C_mul, hqr, PowerSeries.coeff_X_pow_self, mul_one, smul_eq_mul,
      map_div₀, map_pow, map_neg, map_one, map_natCast, pow_succ]
    have hneg1 : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      -((((-1 : ℂ) ^ q * (-1 : ℂ)) / (q : ℂ)) * (-1 : ℂ) ^ q)
          = ((-1 : ℂ) ^ q * (-1 : ℂ) ^ q) / (q : ℂ) := by ring
      _ = 1 / (q : ℂ) := by rw [hneg1]
  · rw [ite_eq_right hcond, finsum_eq_zero_of_forall_eq_zero, neg_zero]
    intro d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [hneg_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases hrd : r * d = D
      · exfalso; exact hcond ⟨by rw [← hrd]; exact mul_ne_zero (by omega) hd0, ⟨d, hrd.symm⟩⟩
      · rw [ite_eq_right (fun h ↦ hrd h.symm), mul_zero, smul_zero]

/-- **Formal BCOV power-series logarithm identity (Equation (5.5))**: for any sequences
`nSeq, mSeq : ℕ → ℂ`, extracting the coefficient of $Q^D$ ($D \ge 1$) from
$-\sum_{d=1}^D m_d \sum_{p=1}^D \log(1 - Q^{p d}) - \frac{1}{12} \sum_{d=1}^D n_d \log(1 - Q^d)$
(which equals the full infinite BCOV formal power series up to degree $D$) yields
`bcovToGenusOneGW nSeq mSeq D`. -/
theorem bcov_powerSeries_log_identity (nSeq mSeq : ℕ → ℂ) {D : ℕ} (hD : 1 ≤ D) :
    PowerSeries.coeff D
      ((∑ d ∈ Finset.Icc 1 D, mSeq d •
          ∑ p ∈ Finset.Icc 1 D,
            -((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ (p * d)))) +
        (1 / 12 : ℂ) • ∑ d ∈ Finset.Icc 1 D, nSeq d •
          -((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ d))) =
      bcovToGenusOneGW nSeq mSeq D := by
  have hD0 : D ≠ 0 := by omega
  rw [map_add, map_smul, map_sum, map_sum]
  have hm_part : (∑ d ∈ Finset.Icc 1 D, PowerSeries.coeff D (mSeq d •
        ∑ p ∈ Finset.Icc 1 D,
          -((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ (p * d))))) =
      ∑ d ∈ D.divisors, mSeq d * (bcovDivisorHarmonic (D / d) : ℂ) := by
    have hterm : ∀ d ∈ Finset.Icc 1 D,
        PowerSeries.coeff D (mSeq d • ∑ p ∈ Finset.Icc 1 D,
            -((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ (p * d)))) =
          if d ∣ D then mSeq d * (bcovDivisorHarmonic (D / d) : ℂ) else 0 := by
      intro d hd; rw [Finset.mem_Icc] at hd; rw [map_smul, map_sum, smul_eq_mul]
      have hp_eq : (∑ p ∈ Finset.Icc 1 D, PowerSeries.coeff D
            (-((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ (p * d))))) =
          ∑ p ∈ Finset.Icc 1 D,
            if D ≠ 0 ∧ p * d ∣ D then (1 : ℂ) / ((D / (p * d) : ℕ) : ℂ) else 0 :=
        Finset.sum_congr rfl fun p hp ↦
          coeff_neg_log_one_sub_X_pow (p * d) (Nat.mul_pos (Finset.mem_Icc.mp hp).1 hd.1) D
      rw [hp_eq]
      by_cases hdvd : d ∣ D
      · rw [ite_eq_left hdvd]; congr 1; rw [bcovDivisorHarmonic, Rat.cast_sum]
        have hbij : (∑ p ∈ Finset.Icc 1 D,
              if D ≠ 0 ∧ p * d ∣ D then (1 : ℂ) / ((D / (p * d) : ℕ) : ℂ) else 0) =
            ∑ p ∈ (D / d).divisors, (1 : ℂ) / ((D / d / p : ℕ) : ℂ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p _ ↦ p) ?_ ?_ ?_ ?_
          · intro p hp; rw [Finset.mem_filter, Finset.mem_Icc] at hp
            refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hD hdvd) hd.1).ne'⟩
            rcases hp.2.2 with ⟨k, hk⟩
            exact ⟨k, Nat.div_eq_of_eq_mul_left hd.1 (by rw [hk]; ring)⟩
          · intro _ _ _ _ h; exact h
          · intro p hp
            have hpdvd : p ∣ D / d := (Nat.mem_divisors.mp hp).1
            have hp0 : p ≠ 0 := (Nat.pos_of_mem_divisors hp).ne'
            have hp_le : p ≤ D := (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hD hdvd) hd.1)
              hpdvd).trans (Nat.div_le_self D d)
            refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp0, hp_le⟩,
              ⟨hD0, ?_⟩⟩, rfl⟩
            rcases hpdvd with ⟨k, hk⟩
            exact ⟨k, by rw [← Nat.div_mul_cancel hdvd, hk]; ring⟩
          · intro p _; rw [Nat.div_div_eq_div_mul, mul_comm d p]
        rw [hbij]
        refine Finset.sum_bij (fun r _ ↦ (D / d) / r) ?_ ?_ ?_ ?_
        · intro r hr
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr),
            (Nat.mem_divisors.mp hr).2⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          have hd1 := Nat.dvd_of_mem_divisors hr₁; have hd2 := Nat.dvd_of_mem_divisors hr₂
          have h0 := (Nat.mem_divisors.mp hr₁).2
          rw [← Nat.div_div_self hd1 h0, heq, Nat.div_div_self hd2 h0]
        · intro r hr
          exact ⟨(D / d) / r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr),
            (Nat.mem_divisors.mp hr).2⟩, Nat.div_div_self (Nat.dvd_of_mem_divisors hr)
            (Nat.mem_divisors.mp hr).2⟩
        · intro r hr; push_cast; rfl
      · rw [ite_eq_right hdvd]
        have h0 : (∑ p ∈ Finset.Icc 1 D,
            if D ≠ 0 ∧ p * d ∣ D then (1 : ℂ) / ((D / (p * d) : ℕ) : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [ite_eq_right]; rintro ⟨_, hpd⟩; exact hdvd (dvd_trans (dvd_mul_left d p) hpd)
        rw [h0, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter] at hd; exact Nat.mem_divisors.mpr ⟨hd.2, hD0⟩
    · intro _ _ _ _ h; exact h
    · intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd hD hdvd⟩, hdvd⟩, rfl⟩
    · intro _ _; rfl
  have hn_part : (1 / 12 : ℂ) • (∑ d ∈ Finset.Icc 1 D, PowerSeries.coeff D (nSeq d •
        -((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ d)))) =
      ∑ d ∈ D.divisors, (1 / 12 : ℂ) * nSeq d / ((D / d : ℕ) : ℂ) := by
    rw [smul_eq_mul, Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.Icc 1 D,
        (1 / 12 : ℂ) * PowerSeries.coeff D (nSeq d •
            -((PowerSeries.log ℂ).subst (-(PowerSeries.X : PowerSeries ℂ) ^ d))) =
          if d ∣ D then (1 / 12 : ℂ) * nSeq d / ((D / d : ℕ) : ℂ) else 0 := by
      intro d hd; rw [Finset.mem_Icc] at hd
      rw [map_smul, smul_eq_mul, coeff_neg_log_one_sub_X_pow d hd.1 D]
      by_cases hdvd : d ∣ D
      · rw [ite_eq_left ⟨hD0, hdvd⟩, ite_eq_left hdvd]; ring
      · rw [ite_eq_right (fun h ↦ hdvd h.2), ite_eq_right hdvd, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter] at hd; exact Nat.mem_divisors.mpr ⟨hd.2, hD0⟩
    · intro _ _ _ _ h; exact h
    · intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd hD hdvd⟩, hdvd⟩, rfl⟩
    · intro _ _; rfl
  rw [hm_part, hn_part, ← Finset.sum_add_distrib]; rfl

end BCOVExtraction

end

end Papers.arxiv_2504_14273
