module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.HomotopyTracking

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Intrinsic

/-!
# AGE/SAGE Signomials and Benchmark Circuit Setup (Base)

Formalization of the AGE/SAGE definition Eq. (4.5) (`main.tex:2187-2190`) and the support,
geometry, circuit-number, and parameter setup for Example 4.8 (`main.tex:2170-2196`) from
Feliu, Ferrer, and Telek
(`arXiv:2512.07373v3`, `main.tex`), proved completely under
standard Lean axioms.

## Main declarations

- **Eq. (4.5)**: `IsAGESignomial`, `isAGESignomial_iff_eq_sage_form`,
  `IsCircuitSignomial.isAGESignomial`, `IsSAGE`, `IsSAGE.isCopositive`, `IsSONC.isSAGE`,
  `sageCone`, `soncCone_subset_sageCone`, `sageCone_subset_copositiveCone`, `IsSAGELaurent`,
  `IsSONCLaurent.isSAGELaurent`, `IsSAGELaurent.isCopositive`.
- **Example 4.8 setup**: `pkgPosSupport`, `pkgNegSupport`,
  `pkgVertices`, `pkgCenter`, `pkgTheta`, `pkgD`, `pkgCoeff`, `pkgLaurent`, `pkgNegPoint`,
  `pkgWeights`, `pkgTStar`, `pkgCritX`, `pkgNegSupport_subset_intrinsicInterior`,
  `isCircuit_pkgSupports`, `isNonseparable_pkgSupports`, `circuitNumber_pkgVertices`,
  `pkgTheta_bounds`, `pkgTStar_bounds`.

## Source correspondence

Source: E. Feliu, J. Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Eq. (4.5) (`main.tex:2187-2190`): `IsAGESignomial`,
  `isAGESignomial_iff_eq_sage_form`, `IsSAGE`, `sageCone`, `soncCone_subset_sageCone`,
  `sageCone_subset_copositiveCone`, `IsSAGELaurent`.
- Example 4.8 (`main.tex:2170-2196`): `isCircuit_pkgSupports`,
  `isNonseparable_pkgSupports`, `circuitNumber_pkgVertices`, `pkgTStar_bounds`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. AGE and SAGE signomials (Eq. (4.5), Section 4.3) -/

section SAGE

/-- A signomial $f \in \mathcal{S}_n$ is an **AGE signomial** (Arithmetic-Geometric-mean
Exponential) if it is copositive and has at most one negative term, i.e., a nonnegative signomial
of the form Eq. (4.5) (`main.tex:2187-2190`), formalized under standard Lean
axioms. -/
def IsAGESignomial {n : ℕ} (f : RealSignomial n) : Prop :=
  IsCopositive f ∧ (negSupport f).card ≤ 1

theorem isAGESignomial_def {n : ℕ} (f : RealSignomial n) :
    IsAGESignomial f = (IsCopositive f ∧ (negSupport f).card ≤ 1) := by rfl

@[grind =]
theorem isAGESignomial_iff {n : ℕ} {f : RealSignomial n} :
    IsAGESignomial f ↔ IsCopositive f ∧ (negSupport f).card ≤ 1 := Iff.rfl

theorem isAGESignomial_zero (n : ℕ) :
    IsAGESignomial (0 : RealSignomial n) := by
  refine ⟨isCopositive_zero n, ?_⟩
  have hneg : negSupport (0 : RealSignomial n) = ∅ := by ext; simp
  simp [hneg]

theorem IsAGESignomial.smul {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {f : RealSignomial n} (hf : IsAGESignomial f) : IsAGESignomial (r • f) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa using isAGESignomial_zero n
  · refine ⟨hf.1.smul hr_pos.le, ?_⟩
    have hneg : negSupport (r • f) = negSupport f := by
      ext a
      simp [mem_negSupport_iff, mul_neg_iff, hr_pos, hr_pos.not_gt]
    simpa [hneg] using hf.2

/-- Exact equivalence between `IsAGESignomial f` and the Eq. (4.5) representation
$\sum_{a \in \mathcal{A}_+} c_a x^a + d\, x^b$ with $c \in \mathbb{R}^{\mathcal{A}_+}_{>0}$,
$d \in \mathbb{R}$, and copositivity, proved under standard Lean axioms. -/
theorem isAGESignomial_iff_eq_sage_form {n : ℕ} (f : RealSignomial n) :
    IsAGESignomial f ↔
      (∃ (Apos : Finset (Fin n → ℝ)) (c : ↥Apos → ℝ) (b : Fin n → ℝ) (d : ℝ),
        (∀ a, 0 < c a) ∧
        f = (∑ a : ↥Apos, Finsupp.single a.1 (c a)) + Finsupp.single b d) ∧
      IsCopositive f := by
  classical
  constructor
  · rintro ⟨hcop, hcard⟩
    refine ⟨?_, hcop⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · have hneg_emp : negSupport f = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨posSupport f, fun a ↦ f a.1, 0, 0, fun a ↦ mem_posSupport_iff.mp a.2, ?_⟩
      ext x
      rw [Finsupp.add_apply, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero,
        Finsupp.finsetSum_apply]
      by_cases hx : x ∈ posSupport f
      · rw [Finset.sum_eq_single (⟨x, hx⟩ : ↥(posSupport f))
            (fun a _ hne ↦ Finsupp.single_eq_of_ne fun h ↦ hne (Subtype.ext h.symm))
            (fun hm ↦ absurd (Finset.mem_univ (⟨x, hx⟩ : ↥(posSupport f))) hm),
          Finsupp.single_eq_same]
      · rw [Finset.sum_eq_zero fun a _ ↦
            Finsupp.single_eq_of_ne (by rintro rfl; exact hx a.2)]
        have hx_nneg : ¬ f x < 0 := fun hlt ↦ by
          have hm : x ∈ negSupport f := mem_negSupport_iff.mpr hlt
          rw [hneg_emp] at hm
          exact Finset.notMem_empty x hm
        have hx_npos : ¬ 0 < f x := fun hgt ↦ hx (mem_posSupport_iff.mpr hgt)
        linarith
    · obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp h1
      have hb₀_neg : f b₀ < 0 := mem_negSupport_iff.mp (hb₀ ▸ Finset.mem_singleton_self b₀)
      refine ⟨posSupport f, fun a ↦ f a.1, b₀, f b₀, fun a ↦ mem_posSupport_iff.mp a.2, ?_⟩
      ext x
      rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
      by_cases hx : x ∈ posSupport f
      · have hne : b₀ ≠ x := fun h ↦ by
          subst h
          exact lt_asymm (mem_posSupport_iff.mp hx) hb₀_neg
        rw [Finset.sum_eq_single (⟨x, hx⟩ : ↥(posSupport f))
            (fun a _ hne' ↦ Finsupp.single_eq_of_ne fun h ↦ hne' (Subtype.ext h.symm))
            (fun hm ↦ absurd (Finset.mem_univ (⟨x, hx⟩ : ↥(posSupport f))) hm),
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, add_zero]
      · rw [Finset.sum_eq_zero fun a _ ↦
            Finsupp.single_eq_of_ne (by rintro rfl; exact hx a.2), zero_add]
        by_cases hxb : b₀ = x
        · subst hxb; rw [Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hxb)]
          have hx_nneg : ¬ f x < 0 := fun hlt ↦ by
            have hm : x ∈ negSupport f := mem_negSupport_iff.mpr hlt
            rw [hb₀, Finset.mem_singleton] at hm
            exact hxb hm.symm
          have hx_npos : ¬ 0 < f x := fun hgt ↦ hx (mem_posSupport_iff.mpr hgt)
          linarith
  · rintro ⟨⟨Apos, c, b, d, hc_pos, rfl⟩, hcop⟩
    refine ⟨hcop, ?_⟩
    have hsub : negSupport ((∑ a : ↥Apos, Finsupp.single a.1 (c a)) +
        Finsupp.single b d) ⊆ {b} := by
      intro x hx
      rw [mem_negSupport_iff, Finsupp.add_apply, Finsupp.finsetSum_apply] at hx
      have hpos_nn : 0 ≤ ∑ a : ↥Apos, (Finsupp.single a.1 (c a)) x :=
        Finset.sum_nonneg fun a _ ↦ by
          by_cases hxa : a.1 = x
          · subst hxa; rw [Finsupp.single_eq_same]; exact (hc_pos a).le
          · rw [Finsupp.single_eq_of_ne (Ne.symm hxa)]
      by_contra hne
      rw [Finset.mem_singleton] at hne
      rw [Finsupp.single_eq_of_ne hne, add_zero] at hx
      linarith
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton b).le

/-- Every copositive circuit signomial is an AGE signomial, proved under standard Lean axioms. -/
theorem IsCircuitSignomial.isAGESignomial {n : ℕ} [DecidableEq (Fin n → ℝ)] {q : RealSignomial n}
    (hq_circ : IsCircuitSignomial q) (hq_cop : IsCopositive q) : IsAGESignomial q := by
  refine ⟨hq_cop, ?_⟩
  rcases (isCircuitSignomial_def q ▸ hq_circ).neg_eq_empty_or_exists_singleton with
      ⟨_, hneg_empty⟩ | ⟨b, hneg_eq, _⟩
  · simp [hneg_empty]
  · simp [hneg_eq]

/-- A signomial $f \in \mathcal{S}_n$ **is SAGE** (Sum of Arithmetic-Geometric-mean Exponentials)
if it is a nonempty finite sum of AGE signomials (Eq. (4.5), `main.tex:2187-2190`),
formalized under standard Lean axioms. -/
def IsSAGE {n : ℕ} (f : RealSignomial n) : Prop :=
  ∃ (r : ℕ), 0 < r ∧ ∃ q : Fin r → RealSignomial n,
    (∀ i, IsAGESignomial (q i)) ∧ f = ∑ i, q i

theorem isSAGE_def {n : ℕ} (f : RealSignomial n) :
    IsSAGE f = (∃ (r : ℕ), 0 < r ∧ ∃ q : Fin r → RealSignomial n,
      (∀ i, IsAGESignomial (q i)) ∧ f = ∑ i, q i) := by rfl

theorem isSAGE_iff {n : ℕ} {f : RealSignomial n} :
    IsSAGE f ↔ ∃ (r : ℕ), 0 < r ∧ ∃ q : Fin r → RealSignomial n,
      (∀ i, IsAGESignomial (q i)) ∧ f = ∑ i, q i := by rw [isSAGE_def]

theorem IsAGESignomial.isSAGE {n : ℕ} {q : RealSignomial n}
    (hq : IsAGESignomial q) : IsSAGE q :=
  isSAGE_iff.mpr ⟨1, Nat.zero_lt_one, fun _ ↦ q, fun _ ↦ hq, by simp⟩

theorem IsSAGE.isCopositive {n : ℕ} {f : RealSignomial n}
    (hf : IsSAGE f) : IsCopositive f :=
  let ⟨_, _, _, hq, heq⟩ := isSAGE_iff.mp hf
  heq ▸ isCopositive_finset_sum Finset.univ fun i _ ↦ (hq i).1

theorem IsSAGE.add {n : ℕ} {f g : RealSignomial n}
    (hf : IsSAGE f) (hg : IsSAGE g) : IsSAGE (f + g) := by
  obtain ⟨r₁, hr₁, q₁, hq₁, rfl⟩ := isSAGE_iff.mp hf
  obtain ⟨r₂, _, q₂, hq₂, rfl⟩ := isSAGE_iff.mp hg
  exact isSAGE_iff.mpr ⟨r₁ + r₂, Nat.add_pos_left hr₁ r₂, Fin.addCases q₁ q₂,
    Fin.addCases (fun j ↦ by simpa using hq₁ j) (fun k ↦ by simpa using hq₂ k),
    by rw [Fin.sum_univ_add]; simp⟩

theorem IsSAGE.smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {f : RealSignomial n} (hf : IsSAGE f) : IsSAGE (c • f) :=
  let ⟨r, hr, q, hq, heq⟩ := isSAGE_iff.mp hf
  isSAGE_iff.mpr ⟨r, hr, fun i ↦ c • q i, fun i ↦ (hq i).smul hc, heq ▸ Finset.smul_sum⟩

theorem isSAGE_finset_sum {n : ℕ} {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {q : ι → RealSignomial n} (hq : ∀ i ∈ s, IsSAGE (q i)) :
    IsSAGE (∑ i ∈ s, q i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hq a (Finset.mem_singleton_self a)
  | @cons a s _ _ ih =>
    rw [Finset.sum_cons]
    exact (hq a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hq i (Finset.mem_cons_of_mem hi))

/-- Every SONC signomial is SAGE, proved under standard Lean axioms. -/
theorem IsSONC.isSAGE {n : ℕ} [DecidableEq (Fin n → ℝ)] {f : RealSignomial n}
    (hf : IsSONC f) : IsSAGE f :=
  let ⟨r, hr, q, hq, heq⟩ := isSONC_iff.mp hf
  isSAGE_iff.mpr ⟨r, hr, q, fun i ↦ (hq i).1.isAGESignomial (hq i).2, heq⟩

/-- The **SAGE cone** $\mathcal{C}_{\mathrm{SAGE}, n}$, formalized under standard Lean axioms. -/
def sageCone (n : ℕ) : Set (RealSignomial n) := {f | IsSAGE f}

theorem sageCone_def (n : ℕ) :
    sageCone n = {f | IsSAGE f} := by rfl

@[simp, grind =]
theorem mem_sageCone_iff {n : ℕ} {f : RealSignomial n} :
    f ∈ sageCone n ↔ IsSAGE f := by rw [sageCone_def]; rfl

theorem soncCone_subset_sageCone (n : ℕ) [DecidableEq (Fin n → ℝ)] :
    soncCone n ⊆ sageCone n := fun _ hf ↦ (mem_soncCone_iff.mp hf).isSAGE

theorem sageCone_subset_copositiveCone (n : ℕ) :
    sageCone n ⊆ copositiveCone n := by
  rw [sageCone_def, copositiveCone_def]
  exact fun _ hf ↦ IsSAGE.isCopositive hf

/-- A real Laurent polynomial **is SAGE** if its embedded signomial is SAGE, formalized under
standard Lean axioms. -/
def IsSAGELaurent {n : ℕ} (p : LaurentPoly n ℝ) : Prop :=
  IsSAGE (laurentToSignomial p)

theorem isSAGELaurent_def {n : ℕ} (p : LaurentPoly n ℝ) :
    IsSAGELaurent p = IsSAGE (laurentToSignomial p) := by rfl

@[simp, grind =]
theorem isSAGELaurent_iff {n : ℕ} {p : LaurentPoly n ℝ} :
    IsSAGELaurent p ↔ IsSAGE (laurentToSignomial p) := by rw [isSAGELaurent_def]

theorem IsSONCLaurent.isSAGELaurent {n : ℕ} [DecidableEq (Fin n → ℝ)] {p : LaurentPoly n ℝ}
    (hp : IsSONCLaurent p) : IsSAGELaurent p :=
  (isSONCLaurent_iff.mp hp).isSAGE

theorem IsSAGELaurent.isCopositive {n : ℕ} {p : LaurentPoly n ℝ}
    (hp : IsSAGELaurent p) : IsCopositive (laurentToSignomial p) :=
  (isSAGELaurent_iff.mp hp).isCopositive

end SAGE

/-! ### 2. Example 4.8: Benchmark circuit supports, geometry, and certified bounds -/

section Example48Setup

/-- Positive integer exponent support $\mathcal{A}_+ = \{0, 40 e_1, 40 e_2, 40 e_3, 40 e_4\}$ of
Example 4.8 (`main.tex:2170-2172`). -/
def pkgPosSupport : Finset (Fin 4 → ℤ) :=
  {![0, 0, 0, 0], ![40, 0, 0, 0], ![0, 40, 0, 0], ![0, 0, 40, 0], ![0, 0, 0, 40]}

theorem pkgPosSupport_def : pkgPosSupport =
    {![0, 0, 0, 0], ![40, 0, 0, 0], ![0, 40, 0, 0], ![0, 0, 40, 0], ![0, 0, 0, 40]} := by rfl

/-- Negative integer exponent support $\mathcal{A}_- = \{(1, 1, 1, 1)\}$ of Example 4.8. -/
def pkgNegSupport : Finset (Fin 4 → ℤ) := {![1, 1, 1, 1]}

theorem pkgNegSupport_def : pkgNegSupport = {![1, 1, 1, 1]} := by rfl

theorem disjoint_pkgSupports : Disjoint pkgPosSupport pkgNegSupport := by
  rw [pkgNegSupport_def, Finset.disjoint_singleton_right, pkgPosSupport_def]
  decide

/-- Positive simplex vertices $(0, 40 e_1, 40 e_2, 40 e_3, 40 e_4)$ in $\mathbb{R}^4$ for
Example 4.8. -/
def pkgVertices : Fin 5 → (Fin 4 → ℝ) :=
  Fin.cases 0 fun j ↦ (40 : ℝ) • Pi.single j 1

theorem pkgVertices_def :
    pkgVertices = Fin.cases 0 fun j ↦ (40 : ℝ) • Pi.single j (1 : ℝ) := by rfl

private lemma pkgVertices_zero : pkgVertices 0 = 0 := rfl

private lemma pkgVertices_succ (j : Fin 4) : pkgVertices j.succ = (40 : ℝ) • Pi.single j 1 := rfl

private lemma pkgVertices_one : pkgVertices 1 = (40 : ℝ) • Pi.single 0 1 := rfl

private lemma pkgVertices_two : pkgVertices 2 = (40 : ℝ) • Pi.single 1 1 := rfl

private lemma pkgVertices_three : pkgVertices 3 = (40 : ℝ) • Pi.single 2 1 := rfl

private lemma pkgVertices_four : pkgVertices 4 = (40 : ℝ) • Pi.single 3 1 := rfl

/-- Negative interior exponent $b = (1, 1, 1, 1) \in \mathbb{R}^4$ of Example 4.8. -/
def pkgCenter : Fin 4 → ℝ := ![1, 1, 1, 1]

theorem pkgCenter_def : pkgCenter = ![1, 1, 1, 1] := by rfl

/-- Exact barycentric coordinates $(9/10, 1/40, 1/40, 1/40, 1/40)$ of $(1, 1, 1, 1)$ in
`pkgVertices`. -/
noncomputable def pkgBaryWeights : Fin 5 → ℝ := ![9 / 10, 1 / 40, 1 / 40, 1 / 40, 1 / 40]

theorem pkgBaryWeights_def : pkgBaryWeights = ![9 / 10, 1 / 40, 1 / 40, 1 / 40, 1 / 40] := by rfl

theorem affineIndependent_pkgVertices : AffineIndependent ℝ pkgVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pkgVertices 0, Fintype.linearIndependent_iff]
  intro w hw j
  obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr j.2
  have hsub : j = ⟨j'.succ, Fin.succ_ne_zero j'⟩ := Subtype.ext hj'.symm
  have hcol : ∀ m : {i : Fin 5 // i ≠ 0},
      pkgVertices m.1 -ᵥ pkgVertices 0 = (40 : ℝ) • Pi.single (m.1.pred m.2) (1 : ℝ) := by
    rintro ⟨i, hi⟩
    obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp [pkgVertices_zero, pkgVertices_succ, vsub_eq_sub]
  have hj := congrFun hw j'
  rw [Finset.sum_apply] at hj
  have hsum : ∑ m : {i : Fin 5 // i ≠ 0}, (w m • (pkgVertices m.1 -ᵥ pkgVertices 0)) j' =
      40 * w ⟨j'.succ, Fin.succ_ne_zero j'⟩ := by
    rw [Finset.sum_eq_single (⟨j'.succ, Fin.succ_ne_zero j'⟩ : {i : Fin 5 // i ≠ 0})
        (fun m _ hne ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    · dsimp
      rw [pkgVertices_succ, pkgVertices_zero, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, mul_one, Pi.zero_apply, sub_zero]
      ring
    · rw [hcol m, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Pi.single_eq_of_ne (fun h ↦ hne (Subtype.ext (by
          have := congrArg Fin.succ h
          simpa using this.symm)))]
      simp
  rw [hsum, Pi.zero_apply] at hj
  rw [hsub]
  linarith

theorem barycentricCoords_pkgVertices :
    barycentricCoords pkgVertices pkgCenter = pkgBaryWeights := by
  refine (eq_barycentricCoords_of_sum_eq_one affineIndependent_pkgVertices ?_ ?_).symm
  · rw [pkgBaryWeights_def, Fin.sum_univ_five]
    norm_num
  · rw [pkgBaryWeights_def, pkgCenter_def, Fin.sum_univ_five,
      pkgVertices_zero, pkgVertices_one, pkgVertices_two, pkgVertices_three, pkgVertices_four]
    ext i
    fin_cases i <;> simp

theorem pkgCenter_mem_interior :
    pkgCenter ∈ interior (convexHull ℝ (Set.range pkgVertices)) :=
  (mem_interior_convexHull_range_iff_barycentricCoords_pos affineIndependent_pkgVertices).mpr
    fun i ↦ by
      rw [barycentricCoords_pkgVertices, pkgBaryWeights_def]
      fin_cases i <;> norm_num

theorem range_pkgVertices_eq :
    Set.range pkgVertices = (castSupport pkgPosSupport : Set (Fin 4 → ℝ)) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> dsimp
    · rw [show pkgVertices 0 = castExp ![0, 0, 0, 0] by
          ext k; fin_cases k <;> simp [pkgVertices_zero]]
      exact mem_castSupport_castExp_iff.mpr (by rw [pkgPosSupport_def]; simp)
    · rw [show pkgVertices 1 = castExp ![40, 0, 0, 0] by
          ext k; fin_cases k <;> simp [pkgVertices_one]]
      exact mem_castSupport_castExp_iff.mpr (by rw [pkgPosSupport_def]; simp)
    · rw [show pkgVertices 2 = castExp ![0, 40, 0, 0] by
          ext k; fin_cases k <;> simp [pkgVertices_two]]
      exact mem_castSupport_castExp_iff.mpr (by rw [pkgPosSupport_def]; simp)
    · rw [show pkgVertices 3 = castExp ![0, 0, 40, 0] by
          ext k; fin_cases k <;> simp [pkgVertices_three]]
      exact mem_castSupport_castExp_iff.mpr (by rw [pkgPosSupport_def]; simp)
    · rw [show pkgVertices 4 = castExp ![0, 0, 0, 40] by
          ext k; fin_cases k <;> simp [pkgVertices_four]]
      exact mem_castSupport_castExp_iff.mpr (by rw [pkgPosSupport_def]; simp)
  · intro hy
    obtain ⟨a, ha, rfl⟩ := mem_castSupport_iff.mp hy
    simp only [pkgPosSupport_def, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by ext k; fin_cases k <;> simp [pkgVertices_zero]⟩
    · exact ⟨1, by ext k; fin_cases k <;> simp [pkgVertices_one]⟩
    · exact ⟨2, by ext k; fin_cases k <;> simp [pkgVertices_two]⟩
    · exact ⟨3, by ext k; fin_cases k <;> simp [pkgVertices_three]⟩
    · exact ⟨4, by ext k; fin_cases k <;> simp [pkgVertices_four]⟩

private lemma pkgCenter_eq_castExp : pkgCenter = castExp ![1, 1, 1, 1] := by
  ext k
  fin_cases k <;> simp [pkgCenter_def]

theorem pkgNegSupport_subset_intrinsicInterior :
    (castSupport pkgNegSupport : Set (Fin 4 → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport pkgPosSupport)) := by
  intro y hy
  obtain ⟨b, hb, rfl⟩ := mem_castSupport_iff.mp hy
  rw [pkgNegSupport_def, Finset.mem_singleton] at hb
  subst hb
  rw [← pkgCenter_eq_castExp]
  refine interior_subset_intrinsicInterior ?_
  rw [supportHull_def, ← range_pkgVertices_eq]
  exact pkgCenter_mem_interior

theorem isCircuit_pkgSupports :
    IsCircuit (castSupport pkgPosSupport) (castSupport pkgNegSupport) := by
  have hcast_neg : castSupport pkgNegSupport = {pkgCenter} := by
    ext y
    rw [Finset.mem_singleton, mem_castSupport_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [pkgNegSupport_def, Finset.mem_singleton] at hb
      subst hb
      exact pkgCenter_eq_castExp.symm
    · intro hy
      subst hy
      exact ⟨![1, 1, 1, 1], by rw [pkgNegSupport_def]; simp, pkgCenter_eq_castExp.symm⟩
  have hnot : pkgCenter ∉ castSupport pkgPosSupport := by
    intro hm
    rw [pkgCenter_eq_castExp, mem_castSupport_castExp_iff] at hm
    exact Finset.disjoint_left.mp disjoint_pkgSupports hm (by rw [pkgNegSupport_def]; simp)
  have hne : (castSupport pkgPosSupport).Nonempty :=
    ⟨pkgVertices 0, (Set.ext_iff.mp range_pkgVertices_eq _).mp ⟨0, rfl⟩⟩
  have haff : AffineIndependent ℝ (Subtype.val : ↥(castSupport pkgPosSupport) → (Fin 4 → ℝ)) := by
    have hinj := affineIndependent_pkgVertices.injective
    let e : Fin 5 ≃ ↥(castSupport pkgPosSupport) := Equiv.ofBijective
      (fun i ↦ ⟨pkgVertices i, (Set.ext_iff.mp range_pkgVertices_eq _).mp ⟨i, rfl⟩⟩)
      ⟨fun i j h ↦ hinj (Subtype.ext_iff.mp h), fun y ↦ by
        obtain ⟨i, hi⟩ := (Set.ext_iff.mp range_pkgVertices_eq y.1).mpr y.2
        exact ⟨i, Subtype.ext hi⟩⟩
    exact (affineIndependent_equiv e).mp affineIndependent_pkgVertices
  have hint : pkgCenter ∈ intrinsicInterior ℝ (supportHull (castSupport pkgPosSupport)) :=
    pkgNegSupport_subset_intrinsicInterior (hcast_neg ▸ Finset.mem_singleton_self pkgCenter)
  rw [hcast_neg]
  exact isCircuit_of_affineIndependent_mem_intrinsicInterior hnot hne haff hint

theorem isNonseparable_pkgSupports :
    IsNonseparable (castSupport pkgPosSupport) (castSupport pkgNegSupport) := by
  have hcast_neg : castSupport pkgNegSupport = {pkgCenter} := by
    ext y
    rw [Finset.mem_singleton, mem_castSupport_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [pkgNegSupport_def, Finset.mem_singleton] at hb
      subst hb
      exact pkgCenter_eq_castExp.symm
    · intro hy
      subst hy
      exact ⟨![1, 1, 1, 1], by rw [pkgNegSupport_def]; simp, pkgCenter_eq_castExp.symm⟩
  have hnot : pkgCenter ∉ castSupport pkgPosSupport := by
    intro hm
    rw [pkgCenter_eq_castExp, mem_castSupport_castExp_iff] at hm
    exact Finset.disjoint_left.mp disjoint_pkgSupports hm (by rw [pkgNegSupport_def]; simp)
  have hint : pkgCenter ∈ intrinsicInterior ℝ (supportHull (castSupport pkgPosSupport)) :=
    pkgNegSupport_subset_intrinsicInterior (hcast_neg ▸ Finset.mem_singleton_self pkgCenter)
  rw [hcast_neg]
  exact isNonseparable_of_singleton_mem_intrinsicInterior hnot hint

/-- Circuit number $\Theta = (10/9)^{9/10} \cdot 40^{1/10}$ of Example 4.8. -/
noncomputable def pkgTheta : ℝ := (10 / 9 : ℝ) ^ (9 / 10 : ℝ) * (40 : ℝ) ^ (1 / 10 : ℝ)

theorem pkgTheta_def : pkgTheta = (10 / 9 : ℝ) ^ (9 / 10 : ℝ) * (40 : ℝ) ^ (1 / 10 : ℝ) := by rfl

theorem pkgTheta_pos : 0 < pkgTheta := by
  rw [pkgTheta_def]; positivity

theorem circuitNumber_pkgVertices :
    circuitNumber pkgVertices pkgCenter ![1, 1, 1, 1, 1] = pkgTheta := by
  rw [circuitNumber_def, barycentricCoords_pkgVertices, pkgTheta_def, Fin.prod_univ_five,
    pkgBaryWeights_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  norm_num
  rw [mul_assoc, mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  norm_num

/-- Perturbed coefficient $d = (10/9)^{9/10} \cdot 40^{1/10} + 10^{-7}$ of Example 4.8. -/
noncomputable def pkgD : ℝ := pkgTheta + (10 : ℝ) ^ (-7 : ℤ)

theorem pkgD_def : pkgD = pkgTheta + (10 : ℝ) ^ (-7 : ℤ) := by rfl

theorem pkgD_pos : 0 < pkgD := by
  rw [pkgD_def]
  have h1 := pkgTheta_pos
  have h2 : (0 : ℝ) < (10 : ℝ) ^ (-7 : ℤ) := by norm_num
  linarith

/-- Nonsigned coefficient vector $(1, 1, 1, 1, 1, d)$ on `pkgPosSupport ∪ pkgNegSupport`. -/
def pkgCoeff (d : ℝ) : ↑(pkgPosSupport ∪ pkgNegSupport) → ℝ :=
  fun a ↦ if a.1 = ![1, 1, 1, 1] then d else 1

theorem pkgCoeff_def (d : ℝ) :
    pkgCoeff d = fun a : ↑(pkgPosSupport ∪ pkgNegSupport) ↦
      if a.1 = ![1, 1, 1, 1] then d else 1 := by rfl

theorem pkgCoeff_mem_posCoeffOrthant {d : ℝ} (hd : 0 < d) :
    pkgCoeff d ∈ posCoeffOrthant ↑(pkgPosSupport ∪ pkgNegSupport) := by
  rw [mem_posCoeffOrthant_iff]
  intro a
  dsimp only [pkgCoeff]
  split_ifs
  · exact hd
  · exact zero_lt_one

/-- Benchmark Laurent polynomial $1 + x_1^{40} + x_2^{40} + x_3^{40} + x_4^{40} - d x_1 x_2 x_3 x_4$
of Example 4.8 (`main.tex:2171`). -/
noncomputable def pkgLaurent (d : ℝ) : LaurentPoly 4 ℝ :=
  laurentOfNonsigned pkgPosSupport pkgNegSupport (pkgCoeff d)

theorem pkgLaurent_def (d : ℝ) :
    pkgLaurent d = laurentOfNonsigned pkgPosSupport pkgNegSupport (pkgCoeff d) := by rfl

/-- Negative exponent $b_1 = (1, 1, 1, 1) \in \mathcal{A}_-$ for Example 4.8. -/
def pkgNegPoint : ↥pkgNegSupport := ⟨![1, 1, 1, 1], by rw [pkgNegSupport_def]; simp⟩

/-- Barycentric weights on `pkgPosSupport` ($9/10$ at $0$, $1/40$ at each $40 e_j$) for the
starting system Eq. (4.2) in Example 4.8 (`main.tex:2175`). -/
noncomputable def pkgWeights : ↥pkgPosSupport → ℝ :=
  fun a ↦ if a.1 = ![0, 0, 0, 0] then 9 / 10 else 1 / 40

theorem pkgWeights_def : pkgWeights =
    fun a : ↥pkgPosSupport ↦ if a.1 = ![0, 0, 0, 0] then (9 / 10 : ℝ) else 1 / 40 := by rfl

theorem pkgWeights_spec :
    (∀ a : ↥pkgPosSupport, 0 < pkgWeights a) ∧
      (∑ a : ↥pkgPosSupport, pkgWeights a = 1) ∧
      (∑ a : ↥pkgPosSupport, pkgWeights a • castExp a.1 = castExp pkgNegPoint.1) := by
  refine ⟨fun a ↦ by dsimp [pkgWeights]; split_ifs <;> norm_num, ?_, ?_⟩
  · simp only [pkgWeights]
    rw [Finset.sum_coe_sort pkgPosSupport (fun a ↦ if a = ![0, 0, 0, 0] then (9 / 10 : ℝ)
      else 1 / 40), pkgPosSupport_def]
    iterate 4 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp [show (![40, 0, 0, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 40, 0, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 0, 40, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 0, 0, 40] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide]
    norm_num
  · simp only [pkgWeights]
    rw [Finset.sum_coe_sort pkgPosSupport
      (fun a ↦ (if a = ![0, 0, 0, 0] then (9 / 10 : ℝ) else 1 / 40) • castExp a),
      pkgPosSupport_def]
    iterate 4 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    ext i
    fin_cases i <;> simp [pkgNegPoint, castExp_def,
      show (![40, 0, 0, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 40, 0, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 0, 40, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 0, 0, 40] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide]

/-- Exact critical parameter $t_* = \Theta / d$ of Example 4.8. -/
noncomputable def pkgTStar : ℝ := pkgTheta / pkgD

theorem pkgTStar_def : pkgTStar = pkgTheta / pkgD := by rfl

/-- Exact positive critical point
$x_* = ((1/36)^{1/40}, \dots, (1/36)^{1/40}) \in \mathbb{R}^4_{>0}$ at $t = t_*$ in Example 4.8. -/
noncomputable def pkgCritX : Fin 4 → ℝ := fun _ ↦ (1 / 36 : ℝ) ^ (1 / 40 : ℝ)

theorem pkgCritX_def : pkgCritX = fun _ ↦ (1 / 36 : ℝ) ^ (1 / 40 : ℝ) := by rfl

theorem pkgCritX_mem_posOrthant : pkgCritX ∈ Signomial.posOrthant 4 := by
  rw [Signomial.mem_posOrthant_iff, pkgCritX_def]
  intro _
  positivity

theorem pkgTheta_bounds : (1589 / 1000 : ℝ) < pkgTheta ∧ pkgTheta < 1590 / 1000 := by
  have h10 : pkgTheta ^ (10 : ℝ) = (10 / 9 : ℝ) ^ 9 * 40 := by
    rw [pkgTheta_def, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      show (9 / 10 : ℝ) * 10 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one]
  have hlo10 : (1589 / 1000 : ℝ) ^ (10 : ℝ) < pkgTheta ^ (10 : ℝ) := by
    rw [h10, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hhi10 : pkgTheta ^ (10 : ℝ) < (1590 / 1000 : ℝ) ^ (10 : ℝ) := by
    rw [h10, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  constructor
  · by_contra hle
    push Not at hle
    have h1 := Real.rpow_le_rpow pkgTheta_pos.le hle (by norm_num : (0 : ℝ) ≤ 10)
    linarith
  · by_contra hge
    push Not at hge
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1590 / 1000) hge
      (by norm_num : (0 : ℝ) ≤ 10)
    linarith

theorem pkgTStar_bounds :
    (999999937 / 1000000000 : ℝ) < pkgTStar ∧ pkgTStar < 999999938 / 1000000000 ∧ pkgTStar < 1 := by
  obtain ⟨_, _⟩ := pkgTheta_bounds
  have hD : pkgD = pkgTheta + 1 / 10000000 := by rw [pkgD_def]; norm_num
  have h1 : (999999937 / 1000000000 : ℝ) < pkgTStar := by
    rw [pkgTStar_def, hD, lt_div_iff₀ (by linarith [pkgTheta_pos])]
    linarith
  have h2 : pkgTStar < 999999938 / 1000000000 := by
    rw [pkgTStar_def, hD, div_lt_iff₀ (by linarith [pkgTheta_pos])]
    linarith
  exact ⟨h1, h2, by linarith⟩

end Example48Setup

end Papers.arxiv_2512_07373
