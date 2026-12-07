module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guowei Dai, Yingxin Sun, "Complete spectrum
   of the Robin eigenvalue problem on the ball", arXiv:2510.26331,
   https://arxiv.org/abs/2510.26331. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_26331.BallRobinEigenfunctions
public import Papers.arxiv_2510_26331.BesselRobinRoots
public import Papers.arxiv_2510_26331.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ball Robin Eigenvalue Array and Unified Mode Definitions

This module defines the ball Robin eigenvalue predicate `IsBallRobinEigenvalue`, the complete
two-parameter eigenvalue array `ballRobinEigenvalue N α l m` ($\mu_{l, m}$ for $l \ge 0$,
$m \ge 1$), and the unified Cartesian eigenfunction generator `ballRobinMode N α l m P` from
Theorem 1.1(a)–(b) of Guowei Dai and Yingxin Sun, *"Complete spectrum of the Robin eigenvalue
problem on the ball"* (`arXiv:2510.26331v3`), and verifies that every mode yields a genuine
classical Robin eigenpair `IsBallRobinEigenpair N α (ballRobinEigenvalue N α l m)`.
-/

public section

namespace Papers.arxiv_2510_26331

open Real

/-- A scalar $\mu \in \mathbb{R}$ is a classical Robin eigenvalue on the unit ball
$B \subset \mathbb{R}^N$ with parameter $\alpha$ if it admits a classical Robin eigenfunction
(`Robin_spectral.tex`, eq. (1.3), lines 187–194, 224–225). -/
def IsBallRobinEigenvalue (N : ℕ) (α μ : ℝ) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin N) → ℝ, IsBallRobinEigenpair N α μ u

theorem isBallRobinEigenvalue_iff (N : ℕ) (α μ : ℝ) :
    IsBallRobinEigenvalue N α μ ↔
      ∃ u : EuclideanSpace ℝ (Fin N) → ℝ, IsBallRobinEigenpair N α μ u := by
  rfl

/-- The $(l, m)$-th Robin eigenvalue $\mu_{l, m}$ on the $N$-dimensional unit ball with parameter
$\alpha \in \mathbb{R}$ ($l \ge 0$, $m \ge 1$; `Robin_spectral.tex`, Theorem 1.1(a), line 227):
- $k_{\nu+l, m}^2$ when $\alpha > -l$ or $m \ge 2$,
- $0$ when $\alpha = -l$ and $m = 1$,
- $-\widehat{k}_{\nu+l, 1}^2$ when $\alpha < -l$ and $m = 1$. -/
noncomputable def ballRobinEigenvalue (N : ℕ) (α : ℝ) (l m : ℕ) : ℝ :=
  if -(l : ℝ) < α ∨ 2 ≤ m then
    (robinRootPos (ballNu N) l α m) ^ 2
  else if α = -(l : ℝ) then
    0
  else
    -(robinRootNeg (ballNu N) l α) ^ 2

theorem ballRobinEigenvalue_def (N : ℕ) (α : ℝ) (l m : ℕ) :
    ballRobinEigenvalue N α l m =
      if -(l : ℝ) < α ∨ 2 ≤ m then
        (robinRootPos (ballNu N) l α m) ^ 2
      else if α = -(l : ℝ) then
        0
      else
        -(robinRootNeg (ballNu N) l α) ^ 2 := by
  rfl

theorem ballRobinEigenvalue_of_gt (N : ℕ) {α : ℝ} {l : ℕ} (hα : -(l : ℝ) < α) (m : ℕ) :
    ballRobinEigenvalue N α l m = (robinRootPos (ballNu N) l α m) ^ 2 := by
  simp [ballRobinEigenvalue, hα]

theorem ballRobinEigenvalue_of_two_le (N : ℕ) (α : ℝ) (l : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ballRobinEigenvalue N α l m = (robinRootPos (ballNu N) l α m) ^ 2 := by
  simp [ballRobinEigenvalue, hm]

theorem ballRobinEigenvalue_one_of_eq (N : ℕ) {α : ℝ} {l : ℕ} (hα : α = -(l : ℝ)) :
    ballRobinEigenvalue N α l 1 = 0 := by
  simp [ballRobinEigenvalue, hα]

theorem ballRobinEigenvalue_one_of_lt (N : ℕ) {α : ℝ} {l : ℕ} (hα : α < -(l : ℝ)) :
    ballRobinEigenvalue N α l 1 = -(robinRootNeg (ballNu N) l α) ^ 2 := by
  have h1 : ¬ (-(l : ℝ) < α) := not_lt.mpr (le_of_lt hα)
  have h2 : α ≠ -(l : ℝ) := ne_of_lt hα
  simp [ballRobinEigenvalue, h1, h2]

theorem ballRobinEigenvalue_pos_of_gt {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {l : ℕ}
    (hα : -(l : ℝ) < α) {m : ℕ} (hm : 1 ≤ m) :
    0 < ballRobinEigenvalue N α l m := by
  rw [ballRobinEigenvalue_of_gt N hα m]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact sq_pos_of_pos (robinRootPos_one_pos (ballNu_nonneg hN) l hα)
  · exact sq_pos_of_pos (robinRootPos_pos_of_two_le (ballNu_nonneg hN) l α hm2)

theorem ballRobinEigenvalue_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m : ℕ}
    (hm : 2 ≤ m) :
    0 < ballRobinEigenvalue N α l m := by
  rw [ballRobinEigenvalue_of_two_le N α l hm]
  exact sq_pos_of_pos (robinRootPos_pos_of_two_le (ballNu_nonneg hN) l α hm)

theorem ballRobinEigenvalue_one_neg_of_lt {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {l : ℕ}
    (hα : α < -(l : ℝ)) :
    ballRobinEigenvalue N α l 1 < 0 := by
  rw [ballRobinEigenvalue_one_of_lt N hα]
  exact neg_lt_zero.mpr (sq_pos_of_pos (robinRootNeg_pos (ballNu_nonneg hN) l hα))

theorem ballRobinEigenvalue_nonneg_of_le {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {l : ℕ}
    (hα : -(l : ℝ) ≤ α) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ ballRobinEigenvalue N α l m := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [ballRobinEigenvalue_one_of_eq N rfl]
    · exact le_of_lt (ballRobinEigenvalue_pos_of_two_le hN _ l hm2)
  · exact le_of_lt (ballRobinEigenvalue_pos_of_gt hN hlt hm)

/-- Unified Cartesian Robin eigenfunction generator associated with the $(l, m)$-th eigenvalue
$\mu_{l, m}$ and a degree-$l$ harmonic polynomial $P \in \mathcal{H}_l(\mathbb{R}^N)$
(`Robin_spectral.tex`, Theorem 1.1(b), lines 229–235). -/
noncomputable def ballRobinMode (N : ℕ) (α : ℝ) (l m : ℕ)
    (P : MvPolynomial (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if -(l : ℝ) < α ∨ 2 ≤ m then
    ballCartesianPosMode N l (robinRootPos (ballNu N) l α m) P x
  else if α = -(l : ℝ) then
    ballCartesianZeroMode N P x
  else
    ballCartesianNegMode N l (robinRootNeg (ballNu N) l α) P x

theorem ballRobinMode_def (N : ℕ) (α : ℝ) (l m : ℕ)
    (P : MvPolynomial (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ballRobinMode N α l m P x =
      if -(l : ℝ) < α ∨ 2 ≤ m then
        ballCartesianPosMode N l (robinRootPos (ballNu N) l α m) P x
      else if α = -(l : ℝ) then
        ballCartesianZeroMode N P x
      else
        ballCartesianNegMode N l (robinRootNeg (ballNu N) l α) P x := by
  rfl

theorem ballRobinMode_of_gt_or_two_le (N : ℕ) {α : ℝ} {l m : ℕ}
    (h : -(l : ℝ) < α ∨ 2 ≤ m) (P : MvPolynomial (Fin N) ℝ) :
    ballRobinMode N α l m P =
      ballCartesianPosMode N l (robinRootPos (ballNu N) l α m) P := by
  funext x
  simp [ballRobinMode, h]

theorem ballRobinMode_one_of_eq (N : ℕ) {α : ℝ} {l : ℕ} (hα : α = -(l : ℝ))
    (P : MvPolynomial (Fin N) ℝ) :
    ballRobinMode N α l 1 P = ballCartesianZeroMode N P := by
  funext x
  simp [ballRobinMode, hα]

theorem ballRobinMode_one_of_lt (N : ℕ) {α : ℝ} {l : ℕ} (hα : α < -(l : ℝ))
    (P : MvPolynomial (Fin N) ℝ) :
    ballRobinMode N α l 1 P =
      ballCartesianNegMode N l (robinRootNeg (ballNu N) l α) P := by
  have h1 : ¬ (-(l : ℝ) < α) := not_lt.mpr (le_of_lt hα)
  have h2 : α ≠ -(l : ℝ) := ne_of_lt hα
  funext x
  simp [ballRobinMode, h1, h2]

/-- Every nonzero harmonic polynomial $P \in \mathcal{H}_l(\mathbb{R}^N)$ ($N \ge 2$) yields a
genuine classical Robin eigenfunction `ballRobinMode N α l m P` with eigenvalue
`ballRobinEigenvalue N α l m` for every $m \ge 1$ and $\alpha \in \mathbb{R}$
(`Robin_spectral.tex`, Theorem 1.1(a)–(b)). -/
theorem isBallRobinEigenpair_ballRobinMode {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {P : MvPolynomial (Fin N) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) (hP_ne : P ≠ 0) :
    IsBallRobinEigenpair N α (ballRobinEigenvalue N α l m) (ballRobinMode N α l m P) := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  by_cases hgt : -(l : ℝ) < α ∨ 2 ≤ m
  · rw [ballRobinMode_of_gt_or_two_le N hgt P]
    rcases hgt with hα | hm2
    · rw [ballRobinEigenvalue_of_gt N hα m]
      rcases eq_or_lt_of_le hm with rfl | hm2
      · exact isBallRobinEigenpair_ballCartesianPosMode hN l α
          (robinRootPos_one_pos hν l hα)
          (robinBesselResidual_robinRootPos_one hν l hα) hP hP_ne
      · exact isBallRobinEigenpair_ballCartesianPosMode hN l α
          (robinRootPos_pos_of_two_le hν l α hm2)
          (robinBesselResidual_robinRootPos_of_two_le hν l α hm2) hP hP_ne
    · rw [ballRobinEigenvalue_of_two_le N α l hm2]
      exact isBallRobinEigenpair_ballCartesianPosMode hN l α
        (robinRootPos_pos_of_two_le hν l α hm2)
        (robinBesselResidual_robinRootPos_of_two_le hν l α hm2) hP hP_ne
  · push Not at hgt
    have hm1 : m = 1 := by omega
    subst hm1
    rcases eq_or_lt_of_le hgt.1 with hα_eq | hα_lt
    · rw [ballRobinEigenvalue_one_of_eq N hα_eq, ballRobinMode_one_of_eq N hα_eq P]
      exact isBallRobinEigenpair_ballCartesianZeroMode hN l hα_eq hP hP_ne
    · rw [ballRobinEigenvalue_one_of_lt N hα_lt, ballRobinMode_one_of_lt N hα_lt P]
      exact isBallRobinEigenpair_ballCartesianNegMode hN l α
        (robinRootNeg_pos hν l hα_lt)
        (robinModifiedBesselResidual_robinRootNeg hν l hα_lt) hP hP_ne

/-- For every dimension $N \ge 2$ and every angular degree $l \in \mathbb{N}$, the space of
degree-$l$ harmonic polynomials $\mathcal{H}_l(\mathbb{R}^N)$ has positive dimension. -/
theorem finrank_harmonicSubmodule_pos {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin N) ℝ l) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  match l with
  | 0 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1), Fintype.card_fin,
      Nat.multichoose_zero_right]
    exact Nat.zero_lt_one
  | 1 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin,
      Nat.multichoose_one_right]
    omega
  | e + 2 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have hlt : N.multichoose e < N.multichoose (e + 2) := by
      have h1 : ∀ k : ℕ, N.multichoose k < N.multichoose (k + 1) := by
        intro k
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
        change (N' + 1 + 1).multichoose k < (N' + 1 + 1).multichoose (k + 1)
        rw [Nat.multichoose_succ_succ]
        have hpos : 0 < (N' + 1).multichoose (k + 1) := by
          rw [Nat.multichoose_eq]
          exact Nat.choose_pos (by omega)
        omega
      exact lt_trans (h1 e) (h1 (e + 1))
    omega

/-- Existence of a nonzero degree-$l$ harmonic polynomial in dimension $N \ge 2$. -/
theorem exists_nonzero_harmonicSubmodule {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l, P ≠ 0 := by
  have hnt : Nontrivial (MvPolynomial.harmonicSubmodule (Fin N) ℝ l) :=
    Module.nontrivial_of_finrank_pos (finrank_harmonicSubmodule_pos hN l)
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : MvPolynomial.harmonicSubmodule (Fin N) ℝ l)
  refine ⟨P, hP, ?_⟩
  intro h0
  exact hne (Subtype.ext h0)

/-- Every entry `ballRobinEigenvalue N α l m` ($N \ge 2$, $m \ge 1$) is a genuine classical Robin
eigenvalue on the unit ball $B \subset \mathbb{R}^N$ (`Robin_spectral.tex`, Theorem 1.1(a)). -/
theorem isBallRobinEigenvalue_ballRobinEigenvalue {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    IsBallRobinEigenvalue N α (ballRobinEigenvalue N α l m) := by
  obtain ⟨P, hP, hP_ne⟩ := exists_nonzero_harmonicSubmodule hN l
  exact ⟨ballRobinMode N α l m P, isBallRobinEigenpair_ballRobinMode hN α l hm hP hP_ne⟩

end Papers.arxiv_2510_26331
