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

public import Papers.arxiv_2512_07373.ComputationalExamplesBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Single-Path Homotopy Examples and Circuit Certification (Section 4.2–4.3)

Formalization of Example 4.7 (`main.tex:2145-2156`) and Example 4.8 (`main.tex:2170-2196`)
from Feliu, Ferrer, and Telek
(`arXiv:2512.07373v3`, `main.tex`), proved completely under
standard Lean axioms.

## Main declarations

- **Example 4.7**: `trackingSqCoeff`, `trackingSqNegPoint`,
  `trackingSqWeights`, `example_tracking_1path` (exact starting vector $\hat{c} =
  (1/4, 1/4, 1/4, 1/4, 1)$, explicit linear homotopy path $\gamma(s) = (1 + 3s, 1)$, limit
  $(t_*, x_*) = (4, (1, 1))$, $S = \{4\}$, and copositivity).
- **Example 4.8**: `isFullDim_pkgSupports`, `pkgLaurent_eq`,
  `example_package_homotopy_and_certification` (single-path tracking to $(t_*, x_*)$, certified
  rational interval $0.999999937 < t_* < 0.999999938$ and $t_* < 1$, explicit negative minimum,
  non-copositivity, and non-SAGE certificate).

## Source correspondence

Source: E. Feliu, J. Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Example 4.7 (`main.tex:2145-2156`): `example_tracking_1path`.
- Example 4.8 (`main.tex:2170-2196`): `isFullDim_pkgSupports`,
  `pkgLaurent_eq`, `example_package_homotopy_and_certification`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix ContDiff

namespace Papers.arxiv_2512_07373

section SharedHelpers

private lemma isFullDim_of_zero_smul_single {n : ℕ} {A : Finset (Fin n → ℝ)} {c : ℝ}
    (hc : c ≠ 0) (h0 : (0 : Fin n → ℝ) ∈ A)
    (hs : ∀ j : Fin n, (c • Pi.single j 1 : Fin n → ℝ) ∈ A) :
    IsFullDim A := by
  rw [isFullDim_iff, supportDim_eq_affineDim_coe, Convex.affineDim_def]
  have htop : vectorSpan ℝ (A : Set (Fin n → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hv : (c • Pi.single j (1 : ℝ)) -ᵥ (0 : Fin n → ℝ) ∈
        vectorSpan ℝ (A : Set (Fin n → ℝ)) :=
      vsub_mem_vectorSpan ℝ (hs j) h0
    rw [vsub_eq_sub, sub_zero] at hv
    have hsm := (vectorSpan ℝ (A : Set (Fin n → ℝ))).smul_mem (v j / c) hv
    rwa [smul_smul, div_mul_cancel₀ _ hc, ← Pi.single_smul, smul_eq_mul, mul_one] at hsm
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma viroCritMap_cons_eq_zero_iff {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} {c h : ↑(Apos ∪ Aneg) → ℝ}
    {t : ℝ} {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    viroCritMap Apos Aneg c h (Fin.cons t x) = 0 ↔
      x ∈ posSingSet (laurentToSignomial (viroLaurent Apos Aneg c h t)) := by
  rw [viroCritMap_def, viroCritMapSignomial_def, Fin.cons_zero, Fin.tail_cons,
    critSystem_eq_zero_iff hx, ← viroSignomial_def, ← laurentToSignomial_viroLaurent]

end SharedHelpers

/-! ### 1. Example 4.7: Single-path tracking on the square with barycenter -/

section Example47

/-- Unit nonsigned coefficient vector $c = (1, 1, 1, 1, 1)$ for $1 + x_1^2 + x_2^2 +
x_1^2 x_2^2 - x_1 x_2$. -/
def trackingSqCoeff : ↑(squarePosSupport ∪ squareNegSupport) → ℝ := squareCoeff ![1, 1, 1, 1, 1]

theorem trackingSqCoeff_def :
    trackingSqCoeff = squareCoeff ![1, 1, 1, 1, 1] := by rfl

/-- Negative exponent $b_1 = (1, 1) \in \mathcal{A}_-$ for Example 4.7. -/
def trackingSqNegPoint : ↥squareNegSupport :=
  ⟨![1, 1], by rw [squareNegSupport_def]; simp⟩

/-- Uniform barycentric weights $\lambda = (1/4, 1/4, 1/4, 1/4)$ realizing $(1, 1)$ inside the
square $\mathrm{conv}(\{(0,0), (2,0), (0,2), (2,2)\})$. -/
noncomputable def trackingSqWeights : ↥squarePosSupport → ℝ := fun _ ↦ (1 / 4 : ℝ)

theorem trackingSqWeights_spec :
    (∀ a : ↥squarePosSupport, 0 < trackingSqWeights a) ∧
      (∑ a : ↥squarePosSupport, trackingSqWeights a = 1) ∧
      (∑ a : ↥squarePosSupport, trackingSqWeights a • castExp a.1 =
        castExp trackingSqNegPoint.1) := by
  refine ⟨fun _ ↦ by norm_num [trackingSqWeights], ?_, ?_⟩
  · simp only [trackingSqWeights]
    rw [Finset.sum_coe_sort squarePosSupport (fun _ ↦ (1 / 4 : ℝ)), squarePosSupport_def]
    iterate 3 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num
  · simp only [trackingSqWeights]
    rw [Finset.sum_coe_sort squarePosSupport (fun a ↦ (1 / 4 : ℝ) • castExp a),
      squarePosSupport_def]
    iterate 3 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    ext i
    fin_cases i <;>
      simp [trackingSqNegPoint, castExp_def] <;> norm_num

/-- Starting coefficient vector $\hat{c} = (1/4, 1/4, 1/4, 1/4, 1)$ from Eq. (4.2) for
Example 4.7. -/
theorem laurentStartingCoeff_trackingSq_eq :
    laurentStartingCoeff squarePosSupport squareNegSupport trackingSqNegPoint trackingSqWeights =
      squareCoeff ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1] := by
  ext ⟨a, ha⟩
  simp only [Finset.mem_union, squarePosSupport_def, squareNegSupport_def, Finset.mem_insert,
    Finset.mem_singleton] at ha
  rcases ha with (rfl | rfl | rfl | rfl) | rfl
  · have hmem : (![0, 0] : Fin 2 → ℤ) ∈ squarePosSupport := by rw [squarePosSupport_def]; simp
    simpa [trackingSqWeights] using
      laurentStartingCoeff_apply_left trackingSqNegPoint trackingSqWeights ⟨![0, 0], hmem⟩
  · have hmem : (![2, 0] : Fin 2 → ℤ) ∈ squarePosSupport := by rw [squarePosSupport_def]; simp
    simpa [trackingSqWeights] using
      laurentStartingCoeff_apply_left trackingSqNegPoint trackingSqWeights ⟨![2, 0], hmem⟩
  · have hmem : (![0, 2] : Fin 2 → ℤ) ∈ squarePosSupport := by rw [squarePosSupport_def]; simp
    simpa [trackingSqWeights] using
      laurentStartingCoeff_apply_left trackingSqNegPoint trackingSqWeights ⟨![0, 2], hmem⟩
  · have hmem : (![2, 2] : Fin 2 → ℤ) ∈ squarePosSupport := by rw [squarePosSupport_def]; simp
    simpa [trackingSqWeights] using
      laurentStartingCoeff_apply_left trackingSqNegPoint trackingSqWeights ⟨![2, 2], hmem⟩
  · simpa [trackingSqNegPoint] using
      laurentStartingCoeff_apply_self disjoint_squareSupports trackingSqNegPoint trackingSqWeights

/-- Homotopy Viro Laurent polynomial $f_t(s)$ for Example 4.7 (`main.tex:2151-2153`). -/
theorem laurentParamHomotopySignomial_trackingSq (s t : ℝ) :
    laurentParamHomotopySignomial squarePosSupport squareNegSupport trackingSqCoeff
        (laurentStartingCoeff squarePosSupport squareNegSupport
          trackingSqNegPoint trackingSqWeights)
        (unitNegHeight squarePosSupport squareNegSupport) s t =
      squareLaurent ![1 / 4 * (1 - s) + s, 1 / 4 * (1 - s) + s,
        1 / 4 * (1 - s) + s, 1 / 4 * (1 - s) + s, t] := by
  rw [laurentParamHomotopySignomial_def, laurentStartingCoeff_trackingSq_eq,
    trackingSqCoeff_def]
  have hcoeff : homotopyCoeff (squareCoeff ![1, 1, 1, 1, 1])
      (squareCoeff ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1]) s =
      squareCoeff ![1 / 4 * (1 - s) + s, 1 / 4 * (1 - s) + s,
        1 / 4 * (1 - s) + s, 1 / 4 * (1 - s) + s, 1] := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_union, squarePosSupport_def, squareNegSupport_def, Finset.mem_insert,
      Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl | rfl | rfl) | rfl <;>
      simp [homotopyCoeff_apply, squareCoeff_def] <;> ring
  rw [hcoeff, viroLaurent_squareCoeff]
  simp [Matrix.cons_val_four]

/-- **Example 4.7** (`main.tex:2145-2156`): for
$f = 1 + x_1^2 + x_2^2 + x_1^2 x_2^2 - x_1 x_2$, the starting vector
$\hat{c} = (1/4, 1/4, 1/4, 1/4, 1)$ satisfies $\mathbbm{1} \in \mathrm{Sing}_{>0}(\hat{f})$, the
unique smooth homotopy path along Eq. (4.3) is $\gamma(s) = (1 + 3s, \mathbbm{1})$ on $[0, 1]$,
which terminates at $(t_*, x_*) = (4, \mathbbm{1})$, giving $S = \{4\}$ and copositivity of $f$,
proved under standard Lean axioms. -/
theorem example_tracking_1path :
    let c := trackingSqCoeff
    let b₁ := trackingSqNegPoint
    let lam := trackingSqWeights
    let c_hat := laurentStartingCoeff squarePosSupport squareNegSupport b₁ lam
    let h := unitNegHeight squarePosSupport squareNegSupport
    c_hat = squareCoeff ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1] ∧
    (1 : Fin 2 → ℝ) ∈ posSingSet
      (laurentToSignomial (laurentOfNonsigned squarePosSupport squareNegSupport c_hat)) ∧
    (∀ s t : ℝ, laurentParamHomotopySignomial squarePosSupport squareNegSupport c c_hat h s t =
      squareLaurent ![1 / 4 * (1 - s) + s, 1 / 4 * (1 - s) + s,
        1 / 4 * (1 - s) + s, 1 / 4 * (1 - s) + s, t]) ∧
    ∃ γ : ℝ → ℝ × (Fin 2 → ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s).1 ∧ (γ s).2 ∈ Signomial.posOrthant 2 ∧
        laurentParamHomotopy squarePosSupport squareNegSupport c c_hat h s
          (Fin.cons (γ s).1 (γ s).2) = 0 ∧
        (∀ y : ℝ × (Fin 2 → ℝ), 0 < y.1 → y.2 ∈ Signomial.posOrthant 2 →
          laurentParamHomotopy squarePosSupport squareNegSupport c c_hat h s
            (Fin.cons y.1 y.2) = 0 → y = γ s) ∧
        (jacobianMatrix (fun tx ↦ laurentParamHomotopy squarePosSupport squareNegSupport c c_hat
          h s tx) (Fin.cons (γ s).1 (γ s).2)).det ≠ 0) ∧
      γ 0 = (1, 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = (1 + 3 * s, 1)) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ ↦ (Fin.cons (γ s).1 (γ s).2 : Fin 3 → ℝ)) (Set.Icc (0 : ℝ) 1) ∧
      Tendsto γ (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (4, 1)) ∧
      γ 1 = (4, 1) ∧
      laurentInteriorCritParamSet squarePosSupport squareNegSupport c h = {4} ∧
      IsCopositive (squareSignomial ![1, 1, 1, 1, 1]) := by
  intro c b₁ lam c_hat h
  have hfull : IsFullDim (castSupport (squarePosSupport ∪ squareNegSupport)) := by
    refine isFullDim_of_zero_smul_single (c := (2 : ℝ)) two_ne_zero ?_ fun j ↦ ?_
    · rw [show (0 : Fin 2 → ℝ) = castExp ![0, 0] by ext k; fin_cases k <;> simp]
      exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
        (by rw [squarePosSupport_def]; simp))
    · fin_cases j <;> dsimp
      · rw [show (2 : ℝ) • Pi.single (0 : Fin 2) 1 = castExp ![2, 0] by
            ext k; fin_cases k <;> simp]
        exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
          (by rw [squarePosSupport_def]; simp))
      · rw [show (2 : ℝ) • Pi.single (1 : Fin 2) 1 = castExp ![0, 2] by
            ext k; fin_cases k <;> simp]
        exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
          (by rw [squarePosSupport_def]; simp))
  have hc_orth : c ∈ posCoeffOrthant ↑(squarePosSupport ∪ squareNegSupport) := by
    dsimp [c]
    rw [trackingSqCoeff_def]
    exact squareCoeff_mem_posCoeffOrthant fun i ↦ by fin_cases i <;> exact zero_lt_one
  obtain ⟨hlam_pos, hlam_sum, hlam_comb⟩ := trackingSqWeights_spec
  obtain ⟨γ, hpath, h0, hcd, htend, hS⟩ := thm_tracking_1_path_of_weights
    disjoint_squareSupports hfull ⟨![1, 1], by rw [squareNegSupport_def]; simp⟩
    isNonseparable_squareSupports
    (squareNegSupport_subset_interior_supportHull.trans interior_subset_intrinsicInterior)
    b₁ hlam_pos hlam_sum hlam_comb hc_orth
    (isLiftingHeight_unitNegHeight squarePosSupport squareNegSupport)
  have hγ_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = (1 + 3 * s, 1) := by
    intro s hs
    have hcrit : laurentParamHomotopy squarePosSupport squareNegSupport c c_hat h s
        (Fin.cons (1 + 3 * s) 1) = 0 := by
      rw [laurentParamHomotopy_def,
        viroCritMap_cons_eq_zero_iff (Signomial.one_mem_posOrthant 2),
        ← laurentParamHomotopySignomial_def, laurentParamHomotopySignomial_trackingSq,
        laurentToSignomial_squareLaurent]
      refine mem_posSingSet_iff.mpr ⟨Signomial.one_mem_posOrthant 2, ?_, fun i ↦ ?_⟩
      · simp only [evalSignomial_squareSignomial, Matrix.cons_val, Pi.one_apply]
        ring
      · fin_cases i <;> dsimp
        · rw [toricGrad_squareSignomial_zero]; simp; ring
        · rw [toricGrad_squareSignomial_one]; simp; ring
    exact ((hpath s hs).2.2.2.1 (1 + 3 * s, 1) (by linarith [hs.1])
      (Signomial.one_mem_posOrthant 2) hcrit).symm
  have hγ1 : γ 1 = (4, 1) := by
    have h1 := hγ_eq 1 ⟨zero_le_one, le_rfl⟩
    norm_num at h1
    exact h1
  have hsing_chat : (1 : Fin 2 → ℝ) ∈ posSingSet
      (laurentToSignomial (laurentOfNonsigned squarePosSupport squareNegSupport c_hat)) := by
    dsimp [c_hat]
    rw [laurentStartingCoeff_trackingSq_eq, laurentOfNonsigned_squareCoeff,
      laurentToSignomial_squareLaurent]
    refine mem_posSingSet_iff.mpr ⟨Signomial.one_mem_posOrthant 2, ?_, fun i ↦ ?_⟩
    · simp only [evalSignomial_squareSignomial, Matrix.cons_val, Pi.one_apply]
      norm_num
    · fin_cases i <;> dsimp
      · rw [toricGrad_squareSignomial_zero]; simp; norm_num
      · rw [toricGrad_squareSignomial_one]; simp; norm_num
  have hS4 : laurentInteriorCritParamSet squarePosSupport squareNegSupport c h = {4} := by
    rw [hS, hγ1]
  have hcop : IsCopositive (squareSignomial ![1, 1, 1, 1, 1]) :=
    (example_elimination_square_end (c := ![1, 1, 1, 1, 1])
      fun i ↦ by fin_cases i <;> norm_num).2.mpr (by norm_num)
  exact ⟨laurentStartingCoeff_trackingSq_eq, hsing_chat,
    fun s t ↦ laurentParamHomotopySignomial_trackingSq s t,
    ⟨γ, hpath, h0, hγ_eq, hcd, hγ1 ▸ htend, hγ1, hS4, hcop⟩⟩

end Example47

/-! ### 2. Example 4.8: Benchmark homotopy certification and non-SAGE certificate -/

section Example48

theorem isFullDim_pkgSupports :
    IsFullDim (castSupport (pkgPosSupport ∪ pkgNegSupport)) := by
  refine isFullDim_of_zero_smul_single (c := (40 : ℝ)) (by norm_num) ?_ fun j ↦ ?_
  · rw [show (0 : Fin 4 → ℝ) = castExp ![0, 0, 0, 0] by ext k; fin_cases k <;> simp]
    exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
      (by rw [pkgPosSupport_def]; simp))
  · fin_cases j <;> dsimp
    · rw [show (40 : ℝ) • Pi.single (0 : Fin 4) 1 = castExp ![40, 0, 0, 0] by
          ext k; fin_cases k <;> simp]
      exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
        (by rw [pkgPosSupport_def]; simp))
    · rw [show (40 : ℝ) • Pi.single (1 : Fin 4) 1 = castExp ![0, 40, 0, 0] by
          ext k; fin_cases k <;> simp]
      exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
        (by rw [pkgPosSupport_def]; simp))
    · rw [show (40 : ℝ) • Pi.single (2 : Fin 4) 1 = castExp ![0, 0, 40, 0] by
          ext k; fin_cases k <;> simp]
      exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
        (by rw [pkgPosSupport_def]; simp))
    · rw [show (40 : ℝ) • Pi.single (3 : Fin 4) 1 = castExp ![0, 0, 0, 40] by
          ext k; fin_cases k <;> simp]
      exact mem_castSupport_castExp_iff.mpr (Finset.mem_union_left _
        (by rw [pkgPosSupport_def]; simp))

private lemma laurentOfNonsigned_pkg_eq (c : ↑(pkgPosSupport ∪ pkgNegSupport) → ℝ) :
    laurentOfNonsigned pkgPosSupport pkgNegSupport c =
      AddMonoidAlgebra.single ![0, 0, 0, 0]
          (c ⟨![0, 0, 0, 0], Finset.mem_union_left _ (by rw [pkgPosSupport_def]; simp)⟩) +
        AddMonoidAlgebra.single ![40, 0, 0, 0]
          (c ⟨![40, 0, 0, 0], Finset.mem_union_left _ (by rw [pkgPosSupport_def]; simp)⟩) +
        AddMonoidAlgebra.single ![0, 40, 0, 0]
          (c ⟨![0, 40, 0, 0], Finset.mem_union_left _ (by rw [pkgPosSupport_def]; simp)⟩) +
        AddMonoidAlgebra.single ![0, 0, 40, 0]
          (c ⟨![0, 0, 40, 0], Finset.mem_union_left _ (by rw [pkgPosSupport_def]; simp)⟩) +
        AddMonoidAlgebra.single ![0, 0, 0, 40]
          (c ⟨![0, 0, 0, 40], Finset.mem_union_left _ (by rw [pkgPosSupport_def]; simp)⟩) -
        AddMonoidAlgebra.single ![1, 1, 1, 1]
          (c ⟨![1, 1, 1, 1], Finset.mem_union_right _ (by rw [pkgNegSupport_def]; simp)⟩) := by
  let g : (Fin 4 → ℤ) → LaurentPoly 4 ℝ := fun a ↦
    if ha : a ∈ pkgPosSupport ∪ pkgNegSupport then
      AddMonoidAlgebra.single a ((if a ∈ pkgPosSupport then (1 : ℝ) else -1) * c ⟨a, ha⟩)
    else 0
  have hsum : laurentOfNonsigned pkgPosSupport pkgNegSupport c =
      ∑ a ∈ pkgPosSupport ∪ pkgNegSupport, g a := by
    rw [laurentOfNonsigned_def,
      ← Finset.sum_coe_sort (pkgPosSupport ∪ pkgNegSupport) g]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [g]
    split_ifs <;> simp_all [a.2]
  have hsum2 : ∑ a ∈ pkgPosSupport ∪ pkgNegSupport, g a =
      (∑ a ∈ pkgPosSupport, g a) + ∑ a ∈ pkgNegSupport, g a :=
    Finset.sum_union disjoint_pkgSupports
  have hsum_pos : ∑ a ∈ pkgPosSupport, g a =
      g ![0, 0, 0, 0] + g ![40, 0, 0, 0] + g ![0, 40, 0, 0] + g ![0, 0, 40, 0] +
        g ![0, 0, 0, 40] := by
    rw [pkgPosSupport_def]
    iterate 4 rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    abel
  have hsum_neg : ∑ a ∈ pkgNegSupport, g a = g ![1, 1, 1, 1] := by
    rw [pkgNegSupport_def, Finset.sum_singleton]
  rw [hsum, hsum2, hsum_pos, hsum_neg]
  have hmem (a : Fin 4 → ℤ) (hpos : a ∈ pkgPosSupport) :
      g a = AddMonoidAlgebra.single a (c ⟨a, Finset.mem_union_left _ hpos⟩) := by
    have hu : a ∈ pkgPosSupport ∪ pkgNegSupport := Finset.mem_union_left _ hpos
    dsimp [g]
    simp only [hu, ↓reduceDIte, hpos, ↓reduceIte, one_mul]
  have hmem_neg :
      g ![1, 1, 1, 1] = -AddMonoidAlgebra.single ![1, 1, 1, 1]
        (c ⟨![1, 1, 1, 1], Finset.mem_union_right _ (by rw [pkgNegSupport_def]; simp)⟩) := by
    have hneg : (![1, 1, 1, 1] : Fin 4 → ℤ) ∈ pkgNegSupport := by rw [pkgNegSupport_def]; simp
    have hnot : (![1, 1, 1, 1] : Fin 4 → ℤ) ∉ pkgPosSupport :=
      Finset.disjoint_right.mp disjoint_pkgSupports hneg
    have hu : (![1, 1, 1, 1] : Fin 4 → ℤ) ∈ pkgPosSupport ∪ pkgNegSupport :=
      Finset.mem_union_right _ hneg
    dsimp [g]
    simp only [hu, ↓reduceDIte, hnot, ↓reduceIte, neg_one_mul, AddMonoidAlgebra.single_neg]
  rw [hmem ![0, 0, 0, 0] (by rw [pkgPosSupport_def]; simp),
    hmem ![40, 0, 0, 0] (by rw [pkgPosSupport_def]; simp),
    hmem ![0, 40, 0, 0] (by rw [pkgPosSupport_def]; simp),
    hmem ![0, 0, 40, 0] (by rw [pkgPosSupport_def]; simp),
    hmem ![0, 0, 0, 40] (by rw [pkgPosSupport_def]; simp), hmem_neg, ← sub_eq_add_neg]

private lemma monomialRpow_castExp4 (a : Fin 4 → ℤ) (x : Fin 4 → ℝ) :
    Signomial.monomialRpow (castExp a) x =
      x 0 ^ a 0 * x 1 ^ a 1 * x 2 ^ a 2 * x 3 ^ a 3 := by
  rw [castExp_def, monomialRpow_intCast, zpowMonomial_def, Fin.prod_univ_four]

private lemma zpow40_eq_pow40 (u : ℝ) : u ^ (40 : ℤ) = u ^ (40 : ℕ) :=
  zpow_natCast u 40

private lemma eval_single_cast4 (a₀ a₁ a₂ a₃ : ℤ) (r : ℝ) (x : Fin 4 → ℝ) :
    evalSignomial (laurentToSignomial (AddMonoidAlgebra.single ![a₀, a₁, a₂, a₃] r)) x =
      r * (x 0 ^ a₀ * x 1 ^ a₁ * x 2 ^ a₂ * x 3 ^ a₃) := by
  simp only [laurentToSignomial_single, evalSignomial_single, monomialRpow_castExp4]
  have h0 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 0 = a₀ := rfl
  have h1 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 1 = a₁ := rfl
  have h2 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 2 = a₂ := rfl
  have h3 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 3 = a₃ := rfl
  rw [h0, h1, h2, h3]

private lemma toricGrad_single_cast4 (a₀ a₁ a₂ a₃ : ℤ) (r : ℝ) (x : Fin 4 → ℝ) (j : Fin 4) :
    toricGrad (laurentToSignomial (AddMonoidAlgebra.single ![a₀, a₁, a₂, a₃] r)) x j =
      r * ((![a₀, a₁, a₂, a₃] j : ℤ) : ℝ) *
        (x 0 ^ a₀ * x 1 ^ a₁ * x 2 ^ a₂ * x 3 ^ a₃) := by
  simp only [laurentToSignomial_single, toricGrad_single, monomialRpow_castExp4, castExp_apply]
  have h0 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 0 = a₀ := rfl
  have h1 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 1 = a₁ := rfl
  have h2 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 2 = a₂ := rfl
  have h3 : (![a₀, a₁, a₂, a₃] : Fin 4 → ℤ) 3 = a₃ := rfl
  rw [h0, h1, h2, h3]

private lemma eval_pkg (a₀ a₁ a₂ a₃ a₄ b : ℝ) (x : Fin 4 → ℝ) :
    let f : RealSignomial 4 :=
      laurentToSignomial
        (AddMonoidAlgebra.single ![0, 0, 0, 0] a₀ + AddMonoidAlgebra.single ![40, 0, 0, 0] a₁ +
         AddMonoidAlgebra.single ![0, 40, 0, 0] a₂ + AddMonoidAlgebra.single ![0, 0, 40, 0] a₃ +
         AddMonoidAlgebra.single ![0, 0, 0, 40] a₄ - AddMonoidAlgebra.single ![1, 1, 1, 1] b)
    evalSignomial f x =
      a₀ + a₁ * x 0 ^ 40 + a₂ * x 1 ^ 40 + a₃ * x 2 ^ 40 + a₄ * x 3 ^ 40 -
        b * (x 0 * x 1 * x 2 * x 3) := by
  intro f
  dsimp [f]
  rw [map_sub, map_add, map_add, map_add, map_add, evalSignomial_sub, evalSignomial_add,
    evalSignomial_add, evalSignomial_add, evalSignomial_add,
    eval_single_cast4, eval_single_cast4, eval_single_cast4, eval_single_cast4,
    eval_single_cast4, eval_single_cast4]
  simp only [zpow_zero, zpow_one, zpow40_eq_pow40]
  ring

private lemma toricGrad_pkg (a₀ a₁ a₂ a₃ a₄ b : ℝ) (x : Fin 4 → ℝ) (j : Fin 4) :
    let f : RealSignomial 4 :=
      laurentToSignomial
        (AddMonoidAlgebra.single ![0, 0, 0, 0] a₀ + AddMonoidAlgebra.single ![40, 0, 0, 0] a₁ +
         AddMonoidAlgebra.single ![0, 40, 0, 0] a₂ + AddMonoidAlgebra.single ![0, 0, 40, 0] a₃ +
         AddMonoidAlgebra.single ![0, 0, 0, 40] a₄ - AddMonoidAlgebra.single ![1, 1, 1, 1] b)
    toricGrad f x j =
      (if j = 0 then 40 * a₁ * x 0 ^ 40 else if j = 1 then 40 * a₂ * x 1 ^ 40 else
        if j = 2 then 40 * a₃ * x 2 ^ 40 else 40 * a₄ * x 3 ^ 40) -
        b * (x 0 * x 1 * x 2 * x 3) := by
  intro f
  have hsub : ∀ p q : RealSignomial 4, toricGrad (p - q) x j = toricGrad p x j - toricGrad q x j :=
    fun p q ↦ by have h := toricGrad_add (p - q) q x j; rw [sub_add_cancel] at h; linarith
  have heval_j : ∀ (u₀ u₁ u₂ u₃ : ℤ) (k : Fin 4),
      ((![u₀, u₁, u₂, u₃] : Fin 4 → ℤ) k : ℝ) =
        if k = 0 then (u₀ : ℝ) else if k = 1 then (u₁ : ℝ)
        else if k = 2 then (u₂ : ℝ) else (u₃ : ℝ) := by
    intro u₀ u₁ u₂ u₃ k
    fin_cases k <;> dsimp
  dsimp [f]
  rw [map_sub, map_add, map_add, map_add, map_add, hsub, toricGrad_add, toricGrad_add,
    toricGrad_add, toricGrad_add,
    toricGrad_single_cast4, toricGrad_single_cast4, toricGrad_single_cast4,
    toricGrad_single_cast4, toricGrad_single_cast4, toricGrad_single_cast4]
  simp only [zpow_zero, zpow_one, zpow40_eq_pow40, heval_j, Int.cast_zero, Int.cast_one,
    show ((40 : ℤ) : ℝ) = 40 by norm_num]
  fin_cases j <;> (dsimp; ring)

theorem pkgLaurent_eq (d : ℝ) :
    pkgLaurent d =
      AddMonoidAlgebra.single ![0, 0, 0, 0] 1 + AddMonoidAlgebra.single ![40, 0, 0, 0] 1 +
        AddMonoidAlgebra.single ![0, 40, 0, 0] 1 + AddMonoidAlgebra.single ![0, 0, 40, 0] 1 +
        AddMonoidAlgebra.single ![0, 0, 0, 40] 1 - AddMonoidAlgebra.single ![1, 1, 1, 1] d := by
  rw [pkgLaurent_def, laurentOfNonsigned_pkg_eq]
  simp [pkgCoeff_def, show (![0, 0, 0, 0] : Fin 4 → ℤ) ≠ ![1, 1, 1, 1] by decide,
    show (![40, 0, 0, 0] : Fin 4 → ℤ) ≠ ![1, 1, 1, 1] by decide,
    show (![0, 40, 0, 0] : Fin 4 → ℤ) ≠ ![1, 1, 1, 1] by decide,
    show (![0, 0, 40, 0] : Fin 4 → ℤ) ≠ ![1, 1, 1, 1] by decide,
    show (![0, 0, 0, 40] : Fin 4 → ℤ) ≠ ![1, 1, 1, 1] by decide]

private lemma pkgCritX_pow40 (j : Fin 4) : pkgCritX j ^ (40 : ℕ) = 1 / 36 := by
  rw [pkgCritX_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma pkgCritX_prod :
    pkgCritX 0 * pkgCritX 1 * pkgCritX 2 * pkgCritX 3 = (1 / 36 : ℝ) ^ (1 / 10 : ℝ) := by
  rw [pkgCritX_def, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  norm_num

private lemma pkgTheta_mul_prod : pkgTheta * (1 / 36 : ℝ) ^ (1 / 10 : ℝ) = 10 / 9 := by
  rw [pkgTheta_def, mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num),
    show (40 : ℝ) * (1 / 36 : ℝ) = 10 / 9 by norm_num, ← Real.rpow_add (by norm_num)]
  norm_num

/-- **Example 4.8** (`main.tex:2170-2196`): for
$f = 1 + x_1^{40} + x_2^{40} + x_3^{40} + x_4^{40} - d x_1 x_2 x_3 x_4$ with $d = \Theta + 10^{-7}$,
the starting coefficient vector $\hat{c} = (9/10, 1/40, 1/40, 1/40, 1/40, 1)$
satisfies $\mathbbm{1} \in \mathrm{Sing}_{>0}(\hat{f})$, single-path homotopy tracking converges
to the unique solution $(t_*, x_*)$, $t_*$ satisfies the certified bounds
$0.999999937 < t_* < 0.999999938 < 1$, and $f$ attains strictly negative values on
$\mathbb{R}^4_{>0}$ (hence is neither copositive nor SAGE), proved under standard Lean axioms. -/
theorem example_package_homotopy_and_certification :
    let c := pkgCoeff pkgD
    let b₁ := pkgNegPoint
    let lam := pkgWeights
    let c_hat := laurentStartingCoeff pkgPosSupport pkgNegSupport b₁ lam
    let h := unitNegHeight pkgPosSupport pkgNegSupport
    IsCircuit (castSupport pkgPosSupport) (castSupport pkgNegSupport) ∧
    IsNonseparable (castSupport pkgPosSupport) (castSupport pkgNegSupport) ∧
    (1 : Fin 4 → ℝ) ∈ posSingSet
      (laurentToSignomial (laurentOfNonsigned pkgPosSupport pkgNegSupport c_hat)) ∧
    ∃ γ : ℝ → ℝ × (Fin 4 → ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (γ s).1 ∧ (γ s).2 ∈ Signomial.posOrthant 4 ∧
        laurentParamHomotopy pkgPosSupport pkgNegSupport c c_hat h s
          (Fin.cons (γ s).1 (γ s).2) = 0 ∧
        (∀ y : ℝ × (Fin 4 → ℝ), 0 < y.1 → y.2 ∈ Signomial.posOrthant 4 →
          laurentParamHomotopy pkgPosSupport pkgNegSupport c c_hat h s
            (Fin.cons y.1 y.2) = 0 → y = γ s) ∧
        (jacobianMatrix (fun tx ↦ laurentParamHomotopy pkgPosSupport pkgNegSupport c c_hat
          h s tx) (Fin.cons (γ s).1 (γ s).2)).det ≠ 0) ∧
      γ 0 = (1, 1) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ ↦ (Fin.cons (γ s).1 (γ s).2 : Fin 5 → ℝ)) (Set.Icc (0 : ℝ) 1) ∧
      Tendsto γ (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (pkgTStar, pkgCritX)) ∧
      γ 1 = (pkgTStar, pkgCritX) ∧
      laurentInteriorCritParamSet pkgPosSupport pkgNegSupport c h = {pkgTStar} ∧
      (999999937 / 1000000000 : ℝ) < pkgTStar ∧ pkgTStar < 999999938 / 1000000000 ∧
      pkgTStar < 1 ∧
      evalLaurent (pkgLaurent pkgD) pkgCritX < 0 ∧
      ¬ IsCopositive (laurentToSignomial (pkgLaurent pkgD)) ∧
      ¬ IsSAGELaurent (pkgLaurent pkgD) := by
  intro c b₁ lam c_hat h
  obtain ⟨hlam_pos, hlam_sum, hlam_comb⟩ := pkgWeights_spec
  obtain ⟨γ, hpath, h0, hcd, htend, hS⟩ := thm_tracking_1_path_of_weights
    disjoint_pkgSupports isFullDim_pkgSupports
    ⟨![1, 1, 1, 1], by rw [pkgNegSupport_def]; simp⟩
    isNonseparable_pkgSupports pkgNegSupport_subset_intrinsicInterior
    b₁ hlam_pos hlam_sum hlam_comb
    (pkgCoeff_mem_posCoeffOrthant pkgD_pos)
    (isLiftingHeight_unitNegHeight pkgPosSupport pkgNegSupport)
  have hchat_eq : laurentOfNonsigned pkgPosSupport pkgNegSupport c_hat =
      AddMonoidAlgebra.single ![0, 0, 0, 0] (9 / 10 : ℝ) +
        AddMonoidAlgebra.single ![40, 0, 0, 0] (1 / 40 : ℝ) +
        AddMonoidAlgebra.single ![0, 40, 0, 0] (1 / 40 : ℝ) +
        AddMonoidAlgebra.single ![0, 0, 40, 0] (1 / 40 : ℝ) +
        AddMonoidAlgebra.single ![0, 0, 0, 40] (1 / 40 : ℝ) -
        AddMonoidAlgebra.single ![1, 1, 1, 1] (1 : ℝ) := by
    rw [laurentOfNonsigned_pkg_eq]
    dsimp [c_hat]
    have h0' := laurentStartingCoeff_apply_left b₁ lam
      ⟨![0, 0, 0, 0], by rw [pkgPosSupport_def]; simp⟩
    have h1' := laurentStartingCoeff_apply_left b₁ lam
      ⟨![40, 0, 0, 0], by rw [pkgPosSupport_def]; simp⟩
    have h2' := laurentStartingCoeff_apply_left b₁ lam
      ⟨![0, 40, 0, 0], by rw [pkgPosSupport_def]; simp⟩
    have h3' := laurentStartingCoeff_apply_left b₁ lam
      ⟨![0, 0, 40, 0], by rw [pkgPosSupport_def]; simp⟩
    have h4' := laurentStartingCoeff_apply_left b₁ lam
      ⟨![0, 0, 0, 40], by rw [pkgPosSupport_def]; simp⟩
    have hb1_val : (b₁ : Fin 4 → ℤ) = ![1, 1, 1, 1] := by
      have hm : (b₁ : Fin 4 → ℤ) ∈ ({![1, 1, 1, 1]} : Finset (Fin 4 → ℤ)) :=
        pkgNegSupport_def ▸ b₁.2
      exact Finset.mem_singleton.mp hm
    have hb' :
        laurentStartingCoeff pkgPosSupport pkgNegSupport b₁ lam
          ⟨![1, 1, 1, 1], Finset.mem_union_right _ (by rw [pkgNegSupport_def]; simp)⟩ = 1 := by
      rw [show (⟨![1, 1, 1, 1],
          Finset.mem_union_right _ (by rw [pkgNegSupport_def]; simp)⟩ :
          ↥(pkgPosSupport ∪ pkgNegSupport)) =
          ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩ from Subtype.ext hb1_val.symm]
      exact laurentStartingCoeff_apply_self disjoint_pkgSupports b₁ lam
    rw [h0', h1', h2', h3', h4', hb']
    dsimp only [lam]
    simp_rw [pkgWeights_def]
    simp [show (![40, 0, 0, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 40, 0, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 0, 40, 0] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide,
      show (![0, 0, 0, 40] : Fin 4 → ℤ) ≠ ![0, 0, 0, 0] by decide]
  have hsing_chat : (1 : Fin 4 → ℝ) ∈ posSingSet
      (laurentToSignomial (laurentOfNonsigned pkgPosSupport pkgNegSupport c_hat)) := by
    rw [hchat_eq]
    refine mem_posSingSet_iff.mpr ⟨Signomial.one_mem_posOrthant 4, ?_, fun j ↦ ?_⟩
    · rw [eval_pkg]
      norm_num
    · rw [toricGrad_pkg]
      fin_cases j <;> norm_num
  have hviro_sol_eq :
      viroLaurent pkgPosSupport pkgNegSupport c h pkgTStar = pkgLaurent pkgTheta := by
    rw [viroLaurent_def, pkgLaurent_def, laurentOfNonsigned_pkg_eq, laurentOfNonsigned_pkg_eq]
    have ht_eq : pkgD * pkgTStar = pkgTheta := by
      rw [pkgTStar_def, mul_div_cancel₀ _ pkgD_pos.ne']
    have hv (a : Fin 4 → ℤ) (ha : a ∈ pkgPosSupport) :
        viroCoeff c h pkgTStar ⟨a, Finset.mem_union_left _ ha⟩ =
          pkgCoeff pkgTheta ⟨a, Finset.mem_union_left _ ha⟩ := by
      have ha_not : a ∉ pkgNegSupport := Finset.disjoint_left.mp disjoint_pkgSupports ha
      rw [viroCoeff_apply]
      dsimp only [c, h]
      rw [unitNegHeight_of_notMem ha_not, Real.rpow_zero, mul_one]
      simp_rw [pkgCoeff_def]
      split_ifs with h1
      · exact absurd (h1 ▸ ha) (Finset.disjoint_right.mp disjoint_pkgSupports
          (by rw [pkgNegSupport_def]; simp))
      · rfl
    have hvb :
        viroCoeff c h pkgTStar
            ⟨![1, 1, 1, 1], Finset.mem_union_right _ (by rw [pkgNegSupport_def]; simp)⟩ =
          pkgCoeff pkgTheta
            ⟨![1, 1, 1, 1], Finset.mem_union_right _ (by rw [pkgNegSupport_def]; simp)⟩ := by
      have hb : (![1, 1, 1, 1] : Fin 4 → ℤ) ∈ pkgNegSupport := by rw [pkgNegSupport_def]; simp
      rw [viroCoeff_apply]
      dsimp only [c, h]
      rw [unitNegHeight_of_mem hb, Real.rpow_one]
      simp_rw [pkgCoeff_def]
      simp [ht_eq]
    rw [hv ![0, 0, 0, 0] (by rw [pkgPosSupport_def]; simp),
      hv ![40, 0, 0, 0] (by rw [pkgPosSupport_def]; simp),
      hv ![0, 40, 0, 0] (by rw [pkgPosSupport_def]; simp),
      hv ![0, 0, 40, 0] (by rw [pkgPosSupport_def]; simp),
      hv ![0, 0, 0, 40] (by rw [pkgPosSupport_def]; simp), hvb]
  have hcrit1 : laurentParamHomotopy pkgPosSupport pkgNegSupport c c_hat h 1
      (Fin.cons pkgTStar pkgCritX) = 0 := by
    rw [laurentParamHomotopy_one, viroCritMap_cons_eq_zero_iff pkgCritX_mem_posOrthant,
      hviro_sol_eq, pkgLaurent_eq]
    refine mem_posSingSet_iff.mpr ⟨pkgCritX_mem_posOrthant, ?_, fun j ↦ ?_⟩
    · rw [eval_pkg, pkgCritX_pow40 0, pkgCritX_pow40 1,
        pkgCritX_pow40 2, pkgCritX_pow40 3, pkgCritX_prod, pkgTheta_mul_prod]
      norm_num
    · rw [toricGrad_pkg, pkgCritX_prod, pkgTheta_mul_prod]
      fin_cases j <;> dsimp
      · rw [pkgCritX_pow40 0]; norm_num
      · rw [pkgCritX_pow40 1]; norm_num
      · rw [pkgCritX_pow40 2]; norm_num
      · rw [pkgCritX_pow40 3]; norm_num
  have hγ1 : γ 1 = (pkgTStar, pkgCritX) :=
    ((hpath 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1 (pkgTStar, pkgCritX)
      (by rw [pkgTStar_def]; exact div_pos pkgTheta_pos pkgD_pos)
      pkgCritX_mem_posOrthant hcrit1).symm
  have hS_eq : laurentInteriorCritParamSet pkgPosSupport pkgNegSupport c h = {pkgTStar} := by
    rw [hS, hγ1]
  have heval_neg : evalLaurent (pkgLaurent pkgD) pkgCritX < 0 := by
    rw [← evalSignomial_laurentToSignomial, pkgLaurent_eq,
      eval_pkg, pkgCritX_pow40 0, pkgCritX_pow40 1,
      pkgCritX_pow40 2, pkgCritX_pow40 3, pkgCritX_prod, pkgD_def, add_mul, pkgTheta_mul_prod]
    have hneg_term : 0 < (10 : ℝ) ^ (-7 : ℤ) * (1 / 36 : ℝ) ^ (1 / 10 : ℝ) := by positivity
    linarith
  have hnot_cop : ¬ IsCopositive (laurentToSignomial (pkgLaurent pkgD)) := fun hcop ↦ by
    have hnn := isCopositive_iff.mp hcop pkgCritX pkgCritX_mem_posOrthant
    rw [evalSignomial_laurentToSignomial] at hnn
    linarith
  have hnot_sage : ¬ IsSAGELaurent (pkgLaurent pkgD) := fun hs ↦ hnot_cop hs.isCopositive
  obtain ⟨hb1, hb2, hb3⟩ := pkgTStar_bounds
  exact ⟨isCircuit_pkgSupports, isNonseparable_pkgSupports, hsing_chat,
    ⟨γ, hpath, h0, hcd, hγ1 ▸ htend, hγ1, hS_eq, hb1, hb2, hb3, heval_neg, hnot_cop, hnot_sage⟩⟩

end Example48

end Papers.arxiv_2512_07373
