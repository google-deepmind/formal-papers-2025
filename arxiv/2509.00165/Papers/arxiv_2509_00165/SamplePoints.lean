module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00165.Basic

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Tactic.FinCases

/-!
# Section 6: Low-Dimensional Classification and Irreducible Sample Points

Formalization of Section 6 of arXiv:2509.00165 (*Computations via `HypersurfaceRegions.jl`*):

- **Equilibrium-witness criteria**: `mem_feasibleStableStratum_of_scaled_witness`,
  `mem_feasibleStableStratum_of_unit_eq`, and `not_isImpossibleEcology_of_mem`.
- **Complete `n = 2` classification (Table 1)**: `feasibleStable_fin_two_unitDiag_iff`, witnesses
  for all 8 realizable patterns, unconditional `IsImpossibleEcology` proofs for all 8 impossible
  patterns, `nonempty_feasibleStableStratum_fin_two_iff`,
  `nonempty_feasibleStableStratum_fin_two_iff_perm` (5 symmetry classes under `Equiv.swap 0 1`),
  and `exists_mem_and_notMem_allPos2`.
- **Irreducible `n = 3` sample points (Table 2)**: exact rational formalizations and stratum
  membership proofs for all 6 irreducible three-species ecologies.
- **Irreducible `n = 4` sample point**: exact rational formalization and stratum membership proof
  via the quartic Routh–Hurwitz criterion.
-/

public section

namespace Papers.arxiv_2509_00165

open Matrix

/-! ### 1. General Witness Criteria -/

section WitnessCriteria

/-- Any point in `feasibleStableStratum σ` certifies that `σ` is not an impossible ecology. -/
theorem not_isImpossibleEcology_of_mem {n : ℕ} {σ : EcologySignPattern n}
    {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ} (h : (a, B) ∈ feasibleStableStratum σ) :
    ¬ IsImpossibleEcology σ := by
  rw [isImpossibleEcology_iff]; exact fun hemp ↦ Set.notMem_empty (a, B) (hemp ▸ h)

/-- Sufficient condition for membership in `feasibleStableStratum σ` from a positive rescaled
equilibrium `y` satisfying `B *ᵥ y = c • a` (`c > 0`) and Hurwitz stability of `s • jacobian B y`
(`s > 0`). -/
theorem mem_feasibleStableStratum_of_scaled_witness {n : ℕ} {σ : EcologySignPattern n}
    {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} {c s : ℝ}
    (hsign : HasSignPattern σ a B) (hc : 0 < c) (hs : 0 < s) (hy : IsFeasible y)
    (hBy : B.mulVec y = c • a) (hstab : (s • jacobian B y).IsHurwitzStable) :
    (a, B) ∈ feasibleStableStratum σ := by
  have hJ : (jacobian B y).IsHurwitzStable := (Matrix.isHurwitzStable_smul_iff hs _).mp hstab
  have hB : IsUnit B.det := (det_pos_of_jacobian_isHurwitzStable hy hJ).ne'.isUnit
  have hx_feas : IsFeasible (c⁻¹ • y) := fun i ↦ mul_pos (inv_pos.mpr hc) (hy i)
  have hmul : B.mulVec (c⁻¹ • y) = a := by
    rw [Matrix.mulVec_smul, hBy, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have h0 : lvVectorField a B (c⁻¹ • y) = 0 := by
    rw [lvVectorField_eq_diagonal_mulVec, hmul, sub_self, Matrix.mulVec_zero]
  have hx : steadyState a B = c⁻¹ • y :=
    (eq_steadyState_of_lvVectorField_eq_zero_of_isFeasible hB hx_feas h0).symm
  rw [mem_feasibleStableStratum_iff_steadyState]
  refine ⟨hsign, hB, hx ▸ hx_feas, ?_⟩
  have hjac : jacobian B (steadyState a B) = c⁻¹ • jacobian B y := by
    ext i j; simp [jacobian_apply, hx, mul_assoc]
  rw [hjac]
  exact (Matrix.isHurwitzStable_smul_iff (inv_pos.mpr hc) _).mpr hJ

/-- Specialization to unit equilibrium `x_* = (1, …, 1)`: if `B *ᵥ 1 = a` and `s • (-B)` is
Hurwitz stable (`s > 0`), then `(a, B) ∈ feasibleStableStratum σ`. -/
theorem mem_feasibleStableStratum_of_unit_eq {n : ℕ} {σ : EcologySignPattern n}
    {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hsign : HasSignPattern σ a B) (hs : 0 < s) (hB1 : B.mulVec (fun _ ↦ 1) = a)
    (hstab : (s • (-B)).IsHurwitzStable) :
    (a, B) ∈ feasibleStableStratum σ := by
  refine mem_feasibleStableStratum_of_scaled_witness hsign zero_lt_one hs (fun _ ↦ zero_lt_one)
    (by simpa using hB1) ?_
  have hjac : jacobian B (fun _ ↦ 1) = -B := by ext i j; simp [jacobian_apply]
  rwa [hjac]

private lemma isHurwitzStable_fin_three_of_invariants {M : Matrix (Fin 3) (Fin 3) ℝ}
    {tr m2 det : ℝ} (htr : M.trace = tr) (hm2 : M.principalMinorSum 2 = m2)
    (hdet : M.det = det) (h : tr < 0 ∧ det < 0 ∧ tr * m2 < det) : M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_minimal, htr, hm2, hdet]; exact h

private lemma isHurwitzStable_fin_four_of_invariants {M : Matrix (Fin 4) (Fin 4) ℝ}
    {tr m2 m3 det : ℝ} (htr : M.principalMinorSum 1 = tr) (hm2 : M.principalMinorSum 2 = m2)
    (hm3 : M.principalMinorSum 3 = m3) (hdet : M.principalMinorSum 4 = det)
    (h : tr < 0 ∧ m3 < 0 ∧ 0 < det ∧ m3 ^ 2 + tr ^ 2 * det < tr * m2 * m3) :
    M.IsHurwitzStable := by
  rw [routhHurwitz_criterion]
  have hc3 : M.charpoly.coeff 3 = -tr := by
    have := Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum M (k := 1) (by decide)
    simpa [htr] using this
  have hc2 : M.charpoly.coeff 2 = m2 := by
    have := Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum M (k := 2) (by decide)
    simpa [hm2] using this
  have hc1 : M.charpoly.coeff 1 = -m3 := by
    have := Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum M (k := 3) (by decide)
    simpa [hm3, show (-1 : ℝ) ^ 3 = -1 by norm_num] using this
  have hc0 : M.charpoly.coeff 0 = det := by
    have := Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum M (k := 4) (by decide)
    simpa [hdet, show (-1 : ℝ) ^ 4 = 1 by norm_num] using this
  have hc4 : M.charpoly.coeff 4 = 1 := by
    have hmon := M.charpoly_monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Matrix.charpoly_natDegree_eq_dim] at hmon
    simpa using hmon
  intro k
  rcases h with ⟨htr_neg, hm3_neg, hdet_pos, hH3⟩
  have hH2 : 0 < (-tr) * m2 - (-m3) := by nlinarith
  fin_cases k
  · simp [Polynomial.hurwitzDet_def, Polynomial.hurwitzMatrixOfDeg_apply, hc3]
    linarith
  · simp [Polynomial.hurwitzDet_def, Polynomial.hurwitzMatrixOfDeg_apply, Matrix.det_fin_two,
      hc4, hc3, hc2, hc1]
    linarith
  · simp [Polynomial.hurwitzDet_def, Polynomial.hurwitzMatrixOfDeg_apply, Matrix.det_fin_three,
      hc4, hc3, hc2, hc1, hc0]
    linarith
  · simp [Polynomial.hurwitzDet_def, Polynomial.hurwitzMatrixOfDeg_apply,
      Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove,
      hc4, hc3, hc2, hc1, hc0]
    nlinarith

end WitnessCriteria

/-! ### 2. Complete `n = 2` Classification (Section 6, Table 1) -/

section ClassificationFinTwo

/-- Explicit unit-diagonal feasibility and stability criterion for `n = 2`:
when `b₁₁ = b₂₂ = 1`, feasibility and stability hold if and only if
`a₁ - a₂ b₁₂ > 0`, `a₂ - a₁ b₂₁ > 0`, `a₁ + a₂ - a₁ b₂₁ - a₂ b₁₂ > 0`, and `1 - b₁₂ b₂₁ > 0`. -/
theorem feasibleStable_fin_two_unitDiag_iff (a : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : B 0 0 = 1) (h11 : B 1 1 = 1) :
    (IsFeasible (adjSteadyState a B) ∧ (adjJacobian a B).IsHurwitzStable) ↔
      0 < a 0 - a 1 * B 0 1 ∧
      0 < a 1 - a 0 * B 1 0 ∧
      0 < a 0 + a 1 - a 0 * B 1 0 - a 1 * B 0 1 ∧
      0 < 1 - B 0 1 * B 1 0 := by
  rw [feasibleStable_fin_two_iff, h00, h11]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Construct a `2 × 2` interaction matrix with unit diagonal `b₁₁ = b₂₂ = 1`. -/
@[expose] def mkUnitDiag2 (b01 b10 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => b01 | 1, 0 => b10 | 1, 1 => 1

/-- Construct a positive-diagonal `n = 2` sign pattern from `(σ_{a₁}, σ_{a₂}, σ_{b₁₂}, σ_{b₂₁})`. -/
@[expose] def mkUnitDiagPattern2 (sa0 sa1 sb01 sb10 : ℤˣ) : EcologySignPattern 2 where
  a | 0 => sa0 | 1 => sa1
  B | 0, 0 => 1 | 0, 1 => sb01 | 1, 0 => sb10 | 1, 1 => 1

private lemma mem_mkUnitDiagPattern2_of_witness {sa0 sa1 sb01 sb10 : ℤˣ} (a0 a1 b01 b10 : ℝ)
    (h : 0 < ((sa0 : ℤ) : ℝ) * a0 ∧ 0 < ((sa1 : ℤ) : ℝ) * a1 ∧
         0 < ((sb01 : ℤ) : ℝ) * b01 ∧ 0 < ((sb10 : ℤ) : ℝ) * b10 ∧
         0 < a0 - a1 * b01 ∧ 0 < a1 - a0 * b10 ∧ 0 < 1 - b01 * b10) :
    (fun | 0 => a0 | 1 => a1, mkUnitDiag2 b01 b10) ∈
      feasibleStableStratum (mkUnitDiagPattern2 sa0 sa1 sb01 sb10) := by
  rcases h with ⟨ha0, ha1, hb01, hb10, h1, h2, h4⟩
  rw [mem_feasibleStableStratum_iff_hurwitzStable, hasSignPattern_iff_mul_pos,
    feasibleStable_fin_two_unitDiag_iff _ _ rfl rfl]
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, h1, h2, by dsimp [mkUnitDiag2]; linarith, h4⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;>
      first | exact hb01 | exact hb10 | simp [mkUnitDiagPattern2, mkUnitDiag2]

private lemma impossible_mkUnitDiagPattern2_of_unitDiag {sa0 sa1 sb01 sb10 : ℤˣ}
    (hcontra : ∀ a0 a1 b01 b10 : ℝ,
      0 < ((sa0 : ℤ) : ℝ) * a0 → 0 < ((sa1 : ℤ) : ℝ) * a1 →
      0 < ((sb01 : ℤ) : ℝ) * b01 → 0 < ((sb10 : ℤ) : ℝ) * b10 →
      0 < a0 - a1 * b01 → 0 < a1 - a0 * b10 → 0 < 1 - b01 * b10 → False) :
    IsImpossibleEcology (mkUnitDiagPattern2 sa0 sa1 sb01 sb10) := by
  rw [isImpossibleEcology_iff]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a, B⟩ hmem
  have hdiag : ∀ i : Fin 2, (mkUnitDiagPattern2 sa0 sa1 sb01 sb10).B i i = 1 := fun i ↦ by
    fin_cases i <;> rfl
  obtain ⟨B', hB'diag, hmem'⟩ := exists_diag_one_of_mem_feasibleStableStratum hdiag hmem
  rw [mem_feasibleStableStratum_iff_hurwitzStable, hasSignPattern_iff_mul_pos,
    feasibleStable_fin_two_unitDiag_iff _ _ (hB'diag 0) (hB'diag 1)] at hmem'
  rcases hmem' with ⟨⟨ha, hB'⟩, h1, h2, _, h4⟩
  exact hcontra (a 0) (a 1) (B' 0 1) (B' 1 0) (ha 0) (ha 1) (hB' 0 1) (hB' 1 0) h1 h2 h4

private lemma impossible_2_of_a0_neg {sa1 sb01 sb10 : ℤˣ} (hs : sa1 * sb01 = 1) :
    IsImpossibleEcology (mkUnitDiagPattern2 (-1) sa1 sb01 sb10) :=
  impossible_mkUnitDiagPattern2_of_unitDiag fun a0 a1 b01 _ ha0 ha1 hb01 _ h1 _ _ ↦ by
    have hprod : 0 < ((sa1 * sb01 : ℤˣ) : ℤ) * (a1 * b01) := by
      push_cast; linear_combination mul_pos ha1 hb01
    rw [hs] at hprod; norm_num at ha0 hprod; linarith

private lemma impossible_2_of_a1_neg {sa0 sb01 sb10 : ℤˣ} (hs : sa0 * sb10 = 1) :
    IsImpossibleEcology (mkUnitDiagPattern2 sa0 (-1) sb01 sb10) :=
  impossible_mkUnitDiagPattern2_of_unitDiag fun a0 a1 _ b10 ha0 ha1 _ hb10 _ h2 _ ↦ by
    have hprod : 0 < ((sa0 * sb10 : ℤˣ) : ℤ) * (a0 * b10) := by
      push_cast; linear_combination mul_pos ha0 hb10
    rw [hs] at hprod; norm_num at ha1 hprod; linarith

/-- Realizability of `[+, +, +, +]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_pppp :
    (feasibleStableStratum (mkUnitDiagPattern2 1 1 1 1)).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness 1 1 (1 / 2) (1 / 2) (by norm_num)⟩

/-- Realizability of `[-, +, -, -]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_mpmm :
    (feasibleStableStratum (mkUnitDiagPattern2 (-1) 1 (-1) (-1))).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness (-1) 1 (-2) (-1 / 4) (by norm_num)⟩

/-- Realizability of `[+, +, -, -]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_ppmm :
    (feasibleStableStratum (mkUnitDiagPattern2 1 1 (-1) (-1))).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness 1 1 (-1 / 2) (-1 / 2) (by norm_num)⟩

/-- Realizability of `[+, +, +, -]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_pppm :
    (feasibleStableStratum (mkUnitDiagPattern2 1 1 1 (-1))).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness 1 1 (1 / 2) (-1) (by norm_num)⟩

/-- Realizability of `[+, -, -, -]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_pmmm :
    (feasibleStableStratum (mkUnitDiagPattern2 1 (-1) (-1) (-1))).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness 1 (-1) (-1 / 4) (-2) (by norm_num)⟩

/-- Realizability of `[-, +, -, +]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_mpmp :
    (feasibleStableStratum (mkUnitDiagPattern2 (-1) 1 (-1) 1)).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness (-1) 1 (-2) (1 / 2) (by norm_num)⟩

/-- Realizability of `[+, -, +, -]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_pmpm :
    (feasibleStableStratum (mkUnitDiagPattern2 1 (-1) 1 (-1))).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness 1 (-1) (1 / 2) (-2) (by norm_num)⟩

/-- Realizability of `[+, +, -, +]` for `n = 2`. -/
theorem nonempty_feasibleStableStratum_2_ppmp :
    (feasibleStableStratum (mkUnitDiagPattern2 1 1 (-1) 1)).Nonempty :=
  ⟨_, mem_mkUnitDiagPattern2_of_witness 1 1 (-1) (1 / 2) (by norm_num)⟩

/-- Impossibility of `[-, -, -, -]` (obligate mutualism) for `n = 2`. -/
theorem impossible_2_mmmm : IsImpossibleEcology (mkUnitDiagPattern2 (-1) (-1) (-1) (-1)) :=
  impossible_2_of_a0_neg (by decide)

/-- Impossibility of `[+, -, +, +]` for `n = 2`. -/
theorem impossible_2_pmpp : IsImpossibleEcology (mkUnitDiagPattern2 1 (-1) 1 1) :=
  impossible_2_of_a1_neg (by decide)

/-- Impossibility of `[-, +, +, +]` for `n = 2`. -/
theorem impossible_2_mppp : IsImpossibleEcology (mkUnitDiagPattern2 (-1) 1 1 1) :=
  impossible_2_of_a0_neg (by decide)

/-- Impossibility of `[+, -, -, +]` for `n = 2`. -/
theorem impossible_2_pmmp : IsImpossibleEcology (mkUnitDiagPattern2 1 (-1) (-1) 1) :=
  impossible_2_of_a1_neg (by decide)

/-- Impossibility of `[-, +, +, -]` for `n = 2`. -/
theorem impossible_2_mppm : IsImpossibleEcology (mkUnitDiagPattern2 (-1) 1 1 (-1)) :=
  impossible_2_of_a0_neg (by decide)

/-- Impossibility of `[-, -, +, +]` for `n = 2`: feasibility forces
`b₁₂ b₂₁ > 1`, contradicting the stability inequality `1 - b₁₂ b₂₁ > 0`. -/
theorem impossible_2_mmpp : IsImpossibleEcology (mkUnitDiagPattern2 (-1) (-1) 1 1) :=
  impossible_mkUnitDiagPattern2_of_unitDiag fun a0 a1 b01 b10 ha0 ha1 hb01 hb10 h1 h2 h4 ↦ by
    norm_num at ha0 ha1 hb01 hb10
    have hcomb : a1 * (1 - b01 * b10) = (a1 - a0 * b10) + b10 * (a0 - a1 * b01) := by ring
    nlinarith

/-- Impossibility of `[-, -, +, -]` for `n = 2`. -/
theorem impossible_2_mmpm : IsImpossibleEcology (mkUnitDiagPattern2 (-1) (-1) 1 (-1)) :=
  impossible_2_of_a1_neg (by decide)

/-- Impossibility of `[-, -, -, +]` for `n = 2`. -/
theorem impossible_2_mmmp : IsImpossibleEcology (mkUnitDiagPattern2 (-1) (-1) (-1) 1) :=
  impossible_2_of_a0_neg (by decide)

/-- The 8 realizable ordered sign tuples `(σ_{a₁}, σ_{a₂}, σ_{b₁₂}, σ_{b₂₁})` for `n = 2` with
positive diagonal `σ_{b₁₁} = σ_{b₂₂} = 1`. -/
@[expose] def realizableTuples2 : Finset (ℤˣ × ℤˣ × ℤˣ × ℤˣ) :=
  {(1, 1, 1, 1), (-1, 1, -1, -1), (1, 1, -1, -1), (1, 1, 1, -1),
   (1, -1, -1, -1), (-1, 1, -1, 1), (1, -1, 1, -1), (1, 1, -1, 1)}

/-- Exactly 8 positive-diagonal sign patterns for `n = 2` are feasible and stable. -/
theorem card_realizableTuples2 : realizableTuples2.card = 8 := by decide

private lemma eq_mkUnitDiagPattern2 {σ : EcologySignPattern 2} (hdiag : ∀ i, σ.B i i = 1) :
    σ = mkUnitDiagPattern2 (σ.a 0) (σ.a 1) (σ.B 0 1) (σ.B 1 0) := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> simp [mkUnitDiagPattern2, hdiag]

private lemma mkUnitDiagPattern2_inj {sa0 sa1 sb01 sb10 ta0 ta1 tb01 tb10 : ℤˣ} :
    mkUnitDiagPattern2 sa0 sa1 sb01 sb10 = mkUnitDiagPattern2 ta0 ta1 tb01 tb10 ↔
      sa0 = ta0 ∧ sa1 = ta1 ∧ sb01 = tb01 ∧ sb10 = tb10 :=
  ⟨fun h ↦ ⟨congrFun (congrArg EcologySignPattern.a h) 0,
      congrFun (congrArg EcologySignPattern.a h) 1,
      congrFun (congrFun (congrArg EcologySignPattern.B h) 0) 1,
      congrFun (congrFun (congrArg EcologySignPattern.B h) 1) 0⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩

/-- Swapping species `0` and `1` maps `mkUnitDiagPattern2 sa0 sa1 sb01 sb10` to
`mkUnitDiagPattern2 sa1 sa0 sb10 sb01`. -/
theorem permSignPattern_swap_mkUnitDiagPattern2 (sa0 sa1 sb01 sb10 : ℤˣ) :
    permSignPattern (Equiv.swap 0 1) (mkUnitDiagPattern2 sa0 sa1 sb01 sb10) =
      mkUnitDiagPattern2 sa1 sa0 sb10 sb01 := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

/-- Complete `n = 2` classification: a positive-diagonal sign pattern `σ : EcologySignPattern 2`
(`σ.B i i = 1`) has nonempty feasible–stable stratum if and only if
`(σ.a 0, σ.a 1, σ.B 0 1, σ.B 1 0)` is one of the 8 patterns in `realizableTuples2`. -/
theorem nonempty_feasibleStableStratum_fin_two_iff {σ : EcologySignPattern 2}
    (hdiag : ∀ i, σ.B i i = 1) :
    (feasibleStableStratum σ).Nonempty ↔
      (σ.a 0, σ.a 1, σ.B 0 1, σ.B 1 0) ∈ realizableTuples2 := by
  rw [eq_mkUnitDiagPattern2 hdiag]
  rcases Int.units_eq_one_or (σ.a 0) with ha0 | ha0 <;>
    rcases Int.units_eq_one_or (σ.a 1) with ha1 | ha1 <;>
    rcases Int.units_eq_one_or (σ.B 0 1) with hb01 | hb01 <;>
    rcases Int.units_eq_one_or (σ.B 1 0) with hb10 | hb10 <;>
    simp only [ha0, ha1, hb01, hb10, mkUnitDiagPattern2]
  · exact iff_of_true nonempty_feasibleStableStratum_2_pppp (by decide)
  · exact iff_of_true nonempty_feasibleStableStratum_2_pppm (by decide)
  · exact iff_of_true nonempty_feasibleStableStratum_2_ppmp (by decide)
  · exact iff_of_true nonempty_feasibleStableStratum_2_ppmm (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_pmpp)) (by decide)
  · exact iff_of_true nonempty_feasibleStableStratum_2_pmpm (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_pmmp)) (by decide)
  · exact iff_of_true nonempty_feasibleStableStratum_2_pmmm (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_mppp)) (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_mppm)) (by decide)
  · exact iff_of_true nonempty_feasibleStableStratum_2_mpmp (by decide)
  · exact iff_of_true nonempty_feasibleStableStratum_2_mpmm (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_mmpp)) (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_mmpm)) (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_mmmp)) (by decide)
  · exact iff_of_false (Set.not_nonempty_iff_eq_empty.mpr
      ((isImpossibleEcology_iff _).mp impossible_2_mmmm)) (by decide)

/-- The 5 canonical symmetry-class representatives for realizable `n = 2` ecologies under species
permutation `Equiv.swap 0 1`. -/
@[expose] def realizableClassReps2 : Finset (EcologySignPattern 2) :=
  {mkUnitDiagPattern2 1 1 1 1, mkUnitDiagPattern2 1 1 (-1) (-1),
   mkUnitDiagPattern2 1 1 1 (-1), mkUnitDiagPattern2 1 (-1) 1 (-1),
   mkUnitDiagPattern2 1 (-1) (-1) (-1)}

/-- There are 5 distinct symmetry classes of feasible–stable `n = 2` ecologies. -/
theorem card_realizableClassReps2 : realizableClassReps2.card = 5 := by decide

/-- The 5 representatives in `realizableClassReps2` lie in pairwise distinct `Equiv.Perm (Fin 2)`
orbits under `permSignPattern`. -/
theorem realizableClassReps2_pairwise_nonperm :
    ∀ σ₁ ∈ realizableClassReps2, ∀ σ₂ ∈ realizableClassReps2,
      (σ₁ = σ₂ ∨ σ₁ = permSignPattern (Equiv.swap 0 1) σ₂) → σ₁ = σ₂ := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  intro σ₁ h₁ σ₂ h₂ hor
  simp only [realizableClassReps2, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [permSignPattern_swap_mkUnitDiagPattern2, mkUnitDiagPattern2_inj, hne.symm]

/-- Symmetry-class form of the `n = 2` classification: a positive-diagonal sign pattern `σ` is
feasible–stable if and only if it belongs to the `Equiv.swap 0 1`-orbit of one of the 5
representatives in `realizableClassReps2`. -/
theorem nonempty_feasibleStableStratum_fin_two_iff_perm {σ : EcologySignPattern 2}
    (hdiag : ∀ i, σ.B i i = 1) :
    (feasibleStableStratum σ).Nonempty ↔
      ∃ τ ∈ realizableClassReps2, σ = τ ∨ σ = permSignPattern (Equiv.swap 0 1) τ := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [nonempty_feasibleStableStratum_fin_two_iff hdiag, eq_mkUnitDiagPattern2 hdiag]
  simp only [realizableClassReps2, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, permSignPattern_swap_mkUnitDiagPattern2, mkUnitDiagPattern2_inj,
    realizableTuples2, Prod.mk.injEq]
  rcases Int.units_eq_one_or (σ.a 0) with ha0 | ha0 <;>
    rcases Int.units_eq_one_or (σ.a 1) with ha1 | ha1 <;>
    rcases Int.units_eq_one_or (σ.B 0 1) with hb01 | hb01 <;>
    rcases Int.units_eq_one_or (σ.B 1 0) with hb10 | hb10 <;>
    simp [ha0, ha1, hb01, hb10, mkUnitDiagPattern2, hne, hne.symm]

/-- Non-realizability from sign patterns alone: within the `[+, +, +, +]` unit-diagonal orthant
there exist both a feasible–stable parameter pair and a parameter pair failing both feasibility
and Hurwitz stability. -/
theorem exists_mem_and_notMem_allPos2 :
    (∃ a₁ B₁, (∀ i, B₁ i i = 1) ∧ HasSignPattern (mkUnitDiagPattern2 1 1 1 1) a₁ B₁ ∧
        (a₁, B₁) ∈ feasibleStableStratum (mkUnitDiagPattern2 1 1 1 1)) ∧
    (∃ a₂ B₂, (∀ i, B₂ i i = 1) ∧ HasSignPattern (mkUnitDiagPattern2 1 1 1 1) a₂ B₂ ∧
        (a₂, B₂) ∉ feasibleStableStratum (mkUnitDiagPattern2 1 1 1 1) ∧
        ¬ IsFeasible (adjSteadyState a₂ B₂) ∧ ¬ (adjJacobian a₂ B₂).IsHurwitzStable) := by
  have h1 : (fun | 0 => (1 : ℝ) | 1 => 1, mkUnitDiag2 (1 / 2) (1 / 2)) ∈
      feasibleStableStratum (mkUnitDiagPattern2 1 1 1 1) :=
    mem_mkUnitDiagPattern2_of_witness 1 1 (1 / 2) (1 / 2) (by norm_num)
  let a₂ : Fin 2 → ℝ := fun _ ↦ 1
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := mkUnitDiag2 2 2
  have hdet : B₂.det = -3 := by rw [Matrix.det_fin_two]; norm_num [B₂, mkUnitDiag2]
  have hunit : IsUnit B₂.det := by rw [hdet]; norm_num
  have hx₂ : steadyState a₂ B₂ = fun _ ↦ 1 / 3 := by
    refine (eq_steadyState_of_lvVectorField_eq_zero_of_isFeasible
      hunit (fun _ ↦ by norm_num) ?_).symm
    rw [lvVectorField_eq_diagonal_mulVec, show B₂.mulVec (fun _ ↦ 1 / 3) = a₂ by
      ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B₂,
        mkUnitDiag2, Matrix.of_apply, a₂] <;> norm_num, sub_self, Matrix.mulVec_zero]
  refine ⟨⟨_, _, fun i ↦ by fin_cases i <;> rfl,
      ((mem_feasibleStableStratum_iff_hurwitzStable _ _ _).mp h1).1, h1⟩,
    ⟨a₂, B₂, fun i ↦ by fin_cases i <;> rfl, ?_, ?_, ?_, ?_⟩⟩
  · rw [hasSignPattern_iff_mul_pos]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [mkUnitDiagPattern2, a₂],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [mkUnitDiagPattern2, B₂, mkUnitDiag2]⟩
  · intro hmem
    rw [mem_feasibleStableStratum_iff_hurwitzStable,
      feasibleStable_fin_two_unitDiag_iff _ _ rfl rfl] at hmem
    norm_num [a₂, B₂, mkUnitDiag2] at hmem
  · intro hfeas; have h0 := hfeas 0
    rw [adjSteadyState_eq_det_smul_steadyState a₂ hunit, hdet, hx₂] at h0; norm_num at h0
  · intro hstab; have htr := hstab.trace_neg
    rw [adjJacobian_eq_det_smul_jacobian a₂ hunit, hdet, hx₂, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace, Fin.sum_univ_two] at htr
    simp only [Matrix.diag_apply, jacobian_apply, B₂, mkUnitDiag2, Matrix.of_apply] at htr
    norm_num at htr

end ClassificationFinTwo

/-! ### 3. Irreducible `n = 3` Ecologies (Section 6, Table 2) -/

section IrreducibleFinThree

/-- Construct a `3 × 3` unit-diagonal interaction matrix from `(b₁₂, b₁₃, b₂₁, b₂₃, b₃₁, b₃₂)`. -/
@[expose] def mkUnitDiag3 (b01 b02 b10 b12 b20 b21 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 0 => 1 | 0, 1 => b01 | 0, 2 => b02
    | 1, 0 => b10 | 1, 1 => 1 | 1, 2 => b12
    | 2, 0 => b20 | 2, 1 => b21 | 2, 2 => 1

/-- Construct a positive-diagonal `n = 3` sign pattern from `(a₁, a₂, a₃)` and off-diagonal
signs `(b₁₂, b₁₃, b₂₁, b₂₃, b₃₁, b₃₂)`. -/
@[expose] def mkUnitDiagPattern3 (sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 : ℤˣ) :
    EcologySignPattern 3 where
  a | 0 => sa0 | 1 => sa1 | 2 => sa2
  B | 0, 0 => 1 | 0, 1 => sb01 | 0, 2 => sb02
    | 1, 0 => sb10 | 1, 1 => 1 | 1, 2 => sb12
    | 2, 0 => sb20 | 2, 1 => sb21 | 2, 2 => 1

private abbrev SignCond3 (sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 : ℤˣ)
    (a0 a1 a2 b01 b02 b10 b12 b20 b21 : ℝ) : Prop :=
  0 < ((sa0 : ℤ) : ℝ) * a0 ∧ 0 < ((sa1 : ℤ) : ℝ) * a1 ∧ 0 < ((sa2 : ℤ) : ℝ) * a2 ∧
  0 < ((sb01 : ℤ) : ℝ) * b01 ∧ 0 < ((sb02 : ℤ) : ℝ) * b02 ∧ 0 < ((sb10 : ℤ) : ℝ) * b10 ∧
  0 < ((sb12 : ℤ) : ℝ) * b12 ∧ 0 < ((sb20 : ℤ) : ℝ) * b20 ∧ 0 < ((sb21 : ℤ) : ℝ) * b21

private lemma hasSignPattern_mkUnitDiag3 {sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 : ℤˣ}
    {a0 a1 a2 b01 b02 b10 b12 b20 b21 : ℝ}
    (h : SignCond3 sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 a0 a1 a2 b01 b02 b10 b12 b20 b21) :
    HasSignPattern (mkUnitDiagPattern3 sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21)
      (fun | 0 => a0 | 1 => a1 | 2 => a2) (mkUnitDiag3 b01 b02 b10 b12 b20 b21) := by
  rcases h with ⟨ha0, ha1, ha2, h01, h02, h10, h12, h20, h21⟩
  rw [hasSignPattern_iff_mul_pos]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;>
      first | exact h01 | exact h02 | exact h10 | exact h12 | exact h20 | exact h21
            | simp [mkUnitDiagPattern3, mkUnitDiag3]

private lemma mem_irred3_scaled {sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 : ℤˣ}
    {a0 a1 a2 b01 b02 b10 b12 b20 b21 y0 y1 y2 c tr m2 det : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hsign : SignCond3 sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 a0 a1 a2 b01 b02 b10 b12 b20 b21)
    (hpos : 0 < c ∧ 0 < y0 ∧ 0 < y1 ∧ 0 < y2 ∧
      y0 + b01 * y1 + b02 * y2 = c * a0 ∧ b10 * y0 + y1 + b12 * y2 = c * a1 ∧
      b20 * y0 + b21 * y1 + y2 = c * a2)
    (hM : (1000 : ℝ) • jacobian (mkUnitDiag3 b01 b02 b10 b12 b20 b21)
      (fun | 0 => y0 | 1 => y1 | 2 => y2) = M)
    (htr : M.trace = tr) (hm2 : M.principalMinorSum 2 = m2) (hdet : M.det = det)
    (hrh : tr < 0 ∧ det < 0 ∧ tr * m2 < det) :
    (fun | 0 => a0 | 1 => a1 | 2 => a2, mkUnitDiag3 b01 b02 b10 b12 b20 b21) ∈
      feasibleStableStratum (mkUnitDiagPattern3 sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21) := by
  rcases hpos with ⟨hc, hy0, hy1, hy2, he0, he1, he2⟩
  refine mem_feasibleStableStratum_of_scaled_witness (hasSignPattern_mkUnitDiag3 hsign) hc
    (by norm_num) (fun i ↦ by fin_cases i <;> assumption) ?_
    (hM.symm ▸ isHurwitzStable_fin_three_of_invariants htr hm2 hdet hrh)
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      mkUnitDiag3, Matrix.of_apply, one_mul] <;> assumption

private lemma mem_irred3_unit_eq {sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 : ℤˣ}
    {a0 a1 a2 b01 b02 b10 b12 b20 b21 tr m2 det : ℝ}
    (hsign : SignCond3 sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21 a0 a1 a2 b01 b02 b10 b12 b20 b21)
    (heq : 1 + b01 + b02 = a0 ∧ b10 + 1 + b12 = a1 ∧ b20 + b21 + 1 = a2 ∧
      -3000 = tr ∧
      1000 ^ 2 * ((1 - b01 * b10) + (1 - b02 * b20) + (1 - b12 * b21)) = m2 ∧
      (-1000) ^ 3 * (1 - b12 * b21 - b01 * (b10 - b12 * b20) + b02 * (b10 * b21 - b20)) = det ∧
      tr < 0 ∧ det < 0 ∧ tr * m2 < det) :
    (fun | 0 => a0 | 1 => a1 | 2 => a2, mkUnitDiag3 b01 b02 b10 b12 b20 b21) ∈
      feasibleStableStratum (mkUnitDiagPattern3 sa0 sa1 sa2 sb01 sb02 sb10 sb12 sb20 sb21) := by
  rcases heq with ⟨he0, he1, he2, htr, hm2, hdet, h1, h2, h3⟩
  refine mem_feasibleStableStratum_of_unit_eq (s := 1000) (hasSignPattern_mkUnitDiag3 hsign)
    (by norm_num) ?_ (isHurwitzStable_fin_three_of_invariants ?_ ?_ ?_ ⟨h1, h2, h3⟩)
  · ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mkUnitDiag3, Matrix.of_apply,
        mul_one] <;> assumption
  · rw [Matrix.trace_fin_three]; simp [mkUnitDiag3]; linear_combination htr
  · rw [Matrix.principalMinorSum_two_fin_three]; simp [mkUnitDiag3]; linear_combination hm2
  · rw [Matrix.det_fin_three]; simp [mkUnitDiag3]; linear_combination hdet

/-- First irreducible `n = 3` sign pattern: `[+, -, -, +, -, +, -, +, -]`. -/
@[expose]
def irred3Pattern_1 : EcologySignPattern 3 := mkUnitDiagPattern3 1 (-1) (-1) 1 (-1) 1 (-1) 1 (-1)
/-- First irreducible `n = 3` growth-rate vector `[0.11, -0.056, -1.966]`. -/
noncomputable def irred3A_1 : Fin 3 → ℝ | 0 => 11 / 100 | 1 => -56 / 1000 | 2 => -1966 / 1000
/-- First irreducible `n = 3` interaction matrix `[2.949, -3.84, 0.897, -1.954, 3.996, -6.962]`. -/
noncomputable def irred3B_1 : Matrix (Fin 3) (Fin 3) ℝ :=
  mkUnitDiag3 (2949 / 1000) (-384 / 100) (897 / 1000) (-1954 / 1000) (3996 / 1000) (-6962 / 1000)
/-- The first irreducible `n = 3` sample point lies in `feasibleStableStratum irred3Pattern_1`. -/
theorem irred3Sample_1_mem : (irred3A_1, irred3B_1) ∈ feasibleStableStratum irred3Pattern_1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
    | 0, 0 => -530477738000 | 0, 1 => -1564378849362 | 0, 2 => 2037034513920
    | 1, 0 => -474249999600 | 1, 1 => -528706800000 | 1, 2 => 1033093087200
    | 2, 0 => -2114442309132 | 2, 1 => 3683870709754 | 2, 2 => -529139717000
  exact mem_irred3_scaled (c := 524887072) (y0 := 530477738) (y1 := 528706800) (y2 := 529139717)
    (M := M) (tr := -1588324255000) (m2 := 600427722342308170313440)
    (det := -155793126078080647289970655462963200) (by norm_num [SignCond3]) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [jacobian_apply, mkUnitDiag3, M])
    (by rw [Matrix.trace_fin_three]; norm_num [M])
    (by rw [Matrix.principalMinorSum_two_fin_three]; norm_num [M])
    (by rw [Matrix.det_fin_three]; norm_num [M]) (by norm_num)
/-- The first irreducible `n = 3` ecology is possible. -/
theorem not_isImpossibleEcology_irred3_1 : ¬ IsImpossibleEcology irred3Pattern_1 :=
  not_isImpossibleEcology_of_mem irred3Sample_1_mem

/-- Second irreducible `n = 3` sign pattern: `[-, -, -, +, -, +, -, -, +]`. -/
@[expose]
def irred3Pattern_2 : EcologySignPattern 3 := mkUnitDiagPattern3 (-1) (-1) (-1) 1 (-1) 1 (-1) (-1) 1
/-- Second irreducible `n = 3` growth-rate vector `[-0.361, -2.199, -0.453]`. -/
noncomputable def irred3A_2 : Fin 3 → ℝ | 0 => -361 / 1000 | 1 => -2199 / 1000 | 2 => -453 / 1000
/-- Second irreducible `n = 3` interaction matrix
`[0.369, -1.731, 0.934, -4.133, -2.816, 1.363]`. -/
noncomputable def irred3B_2 : Matrix (Fin 3) (Fin 3) ℝ :=
  mkUnitDiag3 (369 / 1000) (-1731 / 1000) (934 / 1000) (-4133 / 1000) (-2816 / 1000) (1363 / 1000)
/-- The second irreducible `n = 3` sample point lies in `feasibleStableStratum irred3Pattern_2`. -/
theorem irred3Sample_2_mem : (irred3A_2, irred3B_2) ∈ feasibleStableStratum irred3Pattern_2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
    | 0, 0 => -130064867000 | 0, 1 => -47993935923 | 0, 2 => 225142284777
    | 1, 0 => -121621420836 | 1, 1 => -130215654000 | 1, 2 => 538181297982
    | 2, 0 => 365997310976 | 2, 1 => -177149976868 | 2, 2 => -129970636000
  exact mem_irred3_scaled (c := 129819190) (y0 := 130064867) (y1 := 130215654) (y2 := 129970636)
    (M := M) (tr := -390251157000) (m2 := 57865549566068868176396)
    (det := -7715624811704929307626594245192240) (by norm_num [SignCond3]) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [jacobian_apply, mkUnitDiag3, M])
    (by rw [Matrix.trace_fin_three]; norm_num [M])
    (by rw [Matrix.principalMinorSum_two_fin_three]; norm_num [M])
    (by rw [Matrix.det_fin_three]; norm_num [M]) (by norm_num)
/-- The second irreducible `n = 3` ecology is possible. -/
theorem not_isImpossibleEcology_irred3_2 : ¬ IsImpossibleEcology irred3Pattern_2 :=
  not_isImpossibleEcology_of_mem irred3Sample_2_mem

/-- Third irreducible `n = 3` sign pattern: `[-, -, -, +, -, -, -, -, +]`. -/
@[expose] def irred3Pattern3 : EcologySignPattern 3 :=
  mkUnitDiagPattern3 (-1) (-1) (-1) 1 (-1) (-1) (-1) (-1) 1
/-- Third irreducible `n = 3` growth-rate vector `[-0.306, -3.197, -0.365]`. -/
noncomputable def irred3A3 : Fin 3 → ℝ | 0 => -306 / 1000 | 1 => -3197 / 1000 | 2 => -365 / 1000
/-- Third irreducible `n = 3` interaction matrix `[0.237, -1.543, -1.196, -3.001, -2.28, 0.915]`. -/
noncomputable def irred3B3 : Matrix (Fin 3) (Fin 3) ℝ :=
  mkUnitDiag3 (237 / 1000) (-1543 / 1000) (-1196 / 1000) (-3001 / 1000) (-228 / 100) (915 / 1000)
/-- The third irreducible `n = 3` sample point lies in `feasibleStableStratum irred3Pattern3`
(`x_* = 1`). -/
theorem irred3Sample_3_mem : (irred3A3, irred3B3) ∈ feasibleStableStratum irred3Pattern3 :=
  mem_irred3_unit_eq (tr := -3000) (m2 := 2511327) (det := -3821513980)
    (by norm_num [SignCond3]) (by norm_num)
/-- The third irreducible `n = 3` ecology is possible. -/
theorem not_isImpossibleEcology_irred3_3 : ¬ IsImpossibleEcology irred3Pattern3 :=
  not_isImpossibleEcology_of_mem irred3Sample_3_mem

/-- Fourth irreducible `n = 3` sign pattern: `[-, -, -, +, -, +, -, -, -]`. -/
@[expose] def irred3Pattern4 : EcologySignPattern 3 :=
  mkUnitDiagPattern3 (-1) (-1) (-1) 1 (-1) 1 (-1) (-1) (-1)
/-- Fourth irreducible `n = 3` growth-rate vector `[-0.126, -1.451, -0.222]`. -/
noncomputable def irred3A4 : Fin 3 → ℝ | 0 => -126 / 1000 | 1 => -1451 / 1000 | 2 => -222 / 1000
/-- Fourth irreducible `n = 3` interaction matrix
`[0.464, -1.59, 0.491, -2.942, -1.095, -0.127]`. -/
noncomputable def irred3B4 : Matrix (Fin 3) (Fin 3) ℝ :=
  mkUnitDiag3 (464 / 1000) (-159 / 100) (491 / 1000) (-2942 / 1000) (-1095 / 1000) (-127 / 1000)
/-- The fourth irreducible `n = 3` sample point lies in `feasibleStableStratum irred3Pattern4`
(`x_* = 1`). -/
theorem irred3Sample_4_mem : (irred3A4, irred3B4) ∈ feasibleStableStratum irred3Pattern4 :=
  mem_irred3_unit_eq (tr := -3000) (m2 := 657492) (det := -251410990)
    (by norm_num [SignCond3]) (by norm_num)
/-- The fourth irreducible `n = 3` ecology is possible. -/
theorem not_isImpossibleEcology_irred3_4 : ¬ IsImpossibleEcology irred3Pattern4 :=
  not_isImpossibleEcology_of_mem irred3Sample_4_mem

/-- Fifth irreducible `n = 3` sign pattern: `[-, -, -, +, -, -, +, -, -]`. -/
@[expose] def irred3Pattern5 : EcologySignPattern 3 :=
  mkUnitDiagPattern3 (-1) (-1) (-1) 1 (-1) (-1) 1 (-1) (-1)
/-- Fifth irreducible `n = 3` growth-rate vector `[-0.199, -2.153, -0.204]`. -/
noncomputable def irred3A5 : Fin 3 → ℝ | 0 => -199 / 1000 | 1 => -2153 / 1000 | 2 => -204 / 1000
/-- Fifth irreducible `n = 3` interaction matrix `[0.771, -1.97, -3.547, 0.394, -1.081, -0.123]`. -/
noncomputable def irred3B5 : Matrix (Fin 3) (Fin 3) ℝ :=
  mkUnitDiag3 (771 / 1000) (-197 / 100) (-3547 / 1000) (394 / 1000) (-1081 / 1000) (-123 / 1000)
/-- The fifth irreducible `n = 3` sample point lies in `feasibleStableStratum irred3Pattern5`
(`x_* = 1`). -/
theorem irred3Sample_5_mem : (irred3A5, irred3B5) ∈ feasibleStableStratum irred3Pattern5 :=
  mem_irred3_unit_eq (tr := -3000) (m2 := 3653629) (det := -465775736)
    (by norm_num [SignCond3]) (by norm_num)
/-- The fifth irreducible `n = 3` ecology is possible. -/
theorem not_isImpossibleEcology_irred3_5 : ¬ IsImpossibleEcology irred3Pattern5 :=
  not_isImpossibleEcology_of_mem irred3Sample_5_mem

/-- Sixth irreducible `n = 3` sign pattern: `[-, -, -, +, -, -, -, -, -]`. -/
@[expose] def irred3Pattern6 : EcologySignPattern 3 :=
  mkUnitDiagPattern3 (-1) (-1) (-1) 1 (-1) (-1) (-1) (-1) (-1)
/-- Sixth irreducible `n = 3` growth-rate vector `[-0.193, -3.158, -0.394]`. -/
noncomputable def irred3A6 : Fin 3 → ℝ | 0 => -193 / 1000 | 1 => -3158 / 1000 | 2 => -394 / 1000
/-- Sixth irreducible `n = 3` interaction matrix `[0.57, -1.763, -1.498, -2.66, -1.228, -0.166]`. -/
noncomputable def irred3B6 : Matrix (Fin 3) (Fin 3) ℝ :=
  mkUnitDiag3 (57 / 100) (-1763 / 1000) (-1498 / 1000) (-266 / 100) (-1228 / 1000) (-166 / 1000)
/-- The sixth irreducible `n = 3` sample point lies in `feasibleStableStratum irred3Pattern6`
(`x_* = 1`). -/
theorem irred3Sample_6_mem : (irred3A6, irred3B6) ∈ feasibleStableStratum irred3Pattern6 :=
  mem_irred3_unit_eq (tr := -3000) (m2 := 1247336) (det := -670827916)
    (by norm_num [SignCond3]) (by norm_num)
/-- The sixth irreducible `n = 3` ecology is possible. -/
theorem not_isImpossibleEcology_irred3_6 : ¬ IsImpossibleEcology irred3Pattern6 :=
  not_isImpossibleEcology_of_mem irred3Sample_6_mem

end IrreducibleFinThree

/-! ### 4. Irreducible `n = 4` Ecology (Section 6) -/

section IrreducibleFinFour

/-- Construct a `4 × 4` unit-diagonal interaction matrix from row-major off-diagonal entries. -/
@[expose] def mkUnitDiag4 (b01 b02 b03 b10 b12 b13 b20 b21 b23 b30 b31 b32 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun
    | 0, 0 => 1   | 0, 1 => b01 | 0, 2 => b02 | 0, 3 => b03
    | 1, 0 => b10 | 1, 1 => 1   | 1, 2 => b12 | 1, 3 => b13
    | 2, 0 => b20 | 2, 1 => b21 | 2, 2 => 1   | 2, 3 => b23
    | 3, 0 => b30 | 3, 1 => b31 | 3, 2 => b32 | 3, 3 => 1

/-- Construct a positive-diagonal `n = 4` sign pattern from `(a₁,…,a₄)` and row-major signs. -/
@[expose]
def mkUnitDiagPattern4 (sa0 sa1 sa2 sa3 sb01 sb02 sb03 sb10 sb12 sb13 sb20 sb21 sb23
    sb30 sb31 sb32 : ℤˣ) : EcologySignPattern 4 where
  a | 0 => sa0 | 1 => sa1 | 2 => sa2 | 3 => sa3
  B | 0, 0 => 1    | 0, 1 => sb01 | 0, 2 => sb02 | 0, 3 => sb03
    | 1, 0 => sb10 | 1, 1 => 1    | 1, 2 => sb12 | 1, 3 => sb13
    | 2, 0 => sb20 | 2, 1 => sb21 | 2, 2 => 1    | 2, 3 => sb23
    | 3, 0 => sb30 | 3, 1 => sb31 | 3, 2 => sb32 | 3, 3 => 1

/-- Irreducible `n = 4` sign pattern `[+,+,–,–, +,+,+,+, +,+,+,+, –,+,+,–]`. -/
@[expose] def irred4Pattern : EcologySignPattern 4 :=
  mkUnitDiagPattern4 1 1 (-1) (-1) 1 1 1 1 1 1 1 1 (-1) 1 1 (-1)
/-- Irreducible `n = 4` growth-rate vector `[14.834, 4.38, -0.033, -0.019]`. -/
noncomputable def irred4A : Fin 4 → ℝ
  | 0 => 14834 / 1000 | 1 => 438 / 100 | 2 => -33 / 1000 | 3 => -19 / 1000
/-- Irreducible `n = 4` interaction matrix `B` for the four-species sample point. -/
noncomputable def irred4B : Matrix (Fin 4) (Fin 4) ℝ :=
  mkUnitDiag4 (847 / 1000) (11543 / 1000) (1444 / 1000) (601 / 1000) (117 / 1000) (2662 / 1000)
    (3 / 1000) (589 / 1000) (-1625 / 1000) (64 / 1000) (5 / 1000) (-1088 / 1000)
private lemma principalMinor_pair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : i < j) :
    M.principalMinor ({i, j} : Finset (Fin n)) = M i i * M j j - M i j * M j i := by
  let f : Fin 2 → ↥({i, j} : Finset (Fin n)) := fun r ↦
    ⟨![i, j] r, by fin_cases r <;> simp⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;> simp_all [f, h.ne, h.ne']
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf)
      (M.submatrix Subtype.val Subtype.val), Matrix.det_fin_two]
  simp [f]

private lemma principalMinor_triple {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    M.principalMinor ({i, j, k} : Finset (Fin n)) =
      (M.submatrix ![i, j, k] ![i, j, k]).det := by
  have hik : i < k := hij.trans hjk
  let f : Fin 3 → ↥({i, j, k} : Finset (Fin n)) := fun r ↦
    ⟨![i, j, k] r, by fin_cases r <;> simp⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;>
        simp_all [f, hij.ne, hij.ne', hjk.ne, hjk.ne', hik.ne, hik.ne']
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf)
      (M.submatrix Subtype.val Subtype.val)]
  rfl

/-- The irreducible `n = 4` sample point lies in `feasibleStableStratum irred4Pattern`
(`x_* = 1`). -/
theorem irred4Sample_mem : (irred4A, irred4B) ∈ feasibleStableStratum irred4Pattern := by
  refine mem_feasibleStableStratum_of_unit_eq (s := 1000) ?_ (by norm_num) ?_ ?_
  · rw [hasSignPattern_iff_mul_pos]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [irred4Pattern, mkUnitDiagPattern4, irred4A],
      fun i j ↦ by fin_cases i <;> fin_cases j <;>
        norm_num [irred4Pattern, mkUnitDiagPattern4, irred4B, mkUnitDiag4]⟩
  · ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, irred4B,
      mkUnitDiag4, Matrix.of_apply, irred4A] <;> norm_num
  · let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun
      | 0, 0 => -1000 | 0, 1 => -847   | 0, 2 => -11543 | 0, 3 => -1444
      | 1, 0 => -601  | 1, 1 => -1000  | 1, 2 => -117   | 1, 3 => -2662
      | 2, 0 => -3    | 2, 1 => -589   | 2, 2 => -1000  | 2, 3 => 1625
      | 3, 0 => -64   | 3, 1 => -5     | 3, 2 => 1088   | 3, 3 => -1000
    have hM : (1000 : ℝ) • (-irred4B) = M := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [irred4B, mkUnitDiag4, M]
    rw [hM]
    refine isHurwitzStable_fin_four_of_invariants (tr := -4000) (m2 := 3513685)
      (m3 := -350372615) (det := 215380994821) ?_ ?_ ?_ ?_ (by norm_num)
    · rw [Matrix.principalMinorSum_one]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
      norm_num [M]
    · have hp2 : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
          {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
      rw [Matrix.principalMinorSum_def, hp2]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
        show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
        or_self, not_false_eq_true]
      rw [principalMinor_pair M (by decide : (0 : Fin 4) < 1),
        principalMinor_pair M (by decide : (0 : Fin 4) < 2),
        principalMinor_pair M (by decide : (0 : Fin 4) < 3),
        principalMinor_pair M (by decide : (1 : Fin 4) < 2),
        principalMinor_pair M (by decide : (1 : Fin 4) < 3),
        principalMinor_pair M (by decide : (2 : Fin 4) < 3)]
      norm_num [M]
    · have hp3 : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
          {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
      rw [Matrix.principalMinorSum_def, hp3]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
        show ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3} by decide,
        show ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
        show ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} by decide,
        or_self, not_false_eq_true]
      rw [principalMinor_triple M (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2),
        principalMinor_triple M (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
        principalMinor_triple M (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
        principalMinor_triple M (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num [M]
    · have h4 : M.principalMinorSum 4 = M.det := by
        simpa using Matrix.principalMinorSum_card M
      rw [h4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
      norm_num [M]
/-- The irreducible `n = 4` ecology is possible. -/
theorem not_isImpossibleEcology_irred4 : ¬ IsImpossibleEcology irred4Pattern :=
  not_isImpossibleEcology_of_mem irred4Sample_mem

end IrreducibleFinFour

end Papers.arxiv_2509_00165
