module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19261.PauliTwirl
public import Papers.arxiv_2501_19261.SchmidtDecomposition

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Schmidt Orbits, Non-Local Magic Bounds, and Bipartite Pauli-Q Factorization

This module formalizes bipartite Schmidt orbits, non-local stabilizer entropy extrema (Eq. 27),
the Haar orbital-averaging conditional expectation law (Eqs. 18, 21, 24), and exact 4-copy
bipartite Pauli-$Q$ factorization over local unitaries $\mathrm{U}(d_A) \times \mathrm{U}(d_B)$.

## Main declarations

- `Papers.arxiv_2501_19261.bipartiteUnitaryConj`, `Papers.arxiv_2501_19261.schmidtOrbit`,
  `Papers.arxiv_2501_19261.schmidtOrbitAvg`, `Papers.arxiv_2501_19261.schmidtOrbitAvgM`,
  `Papers.arxiv_2501_19261.nonLocalMagicMin`, `Papers.arxiv_2501_19261.nonLocalMagicMax`,
  `Papers.arxiv_2501_19261.haarIntegral_linearStabilizerEntropy_mul_eq_schmidtOrbitAvgM`:
  Schmidt orbits, non-local magic extrema bounds (Eq. 27), and orbital averaging law.
- `Papers.arxiv_2501_19261.pauliQ_bipartite_eq`,
  `Papers.arxiv_2501_19261.haarIntegral_trace_pauliQ_bipartiteUnitaryConj`,
  `Papers.arxiv_2501_19261.trace_permOp_prod_schmidtRef_kroneckerPower`:
  4-copy bipartite Pauli-$Q$ factorization.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 4 (lines 439–480, Eqs. 18, 21, 23–24, 27): Schmidt orbits, non-local magic extrema,
    and bipartite Haar factorization.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Schmidt Orbits, Non-Local Magic Bounds, and Conditional Expectation Law -/

/-- Local bipartite unitary conjugation $(U_A \otimes U_B)\,\rho\,(U_A \otimes U_B)^\dagger$. -/
@[nolint defsWithUnderscore]
def bipartiteUnitaryConj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * ρ *
    ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ

/-- Definitional unfolding of `bipartiteUnitaryConj`. -/
@[simp]
lemma bipartiteUnitaryConj_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (UA : Matrix.unitaryGroup m ℂ)
    (UB : Matrix.unitaryGroup n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    bipartiteUnitaryConj UA UB ρ =
      ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * ρ *
        ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ := by rfl

/-- Local bipartite conjugation by the identity pair fixes every matrix. -/
theorem bipartiteUnitaryConj_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    bipartiteUnitaryConj (1 : Matrix.unitaryGroup m ℂ) (1 : Matrix.unitaryGroup n ℂ) ρ = ρ := by
  rw [bipartiteUnitaryConj_def]; simp

/-- Local bipartite unitary conjugation is a left multiplicative action of
$\mathrm{U}(m) \times \mathrm{U}(n)$. -/
theorem bipartiteUnitaryConj_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (UA₁ UA₂ : Matrix.unitaryGroup m ℂ)
    (UB₁ UB₂ : Matrix.unitaryGroup n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    bipartiteUnitaryConj (UA₁ * UA₂) (UB₁ * UB₂) ρ =
      bipartiteUnitaryConj UA₁ UB₁ (bipartiteUnitaryConj UA₂ UB₂ ρ) := by
  rw [bipartiteUnitaryConj_def, bipartiteUnitaryConj_def, bipartiteUnitaryConj_def]
  change ((UA₁.1 * UA₂.1) ⊗ₖ (UB₁.1 * UB₂.1)) * ρ *
      ((UA₁.1 * UA₂.1) ⊗ₖ (UB₁.1 * UB₂.1))ᴴ =
    (UA₁.1 ⊗ₖ UB₁.1) * ((UA₂.1 ⊗ₖ UB₂.1) * ρ * (UA₂.1 ⊗ₖ UB₂.1)ᴴ) * (UA₁.1 ⊗ₖ UB₁.1)ᴴ
  rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Continuity of local bipartite unitary conjugation `(UA, UB) ↦ (UA ⊗ UB) ρ (UA ⊗ UB)ᴴ`. -/
lemma continuous_bipartiteUnitaryConj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    Continuous (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      bipartiteUnitaryConj p.1 p.2 ρ) := by
  have hK : Continuous (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      (p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).matrix_kronecker
      (continuous_subtype_val.comp continuous_snd)
  exact ((hK.mul continuous_const).mul hK.matrix_conjTranspose).congr fun p ↦
    (bipartiteUnitaryConj_def p.1 p.2 ρ).symm

/-- The local unitary Schmidt orbit
$\mathscr{S}_\rho = \{(U_A \otimes U_B)\,\rho\,(U_A \otimes U_B)^\dagger \mid
U_A \in \mathrm{U}(m), U_B \in \mathrm{U}(n)\}$. -/
@[nolint defsWithUnderscore]
def schmidtOrbit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Set (Matrix (m × n) (m × n) ℂ) :=
  Set.range (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
    bipartiteUnitaryConj p.1 p.2 ρ)

/-- Membership characterization for `schmidtOrbit`. -/
@[simp, grind =]
lemma mem_schmidtOrbit_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρ σ : Matrix (m × n) (m × n) ℂ) :
    σ ∈ schmidtOrbit ρ ↔
      ∃ (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ),
        bipartiteUnitaryConj UA UB ρ = σ := by
  simp [schmidtOrbit, Prod.exists]

/-- Every state belongs to its own Schmidt orbit. -/
theorem mem_schmidtOrbit_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    ρ ∈ schmidtOrbit ρ :=
  (mem_schmidtOrbit_iff ρ ρ).mpr ⟨1, 1, bipartiteUnitaryConj_one ρ⟩

/-- The Schmidt orbit `schmidtOrbit ρ` is compact. -/
theorem isCompact_schmidtOrbit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    IsCompact (schmidtOrbit ρ) :=
  isCompact_range (continuous_bipartiteUnitaryConj ρ)

/-- Haar average of a functional `f` over the local unitary Schmidt orbit of `ρ`. -/
@[nolint defsWithUnderscore]
noncomputable def schmidtOrbitAvg {m n E : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix (m × n) (m × n) ℂ → E) (ρ : Matrix (m × n) (m × n) ℂ) : E :=
  ∫ p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ,
    f (bipartiteUnitaryConj p.1 p.2 ρ)
      ∂((TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup n ℂ)))

/-- Definitional unfolding of `schmidtOrbitAvg`. -/
lemma schmidtOrbitAvg_def {m n E : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix (m × n) (m × n) ℂ → E) (ρ : Matrix (m × n) (m × n) ℂ) :
    schmidtOrbitAvg f ρ =
      ∫ p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ,
        f (bipartiteUnitaryConj p.1 p.2 ρ)
          ∂((TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).prod
            (TauCeti.haarProb (Matrix.unitaryGroup n ℂ))) := by rfl

/-- Product Haar average over `U(m) × U(n)` equals the iterated Haar integral over `U_A` and
`U_B`. -/
theorem schmidtOrbitAvg_eq_iterated {m n E : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix (m × n) (m × n) ℂ → E} (hf : Continuous f) (ρ : Matrix (m × n) (m × n) ℂ) :
    schmidtOrbitAvg f ρ =
      ∫ UA : Matrix.unitaryGroup m ℂ, ∫ UB : Matrix.unitaryGroup n ℂ,
        f (bipartiteUnitaryConj UA UB ρ) ∂TauCeti.haarProb (Matrix.unitaryGroup n ℂ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ) := by
  let _ : SecondCountableTopology (Matrix.unitaryGroup m ℂ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix m m ℂ)).secondCountableTopology
  rw [schmidtOrbitAvg_def]
  have hint : Integrable (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      f (bipartiteUnitaryConj p.1 p.2 ρ))
      ((TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup n ℂ))) := by
    rw [← haarProb_prod_eq (Matrix.unitaryGroup m ℂ) (Matrix.unitaryGroup n ℂ)]
    exact TauCeti.integrable_continuousMap _ ⟨_, hf.comp (continuous_bipartiteUnitaryConj ρ)⟩
  exact integral_prod (fun p ↦ f (bipartiteUnitaryConj p.1 p.2 ρ)) hint

/-- Schmidt-orbit Haar average is invariant under local unitary conjugation. -/
theorem schmidtOrbitAvg_bipartiteUnitaryConj {m n E : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix (m × n) (m × n) ℂ → E) (UA : Matrix.unitaryGroup m ℂ)
    (UB : Matrix.unitaryGroup n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    schmidtOrbitAvg f (bipartiteUnitaryConj UA UB ρ) = schmidtOrbitAvg f ρ := by
  let _ : SecondCountableTopology (Matrix.unitaryGroup m ℂ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix m m ℂ)).secondCountableTopology
  rw [schmidtOrbitAvg_def, schmidtOrbitAvg_def,
    ← haarProb_prod_eq (Matrix.unitaryGroup m ℂ) (Matrix.unitaryGroup n ℂ)]
  have hfun : (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      f (bipartiteUnitaryConj p.1 p.2 (bipartiteUnitaryConj UA UB ρ))) =
      fun p ↦ f (bipartiteUnitaryConj (p * (UA, UB)).1 (p * (UA, UB)).2 ρ) := by
    funext p; rw [← bipartiteUnitaryConj_mul]; rfl
  rw [hfun]
  exact integral_mul_right_eq_self
    (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      f (bipartiteUnitaryConj p.1 p.2 ρ)) (UA, UB)

/-- Average linear stabilizer entropy $\bar{M}(\rho)$ over the Schmidt orbit of $\rho$
(Section 4, Eq. 25). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtOrbitAvgM {nA nB : ℕ}
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) : ℝ :=
  schmidtOrbitAvg (bipartiteStabilizerEntropy nA nB) ρ

/-- Definitional unfolding of `schmidtOrbitAvgM`. -/
lemma schmidtOrbitAvgM_def {nA nB : ℕ}
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    schmidtOrbitAvgM ρ = schmidtOrbitAvg (bipartiteStabilizerEntropy nA nB) ρ := by rfl

/-- Orbit invariance of `schmidtOrbitAvgM`: $\bar{M}((U_A \otimes U_B)\rho(U_A \otimes U_B)^\dagger)
= \bar{M}(\rho)$. -/
theorem schmidtOrbitAvgM_eq_of_schmidt {nA nB : ℕ}
    (UA : Matrix.unitaryGroup (QubitIdx nA) ℂ) (UB : Matrix.unitaryGroup (QubitIdx nB) ℂ)
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    schmidtOrbitAvgM (bipartiteUnitaryConj UA UB ρ) = schmidtOrbitAvgM ρ :=
  schmidtOrbitAvg_bipartiteUnitaryConj (bipartiteStabilizerEntropy nA nB) UA UB ρ

private lemma continuous_bipartiteStabilizerEntropy (nA nB : ℕ) :
    Continuous (bipartiteStabilizerEntropy nA nB) :=
  (continuous_linearStabilizerEntropy.comp <| continuous_matrix fun i j ↦
    continuous_id.matrix_elem (qubitSplitEquiv nA nB i) (qubitSplitEquiv nA nB j)).congr
    fun _ ↦ (bipartiteStabilizerEntropy_def nA nB _).symm

/-- Non-local minimum $m^{\mathrm{NL}}$ of a functional `f` over the Schmidt orbit `schmidtOrbit ρ`.
-/
@[nolint defsWithUnderscore]
noncomputable def nonLocalMagicMin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (f : Matrix (m × n) (m × n) ℂ → ℝ) (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  sInf (f '' schmidtOrbit ρ)

/-- Definitional unfolding of `nonLocalMagicMin`. -/
lemma nonLocalMagicMin_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (f : Matrix (m × n) (m × n) ℂ → ℝ) (ρ : Matrix (m × n) (m × n) ℂ) :
    nonLocalMagicMin f ρ = sInf (f '' schmidtOrbit ρ) := by rfl

/-- Non-local maximum $M^{\mathrm{NL}}$ of a functional `f` over the Schmidt orbit `schmidtOrbit ρ`.
-/
@[nolint defsWithUnderscore]
noncomputable def nonLocalMagicMax {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (f : Matrix (m × n) (m × n) ℂ → ℝ) (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  sSup (f '' schmidtOrbit ρ)

/-- Definitional unfolding of `nonLocalMagicMax`. -/
lemma nonLocalMagicMax_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (f : Matrix (m × n) (m × n) ℂ → ℝ) (ρ : Matrix (m × n) (m × n) ℂ) :
    nonLocalMagicMax f ρ = sSup (f '' schmidtOrbit ρ) := by rfl

/-- Attainment of `nonLocalMagicMin` and `nonLocalMagicMax` on the compact Schmidt orbit. -/
theorem exists_mem_schmidtOrbit_eq_nonLocalMagic_extrema {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {f : Matrix (m × n) (m × n) ℂ → ℝ} (hf : Continuous f)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    (∃ σ₁ ∈ schmidtOrbit ρ, f σ₁ = nonLocalMagicMin f ρ) ∧
      (∃ σ₂ ∈ schmidtOrbit ρ, f σ₂ = nonLocalMagicMax f ρ) := by
  have hc : IsCompact (f '' schmidtOrbit ρ) := (isCompact_schmidtOrbit ρ).image hf
  have hne : (f '' schmidtOrbit ρ).Nonempty := ⟨f ρ, ρ, mem_schmidtOrbit_self ρ, rfl⟩
  obtain ⟨σ₁, hσ₁, hmin⟩ := hc.sInf_mem hne
  obtain ⟨σ₂, hσ₂, hmax⟩ := hc.sSup_mem hne
  exact ⟨⟨σ₁, hσ₁, hmin⟩, ⟨σ₂, hσ₂, hmax⟩⟩

/-- **Non-local magic bounds** (Section 4, Eq. 27, lines 503–506):
$m^{\mathrm{NL}}(\rho) \le \bar{f}(\rho) \le M^{\mathrm{NL}}(\rho)$. -/
theorem nonLocalMagicMin_le_schmidtOrbitAvg_le_nonLocalMagicMax {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {f : Matrix (m × n) (m × n) ℂ → ℝ}
    (hf : Continuous f) (ρ : Matrix (m × n) (m × n) ℂ) :
    nonLocalMagicMin f ρ ≤ schmidtOrbitAvg f ρ ∧ schmidtOrbitAvg f ρ ≤ nonLocalMagicMax f ρ := by
  let _ : SecondCountableTopology (Matrix.unitaryGroup m ℂ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix m m ℂ)).secondCountableTopology
  have hc : IsCompact (f '' schmidtOrbit ρ) := (isCompact_schmidtOrbit ρ).image hf
  have hint : Integrable (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      f (bipartiteUnitaryConj p.1 p.2 ρ))
      ((TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup n ℂ))) := by
    rw [← haarProb_prod_eq (Matrix.unitaryGroup m ℂ) (Matrix.unitaryGroup n ℂ)]
    exact TauCeti.integrable_continuousMap _ ⟨_, hf.comp (continuous_bipartiteUnitaryConj ρ)⟩
  have hlo : ∀ p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ,
      nonLocalMagicMin f ρ ≤ f (bipartiteUnitaryConj p.1 p.2 ρ) := fun p ↦
    csInf_le hc.bddBelow ⟨bipartiteUnitaryConj p.1 p.2 ρ,
      (mem_schmidtOrbit_iff ρ _).mpr ⟨p.1, p.2, rfl⟩, rfl⟩
  have hhi : ∀ p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ,
      f (bipartiteUnitaryConj p.1 p.2 ρ) ≤ nonLocalMagicMax f ρ := fun p ↦
    le_csSup hc.bddAbove ⟨bipartiteUnitaryConj p.1 p.2 ρ,
      (mem_schmidtOrbit_iff ρ _).mpr ⟨p.1, p.2, rfl⟩, rfl⟩
  have hconst (c : ℝ) :
      (∫ _p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ, c
        ∂((TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).prod
          (TauCeti.haarProb (Matrix.unitaryGroup n ℂ)))) = c := by
    rw [integral_const, probReal_univ, one_smul]
  rw [schmidtOrbitAvg_def]
  exact ⟨by simpa [hconst] using integral_mono (integrable_const _) hint hlo,
    by simpa [hconst] using integral_mono hint (integrable_const _) hhi⟩

private noncomputable def kronQubitUnitary {nA nB : ℕ}
    (UA : Matrix.unitaryGroup (QubitIdx nA) ℂ) (UB : Matrix.unitaryGroup (QubitIdx nB) ℂ) :
    Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ :=
  ⟨bipartiteTensor UA.1 UB.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext x y
    have hct : (bipartiteTensor UA.1 UB.1)ᴴ = bipartiteTensor UA.1ᴴ UB.1ᴴ := by
      ext a b; simp [Matrix.conjTranspose_apply, bipartiteTensor_apply, star_mul']
    have hmul : bipartiteTensor UA.1 UB.1 * bipartiteTensor UA.1ᴴ UB.1ᴴ =
        bipartiteTensor (UA.1 * UA.1ᴴ) (UB.1 * UB.1ᴴ) := by
      rw [bipartiteTensor_def, bipartiteTensor_def, bipartiteTensor_def, Matrix.reindex_apply,
        Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_mul_equiv _ _ _ (qubitSplitEquiv nA nB), ← Matrix.mul_kronecker_mul]
    rw [hct, hmul, show UA.1 * UA.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp UA.2,
      show UB.1 * UB.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp UB.2]
    simp only [bipartiteTensor_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · have hne : (qubitSplitEquiv nA nB x).1 ≠ (qubitSplitEquiv nA nB y).1 ∨
          (qubitSplitEquiv nA nB x).2 ≠ (qubitSplitEquiv nA nB y).2 := by
        by_contra! hall; exact h ((qubitSplitEquiv nA nB).injective (Prod.ext hall.1 hall.2))
      rcases hne with h1 | h2
      · simp [h, h1]
      · simp [h, h2]⟩

private lemma reindex_bipartiteTensor_kron {nA nB : ℕ}
    (UA : Matrix.unitaryGroup (QubitIdx nA) ℂ) (UB : Matrix.unitaryGroup (QubitIdx nB) ℂ)
    (ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    Matrix.reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB)
      (unitaryConj (kronQubitUnitary UA UB) ρ) =
      bipartiteUnitaryConj UA UB
        (Matrix.reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB) ρ) := by
  let e := qubitSplitEquiv nA nB
  have h1 : Matrix.reindex e e (kronQubitUnitary UA UB : Matrix _ _ ℂ) = UA.1 ⊗ₖ UB.1 := by
    ext i j; simp [e, kronQubitUnitary, Matrix.reindex_apply, bipartiteTensor_apply]
  have h2 : Matrix.reindex e e (kronQubitUnitary UA UB : Matrix _ _ ℂ)ᴴ =
      (UA.1 ⊗ₖ UB.1)ᴴ := by
    ext i j; simp [e, kronQubitUnitary, Matrix.reindex_apply, bipartiteTensor_apply, star_mul']
  rw [unitaryConj_def, bipartiteUnitaryConj_def, Matrix.reindex_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
  change Matrix.reindex e e (kronQubitUnitary UA UB : Matrix _ _ ℂ) * Matrix.reindex e e ρ *
    Matrix.reindex e e (kronQubitUnitary UA UB : Matrix _ _ ℂ)ᴴ = _
  rw [h1, h2]

/-- **Haar orbital-averaging / conditional expectation factorization law** (Section 4, Eqs. 18, 21,
24):
integrating $M_{\mathrm{lin}}(U_{AB} \rho_0 U_{AB}^\dagger)\,h(E_{\mathrm{lin}}(U_{AB} \rho_0
U_{AB}^\dagger))$ against the full Haar measure equals integrating
$\bar{M}(U_{AB} \rho_0 U_{AB}^\dagger)\,h(E_{\mathrm{lin}}(U_{AB} \rho_0 U_{AB}^\dagger))$. -/
theorem haarIntegral_linearStabilizerEntropy_mul_eq_schmidtOrbitAvgM (nA nB : ℕ)
    (ρ₀ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ)
    {h : ℝ → ℝ} (hh : Measurable h) (hbdd : ∃ C : ℝ, ∀ x, |h x| ≤ C) :
    let toBip := Matrix.reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB)
    (∫ U_AB : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      linearStabilizerEntropy (unitaryConj U_AB ρ₀) *
        h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀)))
      ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) =
    ∫ U_AB : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      schmidtOrbitAvgM (toBip (unitaryConj U_AB ρ₀)) *
        h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀)))
      ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ) := by
  intro toBip
  rcases hbdd with ⟨C, hC⟩
  let G := Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ
  let K := Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ
  let _ : SecondCountableTopology G :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : G → Matrix _ _ ℂ)).secondCountableTopology
  let _ : SecondCountableTopology (Matrix.unitaryGroup (QubitIdx nA) ℂ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix _ _ ℂ)).secondCountableTopology
  have hK_cont : Continuous (fun p : K ↦ kronQubitUnitary p.1 p.2) := by
    refine Continuous.subtype_mk (continuous_matrix fun x y ↦ ?_) _
    simp only [bipartiteTensor_apply]
    exact ((continuous_subtype_val.comp continuous_fst).matrix_elem _ _).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_elem _ _)
  have hU_cont : Continuous (fun q : K × G ↦
      unitaryConj (kronQubitUnitary q.1.1 q.1.2 * q.2) ρ₀) := by
    have hmul : Continuous (fun q : K × G ↦
        ((kronQubitUnitary q.1.1 q.1.2 * q.2 : G) : Matrix _ _ ℂ)) :=
      ((continuous_subtype_val.comp (hK_cont.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).congr fun _ ↦ rfl
    exact ((hmul.mul continuous_const).mul hmul.matrix_conjTranspose).congr fun q ↦
      (unitaryConj_def _ ρ₀).symm
  have hF_int : Integrable (Function.uncurry fun (p : K) (U_AB : G) ↦
      bipartiteStabilizerEntropy nA nB
          (bipartiteUnitaryConj p.1 p.2 (toBip (unitaryConj U_AB ρ₀))) *
        h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀))))
      ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ) |>.prod
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).prod
          (TauCeti.haarProb G)) := by
    have hcont1 : Continuous (fun q : K × G ↦
        bipartiteStabilizerEntropy nA nB
          (bipartiteUnitaryConj q.1.1 q.1.2 (toBip (unitaryConj q.2 ρ₀)))) := by
      have hconj : Continuous (fun q : K × G ↦
          bipartiteUnitaryConj q.1.1 q.1.2 (toBip (unitaryConj q.2 ρ₀))) := by
        have hEq : ∀ q : K × G,
            bipartiteUnitaryConj q.1.1 q.1.2 (toBip (unitaryConj q.2 ρ₀)) =
              toBip (unitaryConj (kronQubitUnitary q.1.1 q.1.2 * q.2) ρ₀) := fun q ↦ by
          rw [unitaryConj_mul, reindex_bipartiteTensor_kron]
        exact (continuous_matrix fun i j ↦
          hU_cont.matrix_elem _ _).congr fun q ↦ (hEq q).symm
      exact (continuous_bipartiteStabilizerEntropy nA nB).comp hconj
    have hmeas2 : AEStronglyMeasurable (fun q : K × G ↦
        h (linearEntanglementEntropy (toBip (unitaryConj q.2 ρ₀))))
        ((TauCeti.haarProb K).prod (TauCeti.haarProb G)) := by
      have hU2 : Continuous (fun q : K × G ↦ toBip (unitaryConj q.2 ρ₀)) := by
        have hc : Continuous (fun U : G ↦ unitaryConj U ρ₀) :=
          ((continuous_subtype_val.mul continuous_const).mul
            continuous_subtype_val.matrix_conjTranspose).congr fun U ↦ (unitaryConj_def U ρ₀).symm
        exact (continuous_matrix fun i j ↦ hc.matrix_elem _ _).comp continuous_snd
      exact (hh.comp
        (continuous_linearEntanglementEntropy.comp hU2).measurable).aestronglyMeasurable
    have hg_int : Integrable (fun q : K × G ↦
        bipartiteStabilizerEntropy nA nB
          (bipartiteUnitaryConj q.1.1 q.1.2 (toBip (unitaryConj q.2 ρ₀))))
        ((TauCeti.haarProb K).prod (TauCeti.haarProb G)) := by
      rw [← haarProb_prod_eq K G]
      exact TauCeti.integrable_continuousMap _ ⟨_, hcont1⟩
    rw [← haarProb_prod_eq (Matrix.unitaryGroup (QubitIdx nA) ℂ)
      (Matrix.unitaryGroup (QubitIdx nB) ℂ)]
    exact (hg_int.bdd_mul hmeas2
      (Filter.Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hC _)).congr
      (Filter.Eventually.of_forall fun q ↦ mul_comm _ _)
  have hshift (p : K) :
      (∫ U_AB : G, linearStabilizerEntropy (unitaryConj U_AB ρ₀) *
          h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀))) ∂TauCeti.haarProb G) =
        ∫ U_AB : G, bipartiteStabilizerEntropy nA nB
            (bipartiteUnitaryConj p.1 p.2 (toBip (unitaryConj U_AB ρ₀))) *
          h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀))) ∂TauCeti.haarProb G := by
    rw [← integral_mul_left_eq_self (fun U_AB : G ↦
      linearStabilizerEntropy (unitaryConj U_AB ρ₀) *
        h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀)))) (kronQubitUnitary p.1 p.2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U_AB ↦ ?_)
    dsimp only
    have hbip : toBip (unitaryConj (kronQubitUnitary p.1 p.2 * U_AB) ρ₀) =
        bipartiteUnitaryConj p.1 p.2 (toBip (unitaryConj U_AB ρ₀)) := by
      rw [unitaryConj_mul, reindex_bipartiteTensor_kron]
    have hM : linearStabilizerEntropy (unitaryConj (kronQubitUnitary p.1 p.2 * U_AB) ρ₀) =
        bipartiteStabilizerEntropy nA nB
          (bipartiteUnitaryConj p.1 p.2 (toBip (unitaryConj U_AB ρ₀))) := by
      rw [← hbip, bipartiteStabilizerEntropy_def]
      congr 1; ext i j; simp [toBip, Matrix.reindex_apply]
    have hE : linearEntanglementEntropy (toBip (unitaryConj (kronQubitUnitary p.1 p.2 * U_AB) ρ₀)) =
        linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀)) := by
      rw [hbip, bipartiteUnitaryConj_def, linearEntanglementEntropy_kronecker_unitaryConj]
    rw [hM, hE]
  have hconst_int :
      (∫ p : K, ∫ U_AB : G, bipartiteStabilizerEntropy nA nB
          (bipartiteUnitaryConj p.1 p.2 (toBip (unitaryConj U_AB ρ₀))) *
          h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀)))
          ∂TauCeti.haarProb G
          ∂((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
            (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ)))) =
        ∫ _p : K, (∫ U_AB : G, linearStabilizerEntropy (unitaryConj U_AB ρ₀) *
            h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀))) ∂TauCeti.haarProb G)
          ∂((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
            (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hshift p).symm)
  calc (∫ U_AB : G, linearStabilizerEntropy (unitaryConj U_AB ρ₀) *
        h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀))) ∂TauCeti.haarProb G)
      = ∫ p : K, ∫ U_AB : G, bipartiteStabilizerEntropy nA nB
          (bipartiteUnitaryConj p.1 p.2 (toBip (unitaryConj U_AB ρ₀))) *
          h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀)))
          ∂TauCeti.haarProb G
          ∂((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
            (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))) := by
        rw [hconst_int, integral_const, probReal_univ, one_smul]
    _ = ∫ U_AB : G, ∫ p : K, bipartiteStabilizerEntropy nA nB
          (bipartiteUnitaryConj p.1 p.2 (toBip (unitaryConj U_AB ρ₀))) *
          h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀)))
          ∂((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
            (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ)))
          ∂TauCeti.haarProb G :=
        integral_integral_swap hF_int
    _ = ∫ U_AB : G, schmidtOrbitAvgM (toBip (unitaryConj U_AB ρ₀)) *
          h (linearEntanglementEntropy (toBip (unitaryConj U_AB ρ₀))) ∂TauCeti.haarProb G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U_AB ↦ ?_)
        dsimp only
        rw [integral_mul_const, schmidtOrbitAvgM_def, schmidtOrbitAvg_def]

/-! ### Part 2: 4-Copy Bipartite Pauli-$Q$ Factorization and Schmidt Reference Traces -/

/-- Canonical copy-splitting equivalence `(Fin k → m × n) ≃ (Fin k → m) × (Fin k → n)`. -/
@[nolint defsWithUnderscore]
def bipartiteCopyEquiv (m n : Type*) (k : ℕ) : (Fin k → m × n) ≃ (Fin k → m) × (Fin k → n) where
  toFun v := (fun r ↦ (v r).1, fun r ↦ (v r).2)
  invFun pq r := (pq.1 r, pq.2 r)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `bipartiteCopyEquiv`. -/
lemma bipartiteCopyEquiv_def (m n : Type*) (k : ℕ) (v : Fin k → m × n) :
    bipartiteCopyEquiv m n k v = (fun r ↦ (v r).1, fun r ↦ (v r).2) := by rfl

/-- Inverse evaluation of `bipartiteCopyEquiv`. -/
@[simp, grind =]
lemma bipartiteCopyEquiv_symm_apply (m n : Type*) (k : ℕ)
    (pq : (Fin k → m) × (Fin k → n)) (r : Fin k) :
    (bipartiteCopyEquiv m n k).symm pq r = (pq.1 r, pq.2 r) := by rfl

/-- Copy-splitting equivalence for $(n_A + n_B)$-qubit 4-copy indices. -/
@[nolint defsWithUnderscore]
def qubitCopySplitEquiv (nA nB : ℕ) :
    (Fin 4 → QubitIdx (nA + nB)) ≃ (Fin 4 → QubitIdx nA) × (Fin 4 → QubitIdx nB) :=
  (Equiv.piCongrRight fun _ ↦ qubitSplitEquiv nA nB).trans
    (bipartiteCopyEquiv (QubitIdx nA) (QubitIdx nB) 4)

/-- Definitional unfolding of `qubitCopySplitEquiv`. -/
lemma qubitCopySplitEquiv_def (nA nB : ℕ) (v : Fin 4 → QubitIdx (nA + nB)) :
    qubitCopySplitEquiv nA nB v =
      (fun r ↦ (qubitSplitEquiv nA nB (v r)).1, fun r ↦ (qubitSplitEquiv nA nB (v r)).2) := by rfl

/-- Inverse evaluation of `qubitCopySplitEquiv`. -/
@[simp, grind =]
lemma qubitCopySplitEquiv_symm_apply (nA nB : ℕ)
    (pq : (Fin 4 → QubitIdx nA) × (Fin 4 → QubitIdx nB)) (r : Fin 4) :
    (qubitCopySplitEquiv nA nB).symm pq r = (qubitSplitEquiv nA nB).symm (pq.1 r, pq.2 r) := by rfl

/-- Factorization of the 4-copy Pauli operator $Q$ across a bipartition:
$\mathrm{reindex}(Q_{n_A + n_B}) = Q_{n_A} \otimes Q_{n_B}$. -/
theorem pauliQ_bipartite_eq (nA nB : ℕ) :
    Matrix.reindex (qubitCopySplitEquiv nA nB) (qubitCopySplitEquiv nA nB) (pauliQ (nA + nB)) =
      pauliQ nA ⊗ₖ pauliQ nB := by
  ext ⟨v₁, u₁⟩ ⟨v₂, u₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pauliQ_def,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerPower_apply, smul_eq_mul,
    qubitCopySplitEquiv_symm_apply]
  rw [show ((4 : ℂ) ^ (nA + nB))⁻¹ = ((4 : ℂ) ^ nA)⁻¹ * ((4 : ℂ) ^ nB)⁻¹ by
      rw [pow_add, mul_inv]]
  have heq :
      ∑ α : PauliLabel (nA + nB),
        ∏ r : Fin 4, pauliString α ((qubitSplitEquiv nA nB).symm (v₁ r, u₁ r))
          ((qubitSplitEquiv nA nB).symm (v₂ r, u₂ r)) =
      ∑ p : PauliLabel nA × PauliLabel nB,
        (∏ r : Fin 4, pauliString p.1 (v₁ r) (v₂ r)) *
          ∏ r : Fin 4, pauliString p.2 (u₁ r) (u₂ r) := by
    refine Fintype.sum_equiv (pauliLabelSplitEquiv nA nB) _ _ fun α ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [pauliString_eq_bipartiteTensor α, bipartiteTensor_apply]
    simp
  rw [heq, Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma trace_reindex_eq {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : Matrix m m ℂ) : (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun i ↦ A i i

private lemma reindex_bipartiteKron_mul_conj {nA nB : ℕ}
    (UA : Matrix.unitaryGroup (QubitIdx nA) ℂ) (UB : Matrix.unitaryGroup (QubitIdx nB) ℂ)
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    Matrix.reindex (qubitCopySplitEquiv nA nB) (qubitCopySplitEquiv nA nB)
      ((Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm
        (bipartiteUnitaryConj UA UB ρ)).kroneckerPower (Fin 4)) =
      (UA.1.kroneckerPower (Fin 4) ⊗ₖ UB.1.kroneckerPower (Fin 4)) *
        Matrix.reindex (bipartiteCopyEquiv _ _ 4) (bipartiteCopyEquiv _ _ 4)
          (ρ.kroneckerPower (Fin 4)) *
        (UA.1.kroneckerPower (Fin 4) ⊗ₖ UB.1.kroneckerPower (Fin 4))ᴴ := by
  let eB := bipartiteCopyEquiv (QubitIdx nA) (QubitIdx nB) 4
  have h1 : ∀ M : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ,
      Matrix.reindex (qubitCopySplitEquiv nA nB) (qubitCopySplitEquiv nA nB)
        ((Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm M).kroneckerPower
          (Fin 4)) =
        Matrix.reindex eB eB (M.kroneckerPower (Fin 4)) := fun M ↦ by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [eB, Matrix.reindex_apply, Matrix.kroneckerPower_apply]
  have h2 : Matrix.reindex eB eB ((bipartiteUnitaryConj UA UB ρ).kroneckerPower (Fin 4)) =
      Matrix.reindex eB eB (((UA.1 ⊗ₖ UB.1).kroneckerPower (Fin 4)) * ρ.kroneckerPower (Fin 4) *
        ((UA.1 ⊗ₖ UB.1)ᴴ).kroneckerPower (Fin 4)) := by
    rw [bipartiteUnitaryConj_def, Matrix.kroneckerPower_mul, Matrix.kroneckerPower_mul]
  have hkron (A : Matrix (QubitIdx nA) (QubitIdx nA) ℂ)
      (B : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) :
      Matrix.reindex eB eB ((A ⊗ₖ B).kroneckerPower (Fin 4)) =
        A.kroneckerPower (Fin 4) ⊗ₖ B.kroneckerPower (Fin 4) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [eB, Matrix.reindex_apply, Matrix.kroneckerPower_apply, Matrix.kroneckerMap_apply,
      Finset.prod_mul_distrib]
  have hct : ((UA.1 ⊗ₖ UB.1)ᴴ).kroneckerPower (Fin 4) =
      ((UA.1 ⊗ₖ UB.1).kroneckerPower (Fin 4))ᴴ := by
    ext x y; simp [Matrix.conjTranspose_apply, Matrix.kroneckerPower_apply, star_prod]
  have hre_ct (M : Matrix (Fin 4 → QubitIdx nA × QubitIdx nB)
      (Fin 4 → QubitIdx nA × QubitIdx nB) ℂ) :
      Matrix.reindex eB eB Mᴴ = (Matrix.reindex eB eB M)ᴴ := by
    ext a b; rfl
  rw [h1, h2, Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv _ _ _ eB.symm,
    ← Matrix.submatrix_mul_equiv _ _ _ eB.symm]
  change Matrix.reindex eB eB ((UA.1 ⊗ₖ UB.1).kroneckerPower (Fin 4)) *
      Matrix.reindex eB eB (ρ.kroneckerPower (Fin 4)) *
      Matrix.reindex eB eB (((UA.1 ⊗ₖ UB.1)ᴴ).kroneckerPower (Fin 4)) = _
  rw [hct, hre_ct, hkron]

private noncomputable def traceKronLeftCLM {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (N : Matrix n n ℂ) (R : Matrix (m × n) (m × n) ℂ) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ ((M ⊗ₖ N) * R).trace
      map_add' := fun A B ↦ by
        rw [show (A + B) ⊗ₖ N = A ⊗ₖ N + B ⊗ₖ N from Matrix.add_kronecker A B N,
          add_mul, Matrix.trace_add]
      map_smul' := fun c A ↦ by
        rw [show (c • A) ⊗ₖ N = c • (A ⊗ₖ N) from Matrix.smul_kronecker c A N,
          Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
    (∑ a₁ : m, ∑ a₂ : m, ∑ b₁ : n, ∑ b₂ : n, ‖N b₁ b₂‖ * ‖R (a₂, b₂) (a₁, b₁)‖)
    fun M ↦ by
      have hexp : ((M ⊗ₖ N) * R).trace = ∑ a₁ : m, ∑ a₂ : m, ∑ b₁ : n, ∑ b₂ : n,
          M a₁ a₂ * (N b₁ b₂ * R (a₂, b₂) (a₁, b₁)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
          Finset.sum_congr rfl fun b₂ _ ↦ by ring
      change ‖((M ⊗ₖ N) * R).trace‖ ≤ _
      rw [hexp, Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b₂ _ ↦ ?_
      rw [norm_mul, norm_mul, mul_comm ‖M a₁ a₂‖]
      exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_l2_opNorm M a₁ a₂)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private noncomputable def traceKronRightCLM {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m m ℂ) (R : Matrix (m × n) (m × n) ℂ) :
    Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun N ↦ ((M ⊗ₖ N) * R).trace
      map_add' := fun A B ↦ by
        rw [show M ⊗ₖ (A + B) = M ⊗ₖ A + M ⊗ₖ B from Matrix.kronecker_add M A B,
          add_mul, Matrix.trace_add]
      map_smul' := fun c A ↦ by
        rw [show M ⊗ₖ (c • A) = c • (M ⊗ₖ A) from Matrix.kronecker_smul c M A,
          Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
    (∑ a₁ : m, ∑ a₂ : m, ∑ b₁ : n, ∑ b₂ : n, ‖M a₁ a₂‖ * ‖R (a₂, b₂) (a₁, b₁)‖)
    fun N ↦ by
      have hexp : ((M ⊗ₖ N) * R).trace = ∑ a₁ : m, ∑ a₂ : m, ∑ b₁ : n, ∑ b₂ : n,
          N b₁ b₂ * (M a₁ a₂ * R (a₂, b₂) (a₁, b₁)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
          Finset.sum_congr rfl fun b₂ _ ↦ by ring
      change ‖((M ⊗ₖ N) * R).trace‖ ≤ _
      rw [hexp, Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a₂ _ ↦ ?_
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun b₂ _ ↦ ?_
      rw [norm_mul, norm_mul, mul_comm ‖N b₁ b₂‖]
      exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_l2_opNorm N b₁ b₂)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact 4-copy bipartite Pauli-$Q$ Haar integral in the permutation basis $S_4 \times S_4$
via `haarTensorTwirl_pauliQ`. -/
theorem haarIntegral_trace_pauliQ_bipartiteUnitaryConj (nA nB : ℕ)
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    (∫ p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ,
      (pauliQ (nA + nB) * (Matrix.reindex (qubitSplitEquiv nA nB).symm
        (qubitSplitEquiv nA nB).symm (bipartiteUnitaryConj p.1 p.2 ρ)).kroneckerPower
          (Fin 4)).trace
      ∂((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ)))) =
      ∑ π : Equiv.Perm (Fin 4), ∑ σ : Equiv.Perm (Fin 4),
        pauliQTwirlCoeff ((2 : ℂ) ^ nA) π * pauliQTwirlCoeff ((2 : ℂ) ^ nB) σ *
          ((permOp (QubitIdx nA) π ⊗ₖ permOp (QubitIdx nB) σ) *
            Matrix.reindex (bipartiteCopyEquiv (QubitIdx nA) (QubitIdx nB) 4)
              (bipartiteCopyEquiv (QubitIdx nA) (QubitIdx nB) 4)
              (ρ.kroneckerPower (Fin 4))).trace := by
  let _ : SecondCountableTopology (Matrix.unitaryGroup (QubitIdx nA) ℂ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix _ _ ℂ)).secondCountableTopology
  let eB := bipartiteCopyEquiv (QubitIdx nA) (QubitIdx nB) 4
  let R := Matrix.reindex eB eB (ρ.kroneckerPower (Fin 4))
  let conj4 {m : Type} [Fintype m] [DecidableEq m] (U : Matrix.unitaryGroup m ℂ)
      (O : Matrix (Fin 4 → m) (Fin 4 → m) ℂ) : Matrix (Fin 4 → m) (Fin 4 → m) ℂ :=
    Matrix.piKronecker (fun _ : Fin 4 ↦ U.1) * O *
      (Matrix.piKronecker (fun _ : Fin 4 ↦ U.1))ᴴ
  have hre_tr (p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ) :
      (pauliQ (nA + nB) * (Matrix.reindex (qubitSplitEquiv nA nB).symm
        (qubitSplitEquiv nA nB).symm (bipartiteUnitaryConj p.1 p.2 ρ)).kroneckerPower
          (Fin 4)).trace =
      ((conj4 p.1⁻¹ (pauliQ nA) ⊗ₖ conj4 p.2⁻¹ (pauliQ nB)) * R).trace := by
    rw [← trace_reindex_eq (qubitCopySplitEquiv nA nB), Matrix.reindex_apply,
      ← Matrix.submatrix_mul_equiv _ _ _ (qubitCopySplitEquiv nA nB).symm]
    change (Matrix.reindex (qubitCopySplitEquiv nA nB) (qubitCopySplitEquiv nA nB)
        (pauliQ (nA + nB)) *
      Matrix.reindex (qubitCopySplitEquiv nA nB) (qubitCopySplitEquiv nA nB)
        ((Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm
          (bipartiteUnitaryConj p.1 p.2 ρ)).kroneckerPower (Fin 4))).trace = _
    rw [pauliQ_bipartite_eq, reindex_bipartiteKron_mul_conj]
    let PA := p.1.1.kroneckerPower (Fin 4)
    let PB := p.2.1.kroneckerPower (Fin 4)
    have hinvA : Matrix.piKronecker (fun _ : Fin 4 ↦ (p.1⁻¹ : Matrix.unitaryGroup _ ℂ).1) =
        PAᴴ := by
      ext v u; simp [PA, Matrix.piKronecker_apply, Matrix.kroneckerPower_apply,
        Matrix.conjTranspose_apply, show ((p.1⁻¹ : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) =
          p.1.1ᴴ from rfl, star_prod]
    have hinvB : Matrix.piKronecker (fun _ : Fin 4 ↦ (p.2⁻¹ : Matrix.unitaryGroup _ ℂ).1) =
        PBᴴ := by
      ext v u; simp [PB, Matrix.piKronecker_apply, Matrix.kroneckerPower_apply,
        Matrix.conjTranspose_apply, show ((p.2⁻¹ : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) =
          p.2.1ᴴ from rfl, star_prod]
    have hc4A : conj4 p.1⁻¹ (pauliQ nA) = PAᴴ * pauliQ nA * PA := by
      dsimp only [conj4]; rw [hinvA, Matrix.conjTranspose_conjTranspose]
    have hc4B : conj4 p.2⁻¹ (pauliQ nB) = PBᴴ * pauliQ nB * PB := by
      dsimp only [conj4]; rw [hinvB, Matrix.conjTranspose_conjTranspose]
    calc ((pauliQ nA ⊗ₖ pauliQ nB) * ((PA ⊗ₖ PB) * R * (PA ⊗ₖ PB)ᴴ)).trace
        = (((pauliQ nA ⊗ₖ pauliQ nB) * ((PA ⊗ₖ PB) * R)) * (PAᴴ ⊗ₖ PBᴴ)).trace := by
            rw [Matrix.conjTranspose_kronecker,
              ← Matrix.mul_assoc (pauliQ nA ⊗ₖ pauliQ nB)]
      _ = ((PAᴴ ⊗ₖ PBᴴ) * ((pauliQ nA ⊗ₖ pauliQ nB) * ((PA ⊗ₖ PB) * R))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((PAᴴ * pauliQ nA * PA) ⊗ₖ (PBᴴ * pauliQ nB * PB)) * R).trace := by
            rw [← Matrix.mul_assoc (pauliQ nA ⊗ₖ pauliQ nB) (PA ⊗ₖ PB) R,
              ← Matrix.mul_assoc (PAᴴ ⊗ₖ PBᴴ)
                ((pauliQ nA ⊗ₖ pauliQ nB) * (PA ⊗ₖ PB)) R,
              ← Matrix.mul_assoc (PAᴴ ⊗ₖ PBᴴ) (pauliQ nA ⊗ₖ pauliQ nB) (PA ⊗ₖ PB),
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = ((conj4 p.1⁻¹ (pauliQ nA) ⊗ₖ conj4 p.2⁻¹ (pauliQ nB)) * R).trace := by
            rw [hc4A, hc4B]
  have hcont_p : Continuous (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
      Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
      ((conj4 p.1⁻¹ (pauliQ nA) ⊗ₖ conj4 p.2⁻¹ (pauliQ nB)) * R).trace) := by
    have hA : Continuous (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
        Matrix.unitaryGroup (QubitIdx nB) ℂ ↦ conj4 p.1⁻¹ (pauliQ nA)) :=
      (Matrix.continuous_unitaryGroup_piKronecker_conj 4 (pauliQ nA)).comp
        (continuous_inv.comp continuous_fst)
    have hB : Continuous (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
        Matrix.unitaryGroup (QubitIdx nB) ℂ ↦ conj4 p.2⁻¹ (pauliQ nB)) :=
      (Matrix.continuous_unitaryGroup_piKronecker_conj 4 (pauliQ nB)).comp
        (continuous_inv.comp continuous_snd)
    exact ((hA.matrix_kronecker hB).mul continuous_const).matrix_trace
  simp_rw [hre_tr]
  have hint_p : Integrable (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
      Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
      ((conj4 p.1⁻¹ (pauliQ nA) ⊗ₖ conj4 p.2⁻¹ (pauliQ nB)) * R).trace)
      ((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))) := by
    rw [← haarProb_prod_eq (Matrix.unitaryGroup (QubitIdx nA) ℂ)
      (Matrix.unitaryGroup (QubitIdx nB) ℂ)]
    exact TauCeti.integrable_continuousMap _ ⟨_, hcont_p⟩
  rw [integral_prod _ hint_p]
  have hinner (UA : Matrix.unitaryGroup (QubitIdx nA) ℂ) :
      (∫ UB : Matrix.unitaryGroup (QubitIdx nB) ℂ,
        ((conj4 UA⁻¹ (pauliQ nA) ⊗ₖ conj4 UB⁻¹ (pauliQ nB)) * R).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ)) =
        ((conj4 UA⁻¹ (pauliQ nA) ⊗ₖ Matrix.haarTensorTwirl 4 (pauliQ nB)) * R).trace := by
    let L := traceKronRightCLM (conj4 UA⁻¹ (pauliQ nA)) R
    have hintB := (Matrix.integrable_unitaryGroup_piKronecker_conj 4 (pauliQ nB)).comp_inv
    change (∫ UB, L (conj4 UB⁻¹ (pauliQ nB)) ∂TauCeti.haarProb _) = _
    rw [L.integral_comp_comm hintB]
    rw [Matrix.integral_unitaryGroup_inv (fun U ↦ conj4 U (pauliQ nB)), Matrix.haarTensorTwirl_def]
    rfl
  simp_rw [hinner]
  have houter :
      (∫ UA : Matrix.unitaryGroup (QubitIdx nA) ℂ,
        ((conj4 UA⁻¹ (pauliQ nA) ⊗ₖ Matrix.haarTensorTwirl 4 (pauliQ nB)) * R).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)) =
        ((Matrix.haarTensorTwirl 4 (pauliQ nA) ⊗ₖ Matrix.haarTensorTwirl 4 (pauliQ nB)) *
          R).trace := by
    let L := traceKronLeftCLM (Matrix.haarTensorTwirl 4 (pauliQ nB)) R
    have hintA := (Matrix.integrable_unitaryGroup_piKronecker_conj 4 (pauliQ nA)).comp_inv
    change (∫ UA, L (conj4 UA⁻¹ (pauliQ nA)) ∂TauCeti.haarProb _) = _
    rw [L.integral_comp_comm hintA]
    rw [Matrix.integral_unitaryGroup_inv (fun U ↦ conj4 U (pauliQ nA)), Matrix.haarTensorTwirl_def]
    rfl
  have hsum_kron (s : Finset (Equiv.Perm (Fin 4)))
      (f : Equiv.Perm (Fin 4) → Matrix (Fin 4 → QubitIdx nA) (Fin 4 → QubitIdx nA) ℂ)
      (B : Matrix (Fin 4 → QubitIdx nB) (Fin 4 → QubitIdx nB) ℂ) :
      (∑ π ∈ s, f π) ⊗ₖ B = ∑ π ∈ s, f π ⊗ₖ B := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hkron_sum (s : Finset (Equiv.Perm (Fin 4)))
      (A : Matrix (Fin 4 → QubitIdx nA) (Fin 4 → QubitIdx nA) ℂ)
      (g : Equiv.Perm (Fin 4) → Matrix (Fin 4 → QubitIdx nB) (Fin 4 → QubitIdx nB) ℂ) :
      A ⊗ₖ (∑ σ ∈ s, g σ) = ∑ σ ∈ s, A ⊗ₖ g σ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [houter, haarTensorTwirl_pauliQ nA, haarTensorTwirl_pauliQ nB, hsum_kron,
    Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [hkron_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

end Papers.arxiv_2501_19261
