module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20576.NormalFormFirstOrder
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Second-Order Normal Form Correction `Z_2` and Forcing Functional `F_2`

This module formalizes the second-order Birkhoff normal-form forcing functional
`F_2 = L_{G_1} H_1 + (1 / 2) L_{G_1}^2 H_0` and the second-order normal-form Hamiltonian
correction `Z_2 = ⟨F_2⟩` for the rescaled Klein--Gordon--Wave (KGW) system on
`BirkhoffPhaseSpace E` under standard Lean axioms (`arXiv:2504.20576v2`, Marangon, Ponno, and
Zanelli):

1. **Algebraic homological reduction of `F_2`**: using the first-order homological equation
   `L_{G_1} H_0 = Z_1 - H_1`, `L_{G_1}^2 H_0 = L_{G_1}(Z_1 - H_1)` reduces `F_2` to
   `(1 / 2) L_{G_1}(H_1 + Z_1)`.
2. **Explicit Poisson-bracket computation of `L_{G_1}(H_1 + Z_1)` and `F_2`**: derivation of the
   full 13-term Schwartz integral representation `kgwF2_eq_explicit` and global variational
   differentiability `hasVarGrad_kgwF2`.
3. **Phase-homogeneous decomposition, `Z_2 = ⟨F_2⟩`, and `{F_2}`**: decomposition of `F_2` into
   harmonic-oscillator phase degrees `0`, `±2`, and `±4`, yielding the 5-term normal-form
   correction `kgwZ2_eq_explicit`, the 8-term mean-zero deviation `flowDev_kgwF2_eq`, the
   averaging shortcut identities `flowAvg_lieDeriv_kgwG1_kgwZ1 = 0` and
   `Z_2 = (1 / 2) ⟨L_{G_1} H_1⟩ = (1 / 2) ⟨L_{G_1} {H_1}⟩`, the four-component variational
   gradient `varGradAt_kgwZ2`, reality `isRealSymplecticGrad_varGradAt_kgwZ2`, and `{Z_2, h} = 0`.

## Main declarations

- `Papers.«arxiv-2504.20576».kgwF2`, `Papers.«arxiv-2504.20576».lieDeriv_kgwG1_sq_kgwH0`,
  `Papers.«arxiv-2504.20576».kgwF2_eq_half_add_half`,
  `Papers.«arxiv-2504.20576».kgwF2_eq_half_lieDeriv_add`
- `Papers.«arxiv-2504.20576».lieDeriv_kgwG1_kgwH1_add_kgwZ1_eq`,
  `Papers.«arxiv-2504.20576».kgwF2_eq_explicit`,
  `Papers.«arxiv-2504.20576».hasVarGrad_kgwF2`
- `Papers.«arxiv-2504.20576».kgwZ2`, `Papers.«arxiv-2504.20576».kgwZ2Explicit`,
  `Papers.«arxiv-2504.20576».kgwF2OscNeg2`, `Papers.«arxiv-2504.20576».kgwF2OscPos2`,
  `Papers.«arxiv-2504.20576».kgwF2OscNeg4`, `Papers.«arxiv-2504.20576».kgwF2OscPos4`,
  `Papers.«arxiv-2504.20576».kgwF2_eq_phase_decomp`,
  `Papers.«arxiv-2504.20576».kgwZ2_eq_explicit`,
  `Papers.«arxiv-2504.20576».flowDev_kgwF2_eq`
- `Papers.«arxiv-2504.20576».flowAvg_lieDeriv_kgwG1_kgwZ1`,
  `Papers.«arxiv-2504.20576».kgwZ2_eq_half_flowAvg_lieDeriv_kgwH1`,
  `Papers.«arxiv-2504.20576».kgwZ2_eq_half_flowAvg_lieDeriv_flowDev`
- `Papers.«arxiv-2504.20576».hasVarGradAt_kgwZ2`, `Papers.«arxiv-2504.20576».hasVarGrad_kgwZ2`,
  `Papers.«arxiv-2504.20576».varGradAt_kgwZ2`,
  `Papers.«arxiv-2504.20576».isRealSymplecticGrad_varGradAt_kgwZ2`,
  `Papers.«arxiv-2504.20576».fieldPoissonBracket_kgwZ2_kgwH`,
  `Papers.«arxiv-2504.20576».lieDeriv_kgwH_kgwZ2`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 3, Theorem 1 (`\label{thm:normalForm}`, `\eqref{eq:Zdef_mainRes}`, lines 445--457) and
  Subsection 3.2 (`\label{sec:secondHamEq}`, lines 559--577): definitions of `F_2`, `Z_2`, explicit
  formula for `Z_2`, and variational derivatives of `Z_2`.
- Subsection 4.3 (`\eqref{eq:KGW_secondOrdHomol}`, lines 827--871) and Subsection 4.4.1
  (lines 885--891): algebraic simplification of `F_2`, shortcut averaging identities, explicit
  13-term formula for `F_2`, 5-term formula for `Z_2`, and 8-term formula for `\delta F_2`.
- Appendix B (`\label{sec:app_LG1PoissonBrackets}`, lines 1059--1131): detailed Poisson-bracket
  computation of `L_{G_1}(H_1 + \langle H_1 \rangle)` and `F_2`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian Topology

section SecondOrderCorrection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Definition and Algebraic Reduction of `F_2` -/

/-- Second-order normal-form forcing functional `F_2 := L_{G_1} H_1 + (1 / 2) L_{G_1}^2 H_0` on
`BirkhoffPhaseSpace E`. -/
def kgwF2 : BirkhoffPhaseSpace E → ℂ :=
  lieDeriv kgwG1 kgwH1 + (1 / 2 : ℂ) • ((lieDeriv kgwG1)^[2] kgwH0)

/-- Definitional expansion of `kgwF2`. -/
theorem kgwF2_def :
    kgwF2 (E := E) = lieDeriv kgwG1 kgwH1 + (1 / 2 : ℂ) • ((lieDeriv kgwG1)^[2] kgwH0) := by rfl

/-- Pointwise evaluation of `kgwF2`. -/
@[simp] theorem kgwF2_apply (w : BirkhoffPhaseSpace E) :
    kgwF2 w = lieDeriv kgwG1 kgwH1 w + (1 / 2 : ℂ) * ((lieDeriv kgwG1)^[2] kgwH0) w := by rfl

/-- Reduction of the iterated Lie derivative `L_{G_1}^2 H_0` via the first-order homological
equation `L_{G_1} H_0 = Z_1 - H_1`. -/
theorem lieDeriv_kgwG1_sq_kgwH0 :
    ((lieDeriv kgwG1)^[2] (kgwH0 (E := E))) = lieDeriv kgwG1 (kgwZ1 - kgwH1) := by
  change lieDeriv kgwG1 (lieDeriv kgwG1 kgwH0) = lieDeriv kgwG1 (kgwZ1 - kgwH1)
  rw [lieDeriv_kgwG1_kgwH0]

/-- Split half-sum representation `F_2 = (1 / 2) L_{G_1} H_1 + (1 / 2) L_{G_1} Z_1`. -/
theorem kgwF2_eq_half_add_half :
    kgwF2 (E := E) = (1 / 2 : ℂ) • lieDeriv kgwG1 kgwH1 + (1 / 2 : ℂ) • lieDeriv kgwG1 kgwZ1 := by
  ext w
  rw [kgwF2_apply, lieDeriv_kgwG1_sq_kgwH0,
    lieDeriv_sub_right kgwG1 hasVarGrad_kgwZ1 hasVarGrad_kgwH1 w]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Compact homological reduction `F_2 = (1 / 2) L_{G_1}(H_1 + Z_1)`. -/
theorem kgwF2_eq_half_lieDeriv_add :
    kgwF2 (E := E) = (1 / 2 : ℂ) • lieDeriv kgwG1 (kgwH1 + kgwZ1) := by
  ext w
  rw [kgwF2_eq_half_add_half]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lieDeriv_add_right kgwG1 hasVarGrad_kgwH1 hasVarGrad_kgwZ1 w]
  ring

/-! ### 2. Phase-Homogeneous Multilinear Schwartz Building Blocks -/

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_complex_smul (c : ℂ) (f : 𝓢(E, ℂ)) : Δ (c • f) = c • Δ f := by
  ext x
  simp [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), LineDeriv.lineDerivOp_smul,
    Finset.mul_sum]

private lemma integral_add_schwartz (f g : 𝓢(E, ℂ)) :
    (∫ x, f x) + (∫ x, g x) = ∫ x, (f + g) x :=
  (integral_add (μ := volume) f.integrable g.integrable).symm

private lemma integral_sub_schwartz (f g : 𝓢(E, ℂ)) :
    (∫ x, f x) - (∫ x, g x) = ∫ x, (f - g) x :=
  (integral_sub (μ := volume) f.integrable g.integrable).symm

private lemma const_mul_integral_schwartz (c : ℂ) (f : 𝓢(E, ℂ)) :
    c * (∫ x, f x) = ∫ x, (c • f) x := by
  rw [← integral_const_mul]; rfl

private structure PhaseExtractor (m : ℤ) where
  map : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)
  adj : 𝓢(E, ℂ) → VarGrad E
  hasAdj : HasBirkhoffAdjoint map adj
  phase : ∀ (s : ℝ) (w : BirkhoffPhaseSpace E),
    map (flowH s w) = Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) • map w

private def pePsi : PhaseExtractor (E := E) (-1) where
  map := birkhoffPsiLM
  adj f := ⟨f, 0, 0, 0⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPsiLM
  phase s w := by simp [flowH_fst]

private def pePsiConj : PhaseExtractor (E := E) 1 where
  map := birkhoffPsiConjLM
  adj f := ⟨0, f, 0, 0⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPsiConjLM
  phase s w := by
    rw [birkhoffPsiConjLM_apply, birkhoffPsiConjLM_apply, conjSchwartz_flowH_fst]; simp

private def pePhi : PhaseExtractor (E := E) 0 where
  map := birkhoffPhiLM
  adj f := ⟨0, 0, f, 0⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPhiLM
  phase s w := by simp

private def pePPhi : PhaseExtractor (E := E) 0 where
  map := birkhoffPPhiLM
  adj f := ⟨0, 0, 0, f⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPPhiLM
  phase s w := by simp

private def PhaseExtractor.laplacian {m : ℤ} (P : PhaseExtractor (E := E) m) :
    PhaseExtractor (E := E) m where
  map := schwartzLaplacianLM.comp P.map
  adj f := P.adj (Δ f)
  hasAdj := P.hasAdj.laplacian
  phase s w := by simp [P.phase s w, laplacian_complex_smul]

private def peLapPsi : PhaseExtractor (E := E) (-1) := pePsi.laplacian
private def peLapPsiConj : PhaseExtractor (E := E) 1 := pePsiConj.laplacian
private def peLapPhi : PhaseExtractor (E := E) 0 := pePhi.laplacian

private lemma exp_phase_add (m₁ m₂ : ℤ) (s : ℝ) :
    Complex.exp (Complex.I * (m₁ : ℂ) * (s : ℂ)) *
        Complex.exp (Complex.I * (m₂ : ℂ) * (s : ℂ)) =
      Complex.exp (Complex.I * ((m₁ + m₂ : ℤ) : ℂ) * (s : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma hasVarGrad_pe_mul₂ {m₁ m₂ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂) :
    HasVarGrad (fun w ↦ ∫ x, P₁.map w x * P₂.map w x) :=
  HasVarGrad.of_forall (hasVarGradAt_integral_mul₂ P₁.hasAdj P₂.hasAdj)

private lemma hasVarGrad_pe_mul₃ {m₁ m₂ m₃ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) :
    HasVarGrad (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x) :=
  HasVarGrad.of_forall (hasVarGradAt_integral_mul₃ P₁.hasAdj P₂.hasAdj P₃.hasAdj)

private lemma hasVarGrad_pe_mul₄ {m₁ m₂ m₃ m₄ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) (P₄ : PhaseExtractor (E := E) m₄) :
    HasVarGrad (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x * P₄.map w x) :=
  HasVarGrad.of_forall (hasVarGradAt_integral_mul₄ P₁.hasAdj P₂.hasAdj P₃.hasAdj P₄.hasAdj)

private lemma isPhaseHomogeneous_pe_mul₂ {m₁ m₂ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂) :
    IsPhaseHomogeneous (m₁ + m₂) (fun w ↦ ∫ x, P₁.map w x * P₂.map w x) := by
  rw [isPhaseHomogeneous_def]; intro s w
  rw [← integral_const_mul]; congr 1; ext x
  simp only [P₁.phase s w, P₂.phase s w, smul_apply, smul_eq_mul, ← exp_phase_add]; ring

private lemma isPhaseHomogeneous_pe_mul₂' {m₁ m₂ : ℤ} (m : ℤ) (hm : m₁ + m₂ = m)
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂) :
    IsPhaseHomogeneous m (fun w ↦ ∫ x, P₁.map w x * P₂.map w x) :=
  hm ▸ isPhaseHomogeneous_pe_mul₂ P₁ P₂

private lemma isPhaseHomogeneous_pe_mul₃ {m₁ m₂ m₃ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) :
    IsPhaseHomogeneous (m₁ + m₂ + m₃) (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x) := by
  rw [isPhaseHomogeneous_def]; intro s w
  rw [← integral_const_mul]; congr 1; ext x
  simp only [P₁.phase s w, P₂.phase s w, P₃.phase s w, smul_apply, smul_eq_mul,
    ← exp_phase_add]; ring

private lemma isPhaseHomogeneous_pe_mul₃' {m₁ m₂ m₃ : ℤ} (m : ℤ) (hm : m₁ + m₂ + m₃ = m)
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) :
    IsPhaseHomogeneous m (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x) :=
  hm ▸ isPhaseHomogeneous_pe_mul₃ P₁ P₂ P₃

private lemma isPhaseHomogeneous_pe_mul₄ {m₁ m₂ m₃ m₄ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) (P₄ : PhaseExtractor (E := E) m₄) :
    IsPhaseHomogeneous (m₁ + m₂ + m₃ + m₄)
      (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x * P₄.map w x) := by
  rw [isPhaseHomogeneous_def]; intro s w
  rw [← integral_const_mul]; congr 1; ext x
  simp only [P₁.phase s w, P₂.phase s w, P₃.phase s w, P₄.phase s w, smul_apply, smul_eq_mul,
    ← exp_phase_add]; ring

private lemma isPhaseHomogeneous_pe_mul₄' {m₁ m₂ m₃ m₄ : ℤ} (m : ℤ) (hm : m₁ + m₂ + m₃ + m₄ = m)
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) (P₄ : PhaseExtractor (E := E) m₄) :
    IsPhaseHomogeneous m
      (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x * P₄.map w x) :=
  hm ▸ isPhaseHomogeneous_pe_mul₄ P₁ P₂ P₃ P₄

/-! ### 3. Explicit Calculation of `L_{G_1}(H_1 + Z_1)` and `F_2` -/

private def dens1 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (Δ w.1) (conjSchwartz (Δ w.1))
private def dens2 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (ofRealSchwartz w.2.1)
    (schwartzMul (conjSchwartz w.1) (Δ w.1) + schwartzMul w.1 (Δ (conjSchwartz w.1)))
private def dens3 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (ofRealSchwartz w.2.2)
    (schwartzMul (conjSchwartz w.1) (Δ w.1) - schwartzMul w.1 (Δ (conjSchwartz w.1)))
private def dens4 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
    (schwartzMul w.1 (conjSchwartz w.1))
private def dens5 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (schwartzMul w.1 (conjSchwartz w.1)) (schwartzMul w.1 (conjSchwartz w.1))
private def dens6 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (Δ w.1) (Δ w.1) + schwartzMul (Δ (conjSchwartz w.1)) (Δ (conjSchwartz w.1))
private def dens7 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (schwartzMul w.1 (conjSchwartz w.1))
    (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
private def dens8 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (schwartzMul w.1 w.1) (schwartzMul w.1 w.1) +
    schwartzMul (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
      (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
private def dens9 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (ofRealSchwartz (Δ w.2.1))
    (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
private def dens10 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (ofRealSchwartz w.2.1)
    (schwartzMul w.1 (Δ w.1) + schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1)))
private def dens11 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
    (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
private def dens12 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (ofRealSchwartz w.2.2)
    (schwartzMul w.1 (Δ w.1) - schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1)))
private def dens13 (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.2))
    (schwartzMul w.1 w.1 - schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
private def densSqAdd (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
    (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))

private lemma varGradAt_kgwH1_add_kgwZ1_factor (w : BirkhoffPhaseSpace E) (x : E) :
    let m : ℂ := -Δ w.1 x + 2 * (w.2.1 x : ℂ) * w.1 x
    let mc : ℂ := -Δ (conjSchwartz w.1) x + 2 * (w.2.1 x : ℂ) * star (w.1 x)
    (varGradAt (kgwH1 + kgwZ1) w).dPsi x = mc + (1 / 2 : ℂ) * m ∧
      (varGradAt (kgwH1 + kgwZ1) w).dPsiConj x = m + (1 / 2 : ℂ) * mc ∧
      (varGradAt (kgwH1 + kgwZ1) w).dPhi x =
        -2 * (Δ w.2.1 x : ℂ) + 2 * (w.1 x * star (w.1 x)) +
          (1 / 2 : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) ∧
      (varGradAt (kgwH1 + kgwZ1) w).dPPhi x = 0 := by
  have hlap_add : Δ (w.1 + conjSchwartz w.1) x = Δ w.1 x + Δ (conjSchwartz w.1) x := by
    rw [← schwartzLaplacianLM_apply, map_add, schwartzLaplacianLM_apply,
      schwartzLaplacianLM_apply, add_apply]
  have hlap_phi : Δ (ofRealSchwartz w.2.1) x = (Δ w.2.1 x : ℂ) := by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  rw [varGradAt_add hasVarGrad_kgwH1 hasVarGrad_kgwZ1 w,
    (hasVarGradAt_kgwH1 w).varGradAt_eq, varGradAt_kgwZ1 w]
  refine ⟨?_, ?_, ?_, by simp⟩
  · simp only [VarGrad.add_dPsi, add_apply, smul_apply, schwartzMul_apply,
      ofRealSchwartz_apply, conjSchwartz_apply, hlap_add, smul_eq_mul]; ring
  · simp only [VarGrad.add_dPsiConj, add_apply, smul_apply, schwartzMul_apply,
      ofRealSchwartz_apply, conjSchwartz_apply, hlap_add, smul_eq_mul]; ring
  · simp only [VarGrad.add_dPhi, add_apply, smul_apply, neg_apply, schwartzMul_apply,
      conjSchwartz_apply, hlap_phi, smul_eq_mul]; ring

private lemma varGradAt_kgwG1_factor (w : BirkhoffPhaseSpace E) (x : E) :
    let m : ℂ := -Δ w.1 x + 2 * (w.2.1 x : ℂ) * w.1 x
    let mc : ℂ := -Δ (conjSchwartz w.1) x + 2 * (w.2.1 x : ℂ) * star (w.1 x)
    (varGradAt kgwG1 w).dPsi x = (Complex.I / 4) * m + (1 / 4 : ℂ) * (w.2.2 x : ℂ) * w.1 x ∧
      (varGradAt kgwG1 w).dPsiConj x =
        -(Complex.I / 4) * mc + (1 / 4 : ℂ) * (w.2.2 x : ℂ) * star (w.1 x) ∧
      (varGradAt kgwG1 w).dPhi x = (Complex.I / 4) * (w.1 x ^ 2 - star (w.1 x) ^ 2) ∧
      (varGradAt kgwG1 w).dPPhi x = (1 / 8 : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  rw [varGradAt_kgwG1 w]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [add_apply, sub_apply, smul_apply, schwartzMul_apply,
      ofRealSchwartz_apply, conjSchwartz_apply, smul_eq_mul]; ring)

private lemma int_dens6 (w : BirkhoffPhaseSpace E) :
    (∫ x, (Δ w.1 x ^ 2 + Δ (conjSchwartz w.1) x ^ 2)) = ∫ x, dens6 w x := by
  congr 1; ext x; simp [dens6, sq]
private lemma int_dens7 (w : BirkhoffPhaseSpace E) :
    (∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) = ∫ x, dens7 w x := by
  congr 1; ext x; simp [dens7, sq]
private lemma int_dens9 (w : BirkhoffPhaseSpace E) :
    (∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) = ∫ x, dens9 w x := by
  congr 1; ext x; simp [dens9, -ofRealSchwartz_laplacian, sq]
private lemma int_dens10 (w : BirkhoffPhaseSpace E) :
    (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) =
      ∫ x, dens10 w x := by congr 1; ext x; simp [dens10]
private lemma int_dens11 (w : BirkhoffPhaseSpace E) :
    (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2)) = ∫ x, dens11 w x := by
  congr 1; ext x; simp [dens11, sq]
private lemma int_dens12 (w : BirkhoffPhaseSpace E) :
    (∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) =
      ∫ x, dens12 w x := by congr 1; ext x; simp [dens12]
private lemma int_dens13 (w : BirkhoffPhaseSpace E) :
    (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) =
      ∫ x, dens13 w x := by congr 1; ext x; simp [dens13, sq]

/-- Explicit Poisson-bracket formula for `L_{G_1}(H_1 + Z_1) = {H_1 + Z_1, G_1}`. -/
theorem lieDeriv_kgwG1_kgwH1_add_kgwZ1_eq (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwG1 (kgwH1 + kgwZ1) w =
      (-(1 / 4 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
        ((1 / 4 : ℂ) * ∫ x, (Δ w.1 x ^ 2 + Δ (conjSchwartz w.1) x ^ 2)) +
        (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        ((Complex.I / 4) *
          ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
        ((Complex.I / 2) *
          ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        ((1 / 4 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
        ((1 / 4 : ℂ) * ∫ x, Δ w.1 x * star (Δ w.1 x)) +
        ((1 / 2 : ℂ) *
          ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) +
        ((Complex.I / 8) *
          ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) -
        (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) +
        ((1 / 16 : ℂ) * ∫ x, (w.1 x ^ 2 + star (w.1 x) ^ 2) ^ 2) := by
  have heq1 : (∫ x, Δ w.1 x * star (Δ w.1 x)) = ∫ x, dens1 w x := by
    congr 1; ext x; simp [dens1, -conjSchwartz_laplacian]
  have heq2 : (∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) =
      ∫ x, dens2 w x := by congr 1; ext x; simp [dens2]
  have heq3 : (∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) =
      ∫ x, dens3 w x := by congr 1; ext x; simp [dens3]
  have heq4 : (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) = ∫ x, dens4 w x := by
    congr 1; ext x; simp [dens4, sq]
  have heqSq : (∫ x, (w.1 x ^ 2 + star (w.1 x) ^ 2) ^ 2) = ∫ x, densSqAdd w x := by
    congr 1; ext x; simp [densSqAdd, sq]
  rw [lieDeriv_apply, fieldPoissonBracket_def, int_dens9, int_dens6, int_dens10, int_dens12,
    int_dens11, int_dens13, int_dens7, heq1, heq2, heq3, heq4, heqSq]
  simp only [const_mul_integral_schwartz, integral_add_schwartz, integral_sub_schwartz]
  congr 1; ext x
  obtain ⟨hA1, hA2, hA3, hA4⟩ := varGradAt_kgwH1_add_kgwZ1_factor w x
  obtain ⟨hG1, hG2, hG3, hG4⟩ := varGradAt_kgwG1_factor w x
  have hstar_lap : star (Δ w.1 x) = Δ (conjSchwartz w.1) x := by
    rw [← conjSchwartz_apply, conjSchwartz_laplacian]
  rw [hA1, hA2, hA3, hA4, hG1, hG2, hG3, hG4]
  simp only [dens1, dens2, dens3, dens4, dens6, dens7, dens9, dens10, dens11, dens12, dens13,
    densSqAdd, add_apply, sub_apply, smul_apply, schwartzMul_apply,
    ofRealSchwartz_apply, conjSchwartz_apply, hstar_lap, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- Explicit 13-term Schwartz integral formula for the second-order forcing functional `kgwF2`,
collecting the five phase-invariant terms followed by the eight oscillating terms. -/
theorem kgwF2_eq_explicit (w : BirkhoffPhaseSpace E) :
    kgwF2 w =
      (-(1 / 8 : ℂ) * ∫ x, Δ w.1 x * star (Δ w.1 x)) +
      ((1 / 4 : ℂ) *
        ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) +
      ((Complex.I / 16) *
        ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) -
      ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) +
      ((1 / 16 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) ^ 2) -
      ((1 / 8 : ℂ) * ∫ x, (Δ w.1 x ^ 2 + Δ (conjSchwartz w.1) x ^ 2)) +
      ((1 / 8 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
      ((1 / 32 : ℂ) * ∫ x, (w.1 x ^ 4 + star (w.1 x) ^ 4)) -
      ((1 / 8 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
      ((1 / 2 : ℂ) *
        ∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) -
      ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
      ((Complex.I / 8) *
        ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) +
      ((Complex.I / 4) *
        ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) := by
  have hquart : (∫ x, (w.1 x ^ 2 + star (w.1 x) ^ 2) ^ 2) =
      (2 : ℂ) * (∫ x, (w.1 x * star (w.1 x)) ^ 2) + ∫ x, (w.1 x ^ 4 + star (w.1 x) ^ 4) := by
    have h5 : (∫ x, (w.1 x * star (w.1 x)) ^ 2) = ∫ x, dens5 w x := by
      congr 1; ext x; simp [dens5, sq]
    have h8 : (∫ x, (w.1 x ^ 4 + star (w.1 x) ^ 4)) = ∫ x, dens8 w x := by
      congr 1; ext x; simp [dens8]; ring
    have hsq : (∫ x, (w.1 x ^ 2 + star (w.1 x) ^ 2) ^ 2) = ∫ x, densSqAdd w x := by
      congr 1; ext x; simp [densSqAdd, sq]
    rw [h5, h8, hsq, const_mul_integral_schwartz, integral_add_schwartz]
    congr 1; ext x; simp [densSqAdd, dens5, dens8]; ring
  rw [congrFun kgwF2_eq_half_lieDeriv_add w, Pi.smul_apply, smul_eq_mul,
    lieDeriv_kgwG1_kgwH1_add_kgwZ1_eq w, hquart]
  ring

/-- Explicit 7-term Schwartz integral formula for `L_{G_1} Z_1 = {Z_1, G_1}`. -/
theorem lieDeriv_kgwG1_kgwZ1_eq (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwG1 kgwZ1 w =
      (-(1 / 8 : ℂ) * ∫ x, (Δ w.1 x ^ 2 + Δ (conjSchwartz w.1) x ^ 2)) +
        ((1 / 8 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
        ((1 / 8 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
        ((1 / 2 : ℂ) *
          ∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
        ((Complex.I / 8) *
          ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) +
        ((Complex.I / 4) *
          ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) := by
  rw [lieDeriv_apply, fieldPoissonBracket_def, int_dens6, int_dens7, int_dens9, int_dens10,
    int_dens11, int_dens12, int_dens13]
  simp only [const_mul_integral_schwartz, integral_add_schwartz, integral_sub_schwartz]
  congr 1; ext x
  have hlap_phi : Δ (ofRealSchwartz w.2.1) x = (Δ w.2.1 x : ℂ) := by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  obtain ⟨hG1, hG2, hG3, hG4⟩ := varGradAt_kgwG1_factor w x
  rw [varGradAt_kgwZ1 w, hG1, hG2, hG3, hG4]
  simp only [dens6, dens7, dens9, dens10, dens11, dens12, dens13, add_apply, sub_apply,
    smul_apply, neg_apply, zero_apply, schwartzMul_apply, ofRealSchwartz_apply,
    conjSchwartz_apply, hlap_phi, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-! ### 4. Phase-Homogeneous Decomposition, `hasVarGrad_kgwF2`, and Second-Order Correction `Z_2` -/

/-- Explicit 5-term phase-invariant integral functional representing the degree-`0` component of
`kgwF2` (and hence `kgwZ2 = ⟨F_2⟩`). -/
def kgwZ2Explicit (w : BirkhoffPhaseSpace E) : ℂ :=
  (-(1 / 8 : ℂ) * ∫ x, Δ w.1 x * star (Δ w.1 x)) +
    ((1 / 4 : ℂ) *
      ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) +
    ((Complex.I / 16) *
      ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) -
    ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) +
    ((1 / 16 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) ^ 2)

/-- Definitional expansion of `kgwZ2Explicit`. -/
theorem kgwZ2Explicit_def (w : BirkhoffPhaseSpace E) :
    kgwZ2Explicit w =
      (-(1 / 8 : ℂ) * ∫ x, Δ w.1 x * star (Δ w.1 x)) +
        ((1 / 4 : ℂ) *
          ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) +
        ((Complex.I / 16) *
          ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) -
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) +
        ((1 / 16 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) ^ 2) := by rfl

/-- Phase-homogeneous component of `kgwF2` of harmonic-oscillator degree `-2`. -/
def kgwF2OscNeg2 (w : BirkhoffPhaseSpace E) : ℂ :=
  (-(1 / 8 : ℂ) * ∫ x, Δ w.1 x ^ 2) +
    ((1 / 8 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * w.1 x ^ 2) -
    ((1 / 8 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * w.1 x ^ 2) +
    ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x)) -
    ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * w.1 x ^ 2) -
    ((Complex.I / 8) * ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x)) +
    ((Complex.I / 4) * ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * w.1 x ^ 2)

/-- Definitional expansion of `kgwF2OscNeg2`. -/
theorem kgwF2OscNeg2_def (w : BirkhoffPhaseSpace E) :
    kgwF2OscNeg2 w =
      (-(1 / 8 : ℂ) * ∫ x, Δ w.1 x ^ 2) +
        ((1 / 8 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * w.1 x ^ 2) -
        ((1 / 8 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * w.1 x ^ 2) +
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x)) -
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * w.1 x ^ 2) -
        ((Complex.I / 8) * ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x)) +
        ((Complex.I / 4) * ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * w.1 x ^ 2) := by rfl

/-- Phase-homogeneous component of `kgwF2` of harmonic-oscillator degree `+2`. -/
def kgwF2OscPos2 (w : BirkhoffPhaseSpace E) : ℂ :=
  (-(1 / 8 : ℂ) * ∫ x, Δ (conjSchwartz w.1) x ^ 2) +
    ((1 / 8 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * star (w.1 x) ^ 2) -
    ((1 / 8 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * star (w.1 x) ^ 2) +
    ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ (conjSchwartz w.1) x)) -
    ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * star (w.1 x) ^ 2) +
    ((Complex.I / 8) * ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ (conjSchwartz w.1) x)) -
    ((Complex.I / 4) * ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * star (w.1 x) ^ 2)

/-- Definitional expansion of `kgwF2OscPos2`. -/
theorem kgwF2OscPos2_def (w : BirkhoffPhaseSpace E) :
    kgwF2OscPos2 w =
      (-(1 / 8 : ℂ) * ∫ x, Δ (conjSchwartz w.1) x ^ 2) +
        ((1 / 8 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * star (w.1 x) ^ 2) -
        ((1 / 8 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * star (w.1 x) ^ 2) +
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * star (w.1 x) ^ 2) +
        ((Complex.I / 8) * ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        ((Complex.I / 4) * ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * star (w.1 x) ^ 2) := by rfl

/-- Quartic phase-homogeneous component `(1 / 32) ∫ ψ⁴` of `kgwF2` of degree `-4`. -/
def kgwF2OscNeg4 (w : BirkhoffPhaseSpace E) : ℂ := (1 / 32 : ℂ) * ∫ x, w.1 x ^ 4

/-- Definitional expansion of `kgwF2OscNeg4`. -/
theorem kgwF2OscNeg4_def (w : BirkhoffPhaseSpace E) :
    kgwF2OscNeg4 w = (1 / 32 : ℂ) * ∫ x, w.1 x ^ 4 := by rfl

/-- Quartic phase-homogeneous component `(1 / 32) ∫ (ψ*)⁴` of `kgwF2` of degree `+4`. -/
def kgwF2OscPos4 (w : BirkhoffPhaseSpace E) : ℂ := (1 / 32 : ℂ) * ∫ x, star (w.1 x) ^ 4

/-- Definitional expansion of `kgwF2OscPos4`. -/
theorem kgwF2OscPos4_def (w : BirkhoffPhaseSpace E) :
    kgwF2OscPos4 w = (1 / 32 : ℂ) * ∫ x, star (w.1 x) ^ 4 := by rfl

private lemma kgwZ2Explicit_eq_pe_comb :
    kgwZ2Explicit (E := E) =
      (-(1 / 8 : ℂ)) • (fun w ↦ ∫ x, peLapPsi.map w x * peLapPsiConj.map w x) +
        (1 / 4 : ℂ) • (fun w ↦ ∫ x, pePhi.map w x * pePsiConj.map w x * peLapPsi.map w x) +
        (1 / 4 : ℂ) • (fun w ↦ ∫ x, pePhi.map w x * pePsi.map w x * peLapPsiConj.map w x) +
        (Complex.I / 16) •
          (fun w ↦ ∫ x, pePPhi.map w x * pePsiConj.map w x * peLapPsi.map w x) -
        (Complex.I / 16) •
          (fun w ↦ ∫ x, pePPhi.map w x * pePsi.map w x * peLapPsiConj.map w x) -
        (1 / 2 : ℂ) •
          (fun w ↦ ∫ x, pePhi.map w x * pePhi.map w x * pePsi.map w x * pePsiConj.map w x) +
        (1 / 16 : ℂ) •
          (fun w ↦ ∫ x, pePsi.map w x * pePsiConj.map w x * pePsi.map w x * pePsiConj.map w x) := by
  ext w
  have hstar_lap : ∀ x, star (Δ w.1 x) = Δ (conjSchwartz w.1) x := fun x ↦ by
    rw [← conjSchwartz_apply, conjSchwartz_laplacian]
  have h2 : (∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) =
      (∫ x, pePhi.map w x * pePsiConj.map w x * peLapPsi.map w x) +
        ∫ x, pePhi.map w x * pePsi.map w x * peLapPsiConj.map w x := by
    simpa [pePhi, pePsi, pePsiConj, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian, mul_add,
      mul_assoc] using (integral_add_schwartz
        (schwartzMul (ofRealSchwartz w.2.1) (schwartzMul (conjSchwartz w.1) (Δ w.1)))
        (schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (Δ (conjSchwartz w.1))))).symm
  have h3 : (∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) =
      (∫ x, pePPhi.map w x * pePsiConj.map w x * peLapPsi.map w x) -
        ∫ x, pePPhi.map w x * pePsi.map w x * peLapPsiConj.map w x := by
    simpa [pePPhi, pePsi, pePsiConj, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian, mul_sub,
      mul_assoc] using (integral_sub_schwartz
        (schwartzMul (ofRealSchwartz w.2.2) (schwartzMul (conjSchwartz w.1) (Δ w.1)))
        (schwartzMul (ofRealSchwartz w.2.2) (schwartzMul w.1 (Δ (conjSchwartz w.1))))).symm
  rw [kgwZ2Explicit_def, h2, h3]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pePsi, pePsiConj, pePhi,
    pePPhi, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian, LinearMap.comp_apply,
    schwartzLaplacianLM_apply, birkhoffPsiLM_apply, birkhoffPsiConjLM_apply, birkhoffPhiLM_apply,
    birkhoffPPhiLM_apply, conjSchwartz_apply, ofRealSchwartz_apply, hstar_lap, sq]
  have h4 : (∫ x, (w.2.1 x : ℂ) * (w.2.1 x : ℂ) * (w.1 x * star (w.1 x))) =
      ∫ x, (w.2.1 x : ℂ) * (w.2.1 x : ℂ) * w.1 x * star (w.1 x) := by congr 1; ext x; ring
  have h5 : (∫ x, (w.1 x * star (w.1 x)) * (w.1 x * star (w.1 x))) =
      ∫ x, w.1 x * star (w.1 x) * w.1 x * star (w.1 x) := by congr 1; ext x; ring
  rw [h4, h5]; ring

private lemma kgwF2OscNeg2_eq_pe_comb :
    kgwF2OscNeg2 (E := E) =
      (-(1 / 8 : ℂ)) • (fun w ↦ ∫ x, peLapPsi.map w x * peLapPsi.map w x) +
        (1 / 8 : ℂ) •
          (fun w ↦ ∫ x, pePsi.map w x * pePsiConj.map w x * pePsi.map w x * pePsi.map w x) -
        (1 / 8 : ℂ) • (fun w ↦ ∫ x, peLapPhi.map w x * pePsi.map w x * pePsi.map w x) +
        (1 / 2 : ℂ) • (fun w ↦ ∫ x, pePhi.map w x * pePsi.map w x * peLapPsi.map w x) -
        (1 / 2 : ℂ) •
          (fun w ↦ ∫ x, pePhi.map w x * pePhi.map w x * pePsi.map w x * pePsi.map w x) -
        (Complex.I / 8) • (fun w ↦ ∫ x, pePPhi.map w x * pePsi.map w x * peLapPsi.map w x) +
        (Complex.I / 4) •
          (fun w ↦ ∫ x, pePhi.map w x * pePPhi.map w x * pePsi.map w x * pePsi.map w x) := by
  ext w
  have hlap_phi : ∀ x, Δ (ofRealSchwartz w.2.1) x = (Δ w.2.1 x : ℂ) := fun x ↦ by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  simp only [kgwF2OscNeg2_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pePsi,
    pePsiConj, pePhi, pePPhi, peLapPsi, peLapPhi, PhaseExtractor.laplacian, LinearMap.comp_apply,
    schwartzLaplacianLM_apply, birkhoffPsiLM_apply, birkhoffPsiConjLM_apply, birkhoffPhiLM_apply,
    birkhoffPPhiLM_apply, conjSchwartz_apply, ofRealSchwartz_apply, hlap_phi, sq, mul_assoc]

private lemma kgwF2OscPos2_eq_pe_comb :
    kgwF2OscPos2 (E := E) =
      (-(1 / 8 : ℂ)) • (fun w ↦ ∫ x, peLapPsiConj.map w x * peLapPsiConj.map w x) +
        (1 / 8 : ℂ) • (fun w ↦
          ∫ x, pePsi.map w x * pePsiConj.map w x * pePsiConj.map w x * pePsiConj.map w x) -
        (1 / 8 : ℂ) • (fun w ↦ ∫ x, peLapPhi.map w x * pePsiConj.map w x * pePsiConj.map w x) +
        (1 / 2 : ℂ) • (fun w ↦ ∫ x, pePhi.map w x * pePsiConj.map w x * peLapPsiConj.map w x) -
        (1 / 2 : ℂ) •
          (fun w ↦ ∫ x, pePhi.map w x * pePhi.map w x * pePsiConj.map w x * pePsiConj.map w x) +
        (Complex.I / 8) •
          (fun w ↦ ∫ x, pePPhi.map w x * pePsiConj.map w x * peLapPsiConj.map w x) -
        (Complex.I / 4) • (fun w ↦
          ∫ x, pePhi.map w x * pePPhi.map w x * pePsiConj.map w x * pePsiConj.map w x) := by
  ext w
  have hlap_phi : ∀ x, Δ (ofRealSchwartz w.2.1) x = (Δ w.2.1 x : ℂ) := fun x ↦ by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  simp only [kgwF2OscPos2_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pePsi,
    pePsiConj, pePhi, pePPhi, peLapPsiConj, peLapPhi, PhaseExtractor.laplacian,
    LinearMap.comp_apply, schwartzLaplacianLM_apply, birkhoffPsiLM_apply, birkhoffPsiConjLM_apply,
    birkhoffPhiLM_apply, birkhoffPPhiLM_apply, conjSchwartz_apply, ofRealSchwartz_apply, hlap_phi,
    sq, mul_assoc]

private lemma kgwF2OscNeg4_eq_pe_comb :
    kgwF2OscNeg4 (E := E) =
      (1 / 32 : ℂ) •
        (fun w ↦ ∫ x, pePsi.map w x * pePsi.map w x * pePsi.map w x * pePsi.map w x) := by
  ext w; simp only [kgwF2OscNeg4_def, Pi.smul_apply, smul_eq_mul, pePsi, birkhoffPsiLM_apply]
  congr 1; congr 1; ext x; ring

private lemma kgwF2OscPos4_eq_pe_comb :
    kgwF2OscPos4 (E := E) =
      (1 / 32 : ℂ) • (fun w ↦
        ∫ x, pePsiConj.map w x * pePsiConj.map w x * pePsiConj.map w x * pePsiConj.map w x) := by
  ext w
  simp only [kgwF2OscPos4_def, Pi.smul_apply, smul_eq_mul, pePsiConj, birkhoffPsiConjLM_apply,
    conjSchwartz_apply]
  congr 1; congr 1; ext x; ring

/-- `kgwZ2Explicit` is phase-invariant (`IsPhaseHomogeneous 0`) under `flowH`. -/
theorem isPhaseHomogeneous_kgwZ2Explicit :
    IsPhaseHomogeneous 0 (kgwZ2Explicit (E := E)) := by
  rw [kgwZ2Explicit_eq_pe_comb]
  have h1 := isPhaseHomogeneous_pe_mul₂' (E := E) 0 (by decide) peLapPsi peLapPsiConj
  have h2 := isPhaseHomogeneous_pe_mul₃' (E := E) 0 (by decide) pePhi pePsiConj peLapPsi
  have h3 := isPhaseHomogeneous_pe_mul₃' (E := E) 0 (by decide) pePhi pePsi peLapPsiConj
  have h4 := isPhaseHomogeneous_pe_mul₃' (E := E) 0 (by decide) pePPhi pePsiConj peLapPsi
  have h5 := isPhaseHomogeneous_pe_mul₃' (E := E) 0 (by decide) pePPhi pePsi peLapPsiConj
  have h6 := isPhaseHomogeneous_pe_mul₄' (E := E) 0 (by decide) pePhi pePhi pePsi pePsiConj
  have h7 := isPhaseHomogeneous_pe_mul₄' (E := E) 0 (by decide) pePsi pePsiConj pePsi pePsiConj
  exact ((((((h1.smul _).add (h2.smul _)).add (h3.smul _)).add (h4.smul _)).sub
    (h5.smul _)).sub (h6.smul _)).add (h7.smul _)

/-- Global Schwartz variational differentiability of `kgwZ2Explicit`. -/
theorem hasVarGrad_kgwZ2Explicit : HasVarGrad (kgwZ2Explicit (E := E)) := by
  rw [kgwZ2Explicit_eq_pe_comb]
  exact (((((((hasVarGrad_pe_mul₂ _ _).smul _).add ((hasVarGrad_pe_mul₃ _ _ _).smul _)).add
    ((hasVarGrad_pe_mul₃ _ _ _).smul _)).add ((hasVarGrad_pe_mul₃ _ _ _).smul _)).sub
    ((hasVarGrad_pe_mul₃ _ _ _).smul _)).sub ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)).add
    ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)

/-- `kgwF2OscNeg2` is phase-homogeneous of degree `-2` under `flowH`. -/
theorem isPhaseHomogeneous_kgwF2OscNeg2 :
    IsPhaseHomogeneous (-2) (kgwF2OscNeg2 (E := E)) := by
  rw [kgwF2OscNeg2_eq_pe_comb]
  have h1 := isPhaseHomogeneous_pe_mul₂' (E := E) (-2) (by decide) peLapPsi peLapPsi
  have h2 := isPhaseHomogeneous_pe_mul₄' (E := E) (-2) (by decide) pePsi pePsiConj pePsi pePsi
  have h3 := isPhaseHomogeneous_pe_mul₃' (E := E) (-2) (by decide) peLapPhi pePsi pePsi
  have h4 := isPhaseHomogeneous_pe_mul₃' (E := E) (-2) (by decide) pePhi pePsi peLapPsi
  have h5 := isPhaseHomogeneous_pe_mul₄' (E := E) (-2) (by decide) pePhi pePhi pePsi pePsi
  have h6 := isPhaseHomogeneous_pe_mul₃' (E := E) (-2) (by decide) pePPhi pePsi peLapPsi
  have h7 := isPhaseHomogeneous_pe_mul₄' (E := E) (-2) (by decide) pePhi pePPhi pePsi pePsi
  exact ((((((h1.smul _).add (h2.smul _)).sub (h3.smul _)).add (h4.smul _)).sub
    (h5.smul _)).sub (h6.smul _)).add (h7.smul _)

/-- Global Schwartz variational differentiability of `kgwF2OscNeg2`. -/
theorem hasVarGrad_kgwF2OscNeg2 : HasVarGrad (kgwF2OscNeg2 (E := E)) := by
  rw [kgwF2OscNeg2_eq_pe_comb]
  exact (((((((hasVarGrad_pe_mul₂ _ _).smul _).add ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)).sub
    ((hasVarGrad_pe_mul₃ _ _ _).smul _)).add ((hasVarGrad_pe_mul₃ _ _ _).smul _)).sub
    ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)).sub ((hasVarGrad_pe_mul₃ _ _ _).smul _)).add
    ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)

/-- `kgwF2OscPos2` is phase-homogeneous of degree `+2` under `flowH`. -/
theorem isPhaseHomogeneous_kgwF2OscPos2 :
    IsPhaseHomogeneous 2 (kgwF2OscPos2 (E := E)) := by
  rw [kgwF2OscPos2_eq_pe_comb]
  have h1 := isPhaseHomogeneous_pe_mul₂' (E := E) 2 (by decide) peLapPsiConj peLapPsiConj
  have h2 := isPhaseHomogeneous_pe_mul₄' (E := E) 2 (by decide) pePsi pePsiConj pePsiConj pePsiConj
  have h3 := isPhaseHomogeneous_pe_mul₃' (E := E) 2 (by decide) peLapPhi pePsiConj pePsiConj
  have h4 := isPhaseHomogeneous_pe_mul₃' (E := E) 2 (by decide) pePhi pePsiConj peLapPsiConj
  have h5 := isPhaseHomogeneous_pe_mul₄' (E := E) 2 (by decide) pePhi pePhi pePsiConj pePsiConj
  have h6 := isPhaseHomogeneous_pe_mul₃' (E := E) 2 (by decide) pePPhi pePsiConj peLapPsiConj
  have h7 := isPhaseHomogeneous_pe_mul₄' (E := E) 2 (by decide) pePhi pePPhi pePsiConj pePsiConj
  exact ((((((h1.smul _).add (h2.smul _)).sub (h3.smul _)).add (h4.smul _)).sub
    (h5.smul _)).add (h6.smul _)).sub (h7.smul _)

/-- Global Schwartz variational differentiability of `kgwF2OscPos2`. -/
theorem hasVarGrad_kgwF2OscPos2 : HasVarGrad (kgwF2OscPos2 (E := E)) := by
  rw [kgwF2OscPos2_eq_pe_comb]
  exact (((((((hasVarGrad_pe_mul₂ _ _).smul _).add ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)).sub
    ((hasVarGrad_pe_mul₃ _ _ _).smul _)).add ((hasVarGrad_pe_mul₃ _ _ _).smul _)).sub
    ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)).add ((hasVarGrad_pe_mul₃ _ _ _).smul _)).sub
    ((hasVarGrad_pe_mul₄ _ _ _ _).smul _)

/-- `kgwF2OscNeg4` is phase-homogeneous of degree `-4` under `flowH`. -/
theorem isPhaseHomogeneous_kgwF2OscNeg4 :
    IsPhaseHomogeneous (-4) (kgwF2OscNeg4 (E := E)) := by
  rw [kgwF2OscNeg4_eq_pe_comb]
  exact (isPhaseHomogeneous_pe_mul₄' (-4) (by decide) pePsi pePsi pePsi pePsi).smul _

/-- Global Schwartz variational differentiability of `kgwF2OscNeg4`. -/
theorem hasVarGrad_kgwF2OscNeg4 : HasVarGrad (kgwF2OscNeg4 (E := E)) := by
  rw [kgwF2OscNeg4_eq_pe_comb]
  exact (hasVarGrad_pe_mul₄ pePsi pePsi pePsi pePsi).smul _

/-- `kgwF2OscPos4` is phase-homogeneous of degree `+4` under `flowH`. -/
theorem isPhaseHomogeneous_kgwF2OscPos4 :
    IsPhaseHomogeneous 4 (kgwF2OscPos4 (E := E)) := by
  rw [kgwF2OscPos4_eq_pe_comb]
  exact (isPhaseHomogeneous_pe_mul₄' 4 (by decide) pePsiConj pePsiConj pePsiConj pePsiConj).smul _

/-- Global Schwartz variational differentiability of `kgwF2OscPos4`. -/
theorem hasVarGrad_kgwF2OscPos4 : HasVarGrad (kgwF2OscPos4 (E := E)) := by
  rw [kgwF2OscPos4_eq_pe_comb]
  exact (hasVarGrad_pe_mul₄ pePsiConj pePsiConj pePsiConj pePsiConj).smul _

/-- Decomposition of `L_{G_1} Z_1` into its degree-`-2` and degree-`+2` components. -/
theorem lieDeriv_kgwG1_kgwZ1_eq_osc_sum :
    lieDeriv kgwG1 (kgwZ1 (E := E)) = kgwF2OscNeg2 + kgwF2OscPos2 := by
  ext w; rw [lieDeriv_kgwG1_kgwZ1_eq w]
  have h6 : (∫ x, (Δ w.1 x ^ 2 + Δ (conjSchwartz w.1) x ^ 2)) =
      (∫ x, Δ w.1 x ^ 2) + ∫ x, Δ (conjSchwartz w.1) x ^ 2 := by
    simpa [sq] using (integral_add_schwartz (schwartzMul (Δ w.1) (Δ w.1))
      (schwartzMul (Δ (conjSchwartz w.1)) (Δ (conjSchwartz w.1)))).symm
  have h7 : (∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) =
      (∫ x, (w.1 x * star (w.1 x)) * w.1 x ^ 2) +
        ∫ x, (w.1 x * star (w.1 x)) * star (w.1 x) ^ 2 := by
    simpa [sq, mul_add] using (integral_add_schwartz
      (schwartzMul (schwartzMul w.1 (conjSchwartz w.1)) (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul w.1 (conjSchwartz w.1))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))).symm
  have h9 : (∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) =
      (∫ x, (Δ w.2.1 x : ℂ) * w.1 x ^ 2) + ∫ x, (Δ w.2.1 x : ℂ) * star (w.1 x) ^ 2 := by
    simpa [← ofRealSchwartz_laplacian, sq, mul_add] using (integral_add_schwartz
      (schwartzMul (ofRealSchwartz (Δ w.2.1)) (schwartzMul w.1 w.1))
      (schwartzMul (ofRealSchwartz (Δ w.2.1))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))).symm
  have h10 : (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) =
      (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x)) +
        ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ (conjSchwartz w.1) x) := by
    simpa [mul_add] using (integral_add_schwartz
      (schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (Δ w.1)))
      (schwartzMul (ofRealSchwartz w.2.1)
        (schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1))))).symm
  have h11 : (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2)) =
      (∫ x, (w.2.1 x : ℂ) ^ 2 * w.1 x ^ 2) + ∫ x, (w.2.1 x : ℂ) ^ 2 * star (w.1 x) ^ 2 := by
    simpa [sq, mul_add] using (integral_add_schwartz
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
        (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))).symm
  have h12 : (∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) =
      (∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x)) -
        ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ (conjSchwartz w.1) x) := by
    simpa [mul_sub] using (integral_sub_schwartz
      (schwartzMul (ofRealSchwartz w.2.2) (schwartzMul w.1 (Δ w.1)))
      (schwartzMul (ofRealSchwartz w.2.2)
        (schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1))))).symm
  have h13 : (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) =
      (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * w.1 x ^ 2) -
        ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * star (w.1 x) ^ 2 := by
    simpa [sq, mul_sub] using (integral_sub_schwartz
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.2))
        (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.2))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))).symm
  rw [h6, h7, h9, h10, h11, h12, h13]
  simp only [Pi.add_apply, kgwF2OscNeg2_def, kgwF2OscPos2_def]; ring

/-- Decomposition of `kgwF2` into phase-homogeneous components of degrees `0`, `±2`, and `±4`. -/
theorem kgwF2_eq_phase_decomp :
    kgwF2 (E := E) =
      kgwZ2Explicit + ((kgwF2OscNeg2 + kgwF2OscPos2) + (kgwF2OscNeg4 + kgwF2OscPos4)) := by
  ext w
  have h8 : (∫ x, (w.1 x ^ 4 + star (w.1 x) ^ 4)) =
      (∫ x, w.1 x ^ 4) + ∫ x, star (w.1 x) ^ 4 := by
    let q1 : 𝓢(E, ℂ) := schwartzMul (schwartzMul w.1 w.1) (schwartzMul w.1 w.1)
    let q2 : 𝓢(E, ℂ) := schwartzMul (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
      (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
    have hp1 : (∫ x, w.1 x ^ 4) = ∫ x, q1 x := by congr 1; ext x; simp [q1]; ring
    have hp2 : (∫ x, star (w.1 x) ^ 4) = ∫ x, q2 x := by congr 1; ext x; simp [q2]; ring
    have hp3 : (∫ x, (w.1 x ^ 4 + star (w.1 x) ^ 4)) = ∫ x, (q1 + q2) x := by
      congr 1; ext x; simp [q1, q2]; ring
    rw [hp1, hp2, hp3, integral_add_schwartz]
  have hosc := congrFun (lieDeriv_kgwG1_kgwZ1_eq_osc_sum (E := E)) w
  rw [lieDeriv_kgwG1_kgwZ1_eq w] at hosc
  rw [kgwF2_eq_explicit w, h8]
  simp only [Pi.add_apply, kgwZ2Explicit_def, kgwF2OscNeg4_def, kgwF2OscPos4_def] at hosc ⊢
  linear_combination hosc

/-- Global Schwartz variational differentiability of `kgwF2`. -/
theorem hasVarGrad_kgwF2 : HasVarGrad (kgwF2 (E := E)) := by
  rw [kgwF2_eq_phase_decomp]
  exact hasVarGrad_kgwZ2Explicit.add
    ((hasVarGrad_kgwF2OscNeg2.add hasVarGrad_kgwF2OscPos2).add
      (hasVarGrad_kgwF2OscNeg4.add hasVarGrad_kgwF2OscPos4))

/-- Second-order normal-form Hamiltonian correction `Z_2 := ⟨F_2⟩` on `BirkhoffPhaseSpace E`. -/
def kgwZ2 : BirkhoffPhaseSpace E → ℂ := flowAvg kgwF2

/-- Definitional expansion of `kgwZ2`. -/
theorem kgwZ2_def : kgwZ2 (E := E) = flowAvg kgwF2 := by rfl

/-- Alias of `kgwZ2_def` expressing `kgwZ2` as the `flowH`-average of `kgwF2`. -/
theorem kgwZ2_eq_flowAvg : kgwZ2 (E := E) = flowAvg kgwF2 := by rfl

/-- Pointwise evaluation of `kgwZ2`. -/
@[simp] theorem kgwZ2_apply (w : BirkhoffPhaseSpace E) : kgwZ2 w = flowAvg kgwF2 w := by rfl

/-- Explicit 5-term Schwartz integral formula for the second-order normal-form correction
`Z_2 = ⟨F_2⟩`. -/
theorem kgwZ2_eq_explicit (w : BirkhoffPhaseSpace E) :
    kgwZ2 w =
      (-(1 / 8 : ℂ) * ∫ x, Δ w.1 x * star (Δ w.1 x)) +
        ((1 / 4 : ℂ) *
          ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ w.1 x + w.1 x * Δ (conjSchwartz w.1) x)) +
        ((Complex.I / 16) *
          ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * Δ w.1 x - w.1 x * Δ (conjSchwartz w.1) x)) -
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x * star (w.1 x))) +
        ((1 / 16 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) ^ 2) := by
  have h2 := hasVarGrad_kgwF2OscNeg2.add (E := E) hasVarGrad_kgwF2OscPos2
  have h4 := hasVarGrad_kgwF2OscNeg4.add (E := E) hasVarGrad_kgwF2OscPos4
  rw [kgwZ2_apply, kgwF2_eq_phase_decomp, flowAvg_add hasVarGrad_kgwZ2Explicit (h2.add h4) w,
    flowAvg_add h2 h4 w,
    flowAvg_add hasVarGrad_kgwF2OscNeg2 hasVarGrad_kgwF2OscPos2 w,
    flowAvg_add hasVarGrad_kgwF2OscNeg4 hasVarGrad_kgwF2OscPos4 w,
    congrFun isPhaseHomogeneous_kgwZ2Explicit.flowAvg_eq_self w,
    congrFun (isPhaseHomogeneous_kgwF2OscNeg2.flowAvg_eq_zero (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwF2OscPos2.flowAvg_eq_zero (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwF2OscNeg4.flowAvg_eq_zero (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwF2OscPos4.flowAvg_eq_zero (by decide)) w]
  simp [kgwZ2Explicit_def]

/-- Explicit 8-term Schwartz integral formula for the mean-zero deviation
`{F_2} = F_2 - ⟨F_2⟩`. -/
theorem flowDev_kgwF2_eq (w : BirkhoffPhaseSpace E) :
    flowDev kgwF2 w =
      (-(1 / 8 : ℂ) * ∫ x, (Δ w.1 x ^ 2 + Δ (conjSchwartz w.1) x ^ 2)) +
        ((1 / 8 : ℂ) * ∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
        ((1 / 32 : ℂ) * ∫ x, (w.1 x ^ 4 + star (w.1 x) ^ 4)) -
        ((1 / 8 : ℂ) * ∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
        ((1 / 2 : ℂ) *
          ∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        ((1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
        ((Complex.I / 8) *
          ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) +
        ((Complex.I / 4) *
          ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) := by
  rw [flowDev_apply, ← kgwZ2_apply, kgwF2_eq_explicit w, kgwZ2_eq_explicit w]
  ring

/-! ### 5. Shortcut Averaging Identities for `Z_2` -/

/-- Global Schwartz variational differentiability of `L_{G_1} Z_1`. -/
theorem hasVarGrad_lieDeriv_kgwG1_kgwZ1 :
    HasVarGrad (lieDeriv kgwG1 (kgwZ1 (E := E))) := by
  rw [lieDeriv_kgwG1_kgwZ1_eq_osc_sum]
  exact hasVarGrad_kgwF2OscNeg2.add hasVarGrad_kgwF2OscPos2

/-- Vanishing of the `flowH`-average `⟨L_{G_1} Z_1⟩ = 0` since `L_{G_1} Z_1` decomposes into
degree-`-2` and degree-`+2` phase-homogeneous components. -/
theorem flowAvg_lieDeriv_kgwG1_kgwZ1 :
    flowAvg (lieDeriv kgwG1 (kgwZ1 (E := E))) = 0 := by
  ext w
  rw [lieDeriv_kgwG1_kgwZ1_eq_osc_sum,
    flowAvg_add hasVarGrad_kgwF2OscNeg2 hasVarGrad_kgwF2OscPos2 w,
    congrFun (isPhaseHomogeneous_kgwF2OscNeg2.flowAvg_eq_zero (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwF2OscPos2.flowAvg_eq_zero (by decide)) w]
  simp

/-- Bracket-commutation identity `⟨{Z_1, G_1}⟩ = {Z_1, ⟨G_1⟩} = 0` reflecting zero mean of `G_1`. -/
theorem flowAvg_lieDeriv_kgwG1_kgwZ1_eq_bracket_flowAvg (w : BirkhoffPhaseSpace E) :
    flowAvg (lieDeriv kgwG1 kgwZ1) w = fieldPoissonBracket kgwZ1 (flowAvg kgwG1) w := by
  rw [congrFun flowAvg_lieDeriv_kgwG1_kgwZ1 w, flowAvg_kgwG1]
  exact (fieldPoissonBracket_const_right kgwZ1 0 w).symm

/-- Global Schwartz variational differentiability of `L_{G_1} H_1`. -/
theorem hasVarGrad_lieDeriv_kgwG1_kgwH1 :
    HasVarGrad (lieDeriv kgwG1 (kgwH1 (E := E))) := by
  have heq : lieDeriv kgwG1 (kgwH1 (E := E)) = (2 : ℂ) • kgwF2 - lieDeriv kgwG1 kgwZ1 := by
    ext w
    have h := congrFun (kgwF2_eq_half_add_half (E := E)) w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination -2 * h
  rw [heq]
  exact (hasVarGrad_kgwF2.smul 2).sub hasVarGrad_lieDeriv_kgwG1_kgwZ1

/-- Shortcut averaging identity `Z_2 = (1 / 2) ⟨L_{G_1} H_1⟩`. -/
theorem kgwZ2_eq_half_flowAvg_lieDeriv_kgwH1 :
    kgwZ2 (E := E) = (1 / 2 : ℂ) • flowAvg (lieDeriv kgwG1 kgwH1) := by
  ext w
  rw [kgwZ2_apply, kgwF2_eq_half_add_half,
    flowAvg_add (hasVarGrad_lieDeriv_kgwG1_kgwH1.smul (1 / 2 : ℂ))
      (hasVarGrad_lieDeriv_kgwG1_kgwZ1.smul (1 / 2 : ℂ)) w,
    flowAvg_smul, flowAvg_smul, congrFun flowAvg_lieDeriv_kgwG1_kgwZ1 w]
  simp

/-- Global Schwartz variational differentiability of `L_{G_1} {H_1}`. -/
theorem hasVarGrad_lieDeriv_kgwG1_flowDev_kgwH1 :
    HasVarGrad (lieDeriv kgwG1 (flowDev (kgwH1 (E := E)))) := by
  have hdev : flowDev (kgwH1 (E := E)) = kgwH1 - kgwZ1 := by ext u; simp [flowDev_apply]
  have heq : lieDeriv kgwG1 (flowDev (kgwH1 (E := E))) =
      lieDeriv kgwG1 kgwH1 - lieDeriv kgwG1 kgwZ1 := by
    ext w; rw [hdev, lieDeriv_sub_right kgwG1 hasVarGrad_kgwH1 hasVarGrad_kgwZ1 w, Pi.sub_apply]
  rw [heq]
  exact hasVarGrad_lieDeriv_kgwG1_kgwH1.sub hasVarGrad_lieDeriv_kgwG1_kgwZ1

/-- Shortcut averaging identity `Z_2 = (1 / 2) ⟨L_{G_1} {H_1}⟩`. -/
theorem kgwZ2_eq_half_flowAvg_lieDeriv_flowDev :
    kgwZ2 (E := E) = (1 / 2 : ℂ) • flowAvg (lieDeriv kgwG1 (flowDev kgwH1)) := by
  have hdev : flowDev (kgwH1 (E := E)) = kgwH1 - kgwZ1 := by ext u; simp [flowDev_apply]
  have heq : lieDeriv kgwG1 (flowDev (kgwH1 (E := E))) =
      lieDeriv kgwG1 kgwH1 - lieDeriv kgwG1 kgwZ1 := by
    ext w; rw [hdev, lieDeriv_sub_right kgwG1 hasVarGrad_kgwH1 hasVarGrad_kgwZ1 w, Pi.sub_apply]
  ext w
  rw [kgwZ2_eq_half_flowAvg_lieDeriv_kgwH1, heq]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [flowAvg_sub hasVarGrad_lieDeriv_kgwG1_kgwH1 hasVarGrad_lieDeriv_kgwG1_kgwZ1 w,
    congrFun flowAvg_lieDeriv_kgwG1_kgwZ1 w]
  simp

/-! ### 6. Variational Gradient, Reality, and Normal-Form Commutation of `Z_2` -/

/-- Pointwise Schwartz variational gradient of the second-order normal-form correction `kgwZ2`. -/
theorem hasVarGradAt_kgwZ2 (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwZ2
      ⟨conjSchwartz
          (-(1 / 8 : ℂ) • Δ (Δ w.1) +
            (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
              Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
            (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
              Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
            (1 / 2 : ℂ) •
              schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1)) w.1 +
            (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1)),
       -(1 / 8 : ℂ) • Δ (Δ w.1) +
          (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
            Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
          (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
            Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
          (1 / 2 : ℂ) •
            schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1)) w.1 +
          (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1),
       (1 / 4 : ℂ) •
          (schwartzMul (conjSchwartz w.1) (Δ w.1) + schwartzMul w.1 (Δ (conjSchwartz w.1))) -
          schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (conjSchwartz w.1)),
       (Complex.I / 16) •
          (schwartzMul (conjSchwartz w.1) (Δ w.1) - schwartzMul w.1 (Δ (conjSchwartz w.1)))⟩
      w := by
  have h1 := (hasVarGradAt_integral_mul₂ peLapPsi.hasAdj peLapPsiConj.hasAdj w).const_mul
    (-(1 / 8 : ℂ))
  have h2a := (hasVarGradAt_integral_mul₃ pePhi.hasAdj pePsiConj.hasAdj peLapPsi.hasAdj
    w).const_mul (1 / 4 : ℂ)
  have h2b := (hasVarGradAt_integral_mul₃ pePhi.hasAdj pePsi.hasAdj peLapPsiConj.hasAdj
    w).const_mul (1 / 4 : ℂ)
  have h3a := (hasVarGradAt_integral_mul₃ pePPhi.hasAdj pePsiConj.hasAdj peLapPsi.hasAdj
    w).const_mul (Complex.I / 16)
  have h3b := (hasVarGradAt_integral_mul₃ pePPhi.hasAdj pePsi.hasAdj peLapPsiConj.hasAdj
    w).const_mul (Complex.I / 16)
  have h4 := (hasVarGradAt_integral_mul₄ pePhi.hasAdj pePhi.hasAdj pePsi.hasAdj pePsiConj.hasAdj
    w).const_mul (1 / 2 : ℂ)
  have h5 := (hasVarGradAt_integral_mul₄ pePsi.hasAdj pePsiConj.hasAdj pePsi.hasAdj
    pePsiConj.hasAdj w).const_mul (1 / 16 : ℂ)
  have hcomb := ((((((h1.add h2a).add h2b).add h3a).sub h3b).sub h4).add h5).congr fun u ↦ by
    have hpe := congrFun (kgwZ2Explicit_eq_pe_comb (E := E)) u
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpe
    rw [← hpe, kgwZ2Explicit_def, ← kgwZ2_eq_explicit u]
  refine hcomb.congr_grad ?_
  have hconj_phi_psi :
      Δ (schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1)) =
        conjSchwartz (Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) := by
    rw [conjSchwartz_laplacian, conjSchwartz_schwartzMul, conjSchwartz_ofRealSchwartz]
  have hconj_pphi_psi :
      Δ (schwartzMul (ofRealSchwartz w.2.2) (conjSchwartz w.1)) =
        conjSchwartz (Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) := by
    rw [conjSchwartz_laplacian, conjSchwartz_schwartzMul, conjSchwartz_ofRealSchwartz]
  ext1
  · ext x
    simp only [pePsi, pePsiConj, pePhi, pePPhi, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian,
      LinearMap.comp_apply, schwartzLaplacianLM_apply, birkhoffPsiLM_apply,
      birkhoffPsiConjLM_apply, birkhoffPhiLM_apply, birkhoffPPhiLM_apply, VarGrad.add_dPsi,
      VarGrad.sub_dPsi, VarGrad.smul_dPsi, hconj_phi_psi, hconj_pphi_psi,
      ← conjSchwartz_laplacian, add_apply, sub_apply, smul_apply, zero_apply, schwartzMul_apply,
      conjSchwartz_apply, ofRealSchwartz_apply, smul_eq_mul, star_add, star_sub, star_neg,
      star_mul', star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_conj]
    ring
  · ext x
    simp only [pePsi, pePsiConj, pePhi, pePPhi, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian,
      LinearMap.comp_apply, schwartzLaplacianLM_apply, birkhoffPsiLM_apply,
      birkhoffPsiConjLM_apply, birkhoffPhiLM_apply, birkhoffPPhiLM_apply, VarGrad.add_dPsiConj,
      VarGrad.sub_dPsiConj, VarGrad.smul_dPsiConj, add_apply, sub_apply, smul_apply, zero_apply,
      schwartzMul_apply, conjSchwartz_apply, ofRealSchwartz_apply, smul_eq_mul]
    ring
  · ext x
    simp only [pePsi, pePsiConj, pePhi, pePPhi, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian,
      LinearMap.comp_apply, schwartzLaplacianLM_apply, birkhoffPsiLM_apply,
      birkhoffPsiConjLM_apply, birkhoffPhiLM_apply, birkhoffPPhiLM_apply, VarGrad.add_dPhi,
      VarGrad.sub_dPhi, VarGrad.smul_dPhi, add_apply, sub_apply, smul_apply, zero_apply,
      schwartzMul_apply, conjSchwartz_apply, ofRealSchwartz_apply, smul_eq_mul]
    ring
  · ext x
    simp only [pePsi, pePsiConj, pePhi, pePPhi, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian,
      LinearMap.comp_apply, schwartzLaplacianLM_apply, birkhoffPsiLM_apply,
      birkhoffPsiConjLM_apply, birkhoffPhiLM_apply, birkhoffPPhiLM_apply, VarGrad.add_dPPhi,
      VarGrad.sub_dPPhi, VarGrad.smul_dPPhi, add_apply, sub_apply, smul_apply, zero_apply,
      schwartzMul_apply, conjSchwartz_apply, smul_eq_mul]
    ring

/-- Global Schwartz variational differentiability of `kgwZ2`. -/
theorem hasVarGrad_kgwZ2 : HasVarGrad (kgwZ2 (E := E)) := HasVarGrad.of_forall hasVarGradAt_kgwZ2

/-- Explicit four-component variational gradient `varGradAt kgwZ2 w` on `BirkhoffPhaseSpace E`. -/
@[simp] theorem varGradAt_kgwZ2 (w : BirkhoffPhaseSpace E) :
    varGradAt kgwZ2 w =
      ⟨conjSchwartz
          (-(1 / 8 : ℂ) • Δ (Δ w.1) +
            (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
              Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
            (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
              Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
            (1 / 2 : ℂ) •
              schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1)) w.1 +
            (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1)),
       -(1 / 8 : ℂ) • Δ (Δ w.1) +
          (1 / 4 : ℂ) • (schwartzMul (ofRealSchwartz w.2.1) (Δ w.1) +
            Δ (schwartzMul (ofRealSchwartz w.2.1) w.1)) +
          (Complex.I / 16) • (schwartzMul (ofRealSchwartz w.2.2) (Δ w.1) -
            Δ (schwartzMul (ofRealSchwartz w.2.2) w.1)) -
          (1 / 2 : ℂ) •
            schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1)) w.1 +
          (1 / 8 : ℂ) • schwartzMul (schwartzMul w.1 w.1) (conjSchwartz w.1),
       (1 / 4 : ℂ) •
          (schwartzMul (conjSchwartz w.1) (Δ w.1) + schwartzMul w.1 (Δ (conjSchwartz w.1))) -
          schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (conjSchwartz w.1)),
       (Complex.I / 16) •
          (schwartzMul (conjSchwartz w.1) (Δ w.1) - schwartzMul w.1 (Δ (conjSchwartz w.1)))⟩ :=
  (hasVarGradAt_kgwZ2 w).varGradAt_eq

/-- Reality of the variational gradient of `kgwZ2` (`Z_2` is a real-valued Hamiltonian). -/
theorem isRealSymplecticGrad_varGradAt_kgwZ2 (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt kgwZ2 w) := by
  rw [varGradAt_kgwZ2, isRealSymplecticGrad_def]
  refine ⟨(conjSchwartz_conjSchwartz _).symm, ?_, ?_⟩
  · intro x
    have hlap : Δ (conjSchwartz w.1) x = star (Δ w.1 x) := by
      rw [← conjSchwartz_laplacian, conjSchwartz_apply]
    simp only [sub_apply, smul_apply, add_apply, schwartzMul_apply, conjSchwartz_apply,
      ofRealSchwartz_apply, hlap, smul_eq_mul]
    set z : ℂ := w.1 x
    set d : ℂ := Δ w.1 x
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · intro x
    have hlap : Δ (conjSchwartz w.1) x = star (Δ w.1 x) := by
      rw [← conjSchwartz_laplacian, conjSchwartz_apply]
    simp only [smul_apply, sub_apply, schwartzMul_apply, conjSchwartz_apply, hlap, smul_eq_mul]
    set z : ℂ := w.1 x
    set d : ℂ := Δ w.1 x
    simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- Normal-form commutation `{Z_2, h} = 0` between `kgwZ2` and `kgwH`. -/
@[simp] theorem fieldPoissonBracket_kgwZ2_kgwH (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket kgwZ2 kgwH w = 0 := by
  rw [← lieDeriv_apply, kgwZ2_def]; exact lieDeriv_kgwH_flowAvg hasVarGrad_kgwZ2 w

/-- Vanishing Lie derivative `L_h Z_2 = 0` of `kgwZ2` along the harmonic-oscillator flow. -/
@[simp] theorem lieDeriv_kgwH_kgwZ2 (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwH kgwZ2 w = 0 := by
  rw [lieDeriv_apply, fieldPoissonBracket_kgwZ2_kgwH]

end SecondOrderCorrection

end Papers.arxiv_2504_20576
