module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Overlapped-repetition Shor
   codes achieving fourfold asymptotic rate", arXiv:2510.21030 (v2),
   https://arxiv.org/abs/2510.21030v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.Codespace
public import PaperLib.InformationTheory.Quantum.PauliString
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Relations, Operational CSS Preliminaries, and the General Shor Code

This module establishes the foundational Pauli relations, operational CSS quantum error-correction
definitions and theorems, reusable CSS parameter-computation helpers, and the general
`[[d^2, 1, d]]` Shor CSS code for En-Jui Chang, *"Overlapped-repetition Shor codes achieving
fourfold asymptotic rate"* (`arXiv:2510.21030v2`), Sections I and II, under standard Lean axioms.

All declarations are built on the canonical upstream carriers `QuantumCoding.CSSCode`,
`QuantumInformation.PauliString`, `QuantumInformation.QubitSpace`, and `TauCeti.LinearCode`.

Main results include `pauliXMat_map_mul_pauliZMat_map`, `pauliXOp_comp_pauliZOp_same`,
`commutatorOp_pauliXString_toOp_pauliZString_toOp_eq_zero_iff`, `cssPauliDistance_eq_dist`,
`css_arq_detect_of_pauliWeight_lt_dist`, `css_fec_correct_of_pauliWeight_le_half_dist_sub_one`,
`css_arq_detect_cssCodespace`, `css_fec_correct_cssCodespace`, and the general `[[d^2, 1, d]]`
Shor code `shorCSS` / `shorCSSFin` (`card_shorQubits`, `shorCSS_commutes`,
`shorCSS_codespace_ne_bot`, `shorCSS_logicalDim`, `shorCSS_xDist`, `shorCSS_zDist`, `shorCSS_dist`,
`shorCSS_codeRate`, `shorCSS_avgStabilizerWeight_eq`, `shorCSS_avgStabilizerWeight_lt_four`,
`shorGroupedRecoveryRules`, `shorFullSyndromeSpaceSize`,
`shorGroupedRecoveryRules_lt_shorFullSyndromeSpaceSize`).
-/

public section

namespace QuantumInformation

export PaperLib.QuantumInformation (SinglePauli PauliString pauliWeight pauliWeight_def
  pauliXPart pauliZPart pauliOfXZ pauliXPart_pauliOfXZ pauliZPart_pauliOfXZ
  pauliOfXZ_pauliXPart_pauliZPart pauliEquivXZ pauliStringZ pauliStringX
  pauliXPart_pauliStringZ pauliZPart_pauliStringZ pauliXPart_pauliStringX
  pauliZPart_pauliStringX symplecticInner PauliCommutes pauliCommutes_iff
  pauliCommutes_xString_zString_iff commutatorOp_pauliString_toOp_eq_zero_iff)

abbrev pauliXString {ι : Type*} (x : ι → ZMod 2) : PauliString ι := pauliStringX x
abbrev pauliZString {ι : Type*} (z : ι → ZMod 2) : PauliString ι := pauliStringZ z

end QuantumInformation

namespace Papers.arxiv_2510_21030

open Finset Matrix QuantumCoding QuantumInformation TauCeti

/-! ### 1. Single-Qubit and Multi-Qubit Pauli Relations -/

section PauliRelations

/-- Single-qubit Pauli matrix product identity $X Z = -i Y$. -/
theorem pauliXMat_map_mul_pauliZMat_map :
    pauliXMat.map Complex.ofReal * pauliZMat.map Complex.ofReal = (-Complex.I) • pauliYMat := by
  have h1 : (pauliXMat * pauliZMat).map Complex.ofReal =
      pauliXMat.map Complex.ofReal * pauliZMat.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : (pauliZMat * pauliXMat).map Complex.ofReal =
      pauliZMat.map Complex.ofReal * pauliXMat.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h3 : (-(pauliZMat * pauliXMat)).map Complex.ofReal =
      -((pauliZMat * pauliXMat).map Complex.ofReal) :=
    Matrix.map_neg Complex.ofReal Complex.ofReal_neg (pauliZMat * pauliXMat)
  have hmap : pauliXMat.map Complex.ofReal * pauliZMat.map Complex.ofReal =
      -(pauliZMat.map Complex.ofReal * pauliXMat.map Complex.ofReal) := by
    rw [← h1, pauliXMat_mul_pauliZMat, h3, h2]
  rw [hmap, pauliZMat_map_mul_pauliXMat_map, neg_smul]

/-- Same-site multi-qubit Pauli composition law $X_j \circ Z_j = -i Y_j$. -/
theorem pauliXOp_comp_pauliZOp_same {n : ℕ} (j : Fin n) :
    pauliXOp j ∘ₗ pauliZOp j = (-Complex.I) • pauliYOp j := by
  have hanti : pauliXOp j ∘ₗ pauliZOp j + pauliZOp j ∘ₗ pauliXOp j = 0 := by
    simpa [anticommutatorOp_def] using anticommutatorOp_pauliXOp_pauliZOp_same j
  rw [eq_neg_of_add_eq_zero_left hanti, pauliZOp_comp_pauliXOp_same j, neg_smul]

private lemma pauliString_ne_I_iff {Q : Type*} (p : PauliString Q) (i : Q) :
    p i ≠ .I ↔ pauliXPart p i ≠ 0 ∨ pauliZPart p i ≠ 0 := by
  have h : ∀ s : SinglePauli, s ≠ .I ↔ s.xBit ≠ 0 ∨ s.zBit ≠ 0 := fun s ↦ by cases s <;> decide
  exact h (p i)

/-- The Hamming weight of the $X$-component of a Pauli string never exceeds its Pauli weight. -/
theorem hammingNorm_pauliXPart_le_pauliWeight {Q : Type*} [Fintype Q] (p : PauliString Q) :
    hammingNorm (pauliXPart p) ≤ pauliWeight p := by
  rw [pauliWeight_def, ← CSSCode.card_support_eq_hammingNorm, CSSCode.support_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (pauliString_ne_I_iff p i).mpr (Or.inl hi)

/-- The Hamming weight of the $Z$-component of a Pauli string never exceeds its Pauli weight. -/
theorem hammingNorm_pauliZPart_le_pauliWeight {Q : Type*} [Fintype Q] (p : PauliString Q) :
    hammingNorm (pauliZPart p) ≤ pauliWeight p := by
  rw [pauliWeight_def, ← CSSCode.card_support_eq_hammingNorm, CSSCode.support_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (pauliString_ne_I_iff p i).mpr (Or.inr hi)

/-- The Pauli weight of a pure $X$-string equals the Hamming weight of its $X$-support vector. -/
theorem pauliWeight_pauliOfXZ_zero_right {Q : Type*} [Fintype Q] (x : Q → ZMod 2) :
    pauliWeight (pauliOfXZ x 0) = hammingNorm x := by
  rw [pauliWeight_def, ← CSSCode.card_support_eq_hammingNorm, CSSCode.support_def]
  congr 1; ext i
  simp [pauliString_ne_I_iff]

/-- The Pauli weight of a pure $Z$-string equals the Hamming weight of its $Z$-support vector. -/
theorem pauliWeight_pauliOfXZ_zero_left {Q : Type*} [Fintype Q] (z : Q → ZMod 2) :
    pauliWeight (pauliOfXZ 0 z) = hammingNorm z := by
  rw [pauliWeight_def, ← CSSCode.card_support_eq_hammingNorm, CSSCode.support_def]
  congr 1; ext i
  simp [pauliString_ne_I_iff]

/-- The Pauli weight of any Pauli string is at most the sum of its $X$- and $Z$-component
Hamming weights. -/
theorem pauliWeight_le_add_pauliXPart_pauliZPart {Q : Type*} [Fintype Q] (p : PauliString Q) :
    pauliWeight p ≤ hammingNorm (pauliXPart p) + hammingNorm (pauliZPart p) := by
  classical
  rw [pauliWeight_def, ← CSSCode.card_support_eq_hammingNorm,
    ← CSSCode.card_support_eq_hammingNorm, CSSCode.support_def, CSSCode.support_def]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  exact (pauliString_ne_I_iff p i).mp hi

/-- Triangle inequality for the Pauli weight under symplectic addition of Pauli strings. -/
theorem pauliWeight_pauliOfXZ_add_le {Q : Type*} [Fintype Q] (x₁ z₁ x₂ z₂ : Q → ZMod 2) :
    pauliWeight (pauliOfXZ (x₁ + x₂) (z₁ + z₂)) ≤
      pauliWeight (pauliOfXZ x₁ z₁) + pauliWeight (pauliOfXZ x₂ z₂) := by
  classical
  rw [pauliWeight_def, pauliWeight_def, pauliWeight_def]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, pauliString_ne_I_iff,
    pauliXPart_pauliOfXZ, pauliZPart_pauliOfXZ, Pi.add_apply] at hi ⊢
  by_contra h
  push Not at h
  obtain ⟨⟨hx₁, hz₁⟩, ⟨hx₂, hz₂⟩⟩ := h
  rcases hi with hx | hz <;> simp_all

/-- Operator-level Weyl–Pauli commutation law: $(X^u)$ and $(Z^v)$ commute on `QubitSpace n`
if and only if $u \cdot v = 0$ over $\mathbb{F}_2$. -/
theorem commutatorOp_pauliXString_toOp_pauliZString_toOp_eq_zero_iff {n : ℕ}
    (u v : Fin n → ZMod 2) :
    commutatorOp (pauliXString u).toOp (pauliZString v).toOp = 0 ↔ u ⬝ᵥ v = 0 := by
  rw [commutatorOp_pauliString_toOp_eq_zero_iff, pauliCommutes_xString_zString_iff]

private lemma symplecticInner_eq {n : ℕ} (p q : PauliString (Fin n)) :
    symplecticInner p q = pauliXPart p ⬝ᵥ pauliZPart q + pauliZPart p ⬝ᵥ pauliXPart q := rfl

/-- Operator-level commutation of a Pauli string `p` with a pure $Z$-string `pauliZString z` is
equivalent to $x(p) \cdot z = 0$ over $\mathbb{F}_2$. -/
theorem commutatorOp_toOp_pauliZString_eq_zero_iff {n : ℕ} (p : PauliString (Fin n))
    (z : Fin n → ZMod 2) :
    commutatorOp p.toOp (pauliZString z).toOp = 0 ↔ pauliXPart p ⬝ᵥ z = 0 := by
  rw [commutatorOp_pauliString_toOp_eq_zero_iff, pauliCommutes_iff, symplecticInner_eq]
  simp [pauliZString, pauliXPart_pauliStringZ, pauliZPart_pauliStringZ]

/-- Operator-level commutation of a Pauli string `p` with a pure $X$-string `pauliXString x` is
equivalent to $z(p) \cdot x = 0$ over $\mathbb{F}_2$. -/
theorem commutatorOp_toOp_pauliXString_eq_zero_iff {n : ℕ} (p : PauliString (Fin n))
    (x : Fin n → ZMod 2) :
    commutatorOp p.toOp (pauliXString x).toOp = 0 ↔ pauliZPart p ⬝ᵥ x = 0 := by
  rw [commutatorOp_pauliString_toOp_eq_zero_iff, pauliCommutes_iff, symplecticInner_eq]
  simp [pauliXString, pauliXPart_pauliStringX, pauliZPart_pauliStringX]

end PauliRelations

/-! ### 2. Operational CSS Definitions, Error Detection/Correction, and Helper Lemmas -/

section OperationalCSS

variable {Q C_X C_Z : Type*}

/-- Code rate $k / n$ of a CSS code `C`, where $k = \text{logicalDim}(C)$ and $n = |Q|$. -/
noncomputable def cssCodeRate [Fintype Q] (C : QuantumCoding.CSSCode Q C_X C_Z) : ℚ :=
  (C.logicalDim : ℚ) / (Fintype.card Q : ℚ)

/-- Definitional expansion of `cssCodeRate`. -/
theorem cssCodeRate_def [Fintype Q] (C : QuantumCoding.CSSCode Q C_X C_Z) :
    cssCodeRate C = (C.logicalDim : ℚ) / (Fintype.card Q : ℚ) := by rfl

/-- Total stabilizer weight of a CSS code, summing all $X$-check and $Z$-check weights. -/
def cssTotalStabilizerWeight [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) : ℕ :=
  (∑ j : C_X, C.xCheckWeight j) + (∑ k : C_Z, C.zCheckWeight k)

/-- Definitional expansion of `cssTotalStabilizerWeight`. -/
theorem cssTotalStabilizerWeight_def [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) :
    cssTotalStabilizerWeight C = (∑ j : C_X, C.xCheckWeight j) + (∑ k : C_Z, C.zCheckWeight k) := by
  rfl

/-- Average stabilizer weight of a CSS code, defined as total stabilizer weight divided by total
number of stabilizer generators $|C_X| + |C_Z|$. -/
def cssAvgStabilizerWeight [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) : ℚ :=
  (cssTotalStabilizerWeight C : ℚ) / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℚ)

/-- Definitional expansion of `cssAvgStabilizerWeight`. -/
theorem cssAvgStabilizerWeight_def [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) :
    cssAvgStabilizerWeight C =
      (cssTotalStabilizerWeight C : ℚ) / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℚ) := by
  rfl

/-- Set of nontrivial undetectable Pauli errors of a CSS code: Pauli strings lying in the CSS
normalizer $(N_X \times N_Z)$ but outside the stabilizer group $(S_X \times S_Z)$. -/
def cssNontrivialPauliErrors [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) : Set (QuantumInformation.PauliString Q) :=
  {p | pauliXPart p ∈ C.xNormalizerCode ∧ pauliZPart p ∈ C.zNormalizerCode ∧
    ¬ (pauliXPart p ∈ C.xStabilizerCode ∧ pauliZPart p ∈ C.zStabilizerCode)}

/-- Definitional expansion of `cssNontrivialPauliErrors`. -/
theorem cssNontrivialPauliErrors_def [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) :
    cssNontrivialPauliErrors C =
      {p | pauliXPart p ∈ C.xNormalizerCode ∧ pauliZPart p ∈ C.zNormalizerCode ∧
        ¬ (pauliXPart p ∈ C.xStabilizerCode ∧ pauliZPart p ∈ C.zStabilizerCode)} := by
  rfl

/-- Membership characterization for `cssNontrivialPauliErrors`. -/
@[simp]
theorem mem_cssNontrivialPauliErrors_iff [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) (p : QuantumInformation.PauliString Q) :
    p ∈ cssNontrivialPauliErrors C ↔
      pauliXPart p ∈ C.xNormalizerCode ∧ pauliZPart p ∈ C.zNormalizerCode ∧
        ¬ (pauliXPart p ∈ C.xStabilizerCode ∧ pauliZPart p ∈ C.zStabilizerCode) := by
  rfl

/-- Minimum Pauli weight of a nontrivial undetectable Pauli error of a CSS code. -/
noncomputable def cssPauliDistance [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) : ℕ :=
  sInf (QuantumInformation.pauliWeight '' cssNontrivialPauliErrors C)

/-- Definitional expansion of `cssPauliDistance`. -/
theorem cssPauliDistance_def [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode Q C_X C_Z) :
    cssPauliDistance C = sInf (QuantumInformation.pauliWeight '' cssNontrivialPauliErrors C) := by
  rfl

private lemma exists_xLogical_le_xDist [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim) :
    ∃ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode ∧ hammingNorm v ≤ C.xDist := by
  by_contra h; push Not at h
  have hle : ((C.xDist + 1 : ℕ) : ℕ∞) ≤ C.xDistENat :=
    (C.le_xDistENat_iff _).mpr fun v hv1 hv2 ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (h v hv1 hv2))
  rw [C.xDistENat_eq_coe_xDist (C.xDistENat_ne_top_of_logicalDim_pos hk)] at hle
  have := Nat.cast_le.mp hle; omega

private lemma exists_zLogical_le_zDist [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim) :
    ∃ w ∈ C.zNormalizerCode, w ∉ C.zStabilizerCode ∧ hammingNorm w ≤ C.zDist := by
  by_contra h; push Not at h
  have hle : ((C.zDist + 1 : ℕ) : ℕ∞) ≤ C.zDistENat :=
    (C.le_zDistENat_iff _).mpr fun w hw1 hw2 ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (h w hw1 hw2))
  rw [C.zDistENat_eq_coe_zDist (C.zDistENat_ne_top_of_logicalDim_pos hk)] at hle
  have := Nat.cast_le.mp hle; omega

/-- For any CSS code with positive logical dimension, the minimum Pauli weight over nontrivial
undetectable Pauli errors equals the CSS distance `C.dist = min C.xDist C.zDist`. -/
theorem cssPauliDistance_eq_dist [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim) :
    cssPauliDistance C = C.dist := by
  obtain ⟨vx, hvx1, hvx2, hvx_le⟩ := exists_xLogical_le_xDist hk
  obtain ⟨vz, hvz1, hvz2, hvz_le⟩ := exists_zLogical_le_zDist hk
  have hpx_mem : pauliOfXZ vx 0 ∈ cssNontrivialPauliErrors C := by
    simp only [mem_cssNontrivialPauliErrors_iff, pauliXPart_pauliOfXZ, pauliZPart_pauliOfXZ]
    exact ⟨hvx1, C.zNormalizerCode.zero_mem, fun h ↦ hvx2 h.1⟩
  have hpz_mem : pauliOfXZ 0 vz ∈ cssNontrivialPauliErrors C := by
    simp only [mem_cssNontrivialPauliErrors_iff, pauliXPart_pauliOfXZ, pauliZPart_pauliOfXZ]
    exact ⟨C.xNormalizerCode.zero_mem, hvz1, fun h ↦ hvz2 h.2⟩
  apply le_antisymm
  · rw [C.dist_def, cssPauliDistance_def]
    refine le_min ?_ ?_
    · have hle : sInf (pauliWeight '' cssNontrivialPauliErrors C) ≤ pauliWeight (pauliOfXZ vx 0) :=
        Nat.sInf_le ⟨pauliOfXZ vx 0, hpx_mem, rfl⟩
      rw [pauliWeight_pauliOfXZ_zero_right] at hle
      exact hle.trans hvx_le
    · have hle : sInf (pauliWeight '' cssNontrivialPauliErrors C) ≤ pauliWeight (pauliOfXZ 0 vz) :=
        Nat.sInf_le ⟨pauliOfXZ 0 vz, hpz_mem, rfl⟩
      rw [pauliWeight_pauliOfXZ_zero_left] at hle
      exact hle.trans hvz_le
  · rw [cssPauliDistance_def]
    refine le_csInf ⟨pauliWeight (pauliOfXZ vx 0), pauliOfXZ vx 0, hpx_mem, rfl⟩ ?_
    rintro m ⟨p, hp, rfl⟩
    rw [mem_cssNontrivialPauliErrors_iff] at hp
    obtain ⟨hpx, hpz, hnot⟩ := hp
    rw [C.dist_def]
    by_cases hx : pauliXPart p ∈ C.xStabilizerCode
    · have hle := C.zDistENat_le_hammingNorm hpz fun h ↦ hnot ⟨hx, h⟩
      rw [C.zDistENat_eq_coe_zDist (C.zDistENat_ne_top_of_logicalDim_pos hk)] at hle
      exact (min_le_right _ _).trans
        ((Nat.cast_le.mp hle).trans (hammingNorm_pauliZPart_le_pauliWeight p))
    · have hle := C.xDistENat_le_hammingNorm hpx hx
      rw [C.xDistENat_eq_coe_xDist (C.xDistENat_ne_top_of_logicalDim_pos hk)] at hle
      exact (min_le_left _ _).trans
        ((Nat.cast_le.mp hle).trans (hammingNorm_pauliXPart_le_pauliWeight p))

/-- **ARQ error-detection theorem for CSS codes**: any Pauli error of weight strictly less than
`C.dist` with vanishing $X$- and $Z$-syndromes belongs to the stabilizer group. -/
theorem css_arq_detect_of_pauliWeight_lt_dist [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim)
    {p : QuantumInformation.PauliString Q} (hw : pauliWeight p < C.dist)
    (hx : C.xSyndrome (pauliXPart p) = 0) (hz : C.zSyndrome (pauliZPart p) = 0) :
    pauliXPart p ∈ C.xStabilizerCode ∧ pauliZPart p ∈ C.zStabilizerCode := by
  by_contra hnot
  have hmem : p ∈ cssNontrivialPauliErrors C :=
    ⟨(C.mem_xNormalizerCode_iff_xSyndrome _).mpr hx,
      (C.mem_zNormalizerCode_iff_zSyndrome _).mpr hz, hnot⟩
  have hle : C.dist ≤ pauliWeight p := by
    rw [← cssPauliDistance_eq_dist hk, cssPauliDistance_def]
    exact Nat.sInf_le ⟨p, hmem, rfl⟩
  omega

private lemma zmod2_sub_eq_add {ι : Type*} (u v : ι → ZMod 2) : u - v = u + v := by
  ext i; exact (by decide : ∀ a b : ZMod 2, a - b = a + b) (u i) (v i)

private lemma zmod2_add_self {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := by
  ext i; exact (by decide : ∀ a : ZMod 2, a + a = 0) (u i)

/-- **FEC error-correction theorem for CSS codes**: any two Pauli errors of weight at most
$\lfloor (d - 1) / 2 \rfloor$ that produce identical $X$- and $Z$-syndromes differ by an element
of the stabilizer group. -/
theorem css_fec_correct_of_pauliWeight_le_half_dist_sub_one [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hk : 0 < C.logicalDim)
    {p₁ p₂ : QuantumInformation.PauliString Q}
    (hw₁ : pauliWeight p₁ ≤ (C.dist - 1) / 2) (hw₂ : pauliWeight p₂ ≤ (C.dist - 1) / 2)
    (hx : C.xSyndrome (pauliXPart p₁) = C.xSyndrome (pauliXPart p₂))
    (hz : C.zSyndrome (pauliZPart p₁) = C.zSyndrome (pauliZPart p₂)) :
    pauliXPart p₁ - pauliXPart p₂ ∈ C.xStabilizerCode ∧
      pauliZPart p₁ - pauliZPart p₂ ∈ C.zStabilizerCode := by
  let q : PauliString Q := pauliOfXZ (pauliXPart p₁ + pauliXPart p₂) (pauliZPart p₁ + pauliZPart p₂)
  have hpos : 0 < C.dist := C.dist_pos_of_logicalDim_pos hk
  have hq_wt : pauliWeight q < C.dist := by
    have htri : pauliWeight q ≤ pauliWeight p₁ + pauliWeight p₂ := by
      simpa [q, pauliOfXZ_pauliXPart_pauliZPart] using
        pauliWeight_pauliOfXZ_add_le (pauliXPart p₁) (pauliZPart p₁) (pauliXPart p₂) (pauliZPart p₂)
    omega
  have hqx : C.xSyndrome (pauliXPart q) = 0 := by
    simp only [q, pauliXPart_pauliOfXZ, C.xSyndrome_add, hx, zmod2_add_self]
  have hqz : C.zSyndrome (pauliZPart q) = 0 := by
    simp only [q, pauliZPart_pauliOfXZ, C.zSyndrome_add, hz, zmod2_add_self]
  simpa only [q, pauliXPart_pauliOfXZ, pauliZPart_pauliOfXZ, zmod2_sub_eq_add] using
    css_arq_detect_of_pauliWeight_lt_dist hk hq_wt hqx hqz

/-- The rank of a binary matrix with linearly independent rows equals its number of rows. -/
theorem rank_eq_card_of_linearIndependent_row {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n (ZMod 2)} (hli : LinearIndependent (ZMod 2) M.row) :
    M.rank = Fintype.card m := by
  rw [← Matrix.finrank_generatedBy M]
  exact (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy M) hli).symm

/-- When both parity-check matrices of a CSS code have linearly independent rows, its logical
dimension equals $|Q| - |C_X| - |C_Z|$. -/
theorem logicalDim_eq_of_linearIndependent [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z}
    (hX : LinearIndependent (ZMod 2) C.hX.row) (hZ : LinearIndependent (ZMod 2) C.hZ.row) :
    C.logicalDim = Fintype.card Q - Fintype.card C_X - Fintype.card C_Z := by
  rw [C.logicalDim_def, rank_eq_card_of_linearIndependent_row hX,
    rank_eq_card_of_linearIndependent_row hZ]

/-- Exact characterization of `C.xDistENat` from a lower bound on nontrivial $X$-logical words and
an attaining witness. -/
theorem xDistENat_eq_of_bounds [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} {d : ℕ}
    (hlb : ∀ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode → d ≤ hammingNorm v)
    (hub : ∃ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode ∧ hammingNorm v = d) :
    C.xDistENat = d := by
  apply le_antisymm
  · obtain ⟨v, hv1, hv2, hnorm⟩ := hub
    simpa [hnorm] using C.xDistENat_le_hammingNorm hv1 hv2
  · exact (C.le_xDistENat_iff _).mpr fun v hv1 hv2 ↦ Nat.cast_le.mpr (hlb v hv1 hv2)

/-- Exact characterization of `C.xDist` from a lower bound on nontrivial $X$-logical words and
an attaining witness. -/
theorem xDist_eq_of_bounds [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} {d : ℕ}
    (hlb : ∀ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode → d ≤ hammingNorm v)
    (hub : ∃ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode ∧ hammingNorm v = d) :
    C.xDist = d := by
  rw [C.xDist_def, xDistENat_eq_of_bounds hlb hub]; simp

/-- Exact characterization of `C.zDistENat` from a lower bound on nontrivial $Z$-logical words and
an attaining witness. -/
theorem zDistENat_eq_of_bounds [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} {d : ℕ}
    (hlb : ∀ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode → d ≤ hammingNorm v)
    (hub : ∃ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode ∧ hammingNorm v = d) :
    C.zDistENat = d := by
  apply le_antisymm
  · obtain ⟨v, hv1, hv2, hnorm⟩ := hub
    simpa [hnorm] using C.zDistENat_le_hammingNorm hv1 hv2
  · exact (C.le_zDistENat_iff _).mpr fun v hv1 hv2 ↦ Nat.cast_le.mpr (hlb v hv1 hv2)

/-- Exact characterization of `C.zDist` from a lower bound on nontrivial $Z$-logical words and
an attaining witness. -/
theorem zDist_eq_of_bounds [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} {d : ℕ}
    (hlb : ∀ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode → d ≤ hammingNorm v)
    (hub : ∃ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode ∧ hammingNorm v = d) :
    C.zDist = d := by
  rw [C.zDist_def, zDistENat_eq_of_bounds hlb hub]; simp

/-- If both $X$-distance and $Z$-distance equal $d$, then the overall CSS distance equals $d$. -/
theorem dist_eq_of_xDist_zDist [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} {d : ℕ} (hx : C.xDist = d) (hz : C.zDist = d) :
    C.dist = d := by
  rw [C.dist_def, hx, hz, min_self]

/-- Rowwise orthogonality criterion for CSS commutativity. -/
theorem cssCode_commutes_of_dotProduct [Fintype Q] {C : QuantumCoding.CSSCode Q C_X C_Z}
    (h : ∀ j k, C.hX.row j ⬝ᵥ C.hZ.row k = 0) :
    C.Commutes :=
  C.commutes_iff_dotProduct.mpr h

/-- CSS commutativity `C.Commutes` holds if and only if every $X$-check operator commutes with
every $Z$-check operator on `QubitSpace n`. -/
theorem cssCode_commutes_iff_commutatorOp {n : ℕ}
    (C : QuantumCoding.CSSCode (Fin n) C_X C_Z) :
    C.Commutes ↔
      ∀ (j : C_X) (k : C_Z),
        commutatorOp (pauliXString (C.hX.row j)).toOp
          (pauliZString (C.hZ.row k)).toOp = 0 := by
  simp only [C.commutes_iff_dotProduct,
    commutatorOp_pauliXString_toOp_pauliZString_toOp_eq_zero_iff]

/-- Vanishing of the $X$-error syndrome `C.xSyndrome (pauliXPart p)` is equivalent to `p.toOp`
commuting with every $Z$-stabilizer check operator `(pauliZString (C.hZ.row k)).toOp`. -/
theorem xSyndrome_pauliXPart_eq_zero_iff_commutatorOp {n : ℕ}
    (C : QuantumCoding.CSSCode (Fin n) C_X C_Z) (p : PauliString (Fin n)) :
    C.xSyndrome (pauliXPart p) = 0 ↔
      ∀ k : C_Z, commutatorOp p.toOp (pauliZString (C.hZ.row k)).toOp = 0 := by
  simp only [commutatorOp_toOp_pauliZString_eq_zero_iff, C.xSyndrome_def, funext_iff,
    Matrix.mulVec_apply, Pi.zero_apply, dotProduct_comm (pauliXPart p)]

/-- Vanishing of the $Z$-error syndrome `C.zSyndrome (pauliZPart p)` is equivalent to `p.toOp`
commuting with every $X$-stabilizer check operator `(pauliXString (C.hX.row j)).toOp`. -/
theorem zSyndrome_pauliZPart_eq_zero_iff_commutatorOp {n : ℕ}
    (C : QuantumCoding.CSSCode (Fin n) C_X C_Z) (p : PauliString (Fin n)) :
    C.zSyndrome (pauliZPart p) = 0 ↔
      ∀ j : C_X, commutatorOp p.toOp (pauliXString (C.hX.row j)).toOp = 0 := by
  simp only [commutatorOp_toOp_pauliXString_eq_zero_iff, C.zSyndrome_def, funext_iff,
    Matrix.mulVec_apply, Pi.zero_apply, dotProduct_comm (pauliZPart p)]

/-- **Codespace-level ARQ error-detection theorem for commuting CSS codes**: `C.cssCodespace` is
nontrivial, and any Pauli error `p` of weight strictly less than `C.dist` with vanishing $X$- and
$Z$-syndromes fixes every state in `C.cssCodespace` under its $X$- and $Z$-parts. -/
theorem css_arq_detect_cssCodespace {n : ℕ} [Fintype C_X] [Fintype C_Z]
    {C : QuantumCoding.CSSCode (Fin n) C_X C_Z} (hC : C.Commutes) (hk : 0 < C.logicalDim)
    {p : QuantumInformation.PauliString (Fin n)} (hw : pauliWeight p < C.dist)
    (hx : C.xSyndrome (pauliXPart p) = 0) (hz : C.zSyndrome (pauliZPart p) = 0) :
    C.cssCodespace ≠ ⊥ ∧
      ∀ ψ ∈ C.cssCodespace,
        pauliXProd (pauliXPart p) ψ = ψ ∧ pauliZProd (pauliZPart p) ψ = ψ := by
  refine ⟨hC.cssCodespace_ne_bot, fun ψ hψ ↦ ?_⟩
  obtain ⟨hx_mem, hz_mem⟩ := css_arq_detect_of_pauliWeight_lt_dist hk hw hx hz
  exact ⟨C.pauliXProd_eq_self_of_mem_cssCodespace hψ hx_mem,
    C.pauliZProd_eq_self_of_mem_cssCodespace hψ hz_mem⟩

/-- **Codespace-level FEC error-correction theorem for commuting CSS codes**: `C.cssCodespace` is
nontrivial, and any two Pauli errors `p₁, p₂` of weight at most $\lfloor (d - 1) / 2 \rfloor$
producing identical $X$- and $Z$-syndromes induce identical $X$- and $Z$-actions on every state in
`C.cssCodespace`. -/
theorem css_fec_correct_cssCodespace {n : ℕ} [Fintype C_X] [Fintype C_Z]
    {C : QuantumCoding.CSSCode (Fin n) C_X C_Z} (hC : C.Commutes) (hk : 0 < C.logicalDim)
    {p₁ p₂ : QuantumInformation.PauliString (Fin n)}
    (hw₁ : pauliWeight p₁ ≤ (C.dist - 1) / 2) (hw₂ : pauliWeight p₂ ≤ (C.dist - 1) / 2)
    (hx : C.xSyndrome (pauliXPart p₁) = C.xSyndrome (pauliXPart p₂))
    (hz : C.zSyndrome (pauliZPart p₁) = C.zSyndrome (pauliZPart p₂)) :
    C.cssCodespace ≠ ⊥ ∧
      ∀ ψ ∈ C.cssCodespace,
        pauliXProd (pauliXPart p₁) ψ = pauliXProd (pauliXPart p₂) ψ ∧
          pauliZProd (pauliZPart p₁) ψ = pauliZProd (pauliZPart p₂) ψ := by
  refine ⟨hC.cssCodespace_ne_bot, fun ψ hψ ↦ ?_⟩
  obtain ⟨hx_mem, hz_mem⟩ := css_fec_correct_of_pauliWeight_le_half_dist_sub_one hk hw₁ hw₂ hx hz
  rw [zmod2_sub_eq_add] at hx_mem hz_mem
  have hx_act := C.pauliXProd_eq_self_of_mem_cssCodespace hψ hx_mem
  have hz_act := C.pauliZProd_eq_self_of_mem_cssCodespace hψ hz_mem
  rw [pauliXProd_add, LinearMap.comp_apply] at hx_act
  rw [pauliZProd_add, LinearMap.comp_apply] at hz_act
  refine ⟨?_, ?_⟩
  · have h := congrArg (pauliXProd (pauliXPart p₁)) hx_act
    simpa [pauliXProd_apply_pauliXProd] using h.symm
  · have h := congrArg (pauliZProd (pauliZPart p₁)) hz_act
    simpa [pauliZProd_apply_pauliZProd] using h.symm

/-- Reindex the physical qubit coordinates of a CSS code along a bijection `e : Q ≃ Q'`. -/
def cssCodeReindexQubits {Q' : Type*} (e : Q ≃ Q')
    (C : QuantumCoding.CSSCode Q C_X C_Z) : QuantumCoding.CSSCode Q' C_X C_Z :=
  ⟨C.hX.submatrix id e.symm, C.hZ.submatrix id e.symm⟩

/-- Definitional expansion of `cssCodeReindexQubits`. -/
theorem cssCodeReindexQubits_def {Q' : Type*} (e : Q ≃ Q') (C : QuantumCoding.CSSCode Q C_X C_Z) :
    cssCodeReindexQubits e C = ⟨C.hX.submatrix id e.symm, C.hZ.submatrix id e.symm⟩ := by rfl

/-- The $X$-check matrix of `cssCodeReindexQubits e C`. -/
@[simp]
theorem cssCodeReindexQubits_hX {Q' : Type*} (e : Q ≃ Q') (C : QuantumCoding.CSSCode Q C_X C_Z) :
    (cssCodeReindexQubits e C).hX = C.hX.submatrix id e.symm := by rfl

/-- The $Z$-check matrix of `cssCodeReindexQubits e C`. -/
@[simp]
theorem cssCodeReindexQubits_hZ {Q' : Type*} (e : Q ≃ Q') (C : QuantumCoding.CSSCode Q C_X C_Z) :
    (cssCodeReindexQubits e C).hZ = C.hZ.submatrix id e.symm := by rfl

/-- Reindexing physical qubits preserves CSS commutativity. -/
theorem cssCodeReindexQubits_commutes {Q' : Type*} [Fintype Q] [Fintype Q'] (e : Q ≃ Q')
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hC : C.Commutes) :
    (cssCodeReindexQubits e C).Commutes := by
  rw [CSSCode.commutes_def] at hC ⊢
  rw [cssCodeReindexQubits_hX, cssCodeReindexQubits_hZ, Matrix.transpose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, Matrix.submatrix_id_id]
  exact hC

end OperationalCSS

/-! ### 3. General `[[d^2, 1, d]]` Shor CSS Code -/

section ShorCSS

/-- $X$-stabilizer parity-check matrix of the general $[[d^2, 1, d]]$ Shor CSS code, comparing
adjacent outer blocks $r$ and $r + 1$ across all $d$ inner coordinates. -/
def shorXMatrix (d : ℕ) : Matrix (Fin (d - 1)) (Fin d × Fin d) (ZMod 2) :=
  Matrix.of fun r q ↦ if q.1.val = r.val ∨ q.1.val = r.val + 1 then 1 else 0

/-- Definitional expansion of `shorXMatrix`. -/
theorem shorXMatrix_def (d : ℕ) :
    shorXMatrix d =
      Matrix.of fun (r : Fin (d - 1)) (q : Fin d × Fin d) ↦
        if q.1.val = r.val ∨ q.1.val = r.val + 1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `shorXMatrix`. -/
@[simp]
theorem shorXMatrix_apply (d : ℕ) (r : Fin (d - 1)) (q : Fin d × Fin d) :
    shorXMatrix d r q = if q.1.val = r.val ∨ q.1.val = r.val + 1 then 1 else 0 := by
  rfl

/-- $Z$-stabilizer parity-check matrix of the general $[[d^2, 1, d]]$ Shor CSS code, comparing
adjacent inner positions $r.2$ and $r.2 + 1$ within each outer block $r.1$. -/
def shorZMatrix (d : ℕ) : Matrix (Fin d × Fin (d - 1)) (Fin d × Fin d) (ZMod 2) :=
  Matrix.of fun r q ↦
    if q.1 = r.1 ∧ (q.2.val = r.2.val ∨ q.2.val = r.2.val + 1) then 1 else 0

/-- Definitional expansion of `shorZMatrix`. -/
theorem shorZMatrix_def (d : ℕ) :
    shorZMatrix d =
      Matrix.of fun (r : Fin d × Fin (d - 1)) (q : Fin d × Fin d) ↦
        if q.1 = r.1 ∧ (q.2.val = r.2.val ∨ q.2.val = r.2.val + 1) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `shorZMatrix`. -/
@[simp]
theorem shorZMatrix_apply (d : ℕ) (r : Fin d × Fin (d - 1)) (q : Fin d × Fin d) :
    shorZMatrix d r q =
      if q.1 = r.1 ∧ (q.2.val = r.2.val ∨ q.2.val = r.2.val + 1) then 1 else 0 := by
  rfl

/-- The general $[[d^2, 1, d]]$ Shor CSS code on physical qubit grid `Fin d × Fin d`. -/
def shorCSS (d : ℕ) : QuantumCoding.CSSCode (Fin d × Fin d) (Fin (d - 1)) (Fin d × Fin (d - 1)) :=
  ⟨shorXMatrix d, shorZMatrix d⟩

/-- Definitional expansion of `shorCSS`. -/
theorem shorCSS_def (d : ℕ) : shorCSS d = ⟨shorXMatrix d, shorZMatrix d⟩ := by rfl

/-- The $X$-check matrix of `shorCSS d` is `shorXMatrix d`. -/
@[simp]
theorem shorCSS_hX (d : ℕ) : (shorCSS d).hX = shorXMatrix d := by rfl

/-- The $Z$-check matrix of `shorCSS d` is `shorZMatrix d`. -/
@[simp]
theorem shorCSS_hZ (d : ℕ) : (shorCSS d).hZ = shorZMatrix d := by rfl

private lemma sum_adjacent_pair_eq_add {d : ℕ} (r : Fin (d - 1)) (f : Fin d → ZMod 2) :
    (∑ i : Fin d, if i.val = r.val ∨ i.val = r.val + 1 then f i else 0) =
      f ⟨r.val, by omega⟩ + f ⟨r.val + 1, by omega⟩ := by
  let i₀ : Fin d := ⟨r.val, by omega⟩
  let i₁ : Fin d := ⟨r.val + 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ i.val = r.val ∨ i.val = r.val + 1) =
      {i₀, i₁} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, i₀, i₁]
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]

private lemma sum_adjacent_indicator_eq_zero {d : ℕ} (r : Fin (d - 1)) :
    (∑ i : Fin d, if i.val = r.val ∨ i.val = r.val + 1 then (1 : ZMod 2) else 0) = 0 := by
  rw [sum_adjacent_pair_eq_add r (fun _ ↦ 1)]; decide

/-- The general Shor CSS code satisfies the CSS commutativity condition for every $d$. -/
theorem shorCSS_commutes (d : ℕ) : (shorCSS d).Commutes := by
  refine cssCode_commutes_of_dotProduct fun j k ↦ ?_
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [shorCSS_hX, shorCSS_hZ, Matrix.row_apply, shorXMatrix_apply, shorZMatrix_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : b = k.1
  · subst hb
    by_cases hkj : k.1.val = j.val ∨ k.1.val = j.val + 1
    · simp only [hkj, ↓reduceIte, one_mul, true_and, sum_adjacent_indicator_eq_zero k.2]
    · simp [hkj]
  · simp [hb]

/-- The general $[[d^2, 1, d]]$ Shor CSS code reindexed onto linear qubit indices
`Fin (d ^ 2)` via `finProdFinEquiv`. -/
def shorCSSFin (d : ℕ) :
    QuantumCoding.CSSCode (Fin (d ^ 2)) (Fin (d - 1)) (Fin d × Fin (d - 1)) :=
  cssCodeReindexQubits (finProdFinEquiv.trans (finCongr (sq d).symm)) (shorCSS d)

/-- Definitional expansion of `shorCSSFin`. -/
theorem shorCSSFin_def (d : ℕ) :
    shorCSSFin d =
      cssCodeReindexQubits (finProdFinEquiv.trans (finCongr (sq d).symm)) (shorCSS d) := by
  rfl

/-- The linearized general $[[d^2, 1, d]]$ Shor CSS code satisfies CSS commutativity for every
$d$. -/
theorem shorCSSFin_commutes (d : ℕ) : (shorCSSFin d).Commutes :=
  cssCodeReindexQubits_commutes (finProdFinEquiv.trans (finCongr (sq d).symm)) (shorCSS_commutes d)

/-- The stabilizer codespace of the linearized general $[[d^2, 1, d]]$ Shor CSS code in
$\mathcal{H}_2^{\otimes d^2}$ is nontrivial for every $d$. -/
theorem shorCSS_codespace_ne_bot (d : ℕ) : (shorCSSFin d).cssCodespace ≠ ⊥ :=
  QuantumCoding.CSSCode.Commutes.cssCodespace_ne_bot (shorCSSFin_commutes d)

/-- The general Shor CSS code uses $d^2$ physical qubits. -/
theorem card_shorQubits (d : ℕ) : Fintype.card (Fin d × Fin d) = d ^ 2 := by
  simp [sq]

private lemma adjacent_pair_sum_eq_zero_imp {d : ℕ} (g : Fin (d - 1) → ZMod 2)
    (hg : ∀ i : Fin d,
      (∑ r : Fin (d - 1), if i.val = r.val ∨ i.val = r.val + 1 then g r else 0) = 0) :
    ∀ r : Fin (d - 1), g r = 0 := by
  have hval : ∀ k : ℕ, ∀ hk : k < d - 1, g ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hg ⟨0, by omega⟩
      have hfilt : (Finset.univ.filter fun r : Fin (d - 1) ↦ 0 = r.val ∨ 0 = r.val + 1) =
          {⟨0, hk⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton] at h0
      exact h0
    | succ k ih =>
      intro hk
      have hprev : g ⟨k, by omega⟩ = 0 := ih (by omega)
      have hsucc := hg ⟨k + 1, by omega⟩
      let r₀ : Fin (d - 1) := ⟨k, by omega⟩
      let r₁ : Fin (d - 1) := ⟨k + 1, hk⟩
      have hne : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; simp [r₀, r₁] at this
      have hfilt : (Finset.univ.filter fun r : Fin (d - 1) ↦
          k + 1 = r.val ∨ k + 1 = r.val + 1) = {r₀, r₁} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, r₀, r₁]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne] at hsucc
      simpa [r₀, r₁, hprev] using hsucc
  exact fun r ↦ hval r.val r.isLt

/-- The rows of `shorXMatrix d` are linearly independent over $\mathbb{F}_2$ for all $d \ge 1$. -/
theorem linearIndependent_row_shorXMatrix {d : ℕ} (hd : 1 ≤ d) :
    LinearIndependent (ZMod 2) (shorXMatrix d).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine adjacent_pair_sum_eq_zero_imp g fun i ↦ ?_
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, shorXMatrix_apply,
    Pi.zero_apply, mul_ite, mul_one, mul_zero] using congrFun hg (i, ⟨0, hd⟩)

/-- The rows of `shorZMatrix d` are linearly independent over $\mathbb{F}_2$ for every $d$. -/
theorem linearIndependent_row_shorZMatrix {d : ℕ} :
    LinearIndependent (ZMod 2) (shorZMatrix d).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨b, c⟩
  refine adjacent_pair_sum_eq_zero_imp (fun r ↦ g (b, r)) (fun i ↦ ?_) c
  have hi := congrFun hg (b, i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, shorZMatrix_apply,
    Pi.zero_apply, Fintype.sum_prod_type] at hi
  have hcollapse : ∀ b' : Fin d,
      (∑ r : Fin (d - 1),
        g (b', r) * if b = b' ∧ (i.val = r.val ∨ i.val = r.val + 1) then (1 : ZMod 2) else 0) =
      if b' = b then
        ∑ r : Fin (d - 1), if i.val = r.val ∨ i.val = r.val + 1 then g (b, r) else 0
      else 0 := by
    intro b'
    by_cases hbb : b' = b
    · subst hbb; simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
    · simp [hbb, Ne.symm hbb]
  simpa only [hcollapse, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hi

/-- The general $[[d^2, 1, d]]$ Shor CSS code encodes exactly $1$ logical qubit for $d \ge 1$. -/
theorem shorCSS_logicalDim {d : ℕ} (hd : 1 ≤ d) : (shorCSS d).logicalDim = 1 := by
  have hX : LinearIndependent (ZMod 2) (shorCSS d).hX.row := by
    rw [shorCSS_hX]; exact linearIndependent_row_shorXMatrix hd
  have hZ : LinearIndependent (ZMod 2) (shorCSS d).hZ.row := by
    rw [shorCSS_hZ]; exact linearIndependent_row_shorZMatrix
  rw [logicalDim_eq_of_linearIndependent hX hZ]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rcases d with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    have h : (m + 1) * (m + 1) = m + (m + 1) * m + 1 := by ring
    omega

private lemma eq_of_add_eq_zero_zmod2 {x y : ZMod 2} (h : x + y = 0) : x = y :=
  (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) x y h

private lemma mem_shorXNormalizer_const_block {d : ℕ} {v : Fin d × Fin d → ZMod 2}
    (hv : v ∈ (shorCSS d).xNormalizerCode) (b c₁ c₂ : Fin d) :
    v (b, c₁) = v (b, c₂) := by
  rw [CSSCode.mem_xNormalizerCode_iff] at hv
  have hadj : ∀ r : Fin (d - 1), v (b, ⟨r.val, by omega⟩) = v (b, ⟨r.val + 1, by omega⟩) := by
    intro r
    have hr := congrFun hv (b, r)
    simp only [shorCSS_hZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, shorZMatrix_apply,
      Pi.zero_apply] at hr
    have hblock : ∀ b' : Fin d,
        (∑ c' : Fin d,
          (if b' = b ∧ (c'.val = r.val ∨ c'.val = r.val + 1) then (1 : ZMod 2) else 0) *
            v (b', c')) =
        if b' = b then v (b, ⟨r.val, by omega⟩) + v (b, ⟨r.val + 1, by omega⟩) else 0 := by
      intro b'
      by_cases hbb : b' = b
      · subst hbb
        simp only [true_and, ↓reduceIte, ite_mul, one_mul, zero_mul]
        exact sum_adjacent_pair_eq_add r (fun c' ↦ v (b', c'))
      · simp [hbb]
    simp only [hblock, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr
    exact eq_of_add_eq_zero_zmod2 hr
  have hzero : ∀ k : ℕ, ∀ hk : k < d, v (b, ⟨k, hk⟩) = v (b, ⟨0, by omega⟩) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [← hadj ⟨k, by omega⟩, ih (by omega)]
  rw [hzero c₁.val c₁.isLt, hzero c₂.val c₂.isLt]

private lemma sum_firstCol_eq_zero_of_mem_shorXStabilizer {d : ℕ} (hd : 1 ≤ d)
    {v : Fin d × Fin d → ZMod 2} (hv : v ∈ (shorCSS d).xStabilizerCode) :
    (∑ b : Fin d, v (b, ⟨0, hd⟩)) = 0 := by
  rw [CSSCode.mem_xStabilizerCode_iff] at hv
  obtain ⟨a, rfl⟩ := hv
  simp only [shorCSS_hX, Matrix.vecMul, dotProduct, shorXMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [← Finset.mul_sum, sum_adjacent_indicator_eq_zero r, mul_zero]

/-- The $X$-distance of the general $[[d^2, 1, d]]$ Shor CSS code is $d$ for all $d \ge 1$. -/
theorem shorCSS_xDist {d : ℕ} (hd : 1 ≤ d) : (shorCSS d).xDist = d := by
  refine xDist_eq_of_bounds ?_ ?_
  · intro v hv1 hv2
    have hne : v ≠ 0 := fun h ↦ hv2 (h ▸ (shorCSS d).xStabilizerCode.zero_mem)
    obtain ⟨⟨b₀, c₀⟩, hbc⟩ : ∃ q, v q ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [← CSSCode.card_support_eq_hammingNorm]
    have hsub : (Finset.univ.image fun c : Fin d ↦ (b₀, c)) ⊆ CSSCode.support v := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨c, _, rfl⟩
      rw [CSSCode.mem_support_iff, mem_shorXNormalizer_const_block hv1 b₀ c c₀]
      exact hbc
    have hcard : (Finset.univ.image fun c : Fin d ↦ (b₀, c)).card = d := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    exact hcard.symm.le.trans (Finset.card_le_card hsub)
  · let v : Fin d × Fin d → ZMod 2 := fun q ↦ if q.1.val = 0 then 1 else 0
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [CSSCode.mem_xNormalizerCode_iff]
      ext ⟨b, r⟩
      simp only [shorCSS_hZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, shorZMatrix_apply,
        Pi.zero_apply, v]
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      by_cases hbb : b' = b
      · subst hbb
        by_cases hb0 : b'.val = 0
        · simp only [hb0, ↓reduceIte, mul_one, true_and, sum_adjacent_indicator_eq_zero r]
        · simp [hb0]
      · simp [hbb]
    · intro hv
      have hsum := sum_firstCol_eq_zero_of_mem_shorXStabilizer hd hv
      have hfilt : (Finset.univ.filter fun b : Fin d ↦ b.val = 0) = {⟨0, hd⟩} := by
        ext b; simp [Fin.ext_iff]
      have hone : (∑ b : Fin d, v (b, ⟨0, hd⟩)) = 1 := by
        simp only [v, ← Finset.sum_filter, hfilt, Finset.sum_singleton]
      rw [hone] at hsum; exact one_ne_zero hsum
    · rw [← CSSCode.card_support_eq_hammingNorm, CSSCode.support_def]
      have hset : (Finset.univ.filter fun q : Fin d × Fin d ↦ v q ≠ 0) =
          Finset.univ.image fun c : Fin d ↦ (⟨0, hd⟩, c) := by
        ext ⟨b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, v,
          Prod.mk.injEq, Fin.ext_iff]
        by_cases hb : b.val = 0 <;> simp [hb, eq_comm]
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]

private lemma mem_shorZNormalizer_const_blockSum {d : ℕ} {v : Fin d × Fin d → ZMod 2}
    (hv : v ∈ (shorCSS d).zNormalizerCode) (b₁ b₂ : Fin d) :
    (∑ c : Fin d, v (b₁, c)) = ∑ c : Fin d, v (b₂, c) := by
  rw [CSSCode.mem_zNormalizerCode_iff] at hv
  have hadj : ∀ r : Fin (d - 1),
      (∑ c : Fin d, v (⟨r.val, by omega⟩, c)) = ∑ c : Fin d, v (⟨r.val + 1, by omega⟩, c) := by
    intro r
    have hr := congrFun hv r
    simp only [shorCSS_hX, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, shorXMatrix_apply,
      Pi.zero_apply] at hr
    have hr' : (∑ b : Fin d,
        if b.val = r.val ∨ b.val = r.val + 1 then ∑ c : Fin d, v (b, c) else 0) = 0 := by
      have h1 : (∑ b : Fin d,
          (if b.val = r.val ∨ b.val = r.val + 1 then (1 : ZMod 2) else 0) *
            ∑ c : Fin d, v (b, c)) = 0 := by
        simpa only [Finset.mul_sum] using hr
      simpa only [ite_mul, one_mul, zero_mul] using h1
    rw [sum_adjacent_pair_eq_add r (fun b ↦ ∑ c : Fin d, v (b, c))] at hr'
    exact eq_of_add_eq_zero_zmod2 hr'
  have hzero : ∀ k : ℕ, ∀ hk : k < d,
      (∑ c : Fin d, v (⟨k, hk⟩, c)) = ∑ c : Fin d, v (⟨0, by omega⟩, c) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [← hadj ⟨k, by omega⟩, ih (by omega)]
  rw [hzero b₁.val b₁.isLt, hzero b₂.val b₂.isLt]

private lemma mem_shorZStabilizer_of_blockSum_zero {d : ℕ} {v : Fin d × Fin d → ZMod 2}
    (hsum : ∀ b : Fin d, (∑ c : Fin d, v (b, c)) = 0) :
    v ∈ (shorCSS d).zStabilizerCode := by
  rw [CSSCode.mem_zStabilizerCode_iff]
  let a : Fin d × Fin (d - 1) → ZMod 2 := fun r ↦
    ∑ c ∈ Finset.univ.filter (fun c : Fin d ↦ c.val ≤ r.2.val), v (r.1, c)
  refine ⟨a, ?_⟩
  ext ⟨b, c⟩
  simp only [shorCSS_hZ, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, shorZMatrix_apply]
  have hcollapse : ∀ b' : Fin d,
      (∑ r : Fin (d - 1),
        a (b', r) * if b = b' ∧ (c.val = r.val ∨ c.val = r.val + 1) then (1 : ZMod 2) else 0) =
      if b' = b then
        ∑ r : Fin (d - 1), if c.val = r.val ∨ c.val = r.val + 1 then a (b, r) else 0
      else 0 := by
    intro b'
    by_cases hbb : b' = b
    · subst hbb; simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
    · simp [hbb, Ne.symm hbb]
  simp only [hcollapse, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hd1 : d = 1
  · subst hd1
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have h0 : v (b, 0) = 0 := by simpa using hsum b
    simp [h0]
  · have hd2 : 2 ≤ d := by have := b.isLt; omega
    by_cases hc0 : c.val = 0
    · have hfilt : (Finset.univ.filter fun r : Fin (d - 1) ↦
          c.val = r.val ∨ c.val = r.val + 1) = {⟨0, by omega⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hfilt2 : (Finset.univ.filter fun c' : Fin d ↦ c'.val ≤ 0) = {c} := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
      simp only [a, hfilt2, Finset.sum_singleton]
    · by_cases hclast : c.val = d - 1
      · have hfilt : (Finset.univ.filter fun r : Fin (d - 1) ↦
            c.val = r.val ∨ c.val = r.val + 1) = {⟨d - 2, by omega⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        have hsplit : (Finset.univ.filter fun c' : Fin d ↦ c'.val ≤ d - 2) =
            Finset.univ.erase c := by
          ext c'; have := c'.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff, and_true]; omega
        rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
        simp only [a, hsplit]
        have hadd := Finset.add_sum_erase Finset.univ (fun c' ↦ v (b, c')) (Finset.mem_univ c)
        rw [hsum b] at hadd
        exact (eq_of_add_eq_zero_zmod2 hadd).symm
      · let r₀ : Fin (d - 1) := ⟨c.val - 1, by omega⟩
        let r₁ : Fin (d - 1) := ⟨c.val, by omega⟩
        have hne : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; simp [r₀, r₁] at this; omega
        have hfilt : (Finset.univ.filter fun r : Fin (d - 1) ↦
            c.val = r.val ∨ c.val = r.val + 1) = {r₀, r₁} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, r₀, r₁]; omega
        have hsub : (Finset.univ.filter fun c' : Fin d ↦ c'.val ≤ r₁.val) =
            insert c (Finset.univ.filter fun c' : Fin d ↦ c'.val ≤ r₀.val) := by
          ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r₀, r₁]; omega
        have hnotmem : c ∉ Finset.univ.filter (fun c' : Fin d ↦ c'.val ≤ r₀.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀]; omega
        rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
        simp only [a, hsub, Finset.sum_insert hnotmem]
        exact (by decide : ∀ x y : ZMod 2, x + (y + x) = y) _ _

private lemma blockSum_eq_zero_of_mem_shorZStabilizer {d : ℕ} {v : Fin d × Fin d → ZMod 2}
    (hv : v ∈ (shorCSS d).zStabilizerCode) (b : Fin d) :
    (∑ c : Fin d, v (b, c)) = 0 := by
  rw [CSSCode.mem_zStabilizerCode_iff] at hv
  obtain ⟨a, rfl⟩ := hv
  simp only [shorCSS_hZ, Matrix.vecMul, dotProduct, shorZMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hbr : b = r.1
  · subst hbr
    simp only [true_and, ← Finset.mul_sum, sum_adjacent_indicator_eq_zero r.2, mul_zero]
  · simp [hbr]

/-- The $Z$-distance of the general $[[d^2, 1, d]]$ Shor CSS code is $d$ for all $d \ge 1$. -/
theorem shorCSS_zDist {d : ℕ} (hd : 1 ≤ d) : (shorCSS d).zDist = d := by
  refine zDist_eq_of_bounds ?_ ?_
  · intro v hv1 hv2
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin d, (∑ c : Fin d, v (b₀, c)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv2 (mem_shorZStabilizer_of_blockSum_zero hall)
    have hall_nz : ∀ b : Fin d, ∃ c : Fin d, v (b, c) ≠ 0 := by
      intro b; by_contra hzero; push Not at hzero
      have hb : (∑ c : Fin d, v (b, c)) = 0 := Finset.sum_eq_zero fun c _ ↦ hzero c
      rw [mem_shorZNormalizer_const_blockSum hv1 b b₀] at hb
      exact hb₀ hb
    choose f hf using hall_nz
    rw [← CSSCode.card_support_eq_hammingNorm]
    have hsub : (Finset.univ.image fun b : Fin d ↦ (b, f b)) ⊆ CSSCode.support v := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨b, _, rfl⟩
      rw [CSSCode.mem_support_iff]; exact hf b
    have hcard : (Finset.univ.image fun b : Fin d ↦ (b, f b)).card = d := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    exact hcard.symm.le.trans (Finset.card_le_card hsub)
  · let v : Fin d × Fin d → ZMod 2 := fun q ↦ if q.2.val = 0 then 1 else 0
    have hv_sum : ∀ b : Fin d, (∑ c : Fin d, v (b, c)) = 1 := by
      intro b
      have hfilt : (Finset.univ.filter fun c : Fin d ↦ c.val = 0) = {⟨0, hd⟩} := by
        ext c; simp [Fin.ext_iff]
      simp only [v, ← Finset.sum_filter, hfilt, Finset.sum_singleton]
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [CSSCode.mem_zNormalizerCode_iff]
      ext r
      simp only [shorCSS_hX, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, shorXMatrix_apply,
        Pi.zero_apply]
      have hrewrite :
          (∑ b : Fin d, ∑ c : Fin d,
            (if b.val = r.val ∨ b.val = r.val + 1 then (1 : ZMod 2) else 0) * v (b, c)) =
          ∑ b : Fin d, if b.val = r.val ∨ b.val = r.val + 1 then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_sum, hv_sum b, mul_one]
      rw [hrewrite]
      exact sum_adjacent_indicator_eq_zero r
    · intro hv
      have h0 := blockSum_eq_zero_of_mem_shorZStabilizer hv ⟨0, hd⟩
      rw [hv_sum ⟨0, hd⟩] at h0; exact one_ne_zero h0
    · rw [← CSSCode.card_support_eq_hammingNorm, CSSCode.support_def]
      have hset : (Finset.univ.filter fun q : Fin d × Fin d ↦ v q ≠ 0) =
          Finset.univ.image fun b : Fin d ↦ (b, ⟨0, hd⟩) := by
        ext ⟨b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, v,
          Prod.mk.injEq, Fin.ext_iff]
        by_cases hc : c.val = 0 <;> simp [hc, eq_comm]
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]

/-- The minimum distance of the general $[[d^2, 1, d]]$ Shor CSS code is $d$ for all $d \ge 1$. -/
theorem shorCSS_dist {d : ℕ} (hd : 1 ≤ d) : (shorCSS d).dist = d :=
  dist_eq_of_xDist_zDist (shorCSS_xDist hd) (shorCSS_zDist hd)

/-- The code rate of the general $[[d^2, 1, d]]$ Shor CSS code is $1 / d^2$ for all $d \ge 1$. -/
theorem shorCSS_codeRate {d : ℕ} (hd : 1 ≤ d) : cssCodeRate (shorCSS d) = 1 / (d ^ 2 : ℚ) := by
  rw [cssCodeRate_def, shorCSS_logicalDim hd, card_shorQubits]; push_cast; rfl

/-- Every $X$-stabilizer generator of `shorCSS d` has weight $2d$. -/
theorem shorCSS_xCheckWeight (d : ℕ) (r : Fin (d - 1)) : (shorCSS d).xCheckWeight r = 2 * d := by
  rw [CSSCode.xCheckWeight_def, CSSCode.xSupport_def, CSSCode.support_def]
  let b₀ : Fin d := ⟨r.val, by omega⟩
  let b₁ : Fin d := ⟨r.val + 1, by omega⟩
  have hne : b₀ ≠ b₁ := fun h ↦ by have := congrArg Fin.val h; simp [b₀, b₁] at this
  have hset : (Finset.univ.filter fun q : Fin d × Fin d ↦ (shorCSS d).hX.row r q ≠ 0) =
      ({b₀, b₁} : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d)) := by
    ext ⟨b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shorCSS_hX, Matrix.row_apply,
      shorXMatrix_apply, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, and_true,
      Fin.ext_iff, b₀, b₁]
    by_cases h : b.val = r.val ∨ b.val = r.val + 1 <;> simp [h]
  rw [hset, Finset.card_product, Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]

/-- Every $Z$-stabilizer generator of `shorCSS d` has weight $2$. -/
theorem shorCSS_zCheckWeight (d : ℕ) (r : Fin d × Fin (d - 1)) :
    (shorCSS d).zCheckWeight r = 2 := by
  rw [CSSCode.zCheckWeight_def, CSSCode.zSupport_def, CSSCode.support_def]
  let q₀ : Fin d × Fin d := (r.1, ⟨r.2.val, by omega⟩)
  let q₁ : Fin d × Fin d := (r.1, ⟨r.2.val + 1, by omega⟩)
  have hne : q₀ ≠ q₁ := fun h ↦ by
    have := congrArg (fun q : Fin d × Fin d ↦ q.2.val) h; simp [q₀, q₁] at this
  have hset : (Finset.univ.filter fun q : Fin d × Fin d ↦ (shorCSS d).hZ.row r q ≠ 0) =
      {q₀, q₁} := by
    ext ⟨b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shorCSS_hZ, Matrix.row_apply,
      shorZMatrix_apply, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, q₀, q₁]
    by_cases hb : b = r.1
    · subst hb
      simp only [true_and, Fin.ext_iff]
      by_cases hc : c.val = r.2.val ∨ c.val = r.2.val + 1 <;> simp [hc]
    · simp [hb]
  rw [hset, Finset.card_pair hne]

/-- The total number of stabilizer generators of `shorCSS d` is $d^2 - 1$ for $d \ge 1$. -/
theorem shorCSS_numStabilizers {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (Fin (d - 1)) + Fintype.card (Fin d × Fin (d - 1)) = d ^ 2 - 1 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  rcases d with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    have h : (m + 1) ^ 2 = m + (m + 1) * m + 1 := by ring
    omega

/-- The total stabilizer weight of `shorCSS d` is $4d(d - 1)$. -/
theorem shorCSS_totalStabilizerWeight (d : ℕ) :
    cssTotalStabilizerWeight (shorCSS d) = 4 * d * (d - 1) := by
  rw [cssTotalStabilizerWeight_def]
  simp only [shorCSS_xCheckWeight, shorCSS_zCheckWeight, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

/-- The average stabilizer weight of the $[[d^2, 1, d]]$ Shor code equals $4d / (d + 1)$ for
$d \ge 2$. -/
theorem shorCSS_avgStabilizerWeight_eq {d : ℕ} (hd : 2 ≤ d) :
    cssAvgStabilizerWeight (shorCSS d) = (4 * d : ℚ) / (d + 1 : ℚ) := by
  rw [cssAvgStabilizerWeight_def, shorCSS_totalStabilizerWeight, shorCSS_numStabilizers (by omega)]
  have h1 : 1 ≤ d := by omega
  have h2 : 1 ≤ d ^ 2 := by nlinarith
  have hd_sub : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := Nat.cast_sub h1
  have hd_sq_sub : ((d ^ 2 - 1 : ℕ) : ℚ) = (d : ℚ) ^ 2 - 1 := by
    rw [Nat.cast_sub h2, Nat.cast_pow, Nat.cast_one]
  have hne1 : (d : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have hne2 : (d : ℚ) + 1 ≠ 0 := by positivity
  have hne3 : (d : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℚ) ^ 2 - 1 = ((d : ℚ) - 1) * ((d : ℚ) + 1) := by ring
    rw [this]; exact mul_ne_zero hne1 hne2
  push_cast
  rw [hd_sub, hd_sq_sub]
  field_simp [hne2, hne3]
  ring

/-- The average stabilizer weight of the $[[d^2, 1, d]]$ Shor code is strictly less than $4$ for
all $d \ge 2$. -/
theorem shorCSS_avgStabilizerWeight_lt_four {d : ℕ} (hd : 2 ≤ d) :
    cssAvgStabilizerWeight (shorCSS d) < 4 := by
  rw [shorCSS_avgStabilizerWeight_eq hd]
  rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (d : ℚ) + 1)]
  linarith

/-- The average stabilizer weight of the $[[d^2, 1, d]]$ Shor code is at most $4$ for $d \ge 2$. -/
theorem shorCSS_avgStabilizerWeight_le_four {d : ℕ} (hd : 2 ≤ d) :
    cssAvgStabilizerWeight (shorCSS d) ≤ 4 :=
  le_of_lt (shorCSS_avgStabilizerWeight_lt_four hd)

/-- Number of grouped recovery rules $(1 + d) 2^{d - 1}$ for the $[[d^2, 1, d]]$ Shor code. -/
def shorGroupedRecoveryRules (d : ℕ) : ℕ :=
  (1 + d) * 2 ^ (d - 1)

/-- Definitional expansion of `shorGroupedRecoveryRules`. -/
theorem shorGroupedRecoveryRules_def (d : ℕ) :
    shorGroupedRecoveryRules d = (1 + d) * 2 ^ (d - 1) := by rfl

/-- Size $2^{d^2 - 1}$ of the full syndrome space for the $[[d^2, 1, d]]$ Shor code. -/
def shorFullSyndromeSpaceSize (d : ℕ) : ℕ :=
  2 ^ (d ^ 2 - 1)

/-- Definitional expansion of `shorFullSyndromeSpaceSize`. -/
theorem shorFullSyndromeSpaceSize_def (d : ℕ) :
    shorFullSyndromeSpaceSize d = 2 ^ (d ^ 2 - 1) := by rfl

/-- For the $[[9, 1, 3]]$ Shor code ($d = 3$), grouped decoding requires $16$ recovery rules. -/
theorem shorGroupedRecoveryRules_three : shorGroupedRecoveryRules 3 = 16 := by
  norm_num [shorGroupedRecoveryRules_def]

/-- For the $[[9, 1, 3]]$ Shor code ($d = 3$), the full syndrome space has $256$ elements. -/
theorem shorFullSyndromeSpaceSize_three : shorFullSyndromeSpaceSize 3 = 256 := by
  norm_num [shorFullSyndromeSpaceSize_def]

/-- For every $d \ge 2$, the grouped recovery rule count $(1 + d) 2^{d - 1}$ is strictly smaller
than the full syndrome space size $2^{d^2 - 1}$. -/
theorem shorGroupedRecoveryRules_lt_shorFullSyndromeSpaceSize {d : ℕ} (hd : 2 ≤ d) :
    shorGroupedRecoveryRules d < shorFullSyndromeSpaceSize d := by
  rw [shorGroupedRecoveryRules_def, shorFullSyndromeSpaceSize_def]
  have hpow : 1 + d < 2 ^ d := by
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
  have hsq : 2 * d ≤ d ^ 2 := by nlinarith
  have hd2 : d ≤ d ^ 2 - d := by omega
  have hexp : (d ^ 2 - d) + (d - 1) = d ^ 2 - 1 := by omega
  have hmul := Nat.mul_lt_mul_of_pos_right
    (hpow.trans_le (Nat.pow_le_pow_right (by norm_num) hd2)) (Nat.two_pow_pos (d - 1))
  simpa only [← pow_add, hexp] using hmul

end ShorCSS

end Papers.arxiv_2510_21030
