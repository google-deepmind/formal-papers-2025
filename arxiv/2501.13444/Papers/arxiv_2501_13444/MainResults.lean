module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Komoto, Kenta Kasai, "Explicit
   Construction of Quantum Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and
   Girth 12", arXiv:2501.13444 (v2), https://arxiv.org/abs/2501.13444v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13444.ClassicalGirth
public import Papers.arxiv_2501_13444.QuantumOrthogonal
public import Papers.arxiv_2501_13444.SpatialCoupling

import Mathlib.Tactic.FinCases

/-!
# Headline Quantum, Non-Binary, Spatially Coupled Girth-12 Results and Counterexamples

This module combines the classical girth-12 analysis (`ClassicalGirth`), orthogonal quantum
pairs and finite-field extensions (`QuantumOrthogonal`), and spatially coupled QC-LDPC codes
(`SpatialCoupling`) from Daiki Komoto and Kenta Kasai, *Explicit Construction of Quantum
Quasi-Cyclic Low-Density Parity-Check Codes with Column Weight 2 and Girth 12*
(`arXiv:2501.13444v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13444.quantumHX_tannerGraph_egirth_eq_twelve`,
  `Papers.arxiv_2501_13444.quantumHX_tannerGraph_girth_eq_twelve`,
  `Papers.arxiv_2501_13444.quantumHZ_tannerGraph_girth_eq_twelve`,
  `Papers.arxiv_2501_13444.quantum_tannerGraph_girth_eq_twelve_even`: girth `12` and extended
  girth `12` for both `quantumHX` and `quantumHZ` when `L = 2 * m ≥ 6` (`3 ≤ m`) and
  `P ≥ 2 ^ (L + 1)`.
* `Papers.arxiv_2501_13444.exists_eight_cycle_classicalFullMatrix_two`,
  `Papers.arxiv_2501_13444.classicalFullMatrix_two_girth_le_eight`,
  `Papers.arxiv_2501_13444.exists_eight_cycle_classicalFullMatrix_two_of_le`: explicit simple
  8-cycle for `L = 4` (`m = 2`) for all `P ≥ 6` (and `P ≥ 32`).
* `Papers.arxiv_2501_13444.quantum_galoisField_extension_girth_twelve`: simultaneous non-binary
  extension over `GaloisField 2 e` (`2 ≤ e`), CSS orthogonality, and exact girth `12` for
  `3 ≤ m` and `2 ^ (2 * m + 1) ≤ P`.
* `Papers.arxiv_2501_13444.scHGamma`, `Papers.arxiv_2501_13444.scHDelta`,
  `Papers.arxiv_2501_13444.sc_galoisField_extension_girth_twelve`: spatially coupled non-binary
  (`SCNB-QC-LDPC`) orthogonal CSS pair over `GaloisField 2 e` (`2 ≤ e`) preserving Tanner graph
  isomorphism `≃g` and exact girth `12`.
* `Papers.arxiv_2501_13444.scHX_nonempty_cssCode_girth_twelve_witness`: joint non-vacuity
  check on a genuinely non-degenerate spatially coupled CSS code of girth `12`.
* `Papers.arxiv_2501_13444.baseThreeFullMatrix`,
  `Papers.arxiv_2501_13444.baseThreeFullMatrix_486_girth_le_eight`,
  `Papers.arxiv_2501_13444.baseThreeFullMatrix_756_girth_le_eight`,
  `Papers.arxiv_2501_13444.baseThreeSCMatrix_551124_girth_le_eight`: explicit 8-cycle
  counterexamples disproving the generalized base-`n > 2` thresholds `P₀ = 2 n^(L-1)` and
  `P₁ = 2 n^(L-1) (n^L + 1)` at `n = 3, L = 6`.

## Source correspondence

* `IEEE-conference-template-062824.tex:794-798`, `appendix.tex:143-159`:
  `exists_eight_cycle_classicalFullMatrix_two`,
  `classicalFullMatrix_two_girth_le_eight`.
* `IEEE-conference-template-062824.tex:1010-1013`, `appendix.tex:181-184`:
  `quantumHX_tannerGraph_girth_eq_twelve`,
  `quantumHZ_tannerGraph_girth_eq_twelve`, `quantum_tannerGraph_girth_eq_twelve_even`.
* `IEEE-conference-template-062824.tex:1121-1126, 1231-1235`, `appendix.tex:188-200`:
  `quantum_galoisField_extension_girth_twelve`.
* `IEEE-conference-template-062824.tex:1506-1509, 1604-1607`:
  `sc_galoisField_extension_girth_twelve`,
  `scHX_nonempty_cssCode_girth_twelve_witness`.
* `IEEE-conference-template-062824.tex:1612-1613`: base-`3, L = 6` counterexamples.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 9,
Theorem 12,
Definition 10,
and the generalized base-`n` remark (`IEEE-conference-template-062824.tex:1612-1613`).
-/

public section

namespace Papers.arxiv_2501_13444

open Finset Matrix SimpleGraph TauCeti

section QuantumGirthTwelve

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m + 1)`, the Tanner graph of `quantumHX m P`
has extended girth `12`. -/
theorem quantumHX_tannerGraph_egirth_eq_twelve {m P : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m + 1) ≤ P) :
    (quantumHX m P).tannerGraph.egirth = 12 := by
  rw [quantumHX_eq_classicalFullMatrix]
  exact classicalFullMatrix_egirth_eq_twelve hm hP

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m + 1)`, the Tanner graph of `quantumHZ m P`
has extended girth `12`. -/
theorem quantumHZ_tannerGraph_egirth_eq_twelve {m P : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m + 1) ≤ P) :
    (quantumHZ m P).tannerGraph.egirth = 12 := by
  rw [← quantumHX_tannerGraph_egirth_eq]
  exact quantumHX_tannerGraph_egirth_eq_twelve hm hP

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m + 1)`, the Tanner graph of `quantumHX m P`
has girth `12`. -/
theorem quantumHX_tannerGraph_girth_eq_twelve {m P : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m + 1) ≤ P) :
    (quantumHX m P).tannerGraph.girth = 12 := by
  rw [quantumHX_eq_classicalFullMatrix]
  exact classicalFullMatrix_girth_eq_twelve hm hP

/-- For `m ≥ 3` (`L = 2 * m ≥ 6`) and `P ≥ 2 ^ (2 * m + 1)`, the Tanner graph of `quantumHZ m P`
has girth `12` (`\label{thr:QC-QLDPC-achieve-girth12}` via `\label{thr:H_X-H_Z-equiv}`). -/
theorem quantumHZ_tannerGraph_girth_eq_twelve {m P : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m + 1) ≤ P) :
    (quantumHZ m P).tannerGraph.girth = 12 := by
  rw [← quantumHX_tannerGraph_girth_eq]
  exact quantumHX_tannerGraph_girth_eq_twelve hm hP

/-- Even-row-weight form of `\label{thr:QC-QLDPC-achieve-girth12}`: for even `L ≥ 6` and
`P ≥ 2 ^ (L + 1)`, both `quantumHX (L / 2) P` and `quantumHZ (L / 2) P` form an orthogonal binary
CSS pair whose Tanner graphs have girth `12` and extended girth `12`. -/
theorem quantum_tannerGraph_girth_eq_twelve_even {L P : ℕ} (hEven : Even L) (hL : 6 ≤ L)
    (hP : 2 ^ (L + 1) ≤ P) :
    let _ : NeZero P := ⟨(lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hP).ne'⟩
    IsCSSPair (quantumHX (L / 2) P) (quantumHZ (L / 2) P) ∧
      (quantumHX (L / 2) P).tannerGraph.girth = 12 ∧
      (quantumHZ (L / 2) P).tannerGraph.girth = 12 ∧
      (quantumHX (L / 2) P).tannerGraph.egirth = 12 ∧
      (quantumHZ (L / 2) P).tannerGraph.egirth = 12 := by
  have hPpos : 0 < P := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hP
  have hNeZeroP : NeZero P := ⟨hPpos.ne'⟩
  have hm : 3 ≤ L / 2 := by omega
  have h2m : 2 * (L / 2) + 1 = L + 1 := by
    rcases hEven with ⟨k, rfl⟩
    omega
  rw [← h2m] at hP
  exact ⟨quantum_isCSSPair (L / 2) P,
    quantumHX_tannerGraph_girth_eq_twelve hm hP,
    quantumHZ_tannerGraph_girth_eq_twelve hm hP,
    quantumHX_tannerGraph_egirth_eq_twelve hm hP,
    quantumHZ_tannerGraph_egirth_eq_twelve hm hP⟩

end QuantumGirthTwelve

section CounterexampleL4

private theorem natCast_zmod_ne_zero_of_lt {P k : ℕ} (hk0 : 0 < k) (hkP : k < P) :
    (k : ZMod P) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.not_dvd_of_pos_of_lt hk0 hkP h0

private theorem lFourAdj_inl_inr {P : ℕ} (v : (Fin 2 ⊕ Fin 2) × ZMod P) (c : Fin 2 × ZMod P)
    (h : c.2 = v.2 + match c.1, v.1 with
      | 0, .inl l => ((2 ^ l.1 : ℕ) : ZMod P)
      | 1, .inl l => ((2 ^ (cyclicPred l).1 : ℕ) : ZMod P)
      | 0, .inr l => ((2 ^ (2 + l.1) : ℕ) : ZMod P)
      | 1, .inr l => ((2 ^ (2 + (cyclicPred l).1) : ℕ) : ZMod P)) :
    (classicalFullMatrix 2 P).tannerGraph.Adj (.inr c) (.inl v) := by
  rw [classicalFullMatrix_def, qcMatrix_tannerGraph_adj_inr_inl]
  rcases Fin.exists_fin_two.mp ⟨c.1, rfl⟩ with hj | hj <;> rcases hv : v.1 with l | l <;>
    rw [hj] at h ⊢
  · rw [hv] at h
    rw [classicalFullArray_inl, classicalHalfArray_apply, classicalHalfShift_zero]
    exact h
  · rw [hv] at h
    rw [classicalFullArray_inr, classicalRightArray_apply, classicalRightShift_zero]
    exact h
  · rw [hv] at h
    rw [classicalFullArray_inl, classicalHalfArray_apply, classicalHalfShift_one]
    exact h
  · rw [hv] at h
    rw [classicalFullArray_inr, classicalRightArray_apply, classicalRightShift_one]
    exact h

/-- In the case `L = 4` (`m = 2`), for every `P ≥ 6`, `(classicalFullMatrix 2 P).tannerGraph`
contains an explicit simple cycle of length `8`. -/
theorem exists_eight_cycle_classicalFullMatrix_two {P : ℕ} (hP : 6 ≤ P) :
    ∃ (u : ((Fin 2 ⊕ Fin 2) × ZMod P) ⊕ (Fin 2 × ZMod P))
      (w : (classicalFullMatrix 2 P).tannerGraph.Walk u u), w.IsCycle ∧ w.length = 8 := by
  have hz3 : (3 : ZMod P) ≠ 0 := natCast_zmod_ne_zero_of_lt (k := 3) (by decide) (by omega)
  have hz5 : (5 : ZMod P) ≠ 0 := natCast_zmod_ne_zero_of_lt (k := 5) (by decide) (by omega)
  let c₀ : Fin 2 × ZMod P := (0, 1); let c₁ : Fin 2 × ZMod P := (1, 5)
  let c₂ : Fin 2 × ZMod P := (0, 6); let c₃ : Fin 2 × ZMod P := (1, 2)
  let v₀ : (Fin 2 ⊕ Fin 2) × ZMod P := (.inl 0, 0)
  let v₁ : (Fin 2 ⊕ Fin 2) × ZMod P := (.inr 0, -3)
  let v₂ : (Fin 2 ⊕ Fin 2) × ZMod P := (.inl 1, 4)
  let v₃ : (Fin 2 ⊕ Fin 2) × ZMod P := (.inr 1, -2)
  have hc₀v₀ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inr c₀) (.inl v₀) :=
    lFourAdj_inl_inr v₀ c₀ (by simp [c₀, v₀])
  have hv₀c₃ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inl v₀) (.inr c₃) :=
    (lFourAdj_inl_inr v₀ c₃ (by simp [c₃, v₀, val_cyclicPred])).symm
  have hc₃v₃ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inr c₃) (.inl v₃) :=
    lFourAdj_inl_inr v₃ c₃ (by simp [c₃, v₃, val_cyclicPred]; ring)
  have hv₃c₂ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inl v₃) (.inr c₂) :=
    (lFourAdj_inl_inr v₃ c₂ (by simp [c₂, v₃]; ring)).symm
  have hc₂v₂ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inr c₂) (.inl v₂) :=
    lFourAdj_inl_inr v₂ c₂ (by simp [c₂, v₂]; norm_num)
  have hv₂c₁ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inl v₂) (.inr c₁) :=
    (lFourAdj_inl_inr v₂ c₁ (by simp [c₁, v₂, val_cyclicPred]; ring)).symm
  have hc₁v₁ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inr c₁) (.inl v₁) :=
    lFourAdj_inl_inr v₁ c₁ (by simp [c₁, v₁, val_cyclicPred]; ring)
  have hv₁c₀ : (classicalFullMatrix 2 P).tannerGraph.Adj (.inl v₁) (.inr c₀) :=
    (lFourAdj_inl_inr v₁ c₀ (by simp [c₀, v₁]; ring)).symm
  let p : (classicalFullMatrix 2 P).tannerGraph.Walk (.inl v₀) (.inr c₀) :=
    Walk.cons hv₀c₃ <| Walk.cons hc₃v₃ <| Walk.cons hv₃c₂ <| Walk.cons hc₂v₂ <|
    Walk.cons hv₂c₁ <| Walk.cons hc₁v₁ <| Walk.cons hv₁c₀ .nil
  let w : (classicalFullMatrix 2 P).tannerGraph.Walk (.inr c₀) (.inr c₀) :=
    Walk.cons hc₀v₀ p
  refine ⟨.inr c₀, w, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  refine ⟨?_, by simp [w, p]⟩
  have hc02 : c₀ ≠ c₂ := fun h ↦ hz5 (by
    have h2 : (1 : ZMod P) = 6 := congrArg Prod.snd h
    linear_combination -h2)
  have hc13 : c₁ ≠ c₃ := fun h ↦ hz3 (by
    have h2 : (5 : ZMod P) = 2 := congrArg Prod.snd h
    linear_combination h2)
  have hc01 : c₀ ≠ c₁ := fun h ↦ by cases congrArg Prod.fst h
  have hc03 : c₀ ≠ c₃ := fun h ↦ by cases congrArg Prod.fst h
  have hc12 : c₁ ≠ c₂ := fun h ↦ by cases congrArg Prod.fst h
  have hc23 : c₂ ≠ c₃ := fun h ↦ by cases congrArg Prod.fst h
  have hv01 : v₀ ≠ v₁ := fun h ↦ by cases congrArg Prod.fst h
  have hv02 : v₀ ≠ v₂ := fun h ↦ by cases congrArg Prod.fst h
  have hv03 : v₀ ≠ v₃ := fun h ↦ by cases congrArg Prod.fst h
  have hv12 : v₁ ≠ v₂ := fun h ↦ by cases congrArg Prod.fst h
  have hv13 : v₁ ≠ v₃ := fun h ↦ by cases congrArg Prod.fst h
  have hv23 : v₂ ≠ v₃ := fun h ↦ by cases congrArg Prod.fst h
  change [Sum.inl v₀, Sum.inr c₃, Sum.inl v₃, Sum.inr c₂, Sum.inl v₂, Sum.inr c₁, Sum.inl v₁,
    Sum.inr c₀].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, List.nodup_nil,
    and_self, true_and]
  refine ⟨⟨hv03, hv02, hv01⟩, ⟨hc23.symm, hc13.symm, hc03.symm⟩, ⟨hv23.symm, hv13.symm⟩,
    ⟨hc12.symm, hc02.symm⟩, hv12.symm, hc01.symm, trivial⟩

/-- In the case `L = 4` (`m = 2`), for every `P ≥ 6`, `(classicalFullMatrix 2 P).tannerGraph` is
not acyclic and satisfies `egirth ≤ 8`, `0 < girth`, and `girth ≤ 8`. -/
theorem classicalFullMatrix_two_girth_le_eight {P : ℕ} (hP : 6 ≤ P) :
    ¬ (classicalFullMatrix 2 P).tannerGraph.IsAcyclic ∧
      (classicalFullMatrix 2 P).tannerGraph.egirth ≤ 8 ∧
      0 < (classicalFullMatrix 2 P).tannerGraph.girth ∧
      (classicalFullMatrix 2 P).tannerGraph.girth ≤ 8 := by
  obtain ⟨u, w, hw, hlen⟩ := exists_eight_cycle_classicalFullMatrix_two hP
  have hnacyc : ¬ (classicalFullMatrix 2 P).tannerGraph.IsAcyclic := fun h ↦ h w hw
  have hpos : 0 < (classicalFullMatrix 2 P).tannerGraph.girth := by
    have := SimpleGraph.three_le_girth hnacyc; omega
  exact ⟨hnacyc, by simpa [hlen] using hw.egirth_le_length, hpos,
    by simpa [hlen] using hw.girth_le_length⟩

/-- Specialization of the `L = 4` 8-cycle counterexample to `P ≥ 2 ^ (4 + 1) = 32`. -/
theorem exists_eight_cycle_classicalFullMatrix_two_of_le {P : ℕ} (hP : 2 ^ (4 + 1) ≤ P) :
    (∃ (u : ((Fin 2 ⊕ Fin 2) × ZMod P) ⊕ (Fin 2 × ZMod P))
        (w : (classicalFullMatrix 2 P).tannerGraph.Walk u u), w.IsCycle ∧ w.length = 8) ∧
      (classicalFullMatrix 2 P).tannerGraph.girth ≤ 8 := by
  have hP6 : 6 ≤ P := le_trans (by decide : 6 ≤ 2 ^ (4 + 1)) hP
  exact ⟨exists_eight_cycle_classicalFullMatrix_two hP6,
    (classicalFullMatrix_two_girth_le_eight hP6).2.2.2⟩

end CounterexampleL4

section NonBinaryGirthTwelve

/-- Combined non-binary finite-field extension with girth `12`: for `3 ≤ m`, `2 ^ (2 * m + 1) ≤ P`,
and `2 ≤ e`, there exists a genuinely non-binary orthogonal CSS pair `(H_Γ, H_Δ)` over
`GaloisField 2 e` extending `(quantumHX m P, quantumHZ m P)` whose Tanner graphs both have exact
girth `12` and extended girth `12`. -/
theorem quantum_galoisField_extension_girth_twelve {m P e : ℕ} (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m + 1) ≤ P) (he : 2 ≤ e) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : NeZero P := ⟨(lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hP).ne'⟩
    ∃ HGamma HDelta : Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (GaloisField 2 e),
      IsFiniteFieldExtPair (quantumHX m P) (quantumHZ m P) HGamma HDelta ∧
      (∃ r c, HGamma r c ≠ 0 ∧ HGamma r c ≠ 1) ∧
      HGamma.tannerGraph.girth = 12 ∧
      HDelta.tannerGraph.girth = 12 ∧
      HGamma.tannerGraph.egirth = 12 ∧
      HDelta.tannerGraph.egirth = 12 := by
  have hP2m : 2 ^ (2 * m) ≤ P :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (2 * m))) hP
  obtain ⟨HGamma, HDelta, hPair, hNonBin, hGX, hGZ, hGirthX, hGirthZ⟩ :=
    quantum_galoisField_extension hm hP2m he
  have hegX : HGamma.tannerGraph.egirth = 12 := by
    rw [hGX]
    exact quantumHX_tannerGraph_egirth_eq_twelve hm hP
  have hegZ : HDelta.tannerGraph.egirth = 12 := by
    rw [hGZ]
    exact quantumHZ_tannerGraph_egirth_eq_twelve hm hP
  refine ⟨HGamma, HDelta, hPair, hNonBin, ?_, ?_, hegX, hegZ⟩
  · rw [hGirthX]
    exact quantumHX_tannerGraph_girth_eq_twelve hm hP
  · rw [hGirthZ]
    exact quantumHZ_tannerGraph_girth_eq_twelve hm hP

/-- Section `i_c` `X`-type non-binary check matrix lifted by `symmGamma α`. -/
def scSectionHGamma (m P i_c : ℕ) {K : Type*} [MonoidWithZero K] (α : Kˣ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) K :=
  gammaLiftMatrix (scLeftShifts m P i_c) (scRightShifts m P i_c) (symmGamma α)

/-- Spatially coupled `(n_c + 1) P × n_c P (2m)` non-binary `X`-type check matrix `H_Γ` over `K`.
-/
def scHGamma (m P n_c : ℕ) {K : Type*} [MonoidWithZero K] (α : Kˣ) :
    Matrix (Fin (n_c + 1) × ZMod P) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) K :=
  Matrix.of fun r c ↦
    if r.1.1 = c.1.1 then scSectionHGamma m P c.1.1 α (0, r.2) c.2
    else if r.1.1 = c.1.1 + 1 then scSectionHGamma m P c.1.1 α (1, r.2) c.2
    else 0

/-- Spatially coupled `(n_c + 1) P × n_c P (2m)` non-binary `Z`-type check matrix `H_Δ` over `K`,
obtained from `scHGamma` via `scRowRevPerm` and `scColSwapPerm`. -/
def scHDelta (m P n_c : ℕ) {K : Type*} [MonoidWithZero K] (α : Kˣ) :
    Matrix (Fin (n_c + 1) × ZMod P) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) K :=
  (scHGamma m P n_c α).submatrix (scRowRevPerm n_c P) (scColSwapPerm m P n_c)

private theorem scHGamma_hasSameSupport (m P n_c : ℕ) {K : Type*} [Semiring K] [Nontrivial K]
    (α : Kˣ) : HasSameSupport (scHGamma m P n_c α) (scHX m P n_c) := by
  rw [hasSameSupport_iff]; intro ⟨r, y⟩ ⟨i_c, col, x⟩
  have hsec := (hasSameSupport_iff _ _).mp
    (gammaLiftMatrix_hasSameSupport (scLeftShifts m P i_c.1)
      (scRightShifts m P i_c.1) (symmGamma α))
  simp only [scHGamma, scSectionHGamma, Matrix.of_apply, scHX_apply, scSectionHX_def,
    scSectionXArray_def]
  split_ifs
  · exact hsec (0, y) (col, x)
  · exact hsec (1, y) (col, x)
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩

private theorem scHDelta_hasSameSupport (m P n_c : ℕ) {K : Type*} [Semiring K] [Nontrivial K]
    (α : Kˣ) : HasSameSupport (scHDelta m P n_c α) (scHZ m P n_c) := by
  rw [hasSameSupport_iff]; intro r c
  rw [scHDelta, Matrix.submatrix_apply, ← scHX_submatrix_eq_scHZ, Matrix.submatrix_apply]
  exact (hasSameSupport_iff _ _).mp (scHGamma_hasSameSupport m P n_c α) _ _

/-- Spatially coupled non-binary pair `(scHGamma, scHDelta)` satisfies `IsFiniteFieldExtPair`
against `(scHX, scHZ)` and preserves Tanner-graph isomorphism
`scHGamma.tannerGraph ≃g scHDelta.tannerGraph`. -/
theorem scHGamma_isFiniteFieldExtPair {m P n_c : ℕ} [NeZero P] (hm : 3 ≤ m)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P) {K : Type*} [Field K] [CharP K 2] (α : Kˣ) :
    IsFiniteFieldExtPair (scHX m P n_c) (scHZ m P n_c) (scHGamma m P n_c α)
        (scHDelta m P n_c α) ∧
      Nonempty ((scHGamma m P n_c α).tannerGraph ≃g (scHDelta m P n_c α).tannerGraph) ∧
      (scHGamma m P n_c α).tannerGraph = (scHX m P n_c).tannerGraph ∧
      (scHDelta m P n_c α).tannerGraph = (scHZ m P n_c).tannerGraph := by
  have hSuppX := scHGamma_hasSameSupport (n_c := n_c) m P α
  have hSuppZ := scHDelta_hasSameSupport (n_c := n_c) m P α
  have hCSS : IsCSSPair (scHGamma m P n_c α) (scHDelta m P n_c α) := by
    change scHGamma m P n_c α * (scHDelta m P n_c α)ᵀ = 0
    ext ⟨rX, yX⟩ ⟨rZ, yZ⟩
    rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i_c _ ↦ ?_
    obtain ⟨hpair, _, _⟩ := symmGammaLift_isFiniteFieldExtPair (by omega : 1 ≤ m) α
      (scSection_finiteFieldExtCondition (i_c := i_c.1) hm hP)
    have hcomm : gammaLiftMatrix (scLeftShifts m P i_c.1) (scRightShifts m P i_c.1)
          (symmGamma α) *
        ((gammaLiftMatrix (scLeftShifts m P i_c.1) (scRightShifts m P i_c.1)
          (symmGamma α)).submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P))ᵀ = 0 :=
      hpair.isCSSPair
    have hsec (jX k' : Fin 2) :
        (∑ c : (Fin m ⊕ Fin m) × ZMod P,
          scSectionHGamma m P i_c.1 α (jX, yX) c *
            (scSectionHGamma m P i_c.1 α).submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P)
              (k', yZ) c) = 0 := by
      have hm_eq := congrArg (fun M ↦ M (jX, yX) (k', yZ)) hcomm
      simpa [Matrix.mul_apply, Matrix.transpose_apply, scSectionHGamma] using hm_eq
    have hrev : (Fin.rev rZ).1 = n_c + 1 - (rZ.1 + 1) := Fin.val_rev rZ
    have hrZ_le : rZ.1 ≤ n_c := Nat.lt_succ_iff.mp rZ.2
    have hi_le : i_c.1 + 1 ≤ n_c := i_c.2
    have hDelta_eq (col : Fin m ⊕ Fin m) (x : ZMod P) :
        scHDelta m P n_c α (rZ, yZ) (i_c, col, x) =
          if rZ.1 = n_c - 1 - i_c.1 then
            (scSectionHGamma m P i_c.1 α).submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P)
              (0, yZ) (col, x)
          else if rZ.1 = n_c - i_c.1 then
            (scSectionHGamma m P i_c.1 α).submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P)
              (1, yZ) (col, x)
          else 0 := by
      simp only [scHDelta, scHGamma, Matrix.submatrix_apply, scRowRevPerm_apply, Matrix.of_apply]
      have h0 : (Fin.rev rZ).1 = i_c.1 ↔ rZ.1 = n_c - i_c.1 := by rw [hrev]; omega
      have h1 : (Fin.rev rZ).1 = i_c.1 + 1 ↔ rZ.1 = n_c - 1 - i_c.1 := by rw [hrev]; omega
      have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
      have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
      have hc2 : (scColSwapPerm m P n_c (i_c, col, x)).2 = colSwapPerm 2 m P (col, x) := by
        rcases col with l | l
        · simp [scColSwapPerm_inl, colSwapPerm_inl]
        · simp [scColSwapPerm_inr, colSwapPerm_inr]
      have hc1 : (scColSwapPerm m P n_c (i_c, col, x)).1 = i_c := by
        rcases col with l | l
        · simp [scColSwapPerm_inl]
        · simp [scColSwapPerm_inr]
      simp only [h0, h1, rowRevPerm_apply, hrev0, hrev1, hc1, hc2]
      split_ifs <;> first | rfl | omega
    have hneX : i_c.1 + 1 ≠ i_c.1 := by omega
    have hneZ : n_c - i_c.1 ≠ n_c - 1 - i_c.1 := by omega
    have hterm (jX k' : Fin 2) :
        (∑ x : (Fin m ⊕ Fin m) × ZMod P,
          scSectionHGamma m P i_c.1 α (jX, yX) x *
            (scSectionHGamma m P i_c.1 α).submatrix (rowRevPerm 2 P) (colSwapPerm 2 m P)
              (k', yZ) x) = 0 := hsec jX k'
    simp only [Matrix.transpose_apply, scHGamma, Matrix.of_apply, hDelta_eq]
    by_cases hx0 : rX.1 = i_c.1 <;> by_cases hz0 : rZ.1 = n_c - 1 - i_c.1
    · simpa [hx0, hz0] using hterm 0 0
    · by_cases hz1 : rZ.1 = n_c - i_c.1
      · simpa [hx0, hz0, hz1, hneZ] using hterm 0 1
      · simp [hx0, hz0, hz1]
    · by_cases hx1 : rX.1 = i_c.1 + 1
      · simpa [hx0, hx1, hneX, hz0] using hterm 1 0
      · simp [hx0, hx1]
    · by_cases hx1 : rX.1 = i_c.1 + 1 <;> by_cases hz1 : rZ.1 = n_c - i_c.1
      · simpa [hx0, hx1, hneX, hz0, hz1, hneZ] using hterm 1 1
      all_goals simp [hx0, hx1, hz0, hz1]
  have hiso : (scHGamma m P n_c α).tannerGraph ≃g (scHDelta m P n_c α).tannerGraph :=
    { toEquiv := Equiv.sumCongr (scColSwapPerm m P n_c) (scRowRevPerm n_c P)
      map_rel_iff' := by
        rintro (v₁ | c₁) (v₂ | c₂)
        · simp [Matrix.tannerGraph_adj_inl_inl]
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.tannerGraph_adj_inl_inr,
            scHDelta, Matrix.submatrix_apply]
          rw [scRowRevPerm_involutive n_c P c₂, scColSwapPerm_involutive m P n_c v₁]
        · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Matrix.tannerGraph_adj_inr_inl,
            scHDelta, Matrix.submatrix_apply]
          rw [scRowRevPerm_involutive n_c P c₁, scColSwapPerm_involutive m P n_c v₂]
        · simp [Matrix.tannerGraph_adj_inr_inr] }
  exact ⟨⟨hSuppX, hSuppZ, hCSS⟩, ⟨hiso⟩, hSuppX.tannerGraph_eq, hSuppZ.tannerGraph_eq⟩

/-- Complete non-binary spatially coupled (`SCNB-QC-LDPC`) theorem over `GaloisField 2 e`
(`2 ≤ e`): for `3 ≤ m`, `1 ≤ n_c`, `P₁ = 2^(2m) * (2^(2m) + 1) ≤ P`, and the repaired condition
`2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))`, there exists a genuinely non-binary
orthogonal CSS pair `(H_Γ, H_Δ)` over `GaloisField 2 e` extending `(scHX m P n_c, scHZ m P n_c)`
whose Tanner graphs are isomorphic and both have exact girth `12` and extended girth `12`. -/
theorem sc_galoisField_extension_girth_twelve {m P n_c e : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n_c)
    (hP : 2 ^ (2 * m) * (2 ^ (2 * m) + 1) ≤ P)
    (hrep : 2 ^ (4 * m + 1) ≤ P ∨ Nat.Coprime P (2 ^ (2 * m))) (he : 2 ≤ e) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : NeZero P := ⟨(lt_of_lt_of_le (Nat.mul_pos (by positivity) (by positivity)) hP).ne'⟩
    ∃ HGamma HDelta :
        Matrix (Fin (n_c + 1) × ZMod P) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) (GaloisField 2 e),
      IsFiniteFieldExtPair (scHX m P n_c) (scHZ m P n_c) HGamma HDelta ∧
      (∃ r c, HGamma r c ≠ 0 ∧ HGamma r c ≠ 1) ∧
      Nonempty (HGamma.tannerGraph ≃g HDelta.tannerGraph) ∧
      HGamma.tannerGraph.girth = 12 ∧
      HDelta.tannerGraph.girth = 12 ∧
      HGamma.tannerGraph.egirth = 12 ∧
      HDelta.tannerGraph.egirth = 12 := by
  classical
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPpos : 0 < P := lt_of_lt_of_le (Nat.mul_pos (by positivity) (by positivity)) hP
  have hNeZeroP : NeZero P := ⟨hPpos.ne'⟩
  have hcard : Nat.card (GaloisField 2 e) = 2 ^ e := GaloisField.card 2 e (by omega)
  have hFintype : Fintype (GaloisField 2 e) := Fintype.ofFinite (GaloisField 2 e)
  have h4 : 4 ≤ 2 ^ e := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) he)
  let S : Finset (GaloisField 2 e) := (Finset.univ.erase 0).erase 1
  have hS_pos : 0 < S.card := by
    have ha : (Finset.univ : Finset (GaloisField 2 e)).card - 1 ≤
        (Finset.univ.erase (0 : GaloisField 2 e)).card := Finset.pred_card_le_card_erase
    have hb : (Finset.univ.erase (0 : GaloisField 2 e)).card - 1 ≤ S.card :=
      Finset.pred_card_le_card_erase
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at ha; omega
  obtain ⟨αval, hαmem⟩ := Finset.card_pos.mp hS_pos
  have hα0 : αval ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hαmem).2).1
  have hα1 : αval ≠ 1 := (Finset.mem_erase.mp hαmem).1
  let α : (GaloisField 2 e)ˣ := Units.mk0 αval hα0
  obtain ⟨hExt, hiso, hGX, hGZ⟩ := scHGamma_isFiniteFieldExtPair (n_c := n_c) hm hP α
  refine ⟨scHGamma m P n_c α, scHDelta m P n_c α, hExt, ?_, hiso, ?_, ?_, ?_, ?_⟩
  · let i₀ : Fin n_c := ⟨0, hn⟩; let r₀ : Fin (n_c + 1) := ⟨0, by omega⟩
    let l₀ : Fin m := ⟨0, by omega⟩
    refine ⟨(r₀, scLeftShifts m P 0 l₀), (i₀, .inl l₀, (0 : ZMod P)), ?_⟩
    have hne : qcMatrix (ZMod 2) (hagiwaraImaiXArray (scLeftShifts m P 0) (scRightShifts m P 0))
        ((0 : Fin 2), scLeftShifts m P 0 l₀) (.inl l₀, (0 : ZMod P)) ≠ 0 := by
      simp [hagiwaraImaiXArray_inl, cpmPerm_apply]
    have hsymm :
        symmGamma (K := (GaloisField 2 e)ˣ) α (0 : Fin 2) (.inl l₀, (0 : ZMod P)) = α := by
      have hm0 : 0 < m := by omega
      change symmGamma (K := (GaloisField 2 e)ˣ) α (0 : Fin 2) (.inl ⟨0, hm0⟩, (0 : ZMod P)) = α
      exact symmGamma_zero_inl_zero (m := m) (P := P) α hm0 (0 : ZMod P)
    have hval : scHGamma m P n_c α (r₀, scLeftShifts m P 0 l₀) (i₀, .inl l₀, (0 : ZMod P)) =
        (α : GaloisField 2 e) := by
      rw [scHGamma, Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      change scSectionHGamma m P i₀.1 α ((0 : Fin 2), scLeftShifts m P 0 l₀) (.inl l₀, 0) = _
      have hi0 : i₀.1 = 0 := rfl
      rw [hi0, scSectionHGamma, gammaLiftMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hne h),
        hsymm]
    rw [hval]
    exact ⟨Units.ne_zero α, hα1⟩
  · rw [hGX]; exact scHX_tannerGraph_girth_eq_twelve hm hn hP hrep
  · rw [hGZ]; exact scHZ_tannerGraph_girth_eq_twelve hm hn hP hrep
  · rw [hGX]; exact scHX_tannerGraph_egirth_eq_twelve hm hn hP hrep
  · rw [hGZ]; exact scHZ_tannerGraph_egirth_eq_twelve hm hn hP hrep

end NonBinaryGirthTwelve

section BaseThreeCounterexamples

/-- Base-`3` single-section `(2, 2m, P)` parity-check matrix
(`IEEE-conference-template-062824.tex:1612-1613`). -/
def baseThreeFullMatrix (m P : ℕ) :
    Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  qcMatrix (ZMod 2) fun j col ↦ match col with
    | .inl l => cpmPerm ((3 ^ (cyclicSub l j.1).1 : ℕ) : ZMod P)
    | .inr l => cpmPerm ((3 ^ (m + (cyclicSub l j.1).1) : ℕ) : ZMod P)

/-- Base-`3` spatially coupled parity-check matrix `H_X` with section offset `2 * m` for odd
sections. -/
def baseThreeSCMatrix (m P n_c : ℕ) :
    Matrix (Fin (n_c + 1) × ZMod P) (Fin n_c × (Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
  Matrix.of fun r c ↦
    let off := if Even c.1.1 then 0 else 2 * m
    let sec : Matrix (Fin 2 × ZMod P) ((Fin m ⊕ Fin m) × ZMod P) (ZMod 2) :=
      qcMatrix (ZMod 2) fun j col ↦ match col with
        | .inl l => cpmPerm ((3 ^ (off + (cyclicSub l j.1).1) : ℕ) : ZMod P)
        | .inr l => cpmPerm ((3 ^ (off + m + (cyclicSub l j.1).1) : ℕ) : ZMod P)
    if r.1.1 = c.1.1 then sec (0, r.2) c.2
    else if r.1.1 = c.1.1 + 1 then sec (1, r.2) c.2
    else 0

private theorem baseThreeFull_adj {P : ℕ} (v : (Fin 3 ⊕ Fin 3) × ZMod P) (c : Fin 2 × ZMod P)
    (h : c.2 = v.2 + match c.1, v.1 with
      | 0, .inl l => ((3 ^ l.1 : ℕ) : ZMod P)
      | 1, .inl l => ((3 ^ (cyclicPred l).1 : ℕ) : ZMod P)
      | 0, .inr l => ((3 ^ (3 + l.1) : ℕ) : ZMod P)
      | 1, .inr l => ((3 ^ (3 + (cyclicPred l).1) : ℕ) : ZMod P)) :
    (baseThreeFullMatrix 3 P).tannerGraph.Adj (.inr c) (.inl v) := by
  rw [baseThreeFullMatrix, qcMatrix_tannerGraph_adj_inr_inl]
  rcases Fin.exists_fin_two.mp ⟨c.1, rfl⟩ with hj | hj <;> rcases hv : v.1 with l | l <;>
    rw [hj] at h ⊢
  · rw [hv] at h; rw [cpmPerm_apply, Fin.val_zero, cyclicSub_zero]; exact h
  · rw [hv] at h; rw [cpmPerm_apply, Fin.val_zero, cyclicSub_zero]; exact h
  · rw [hv] at h; rw [cpmPerm_apply, Fin.val_one, cyclicSub_one]; exact h
  · rw [hv] at h; rw [cpmPerm_apply, Fin.val_one, cyclicSub_one]; exact h

private lemma eight_cycle_girth_le_eight {V : Type*}
    {G : SimpleGraph V} {c₀ c₁ c₂ c₃ v₀ v₁ v₂ v₃ : V}
    (hc₀v₀ : G.Adj c₀ v₀) (hv₀c₃ : G.Adj v₀ c₃) (hc₃v₃ : G.Adj c₃ v₃) (hv₃c₂ : G.Adj v₃ c₂)
    (hc₂v₂ : G.Adj c₂ v₂) (hv₂c₁ : G.Adj v₂ c₁) (hc₁v₁ : G.Adj c₁ v₁) (hv₁c₀ : G.Adj v₁ c₀)
    (hnd : [v₀, c₃, v₃, c₂, v₂, c₁, v₁, c₀].Nodup) :
    (∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ w.length = 8) ∧ G.girth ≤ 8 := by
  let w : G.Walk c₀ c₀ :=
    Walk.cons hc₀v₀ <| Walk.cons hv₀c₃ <| Walk.cons hc₃v₃ <| Walk.cons hv₃c₂ <|
    Walk.cons hc₂v₂ <| Walk.cons hv₂c₁ <| Walk.cons hc₁v₁ <| Walk.cons hv₁c₀ .nil
  have hnd_e : [s(c₀, v₀), s(v₀, c₃), s(c₃, v₃), s(v₃, c₂), s(c₂, v₂), s(v₂, c₁), s(c₁, v₁),
      s(v₁, c₀)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Sym2.eq_iff, List.nodup_nil, not_false_eq_true, true_and]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
      ⟨?_, ?_⟩⟩ <;> tauto
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨⟨by simpa [w] using hnd_e⟩, by simp [w],
      by simpa [w] using hnd⟩
  exact ⟨⟨c₀, w, hcyc, rfl⟩, hcyc.girth_le_length⟩

/-- Disproof of the base-`n = 3` threshold `P₀ = 2 * 3^(L - 1)` (`486`) for single-section
(`L = 6`, `m = 3`) matrices: both `P = 486 = P₀` and `P = 756 > P₀` contain a simple 8-cycle. -/
theorem baseThreeFullMatrix_486_girth_le_eight :
    486 = 2 * 3 ^ (6 - 1) ∧
    (∃ u, ∃ w : (baseThreeFullMatrix 3 486).tannerGraph.Walk u u, w.IsCycle ∧ w.length = 8) ∧
    (baseThreeFullMatrix 3 486).tannerGraph.girth ≤ 8 := by
  let c₀ : Fin 2 × ZMod 486 := (0, 27); let c₁ : Fin 2 × ZMod 486 := (1, 351)
  let c₂ : Fin 2 × ZMod 486 := (0, 405); let c₃ : Fin 2 × ZMod 486 := (1, 243)
  let v₀ : (Fin 3 ⊕ Fin 3) × ZMod 486 := (.inr 0, 0)
  let v₁ : (Fin 3 ⊕ Fin 3) × ZMod 486 := (.inr 2, 270)
  let v₂ : (Fin 3 ⊕ Fin 3) × ZMod 486 := (.inr 1, 324)
  let v₃ : (Fin 3 ⊕ Fin 3) × ZMod 486 := (.inr 2, 162)
  refine ⟨by decide, eight_cycle_girth_le_eight
    (baseThreeFull_adj v₀ c₀ (by decide))
    (baseThreeFull_adj v₀ c₃ (by
      change (243 : ZMod 486) = 0 + ((3 ^ (3 + (cyclicPred (0 : Fin 3)).1) : ℕ) : ZMod 486)
      rw [val_cyclicPred]; decide)).symm
    (baseThreeFull_adj v₃ c₃ (by
      change (243 : ZMod 486) = 162 + ((3 ^ (3 + (cyclicPred (2 : Fin 3)).1) : ℕ) : ZMod 486)
      rw [val_cyclicPred]; decide))
    (baseThreeFull_adj v₃ c₂ (by decide)).symm
    (baseThreeFull_adj v₂ c₂ (by decide))
    (baseThreeFull_adj v₂ c₁ (by
      change (351 : ZMod 486) = 324 + ((3 ^ (3 + (cyclicPred (1 : Fin 3)).1) : ℕ) : ZMod 486)
      rw [val_cyclicPred]; decide)).symm
    (baseThreeFull_adj v₁ c₁ (by
      change (351 : ZMod 486) = 270 + ((3 ^ (3 + (cyclicPred (2 : Fin 3)).1) : ℕ) : ZMod 486)
      rw [val_cyclicPred]; decide))
    (baseThreeFull_adj v₁ c₀ (by decide)).symm
    (by decide)⟩

/-- Even strictly above `P₀ = 2 * 3^(L - 1) = 486`, `baseThreeFullMatrix 3 756` admits a simple
8-cycle and has girth `≤ 8`. -/
theorem baseThreeFullMatrix_756_girth_le_eight :
    2 * 3 ^ (6 - 1) < 756 ∧
    (∃ u, ∃ w : (baseThreeFullMatrix 3 756).tannerGraph.Walk u u, w.IsCycle ∧ w.length = 8) ∧
    (baseThreeFullMatrix 3 756).tannerGraph.girth ≤ 8 := by
  let c₀ : Fin 2 × ZMod 756 := (0, 27); let c₁ : Fin 2 × ZMod 756 := (1, 621)
  let c₂ : Fin 2 × ZMod 756 := (0, 405); let c₃ : Fin 2 × ZMod 756 := (1, 243)
  let v₀ : (Fin 3 ⊕ Fin 3) × ZMod 756 := (.inr 0, 0)
  let v₁ : (Fin 3 ⊕ Fin 3) × ZMod 756 := (.inr 2, 540)
  let v₂ : (Fin 3 ⊕ Fin 3) × ZMod 756 := (.inr 0, 378)
  let v₃ : (Fin 3 ⊕ Fin 3) × ZMod 756 := (.inr 2, 162)
  refine ⟨by decide, eight_cycle_girth_le_eight
    (baseThreeFull_adj v₀ c₀ (by decide))
    (baseThreeFull_adj v₀ c₃ (by
      change (243 : ZMod 756) = 0 + ((3 ^ (3 + (cyclicPred (0 : Fin 3)).1) : ℕ) : ZMod 756)
      rw [val_cyclicPred]; decide)).symm
    (baseThreeFull_adj v₃ c₃ (by
      change (243 : ZMod 756) = 162 + ((3 ^ (3 + (cyclicPred (2 : Fin 3)).1) : ℕ) : ZMod 756)
      rw [val_cyclicPred]; decide))
    (baseThreeFull_adj v₃ c₂ (by decide)).symm
    (baseThreeFull_adj v₂ c₂ (by decide))
    (baseThreeFull_adj v₂ c₁ (by
      change (621 : ZMod 756) = 378 + ((3 ^ (3 + (cyclicPred (0 : Fin 3)).1) : ℕ) : ZMod 756)
      rw [val_cyclicPred]; decide)).symm
    (baseThreeFull_adj v₁ c₁ (by
      change (621 : ZMod 756) = 540 + ((3 ^ (3 + (cyclicPred (2 : Fin 3)).1) : ℕ) : ZMod 756)
      rw [val_cyclicPred]; decide))
    (baseThreeFull_adj v₁ c₀ (by decide)).symm
    (by decide)⟩

/-- Disproof of the base-`n = 3` spatial-coupling threshold
`P₁ = 2 * 3^(L - 1) * (3^L + 1) = 354780`: even at `P = 551124 > P₁`, `baseThreeSCMatrix 3 551124 2`
contains a simple 8-cycle inside odd section `i_c = 1`, so its girth is `≤ 8`. -/
theorem baseThreeSCMatrix_551124_girth_le_eight :
    2 * 3 ^ (6 - 1) * (3 ^ 6 + 1) < 551124 ∧
    (∃ u, ∃ w : (baseThreeSCMatrix 3 551124 2).tannerGraph.Walk u u, w.IsCycle ∧ w.length = 8) ∧
    (baseThreeSCMatrix 3 551124 2).tannerGraph.girth ≤ 8 := by
  let c₀ : Fin 3 × ZMod 551124 := (1, 19683); let c₁ : Fin 3 × ZMod 551124 := (2, 452709)
  let c₂ : Fin 3 × ZMod 551124 := (1, 295245); let c₃ : Fin 3 × ZMod 551124 := (2, 177147)
  let v₀ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 551124 := (1, .inr 0, 0)
  let v₁ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 551124 := (1, .inr 2, 393660)
  let v₂ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 551124 := (1, .inr 0, 275562)
  let v₃ : Fin 2 × (Fin 3 ⊕ Fin 3) × ZMod 551124 := (1, .inr 2, 118098)
  have adj_rl {c : Fin 3 × ZMod 551124} {l : Fin 3} {x : ZMod 551124} {j : Fin 2}
      (hc : c.1.1 = 1 + j.1)
      (hy : c.2 = x + ((3 ^ (6 + 3 + (cyclicSub l j.1).1) : ℕ) : ZMod 551124)) :
      (baseThreeSCMatrix 3 551124 2).tannerGraph.Adj (.inr c) (.inl (1, .inr l, x)) := by
    rw [Matrix.tannerGraph_adj_inr_inl, baseThreeSCMatrix, Matrix.of_apply]
    have hodd : ¬ Even (1 : Fin 2).1 := by decide
    have hj_branch : j = 0 ∨ j = 1 := Fin.exists_fin_two.mp ⟨j, rfl⟩
    rcases hj_branch with rfl | rfl
    · have hc1 : c.1.1 = (1 : Fin 2).1 := hc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
        qcMatrix_apply, cpmPerm_apply]
      simpa using hy
    · have hne : c.1.1 ≠ (1 : Fin 2).1 := by omega
      have hc2 : c.1.1 = (1 : Fin 2).1 + 1 := hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_left_iff.mpr fun h ↦ absurd hc2 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
        qcMatrix_apply, cpmPerm_apply]
      simpa using hy
  have hc₀v₀ := adj_rl (c := c₀) (l := 0) (x := 0) (j := 0) rfl (by
    change (19683 : ZMod 551124) = 0 + ((3 ^ (6 + 3 + (cyclicSub (0 : Fin 3) 0).1) : ℕ) :
      ZMod 551124)
    rw [cyclicSub_zero]; decide)
  have hv₀c₃ := (adj_rl (c := c₃) (l := 0) (x := 0) (j := 1) rfl (by
    change (177147 : ZMod 551124) = 0 + ((3 ^ (6 + 3 + (cyclicSub (0 : Fin 3) 1).1) : ℕ) :
      ZMod 551124)
    rw [cyclicSub_one, val_cyclicPred]; decide)).symm
  have hc₃v₃ := adj_rl (c := c₃) (l := 2) (x := 118098) (j := 1) rfl (by
    change (177147 : ZMod 551124) = 118098 +
      ((3 ^ (6 + 3 + (cyclicSub (2 : Fin 3) 1).1) : ℕ) : ZMod 551124)
    rw [cyclicSub_one, val_cyclicPred]; decide)
  have hv₃c₂ := (adj_rl (c := c₂) (l := 2) (x := 118098) (j := 0) rfl (by
    change (295245 : ZMod 551124) = 118098 +
      ((3 ^ (6 + 3 + (cyclicSub (2 : Fin 3) 0).1) : ℕ) : ZMod 551124)
    rw [cyclicSub_zero]; decide)).symm
  have hc₂v₂ := adj_rl (c := c₂) (l := 0) (x := 275562) (j := 0) rfl (by
    change (295245 : ZMod 551124) = 275562 +
      ((3 ^ (6 + 3 + (cyclicSub (0 : Fin 3) 0).1) : ℕ) : ZMod 551124)
    rw [cyclicSub_zero]; decide)
  have hv₂c₁ := (adj_rl (c := c₁) (l := 0) (x := 275562) (j := 1) rfl (by
    change (452709 : ZMod 551124) = 275562 +
      ((3 ^ (6 + 3 + (cyclicSub (0 : Fin 3) 1).1) : ℕ) : ZMod 551124)
    rw [cyclicSub_one, val_cyclicPred]; decide)).symm
  have hc₁v₁ := adj_rl (c := c₁) (l := 2) (x := 393660) (j := 1) rfl (by
    change (452709 : ZMod 551124) = 393660 +
      ((3 ^ (6 + 3 + (cyclicSub (2 : Fin 3) 1).1) : ℕ) : ZMod 551124)
    rw [cyclicSub_one, val_cyclicPred]; decide)
  have hv₁c₀ := (adj_rl (c := c₀) (l := 2) (x := 393660) (j := 0) rfl (by
    change (19683 : ZMod 551124) = 393660 +
      ((3 ^ (6 + 3 + (cyclicSub (2 : Fin 3) 0).1) : ℕ) : ZMod 551124)
    rw [cyclicSub_zero]; decide)).symm
  exact ⟨by decide, eight_cycle_girth_le_eight hc₀v₀ hv₀c₃ hc₃v₃ hv₃c₂ hc₂v₂ hv₂c₁ hc₁v₁ hv₁c₀
    (by decide)⟩

end BaseThreeCounterexamples

section JointNonVacuityWitness

/-- Joint non-vacuity sanity check on a concrete non-degenerate instance (`m = 3`, `L = 6`,
`n_c = 2`, `P = 4161 = P₁ + 1` odd): `scCSSCode 3 4161 2` is a genuine binary CSS code whose X and Z
Tanner graphs both achieve exact girth `12`, while `P = 4160 = P₁` exhibits girth `≤ 8`. -/
theorem scHX_nonempty_cssCode_girth_twelve_witness :
    let _ : NeZero 4161 := ⟨by decide⟩
    IsCSSPair (scCSSCode 3 4161 2).checkX (scCSSCode 3 4161 2).checkZ ∧
      (scHX 3 4161 2).tannerGraph.girth = 12 ∧
      (scHZ 3 4161 2).tannerGraph.girth = 12 ∧
      (scHX 3 4160 2).tannerGraph.girth ≤ 8 := by
  have hNeZero4161 : NeZero 4161 := ⟨by decide⟩
  have hP : 2 ^ (2 * 3) * (2 ^ (2 * 3) + 1) ≤ 4161 := by decide
  have hodd : Odd 4161 := ⟨2080, by decide⟩
  exact ⟨(scCSSCode 3 4161 2).isCSSPair,
    scHX_girth_eq_twelve_of_odd (by decide) (by decide) hP hodd,
    scHZ_girth_eq_twelve_of_odd (by decide) (by decide) hP hodd,
    scHX_counterexample_girth_le_eight⟩

end JointNonVacuityWitness

end Papers.arxiv_2501_13444
