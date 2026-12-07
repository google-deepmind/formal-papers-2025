module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepalakshmi D, Lisa Mathew, "Hexagonal
   Picture Scanning Automata", arXiv:2508.07779v1, https://arxiv.org/abs/2508.07779. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07779.Automata

/-!
# Equivalences of Hexagonal Picture Language Families and Separation Witnesses

This module formalizes Theorems 1, 2, 5, 6, Lemma 1, Corollaries 1–14, and Theorems 7–12 of
Deepalakshmi D and Lisa Mathew, *Hexagonal Picture Scanning Automata* (`arXiv:2508.07779v1`),
together with compiling separation and counterexample witnesses for the formalization notes on
Theorems 2 and 6 and Corollaries 7 and 8.

## Main results

* `theorem_1` & `ghbfaFamily_dHBFA_eq_smul_dirOp`: characterization of `L_{d_{HBFA}}(GHBFA)` as
  `f_d(L_d(GHBFA))` for all twelve direction modes (`main.tex` lines 514–552).
* `theorem_2`, `theorem_2_det` & `theorem_2_literal_counterexample`: repaired inverse-symmetry
  characterizations `L_d(GHBFA) = f_d⁻¹(L_{d_{HBFA}}(GHBFA))` (and deterministic counterparts)
  together with a counterexample to the uninverted rotation clauses (`main.tex` lines 554–603).
* `theorem_5`, `theorem_6` & `theorem_6_literal_counterexample`: analogous GHRFA characterizations
  and counterexample (`main.tex` lines 688–755).
* `lemma_1`, `corollary_1`–`corollary_6`, `theorem_7`, `theorem_8`: vertical-axis (`D_1`)
  equivalences (`main.tex` lines 757–850).
* `corollary_7`, `corollary_8`, `corollary_7_counterexample_D3`, `corollary_8_counterexample_D2`,
  `corollary_9`–`corollary_12`, `theorem_9`–`theorem_12`: Axis-2 (`D_2`) and Axis-1 (`D_3`)
  equivalences (`main.tex` lines 852–1002).
* `corollary_13` & `corollary_14`: decomposition of `L(GHBFA)` into three GHRFA classes and
  closure of `L(GHBFA)` under all operations in `H` (`main.tex` lines 1003–1013).
* `three_axis_families_pairwise_ne` & `figure1_nonvacuity_witness`: non-degeneracy showing that
  the three axis families are pairwise distinct over any nonempty alphabet, plus concrete Figure 1
  witnesses.
-/

namespace Papers.arxiv_2508_07779

public section

/-! ### Theorem 1 & Theorem 5: `L_{d_0} = f_d(L_d)` -/

/-- General form of Theorem 1: for every direction `d`, `L_{d_{HBFA}}(GHBFA) = f_d(L_d(GHBFA))`. -/
theorem ghbfaFamily_dHBFA_eq_smul_dirOp (α : Type*) (d : ScanDir) :
    ghbfaFamily α dHBFA = applyFamily (dirOp d) (ghbfaFamily α d) := by
  ext L
  constructor
  · rintro ⟨Q, hfin, M, hdir, rfl⟩
    have hlang : (M.withDir d).language ∈ ghbfaFamily α d :=
      ⟨Q, hfin, M.withDir d, rfl, rfl⟩
    refine ⟨(M.withDir d).language, hlang, ?_⟩
    have hwd := GHBFA.language_withDir_dHBFA (M.withDir d)
    have hM : (M.withDir d).withDir dHBFA = M := by
      cases M
      dsimp only at hdir
      subst hdir
      rfl
    rw [hM] at hwd
    exact hwd.symm
  · rintro ⟨K, ⟨Q, hfin, M, rfl, rfl⟩, rfl⟩
    exact ⟨Q, hfin, M.withDir dHBFA, rfl, GHBFA.language_withDir_dHBFA M⟩

/-- Deterministic version of `ghbfaFamily_dHBFA_eq_smul_dirOp`. -/
theorem ghbdfaFamily_dHBFA_eq_smul_dirOp (α : Type*) (d : ScanDir) :
    ghbdfaFamily α dHBFA = applyFamily (dirOp d) (ghbdfaFamily α d) := by
  rw [← theorem_3, ← theorem_3]
  exact ghbfaFamily_dHBFA_eq_smul_dirOp α d

/-- **Theorem 1** (`main.tex` lines 514–552): `L_{d_{HBFA}}(GHBFA)` coincides with
`f_d(L_d(GHBFA))` for all eleven remaining direction modes `d ∈ D`. -/
theorem theorem_1 (α : Type*) :
    ghbfaFamily α dHBFA = applyFamily opr5 (ghbfaFamily α .upRightCW) ∧
    ghbfaFamily α dHBFA = applyFamily opR1 (ghbfaFamily α .downRightCCW) ∧
    ghbfaFamily α dHBFA = applyFamily opr0 (ghbfaFamily α .upCW) ∧
    ghbfaFamily α dHBFA = applyFamily opR2 (ghbfaFamily α .upRightCCW) ∧
    ghbfaFamily α dHBFA = applyFamily opr1 (ghbfaFamily α .upLeftCW) ∧
    ghbfaFamily α dHBFA = applyFamily opr2 (ghbfaFamily α .downLeftCW) ∧
    ghbfaFamily α dHBFA = applyFamily opR3 (ghbfaFamily α .upCCW) ∧
    ghbfaFamily α dHBFA = applyFamily opR4 (ghbfaFamily α .upLeftCCW) ∧
    ghbfaFamily α dHBFA = applyFamily opr3 (ghbfaFamily α .downCW) ∧
    ghbfaFamily α dHBFA = applyFamily opR5 (ghbfaFamily α .downLeftCCW) ∧
    ghbfaFamily α dHBFA = applyFamily opr4 (ghbfaFamily α .downRightCW) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ghbfaFamily_dHBFA_eq_smul_dirOp α _

/-- General form of Theorem 5: for every direction `d`, `L_{d_{HRFA}}(GHRFA) = f_d(L_d(GHRFA))`. -/
theorem ghrfaFamily_dHRFA_eq_smul_dirOp (α : Type*) (d : ScanDir) :
    ghrfaFamily α dHRFA = applyFamily (dirOp d) (ghrfaFamily α d) := by
  ext L
  constructor
  · rintro ⟨Q, hfin, M, hdir, rfl⟩
    have hlang : (M.withDir d).language ∈ ghrfaFamily α d :=
      ⟨Q, hfin, M.withDir d, rfl, rfl⟩
    refine ⟨(M.withDir d).language, hlang, ?_⟩
    have hwd := GHRFA.language_withDir_dHRFA (M.withDir d)
    have hM : (M.withDir d).withDir dHRFA = M := by
      cases M
      dsimp only at hdir
      subst hdir
      rfl
    rw [hM] at hwd
    exact hwd.symm
  · rintro ⟨K, ⟨Q, hfin, M, rfl, rfl⟩, rfl⟩
    exact ⟨Q, hfin, M.withDir dHRFA, rfl, GHRFA.language_withDir_dHRFA M⟩

/-- **Theorem 5** (`main.tex` lines 688–715): `L_{d_{HRFA}}(GHRFA)` coincides with
`f_d(L_d(GHRFA))` for all eleven remaining direction modes `d ∈ D'`. -/
theorem theorem_5 (α : Type*) :
    ghrfaFamily α dHRFA = applyFamily opr5 (ghrfaFamily α .upRightCW) ∧
    ghrfaFamily α dHRFA = applyFamily opR1 (ghrfaFamily α .downRightCCW) ∧
    ghrfaFamily α dHRFA = applyFamily opr0 (ghrfaFamily α .upCW) ∧
    ghrfaFamily α dHRFA = applyFamily opR2 (ghrfaFamily α .upRightCCW) ∧
    ghrfaFamily α dHRFA = applyFamily opr1 (ghrfaFamily α .upLeftCW) ∧
    ghrfaFamily α dHRFA = applyFamily opr2 (ghrfaFamily α .downLeftCW) ∧
    ghrfaFamily α dHRFA = applyFamily opR3 (ghrfaFamily α .upCCW) ∧
    ghrfaFamily α dHRFA = applyFamily opR4 (ghrfaFamily α .upLeftCCW) ∧
    ghrfaFamily α dHRFA = applyFamily opr3 (ghrfaFamily α .downCW) ∧
    ghrfaFamily α dHRFA = applyFamily opR5 (ghrfaFamily α .downLeftCCW) ∧
    ghrfaFamily α dHRFA = applyFamily opr4 (ghrfaFamily α .downRightCW) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ghrfaFamily_dHRFA_eq_smul_dirOp α _

/-! ### Repaired Theorem 2 & Theorem 6: `L_d = f_d⁻¹(L_{d_0})` -/

/-- General form of repaired Theorem 2: `L_d(GHBFA) = f_d⁻¹(L_{d_{HBFA}}(GHBFA))`. -/
theorem ghbfaFamily_eq_inv_dirOp_smul (α : Type*) (d : ScanDir) :
    ghbfaFamily α d = applyFamily (dirOp d)⁻¹ (ghbfaFamily α dHBFA) :=
  applyFamily_eq_iff.mp (ghbfaFamily_dHBFA_eq_smul_dirOp α d).symm

/-- Deterministic form of repaired Theorem 2: `L_d(GHBDFA) = f_d⁻¹(L_{d_{HBFA}}(GHBDFA))`. -/
theorem ghbdfaFamily_eq_inv_dirOp_smul (α : Type*) (d : ScanDir) :
    ghbdfaFamily α d = applyFamily (dirOp d)⁻¹ (ghbdfaFamily α dHBFA) := by
  rw [← theorem_3, ← theorem_3]
  exact ghbfaFamily_eq_inv_dirOp_smul α d

/-- General form of repaired Theorem 6: `L_d(GHRFA) = f_d⁻¹(L_{d_{HRFA}}(GHRFA))`. -/
theorem ghrfaFamily_eq_inv_dirOp_smul (α : Type*) (d : ScanDir) :
    ghrfaFamily α d = applyFamily (dirOp d)⁻¹ (ghrfaFamily α dHRFA) :=
  applyFamily_eq_iff.mp (ghrfaFamily_dHRFA_eq_smul_dirOp α d).symm

/-- **Theorem 2 (repaired)** (`main.tex` lines 554–603): exact characterization of each of the
eleven non-standard GHBFA language families as `f_d⁻¹(L_{d_{HBFA}}(GHBFA))` written in standard
composition normal form over `{R_1, r_1}`. See `theorem_2_literal_counterexample` for why the
uninverted rotation clauses in the paper fail over every nonempty alphabet. -/
theorem theorem_2 (α : Type*) :
    ghbfaFamily α .upRightCW =
      applyFamily (opr1 * ((opR1 * opR1) * (opR1 * opR1))) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .downRightCCW =
      applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1))) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .upCW =
      applyFamily (opr1 * (opR1 * ((opR1 * opR1) * (opR1 * opR1)))) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .upRightCCW =
      applyFamily ((opR1 * opR1) * (opR1 * opR1)) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .upLeftCW =
      applyFamily opr1 (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .downLeftCW =
      applyFamily (opr1 * opR1) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .upCCW =
      applyFamily (opR1 * (opR1 * opR1)) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .upLeftCCW =
      applyFamily (opR1 * opR1) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .downCW =
      applyFamily (opr1 * (opR1 * opR1)) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .downLeftCCW =
      applyFamily opR1 (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .downRightCW =
      applyFamily (opr1 * (opR1 * (opR1 * opR1))) (ghbfaFamily α dHBFA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ghbfaFamily_eq_inv_dirOp_smul]; rfl)

/-- **Theorem 2 (deterministic counterpart, repaired)** (`main.tex` line 602): the same eleven
characterizations hold for `L_d(GHBDFA)`. -/
theorem theorem_2_det (α : Type*) :
    ghbdfaFamily α .upRightCW =
      applyFamily (opr1 * ((opR1 * opR1) * (opR1 * opR1))) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .downRightCCW =
      applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1))) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .upCW =
      applyFamily (opr1 * (opR1 * ((opR1 * opR1) * (opR1 * opR1)))) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .upRightCCW =
      applyFamily ((opR1 * opR1) * (opR1 * opR1)) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .upLeftCW =
      applyFamily opr1 (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .downLeftCW =
      applyFamily (opr1 * opR1) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .upCCW =
      applyFamily (opR1 * (opR1 * opR1)) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .upLeftCCW =
      applyFamily (opR1 * opR1) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .downCW =
      applyFamily (opr1 * (opR1 * opR1)) (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .downLeftCCW =
      applyFamily opR1 (ghbdfaFamily α dHBFA) ∧
    ghbdfaFamily α .downRightCW =
      applyFamily (opr1 * (opR1 * (opR1 * opR1))) (ghbdfaFamily α dHBFA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ghbdfaFamily_eq_inv_dirOp_smul]; rfl)

/-- **Theorem 6 (repaired)** (`main.tex` lines 717–755): exact characterization of each of the
eleven non-standard GHRFA language families as `f_d⁻¹(L_{d_{HRFA}}(GHRFA))` written in standard
composition normal form over `{R_1, r_1}`. -/
theorem theorem_6 (α : Type*) :
    ghrfaFamily α .upRightCW =
      applyFamily (opr1 * ((opR1 * opR1) * (opR1 * opR1))) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .downRightCCW =
      applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1))) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .upCW =
      applyFamily (opr1 * (opR1 * ((opR1 * opR1) * (opR1 * opR1)))) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .upRightCCW =
      applyFamily ((opR1 * opR1) * (opR1 * opR1)) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .upLeftCW =
      applyFamily opr1 (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .downLeftCW =
      applyFamily (opr1 * opR1) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .upCCW =
      applyFamily (opR1 * (opR1 * opR1)) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .upLeftCCW =
      applyFamily (opR1 * opR1) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .downCW =
      applyFamily (opr1 * (opR1 * opR1)) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .downLeftCCW =
      applyFamily opR1 (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .downRightCW =
      applyFamily (opr1 * (opR1 * (opR1 * opR1))) (ghrfaFamily α dHRFA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ghrfaFamily_eq_inv_dirOp_smul]; rfl)

/-! ### Section 5: Equivalences of Language Families (`main.tex` lines 756–1013) -/

/-- **Lemma 1** (`main.tex` lines 757–770): `L_d(GHRFA) = r_0(L_d(GHRFA))` for all `d ∈ D_1`. -/
theorem lemma_1 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD1) :
    ghrfaFamily α d = applyFamily opr0 (ghrfaFamily α d) := by
  have hcomm : opr0 * (dirOp d)⁻¹ = (dirOp d)⁻¹ * opr0 := by
    rw [mem_dirSetD1_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  rw [ghrfaFamily_eq_inv_dirOp_smul α d, ← applyFamily_mul, hcomm, applyFamily_mul,
    ← ghrfaFamily_dHRFA_eq_opr0]

/-- **Corollary 1** (`main.tex` lines 772–782): horizontal reflection identifies opposite vertical
directions in `D_1`. -/
theorem corollary_1 (α : Type*) :
    ghrfaFamily α .downCCW = ghrfaFamily α .upCW ∧
    ghrfaFamily α .downCW = ghrfaFamily α .upCCW := by
  constructor
  · calc
      ghrfaFamily α .downCCW
          = applyFamily opr0 (ghrfaFamily α dHRFA) := ghrfaFamily_dHRFA_eq_opr0 α
      _ = ghrfaFamily α .upCW := by
            rw [ghrfaFamily_eq_inv_dirOp_smul α .upCW]; rfl
  · calc
      ghrfaFamily α .downCW
          = applyFamily (dirOp .downCW)⁻¹ (ghrfaFamily α dHRFA) :=
              ghrfaFamily_eq_inv_dirOp_smul α .downCW
      _ = applyFamily (dirOp .downCW)⁻¹ (applyFamily opr0 (ghrfaFamily α dHRFA)) := by
              rw [← ghrfaFamily_dHRFA_eq_opr0]
      _ = applyFamily (dirOp .upCCW)⁻¹ (ghrfaFamily α dHRFA) := by
              rw [← applyFamily_mul]; rfl
      _ = ghrfaFamily α .upCCW := (ghrfaFamily_eq_inv_dirOp_smul α .upCCW).symm

/-- **Corollary 2** (`main.tex` lines 784–786): `L_d(GHRFA) = r_3(L_d(GHRFA))` for all `d ∈ D_1`
(the source prints `$D_v$` for the vertical direction set `D_1`). -/
theorem corollary_2 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD1) :
    ghrfaFamily α d = applyFamily opr3 (ghrfaFamily α d) := by
  have hr3 : ghrfaFamily α dHRFA = applyFamily opr3 (ghrfaFamily α dHRFA) := by
    calc
      ghrfaFamily α dHRFA
          = applyFamily opr0 (ghrfaFamily α dHRFA) := ghrfaFamily_dHRFA_eq_opr0 α
      _ = applyFamily opr0 (applyFamily opR3 (ghrfaFamily α dHRFA)) := by
            rw [← ghrfaFamily_dHRFA_eq_opR3]
      _ = applyFamily opr3 (ghrfaFamily α dHRFA) := by
            rw [← applyFamily_mul]; rfl
  have hcomm : opr3 * (dirOp d)⁻¹ = (dirOp d)⁻¹ * opr3 := by
    rw [mem_dirSetD1_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  rw [ghrfaFamily_eq_inv_dirOp_smul α d, ← applyFamily_mul, hcomm, applyFamily_mul, ← hr3]

/-- **Corollary 3** (`main.tex` lines 787–797): vertical reflection `r_3` identifies left-to-right
and right-to-left vertical scanning modes in `D_1`. -/
theorem corollary_3 (α : Type*) :
    ghrfaFamily α .downCCW = ghrfaFamily α .downCW ∧
    ghrfaFamily α .upCW = ghrfaFamily α .upCCW := by
  have hr3 := corollary_2 α (d := .downCCW) downCCW_mem_dirSetD1
  constructor
  · calc
      ghrfaFamily α .downCCW = applyFamily opr3 (ghrfaFamily α dHRFA) := hr3
      _ = ghrfaFamily α .downCW := by
            rw [ghrfaFamily_eq_inv_dirOp_smul α .downCW]; rfl
  · rw [← (corollary_1 α).1, ← (corollary_1 α).2]
    calc
      ghrfaFamily α .downCCW = applyFamily opr3 (ghrfaFamily α dHRFA) := hr3
      _ = ghrfaFamily α .downCW := by
            rw [ghrfaFamily_eq_inv_dirOp_smul α .downCW]; rfl

/-- **Corollary 4** (`main.tex` lines 799–801):
`L_{d_{HBFA}}(GHBFA) = r_0(L_{d_{HBFA}}(GHBFA))`. -/
theorem corollary_4 (α : Type*) :
    ghbfaFamily α dHBFA = applyFamily opr0 (ghbfaFamily α dHBFA) := by
  rw [theorem_4]
  exact ghrfaFamily_dHRFA_eq_opr0 α

/-- **Corollary 5** (`main.tex` lines 803–805):
`L_{d_{HBFA}}(GHBFA) = r_3(L_{d_{HBFA}}(GHBFA))`. -/
theorem corollary_5 (α : Type*) :
    ghbfaFamily α dHBFA = applyFamily opr3 (ghbfaFamily α dHBFA) := by
  rw [theorem_4]
  exact corollary_2 α (d := dHRFA) dHRFA_mem_dirSetD1

/-- **Corollary 6** (`main.tex` lines 807–809):
`L_{d_{HBFA}}(GHBFA) = R_3(L_{d_{HBFA}}(GHBFA))`. -/
theorem corollary_6 (α : Type*) :
    ghbfaFamily α dHBFA = applyFamily opR3 (ghbfaFamily α dHBFA) := by
  calc
    ghbfaFamily α dHBFA
        = applyFamily opr0 (ghbfaFamily α dHBFA) := corollary_4 α
    _ = applyFamily opr0 (applyFamily opr3 (ghbfaFamily α dHBFA)) := by rw [← corollary_5]
    _ = applyFamily opR3 (ghbfaFamily α dHBFA) := by rw [← applyFamily_mul]; rfl

/-- **Theorem 7** (`main.tex` lines 810–836): `L_{d_{HBFA}}(GHBFA) = L_d(GHBFA)` for all four
vertical direction modes `d ∈ D_1`. -/
theorem theorem_7 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD1) :
    ghbfaFamily α dHBFA = ghbfaFamily α d := by
  rw [ghbfaFamily_eq_inv_dirOp_smul α d]
  rw [mem_dirSetD1_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · convert corollary_5 α using 2; decide
  · convert corollary_6 α using 2; decide
  · convert corollary_4 α using 2; decide
  · rw [dirOp_downCCW, inv_one, applyFamily_one]

/-- **Theorem 8** (`main.tex` lines 837–850): `L_{d_{HBFA}}(GHBFA) = L_d(GHRFA)` for all
`d ∈ D_1`. -/
theorem theorem_8 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD1) :
    ghbfaFamily α dHBFA = ghrfaFamily α d := by
  rw [theorem_4]
  rw [mem_dirSetD1_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact (corollary_3 α).1
  · exact (corollary_3 α).1.trans (corollary_1 α).2
  · exact (corollary_1 α).1
  · rfl

/-- Helper: stabilizer invariance of `applyFamily g (ghrfaFamily α dHRFA)` under any reflection
conjugate to `opr0` or `opr3` by `g`. -/
private theorem ghrfaFamily_invariance_of_conj (α : Type*) (d : ScanDir) (r s : DihedralGroup 6)
    (hs : ghrfaFamily α dHRFA = applyFamily s (ghrfaFamily α dHRFA))
    (hconj : r * (dirOp d)⁻¹ = (dirOp d)⁻¹ * s) :
    ghrfaFamily α d = applyFamily r (ghrfaFamily α d) := by
  rw [ghrfaFamily_eq_inv_dirOp_smul α d, ← applyFamily_mul, hconj, applyFamily_mul, ← hs]

/-- **Corollary 7 (repaired domain `D_2`)** (`main.tex` lines 852–854):
`L_d(GHRFA) = r_2(L_d(GHRFA))` for all `d ∈ D_2`. See `corollary_7_counterexample_D3` and
`corollary_7_counterexample_D1` showing that `r_2`-invariance fails on `D_3` and `D_1`. -/
theorem corollary_7 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD2) :
    ghrfaFamily α d = applyFamily opr2 (ghrfaFamily α d) := by
  rw [mem_dirSetD2_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    exact ghrfaFamily_invariance_of_conj α _ opr2 opr0 (ghrfaFamily_dHRFA_eq_opr0 α) (by decide)

/-- Companion reflection invariance for `D_2`: `L_d(GHRFA) = r_5(L_d(GHRFA))` for all `d ∈ D_2`.
This is the reflection symmetry underlying Corollary 10. -/
theorem ghrfaFamily_eq_opr5_of_mem_D2 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD2) :
    ghrfaFamily α d = applyFamily opr5 (ghrfaFamily α d) := by
  have hr3 := corollary_2 α (d := dHRFA) dHRFA_mem_dirSetD1
  rw [mem_dirSetD2_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    exact ghrfaFamily_invariance_of_conj α _ opr5 opr3 hr3 (by decide)

/-- **Corollary 8 (repaired domain `D_3`)** (`main.tex` lines 855–857):
`L_d(GHRFA) = r_4(L_d(GHRFA))` for all `d ∈ D_3`. See `corollary_8_counterexample_D2` and
`corollary_8_counterexample_D1` showing that `r_4`-invariance fails on `D_2` and `D_1`. -/
theorem corollary_8 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD3) :
    ghrfaFamily α d = applyFamily opr4 (ghrfaFamily α d) := by
  rw [mem_dirSetD3_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    exact ghrfaFamily_invariance_of_conj α _ opr4 opr0 (ghrfaFamily_dHRFA_eq_opr0 α) (by decide)

/-- Companion reflection invariance for `D_3`: `L_d(GHRFA) = r_1(L_d(GHRFA))` for all `d ∈ D_3`.
This is the reflection symmetry underlying Corollary 11. -/
theorem ghrfaFamily_eq_opr1_of_mem_D3 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD3) :
    ghrfaFamily α d = applyFamily opr1 (ghrfaFamily α d) := by
  have hr3 := corollary_2 α (d := dHRFA) dHRFA_mem_dirSetD1
  rw [mem_dirSetD3_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    exact ghrfaFamily_invariance_of_conj α _ opr1 opr3 hr3 (by decide)

/-- **Corollary 9** (`main.tex` lines 859–869): `r_2`-invariance pairs the directions in `D_2`. -/
theorem corollary_9 (α : Type*) :
    ghrfaFamily α .downRightCW = ghrfaFamily α .upLeftCCW ∧
    ghrfaFamily α .upLeftCW = ghrfaFamily α .downRightCCW := by
  constructor
  · calc
      ghrfaFamily α .downRightCW
          = applyFamily opr2 (ghrfaFamily α .downRightCW) :=
              corollary_7 α downRightCW_mem_dirSetD2
      _ = applyFamily (opr2 * (dirOp .downRightCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .downRightCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .upLeftCCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .upLeftCCW := (ghrfaFamily_eq_inv_dirOp_smul α .upLeftCCW).symm
  · calc
      ghrfaFamily α .upLeftCW
          = applyFamily opr2 (ghrfaFamily α .upLeftCW) :=
              corollary_7 α upLeftCW_mem_dirSetD2
      _ = applyFamily (opr2 * (dirOp .upLeftCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .upLeftCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .downRightCCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .downRightCCW := (ghrfaFamily_eq_inv_dirOp_smul α .downRightCCW).symm

/-- **Corollary 10** (`main.tex` lines 871–881): `r_5`-invariance pairs the directions in `D_2`. -/
theorem corollary_10 (α : Type*) :
    ghrfaFamily α .downRightCW = ghrfaFamily α .downRightCCW ∧
    ghrfaFamily α .upLeftCCW = ghrfaFamily α .upLeftCW := by
  constructor
  · calc
      ghrfaFamily α .downRightCW
          = applyFamily opr5 (ghrfaFamily α .downRightCW) :=
              ghrfaFamily_eq_opr5_of_mem_D2 α downRightCW_mem_dirSetD2
      _ = applyFamily (opr5 * (dirOp .downRightCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .downRightCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .downRightCCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .downRightCCW := (ghrfaFamily_eq_inv_dirOp_smul α .downRightCCW).symm
  · calc
      ghrfaFamily α .upLeftCCW
          = applyFamily opr5 (ghrfaFamily α .upLeftCCW) :=
              ghrfaFamily_eq_opr5_of_mem_D2 α upLeftCCW_mem_dirSetD2
      _ = applyFamily (opr5 * (dirOp .upLeftCCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .upLeftCCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .upLeftCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .upLeftCW := (ghrfaFamily_eq_inv_dirOp_smul α .upLeftCW).symm

/-- **Theorem 9** (`main.tex` lines 882–914): `r_1(L_{d_{HBFA}}(GHBFA)) = L_d(GHBFA)` for all
four Axis-2 direction modes `d ∈ D_2`. -/
theorem theorem_9 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD2) :
    applyFamily opr1 (ghbfaFamily α dHBFA) = ghbfaFamily α d := by
  rw [ghbfaFamily_eq_inv_dirOp_smul α d]
  rw [mem_dirSetD2_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · calc
      applyFamily opr1 (ghbfaFamily α dHBFA)
          = applyFamily (opr4 * opR3) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opr4 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_6]
      _ = applyFamily (dirOp .downRightCW)⁻¹ (ghbfaFamily α dHBFA) := rfl
  · calc
      applyFamily opr1 (ghbfaFamily α dHBFA)
          = applyFamily (opR2 * opr3) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opR2 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_5]
      _ = applyFamily (dirOp .upLeftCCW)⁻¹ (ghbfaFamily α dHBFA) := rfl
  · rfl
  · calc
      applyFamily opr1 (ghbfaFamily α dHBFA)
          = applyFamily (opR5 * opr0) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opR5 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_4]
      _ = applyFamily (dirOp .downRightCCW)⁻¹ (ghbfaFamily α dHBFA) := rfl

/-- **Theorem 10** (`main.tex` lines 915–930): `r_1(L_{d_{HBFA}}(GHBFA)) = L_d(GHRFA)` for all
`d ∈ D_2`. -/
theorem theorem_10 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD2) :
    applyFamily opr1 (ghbfaFamily α dHBFA) = ghrfaFamily α d := by
  have hbase : applyFamily opr1 (ghbfaFamily α dHBFA) = ghrfaFamily α .upLeftCW := by
    rw [theorem_4, ghrfaFamily_eq_inv_dirOp_smul α .upLeftCW]; rfl
  rw [mem_dirSetD2_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact hbase.trans ((corollary_10 α).2.symm.trans (corollary_9 α).1.symm)
  · exact hbase.trans (corollary_10 α).2.symm
  · exact hbase
  · exact hbase.trans (corollary_9 α).2

/-- **Corollary 11** (`main.tex` lines 932–942): `r_1`-invariance pairs the directions in `D_3`. -/
theorem corollary_11 (α : Type*) :
    ghrfaFamily α .downLeftCCW = ghrfaFamily α .downLeftCW ∧
    ghrfaFamily α .upRightCCW = ghrfaFamily α .upRightCW := by
  constructor
  · calc
      ghrfaFamily α .downLeftCCW
          = applyFamily opr1 (ghrfaFamily α .downLeftCCW) :=
              ghrfaFamily_eq_opr1_of_mem_D3 α downLeftCCW_mem_dirSetD3
      _ = applyFamily (opr1 * (dirOp .downLeftCCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .downLeftCCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .downLeftCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .downLeftCW := (ghrfaFamily_eq_inv_dirOp_smul α .downLeftCW).symm
  · calc
      ghrfaFamily α .upRightCCW
          = applyFamily opr1 (ghrfaFamily α .upRightCCW) :=
              ghrfaFamily_eq_opr1_of_mem_D3 α upRightCCW_mem_dirSetD3
      _ = applyFamily (opr1 * (dirOp .upRightCCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .upRightCCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .upRightCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .upRightCW := (ghrfaFamily_eq_inv_dirOp_smul α .upRightCW).symm

/-- **Corollary 12** (`main.tex` lines 944–954): `r_4`-invariance pairs the directions in `D_3`. -/
theorem corollary_12 (α : Type*) :
    ghrfaFamily α .downLeftCCW = ghrfaFamily α .upRightCW ∧
    ghrfaFamily α .downLeftCW = ghrfaFamily α .upRightCCW := by
  constructor
  · calc
      ghrfaFamily α .downLeftCCW
          = applyFamily opr4 (ghrfaFamily α .downLeftCCW) :=
              corollary_8 α downLeftCCW_mem_dirSetD3
      _ = applyFamily (opr4 * (dirOp .downLeftCCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .downLeftCCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .upRightCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .upRightCW := (ghrfaFamily_eq_inv_dirOp_smul α .upRightCW).symm
  · calc
      ghrfaFamily α .downLeftCW
          = applyFamily opr4 (ghrfaFamily α .downLeftCW) :=
              corollary_8 α downLeftCW_mem_dirSetD3
      _ = applyFamily (opr4 * (dirOp .downLeftCW)⁻¹) (ghrfaFamily α dHRFA) := by
              rw [ghrfaFamily_eq_inv_dirOp_smul α .downLeftCW, ← applyFamily_mul]
      _ = applyFamily (dirOp .upRightCCW)⁻¹ (ghrfaFamily α dHRFA) := rfl
      _ = ghrfaFamily α .upRightCCW := (ghrfaFamily_eq_inv_dirOp_smul α .upRightCCW).symm

/-- **Theorem 11** (`main.tex` lines 955–987): `r_5(L_{d_{HBFA}}(GHBFA)) = L_d(GHBFA)` for all
four Axis-1 direction modes `d ∈ D_3`. -/
theorem theorem_11 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD3) :
    applyFamily opr5 (ghbfaFamily α dHBFA) = ghbfaFamily α d := by
  rw [ghbfaFamily_eq_inv_dirOp_smul α d]
  rw [mem_dirSetD3_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · calc
      applyFamily opr5 (ghbfaFamily α dHBFA)
          = applyFamily (opR1 * opr0) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opR1 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_4]
      _ = applyFamily (dirOp .downLeftCCW)⁻¹ (ghbfaFamily α dHBFA) := rfl
  · calc
      applyFamily opr5 (ghbfaFamily α dHBFA)
          = applyFamily (opr2 * opR3) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opr2 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_6]
      _ = applyFamily (dirOp .downLeftCW)⁻¹ (ghbfaFamily α dHBFA) := rfl
  · calc
      applyFamily opr5 (ghbfaFamily α dHBFA)
          = applyFamily (opR4 * opr3) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opR4 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_5]
      _ = applyFamily (dirOp .upRightCCW)⁻¹ (ghbfaFamily α dHBFA) := rfl
  · rfl

/-- **Theorem 12** (`main.tex` lines 988–1002): `r_5(L_{d_{HBFA}}(GHBFA)) = L_d(GHRFA)` for all
`d ∈ D_3`. -/
theorem theorem_12 (α : Type*) {d : ScanDir} (hd : d ∈ dirSetD3) :
    applyFamily opr5 (ghbfaFamily α dHBFA) = ghrfaFamily α d := by
  have hbase : applyFamily opr5 (ghbfaFamily α dHBFA) = ghrfaFamily α .upRightCW := by
    rw [theorem_4, ghrfaFamily_eq_inv_dirOp_smul α .upRightCW]; rfl
  rw [mem_dirSetD3_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact hbase.trans (corollary_12 α).1.symm
  · exact hbase.trans ((corollary_11 α).2.symm.trans (corollary_12 α).2.symm)
  · exact hbase.trans (corollary_11 α).2.symm
  · exact hbase

/-- **Corollary 13** (`main.tex` lines 1003–1010): the total family `L(GHBFA)` is the union of
the three GHRFA families for `(s↓, ↺) ∈ D_1`, `(s↘, ↺) ∈ D_2`, and `(s↗, ↻) ∈ D_3`. -/
theorem corollary_13 (α : Type*) :
    ghbfaTotalFamily α =
      ghrfaFamily α .downCCW ∪ ghrfaFamily α .downRightCCW ∪ ghrfaFamily α .upRightCW := by
  ext L
  simp only [mem_ghbfaTotalFamily_iff, Set.mem_union]
  constructor
  · rintro ⟨d, hd⟩
    have hmem : d ∈ dirSetD1 ∪ dirSetD2 ∪ dirSetD3 := by
      rw [dirSet_partition]; trivial
    rcases hmem with (h1 | h2) | h3
    · left; left
      rw [← theorem_7 α h1] at hd
      rwa [← theorem_8 α (d := .downCCW) downCCW_mem_dirSetD1]
    · left; right
      rw [← theorem_9 α h2] at hd
      rwa [← theorem_10 α (d := .downRightCCW) downRightCCW_mem_dirSetD2]
    · right
      rw [← theorem_11 α h3] at hd
      rwa [← theorem_12 α (d := .upRightCW) upRightCW_mem_dirSetD3]
  · rintro ((h1 | h2) | h3)
    · refine ⟨dHBFA, ?_⟩
      rwa [theorem_8 α (d := .downCCW) downCCW_mem_dirSetD1]
    · refine ⟨.downRightCCW, ?_⟩
      rw [← theorem_9 α (d := .downRightCCW) downRightCCW_mem_dirSetD2,
        theorem_10 α (d := .downRightCCW) downRightCCW_mem_dirSetD2]
      exact h2
    · refine ⟨.upRightCW, ?_⟩
      rw [← theorem_11 α (d := .upRightCW) upRightCW_mem_dirSetD3,
        theorem_12 α (d := .upRightCW) upRightCW_mem_dirSetD3]
      exact h3

/-- **Corollary 14** (`main.tex` lines 1012–1013): `Op(L(GHBFA)) = L(GHBFA)` for every operation
`Op : DihedralGroup 6` (and in particular for every `Op ∈ H = nonIdOps`). -/
theorem corollary_14 (α : Type*) (g : DihedralGroup 6) :
    applyFamily g (ghbfaTotalFamily α) = ghbfaTotalFamily α := by
  rw [ghbfaTotalFamily_eq_iUnion, applyFamily_iUnion]
  ext L
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨d, hd⟩
    rw [ghbfaFamily_eq_inv_dirOp_smul α d, ← applyFamily_mul] at hd
    let d' := opDir ((g * (dirOp d)⁻¹)⁻¹)
    refine ⟨d', ?_⟩
    rw [ghbfaFamily_eq_inv_dirOp_smul α d']
    simpa [d', dirOp_opDir] using hd
  · rintro ⟨d, hd⟩
    let d' := opDir ((g⁻¹ * (dirOp d)⁻¹)⁻¹)
    refine ⟨d', ?_⟩
    rw [ghbfaFamily_eq_inv_dirOp_smul α d', ← applyFamily_mul]
    have hmul : g * (dirOp d')⁻¹ = (dirOp d)⁻¹ := by
      simp [d', dirOp_opDir]
    rw [hmul]
    rwa [← ghbfaFamily_eq_inv_dirOp_smul α d]

/-! ### Separation of the Three Axis Families & Counterexample Witnesses -/

/-- The language of all non-empty hexagonal pictures whose vertical side length `l` is even. -/
def evenFirstSideLang (α : Type*) : HexPictureLanguage α :=
  { P | Even P.l }

/-- Membership characterization for `evenFirstSideLang`. -/
@[simp] theorem mem_evenFirstSideLang_iff {α : Type*} (P : HexPicture α) :
    P ∈ evenFirstSideLang α ↔ Even P.l :=
  Iff.rfl

/-- A deterministic 4-state GHBFA recognizing `evenFirstSideLang α` in direction `dHBFA`:
states `0, 1` track the parity of the first vertical column, while `2` (forward) and `3`
(backward) accept all remaining columns once an even-length first column has been verified. -/
@[expose]
def evenFirstSideGHBFA (α : Type*) : GHBFA α (Fin 4) where
  forwardStates := { q | q ≠ 3 }
  trans
    | 0, some _ => {1}
    | 1, some _ => {0}
    | 0, none => {3}
    | 2, some _ => {2}
    | 2, none => {3}
    | 3, some _ => {3}
    | 3, none => {2}
    | _, _ => ∅
  start := 0
  accept := {0, 2, 3}
  dir := dHBFA
  start_forward := by decide
  trans_sym_forward := by
    intro q p a hq ht
    fin_cases q <;> fin_cases p <;> simp_all
  trans_sym_backward := by
    intro q p a hq ht
    fin_cases q <;> fin_cases p <;> simp_all
  trans_border := by
    intro q p ht
    fin_cases q <;> fin_cases p <;> simp_all

/-- `evenFirstSideGHBFA` is deterministic. -/
theorem evenFirstSideGHBFA_isDeterministic (α : Type*) :
    (evenFirstSideGHBFA α).IsDeterministic := by
  intro p x q₁ q₂ h₁ h₂
  fin_cases p <;> cases x <;> simp_all [evenFirstSideGHBFA]

private theorem evenFirstSide_eval_first {α : Type*} (w : List α) :
    ∀ b : Bool,
      (evenFirstSideGHBFA α).toNFA.evalFrom {if b then (0 : Fin 4) else 1} (w.map some) =
        {if b.xor (w.length % 2 == 1) then (0 : Fin 4) else 1} := by
  induction w with
  | nil =>
    intro b
    simp [NFA.evalFrom_nil]
  | cons a rest ih =>
    intro b
    rw [List.map_cons, NFA.evalFrom_cons]
    have hstep : (evenFirstSideGHBFA α).toNFA.stepSet {if b then (0 : Fin 4) else 1} (some a) =
        {if !b then (0 : Fin 4) else 1} := by
      cases b <;> ext y <;> fin_cases y <;>
        simp [evenFirstSideGHBFA, NFA.stepSet_singleton]
    rw [hstep, ih (!b)]
    have hpar : ((!b).xor (rest.length % 2 == 1)) = (b.xor ((rest.length + 1) % 2 == 1)) := by
      rcases Nat.mod_two_eq_zero_or_one rest.length with h | h <;>
        cases b <;> simp [h, Nat.add_mod]
    simp [hpar]

private theorem evenFirstSide_eval_done {α : Type*} (w : List (Option α)) :
    ∀ b : Bool,
      ∃ c : Bool,
        (evenFirstSideGHBFA α).toNFA.evalFrom {if b then (2 : Fin 4) else 3} w =
          {if c then (2 : Fin 4) else 3} := by
  induction w with
  | nil =>
    intro b
    exact ⟨b, by simp [NFA.evalFrom_nil]⟩
  | cons x rest ih =>
    intro b
    cases x with
    | some a =>
      have hstep : (evenFirstSideGHBFA α).toNFA.stepSet {if b then (2 : Fin 4) else 3} (some a) =
          {if b then (2 : Fin 4) else 3} := by
        cases b <;> ext y <;> fin_cases y <;>
          simp [evenFirstSideGHBFA, NFA.stepSet_singleton]
      rw [NFA.evalFrom_cons, hstep]
      exact ih b
    | none =>
      have hstep : (evenFirstSideGHBFA α).toNFA.stepSet {if b then (2 : Fin 4) else 3} none =
          {if !b then (2 : Fin 4) else 3} := by
        cases b <;> ext y <;> fin_cases y <;>
          simp [evenFirstSideGHBFA, NFA.stepSet_singleton]
      rw [NFA.evalFrom_cons, hstep]
      exact ih (!b)

/-- `evenFirstSideGHBFA` recognizes `evenFirstSideLang`. -/
theorem evenFirstSideGHBFA_language (α : Type*) :
    (evenFirstSideGHBFA α).language = evenFirstSideLang α := by
  ext P
  rw [GHBFA.mem_language_iff_nfa]
  obtain ⟨rest, hlines, hlen⟩ := first_line_length_dHBFA P
  rw [scanBoustrophedon_eq_intercalate, boustrophedonLines_eq_aux]
  unfold evenFirstSideLang
  rw [show (evenFirstSideGHBFA α).dir = dHBFA from rfl, hlines]
  simp only [boustrophedonLinesAux_false_cons, Set.mem_ofPred_eq]
  cases rest with
  | nil =>
    simp only [boustrophedonLinesAux_nil, intercalateBorder_singleton, NFA.mem_accepts]
    have hev := evenFirstSide_eval_first (α := α)
      ((axis0Cells P.l P.m P.n P.hl P.hm P.hn 0 (by have := P.hm; have := P.hn; omega)).map P.val)
      true
    simp only [Bool.true_xor, hlen, ↓reduceIte] at hev
    change (∃ s ∈ ({0, 2, 3} : Set (Fin 4)), s ∈ (evenFirstSideGHBFA α).toNFA.evalFrom {0} _) ↔ _
    rw [hev, Nat.even_iff]
    cases h : P.l % 2 with
    | zero => simp
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp
  | cons w₂ rest₂ =>
    simp only [boustrophedonLinesAux_true_cons, intercalateBorder_cons_cons, List.append_assoc,
      List.singleton_append, NFA.mem_accepts]
    have hev := evenFirstSide_eval_first (α := α)
      ((axis0Cells P.l P.m P.n P.hl P.hm P.hn 0 (by have := P.hm; have := P.hn; omega)).map P.val)
      true
    simp only [Bool.true_xor, hlen, ↓reduceIte] at hev
    change (∃ s ∈ ({0, 2, 3} : Set (Fin 4)),
      s ∈ (evenFirstSideGHBFA α).toNFA.evalFrom {0} (_ ++ _)) ↔ _
    rw [NFA.evalFrom_append, hev, NFA.evalFrom_cons, Nat.even_iff]
    cases h : P.l % 2 with
    | zero =>
      rw [show (if (!(0 == 1)) = true then (0 : Fin 4) else 1) = 0 by decide]
      have hstep : (evenFirstSideGHBFA α).toNFA.stepSet {(0 : Fin 4)} none = {(3 : Fin 4)} := by
        ext y; fin_cases y <;> simp [evenFirstSideGHBFA, NFA.stepSet_singleton]
      rw [hstep]
      obtain ⟨c, hc⟩ := evenFirstSide_eval_done (α := α)
        (intercalateBorder (w₂.reverse :: boustrophedonLinesAux false rest₂)) false
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      rw [hc]
      cases c <;> simp
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hstep : (evenFirstSideGHBFA α).toNFA.stepSet {(1 : Fin 4)} none = ∅ := by
        ext y; fin_cases y <;> simp [evenFirstSideGHBFA, NFA.stepSet_singleton]
      rw [hstep]
      have hempty : ∀ w : List (Option α), (evenFirstSideGHBFA α).toNFA.evalFrom ∅ w = ∅ := by
        intro w
        induction w with
        | nil => simp [NFA.evalFrom_nil]
        | cons x xs ih => simp [NFA.evalFrom_cons, NFA.stepSet_empty, ih]
      rw [hempty]
      simp

/-- `evenFirstSideLang` belongs to `L_{d_{HBFA}}(GHBFA)`. -/
theorem evenFirstSideLang_mem_ghbfaFamily (α : Type*) :
    evenFirstSideLang α ∈ ghbfaFamily α dHBFA :=
  ⟨Fin 4, inferInstance, evenFirstSideGHBFA α, rfl, evenFirstSideGHBFA_language α⟩

private theorem scanBoustrophedon_112_eq_121 {α : Type*} (a : α) :
    scanBoustrophedon dHBFA (HexPicture.const 1 1 2 le_rfl le_rfl (by omega) a) =
      scanBoustrophedon dHBFA (HexPicture.const 1 2 1 le_rfl (by omega) le_rfl a) := by
  rfl

private theorem mem_iff_112_121_of_mem_ghbfaFamily {α : Type*} (a : α)
    {L : HexPictureLanguage α} (hL : L ∈ ghbfaFamily α dHBFA) :
    HexPicture.const 1 1 2 le_rfl le_rfl (by omega) a ∈ L ↔
      HexPicture.const 1 2 1 le_rfl (by omega) le_rfl a ∈ L := by
  rcases hL with ⟨Q, _, M, hdir, rfl⟩
  rw [GHBFA.mem_language_iff_nfa, GHBFA.mem_language_iff_nfa, hdir,
    scanBoustrophedon_112_eq_121]

/-- Over every nonempty alphabet `α`, `R_1(L_{d_{HBFA}}(GHBFA)) ≠ L_{d_{HBFA}}(GHBFA)`. -/
theorem ghbfaFamily_dHBFA_ne_smul_opR1 (α : Type*) [Nonempty α] :
    ghbfaFamily α dHBFA ≠ applyFamily opR1 (ghbfaFamily α dHBFA) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro heq
  have hmem : applyLang opR1 (evenFirstSideLang α) ∈ ghbfaFamily α dHBFA := by
    rw [heq]
    exact ⟨evenFirstSideLang α, evenFirstSideLang_mem_ghbfaFamily α, rfl⟩
  have hiff := mem_iff_112_121_of_mem_ghbfaFamily a hmem
  rw [mem_applyLang_iff, mem_applyLang_iff] at hiff
  have hinv : opR1⁻¹ = opR5 := by decide
  rw [hinv] at hiff
  have h1 : ¬ Even (opR5 • HexPicture.const 1 1 2 le_rfl le_rfl (by omega) a).l := by
    simp [Nat.even_iff]
  have h2 : Even (opR5 • HexPicture.const 1 2 1 le_rfl (by omega) le_rfl a).l := by
    simp
  exact h1 (hiff.mpr h2)

/-- Over every nonempty alphabet `α`, `R_2(L_{d_{HBFA}}(GHBFA)) ≠ L_{d_{HBFA}}(GHBFA)`. -/
theorem ghbfaFamily_dHBFA_ne_smul_opR2 (α : Type*) [Nonempty α] :
    ghbfaFamily α dHBFA ≠ applyFamily opR2 (ghbfaFamily α dHBFA) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro heq
  have hmem : applyLang opR2 (evenFirstSideLang α) ∈ ghbfaFamily α dHBFA := by
    rw [heq]
    exact ⟨evenFirstSideLang α, evenFirstSideLang_mem_ghbfaFamily α, rfl⟩
  have hiff := mem_iff_112_121_of_mem_ghbfaFamily a hmem
  rw [mem_applyLang_iff, mem_applyLang_iff] at hiff
  have hinv : opR2⁻¹ = opR4 := by decide
  rw [hinv] at hiff
  have h1 : Even (opR4 • HexPicture.const 1 1 2 le_rfl le_rfl (by omega) a).l := by
    simp
  have h2 : ¬ Even (opR4 • HexPicture.const 1 2 1 le_rfl (by omega) le_rfl a).l := by
    simp [Nat.even_iff]
  exact h2 (hiff.mp h1)

/-- The three axis language families `L_0` (`D_1`), `r_1(L_0)` (`D_2`), and `r_5(L_0)` (`D_3`)
are pairwise distinct over every nonempty alphabet `α`. -/
theorem three_axis_families_pairwise_ne (α : Type*) [Nonempty α] :
    ghbfaFamily α dHBFA ≠ applyFamily opr1 (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α dHBFA ≠ applyFamily opr5 (ghbfaFamily α dHBFA) ∧
    applyFamily opr1 (ghbfaFamily α dHBFA) ≠ applyFamily opr5 (ghbfaFamily α dHBFA) := by
  have hr1_eq : applyFamily opr1 (ghbfaFamily α dHBFA) =
      applyFamily opR2 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily opr1 (ghbfaFamily α dHBFA)
          = applyFamily (opR2 * opr3) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opR2 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_5]
  have hr5_eq : applyFamily opr5 (ghbfaFamily α dHBFA) =
      applyFamily opR1 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily opr5 (ghbfaFamily α dHBFA)
          = applyFamily (opR1 * opr0) (ghbfaFamily α dHBFA) := rfl
      _ = applyFamily opR1 (ghbfaFamily α dHBFA) := by rw [applyFamily_mul, ← corollary_4]
  refine ⟨by rw [hr1_eq]; exact ghbfaFamily_dHBFA_ne_smul_opR2 α,
          by rw [hr5_eq]; exact ghbfaFamily_dHBFA_ne_smul_opR1 α, ?_⟩
  intro h
  rw [hr1_eq, hr5_eq] at h
  have h1 : applyFamily opR1⁻¹ (applyFamily opR2 (ghbfaFamily α dHBFA)) =
      applyFamily opR1⁻¹ (applyFamily opR1 (ghbfaFamily α dHBFA)) := congrArg (applyFamily opR1⁻¹) h
  rw [applyFamily_inv_applyFamily, ← applyFamily_mul, show opR1⁻¹ * opR2 = opR1 by decide] at h1
  exact ghbfaFamily_dHBFA_ne_smul_opR1 α h1.symm

/-- **Counterexample to the literal uninverted rotation clauses of Theorem 2** (`main.tex`
lines 561–564, 570–572, 586–588, 594–596): over every nonempty alphabet `α`, all four
non-involutive rotation clauses (`R_1, R_2, R_4, R_5`) fail because `f_d` was not inverted to
`f_d⁻¹`. -/
theorem theorem_2_literal_counterexample (α : Type*) [Nonempty α] :
    ghbfaFamily α .downRightCCW ≠ applyFamily opR1 (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .upRightCCW ≠ applyFamily (opR1 * opR1) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .upLeftCCW ≠
      applyFamily ((opR1 * opR1) * (opR1 * opR1)) (ghbfaFamily α dHBFA) ∧
    ghbfaFamily α .downLeftCCW ≠
      applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1))) (ghbfaFamily α dHBFA) := by
  obtain ⟨_, _, h12⟩ := three_axis_families_pairwise_ne α
  have hR1 : applyFamily opR1 (ghbfaFamily α dHBFA) = applyFamily opr5 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily opR1 (ghbfaFamily α dHBFA)
          = applyFamily opR1 (applyFamily opr0 (ghbfaFamily α dHBFA)) := by rw [← corollary_4]
      _ = applyFamily opr5 (ghbfaFamily α dHBFA) := by rw [← applyFamily_mul]; rfl
  have hR2 : applyFamily (opR1 * opR1) (ghbfaFamily α dHBFA) =
      applyFamily opr1 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily (opR1 * opR1) (ghbfaFamily α dHBFA)
          = applyFamily (opR1 * opR1) (applyFamily opr3 (ghbfaFamily α dHBFA)) := by
              rw [← corollary_5]
      _ = applyFamily opr1 (ghbfaFamily α dHBFA) := by rw [← applyFamily_mul]; rfl
  have hR4 : applyFamily ((opR1 * opR1) * (opR1 * opR1)) (ghbfaFamily α dHBFA) =
      applyFamily opr5 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily ((opR1 * opR1) * (opR1 * opR1)) (ghbfaFamily α dHBFA)
          = applyFamily ((opR1 * opR1) * (opR1 * opR1))
              (applyFamily opr3 (ghbfaFamily α dHBFA)) := by rw [← corollary_5]
      _ = applyFamily opr5 (ghbfaFamily α dHBFA) := by rw [← applyFamily_mul]; rfl
  have hR5 : applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1))) (ghbfaFamily α dHBFA) =
      applyFamily opr1 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1))) (ghbfaFamily α dHBFA)
          = applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1)))
              (applyFamily opr0 (ghbfaFamily α dHBFA)) := by rw [← corollary_4]
      _ = applyFamily opr1 (ghbfaFamily α dHBFA) := by rw [← applyFamily_mul]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← theorem_9 α downRightCCW_mem_dirSetD2, hR1]; exact h12
  · rw [← theorem_11 α upRightCCW_mem_dirSetD3, hR2]; exact h12.symm
  · rw [← theorem_9 α upLeftCCW_mem_dirSetD2, hR4]; exact h12
  · rw [← theorem_11 α downLeftCCW_mem_dirSetD3, hR5]; exact h12.symm

/-- **Counterexample to the literal uninverted rotation clauses of Theorem 6** (`main.tex`
lines 723–725, 730–731, 742–743, 748–749): over every nonempty alphabet `α`, all four
non-involutive rotation clauses fail for GHRFA for the same reason. -/
theorem theorem_6_literal_counterexample (α : Type*) [Nonempty α] :
    ghrfaFamily α .downRightCCW ≠ applyFamily opR1 (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .upRightCCW ≠ applyFamily (opR1 * opR1) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .upLeftCCW ≠
      applyFamily ((opR1 * opR1) * (opR1 * opR1)) (ghrfaFamily α dHRFA) ∧
    ghrfaFamily α .downLeftCCW ≠
      applyFamily (opR1 * ((opR1 * opR1) * (opR1 * opR1))) (ghrfaFamily α dHRFA) := by
  have hc := theorem_2_literal_counterexample α
  rw [← theorem_4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← theorem_10 α (d := .downRightCCW) downRightCCW_mem_dirSetD2,
        theorem_9 α (d := .downRightCCW) downRightCCW_mem_dirSetD2]
    exact hc.1
  · rw [← theorem_12 α (d := .upRightCCW) upRightCCW_mem_dirSetD3,
        theorem_11 α (d := .upRightCCW) upRightCCW_mem_dirSetD3]
    exact hc.2.1
  · rw [← theorem_10 α (d := .upLeftCCW) upLeftCCW_mem_dirSetD2,
        theorem_9 α (d := .upLeftCCW) upLeftCCW_mem_dirSetD2]
    exact hc.2.2.1
  · rw [← theorem_12 α (d := .downLeftCCW) downLeftCCW_mem_dirSetD3,
        theorem_11 α (d := .downLeftCCW) downLeftCCW_mem_dirSetD3]
    exact hc.2.2.2

/-- **Counterexample to Corollary 2 on `D_2`** (`main.tex` lines 784–786): `r_3` does not
preserve `L_d(GHRFA)` for any `d ∈ D_2` (it maps `D_2` to `D_3`). -/
theorem corollary_2_counterexample_D2 (α : Type*) [Nonempty α] {d : ScanDir} (hd : d ∈ dirSetD2) :
    ghrfaFamily α d ≠ applyFamily opr3 (ghrfaFamily α d) := by
  rw [← theorem_10 α hd, ← applyFamily_mul, show opr3 * opr1 = opr5 * opr3 by decide,
    applyFamily_mul, ← corollary_5]
  exact (three_axis_families_pairwise_ne α).2.2

/-- **Counterexample to Corollary 2 on `D_3`** (`main.tex` lines 784–786): `r_3` does not
preserve `L_d(GHRFA)` for any `d ∈ D_3` (it maps `D_3` to `D_2`). -/
theorem corollary_2_counterexample_D3 (α : Type*) [Nonempty α] {d : ScanDir} (hd : d ∈ dirSetD3) :
    ghrfaFamily α d ≠ applyFamily opr3 (ghrfaFamily α d) := by
  rw [← theorem_12 α hd, ← applyFamily_mul, show opr3 * opr5 = opr1 * opr3 by decide,
    applyFamily_mul, ← corollary_5]
  exact (three_axis_families_pairwise_ne α).2.2.symm

/-- **Counterexample to Corollary 7 on `D_3`** (`main.tex` lines 852–854, 931–942): `r_2` does not
preserve `L_d(GHRFA)` for any `d ∈ D_3` (it maps `D_3` to `D_1`). -/
theorem corollary_7_counterexample_D3 (α : Type*) [Nonempty α] {d : ScanDir} (hd : d ∈ dirSetD3) :
    ghrfaFamily α d ≠ applyFamily opr2 (ghrfaFamily α d) := by
  rw [← theorem_12 α hd, ← applyFamily_mul, show opr2 * opr5 = opR3 by decide, ← corollary_6]
  exact (three_axis_families_pairwise_ne α).2.1.symm

/-- **Counterexample to Corollary 7 on `D_1`**: `r_2` does not preserve `L_d(GHRFA)` for any
`d ∈ D_1`. -/
theorem corollary_7_counterexample_D1 (α : Type*) [Nonempty α] {d : ScanDir} (hd : d ∈ dirSetD1) :
    ghrfaFamily α d ≠ applyFamily opr2 (ghrfaFamily α d) := by
  rw [← theorem_8 α hd]
  have h : applyFamily opr2 (ghbfaFamily α dHBFA) = applyFamily opr5 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily opr2 (ghbfaFamily α dHBFA)
          = applyFamily opr2 (applyFamily opR3 (ghbfaFamily α dHBFA)) := by rw [← corollary_6]
      _ = applyFamily opr5 (ghbfaFamily α dHBFA) := by rw [← applyFamily_mul]; rfl
  rw [h]
  exact (three_axis_families_pairwise_ne α).2.1

/-- **Counterexample to Corollary 8 on `D_2`** (`main.tex` lines 855–857, 870–881): `r_4` does not
preserve `L_d(GHRFA)` for any `d ∈ D_2` (it maps `D_2` to `D_1`). -/
theorem corollary_8_counterexample_D2 (α : Type*) [Nonempty α] {d : ScanDir} (hd : d ∈ dirSetD2) :
    ghrfaFamily α d ≠ applyFamily opr4 (ghrfaFamily α d) := by
  rw [← theorem_10 α hd, ← applyFamily_mul, show opr4 * opr1 = opR3 by decide, ← corollary_6]
  exact (three_axis_families_pairwise_ne α).1.symm

/-- **Counterexample to Corollary 8 on `D_1`**: `r_4` does not preserve `L_d(GHRFA)` for any
`d ∈ D_1`. -/
theorem corollary_8_counterexample_D1 (α : Type*) [Nonempty α] {d : ScanDir} (hd : d ∈ dirSetD1) :
    ghrfaFamily α d ≠ applyFamily opr4 (ghrfaFamily α d) := by
  rw [← theorem_8 α hd]
  have h : applyFamily opr4 (ghbfaFamily α dHBFA) = applyFamily opr1 (ghbfaFamily α dHBFA) := by
    calc
      applyFamily opr4 (ghbfaFamily α dHBFA)
          = applyFamily opr4 (applyFamily opR3 (ghbfaFamily α dHBFA)) := by rw [← corollary_6]
      _ = applyFamily opr1 (ghbfaFamily α dHBFA) := by rw [← applyFamily_mul]; rfl
  rw [h]
  exact (three_axis_families_pairwise_ne α).1

/-! ### Non-vacuity and Intended-Domain Witnesses (Figure 1 & Concrete Automata) -/

/-- Concrete intended-domain witness matching Figure 1 (`main.tex` lines 141–218): a regular
`(3, 3, 3)` hexagonal picture has 19 cells, its bordered picture has size `(4, 4, 4)` with 37
cells, and `evenFirstSideGHBFA` is a deterministic GHBFA over `Bool` that accepts a `(2, 3, 3)`
picture while rejecting a `(3, 3, 3)` picture. -/
theorem figure1_and_automaton_witness :
    let P3 : HexPicture Bool := HexPicture.const 3 3 3 (by omega) (by omega) (by omega) true
    let P2 : HexPicture Bool := HexPicture.const 2 3 3 (by omega) (by omega) (by omega) true
    (scanCellLines dHBFA P3.l P3.m P3.n P3.hl P3.hm P3.hn).flatten.length = 19 ∧
    P3.bordered.l = 4 ∧ P3.bordered.m = 4 ∧ P3.bordered.n = 4 ∧
    (scanCellLines dHBFA P3.bordered.l P3.bordered.m P3.bordered.n
      P3.bordered.hl P3.bordered.hm P3.bordered.hn).flatten.length = 37 ∧
    (evenFirstSideGHBFA Bool).IsDeterministic ∧
    P2 ∈ (evenFirstSideGHBFA Bool).language ∧
    P3 ∉ (evenFirstSideGHBFA Bool).language := by
  refine ⟨by decide, rfl, rfl, rfl, by decide, evenFirstSideGHBFA_isDeterministic Bool, ?_, ?_⟩
  · rw [evenFirstSideGHBFA_language]
    exact ⟨1, rfl⟩
  · rw [evenFirstSideGHBFA_language]
    simp [evenFirstSideLang, Nat.even_iff]

end

end Papers.arxiv_2508_07779
