module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v3), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03016.MDSLCDTableHelpers

/-!
# Table 5: Monomial Inequivalent MDS and AMDS LCD Codes over $E_2$

This module formalizes Table 5 of `arXiv:2501.03016`, explicitly constructing the 28 monomial
inequivalent MDS and AMDS left $E_2$-LCD codes of lengths $n \le 6$ (`e2N1M1`–`e2N6M9`),
verifying that each code is left $E_2$-LCD with the exact minimum Hamming distance and MDS/AMDS
classification stated in Table 5 (`table5_valid`), proving pairwise monomial inequivalence across
all distinct codes of the same length (`table5_pairwise_inequiv`), and proving exhaustiveness of
the classification for all lengths $1 \le n \le 6$ (`table5_exhaustive`).

## Source correspondence

- Subsection 3.1, Table 5
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 513–668): Monomial inequivalent MDS and AMDS LCD codes over $E_2$ for $n = 1, \dots, 6$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

section Table5

private lemma det_ne_zero_of_mul_eq_one {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- Table 5 entry ($n=1, k=1, d=1$, MDS). -/
def e2N1M1 : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1

/-- Table 5 entry ($n=2, k=1, d=1$, AMDS). -/
def e2N2M1 : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  Matrix.of ![![1, 0]]
/-- Table 5 entry ($n=2, k=2, d=1$, MDS). -/
def e2N2M2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1

/-- Table 5 entry ($n=3, k=1, d=3$, MDS). -/
def e2N3M1 : Matrix (Fin 1) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 1]]
/-- Table 5 entry ($n=3, k=2, d=2$, MDS). -/
def e2N3M2 : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 0], ![1, 0, 1]]
/-- Table 5 entry ($n=3, k=2, d=1$, AMDS). -/
def e2N3M3 : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1]]
/-- Table 5 entry ($n=3, k=3, d=1$, MDS). -/
def e2N3M4 : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1

/-- Table 5 entry ($n=4, k=1, d=3$, AMDS). -/
def e2N4M1 : Matrix (Fin 1) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0]]
/-- Table 5 entry ($n=4, k=2, d=2$, AMDS). -/
def e2N4M2 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 1]]
/-- Table 5 entry ($n=4, k=2, d=2$, AMDS). -/
def e2N4M3 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 1]]
/-- Table 5 entry ($n=4, k=3, d=1$, AMDS). -/
def e2N4M4 : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
/-- Table 5 entry ($n=4, k=3, d=1$, AMDS). -/
def e2N4M5 : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
/-- Table 5 entry ($n=4, k=4, d=1$, MDS). -/
def e2N4M6 : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1

/-- Table 5 entry ($n=5, k=1, d=5$, MDS). -/
def e2N5M1 : Matrix (Fin 1) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1]]
/-- Table 5 entry ($n=5, k=3, d=2$, AMDS). -/
def e2N5M2 : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![1, 1, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=4, d=1$, AMDS). -/
def e2N5M3 : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=4, d=2$, MDS). -/
def e2N5M4 : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=4, d=1$, AMDS). -/
def e2N5M5 : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=5, d=1$, MDS). -/
def e2N5M6 : Matrix (Fin 5) (Fin 5) (ZMod 2) := 1

/-- Table 5 entry ($n=6, k=1, d=5$, AMDS). -/
def e2N6M1 : Matrix (Fin 1) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1, 1, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2N6M2 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2N6M3 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2N6M4 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2N6M5 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=5, d=1$, AMDS). -/
def e2N6M6 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=5, d=1$, AMDS). -/
def e2N6M7 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=5, d=1$, AMDS). -/
def e2N6M8 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=6, d=1$, MDS). -/
def e2N6M9 : Matrix (Fin 6) (Fin 6) (ZMod 2) := 1

/-- Verification of every row of Table 5 of the paper: each of the 28 listed
$E_2$-codes ($1 \le n \le 6$) is left $E_2$-LCD with the tabulated minimum distance and MDS/AMDS
classification. -/
theorem table5_valid :
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N1M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N1M1) : Set (Fin 1 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N1M1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N2M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N2M1) : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N2M1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N2M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N2M2) : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N2M2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N3M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N3M1) : Set (Fin 3 → Ep 2)) = 3 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N3M1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N3M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N3M2) : Set (Fin 3 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N3M2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N3M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N3M3) : Set (Fin 3 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N3M3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N3M4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N3M4) : Set (Fin 3 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N3M4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M1) : Set (Fin 4 → Ep 2)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M2) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M3) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M4) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M5) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M6) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N4M6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M1) : Set (Fin 5 → Ep 2)) = 5 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N5M1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M2) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N5M2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M3) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N5M3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M4) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N5M4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M5) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N5M5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M6) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N5M6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M1) : Set (Fin 6 → Ep 2)) = 5 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M2) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M3) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M4) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M5) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M6) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M7) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M7))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M8) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M8))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M9)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M9) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N6M9))) := by
  have v11 := verify_free_epLCD_top (p := 2) (n := 1)
  have v21 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N2M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N2M1) : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N2M1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2N2M1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v22 := verify_free_epLCD_top (p := 2) (n := 2)
  have v31 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N3M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N3M1) : Set (Fin 3 → Ep 2)) = 3 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N3M1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 3) e2N3M1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v32 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N3M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N3M2) : Set (Fin 3 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N3M2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N3M2 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v33 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N3M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N3M3) : Set (Fin 3 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N3M3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2N3M3 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v34 := verify_free_epLCD_top (p := 2) (n := 3)
  have v41 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M1) : Set (Fin 4 → Ep 2)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 3) e2N4M1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v42 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M2) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N4M2 (by decide) (by decide)
      ⟨![1, 1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v43 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M3) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N4M3 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v44 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M4) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2N4M4 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v45 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N4M5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N4M5) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N4M5)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2N4M5 (by decide) (by decide)
      ⟨![0, 0, 1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v46 := verify_free_epLCD_top (p := 2) (n := 4)
  have v51 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M1) : Set (Fin 5 → Ep 2)) = 5 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N5M1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 5) e2N5M1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v52 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M2) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N5M2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N5M2 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v53 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M3) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N5M3)) := by
    have h := verify_free_epLCD_hyperplane_amds e2N5M3 ![1, 0, 0, 0, 0] rfl (by decide)
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v54 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M4) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2N5M4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N5M4 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v55 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N5M5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N5M5) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N5M5)) := by
    have h := verify_free_epLCD_hyperplane_amds e2N5M5 ![1, 1, 1, 0, 0] rfl (by decide)
      (by decide) (by decide) ⟨3, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v56 := verify_free_epLCD_top (p := 2) (n := 5)
  have v61 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M1) : Set (Fin 6 → Ep 2)) = 5 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 5) e2N6M1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v62 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M2) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N6M2 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v63 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M3) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N6M3 (by decide) (by decide)
      ⟨![0, 0, 1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v64 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M4) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N6M4 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v65 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M5) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M5)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2N6M5 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v66 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M6) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M6)) := by
    have hM : (e2N6M6 * e2N6M6ᵀ) *
        Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1],
          ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0]] = 1 := by decide
    have hdet : (e2N6M6 * e2N6M6ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e2N6M6 * e2N6M6ᵀ) _ hM
    have h := verify_free_epLCD_hyperplane_amds e2N6M6 ![1, 0, 1, 1, 1, 1] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v67 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M7) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M7)) := by
    have hM : (e2N6M7 * e2N6M7ᵀ) * 1 = 1 := by decide
    have hdet : (e2N6M7 * e2N6M7ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e2N6M7 * e2N6M7ᵀ) 1 hM
    have h := verify_free_epLCD_hyperplane_amds e2N6M7 ![1, 0, 0, 0, 0, 0] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v68 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2N6M8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2N6M8) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2N6M8)) := by
    have hM : (e2N6M8 * e2N6M8ᵀ) * (e2N6M8 * e2N6M8ᵀ) = 1 := by decide
    have hdet : (e2N6M8 * e2N6M8ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e2N6M8 * e2N6M8ᵀ) _ hM
    have h := verify_free_epLCD_hyperplane_amds e2N6M8 ![1, 0, 0, 0, 1, 1] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v69 := verify_free_epLCD_top (p := 2) (n := 6)
  exact ⟨v11, v21, v22, v31, v32, v33, v34, v41, v42, v43, v44, v45, v46,
    v51, v52, v53, v54, v55, v56, v61, v62, v63, v64, v65, v66, v67, v68, v69⟩

/-- Pairwise monomial inequivalence of all distinct codes of the same length in Table 5
of the paper ($n \in \{2, 3, 4, 5, 6\}$, covering all $73$ unordered pairs). -/
theorem table5_pairwise_inequiv :
    (let c2 : Fin 2 → EpCode 2 (Fin 2) :=
      ![epSpanMatrix (liftMatrix 2 e2N2M1), epSpanMatrix (liftMatrix 2 e2N2M2)]
     ∀ i j : Fin 2, i ≠ j → ¬ IsEpMonomialEquivalent (c2 i) (c2 j)) ∧
    (let c3 : Fin 4 → EpCode 2 (Fin 3) :=
      ![epSpanMatrix (liftMatrix 2 e2N3M1), epSpanMatrix (liftMatrix 2 e2N3M2),
        epSpanMatrix (liftMatrix 2 e2N3M3), epSpanMatrix (liftMatrix 2 e2N3M4)]
     ∀ i j : Fin 4, i ≠ j → ¬ IsEpMonomialEquivalent (c3 i) (c3 j)) ∧
    (let c4 : Fin 6 → EpCode 2 (Fin 4) :=
      ![epSpanMatrix (liftMatrix 2 e2N4M1), epSpanMatrix (liftMatrix 2 e2N4M2),
        epSpanMatrix (liftMatrix 2 e2N4M3), epSpanMatrix (liftMatrix 2 e2N4M4),
        epSpanMatrix (liftMatrix 2 e2N4M5), epSpanMatrix (liftMatrix 2 e2N4M6)]
     ∀ i j : Fin 6, i ≠ j → ¬ IsEpMonomialEquivalent (c4 i) (c4 j)) ∧
    (let c5 : Fin 6 → EpCode 2 (Fin 5) :=
      ![epSpanMatrix (liftMatrix 2 e2N5M1), epSpanMatrix (liftMatrix 2 e2N5M2),
        epSpanMatrix (liftMatrix 2 e2N5M3), epSpanMatrix (liftMatrix 2 e2N5M4),
        epSpanMatrix (liftMatrix 2 e2N5M5), epSpanMatrix (liftMatrix 2 e2N5M6)]
     ∀ i j : Fin 6, i ≠ j → ¬ IsEpMonomialEquivalent (c5 i) (c5 j)) ∧
    (let c6 : Fin 9 → EpCode 2 (Fin 6) :=
      ![epSpanMatrix (liftMatrix 2 e2N6M1), epSpanMatrix (liftMatrix 2 e2N6M2),
        epSpanMatrix (liftMatrix 2 e2N6M3), epSpanMatrix (liftMatrix 2 e2N6M4),
        epSpanMatrix (liftMatrix 2 e2N6M5), epSpanMatrix (liftMatrix 2 e2N6M6),
        epSpanMatrix (liftMatrix 2 e2N6M7), epSpanMatrix (liftMatrix 2 e2N6M8),
        epSpanMatrix (liftMatrix 2 e2N6M9)]
     ∀ i j : Fin 9, i ≠ j → ¬ IsEpMonomialEquivalent (c6 i) (c6 j)) := by
  rcases table5_valid with
    ⟨_v11, v21, v22, v31, v32, v33, v34, v41, v42, v43, v44, v45, v46,
      v51, v52, v53, v54, v55, v56, v61, v62, v63, v64, v65, v66, v67, v68, v69⟩
  have hdet66 : (e2N6M6 * e2N6M6ᵀ).det ≠ 0 := by
    have hM : (e2N6M6 * e2N6M6ᵀ) *
        Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1],
          ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0]] = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e2N6M6 * e2N6M6ᵀ) _ hM
  have hdet67 : (e2N6M7 * e2N6M7ᵀ).det ≠ 0 := by
    have hM : (e2N6M7 * e2N6M7ᵀ) * 1 = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e2N6M7 * e2N6M7ᵀ) 1 hM
  have hdet68 : (e2N6M8 * e2N6M8ᵀ).det ≠ 0 := by
    have hM : (e2N6M8 * e2N6M8ᵀ) * (e2N6M8 * e2N6M8ᵀ) = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e2N6M8 * e2N6M8ᵀ) _ hM
  have h4_23 := not_isEpMonomialEquivalent_of_weightCount_ne e2N4M2 e2N4M3 (w := 2)
    (by decide) (by decide) (by decide)
  have h4_45 := not_isEpMonomialEquivalent_of_weightCount_ne e2N4M4 e2N4M5 (w := 1)
    (by decide) (by decide) (by decide)
  have h5_35 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2N5M3 e2N5M5 ![1, 0, 0, 0, 0] ![1, 1, 1, 0, 0] rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h6_23 := not_isEpMonomialEquivalent_of_weightCount_ne e2N6M2 e2N6M3 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_24 := not_isEpMonomialEquivalent_of_weightCount_ne e2N6M2 e2N6M4 (w := 3)
    (by decide) (by decide) (by decide)
  have h6_25 := not_isEpMonomialEquivalent_of_weightCount_ne e2N6M2 e2N6M5 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_34 := not_isEpMonomialEquivalent_of_weightCount_ne e2N6M3 e2N6M4 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_35 := not_isEpMonomialEquivalent_of_weightCount_ne e2N6M3 e2N6M5 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_45 := not_isEpMonomialEquivalent_of_weightCount_ne e2N6M4 e2N6M5 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_67 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2N6M6 e2N6M7 ![1, 0, 1, 1, 1, 1] ![1, 0, 0, 0, 0, 0] rfl
    hdet66 hdet67 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h6_68 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2N6M6 e2N6M8 ![1, 0, 1, 1, 1, 1] ![1, 0, 0, 0, 1, 1] rfl
    hdet66 hdet68 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h6_78 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2N6M7 e2N6M8 ![1, 0, 0, 0, 0, 0] ![1, 0, 0, 0, 1, 1] rfl
    hdet67 hdet68 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _ ![1, 1] ![false, true]
      (fun i ↦ by
        fin_cases i
        · exact v21.2.1
        · exact v22.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v21.2.2
        · simpa using v22.2.2)
      [] (by decide) (fun pq hpq ↦ by simp at hpq)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _ ![3, 2, 1, 1] ![true, true, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v31.2.1
        · exact v32.2.1
        · exact v33.2.1
        · exact v34.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v31.2.2
        · simpa using v32.2.2
        · simpa using v33.2.2
        · simpa using v34.2.2)
      [] (by decide) (fun pq hpq ↦ by simp at hpq)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![3, 2, 2, 1, 1, 1] ![false, false, false, false, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v41.2.1
        · exact v42.2.1
        · exact v43.2.1
        · exact v44.2.1
        · exact v45.2.1
        · exact v46.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v41.2.2
        · simpa using v42.2.2
        · simpa using v43.2.2
        · simpa using v44.2.2
        · simpa using v45.2.2
        · simpa using v46.2.2)
      [(1, 2), (3, 4)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl
        · exact h4_23
        · exact h4_45)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![5, 2, 1, 2, 1, 1] ![true, false, false, true, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v51.2.1
        · exact v52.2.1
        · exact v53.2.1
        · exact v54.2.1
        · exact v55.2.1
        · exact v56.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v51.2.2
        · simpa using v52.2.2
        · simpa using v53.2.2
        · simpa using v54.2.2
        · simpa using v55.2.2
        · simpa using v56.2.2)
      [(2, 4)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl
        exact h5_35)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![5, 2, 2, 2, 2, 1, 1, 1, 1]
      ![false, false, false, false, false, false, false, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v61.2.1
        · exact v62.2.1
        · exact v63.2.1
        · exact v64.2.1
        · exact v65.2.1
        · exact v66.2.1
        · exact v67.2.1
        · exact v68.2.1
        · exact v69.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v61.2.2
        · simpa using v62.2.2
        · simpa using v63.2.2
        · simpa using v64.2.2
        · simpa using v65.2.2
        · simpa using v66.2.2
        · simpa using v67.2.2
        · simpa using v68.2.2
        · simpa using v69.2.2)
      [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h6_23
        · exact h6_24
        · exact h6_25
        · exact h6_34
        · exact h6_35
        · exact h6_45
        · exact h6_67
        · exact h6_68
        · exact h6_78)

private lemma resCode_bounds_of_isLeftLCD_mds_or_amds
    {p n : ℕ} [Fact p.Prime] {C : EpCode p (Fin n)}
    (hLCD : IsLeftLCD C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    1 ≤ Module.finrank (ZMod p) (resCode C) ∧
    Module.finrank (ZMod p) (resCode C) ≤ n ∧
    n - Module.finrank (ZMod p) (resCode C) ≤
      Set.hammingMinDist (resCode C : Set (Fin n → ZMod p)) := by
  have hfree : IsFreeEpCode C := hLCD.isFreeEpCode
  have hk_le : Module.finrank (ZMod p) (resCode C) ≤ n := by
    simpa [Fintype.card_fin] using Submodule.finrank_le (resCode C)
  rcases hclass with hMDS | hAMDS
  · rcases (TauCeti.isMDS_def (resCode C)).mp (hfree.isEpMDS_iff_resCode.mp hMDS) with
      ⟨hne, hdim⟩
    have hpos : 0 < Module.finrank (ZMod p) (resCode C) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ resCode C, v ≠ 0 := by
      by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff _).mpr h)
    have hdv : hammingNorm v ≤ n := by
      simpa [hammingNorm, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0)
    have hd_le : Set.hammingMinDist (resCode C : Set (Fin n → ZMod p)) ≤ n :=
      (Set.hammingMinDist_le_hammingNorm (resCode C).zero_mem hv hv0).trans hdv
    rw [Fintype.card_fin] at hdim
    exact ⟨hpos, hk_le, by omega⟩
  · rcases (TauCeti.isAMDS_def (resCode C)).mp (hfree.isEpAMDS_iff_resCode.mp hAMDS) with
      ⟨hne, hdim⟩
    have hpos : 0 < Module.finrank (ZMod p) (resCode C) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ resCode C, v ≠ 0 := by
      by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff _).mpr h)
    have hdv : hammingNorm v ≤ n := by
      simpa [hammingNorm, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0)
    have hd_le : Set.hammingMinDist (resCode C : Set (Fin n → ZMod p)) ≤ n :=
      (Set.hammingMinDist_le_hammingNorm (resCode C).zero_mem hv hv0).trans hdv
    rw [Fintype.card_fin] at hdim
    exact ⟨hpos, hk_le, by omega⟩

private lemma finrank_gen_of_monomialEquiv {p n k : ℕ} [Fact p.Prime]
    {D₁ D₂ : LinearCode (ZMod p) (Fin n)} (hdim : Module.finrank (ZMod p) D₁ = k)
    (h : TauCeti.IsMonomialEquivalent D₁ D₂) :
    Module.finrank (ZMod p) D₂ = k := by
  rw [TauCeti.isMonomialEquivalent_iff] at h
  rcases h with ⟨u, e, heq⟩
  rw [← heq, LinearEquiv.finrank_map_eq, hdim]

private lemma finrank_gen_of_det {p k n : ℕ} [Fact p.Prime]
    (G : Matrix (Fin k) (Fin n) (ZMod p)) (hdet : (G * Gᵀ).det ≠ 0) :
    Module.finrank (ZMod p) G.generatedBy = k := by
  have hlin : LinearIndependent (ZMod p) G.row :=
    (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet |>.1
  have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy G) hlin).symm
  simpa [Fintype.card_fin] using h

private lemma e2_mid_equiv {k n w : ℕ}
    (idx : Fin (k - 1) → Fin (canonRows 2 (n - k) w).length)
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hkn : k ≤ n)
    (hdetG : (G * Gᵀ).det ≠ 0)
    (perm inv : Fin n → Fin n) (C_coeff : Matrix (Fin k) (Fin k) (ZMod 2))
    (hperm : ∀ j, perm (inv j) = j) (hinv : ∀ j, inv (perm j) = j)
    (hmatch : ∀ i j,
      sysMatrix (mkCanonMat 2 k (n - k) w idx) i (inv j) = ∑ r, C_coeff i r * G r j) :
    TauCeti.IsMonomialEquivalent (sysMatrix (mkCanonMat 2 k (n - k) w idx)).generatedBy
      G.generatedBy :=
  isMonomialEquivalent_of_row_eq_vecMul _ G (finrank_sysMatrix_generatedBy hkn _)
    (finrank_gen_of_det G hdetG) (fun _ ↦ true) perm inv hperm hinv C_coeff
    (fun i j ↦ by simpa using hmatch i j)

/-- Disjunction of all Table 5 representatives up to $E_2$-monomial equivalence for length `n`. -/
def IsTable5Representative (n : ℕ) (C : EpCode 2 (Fin n)) : Prop :=
  match n with
  | 1 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N1M1))
  | 2 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N2M1)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N2M2))
  | 3 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N3M1)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N3M2)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N3M3)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N3M4))
  | 4 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N4M1)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N4M2)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N4M3)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N4M4)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N4M5)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N4M6))
  | 5 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N5M1)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N5M2)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N5M3)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N5M4)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N5M5)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N5M6))
  | 6 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M1)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M2)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M3)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M4)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M5)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M6)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M7)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M8)) ∨
      IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2N6M9))
  | _ => False

/-- Exhaustiveness of Table 5: every MDS or AMDS left $E_2$-LCD code of length $1 \le n \le 6$ is
monomial equivalent over $E_2$ to one of the 28 tabulated codes. -/
theorem table5_exhaustive {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6)
    (C : EpCode 2 (Fin n)) (hLCD : IsLeftLCD C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    IsTable5Representative n C := by
  have hLCD_res : Submodule.IsLCD (resCode C) :=
    ((isLeftLCD_iff_isFree_and_resCode_isLCD C).mp hLCD).2
  obtain ⟨hk1, hkn, hdn⟩ := resCode_bounds_of_isLeftLCD_mds_or_amds hLCD hclass
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 2) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at hk1 hkn hdn
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hk1' : Module.finrank (ZMod 2) (resCode C) = 1 := by omega
    exact epMonomialEquiv_of_resCode hLCD e2N1M1 (isMonomialEquivalent_of_finrank_eq_n hk1')
  · interval_cases k
    · obtain ⟨w, hw1, hw2, hwd, hwnz, hmeq⟩ :=
        isMonomialEquivalent_rep1_of_finrank_one (Or.inl rfl) hk
      have hne : (w : ZMod 2) ≠ 0 := hwnz hLCD_res
      have hdw : 1 ≤ w := by omega
      interval_cases w
      · refine Or.inl (epMonomialEquiv_of_resCode hLCD e2N2M1 (hmeq.trans ?_))
        exact isMonomialEquivalent_of_row_eq_vecMul _ e2N2M1
          (finrank_gen_of_monomialEquiv hk hmeq)
          (finrank_gen_of_det _ (by decide)) (fun _ ↦ true) id id
          (fun _ ↦ rfl) (fun _ ↦ rfl) 1 (by decide)
      · exfalso; revert hne; decide
    · exact Or.inr (epMonomialEquiv_of_resCode hLCD e2N2M2
        (isMonomialEquivalent_of_finrank_eq_n hk))
  · interval_cases k
    · obtain ⟨w, hw1, hw3, hwd, hwnz, hmeq⟩ :=
        isMonomialEquivalent_rep1_of_finrank_one (Or.inl rfl) hk
      have hne : (w : ZMod 2) ≠ 0 := hwnz hLCD_res
      have hdw : 2 ≤ w := by omega
      interval_cases w
      · exfalso; revert hne; decide
      · refine Or.inl (epMonomialEquiv_of_resCode hLCD e2N3M1 (hmeq.trans ?_))
        exact isMonomialEquivalent_of_row_eq_vecMul _ e2N3M1
          (finrank_gen_of_monomialEquiv hk hmeq)
          (finrank_gen_of_det _ (by decide)) (fun _ ↦ true) id id
          (fun _ ↦ rfl) (fun _ ↦ rfl) 1 (by decide)
    · obtain ⟨w, hw1, hw3, hne, hmeq⟩ :=
        isMonomialEquivalent_dual_rep1_of_finrank_sub_one (Or.inl rfl) (by decide) hk hLCD_res
      interval_cases w
      · refine Or.inr (Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N3M3 (hmeq.trans ?_))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw3 e2N3M3 (by decide)
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      · exfalso; revert hne; decide
      · refine Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N3M2 (hmeq.trans ?_)))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw3 e2N3M2 (by decide)
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
    · exact Or.inr (Or.inr (Or.inr (epMonomialEquiv_of_resCode hLCD e2N3M4
        (isMonomialEquivalent_of_finrank_eq_n hk))))
  · interval_cases k
    · obtain ⟨w, hw1, hw4, hwd, hwnz, hmeq⟩ :=
        isMonomialEquivalent_rep1_of_finrank_one (Or.inl rfl) hk
      have hne : (w : ZMod 2) ≠ 0 := hwnz hLCD_res
      have hdw : 3 ≤ w := by omega
      interval_cases w
      · refine Or.inl (epMonomialEquiv_of_resCode hLCD e2N4M1 (hmeq.trans ?_))
        exact isMonomialEquivalent_of_row_eq_vecMul _ e2N4M1
          (finrank_gen_of_monomialEquiv hk hmeq)
          (finrank_gen_of_det _ (by decide)) (fun _ ↦ true) id id
          (fun _ ↦ rfl) (fun _ ↦ rfl) 1 (by decide)
      · exfalso; revert hne; decide
    · obtain ⟨w, ⟨hwlo, hwhi⟩, idx, _, hmeq, hdet, hmin⟩ :=
        exists_canonical_sysMatrix (Or.inl rfl) hk1 hkn (resCode C) hk hLCD_res hdn
      have hdw : 1 ≤ w := by omega
      interval_cases w
      · have hc : (idx 0).1 = 1 ∨ (idx 0).1 = 2 := by
          have hck : ∀ c : Fin (canonRows 2 2 1).length,
              ((sysMatrix (n := 4) (mkCanonMat 2 2 2 1 ![c]) *
                (sysMatrix (n := 4) (mkCanonMat 2 2 2 1 ![c]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 2 → ZMod 2, a ≠ 0 →
                2 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 4) (mkCanonMat 2 2 2 1 ![c])))) →
              c.1 = 1 ∨ c.1 = 2 := by decide
          have hidx : idx = ![idx 0] := funext fun r ↦ by fin_cases r; rfl
          rw [hidx] at hdet hmin
          exact hck (idx 0) ⟨hdet, hmin⟩
        rcases hc with h0 | h0
        · have hidx : idx = ![⟨1, by decide⟩] :=
            funext fun r ↦ by fin_cases r; exact Fin.ext h0
          rw [hidx] at hmeq
          refine Or.inr (Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N4M3 (hmeq.trans ?_))))
          exact e2_mid_equiv _ e2N4M3 (by decide) (by decide)
            ![0, 1, 3, 2] ![0, 1, 3, 2] ![![1, 0], ![0, 1]]
            (by decide) (by decide) (by decide)
        · have hidx : idx = ![⟨2, by decide⟩] :=
            funext fun r ↦ by fin_cases r; exact Fin.ext h0
          rw [hidx] at hmeq
          refine Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N4M2 (hmeq.trans ?_)))
          exact e2_mid_equiv _ e2N4M2 (by decide) (by decide)
            ![0, 2, 1, 3] ![0, 2, 1, 3] ![![1, 1], ![0, 1]]
            (by decide) (by decide) (by decide)
      · have h0 : (idx 0).1 = 0 := by
          have hck : ∀ c : Fin (canonRows 2 2 2).length, c.1 = 0 := by decide
          exact hck (idx 0)
        have hidx : idx = ![⟨0, by decide⟩] :=
          funext fun r ↦ by fin_cases r; exact Fin.ext h0
        rw [hidx] at hmeq
        refine Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N4M2 (hmeq.trans ?_)))
        exact e2_mid_equiv _ e2N4M2 (by decide) (by decide)
          ![0, 1, 2, 3] ![0, 1, 2, 3] ![![1, 0], ![0, 1]]
          (by decide) (by decide) (by decide)
    · obtain ⟨w, hw1, hw4, hne, hmeq⟩ :=
        isMonomialEquivalent_dual_rep1_of_finrank_sub_one (Or.inl rfl) (by decide) hk hLCD_res
      interval_cases w
      · refine Or.inr (Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N4M4 (hmeq.trans ?_)))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw4 e2N4M4 (by decide)
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      · exfalso; revert hne; decide
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N4M5 (hmeq.trans ?_))))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw4 e2N4M5 (by decide)
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      · exfalso; revert hne; decide
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (epMonomialEquiv_of_resCode hLCD e2N4M6
        (isMonomialEquivalent_of_finrank_eq_n hk))))))
  · interval_cases k
    · obtain ⟨w, hw1, hw5, hwd, hwnz, hmeq⟩ :=
        isMonomialEquivalent_rep1_of_finrank_one (Or.inl rfl) hk
      have hne : (w : ZMod 2) ≠ 0 := hwnz hLCD_res
      have hdw : 4 ≤ w := by omega
      interval_cases w
      · exfalso; revert hne; decide
      · refine Or.inl (epMonomialEquiv_of_resCode hLCD e2N5M1 (hmeq.trans ?_))
        exact isMonomialEquivalent_of_row_eq_vecMul _ e2N5M1
          (finrank_gen_of_monomialEquiv hk hmeq)
          (finrank_gen_of_det _ (by decide)) (fun _ ↦ true) id id
          (fun _ ↦ rfl) (fun _ ↦ rfl) 1 (by decide)
    · obtain ⟨w, ⟨hwlo, hwhi⟩, idx, _, hmeq, hdet, hmin⟩ :=
        exists_canonical_sysMatrix (Or.inl rfl) hk1 hkn (resCode C) hk hLCD_res hdn
      have hdw : 2 ≤ w := by omega
      exfalso
      interval_cases w
      · have hck : ∀ c : Fin (canonRows 2 3 2).length,
            ¬ ((sysMatrix (n := 5) (mkCanonMat 2 2 3 2 ![c]) *
                (sysMatrix (n := 5) (mkCanonMat 2 2 3 2 ![c]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 2 → ZMod 2, a ≠ 0 →
                3 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 5) (mkCanonMat 2 2 3 2 ![c])))) := by
          decide
        have hidx : idx = ![idx 0] := funext fun r ↦ by fin_cases r; rfl
        rw [hidx] at hdet hmin
        exact hck (idx 0) ⟨hdet, hmin⟩
      · have hck : ∀ c : Fin (canonRows 2 3 3).length,
            ¬ ((sysMatrix (n := 5) (mkCanonMat 2 2 3 3 ![c]) *
                (sysMatrix (n := 5) (mkCanonMat 2 2 3 3 ![c]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 2 → ZMod 2, a ≠ 0 →
                3 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 5) (mkCanonMat 2 2 3 3 ![c])))) := by
          decide
        have hidx : idx = ![idx 0] := funext fun r ↦ by fin_cases r; rfl
        rw [hidx] at hdet hmin
        exact hck (idx 0) ⟨hdet, hmin⟩
    · obtain ⟨w, ⟨hwlo, hwhi⟩, idx, hmono, hmeq, hdet, hmin⟩ :=
        exists_canonical_sysMatrix (Or.inl rfl) hk1 hkn (resCode C) hk hLCD_res hdn
      have hdw : 1 ≤ w := by omega
      interval_cases w
      · have hidx_eq : idx = ![⟨1, by decide⟩, ⟨2, by decide⟩] := by
          have hck : ∀ c₀ c₁ : Fin (canonRows 2 2 1).length, c₀ ≤ c₁ →
              ((sysMatrix (n := 5) (mkCanonMat 2 3 2 1 ![c₀, c₁]) *
                (sysMatrix (n := 5) (mkCanonMat 2 3 2 1 ![c₀, c₁]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 3 → ZMod 2, a ≠ 0 →
                2 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 5) (mkCanonMat 2 3 2 1 ![c₀, c₁])))) →
              c₀.1 = 1 ∧ c₁.1 = 2 := by decide
          have hidx : idx = ![idx 0, idx 1] := funext fun r ↦ by fin_cases r <;> rfl
          rw [hidx] at hdet hmin
          have ⟨h0, h1⟩ := hck (idx 0) (idx 1) (hmono (by decide)) ⟨hdet, hmin⟩
          funext r; fin_cases r
          · exact Fin.ext h0
          · exact Fin.ext h1
        rw [hidx_eq] at hmeq
        refine Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N5M2 (hmeq.trans ?_)))
        exact e2_mid_equiv _ e2N5M2 (by decide) (by decide)
          ![1, 2, 0, 3, 4] ![2, 0, 1, 3, 4] ![![0, 1, 0], ![1, 1, 0], ![0, 1, 1]]
          (by decide) (by decide) (by decide)
      · have hidx_eq : idx = ![⟨0, by decide⟩, ⟨0, by decide⟩] := by
          have hck : ∀ c₀ c₁ : Fin (canonRows 2 2 2).length, c₀.1 = 0 ∧ c₁.1 = 0 := by decide
          have ⟨h0, h1⟩ := hck (idx 0) (idx 1)
          funext r; fin_cases r
          · exact Fin.ext h0
          · exact Fin.ext h1
        rw [hidx_eq] at hmeq
        refine Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N5M2 (hmeq.trans ?_)))
        exact e2_mid_equiv _ e2N5M2 (by decide) (by decide)
          ![1, 2, 3, 0, 4] ![3, 0, 1, 2, 4] ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1]]
          (by decide) (by decide) (by decide)
    · obtain ⟨w, hw1, hw5, hne, hmeq⟩ :=
        isMonomialEquivalent_dual_rep1_of_finrank_sub_one (Or.inl rfl) (by decide) hk hLCD_res
      interval_cases w
      · refine Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N5M3 (hmeq.trans ?_))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw5 e2N5M3 (by decide)
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      · exfalso; revert hne; decide
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N5M5 (hmeq.trans ?_))))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw5 e2N5M5 (by decide)
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      · exfalso; revert hne; decide
      · refine Or.inr (Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N5M4 (hmeq.trans ?_)))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw5 e2N5M4 (by decide)
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (epMonomialEquiv_of_resCode hLCD e2N5M6
        (isMonomialEquivalent_of_finrank_eq_n hk))))))
  · interval_cases k
    · obtain ⟨w, hw1, hw6, hwd, hwnz, hmeq⟩ :=
        isMonomialEquivalent_rep1_of_finrank_one (Or.inl rfl) hk
      have hne : (w : ZMod 2) ≠ 0 := hwnz hLCD_res
      have hdw : 5 ≤ w := by omega
      interval_cases w
      · refine Or.inl (epMonomialEquiv_of_resCode hLCD e2N6M1 (hmeq.trans ?_))
        exact isMonomialEquivalent_of_row_eq_vecMul _ e2N6M1
          (finrank_gen_of_monomialEquiv hk hmeq)
          (finrank_gen_of_det _ (by decide)) (fun _ ↦ true)
          ![0, 2, 3, 4, 5, 1] ![0, 5, 1, 2, 3, 4] (by decide) (by decide) 1 (by decide)
      · exfalso; revert hne; decide
    · obtain ⟨w, ⟨hwlo, hwhi⟩, idx, _, hmeq, hdet, hmin⟩ :=
        exists_canonical_sysMatrix (Or.inl rfl) hk1 hkn (resCode C) hk hLCD_res hdn
      have hdw : 3 ≤ w := by omega
      exfalso
      interval_cases w
      · have hck : ∀ c : Fin (canonRows 2 4 3).length,
            ¬ ((sysMatrix (n := 6) (mkCanonMat 2 2 4 3 ![c]) *
                (sysMatrix (n := 6) (mkCanonMat 2 2 4 3 ![c]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 2 → ZMod 2, a ≠ 0 →
                4 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 6) (mkCanonMat 2 2 4 3 ![c])))) := by
          decide
        have hidx : idx = ![idx 0] := funext fun r ↦ by fin_cases r; rfl
        rw [hidx] at hdet hmin
        exact hck (idx 0) ⟨hdet, hmin⟩
      · have hck : ∀ c : Fin (canonRows 2 4 4).length,
            ¬ ((sysMatrix (n := 6) (mkCanonMat 2 2 4 4 ![c]) *
                (sysMatrix (n := 6) (mkCanonMat 2 2 4 4 ![c]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 2 → ZMod 2, a ≠ 0 →
                4 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 6) (mkCanonMat 2 2 4 4 ![c])))) := by
          decide
        have hidx : idx = ![idx 0] := funext fun r ↦ by fin_cases r; rfl
        rw [hidx] at hdet hmin
        exact hck (idx 0) ⟨hdet, hmin⟩
    · obtain ⟨w, ⟨hwlo, hwhi⟩, idx, hmono, hmeq, hdet, hmin⟩ :=
        exists_canonical_sysMatrix (Or.inl rfl) hk1 hkn (resCode C) hk hLCD_res hdn
      have hdw : 2 ≤ w := by omega
      exfalso
      interval_cases w
      · have hck : ∀ c₀ c₁ : Fin (canonRows 2 3 2).length, c₀ ≤ c₁ →
            ¬ ((sysMatrix (n := 6) (mkCanonMat 2 3 3 2 ![c₀, c₁]) *
                (sysMatrix (n := 6) (mkCanonMat 2 3 3 2 ![c₀, c₁]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 3 → ZMod 2, a ≠ 0 →
                3 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 6) (mkCanonMat 2 3 3 2 ![c₀, c₁])))) := by
          decide
        have hidx : idx = ![idx 0, idx 1] := funext fun r ↦ by fin_cases r <;> rfl
        rw [hidx] at hdet hmin
        exact hck (idx 0) (idx 1) (hmono (by decide)) ⟨hdet, hmin⟩
      · have hck : ∀ c₀ c₁ : Fin (canonRows 2 3 3).length, c₀ ≤ c₁ →
            ¬ ((sysMatrix (n := 6) (mkCanonMat 2 3 3 3 ![c₀, c₁]) *
                (sysMatrix (n := 6) (mkCanonMat 2 3 3 3 ![c₀, c₁]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 3 → ZMod 2, a ≠ 0 →
                3 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 6) (mkCanonMat 2 3 3 3 ![c₀, c₁])))) := by
          decide
        have hidx : idx = ![idx 0, idx 1] := funext fun r ↦ by fin_cases r <;> rfl
        rw [hidx] at hdet hmin
        exact hck (idx 0) (idx 1) (hmono (by decide)) ⟨hdet, hmin⟩
    · obtain ⟨w, ⟨hwlo, hwhi⟩, idx, hmono, hmeq, hdet, hmin⟩ :=
        exists_canonical_sysMatrix (Or.inl rfl) hk1 hkn (resCode C) hk hLCD_res hdn
      have hdw : 1 ≤ w := by omega
      interval_cases w
      · have hc :
            ((idx 0).1 = 0 ∧ (idx 1).1 = 0 ∧ (idx 2).1 = 1) ∨
            ((idx 0).1 = 0 ∧ (idx 1).1 = 0 ∧ (idx 2).1 = 2) ∨
            ((idx 0).1 = 0 ∧ (idx 1).1 = 1 ∧ (idx 2).1 = 2) ∨
            ((idx 0).1 = 1 ∧ (idx 1).1 = 1 ∧ (idx 2).1 = 1) ∨
            ((idx 0).1 = 1 ∧ (idx 1).1 = 1 ∧ (idx 2).1 = 2) ∨
            ((idx 0).1 = 1 ∧ (idx 1).1 = 2 ∧ (idx 2).1 = 2) ∨
            ((idx 0).1 = 2 ∧ (idx 1).1 = 2 ∧ (idx 2).1 = 2) := by
          have hck : ∀ c₀ c₁ c₂ : Fin (canonRows 2 2 1).length, c₀ ≤ c₁ → c₁ ≤ c₂ →
              ((sysMatrix (n := 6) (mkCanonMat 2 4 2 1 ![c₀, c₁, c₂]) *
                (sysMatrix (n := 6) (mkCanonMat 2 4 2 1 ![c₀, c₁, c₂]))ᵀ).det ≠ 0 ∧
              ∀ a : Fin 4 → ZMod 2, a ≠ 0 →
                2 ≤ hammingNorm (Matrix.vecMul a
                  (sysMatrix (n := 6) (mkCanonMat 2 4 2 1 ![c₀, c₁, c₂])))) →
              (c₀.1 = 0 ∧ c₁.1 = 0 ∧ c₂.1 = 1) ∨
              (c₀.1 = 0 ∧ c₁.1 = 0 ∧ c₂.1 = 2) ∨
              (c₀.1 = 0 ∧ c₁.1 = 1 ∧ c₂.1 = 2) ∨
              (c₀.1 = 1 ∧ c₁.1 = 1 ∧ c₂.1 = 1) ∨
              (c₀.1 = 1 ∧ c₁.1 = 1 ∧ c₂.1 = 2) ∨
              (c₀.1 = 1 ∧ c₁.1 = 2 ∧ c₂.1 = 2) ∨
              (c₀.1 = 2 ∧ c₁.1 = 2 ∧ c₂.1 = 2) := by decide
          have hidx : idx = ![idx 0, idx 1, idx 2] := funext fun r ↦ by fin_cases r <;> rfl
          rw [hidx] at hdet hmin
          exact hck (idx 0) (idx 1) (idx 2) (hmono (by decide)) (hmono (by decide)) ⟨hdet, hmin⟩
        rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · have hidx : idx = ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] :=
            funext fun r ↦ by fin_cases r <;> exact Fin.ext (by assumption)
          rw [hidx] at hmeq
          refine Or.inr (Or.inr (Or.inr (Or.inl
            (epMonomialEquiv_of_resCode hLCD e2N6M4 (hmeq.trans ?_)))))
          exact e2_mid_equiv _ e2N6M4 (by decide) (by decide)
            ![0, 1, 4, 2, 3, 5] ![0, 1, 3, 4, 2, 5]
            ![![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 1, 0, 0]]
            (by decide) (by decide) (by decide)
        · have hidx : idx = ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩] :=
            funext fun r ↦ by fin_cases r <;> exact Fin.ext (by assumption)
          rw [hidx] at hmeq
          refine Or.inr (Or.inr (Or.inl
            (epMonomialEquiv_of_resCode hLCD e2N6M3 (hmeq.trans ?_))))
          exact e2_mid_equiv _ e2N6M3 (by decide) (by decide)
            ![0, 1, 4, 2, 3, 5] ![0, 1, 3, 4, 2, 5]
            ![![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 1, 0, 1]]
            (by decide) (by decide) (by decide)
        · have hidx : idx = ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] :=
            funext fun r ↦ by fin_cases r <;> exact Fin.ext (by assumption)
          rw [hidx] at hmeq
          refine Or.inr (Or.inr (Or.inl
            (epMonomialEquiv_of_resCode hLCD e2N6M3 (hmeq.trans ?_))))
          exact e2_mid_equiv _ e2N6M3 (by decide) (by decide)
            ![1, 0, 4, 2, 5, 3] ![1, 0, 3, 5, 2, 4]
            ![![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 0, 1]]
            (by decide) (by decide) (by decide)
        · have hidx : idx = ![⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] :=
            funext fun r ↦ by fin_cases r <;> exact Fin.ext (by assumption)
          rw [hidx] at hmeq
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (epMonomialEquiv_of_resCode hLCD e2N6M5 (hmeq.trans ?_))))))
          exact e2_mid_equiv _ e2N6M5 (by decide) (by decide)
            ![1, 2, 3, 4, 5, 0] ![5, 0, 1, 2, 3, 4]
            ![![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
            (by decide) (by decide) (by decide)
        · have hidx : idx = ![⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] :=
            funext fun r ↦ by fin_cases r <;> exact Fin.ext (by assumption)
          rw [hidx] at hmeq
          refine Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N6M2 (hmeq.trans ?_)))
          exact e2_mid_equiv _ e2N6M2 (by decide) (by decide)
            ![1, 2, 3, 0, 4, 5] ![3, 0, 1, 2, 4, 5]
            ![![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 0, 1, 1]]
            (by decide) (by decide) (by decide)
        · have hidx : idx = ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩] :=
            funext fun r ↦ by fin_cases r <;> exact Fin.ext (by assumption)
          rw [hidx] at hmeq
          refine Or.inr (Or.inr (Or.inl
            (epMonomialEquiv_of_resCode hLCD e2N6M3 (hmeq.trans ?_))))
          exact e2_mid_equiv _ e2N6M3 (by decide) (by decide)
            ![1, 4, 0, 3, 5, 2] ![2, 0, 5, 3, 1, 4]
            ![![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 0, 1], ![1, 1, 0, 1]]
            (by decide) (by decide) (by decide)
        · have hidx : idx = ![⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩] :=
            funext fun r ↦ by fin_cases r <;> exact Fin.ext (by assumption)
          rw [hidx] at hmeq
          refine Or.inr (Or.inr (Or.inl
            (epMonomialEquiv_of_resCode hLCD e2N6M3 (hmeq.trans ?_))))
          exact e2_mid_equiv _ e2N6M3 (by decide) (by decide)
            ![0, 1, 4, 5, 3, 2] ![0, 1, 5, 4, 2, 3]
            ![![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 0, 1]]
            (by decide) (by decide) (by decide)
      · have hidx : idx = ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] := by
          have hck : ∀ c₀ c₁ c₂ : Fin (canonRows 2 2 2).length,
              c₀.1 = 0 ∧ c₁.1 = 0 ∧ c₂.1 = 0 := by decide
          have ⟨h0, h1, h2⟩ := hck (idx 0) (idx 1) (idx 2)
          funext r; fin_cases r <;> exact Fin.ext (by assumption)
        rw [hidx] at hmeq
        refine Or.inr (Or.inl (epMonomialEquiv_of_resCode hLCD e2N6M2 (hmeq.trans ?_)))
        exact e2_mid_equiv _ e2N6M2 (by decide) (by decide)
          ![1, 2, 3, 4, 0, 5] ![4, 0, 1, 2, 3, 5]
          ![![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
          (by decide) (by decide) (by decide)
    · obtain ⟨w, hw1, hw6, hne, hmeq⟩ :=
        isMonomialEquivalent_dual_rep1_of_finrank_sub_one (Or.inl rfl) (by decide) hk hLCD_res
      interval_cases w
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N6M7 (hmeq.trans ?_))))))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw6 e2N6M7
          (det_ne_zero_of_mul_eq_one _ 1 (by decide))
          (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide)
      · exfalso; revert hne; decide
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N6M8 (hmeq.trans ?_)))))))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw6 e2N6M8
          (det_ne_zero_of_mul_eq_one _ (e2N6M8 * e2N6M8ᵀ) (by decide))
          (fun _ ↦ true) ![0, 4, 5, 1, 2, 3] ![0, 3, 4, 5, 1, 2]
          (by decide) (by decide) (by decide)
      · exfalso; revert hne; decide
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (epMonomialEquiv_of_resCode hLCD e2N6M6 (hmeq.trans ?_)))))))
        exact isMonomialEquivalent_euclideanDual_rep1_of_orth hw1 hw6 e2N6M6
          (det_ne_zero_of_mul_eq_one _ (Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 1, 1],
            ![0, 1, 0, 1, 1], ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0]]) (by decide))
          (fun _ ↦ true) ![0, 2, 3, 4, 5, 1] ![0, 5, 1, 2, 3, 4]
          (by decide) (by decide) (by decide)
      · exfalso; revert hne; decide
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (epMonomialEquiv_of_resCode hLCD e2N6M9
          (isMonomialEquivalent_of_finrank_eq_n hk)))))))))

end Table5

end EpCode

end Papers.arxiv_2501_03016



