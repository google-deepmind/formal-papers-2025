module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Graded.JordanDegreeType
public import Papers.arxiv_2510_21477.JenkinsNakanoDefs

/-!
# Graded Jordan Degree Type of Jenkins–Nakano Matrices

Computes the exact `ZMod 2`-graded Jordan degree type (`Module.End.jordanDegreeType`) of the
Jenkins–Nakano odd nilpotent representative `jnMatrix K d` in $\mathfrak{gl}(m|n)$ by constructing
an explicit homogeneous Jordan chain basis (`jnJordanChainBasis`).

## Main declarations

- `Papers.arxiv_2510_21477.glMatrixEquivEnd_isHomogeneous_one`,
  `Papers.arxiv_2510_21477.glMatrixEquivEnd_isNilpotent`: endomorphism bridges for odd nilpotent
  matrices in $\mathfrak{gl}(m|n)$.
- `Papers.arxiv_2510_21477.jnBlockPair`,
  `Papers.arxiv_2510_21477.jnJordanDegreeType`: explicit multiset of `(chain_length, head_parity)`
  pairs attached to `d : JenkinsNakanoData m n`.
- `Papers.arxiv_2510_21477.jnMatrix_jordanDegreeType`: exact formula identifying
  `Module.End.jordanDegreeType` of `glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d)` with
  `jnJordanDegreeType d`.

## Source correspondence

- `main.tex` (Section 3.1, lines 350–393, equation (4)).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix
open scoped Finset

attribute [local instance 2000] Superalgebra.instDecompositionHomogeneousSubmodule
  Superalgebra.instGradedAlgebraHomogeneousSubmodule

section BasicEndBridges

/-- `glMatrixEquivEnd K (Fin m) (Fin n) x` is homogeneous of degree `1` whenever `x` is odd. -/
theorem glMatrixEquivEnd_isHomogeneous_one (K : Type*) [CommRing K] {m n : ℕ}
    {x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1) :
    TauCeti.LinearMap.IsHomogeneous (glMatrixEquivEnd K (Fin m) (Fin n) x)
      (prodGrading K (Fin m → K) (Fin n → K))
      (prodGrading K (Fin m → K) (Fin n → K)) 1 :=
  (TauCeti.LinearMap.mem_homogeneousSubmodule).mp
    ((glMatrixEquivEnd K (Fin m) (Fin n)).map_mem hx)

/-- `glMatrixEquivEnd` commutes with powers. -/
theorem glMatrixEquivEnd_pow (K : Type*) [CommRing K] {m n : ℕ}
    (x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) (k : ℕ) :
    glMatrixEquivEnd K (Fin m) (Fin n) (x ^ k) =
      (glMatrixEquivEnd K (Fin m) (Fin n) x) ^ k := by
  induction k with
  | zero =>
    exact LinearMap.ext fun v ↦ by simp [glMatrixEquivEnd_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact LinearMap.ext fun v ↦ by
      simp [glMatrixEquivEnd_apply, _root_.Module.End.mul_eq_comp, Matrix.toLin'_mul]

/-- `glMatrixEquivEnd K (Fin m) (Fin n) x` is nilpotent whenever `x` is nilpotent. -/
theorem glMatrixEquivEnd_isNilpotent (K : Type*) [CommRing K] {m n : ℕ}
    {x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K} (hx : IsNilpotent x) :
    IsNilpotent (glMatrixEquivEnd K (Fin m) (Fin n) x) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← glMatrixEquivEnd_pow, hk, map_zero]⟩

/-- `d.r` equals the sum of the block sizes `d.k i`. -/
theorem jnData_r_eq_sum {m n : ℕ} (d : JenkinsNakanoData m n) :
    d.r = ∑ i : Fin d.t, d.k i := by
  have h := Fintype.card_congr d.sigmaEquiv
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  exact h.symm

/-- `d.r + d.r₁ + d.s ≤ m`. -/
theorem jnData_hm {m n : ℕ} (d : JenkinsNakanoData m n) :
    d.r + d.r₁ + d.s ≤ m := by
  rw [jnData_r_eq_sum]; exact d.hm

/-- `d.r + d.r₂ + d.s ≤ n`. -/
theorem jnData_hn {m n : ℕ} (d : JenkinsNakanoData m n) :
    d.r + d.r₂ + d.s ≤ n := by
  rw [jnData_r_eq_sum]; exact d.hn

end BasicEndBridges

section JordanDegreeTypeFormula

/-- `(chain_length, head_parity)` pair contributed by the `i`-th Jordan block of `d`. -/
@[expose] def jnBlockPair {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) : ℕ × ZMod 2 :=
  if ∃ p : Fin d.r₁, d.colBlock p = i then
    if ∃ q : Fin d.r₂, d.rowBlock q = i then (2 * d.k i + 2, 0) else (2 * d.k i + 1, 0)
  else
    if ∃ q : Fin d.r₂, d.rowBlock q = i then (2 * d.k i + 1, 1) else (2 * d.k i, 1)

/-- Explicit formula for `jnBlockPair d i`. -/
theorem jnBlockPair_def {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) :
    jnBlockPair d i =
      if ∃ p : Fin d.r₁, d.colBlock p = i then
        if ∃ q : Fin d.r₂, d.rowBlock q = i then (2 * d.k i + 2, 0) else (2 * d.k i + 1, 0)
      else
        if ∃ q : Fin d.r₂, d.rowBlock q = i then (2 * d.k i + 1, 1) else (2 * d.k i, 1) := rfl

/-- The exact multiset of `(chain_length, head_parity)` pairs of the Jenkins–Nakano
representative `jnMatrix K d`. -/
@[expose] def jnJordanDegreeType {m n : ℕ} (d : JenkinsNakanoData m n) : Multiset (ℕ × ZMod 2) :=
  (Finset.univ.val.map fun i : Fin d.t ↦ jnBlockPair d i) +
    Multiset.replicate d.s (2, 0) +
    Multiset.replicate (m - (d.r + d.r₁ + d.s)) (1, 0) +
    Multiset.replicate (n - (d.r + d.r₂ + d.s)) (1, 1)

/-- Explicit multiset formula for `jnJordanDegreeType d`. -/
theorem jnJordanDegreeType_def {m n : ℕ} (d : JenkinsNakanoData m n) :
    jnJordanDegreeType d =
      (Finset.univ.val.map fun i : Fin d.t ↦ jnBlockPair d i) +
        Multiset.replicate d.s (2, 0) +
        Multiset.replicate (m - (d.r + d.r₁ + d.s)) (1, 0) +
        Multiset.replicate (n - (d.r + d.r₂ + d.s)) (1, 1) := rfl

private def jnColOff {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) : ℕ :=
  if ∃ p : Fin d.r₁, d.colBlock p = i then 1 else 0

private def jnRowOff {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) : ℕ :=
  if ∃ q : Fin d.r₂, d.rowBlock q = i then 1 else 0

private lemma jnBlockPair_fst {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) :
    (jnBlockPair d i).1 = jnColOff d i + 2 * d.k i + jnRowOff d i := by
  dsimp only [jnBlockPair, jnColOff, jnRowOff]
  split_ifs <;> omega

private lemma jnBlockPair_snd {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) :
    (jnBlockPair d i).2 = if ∃ p : Fin d.r₁, d.colBlock p = i then 0 else 1 := by
  dsimp only [jnBlockPair]
  split_ifs <;> rfl

private abbrev JNChainIdx {m n : ℕ} (d : JenkinsNakanoData m n) : Type :=
  Fin d.t ⊕ Fin d.s ⊕ Fin (m - (d.r + d.r₁ + d.s)) ⊕ Fin (n - (d.r + d.r₂ + d.s))

private def jnChainLen {m n : ℕ} (d : JenkinsNakanoData m n) : JNChainIdx d → ℕ
  | .inl i => jnColOff d i + 2 * d.k i + jnRowOff d i
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 1

private def jnChainDeg {m n : ℕ} (d : JenkinsNakanoData m n) : JNChainIdx d → ZMod 2
  | .inl i => if ∃ p : Fin d.r₁, d.colBlock p = i then 0 else 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 1

private lemma jnChainLen_pos {m n : ℕ} (d : JenkinsNakanoData m n) (c : JNChainIdx d) :
    0 < jnChainLen d c := by
  rcases c with i | u | u | u
  · have := d.hk_pos i; dsimp only [jnChainLen]; omega
  · simp [jnChainLen]
  · simp [jnChainLen]
  · simp [jnChainLen]

private noncomputable def jnStep {m n : ℕ} (d : JenkinsNakanoData m n) :
    Fin m ⊕ Fin n → Option (Fin m ⊕ Fin n)
  | .inr b =>
    if hb : b.1 < d.r then
      some (.inl ⟨b.1, lt_of_lt_of_le hb d.r_le_m⟩)
    else none
  | .inl a =>
    if ha : a.1 < d.r then
      if hj : 0 < (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 then
        some (.inr ⟨(d.sigmaEquiv ⟨(d.sigmaEquiv.symm ⟨a.1, ha⟩).1,
          ⟨(d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 - 1, by omega⟩⟩).1,
          lt_of_lt_of_le (d.sigmaEquiv _).isLt d.r_le_n⟩)
      else if hq : ∃ q : Fin d.r₂, d.rowBlock q = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 then
        some (.inr ⟨d.r + hq.choose.1,
          by have := hq.choose.isLt; have := d.r_add_r₂_le_n; omega⟩)
      else none
    else if ha1 : a.1 < d.r + d.r₁ then
      some (.inr ⟨(d.iCol ⟨a.1 - d.r, by omega⟩).1,
        lt_of_lt_of_le (d.iCol _).isLt d.r_le_n⟩)
    else if ha2 : a.1 < d.r + d.r₁ + d.s then
      some (.inr ⟨d.r + d.r₂ + (a.1 - (d.r + d.r₁)),
        by have := jnData_hn d; omega⟩)
    else none

private noncomputable def stdProdBasis (K : Type*) [Semiring K] (m n : ℕ) :
    _root_.Module.Basis (Fin m ⊕ Fin n) K ((Fin m → K) × (Fin n → K)) :=
  (Pi.basisFun K (Fin m ⊕ Fin n)).map (sumFunProdEquiv K (Fin m) (Fin n)).symm

private lemma stdProdBasis_apply (K : Type*) [Semiring K] (m n : ℕ) (x : Fin m ⊕ Fin n) :
    stdProdBasis K m n x = (sumFunProdEquiv K (Fin m) (Fin n)).symm (Pi.single x 1) := by
  simp [stdProdBasis]

private lemma stdProdBasis_inl (K : Type*) [Semiring K] (m n : ℕ) (a : Fin m) :
    stdProdBasis K m n (.inl a) = (Pi.single a 1, 0) := by
  ext x
  · simp [stdProdBasis, Pi.single_apply]
  · simp [stdProdBasis]

private lemma stdProdBasis_inr (K : Type*) [Semiring K] (m n : ℕ) (b : Fin n) :
    stdProdBasis K m n (.inr b) = (0, Pi.single b 1) := by
  ext x
  · simp [stdProdBasis]
  · simp [stdProdBasis, Pi.single_apply]

private lemma jnMatrix_apply_stdProdBasis (K : Type*) [CommRing K] {m n : ℕ}
    (d : JenkinsNakanoData m n) (x : Fin m ⊕ Fin n) :
    glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d) (stdProdBasis K m n x) =
      match jnStep d x with
      | some y => stdProdBasis K m n y
      | none => 0 := by
  have hcol : glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d) (stdProdBasis K m n x) =
      (sumFunProdEquiv K (Fin m) (Fin n)).symm (fun w ↦ jnMatrix K d w x) := by
    rw [glMatrixEquivEnd_apply_apply, stdProdBasis_apply, LinearEquiv.apply_symm_apply]
    congr 1; ext w; rw [Matrix.mulVec_single_one]; rfl
  rw [hcol]
  have hcast : ∀ {a b : ℕ} (h : a = b) (v : Fin a), (cast (congrArg Fin h) v).1 = v.1 := by
    intro a b h v; subst h; rfl
  rcases x with a | b
  · dsimp only [jnStep]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]
      let p := d.sigmaEquiv.symm ⟨a.1, ha⟩
      by_cases hj : 0 < (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1
      · simp only [hj, ↓reduceDIte]
        let b₀ : Fin n := ⟨(d.sigmaEquiv ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩).1,
          lt_of_lt_of_le (d.sigmaEquiv _).isLt d.r_le_n⟩
        change (sumFunProdEquiv K (Fin m) (Fin n)).symm _ = stdProdBasis K m n (.inr b₀)
        rw [stdProdBasis_inr]; ext w
        · simp [jnMatrix_def]
        · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
            Matrix.fromBlocks_apply₂₁, jnLower_apply, ha, ↓reduceDIte, Pi.single_apply]
          by_cases hbw : w.1 < d.r
          · simp only [hbw, ↓reduceDIte, Matrix.blockDiagonal'_apply]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hbw⟩).1 = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
            · simp only [hblk, ↓reduceDIte]
              rw [jordanBlockMatrix_apply, hcast (congrArg d.k hblk.symm)]
              have hiff : (d.sigmaEquiv.symm ⟨w.1, hbw⟩).2.1 + 1 =
                  (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 ↔ w = b₀ := by
                constructor
                · intro hstep
                  apply Fin.ext
                  have hsig : d.sigmaEquiv.symm ⟨w.1, hbw⟩ = ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩ :=
                    Fin.heq_ext_iff (congrArg d.k hblk) |>.mpr (by dsimp only [p]; omega)
                      |> Sigma.ext hblk
                  have := congrArg (fun z ↦ (d.sigmaEquiv z).1) hsig
                  simpa [b₀] using this
                · intro heq
                  have h1 : (⟨w.1, hbw⟩ : Fin d.r) = d.sigmaEquiv ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩ :=
                    Fin.ext (by simpa [b₀] using congrArg Fin.val heq)
                  have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) h1
                  rw [Equiv.symm_apply_apply] at h2
                  dsimp only [p] at h2 ⊢; omega
              simp only [hiff]
            · simp only [hblk, ↓reduceDIte]
              have hwb : w ≠ b₀ := fun heq ↦ by
                have h1 : (⟨w.1, hbw⟩ : Fin d.r) = d.sigmaEquiv ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩ :=
                  Fin.ext (by simpa [b₀] using congrArg Fin.val heq)
                have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) h1
                rw [Equiv.symm_apply_apply] at h2
                exact hblk h2
              simp [hwb]
          · have hwb : w ≠ b₀ := fun heq ↦ hbw (by
              have := congrArg Fin.val heq; dsimp only [b₀] at this
              rw [this]; exact (d.sigmaEquiv _).isLt)
            simp only [hbw, ↓reduceDIte, hwb, ↓reduceIte]
            by_cases hw2 : w.1 < d.r + d.r₂
            · simp only [hw2, ↓reduceDIte]
              have hne : (⟨a.1, ha⟩ : Fin d.r) ≠ d.jRow ⟨w.1 - d.r, by omega⟩ := fun heq ↦ by
                have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) heq
                rw [JenkinsNakanoData.sigmaEquiv_symm_jRow] at h1
                dsimp only at h1; omega
              simp [hne]
            · simp only [hw2, ↓reduceDIte]
              have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                  a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
              simp [hnot]
      · simp only [hj, ↓reduceDIte]
        have hp0 : p.2.1 = 0 := by dsimp [p]; omega
        by_cases hq : ∃ q : Fin d.r₂, d.rowBlock q = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
        · simp only [hq, ↓reduceDIte]
          let b₀ : Fin n := ⟨d.r + hq.choose.1,
            by have := hq.choose.isLt; have := d.r_add_r₂_le_n; omega⟩
          change (sumFunProdEquiv K (Fin m) (Fin n)).symm _ = stdProdBasis K m n (.inr b₀)
          rw [stdProdBasis_inr]; ext w
          · simp [jnMatrix_def]
          · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
              Matrix.fromBlocks_apply₂₁, jnLower_apply, ha, ↓reduceDIte, Pi.single_apply]
            by_cases hbw : w.1 < d.r
            · have hwb : w ≠ b₀ := fun heq ↦ by
                have := congrArg Fin.val heq; dsimp only [b₀] at this; omega
              simp only [hbw, ↓reduceDIte, hwb, ↓reduceIte, Matrix.blockDiagonal'_apply]
              by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hbw⟩).1 = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
              · simp only [hblk, ↓reduceDIte]
                rw [jordanBlockMatrix_apply, hcast (congrArg d.k hblk.symm)]
                have hne : (d.sigmaEquiv.symm ⟨w.1, hbw⟩).2.1 + 1 ≠
                    (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 := by dsimp only [p] at hp0; omega
                simp [hne]
              · simp [hblk]
            · simp only [hbw, ↓reduceDIte]
              by_cases hw2 : w.1 < d.r + d.r₂
              · simp only [hw2, ↓reduceDIte]
                have hiff : (⟨a.1, ha⟩ : Fin d.r) = d.jRow ⟨w.1 - d.r, by omega⟩ ↔ w = b₀ := by
                  constructor
                  · intro heq
                    have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) heq
                    rw [JenkinsNakanoData.sigmaEquiv_symm_jRow] at h1
                    have h2 : d.rowBlock ⟨w.1 - d.r, by omega⟩ = d.rowBlock hq.choose :=
                      h1.symm.trans hq.choose_spec.symm
                    have h3 := congrArg Fin.val (d.rowBlock.injective h2)
                    apply Fin.ext; dsimp only [b₀] at *; omega
                  · intro heq
                    apply d.sigmaEquiv.symm.injective
                    rw [JenkinsNakanoData.sigmaEquiv_symm_jRow]
                    have hv : w.1 = d.r + hq.choose.1 := congrArg Fin.val heq
                    have hqeq : (⟨w.1 - d.r, by omega⟩ : Fin d.r₂) = hq.choose :=
                      Fin.ext (by dsimp only; omega)
                    rw [hqeq, hq.choose_spec]
                    exact Sigma.ext rfl (heq_of_eq (Fin.ext hp0))
                simp only [hiff]
              · have hwb : w ≠ b₀ := fun heq ↦ by
                  have hv : w.1 = d.r + hq.choose.1 := congrArg Fin.val heq
                  have := hq.choose.isLt; omega
                simp only [hw2, ↓reduceDIte, hwb, ↓reduceIte]
                have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                    a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
                simp [hnot]
        · simp only [hq, ↓reduceDIte]
          ext w
          · simp [jnMatrix_def]
          · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
              Matrix.fromBlocks_apply₂₁, jnLower_apply, ha, ↓reduceDIte, Prod.snd_zero,
              Pi.zero_apply]
            by_cases hbw : w.1 < d.r
            · simp only [hbw, ↓reduceDIte, Matrix.blockDiagonal'_apply]
              by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hbw⟩).1 = (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
              · simp only [hblk, ↓reduceDIte]
                rw [jordanBlockMatrix_apply, hcast (congrArg d.k hblk.symm)]
                have hne : (d.sigmaEquiv.symm ⟨w.1, hbw⟩).2.1 + 1 ≠
                    (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 := by dsimp only [p] at hp0; omega
                simp [hne]
              · simp [hblk]
            · simp only [hbw, ↓reduceDIte]
              by_cases hw2 : w.1 < d.r + d.r₂
              · simp only [hw2, ↓reduceDIte]
                have hne : (⟨a.1, ha⟩ : Fin d.r) ≠ d.jRow ⟨w.1 - d.r, by omega⟩ := fun heq ↦ by
                  have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) heq
                  rw [JenkinsNakanoData.sigmaEquiv_symm_jRow] at h1
                  exact hq ⟨⟨w.1 - d.r, by omega⟩, h1.symm⟩
                simp [hne]
              · simp only [hw2, ↓reduceDIte]
                have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                    a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
                simp [hnot]
    · simp only [ha, ↓reduceDIte]
      by_cases ha1 : a.1 < d.r + d.r₁
      · simp only [ha1, ↓reduceDIte]
        let b₀ : Fin n := ⟨(d.iCol ⟨a.1 - d.r, by omega⟩).1,
          lt_of_lt_of_le (d.iCol _).isLt d.r_le_n⟩
        change (sumFunProdEquiv K (Fin m) (Fin n)).symm _ = stdProdBasis K m n (.inr b₀)
        rw [stdProdBasis_inr]; ext w
        · simp [jnMatrix_def]
        · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
            Matrix.fromBlocks_apply₂₁, jnLower_apply, ha, ha1, ↓reduceDIte, Pi.single_apply]
          by_cases hbw : w.1 < d.r
          · simp only [hbw, ↓reduceDIte]
            have hiff : (⟨w.1, hbw⟩ : Fin d.r) = d.iCol ⟨a.1 - d.r, by omega⟩ ↔ w = b₀ :=
              ⟨fun h ↦ Fin.ext (by simpa [b₀] using congrArg Fin.val h),
               fun h ↦ Fin.ext (by simpa [b₀] using congrArg Fin.val h)⟩
            simp only [hiff]
          · have hwb : w ≠ b₀ := fun heq ↦ hbw (by
              have := congrArg Fin.val heq; dsimp only [b₀] at this
              rw [this]; exact (d.iCol _).isLt)
            simp only [hbw, ↓reduceDIte, hwb, ↓reduceIte]
            by_cases hw2 : w.1 < d.r + d.r₂
            · simp [hw2]
            · simp only [hw2, ↓reduceDIte]
              have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                  a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
              simp [hnot]
      · simp only [ha1, ↓reduceDIte]
        by_cases ha2 : a.1 < d.r + d.r₁ + d.s
        · simp only [ha2, ↓reduceDIte]
          let b₀ : Fin n := ⟨d.r + d.r₂ + (a.1 - (d.r + d.r₁)), by have := jnData_hn d; omega⟩
          change (sumFunProdEquiv K (Fin m) (Fin n)).symm _ = stdProdBasis K m n (.inr b₀)
          rw [stdProdBasis_inr]; ext w
          · simp [jnMatrix_def]
          · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
              Matrix.fromBlocks_apply₂₁, jnLower_apply, ha, ha1, ↓reduceDIte, Pi.single_apply]
            by_cases hbw : w.1 < d.r
            · have hwb : w ≠ b₀ := fun heq ↦ by
                have := congrArg Fin.val heq; dsimp only [b₀] at this; omega
              simp [hbw, hwb]
            · simp only [hbw, ↓reduceDIte]
              by_cases hw2 : w.1 < d.r + d.r₂
              · have hwb : w ≠ b₀ := fun heq ↦ by
                  have := congrArg Fin.val heq; dsimp only [b₀] at this; omega
                simp [hw2, hwb]
              · simp only [hw2, ↓reduceDIte]
                have hiff : (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                    a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) ↔
                    w = b₀ := by
                  constructor
                  · intro ⟨_, _, _, hsub⟩; apply Fin.ext; dsimp only [b₀]; omega
                  · intro heq; have := congrArg Fin.val heq; dsimp only [b₀] at this; omega
                simp only [hiff]
        · simp only [ha2, ↓reduceDIte]
          ext w
          · simp [jnMatrix_def]
          · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
              Matrix.fromBlocks_apply₂₁, jnLower_apply, ha, ha1, ↓reduceDIte, Prod.snd_zero,
              Pi.zero_apply]
            by_cases hbw : w.1 < d.r
            · simp [hbw]
            · simp only [hbw, ↓reduceDIte]
              by_cases hw2 : w.1 < d.r + d.r₂
              · simp [hw2]
              · simp only [hw2, ↓reduceDIte]
                have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                    a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by omega
                simp [hnot]
  · dsimp only [jnStep]
    by_cases hb : b.1 < d.r
    · simp only [hb, ↓reduceDIte]
      let a₀ : Fin m := ⟨b.1, lt_of_lt_of_le hb d.r_le_m⟩
      change (sumFunProdEquiv K (Fin m) (Fin n)).symm _ = stdProdBasis K m n (.inl a₀)
      rw [stdProdBasis_inl]; ext w
      · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
          Matrix.fromBlocks_apply₁₂, jnUpper_apply, Pi.single_apply]
        have hiff : (w.1 < d.r ∧ w.1 = b.1) ↔ w = a₀ :=
          ⟨fun ⟨_, h⟩ ↦ Fin.ext h,
           fun h ↦ by have := congrArg Fin.val h; dsimp only [a₀] at this; omega⟩
        simp only [hiff]
      · simp [jnMatrix_def]
    · simp only [hb, ↓reduceDIte]
      ext w
      · simp only [sumFunProdEquiv_symm_apply, Function.comp_apply, jnMatrix_def,
          Matrix.fromBlocks_apply₁₂, jnUpper_apply, Prod.fst_zero, Pi.zero_apply]
        have hnot : ¬ (w.1 < d.r ∧ w.1 = b.1) := fun ⟨h1, h2⟩ ↦ hb (h2 ▸ h1)
        simp [hnot]
      · simp [jnMatrix_def]

private noncomputable def jnBlockCoord {m n : ℕ} (d : JenkinsNakanoData m n)
    (i : Fin d.t) (j : Fin (jnChainLen d (.inl i))) : Fin m ⊕ Fin n :=
  if hj0 : j.1 < jnColOff d i then
    have hc : ∃ p : Fin d.r₁, d.colBlock p = i := by
      by_contra h; dsimp only [jnColOff] at hj0; simp [h] at hj0
    .inl ⟨d.r + hc.choose.1, by have := hc.choose.isLt; have := d.r_add_r₁_le_m; omega⟩
  else if hj1 : j.1 < jnColOff d i + 2 * d.k i then
    if (j.1 - jnColOff d i) % 2 = 0 then
      .inr ⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j.1 - jnColOff d i) / 2,
        by have := d.hk_pos i; omega⟩⟩).1,
        lt_of_lt_of_le (d.sigmaEquiv _).isLt d.r_le_n⟩
    else
      .inl ⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j.1 - jnColOff d i) / 2,
        by have := d.hk_pos i; omega⟩⟩).1,
        lt_of_lt_of_le (d.sigmaEquiv _).isLt d.r_le_m⟩
  else
    have hr : ∃ q : Fin d.r₂, d.rowBlock q = i := by
      by_contra h; have := j.isLt; dsimp only [jnChainLen, jnRowOff] at this
      simp [h] at this; omega
    .inr ⟨d.r + hr.choose.1, by have := hr.choose.isLt; have := d.r_add_r₂_le_n; omega⟩

private noncomputable def jnCoord {m n : ℕ} (d : JenkinsNakanoData m n) :
    (Σ c : JNChainIdx d, Fin (jnChainLen d c)) → Fin m ⊕ Fin n
  | ⟨.inl i, j⟩ => jnBlockCoord d i j
  | ⟨.inr (.inl u), j⟩ =>
    if j.1 = 0 then
      .inl ⟨d.r + d.r₁ + u.1, by have := jnData_hm d; have := u.isLt; omega⟩
    else
      .inr ⟨d.r + d.r₂ + u.1, by have := jnData_hn d; have := u.isLt; omega⟩
  | ⟨.inr (.inr (.inl u)), _⟩ =>
    .inl ⟨d.r + d.r₁ + d.s + u.1, by have := u.isLt; have := jnData_hm d; omega⟩
  | ⟨.inr (.inr (.inr u)), _⟩ =>
    .inr ⟨d.r + d.r₂ + d.s + u.1, by have := u.isLt; have := jnData_hn d; omega⟩

private def jnCoordInv {m n : ℕ} (d : JenkinsNakanoData m n) :
    Fin m ⊕ Fin n → Σ c : JNChainIdx d, Fin (jnChainLen d c)
  | .inl a =>
    if ha : a.1 < d.r then
      ⟨.inl (d.sigmaEquiv.symm ⟨a.1, ha⟩).1,
        ⟨jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 +
          (2 * (d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1) + 1),
        by have := (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.isLt; dsimp only [jnChainLen]; omega⟩⟩
    else if ha1 : a.1 < d.r + d.r₁ then
      ⟨.inl (d.colBlock ⟨a.1 - d.r, by omega⟩),
        ⟨0, jnChainLen_pos d (.inl (d.colBlock ⟨a.1 - d.r, by omega⟩))⟩⟩
    else if ha2 : a.1 < d.r + d.r₁ + d.s then
      ⟨.inr (.inl ⟨a.1 - (d.r + d.r₁), by omega⟩), ⟨0, by simp [jnChainLen]⟩⟩
    else
      ⟨.inr (.inr (.inl ⟨a.1 - (d.r + d.r₁ + d.s), by have := a.isLt; omega⟩)),
        ⟨0, by simp [jnChainLen]⟩⟩
  | .inr b =>
    if hb : b.1 < d.r then
      ⟨.inl (d.sigmaEquiv.symm ⟨b.1, hb⟩).1,
        ⟨jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 +
          2 * (d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1),
        by have := (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.isLt; dsimp only [jnChainLen]; omega⟩⟩
    else if hb2 : b.1 < d.r + d.r₂ then
      ⟨.inl (d.rowBlock ⟨b.1 - d.r, by omega⟩),
        ⟨jnColOff d (d.rowBlock ⟨b.1 - d.r, by omega⟩) +
          2 * d.k (d.rowBlock ⟨b.1 - d.r, by omega⟩),
        by dsimp only [jnChainLen, jnRowOff]; simp⟩⟩
    else if hb3 : b.1 < d.r + d.r₂ + d.s then
      ⟨.inr (.inl ⟨b.1 - (d.r + d.r₂), by omega⟩), ⟨1, by simp [jnChainLen]⟩⟩
    else
      ⟨.inr (.inr (.inr ⟨b.1 - (d.r + d.r₂ + d.s), by have := b.isLt; omega⟩)),
        ⟨0, by simp [jnChainLen]⟩⟩

private lemma sigma_inl_ext {m n : ℕ} {d : JenkinsNakanoData m n}
    {i₁ i₂ : Fin d.t} {j₁ : Fin (jnChainLen d (.inl i₁))} {j₂ : Fin (jnChainLen d (.inl i₂))}
    (hi : i₁ = i₂) (hj : j₁.1 = j₂.1) :
    (⟨.inl i₁, j₁⟩ : Σ c : JNChainIdx d, Fin (jnChainLen d c)) = ⟨.inl i₂, j₂⟩ := by
  subst hi; exact congrArg (Sigma.mk (Sum.inl i₁)) (Fin.ext hj)

private lemma jnCoord_left_inv {m n : ℕ} (d : JenkinsNakanoData m n)
    (p : Σ c : JNChainIdx d, Fin (jnChainLen d c)) :
    jnCoordInv d (jnCoord d p) = p := by
  rcases p with ⟨i | u | u | u, j⟩
  · dsimp only [jnCoord, jnBlockCoord]
    by_cases hj0 : j.1 < jnColOff d i
    · simp only [hj0, ↓reduceDIte]
      have hc : ∃ p : Fin d.r₁, d.colBlock p = i := by
        by_contra h; dsimp only [jnColOff] at hj0; simp [h] at hj0
      have hj_eq : j.1 = 0 := by dsimp only [jnColOff] at hj0; simp [hc] at hj0; omega
      dsimp only [jnCoordInv]
      have h1 : ¬ d.r + hc.choose.1 < d.r := by omega
      have h2 : d.r + hc.choose.1 < d.r + d.r₁ := by have := hc.choose.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : (⟨d.r + hc.choose.1 - d.r, by omega⟩ : Fin d.r₁) = hc.choose :=
        Fin.ext (by dsimp only; omega)
      exact sigma_inl_ext (by rw [hidx, hc.choose_spec]) hj_eq.symm
    · simp only [hj0, ↓reduceDIte]
      by_cases hj1 : j.1 < jnColOff d i + 2 * d.k i
      · simp only [hj1, ↓reduceDIte]
        set u := j.1 - jnColOff d i
        set t := d.k i - 1 - u / 2
        have ht : t < d.k i := by have := d.hk_pos i; omega
        set idx := d.sigmaEquiv ⟨i, ⟨t, ht⟩⟩
        have hlt : idx.1 < d.r := idx.isLt
        have hsig : d.sigmaEquiv.symm ⟨idx.1, hlt⟩ = ⟨i, ⟨t, ht⟩⟩ :=
          d.sigmaEquiv.symm_apply_apply _
        split_ifs with heven
        · dsimp only [jnCoordInv]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
          exact sigma_inl_ext
            (by simp only [Fin.eta, Equiv.symm_apply_apply])
            (by dsimp only
                rw [Fin.eta, Equiv.symm_apply_apply]
                dsimp only [t, u]; omega)
        · dsimp only [jnCoordInv]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
          exact sigma_inl_ext
            (by simp only [Fin.eta, Equiv.symm_apply_apply])
            (by dsimp only
                rw [Fin.eta, Equiv.symm_apply_apply]
                dsimp only [t, u]; omega)
      · simp only [hj1, ↓reduceDIte]
        have hr : ∃ q : Fin d.r₂, d.rowBlock q = i := by
          by_contra h; have := j.isLt; dsimp only [jnChainLen, jnRowOff] at this
          simp [h] at this; omega
        have hj_eq : j.1 = jnColOff d i + 2 * d.k i := by
          have := j.isLt; dsimp only [jnChainLen, jnRowOff] at this; simp [hr] at this; omega
        dsimp only [jnCoordInv]
        have h1 : ¬ d.r + hr.choose.1 < d.r := by omega
        have h2 : d.r + hr.choose.1 < d.r + d.r₂ := by have := hr.choose.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        have hidx : (⟨d.r + hr.choose.1 - d.r, by omega⟩ : Fin d.r₂) = hr.choose :=
          Fin.ext (by dsimp only; omega)
        have hi : d.rowBlock ⟨d.r + hr.choose.1 - d.r, by omega⟩ = i := by
          rw [hidx, hr.choose_spec]
        exact sigma_inl_ext hi (by dsimp only; rw [hi, hj_eq])
  · dsimp only [jnCoord]
    have hjlt : j.1 < 2 := j.isLt
    split_ifs with hj0
    · dsimp only [jnCoordInv]
      have h1 : ¬ d.r + d.r₁ + u.1 < d.r := by omega
      have h2 : ¬ d.r + d.r₁ + u.1 < d.r + d.r₁ := by omega
      have h3 : d.r + d.r₁ + u.1 < d.r + d.r₁ + d.s := by have := u.isLt; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hu : (⟨d.r + d.r₁ + u.1 - (d.r + d.r₁), by omega⟩ : Fin d.s) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hu]; exact congrArg (Sigma.mk _) (Fin.ext hj0.symm)
    · dsimp only [jnCoordInv]
      have h1 : ¬ d.r + d.r₂ + u.1 < d.r := by omega
      have h2 : ¬ d.r + d.r₂ + u.1 < d.r + d.r₂ := by omega
      have h3 : d.r + d.r₂ + u.1 < d.r + d.r₂ + d.s := by have := u.isLt; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hu : (⟨d.r + d.r₂ + u.1 - (d.r + d.r₂), by omega⟩ : Fin d.s) = u :=
        Fin.ext (by dsimp only; omega)
      rw [hu]; exact congrArg (Sigma.mk _) (Fin.ext (by dsimp only; omega))
  · dsimp only [jnCoord, jnCoordInv]
    have h1 : ¬ d.r + d.r₁ + d.s + u.1 < d.r := by omega
    have h2 : ¬ d.r + d.r₁ + d.s + u.1 < d.r + d.r₁ := by omega
    have h3 : ¬ d.r + d.r₁ + d.s + u.1 < d.r + d.r₁ + d.s := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hu : (⟨d.r + d.r₁ + d.s + u.1 - (d.r + d.r₁ + d.s), by have := u.isLt; omega⟩ :
        Fin (m - (d.r + d.r₁ + d.s))) = u := Fin.ext (by dsimp only; omega)
    rw [hu]
    exact congrArg (Sigma.mk _) (Fin.ext (by have := j.isLt; dsimp only [jnChainLen] at *; omega))
  · dsimp only [jnCoord, jnCoordInv]
    have h1 : ¬ d.r + d.r₂ + d.s + u.1 < d.r := by omega
    have h2 : ¬ d.r + d.r₂ + d.s + u.1 < d.r + d.r₂ := by omega
    have h3 : ¬ d.r + d.r₂ + d.s + u.1 < d.r + d.r₂ + d.s := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    have hu : (⟨d.r + d.r₂ + d.s + u.1 - (d.r + d.r₂ + d.s), by have := u.isLt; omega⟩ :
        Fin (n - (d.r + d.r₂ + d.s))) = u := Fin.ext (by dsimp only; omega)
    rw [hu]
    exact congrArg (Sigma.mk _) (Fin.ext (by have := j.isLt; dsimp only [jnChainLen] at *; omega))

private lemma jnCoord_right_inv {m n : ℕ} (d : JenkinsNakanoData m n) (x : Fin m ⊕ Fin n) :
    jnCoord d (jnCoordInv d x) = x := by
  rcases x with a | b
  · dsimp only [jnCoordInv]
    by_cases ha : a.1 < d.r
    · simp only [ha, ↓reduceDIte]
      dsimp only [jnCoord, jnBlockCoord]
      let p := d.sigmaEquiv.symm ⟨a.1, ha⟩
      have h1 : ¬ jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 +
          (2 * (d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1) + 1) <
          jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 := by omega
      have h2 : jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 +
          (2 * (d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1) + 1) <
          jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 +
            2 * d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 := by
        have := (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      have hmod : (jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 +
          (2 * (d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1) + 1) -
          jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      have ht : (⟨d.k p.1 - 1 - (jnColOff d p.1 + (2 * (d.k p.1 - 1 - p.2.1) + 1) -
          jnColOff d p.1) / 2, by have := d.hk_pos p.1; omega⟩ : Fin (d.k p.1)) = p.2 :=
        Fin.ext (by dsimp only; have := p.2.isLt; omega)
      congr 1; apply Fin.ext
      dsimp only
      have hpair : (⟨(d.sigmaEquiv.symm ⟨a.1, ha⟩).1,
          ⟨d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 - 1 -
            (jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 +
              (2 * (d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 - 1 -
                (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1) + 1) -
              jnColOff d (d.sigmaEquiv.symm ⟨a.1, ha⟩).1) / 2,
            by have := d.hk_pos (d.sigmaEquiv.symm ⟨a.1, ha⟩).1; omega⟩⟩ :
          Σ r : Fin d.t, Fin (d.k r)) = d.sigmaEquiv.symm ⟨a.1, ha⟩ :=
        congrArg (Sigma.mk p.1) ht
      rw [hpair]
      exact congrArg Fin.val (d.sigmaEquiv.apply_symm_apply ⟨a.1, ha⟩)
    · simp only [ha, ↓reduceDIte]
      by_cases ha1 : a.1 < d.r + d.r₁
      · simp only [ha1, ↓reduceDIte]
        dsimp only [jnCoord, jnBlockCoord]
        let p₀ : Fin d.r₁ := ⟨a.1 - d.r, by omega⟩
        have hc : ∃ p : Fin d.r₁, d.colBlock p = d.colBlock p₀ := ⟨p₀, rfl⟩
        have h0 : 0 < jnColOff d (d.colBlock ⟨a.1 - d.r, by omega⟩) := by simp [jnColOff]
        simp only [h0, ↓reduceDIte]
        have hchoose : hc.choose = p₀ := d.colBlock.injective hc.choose_spec
        congr 1; apply Fin.ext; dsimp only; rw [hchoose]; dsimp only [p₀]; omega
      · simp only [ha1, ↓reduceDIte]
        by_cases ha2 : a.1 < d.r + d.r₁ + d.s
        · simp only [ha2, ↓reduceDIte, jnCoord, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · simp only [ha2, ↓reduceDIte, jnCoord]
          congr 1; apply Fin.ext; dsimp only; omega
  · dsimp only [jnCoordInv]
    by_cases hb : b.1 < d.r
    · simp only [hb, ↓reduceDIte]
      dsimp only [jnCoord, jnBlockCoord]
      let p := d.sigmaEquiv.symm ⟨b.1, hb⟩
      have h1 : ¬ jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 +
          2 * (d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1) <
          jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 := by omega
      have h2 : jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 +
          2 * (d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1) <
          jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 +
            2 * d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 := by
        have := (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      have hmod : (jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 +
          2 * (d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 - 1 -
            (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1) -
          jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      have ht : (⟨d.k p.1 - 1 - (jnColOff d p.1 + 2 * (d.k p.1 - 1 - p.2.1) -
          jnColOff d p.1) / 2, by have := d.hk_pos p.1; omega⟩ : Fin (d.k p.1)) = p.2 :=
        Fin.ext (by dsimp only; have := p.2.isLt; omega)
      congr 1; apply Fin.ext
      dsimp only
      have hpair : (⟨(d.sigmaEquiv.symm ⟨b.1, hb⟩).1,
          ⟨d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 - 1 -
            (jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 +
              2 * (d.k (d.sigmaEquiv.symm ⟨b.1, hb⟩).1 - 1 -
                (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1) -
              jnColOff d (d.sigmaEquiv.symm ⟨b.1, hb⟩).1) / 2,
            by have := d.hk_pos (d.sigmaEquiv.symm ⟨b.1, hb⟩).1; omega⟩⟩ :
          Σ r : Fin d.t, Fin (d.k r)) = d.sigmaEquiv.symm ⟨b.1, hb⟩ :=
        congrArg (Sigma.mk p.1) ht
      rw [hpair]
      exact congrArg Fin.val (d.sigmaEquiv.apply_symm_apply ⟨b.1, hb⟩)
    · simp only [hb, ↓reduceDIte]
      by_cases hb2 : b.1 < d.r + d.r₂
      · simp only [hb2, ↓reduceDIte]
        dsimp only [jnCoord, jnBlockCoord]
        let q₀ : Fin d.r₂ := ⟨b.1 - d.r, by omega⟩
        have h1 : ¬ jnColOff d (d.rowBlock ⟨b.1 - d.r, by omega⟩) +
            2 * d.k (d.rowBlock ⟨b.1 - d.r, by omega⟩) <
            jnColOff d (d.rowBlock ⟨b.1 - d.r, by omega⟩) := by omega
        have h2 : ¬ jnColOff d (d.rowBlock ⟨b.1 - d.r, by omega⟩) +
            2 * d.k (d.rowBlock ⟨b.1 - d.r, by omega⟩) <
            jnColOff d (d.rowBlock ⟨b.1 - d.r, by omega⟩) +
              2 * d.k (d.rowBlock ⟨b.1 - d.r, by omega⟩) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hr : ∃ q : Fin d.r₂, d.rowBlock q = d.rowBlock q₀ := ⟨q₀, rfl⟩
        have hchoose : hr.choose = q₀ := d.rowBlock.injective hr.choose_spec
        congr 1; apply Fin.ext; dsimp only; rw [hchoose]; dsimp only [q₀]; omega
      · simp only [hb2, ↓reduceDIte]
        by_cases hb3 : b.1 < d.r + d.r₂ + d.s
        · simp only [hb3, ↓reduceDIte, jnCoord, one_ne_zero, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · simp only [hb3, ↓reduceDIte, jnCoord]
          congr 1; apply Fin.ext; dsimp only; omega

private noncomputable def jnCoordEquiv {m n : ℕ} (d : JenkinsNakanoData m n) :
    (Σ c : JNChainIdx d, Fin (jnChainLen d c)) ≃ Fin m ⊕ Fin n where
  toFun := jnCoord d
  invFun := jnCoordInv d
  left_inv := jnCoord_left_inv d
  right_inv := jnCoord_right_inv d

private lemma jnStep_jnCoord_lt {m n : ℕ} (d : JenkinsNakanoData m n)
    (c : JNChainIdx d) (j : ℕ) (hj : j + 1 < jnChainLen d c) :
    jnStep d (jnCoord d ⟨c, ⟨j, by omega⟩⟩) = some (jnCoord d ⟨c, ⟨j + 1, hj⟩⟩) := by
  rcases c with i | u | u | u
  · simp only [jnCoord, jnBlockCoord]
    by_cases hj0 : j < jnColOff d i
    · simp only [hj0, ↓reduceDIte]
      have hc : ∃ p : Fin d.r₁, d.colBlock p = i := by
        by_contra h; dsimp only [jnColOff] at hj0; simp [h] at hj0
      have hj_eq : j = 0 := by dsimp only [jnColOff] at hj0; simp [hc] at hj0; omega
      have hcoff : jnColOff d i = 1 := by simp [jnColOff, hc]
      have hnext0 : ¬ j + 1 < jnColOff d i := by omega
      have hnext1 : j + 1 < jnColOff d i + 2 * d.k i := by have := d.hk_pos i; omega
      simp only [hnext0, hnext1, ↓reduceDIte]
      dsimp only [jnStep]
      have h1 : ¬ d.r + hc.choose.1 < d.r := by omega
      have h2 : d.r + hc.choose.1 < d.r + d.r₁ := by have := hc.choose.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      have hmod : (j + 1 - jnColOff d i) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte]
      congr 2; apply Fin.ext; dsimp only
      have hp : (⟨d.r + hc.choose.1 - d.r, by omega⟩ : Fin d.r₁) = hc.choose :=
        Fin.ext (by dsimp only; omega)
      rw [hp]
      have hsig : d.iCol hc.choose =
          d.sigmaEquiv ⟨i, ⟨d.k i - 1, by have := d.hk_pos i; omega⟩⟩ := by
        apply d.sigmaEquiv.symm.injective
        rw [JenkinsNakanoData.sigmaEquiv_symm_iCol, Equiv.symm_apply_apply]
        have hci := hc.choose_spec
        refine Sigma.ext hci ?_
        exact Fin.heq_ext_iff (congrArg d.k hci) |>.mpr (by dsimp only; rw [hci])
      have hdiv : (j + 1 - jnColOff d i) / 2 = 0 := by omega
      simpa [hdiv] using congrArg Fin.val hsig
    · simp only [hj0, ↓reduceDIte]
      have hj1 : j < jnColOff d i + 2 * d.k i := by
        dsimp only [jnChainLen, jnRowOff] at hj; split_ifs at hj <;> omega
      simp only [hj1, ↓reduceDIte]
      let u := j - jnColOff d i
      let t := d.k i - 1 - u / 2
      have ht : t < d.k i := by have := d.hk_pos i; omega
      let idx := d.sigmaEquiv ⟨i, ⟨t, ht⟩⟩
      by_cases heven : (j - jnColOff d i) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hnext0 : ¬ j + 1 < jnColOff d i := by omega
        have hnext1 : j + 1 < jnColOff d i + 2 * d.k i := by omega
        have hnext_odd : (j + 1 - jnColOff d i) % 2 ≠ 0 := by omega
        simp only [hnext0, hnext1, ↓reduceDIte, hnext_odd, ↓reduceIte]
        dsimp only [jnStep]
        have hlt : idx.1 < d.r := idx.isLt
        simp only [
          show (d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2, ht⟩⟩).1 < d.r from hlt,
          ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp only
        have hdiv : (j + 1 - jnColOff d i) / 2 = (j - jnColOff d i) / 2 := by omega
        simp [hdiv]
      · simp only [heven, ↓reduceIte]
        dsimp only [jnStep]
        have hlt : idx.1 < d.r := idx.isLt
        simp only [
          show (d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2, ht⟩⟩).1 < d.r from hlt,
          ↓reduceDIte]
        have hsig : d.sigmaEquiv.symm ⟨idx.1, hlt⟩ = ⟨i, ⟨t, ht⟩⟩ :=
          d.sigmaEquiv.symm_apply_apply _
        by_cases ht0 : 0 < t
        · have hpos : 0 < (d.sigmaEquiv.symm
              ⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2, ht⟩⟩).1, hlt⟩).2.1 := by
            change 0 < (d.sigmaEquiv.symm ⟨idx.1, hlt⟩).2.1
            rw [hsig]; exact ht0
          have hnext0 : ¬ j + 1 < jnColOff d i := by omega
          have hnext1 : j + 1 < jnColOff d i + 2 * d.k i := by omega
          have hnext_even : (j + 1 - jnColOff d i) % 2 = 0 := by omega
          rw [dite_eq_left_of_eq_true (eq_true hpos)]
          simp only [hnext0, hnext1, ↓reduceDIte, hnext_even, ↓reduceIte]
          congr 2; apply Fin.ext; dsimp only
          have hpair : (⟨(d.sigmaEquiv.symm ⟨idx.1, hlt⟩).1,
              ⟨(d.sigmaEquiv.symm ⟨idx.1, hlt⟩).2.1 - 1, by omega⟩⟩ :
              Σ r : Fin d.t, Fin (d.k r)) =
              ⟨i, ⟨d.k i - 1 - (j + 1 - jnColOff d i) / 2, by have := d.hk_pos i; omega⟩⟩ := by
            have h1 : (d.sigmaEquiv.symm ⟨idx.1, hlt⟩).1 = i := congrArg Sigma.fst hsig
            have h2 : (d.sigmaEquiv.symm ⟨idx.1, hlt⟩).2.1 = t :=
              congrArg (fun z : Σ r : Fin d.t, Fin (d.k r) ↦ z.2.1) hsig
            have hdiv : (j + 1 - jnColOff d i) / 2 = u / 2 + 1 := by omega
            refine Sigma.ext h1 ?_
            exact Fin.heq_ext_iff (congrArg d.k h1) |>.mpr
              (by dsimp only; rw [h2, hdiv]; dsimp only [t]; omega)
          exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        · have hpos : ¬ 0 < (d.sigmaEquiv.symm
              ⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2, ht⟩⟩).1, hlt⟩).2.1 := by
            change ¬ 0 < (d.sigmaEquiv.symm ⟨idx.1, hlt⟩).2.1
            rw [hsig]; omega
          have hnext0 : ¬ j + 1 < jnColOff d i := by omega
          have hnext1 : ¬ j + 1 < jnColOff d i + 2 * d.k i := by omega
          have hr : ∃ q : Fin d.r₂, d.rowBlock q = i := by
            by_contra h; dsimp only [jnChainLen, jnRowOff] at hj; simp [h] at hj; omega
          have hr' : ∃ q : Fin d.r₂, d.rowBlock q =
              (d.sigmaEquiv.symm
                ⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2, ht⟩⟩).1, hlt⟩).1 := by
            change ∃ q : Fin d.r₂, d.rowBlock q = (d.sigmaEquiv.symm ⟨idx.1, hlt⟩).1
            rw [hsig]; exact hr
          rw [dite_eq_right_of_eq_false (eq_false hpos),
            dite_eq_left_of_eq_true (eq_true hr')]
          simp only [hnext0, hnext1, ↓reduceDIte]
          congr 2; apply Fin.ext; dsimp only
          have hq : hr'.choose = hr.choose := d.rowBlock.injective (by
            have hspec : d.rowBlock hr'.choose = (d.sigmaEquiv.symm ⟨idx.1, hlt⟩).1 :=
              hr'.choose_spec
            rw [hspec, hsig, hr.choose_spec])
          rw [hq]
  · dsimp only [jnChainLen] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [jnCoord, ↓reduceIte, zero_add, one_ne_zero, jnStep]
    have h1 : ¬ d.r + d.r₁ + u.1 < d.r := by omega
    have h2 : ¬ d.r + d.r₁ + u.1 < d.r + d.r₁ := by omega
    have h3 : d.r + d.r₁ + u.1 < d.r + d.r₁ + d.s := by have := u.isLt; omega
    simp only [h1, h2, h3, ↓reduceDIte]
    congr 2; apply Fin.ext; dsimp only; omega
  · dsimp only [jnChainLen] at hj; omega
  · dsimp only [jnChainLen] at hj; omega

private lemma jnStep_jnCoord_last {m n : ℕ} (d : JenkinsNakanoData m n)
    (c : JNChainIdx d) (j : ℕ) (hj : j + 1 = jnChainLen d c) :
    jnStep d (jnCoord d ⟨c, ⟨j, by omega⟩⟩) = none := by
  rcases c with i | u | u | u
  · simp only [jnCoord, jnBlockCoord]
    have hj' : j + 1 = jnColOff d i + 2 * d.k i + jnRowOff d i := hj
    by_cases hrow : ∃ q : Fin d.r₂, d.rowBlock q = i
    · have hroff : jnRowOff d i = 1 := by simp [jnRowOff, hrow]
      have h1 : ¬ j < jnColOff d i := by have := d.hk_pos i; omega
      have h2 : ¬ j < jnColOff d i + 2 * d.k i := by omega
      simp only [h1, h2, ↓reduceDIte, jnStep]
      have hge : ¬ d.r + hrow.choose.1 < d.r := by omega
      simp [hge]
    · have hroff : jnRowOff d i = 0 := by simp [jnRowOff, hrow]
      have h1 : ¬ j < jnColOff d i := by have := d.hk_pos i; omega
      have h2 : j < jnColOff d i + 2 * d.k i := by omega
      have hodd : (j - jnColOff d i) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceDIte, hodd, ↓reduceIte, jnStep]
      have hlt : (d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2,
          by have := d.hk_pos i; omega⟩⟩).1 < d.r := (d.sigmaEquiv _).isLt
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hnp' : ¬ 0 < (d.sigmaEquiv.symm
          ⟨(⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2,
              by have := d.hk_pos i; omega⟩⟩).1,
            lt_of_lt_of_le hlt d.r_le_m⟩ : Fin m).1, hlt⟩).2.1 := by
        dsimp only
        rw [Fin.eta, Equiv.symm_apply_apply]
        dsimp only; omega
      have hnr' : ¬ ∃ q : Fin d.r₂, d.rowBlock q = (d.sigmaEquiv.symm
          ⟨(⟨(d.sigmaEquiv ⟨i, ⟨d.k i - 1 - (j - jnColOff d i) / 2,
              by have := d.hk_pos i; omega⟩⟩).1,
            lt_of_lt_of_le hlt d.r_le_m⟩ : Fin m).1, hlt⟩).1 := by
        dsimp only
        rw [Fin.eta, Equiv.symm_apply_apply]
        exact hrow
      rw [dite_eq_right_of_eq_false (eq_false hnp'),
        dite_eq_right_of_eq_false (eq_false hnr')]
  · dsimp only [jnChainLen] at hj
    have hj1 : j = 1 := by omega
    subst hj1
    simp only [jnCoord, one_ne_zero, ↓reduceIte, jnStep]
    have hge : ¬ d.r + d.r₂ + u.1 < d.r := by omega
    simp [hge]
  · simp only [jnCoord, jnStep]
    have h1 : ¬ d.r + d.r₁ + d.s + u.1 < d.r := by omega
    have h2 : ¬ d.r + d.r₁ + d.s + u.1 < d.r + d.r₁ := by omega
    have h3 : ¬ d.r + d.r₁ + d.s + u.1 < d.r + d.r₁ + d.s := by omega
    simp [h1, h2, h3]
  · simp only [jnCoord, jnStep]
    have hge : ¬ d.r + d.r₂ + d.s + u.1 < d.r := by omega
    simp [hge]

private lemma jnMatrix_pow_head (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n)
    (c : JNChainIdx d) (k : ℕ) (hk : k < jnChainLen d c) :
    (glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d) ^ k)
        (stdProdBasis K m n (jnCoord d ⟨c, ⟨0, jnChainLen_pos d c⟩⟩)) =
      stdProdBasis K m n (jnCoord d ⟨c, ⟨k, hk⟩⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (by omega),
      jnMatrix_apply_stdProdBasis, jnStep_jnCoord_lt d c k hk]

private lemma jnMatrix_pow_len_head (K : Type*) [CommRing K] {m n : ℕ} (d : JenkinsNakanoData m n)
    (c : JNChainIdx d) :
    (glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d) ^ jnChainLen d c)
      (stdProdBasis K m n (jnCoord d ⟨c, ⟨0, jnChainLen_pos d c⟩⟩)) = 0 := by
  have hpos := jnChainLen_pos d c
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hpow : glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d) ^ jnChainLen d c =
      glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d) ^ (k + 1) := by rw [hk]
  rw [hpow, pow_succ', mul_apply_eq_comp, jnMatrix_pow_head K d c k (by omega),
    jnMatrix_apply_stdProdBasis, jnStep_jnCoord_last d c k hk.symm]

private noncomputable def jnJordanChainBasis (K : Type*) [Field K] {m n : ℕ}
    (d : JenkinsNakanoData m n) :
    _root_.Module.End.JordanChainBasis
      (glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d)) (JNChainIdx d) :=
  let hfn : (fun p : Σ c : JNChainIdx d, Fin (jnChainLen d c) ↦
      (glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d) ^ (p.2 : ℕ))
        (stdProdBasis K m n (jnCoord d ⟨p.1, ⟨0, jnChainLen_pos d p.1⟩⟩))) =
      stdProdBasis K m n ∘ jnCoordEquiv d :=
    funext fun ⟨c, j⟩ ↦ jnMatrix_pow_head K d c j.1 j.isLt
  { len := jnChainLen d
    head := fun c ↦ stdProdBasis K m n (jnCoord d ⟨c, ⟨0, jnChainLen_pos d c⟩⟩)
    len_pos := jnChainLen_pos d
    pow_len_apply_head := jnMatrix_pow_len_head K d
    linearIndependent := by
      rw [hfn]
      exact (stdProdBasis K m n).linearIndependent.comp _ (jnCoordEquiv d).injective
    span_eq_top := by
      rw [hfn, EquivLike.range_comp, (stdProdBasis K m n).span_eq] }

private lemma jnJordanChainBasis_isHomogeneous (K : Type*) [Field K] {m n : ℕ}
    (d : JenkinsNakanoData m n) :
    (jnJordanChainBasis K d).IsHomogeneous (prodGrading K (Fin m → K) (Fin n → K))
      (jnChainDeg d) := by
  intro c
  rcases c with i | u | u | u
  · change stdProdBasis K m n (jnBlockCoord d i ⟨0, _⟩) ∈ _
    dsimp only [jnBlockCoord, jnChainDeg]
    by_cases hc : ∃ p : Fin d.r₁, d.colBlock p = i
    · have h0 : 0 < jnColOff d i := by simp [jnColOff, hc]
      simp [hc, h0, stdProdBasis_inl]
    · have h0 : ¬ 0 < jnColOff d i := by simp [jnColOff, hc]
      have h1 : 0 < jnColOff d i + 2 * d.k i := by have := d.hk_pos i; omega
      simp [hc, h0, h1, stdProdBasis_inr]
  · change stdProdBasis K m n (jnCoord d ⟨.inr (.inl u), ⟨0, _⟩⟩) ∈ _
    simp [jnCoord, jnChainDeg, stdProdBasis_inl]
  · change stdProdBasis K m n (jnCoord d ⟨.inr (.inr (.inl u)), ⟨0, _⟩⟩) ∈ _
    simp [jnCoord, jnChainDeg, stdProdBasis_inl]
  · change stdProdBasis K m n (jnCoord d ⟨.inr (.inr (.inr u)), ⟨0, _⟩⟩) ∈ _
    simp [jnCoord, jnChainDeg, stdProdBasis_inr]

private lemma jnJordanChainBasis_degreeType (K : Type*) [Field K] {m n : ℕ}
    (d : JenkinsNakanoData m n) :
    (jnJordanChainBasis K d).degreeType (jnChainDeg d) = jnJordanDegreeType d := by
  have hlen : (jnJordanChainBasis K d).len = jnChainLen d := rfl
  rw [_root_.Module.End.JordanChainBasis.degreeType_def, hlen, jnJordanDegreeType]
  have huniv : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α ⊕ β → ℕ × ZMod 2),
      (Finset.univ : Finset (α ⊕ β)).val.map f =
        (Finset.univ : Finset α).val.map (fun a ↦ f (.inl a)) +
          (Finset.univ : Finset β).val.map (fun b ↦ f (.inr b)) := by
    intro α β _ _ f
    apply Multiset.ext.mpr; intro x
    simp only [Multiset.count_add, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun ⟨s, hs⟩ ↦ match s, hs with
          | .inl a, hs => .inl ⟨a, hs⟩
          | .inr b, hs => .inr ⟨b, hs⟩
        invFun := Sum.elim (fun ⟨a, ha⟩ ↦ ⟨.inl a, ha⟩) (fun ⟨b, hb⟩ ↦ ⟨.inr b, hb⟩)
        left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl
        right_inv := fun z ↦ by rcases z with ⟨a, _⟩ | ⟨b, _⟩ <;> rfl }
  have hft : ∀ (ft : Fintype (JNChainIdx d)),
      (@Finset.univ (JNChainIdx d) ft).val =
        (@Finset.univ (JNChainIdx d) (inferInstance : Fintype (JNChainIdx d))).val := fun ft ↦
    congrArg Finset.val
      (congrArg (@Finset.univ (JNChainIdx d)) (Subsingleton.elim ft inferInstance))
  rw [hft,
    huniv (fun i : JNChainIdx d ↦ (jnChainLen d i, jnChainDeg d i)),
    huniv (fun i ↦ (jnChainLen d (.inr i), jnChainDeg d (.inr i))),
    huniv (fun i ↦ (jnChainLen d (.inr (.inr i)), jnChainDeg d (.inr (.inr i))))]
  have h1 : (Finset.univ.val.map fun i : Fin d.t ↦
        (jnChainLen d (.inl i), jnChainDeg d (.inl i))) =
      Finset.univ.val.map fun i : Fin d.t ↦ jnBlockPair d i := by
    congr 1; funext i
    exact Prod.ext (jnBlockPair_fst d i).symm (jnBlockPair_snd d i).symm
  have hrep : ∀ (k : ℕ) (p : ℕ × ZMod 2),
      (Finset.univ.val.map fun _ : Fin k ↦ p) = Multiset.replicate k p := fun k p ↦ by
    rw [Multiset.map_const', Finset.card_val, Finset.card_fin]
  rw [h1, show (Finset.univ.val.map fun u : Fin d.s ↦
      (jnChainLen d (.inr (.inl u)), jnChainDeg d (.inr (.inl u)))) =
      Multiset.replicate d.s (2, 0) from hrep d.s (2, 0),
    show (Finset.univ.val.map fun u : Fin (m - (d.r + d.r₁ + d.s)) ↦
      (jnChainLen d (.inr (.inr (.inl u))), jnChainDeg d (.inr (.inr (.inl u))))) =
      Multiset.replicate (m - (d.r + d.r₁ + d.s)) (1, 0) from hrep _ (1, 0),
    show (Finset.univ.val.map fun u : Fin (n - (d.r + d.r₂ + d.s)) ↦
      (jnChainLen d (.inr (.inr (.inr u))), jnChainDeg d (.inr (.inr (.inr u))))) =
      Multiset.replicate (n - (d.r + d.r₂ + d.s)) (1, 1) from hrep _ (1, 1)]
  abel

/-- The graded Jordan degree type of `glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d)` equals
`jnJordanDegreeType d`. -/
theorem jnMatrix_jordanDegreeType (K : Type*) [Field K] {m n : ℕ} (d : JenkinsNakanoData m n)
    {h_hom : TauCeti.LinearMap.IsHomogeneous (glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d))
      (prodGrading K (Fin m → K) (Fin n → K)) (prodGrading K (Fin m → K) (Fin n → K)) 1}
    {h_nil : IsNilpotent (glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d))} :
    _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
      (glMatrixEquivEnd K (Fin m) (Fin n) (jnMatrix K d)) h_hom h_nil =
      jnJordanDegreeType d := by
  rw [(jnJordanChainBasis K d).jordanDegreeType_eq (jnJordanChainBasis_isHomogeneous K d)
    h_hom h_nil, jnJordanChainBasis_degreeType K d]

end JordanDegreeTypeFormula

end Papers.arxiv_2510_21477
