module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Fung, Johnny Lim, "On the spectrum
   and energy of digraphs with self-loops", arXiv:2508.07004 (arXiv:2508.07004v2),
   https://arxiv.org/abs/2508.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07004.ComponentEnergy

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# McClelland-Type Energy Bound, Extremal Families, and Counterexamples

Forward McClelland-type upper bound for digraph energy with self-loops, canonical extremal digraph
models up to isomorphism (`Digraph.Iso`), sufficiency of the seven-family extremal characterization,
and genuine-carrier counterexamples to the five-family list in `arXiv:2508.07004v2`.

## Main declarations

- `Papers.«arxiv-2508.07004».mcclellandBound`,
  `Papers.«arxiv-2508.07004».energy_le_mcclelland_bound`,
  `Papers.«arxiv-2508.07004».looplessEnergy_le_mcclelland`
- `Papers.«arxiv-2508.07004».IsPaperMcClellandFamily`,
  `Papers.«arxiv-2508.07004».IsMcClellandExtremal`,
  `Papers.«arxiv-2508.07004».energy_eq_mcclellandBound_of_isMcClellandExtremal`
- `Papers.«arxiv-2508.07004».counterexample_mcclelland_full_isolated`,
  `Papers.«arxiv-2508.07004».counterexample_mcclelland_loop_and_three_cycle`

## Source correspondence

- `v4_Digraph_loop.tex` (`arXiv:2508.07004v2`):
  `\label{sec4}` (line 779): `looplessEnergy_le_mcclelland`; `\label{E(D_S)_leq_sqrt}`,
  `\eqref{energyinsqrt}` (lines 782–812): `mcclellandBound`, `energy_le_mcclelland_bound`,
  `IsPaperMcClellandFamily`, `IsMcClellandExtremal`,
  `energy_eq_mcclellandBound_of_isMcClellandExtremal`.

## Formalization notes

In `arXiv:2508.07004v2`, Theorem 4.1 lists five extremal families
(`IsPaperMcClellandFamily`), omitting $n\widetilde{K_1}$ (`Digraph.diagDigraph V`, line 854; see
`counterexample_mcclelland_full_isolated`) and
$\frac{n}{4}\widetilde{K_1} \sqcup \frac{n}{4}\overrightarrow{C_3}$ (missed in Subcase 2.2,
lines 905–910; see `counterexample_mcclelland_loop_and_three_cycle`).
-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial
open scoped Matrix

/-! ### 1. Centered Second Moment and the McClelland-Type Energy Bound -/

section Bound

variable {V : Type*}

private lemma multiset_sum_eq_zero_iff_of_nonneg {s : Multiset ℝ} (hnn : ∀ x ∈ s, 0 ≤ x) :
    s.sum = 0 ↔ ∀ x ∈ s, x = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hnn ⊢
    have ht_nn : 0 ≤ t.sum := Multiset.sum_nonneg hnn.2
    rw [Multiset.sum_cons]
    exact ⟨fun h ↦ ⟨by linarith [hnn.1], (ih hnn.2).mp (by linarith [hnn.1])⟩,
      fun ⟨ha, ht⟩ ↦ by rw [ha, (ih hnn.2).mpr ht, add_zero]⟩

/-- Cauchy–Schwarz inequality and equality rigidity for the sum of a real multiset `s`. -/
theorem multiset_sum_sq_le_and_eq (s : Multiset ℝ) :
    s.sum ^ 2 ≤ (s.card : ℝ) * (s.map (· ^ 2)).sum ∧
    (s ≠ 0 → s.sum ^ 2 = (s.card : ℝ) * (s.map (· ^ 2)).sum →
      ∀ x ∈ s, x = s.sum / (s.card : ℝ)) := by
  set N : ℝ := (s.card : ℝ); set S : ℝ := s.sum
  have hid : ((s.map fun x : ℝ ↦ (N * x - S) ^ 2)).sum =
      N * (N * (s.map (· ^ 2)).sum - S ^ 2) := by
    rw [Multiset.map_congr rfl (fun x _ ↦ show (N * x - S) ^ 2 =
        N ^ 2 * x ^ 2 + (-2 * N * S * x + S ^ 2) by ring),
      Multiset.sum_map_add, Multiset.sum_map_add, Multiset.sum_map_mul_left,
      show (s.map fun x : ℝ ↦ -2 * N * S * x).sum = -2 * N * S * S by
        simpa [S] using (Multiset.sum_map_mul_left (s := s) (a := -2 * N * S) (f := id)),
      show (s.map fun _ : ℝ ↦ S ^ 2).sum = N * S ^ 2 by simp [N]]; ring
  have hnn : ∀ y ∈ s.map (fun x : ℝ ↦ (N * x - S) ^ 2), 0 ≤ y := fun y hy ↦ by
    obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hy; exact sq_nonneg _
  refine ⟨?_, fun hs heq x hx ↦ ?_⟩
  · by_cases hs : s = 0
    · subst hs; simp [N, S]
    · linarith [nonneg_of_mul_nonneg_right (hid ▸ Multiset.sum_nonneg hnn)
        (Nat.cast_pos.mpr (Multiset.card_pos.mpr hs) : 0 < N)]
  · have hpos : 0 < N := Nat.cast_pos.mpr (Multiset.card_pos.mpr hs)
    have hzero : ((s.map fun x : ℝ ↦ (N * x - S) ^ 2)).sum = 0 := by
      rw [hid, heq, sub_self, mul_zero]
    have hx0 := (multiset_sum_eq_zero_iff_of_nonneg hnn).mp hzero _ (Multiset.mem_map_of_mem _ hx)
    exact (eq_div_iff hpos.ne').mpr (by nlinarith)

/-- Centered second moment identity $\sum (\mathrm{Re}(\lambda) - \sigma / n)^2 =
\sum \mathrm{Re}(\lambda)^2 - \sigma^2 / n$. -/
theorem sum_centered_re_sq_eigenvaluesC [Fintype V] [Nonempty V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z : ℂ ↦
      (z.re - (D.loopCount : ℝ) / (Fintype.card V : ℝ)) ^ 2).sum =
      ((eigenvaluesC D).map fun z : ℂ ↦ z.re ^ 2).sum -
        (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (D.loopCount : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [Multiset.map_congr rfl (fun z _ ↦ show (z.re - σ / n) ^ 2 =
        z.re ^ 2 + (-(2 * σ / n) * z.re + (σ / n) ^ 2) by ring),
    Multiset.sum_map_add, Multiset.sum_map_add]
  have h1 : ((eigenvaluesC D).map fun z : ℂ ↦ -(2 * σ / n) * z.re).sum = -(2 * σ / n) * σ := by
    rw [show ((eigenvaluesC D).map fun z : ℂ ↦ -(2 * σ / n) * z.re) =
        ((eigenvaluesC D).map Complex.re).map (fun r : ℝ ↦ -(2 * σ / n) * r) by
          rw [Multiset.map_map]; rfl,
      Multiset.sum_map_mul_left, Multiset.map_id', sum_re_eigenvaluesC_eq_loopCount]
  rw [h1, show ((eigenvaluesC D).map fun _ : ℂ ↦ (σ / n) ^ 2).sum = n * (σ / n) ^ 2 by simp [n]]
  field_simp [hn.ne']; ring

/-- The McClelland-type upper bound $\sqrt{\frac{1}{2} n (m + c_2 + 2\sigma - 2\sigma^2 / n)}$. -/
noncomputable def mcclellandBound [Fintype V] (D : Digraph V) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * (Fintype.card V : ℝ) *
    ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * (D.loopCount : ℝ) -
      2 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ)))

theorem mcclellandBound_def [Fintype V] (D : Digraph V) :
    mcclellandBound D = Real.sqrt ((1 / 2 : ℝ) * (Fintype.card V : ℝ) *
      ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * (D.loopCount : ℝ) -
        2 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ))) := by rfl

/-- The radicand inside `mcclellandBound D` is always nonnegative. -/
theorem mcclellandRadicand_nonneg [Fintype V] (D : Digraph V) :
    0 ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) * ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) +
      2 * (D.loopCount : ℝ) - 2 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero]
  · set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (D.loopCount : ℝ)
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hσ_nn : 0 ≤ σ := Nat.cast_nonneg _
    have hσ_le : σ ≤ n := Nat.cast_le.mpr D.loopCount_le_card
    have hloop_nn : 0 ≤ 2 * σ - 2 * σ ^ 2 / n := by
      rw [le_sub_iff_add_le, zero_add, div_le_iff₀ hn]; nlinarith
    have hinner : 0 ≤ (nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) +
        2 * σ - 2 * σ ^ 2 / n := by
      linarith [Nat.cast_nonneg (α := ℝ) (nonLoopArcCount D),
        Nat.cast_nonneg (α := ℝ) (twoCycleCount D)]
    positivity

/-- `mcclellandBound D` is nonnegative. -/
theorem mcclellandBound_nonneg [Fintype V] (D : Digraph V) : 0 ≤ mcclellandBound D :=
  Real.sqrt_nonneg _

/-- **McClelland-type energy bound**: `energy D ≤ mcclellandBound D` for every finite digraph `D`.
-/
theorem energy_le_mcclelland_bound [Fintype V] (D : Digraph V) :
    energy D ≤ mcclellandBound D := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hemp : eigenvaluesC D = 0 := Multiset.card_eq_zero.mp (by simp [Fintype.card_eq_zero])
    rw [energy_def, hemp, mcclellandBound_def]; simp [Fintype.card_eq_zero]
  · set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (D.loopCount : ℝ)
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    let s : Multiset ℝ := (eigenvaluesC D).map fun z : ℂ ↦ |z.re - σ / n|
    have hcs := (multiset_sum_sq_le_and_eq s).1
    rw [show (s.card : ℝ) = n by simp [s, n], show (s.map (· ^ 2)).sum =
      ((eigenvaluesC D).map fun z : ℂ ↦ (z.re - σ / n) ^ 2).sum by
        simp [s, Multiset.map_map, sq_abs], sum_centered_re_sq_eigenvaluesC, ← energy_def] at hcs
    have h1 := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sum_re_sq_le D) (σ ^ 2 / n)) hn.le
    rw [mcclellandBound_def]; exact Real.le_sqrt_of_sq_le (hcs.trans (h1.trans_eq (by ring)))

/-- **Loopless McClelland bound**: $E(D) \le \sqrt{\frac{1}{2} n (m + c_2)}$. -/
theorem looplessEnergy_le_mcclelland [Fintype V] (D : Digraph V) :
    looplessEnergy D ≤ Real.sqrt ((1 / 2 : ℝ) * (Fintype.card V : ℝ) *
      ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ))) := by
  rw [show looplessEnergy D = energy D.loopless by
      rw [looplessEnergy_def, energy_def, loopCount_loopless]; simp,
    ← show mcclellandBound D.loopless = Real.sqrt ((1 / 2 : ℝ) * (Fintype.card V : ℝ) *
      ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ))) by
      rw [mcclellandBound_def, nonLoopArcCount_loopless, twoCycleCount_loopless,
        loopCount_loopless]; simp]
  exact energy_le_mcclelland_bound D.loopless

end Bound

/-! ### 2. Isomorphism Invariance and Extremal Family Predicates -/

section Models

private lemma reindex_adjMatrix_of_iso {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) (R : Type*) [Zero R] [One R] :
    Matrix.reindex φ.toEquiv φ.toEquiv (D₁.adjMatrix R) = D₂.adjMatrix R := by
  classical
  ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Digraph.adjMatrix_apply]
  have hiff : D₁.Adj (φ.symm u) (φ.symm v) ↔ D₂.Adj u v := by
    rw [← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
  exact if_congr hiff rfl rfl

section IsoInvariants

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}

theorem iso_card_eq (h : Nonempty (D₁.Iso D₂)) : Fintype.card V₁ = Fintype.card V₂ :=
  let ⟨φ⟩ := h; Fintype.card_congr φ.toEquiv

omit [Fintype V₁] [Fintype V₂] in
theorem iso_loopCount_eq (h : Nonempty (D₁.Iso D₂)) : D₁.loopCount = D₂.loopCount :=
  let ⟨φ⟩ := h; φ.loopCount_eq

theorem iso_nonLoopArcCount_eq (h : Nonempty (D₁.Iso D₂)) :
    nonLoopArcCount D₁ = nonLoopArcCount D₂ := by
  obtain ⟨φ⟩ := h
  have hsl := φ.loopCount_eq; have harc := φ.arcCount_eq
  linarith [nonLoopArcCount_add_loopCount_eq_arcCount D₁,
    nonLoopArcCount_add_loopCount_eq_arcCount D₂]

theorem iso_twoCycleCount_eq (h : Nonempty (D₁.Iso D₂)) :
    twoCycleCount D₁ = twoCycleCount D₂ := by
  classical
  obtain ⟨φ⟩ := h
  have hsl := φ.loopCount_eq
  have htr1 := trace_adjMatrix_sq D₁ ℕ; have htr2 := trace_adjMatrix_sq D₂ ℕ
  have hsq : Matrix.reindex φ.toEquiv φ.toEquiv ((D₁.adjMatrix ℕ) ^ 2) =
      (D₂.adjMatrix ℕ) ^ 2 := by
    rw [← reindex_adjMatrix_of_iso φ ℕ]; ext u v
    simp only [sq, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (φ.toEquiv.symm.sum_comp fun w ↦
      D₁.adjMatrix ℕ (φ.symm u) w * D₁.adjMatrix ℕ w (φ.symm v)).symm
  have htr : ((D₁.adjMatrix ℕ) ^ 2).trace = ((D₂.adjMatrix ℕ) ^ 2).trace := by
    rw [← hsq, Matrix.trace, Matrix.trace]
    exact (φ.toEquiv.symm.sum_comp fun v ↦ ((D₁.adjMatrix ℕ) ^ 2) v v).symm
  simp only [Nat.cast_id] at htr1 htr2; omega

theorem iso_eigenvaluesC_eq (h : Nonempty (D₁.Iso D₂)) :
    eigenvaluesC D₁ = eigenvaluesC D₂ := by
  classical
  obtain ⟨φ⟩ := h
  rw [eigenvaluesC_def, eigenvaluesC_def, ← reindex_adjMatrix_of_iso φ ℂ, Matrix.charpoly_reindex]

theorem iso_energy_eq (h : Nonempty (D₁.Iso D₂)) : energy D₁ = energy D₂ := by
  rw [energy_def, energy_def, iso_eigenvaluesC_eq h, iso_loopCount_eq h, iso_card_eq h]

theorem iso_mcclellandBound_eq (h : Nonempty (D₁.Iso D₂)) :
    mcclellandBound D₁ = mcclellandBound D₂ := by
  rw [mcclellandBound_def, mcclellandBound_def, iso_card_eq h, iso_nonLoopArcCount_eq h,
    iso_twoCycleCount_eq h, iso_loopCount_eq h]

end IsoInvariants

/-- The five extremal digraph families explicitly listed in the source paper's statement:
$n\overleftrightarrow{K_1}$, $\frac{n}{2}\overleftrightarrow{K_2}$,
$\frac{n}{2}\overleftrightarrow{K_1} \cup \frac{n}{2}\widetilde{K_1}$,
$\frac{n}{2}\overleftrightarrow{K_2^+}$, or $\frac{n}{2}\widetilde{K_2}$. -/
def IsPaperMcClellandFamily {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D = ⊥ ∨
  (∃ k : ℕ, Nonempty (D.Iso (Digraph.disjointCopies (Fin k) Digraph.directedCycleTwo))) ∨
  (D.loopless = ⊥ ∧ 2 * D.loopCount = Fintype.card V) ∨
  (∃ k : ℕ, Nonempty (D.Iso (Digraph.disjointCopies (Fin k) exampleK2Plus))) ∨
  (∃ k : ℕ, Nonempty (D.Iso (Digraph.disjointCopies (Fin k) (⊤ : Digraph (Fin 2)))))

theorem isPaperMcClellandFamily_def {V : Type*} [Fintype V] (D : Digraph V) :
    IsPaperMcClellandFamily D = (D = ⊥ ∨
      (∃ k : ℕ, Nonempty (D.Iso (Digraph.disjointCopies (Fin k) Digraph.directedCycleTwo))) ∨
      (D.loopless = ⊥ ∧ 2 * D.loopCount = Fintype.card V) ∨
      (∃ k : ℕ, Nonempty (D.Iso (Digraph.disjointCopies (Fin k) exampleK2Plus))) ∨
      (∃ k : ℕ, Nonempty (D.Iso (Digraph.disjointCopies (Fin k) (⊤ : Digraph (Fin 2)))))) := by
  rfl

/-- Complete seven-family extremal characterization for equality in `energy_le_mcclelland_bound`,
augmenting `IsPaperMcClellandFamily` with $n\widetilde{K_1}$ (`Digraph.diagDigraph V`) and
$\frac{n}{4}\widetilde{K_1} \sqcup \frac{n}{4}\overrightarrow{C_3}$. -/
def IsMcClellandExtremal {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  IsPaperMcClellandFamily D ∨ D = Digraph.diagDigraph V ∨
  ∃ k : ℕ, Nonempty (D.Iso ((Digraph.diagDigraph (Fin k)).sum
    (Digraph.disjointCopies (Fin k) Digraph.cycleFinThree)))

theorem isMcClellandExtremal_def {V : Type*} [Fintype V] (D : Digraph V) :
    IsMcClellandExtremal D = (IsPaperMcClellandFamily D ∨ D = Digraph.diagDigraph V ∨
      ∃ k : ℕ, Nonempty (D.Iso ((Digraph.diagDigraph (Fin k)).sum
        (Digraph.disjointCopies (Fin k) Digraph.cycleFinThree)))) := by rfl

end Models

/-! ### 3. Disjoint-Operation Spectra, Sufficiency, and Counterexamples -/

section SufficiencyAndCounterexamples

private lemma adjMatrix_sum {V₁ V₂ : Type*} (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (R : Type*) [Zero R] [One R] : (D₁.sum D₂).adjMatrix R =
      Matrix.fromBlocks (D₁.adjMatrix R) 0 0 (D₂.adjMatrix R) := by
  classical
  ext (u | u) (v | v) <;>
    simp [Digraph.adjMatrix_apply, Digraph.sum_adj_inl_inl, Digraph.sum_adj_inr_inr,
      Digraph.sum_adj_inl_inr, Digraph.sum_adj_inr_inl]

theorem invariants_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    (D₁.sum D₂).loopCount = D₁.loopCount + D₂.loopCount ∧
    nonLoopArcCount (D₁.sum D₂) = nonLoopArcCount D₁ + nonLoopArcCount D₂ ∧
    twoCycleCount (D₁.sum D₂) = twoCycleCount D₁ + twoCycleCount D₂ ∧
    eigenvaluesC (D₁.sum D₂) = eigenvaluesC D₁ + eigenvaluesC D₂ := by
  classical
  have hsl : (D₁.sum D₂).loopCount = D₁.loopCount + D₂.loopCount := Digraph.loopCount_sum D₁ D₂
  have harc : (D₁.sum D₂).arcCount = D₁.arcCount + D₂.arcCount := Digraph.arcCount_sum D₁ D₂
  have hc2 : twoCycleCount (D₁.sum D₂) = twoCycleCount D₁ + twoCycleCount D₂ := by
    have htr := trace_adjMatrix_sq (D₁.sum D₂) ℕ
    have htr1 := trace_adjMatrix_sq D₁ ℕ; have htr2 := trace_adjMatrix_sq D₂ ℕ
    have hsq : ((D₁.sum D₂).adjMatrix ℕ ^ 2).trace =
        (D₁.adjMatrix ℕ ^ 2).trace + (D₂.adjMatrix ℕ ^ 2).trace := by
      rw [adjMatrix_sum, sq, Matrix.fromBlocks_multiply, Matrix.trace, Matrix.trace,
        Matrix.trace, Fintype.sum_sum_type]; simp [sq]
    simp only [Nat.cast_id] at htr htr1 htr2; omega
  refine ⟨hsl, by linarith [nonLoopArcCount_add_loopCount_eq_arcCount (D₁.sum D₂),
    nonLoopArcCount_add_loopCount_eq_arcCount D₁,
    nonLoopArcCount_add_loopCount_eq_arcCount D₂], hc2, ?_⟩
  rw [eigenvaluesC_def, eigenvaluesC_def, eigenvaluesC_def, adjMatrix_sum,
    Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero)]

private lemma iso_disjointCopies_succ {W : Type*} (k : ℕ) (H : Digraph W) :
    Nonempty ((Digraph.disjointCopies (Fin (k + 1)) H).Iso
      (H.sum (Digraph.disjointCopies (Fin k) H))) := by
  refine ⟨⟨{
    toFun := fun ⟨i, w⟩ ↦ Fin.cases (Sum.inl w) (fun j ↦ Sum.inr (j, w)) i
    invFun := Sum.elim (fun w ↦ (0, w)) (fun ⟨j, w⟩ ↦ (j.succ, w))
    left_inv := fun ⟨i, w⟩ ↦ by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    right_inv := fun x ↦ by cases x <;> simp
  }, fun {p q} ↦ ?_⟩⟩
  rcases p with ⟨i₁, w₁⟩; rcases q with ⟨i₂, w₂⟩
  refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂ <;>
    simp [Digraph.disjointCopies_adj, Digraph.sum_adj_inl_inl, Digraph.sum_adj_inr_inr,
      Digraph.sum_adj_inl_inr, Digraph.sum_adj_inr_inl, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj]

theorem invariants_disjointCopies {W : Type*} [Fintype W] (k : ℕ) (H : Digraph W) :
    (Digraph.disjointCopies (Fin k) H).loopCount = k * H.loopCount ∧
    nonLoopArcCount (Digraph.disjointCopies (Fin k) H) = k * nonLoopArcCount H ∧
    twoCycleCount (Digraph.disjointCopies (Fin k) H) = k * twoCycleCount H ∧
    eigenvaluesC (Digraph.disjointCopies (Fin k) H) = k • eigenvaluesC H := by
  induction k with
  | zero =>
    classical
    have hemp : eigenvaluesC (Digraph.disjointCopies (Fin 0) H) = 0 :=
      Multiset.card_eq_zero.mp (by simp)
    exact ⟨by rw [zero_mul, loopCount_eq_card_selfLoopSet]
              exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _),
      by rw [zero_mul, nonLoopArcCount_def, Digraph.arcCount_eq_card_filter]
         exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _),
      by rw [zero_mul, twoCycleCount_def]
         exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _), by simp [hemp]⟩
  | succ k ih =>
    obtain ⟨hsl, hnl, hc2, heig⟩ := ih; have hiso := iso_disjointCopies_succ k H
    obtain ⟨ds1, ds2, ds3, ds4⟩ := invariants_sum H (Digraph.disjointCopies (Fin k) H)
    exact ⟨by rw [iso_loopCount_eq hiso, ds1, hsl]; ring,
      by rw [iso_nonLoopArcCount_eq hiso, ds2, hnl]; ring,
      by rw [iso_twoCycleCount_eq hiso, ds3, hc2]; ring,
      by rw [iso_eigenvaluesC_eq hiso, ds4, heig, succ_nsmul']⟩

theorem energy_disjointCopies {W : Type*} [Fintype W] (k : ℕ) (H : Digraph W) :
    energy (Digraph.disjointCopies (Fin k) H) = (k : ℝ) * energy H := by
  obtain ⟨hsl, -, -, heig⟩ := invariants_disjointCopies k H
  rcases eq_or_ne k 0 with rfl | hk
  · rw [energy_def, heig]; simp
  · rcases isEmpty_or_nonempty W with hW | hW
    · have hemp : eigenvaluesC H = 0 := Multiset.card_eq_zero.mp (by simp [Fintype.card_eq_zero])
      rw [energy_def, energy_def, heig, hemp]; simp
    · rw [energy_def, energy_def, show ((Digraph.disjointCopies (Fin k) H).loopCount : ℝ) /
        (Fintype.card (Fin k × W) : ℝ) = (H.loopCount : ℝ) / (Fintype.card W : ℝ) by
          rw [hsl, Fintype.card_prod, Fintype.card_fin]; push_cast
          exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk),
        heig, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

theorem mcclellandBound_disjointCopies {W : Type*} [Fintype W] (k : ℕ) (H : Digraph W) :
    mcclellandBound (Digraph.disjointCopies (Fin k) H) = (k : ℝ) * mcclellandBound H := by
  obtain ⟨hsl, hnl, hc2, -⟩ := invariants_disjointCopies k H
  rcases eq_or_ne k 0 with rfl | hk
  · rw [mcclellandBound_def]; simp
  · rcases isEmpty_or_nonempty W with hW | hW
    · rw [mcclellandBound_def, mcclellandBound_def]; simp [Fintype.card_eq_zero]
    · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hnW : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
      let R : ℝ := (1 / 2 : ℝ) * (Fintype.card W : ℝ) *
        ((nonLoopArcCount H : ℝ) + (twoCycleCount H : ℝ) + 2 * (H.loopCount : ℝ) -
          2 * (H.loopCount : ℝ) ^ 2 / (Fintype.card W : ℝ))
      rw [mcclellandBound_def, mcclellandBound_def]; change _ = (k : ℝ) * Real.sqrt R
      rw [hsl, hnl, hc2, Fintype.card_prod, Fintype.card_fin]; push_cast
      rw [show (1 / 2 : ℝ) * ((k : ℝ) * (Fintype.card W : ℝ)) *
          ((k : ℝ) * (nonLoopArcCount H : ℝ) + (k : ℝ) * (twoCycleCount H : ℝ) +
            2 * ((k : ℝ) * (H.loopCount : ℝ)) -
            2 * ((k : ℝ) * (H.loopCount : ℝ)) ^ 2 / ((k : ℝ) * (Fintype.card W : ℝ))) =
          (k : ℝ) ^ 2 * R by dsimp [R]; field_simp [hkR.ne', hnW.ne'],
        Real.sqrt_mul (sq_nonneg (k : ℝ)), Real.sqrt_sq hkR.le]

private lemma counts_eq_card_dec {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    D.loopCount = #(Finset.univ.filter fun v : V ↦ D.Adj v v) ∧
    nonLoopArcCount D = #(Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2) ∧
    twoCycleCount D =
      #(Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1) := by
  refine ⟨D.loopCount_eq_card_filter, ?_, twoCycleCount_def D⟩
  classical
  rw [nonLoopArcCount_def, D.loopless.arcCount_eq_card_filter]
  exact congrArg Finset.card (by ext ⟨u, v⟩; simp; tauto)

private lemma adjMatrix_eq_ite_dec {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (R : Type*) [Zero R] [One R] (u v : V) :
    D.adjMatrix R u v = if D.Adj u v then 1 else 0 := by
  classical rw [Digraph.adjMatrix_apply]

private lemma eigenvaluesC_fin_two_of_sum_mul {H : Digraph (Fin 2)} [DecidableRel H.Adj] {α β : ℂ}
    (hsum : α + β = (if H.Adj 0 0 then 1 else 0) + (if H.Adj 1 1 then 1 else 0))
    (hmul : α * β = (if H.Adj 0 0 then 1 else 0) * (if H.Adj 1 1 then 1 else 0) -
      (if H.Adj 0 1 then 1 else 0) * (if H.Adj 1 0 then 1 else 0)) :
    eigenvaluesC H = {α, β} := by
  have hcp : (H.adjMatrix ℂ).charpoly = (({α, β} : Multiset ℂ).map fun a ↦ X - C a).prod := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    simp only [adjMatrix_eq_ite_dec, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    have hs : C α + C β = C (if H.Adj 0 0 then (1 : ℂ) else 0) +
        C (if H.Adj 1 1 then (1 : ℂ) else 0) := by rw [← map_add, ← map_add, hsum]
    have hm : C α * C β = C (if H.Adj 0 0 then (1 : ℂ) else 0) *
        C (if H.Adj 1 1 then (1 : ℂ) else 0) - C (if H.Adj 0 1 then (1 : ℂ) else 0) *
        C (if H.Adj 1 0 then (1 : ℂ) else 0) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_sub, hmul]
    linear_combination X * hs - hm
  rw [eigenvaluesC_def, hcp, Polynomial.roots_multiset_prod_X_sub_C]

private lemma model_counts :
    Digraph.directedCycleTwo.loopCount = 0 ∧ nonLoopArcCount Digraph.directedCycleTwo = 2 ∧
      twoCycleCount Digraph.directedCycleTwo = 2 ∧
    exampleK2Plus.loopCount = 1 ∧ nonLoopArcCount exampleK2Plus = 2 ∧
      twoCycleCount exampleK2Plus = 2 ∧
    (⊤ : Digraph (Fin 2)).loopCount = 2 ∧ nonLoopArcCount (⊤ : Digraph (Fin 2)) = 2 ∧
      twoCycleCount (⊤ : Digraph (Fin 2)) = 2 ∧
    Digraph.cycleFinThree.loopCount = 0 ∧ nonLoopArcCount Digraph.cycleFinThree = 3 ∧
      twoCycleCount Digraph.cycleFinThree = 0 := by
  let decK2p : DecidableRel exampleK2Plus.Adj := fun u v ↦
    decidable_of_iff (u ≠ v ∨ (u = v ∧ u = 0))
      (by simp [exampleK2Plus_def, toDigraphWithLoops_adj, SimpleGraph.top_adj])
  let decK2f : DecidableRel (⊤ : Digraph (Fin 2)).Adj := fun _ _ ↦ isTrue trivial
  let decC3 : DecidableRel Digraph.cycleFinThree.Adj := fun u v ↦
    decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0))
      (Digraph.cycleFinThree_adj u v).symm
  rw [(counts_eq_card_dec Digraph.directedCycleTwo).1,
    (counts_eq_card_dec Digraph.directedCycleTwo).2.1,
    (counts_eq_card_dec Digraph.directedCycleTwo).2.2,
    (counts_eq_card_dec exampleK2Plus).1,
    (counts_eq_card_dec exampleK2Plus).2.1,
    (counts_eq_card_dec exampleK2Plus).2.2,
    (counts_eq_card_dec (⊤ : Digraph (Fin 2))).1,
    (counts_eq_card_dec (⊤ : Digraph (Fin 2))).2.1,
    (counts_eq_card_dec (⊤ : Digraph (Fin 2))).2.2,
    (counts_eq_card_dec Digraph.cycleFinThree).1,
    (counts_eq_card_dec Digraph.cycleFinThree).2.1,
    (counts_eq_card_dec Digraph.cycleFinThree).2.2]; decide

private lemma energy_directedCycleTwo :
    energy Digraph.directedCycleTwo = mcclellandBound Digraph.directedCycleTwo := by
  obtain ⟨h1, h2, h3, -⟩ := model_counts
  rw [energy_def, mcclellandBound_def,
    eigenvaluesC_fin_two_of_sum_mul (H := Digraph.directedCycleTwo) (α := 1) (β := -1)
      (by simp) (by simp),
    h1, h2, h3, Fintype.card_fin]
  norm_num [show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]

private lemma energy_exampleK2Plus_eq_mcclellandBound :
    energy exampleK2Plus = mcclellandBound exampleK2Plus := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := model_counts
  rw [energy_exampleK2Plus, mcclellandBound_def, h1, h2, h3, Fintype.card_fin]; norm_num

private lemma energy_topFinTwo :
    energy (⊤ : Digraph (Fin 2)) = mcclellandBound (⊤ : Digraph (Fin 2)) := by
  let _ : DecidableRel (⊤ : Digraph (Fin 2)).Adj := fun _ _ ↦ isTrue trivial
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, -⟩ := model_counts
  rw [energy_def, mcclellandBound_def, eigenvaluesC_fin_two_of_sum_mul (H := (⊤ : Digraph (Fin 2)))
    (α := 2) (β := 0) (by norm_num) (by norm_num), h1, h2, h3, Fintype.card_fin]
  norm_num [show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]

private lemma eigenvaluesC_cycleFinThree :
    eigenvaluesC Digraph.cycleFinThree =
      {(1 : ℂ), ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -Real.sqrt 3 / 2⟩} := by
  let _ : DecidableRel Digraph.cycleFinThree.Adj := fun u v ↦
    decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0))
      (Digraph.cycleFinThree_adj u v).symm
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩; let ω' : ℂ := ⟨-1 / 2, -Real.sqrt 3 / 2⟩
  have hcp : (Digraph.cycleFinThree.adjMatrix ℂ).charpoly =
      (({(1 : ℂ), ω, ω'} : Multiset ℂ).map fun a ↦ X - C a).prod := by
    have hm : (Digraph.cycleFinThree.adjMatrix ℂ).charmatrix =
        Matrix.of ![![X, -1, 0], ![0, X, -1], ![-1, 0, X]] := by
      ext i j; rw [Matrix.of_apply]; fin_cases i <;> fin_cases j <;>
        (first | rw [Matrix.charmatrix_apply_eq]
               | rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]) <;>
        (rw [adjMatrix_eq_ite_dec]; simp [Digraph.cycleFinThree_adj])
    rw [Matrix.charpoly, hm, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, map_one]
    have hsum : C ω + C ω' = (-1 : ℂ[X]) := by
      rw [← map_add, ← C_1, ← map_neg]; congr 1; apply Complex.ext <;> simp [ω, ω']; ring
    have hmul : C ω * C ω' = (1 : ℂ[X]) := by
      rw [← map_mul, ← C_1]; congr 1; apply Complex.ext <;> simp [ω, ω', Complex.mul_re,
        Complex.mul_im]
      · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · ring
    linear_combination (X - 1) * (X * hsum - hmul)
  rw [eigenvaluesC_def, hcp, Polynomial.roots_multiset_prod_X_sub_C]

private lemma energy_loop_and_cycleFinThree :
    let D := (Digraph.diagDigraph (Fin 1)).sum Digraph.cycleFinThree
    energy D = mcclellandBound D := by
  intro D
  obtain ⟨ds1, ds2, ds3, ds4⟩ := invariants_sum (Digraph.diagDigraph (Fin 1)) Digraph.cycleFinThree
  obtain ⟨-, -, -, -, -, -, -, -, -, hs3, hn3, hc3⟩ := model_counts
  have heig1 : eigenvaluesC (Digraph.diagDigraph (Fin 1)) = {(1 : ℂ)} := by
    classical
    have hmat : (Digraph.diagDigraph (Fin 1)).adjMatrix ℂ =
        Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [Digraph.adjMatrix_apply]
    rw [eigenvaluesC_def, show ((Digraph.diagDigraph (Fin 1)).adjMatrix ℂ).charpoly =
      (({(1 : ℂ)} : Multiset ℂ).map fun a ↦ X - C a).prod by
        rw [hmat, Matrix.charpoly_diagonal]; simp, Polynomial.roots_multiset_prod_X_sub_C]
  rw [energy_def, mcclellandBound_def, ds4, heig1, eigenvaluesC_cycleFinThree,
    show D.loopCount = 1 by rw [ds1, loopCount_diagDigraph, Fintype.card_fin, hs3],
    show nonLoopArcCount D = 3 by rw [ds2, nonLoopArcCount_diagDigraph, hn3],
    show twoCycleCount D = 0 by rw [ds3, twoCycleCount_diagDigraph, hc3],
    (by decide : Fintype.card (Fin 1 ⊕ Fin 3) = 4)]
  norm_num [show Real.sqrt 9 = 3 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]

private lemma iso_diagDigraph_sum_disjointCopies_cycleFinThree (k : ℕ) :
    Nonempty (((Digraph.diagDigraph (Fin k)).sum
        (Digraph.disjointCopies (Fin k) Digraph.cycleFinThree)).Iso
      (Digraph.disjointCopies (Fin k)
        ((Digraph.diagDigraph (Fin 1)).sum Digraph.cycleFinThree))) := by
  refine ⟨⟨{
    toFun := Sum.elim (fun i ↦ (i, Sum.inl 0)) (fun ⟨i, j⟩ ↦ (i, Sum.inr j))
    invFun := fun ⟨i, x⟩ ↦ Sum.elim (fun _ ↦ Sum.inl i) (fun j ↦ Sum.inr (i, j)) x
    left_inv := fun x ↦ by cases x <;> simp
    right_inv := fun ⟨i, x⟩ ↦ by cases x with | inl u => fin_cases u; rfl | inr _ => rfl
  }, fun {x y} ↦ ?_⟩⟩
  cases x <;> cases y <;>
    simp [Digraph.disjointCopies_adj, Digraph.sum_adj_inl_inl, Digraph.sum_adj_inr_inr,
      Digraph.sum_adj_inl_inr, Digraph.sum_adj_inr_inl]

private lemma energy_eq_mcclellandBound_of_loopless_eq_bot_half_loops {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.loopless = ⊥) (h2 : 2 * D.loopCount = Fintype.card V) :
    energy D = mcclellandBound D := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have hB : mcclellandBound D = 0 := by rw [mcclellandBound_def]; simp [Fintype.card_eq_zero]
    linarith [energy_le_mcclelland_bound D, energy_nonneg D]
  · have hnl : nonLoopArcCount D = 0 := by simp [nonLoopArcCount_def, hloop]
    have hc2 : twoCycleCount D = 0 :=
      Nat.eq_zero_of_le_zero (hnl ▸ twoCycleCount_le_nonLoopArcCount D)
    have hdiag : D.adjMatrix ℂ =
        Matrix.diagonal (fun v : V ↦ if D.Adj v v then (1 : ℂ) else 0) := by
      ext u v; by_cases huv : u = v
      · subst huv; simp [Digraph.adjMatrix_apply]
      · have hno : ¬ D.Adj u v := fun h ↦ by
          have : D.loopless.Adj u v := ⟨h, huv⟩; rw [hloop] at this; exact this
        simp [Digraph.adjMatrix_apply, huv, hno]
    have heig : eigenvaluesC D =
        (Finset.univ : Finset V).val.map fun v ↦ if D.Adj v v then (1 : ℂ) else 0 := by
      rw [eigenvaluesC_def, show (D.adjMatrix ℂ).charpoly =
        (((Finset.univ : Finset V).val.map fun v ↦ if D.Adj v v then (1 : ℂ) else 0).map
          fun a ↦ X - C a).prod by
        rw [hdiag, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl,
        Polynomial.roots_multiset_prod_X_sub_C]
    have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have h2R : 2 * (D.loopCount : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h2
    have hE : energy D = (Fintype.card V : ℝ) / 2 := by
      rw [energy_def, heig, show (D.loopCount : ℝ) / (Fintype.card V : ℝ) = 1 / 2 by
          rw [div_eq_iff hn.ne']; linarith, Multiset.map_map,
        Multiset.map_congr rfl (fun v _ ↦ show ((fun z : ℂ ↦ |z.re - 1 / 2|) ∘
          fun v : V ↦ if D.Adj v v then (1 : ℂ) else 0) v = (1 / 2 : ℝ) by
            by_cases hv : D.Adj v v; · simp [hv]; norm_num
            · simp [hv])]
      simp [Finset.card_univ]; ring
    have hB : mcclellandBound D = (Fintype.card V : ℝ) / 2 := by
      rw [mcclellandBound_def, hnl, hc2, show (1 / 2 : ℝ) * (Fintype.card V : ℝ) *
          ((0 : ℕ) + (0 : ℕ) + 2 * (D.loopCount : ℝ) -
            2 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ)) =
          ((Fintype.card V : ℝ) / 2) ^ 2 by push_cast; field_simp [hn.ne']; nlinarith,
        Real.sqrt_sq (by positivity)]
    exact hE.trans hB.symm

/-- **Sufficiency for McClelland equality**: every digraph satisfying `IsMcClellandExtremal D`
attains `energy D = mcclellandBound D`. -/
theorem energy_eq_mcclellandBound_of_isMcClellandExtremal {V : Type*} [Fintype V]
    {D : Digraph V} (h : IsMcClellandExtremal D) : energy D = mcclellandBound D := by
  rcases h with (rfl | ⟨k, hiso⟩ | ⟨hloop, h2⟩ | ⟨k, hiso⟩ | ⟨k, hiso⟩) | rfl | ⟨k, hiso⟩
  · have hB : mcclellandBound (⊥ : Digraph V) = 0 := by rw [mcclellandBound_def]; simp
    linarith [energy_le_mcclelland_bound (⊥ : Digraph V), energy_nonneg (⊥ : Digraph V)]
  · rw [iso_energy_eq hiso, iso_mcclellandBound_eq hiso, energy_disjointCopies,
      mcclellandBound_disjointCopies, energy_directedCycleTwo]
  · exact energy_eq_mcclellandBound_of_loopless_eq_bot_half_loops hloop h2
  · rw [iso_energy_eq hiso, iso_mcclellandBound_eq hiso, energy_disjointCopies,
      mcclellandBound_disjointCopies, energy_exampleK2Plus_eq_mcclellandBound]
  · rw [iso_energy_eq hiso, iso_mcclellandBound_eq hiso, energy_disjointCopies,
      mcclellandBound_disjointCopies, energy_topFinTwo]
  · have hB : mcclellandBound (Digraph.diagDigraph V) = 0 := by
      rw [mcclellandBound_def, nonLoopArcCount_diagDigraph, twoCycleCount_diagDigraph,
        loopCount_diagDigraph]
      rcases isEmpty_or_nonempty V with hV | hV
      · simp [Fintype.card_eq_zero]
      · have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        rw [show (0 : ℕ) + (0 : ℕ) + 2 * (Fintype.card V : ℝ) -
            2 * (Fintype.card V : ℝ) ^ 2 / (Fintype.card V : ℝ) = 0 by
          push_cast; field_simp [hn.ne']; ring, mul_zero, Real.sqrt_zero]
    linarith [energy_le_mcclelland_bound (Digraph.diagDigraph V),
      energy_nonneg (Digraph.diagDigraph V)]
  · obtain ⟨φ⟩ := hiso; obtain ⟨ψ⟩ := iso_diagDigraph_sum_disjointCopies_cycleFinThree k
    have hiso' : Nonempty (D.Iso (Digraph.disjointCopies (Fin k)
      ((Digraph.diagDigraph (Fin 1)).sum Digraph.cycleFinThree))) := ⟨φ.trans ψ⟩
    rw [iso_energy_eq hiso', iso_mcclellandBound_eq hiso', energy_disjointCopies,
      mcclellandBound_disjointCopies, energy_loop_and_cycleFinThree]

private lemma nonLoopArcCount_of_isPaperMcClellandFamily {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsPaperMcClellandFamily D) :
    (nonLoopArcCount D = 0 ∧ (D.loopCount = 0 ∨ 2 * D.loopCount = Fintype.card V)) ∨
    nonLoopArcCount D = Fintype.card V := by
  obtain ⟨-, hm2, -, -, hm2p, -, -, hm2f, -⟩ := model_counts
  have hcp {H : Digraph (Fin 2)} (hH : nonLoopArcCount H = 2) {k : ℕ}
      (hiso : Nonempty (D.Iso (Digraph.disjointCopies (Fin k) H))) :
      nonLoopArcCount D = Fintype.card V := by
    have hc := iso_card_eq hiso; simp only [Fintype.card_fin, Fintype.card_prod] at hc
    have hm := iso_nonLoopArcCount_eq hiso
    rw [(invariants_disjointCopies k H).2.1, hH] at hm; omega
  rcases h with rfl | ⟨k, hi⟩ | ⟨hloop, h2⟩ | ⟨k, hi⟩ | ⟨k, hi⟩
  · exact Or.inl ⟨nonLoopArcCount_bot, Or.inl Digraph.loopCount_bot⟩
  · exact Or.inr (hcp hm2 hi)
  · exact Or.inl ⟨by simp [nonLoopArcCount_def, hloop], Or.inr h2⟩
  · exact Or.inr (hcp hm2p hi)
  · exact Or.inr (hcp hm2f hi)

/-- **Counterexample 1 ($2\widetilde{K_1}$)**: two isolated self-loop vertices on `Fin 2` achieve
`energy D = mcclellandBound D = 0` at even order `n = 2`, outside `IsPaperMcClellandFamily`. -/
theorem counterexample_mcclelland_full_isolated :
    let D := Digraph.diagDigraph (Fin 2)
    energy D = mcclellandBound D ∧ ¬ IsPaperMcClellandFamily D := by
  dsimp only; set D := Digraph.diagDigraph (Fin 2)
  refine ⟨energy_eq_mcclellandBound_of_isMcClellandExtremal (Or.inr (Or.inl rfl)), fun h ↦ ?_⟩
  have h1 := nonLoopArcCount_of_isPaperMcClellandFamily h
  simp only [D, nonLoopArcCount_diagDigraph, loopCount_diagDigraph, Fintype.card_fin] at h1
  omega

/-- **Counterexample 2 ($\widetilde{K_1} \sqcup \overrightarrow{C_3}$)**: one looped vertex plus a
directed 3-cycle has order `4`, non-real eigenvalues, and `energy D = mcclellandBound D = 3`,
outside `IsPaperMcClellandFamily`. -/
theorem counterexample_mcclelland_loop_and_three_cycle :
    let D := (Digraph.diagDigraph (Fin 1)).sum Digraph.cycleFinThree
    energy D = mcclellandBound D ∧ ¬ IsPaperMcClellandFamily D ∧
      ∃ z ∈ eigenvaluesC D, z.im ≠ 0 := by
  dsimp only; set D := (Digraph.diagDigraph (Fin 1)).sum Digraph.cycleFinThree
  refine ⟨energy_loop_and_cycleFinThree, fun h ↦ ?_, ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, ?_, ?_⟩⟩
  · have hnl : nonLoopArcCount D = 3 := by
      rw [(invariants_sum (Digraph.diagDigraph (Fin 1)) Digraph.cycleFinThree).2.1,
        nonLoopArcCount_diagDigraph, model_counts.2.2.2.2.2.2.2.2.2.2.1]
    have h1 := nonLoopArcCount_of_isPaperMcClellandFamily h
    rw [hnl, (by decide : Fintype.card (Fin 1 ⊕ Fin 3) = 4)] at h1; omega
  · rw [(invariants_sum (Digraph.diagDigraph (Fin 1)) Digraph.cycleFinThree).2.2.2,
      eigenvaluesC_cycleFinThree]
    exact Multiset.mem_add.mpr (Or.inr (by simp))
  · simp only [ne_eq]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

end SufficiencyAndCounterexamples

end Papers.arxiv_2508_07004
