module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixtus Dakurah, "Topologically Invariant
   Permutation Test", arXiv:2511.06153 (v2), https://arxiv.org/abs/2511.06153v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06153.Defs
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Diagram
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceBarcode
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Monotone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sorted Barcodes, 2-Wasserstein Optimal Transport, and Persistence Diagram Bridges

This module formalizes the persistence barcode geometry, optimal transport characterizations, and
metric properties for Section 2.4 (`draft.article.tex:166-171, 274-285`, Equations `(15)`–`(17)`)
of Sixtus Dakurah, *Topologically Invariant Permutation Test* (`arXiv:2511.06153v2`):

1. **Dimension Identity & Canonical Sorting**: `birthBarcodeDim p + deathBarcodeDim p = p(p - 1)/2`
   for `1 ≤ p`, and canonical sorting `sortBarcode : (Fin m → ℝ) → SortedBarcode m` via
   `Tuple.sort`.
2. **Rearrangement Optimality & 2-Wasserstein Metric**: Monotone pairing optimality
   `wassersteinSq_le_perm`, unsorted transport optimality `wassersteinSq_sortBarcode_le_perm` and
   attainment `exists_perm_sum_sq_eq_wassersteinSq`, and full metric axioms on `SortedBarcode m`.
3. **Kantorovich Transport Matrix Bridge**: Identification of `(1 / m) * wassersteinSq b₁ b₂` with
   the minimal `TauCeti.TransportMatrix` cost between uniform marginals on `Fin m` via
   `TauCeti.TransportMatrix.IsMonotone.forall_cost_le`.
4. **Persistence Interval & Diagram Bridges**: Embedding of 0D birth barcodes into
   `AlgebraicTopology.PersistenceInterval.ici` rays and 0D/1D barcodes into truncated
   `AlgebraicTopology.PersistenceDiagram`s (`birthDiagram`, `deathDiagram`), proving exact
   equality with `AlgebraicTopology.wassersteinDist 2` for large truncation cutoffs.
5. **Pairwise Topological Loss**: Metric and transport properties of `topologicalLoss` on
   `NetworkBarcode q₀ q₁`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2511_06153
open PaperLib
open scoped BigOperators ENNReal

/-! ### 1. Dimension Identity and Canonical Sorting of Barcodes -/

/-- For `p ≥ 1`, the 0D birth barcode length `p - 1` and 1D death barcode length
`(p - 1)(p - 2) / 2` sum to the total edge count `p(p - 1) / 2` of the complete graph `K_p`. -/
theorem birthBarcodeDim_add_deathBarcodeDim {p : ℕ} (hp : 1 ≤ p) :
    birthBarcodeDim p + deathBarcodeDim p = p * (p - 1) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  simp only [birthBarcodeDim_apply, deathBarcodeDim_apply, Nat.add_sub_cancel_left]
  cases k with
  | zero => simp
  | succ m =>
    have hsub : 1 + (m + 1) - 2 = m := by omega
    have hmul : (1 + (m + 1)) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [hsub, hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_comm]

/-- Canonical non-decreasing sorting of an unsorted finite barcode `x : Fin m → ℝ`. -/
def sortBarcode {m : ℕ} (x : Fin m → ℝ) : SortedBarcode m :=
  ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩

theorem sortBarcode_def {m : ℕ} (x : Fin m → ℝ) :
    sortBarcode x = ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩ := by delta sortBarcode; rfl

@[simp, grind =]
theorem sortBarcode_apply {m : ℕ} (x : Fin m → ℝ) (k : Fin m) :
    sortBarcode x k = x (Tuple.sort x k) := by delta sortBarcode; rfl

/-- Sorting an already monotone sequence `x : Fin m → ℝ` returns `⟨x, hx⟩`. -/
theorem sortBarcode_of_monotone {m : ℕ} {x : Fin m → ℝ} (hx : Monotone x) :
    sortBarcode x = ⟨x, hx⟩ := by ext k; simp [Tuple.sort_eq_refl_iff_monotone.mpr hx]

/-- Sorting preserves the multiset of filtration values of a finite barcode. -/
theorem multiset_ofFn_sortBarcode {m : ℕ} (x : Fin m → ℝ) :
    Multiset.ofList (List.ofFn (sortBarcode x)) = Multiset.ofList (List.ofFn x) := by
  rw [← Fin.univ_val_map, ← Fin.univ_val_map]
  have hfn : (⇑(sortBarcode x)) = x ∘ Tuple.sort x := by ext k; simp
  rw [hfn, ← Multiset.map_map]
  exact congrArg (Multiset.map x) (congrArg Finset.val (Finset.map_univ_equiv (Tuple.sort x)))

/-! ### 2. Rearrangement Optimality and 2-Wasserstein Metric on Barcodes -/

/-- Rearrangement inequality on `Fin m`: monotone sequences maximize `∑ k, f k * g (π k)`. -/
private theorem monotone_sum_mul_perm_le :
    ∀ {m : ℕ} {f g : Fin m → ℝ}, Monotone f → Monotone g → ∀ π : Equiv.Perm (Fin m),
      ∑ k : Fin m, f k * g (π k) ≤ ∑ k : Fin m, f k * g k
  | 0, _, _, _, _, _ => by simp
  | m + 1, f, g, hf, hg, π => by
    let last : Fin (m + 1) := Fin.last m
    have h_fixed : ∀ σ : Equiv.Perm (Fin (m + 1)), σ last = last →
        ∑ k : Fin (m + 1), f k * g (σ k) ≤ ∑ k : Fin (m + 1), f k * g k := by
      intro σ hσ
      have h_ne_to : ∀ i : Fin m, σ i.castSucc ≠ last := fun i h ↦
        Fin.castSucc_ne_last i (σ.injective (h.trans hσ.symm))
      have h_ne_inv : ∀ i : Fin m, σ.symm i.castSucc ≠ last := fun i h ↦
        Fin.castSucc_ne_last i
          (((σ.apply_symm_apply i.castSucc).symm.trans (congrArg σ h)).trans hσ)
      let σ' : Equiv.Perm (Fin m) :=
        { toFun := fun i ↦ (σ i.castSucc).castPred (h_ne_to i)
          invFun := fun i ↦ (σ.symm i.castSucc).castPred (h_ne_inv i)
          left_inv := fun i ↦ by
            apply Fin.castSucc_injective
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Equiv.symm_apply_apply]
          right_inv := fun i ↦ by
            apply Fin.castSucc_injective
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Equiv.apply_symm_apply] }
      have hσ'_cast : ∀ i : Fin m, (σ' i).castSucc = σ i.castSucc := fun i ↦
        Fin.castSucc_castPred (σ i.castSucc) (h_ne_to i)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp only [← hσ'_cast]
      exact add_le_add
        (monotone_sum_mul_perm_le (fun _ _ h ↦ hf (Fin.castSucc_le_castSucc_iff.mpr h))
          (fun _ _ h ↦ hg (Fin.castSucc_le_castSucc_iff.mpr h)) σ')
        (le_of_eq (congrArg (fun x ↦ f last * g x) hσ))
    by_cases hlast : π last = last
    · exact h_fixed π hlast
    · let i₀ : Fin (m + 1) := π.symm last
      have hi₀_ne : i₀ ≠ last := fun h ↦
        hlast ((congrArg π h.symm).trans (π.apply_symm_apply last))
      let π' : Equiv.Perm (Fin (m + 1)) := π * Equiv.swap i₀ last
      have hπ'_last : π' last = last := by simp [π', i₀]
      have hπ'_i₀ : π' i₀ = π last := by simp [π']
      have hπ'_other : ∀ k : Fin (m + 1), k ≠ i₀ → k ≠ last → π' k = π k := fun k h1 h2 ↦ by
        simp [π', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have h_step : ∑ k : Fin (m + 1), f k * g (π k) ≤ ∑ k : Fin (m + 1), f k * g (π' k) := by
        have h_eq : (∑ k : Fin (m + 1), f k * g (π' k)) - (∑ k : Fin (m + 1), f k * g (π k)) =
            (f last - f i₀) * (g last - g (π last)) := by
          rw [← Finset.sum_sub_distrib]
          have h_split : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
              f k * g (π' k) - f k * g (π k) =
                (if k = i₀ then (f i₀ * g (π last) - f i₀ * g last) else 0) +
                (if k = last then (f last * g last - f last * g (π last)) else 0) := by
            intro k _
            by_cases hki : k = i₀
            · subst hki; simp [hπ'_i₀, i₀, hi₀_ne]
            · by_cases hkl : k = last
              · subst hkl; simp [hπ'_last, Ne.symm hi₀_ne]
              · simp [hπ'_other k hki hkl, hki, hkl]
          rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        have h_prod : 0 ≤ (f last - f i₀) * (g last - g (π last)) :=
          mul_nonneg (sub_nonneg.mpr (hf (Fin.le_last i₀)))
            (sub_nonneg.mpr (hg (Fin.le_last (π last))))
        linarith
      exact h_step.trans (h_fixed π' hπ'_last)

/-- Monotone transport optimality (`draft.article.tex:278-285`, Eq. `(16)`–`(17)`): for sorted
barcodes `b₁ b₂ : SortedBarcode m`, the identity pairing minimizes `∑ k, (b₁ k - b₂ (π k))^2`
over all permutations `π : Equiv.Perm (Fin m)`. -/
theorem wassersteinSq_le_perm {m : ℕ} (b₁ b₂ : SortedBarcode m) (π : Equiv.Perm (Fin m)) :
    wassersteinSq b₁ b₂ ≤ ∑ k : Fin m, (b₁ k - b₂ (π k)) ^ 2 := by
  have h_rearr : ∑ k : Fin m, b₁ k * b₂ (π k) ≤ ∑ k : Fin m, b₁ k * b₂ k :=
    monotone_sum_mul_perm_le b₁.monotone b₂.monotone π
  have h_sq_perm : ∑ k : Fin m, b₂ (π k) ^ 2 = ∑ k : Fin m, b₂ k ^ 2 :=
    Equiv.sum_comp π (fun k ↦ b₂ k ^ 2)
  have h_diff : (∑ k : Fin m, (b₁ k - b₂ (π k)) ^ 2) - wassersteinSq b₁ b₂ =
      2 * ((∑ k : Fin m, b₁ k * b₂ k) - (∑ k : Fin m, b₁ k * b₂ (π k))) := by
    simp only [wassersteinSq_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, mul_assoc]
    linarith
  linarith

/-- Unsorted optimal transport lower bound: for any unsorted barcodes `x y : Fin m → ℝ` and any
permutation `π : Equiv.Perm (Fin m)`, `wassersteinSq (sortBarcode x) (sortBarcode y)` is at most
`∑ k, (x k - y (π k))^2`. -/
theorem wassersteinSq_sortBarcode_le_perm {m : ℕ} (x y : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    wassersteinSq (sortBarcode x) (sortBarcode y) ≤ ∑ k : Fin m, (x k - y (π k)) ^ 2 := by
  let σx := Tuple.sort x
  let σy := Tuple.sort y
  have hrew : ∑ k : Fin m, (x k - y (π k)) ^ 2 =
      ∑ k : Fin m, (sortBarcode x k - sortBarcode y ((σy⁻¹ * π * σx) k)) ^ 2 := by
    rw [← Equiv.sum_comp σx (fun k ↦ (x k - y (π k)) ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [σx, σy]
  rw [hrew]
  exact wassersteinSq_le_perm (sortBarcode x) (sortBarcode y) (σy⁻¹ * π * σx)

/-- Attainment of `wassersteinSq (sortBarcode x) (sortBarcode y)` at
`π = Tuple.sort y * (Tuple.sort x)⁻¹`. -/
theorem exists_perm_sum_sq_eq_wassersteinSq {m : ℕ} (x y : Fin m → ℝ) :
    ∃ π : Equiv.Perm (Fin m),
      ∑ k : Fin m, (x k - y (π k)) ^ 2 = wassersteinSq (sortBarcode x) (sortBarcode y) := by
  refine ⟨Tuple.sort y * (Tuple.sort x)⁻¹, ?_⟩
  rw [← Equiv.sum_comp (Tuple.sort x)
    (fun k ↦ (x k - y ((Tuple.sort y * (Tuple.sort x)⁻¹) k)) ^ 2), wassersteinSq_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

theorem wassersteinSq_nonneg {m : ℕ} (b₁ b₂ : SortedBarcode m) : 0 ≤ wassersteinSq b₁ b₂ := by
  rw [wassersteinSq_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem wassersteinSq_self {m : ℕ} (b : SortedBarcode m) : wassersteinSq b b = 0 := by
  simp [wassersteinSq_apply]
theorem wassersteinSq_comm {m : ℕ} (b₁ b₂ : SortedBarcode m) :
    wassersteinSq b₁ b₂ = wassersteinSq b₂ b₁ := by
  simp only [wassersteinSq_apply]; exact Finset.sum_congr rfl fun _ _ ↦ sub_sq_comm _ _
theorem wassersteinSq_eq_zero_iff {m : ℕ} (b₁ b₂ : SortedBarcode m) :
    wassersteinSq b₁ b₂ = 0 ↔ b₁ = b₂ := by
  rw [wassersteinSq_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ by ext k; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k))),
    by rintro rfl k _; simp⟩
theorem wassersteinDist_nonneg {m : ℕ} (b₁ b₂ : SortedBarcode m) : 0 ≤ wassersteinDist b₁ b₂ := by
  rw [wassersteinDist_apply]; exact Real.sqrt_nonneg _
theorem wassersteinDist_self {m : ℕ} (b : SortedBarcode m) : wassersteinDist b b = 0 := by
  simp [wassersteinDist_apply]
theorem wassersteinDist_comm {m : ℕ} (b₁ b₂ : SortedBarcode m) :
    wassersteinDist b₁ b₂ = wassersteinDist b₂ b₁ := by
  rw [wassersteinDist_apply, wassersteinSq_comm, ← wassersteinDist_apply]
theorem wassersteinDist_eq_zero_iff {m : ℕ} (b₁ b₂ : SortedBarcode m) :
    wassersteinDist b₁ b₂ = 0 ↔ b₁ = b₂ := by
  rw [wassersteinDist_apply, Real.sqrt_eq_zero (wassersteinSq_nonneg b₁ b₂),
    wassersteinSq_eq_zero_iff]
private def barcodeToEuclidean {m : ℕ} (b : SortedBarcode m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 b.toFun
private theorem dist_barcodeToEuclidean {m : ℕ} (b₁ b₂ : SortedBarcode m) :
    dist (barcodeToEuclidean b₁) (barcodeToEuclidean b₂) = wassersteinDist b₁ b₂ := by
  rw [EuclideanSpace.dist_eq, wassersteinDist_apply, wassersteinSq_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Real.dist_eq, sq_abs]; rfl

/-- Triangle inequality for the 2-Wasserstein distance on sorted barcodes. -/
theorem wassersteinDist_triangle {m : ℕ} (b₁ b₂ b₃ : SortedBarcode m) :
    wassersteinDist b₁ b₃ ≤ wassersteinDist b₁ b₂ + wassersteinDist b₂ b₃ := by
  rw [← dist_barcodeToEuclidean b₁ b₃, ← dist_barcodeToEuclidean b₁ b₂,
    ← dist_barcodeToEuclidean b₂ b₃]
  exact dist_triangle _ _ _

/-! ### 3. Kantorovich Optimal Transport Matrix Bridge (`TauCeti.TransportMatrix`) -/

/-- Uniform probability mass function on `Fin m` (`m ≥ 1`). -/
def uniformFinPMF (m : ℕ) [NeZero m] : PMF (Fin m) :=
  PMF.ofFintype (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹) <| by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)]

theorem uniformFinPMF_def (m : ℕ) [NeZero m] :
    uniformFinPMF m = PMF.ofFintype (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹) (by
      simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m))
        (ENNReal.natCast_ne_top m)]) := by delta uniformFinPMF; rfl

@[simp, grind =]
theorem uniformFinPMF_apply (m : ℕ) [NeZero m] (i : Fin m) :
    uniformFinPMF m i = (m : ℝ≥0∞)⁻¹ := by delta uniformFinPMF; rfl

/-- Diagonal transport matrix `(1 / m) * I_m` coupling `uniformFinPMF m` with itself. -/
def identityTransportMatrix (m : ℕ) [NeZero m] :
    TauCeti.TransportMatrix (uniformFinPMF m) (uniformFinPMF m) where
  matrix := fun i j ↦ if i = j then (m : ℝ≥0∞)⁻¹ else 0
  row_sum i := by simp
  col_sum j := by simp

theorem identityTransportMatrix_def (m : ℕ) [NeZero m] :
    (identityTransportMatrix m).matrix =
      fun i j ↦ if i = j then (m : ℝ≥0∞)⁻¹ else 0 := by delta identityTransportMatrix; rfl

@[simp, grind =]
theorem identityTransportMatrix_apply (m : ℕ) [NeZero m] (i j : Fin m) :
    identityTransportMatrix m i j = if i = j then (m : ℝ≥0∞)⁻¹ else 0 := by
  rw [identityTransportMatrix_def]

/-- The diagonal transport plan `identityTransportMatrix m` is monotone in the sense of
`TauCeti.TransportMatrix.IsMonotone`. -/
theorem identityTransportMatrix_isMonotone (m : ℕ) [NeZero m] :
    (identityTransportMatrix m).IsMonotone := by
  rw [TauCeti.TransportMatrix.isMonotone_iff]
  intro i₁ i₂ j₁ j₂ hi h₁ h₂
  have hij₁ : i₁ = j₁ := by by_contra h; simp [h] at h₁
  have hij₂ : i₂ = j₂ := by by_contra h; simp [h] at h₂
  exact (hij₁ ▸ hij₂ ▸ hi).le

/-- The quadratic transport cost of `identityTransportMatrix m` equals `(1 / m) * wassersteinSq`. -/
theorem identityTransportMatrix_cost_sq {m : ℕ} [NeZero m] (b₁ b₂ : SortedBarcode m) :
    (identityTransportMatrix m).cost (fun p : Fin m × Fin m ↦ (b₁ p.1 - b₂ p.2) ^ 2) =
      (1 / (m : ℝ)) * wassersteinSq b₁ b₂ := by
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type, wassersteinSq_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ j : Fin m, (b₁ i - b₂ j) ^ 2 *
      (identityTransportMatrix m).toRealFun (i, j) = (b₁ i - b₂ i) ^ 2 * (1 / (m : ℝ)) := by
    rw [Finset.sum_eq_single i]
    · simp [TauCeti.TransportMatrix.toRealFun_apply]
    · intro j _ hji; simp [TauCeti.TransportMatrix.toRealFun_apply, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hrow, mul_comm]

/-- Kantorovich optimal transport optimality: `(1 / m) * wassersteinSq b₁ b₂` is a lower bound for
the quadratic transport cost of every doubly-stochastic transport plan `B`. -/
theorem wassersteinSq_div_le_transportMatrix_cost {m : ℕ} [NeZero m] (b₁ b₂ : SortedBarcode m)
    (B : TauCeti.TransportMatrix (uniformFinPMF m) (uniformFinPMF m)) :
    (1 / (m : ℝ)) * wassersteinSq b₁ b₂ ≤
      B.cost (fun p : Fin m × Fin m ↦ (b₁ p.1 - b₂ p.2) ^ 2) := by
  rw [← identityTransportMatrix_cost_sq]
  refine (identityTransportMatrix_isMonotone m).forall_cost_le
    (fun p : Fin m × Fin m ↦ (b₁ p.1 - b₂ p.2) ^ 2) ?_ B
  intro i₁ i₂ j₁ j₂ hi hj
  have hb₁ : 0 ≤ b₁ i₂ - b₁ i₁ := sub_nonneg.mpr (b₁.monotone hi.le)
  have hb₂ : 0 ≤ b₂ j₂ - b₂ j₁ := sub_nonneg.mpr (b₂.monotone hj.le)
  have hprod : 0 ≤ 2 * (b₁ i₂ - b₁ i₁) * (b₂ j₂ - b₂ j₁) := by positivity
  linarith

/-! ### 4. Persistence Interval and Diagram Bridges (`AlgebraicTopology`) -/

/-- Family of infinite persistence rays `[b_k, ∞)` induced by a sorted 0D birth barcode
(`draft.article.tex:167`). -/
def birthIntervals {q₀ : ℕ} (b : SortedBarcode q₀) : Fin q₀ →
    AlgebraicTopology.PersistenceInterval :=
  fun k ↦ AlgebraicTopology.PersistenceInterval.ici (b k)

theorem birthIntervals_def {q₀ : ℕ} (b : SortedBarcode q₀) :
    birthIntervals b = fun k ↦ AlgebraicTopology.PersistenceInterval.ici (b k) := by
  delta birthIntervals; rfl

@[simp, grind =]
theorem birthIntervals_apply {q₀ : ℕ} (b : SortedBarcode q₀) (k : Fin q₀) :
    birthIntervals b k = AlgebraicTopology.PersistenceInterval.ici (b k) := by
  delta birthIntervals; rfl

/-- Finite planar persistence diagram `{(b_k, C)}` obtained by truncating infinite 0D birth rays at
cutoff `C > b_k`. -/
def birthDiagram {q₀ : ℕ} (b : SortedBarcode q₀) (C : ℝ) (hC : ∀ k, b k < C) :
    AlgebraicTopology.PersistenceDiagram :=
  AlgebraicTopology.PersistenceDiagram.ofFamily (fun k ↦ (b k, C)) hC

theorem birthDiagram_def {q₀ : ℕ} (b : SortedBarcode q₀) (C : ℝ) (hC : ∀ k, b k < C) :
    birthDiagram b C hC = AlgebraicTopology.PersistenceDiagram.ofFamily (fun k ↦ (b k, C)) hC := by
  delta birthDiagram; rfl

/-- Finite planar persistence diagram `{(B, d_k)}` obtained by anchoring 1D death values at lower
cutoff `B < d_k`. -/
def deathDiagram {q₁ : ℕ} (d : SortedBarcode q₁) (B : ℝ) (hB : ∀ k, B < d k) :
    AlgebraicTopology.PersistenceDiagram :=
  AlgebraicTopology.PersistenceDiagram.ofFamily (fun k ↦ (B, d k)) hB

theorem deathDiagram_def {q₁ : ℕ} (d : SortedBarcode q₁) (B : ℝ) (hB : ∀ k, B < d k) :
    deathDiagram d B hB = AlgebraicTopology.PersistenceDiagram.ofFamily (fun k ↦ (B, d k)) hB := by
  delta deathDiagram; rfl

private def extendPEquivAux {α β : Type*} (m : α ≃. β)
    (eU : {i : α // m i = none} ≃ {j : β // m.symm j = none}) (i : α) : β :=
  if h : m i = none then (eU ⟨i, h⟩).1 else Option.get (m i) (Option.ne_none_iff_isSome.mp h)

private theorem extendPEquivAux_left_inv {α β : Type*} (m : α ≃. β)
    (eU : {i : α // m i = none} ≃ {j : β // m.symm j = none}) (i : α) :
    extendPEquivAux m.symm eU.symm (extendPEquivAux m eU i) = i := by
  dsimp only [extendPEquivAux]
  by_cases h : m i = none
  · rw [dite_eq_left h, dite_eq_left (eU ⟨i, h⟩).2]
    exact congrArg Subtype.val (eU.symm_apply_apply ⟨i, h⟩)
  · rw [dite_eq_right h]
    have hmj : m.symm (Option.get (m i) (Option.ne_none_iff_isSome.mp h)) = some i :=
      (m.eq_some_iff).mpr (Option.some_get _).symm
    rw [dite_eq_right (by simp [hmj])]
    exact Option.some.inj ((Option.some_get _).trans hmj)

/-- Extend a partial equivalence `m : α ≃. β` between finite types of equal cardinality to a full
equivalence `α ≃ β` agreeing with `m` wherever `m` is defined. -/
private def extendPEquiv {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (m : α ≃. β) : α ≃ β := by
  classical
  let eM : {i : α // ¬m i = none} ≃ {j : β // ¬m.symm j = none} :=
    { toFun := fun i ↦ ⟨Option.get (m i.1) (Option.ne_none_iff_isSome.mp i.2), by
        have hmi : m i.1 = some (Option.get (m i.1) (Option.ne_none_iff_isSome.mp i.2)) :=
          (Option.some_get _).symm
        rw [(m.eq_some_iff).mpr hmi]; simp⟩
      invFun := fun j ↦ ⟨Option.get (m.symm j.1) (Option.ne_none_iff_isSome.mp j.2), by
        have hmj : m.symm j.1 =
            some (Option.get (m.symm j.1) (Option.ne_none_iff_isSome.mp j.2)) :=
          (Option.some_get _).symm
        rw [(m.eq_some_iff).mp hmj]; simp⟩
      left_inv := fun i ↦ Subtype.ext <| Option.some.inj
        ((Option.some_get _).trans ((m.eq_some_iff).mpr (Option.some_get _).symm))
      right_inv := fun j ↦ Subtype.ext <| Option.some.inj
        ((Option.some_get _).trans ((m.eq_some_iff).mp (Option.some_get _).symm)) }
  have h1 := Fintype.card_subtype_compl (fun i : α ↦ m i = none)
  have h2 := Fintype.card_subtype_compl (fun j : β ↦ m.symm j = none)
  have h1' := Fintype.card_subtype_le (fun i : α ↦ m i = none)
  have h2' := Fintype.card_subtype_le (fun j : β ↦ m.symm j = none)
  have hM := Fintype.card_congr eM
  let eU : {i : α // m i = none} ≃ {j : β // m.symm j = none} :=
    Fintype.equivOfCardEq (by omega)
  exact
    { toFun := extendPEquivAux m eU
      invFun := extendPEquivAux m.symm eU.symm
      left_inv := extendPEquivAux_left_inv m eU
      right_inv := extendPEquivAux_left_inv m.symm eU.symm }

private theorem extendPEquiv_of_some {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (m : α ≃. β) {i : α} {j : β} (h : m i = some j) :
    extendPEquiv hcard m i = j := by
  change extendPEquivAux m _ i = j
  dsimp only [extendPEquivAux]
  rw [dite_eq_right (by simp [h])]
  exact Option.some.inj ((Option.some_get _).trans h)

private theorem extendPEquiv_symm_of_none {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (m : α ≃. β) {i : α} (h : m i = none) :
    m.symm (extendPEquiv hcard m i) = none := by
  change m.symm (extendPEquivAux m _ i) = none
  dsimp only [extendPEquivAux]
  rw [dite_eq_left h]
  exact ((Fintype.equivOfCardEq _ :
    {i : α // m i = none} ≃ {j : β // m.symm j = none}) ⟨i, h⟩).2

private theorem dist_diagonalProj_eq_half_sub {a b : ℝ} (hab : a < b) :
    dist (a, b) (AlgebraicTopology.diagonalProj (a, b)) = (b - a) / 2 := by
  have h2 := AlgebraicTopology.planarDiagL1Dist_eq_two_mul_dist_diagonalProj (a, b)
  rw [AlgebraicTopology.planarDiagL1Dist_def, abs_of_pos (sub_pos.mpr hab)] at h2; linarith

/-- Shared reduction equating `AlgebraicTopology.wassersteinDist 2 D₁ D₂ ^ 2` with
`wassersteinSq b₁ b₂` for diagrams `D₁, D₂` of cardinality `m` whose points project to `b₁, b₂`
with horizontal/vertical Euclidean distances and diagonal projections bounded by `b₁, b₂`
differences. -/
private theorem wassersteinDist_two_sq_eq_of_isometry {m : ℕ} (b₁ b₂ : SortedBarcode m)
    (D₁ D₂ : AlgebraicTopology.PersistenceDiagram)
    (e₁ : Fin m ≃ Fin D₁.card) (e₂ : Fin m ≃ Fin D₂.card)
    (hdist : ∀ k l : Fin m, dist (D₁.toFamily (e₁ k)) (D₂.toFamily (e₂ l)) = |b₁ k - b₂ l|)
    (hdiag₁ : ∀ k l : Fin m,
      |b₁ k - b₂ l| ≤
        dist (D₁.toFamily (e₁ k)) (AlgebraicTopology.diagonalProj (D₁.toFamily (e₁ k))))
    (hdiag₂ : ∀ k l : Fin m,
      |b₁ k - b₂ l| ≤
        dist (D₂.toFamily (e₂ l)) (AlgebraicTopology.diagonalProj (D₂.toFamily (e₂ l)))) :
    AlgebraicTopology.wassersteinDist 2 D₁ D₂ ^ 2 = wassersteinSq b₁ b₂ := by
  have hp2 : (0 : ℝ) < 2 := by norm_num
  have hrpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x ↦ Real.rpow_natCast x 2
  apply le_antisymm
  · let m₀ : Fin D₁.card ≃. Fin D₂.card := (e₁.symm.trans e₂).toPEquiv
    have hle := AlgebraicTopology.wassersteinDist_le_wassersteinMatchingCost 2 D₁ D₂ m₀
    calc AlgebraicTopology.wassersteinDist 2 D₁ D₂ ^ 2
      _ = AlgebraicTopology.wassersteinDist 2 D₁ D₂ ^ (2 : ℝ) := (hrpow2 _).symm
      _ ≤ AlgebraicTopology.wassersteinMatchingCost 2 D₁ D₂ m₀ ^ (2 : ℝ) :=
          Real.rpow_le_rpow (AlgebraicTopology.wassersteinDist_nonneg 2 D₁ D₂) hle hp2.le
      _ = wassersteinSq b₁ b₂ := by
          rw [AlgebraicTopology.wassersteinMatchingCost_rpow hp2]
          simp only [m₀, ← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply, Finset.sum_const_zero,
            add_zero, ← e₁.sum_comp, wassersteinSq_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [hrpow2, hdist k k, sq_abs]
  · obtain ⟨m_opt, hm_opt⟩ := AlgebraicTopology.exists_pequiv_wassersteinMatchingCost_eq 2 D₁ D₂
    have hcard : Fintype.card (Fin D₁.card) = Fintype.card (Fin D₂.card) := by
      simpa using Fintype.card_congr (e₁.symm.trans e₂)
    let σ : Fin D₁.card ≃ Fin D₂.card := extendPEquiv hcard m_opt
    let π : Equiv.Perm (Fin m) := (e₁.trans σ).trans e₂.symm
    have hperm_le := wassersteinSq_le_perm b₁ b₂ π
    have hsum_eq : ∑ k : Fin m, (b₁ k - b₂ (π k)) ^ 2 =
        ∑ i : Fin D₁.card, dist (D₁.toFamily i) (D₂.toFamily (σ i)) ^ 2 := by
      rw [← e₁.sum_comp (fun i ↦ dist (D₁.toFamily i) (D₂.toFamily (σ i)) ^ 2)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hσe : e₂ (π k) = σ (e₁ k) := by simp [π]
      rw [← sq_abs, ← hdist k (π k), hσe]
    have hbound : ∑ i : Fin D₁.card, dist (D₁.toFamily i) (D₂.toFamily (σ i)) ^ 2 ≤
        AlgebraicTopology.wassersteinMatchingCost 2 D₁ D₂ m_opt ^ (2 : ℝ) := by
      rw [AlgebraicTopology.wassersteinMatchingCost_rpow hp2]
      have hsplit : ∑ i : Fin D₁.card, dist (D₁.toFamily i) (D₂.toFamily (σ i)) ^ 2 ≤
          (∑ i : Fin D₁.card, match m_opt i with
            | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ (2 : ℝ)
            | none => dist (D₁.toFamily i)
                (AlgebraicTopology.diagonalProj (D₁.toFamily i)) ^ (2 : ℝ)) +
          ∑ i : Fin D₁.card, match m_opt.symm (σ i) with
            | some _ => (0 : ℝ)
            | none => dist (D₂.toFamily (σ i))
                (AlgebraicTopology.diagonalProj (D₂.toFamily (σ i))) ^ (2 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases hmi : m_opt i with _ | j
        · have hms : m_opt.symm (σ i) = none := extendPEquiv_symm_of_none hcard m_opt hmi
          simp only [hms, hrpow2]
          have h1 := hdiag₁ (e₁.symm i) (e₂.symm (σ i))
          have h2 := hdiag₂ (e₁.symm i) (e₂.symm (σ i))
          simp only [Equiv.apply_symm_apply] at h1 h2
          have hd : dist (D₁.toFamily i) (D₂.toFamily (σ i)) =
              |b₁ (e₁.symm i) - b₂ (e₂.symm (σ i))| := by
            simpa using hdist (e₁.symm i) (e₂.symm (σ i))
          have hsq1 : dist (D₁.toFamily i) (D₂.toFamily (σ i)) ^ 2 ≤
              dist (D₁.toFamily i) (AlgebraicTopology.diagonalProj (D₁.toFamily i)) ^ 2 := by
            rw [hd]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have hsq2 : dist (D₁.toFamily i) (D₂.toFamily (σ i)) ^ 2 ≤
              dist (D₂.toFamily (σ i))
                (AlgebraicTopology.diagonalProj (D₂.toFamily (σ i))) ^ 2 := by
            rw [hd]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          linarith [sq_nonneg (dist (D₁.toFamily i) (D₂.toFamily (σ i)))]
        · have hσi : σ i = j := extendPEquiv_of_some hcard m_opt hmi
          have hms : m_opt.symm j = some i := (m_opt.eq_some_iff).mpr hmi
          simp [hσi, hms, hrpow2]
      have hreindex : ∑ i : Fin D₁.card, (match m_opt.symm (σ i) with
          | some _ => (0 : ℝ)
          | none => dist (D₂.toFamily (σ i))
              (AlgebraicTopology.diagonalProj (D₂.toFamily (σ i))) ^ (2 : ℝ)) =
          ∑ j : Fin D₂.card, match m_opt.symm j with
          | some _ => (0 : ℝ)
          | none => dist (D₂.toFamily j)
              (AlgebraicTopology.diagonalProj (D₂.toFamily j)) ^ (2 : ℝ) :=
        Equiv.sum_comp σ fun j ↦ match m_opt.symm j with
          | some _ => (0 : ℝ)
          | none => dist (D₂.toFamily j)
              (AlgebraicTopology.diagonalProj (D₂.toFamily j)) ^ (2 : ℝ)
      rwa [hreindex] at hsplit
    rw [← hrpow2, ← hm_opt]
    exact hperm_le.trans (hsum_eq.trans_le hbound)

/-- For a truncation cutoff `C` sufficiently above all 0D birth times, the squared 2-Wasserstein
distance between `birthDiagram b₁ C hC₁` and `birthDiagram b₂ C hC₂` in
`AlgebraicTopology.PersistenceDiagram` equals `wassersteinSq b₁ b₂`. -/
theorem wassersteinDist_birthDiagram_sq {q₀ : ℕ} (b₁ b₂ : SortedBarcode q₀) (C : ℝ)
    (hC₁ : ∀ k, b₁ k < C) (hC₂ : ∀ k, b₂ k < C)
    (hC₁' : ∀ i j, |b₁ i - b₂ j| ≤ (C - b₁ i) / 2)
    (hC₂' : ∀ i j, |b₁ i - b₂ j| ≤ (C - b₂ j) / 2) :
    AlgebraicTopology.wassersteinDist 2 (birthDiagram b₁ C hC₁) (birthDiagram b₂ C hC₂) ^ 2 =
      wassersteinSq b₁ b₂ := by
  obtain ⟨e₁, he₁⟩ := AlgebraicTopology.PersistenceDiagram.exists_equiv_toFamily_comp
    (D := birthDiagram b₁ C hC₁) (f := fun k ↦ (b₁ k, C)) rfl
  obtain ⟨e₂, he₂⟩ := AlgebraicTopology.PersistenceDiagram.exists_equiv_toFamily_comp
    (D := birthDiagram b₂ C hC₂) (f := fun k ↦ (b₂ k, C)) rfl
  have hf₁ : ∀ k, (birthDiagram b₁ C hC₁).toFamily (e₁ k) = (b₁ k, C) := congrFun he₁
  have hf₂ : ∀ k, (birthDiagram b₂ C hC₂).toFamily (e₂ k) = (b₂ k, C) := congrFun he₂
  refine wassersteinDist_two_sq_eq_of_isometry b₁ b₂ _ _ e₁ e₂
    (fun k l ↦ by
      rw [hf₁ k, hf₂ l, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_eq_left (abs_nonneg _))
    (fun k l ↦ by rw [hf₁ k, dist_diagonalProj_eq_half_sub (hC₁ k)]; exact hC₁' k l)
    (fun k l ↦ by rw [hf₂ l, dist_diagonalProj_eq_half_sub (hC₂ l)]; exact hC₂' k l)

/-- For a lower cutoff `B` sufficiently below all 1D death times, the squared 2-Wasserstein
distance between `deathDiagram d₁ B hB₁` and `deathDiagram d₂ B hB₂` in
`AlgebraicTopology.PersistenceDiagram` equals `wassersteinSq d₁ d₂`. -/
theorem wassersteinDist_deathDiagram_sq {q₁ : ℕ} (d₁ d₂ : SortedBarcode q₁) (B : ℝ)
    (hB₁ : ∀ k, B < d₁ k) (hB₂ : ∀ k, B < d₂ k)
    (hB₁' : ∀ i j, |d₁ i - d₂ j| ≤ (d₁ i - B) / 2)
    (hB₂' : ∀ i j, |d₁ i - d₂ j| ≤ (d₂ j - B) / 2) :
    AlgebraicTopology.wassersteinDist 2 (deathDiagram d₁ B hB₁) (deathDiagram d₂ B hB₂) ^ 2 =
      wassersteinSq d₁ d₂ := by
  obtain ⟨e₁, he₁⟩ := AlgebraicTopology.PersistenceDiagram.exists_equiv_toFamily_comp
    (D := deathDiagram d₁ B hB₁) (f := fun k ↦ (B, d₁ k)) rfl
  obtain ⟨e₂, he₂⟩ := AlgebraicTopology.PersistenceDiagram.exists_equiv_toFamily_comp
    (D := deathDiagram d₂ B hB₂) (f := fun k ↦ (B, d₂ k)) rfl
  have hf₁ : ∀ k, (deathDiagram d₁ B hB₁).toFamily (e₁ k) = (B, d₁ k) := congrFun he₁
  have hf₂ : ∀ k, (deathDiagram d₂ B hB₂).toFamily (e₂ k) = (B, d₂ k) := congrFun he₂
  refine wassersteinDist_two_sq_eq_of_isometry d₁ d₂ _ _ e₁ e₂
    (fun k l ↦ by
      rw [hf₁ k, hf₂ l, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_eq_right (abs_nonneg _))
    (fun k l ↦ by rw [hf₁ k, dist_diagonalProj_eq_half_sub (hB₁ k)]; exact hB₁' k l)
    (fun k l ↦ by rw [hf₂ l, dist_diagonalProj_eq_half_sub (hB₂ l)]; exact hB₂' k l)

/-! ### 5. Pairwise Topological Loss `L(x, y)` -/

theorem topologicalLoss_nonneg {q₀ q₁ : ℕ} (x y : NetworkBarcode q₀ q₁) : 0 ≤
    topologicalLoss x y := by
  rw [topologicalLoss_apply]
  exact add_nonneg (wassersteinSq_nonneg x.1 y.1) (wassersteinSq_nonneg x.2 y.2)

theorem topologicalLoss_self {q₀ q₁ : ℕ} (x : NetworkBarcode q₀ q₁) : topologicalLoss x x = 0 := by
  simp [topologicalLoss_apply]

theorem topologicalLoss_comm {q₀ q₁ : ℕ} (x y : NetworkBarcode q₀ q₁) :
    topologicalLoss x y = topologicalLoss y x := by
  rw [topologicalLoss_apply, wassersteinSq_comm x.1 y.1, wassersteinSq_comm x.2 y.2,
    ← topologicalLoss_apply]

theorem topologicalLoss_eq_zero_iff {q₀ q₁ : ℕ} (x y : NetworkBarcode q₀ q₁) :
    topologicalLoss x y = 0 ↔ x = y := by
  rw [topologicalLoss_apply,
    add_eq_zero_iff_of_nonneg (wassersteinSq_nonneg x.1 y.1) (wassersteinSq_nonneg x.2 y.2),
    wassersteinSq_eq_zero_iff, wassersteinSq_eq_zero_iff, Prod.ext_iff]

/-- Joint monotone transport optimality for `topologicalLoss` over independent 0D and 1D
permutations. -/
theorem topologicalLoss_le_perm {q₀ q₁ : ℕ} (x y : NetworkBarcode q₀ q₁)
    (π₀ : Equiv.Perm (Fin q₀)) (π₁ : Equiv.Perm (Fin q₁)) :
    topologicalLoss x y ≤
      (∑ k : Fin q₀, (x.1 k - y.1 (π₀ k)) ^ 2) + (∑ k : Fin q₁, (x.2 k - y.2 (π₁ k)) ^ 2) := by
  rw [topologicalLoss_apply]
  exact add_le_add (wassersteinSq_le_perm x.1 y.1 π₀) (wassersteinSq_le_perm x.2 y.2 π₁)

private def networkToEuclidean {q₀ q₁ : ℕ} (x : NetworkBarcode q₀ q₁) :
    EuclideanSpace ℝ (Fin (q₀ + q₁)) := WithLp.toLp 2 (Fin.append x.1.toFun x.2.toFun)

private theorem dist_networkToEuclidean {q₀ q₁ : ℕ} (x y : NetworkBarcode q₀ q₁) :
    dist (networkToEuclidean x) (networkToEuclidean y) = Real.sqrt (topologicalLoss x y) := by
  rw [EuclideanSpace.dist_eq, topologicalLoss_apply, wassersteinSq_apply, wassersteinSq_apply]
  congr 1; rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> simp [networkToEuclidean, Real.dist_eq,
    sq_abs]

/-- Triangle inequality for the square root of the combined topological loss `√L(x, y)`. -/
theorem sqrt_topologicalLoss_triangle {q₀ q₁ : ℕ} (x y z : NetworkBarcode q₀ q₁) :
    Real.sqrt (topologicalLoss x z) ≤
      Real.sqrt (topologicalLoss x y) + Real.sqrt (topologicalLoss y z) := by
  rw [← dist_networkToEuclidean x z, ← dist_networkToEuclidean x y, ← dist_networkToEuclidean y z]
  exact dist_triangle _ _ _

end Papers.arxiv_2511_06153
