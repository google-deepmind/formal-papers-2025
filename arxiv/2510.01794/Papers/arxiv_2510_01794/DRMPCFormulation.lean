module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01794.DeadbeatPrestabilization
public import PaperLib.Optimization.Control.PontryaginDifference
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Papers.arxiv_2510_01794.PontryaginPolyhedra
import PaperLib.Optimization.Control.TubeMpc.Pontryagin

/-!
# Deadbeat Robust Model Predictive Control (DRMPC) Problem Formulation

This module formalizes Section 4.2 of Georg Schildbach, *Robust MPC for
Large-scale Linear Systems* (`arXiv:2510.01794v2`):

1. **Affine disturbance compensation policy**:
   `drmpcCompensatedInput`, initial and horizon-saturation identities, and exact equivalence with
   Goulart–Kerrigan–Maciejowski causal disturbance feedback `Matrix.causalDisturbanceFeedback`.
2. **Tightened input constraint sets**: recursive Pontryagin-difference
   tightening `tightenedInputSet`, saturation for $j \ge M$, characterization via worst-case
   disturbance sums, guaranteed input satisfaction under `drmpcCompensatedInput`, and containment
   of $0$ when $0 \in \mathbb{D}$.
3. **Auxiliary sensitivity matrices**:
   $\Phi_j = A^{j+1} + \sum_{i=0}^j A^{j-i} B K_i$ (`auxSensMatrix`), one-step recurrence
   $\Phi_{j+1} = A \Phi_j + B K_{j+1}$, and deadbeat vanishing $\Phi_{M-1} = 0$.
4. **Tightened state constraint sets**: recursive Pontryagin-difference
   tightening `tightenedStateSet` with $\mathbb{D}$ and $\Phi_0 \mathbb{D}, \dots,
   \Phi_{M-2} \mathbb{D}$, saturation for $j \ge M$, worst-case disturbance sum characterization,
   and containment of $0$.
5. **Exact closed-loop disturbance-rejection trajectory identity**: under a deadbeat gain
   sequence of horizon $M \ge 1$, the closed-loop trajectory `dtTrajectory` under
   `drmpcCompensatedInput` decomposes into the nominal trajectory plus $d_{j-1} +
   \sum_{i=0}^{\min(j, M) - 2} \Phi_i d_{j - 2 - i}$, guaranteeing $x_j \in \mathbb{X}$ whenever
   $x_{j|0}$ lies in the tightened state set.
6. **DRMPC optimization problem & complexity preservation (Remark 13)**: `extendInputZero`,
`IsDRMPCFeasible`, `drmpcFeasibleSet`,
   `drmpcObjective`, `drmpcValue`, `IsDRMPCOptimal`, `IsDRMPCFeedbackLaw`, topological closedness
   and compactness of tightened constraint sets and feasible input sequences, existence of the
   optimal receding-horizon feedback law `exists_isDRMPCFeedbackLaw`, H-representation
   facet-matrix preservation `tightenedInputSet_isPolyhedron_same_matrix` and
   `tightenedStateSet_isPolyhedron_same_matrix`, and the joint H-representation
   `drmpcFeasibleSet_eq_fst_image_matrixPolyhedron`.

## Main declarations

- `Papers.arxiv_2510_01794.drmpcCompensatedInput`,
  `Papers.arxiv_2510_01794.drmpcCompensatedInput_eq_causalDisturbanceFeedback`.
- `Papers.arxiv_2510_01794.tightenedInputSet`,
  `Papers.arxiv_2510_01794.mem_tightenedInputSet_iff`,
  `Papers.arxiv_2510_01794.drmpcCompensatedInput_mem_of_mem_tightenedInputSet`.
- `Papers.arxiv_2510_01794.auxSensMatrix`,
  `Papers.arxiv_2510_01794.auxSensMatrix_succ`,
  `Papers.arxiv_2510_01794.auxSensMatrix_last_eq_zero`.
- `Papers.arxiv_2510_01794.tightenedStateSet`,
  `Papers.arxiv_2510_01794.mem_tightenedStateSet_iff`.
- `Papers.arxiv_2510_01794.dtTrajectory_drmpcCompensated_eq`,
  `Papers.arxiv_2510_01794.dtTrajectory_mem_of_mem_tightenedStateSet`.
- `Papers.arxiv_2510_01794.extendInputZero`,
  `Papers.arxiv_2510_01794.IsDRMPCFeasible`,
  `Papers.arxiv_2510_01794.drmpcFeasibleSet`,
  `Papers.arxiv_2510_01794.drmpcObjective`,
  `Papers.arxiv_2510_01794.drmpcValue`,
  `Papers.arxiv_2510_01794.IsDRMPCOptimal`,
  `Papers.arxiv_2510_01794.IsDRMPCFeedbackLaw`,
  `Papers.arxiv_2510_01794.isCompact_drmpcFeasibleSet_of`,
  `Papers.arxiv_2510_01794.exists_isDRMPCFeedbackLaw`,
  `Papers.arxiv_2510_01794.tightenedInputSet_isPolyhedron_same_matrix`,
  `Papers.arxiv_2510_01794.tightenedStateSet_isPolyhedron_same_matrix`,
  `Papers.arxiv_2510_01794.drmpcFeasibleSet_eq_fst_image_matrixPolyhedron`.

## Source correspondence

In `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):
- Section 4.2, disturbance compensation (`RMPCforLSLinear_vs.tex:455`): `drmpcCompensatedInput`,
  `drmpcCompensatedInput_zero`, `drmpcCompensatedInput_of_le`, `drmpcCompensatedInput_of_ge`,
  `drmpcCompensatedInput_eq_causalDisturbanceFeedback`.
- Tightened input constraints (`RMPCforLSLinear_vs.tex:469`): `tightenedInputSet`,
  `tightenedInputSet_zero`, `tightenedInputSet_succ_of_lt`, `tightenedInputSet_of_ge`,
  `mem_tightenedInputSet_iff`, `drmpcCompensatedInput_mem_of_mem_tightenedInputSet`,
  `zero_mem_tightenedInputSet_of_mem_M`, `isClosed_tightenedInputSet`,
  `isBounded_tightenedInputSet`, `isCompact_tightenedInputSet`.
- Auxiliary sensitivity matrices (`RMPCforLSLinear_vs.tex:483`): `auxSensMatrix`,
  `auxSensMatrix_zero`, `auxSensMatrix_succ`, `auxSensMatrix_last_eq_zero`.
- Tightened state constraints (`RMPCforLSLinear_vs.tex:492`): `tightenedStateSet`,
  `tightenedStateSet_zero`, `tightenedStateSet_one`, `tightenedStateSet_succ_succ_of_lt`,
  `tightenedStateSet_of_ge`, `mem_tightenedStateSet_iff`, `zero_mem_tightenedStateSet_of_mem_M`,
  `dtTrajectory_drmpcCompensated_eq`, `dtTrajectory_mem_of_mem_tightenedStateSet`,
  `isClosed_tightenedStateSet`.
- Online DRMPC problem (`RMPCforLSLinear_vs.tex:508`) & Section 4.3: `extendInputZero`,
  `IsDRMPCFeasible`, `drmpcFeasibleSet`, `drmpcObjective`, `drmpcValue`, `IsDRMPCOptimal`,
  `IsDRMPCFeedbackLaw`, `isCompact_drmpcFeasibleSet_of`, `exists_isDRMPCFeedbackLaw`.
- Remark 13: `tightenedInputSet_isPolyhedron_same_matrix`,
  `tightenedStateSet_isPolyhedron_same_matrix`, `drmpcFeasibleSet_eq_fst_image_matrixPolyhedron`.

## Source notes

In the DRMPC optimization problem (`RMPCforLSLinear_vs.tex:509`), the stage cost arguments are
printed as $\ell(u_{j|0}, x_{j|0})$, whereas line 507 declares $\ell : \mathbb{X} \times
\mathbb{U} \to \mathbb{R}$ and Assumption 16 (`RMPCforLSLinear_vs.tex:549`) writes $\ell(x, u)$;
`drmpcObjective` follows the state-input order $\ell(x_{j|0}, u_{j|0})$.
-/

public section

namespace Papers.arxiv_2510_01794

open scoped Matrix

private lemma sum_fin_congr_bound {α : Type*} [AddCommMonoid α] {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (f : Fin n₁ → α) (g : Fin n₂ → α)
    (hfg : ∀ (i : ℕ) (h1 : i < n₁) (h2 : i < n₂), f ⟨i, h1⟩ = g ⟨i, h2⟩) :
    ∑ i : Fin n₁, f i = ∑ i : Fin n₂, g i := by
  subst hn; exact Finset.sum_congr rfl fun i _ ↦ hfg i.1 i.2 i.2

private lemma sum_fin_succ_eq {α : Type*} [AddCommMonoid α] {n k : ℕ} (hn : n = k + 1)
    (f : Fin n → α) :
    ∑ i : Fin n, f i = (∑ i : Fin k, f ⟨i.1, by omega⟩) + f ⟨k, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_castSucc]; rfl

/-! ### 1. Affine disturbance compensation policy -/

section DisturbanceCompensation

/-- Affine disturbance compensation policy:
$u_j = u_{j|0} + \sum_{i=0}^{\min(j, M) - 1} K_i d_{j - i - 1}$. -/
@[expose]
def drmpcCompensatedInput {n m : Type*} [Fintype n] {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (u_nom : ℕ → m → ℝ) (d : ℕ → n → ℝ) (j : ℕ) : m → ℝ :=
  u_nom j + ∑ i : Fin (min j M),
    K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ d (j - i.1 - 1)

/-- Definitional characterization of `drmpcCompensatedInput`. -/
theorem drmpcCompensatedInput_def {n m : Type*} [Fintype n] {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (u_nom : ℕ → m → ℝ) (d : ℕ → n → ℝ) (j : ℕ) :
    drmpcCompensatedInput K u_nom d j =
      u_nom j + ∑ i : Fin (min j M),
        K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ d (j - i.1 - 1) :=
  rfl

/-- At step $j = 0$, the compensated input equals the nominal input $u_{0|0}$. -/
@[simp, grind =]
lemma drmpcCompensatedInput_zero {n m : Type*} [Fintype n] {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (u_nom : ℕ → m → ℝ) (d : ℕ → n → ℝ) :
    drmpcCompensatedInput K u_nom d 0 = u_nom 0 := by
  simp [drmpcCompensatedInput]

/-- For $j \le M$, `drmpcCompensatedInput` sums over $i \in \{0, \dots, j - 1\}$. -/
theorem drmpcCompensatedInput_of_le {n m : Type*} [Fintype n] {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (u_nom : ℕ → m → ℝ) (d : ℕ → n → ℝ) {j : ℕ} (hj : j ≤ M) :
    drmpcCompensatedInput K u_nom d j =
      u_nom j + ∑ i : Fin j, K (Fin.castLE hj i) *ᵥ d (j - i.1 - 1) := by
  simp only [drmpcCompensatedInput]
  congr 1
  exact sum_fin_congr_bound (α := m → ℝ) (Nat.min_eq_left hj) _ _ fun _ _ _ ↦ rfl

/-- For $M \le j$, `drmpcCompensatedInput` saturates at all $M$ deadbeat gains
$u_j = u_{j|0} + \sum_{i=0}^{M-1} K_i d_{j - i - 1}$. -/
theorem drmpcCompensatedInput_of_ge {n m : Type*} [Fintype n] {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (u_nom : ℕ → m → ℝ) (d : ℕ → n → ℝ) {j : ℕ} (hj : M ≤ j) :
    drmpcCompensatedInput K u_nom d j =
      u_nom j + ∑ i : Fin M, K i *ᵥ d (j - i.1 - 1) := by
  simp only [drmpcCompensatedInput]
  congr 1
  exact sum_fin_congr_bound (α := m → ℝ) (Nat.min_eq_right hj) _ _ fun _ _ _ ↦ rfl

/-- Exact bridge from `drmpcCompensatedInput` to `Matrix.causalDisturbanceFeedback` with
time-invariant Toeplitz gains $P_{j, t} = K_{j - 1 - t}$ for $j - 1 - t < M$ and $0$ otherwise. -/
theorem drmpcCompensatedInput_eq_causalDisturbanceFeedback {n m : Type*} [Fintype n] {M : ℕ}
    (K : Fin M → Matrix m n ℝ) (u_nom : ℕ → m → ℝ) (d : ℕ → n → ℝ) :
    drmpcCompensatedInput K u_nom d =
      Matrix.causalDisturbanceFeedback u_nom
        (fun j t ↦ if h : j - 1 - t < M then K ⟨j - 1 - t, h⟩ else 0) d := by
  funext j
  cases j with
  | zero => simp
  | succ k =>
    simp only [drmpcCompensatedInput, Matrix.causalDisturbanceFeedback_apply]
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
    have hrefl :
        ∑ t ∈ Finset.range (k + 1),
            (if h : k + 1 - 1 - t < M then K ⟨k + 1 - 1 - t, h⟩ else 0) *ᵥ d t =
          ∑ i ∈ Finset.range (k + 1),
            (if h : i < M then K ⟨i, h⟩ *ᵥ d (k - i) else 0) := by
      rw [← Finset.sum_range_reflect (fun t ↦
        (if h : k + 1 - 1 - t < M then K ⟨k + 1 - 1 - t, h⟩ else 0) *ᵥ d t) (k + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have hsub : k - (k - i) = i := by omega
      simp only [Nat.add_sub_cancel]
      by_cases hiM : i < M
      · simp [hiM, hsub]
      · have hcond : ¬ (k - (k - i) < M) := by omega
        simp [hcond, hiM]
    rw [hrefl, ← Finset.sum_range_add_sum_Ico _ (Nat.min_le_left (k + 1) M)]
    have htail :
        ∑ i ∈ Finset.Ico (min (k + 1) M) (k + 1),
            (if h : i < M then K ⟨i, h⟩ *ᵥ d (k - i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_Ico.mp hi with ⟨hlo, _⟩
      have hiM : ¬ (i < M) := by omega
      simp [hiM]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have himin : i < min (k + 1) M := Finset.mem_range.mp hi
    have hiM : i < M := lt_of_lt_of_le himin (Nat.min_le_right (k + 1) M)
    simp [himin, hiM, show k + 1 - i - 1 = k - i by omega]

end DisturbanceCompensation

/-! ### 2. Tightened input constraint sets -/

section TightenedInputConstraints

/-- Recursive Pontryagin-difference tightening of the input constraint set $\mathbb{U}$:
$\mathbb{U}_0 = \mathbb{U}$,
$\mathbb{U}_{j+1} = \mathbb{U}_j \ominus K_j \mathbb{D}$ for $j < M$, and
$\mathbb{U}_{j+1} = \mathbb{U}_j$ for $j \ge M$. -/
@[expose]
def tightenedInputSet {n m : Type*} [Fintype n] {M : ℕ} (𝕌 : Set (m → ℝ)) (𝔻 : Set (n → ℝ))
    (K : Fin M → Matrix m n ℝ) : ℕ → Set (m → ℝ)
  | 0 => 𝕌
  | j + 1 =>
    if h : j < M then
      Set.pontryaginDiff (tightenedInputSet 𝕌 𝔻 K j) ((K ⟨j, h⟩).mulVec '' 𝔻)
    else
      tightenedInputSet 𝕌 𝔻 K j

/-- At step $j = 0$, the tightened input constraint set equals $\mathbb{U}$. -/
@[simp, grind =]
lemma tightenedInputSet_zero {n m : Type*} [Fintype n] {M : ℕ} (𝕌 : Set (m → ℝ)) (𝔻 : Set (n → ℝ))
    (K : Fin M → Matrix m n ℝ) :
    tightenedInputSet 𝕌 𝔻 K 0 = 𝕌 :=
  rfl

/-- For $j < M$, `tightenedInputSet` tightens by $K_j \mathbb{D}$ at step $j + 1$. -/
lemma tightenedInputSet_succ_of_lt {n m : Type*} [Fintype n] {M : ℕ} (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) (K : Fin M → Matrix m n ℝ) {j : ℕ} (hj : j < M) :
    tightenedInputSet 𝕌 𝔻 K (j + 1) =
      Set.pontryaginDiff (tightenedInputSet 𝕌 𝔻 K j) ((K ⟨j, hj⟩).mulVec '' 𝔻) := by
  simp [tightenedInputSet, hj]

/-- For $M \le j$, `tightenedInputSet` remains constant at step $j + 1$. -/
lemma tightenedInputSet_succ_of_ge {n m : Type*} [Fintype n] {M : ℕ} (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) (K : Fin M → Matrix m n ℝ) {j : ℕ} (hj : M ≤ j) :
    tightenedInputSet 𝕌 𝔻 K (j + 1) = tightenedInputSet 𝕌 𝔻 K j := by
  simp [tightenedInputSet, Nat.not_lt.mpr hj]

/-- For every $j \ge M$, the tightened input constraint set equals its value at $M$. -/
theorem tightenedInputSet_of_ge {n m : Type*} [Fintype n] {M : ℕ} (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) (K : Fin M → Matrix m n ℝ) {j : ℕ} (hj : M ≤ j) :
    tightenedInputSet 𝕌 𝔻 K j = tightenedInputSet 𝕌 𝔻 K M := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, tightenedInputSet_succ_of_ge 𝕌 𝔻 K (Nat.le_add_right M r), ih]

/-- Worst-case disturbance characterization of membership in `tightenedInputSet 𝕌 𝔻 K j`:
$u \in \mathbb{U}_j$ if and only if $u + \sum_{i=0}^{\min(j, M)-1} K_i w_i \in \mathbb{U}$ for
all $w_0, \dots, w_{\min(j, M)-1} \in \mathbb{D}$. -/
theorem mem_tightenedInputSet_iff {n m : Type*} [Fintype n] {M : ℕ} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {K : Fin M → Matrix m n ℝ} {j : ℕ} {u : m → ℝ} :
    u ∈ tightenedInputSet 𝕌 𝔻 K j ↔
      ∀ (w : Fin (min j M) → n → ℝ), (∀ i, w i ∈ 𝔻) →
        u + ∑ i : Fin (min j M),
          K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ w i ∈ 𝕌 := by
  induction j generalizing u with
  | zero =>
    rw [tightenedInputSet_zero]
    have h0 : min 0 M = 0 := Nat.zero_min M
    have hsum_zero : ∀ (w : Fin (min 0 M) → n → ℝ),
        ∑ i : Fin (min 0 M), K (Fin.castLE (Nat.min_le_right 0 M) i) *ᵥ w i = 0 := fun w ↦
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)
    simp only [hsum_zero, add_zero]
    exact ⟨fun hu _ _ ↦ hu,
      fun h ↦ h (fun i ↦ Fin.elim0 (h0 ▸ i)) (fun i ↦ Fin.elim0 (h0 ▸ i))⟩
  | succ j ih =>
    by_cases hj : j < M
    · have hmin1 : min (j + 1) M = j + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hj)
      have hmin0 : min j M = j := Nat.min_eq_left (Nat.le_of_lt hj)
      rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K hj, Set.mem_pontryaginDiff_iff]
      simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ih]
      constructor
      · intro h w hw
        have hstep := h (w ⟨j, by omega⟩) (hw ⟨j, by omega⟩)
          (fun i : Fin (min j M) ↦ w ⟨i.1, by omega⟩) (fun i ↦ hw ⟨i.1, by omega⟩)
        have hsum :
            (u + K ⟨j, hj⟩ *ᵥ w ⟨j, by omega⟩) +
              ∑ i : Fin (min j M), K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ w ⟨i.1, by omega⟩ =
            u + ∑ i : Fin (min (j + 1) M),
              K (Fin.castLE (Nat.min_le_right (j + 1) M) i) *ᵥ w i := by
          rw [add_assoc, add_comm (K ⟨j, hj⟩ *ᵥ w ⟨j, by omega⟩),
            sum_fin_succ_eq (α := m → ℝ) hmin1
              (fun i ↦ K (Fin.castLE (Nat.min_le_right (j + 1) M) i) *ᵥ w i)]
          congr 1
          congr 1
          exact sum_fin_congr_bound (α := m → ℝ) hmin0
            (fun i ↦ K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ w ⟨i.1, by omega⟩)
            (fun i ↦
              K (Fin.castLE (Nat.min_le_right (j + 1) M) ⟨i.1, by omega⟩) *ᵥ w ⟨i.1, by omega⟩)
            fun _ _ _ ↦ rfl
        rwa [← hsum]
      · intro h d hd w hw
        let w' : Fin (min (j + 1) M) → n → ℝ :=
          fun i ↦ if hi : i.1 < min j M then w ⟨i.1, hi⟩ else d
        have hw' : ∀ i, w' i ∈ 𝔻 := by
          intro i
          dsimp [w']
          split_ifs with hi
          · exact hw ⟨i.1, hi⟩
          · exact hd
        have hstep := h w' hw'
        have hsum :
            u + ∑ i : Fin (min (j + 1) M),
              K (Fin.castLE (Nat.min_le_right (j + 1) M) i) *ᵥ w' i =
            (u + K ⟨j, hj⟩ *ᵥ d) +
              ∑ i : Fin (min j M), K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ w i := by
          rw [add_assoc, add_comm (K ⟨j, hj⟩ *ᵥ d),
            sum_fin_succ_eq (α := m → ℝ) hmin1
              (fun i ↦ K (Fin.castLE (Nat.min_le_right (j + 1) M) i) *ᵥ w' i)]
          congr 1
          have hlt : ¬ (j < min j M) := by omega
          simp only [w', hlt, ↓reduceDIte]
          congr 1
          refine sum_fin_congr_bound (α := m → ℝ) hmin0.symm
            (fun i ↦
              K (Fin.castLE (Nat.min_le_right (j + 1) M) ⟨i.1, by omega⟩) *ᵥ w' ⟨i.1, by omega⟩)
            (fun i ↦ K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ w i)
            fun k hk1 hk2 ↦ ?_
          simp only [w', hk2, ↓reduceDIte]
          rfl
        rwa [← hsum]
    · have hMle : M ≤ j := Nat.not_lt.mp hj
      have hmin_eq : min (j + 1) M = min j M := by omega
      rw [tightenedInputSet_succ_of_ge 𝕌 𝔻 K hMle, ih]
      constructor
      · intro h w hw
        have h' := h (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ hw ⟨i.1, by omega⟩)
        have hsum := sum_fin_congr_bound (α := m → ℝ) hmin_eq
          (fun i ↦ K (Fin.castLE (Nat.min_le_right (j + 1) M) i) *ᵥ w i)
          (fun i ↦ K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ w ⟨i.1, by omega⟩)
          fun _ _ _ ↦ rfl
        rwa [hsum]
      · intro h w hw
        have h' := h (fun i ↦ w ⟨i.1, by omega⟩) (fun i ↦ hw ⟨i.1, by omega⟩)
        have hsum := sum_fin_congr_bound (α := m → ℝ) hmin_eq.symm
          (fun i ↦ K (Fin.castLE (Nat.min_le_right j M) i) *ᵥ w i)
          (fun i ↦ K (Fin.castLE (Nat.min_le_right (j + 1) M) i) *ᵥ w ⟨i.1, by omega⟩)
          fun _ _ _ ↦ rfl
        rwa [hsum]

/-- If the nominal input $u_{j|0}$ belongs to `tightenedInputSet 𝕌 𝔻 K j` and all past
disturbances $d_0, \dots, d_{j-1}$ belong to $\mathbb{D}$, then the compensated input
`drmpcCompensatedInput K u_nom d j` belongs to $\mathbb{U}$. -/
theorem drmpcCompensatedInput_mem_of_mem_tightenedInputSet {n m : Type*} [Fintype n] {M : ℕ}
    {𝕌 : Set (m → ℝ)} {𝔻 : Set (n → ℝ)} {K : Fin M → Matrix m n ℝ}
    {u_nom : ℕ → m → ℝ} {d : ℕ → n → ℝ} {j : ℕ}
    (hu : u_nom j ∈ tightenedInputSet 𝕌 𝔻 K j) (hd : ∀ k < j, d k ∈ 𝔻) :
    drmpcCompensatedInput K u_nom d j ∈ 𝕌 := by
  rw [mem_tightenedInputSet_iff] at hu
  exact hu (fun i ↦ d (j - i.1 - 1)) fun i ↦
    hd (j - i.1 - 1) (by have hi : i.1 < j := lt_of_lt_of_le i.2 (Nat.min_le_left j M); omega)

/-- When $0 \in \mathbb{D}$, the sequence `tightenedInputSet 𝕌 𝔻 K` is antitone in the step
index. -/
theorem tightenedInputSet_antitone {n m : Type*} [Fintype n] {M : ℕ} (𝕌 : Set (m → ℝ))
    {𝔻 : Set (n → ℝ)} (h0 : (0 : n → ℝ) ∈ 𝔻) (K : Fin M → Matrix m n ℝ) :
    Antitone (tightenedInputSet 𝕌 𝔻 K) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  by_cases hj : j < M
  · rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K hj]
    exact Set.pontryaginDiff_subset_self_of_zero_mem ⟨0, h0, Matrix.mulVec_zero _⟩
  · rw [tightenedInputSet_succ_of_ge 𝕌 𝔻 K (Nat.not_lt.mp hj)]

/-- If $0 \in \mathbb{D}$ and $0 \in \mathbb{U}_M$, then $0 \in \mathbb{U}_j$ for every $j$. -/
theorem zero_mem_tightenedInputSet_of_mem_M {n m : Type*} [Fintype n] {M : ℕ} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {K : Fin M → Matrix m n ℝ} (h0D : (0 : n → ℝ) ∈ 𝔻)
    (h0M : (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K M) (j : ℕ) :
    (0 : m → ℝ) ∈ tightenedInputSet 𝕌 𝔻 K j := by
  rcases le_total j M with hj | hj
  · exact tightenedInputSet_antitone 𝕌 h0D K hj h0M
  · rwa [tightenedInputSet_of_ge 𝕌 𝔻 K hj]

end TightenedInputConstraints

/-! ### 3. Auxiliary sensitivity matrices $\Phi_j$ -/

section AuxiliarySensitivityMatrices

/-- Auxiliary state-disturbance sensitivity matrices:
$\Phi_j = A^{j+1} + \sum_{i=0}^j A^{j-i} B K_i$ for $j < M$. -/
@[expose]
def auxSensMatrix {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (j : Fin M) : Matrix n n ℝ :=
  A ^ (j.1 + 1) +
    ∑ i : Fin (j.1 + 1), A ^ (j.1 - i.1) * B * K (Fin.castLE (Nat.succ_le_of_lt j.2) i)

/-- Definitional characterization of `auxSensMatrix`. -/
theorem auxSensMatrix_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (j : Fin M) :
    auxSensMatrix A B K j =
      A ^ (j.1 + 1) +
        ∑ i : Fin (j.1 + 1), A ^ (j.1 - i.1) * B * K (Fin.castLE (Nat.succ_le_of_lt j.2) i) :=
  rfl

/-- At $j = 0$, $\Phi_0 = A + B K_0$. -/
@[simp, grind =]
lemma auxSensMatrix_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {M : ℕ} (K : Fin M → Matrix m n ℝ)
    (hM : 0 < M) :
    auxSensMatrix A B K ⟨0, hM⟩ = A + B * K ⟨0, hM⟩ := by
  simp [auxSensMatrix]
  rfl

/-- One-step matrix recurrence $\Phi_{j+1} = A \Phi_j + B K_{j+1}$ for $j + 1 < M$. -/
theorem auxSensMatrix_succ {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {M : ℕ} (K : Fin M → Matrix m n ℝ)
    {j : ℕ} (hj : j + 1 < M) :
    auxSensMatrix A B K ⟨j + 1, hj⟩ =
      A * auxSensMatrix A B K ⟨j, Nat.lt_of_succ_lt hj⟩ + B * K ⟨j + 1, hj⟩ := by
  simp only [auxSensMatrix, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.sub_self,
    pow_zero, mul_add, Finset.mul_sum]
  rw [← add_assoc, ← pow_succ']
  refine congrArg₂ (· + · : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ) ?_ ?_
  · refine congrArg₂ (· + · : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ) rfl ?_
    refine congrArg₂ (· + · : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ) ?_ ?_
    · refine Finset.sum_congr (ι := Fin j) (M := Matrix n n ℝ) rfl fun i _ ↦ ?_
      have hsub : j + 1 - i.1 = (j - i.1) + 1 := by omega
      rw [hsub, pow_succ', Matrix.mul_assoc A, Matrix.mul_assoc A]
      rfl
    · rw [show j + 1 - j = 1 by omega, pow_one, Matrix.one_mul, Matrix.mul_assoc]
      rfl
  · simp only [Matrix.one_mul]
    rfl

/-- Under `IsDeadbeatGainSeq A B M K` with $M > 0$, the final sensitivity matrix vanishes:
$\Phi_{M-1} = 0$. -/
theorem auxSensMatrix_last_eq_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM : 0 < M) :
    auxSensMatrix A B K ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ = 0 := by
  simp only [auxSensMatrix]
  have hM' : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hsum := sum_fin_congr_bound (α := Matrix n n ℝ) hM'
    (fun i ↦
      A ^ (M - 1 - i.1) * B *
        K (Fin.castLE (Nat.succ_le_of_lt (Nat.sub_lt hM zero_lt_one)) i))
    (fun i ↦ A ^ (M - 1 - i.1) * B * K i)
    fun _ _ _ ↦ rfl
  rw [hsum, hM', ← isDeadbeatGainSeq_iff.mp hK, add_neg_cancel]

end AuxiliarySensitivityMatrices

/-! ### 4. Tightened state constraint sets -/

section TightenedStateConstraints

/-- Recursive Pontryagin-difference tightening of the state constraint set $\mathbb{X}$:
$\mathbb{X}_0 = \mathbb{X}$, $\mathbb{X}_1 = \mathbb{X} \ominus
\mathbb{D}$, $\mathbb{X}_{j+2} = \mathbb{X}_{j+1} \ominus \Phi_j \mathbb{D}$ for $j < M - 1$,
and $\mathbb{X}_{j+2} = \mathbb{X}_{j+1}$ for $j \ge M - 1$. -/
@[expose]
def tightenedStateSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝕏 𝔻 : Set (n → ℝ)) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) : ℕ → Set (n → ℝ)
  | 0 => 𝕏
  | 1 => Set.pontryaginDiff 𝕏 𝔻
  | j + 2 =>
    if h : j < M - 1 then
      Set.pontryaginDiff (tightenedStateSet 𝕏 𝔻 A B K (j + 1))
        ((auxSensMatrix A B K ⟨j, Nat.lt_of_lt_pred h⟩).mulVec '' 𝔻)
    else
      tightenedStateSet 𝕏 𝔻 A B K (j + 1)

/-- At step $j = 0$, the tightened state constraint set equals $\mathbb{X}$. -/
@[simp, grind =]
lemma tightenedStateSet_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝕏 𝔻 : Set (n → ℝ)) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) :
    tightenedStateSet 𝕏 𝔻 A B K 0 = 𝕏 :=
  rfl

/-- At step $j = 1$, the tightened state constraint set equals $\mathbb{X} \ominus \mathbb{D}$. -/
@[simp, grind =]
lemma tightenedStateSet_one {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝕏 𝔻 : Set (n → ℝ)) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) :
    tightenedStateSet 𝕏 𝔻 A B K 1 = Set.pontryaginDiff 𝕏 𝔻 :=
  rfl

/-- For $j < M - 1$, `tightenedStateSet` tightens by $\Phi_j \mathbb{D}$ at step $j + 2$. -/
lemma tightenedStateSet_succ_succ_of_lt {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝕏 𝔻 : Set (n → ℝ)) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) {j : ℕ} (hj : j < M - 1) :
    tightenedStateSet 𝕏 𝔻 A B K (j + 2) =
      Set.pontryaginDiff (tightenedStateSet 𝕏 𝔻 A B K (j + 1))
        ((auxSensMatrix A B K ⟨j, Nat.lt_of_lt_pred hj⟩).mulVec '' 𝔻) := by
  simp [tightenedStateSet, hj]

/-- For $M - 1 \le j$, `tightenedStateSet` remains constant at step $j + 2$. -/
lemma tightenedStateSet_succ_succ_of_ge {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝕏 𝔻 : Set (n → ℝ)) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) {j : ℕ} (hj : M - 1 ≤ j) :
    tightenedStateSet 𝕏 𝔻 A B K (j + 2) = tightenedStateSet 𝕏 𝔻 A B K (j + 1) := by
  simp [tightenedStateSet, Nat.not_lt.mpr hj]

/-- For $1 \le M \le j$, the tightened state constraint set equals its value at $M$. -/
theorem tightenedStateSet_of_ge {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝕏 𝔻 : Set (n → ℝ)) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) {j : ℕ} (hM1 : 1 ≤ M) (hj : M ≤ j) :
    tightenedStateSet 𝕏 𝔻 A B K j = tightenedStateSet 𝕏 𝔻 A B K M := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hM1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hM1 hj
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : 1 + m' + (r + 1) = (m' + r) + 2 := by omega
    rw [hstep, tightenedStateSet_succ_succ_of_ge 𝕏 𝔻 A B K (by omega),
      show m' + r + 1 = 1 + m' + r by omega, ih]

/-- Worst-case disturbance characterization of membership in `tightenedStateSet 𝕏 𝔻 A B K j`
for $j \ge 1$: $x \in \mathbb{X}_j$ if and only if
$x + d_0 + \sum_{i=0}^{\min(j, M) - 2} \Phi_i w_i \in \mathbb{X}$
for all $d_0, w_i \in \mathbb{D}$. -/
theorem mem_tightenedStateSet_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {𝕏 𝔻 : Set (n → ℝ)} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {M : ℕ} {K : Fin M → Matrix m n ℝ} {j : ℕ} (hj : 1 ≤ j) {x : n → ℝ} :
    x ∈ tightenedStateSet 𝕏 𝔻 A B K j ↔
      ∀ (d₀ : n → ℝ) (w : Fin (min j M - 1) → n → ℝ),
        d₀ ∈ 𝔻 → (∀ i, w i ∈ 𝔻) →
        x + d₀ + ∑ i : Fin (min j M - 1),
          auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i ∈ 𝕏 := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
      have h0 : min 1 M - 1 = 0 := by omega
      have hsum_zero : ∀ (w : Fin (min 1 M - 1) → n → ℝ),
          ∑ i : Fin (min 1 M - 1),
            auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i = 0 := fun w ↦
        Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)
      simp only [hsum_zero, add_zero]
      exact ⟨fun hx d₀ _ hd₀ _ ↦ hx d₀ hd₀,
        fun h d₀ hd₀ ↦ h d₀ (fun i ↦ Fin.elim0 (h0 ▸ i)) hd₀ (fun i ↦ Fin.elim0 (h0 ▸ i))⟩
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      by_cases hk : k < M - 1
      · have hmin1 : min (k + 2) M - 1 = k + 1 := by omega
        have hmin0 : min (k + 1) M - 1 = k := by omega
        rw [tightenedStateSet_succ_succ_of_lt 𝕏 𝔻 A B K hk, Set.mem_pontryaginDiff_iff]
        simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ih hk1]
        constructor
        · intro h d₀ w hd₀ hw
          have hstep := h (w ⟨k, by omega⟩) (hw ⟨k, by omega⟩) d₀
            (fun i : Fin (min (k + 1) M - 1) ↦ w ⟨i.1, by omega⟩) hd₀
            (fun i ↦ hw ⟨i.1, by omega⟩)
          have hsum :
              (x + auxSensMatrix A B K ⟨k, Nat.lt_of_lt_pred hk⟩ *ᵥ w ⟨k, by omega⟩) + d₀ +
                ∑ i : Fin (min (k + 1) M - 1),
                  auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w ⟨i.1, by omega⟩ =
              x + d₀ + ∑ i : Fin (min (k + 2) M - 1),
                auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i := by
            have hrearr :
                (x + auxSensMatrix A B K ⟨k, Nat.lt_of_lt_pred hk⟩ *ᵥ w ⟨k, by omega⟩) + d₀ =
                (x + d₀) + auxSensMatrix A B K ⟨k, Nat.lt_of_lt_pred hk⟩ *ᵥ w ⟨k, by omega⟩ := by
              abel
            rw [hrearr, add_assoc,
              add_comm (auxSensMatrix A B K ⟨k, Nat.lt_of_lt_pred hk⟩ *ᵥ w ⟨k, by omega⟩),
              sum_fin_succ_eq (α := n → ℝ) hmin1
                (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i)]
            congr 1
            congr 1
            exact sum_fin_congr_bound (α := n → ℝ) hmin0
              (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w ⟨i.1, by omega⟩)
              (fun i ↦ auxSensMatrix A B K ⟨i.1, by omega⟩ *ᵥ w ⟨i.1, by omega⟩)
              fun _ _ _ ↦ rfl
          rwa [← hsum]
        · intro h wk hwk d₀ w hd₀ hw
          let w' : Fin (min (k + 2) M - 1) → n → ℝ :=
            fun i ↦ if hi : i.1 < min (k + 1) M - 1 then w ⟨i.1, hi⟩ else wk
          have hw' : ∀ i, w' i ∈ 𝔻 := by
            intro i
            dsimp [w']
            split_ifs with hi
            · exact hw ⟨i.1, hi⟩
            · exact hwk
          have hstep := h d₀ w' hd₀ hw'
          have hsum :
              x + d₀ + ∑ i : Fin (min (k + 2) M - 1),
                auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w' i =
              (x + auxSensMatrix A B K ⟨k, Nat.lt_of_lt_pred hk⟩ *ᵥ wk) + d₀ +
                ∑ i : Fin (min (k + 1) M - 1),
                  auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i := by
            have hrearr :
                (x + auxSensMatrix A B K ⟨k, Nat.lt_of_lt_pred hk⟩ *ᵥ wk) + d₀ +
                  ∑ i : Fin (min (k + 1) M - 1),
                    auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i =
                (x + d₀) +
                  ((∑ i : Fin (min (k + 1) M - 1),
                    auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i) +
                    auxSensMatrix A B K ⟨k, Nat.lt_of_lt_pred hk⟩ *ᵥ wk) := by
              abel
            rw [hrearr,
              sum_fin_succ_eq (α := n → ℝ) hmin1
                (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w' i)]
            congr 1
            have hlt : ¬ (k < min (k + 1) M - 1) := by omega
            simp only [w', hlt, ↓reduceDIte]
            congr 1
            refine sum_fin_congr_bound (α := n → ℝ) hmin0.symm
              (fun i ↦ auxSensMatrix A B K ⟨i.1, by omega⟩ *ᵥ w' ⟨i.1, by omega⟩)
              (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i)
              fun m' hm1 hm2 ↦ ?_
            dsimp only [w']
            split_ifs
            rfl
          rwa [← hsum]
      · have hge : M - 1 ≤ k := Nat.not_lt.mp hk
        have hmin_eq : min (k + 2) M - 1 = min (k + 1) M - 1 := by omega
        rw [tightenedStateSet_succ_succ_of_ge 𝕏 𝔻 A B K hge, ih hk1]
        constructor
        · intro h d₀ w hd₀ hw
          have h' := h d₀ (fun i ↦ w ⟨i.1, by omega⟩) hd₀ (fun i ↦ hw ⟨i.1, by omega⟩)
          have hsum := sum_fin_congr_bound (α := n → ℝ) hmin_eq
            (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i)
            (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w ⟨i.1, by omega⟩)
            fun _ _ _ ↦ rfl
          rwa [hsum]
        · intro h d₀ w hd₀ hw
          have h' := h d₀ (fun i ↦ w ⟨i.1, by omega⟩) hd₀ (fun i ↦ hw ⟨i.1, by omega⟩)
          have hsum := sum_fin_congr_bound (α := n → ℝ) hmin_eq.symm
            (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w i)
            (fun i ↦ auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ w ⟨i.1, by omega⟩)
            fun _ _ _ ↦ rfl
          rwa [hsum]

/-- When $0 \in \mathbb{D}$, the sequence `tightenedStateSet 𝕏 𝔻 A B K` is antitone in the step
index. -/
theorem tightenedStateSet_antitone {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝕏 : Set (n → ℝ)) {𝔻 : Set (n → ℝ)} (h0 : (0 : n → ℝ) ∈ 𝔻)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {M : ℕ} (K : Fin M → Matrix m n ℝ) :
    Antitone (tightenedStateSet 𝕏 𝔻 A B K) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  cases j with
  | zero =>
    rw [tightenedStateSet_one, tightenedStateSet_zero]
    exact Set.pontryaginDiff_subset_self_of_zero_mem h0
  | succ k =>
    by_cases hk : k < M - 1
    · rw [tightenedStateSet_succ_succ_of_lt 𝕏 𝔻 A B K hk]
      exact Set.pontryaginDiff_subset_self_of_zero_mem ⟨0, h0, Matrix.mulVec_zero _⟩
    · rw [tightenedStateSet_succ_succ_of_ge 𝕏 𝔻 A B K (Nat.not_lt.mp hk)]

/-- If $0 \in \mathbb{D}$, $1 \le M$, and $0 \in \mathbb{X}_M$, then
`0 ∈ tightenedStateSet 𝕏 𝔻 A B K j` for all `j : ℕ`. -/
theorem zero_mem_tightenedStateSet_of_mem_M {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {𝕏 𝔻 : Set (n → ℝ)} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {M : ℕ} {K : Fin M → Matrix m n ℝ} (h0D : (0 : n → ℝ) ∈ 𝔻) (hM1 : 1 ≤ M)
    (h0M : (0 : n → ℝ) ∈ tightenedStateSet 𝕏 𝔻 A B K M) (j : ℕ) :
    (0 : n → ℝ) ∈ tightenedStateSet 𝕏 𝔻 A B K j := by
  rcases le_total j M with hle | hge
  · exact tightenedStateSet_antitone 𝕏 h0D A B K hle h0M
  · rwa [tightenedStateSet_of_ge 𝕏 𝔻 A B K hM1 hge]

end TightenedStateConstraints

/-! ### 5. Exact closed-loop disturbance-rejection trajectory identity -/

section ClosedLoopTrajectory

private lemma disturbanceSensitivityMatrix_drmpc_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM : 1 ≤ M) (t r : ℕ) :
    Matrix.disturbanceSensitivityMatrix A B 1
        (fun j s ↦ if h : j - 1 - s < M then K ⟨j - 1 - s, h⟩ else 0)
        (fun _ ↦ (1 : Matrix n n ℝ)) (t + 1 + r) t =
      if hr0 : r = 0 then 1
      else if hrM : r < M then auxSensMatrix A B K ⟨r - 1, by omega⟩
      else 0 := by
  induction r with
  | zero =>
    simp [Matrix.disturbanceSensitivityMatrix_succ_self]
  | succ r ih =>
    have hlt : t < t + 1 + r := by omega
    have hstep_idx : t + 1 + (r + 1) = (t + 1 + r) + 1 := by omega
    rw [hstep_idx, Matrix.disturbanceSensitivityMatrix_succ_of_lt _ _ _ _ _ hlt, ih]
    have hsub : t + 1 + r - 1 - t = r := by omega
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have h0M : 0 < M := hM
      simp only [↓reduceDIte, mul_one, hsub, h0M]
      by_cases h1M : 1 < M
      · simp [h1M, auxSensMatrix_zero]
      · have hMeq1 : M = 1 := by omega
        subst hMeq1
        simp only [lt_self_iff_false, ↓reduceDIte]
        rw [← auxSensMatrix_zero A B K zero_lt_one]
        exact auxSensMatrix_last_eq_zero hK zero_lt_one
    · have hr0 : ¬ (r = 0) := by omega
      have hsr0 : ¬ (r + 1 = 0) := by omega
      simp only [hr0, hsr0, ↓reduceDIte, hsub]
      by_cases hsrM : r + 1 < M
      · have hrM : r < M := by omega
        simp only [hrM, hsrM, ↓reduceDIte]
        have hsucc := auxSensMatrix_succ A B K (j := r - 1) (by omega)
        have heq1 : (⟨r - 1 + 1, by omega⟩ : Fin M) = ⟨r, hrM⟩ := by
          ext; simp; omega
        have heq2 : (⟨r - 1, Nat.lt_of_succ_lt (by omega)⟩ : Fin M) = ⟨r - 1, by omega⟩ := rfl
        rw [heq1, heq2] at hsucc
        simpa [Nat.add_sub_cancel] using hsucc.symm
      · simp only [hsrM, ↓reduceDIte]
        by_cases hrM : r < M
        · simp only [hrM, ↓reduceDIte]
          have hsucc := auxSensMatrix_succ A B K (j := r - 1) (by omega)
          have heq1 : (⟨r - 1 + 1, by omega⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
            ext; simp; omega
          have heq2 : (⟨r - 1, Nat.lt_of_succ_lt (by omega)⟩ : Fin M) = ⟨r - 1, by omega⟩ := rfl
          have heq3 : (⟨r, hrM⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
            ext; simp; omega
          rw [heq1, heq2, auxSensMatrix_last_eq_zero hK hM] at hsucc
          rw [heq3]
          exact hsucc.symm
        · simp [hrM]

/-- **Exact closed-loop disturbance-rejection trajectory identity**: under a deadbeat gain
sequence `IsDeadbeatGainSeq A B M K` with $M \ge 1$, for every step $j \ge 1$,
$$x_j = x^{\mathrm{nom}}_j + d_{j-1} + \sum_{i=0}^{\min(j, M) - 2} \Phi_i d_{j - 2 - i}.$$ -/
theorem dtTrajectory_drmpcCompensated_eq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {M : ℕ} {K : Fin M → Matrix m n ℝ}
    (hK : IsDeadbeatGainSeq A B M K) (hM : 1 ≤ M)
    (x₀ : n → ℝ) (u_nom : ℕ → m → ℝ) (d : ℕ → n → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    dtTrajectory A B x₀ (drmpcCompensatedInput K u_nom d) d j =
      Matrix.controlTrajectory A B x₀ u_nom j + d (j - 1) +
        ∑ i : Fin (min j M - 1),
          auxSensMatrix A B K ⟨i.1, by have := i.2; omega⟩ *ᵥ d (j - 2 - i.1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [h1k]
  simp only [dtTrajectory_def, drmpcCompensatedInput_eq_causalDisturbanceFeedback]
  have hd_eq : d = fun t ↦ (1 : Matrix n n ℝ) *ᵥ d t + 0 := by funext t; simp
  conv_lhs => arg 6; rw [hd_eq]
  rw [Matrix.disturbanceTrajectory_causalDisturbanceFeedback_eq,
    Matrix.nominalDisturbanceTraj_eq_disturbanceTrajectory]
  change A.disturbanceTrajectory B 1 x₀ u_nom 0 (k + 1) +
      ∑ j ∈ Finset.range (k + 1), A.disturbanceSensitivityMatrix B 1
        (fun j t ↦ if h : j - 1 - t < M then K ⟨j - 1 - t, h⟩ else 0) (fun _ ↦ 1) (k + 1) j *ᵥ
        d j = _
  rw [Matrix.disturbanceTrajectory_zero_disturbance_eq_controlTrajectory,
    Finset.sum_range_succ, disturbanceSensitivityMatrix_drmpc_eq hK hM k 0]
  simp only [↓reduceDIte, Matrix.one_mulVec, Nat.add_sub_cancel]
  rw [add_assoc]; congr 1; rw [add_comm]; congr 1
  rw [← Finset.sum_range_reflect (fun t ↦
    Matrix.disturbanceSensitivityMatrix A B 1
      (fun r s ↦ if h : r - 1 - s < M then K ⟨r - 1 - s, h⟩ else 0)
      (fun _ ↦ (1 : Matrix n n ℝ)) (k + 1) t *ᵥ d t) k]
  have hterm :
      ∀ i ∈ Finset.range k,
        Matrix.disturbanceSensitivityMatrix A B 1
            (fun r s ↦ if h : r - 1 - s < M then K ⟨r - 1 - s, h⟩ else 0)
            (fun _ ↦ (1 : Matrix n n ℝ)) (k + 1) (k - 1 - i) *ᵥ d (k - 1 - i) =
          if hi : i < min (k + 1) M - 1 then
            auxSensMatrix A B K ⟨i, by omega⟩ *ᵥ d (k + 1 - 2 - i)
          else 0 := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hidx : k + 1 = (k - 1 - i) + 1 + (i + 1) := by omega
    conv_lhs => rw [hidx]
    rw [disturbanceSensitivityMatrix_drmpc_eq hK hM (k - 1 - i) (i + 1)]
    have hne : ¬ (i + 1 = 0) := Nat.succ_ne_zero i
    simp only [hne, ↓reduceDIte]
    by_cases himin : i < min (k + 1) M - 1
    · have hiM : i + 1 < M := by omega
      simp only [hiM, himin, ↓reduceDIte, Nat.add_sub_cancel]
      rw [show k - 1 - i = k + 1 - 2 - i by omega]
    · have hiM : ¬ (i + 1 < M) := by omega
      simp [hiM, himin]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_add_sum_Ico _ (by omega : min (k + 1) M - 1 ≤
    k)]
  have htail :
      ∑ i ∈ Finset.Ico (min (k + 1) M - 1) k,
          (if hi : i < min (k + 1) M - 1 then
            auxSensMatrix A B K ⟨i, by omega⟩ *ᵥ d (k + 1 - 2 - i)
          else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1]
  rw [htail, add_zero, Finset.sum_fin_eq_sum_range]

/-- **Robust state constraint satisfaction**: under a deadbeat gain sequence of horizon
$M \ge 1$, if the nominal state $x_{j|0}$ at step $j \ge 1$ lies in `tightenedStateSet 𝕏 𝔻 A B K j`
and $d_0, \dots, d_{j-1} \in \mathbb{D}$, then the realized closed-loop state $x_j$ belongs to
$\mathbb{X}$. -/
theorem dtTrajectory_mem_of_mem_tightenedStateSet {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {𝕏 𝔻 : Set (n → ℝ)} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {M : ℕ} {K : Fin M → Matrix m n ℝ} (hK : IsDeadbeatGainSeq A B M K) (hM : 1 ≤ M)
    {x₀ : n → ℝ} {u_nom : ℕ → m → ℝ} {d : ℕ → n → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hx : Matrix.controlTrajectory A B x₀ u_nom j ∈ tightenedStateSet 𝕏 𝔻 A B K j)
    (hd : ∀ k < j, d k ∈ 𝔻) :
    dtTrajectory A B x₀ (drmpcCompensatedInput K u_nom d) d j ∈ 𝕏 := by
  rw [dtTrajectory_drmpcCompensated_eq hK hM x₀ u_nom d hj]
  rw [mem_tightenedStateSet_iff hj] at hx
  exact hx (d (j - 1)) (fun i ↦ d (j - 2 - i.1))
    (hd (j - 1) (by omega))
    (fun i ↦ hd (j - 2 - i.1) (by have := i.2; omega))

end ClosedLoopTrajectory

/-! ### 6. DRMPC optimization problem and complexity preservation -/

section DRMPCOptimizationProblem

/-- Zero-padding of a finite-horizon nominal input sequence $u : \mathrm{Fin}\,N \to \mathbb{R}^m$
to $\mathbb{N} \to \mathbb{R}^m$. -/
@[expose]
def extendInputZero {m : Type*} {N : ℕ} (u : Fin N → m → ℝ) (k : ℕ) : m → ℝ :=
  if h : k < N then u ⟨k, h⟩ else 0

/-- Definitional characterization of `extendInputZero`. -/
theorem extendInputZero_def {m : Type*} {N : ℕ} (u : Fin N → m → ℝ) (k : ℕ) :
    extendInputZero u k = if h : k < N then u ⟨k, h⟩ else 0 :=
  rfl

/-- Evaluation of `extendInputZero` for $k < N$. -/
@[simp, grind =]
lemma extendInputZero_of_lt {m : Type*} {N : ℕ} (u : Fin N → m → ℝ) {k : ℕ} (hk : k < N) :
    extendInputZero u k = u ⟨k, hk⟩ := by
  simp [extendInputZero, hk]

/-- Evaluation of `extendInputZero` for $N \le k$. -/
@[simp, grind =]
lemma extendInputZero_of_ge {m : Type*} {N : ℕ} (u : Fin N → m → ℝ) {k : ℕ} (hk : N ≤ k) :
    extendInputZero u k = 0 := by
  simp [extendInputZero, Nat.not_lt.mpr hk]

/-- Feasibility predicate for the online DRMPC finite-time optimal control problem: tightened
input constraints $u_{j|0} \in \mathbb{U}_j$ for
$j < N$, tightened state constraints $x_{j+1|0} \in \mathbb{X}_{j+1}$ for $j < N$, and terminal
equality constraint $x_{N|0} = 0$. -/
@[expose]
def IsDRMPCFeasible {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : Fin N → m → ℝ) : Prop :=
  (∀ j : Fin N, u j ∈ tightenedInputSet 𝕌 𝔻 K j.1) ∧
    (∀ j : Fin N,
      Matrix.controlTrajectory A B x₀ (extendInputZero u) (j.1 + 1) ∈
        tightenedStateSet 𝕏 𝔻 A B K (j.1 + 1)) ∧
    Matrix.controlTrajectory A B x₀ (extendInputZero u) N = 0

/-- Definitional characterization of `IsDRMPCFeasible`. -/
theorem isDRMPCFeasible_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : Fin N → m → ℝ) :
    IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u =
      ((∀ j : Fin N, u j ∈ tightenedInputSet 𝕌 𝔻 K j.1) ∧
        (∀ j : Fin N,
          Matrix.controlTrajectory A B x₀ (extendInputZero u) (j.1 + 1) ∈
            tightenedStateSet 𝕏 𝔻 A B K (j.1 + 1)) ∧
        Matrix.controlTrajectory A B x₀ (extendInputZero u) N = 0) :=
  rfl

/-- Unfolding characterization of `IsDRMPCFeasible`. -/
@[simp, grind =]
lemma isDRMPCFeasible_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M : ℕ} {K : Fin M → Matrix m n ℝ} {N : ℕ}
    {x₀ : n → ℝ} {u : Fin N → m → ℝ} :
    IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u ↔
      (∀ j : Fin N, u j ∈ tightenedInputSet 𝕌 𝔻 K j.1) ∧
        (∀ j : Fin N,
          Matrix.controlTrajectory A B x₀ (extendInputZero u) (j.1 + 1) ∈
            tightenedStateSet 𝕏 𝔻 A B K (j.1 + 1)) ∧
        Matrix.controlTrajectory A B x₀ (extendInputZero u) N = 0 :=
  Iff.rfl

/-- The DRMPC feasible set $\mathcal{X}_N \subseteq \mathbb{X}$ of initial states $x_0 \in
\mathbb{X}$ for which the online DRMPC problem (`RMPCforLSLinear_vs.tex:508`) admits a feasible
nominal input sequence. -/
@[expose]
def drmpcFeasibleSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ) : Set (n → ℝ) :=
  {x₀ ∈ 𝕏 | ∃ u, IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u}

/-- Definitional characterization of `drmpcFeasibleSet`. -/
theorem drmpcFeasibleSet_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ) :
    drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N =
      {x₀ ∈ 𝕏 | ∃ u, IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u} :=
  rfl

/-- Membership characterization of `drmpcFeasibleSet`. -/
@[simp, grind =]
lemma mem_drmpcFeasibleSet_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M : ℕ} {K : Fin M → Matrix m n ℝ} {N : ℕ} {x₀ : n → ℝ} :
    x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N ↔
      x₀ ∈ 𝕏 ∧ ∃ u, IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u :=
  Iff.rfl

/-- The DRMPC feasible set $\mathcal{X}_N$ is contained in $\mathbb{X}$. -/
theorem drmpcFeasibleSet_subset {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ) :
    drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N ⊆ 𝕏 :=
  fun _ hx ↦ hx.1

/-- Finite-horizon DRMPC objective function $\sum_{j=0}^{N-1} \ell(x_{j|0}, u_{j|0})$. -/
@[expose]
def drmpcObjective {n m : Type*} [Fintype n] [Fintype m]
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {N : ℕ} (x₀ : n → ℝ) (u : Fin N → m → ℝ) : ℝ :=
  ∑ j : Fin N, ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1) (u j)

/-- Definitional characterization of `drmpcObjective`. -/
theorem drmpcObjective_def {n m : Type*} [Fintype n] [Fintype m]
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {N : ℕ} (x₀ : n → ℝ) (u : Fin N → m → ℝ) :
    drmpcObjective ℓ A B x₀ u =
      ∑ j : Fin N, ℓ (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1) (u j) :=
  rfl

/-- Optimal value function $V_N(x_0)$ of the online DRMPC optimization problem. -/
@[expose]
noncomputable def drmpcValue {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (x₀ : n → ℝ) : ℝ :=
  sInf (drmpcObjective ℓ A B x₀ '' {u | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u})

/-- Definitional characterization of `drmpcValue`. -/
theorem drmpcValue_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (x₀ : n → ℝ) :
    drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ =
      sInf (drmpcObjective ℓ A B x₀ '' {u | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u}) :=
  rfl

/-- Optimality predicate for a nominal input sequence $u$ solving the online DRMPC problem
(`RMPCforLSLinear_vs.tex:508`) at initial state $x_0$. -/
@[expose]
def IsDRMPCOptimal {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) : Prop :=
  IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u ∧
    ∀ v, IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ v →
      drmpcObjective ℓ A B x₀ u ≤ drmpcObjective ℓ A B x₀ v

/-- Definitional characterization of `IsDRMPCOptimal`. -/
theorem isDRMPCOptimal_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (x₀ : n → ℝ) (u : Fin N → m → ℝ) :
    IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u =
      (IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u ∧
        ∀ v, IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ v →
          drmpcObjective ℓ A B x₀ u ≤ drmpcObjective ℓ A B x₀ v) :=
  rfl

/-- Unfolding characterization of `IsDRMPCOptimal`. -/
@[simp, grind =]
lemma isDRMPCOptimal_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M : ℕ} {K : Fin M → Matrix m n ℝ} {N : ℕ}
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {x₀ : n → ℝ} {u : Fin N → m → ℝ} :
    IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u ↔
      IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u ∧
        ∀ v, IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ v →
          drmpcObjective ℓ A B x₀ u ≤ drmpcObjective ℓ A B x₀ v :=
  Iff.rfl

/-- Any optimal nominal input sequence achieves the optimal value `drmpcValue`. -/
theorem IsDRMPCOptimal.objective_eq_drmpcValue {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M : ℕ} {K : Fin M → Matrix m n ℝ} {N : ℕ}
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {x₀ : n → ℝ} {u : Fin N → m → ℝ}
    (hopt : IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u) :
    drmpcObjective ℓ A B x₀ u = drmpcValue A B 𝕏 𝕌 𝔻 K N ℓ x₀ := by
  refine (IsLeast.csInf_eq ?_).symm
  refine ⟨⟨u, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hopt.2 v hv

/-- Receding-horizon DRMPC state feedback law $\kappa_N(x_0) = u^\star_{0|0}$ on the feasible
set $\mathcal{X}_N$. -/
@[expose]
def IsDRMPCFeedbackLaw {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (κ : (n → ℝ) → (m → ℝ)) : Prop :=
  ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N,
    ∃ u, IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u ∧ ∀ hN : 0 < N, κ x₀ = u ⟨0, hN⟩

/-- Definitional characterization of `IsDRMPCFeedbackLaw`. -/
theorem isDRMPCFeedbackLaw_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (𝔻 : Set (n → ℝ)) {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ)
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (κ : (n → ℝ) → (m → ℝ)) :
    IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ =
      (∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N,
        ∃ u, IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u ∧ ∀ hN : 0 < N, κ x₀ = u ⟨0, hN⟩) :=
  rfl

/-- Unfolding characterization of `IsDRMPCFeedbackLaw`. -/
@[simp, grind =]
lemma isDRMPCFeedbackLaw_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {𝔻 : Set (n → ℝ)} {M : ℕ} {K : Fin M → Matrix m n ℝ} {N : ℕ}
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {κ : (n → ℝ) → (m → ℝ)} :
    IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ ↔
      ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N,
        ∃ u, IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u ∧ ∀ hN : 0 < N, κ x₀ = u ⟨0, hN⟩ :=
  Iff.rfl

/-- Topological closedness of `tightenedInputSet 𝕌 𝔻 K j` when `𝕌` is closed. -/
theorem isClosed_tightenedInputSet {n m : Type*} [Fintype n] {M : ℕ} {𝕌 : Set (m → ℝ)}
    (hU : IsClosed 𝕌) (𝔻 : Set (n → ℝ)) (K : Fin M → Matrix m n ℝ) (j : ℕ) :
    IsClosed (tightenedInputSet 𝕌 𝔻 K j) := by
  induction j with
  | zero => exact hU
  | succ j ih =>
    by_cases hj : j < M
    · rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K hj]; exact Set.isClosed_pontryaginDiff _ ih
    · rw [tightenedInputSet_succ_of_ge 𝕌 𝔻 K (Nat.not_lt.mp hj)]; exact ih

/-- Boundedness of `tightenedInputSet 𝕌 𝔻 K j` when `𝕌` is bounded and `𝔻` is nonempty. -/
theorem isBounded_tightenedInputSet {n m : Type*} [Fintype n] [Finite m] {M : ℕ}
    {𝕌 : Set (m → ℝ)} (hU : Bornology.IsBounded 𝕌) {𝔻 : Set (n → ℝ)} (hD : 𝔻.Nonempty)
    (K : Fin M → Matrix m n ℝ) (j : ℕ) :
    Bornology.IsBounded (tightenedInputSet 𝕌 𝔻 K j) := by
  let _ := Fintype.ofFinite m
  obtain ⟨d₀, hd₀⟩ := hD
  induction j with
  | zero => exact hU
  | succ j ih =>
    by_cases hj : j < M
    · rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K hj]
      exact PaperLib.Set.isBounded_pontryaginDiff ih ⟨(K ⟨j, hj⟩) *ᵥ d₀, d₀, hd₀, rfl⟩
    · rw [tightenedInputSet_succ_of_ge 𝕌 𝔻 K (Nat.not_lt.mp hj)]; exact ih

/-- Compactness of `tightenedInputSet 𝕌 𝔻 K j` when `𝕌` is compact and `𝔻` is nonempty. -/
theorem isCompact_tightenedInputSet {n m : Type*} [Fintype n] {M : ℕ}
    {𝕌 : Set (m → ℝ)} (hU : IsCompact 𝕌) {𝔻 : Set (n → ℝ)} (hD : 𝔻.Nonempty)
    (K : Fin M → Matrix m n ℝ) (j : ℕ) :
    IsCompact (tightenedInputSet 𝕌 𝔻 K j) := by
  obtain ⟨d₀, hd₀⟩ := hD
  induction j with
  | zero => exact hU
  | succ j ih =>
    by_cases hj : j < M
    · rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K hj]
      exact Set.isCompact_pontryaginDiff ih.isClosed ih ⟨(K ⟨j, hj⟩) *ᵥ d₀, d₀, hd₀, rfl⟩
    · rw [tightenedInputSet_succ_of_ge 𝕌 𝔻 K (Nat.not_lt.mp hj)]; exact ih

/-- Topological closedness of `tightenedStateSet 𝕏 𝔻 A B K j` when `𝕏` is closed. -/
theorem isClosed_tightenedStateSet {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {𝕏 : Set (n → ℝ)} (hX : IsClosed 𝕏) (𝔻 : Set (n → ℝ))
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {M : ℕ} (K : Fin M → Matrix m n ℝ) :
    ∀ j : ℕ, IsClosed (tightenedStateSet 𝕏 𝔻 A B K j)
  | 0 => hX
  | 1 => Set.isClosed_pontryaginDiff 𝔻 hX
  | j + 2 => by
    have ih := isClosed_tightenedStateSet hX 𝔻 A B K (j + 1)
    by_cases hj : j < M - 1
    · rw [tightenedStateSet_succ_succ_of_lt 𝕏 𝔻 A B K hj]; exact Set.isClosed_pontryaginDiff _ ih
    · rw [tightenedStateSet_succ_succ_of_ge 𝕏 𝔻 A B K (Nat.not_lt.mp hj)]; exact ih

private lemma continuous_mulVec_const {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    Continuous fun x : m → ℝ ↦ M *ᵥ x := by
  have hform : (fun x : m → ℝ ↦ M *ᵥ x) = fun x i ↦ ∑ j : m, M i j * x j := rfl
  rw [hform]; fun_prop

private lemma continuous_controlTrajectory_extendInputZero {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {N : ℕ} (x₀ : n → ℝ) :
    ∀ k : ℕ, Continuous fun u : Fin N → m → ℝ ↦
      Matrix.controlTrajectory A B x₀ (extendInputZero u) k
  | 0 => continuous_const
  | k + 1 => by
    have ih := continuous_controlTrajectory_extendInputZero (N := N) A B x₀ k
    have hu : Continuous fun u : Fin N → m → ℝ ↦ extendInputZero u k := by
      by_cases hk : k < N
      · simpa only [extendInputZero_of_lt _ hk] using continuous_apply (⟨k, hk⟩ : Fin N)
      · simpa only [extendInputZero_of_ge _ (Nat.not_lt.mp hk)] using continuous_const
    simpa only [Matrix.controlTrajectory_succ, Function.comp_def, Pi.add_def] using
      ((continuous_mulVec_const A).comp ih).add ((continuous_mulVec_const B).comp hu)

/-- Compactness of the set of DRMPC-feasible nominal input sequences at any initial state `x₀`
when `𝕏` is closed, `𝕌` is compact, and `𝔻` is nonempty. -/
theorem isCompact_drmpcFeasibleSet_of {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {𝕏 : Set (n → ℝ)} (hX : IsClosed 𝕏)
    {𝕌 : Set (m → ℝ)} (hU : IsCompact 𝕌) {𝔻 : Set (n → ℝ)} (hD : 𝔻.Nonempty)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ) (x₀ : n → ℝ) :
    IsCompact {u : Fin N → m → ℝ | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u} := by
  have heq :
      {u : Fin N → m → ℝ | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u} =
        (Set.univ.pi fun j : Fin N ↦ tightenedInputSet 𝕌 𝔻 K j.1) ∩
          ((⋂ j : Fin N,
              (fun u : Fin N → m → ℝ ↦
                Matrix.controlTrajectory A B x₀ (extendInputZero u) (j.1 + 1)) ⁻¹'
                tightenedStateSet 𝕏 𝔻 A B K (j.1 + 1)) ∩
            {u : Fin N → m → ℝ |
              Matrix.controlTrajectory A B x₀ (extendInputZero u) N = 0}) := by
    ext u; simp [IsDRMPCFeasible]
  rw [heq]
  refine (isCompact_univ_pi fun j : Fin N ↦ isCompact_tightenedInputSet hU hD K j.1).inter_right
    (IsClosed.inter
      (isClosed_iInter fun j : Fin N ↦ (isClosed_tightenedStateSet hX 𝔻 A B K (j.1 + 1)).preimage
        (continuous_controlTrajectory_extendInputZero A B x₀ (j.1 + 1)))
      (isClosed_eq (continuous_controlTrajectory_extendInputZero A B x₀ N) continuous_const))

/-- Existence of an optimal receding-horizon DRMPC state-feedback law $\kappa_N$ (Section 4.3)
when `𝕏` is closed, `𝕌` is compact, `0 ∈ 𝔻`, and the stage cost `ℓ`
is continuous on `𝕏 ×ˢ 𝕌`. -/
theorem exists_isDRMPCFeedbackLaw {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {𝕏 : Set (n → ℝ)} (hX : IsClosed 𝕏)
    {𝕌 : Set (m → ℝ)} (hU : IsCompact 𝕌) {𝔻 : Set (n → ℝ)} (h0D : (0 : n → ℝ) ∈ 𝔻)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ) {ℓ : (n → ℝ) → (m → ℝ) → ℝ}
    (hℓ : ContinuousOn (Function.uncurry ℓ) (𝕏 ×ˢ 𝕌)) :
    ∃ κ : (n → ℝ) → (m → ℝ), IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K N ℓ κ := by
  classical
  have hex : ∀ x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N,
      ∃ u, IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u := by
    intro x₀ hx₀
    let S : Set (Fin N → m → ℝ) := {u | IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N x₀ u}
    have hS_cpt : IsCompact S := isCompact_drmpcFeasibleSet_of A B hX hU ⟨0, h0D⟩ K N x₀
    have hobj_cont : ContinuousOn (fun u ↦ drmpcObjective ℓ A B x₀ u) S := by
      unfold drmpcObjective
      refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun j s hjs ih ↦ ?_
      simp only [Finset.sum_insert hjs]
      have hpair : Continuous fun u : Fin N → m → ℝ ↦
          (Matrix.controlTrajectory A B x₀ (extendInputZero u) j.1, u j) :=
        (continuous_controlTrajectory_extendInputZero A B x₀ j.1).prodMk (continuous_apply j)
      refine (hℓ.comp hpair.continuousOn fun u hu ↦ ⟨?_, ?_⟩).add ih
      · cases hj : j.1 with
        | zero => rw [Matrix.controlTrajectory_zero]; exact hx₀.1
        | succ k =>
          exact tightenedStateSet_antitone 𝕏 h0D A B K (Nat.zero_le (k + 1))
            (hu.2.1 ⟨k, by omega⟩)
      · exact tightenedInputSet_antitone 𝕌 h0D K (Nat.zero_le j.1) (hu.1 j)
    obtain ⟨u, huS, hmin⟩ := hS_cpt.exists_isMinOn hx₀.2 hobj_cont
    exact ⟨u, huS, fun v hv ↦ hmin hv⟩
  refine ⟨fun x₀ ↦
    if hx : ∃ u, IsDRMPCOptimal A B 𝕏 𝕌 𝔻 K N ℓ x₀ u then
      if hN : 0 < N then (Classical.choose hx) ⟨0, hN⟩ else 0
    else 0, fun x₀ hx₀ ↦ ?_⟩
  have hxo := hex x₀ hx₀
  refine ⟨Classical.choose hxo, Classical.choose_spec hxo, fun hN ↦ ?_⟩
  simp only [hxo, hN, ↓reduceDIte]

/-- **Remark 13 (`RMPCforLSLinear_vs.tex:516`, input constraints)**: when $\mathbb{U} =
\{u \mid G_u u \le h_u\}$ is an H-representation polyhedron and $\mathbb{D}$ is nonempty and
compact, every tightened input constraint set $\mathbb{U}_j$ is an H-representation polyhedron
with the exact same facet matrix $G_u$ (and identical number of half-space inequalities). -/
theorem tightenedInputSet_isPolyhedron_same_matrix {p_u m n : Type*} [Fintype m] [Fintype n]
    (G_u : Matrix p_u m ℝ) (h_u : p_u → ℝ) {𝔻 : Set (n → ℝ)}
    (hD_ne : 𝔻.Nonempty) (hD_cpt : IsCompact 𝔻)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) (j : ℕ) :
    ∃ h_u' : p_u → ℝ,
      tightenedInputSet (Matrix.matrixPolyhedron G_u h_u) 𝔻 K j =
        Matrix.matrixPolyhedron G_u h_u' := by
  induction j with
  | zero => exact ⟨h_u, rfl⟩
  | succ j ih =>
    rcases ih with ⟨h_prev, hset⟩
    by_cases hj : j < M
    · rw [tightenedInputSet_succ_of_lt _ 𝔻 K hj, hset,
        pontryaginDiff_matrixPolyhedron_image_eq G_u h_prev (K ⟨j, hj⟩) hD_ne hD_cpt]
      exact ⟨_, rfl⟩
    · rw [tightenedInputSet_succ_of_ge _ 𝔻 K (Nat.not_lt.mp hj), hset]
      exact ⟨h_prev, rfl⟩

/-- **Remark 13 (`RMPCforLSLinear_vs.tex:516`, state constraints)**: when $\mathbb{X} =
\{x \mid G_x x \le h_x\}$ is an H-representation polyhedron and $\mathbb{D}$ is nonempty and
compact, every tightened state constraint set $\mathbb{X}_{j+1}$ is an H-representation polyhedron
with the exact same facet matrix $G_x$ (and identical number of half-space inequalities). -/
theorem tightenedStateSet_isPolyhedron_same_matrix {p_x m n : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (G_x : Matrix p_x n ℝ) (h_x : p_x → ℝ) {𝔻 : Set (n → ℝ)}
    (hD_ne : 𝔻.Nonempty) (hD_cpt : IsCompact 𝔻)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {M : ℕ} (K : Fin M → Matrix m n ℝ) (j : ℕ) :
    ∃ h_x' : p_x → ℝ,
      tightenedStateSet (Matrix.matrixPolyhedron G_x h_x) 𝔻 A B K (j + 1) =
        Matrix.matrixPolyhedron G_x h_x' := by
  induction j with
  | zero =>
    rw [tightenedStateSet_one, pontryaginDiff_matrixPolyhedron_eq G_x h_x hD_ne hD_cpt]
    exact ⟨_, rfl⟩
  | succ j ih =>
    rcases ih with ⟨h_prev, hset⟩
    by_cases hj : j < M - 1
    · rw [tightenedStateSet_succ_succ_of_lt _ 𝔻 A B K hj, hset,
        pontryaginDiff_matrixPolyhedron_image_eq G_x h_prev
          (auxSensMatrix A B K ⟨j, Nat.lt_of_lt_pred hj⟩) hD_ne hD_cpt]
      exact ⟨_, rfl⟩
    · rw [tightenedStateSet_succ_succ_of_ge _ 𝔻 A B K (Nat.not_lt.mp hj), hset]
      exact ⟨h_prev, rfl⟩

private lemma exists_matrixPolyhedron_of_isConvexPolyhedron {d : Type*} [Fintype d]
    {S : Set (d → ℝ)} (hS : TauCeti.IsConvexPolyhedron S) :
    ∃ (p : ℕ) (G : Matrix (Fin p) d ℝ) (h : Fin p → ℝ), S = Matrix.matrixPolyhedron G h := by
  classical
  rw [TauCeti.isConvexPolyhedron_iff] at hS
  rcases hS with ⟨p, g, rfl⟩
  refine ⟨p, Matrix.of fun i k ↦ (g i).linear (Pi.single k 1), fun i ↦ -(g i 0), ?_⟩
  ext x
  simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  refine forall_congr' fun i ↦ ?_
  have hx : x = ∑ k : d, x k • Pi.single k 1 := by
    ext j; simp [Pi.single_apply]
  have hlin : (g i).linear x = ∑ k : d, (g i).linear (Pi.single k 1) * x k := by
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have haff : g i x = (g i).linear x + g i 0 := by simpa using (g i).map_vadd 0 x
  change g i x ≤ 0 ↔ ∑ k, (g i).linear (Pi.single k 1) * x k ≤ -(g i 0)
  rw [haff, hlin, le_neg_iff_add_nonpos_right]

private lemma linearMap_eq_mulVec {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (z : ι → ℝ) :
    (Matrix.of fun i c ↦ L (Pi.single c 1) i) *ᵥ z = L z := by
  ext i
  have hz : z = ∑ c : ι, z c • Pi.single c 1 := by
    ext j; simp [Pi.single_apply]
  conv_rhs => rw [hz, map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

private def projXLin (n m : Type*) (N : ℕ) : (n ⊕ (Fin N × m) → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun z := z ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projULinAt (n m : Type*) (N : ℕ) (j : Fin N) :
    (n ⊕ (Fin N × m) → ℝ) →ₗ[ℝ] (m → ℝ) where
  toFun z r := z (Sum.inr (j, r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def trajLinAt {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N k : ℕ) :
    (n ⊕ (Fin N × m) → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun z := Matrix.controlTrajectory A B (z ∘ Sum.inl)
    (extendInputZero fun j r ↦ z (Sum.inr (j, r))) k
  map_add' z₁ z₂ := by
    have hu : (extendInputZero fun j r ↦ (z₁ + z₂) (Sum.inr (j, r))) =
        (extendInputZero fun j r ↦ z₁ (Sum.inr (j, r))) +
          (extendInputZero fun j r ↦ z₂ (Sum.inr (j, r))) := by
      ext t r; simp only [extendInputZero, Pi.add_apply]; split_ifs <;> simp
    rw [hu]; exact Matrix.controlTrajectory_add A B (z₁ ∘ Sum.inl) (z₂ ∘ Sum.inl) _ _ k
  map_smul' c z := by
    have hu : (extendInputZero fun j r ↦ (c • z) (Sum.inr (j, r))) =
        c • (extendInputZero fun j r ↦ z (Sum.inr (j, r))) := by
      ext t r; simp only [extendInputZero, Pi.smul_apply]; split_ifs <;> simp
    rw [hu]; exact Matrix.controlTrajectory_smul A B c (z ∘ Sum.inl) _ k

/-- **Joint H-representation of the DRMPC feasible graph (Remark 13)**:
when `𝕏` and `𝕌` are convex polyhedra and `𝔻` is nonempty and compact, `drmpcFeasibleSet` is the
first-coordinate projection of a single H-representation polyhedron `Matrix.matrixPolyhedron G h`
on the joint decision space `n ⊕ (Fin N × m) → ℝ`. -/
theorem drmpcFeasibleSet_eq_fst_image_matrixPolyhedron {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {𝕏 : Set (n → ℝ)} (hX : TauCeti.IsConvexPolyhedron 𝕏)
    {𝕌 : Set (m → ℝ)} (hU : TauCeti.IsConvexPolyhedron 𝕌) {𝔻 : Set (n → ℝ)}
    (hD_ne : 𝔻.Nonempty) (hD_cpt : IsCompact 𝔻)
    {M : ℕ} (K : Fin M → Matrix m n ℝ) (N : ℕ) :
    ∃ (p : ℕ) (G : Matrix (Fin p) (n ⊕ (Fin N × m)) ℝ) (h : Fin p → ℝ),
      drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K N =
        (fun z : n ⊕ (Fin N × m) → ℝ ↦ z ∘ Sum.inl) '' Matrix.matrixPolyhedron G h ∧
      ∀ z : n ⊕ (Fin N × m) → ℝ,
        z ∈ Matrix.matrixPolyhedron G h ↔
          (z ∘ Sum.inl) ∈ 𝕏 ∧
            IsDRMPCFeasible A B 𝕏 𝕌 𝔻 K N (z ∘ Sum.inl) (fun j r ↦ z (Sum.inr (j, r))) := by
  classical
  obtain ⟨p_x, G_x, h_x, rfl⟩ := exists_matrixPolyhedron_of_isConvexPolyhedron hX
  obtain ⟨p_u, G_u, h_u, rfl⟩ := exists_matrixPolyhedron_of_isConvexPolyhedron hU
  choose h_u_j hh_u_j using fun j : Fin N ↦
    tightenedInputSet_isPolyhedron_same_matrix G_u h_u hD_ne hD_cpt K j.1
  choose h_x_j hh_x_j using fun j : Fin N ↦
    tightenedStateSet_isPolyhedron_same_matrix G_x h_x hD_ne hD_cpt A B K j.1
  let M_x₀ := Matrix.of fun i c ↦ projXLin n m N (Pi.single c 1) i
  let M_u := fun j : Fin N ↦ Matrix.of fun i c ↦ projULinAt n m N j (Pi.single c 1) i
  let M_x := fun k : ℕ ↦ Matrix.of fun i c ↦ trajLinAt A B N k (Pi.single c 1) i
  let RowIdx := (Fin p_x ⊕ (Fin N × Fin p_u)) ⊕ ((Fin N × Fin p_x) ⊕ (n ⊕ n))
  let G_raw : Matrix RowIdx (n ⊕ (Fin N × m)) ℝ := Matrix.of fun row c ↦
    match row with
    | Sum.inl (Sum.inl i) => (G_x * M_x₀) i c
    | Sum.inl (Sum.inr (j, i)) => (G_u * M_u j) i c
    | Sum.inr (Sum.inl (j, i)) => (G_x * M_x (j.1 + 1)) i c
    | Sum.inr (Sum.inr (Sum.inl i)) => M_x N i c
    | Sum.inr (Sum.inr (Sum.inr i)) => -M_x N i c
  let h_raw : RowIdx → ℝ := fun row ↦
    match row with
    | Sum.inl (Sum.inl i) => h_x i
    | Sum.inl (Sum.inr (j, i)) => h_u_j j i
    | Sum.inr (Sum.inl (j, i)) => h_x_j j i
    | Sum.inr (Sum.inr _) => 0
  let p := Fintype.card RowIdx
  let e : Fin p ≃ RowIdx := (Fintype.equivFin RowIdx).symm
  have hmem_poly : ∀ z : n ⊕ (Fin N × m) → ℝ,
      z ∈ Matrix.matrixPolyhedron (G_raw.submatrix e id) (h_raw ∘ e) ↔
        (z ∘ Sum.inl) ∈ Matrix.matrixPolyhedron G_x h_x ∧
          IsDRMPCFeasible A B (Matrix.matrixPolyhedron G_x h_x)
            (Matrix.matrixPolyhedron G_u h_u) 𝔻 K N (z ∘ Sum.inl)
            (fun j r ↦ z (Sum.inr (j, r))) := by
    intro z
    have hrew : (∀ k : Fin p, (G_raw.submatrix e id *ᵥ z) k ≤ h_raw (e k)) ↔
        ∀ row : RowIdx, (G_raw *ᵥ z) row ≤ h_raw row := by
      have hsub : ∀ k : Fin p, (G_raw.submatrix e id *ᵥ z) k = (G_raw *ᵥ z) (e k) :=
        fun k ↦ rfl
      simp_rw [hsub]
      exact e.forall_congr_right (q := fun row ↦ (G_raw *ᵥ z) row ≤ h_raw row)
    have hMx₀ : ∀ i, (G_raw *ᵥ z) (Sum.inl (Sum.inl i)) = (G_x *ᵥ (z ∘ Sum.inl)) i :=
      fun i ↦ by
        change ((G_x * M_x₀) *ᵥ z) i = _
        rw [← Matrix.mulVec_mulVec, linearMap_eq_mulVec]; rfl
    have hMu : ∀ j i, (G_raw *ᵥ z) (Sum.inl (Sum.inr (j, i))) =
        (G_u *ᵥ (fun r ↦ z (Sum.inr (j, r)))) i := fun j i ↦ by
      change ((G_u * M_u j) *ᵥ z) i = _
      rw [← Matrix.mulVec_mulVec, linearMap_eq_mulVec]; rfl
    have hMx : ∀ k i, (G_raw *ᵥ z) (Sum.inr (Sum.inl (k, i))) =
        (G_x *ᵥ Matrix.controlTrajectory A B (z ∘ Sum.inl)
          (extendInputZero fun j r ↦ z (Sum.inr (j, r))) (k.1 + 1)) i := fun k i ↦ by
      change ((G_x * M_x (k.1 + 1)) *ᵥ z) i = _
      rw [← Matrix.mulVec_mulVec, linearMap_eq_mulVec]; rfl
    have hMxN_pos : ∀ i, (G_raw *ᵥ z) (Sum.inr (Sum.inr (Sum.inl i))) =
        Matrix.controlTrajectory A B (z ∘ Sum.inl)
          (extendInputZero fun j r ↦ z (Sum.inr (j, r))) N i := fun i ↦ by
      change (M_x N *ᵥ z) i = _
      rw [linearMap_eq_mulVec]; rfl
    have hMxN_neg : ∀ i, (G_raw *ᵥ z) (Sum.inr (Sum.inr (Sum.inr i))) =
        -(Matrix.controlTrajectory A B (z ∘ Sum.inl)
          (extendInputZero fun j r ↦ z (Sum.inr (j, r))) N i) := fun i ↦ by
      change ((-M_x N) *ᵥ z) i = _
      rw [Matrix.neg_mulVec, Pi.neg_apply, linearMap_eq_mulVec]; rfl
    simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Function.comp_apply]
    rw [hrew]
    dsimp only [RowIdx]
    simp only [Sum.forall, Prod.forall, h_raw, hMx₀, hMu, hMx, hMxN_pos, hMxN_neg,
      isDRMPCFeasible_iff, hh_u_j, hh_x_j]
    exact ⟨fun ⟨⟨hx0, hu⟩, ⟨hxj, hxN_le, hxN_ge⟩⟩ ↦
        ⟨hx0, hu, hxj, funext fun i ↦ le_antisymm (hxN_le i) (neg_nonpos.mp (hxN_ge i))⟩,
      fun ⟨hx0, hu, hxj, hxN⟩ ↦
        ⟨⟨hx0, hu⟩, ⟨hxj, fun i ↦ by rw [hxN]; rfl, fun i ↦ by rw [hxN]; simp⟩⟩⟩
  refine ⟨p, G_raw.submatrix e id, h_raw ∘ e, ?_, hmem_poly⟩
  ext x₀
  simp only [mem_drmpcFeasibleSet_iff, Set.mem_image, hmem_poly]
  exact ⟨fun ⟨hx₀, u, hu⟩ ↦ ⟨Sum.elim x₀ fun q ↦ u q.1 q.2, ⟨hx₀, hu⟩, rfl⟩,
    fun ⟨z, ⟨hx₀, hu⟩, hzl⟩ ↦ ⟨hzl ▸ hx₀, fun j r ↦ z (Sum.inr (j, r)), hzl ▸ hu⟩⟩

end DRMPCOptimizationProblem

/-! ### 7. Non-degenerate `Fin 2 → ℝ` DRMPC witness -/

section ConcreteDRMPCWitness

private def drmpcBoxMatrix2 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0

private def drmpcBoxRhs2 (r : ℝ) : Fin 4 → ℝ := fun _ ↦ r

private lemma mem_drmpcBox_iff {r : ℝ} {x : Fin 2 → ℝ} :
    x ∈ Matrix.matrixPolyhedron drmpcBoxMatrix2 (drmpcBoxRhs2 r) ↔ |x 0| ≤ r ∧ |x 1| ≤ r := by
  simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, drmpcBoxMatrix2, drmpcBoxRhs2, Matrix.of_apply, abs_le]
  refine ⟨fun h ↦ ?_, fun ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ i ↦ by fin_cases i <;> simp <;> linarith⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp at h0 h1 h2 h3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Non-vacuity witness on `Fin 2 → ℝ`: concrete system `(A, B)`, non-zero deadbeat gain
sequence `K` of horizon `M = 2` with `Φ_0 ≠ 0`, box constraints `(𝕏, 𝕌, 𝔻)`, and a non-zero
initial state `x₀ ≠ 0` belonging to `drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2`. -/
theorem exists_nonzero_mem_drmpcFeasibleSet_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (𝕏 𝕌 𝔻 : Set (Fin 2 → ℝ)) (x₀ : Fin 2 → ℝ),
      IsDeadbeatGainSeq A B 2 K ∧
        auxSensMatrix A B K ⟨0, Nat.zero_lt_two⟩ ≠ 0 ∧
        (0 : Fin 2 → ℝ) ∈ 𝔻 ∧
        x₀ ≠ 0 ∧
        x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
    if j.1 = 0 then -((1 / 2 : ℝ) • A) else -((1 / 2 : ℝ) • (A ^ 2))
  let 𝕏 := Matrix.matrixPolyhedron drmpcBoxMatrix2 (drmpcBoxRhs2 10)
  let 𝕌 := Matrix.matrixPolyhedron drmpcBoxMatrix2 (drmpcBoxRhs2 10)
  let 𝔻 := Matrix.matrixPolyhedron drmpcBoxMatrix2 (drmpcBoxRhs2 (1 / 4))
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hK : IsDeadbeatGainSeq A B 2 K := by
    rw [isDeadbeatGainSeq_iff, Fin.sum_univ_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K, pow_two] <;> norm_num
  have hPhi0 : auxSensMatrix A B K ⟨0, Nat.zero_lt_two⟩ ≠ 0 := by
    intro hzero; rw [auxSensMatrix_zero] at hzero
    have h00 := congr_fun (congr_fun hzero 0) 0
    simp [A, B, K] at h00; norm_num at h00
  have h0D : (0 : Fin 2 → ℝ) ∈ 𝔻 := by rw [mem_drmpcBox_iff]; norm_num
  have hx₀_ne : x₀ ≠ 0 := by intro hz; have h0 := congr_fun hz 0; simp [x₀] at h0
  refine ⟨A, B, K, 𝕏, 𝕌, 𝔻, x₀, hK, hPhi0, h0D, hx₀_ne,
    by rw [mem_drmpcBox_iff]; simp [x₀], ?_⟩
  let u : Fin 2 → Fin 2 → ℝ := fun j ↦ if j.1 = 0 then ![-1, 0] else 0
  have hstep1 : Matrix.controlTrajectory A B x₀ (extendInputZero u) 1 = 0 := by
    ext i; fin_cases i <;> simp [Matrix.controlTrajectory_succ, A, B, x₀, u]
  have hstep2 : Matrix.controlTrajectory A B x₀ (extendInputZero u) 2 = 0 := by
    rw [Matrix.controlTrajectory_succ, hstep1]; ext i; fin_cases i <;> simp [u]
  have hmulA : ∀ d : Fin 2 → ℝ, (A *ᵥ d) 0 = d 0 + d 1 ∧ (A *ᵥ d) 1 = d 1 := fun d ↦
    ⟨by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
     by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  refine ⟨u, fun j ↦ ?_, fun j ↦ ?_, hstep2⟩
  · fin_cases j
    · change u 0 ∈ tightenedInputSet 𝕌 𝔻 K 0
      rw [tightenedInputSet_zero, mem_drmpcBox_iff]; simp [u]
    · change u 1 ∈ tightenedInputSet 𝕌 𝔻 K 1
      rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 K Nat.zero_lt_two, tightenedInputSet_zero,
        Set.mem_pontryaginDiff_iff]
      rintro _ ⟨d₀, hd₀, rfl⟩
      rw [mem_drmpcBox_iff]
      obtain ⟨hd0, hd1⟩ := mem_drmpcBox_iff.mp hd₀
      obtain ⟨hm0, hm1⟩ := hmulA d₀
      have hu1 : u 1 = 0 := by simp [u]
      have hK0 : K ⟨0, Nat.zero_lt_two⟩ = -((1 / 2 : ℝ) • A) := rfl
      rw [hu1, zero_add, hK0, Matrix.neg_mulVec, Matrix.smul_mulVec]
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, abs_neg, abs_mul, hm0, hm1, habs_half]
      have htri := abs_add_le (d₀ 0) (d₀ 1)
      exact ⟨by linarith, by linarith⟩
  · fin_cases j
    · change Matrix.controlTrajectory A B x₀ (extendInputZero u) 1 ∈
        tightenedStateSet 𝕏 𝔻 A B K 1
      rw [hstep1, tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
      intro d₀ hd₀; rw [mem_drmpcBox_iff]
      obtain ⟨hd0, hd1⟩ := mem_drmpcBox_iff.mp hd₀
      simp only [zero_add]; exact ⟨by linarith, by linarith⟩
    · change Matrix.controlTrajectory A B x₀ (extendInputZero u) 2 ∈
        tightenedStateSet 𝕏 𝔻 A B K 2
      rw [hstep2, tightenedStateSet_succ_succ_of_lt 𝕏 𝔻 A B K (by omega : 0 < 2 - 1),
        tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
      rintro _ ⟨d₁, hd₁, rfl⟩
      rw [Set.mem_pontryaginDiff_iff]
      intro d₀ hd₀; rw [mem_drmpcBox_iff]
      obtain ⟨hd10, hd11⟩ := mem_drmpcBox_iff.mp hd₁
      obtain ⟨hd00, hd01⟩ := mem_drmpcBox_iff.mp hd₀
      obtain ⟨hm0, hm1⟩ := hmulA d₁
      have hPhi0_entry : auxSensMatrix A B K ⟨0, Nat.zero_lt_two⟩ = (1 / 2 : ℝ) • A := by
        rw [auxSensMatrix_zero]; ext r c
        fin_cases r <;> fin_cases c <;> simp [A, B, K] <;> norm_num
      rw [zero_add, hPhi0_entry, Matrix.smul_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm0, hm1]
      have htri := abs_add_le (d₁ 0) (d₁ 1)
      have h1 := abs_add_le ((1 / 2 : ℝ) * (d₁ 0 + d₁ 1)) (d₀ 0)
      have h2 := abs_add_le ((1 / 2 : ℝ) * d₁ 1) (d₀ 1)
      rw [abs_mul, habs_half] at h1 h2
      exact ⟨by linarith, by linarith⟩

end ConcreteDRMPCWitness

end Papers.arxiv_2510_01794
