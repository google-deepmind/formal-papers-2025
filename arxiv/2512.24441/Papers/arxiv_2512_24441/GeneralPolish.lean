module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, "Uniform Continuity
   in Distribution for Borel Transformations of Random Fields", arXiv:2512.24441,
   https://arxiv.org/abs/2512.24441. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24441.SeqSpaceMain

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Polish Space Reduction and Embeddings

Formalization of Section 2 (`prop:2.1`, `prop:2.2`) of Bufetov's paper *Uniform Continuity in
Distribution for Borel Transformations of Random Fields* (`arXiv:2512.24441`), providing the
countable-coordinate reduction used in `Papers/arxiv_2512_24441/MainTheorem.lean` (`thm:main`).

## Main declarations

* `Papers.«arxiv-2512.24441».UltraPt` and `Papers.«arxiv-2512.24441».prop2_1_counterexample`:
  explicit compact ultrametric space refuting the bi-Lipschitz claim in Proposition 2.1
  (`prop:2.1`, lines 200–209), while confirming that a $1$-Lipschitz topological embedding exists.
* `Papers.«arxiv-2512.24441».prop2_1_topological_embedding`: repaired Proposition 2.1 (`prop:2.1`),
  constructing a countable family of $1$-Lipschitz functions inducing a $1$-Lipschitz
  topological embedding of any separable metric space (and in particular any compact subset $K$)
  into $(\mathbb{C}^{\mathbb{N}}, d)$.
* `Papers.«arxiv-2512.24441».prop2_2_isEmbedding`: Proposition 2.2 (`prop:2.2`), proving that
  a Borel map $\tau : V' \to W$ that is uniformly bi-Lipschitz on Borel subsets of arbitrarily
  large measure induces a topological embedding $\tau_* : \mathfrak{N} \to \mathfrak{M}_1(W)$.

## Source correspondence

* Section 2 (`prop:2.1`, `prop:2.2`, lines 198–228)

## Formalization notes

See `README.md#formalization-notes` regarding Proposition 2.1 (`prop:2.1`): a compact
subset $K$ of a Polish space always admits a countable family of $1$-Lipschitz functions inducing
a $1$-Lipschitz topological embedding into $(\mathbb{C}^{\mathbb{N}}, d)$
(`prop2_1_topological_embedding`), but not in general a bi-Lipschitz homeomorphism
(`prop2_1_counterexample`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

attribute [local instance] seqComplexMetricSpace

/-! ### Proposition 2.1 (`prop:2.1`): Counterexample & Repaired Embedding -/

/-- Compact ultrametric space consisting of a root and `2 ^ (m + 1) ^ 3` branches at level `m`,
placed at ultrametric distance `2⁻¹ ^ (m + 1)`. -/
inductive UltraPt : Type
  | root : UltraPt
  | branch (m : ℕ) (j : Fin (2 ^ (m + 1) ^ 3)) : UltraPt
deriving DecidableEq

/-- Ultrametric distance on `UltraPt`. -/
noncomputable def ultraDist : UltraPt → UltraPt → ℝ
  | .root, .root => 0
  | .root, .branch m _ => (2 : ℝ)⁻¹ ^ (m + 1)
  | .branch m _, .root => (2 : ℝ)⁻¹ ^ (m + 1)
  | .branch m₁ j₁, .branch m₂ j₂ =>
    if m₁ = m₂ then (if (j₁ : ℕ) = (j₂ : ℕ) then 0 else (2 : ℝ)⁻¹ ^ (m₁ + 1))
    else max ((2 : ℝ)⁻¹ ^ (m₁ + 1)) ((2 : ℝ)⁻¹ ^ (m₂ + 1))

lemma ultraDist_nonneg (x y : UltraPt) : 0 ≤ ultraDist x y := by
  cases x <;> cases y <;> simp only [ultraDist]
  · exact le_rfl
  · positivity
  · positivity
  · split_ifs
    · exact le_rfl
    · positivity
    · exact le_max_of_le_left (by positivity)

lemma ultraDist_le_one (x y : UltraPt) : ultraDist x y ≤ 1 := by
  cases x <;> cases y <;> simp only [ultraDist]
  · exact zero_le_one
  · exact pow_le_one₀ (by positivity) (by norm_num)
  · exact pow_le_one₀ (by positivity) (by norm_num)
  · split_ifs
    · exact zero_le_one
    · exact pow_le_one₀ (by positivity) (by norm_num)
    · exact max_le (pow_le_one₀ (by positivity) (by norm_num))
        (pow_le_one₀ (by positivity) (by norm_num))

@[simp]
lemma ultraDist_self (x : UltraPt) : ultraDist x x = 0 := by
  cases x <;> simp [ultraDist]

lemma ultraDist_comm (x y : UltraPt) : ultraDist x y = ultraDist y x := by
  cases x with
  | root =>
    cases y <;> simp [ultraDist]
  | branch m₁ j₁ =>
    cases y with
    | root => simp [ultraDist]
    | branch m₂ j₂ =>
      simp only [ultraDist]
      by_cases hm : m₁ = m₂
      · subst hm
        simp only [↓reduceIte, eq_comm]
      · have hm' : m₂ ≠ m₁ := Ne.symm hm
        simp only [hm, hm', ↓reduceIte, max_comm]

lemma eq_of_ultraDist_eq_zero {x y : UltraPt} (h : ultraDist x y = 0) : x = y := by
  cases x with
  | root =>
    cases y with
    | root => rfl
    | branch m j =>
      simp only [ultraDist] at h
      exfalso
      exact (pow_ne_zero (m + 1) (by norm_num)) h
  | branch m₁ j₁ =>
    cases y with
    | root =>
      simp only [ultraDist] at h
      exfalso
      exact (pow_ne_zero (m₁ + 1) (by norm_num)) h
    | branch m₂ j₂ =>
      simp only [ultraDist] at h
      split_ifs at h with hm hj
      · subst hm
        have hj' : j₁ = j₂ := Fin.ext hj
        subst hj'
        rfl
      · exfalso; exact (pow_ne_zero (m₁ + 1) (by norm_num)) h
      · have hpos : (0 : ℝ) < max ((2 : ℝ)⁻¹ ^ (m₁ + 1)) ((2 : ℝ)⁻¹ ^ (m₂ + 1)) :=
          lt_max_of_lt_left (by positivity)
        linarith

lemma ultraDist_ultrametric (x y z : UltraPt) :
    ultraDist x z ≤ max (ultraDist x y) (ultraDist y z) := by
  cases x with
  | root =>
    cases y with
    | root => simp
    | branch m₂ j₂ =>
      cases z with
      | root => simp [ultraDist_nonneg]
      | branch m₃ j₃ =>
        simp only [ultraDist]
        split_ifs with hm hj
        · subst hm; exact le_max_of_le_left le_rfl
        · subst hm; exact le_max_left _ _
        · simp only [le_max_iff]; right; right; exact le_rfl
  | branch m₁ j₁ =>
    cases y with
    | root =>
      cases z with
      | root => simp [ultraDist_nonneg]
      | branch m₃ j₃ =>
        simp only [ultraDist]
        by_cases h13 : m₁ = m₃
        · subst h13
          simp only [↓reduceIte]
          split_ifs
          · exact le_max_of_le_left (by positivity)
          · exact le_max_left _ _
        · simp only [h13, ↓reduceIte]
          exact max_le (le_max_left _ _) (le_max_right _ _)
    | branch m₂ j₂ =>
      cases z with
      | root =>
        simp only [ultraDist]
        split_ifs with hm hj
        · subst hm; exact le_max_of_le_right le_rfl
        · subst hm; exact le_max_left _ _
        · simp only [le_max_iff]; left; left; exact le_rfl
      | branch m₃ j₃ =>
        simp only [ultraDist]
        by_cases h13 : m₁ = m₃
        · subst h13
          simp only [↓reduceIte]
          by_cases hj13 : (j₁ : ℕ) = (j₃ : ℕ)
          · simp only [hj13, ↓reduceIte]
            refine le_max_of_le_left ?_
            split_ifs
            · exact le_rfl
            · positivity
            · exact le_max_of_le_left (by positivity)
          · simp only [hj13, ↓reduceIte]
            by_cases h12 : m₁ = m₂
            · subst h12
              simp only [↓reduceIte]
              by_cases hj12 : (j₁ : ℕ) = (j₂ : ℕ)
              · have hj23 : (j₂ : ℕ) ≠ (j₃ : ℕ) := by omega
                simp only [hj12, hj23, ↓reduceIte]
                exact le_max_right _ _
              · simp only [hj12, ↓reduceIte]
                exact le_max_left _ _
            · have h23 : m₂ ≠ m₁ := Ne.symm h12
              simp only [h12, h23, ↓reduceIte]
              exact le_max_of_le_left (le_max_left _ _)
        · simp only [h13, ↓reduceIte]
          by_cases h12 : m₁ = m₂
          · subst h12
            simp only [h13, ↓reduceIte]
            exact le_max_right _ _
          · simp only [h12, ↓reduceIte]
            by_cases h23 : m₂ = m₃
            · subst h23
              simp only [↓reduceIte]
              exact le_max_left _ _
            · simp only [h23, ↓reduceIte]
              exact max_le (le_max_of_le_left (le_max_left _ _))
                (le_max_of_le_right (le_max_right _ _))

lemma ultraDist_triangle (x y z : UltraPt) :
    ultraDist x z ≤ ultraDist x y + ultraDist y z :=
  (ultraDist_ultrametric x y z).trans
    (max_le (le_add_of_nonneg_right (ultraDist_nonneg y z))
      (le_add_of_nonneg_left (ultraDist_nonneg x y)))

/-- `MetricSpace` instance on `UltraPt`. -/
noncomputable instance : MetricSpace UltraPt where
  dist := ultraDist
  dist_self := ultraDist_self
  dist_comm := ultraDist_comm
  dist_triangle := ultraDist_triangle
  eq_of_dist_eq_zero := eq_of_ultraDist_eq_zero

instance : CompactSpace UltraPt where
  isCompact_univ := by
    classical
    rw [isCompact_iff_finite_subcover]
    intro ι U hU_open hU_cov
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU_cov (mem_univ UltraPt.root))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU_open i₀) UltraPt.root hi₀
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ)⁻¹ ^ M < r :=
      exists_pow_lt_of_lt_one hr (by norm_num)
    let finPts : Finset UltraPt :=
      {UltraPt.root} ∪
        (Finset.range M).biUnion fun m ↦ Finset.univ.image (UltraPt.branch m)
    have hfin_cov : ∀ x ∈ finPts, ∃ i : ι, x ∈ U i :=
      fun x _ ↦ Set.mem_iUnion.mp (hU_cov (mem_univ x))
    choose f hf using hfin_cov
    refine ⟨{i₀} ∪ finPts.attach.image (fun x ↦ f x.1 x.2), fun x _ ↦ ?_⟩
    rw [Set.mem_iUnion]
    cases x with
    | root =>
      exact ⟨i₀, Set.mem_iUnion.mpr ⟨Finset.mem_union_left _ (Finset.mem_singleton_self i₀), hi₀⟩⟩
    | branch m j =>
      by_cases hm : m < M
      · have hmem : UltraPt.branch m j ∈ finPts := by
          simp only [finPts, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inr ⟨m, hm, j, rfl⟩
        refine ⟨f _ hmem, Set.mem_iUnion.mpr ⟨Finset.mem_union_right _ ?_, hf _ hmem⟩⟩
        exact Finset.mem_image.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, rfl⟩
      · refine ⟨i₀, Set.mem_iUnion.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_singleton_self i₀), hball ?_⟩⟩
        rw [Metric.mem_ball]
        have hle : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ M :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        change ultraDist (.branch m j) .root < r
        simp only [ultraDist]
        exact hle.trans_lt hM

/-- **Counterexample to Proposition 2.1 (`prop:2.1`, bi-Lipschitz claim)**: `UltraPt` is a
compact (hence complete and separable) metric space, yet no countable family of $1$-Lipschitz
functions $\varphi_n : \mathrm{UltraPt} \to \mathbb{C}$ induces a bi-Lipschitz embedding into
$(\mathbb{C}^{\mathbb{N}}, d)$. -/
theorem prop2_1_counterexample :
    ¬ ∃ (φ : ℕ → UltraPt → ℂ) (c : ℝ),
      0 < c ∧
      (∀ n : ℕ, LipschitzWith 1 (φ n)) ∧
      (∀ x y : UltraPt, c * dist x y ≤ seqComplexDist (fun n ↦ φ n x) (fun n ↦ φ n y)) := by
  rintro ⟨φ, c, hc, hlip, hbilip⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, (2 : ℝ)⁻¹ ^ k₀ < c / 4 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  let K0 : ℕ := Nat.ceil (16 / c) + 2
  let C1 : ℕ := K0 + k₀ + 6
  let m : ℕ := 4 * C1 + 4 * k₀ + 10
  let L : ℕ := m + 1 + k₀
  let η : ℝ := c * (2 : ℝ)⁻¹ ^ (m + 1) / (4 * (L + 1 : ℝ))
  have hη_pos : 0 < η := by
    unfold η
    positivity
  let B : ℕ := Nat.ceil (4 / η) + 2
  have hB_pos : 0 < B := by positivity
  let bucket1 : ℝ → Fin B := fun r ↦
    ⟨min (Nat.floor ((r + 1) * (B : ℝ) / 2)) (B - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hB_pos Nat.one_pos)⟩
  let bucket : ℂ → Fin B × Fin B := fun z ↦ (bucket1 z.re, bucket1 z.im)
  have hbucket_close1 : ∀ r₁ r₂ : ℝ, -1 ≤ r₁ → r₁ ≤ 1 → -1 ≤ r₂ → r₂ ≤ 1 →
      bucket1 r₁ = bucket1 r₂ → |r₁ - r₂| ≤ η / 2 := by
    intro r₁ r₂ hr₁_lo hr₁_hi hr₂_lo hr₂_hi heq
    have hval : min (Nat.floor ((r₁ + 1) * (B : ℝ) / 2)) (B - 1) =
        min (Nat.floor ((r₂ + 1) * (B : ℝ) / 2)) (B - 1) := congrArg Fin.val heq
    have hB_ge : (4 / η) ≤ (B : ℝ) := by
      calc
        4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
        _ ≤ (B : ℝ) := by
          dsimp only [B]
          push_cast
          linarith
    have h2B_le : 2 / (B : ℝ) ≤ η / 2 := by
      have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
      rw [div_le_div_iff₀ hB_real_pos (by norm_num)]
      have h4 : 4 ≤ η * (B : ℝ) := by
        have h1 := (div_le_iff₀ hη_pos).mp hB_ge
        linarith
      linarith
    have hstep_floor : ∀ r : ℝ, -1 ≤ r → r ≤ 1 →
        ((min (Nat.floor ((r + 1) * (B : ℝ) / 2)) (B - 1) : ℕ) : ℝ) ≤ (r + 1) * (B : ℝ) / 2 ∧
        (r + 1) * (B : ℝ) / 2 ≤
          ((min (Nat.floor ((r + 1) * (B : ℝ) / 2)) (B - 1) : ℕ) : ℝ) + 1 := by
      intro r hr_lo hr_hi
      have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
      have hr1 : 0 ≤ r + 1 := by linarith
      have hnonneg : 0 ≤ (r + 1) * (B : ℝ) / 2 := by positivity
      have hleB : (r + 1) * (B : ℝ) / 2 ≤ (B : ℝ) := by nlinarith
      by_cases htop_case : Nat.floor ((r + 1) * (B : ℝ) / 2) ≤ B - 1
      · have hmin : min (Nat.floor ((r + 1) * (B : ℝ) / 2)) (B - 1) =
            Nat.floor ((r + 1) * (B : ℝ) / 2) := Nat.min_eq_left htop_case
        rw [hmin]
        exact ⟨Nat.floor_le hnonneg, (Nat.lt_floor_add_one _).le⟩
      · push Not at htop_case
        have hmin : min (Nat.floor ((r + 1) * (B : ℝ) / 2)) (B - 1) = B - 1 :=
          Nat.min_eq_right htop_case.le
        rw [hmin, Nat.cast_sub (Nat.one_le_of_lt hB_pos), Nat.cast_one]
        have hgeB1 : (B : ℝ) - 1 ≤ (r + 1) * (B : ℝ) / 2 := by
          have h1 : (B : ℝ) ≤ (Nat.floor ((r + 1) * (B : ℝ) / 2) : ℝ) := by
            exact_mod_cast (show B ≤ Nat.floor ((r + 1) * (B : ℝ) / 2) by omega)
          linarith [Nat.floor_le hnonneg]
        exact ⟨hgeB1, by linarith⟩
    obtain ⟨h1a, h1b⟩ := hstep_floor r₁ hr₁_lo hr₁_hi
    obtain ⟨h2a, h2b⟩ := hstep_floor r₂ hr₂_lo hr₂_hi
    have hval_r : ((min (Nat.floor ((r₁ + 1) * (B : ℝ) / 2)) (B - 1) : ℕ) : ℝ) =
        ((min (Nat.floor ((r₂ + 1) * (B : ℝ) / 2)) (B - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hval
    have hdiff : |(r₁ + 1) * (B : ℝ) / 2 - (r₂ + 1) * (B : ℝ) / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    have hdiff' : |r₁ - r₂| * ((B : ℝ) / 2) ≤ 1 := by
      have heq_alg : (r₁ + 1) * (B : ℝ) / 2 - (r₂ + 1) * (B : ℝ) / 2 =
          (r₁ - r₂) * ((B : ℝ) / 2) := by ring
      have hB2_pos : 0 < (B : ℝ) / 2 := by positivity
      rwa [heq_alg, abs_mul, abs_of_pos hB2_pos] at hdiff
    have hle_2B : |r₁ - r₂| ≤ 2 / (B : ℝ) := by
      rw [le_div_iff₀ hB_real_pos]
      linarith
    exact hle_2B.trans h2B_le
  have hB_pow : B ≤ 2 ^ (2 * m + C1) := by
    have h4η : 4 / η ≤ (K0 : ℝ) * ((m + k₀ + 2 : ℕ) : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) := by
      have hK0 : 16 / c ≤ (K0 : ℝ) := by
        calc
          16 / c ≤ (Nat.ceil (16 / c) : ℝ) := Nat.le_ceil _
          _ ≤ (K0 : ℝ) := by dsimp only [K0]; push_cast; linarith
      have heq_η : 4 / η = (16 / c) * ((L + 1 : ℝ) * (2 : ℝ) ^ (m + 1)) := by
        unfold η
        rw [inv_pow]
        field_simp
        norm_num
      rw [heq_η]
      have hL1 : (L + 1 : ℝ) ≤ ((m + k₀ + 2 : ℕ) : ℝ) := by
        dsimp only [L]
        push_cast
        linarith
      have h2pow : (2 : ℝ) ^ (m + 1) = ((2 ^ (m + 1) : ℕ) : ℝ) := by push_cast; rfl
      rw [h2pow]
      have hprod : (16 / c) * ((L + 1 : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ)) ≤
          (K0 : ℝ) * (((m + k₀ + 2 : ℕ) : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ)) := by
        refine mul_le_mul hK0 (mul_le_mul_of_nonneg_right hL1 (by positivity))
          (by positivity) (by positivity)
      linarith
    have hceil_le : Nat.ceil (4 / η) ≤ K0 * (m + k₀ + 2) * 2 ^ (m + 1) := by
      rw [Nat.ceil_le]
      exact_mod_cast h4η
    have hK0_pow : K0 ≤ 2 ^ K0 := Nat.lt_two_pow_self.le
    have hmk_pow : m + k₀ + 2 ≤ 2 ^ (m + k₀ + 2) := Nat.lt_two_pow_self.le
    calc
      B = Nat.ceil (4 / η) + 2 := rfl
      _ ≤ K0 * (m + k₀ + 2) * 2 ^ (m + 1) + 2 := Nat.add_le_add_right hceil_le 2
      _ ≤ 2 ^ K0 * 2 ^ (m + k₀ + 2) * 2 ^ (m + 1) + 2 ^ 2 := by
          refine Nat.add_le_add ?_ (by norm_num)
          exact Nat.mul_le_mul (Nat.mul_le_mul hK0_pow hmk_pow) le_rfl
      _ ≤ 2 ^ (K0 + (m + k₀ + 2) + (m + 1)) + 2 ^ (K0 + (m + k₀ + 2) + (m + 1)) := by
          rw [← pow_add, ← pow_add]
          refine Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) ?_) _
          omega
      _ = 2 ^ (K0 + (m + k₀ + 2) + (m + 1) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (2 * m + C1) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          dsimp only [C1]
          omega
  have hcard_lt :
      Fintype.card (Fin L → Fin B × Fin B) < Fintype.card (Fin (2 ^ (m + 1) ^ 3)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have h1 : (B * B) ^ L ≤ (2 ^ (2 * m + C1) * 2 ^ (2 * m + C1)) ^ L :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hB_pow hB_pow) L
    have h2 : (2 ^ (2 * m + C1) * 2 ^ (2 * m + C1)) ^ L =
        2 ^ (((2 * m + C1) + (2 * m + C1)) * L) := by
      rw [← pow_add, ← pow_mul]
    rw [h2] at h1
    refine h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_)
    have ha : (2 * m + C1) + (2 * m + C1) ≤ 5 * (m + 1) := by dsimp only [m]; omega
    have hb : L ≤ 2 * (m + 1) := by dsimp only [L, m]; omega
    have hc_prod : ((2 * m + C1) + (2 * m + C1)) * L ≤ 10 * (m + 1) ^ 2 := by nlinarith
    have hd_cube : 11 * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by
      have hm11 : 11 ≤ m + 1 := by dsimp only [m]; omega
      calc
        11 * (m + 1) ^ 2 ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_right _ hm11
        _ = (m + 1) ^ 3 := by ring
    have h10_11 : 10 * (m + 1) ^ 2 < 11 * (m + 1) ^ 2 := by
      have hsq_pos : 0 < (m + 1) ^ 2 := by positivity
      omega
    linarith
  let enc : Fin (2 ^ (m + 1) ^ 3) → (Fin L → Fin B × Fin B) :=
    fun j l ↦ bucket (φ l.1 (.branch m j) - φ l.1 .root)
  obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt
  have hcoord_close : ∀ l : Fin L,
      ‖φ l.1 (.branch m j₁) - φ l.1 (.branch m j₂)‖ ≤ η := by
    intro l
    have hbl : bucket (φ l.1 (.branch m j₁) - φ l.1 .root) =
        bucket (φ l.1 (.branch m j₂) - φ l.1 .root) := congrFun hj_eq l
    have hbound_norm : ∀ j : Fin (2 ^ (m + 1) ^ 3),
        ‖φ l.1 (.branch m j) - φ l.1 .root‖ ≤ 1 := by
      intro j
      have hd : dist (UltraPt.branch m j) .root = ultraDist (.branch m j) .root := rfl
      calc
        ‖φ l.1 (.branch m j) - φ l.1 .root‖
          = dist (φ l.1 (.branch m j)) (φ l.1 .root) := (dist_eq_norm _ _).symm
        _ ≤ (1 : ℝ≥0) * dist (.branch m j : UltraPt) .root := (hlip l.1).dist_le_mul _ _
        _ = ultraDist (.branch m j) .root := by rw [NNReal.coe_one, one_mul, hd]
        _ ≤ 1 := ultraDist_le_one _ _
    have hre1 : -1 ≤ (φ l.1 (.branch m j₁) - φ l.1 .root).re ∧
        (φ l.1 (.branch m j₁) - φ l.1 .root).re ≤ 1 :=
      abs_le.mp ((Complex.abs_re_le_norm _).trans (hbound_norm j₁))
    have him1 : -1 ≤ (φ l.1 (.branch m j₁) - φ l.1 .root).im ∧
        (φ l.1 (.branch m j₁) - φ l.1 .root).im ≤ 1 :=
      abs_le.mp ((Complex.abs_im_le_norm _).trans (hbound_norm j₁))
    have hre2 : -1 ≤ (φ l.1 (.branch m j₂) - φ l.1 .root).re ∧
        (φ l.1 (.branch m j₂) - φ l.1 .root).re ≤ 1 :=
      abs_le.mp ((Complex.abs_re_le_norm _).trans (hbound_norm j₂))
    have him2 : -1 ≤ (φ l.1 (.branch m j₂) - φ l.1 .root).im ∧
        (φ l.1 (.branch m j₂) - φ l.1 .root).im ≤ 1 :=
      abs_le.mp ((Complex.abs_im_le_norm _).trans (hbound_norm j₂))
    have hre_close : |(φ l.1 (.branch m j₁) - φ l.1 .root).re -
        (φ l.1 (.branch m j₂) - φ l.1 .root).re| ≤ η / 2 :=
      hbucket_close1 _ _ hre1.1 hre1.2 hre2.1 hre2.2 (congrArg Prod.fst hbl)
    have him_close : |(φ l.1 (.branch m j₁) - φ l.1 .root).im -
        (φ l.1 (.branch m j₂) - φ l.1 .root).im| ≤ η / 2 :=
      hbucket_close1 _ _ him1.1 him1.2 him2.1 him2.2 (congrArg Prod.snd hbl)
    have hsub : φ l.1 (.branch m j₁) - φ l.1 (.branch m j₂) =
        (φ l.1 (.branch m j₁) - φ l.1 .root) - (φ l.1 (.branch m j₂) - φ l.1 .root) := by ring
    rw [hsub]
    calc
      ‖(φ l.1 (.branch m j₁) - φ l.1 .root) - (φ l.1 (.branch m j₂) - φ l.1 .root)‖
        ≤ |((φ l.1 (.branch m j₁) - φ l.1 .root) -
            (φ l.1 (.branch m j₂) - φ l.1 .root)).re| +
          |((φ l.1 (.branch m j₁) - φ l.1 .root) -
            (φ l.1 (.branch m j₂) - φ l.1 .root)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ η / 2 + η / 2 := by
          simpa [Complex.sub_re, Complex.sub_im] using add_le_add hre_close him_close
      _ = η := add_halves η
  have hseq_lt : seqComplexDist (fun n ↦ φ n (.branch m j₁)) (fun n ↦ φ n (.branch m j₂)) <
      c * dist (UltraPt.branch m j₁) (UltraPt.branch m j₂) := by
    have hsplit := (seqComplexDist_summable (fun n ↦ φ n (.branch m j₁))
      (fun n ↦ φ n (.branch m j₂))).sum_add_tsum_nat_add L
    rw [seqComplexDist_def, ← hsplit]
    have hhead : ∑ i ∈ Finset.range L, (2 : ℝ)⁻¹ ^ (i + 1) *
        ratioOneAdd ‖φ i (.branch m j₁) - φ i (.branch m j₂)‖ ≤ ∑ _i ∈ Finset.range L, η := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      calc
        (2 : ℝ)⁻¹ ^ (i + 1) * ratioOneAdd ‖φ i (.branch m j₁) - φ i (.branch m j₂)‖
          ≤ 1 * ‖φ i (.branch m j₁) - φ i (.branch m j₂)‖ :=
            mul_le_mul (pow_le_one₀ (by positivity) (by norm_num))
              (ratioOneAdd_le_self (norm_nonneg _))
              (ratioOneAdd_nonneg (norm_nonneg _)) zero_le_one
        _ = ‖φ i (.branch m j₁) - φ i (.branch m j₂)‖ := one_mul _
        _ ≤ η := hcoord_close ⟨i, Finset.mem_range.mp hi⟩
    have hhead' : ∑ _i ∈ Finset.range L, η < c * (2 : ℝ)⁻¹ ^ (m + 1) / 4 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [η]
      have hpos_num : 0 < c * (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
      calc
        (L : ℝ) * (c * (2 : ℝ)⁻¹ ^ (m + 1) / (4 * (L + 1 : ℝ)))
          < (L + 1 : ℝ) * (c * (2 : ℝ)⁻¹ ^ (m + 1) / (4 * (L + 1 : ℝ))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = c * (2 : ℝ)⁻¹ ^ (m + 1) / 4 := by field_simp
    have htail : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + L + 1) *
        ratioOneAdd ‖φ (i + L) (.branch m j₁) - φ (i + L) (.branch m j₂)‖ ≤ (2 : ℝ)⁻¹ ^ L := by
      have hs : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (i + 1)) :=
        summable_half_pow_succ.mul_left _
      calc
        ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + L + 1) *
            ratioOneAdd ‖φ (i + L) (.branch m j₁) - φ (i + L) (.branch m j₂)‖
          ≤ ∑' i : ℕ, (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (i + 1) := by
            refine ((seqComplexDist_summable (fun n ↦ φ n (.branch m j₁))
              (fun n ↦ φ n (.branch m j₂))).comp_injective
              (add_left_injective L)).tsum_le_tsum (fun i ↦ ?_) hs
            have hpow : (2 : ℝ)⁻¹ ^ (i + L + 1) = (2 : ℝ)⁻¹ ^ L * (2 : ℝ)⁻¹ ^ (i + 1) := by
              rw [← pow_add]; ring_nf
            rw [hpow, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (by positivity) (ratioOneAdd_le_one (norm_nonneg _)))
              (by positivity)
        _ = (2 : ℝ)⁻¹ ^ L * ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) := tsum_mul_left
        _ = (2 : ℝ)⁻¹ ^ L := by rw [tsum_half_pow_succ, mul_one]
    have htail' : (2 : ℝ)⁻¹ ^ L < c * (2 : ℝ)⁻¹ ^ (m + 1) / 4 := by
      have hpowL : (2 : ℝ)⁻¹ ^ L = (2 : ℝ)⁻¹ ^ k₀ * (2 : ℝ)⁻¹ ^ (m + 1) := by
        dsimp only [L]
        rw [← pow_add]
        ring_nf
      rw [hpowL]
      calc
        (2 : ℝ)⁻¹ ^ k₀ * (2 : ℝ)⁻¹ ^ (m + 1)
          < (c / 4) * (2 : ℝ)⁻¹ ^ (m + 1) :=
            mul_lt_mul_of_pos_right hk₀ (by positivity)
        _ = c * (2 : ℝ)⁻¹ ^ (m + 1) / 4 := by ring
    have hdist_eq : dist (UltraPt.branch m j₁) (UltraPt.branch m j₂) = (2 : ℝ)⁻¹ ^ (m + 1) := by
      change ultraDist (.branch m j₁) (.branch m j₂) = _
      simp [ultraDist, Fin.val_inj.not.mpr hj_ne]
    have hpos_m : 0 < c * (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    rw [hdist_eq]
    linarith [hhead.trans_lt hhead', htail.trans_lt htail', hpos_m]
  exact not_le_of_gt hseq_lt (hbilip (.branch m j₁) (.branch m j₂))

/-- **Repaired Proposition 2.1 (`prop:2.1`)**: Every separable metric space `W` (and hence every
compact subset `K ⊆ W`) admits a countable family of $1$-Lipschitz functions `φ_n : W → ℂ`
whose coordinate map `x ↦ (φ_n(x))_{n ∈ ℕ}` is $1$-Lipschitz, injective on `W`, and a
topological embedding on any compact subset `K ⊆ W`. -/
theorem prop2_1_topological_embedding {W : Type*} [MetricSpace W]
    [TopologicalSpace.SeparableSpace W]
    {K : Set W} (hK : IsCompact K) :
    ∃ φ : ℕ → W → ℂ,
      (∀ n : ℕ, LipschitzWith 1 (φ n)) ∧
      LipschitzWith 1 (fun x : W ↦ fun n : ℕ ↦ φ n x) ∧
      Function.Injective (fun x : W ↦ fun n : ℕ ↦ φ n x) ∧
      Topology.IsEmbedding (fun x : K ↦ (fun n : ℕ ↦ φ n x.1)) := by
  by_cases hne : Nonempty W
  · obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq W
    let φ : ℕ → W → ℂ := fun n x ↦ ((dist x (w n) : ℝ) : ℂ)
    have hlip_n : ∀ n : ℕ, LipschitzWith 1 (φ n) := by
      intro n
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_dist_sub_le x y (w n)
    have hlip_all : LipschitzWith 1 (fun x : W ↦ fun n : ℕ ↦ φ n x) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul]
      change seqComplexDist (fun n ↦ φ n x) (fun n ↦ φ n y) ≤ dist x y
      rw [seqComplexDist_def]
      calc
        ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * ratioOneAdd ‖φ l x - φ l y‖
          ≤ ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) * dist x y := by
            refine (seqComplexDist_summable (fun n ↦ φ n x) (fun n ↦ φ n y)).tsum_le_tsum
              (fun l ↦ ?_) (summable_half_pow_succ.mul_right _)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hlip_l : ‖φ l x - φ l y‖ ≤ dist x y := by
              rw [← Complex.dist_eq]
              simpa [NNReal.coe_one, one_mul] using (hlip_n l).dist_le_mul x y
            exact (ratioOneAdd_le_self (norm_nonneg _)).trans hlip_l
        _ = (∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1)) * dist x y := tsum_mul_right
        _ = dist x y := by rw [tsum_half_pow_succ, one_mul]
    have hinj : Function.Injective (fun x : W ↦ fun n : ℕ ↦ φ n x) := by
      intro x y hxy
      refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp
        (hw.closure_eq ▸ mem_univ x) (ε / 2) (half_pos hε)
      have hdist_eq : dist x (w n) = dist y (w n) := by
        have h1 : φ n x = φ n y := congrFun hxy n
        exact Complex.ofReal_injective h1
      calc
        dist x y ≤ dist x (w n) + dist (w n) y := dist_triangle x (w n) y
        _ = dist x (w n) + dist x (w n) := by rw [dist_comm (w n) y, hdist_eq]
        _ ≤ ε / 2 + ε / 2 := add_le_add hn.le hn.le
        _ = ε := add_halves ε
    have hcpt : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hemb : Topology.IsEmbedding (fun x : K ↦ (fun n : ℕ ↦ φ n x.1)) :=
      ((hlip_all.continuous.comp continuous_subtype_val).isClosedEmbedding
        (hinj.comp Subtype.val_injective)).isEmbedding
    exact ⟨φ, hlip_n, hlip_all, hinj, hemb⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨fun _ _ ↦ 0, fun _ ↦ (LipschitzWith.const (0 : ℂ)).weaken zero_le_one,
      (LipschitzWith.const _).weaken zero_le_one, fun x ↦ False.elim (hne.false x), ?_⟩
    have hemp : IsEmpty K := ⟨fun x ↦ hne.false x.1⟩
    exact ((continuous_of_discreteTopology).isClosedEmbedding
      (fun x ↦ False.elim (hemp.false x))).isEmbedding

/-! ### Proposition 2.2 (`prop:2.2`) -/

/-- **Proposition 2.2 (`prop:2.2`)**: Let $V$ and $W$ be separable metric spaces, $V' \subset V$
and $\mathfrak{N} \subset \mathfrak{M}_1(V)$ Borel subsets with $\eta(V') = 1$ for all
$\eta \in \mathfrak{N}$, and $\tau : V' \to W$ a Borel map. If for every $\varepsilon > 0$
there exist $R \ge 1$ and a Borel set $V(\varepsilon) \subset V'$ with
$\sup_{\eta \in \mathfrak{N}} \eta(V' \setminus V(\varepsilon)) < \varepsilon$ on which $\tau$
is $R$-bi-Lipschitz, then $\tau_* : \mathfrak{N} \to \mathfrak{M}_1(W)$ is a topological
embedding onto its image. -/
theorem prop2_2_isEmbedding {V W : Type*} [MetricSpace V] [TopologicalSpace.SeparableSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] [BorelSpace V]
    [MetricSpace W] [TopologicalSpace.SeparableSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] [BorelSpace W]
    {V' : Set V} (hV' : MeasurableSet V')
    {𝔑 : Set (ProbabilityMeasure V)} (h𝔑V' : ∀ η ∈ 𝔑, (η : Measure V) V' = 1)
    {τ : V' → W} (hτ : Measurable τ)
    (hbilip : ∀ {ε : ℝ}, 0 < ε →
      ∃ (R : ℝ) (Vε : Set V) (hVεV' : Vε ⊆ V'),
        1 ≤ R ∧ MeasurableSet Vε ∧
        (∀ η : 𝔑, (η.1 : Measure V).real (V' \ Vε) < ε) ∧
        (∀ (x : V) (hx : x ∈ Vε) (y : V) (hy : y ∈ Vε),
          R⁻¹ * dist x y ≤ dist (τ ⟨x, hVεV' hx⟩) (τ ⟨y, hVεV' hy⟩) ∧
          dist (τ ⟨x, hVεV' hx⟩) (τ ⟨y, hVεV' hy⟩) ≤ R * dist x y)) :
    Topology.IsEmbedding
      (fun η : 𝔑 ↦ (restrictToSubtype hV' η.1 (h𝔑V' η.1 η.2)).map τ) := by
  let f : 𝔑 → ProbabilityMeasure W :=
    fun η ↦ (restrictToSubtype hV' η.1 (h𝔑V' η.1 η.2)).map τ
  let instLPV := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := V)
  let instLPW := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := W)
  let eV := LevyProkhorov.probabilityMeasureHomeomorph (Ω := V)
  let eW := LevyProkhorov.probabilityMeasureHomeomorph (Ω := W)
  have hcont : Continuous f := by
    rw [← eW.comp_continuous_iff]
    rw [continuous_iff_continuousAt]
    intro η₀
    rw [continuousAt_def]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    let ε : ℝ := min (r / 6) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    obtain ⟨R, Vε, hVεV', hR1, hVε_meas, htail, hlip⟩ := hbilip hε_pos
    have hR_pos : 0 < R := by linarith
    let δ : ℝ := min (r / (4 * R)) (r / 6)
    have hδ_pos : 0 < δ := lt_min (div_pos hr (by positivity)) (by linarith)
    have hopen : IsOpen {η : 𝔑 | levyProkhorovDist (η.1 : Measure V) (η₀.1 : Measure V) < δ} := by
      have h1 : IsOpen
          {P : ProbabilityMeasure V | levyProkhorovDist (P : Measure V) (η₀.1 : Measure V) < δ} :=
        (@Metric.isOpen_ball _ instLPV.toPseudoMetricSpace (eV η₀.1) δ).preimage eV.continuous
      exact h1.preimage continuous_subtype_val
    have hmem : {η : 𝔑 | levyProkhorovDist (η.1 : Measure V) (η₀.1 : Measure V) < δ} ∈ 𝓝 η₀ :=
      hopen.mem_nhds (by simpa [levyProkhorovDist_self] using hδ_pos)
    refine mem_of_superset hmem fun η hη ↦ hrU ?_
    simp only [mem_ofPred_eq] at hη
    rw [Metric.mem_ball]
    change levyProkhorovDist (f η : Measure W) (f η₀ : Measure W) < r
    have hstep : ∀ (κ₁ κ₂ : 𝔑),
        levyProkhorovDist (κ₁.1 : Measure V) (κ₂.1 : Measure V) < δ →
        ∀ B : Set W, MeasurableSet B →
          (f κ₁ : Measure W) B ≤
            (f κ₂ : Measure W) (Metric.thickening (r / 2) B) + ENNReal.ofReal (r / 2) := by
      intro κ₁ κ₂ hκ B hB
      let A : Set V := Vε ∩ (Subtype.val '' (τ ⁻¹' B))
      have hA_meas : MeasurableSet A := by
        have heqA' : A = Subtype.val '' ((Subtype.val ⁻¹' Vε) ∩ (τ ⁻¹' B)) := by
          ext x
          simp only [A, mem_inter_iff, mem_image, mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          constructor
          · rintro ⟨hxVε, hxV', hxB⟩; exact ⟨hxV', hxVε, hxB⟩
          · rintro ⟨hxV', hxVε, hxB⟩; exact ⟨hxVε, hxV', hxB⟩
        rw [heqA']
        exact hV'.subtype_image
          ((measurable_subtype_coe hVε_meas).inter (hτ hB))
      have hsub1 : (Subtype.val : V' → V) '' (τ ⁻¹' B) ⊆ A ∪ (V' \ Vε) := by
        rintro x ⟨⟨x, hxV'⟩, hxB, rfl⟩
        by_cases hxVε : x ∈ Vε
        · exact Or.inl ⟨hxVε, ⟨⟨x, hxV'⟩, hxB, rfl⟩⟩
        · exact Or.inr ⟨hxV', hxVε⟩
      have hsub2 : Metric.thickening δ A ∩ Vε ⊆
          (Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening (r / 2) B) := by
        rintro y ⟨hy_th, hyVε⟩
        rw [Metric.mem_thickening_iff] at hy_th
        obtain ⟨x, ⟨hxVε, ⟨⟨x', hxV'⟩, hxB, rfl⟩⟩, hyx⟩ := hy_th
        refine ⟨⟨y, hVεV' hyVε⟩, ?_, rfl⟩
        rw [mem_preimage, Metric.mem_thickening_iff]
        refine ⟨τ ⟨x', hxV'⟩, hxB, ?_⟩
        calc
          dist (τ ⟨y, hVεV' hyVε⟩) (τ ⟨x', hxV'⟩)
            ≤ R * dist y x' := (hlip y hyVε x' hxVε).2
          _ < R * δ := mul_lt_mul_of_pos_left hyx hR_pos
          _ ≤ R * (r / (4 * R)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hR_pos.le
          _ = r / 4 := by field_simp
          _ < r / 2 := by linarith
      have htail1 : (κ₁.1 : Measure V) (V' \ Vε) ≤ ENNReal.ofReal ε := by
        have h1 := ENNReal.ofReal_le_ofReal (htail κ₁).le
        rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      have htail2 : (κ₂.1 : Measure V) (V' \ Vε) ≤ ENNReal.ofReal ε := by
        have h1 := ENNReal.ofReal_le_ofReal (htail κ₂).le
        rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      have hlp_edist : levyProkhorovEDist (κ₁.1 : Measure V) (κ₂.1 : Measure V) <
          ENNReal.ofReal δ := by
        have h1 : ENNReal.ofReal (levyProkhorovDist (κ₁.1 : Measure V) (κ₂.1 : Measure V)) <
            ENNReal.ofReal δ :=
          (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hκ
        rwa [levyProkhorovDist, ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)] at h1
      have hA_le : (κ₁.1 : Measure V) A ≤
          (κ₂.1 : Measure V) (Metric.thickening δ A) + ENNReal.ofReal δ := by
        simpa [ENNReal.toReal_ofReal hδ_pos.le] using
          left_measure_le_of_levyProkhorovEDist_lt hlp_edist hA_meas
      have hf1 : (f κ₁ : Measure W) B =
          (κ₁.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' B)) := by
        dsimp only [f]
        rw [ProbabilityMeasure.map_apply' _ hτ.aemeasurable hB, restrictToSubtype_toMeasure]
        exact Measure.comap_apply _ Subtype.val_injective
          (fun s hs ↦ hV'.subtype_image hs) _ (hτ hB)
      have hf2 : (f κ₂ : Measure W) (Metric.thickening (r / 2) B) =
          (κ₂.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening (r / 2) B)) := by
        dsimp only [f]
        rw [ProbabilityMeasure.map_apply' _ hτ.aemeasurable Metric.isOpen_thickening.measurableSet,
          restrictToSubtype_toMeasure]
        exact Measure.comap_apply _ Subtype.val_injective
          (fun s hs ↦ hV'.subtype_image hs) _ (hτ Metric.isOpen_thickening.measurableSet)
      have hV'c : (κ₂.1 : Measure V) V'ᶜ = 0 := by
        rw [prob_compl_eq_one_sub hV', h𝔑V' κ₂.1 κ₂.2, tsub_self]
      have hth_split : (κ₂.1 : Measure V) (Metric.thickening δ A) ≤
          (κ₂.1 : Measure V) (Metric.thickening δ A ∩ Vε) + ENNReal.ofReal ε := by
        have hsub3 : Metric.thickening δ A ⊆ (Metric.thickening δ A ∩ Vε) ∪ (V' \ Vε) ∪ V'ᶜ := by
          intro y hy
          by_cases hyV' : y ∈ V'
          · by_cases hyVε : y ∈ Vε
            · exact Or.inl (Or.inl ⟨hy, hyVε⟩)
            · exact Or.inl (Or.inr ⟨hyV', hyVε⟩)
          · exact Or.inr hyV'
        calc
          (κ₂.1 : Measure V) (Metric.thickening δ A)
            ≤ (κ₂.1 : Measure V) ((Metric.thickening δ A ∩ Vε) ∪ (V' \ Vε) ∪ V'ᶜ) :=
              measure_mono hsub3
          _ ≤ (κ₂.1 : Measure V) (Metric.thickening δ A ∩ Vε) +
                (κ₂.1 : Measure V) (V' \ Vε) + (κ₂.1 : Measure V) V'ᶜ :=
              (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
          _ ≤ (κ₂.1 : Measure V) (Metric.thickening δ A ∩ Vε) + ENNReal.ofReal ε + 0 :=
              add_le_add (add_le_add le_rfl htail2) hV'c.le
          _ = (κ₂.1 : Measure V) (Metric.thickening δ A ∩ Vε) + ENNReal.ofReal ε := add_zero _
      have hsum_le : ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε ≤
          ENNReal.ofReal (r / 2) := by
        rw [← ENNReal.ofReal_add hε_pos.le hδ_pos.le,
          ← ENNReal.ofReal_add (add_nonneg hε_pos.le hδ_pos.le) hε_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hε_r6 : ε ≤ r / 6 := min_le_left _ _
        have hδ_r6 : δ ≤ r / 6 := min_le_right _ _
        linarith
      rw [hf1, hf2]
      calc
        (κ₁.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' B))
          ≤ (κ₁.1 : Measure V) (A ∪ (V' \ Vε)) := measure_mono hsub1
        _ ≤ (κ₁.1 : Measure V) A + (κ₁.1 : Measure V) (V' \ Vε) := measure_union_le _ _
        _ ≤ ((κ₂.1 : Measure V) (Metric.thickening δ A) + ENNReal.ofReal δ) + ENNReal.ofReal ε :=
            add_le_add hA_le htail1
        _ ≤ ((κ₂.1 : Measure V) (Metric.thickening δ A ∩ Vε) + ENNReal.ofReal ε +
              ENNReal.ofReal δ) + ENNReal.ofReal ε :=
            add_le_add (add_le_add hth_split le_rfl) le_rfl
        _ ≤ (κ₂.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening (r / 2) B)) +
              (ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε) := by
            have hm := measure_mono (μ := (κ₂.1 : Measure V)) hsub2
            calc
              (κ₂.1 : Measure V) (Metric.thickening δ A ∩ Vε) + ENNReal.ofReal ε +
                  ENNReal.ofReal δ + ENNReal.ofReal ε
                = (κ₂.1 : Measure V) (Metric.thickening δ A ∩ Vε) +
                    (ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε) := by
                  simp only [add_assoc]
              _ ≤ (κ₂.1 : Measure V) ((Subtype.val : V' → V) ''
                    (τ ⁻¹' Metric.thickening (r / 2) B)) +
                    (ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε) :=
                  add_le_add hm le_rfl
        _ ≤ (κ₂.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening (r / 2) B)) +
              ENNReal.ofReal (r / 2) := add_le_add le_rfl hsum_le
    have hed :
        levyProkhorovEDist (f η : Measure W) (f η₀ : Measure W) ≤ ENNReal.ofReal (r / 2) := by
      refine levyProkhorovEDist_le_of_forall _ _ _ fun δ' B hδ' _ hB ↦ ?_
      rcases eq_top_or_lt_top δ' with rfl | htop
      · exact ⟨by simp only [add_top, le_top], by simp only [add_top, le_top]⟩
      have hr2_lt : r / 2 < δ'.toReal := by
        have h1 := hδ'
        rwa [← ENNReal.ofReal_toReal htop.ne,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr).le] at h1
      have hth_sub : Metric.thickening (r / 2) B ⊆ Metric.thickening δ'.toReal B :=
        Metric.thickening_mono hr2_lt.le B
      refine ⟨?_, ?_⟩
      · exact (hstep η η₀ hη B hB).trans
          (add_le_add (measure_mono hth_sub) hδ'.le)
      · exact (hstep η₀ η (by rwa [levyProkhorovDist_comm]) B hB).trans
          (add_le_add (measure_mono hth_sub) hδ'.le)
    have hlp_le : levyProkhorovDist (f η : Measure W) (f η₀ : Measure W) ≤ r / 2 :=
      ENNReal.toReal_le_of_le_ofReal (half_pos hr).le hed
    exact hlp_le.trans_lt (half_lt_self hr)
  let instW : MetricSpace (ProbabilityMeasure W) :=
    MetricSpace.induced LevyProkhorov.ofMeasure
      (fun _ _ h ↦ congrArg LevyProkhorov.toMeasure h) instLPW
  let instSubV : MetricSpace 𝔑 := MetricSpace.induced (fun η : 𝔑 ↦ eV η.1)
    (fun _ _ h ↦ Subtype.ext (eV.injective h)) instLPV
  have htopV : (instTopologicalSpaceSubtype : TopologicalSpace 𝔑) =
      instSubV.toUniformSpace.toTopologicalSpace := by
    have hemb_eV : Topology.IsEmbedding (fun η : 𝔑 ↦ eV η.1) :=
      eV.isEmbedding.comp Topology.IsEmbedding.subtypeVal
    exact hemb_eV.eq_induced
  have htopW : (ProbabilityMeasure.instTopologicalSpace : TopologicalSpace (ProbabilityMeasure W)) =
      instW.toUniformSpace.toTopologicalSpace :=
    eW.isInducing.1
  have hinv_bound : ∀ (η₀ : 𝔑) {r : ℝ}, 0 < r →
      ∃ δ > 0, ∀ η : 𝔑,
        levyProkhorovDist (f η : Measure W) (f η₀ : Measure W) < δ →
        levyProkhorovDist (η.1 : Measure V) (η₀.1 : Measure V) < r := by
    intro η₀ r hr
    let ε : ℝ := min (r / 6) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    obtain ⟨R, Vε, hVεV', hR1, hVε_meas, htail, hlip⟩ := hbilip hε_pos
    have hR_pos : 0 < R := by linarith
    let δ : ℝ := min (r / (4 * R)) (r / 6)
    have hδ_pos : 0 < δ := lt_min (div_pos hr (by positivity)) (by linarith)
    refine ⟨δ, hδ_pos, fun η hη ↦ ?_⟩
    have hed : levyProkhorovEDist (η.1 : Measure V) (η₀.1 : Measure V) ≤
        ENNReal.ofReal (r / 2) := by
      refine levyProkhorovEDist_le_of_forall _ _ _ fun δ' A hδ' _ hA ↦ ?_
      rcases eq_top_or_lt_top δ' with rfl | htop
      · exact ⟨by simp only [add_top, le_top], by simp only [add_top, le_top]⟩
      have hr2_lt : r / 2 < δ'.toReal := by
        have h1 := hδ'
        rwa [← ENNReal.ofReal_toReal htop.ne,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr).le] at h1
      have hth_sub : Metric.thickening (r / 2) A ⊆ Metric.thickening δ'.toReal A :=
        Metric.thickening_mono hr2_lt.le A
      have hstep_inv : ∀ (κ₁ κ₂ : 𝔑),
          levyProkhorovDist (f κ₁ : Measure W) (f κ₂ : Measure W) < δ →
          (κ₁.1 : Measure V) A ≤
            (κ₂.1 : Measure V) (Metric.thickening (r / 2) A) + ENNReal.ofReal (r / 2) := by
        intro κ₁ κ₂ hκ
        let ρ : ℝ := r / (4 * R)
        have hρ_pos : 0 < ρ := div_pos hr (by positivity)
        let B : Set W := Metric.thickening ρ (τ '' (Subtype.val ⁻¹' (A ∩ Vε)))
        have hB_meas : MeasurableSet B := Metric.isOpen_thickening.measurableSet
        have hsubA : A ∩ Vε ⊆ (Subtype.val : V' → V) '' (τ ⁻¹' B) := by
          rintro x ⟨hxA, hxVε⟩
          refine ⟨⟨x, hVεV' hxVε⟩, ?_, rfl⟩
          rw [mem_preimage, Metric.mem_thickening_iff]
          exact ⟨τ ⟨x, hVεV' hxVε⟩, ⟨⟨x, hVεV' hxVε⟩, ⟨hxA, hxVε⟩, rfl⟩, by simpa using hρ_pos⟩
        have hsubB : (Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening δ B) ∩ Vε ⊆
            Metric.thickening (r / 2) A := by
          rintro y ⟨⟨⟨y', hyV'⟩, hyB, rfl⟩, hyVε⟩
          rw [mem_preimage, Metric.mem_thickening_iff] at hyB
          obtain ⟨z, hzB, hyz⟩ := hyB
          rw [Metric.mem_thickening_iff] at hzB
          obtain ⟨w, ⟨⟨x, hxV'⟩, ⟨hxA, hxVε⟩, rfl⟩, hzw⟩ := hzB
          rw [Metric.mem_thickening_iff]
          refine ⟨x, hxA, ?_⟩
          have hdistW : dist (τ ⟨y', hVεV' hyVε⟩) (τ ⟨x, hxV'⟩) < δ + ρ :=
            (dist_triangle _ z _).trans_lt (add_lt_add hyz hzw)
          have hbi := (hlip y' hyVε x hxVε).1
          have hmul : dist y' x ≤ R * dist (τ ⟨y', hVεV' hyVε⟩) (τ ⟨x, hxV'⟩) := by
            have h1 := mul_le_mul_of_nonneg_left hbi hR_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
          calc
            dist y' x ≤ R * dist (τ ⟨y', hVεV' hyVε⟩) (τ ⟨x, hxV'⟩) := hmul
            _ < R * (δ + ρ) := mul_lt_mul_of_pos_left hdistW hR_pos
            _ ≤ R * (r / (4 * R) + r / (4 * R)) :=
                mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) le_rfl) hR_pos.le
            _ = r / 2 := by field_simp; norm_num
        have htail1 : (κ₁.1 : Measure V) (V' \ Vε) ≤ ENNReal.ofReal ε := by
          have h1 := ENNReal.ofReal_le_ofReal (htail κ₁).le
          rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
        have htail2 : (κ₂.1 : Measure V) (V' \ Vε) ≤ ENNReal.ofReal ε := by
          have h1 := ENNReal.ofReal_le_ofReal (htail κ₂).le
          rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
        have hV'c1 : (κ₁.1 : Measure V) V'ᶜ = 0 := by
          rw [prob_compl_eq_one_sub hV', h𝔑V' κ₁.1 κ₁.2, tsub_self]
        have hV'c2 : (κ₂.1 : Measure V) V'ᶜ = 0 := by
          rw [prob_compl_eq_one_sub hV', h𝔑V' κ₂.1 κ₂.2, tsub_self]
        have hlp_f : levyProkhorovEDist (f κ₁ : Measure W) (f κ₂ : Measure W) <
            ENNReal.ofReal δ := by
          have h1 : ENNReal.ofReal (levyProkhorovDist (f κ₁ : Measure W) (f κ₂ : Measure W)) <
              ENNReal.ofReal δ :=
            (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hκ
          rwa [levyProkhorovDist, ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)] at h1
        have hB_le : (f κ₁ : Measure W) B ≤
            (f κ₂ : Measure W) (Metric.thickening δ B) + ENNReal.ofReal δ := by
          simpa [ENNReal.toReal_ofReal hδ_pos.le] using
            left_measure_le_of_levyProkhorovEDist_lt hlp_f hB_meas
        have hf1 : (f κ₁ : Measure W) B =
            (κ₁.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' B)) := by
          dsimp only [f]
          rw [ProbabilityMeasure.map_apply' _ hτ.aemeasurable hB_meas, restrictToSubtype_toMeasure]
          exact Measure.comap_apply _ Subtype.val_injective
            (fun s hs ↦ hV'.subtype_image hs) _ (hτ hB_meas)
        have hf2 : (f κ₂ : Measure W) (Metric.thickening δ B) =
            (κ₂.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening δ B)) := by
          dsimp only [f]
          rw [ProbabilityMeasure.map_apply' _ hτ.aemeasurable
            Metric.isOpen_thickening.measurableSet, restrictToSubtype_toMeasure]
          exact Measure.comap_apply _ Subtype.val_injective
            (fun s hs ↦ hV'.subtype_image hs) _ (hτ Metric.isOpen_thickening.measurableSet)
        have hsplitA : (κ₁.1 : Measure V) A ≤
            (κ₁.1 : Measure V) (A ∩ Vε) + ENNReal.ofReal ε := by
          have hsub1 : A ⊆ (A ∩ Vε) ∪ (V' \ Vε) ∪ V'ᶜ := by
            intro x hx
            by_cases hxV' : x ∈ V'
            · by_cases hxVε : x ∈ Vε
              · exact Or.inl (Or.inl ⟨hx, hxVε⟩)
              · exact Or.inl (Or.inr ⟨hxV', hxVε⟩)
            · exact Or.inr hxV'
          calc
            (κ₁.1 : Measure V) A
              ≤ (κ₁.1 : Measure V) ((A ∩ Vε) ∪ (V' \ Vε) ∪ V'ᶜ) := measure_mono hsub1
            _ ≤ (κ₁.1 : Measure V) (A ∩ Vε) + (κ₁.1 : Measure V) (V' \ Vε) +
                  (κ₁.1 : Measure V) V'ᶜ :=
                (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
            _ ≤ (κ₁.1 : Measure V) (A ∩ Vε) + ENNReal.ofReal ε + 0 :=
                add_le_add (add_le_add le_rfl htail1) hV'c1.le
            _ = (κ₁.1 : Measure V) (A ∩ Vε) + ENNReal.ofReal ε := add_zero _
        have hsplitB :
            (κ₂.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening δ B)) ≤
            (κ₂.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening δ B) ∩ Vε) +
              ENNReal.ofReal ε := by
          have hsub2 : (Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening δ B) ⊆
              ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening δ B) ∩ Vε) ∪ (V' \ Vε) ∪ V'ᶜ := by
            intro y hy
            by_cases hyV' : y ∈ V'
            · by_cases hyVε : y ∈ Vε
              · exact Or.inl (Or.inl ⟨hy, hyVε⟩)
              · exact Or.inl (Or.inr ⟨hyV', hyVε⟩)
            · exact Or.inr hyV'
          calc
            (κ₂.1 : Measure V) ((Subtype.val : V' → V) '' (τ ⁻¹' Metric.thickening δ B))
              ≤ (κ₂.1 : Measure V) (((Subtype.val : V' → V) ''
                  (τ ⁻¹' Metric.thickening δ B) ∩ Vε) ∪ (V' \ Vε) ∪ V'ᶜ) :=
                measure_mono hsub2
            _ ≤ (κ₂.1 : Measure V) ((Subtype.val : V' → V) ''
                  (τ ⁻¹' Metric.thickening δ B) ∩ Vε) +
                  (κ₂.1 : Measure V) (V' \ Vε) + (κ₂.1 : Measure V) V'ᶜ :=
                (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
            _ ≤ (κ₂.1 : Measure V) ((Subtype.val : V' → V) ''
                  (τ ⁻¹' Metric.thickening δ B) ∩ Vε) + ENNReal.ofReal ε + 0 :=
                add_le_add (add_le_add le_rfl htail2) hV'c2.le
            _ = (κ₂.1 : Measure V) ((Subtype.val : V' → V) ''
                  (τ ⁻¹' Metric.thickening δ B) ∩ Vε) + ENNReal.ofReal ε := add_zero _
        have hsum_le : ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε ≤
            ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_add hε_pos.le hδ_pos.le,
            ← ENNReal.ofReal_add (add_nonneg hε_pos.le hδ_pos.le) hε_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hε_r6 : ε ≤ r / 6 := min_le_left _ _
          have hδ_r6 : δ ≤ r / 6 := min_le_right _ _
          linarith
        calc
          (κ₁.1 : Measure V) A
            ≤ (κ₁.1 : Measure V) (A ∩ Vε) + ENNReal.ofReal ε := hsplitA
          _ ≤ (f κ₁ : Measure W) B + ENNReal.ofReal ε := by
              rw [hf1]
              exact add_le_add (measure_mono hsubA) le_rfl
          _ ≤ ((f κ₂ : Measure W) (Metric.thickening δ B) + ENNReal.ofReal δ) +
                ENNReal.ofReal ε := add_le_add hB_le le_rfl
          _ ≤ ((κ₂.1 : Measure V) ((Subtype.val : V' → V) ''
                (τ ⁻¹' Metric.thickening δ B) ∩ Vε) + ENNReal.ofReal ε +
                ENNReal.ofReal δ) + ENNReal.ofReal ε := by
              rw [hf2]
              exact add_le_add (add_le_add hsplitB le_rfl) le_rfl
          _ ≤ (κ₂.1 : Measure V) (Metric.thickening (r / 2) A) +
                (ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε) := by
              have hm := measure_mono (μ := (κ₂.1 : Measure V)) hsubB
              calc
                (κ₂.1 : Measure V) ((Subtype.val : V' → V) ''
                    (τ ⁻¹' Metric.thickening δ B) ∩ Vε) + ENNReal.ofReal ε +
                    ENNReal.ofReal δ + ENNReal.ofReal ε
                  = (κ₂.1 : Measure V) ((Subtype.val : V' → V) ''
                      (τ ⁻¹' Metric.thickening δ B) ∩ Vε) +
                      (ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε) := by
                    simp only [add_assoc]
                _ ≤ (κ₂.1 : Measure V) (Metric.thickening (r / 2) A) +
                      (ENNReal.ofReal ε + ENNReal.ofReal δ + ENNReal.ofReal ε) :=
                    add_le_add hm le_rfl
          _ ≤ (κ₂.1 : Measure V) (Metric.thickening (r / 2) A) + ENNReal.ofReal (r / 2) :=
              add_le_add le_rfl hsum_le
      refine ⟨?_, ?_⟩
      · exact (hstep_inv η η₀ hη).trans (add_le_add (measure_mono hth_sub) hδ'.le)
      · exact (hstep_inv η₀ η (by rwa [levyProkhorovDist_comm])).trans
          (add_le_add (measure_mono hth_sub) hδ'.le)
    have hlp_le : levyProkhorovDist (η.1 : Measure V) (η₀.1 : Measure V) ≤ r / 2 :=
      ENNReal.toReal_le_of_le_ofReal (half_pos hr).le hed
    exact hlp_le.trans_lt (half_lt_self hr)
  have hind : Topology.IsInducing f := by
    rw [Topology.isInducing_iff_nhds]
    intro η₀
    refine le_antisymm hcont.continuousAt.tendsto.le_comap fun s hs ↦ ?_
    have hnhdsV : (𝓝 η₀ : Filter 𝔑) = @nhds 𝔑 instSubV.toUniformSpace.toTopologicalSpace η₀ := by
      congr 1
    rw [hnhdsV] at hs
    obtain ⟨r, hr, hr_sub⟩ :=
      (@Metric.nhds_basis_ball 𝔑 instSubV.toPseudoMetricSpace η₀).mem_iff.mp hs
    obtain ⟨δ, hδ, hstep⟩ := hinv_bound η₀ hr
    refine Filter.mem_comap.mpr ⟨@Metric.ball (ProbabilityMeasure W) instW.toPseudoMetricSpace
      (f η₀) δ, ?_, fun η hη ↦ hr_sub ?_⟩
    · have hnhdsW : (𝓝 (f η₀) : Filter (ProbabilityMeasure W)) =
          @nhds (ProbabilityMeasure W) instW.toUniformSpace.toTopologicalSpace (f η₀) := by
        congr 1
      rw [hnhdsW]
      exact (@Metric.ball_mem_nhds (ProbabilityMeasure W) instW.toPseudoMetricSpace (f η₀) δ hδ)
    · rw [Metric.mem_ball]
      change levyProkhorovDist (η.1 : Measure V) (η₀.1 : Measure V) < r
      exact hstep η hη
  exact hind.isEmbedding

end Papers.arxiv_2512_24441
