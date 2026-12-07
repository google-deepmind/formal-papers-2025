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

public import Papers.arxiv_2508_07004.SpectralRadiusBounds

/-!
# Complement Spectral Radius and Energy Sum Bounds for Digraphs with Self-Loops

Complement bounds from Section 5 of *On the Spectrum and Energy of Digraphs with Self-Loops*
(`arXiv:2508.07004v2`, `v4_Digraph_loop.tex` lines 1151–1216)
inside `namespace Papers.«arxiv-2508.07004»`:

1. **Complement spectral radius sum bounds** (`\label{ul_bounds_p+p-}`,
   `\eqref{eq:ul_bounds_p+p-}`): `spectralRadius_add_selfLoopComplement_radicand_nonneg`,
   `spectralRadius_add_selfLoopComplement_ge`, `spectralRadius_add_selfLoopComplement_le`, and
   `spectralRadius_add_selfLoopComplement_bounds`.
2. **Complement energy sum upper bound** (`v4_Digraph_loop.tex` lines 1189–1216):
   `energy_add_selfLoopComplement_radicand_nonneg` and `energy_add_selfLoopComplement_le_sqrt`.
3. **Sharpness and concrete evaluations**: exact equality on `Fintype.card V = 1`, lower-bound
   sharpness on $\overleftrightarrow{K_n}$, and explicit `Fin 2` evaluation.
-/

public section

namespace Papers.arxiv_2508_07004

open Finset

variable {V : Type*}

/-! ### 1. Complement Self-Loop Identities and Algebraic Helpers -/

private lemma loopCount_add_complement_div [Fintype V] [Nonempty V] (D : Digraph V) :
    ((D.loopCount : ℝ) + ((selfLoopComplement D).loopCount : ℝ)) /
        (Fintype.card V : ℝ) = 1 - (deltaSigma D : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  by_cases hσ : D.loopCount = 0
  · rw [hσ, loopCount_selfLoopComplement_of_zero hσ,
      deltaSigma_of_loopCount_eq_zero hσ]; simp
  · have hpos : 0 < D.loopCount := Nat.pos_of_ne_zero hσ
    rw [loopCount_selfLoopComplement_of_pos hpos, deltaSigma_of_loopCount_pos hpos,
      Nat.cast_sub D.loopCount_le_card]; field_simp [hn]; simp

private lemma loopCount_complement_mul_sub [Fintype V] (D : Digraph V) :
    ((selfLoopComplement D).loopCount : ℝ) *
        ((Fintype.card V : ℝ) - ((selfLoopComplement D).loopCount : ℝ)) =
      (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) := by
  by_cases hσ : D.loopCount = 0
  · rw [hσ, loopCount_selfLoopComplement_of_zero hσ]
  · rw [loopCount_selfLoopComplement_of_pos (Nat.pos_of_ne_zero hσ),
      Nat.cast_sub D.loopCount_le_card]; ring

private lemma sqrt_add_sqrt_le_sqrt_two_mul_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x + Real.sqrt y ≤ Real.sqrt (2 * (x + y)) :=
  Real.le_sqrt_of_sq_le <| by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (Real.sqrt x - Real.sqrt y)]

private lemma upper_bound_radicand_nonneg [Fintype V] (E : Digraph V) (hn : 2 ≤ Fintype.card V) :
    0 ≤ (E.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 -
      (E.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ) +
      ((Fintype.card V : ℝ) - 1) *
        ((nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ) + 2 * (E.loopCount : ℝ)) /
        (2 * (Fintype.card V : ℝ)) := by
  have hσ_le : (E.loopCount : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast E.loopCount_le_card
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (E.loopCount : ℝ)
  have hn_pos : 0 < n := by linarith
  have hσ_nn : 0 ≤ σ := Nat.cast_nonneg _
  have hm_nn : 0 ≤ (nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ) := by positivity
  have hid : σ ^ 2 / n ^ 2 - σ ^ 2 / n +
      (n - 1) * ((nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ) + 2 * σ) / (2 * n) =
      (n - 1) * ((nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ)) / (2 * n) +
        (n - 1) * σ * (n - σ) / n ^ 2 := by field_simp [hn_pos.ne']; ring
  rw [hid]
  exact add_nonneg (div_nonneg (mul_nonneg (by linarith) hm_nn) (by linarith))
    (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hσ_nn) (by linarith)) (sq_nonneg n))

/-! ### 2. Complement Spectral Radius Sum Bounds -/

/-- The radicand in the upper bound on `spectralRadius D + spectralRadius (selfLoopComplement D)`
is nonnegative for every nonempty finite digraph with self-loops. -/
theorem spectralRadius_add_selfLoopComplement_radicand_nonneg [Fintype V] [Nonempty V]
    (D : Digraph V) :
    0 ≤ ((Fintype.card V : ℝ) - 1) ^ 2 -
      4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
        (Fintype.card V : ℝ) ^ 2 +
      4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
        (Fintype.card V : ℝ) +
      ((Fintype.card V : ℝ) - 1) *
        ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
        (Fintype.card V : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hσ_le : (D.loopCount : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast D.loopCount_le_card
  set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (D.loopCount : ℝ)
  have hn_pos : 0 < n := by linarith
  have hσ_nn : 0 ≤ σ := Nat.cast_nonneg _
  have hc_nn : 0 ≤ (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) := by
    positivity
  have hid : (n - 1) ^ 2 - 4 * σ * (n - σ) / n ^ 2 + 4 * σ * (n - σ) / n +
      (n - 1) * ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) / n =
      (n - 1) ^ 2 + 4 * σ * (n - σ) * (n - 1) / n ^ 2 +
        (n - 1) * ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) / n := by
    field_simp [hn_pos.ne']; ring
  rw [hid]
  refine add_nonneg (add_nonneg (sq_nonneg _) ?_) (div_nonneg (mul_nonneg (by linarith) hc_nn)
    hn_pos.le)
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    (sq_nonneg n)

/-- **Lower bound on `ρ(D) + ρ(selfLoopComplement D)`**:
`1 - deltaSigma D + (twoCycleCount D + twoCycleCount (selfLoopComplement D)) / card V` bounds
`spectralRadius D + spectralRadius (selfLoopComplement D)` from below. -/
theorem spectralRadius_add_selfLoopComplement_ge [Fintype V] [Nonempty V] (D : Digraph V) :
    1 - (deltaSigma D : ℝ) +
      ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
        (Fintype.card V : ℝ) ≤
      spectralRadius D + spectralRadius (selfLoopComplement D) := by
  have h1 := spectralRadius_ge_twoCycleCount_add_loopCount_div D
  have h2 := spectralRadius_ge_twoCycleCount_add_loopCount_div (selfLoopComplement D)
  have h3 := loopCount_add_complement_div D
  linarith [show ((twoCycleCount D : ℝ) + (D.loopCount : ℝ)) / (Fintype.card V : ℝ) +
      ((twoCycleCount (selfLoopComplement D) : ℝ) +
        ((selfLoopComplement D).loopCount : ℝ)) / (Fintype.card V : ℝ) =
    ((D.loopCount : ℝ) + ((selfLoopComplement D).loopCount : ℝ)) / (Fintype.card V : ℝ) +
      ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
        (Fintype.card V : ℝ) by ring]

/-- On a 1-vertex digraph (`Fintype.card V = 1`), both the lower and upper bounds on
`spectralRadius D + spectralRadius (selfLoopComplement D)` hold with equality (`1 - δ_σ`). -/
theorem spectralRadius_add_selfLoopComplement_eq_of_card_eq_one [Fintype V] (D : Digraph V)
    (hc : Fintype.card V = 1) :
    spectralRadius D + spectralRadius (selfLoopComplement D) = 1 - (deltaSigma D : ℝ) ∧
      1 - (deltaSigma D : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 -
          4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
            (Fintype.card V : ℝ) ^ 2 +
          4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
            (Fintype.card V : ℝ) +
          ((Fintype.card V : ℝ) - 1) *
            ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
            (Fintype.card V : ℝ)) = 1 - (deltaSigma D : ℝ) := by classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc.le
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hρ_single (E : Digraph V) : spectralRadius E = if E.Adj v₀ v₀ then 1 else 0 := by
    have hreg : E.IsRegularOfDegree (if E.Adj v₀ v₀ then 1 else 0) := fun u ↦ by
      rw [Subsingleton.elim u v₀, E.outDegree_eq_card_filter, E.inDegree_eq_card_filter]
      have huniv : (Finset.univ : Finset V) = {v₀} := by ext x; simp [Subsingleton.elim x v₀]
      rw [huniv]; by_cases h : E.Adj v₀ v₀ <;> simp [h, Finset.filter_singleton]
    rw [spectralRadius_eq_of_isRegularOfDegree hreg]; split_ifs <;> simp
  have hrad : (((Fintype.card V : ℝ) - 1) ^ 2 -
      4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
        (Fintype.card V : ℝ) ^ 2 +
      4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
        (Fintype.card V : ℝ) +
      ((Fintype.card V : ℝ) - 1) *
        ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
        (Fintype.card V : ℝ)) = 0 := by rw [hc]; push_cast; ring
  refine ⟨?_, by rw [hrad, Real.sqrt_zero, add_zero]⟩
  rw [hρ_single D, hρ_single (selfLoopComplement D)]
  by_cases hv : D.Adj v₀ v₀
  · have hpos : 0 < D.loopCount := by
      rw [loopCount_eq_card_selfLoopSet, Finset.card_pos]; exact ⟨v₀, mem_selfLoopSet_iff.mpr hv⟩
    have hnadj : ¬ (selfLoopComplement D).Adj v₀ v₀ :=
      fun hc' ↦ ((selfLoopComplement_adj D v₀ v₀).mp hc').1 hv
    simp only [hv, hnadj, ↓reduceIte, deltaSigma_of_loopCount_pos hpos]; norm_num
  · have hloop : D.IsLoopless := fun u (hu : D.Adj u u) ↦ hv (Subsingleton.elim u v₀ ▸ hu)
    have h0 : D.loopCount = 0 := (loopCount_eq_zero_iff_isLoopless D).mpr hloop
    have hnadj : ¬ (selfLoopComplement D).Adj v₀ v₀ := fun hc' ↦
      let ⟨w, hw⟩ := ((selfLoopComplement_adj D v₀ v₀).mp hc').2 rfl; hloop w hw
    simp only [hv, hnadj, ↓reduceIte, deltaSigma_of_loopCount_eq_zero h0]; norm_num

/-- **Upper bound on `ρ(D) + ρ(selfLoopComplement D)`**. -/
theorem spectralRadius_add_selfLoopComplement_le [Fintype V] [Nonempty V] (D : Digraph V) :
    spectralRadius D + spectralRadius (selfLoopComplement D) ≤
      1 - (deltaSigma D : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 -
          4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
            (Fintype.card V : ℝ) ^ 2 +
          4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
            (Fintype.card V : ℝ) +
          ((Fintype.card V : ℝ) - 1) *
            ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
            (Fintype.card V : ℝ)) := by
  by_cases hn2 : 2 ≤ Fintype.card V
  · have hub1 := spectralRadius_le_upper_bound D hn2
    have hub2 := spectralRadius_le_upper_bound (selfLoopComplement D) hn2
    have hcs := sqrt_add_sqrt_le_sqrt_two_mul_add (upper_bound_radicand_nonneg D hn2)
      (upper_bound_radicand_nonneg (selfLoopComplement D) hn2)
    have hσ_mul := loopCount_complement_mul_sub D
    have hσ_div := loopCount_add_complement_div D
    have hm_nat := nonLoopArcCount_selfLoopComplement_add D
    have h1_sub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    set n : ℝ := (Fintype.card V : ℝ)
    set σ : ℝ := (D.loopCount : ℝ)
    set σ' : ℝ := ((selfLoopComplement D).loopCount : ℝ)
    set c₂ : ℝ := (twoCycleCount D : ℝ)
    set c₂' : ℝ := (twoCycleCount (selfLoopComplement D) : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hm_sum : (nonLoopArcCount (selfLoopComplement D) : ℝ) + (nonLoopArcCount D : ℝ) =
        n * (n - 1) := by
      have hcast : ((nonLoopArcCount (selfLoopComplement D) + nonLoopArcCount D : ℕ) : ℝ) =
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := congrArg Nat.cast hm_nat
      push_cast at hcast; rwa [h1_sub] at hcast
    have hrad_eq : 2 * ((σ ^ 2 / n ^ 2 - σ ^ 2 / n +
          (n - 1) * ((nonLoopArcCount D : ℝ) + c₂ + 2 * σ) / (2 * n)) +
        (σ' ^ 2 / n ^ 2 - σ' ^ 2 / n +
          (n - 1) * ((nonLoopArcCount (selfLoopComplement D) : ℝ) + c₂' + 2 * σ') / (2 * n))) =
        (n - 1) ^ 2 - 4 * σ * (n - σ) / n ^ 2 + 4 * σ * (n - σ) / n +
          (n - 1) * (c₂ + c₂') / n := by
      have hsplit : 2 * ((σ ^ 2 / n ^ 2 - σ ^ 2 / n +
            (n - 1) * ((nonLoopArcCount D : ℝ) + c₂ + 2 * σ) / (2 * n)) +
          (σ' ^ 2 / n ^ 2 - σ' ^ 2 / n +
            (n - 1) * ((nonLoopArcCount (selfLoopComplement D) : ℝ) + c₂' + 2 * σ') / (2 * n))) =
          2 * ((n - 1) * (σ * (n - σ)) / n ^ 2 + (n - 1) * (σ' * (n - σ')) / n ^ 2) +
            (n - 1) * (((nonLoopArcCount (selfLoopComplement D) : ℝ) + (nonLoopArcCount D : ℝ)) +
              c₂ + c₂') / n := by field_simp [hn_pos.ne']; ring
      rw [hsplit, hσ_mul, hm_sum]; field_simp [hn_pos.ne']; ring
    rw [hrad_eq] at hcs
    have hdiv_add : σ / n + σ' / n = 1 - (deltaSigma D : ℝ) := by
      rw [← add_div, hσ_div]
    linarith
  · have hc : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    obtain ⟨h1, h2⟩ := spectralRadius_add_selfLoopComplement_eq_of_card_eq_one D hc
    linarith

/-- **Combined lower and upper bounds on `ρ(D) + ρ(selfLoopComplement D)`**. -/
theorem spectralRadius_add_selfLoopComplement_bounds [Fintype V] [Nonempty V] (D : Digraph V) :
    1 - (deltaSigma D : ℝ) +
        ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
          (Fintype.card V : ℝ) ≤
      spectralRadius D + spectralRadius (selfLoopComplement D) ∧
    spectralRadius D + spectralRadius (selfLoopComplement D) ≤
      1 - (deltaSigma D : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) ^ 2 -
          4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
            (Fintype.card V : ℝ) ^ 2 +
          4 * (D.loopCount : ℝ) * ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
            (Fintype.card V : ℝ) +
          ((Fintype.card V : ℝ) - 1) *
            ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
            (Fintype.card V : ℝ)) :=
  ⟨spectralRadius_add_selfLoopComplement_ge D, spectralRadius_add_selfLoopComplement_le D⟩

/-! ### 3. Complement Energy Sum Upper Bound -/

/-- The radicand in the upper bound on `energy D + energy (selfLoopComplement D)` is nonnegative
for every finite digraph with self-loops. -/
theorem energy_add_selfLoopComplement_radicand_nonneg [Fintype V] (D : Digraph V) :
    0 ≤ (Fintype.card V : ℝ) *
      ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) +
        (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) +
        4 * (D.loopCount : ℝ) -
        4 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ)) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Fintype.card_eq_zero]
  · have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    have hσ_le : (D.loopCount : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast D.loopCount_le_card
    set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (D.loopCount : ℝ)
    have hn_pos : 0 < n := by linarith
    have hσ_nn : 0 ≤ σ := Nat.cast_nonneg _
    have hc_nn : 0 ≤ (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) := by
      positivity
    have hid : n * (n ^ 2 - n + (twoCycleCount D : ℝ) +
        (twoCycleCount (selfLoopComplement D) : ℝ) + 4 * σ - 4 * σ ^ 2 / n) =
        n * (n * (n - 1) + ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ))) +
          4 * σ * (n - σ) := by field_simp [hn_pos.ne']; ring
    rw [hid]
    refine add_nonneg ?_ (mul_nonneg (by linarith) (by linarith))
    exact mul_nonneg hn_pos.le (add_nonneg (mul_nonneg hn_pos.le (by linarith)) hc_nn)

private lemma energy_sq_le_half_card_mul [Fintype V] [Nonempty V] (E : Digraph V) :
    energy E ^ 2 ≤ (Fintype.card V : ℝ) *
      ((nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ) +
        2 * (E.loopCount : ℝ) * ((Fintype.card V : ℝ) - (E.loopCount : ℝ)) /
          (Fintype.card V : ℝ)) / 2 := by
  have hre2 := sum_re_sq_le E
  have hsum_re := sum_re_eigenvaluesC_eq_loopCount E
  have hcard_eig := card_eigenvaluesC E
  set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (E.loopCount : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := σ / n
  set t : Multiset ℝ := (eigenvaluesC E).map fun z ↦ |z.re - μ|
  have htc : (t.card : ℝ) = n := by simp [t, hcard_eig, n]
  have hcs : t.sum ^ 2 ≤ n * (t.map (· ^ 2)).sum := by
    have hnn : 0 ≤ (t.map fun x ↦ (x - t.sum / n) ^ 2).sum := Multiset.sum_nonneg fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hy; exact sq_nonneg _
    have hexp (M : Multiset ℝ) (c : ℝ) : (M.map fun x ↦ (x - c) ^ 2).sum =
        (M.map (· ^ 2)).sum - 2 * c * M.sum + (M.card : ℝ) * c ^ 2 :=
      Multiset.induction_on M (by simp) fun _ _ ih ↦ by simp [ih]; ring
    rw [hexp, htc] at hnn
    have halg : n * ((t.map (· ^ 2)).sum - 2 * (t.sum / n) * t.sum + n * (t.sum / n) ^ 2) =
        n * (t.map (· ^ 2)).sum - t.sum ^ 2 := by field_simp [hn_pos.ne']; ring
    nlinarith
  have ht_sq : (t.map (· ^ 2)).sum = ((eigenvaluesC E).map fun z ↦ (z.re - μ) ^ 2).sum := by
    rw [Multiset.map_map]; exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ ↦ sq_abs _)
  have hcenter (M : Multiset ℂ) : (M.map fun z ↦ (z.re - μ) ^ 2).sum =
      (M.map fun z ↦ z.re ^ 2).sum - 2 * μ * (M.map Complex.re).sum + (M.card : ℝ) * μ ^ 2 :=
    Multiset.induction_on M (by simp) fun _ _ ih ↦ by simp [ih]; ring
  have hsum_sq : ((eigenvaluesC E).map fun z ↦ (z.re - μ) ^ 2).sum ≤
      ((nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ) + 2 * σ) / 2 - σ ^ 2 / n := by
    rw [hcenter, hsum_re, hcard_eig]
    have hμ : -2 * μ * σ + (Fintype.card V : ℝ) * μ ^ 2 = -(σ ^ 2 / n) := by
      dsimp [μ, n]; field_simp [hn_pos.ne']; ring
    linarith
  have htsum : t.sum = energy E := by rw [energy_def]
  rw [ht_sq, htsum] at hcs
  have hmul := mul_le_mul_of_nonneg_left hsum_sq hn_pos.le
  have hrhs : n * (((nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ) + 2 * σ) / 2 - σ ^ 2 / n) =
      n * ((nonLoopArcCount E : ℝ) + (twoCycleCount E : ℝ) + 2 * σ * (n - σ) / n) / 2 := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- **Upper bound on `E(D) + E(selfLoopComplement D)`**:
`energy D + energy (selfLoopComplement D) ≤ √(n * (n^2 - n + c_2 + c̄_2 + 4σ - 4σ^2 / n))`. -/
theorem energy_add_selfLoopComplement_le_sqrt [Fintype V] (D : Digraph V) :
    energy D + energy (selfLoopComplement D) ≤
      Real.sqrt ((Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) +
          (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) +
          4 * (D.loopCount : ℝ) -
          4 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ))) := by
  rcases isEmpty_or_nonempty V with _ | _
  · have h1 : eigenvaluesC D = 0 := Multiset.card_eq_zero.mp (by simp)
    have h2 : eigenvaluesC (selfLoopComplement D) = 0 := Multiset.card_eq_zero.mp (by simp)
    simp [energy_def, h1, h2, Fintype.card_eq_zero]
  · refine Real.le_sqrt_of_sq_le ?_
    have hE1 := energy_sq_le_half_card_mul D
    have hE2 := energy_sq_le_half_card_mul (selfLoopComplement D)
    have hσ_mul := loopCount_complement_mul_sub D
    have hm_nat := nonLoopArcCount_selfLoopComplement_add D
    have hc_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have h1_sub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      simp [Nat.cast_sub hc_pos]
    set n : ℝ := (Fintype.card V : ℝ); set σ : ℝ := (D.loopCount : ℝ)
    set σ' : ℝ := ((selfLoopComplement D).loopCount : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr hc_pos
    have hm_sum : (nonLoopArcCount (selfLoopComplement D) : ℝ) + (nonLoopArcCount D : ℝ) =
        n * (n - 1) := by
      have hcast : ((nonLoopArcCount (selfLoopComplement D) + nonLoopArcCount D : ℕ) : ℝ) =
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := congrArg Nat.cast hm_nat
      push_cast at hcast; rwa [h1_sub] at hcast
    have h2sq : (energy D + energy (selfLoopComplement D)) ^ 2 ≤
        2 * (energy D ^ 2 + energy (selfLoopComplement D) ^ 2) := by
      nlinarith [sq_nonneg (energy D - energy (selfLoopComplement D))]
    have hrhs : 2 * (n * ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) +
            2 * σ * (n - σ) / n) / 2 +
          n * ((nonLoopArcCount (selfLoopComplement D) : ℝ) +
            (twoCycleCount (selfLoopComplement D) : ℝ) + 2 * σ' * (n - σ') / n) / 2) =
        n * (n ^ 2 - n + (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) +
          4 * σ - 4 * σ ^ 2 / n) := by
      have hlin : 2 * (n * ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) +
              2 * σ * (n - σ) / n) / 2 +
            n * ((nonLoopArcCount (selfLoopComplement D) : ℝ) +
              (twoCycleCount (selfLoopComplement D) : ℝ) + 2 * σ' * (n - σ') / n) / 2) =
          n * (((nonLoopArcCount (selfLoopComplement D) : ℝ) + (nonLoopArcCount D : ℝ)) +
            (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) +
            (2 * (σ * (n - σ)) + 2 * (σ' * (n - σ'))) / n) := by field_simp [hn_pos.ne']; ring
      rw [hlin, hσ_mul, hm_sum]; field_simp [hn_pos.ne']; ring
    linarith

/-! ### 4. Sharpness and Concrete Evaluations -/

/-- On a 1-vertex digraph (`Fintype.card V = 1`), equality holds in the complement energy upper
bound (`0 = 0`). -/
theorem energy_add_selfLoopComplement_eq_sqrt_of_card_eq_one [Fintype V] (D : Digraph V)
    (hc : Fintype.card V = 1) :
    energy D + energy (selfLoopComplement D) =
      Real.sqrt ((Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) +
          (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) +
          4 * (D.loopCount : ℝ) -
          4 * (D.loopCount : ℝ) ^ 2 / (Fintype.card V : ℝ))) := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc.le
  have hE0 (E : Digraph V) : energy E = 0 := by
    refine (energy_eq_zero_iff_isAcyclicWithLoops E).mpr ⟨?_, ?_⟩
    · rw [isAcyclicWithLoops_iff]
      have hbot : E.loopless = ⊥ := by ext u v; simp [Digraph.loopless_adj, Subsingleton.elim u v]
      rw [hbot]; exact Digraph.isAcyclic_bot
    · have hle : E.loopCount ≤ 1 := hc ▸ E.loopCount_le_card
      omega
  have hc2 (E : Digraph V) : twoCycleCount E = 0 := by
    have h1 := (twoCycleCount_le_nonLoopArcCount E).trans (nonLoopArcCount_le_card_mul_pred E)
    rw [hc] at h1; omega
  have hσ_le : D.loopCount ≤ 1 := hc ▸ D.loopCount_le_card
  rw [hE0 D, hE0 (selfLoopComplement D), hc2 D, hc2 (selfLoopComplement D), hc]
  rcases (by omega : D.loopCount = 0 ∨ D.loopCount = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For every nonempty finite vertex set `V`, `toDigraphWithLoops (⊤ : SimpleGraph V) ∅`
($\overleftrightarrow{K_n}$) attains exact equality in the complement spectral radius lower bound
(`δ_σ = 1` regime). -/
theorem spectralRadius_add_selfLoopComplement_top_empty_eq_lower_bound [Fintype V] [Nonempty V] :
    let D := toDigraphWithLoops (⊤ : SimpleGraph V) ∅
    spectralRadius D + spectralRadius (selfLoopComplement D) =
      1 - (deltaSigma D : ℝ) +
        ((twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ)) /
          (Fintype.card V : ℝ) := by classical
  intro D
  have hσ : D.loopCount = 0 := by
    dsimp only [D]; rw [← Finset.coe_empty, loopCount_toDigraphWithLoops]; simp
  have hcompl : selfLoopComplement D = (⊥ : Digraph V) := by
    ext u v; simp only [selfLoopComplement_adj, D, toDigraphWithLoops_adj, SimpleGraph.top_adj,
      Set.mem_empty_iff_false, and_false, or_false, Digraph.bot_adj]
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  have hregD : D.IsRegularOfDegree (Fintype.card V - 1) := by
    dsimp only [D]; rw [← Finset.coe_empty, isRegularOfDegree_toDigraphWithLoops_iff]
    intro v; simp
  have hregB : (⊥ : Digraph V).IsRegularOfDegree 0 := fun v ↦ by
    simp [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  have hc2 : twoCycleCount D = Fintype.card V * (Fintype.card V - 1) := by
    have h := nonLoopArcCount_add_loopCount_eq_arcCount D
    rw [hσ, add_zero, ← (twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric D).mpr
      (isSymmetric_toDigraphWithLoops _ ∅), hregD.arcCount_eq] at h; exact h
  rw [hcompl, spectralRadius_eq_of_isRegularOfDegree hregD,
    spectralRadius_eq_of_isRegularOfDegree hregB, deltaSigma_of_loopCount_eq_zero hσ,
    hc2, twoCycleCount_bot]; push_cast
  field_simp [(Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card V).ne']; ring

/-- On `Fin 2`, `energy (⊥ : Digraph (Fin 2)) + energy (selfLoopComplement ⊥) = 2` while the
complement energy upper bound evaluates to `2 * Real.sqrt 2`. -/
theorem energy_add_selfLoopComplement_bot_fin2 :
    let D : Digraph (Fin 2) := ⊥
    energy D + energy (selfLoopComplement D) = 2 ∧
      Real.sqrt ((Fintype.card (Fin 2) : ℝ) *
        ((Fintype.card (Fin 2) : ℝ) ^ 2 - (Fintype.card (Fin 2) : ℝ) +
          (twoCycleCount D : ℝ) + (twoCycleCount (selfLoopComplement D) : ℝ) +
          4 * (D.loopCount : ℝ) -
          4 * (D.loopCount : ℝ) ^ 2 / (Fintype.card (Fin 2) : ℝ))) = 2 * Real.sqrt 2 := by
  intro D
  have hσD : D.loopCount = 0 :=
    (loopCount_eq_zero_iff_isLoopless D).mpr fun _ h ↦ h
  have hE0 : energy D = 0 := (energy_eq_zero_iff_isAcyclicWithLoops D).mpr
    ⟨by simp [D, isAcyclicWithLoops_iff], Or.inl hσD⟩
  have hcompl : selfLoopComplement D = toDigraphWithLoops (⊤ : SimpleGraph (Fin 2)) ∅ := by
    ext u v; simp only [D, selfLoopComplement_adj, Digraph.bot_adj, not_false_eq_true, true_and,
      toDigraphWithLoops_adj, SimpleGraph.top_adj, Set.mem_empty_iff_false, and_false, or_false]
    by_cases h : u = v <;> simp [h]
  have hc2_top : twoCycleCount (toDigraphWithLoops (⊤ : SimpleGraph (Fin 2)) ∅) = 2 := by
    have hreg : (toDigraphWithLoops (⊤ : SimpleGraph (Fin 2)) ∅).IsRegularOfDegree 1 := by
      rw [← Finset.coe_empty, isRegularOfDegree_toDigraphWithLoops_iff]; intro v; simp
    have h := nonLoopArcCount_add_loopCount_eq_arcCount
      (toDigraphWithLoops (⊤ : SimpleGraph (Fin 2)) ∅)
    have hσ0 : (toDigraphWithLoops (⊤ : SimpleGraph (Fin 2)) ∅).loopCount = 0 := by
      rw [← Finset.coe_empty, loopCount_toDigraphWithLoops]; simp
    rw [hσ0, add_zero, ← (twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric _).mpr
      (isSymmetric_toDigraphWithLoops _ ∅), hreg.arcCount_eq, Fintype.card_fin] at h; omega
  have hE1 : energy (selfLoopComplement D) = 2 := by
    rw [hcompl, energy_toDigraphWithLoops_top_empty, hc2_top, Fintype.card_fin]; norm_num
  refine ⟨by linarith, ?_⟩
  rw [hcompl, twoCycleCount_bot, hc2_top, hσD, Fintype.card_fin]; push_cast
  rw [show (2 : ℝ) * (2 ^ 2 - 2 + 0 + 2 + 4 * 0 - 4 * 0 ^ 2 / 2) = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end Papers.arxiv_2508_07004
