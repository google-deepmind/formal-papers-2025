module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.Complement
public import Mathlib.InformationTheory.Hamming

/-!
# Limited-Magnitude Error Balls, Lattice Tilings, and Group Ring Foundations

This module formalizes the foundational definitions and preliminary group-theoretic and group-ring
characterizations from `arXiv:2505.08495v1` for lattice tilings of `ℤⁿ` by limited-magnitude error
balls `𝓑(n, t, k₁, k₂)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.puncturedIcc`: punctured integer interval
  `[a, b]^* = {i ∈ [a, b] | i ≠ 0}`.
* `Papers.arxiv_2505_08495.errorBall`, `Papers.arxiv_2505_08495.errorBallFinset`: the
  limited-magnitude error ball `𝓑(n, t, k₁, k₂)` defined via `hammingNorm`, together with
  `Papers.arxiv_2505_08495.card_errorBallFinset_two` and
  `Papers.arxiv_2505_08495.ncard_errorBall_two`.
* `Papers.arxiv_2505_08495.IsTiling`, `Papers.arxiv_2505_08495.IsLatticeTiling`,
  `Papers.arxiv_2505_08495.HasLatticeTiling`: translational tilings and lattice tilings of `ℤⁿ`.
* `Papers.arxiv_2505_08495.groupRingPow`, `Papers.arxiv_2505_08495.groupRingUniv`: the power map
  `A^{(t)}` and full group sum in `MonoidAlgebra ℤ G`.
* `Papers.arxiv_2505_08495.hasLatticeTiling_iff_exists_commGroup`: characterization of lattice
  tilings of `ℤⁿ` by a finite subset `V` via finite abelian groups and bijective homomorphisms.
* `Papers.arxiv_2505_08495.powerSet`, `Papers.arxiv_2505_08495.pairPowerSet`: power sets
  `T^{(i)}` and distinct-pair power product sets `S(i, j)`.

## Source correspondence

* Section 1 (`L54–68`): `errorBall`, `errorBall_self`, `IsTiling`, `IsLatticeTiling`,
  `HasLatticeTiling` (using `Mathlib.InformationTheory.Hamming.hammingNorm` for `wt(a)`).
* Section 2 (`L115–124`): `groupRingPow`, `groupRingUniv`.
* Section 2, `\label{tilinggroup}` (`L127–133`): `hasLatticeTiling_iff_exists_commGroup`.
* Section 2, Definition (`L138–145`): `pairPowerSet`, `puncturedIcc`, `powerSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Hamming weight and limited-magnitude error balls -/

theorem hammingNorm_eq_card_filter {n : ℕ} (a : Fin n → ℤ) :
    hammingNorm a = (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card := by
  change (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = _
  rfl

/-- The Hamming weight of `a : Fin n → ℤ` is at most `n`. -/
theorem hammingNorm_le_fin {n : ℕ} (a : Fin n → ℤ) : hammingNorm a ≤ n :=
  (hammingNorm_le_card_fintype (x := a)).trans_eq (Fintype.card_fin n)

/-- The punctured integer interval `[a, b]^* = {i ∈ [a, b] | i ≠ 0}` as a `Finset ℤ`. -/
def puncturedIcc (a b : ℤ) : Finset ℤ :=
  (Finset.Icc a b).erase 0

theorem puncturedIcc_def (a b : ℤ) : puncturedIcc a b = (Finset.Icc a b).erase 0 := rfl

@[simp, grind =]
theorem mem_puncturedIcc {a b i : ℤ} :
    i ∈ puncturedIcc a b ↔ a ≤ i ∧ i ≤ b ∧ i ≠ 0 := by
  rw [puncturedIcc_def, Finset.mem_erase, Finset.mem_Icc]
  tauto

@[simp]
theorem card_puncturedIcc_neg_natCast_natCast (k₁ k₂ : ℕ) :
    (puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).card = k₁ + k₂ := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(k₂ : ℤ)) (k₁ : ℤ) := by simp
  rw [puncturedIcc_def, Finset.card_erase_of_mem hmem, Int.card_Icc]
  omega

/-- The limited-magnitude `(n, t, k₁, k₂)`-error ball `𝓑(n, t, k₁, k₂)` in `ℤⁿ`, consisting of
vectors `a : Fin n → ℤ` with `-k₂ ≤ a i ≤ k₁` for all `i` and `hammingNorm a ≤ t`. -/
def errorBall (n t k₁ k₂ : ℕ) : Set (Fin n → ℤ) :=
  {a : Fin n → ℤ | (∀ i : Fin n, -(k₂ : ℤ) ≤ a i ∧ a i ≤ (k₁ : ℤ)) ∧ hammingNorm a ≤ t}

theorem errorBall_def (n t k₁ k₂ : ℕ) :
    errorBall n t k₁ k₂ =
      {a : Fin n → ℤ | (∀ i : Fin n, -(k₂ : ℤ) ≤ a i ∧ a i ≤ (k₁ : ℤ)) ∧ hammingNorm a ≤ t} :=
  rfl

@[simp, grind =]
theorem mem_errorBall {n t k₁ k₂ : ℕ} {a : Fin n → ℤ} :
    a ∈ errorBall n t k₁ k₂ ↔
      (∀ i : Fin n, -(k₂ : ℤ) ≤ a i ∧ a i ≤ (k₁ : ℤ)) ∧ hammingNorm a ≤ t :=
  Iff.rfl

/-- The zero vector belongs to every limited-magnitude error ball `𝓑(n, t, k₁, k₂)`. -/
theorem zero_mem_errorBall (n t k₁ k₂ : ℕ) : (0 : Fin n → ℤ) ∈ errorBall n t k₁ k₂ := by simp

/-- When `t = n`, the error ball `𝓑(n, n, k₁, k₂)` coincides with the integer box `[-k₂, k₁]ⁿ`. -/
theorem errorBall_self (n k₁ k₂ : ℕ) :
    errorBall n n k₁ k₂ = {a : Fin n → ℤ | ∀ i : Fin n, -(k₂ : ℤ) ≤ a i ∧ a i ≤ (k₁ : ℤ)} := by
  ext a; simp [hammingNorm_le_fin]

/-- The limited-magnitude error ball `𝓑(n, t, k₁, k₂)` as a `Finset (Fin n → ℤ)`. -/
def errorBallFinset (n t k₁ k₂ : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(k₂ : ℤ)) (k₁ : ℤ)).filter
    fun a ↦ hammingNorm a ≤ t

@[simp]
theorem mem_errorBallFinset {n t k₁ k₂ : ℕ} {a : Fin n → ℤ} :
    a ∈ errorBallFinset n t k₁ k₂ ↔
      (∀ i : Fin n, -(k₂ : ℤ) ≤ a i ∧ a i ≤ (k₁ : ℤ)) ∧ hammingNorm a ≤ t := by
  simp [errorBallFinset, Fintype.mem_piFinset]

@[simp]
theorem coe_errorBallFinset (n t k₁ k₂ : ℕ) :
    (errorBallFinset n t k₁ k₂ : Set (Fin n → ℤ)) = errorBall n t k₁ k₂ := by
  ext a; simp

/-- Every limited-magnitude error ball `𝓑(n, t, k₁, k₂)` is finite. -/
theorem finite_errorBall (n t k₁ k₂ : ℕ) : (errorBall n t k₁ k₂).Finite := by
  rw [← coe_errorBallFinset]; exact Finset.finite_toSet _

/-- The number of strictly increasing pairs `(p.1, p.2)` in `Fin n × Fin n` is `n.choose 2`. -/
theorem card_lt_pairs_fin (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hbij : S.card = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have hlt₁ : a₁ < b₁ := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : a₂ < b₂ := (Finset.mem_filter.mp hp₂).2
      have hm₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hm₂ : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · exact absurd rfl hlt₁.ne
      · rfl
      · exact absurd (hlt₁.trans hlt₂) (lt_irrefl _)
      · exact absurd rfl hlt₁.ne
    · intro s hs
      obtain ⟨_, a, b, hab, rfl⟩ := Finset.mem_powersetCard.mp hs |>.imp_right Finset.card_eq_two.mp
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact absurd rfl hab
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- The Hamming weight of `Pi.single i x` for `x ≠ 0` is `1`. -/
theorem hammingNorm_single {n : ℕ} (i : Fin n) {x : ℤ} (hx : x ≠ 0) :
    hammingNorm (Pi.single i x : Fin n → ℤ) = 1 := by
  suffices (Finset.univ.filter fun j : Fin n ↦ (Pi.single i x : Fin n → ℤ) j ≠ 0) = {i} by
    rw [hammingNorm_eq_card_filter, this, Finset.card_singleton]
  ext j
  by_cases hji : j = i
  · subst hji; simp [hx]
  · simp [hji]

/-- The Hamming weight of `Pi.single i x + Pi.single j y` for `i ≠ j` and `x, y ≠ 0` is `2`. -/
theorem hammingNorm_single_add_single {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    hammingNorm (Pi.single i x + Pi.single j y : Fin n → ℤ) = 2 := by
  suffices (Finset.univ.filter fun m : Fin n ↦
      ((Pi.single i x + Pi.single j y : Fin n → ℤ) m ≠ 0)) = {i, j} by
    rw [hammingNorm_eq_card_filter, this, Finset.card_pair hij]
  ext m
  by_cases hmi : m = i
  · subst hmi; simp [Pi.single_eq_of_ne hij, hx]
  · by_cases hmj : m = j
    · subst hmj; simp [Pi.single_eq_of_ne hmi, hy]
    · simp [hmi, hmj]

/-- A single-coordinate vector `Pi.single p i` with `i ∈ [-k₂, k₁]^*` lies in `𝓑(n, 2, k₁, k₂)`. -/
theorem single_mem_errorBall_two {n k₁ k₂ : ℕ} (p : Fin n) {i : ℤ}
    (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    Pi.single p i ∈ errorBall n 2 k₁ k₂ := by
  obtain ⟨hlo, hhi, hi0⟩ := mem_puncturedIcc.mp hi
  refine ⟨fun m ↦ ?_, by rw [hammingNorm_single p hi0]; omega⟩
  by_cases hmp : m = p
  · subst hmp; simpa using ⟨hlo, hhi⟩
  · simp [Pi.single_eq_of_ne hmp]

/-- A two-coordinate vector `Pi.single p i + Pi.single q j` (`p ≠ q`, `i, j ∈ [-k₂, k₁]^*`)
lies in `𝓑(n, 2, k₁, k₂)`. -/
theorem single_add_single_mem_errorBall_two {n k₁ k₂ : ℕ} {p q : Fin n} (hpq : p ≠ q)
    {i j : ℤ} (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    Pi.single p i + Pi.single q j ∈ errorBall n 2 k₁ k₂ := by
  obtain ⟨hilo, hihi, hi0⟩ := mem_puncturedIcc.mp hi
  obtain ⟨hjlo, hjhi, hj0⟩ := mem_puncturedIcc.mp hj
  refine ⟨fun m ↦ ?_, by rw [hammingNorm_single_add_single hpq hi0 hj0]⟩
  by_cases hmp : m = p
  · subst hmp; simpa [Pi.single_eq_of_ne hpq] using ⟨hilo, hihi⟩
  · by_cases hmq : m = q
    · subst hmq; simpa [Pi.single_eq_of_ne hmp] using ⟨hjlo, hjhi⟩
    · simp [Pi.single_eq_of_ne hmp, Pi.single_eq_of_ne hmq]

/-- Weight-one vectors in `𝓑(n, 2, k₁, k₂)` as a `Finset (Fin n → ℤ)`. -/
def weightOneFinset (n k₁ k₂ : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.univ : Finset (Fin n)) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).image
    fun p ↦ Pi.single p.1 p.2

theorem weightOneFinset_def (n k₁ k₂ : ℕ) :
    weightOneFinset n k₁ k₂ =
      ((Finset.univ : Finset (Fin n)) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)).image
        fun p ↦ Pi.single p.1 p.2 :=
  rfl

/-- Weight-two vectors in `𝓑(n, 2, k₁, k₂)` as a `Finset (Fin n → ℤ)`. -/
def weightTwoFinset (n k₁ k₂ : ℕ) : Finset (Fin n → ℤ) :=
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ×ˢ (I ×ˢ I)).image
    fun q ↦ Pi.single q.1.1 q.2.1 + Pi.single q.1.2 q.2.2

theorem weightTwoFinset_def (n k₁ k₂ : ℕ) :
    weightTwoFinset n k₁ k₂ =
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ×ˢ
        (puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))).image
        fun q ↦ Pi.single q.1.1 q.2.1 + Pi.single q.1.2 q.2.2 :=
  rfl

theorem single_pair_injOn (n k₁ k₂ : ℕ) :
    Set.InjOn (fun p : Fin n × ℤ ↦ (Pi.single p.1 p.2 : Fin n → ℤ))
      (((Finset.univ : Finset (Fin n)) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) :
        Finset (Fin n × ℤ)) : Set (Fin n × ℤ)) := by
  intro ⟨i₁, x₁⟩ h₁ ⟨i₂, x₂⟩ _ heq
  have hx₁ : x₁ ≠ 0 := (mem_puncturedIcc.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2).2.2
  have hi : i₁ = i₂ := by
    by_contra hne
    have hval := congr_fun heq i₁
    simp [Pi.single_eq_of_ne hne, hx₁] at hval
  subst hi
  have hval := congr_fun heq i₁
  simp only [Pi.single_eq_same] at hval
  exact Prod.ext rfl hval

theorem double_pair_injOn (n k₁ k₂ : ℕ) :
    Set.InjOn
      (fun q : (Fin n × Fin n) × ℤ × ℤ ↦
        (Pi.single q.1.1 q.2.1 + Pi.single q.1.2 q.2.2 : Fin n → ℤ))
      (((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ×ˢ
        (puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) ×ˢ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
          Finset ((Fin n × Fin n) × ℤ × ℤ)) : Set ((Fin n × Fin n) × ℤ × ℤ)) := by
  intro ⟨⟨i₁, j₁⟩, x₁, y₁⟩ h₁ ⟨⟨i₂, j₂⟩, x₂, y₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
    mem_puncturedIcc, mem_puncturedIcc] at h₁ h₂
  have hlt₁ : i₁ < j₁ := h₁.1.2
  have hlt₂ : i₂ < j₂ := h₂.1.2
  have hi₁_mem : i₁ = i₂ ∨ i₁ = j₂ := by
    by_contra hnot; push Not at hnot
    have hval := congr_fun heq i₁
    simp [Pi.single_eq_of_ne hlt₁.ne, Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2,
      h₁.2.1.2.2] at hval
  have hj₁_mem : j₁ = i₂ ∨ j₁ = j₂ := by
    by_contra hnot; push Not at hnot
    have hval := congr_fun heq j₁
    simp [Pi.single_eq_of_ne hlt₁.ne', Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2,
      h₁.2.2.2.2] at hval
  have hij : i₁ = i₂ ∧ j₁ = j₂ := by omega
  rcases hij with ⟨rfl, rfl⟩
  have hval₁ := congr_fun heq i₁
  have hval₂ := congr_fun heq j₁
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hlt₁.ne,
    Pi.single_eq_of_ne hlt₁.ne', add_zero, zero_add] at hval₁ hval₂
  exact Prod.ext rfl (Prod.ext hval₁ hval₂)

theorem errorBallFinset_two_eq_union (n k₁ k₂ : ℕ) :
    errorBallFinset n 2 k₁ k₂ =
      ({0} : Finset (Fin n → ℤ)) ∪ weightOneFinset n k₁ k₂ ∪ weightTwoFinset n k₁ k₂ := by
  ext a
  simp only [mem_errorBallFinset, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hbnd, hwt⟩
    have hcases : hammingNorm a = 0 ∨ hammingNorm a = 1 ∨ hammingNorm a = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Or.inl (Or.inl (hammingNorm_eq_zero.mp h0))
    · refine Or.inl (Or.inr ?_)
      rw [hammingNorm_eq_card_filter, Finset.card_eq_one] at h1
      obtain ⟨i, hi⟩ := h1
      have hai : a i ≠ 0 := by
        have : i ∈ Finset.univ.filter (fun j : Fin n ↦ a j ≠ 0) := by simp [hi]
        exact (Finset.mem_filter.mp this).2
      rw [weightOneFinset, Finset.mem_image]
      refine ⟨(i, a i), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        mem_puncturedIcc.mpr ⟨(hbnd i).1, (hbnd i).2, hai⟩⟩, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Pi.single_eq_of_ne hji]
        by_contra haj
        have hjmem : j ∈ ({i} : Finset (Fin n)) := by
          rw [← hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm haj⟩
        exact hji (Finset.mem_singleton.mp hjmem)
    · refine Or.inr ?_
      rw [hammingNorm_eq_card_filter, Finset.card_eq_two] at h2
      obtain ⟨u, v, huv, hsupp⟩ := h2
      have hau : a u ≠ 0 := by
        have : u ∈ Finset.univ.filter (fun j : Fin n ↦ a j ≠ 0) := by simp [hsupp]
        exact (Finset.mem_filter.mp this).2
      have hav : a v ≠ 0 := by
        have : v ∈ Finset.univ.filter (fun j : Fin n ↦ a j ≠ 0) := by simp [hsupp]
        exact (Finset.mem_filter.mp this).2
      have ha_eq : Pi.single u (a u) + Pi.single v (a v) = a := by
        ext j
        by_cases hju : j = u
        · subst hju; simp [Pi.single_eq_of_ne huv]
        · by_cases hjv : j = v
          · subst hjv; simp [Pi.single_eq_of_ne hju]
          · simp only [Pi.add_apply, Pi.single_eq_of_ne hju, Pi.single_eq_of_ne hjv, add_zero]
            by_contra haj
            have hjmem : j ∈ ({u, v} : Finset (Fin n)) := by
              rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm haj⟩
            simp [hju, hjv] at hjmem
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · rw [weightTwoFinset, Finset.mem_image]
        exact ⟨((u, v), a u, a v), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_product.mpr
            ⟨mem_puncturedIcc.mpr ⟨(hbnd u).1, (hbnd u).2, hau⟩,
             mem_puncturedIcc.mpr ⟨(hbnd v).1, (hbnd v).2, hav⟩⟩⟩, ha_eq⟩
      · exact absurd rfl huv
      · rw [weightTwoFinset, Finset.mem_image]
        exact ⟨((v, u), a v, a u), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.mem_product.mpr
            ⟨mem_puncturedIcc.mpr ⟨(hbnd v).1, (hbnd v).2, hav⟩,
             mem_puncturedIcc.mpr ⟨(hbnd u).1, (hbnd u).2, hau⟩⟩⟩, by rw [add_comm, ha_eq]⟩
  · rintro ((rfl | h1) | h2)
    · simp
    · obtain ⟨⟨i, x⟩, hx, rfl⟩ := Finset.mem_image.mp h1
      exact single_mem_errorBall_two i (Finset.mem_product.mp hx).2
    · obtain ⟨⟨⟨i, j⟩, x, y⟩, hq, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨hp, hxy⟩ := Finset.mem_product.mp hq
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact single_add_single_mem_errorBall_two (Finset.mem_filter.mp hp).2.ne hx hy

theorem disjoint_zero_weightOne (n k₁ k₂ : ℕ) :
    Disjoint ({0} : Finset (Fin n → ℤ)) (weightOneFinset n k₁ k₂) := by
  rw [Finset.disjoint_singleton_left, weightOneFinset, Finset.mem_image]
  rintro ⟨⟨i, x⟩, hx, heq⟩
  have hw := hammingNorm_single i (mem_puncturedIcc.mp (Finset.mem_product.mp hx).2).2.2
  rw [heq, hammingNorm_zero] at hw; omega

theorem disjoint_zero_union_weightTwo (n k₁ k₂ : ℕ) :
    Disjoint (({0} : Finset (Fin n → ℤ)) ∪ weightOneFinset n k₁ k₂)
      (weightTwoFinset n k₁ k₂) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  obtain ⟨⟨⟨i, j⟩, x, y⟩, hq, rfl⟩ := Finset.mem_image.mp ha2
  obtain ⟨hp, hxy⟩ := Finset.mem_product.mp hq
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  have hw2 := hammingNorm_single_add_single (Finset.mem_filter.mp hp).2.ne
    (mem_puncturedIcc.mp hx).2.2 (mem_puncturedIcc.mp hy).2.2
  rcases Finset.mem_union.mp ha1 with ha0 | ha1
  · rw [Finset.mem_singleton.mp ha0, hammingNorm_zero] at hw2; omega
  · obtain ⟨⟨m, z⟩, hz, heq⟩ := Finset.mem_image.mp ha1
    have hw1 := hammingNorm_single m (mem_puncturedIcc.mp (Finset.mem_product.mp hz).2).2.2
    rw [heq, hw2] at hw1; omega

/-- The cardinality of the two-coordinate error ball `𝓑(n, 2, k₁, k₂)` as a `Finset` is
`1 + n * (k₁ + k₂) + n.choose 2 * (k₁ + k₂) ^ 2`. -/
theorem card_errorBallFinset_two (n k₁ k₂ : ℕ) :
    (errorBallFinset n 2 k₁ k₂).card =
      1 + n * (k₁ + k₂) + n.choose 2 * (k₁ + k₂) ^ 2 := by
  rw [errorBallFinset_two_eq_union,
    Finset.card_union_of_disjoint (disjoint_zero_union_weightTwo n k₁ k₂),
    Finset.card_union_of_disjoint (disjoint_zero_weightOne n k₁ k₂), Finset.card_singleton,
    weightOneFinset, Finset.card_image_of_injOn (single_pair_injOn n k₁ k₂),
    Finset.card_product, Finset.card_fin, card_puncturedIcc_neg_natCast_natCast,
    weightTwoFinset, Finset.card_image_of_injOn (double_pair_injOn n k₁ k₂),
    Finset.card_product, Finset.card_product, card_lt_pairs_fin,
    card_puncturedIcc_neg_natCast_natCast, sq]

/-- The `Set.ncard` of the two-coordinate error ball `𝓑(n, 2, k₁, k₂)` is
`1 + n * (k₁ + k₂) + n.choose 2 * (k₁ + k₂) ^ 2`. -/
theorem ncard_errorBall_two (n k₁ k₂ : ℕ) :
    (errorBall n 2 k₁ k₂).ncard =
      1 + n * (k₁ + k₂) + n.choose 2 * (k₁ + k₂) ^ 2 := by
  rw [← coe_errorBallFinset, Set.ncard_coe_finset, card_errorBallFinset_two]

/-! ### 2. Tilings and lattice tilings of `ℤⁿ` -/

/-- A subset `C ⊆ ℤⁿ` forms a translational tiling of `ℤⁿ` by `V ⊆ ℤⁿ` if the translates `V + c`
for `c ∈ C` cover `ℤⁿ` and are pairwise disjoint. -/
def IsTiling {n : ℕ} (V C : Set (Fin n → ℤ)) : Prop :=
  (∀ x : Fin n → ℤ, ∃ c ∈ C, x ∈ (· + c) '' V) ∧
    C.PairwiseDisjoint (fun c ↦ (· + c) '' V)

theorem isTiling_def {n : ℕ} (V C : Set (Fin n → ℤ)) :
    IsTiling V C ↔
      (∀ x : Fin n → ℤ, ∃ c ∈ C, x ∈ (· + c) '' V) ∧
        C.PairwiseDisjoint (fun c ↦ (· + c) '' V) :=
  Iff.rfl

@[simp, grind =]
theorem isTiling_iff {n : ℕ} {V C : Set (Fin n → ℤ)} :
    IsTiling V C ↔
      (∀ x : Fin n → ℤ, ∃ c ∈ C, x ∈ (· + c) '' V) ∧
        C.PairwiseDisjoint (fun c ↦ (· + c) '' V) :=
  Iff.rfl

/-- Translational tiling of `ℤⁿ` by `V` along `C` is equivalent to `AddSubgroup.IsComplement V C`,
i.e., bijectivity of `(v, c) ↦ v + c` from `V × C` onto `ℤⁿ`. -/
theorem isTiling_iff_isComplement {n : ℕ} {V C : Set (Fin n → ℤ)} :
    IsTiling V C ↔ AddSubgroup.IsComplement V C := by
  constructor
  · rintro ⟨hcov, hdisj⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro ⟨⟨v₁, hv₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨c₂, hc₂⟩⟩ heq
      dsimp only at heq
      have hc : c₁ = c₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hc₁ hc₂ hne) ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, heq.symm⟩
      subst hc
      exact Prod.ext (Subtype.ext (add_right_cancel heq)) rfl
    · obtain ⟨c, hc, v, hv, rfl⟩ := hcov x
      exact ⟨(⟨v, hv⟩, ⟨c, hc⟩), rfl⟩
  · intro hbij
    refine ⟨fun x ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ Set.disjoint_left.mpr ?_⟩
    · obtain ⟨⟨⟨v, hv⟩, ⟨c, hc⟩⟩, rfl⟩ := hbij.2 x
      exact ⟨c, hc, v, hv, rfl⟩
    · rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, heq⟩
      have hinj := hbij.1 (a₁ := (⟨v₁, hv₁⟩, ⟨c₁, hc₁⟩)) (a₂ := (⟨v₂, hv₂⟩, ⟨c₂, hc₂⟩)) heq.symm
      exact hne (congr_arg (Subtype.val ∘ Prod.snd) hinj)

/-- An additive subgroup `L ≤ ℤⁿ` forms a lattice tiling of `ℤⁿ` by `V` if `(L : Set (Fin n → ℤ))`
tiles `ℤⁿ` by `V`. -/
def IsLatticeTiling {n : ℕ} (V : Set (Fin n → ℤ)) (L : AddSubgroup (Fin n → ℤ)) : Prop :=
  IsTiling V (L : Set (Fin n → ℤ))

theorem isLatticeTiling_def {n : ℕ} (V : Set (Fin n → ℤ)) (L : AddSubgroup (Fin n → ℤ)) :
    IsLatticeTiling V L ↔ IsTiling V (L : Set (Fin n → ℤ)) :=
  Iff.rfl

@[simp, grind =]
theorem isLatticeTiling_iff {n : ℕ} {V : Set (Fin n → ℤ)} {L : AddSubgroup (Fin n → ℤ)} :
    IsLatticeTiling V L ↔ IsTiling V (L : Set (Fin n → ℤ)) :=
  Iff.rfl

/-- A subset `V ⊆ ℤⁿ` admits a lattice tiling of `ℤⁿ` if `IsLatticeTiling V L` holds for some
additive subgroup `L` of `ℤⁿ`. -/
def HasLatticeTiling {n : ℕ} (V : Set (Fin n → ℤ)) : Prop :=
  ∃ L : AddSubgroup (Fin n → ℤ), IsLatticeTiling V L

theorem hasLatticeTiling_def {n : ℕ} (V : Set (Fin n → ℤ)) :
    HasLatticeTiling V ↔ ∃ L : AddSubgroup (Fin n → ℤ), IsLatticeTiling V L :=
  Iff.rfl

@[simp, grind =]
theorem hasLatticeTiling_iff {n : ℕ} {V : Set (Fin n → ℤ)} :
    HasLatticeTiling V ↔ ∃ L : AddSubgroup (Fin n → ℤ), IsLatticeTiling V L :=
  Iff.rfl

/-! ### 3. Group ring operations -/

/-- For an integer `t : ℤ` and an element `A = ∑ g, a_g g` of the group ring `ℤ[G]`,
`groupRingPow t A` is `A^{(t)} = ∑ g, a_g g^t`. -/
noncomputable def groupRingPow {G : Type*} [Group G] (t : ℤ) (A : MonoidAlgebra ℤ G) :
    MonoidAlgebra ℤ G :=
  A.mapDomain (fun g : G ↦ g ^ t)

theorem groupRingPow_def {G : Type*} [Group G] (t : ℤ) (A : MonoidAlgebra ℤ G) :
    groupRingPow t A = A.mapDomain (fun g : G ↦ g ^ t) :=
  rfl

@[simp, grind =]
theorem groupRingPow_single {G : Type*} [Group G] (t : ℤ) (g : G) (a : ℤ) :
    groupRingPow t (MonoidAlgebra.single g a) = MonoidAlgebra.single (g ^ t) a :=
  MonoidAlgebra.mapDomain_single

@[simp]
theorem groupRingPow_zero {G : Type*} [Group G] (t : ℤ) :
    groupRingPow t (0 : MonoidAlgebra ℤ G) = 0 :=
  MonoidAlgebra.mapDomain_zero _

@[simp]
theorem groupRingPow_one {G : Type*} [Group G] (t : ℤ) :
    groupRingPow t (1 : MonoidAlgebra ℤ G) = 1 := by
  rw [MonoidAlgebra.one_def, groupRingPow_single, one_zpow, ← MonoidAlgebra.one_def]

@[simp]
theorem groupRingPow_add {G : Type*} [Group G] (t : ℤ) (A B : MonoidAlgebra ℤ G) :
    groupRingPow t (A + B) = groupRingPow t A + groupRingPow t B :=
  MonoidAlgebra.mapDomain_add _ A B

@[simp]
theorem groupRingPow_neg {G : Type*} [Group G] (t : ℤ) (A : MonoidAlgebra ℤ G) :
    groupRingPow t (-A) = -groupRingPow t A :=
  eq_neg_of_add_eq_zero_left <| by rw [← groupRingPow_add, neg_add_cancel, groupRingPow_zero]

@[simp]
theorem groupRingPow_sub {G : Type*} [Group G] (t : ℤ) (A B : MonoidAlgebra ℤ G) :
    groupRingPow t (A - B) = groupRingPow t A - groupRingPow t B := by
  rw [sub_eq_add_neg, groupRingPow_add, groupRingPow_neg, ← sub_eq_add_neg]

private noncomputable def groupRingPowAddHom {G : Type*} [Group G] (t : ℤ) :
    MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ G where
  toFun := groupRingPow t
  map_zero' := groupRingPow_zero t
  map_add' := groupRingPow_add t

/-- Scalar multiplication by `c : ℤ` commutes with `groupRingPow t`. -/
theorem groupRingPow_zsmul {G : Type*} [Group G] (t c : ℤ) (A : MonoidAlgebra ℤ G) :
    groupRingPow t (c • A) = c • groupRingPow t A :=
  map_zsmul (groupRingPowAddHom t) c A

/-- `groupRingPow t` distributes over finite sums in `MonoidAlgebra ℤ G`. -/
theorem groupRingPow_sum {G : Type*} [Group G] {ι : Type*} (t : ℤ) (s : Finset ι)
    (f : ι → MonoidAlgebra ℤ G) :
    groupRingPow t (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingPow t (f i) :=
  map_sum (groupRingPowAddHom t) f s

@[simp]
theorem groupRingPow_mul {G : Type*} [CommGroup G] (t : ℤ) (A B : MonoidAlgebra ℤ G) :
    groupRingPow t (A * B) = groupRingPow t A * groupRingPow t B :=
  MonoidAlgebra.mapDomain_mul (zpowGroupHom t) A B

/-- The sum `∑_{g ∈ G} g` of all elements in `MonoidAlgebra ℤ G` for a finite type `G`. -/
noncomputable def groupRingUniv (G : Type*) [Fintype G] : MonoidAlgebra ℤ G :=
  ∑ g : G, MonoidAlgebra.single g (1 : ℤ)

theorem groupRingUniv_def (G : Type*) [Fintype G] :
    groupRingUniv G = ∑ g : G, MonoidAlgebra.single g (1 : ℤ) :=
  rfl

@[simp]
theorem groupRingUniv_apply (G : Type*) [Fintype G] (g : G) :
    (groupRingUniv G).coeff g = 1 := by
  classical
  simp [groupRingUniv, Finsupp.single_apply]

/-! ### 4. Finite abelian group characterization of lattice tilings -/

/-- If a group homomorphism `φ : Multiplicative (ℤⁿ) →* G` restricts bijectively to `V`, then `V`
admits a lattice tiling of `ℤⁿ`. -/
theorem hasLatticeTiling_of_bijective {n : ℕ} {V : Set (Fin n → ℤ)} {G : Type*}
    [Group G] (φ : Multiplicative (Fin n → ℤ) →* G)
    (hbij : Function.Bijective (V.domRestrict (fun x ↦ φ (Multiplicative.ofAdd x)))) :
    HasLatticeTiling V := by
  let L : AddSubgroup (Fin n → ℤ) :=
    { carrier := {c | φ (Multiplicative.ofAdd c) = 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change φ (Multiplicative.ofAdd a) = 1 at ha
        change φ (Multiplicative.ofAdd b) = 1 at hb
        change φ (Multiplicative.ofAdd (a + b)) = 1
        rw [ofAdd_add, map_mul, ha, hb, mul_one]
      neg_mem' := fun {a} ha ↦ by
        change φ (Multiplicative.ofAdd a) = 1 at ha
        change φ (Multiplicative.ofAdd (-a)) = 1
        rw [ofAdd_neg, map_inv, ha, inv_one] }
  refine ⟨L, isLatticeTiling_iff.mpr (isTiling_iff_isComplement.mpr ⟨?_, ?_⟩)⟩
  · rintro ⟨⟨v₁, hv₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨c₂, hc₂⟩⟩ heq
    dsimp only at heq
    have hφ := congr_arg (fun x ↦ φ (Multiplicative.ofAdd x)) heq
    simp only [ofAdd_add, map_mul] at hφ
    rw [show φ (Multiplicative.ofAdd c₁) = 1 from hc₁,
      show φ (Multiplicative.ofAdd c₂) = 1 from hc₂, mul_one, mul_one] at hφ
    have hv : (⟨v₁, hv₁⟩ : V) = ⟨v₂, hv₂⟩ := hbij.1 hφ
    have hv_val : v₁ = v₂ := congr_arg Subtype.val hv
    subst hv_val
    exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))
  · intro x
    obtain ⟨⟨v, hv⟩, hvx⟩ := hbij.2 (φ (Multiplicative.ofAdd x))
    have hmem : x - v ∈ L := by
      change φ (Multiplicative.ofAdd (x - v)) = 1
      rw [ofAdd_sub, map_div, div_eq_one]
      exact hvx.symm
    exact ⟨(⟨v, hv⟩, ⟨x - v, hmem⟩), add_sub_cancel v x⟩

/-- A finite subset `V ⊆ ℤⁿ` admits a lattice tiling of `ℤⁿ` if and only if there exist a finite
commutative group `G` with `|G| = |V|` and a group homomorphism `φ : Multiplicative (ℤⁿ) →* G`
whose restriction to `V` is bijective. -/
theorem hasLatticeTiling_iff_exists_commGroup {n : ℕ} {V : Set (Fin n → ℤ)} (hV : V.Finite) :
    HasLatticeTiling V ↔
      ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G)
        (φ : Multiplicative (Fin n → ℤ) →* G),
        Fintype.card G = V.ncard ∧
          Function.Bijective (V.domRestrict (fun x ↦ φ (Multiplicative.ofAdd x))) := by
  constructor
  · rintro ⟨L, hL⟩
    have hcomp : AddSubgroup.IsComplement V (L : Set (Fin n → ℤ)) :=
      isTiling_iff_isComplement.mp hL
    let G := Multiplicative ((Fin n → ℤ) ⧸ L)
    let φ : Multiplicative (Fin n → ℤ) →* G :=
      { toFun := fun x ↦ Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd x))
        map_one' := by change Multiplicative.ofAdd (QuotientAddGroup.mk (0 : Fin n → ℤ)) = 1; simp
        map_mul' := fun x y ↦ by
          change Multiplicative.ofAdd (QuotientAddGroup.mk (x.toAdd + y.toAdd)) =
            Multiplicative.ofAdd (QuotientAddGroup.mk x.toAdd) *
              Multiplicative.ofAdd (QuotientAddGroup.mk y.toAdd)
          rw [QuotientAddGroup.mk_add, ofAdd_add] }
    have hbij : Function.Bijective (V.domRestrict (fun x ↦ φ (Multiplicative.ofAdd x))) := by
      refine ⟨?_, fun g ↦ ?_⟩
      · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
        have hmk : (QuotientAddGroup.mk v₁ : (Fin n → ℤ) ⧸ L) = QuotientAddGroup.mk v₂ :=
          Multiplicative.ofAdd.injective heq
        rw [QuotientAddGroup.eq] at hmk
        have hpair :
            (⟨v₂, hv₂⟩, ⟨-(-v₁ + v₂), L.neg_mem hmk⟩) =
              ((⟨v₁, hv₁⟩, ⟨0, L.zero_mem⟩) : V × L) :=
          hcomp.1 (by ext i; change v₂ i + -(-v₁ i + v₂ i) = v₁ i + 0; omega)
        exact (Prod.ext_iff.mp hpair).1.symm
      · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd g)
        obtain ⟨⟨⟨v, hv⟩, ⟨c, hc⟩⟩, hvc⟩ := hcomp.2 x
        dsimp only at hvc
        refine ⟨⟨v, hv⟩, Multiplicative.toAdd.injective ?_⟩
        change QuotientAddGroup.mk v = Multiplicative.toAdd g
        rw [← hx, QuotientAddGroup.eq, show -v + x = c by rw [← hvc, neg_add_cancel_left]]
        exact hc
    let fV : Fintype V := hV.fintype
    let eVG : V ≃ G := Equiv.ofBijective _ hbij
    let fG : Fintype G := Fintype.ofEquiv V eVG
    refine ⟨G, inferInstance, fG, φ, ?_, hbij⟩
    rw [← @Fintype.card_of_bijective _ _ fV fG _ eVG.bijective, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  · rintro ⟨G, _, _, φ, -, hbij⟩
    exact hasLatticeTiling_of_bijective φ hbij

/-! ### 5. Power sets and pair power sets in groups -/

/-- The `i`-th power set `T^{(i)} = {g^i | g ∈ T}` of a subset `T` of a group `G`. -/
def powerSet {G : Type*} [Group G] (T : Set G) (i : ℤ) : Set G :=
  (fun g : G ↦ g ^ i) '' T

theorem powerSet_def {G : Type*} [Group G] (T : Set G) (i : ℤ) :
    powerSet T i = (fun g : G ↦ g ^ i) '' T :=
  rfl

@[simp, grind =]
theorem mem_powerSet {G : Type*} [Group G] {T : Set G} {i : ℤ} {x : G} :
    x ∈ powerSet T i ↔ ∃ g ∈ T, g ^ i = x :=
  Iff.rfl

/-- `T^{(-i)}` and `T^{(i)}` have the same `Set.ncard` via group inversion. -/
theorem ncard_powerSet_neg {G : Type*} [Group G] (T : Set G) (i : ℤ) :
    (powerSet T (-i)).ncard = (powerSet T i).ncard := by
  have heq : powerSet T (-i) = (fun x : G ↦ x⁻¹) '' powerSet T i := by
    ext x; simp [powerSet, zpow_neg, inv_eq_iff_eq_inv]
  rw [heq, Set.ncard_image_of_injective _ inv_injective]

/-- The distinct-pair power product set `S(i, j) = {g^i * h^j | g, h ∈ T, g ≠ h}`. -/
def pairPowerSet {G : Type*} [Group G] (T : Set G) (i j : ℤ) : Set G :=
  {x : G | ∃ g ∈ T, ∃ h ∈ T, g ≠ h ∧ g ^ i * h ^ j = x}

theorem pairPowerSet_def {G : Type*} [Group G] (T : Set G) (i j : ℤ) :
    pairPowerSet T i j = {x : G | ∃ g ∈ T, ∃ h ∈ T, g ≠ h ∧ g ^ i * h ^ j = x} :=
  rfl

@[simp, grind =]
theorem mem_pairPowerSet {G : Type*} [Group G] {T : Set G} {i j : ℤ} {x : G} :
    x ∈ pairPowerSet T i j ↔ ∃ g ∈ T, ∃ h ∈ T, g ≠ h ∧ g ^ i * h ^ j = x :=
  Iff.rfl

/-- In a commutative group, `S(i, j) = S(j, i)`. -/
theorem pairPowerSet_comm {G : Type*} [CommGroup G] (T : Set G) (i j : ℤ) :
    pairPowerSet T i j = pairPowerSet T j i := by
  ext x
  exact ⟨fun ⟨g, hg, h, hh, hne, heq⟩ ↦ ⟨h, hh, g, hg, hne.symm, by rw [mul_comm, heq]⟩,
    fun ⟨g, hg, h, hh, hne, heq⟩ ↦ ⟨h, hh, g, hg, hne.symm, by rw [mul_comm, heq]⟩⟩

/-- In a commutative group, `S(-i, -j)` and `S(i, j)` have the same `Set.ncard`. -/
theorem ncard_pairPowerSet_neg {G : Type*} [CommGroup G] (T : Set G) (i j : ℤ) :
    (pairPowerSet T (-i) (-j)).ncard = (pairPowerSet T i j).ncard := by
  have heq : pairPowerSet T (-i) (-j) = (fun x : G ↦ x⁻¹) '' pairPowerSet T i j := by
    ext x
    simp only [mem_pairPowerSet, Set.mem_image]
    exact ⟨fun ⟨g, hg, h, hh, hne, hmul⟩ ↦ ⟨g ^ i * h ^ j, ⟨g, hg, h, hh, hne, rfl⟩,
        by rw [mul_inv, ← zpow_neg, ← zpow_neg, hmul]⟩,
      fun ⟨_, ⟨g, hg, h, hh, hne, rfl⟩, hinv⟩ ↦ ⟨g, hg, h, hh, hne,
        by rw [← hinv, mul_inv, zpow_neg, zpow_neg]⟩⟩
  rw [heq, Set.ncard_image_of_injective _ inv_injective]


end Papers.arxiv_2505_08495
