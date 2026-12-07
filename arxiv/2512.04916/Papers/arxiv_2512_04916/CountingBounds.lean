module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04916.TailForbidden

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Multiplicative Tuple Counting, Macro Bound, and Perfect-Power Estimates

This module formalizes the multiplicative tuple-counting lemma, the repetition-count
macro union bound, and the perfect-power cardinality bounds used across the
case analysis of Section 2 in *Monochromatic products in random integer sets*
(`arXiv:2512.04916v2`), proved under standard Lean axioms.

## Main declarations

- **Multiplicative tuple counting**: `card_tuples_pow_le`, `lemma_ei`,
  `card_fin_tuples_of_counts_le`.
- **Repetition count & macro union bound**: `ForbiddenTuple.xSeq`,
  `ForbiddenTuple.xNonOneCount`, `ForbiddenTuple.xDistinctNonOneCount`, `ForbiddenTuple.repCount`,
  `card_tailForbidden_of_counts_le`, `macro_tail_bound`.
- **Perfect-power cardinality bounds**: `card_squares_Icc_le`, `card_cubes_Icc_le`,
  `eventually_card_perfectPow_ge_four_Icc_le`.

## Source correspondence

Formalizes Lemma `\label{ei}` (`main.tex:572--581`), Corollary `\label{macro}`
(`main.tex:596--613`), and the auxiliary perfect-power cardinality bounds from
`main.tex` (`arXiv:2512.04916v2`) under standard Lean axioms. Note
that in Corollary `\label{macro}` (`main.tex:606--610`), the stated intermediate tuple bound
`n^{1 - r/9} D(n)^{r_2}` omits the constant partition multiplicity over `{x, y, z, u, v, w}` and
the `D(n)^2` factor for choosing `(d, e, f)` given `c`; both are absorbed by
`ω(n)^s = D(n)^{100s}` in `macro_tail_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 3. Multiplicative tuple counting and shape counts -/

section MultiplicativeCounting

/-- Multiplicative tuple-counting bound: the number of `k`-tuples `(a_1, ..., a_k) ∈ [n]^k` with
`∏ i, a_i ^ e_i ≤ n` and `a_i ≥ t` whenever `e_i ≥ 2` (for `∀ i, 1 ≤ e_i` and `1 ≤ t`) is at
most `n * t ^ (k - ∑ i, e_i) * D(n) ^ k`. -/
theorem card_tuples_pow_le {k n : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i) :
    (#((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun a ↦
      (∀ i, 2 ≤ e i → t ≤ (a i : ℝ)) ∧ ∏ i, a i ^ e i ≤ n) : ℝ) ≤
      (n : ℝ) * t ^ ((k : ℝ) - (∑ i, e i : ℕ)) * (maxDivisors n : ℝ) ^ k := by
  classical
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let E : ℕ := ∑ i : Fin k, e i
  have hk_le_E : k ≤ E := by
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, e i := Finset.sum_le_sum fun i _ ↦ he i
  let M : ℕ := ⌊(n : ℝ) * t ^ ((k : ℝ) - (E : ℝ))⌋₊
  let F := (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun a ↦
    (∀ i, 2 ≤ e i → t ≤ (a i : ℝ)) ∧ ∏ i, a i ^ e i ≤ n
  let amb : Finset (Σ ℓ : ℕ, Fin k → ℕ) :=
    (Finset.Icc 1 M).sigma fun ℓ ↦ Fintype.piFinset fun _ : Fin k ↦ ℓ.divisors
  let emb : (Fin k → ℕ) → Σ ℓ : ℕ, Fin k → ℕ := fun a ↦ ⟨∏ i : Fin k, a i, a⟩
  have hmaps : Set.MapsTo emb (F : Set (Fin k → ℕ)) (amb : Set (Σ ℓ : ℕ, Fin k → ℕ)) := by
    intro a ha
    obtain ⟨ha_icc, ha_t, ha_prod⟩ := Finset.mem_filter.mp ha
    have ha_ge1 : ∀ i, 1 ≤ a i := fun i ↦
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha_icc i)).1
    let ℓ : ℕ := ∏ i : Fin k, a i
    have hℓ_pos : 0 < ℓ := Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (by have := ha_ge1 i; omega)
    have hℓ_le_pow : ℓ ≤ ∏ i : Fin k, a i ^ e i :=
      Finset.prod_le_prod fun i _ ↦ Nat.le_self_pow (by have := he i; omega) (a i)
    have hℓ_le_n : ℓ ≤ n := hℓ_le_pow.trans ha_prod
    have hsub_le : t ^ (E - k) ≤ ∏ i : Fin k, (a i : ℝ) ^ (e i - 1) := by
      have hsum_sub : ∑ i : Fin k, (e i - 1) = E - k := by
        zify [hk_le_E]
        have hz : ∀ i : Fin k, ((e i - 1 : ℕ) : ℤ) = (e i : ℤ) - 1 := fun i ↦ by
          have := he i; omega
        simp_rw [hz, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        dsimp only [E]
        rw [Nat.cast_sum]
      rw [← hsum_sub, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg ht_pos.le _) fun i _ ↦ ?_
      by_cases hei : 2 ≤ e i
      · exact pow_le_pow_left₀ ht_pos.le (ha_t i hei) (e i - 1)
      · have he1 : e i = 1 := by have := he i; omega
        simp [he1]
    have hmul_le : (ℓ : ℝ) * t ^ (E - k) ≤ (n : ℝ) := by
      calc
        (ℓ : ℝ) * t ^ (E - k)
            ≤ (∏ i : Fin k, (a i : ℝ)) * (∏ i : Fin k, (a i : ℝ) ^ (e i - 1)) := by
          rw [Nat.cast_prod]
          exact mul_le_mul_of_nonneg_left hsub_le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        _ = ∏ i : Fin k, ((a i : ℝ) * (a i : ℝ) ^ (e i - 1)) := Finset.prod_mul_distrib.symm
        _ = ∏ i : Fin k, (a i : ℝ) ^ e i := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← pow_succ', Nat.sub_add_cancel (he i)]
        _ = ((∏ i : Fin k, a i ^ e i : ℕ) : ℝ) := by
          rw [Nat.cast_prod]; congr; ext i; rw [Nat.cast_pow]
        _ ≤ (n : ℝ) := Nat.cast_le.mpr ha_prod
    have hℓ_le_M : ℓ ≤ M := by
      refine Nat.le_floor ?_
      have hexp : (k : ℝ) - (E : ℝ) = -((E - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk_le_E]; ring
      rw [hexp, Real.rpow_neg ht_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos ht_pos (E - k))]
      exact hmul_le
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_pos, hℓ_le_M⟩,
      Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr ?_⟩
    exact ⟨Finset.dvd_prod_of_mem a (Finset.mem_univ i), hℓ_pos.ne'⟩
  have hinj : Set.InjOn emb (F : Set (Fin k → ℕ)) := fun _ _ _ _ h ↦
    eq_of_heq (Sigma.ext_iff.mp h).2
  have hM_le : (M : ℝ) ≤ (n : ℝ) * t ^ ((k : ℝ) - (E : ℝ)) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg ht_pos.le _))
  have hℓ_dvd_n : ∀ ℓ ∈ Finset.Icc 1 M, ℓ ≤ n → ℓ.divisors.card ^ k ≤ (maxDivisors n) ^ k :=
    fun ℓ hℓ hℓn ↦
      Nat.pow_le_pow_left (card_divisors_le_maxDivisors (Finset.mem_Icc.mp hℓ).1 hℓn) k
  have hkE_real : (k : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hk_le_E
  have hsum_amb : (#amb : ℝ) ≤ (M : ℝ) * (maxDivisors n : ℝ) ^ k := by
    have hnat : #amb ≤ M * (maxDivisors n) ^ k := by
      calc
        #amb = ∑ ℓ ∈ Finset.Icc 1 M, #(Fintype.piFinset fun _ : Fin k ↦ ℓ.divisors) :=
          Finset.card_sigma _ _
        _ = ∑ ℓ ∈ Finset.Icc 1 M, (ℓ.divisors.card) ^ k := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; simp
        _ ≤ ∑ _ℓ ∈ Finset.Icc 1 M, (maxDivisors n) ^ k := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          by_cases hℓn : ℓ ≤ n
          · exact hℓ_dvd_n ℓ hℓ hℓn
          · have hlt : (n : ℝ) < (ℓ : ℝ) := Nat.cast_lt.mpr (by omega)
            exfalso
            have hℓ_le_M' : (ℓ : ℝ) ≤ (n : ℝ) * t ^ ((k : ℝ) - (E : ℝ)) :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hℓ).2).trans hM_le
            have hrpow_le1 : t ^ ((k : ℝ) - (E : ℝ)) ≤ 1 := by
              calc
                t ^ ((k : ℝ) - (E : ℝ)) ≤ t ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le ht (by linarith)
                _ = 1 := Real.rpow_zero t
            have hnr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
        _ = M * (maxDivisors n) ^ k := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    exact_mod_cast hnat
  calc
    (#F : ℝ) ≤ (#amb : ℝ) := Nat.cast_le.mpr (Finset.card_le_card_of_injOn emb hmaps hinj)
    _ ≤ (M : ℝ) * (maxDivisors n : ℝ) ^ k := hsum_amb
    _ ≤ (n : ℝ) * t ^ ((k : ℝ) - (E : ℝ)) * (maxDivisors n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)

/-- Multiplicative tuple-counting bound for ordered exponents `1 ≤ e_0 ≤ ... ≤ e_{k-1}`: the
number of `k`-tuples `(a_0, ..., a_{k-1}) ∈ [n]^k` with `∏ i, a_i ^ e_i ≤ n` and `a_i ≥ t`
whenever `e_i ≥ 2` is at most `n * t ^ (k - ∑ i, e_i) * D(n) ^ k`. -/
theorem lemma_ei {k n : ℕ} (hk : 0 < k) {t : ℝ} (ht : 1 ≤ t)
    (e : Fin k → ℕ) (he1 : 1 ≤ e ⟨0, hk⟩) (he_mono : Monotone e) :
    (#((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter fun a ↦
      (∀ i, 2 ≤ e i → t ≤ (a i : ℝ)) ∧ ∏ i, a i ^ e i ≤ n) : ℝ) ≤
      (n : ℝ) * t ^ ((k : ℝ) - (∑ i, e i : ℕ)) * (maxDivisors n : ℝ) ^ k :=
  card_tuples_pow_le ht e fun i ↦
    he1.trans (he_mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _))

/-- Tuple-counting bound by length `m`, non-`1` count `r₁`, distinct non-`1` count `r₂`, and
product upper bound `N ≤ n`. -/
theorem card_fin_tuples_of_counts_le {m n N : ℕ} (hNn : N ≤ n)
    {t : ℝ} (ht : 1 ≤ t) (r₁ r₂ : ℕ) :
    (#((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter fun f ↦
      (∀ i, f i = 1 ∨ t ≤ (f i : ℝ)) ∧
      #{i : Fin m | f i ≠ 1} = r₁ ∧
      #((Finset.univ.image f) \ {1}) = r₂ ∧
      ∏ i : Fin m, f i ≤ N) : ℝ) ≤
      (((m + 1 : ℕ) ^ m : ℕ) : ℝ) * (N : ℝ) * t ^ ((r₂ : ℝ) - (r₁ : ℝ)) *
        (maxDivisors n : ℝ) ^ r₂ := by
  classical
  let F := (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter fun f ↦
    (∀ i, f i = 1 ∨ t ≤ (f i : ℝ)) ∧
    #{i : Fin m | f i ≠ 1} = r₁ ∧
    #((Finset.univ.image f) \ {1}) = r₂ ∧
    ∏ i : Fin m, f i ≤ N
  let repIdx : (Fin m → ℕ) → Fin m → Option (Fin m) := fun f i ↦
    if h1 : f i = 1 then none
    else some ((Finset.univ.filter fun j : Fin m ↦ f j = f i).min' ⟨i, by simp⟩)
  let Fφ (φ : Fin m → Option (Fin m)) : Finset (Fin m → ℕ) := F.filter fun f ↦ repIdx f = φ
  have hcov : F ⊆ (Finset.univ : Finset (Fin m → Option (Fin m))).biUnion Fφ := fun f hf ↦
    Finset.mem_biUnion.mpr ⟨repIdx f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
  have hFφ_card (φ : Fin m → Option (Fin m)) :
      (#(Fφ φ) : ℝ) ≤ (N : ℝ) * t ^ ((r₂ : ℝ) - (r₁ : ℝ)) * (maxDivisors n : ℝ) ^ r₂ := by
    by_cases hne : (Fφ φ).Nonempty
    · obtain ⟨f₀, hf₀⟩ := hne
      obtain ⟨hf₀F, hφ_eq⟩ := Finset.mem_filter.mp hf₀
      obtain ⟨_, hf₀_t, hf₀_r1, hf₀_r2, _⟩ := Finset.mem_filter.mp hf₀F
      let J : Finset (Fin m) :=
        Finset.univ.filter fun j : Fin m ↦ f₀ j ≠ 1 ∧ repIdx f₀ j = some j
      have hJ_val_eq : ∀ j ∈ J, ∀ j' ∈ J, f₀ j = f₀ j' → j = j' := by
        intro j hj j' hj' hval
        obtain ⟨_, hrep_j⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨_, hrep_j'⟩ := (Finset.mem_filter.mp hj').2
        have hrep_eq : repIdx f₀ j = repIdx f₀ j' := by
          have hj'1 : f₀ j' ≠ 1 := (Finset.mem_filter.mp hj').2.1
          simp [repIdx, hj'1, hval]
        rw [hrep_j, hrep_j', Option.some.injEq] at hrep_eq
        exact hrep_eq
      have hJ_card : #J = r₂ := by
        rw [← hf₀_r2]
        refine Finset.card_bij (fun j _ ↦ f₀ j) ?_ hJ_val_eq ?_
        · intro j hj
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
              Finset.notMem_singleton.mpr (Finset.mem_filter.mp hj).2.1⟩
        · intro v hv
          obtain ⟨hv_img, hv1⟩ := Finset.mem_sdiff.mp hv
          rw [Finset.mem_singleton] at hv1
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv_img
          let S_i := Finset.univ.filter fun j : Fin m ↦ f₀ j = f₀ i
          have hS_ne : S_i.Nonempty := ⟨i, by simp [S_i]⟩
          let j₀ := S_i.min' hS_ne
          have hj₀S : j₀ ∈ S_i := Finset.min'_mem S_i hS_ne
          have hj₀_eq : f₀ j₀ = f₀ i := (Finset.mem_filter.mp hj₀S).2
          have hj₀_ne1 : f₀ j₀ ≠ 1 := hj₀_eq ▸ hv1
          have hS_eq : (Finset.univ.filter fun j : Fin m ↦ f₀ j = f₀ j₀) = S_i := by
            ext k; simp [S_i, hj₀_eq]
          refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ne1, ?_⟩, hj₀_eq⟩
          simp [repIdx, hj₀_ne1, hS_eq, j₀]
      let eJ : J ≃ Fin r₂ := (Fintype.equivFinOfCardEq (by simpa using hJ_card))
      let idxOf : Fin r₂ → Fin m := fun k ↦ (eJ.symm k).1
      let e : Fin r₂ → ℕ := fun k ↦ #{i : Fin m | repIdx f₀ i = some (idxOf k)}
      have hrep_mem : ∀ i : Fin m, f₀ i ≠ 1 → ∃ k : Fin r₂, repIdx f₀ i = some (idxOf k) := by
        intro i hi
        let S_i := Finset.univ.filter fun j : Fin m ↦ f₀ j = f₀ i
        let j₀ := S_i.min' ⟨i, by simp [S_i]⟩
        have hj₀_eq : f₀ j₀ = f₀ i := (Finset.mem_filter.mp (Finset.min'_mem S_i _)).2
        have hj₀_ne1 : f₀ j₀ ≠ 1 := hj₀_eq ▸ hi
        have hS_eq : (Finset.univ.filter fun j : Fin m ↦ f₀ j = f₀ j₀) = S_i := by
          ext x; simp [S_i, hj₀_eq]
        have hj₀J : j₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ne1, by
          simp [repIdx, hj₀_ne1, hS_eq, j₀]⟩
        refine ⟨eJ ⟨j₀, hj₀J⟩, ?_⟩
        simp [repIdx, hi, idxOf, j₀, S_i]
      have he_ge1 : ∀ k : Fin r₂, 1 ≤ e k := by
        intro k
        have hkJ : idxOf k ∈ J := (eJ.symm k).2
        have hrepk : repIdx f₀ (idxOf k) = some (idxOf k) := (Finset.mem_filter.mp hkJ).2.2
        exact Finset.card_pos.mpr ⟨idxOf k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrepk⟩⟩
      have he_sum : ∑ k : Fin r₂, e k = r₁ := by
        rw [← hf₀_r1, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, hrep_p⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 ↦ ?_⟩
          simp [repIdx, h1] at hrep_p
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
          rw [← heq] at h2
          have hid : idxOf p₁.1 = idxOf p₂.1 := Option.some.inj (h1.symm.trans h2)
          have hk : p₁.1 = p₂.1 := eJ.symm.injective (Subtype.ext hid)
          exact Sigma.ext hk (by simp [heq])
        · intro i hi
          have hi1 : f₀ i ≠ 1 := (Finset.mem_filter.mp hi).2
          obtain ⟨k, hk⟩ := hrep_mem i hi1
          exact ⟨⟨k, i⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, rfl⟩
      have hf_vals : ∀ f ∈ Fφ φ,
          (∀ i, f i = 1 ↔ repIdx f₀ i = none) ∧
          (∀ i k, repIdx f₀ i = some (idxOf k) → f i = f (idxOf k)) := by
        intro f hf
        obtain ⟨_, hrep_eq⟩ := Finset.mem_filter.mp hf
        have hrep : repIdx f = repIdx f₀ := hrep_eq.trans hφ_eq.symm
        refine ⟨fun i ↦ ?_, fun i k hk ↦ ?_⟩
        · rw [← hrep]
          dsimp [repIdx]
          split_ifs with h1 <;> simp [h1]
        · rw [← hrep] at hk
          have hi1 : f i ≠ 1 := by
            intro h1; simp [repIdx, h1] at hk
          have hidx1 : f (idxOf k) ≠ 1 := by
            intro h1
            have hnone : repIdx f₀ (idxOf k) = none := by
              rw [← hrep]; simp [repIdx, h1]
            have hsome := (Finset.mem_filter.mp (eJ.symm k).2).2.2
            rw [hsome] at hnone; cases hnone
          have hmin : (Finset.univ.filter fun j : Fin m ↦ f j = f i).min' ⟨i, by simp⟩ =
              idxOf k := by
            simpa [repIdx, hi1] using hk
          have hmem := Finset.min'_mem (Finset.univ.filter fun j : Fin m ↦ f j = f i)
            ⟨i, by simp⟩
          rw [hmin] at hmem
          exact (Finset.mem_filter.mp hmem).2.symm
      let G := (Fintype.piFinset fun _ : Fin r₂ ↦ Finset.Icc 1 N).filter fun g ↦
        (∀ k, 2 ≤ e k → t ≤ (g k : ℝ)) ∧ ∏ k, g k ^ e k ≤ N
      let proj : (Fin m → ℕ) → Fin r₂ → ℕ := fun f k ↦ f (idxOf k)
      have hmaps_G : Set.MapsTo proj (Fφ φ : Set (Fin m → ℕ)) (G : Set (Fin r₂ → ℕ)) := by
        intro f hf
        have hfv := hf_vals f hf
        obtain ⟨hfF, _⟩ := Finset.mem_filter.mp hf
        obtain ⟨hf_icc, hf_t, _, _, hf_prod⟩ := Finset.mem_filter.mp hfF
        have hf_ge1 : ∀ i, 1 ≤ f i := fun i ↦
          (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf_icc i)).1
        have hprod_eq : ∏ k : Fin r₂, f (idxOf k) ^ e k = ∏ i : Fin m, f i := by
          have hsplit : (∏ i : Fin m, f i) =
              ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ repIdx f₀ i ≠ none), f i := by
            symm
            refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact (hfv.1 i).mpr hi
          rw [hsplit]
          let part : Fin r₂ → Finset (Fin m) := fun k ↦
            Finset.univ.filter fun i : Fin m ↦ repIdx f₀ i = some (idxOf k)
          have hdisj : ((Finset.univ : Finset (Fin r₂)) : Set (Fin r₂)).PairwiseDisjoint part := by
            intro k₁ _ k₂ _ hne
            refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            rw [h1] at h2
            exact hne (eJ.symm.injective (Subtype.ext (Option.some.inj h2)))
          have hunion : (Finset.univ.filter fun i : Fin m ↦ repIdx f₀ i ≠ none) =
              Finset.univ.biUnion part := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, part]
            constructor
            · intro hne
              have hi1 : f₀ i ≠ 1 := by
                intro h1; simp [repIdx, h1] at hne
              exact hrep_mem i hi1
            · rintro ⟨k, hk⟩
              rw [hk]; simp
          rw [hunion, Finset.prod_biUnion hdisj]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          calc
            f (idxOf k) ^ e k = ∏ _i ∈ part k, f (idxOf k) := by rw [Finset.prod_const]
            _ = ∏ i ∈ part k, f i := Finset.prod_congr rfl fun i hi ↦
              (hfv.2 i k (Finset.mem_filter.mp hi).2).symm
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr ?_,
          ?_, hprod_eq.trans_le hf_prod⟩
        · refine ⟨hf_ge1 _, ?_⟩
          calc
            f (idxOf k) ≤ f (idxOf k) ^ e k := Nat.le_self_pow (by have := he_ge1 k; omega) _
            _ ≤ ∏ j : Fin r₂, f (idxOf j) ^ e j :=
              Finset.single_le_prod (fun j _ ↦ Nat.one_le_pow _ _ (hf_ge1 _)) (Finset.mem_univ k)
            _ = ∏ i : Fin m, f i := hprod_eq
            _ ≤ N := hf_prod
        · intro k _
          have hk_ne1 : f (idxOf k) ≠ 1 := by
            intro h1
            have hnone := (hfv.1 (idxOf k)).mp h1
            have hsome := (Finset.mem_filter.mp (eJ.symm k).2).2.2
            rw [hsome] at hnone; cases hnone
          exact (hf_t (idxOf k)).resolve_left hk_ne1
      have hinj_G : Set.InjOn proj (Fφ φ : Set (Fin m → ℕ)) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have h1 := hf_vals f₁ hf₁
        have h2 := hf_vals f₂ hf₂
        ext i
        by_cases hnone : repIdx f₀ i = none
        · rw [(h1.1 i).mpr hnone, (h2.1 i).mpr hnone]
        · have hi1 : f₀ i ≠ 1 := by
            intro h; simp [repIdx, h] at hnone
          obtain ⟨k, hk⟩ := hrep_mem i hi1
          rw [h1.2 i k hk, h2.2 i k hk]
          exact congrFun heq k
      let E : ℕ := ∑ k : Fin r₂, e k
      calc
        (#(Fφ φ) : ℝ) ≤ (#G : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card_of_injOn proj hmaps_G hinj_G)
        _ ≤ (N : ℝ) * t ^ ((r₂ : ℝ) - (E : ℕ)) * (maxDivisors N : ℝ) ^ r₂ :=
          card_tuples_pow_le ht e he_ge1
        _ = (N : ℝ) * t ^ ((r₂ : ℝ) - (r₁ : ℝ)) * (maxDivisors N : ℝ) ^ r₂ := by
          rw [show E = r₁ from he_sum]
        _ ≤ (N : ℝ) * t ^ ((r₂ : ℝ) - (r₁ : ℝ)) * (maxDivisors n : ℝ) ^ r₂ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg N)
            (Real.rpow_nonneg (by positivity) _))
          exact pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (maxDivisors_mono hNn)) r₂
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [hne, Finset.card_empty, Nat.cast_zero]
      positivity
  calc
    (#F : ℝ) ≤ (#((Finset.univ : Finset (Fin m → Option (Fin m))).biUnion Fφ) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hcov)
    _ ≤ ∑ φ : Fin m → Option (Fin m), (#(Fφ φ) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _φ : Fin m → Option (Fin m),
          (N : ℝ) * t ^ ((r₂ : ℝ) - (r₁ : ℝ)) * (maxDivisors n : ℝ) ^ r₂ :=
      Finset.sum_le_sum fun φ _ ↦ hFφ_card φ
    _ = (((m + 1 : ℕ) ^ m : ℕ) : ℝ) * (N : ℝ) * t ^ ((r₂ : ℝ) - (r₁ : ℝ)) *
          (maxDivisors n : ℝ) ^ r₂ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end MultiplicativeCounting

/-! ### 4. Repetition counts and Corollary `\label{macro}` -/

section MacroCorollary

/-- Sequence of the six red factors `(x, y, z, u, v, w)` of a `ForbiddenTuple`. -/
def ForbiddenTuple.xSeq (M : ForbiddenTuple) : Fin 6 → ℕ
  | 0 => M.x
  | 1 => M.y
  | 2 => M.z
  | 3 => M.u
  | 4 => M.v
  | 5 => M.w

@[simp, grind =] theorem ForbiddenTuple.xSeq_zero (M : ForbiddenTuple) : M.xSeq 0 = M.x := by rfl
@[simp, grind =] theorem ForbiddenTuple.xSeq_one (M : ForbiddenTuple) : M.xSeq 1 = M.y := by rfl
@[simp, grind =] theorem ForbiddenTuple.xSeq_two (M : ForbiddenTuple) : M.xSeq 2 = M.z := by rfl
@[simp, grind =] theorem ForbiddenTuple.xSeq_three (M : ForbiddenTuple) : M.xSeq 3 = M.u := by rfl
@[simp, grind =] theorem ForbiddenTuple.xSeq_four (M : ForbiddenTuple) : M.xSeq 4 = M.v := by rfl
@[simp, grind =] theorem ForbiddenTuple.xSeq_five (M : ForbiddenTuple) : M.xSeq 5 = M.w := by rfl

/-- Product of `M.xSeq` over `Fin 6` equals `M.x * M.y * M.z * M.u * M.v * M.w`. -/
theorem ForbiddenTuple.prod_xSeq (M : ForbiddenTuple) :
    ∏ i : Fin 6, M.xSeq i = M.x * M.y * M.z * M.u * M.v * M.w := by
  simp [Fin.prod_univ_six, mul_assoc]

/-- Number `r₁` of non-`1` entries among `(x, y, z, u, v, w)`. -/
def ForbiddenTuple.xNonOneCount (M : ForbiddenTuple) : ℕ :=
  #{i : Fin 6 | M.xSeq i ≠ 1}

/-- Number `r₂ = |{x, y, z, u, v, w} \ {1}|` of distinct non-`1` values among `(x, y, z, u, v, w)`.
-/
def ForbiddenTuple.xDistinctNonOneCount (M : ForbiddenTuple) : ℕ :=
  #((Finset.univ.image M.xSeq) \ {1})

/-- Repetition count `r = r₁ - r₂` among the non-`1` entries of `(x, y, z, u, v, w)`. -/
def ForbiddenTuple.repCount (M : ForbiddenTuple) : ℕ :=
  M.xNonOneCount - M.xDistinctNonOneCount

/-- Definitional equality for `ForbiddenTuple.xNonOneCount`. -/
theorem ForbiddenTuple.xNonOneCount_def (M : ForbiddenTuple) :
    M.xNonOneCount = #{i : Fin 6 | M.xSeq i ≠ 1} := by rfl

/-- Definitional equality for `ForbiddenTuple.xDistinctNonOneCount`. -/
theorem ForbiddenTuple.xDistinctNonOneCount_def (M : ForbiddenTuple) :
    M.xDistinctNonOneCount = #((Finset.univ.image M.xSeq) \ {1}) := by rfl

/-- Definitional equality for `ForbiddenTuple.repCount`. -/
theorem ForbiddenTuple.repCount_def (M : ForbiddenTuple) :
    M.repCount = M.xNonOneCount - M.xDistinctNonOneCount := by rfl

/-- The number of distinct non-`1` values among `(x, y, z, u, v, w)` is at most the number of
non-`1` positions. -/
theorem ForbiddenTuple.xDistinctNonOneCount_le_xNonOneCount (M : ForbiddenTuple) :
    M.xDistinctNonOneCount ≤ M.xNonOneCount := by
  rw [xDistinctNonOneCount_def, xNonOneCount_def]
  have hsub : (Finset.univ.image M.xSeq) \ {1} ⊆
      (Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i ≠ 1).image M.xSeq := by
    intro k hk
    obtain ⟨hk_img, hk1⟩ := Finset.mem_sdiff.mp hk
    rw [Finset.mem_singleton] at hk1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk_img
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- At most `6` positions of `(x, y, z, u, v, w)` are distinct from `1`. -/
theorem ForbiddenTuple.xNonOneCount_le_six (M : ForbiddenTuple) :
    M.xNonOneCount ≤ 6 := by
  rw [xNonOneCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Every tail-supported forbidden tuple has at least `4` non-`1` entries among `(x, y, z, u, v, w)`
(namely `x, y, u, v`). -/
theorem IsTailForbiddenTuple.four_le_xNonOneCount {n : ℕ} {M : ForbiddenTuple}
    (h : IsTailForbiddenTuple n M) : 4 ≤ M.xNonOneCount := by
  rw [ForbiddenTuple.xNonOneCount_def]
  have hsub : ({0, 1, 3, 4} : Finset (Fin 6)) ⊆
      Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i ≠ 1 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hi with rfl | rfl | rfl | rfl
    · exact h.x_ne_one
    · exact h.y_ne_one
    · exact h.u_ne_one
    · exact h.v_ne_one
  exact (by decide : #({0, 1, 3, 4} : Finset (Fin 6)) = 4) ▸ Finset.card_le_card hsub

/-- Cardinality bound for tail forbidden tuples with fixed `(s, r₁, r₂)`. -/
theorem card_tailForbidden_of_counts_le (n s r₁ r₂ : ℕ) (hn : 1 ≤ n) :
    (#(tailForbiddenFilter n fun M ↦
      M.effectiveSize = s ∧ M.xNonOneCount = r₁ ∧ M.xDistinctNonOneCount = r₂) : ℝ) ≤
      ((7 ^ 6 : ℕ) : ℝ) * (n : ℝ) ^ (1 - ((r₁ - r₂ : ℕ) : ℝ) / 9) *
        (maxDivisors n : ℝ) ^ (r₂ + 2) := by
  classical
  let ℱ := tailForbiddenFilter n fun M ↦
    M.effectiveSize = s ∧ M.xNonOneCount = r₁ ∧ M.xDistinctNonOneCount = r₂
  let G6 := (Fintype.piFinset fun _ : Fin 6 ↦ Finset.Icc 1 n).filter fun f ↦
    (∀ i, f i = 1 ∨ (n : ℝ) ^ (1 / 9 : ℝ) ≤ (f i : ℝ)) ∧
    #{i : Fin 6 | f i ≠ 1} = r₁ ∧
    #((Finset.univ.image f) \ {1}) = r₂ ∧
    ∏ i : Fin 6, f i ≤ n
  let amb : Finset (Σ f : Fin 6 → ℕ, ℕ × ℕ) :=
    G6.sigma fun f ↦ (∏ i : Fin 6, f i).divisors ×ˢ (∏ i : Fin 6, f i).divisors
  let emb : ForbiddenTuple → Σ f : Fin 6 → ℕ, ℕ × ℕ := fun M ↦ ⟨M.xSeq, (M.d, M.e)⟩
  have hmaps : Set.MapsTo emb (ℱ : Set ForbiddenTuple)
      (amb : Set (Σ f : Fin 6 → ℕ, ℕ × ℕ)) := by
    intro M hM
    obtain ⟨hTM, -, hr1, hr2⟩ := mem_tailForbiddenFilter.mp hM
    have hc_le : M.c ≤ n := hTM.c_le_n
    have hc0 : M.c ≠ 0 := by have := hTM.two_le_c; omega
    have hprod_eq : ∏ i : Fin 6, M.xSeq i = M.c := by
      rw [M.prod_xSeq, hTM.c_eq_xyzuvw]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      ?_, hr1, hr2, hprod_eq.symm ▸ hc_le⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · fin_cases i <;> dsimp [emb, ForbiddenTuple.xSeq]
      · exact hTM.mem_Icc_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.x_ne_one⟩)
      · exact hTM.mem_Icc_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.y_ne_one⟩)
      · exact Finset.mem_Icc.mpr ⟨hTM.one_le_z, hTM.z_le_n⟩
      · exact hTM.mem_Icc_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.u_ne_one⟩)
      · exact hTM.mem_Icc_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.v_ne_one⟩)
      · exact Finset.mem_Icc.mpr ⟨hTM.one_le_w, hTM.w_le_n⟩
    · intro i
      fin_cases i <;> dsimp [emb, ForbiddenTuple.xSeq]
      · exact Or.inr (hTM.rpow_lt_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.x_ne_one⟩)).le
      · exact Or.inr (hTM.rpow_lt_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.y_ne_one⟩)).le
      · exact (hTM.z_cond).elim (fun h ↦ Or.inr h.2.le) Or.inl
      · exact Or.inr (hTM.rpow_lt_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.u_ne_one⟩)).le
      · exact Or.inr (hTM.rpow_lt_of_mem_nonOneFinset
          (ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, hTM.v_ne_one⟩)).le
      · exact (hTM.w_cond).elim (fun h ↦ Or.inr h.2.le) Or.inl
    · rw [hprod_eq]
      exact Nat.mem_divisors.mpr ⟨⟨M.e * M.f, by rw [hTM.c_eq_def, mul_assoc]⟩, hc0⟩
    · rw [hprod_eq]
      exact Nat.mem_divisors.mpr ⟨⟨M.d * M.f, by rw [hTM.c_eq_def]; ring⟩, hc0⟩
  have hinj : Set.InjOn emb (ℱ : Set ForbiddenTuple) := by
    intro M₁ hM₁ M₂ hM₂ heq
    obtain ⟨hT₁, _⟩ := mem_tailForbiddenFilter.mp hM₁
    obtain ⟨hT₂, _⟩ := mem_tailForbiddenFilter.mp hM₂
    have hseq : M₁.xSeq = M₂.xSeq := congrArg Sigma.fst heq
    have hde : (M₁.d, M₁.e) = (M₂.d, M₂.e) := eq_of_heq (Sigma.ext_iff.mp heq).2
    have hx : M₁.x = M₂.x := by simpa using congrFun hseq 0
    have hy : M₁.y = M₂.y := by simpa using congrFun hseq 1
    have hz : M₁.z = M₂.z := by simpa using congrFun hseq 2
    have hu : M₁.u = M₂.u := by simpa using congrFun hseq 3
    have hv : M₁.v = M₂.v := by simpa using congrFun hseq 4
    have hw : M₁.w = M₂.w := by simpa using congrFun hseq 5
    have hd : M₁.d = M₂.d := congrArg Prod.fst hde
    have he : M₁.e = M₂.e := congrArg Prod.snd hde
    have ha : M₁.a = M₂.a := by rw [hT₁.a_eq_xyz, hT₂.a_eq_xyz, hx, hy, hz]
    have hb : M₁.b = M₂.b := by rw [hT₁.b_eq_uvw, hT₂.b_eq_uvw, hu, hv, hw]
    have hc : M₁.c = M₂.c := by rw [hT₁.c_eq_ab, hT₂.c_eq_ab, ha, hb]
    have hf : M₁.f = M₂.f := by
      have hmul : (M₂.d * M₂.e) * M₁.f = (M₂.d * M₂.e) * M₂.f := by
        calc
          (M₂.d * M₂.e) * M₁.f = M₁.d * M₁.e * M₁.f := by rw [hd, he]
          _ = M₁.c := hT₁.c_eq_def.symm
          _ = M₂.c := hc
          _ = M₂.d * M₂.e * M₂.f := hT₂.c_eq_def
      have hde_pos : 0 < M₂.d * M₂.e := by
        have := hT₂.two_le_d; have := hT₂.two_le_e; positivity
      exact Nat.mul_left_cancel hde_pos hmul
    ext <;> assumption
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := Real.one_le_rpow h1n (by norm_num)
  have hG6 := card_fin_tuples_of_counts_le (m := 6) (n := n) (N := n) le_rfl ht r₁ r₂
  by_cases hne : ℱ.Nonempty
  · obtain ⟨M₀, hM₀⟩ := hne
    obtain ⟨hTM₀, -, hr1_eq, hr2_eq⟩ := mem_tailForbiddenFilter.mp hM₀
    have hr2_le_r1 : r₂ ≤ r₁ := hr1_eq ▸ hr2_eq ▸ M₀.xDistinctNonOneCount_le_xNonOneCount
    have hamb_card : (#amb : ℝ) ≤ (#G6 : ℝ) * (maxDivisors n : ℝ) ^ 2 := by
      have hnat : #amb ≤ #G6 * (maxDivisors n) ^ 2 := by
        calc
          #amb = ∑ f ∈ G6, #((∏ i : Fin 6, f i).divisors ×ˢ (∏ i : Fin 6, f i).divisors) :=
            Finset.card_sigma _ _
          _ = ∑ f ∈ G6, ((∏ i : Fin 6, f i).divisors.card) ^ 2 := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.card_product, sq]
          _ ≤ ∑ _f ∈ G6, (maxDivisors n) ^ 2 := by
            refine Finset.sum_le_sum fun f hf ↦ ?_
            obtain ⟨hf_icc, _, _, _, hf_prod⟩ := Finset.mem_filter.mp hf
            have hprod_pos : 1 ≤ ∏ i : Fin 6, f i :=
              Finset.one_le_prod fun i _ ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf_icc i)).1
            exact Nat.pow_le_pow_left (card_divisors_le_maxDivisors hprod_pos hf_prod) 2
          _ = #G6 * (maxDivisors n) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow_eq : (n : ℝ) * ((n : ℝ) ^ (1 / 9 : ℝ)) ^ ((r₂ : ℝ) - (r₁ : ℝ)) =
        (n : ℝ) ^ (1 - ((r₁ - r₂ : ℕ) : ℝ) / 9) := by
      rw [← Real.rpow_mul hn_pos.le]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, Nat.cast_sub hr2_le_r1]
      congr 1
      ring
    calc
      (#ℱ : ℝ) ≤ (#amb : ℝ) := Nat.cast_le.mpr (Finset.card_le_card_of_injOn emb hmaps hinj)
      _ ≤ (#G6 : ℝ) * (maxDivisors n : ℝ) ^ 2 := hamb_card
      _ ≤ ((((6 + 1 : ℕ) ^ 6 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) ^ (1 / 9 : ℝ)) ^ ((r₂ : ℝ) - (r₁ : ℝ))
            * (maxDivisors n : ℝ) ^ r₂) * (maxDivisors n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hG6 (by positivity)
      _ = ((7 ^ 6 : ℕ) : ℝ) * (n : ℝ) ^ (1 - ((r₁ - r₂ : ℕ) : ℝ) / 9) *
            (maxDivisors n : ℝ) ^ (r₂ + 2) := by
          rw [show (6 + 1 : ℕ) = 7 by rfl, pow_add]
          rw [← hpow_eq]
          ring
  · change (#ℱ : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma tendsto_finset_sum_zero {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    simpa only [zero_add] using (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private def macroParams : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 3 12) ×ˢ ((Finset.Icc 4 6) ×ˢ (Finset.Icc 1 6))

private def macroParamPred (q : ℕ × ℕ × ℕ) (n : ℕ) (M : ForbiddenTuple) : Prop :=
  IsTailForbiddenTuple n M ∧ M.effectiveSize = q.1 ∧ M.xNonOneCount = q.2.1 ∧
    M.xDistinctNonOneCount = q.2.2 ∧ 9 ≤ q.1 + (q.2.1 - q.2.2)

private lemma macro_tail_bound_param {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ macroParams) :
    Tendsto (fun n : ℕ ↦ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
      {S : Set ℕ | ∃ M : ForbiddenTuple, macroParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := by
  have hq' : q ∈ (Finset.Icc 3 12) ×ˢ ((Finset.Icc 4 6) ×ˢ (Finset.Icc 1 6)) := hq
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    Finset.mem_Icc] at hq'
  have hs3 : 3 ≤ q.1 := hq'.1.1
  have hr2_6 : q.2.2 ≤ 6 := hq'.2.2.2
  by_cases hsum : 9 ≤ q.1 + (q.2.1 - q.2.2)
  · refine tendsto_tail_tuple_of_bound hp (P := macroParamPred q) (C := ((7 ^ 6 : ℕ) : ℝ))
      (by positivity) (k := q.2.2 + 2) (s₀ := q.1)
      (α := 1 - ((q.2.1 - q.2.2 : ℕ) : ℝ) / 9)
      (hα := by
        have : (9 : ℝ) ≤ (q.1 : ℝ) + ((q.2.1 - q.2.2 : ℕ) : ℝ) := by exact_mod_cast hsum
        linarith)
      (hk := by omega)
      (ℱ := fun n ↦ tailForbiddenFilter n fun M ↦
        M.effectiveSize = q.1 ∧ M.xNonOneCount = q.2.1 ∧ M.xDistinctNonOneCount = q.2.2) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    refine ⟨fun M hM ↦ mem_tailForbiddenFilter.mpr ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1⟩,
      fun M hM ↦ ?_, card_tailForbidden_of_counts_le n q.1 q.2.1 q.2.2 hn1⟩
    obtain ⟨hTM, heff, _⟩ := mem_tailForbiddenFilter.mp hM
    exact ⟨hTM.nonOneFinset_subset_Icc, heff.ge⟩
  · refine tendsto_const_nhds.congr' ?_
    refine Eventually.of_forall fun n ↦ ?_
    have hempty : {S : Set ℕ | ∃ M : ForbiddenTuple,
        macroParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} = ∅ := by
      ext S
      simp [macroParamPred, hsum]
    simp [hempty]

private lemma effectiveSize_le_twelve (M : ForbiddenTuple) : M.effectiveSize ≤ 12 := by
  rw [ForbiddenTuple.effectiveSize_def, ForbiddenTuple.nonOneFinset_def]
  refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
  rw [ForbiddenTuple.allFinset_def]
  iterate 11 (refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
  simp

private lemma macro_tail_bound_subset {n : ℕ} {P : ℕ → ForbiddenTuple → Prop}
    (hnP : ∀ M : ForbiddenTuple,
      P n M → IsTailForbiddenTuple n M ∧ 9 ≤ M.effectiveSize + M.repCount) :
    {S : Set ℕ | ∃ M : ForbiddenTuple, P n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ⊆
      ⋃ q ∈ macroParams,
        {S : Set ℕ |
          ∃ M : ForbiddenTuple, macroParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} := by
  rintro S ⟨M, hPM, hMS⟩
  obtain ⟨hTM, h9⟩ := hnP M hPM
  have hs_le12 : M.effectiveSize ≤ 12 := effectiveSize_le_twelve M
  have hr1_le6 : M.xNonOneCount ≤ 6 := M.xNonOneCount_le_six
  have hr2_ge1 : 1 ≤ M.xDistinctNonOneCount := by
    rw [ForbiddenTuple.xDistinctNonOneCount_def]
    exact Finset.card_pos.mpr ⟨M.x, Finset.mem_sdiff.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 6)),
        Finset.notMem_singleton.mpr hTM.x_ne_one⟩⟩
  have hq_mem : (M.effectiveSize, M.xNonOneCount, M.xDistinctNonOneCount) ∈ macroParams := by
    rw [macroParams, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      Finset.mem_Icc]
    exact ⟨⟨hTM.three_le_effectiveSize, hs_le12⟩, ⟨hTM.four_le_xNonOneCount, hr1_le6⟩,
      ⟨hr2_ge1, M.xDistinctNonOneCount_le_xNonOneCount.trans hr1_le6⟩⟩
  rw [ForbiddenTuple.repCount_def] at h9
  rw [Set.mem_iUnion₂]
  refine ⟨(M.effectiveSize, M.xNonOneCount, M.xDistinctNonOneCount), hq_mem, M, ?_, hMS⟩
  dsimp only [macroParamPred]
  exact ⟨hTM, rfl, rfl, rfl, h9⟩

/-- For `p(n) ≤ n ^ (-1 / 9) * ω(n)⁻¹` eventually, any family of tail-supported forbidden
configurations satisfying `9 ≤ effectiveSize + repCount` appears in `[n]_{p(n)}` with probability
tending to `0` as `n → ∞`. -/
theorem macro_tail_bound {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    (P : ℕ → ForbiddenTuple → Prop)
    (hP : ∀ᶠ n : ℕ in atTop, ∀ M : ForbiddenTuple,
      P n M → IsTailForbiddenTuple n M ∧ 9 ≤ M.effectiveSize + M.repCount) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple, P n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := by
  let E_param (q : ℕ × ℕ × ℕ) (n : ℕ) : Set (Set ℕ) :=
    {S : Set ℕ | ∃ M : ForbiddenTuple, macroParamPred q n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}
  have hsum_zero : Tendsto (fun n : ℕ ↦
      ∑ q ∈ macroParams, (setBer((Finset.Icc 1 n : Set ℕ), p n)).real (E_param q n))
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero macroParams fun q hq ↦ macro_tail_bound_param hp hq
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  filter_upwards [hP] with n hnP
  exact (measureReal_mono (macro_tail_bound_subset hnP) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)

end MacroCorollary

/-! ### 5. Perfect-power cardinality bounds -/

section PerfectPowers

private lemma le_rpow_inv_of_pow_le {q k n : ℕ} (hk : k ≠ 0) (hqn : q ^ k ≤ n) :
    (q : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc
    (q : ℝ) = ((q : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q),
        mul_one_div_cancel hk0, Real.rpow_one]
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg q) k) (by exact_mod_cast hqn) (by positivity)

/-- Number of perfect squares in any subset `C ⊆ [1, n]` is at most `n ^ (1 / 2)`. -/
theorem card_squares_Icc_le {n : ℕ} (C : Finset ℕ)
    (hC : ∀ c ∈ C, c ∈ Finset.Icc 1 n ∧ ∃ a : ℕ, c = a ^ 2) :
    (#C : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hsub : C ⊆ (Finset.Icc 1 (Nat.sqrt n)).image fun a ↦ a ^ 2 := by
    intro c hc
    obtain ⟨hc_icc, a, rfl⟩ := hC c hc
    obtain ⟨ha2_1, ha2_n⟩ := Finset.mem_Icc.mp hc_icc
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha2_1
    have hasqrt : a ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using ha2_n)
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨ha1, hasqrt⟩)
  have hcard_nat : #C ≤ Nat.sqrt n :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
  have hsq : ((Nat.sqrt n : ℝ)) ^ (2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
  calc
    (#C : ℝ) ≤ (Nat.sqrt n : ℝ) := Nat.cast_le.mpr hcard_nat
    _ = ((Nat.sqrt n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) 2) hsq (by norm_num)

/-- Number of perfect cubes in any subset `C ⊆ [1, n]` is at most `n ^ (1 / 3)`. -/
theorem card_cubes_Icc_le {n : ℕ} (C : Finset ℕ)
    (hC : ∀ c ∈ C, c ∈ Finset.Icc 1 n ∧ ∃ d : ℕ, c = d ^ 3) :
    (#C : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  let M : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hsub : C ⊆ (Finset.Icc 1 M).image fun d ↦ d ^ 3 := by
    intro c hc
    obtain ⟨hc_icc, d, rfl⟩ := hC c hc
    obtain ⟨hd3_1, hd3_n⟩ := Finset.mem_Icc.mp hc_icc
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd3_1
    have hd_rpow : (d : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      simpa using le_rpow_inv_of_pow_le (k := 3) (by decide) hd3_n
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hd_rpow⟩)
  have hcard_nat : #C ≤ M :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
  exact (Nat.cast_le.mpr hcard_nat).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- Eventually as `n → ∞`, any subset `C ⊆ [1, n]` consisting of perfect powers `q ^ e` with
`q ≥ 2` and `e ≥ 4` has cardinality at most `2 * n ^ (1 / 4)`. -/
theorem eventually_card_perfectPow_ge_four_Icc_le :
    ∀ᶠ n : ℕ in atTop, ∀ C : Finset ℕ,
      (∀ c ∈ C, c ∈ Finset.Icc 1 n ∧ ∃ q e : ℕ, 2 ≤ q ∧ 4 ≤ e ∧ c = q ^ e) →
      (#C : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hrpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog_le : ∀ᶠ n : ℕ in atTop, (Nat.log 2 n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    filter_upwards [hrpow_atTop.eventually (eventually_ge_atTop (40 / Real.log 2)),
      eventually_ge_atTop 2] with n hbig hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2pow : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog_mul : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (pow_pos zero_lt_two _) h2pow
      rwa [Real.log_pow] at h
    have hlog_n_le : Real.log (n : ℝ) ≤ 40 * (n : ℝ) ^ (1 / 40 : ℝ) := by
      have hy : 0 < (n : ℝ) ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have h1 := Real.log_le_sub_one_of_pos hy
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hbound : (Nat.log 2 n : ℝ) ≤ (40 / Real.log 2) * (n : ℝ) ^ (1 / 40 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith [hlog_mul, hlog_n_le]
    calc
      (Nat.log 2 n : ℝ) ≤ (40 / Real.log 2) * (n : ℝ) ^ (1 / 40 : ℝ) := hbound
      _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  filter_upwards [hlog_le, eventually_ge_atTop 2] with n hlog_n hn2 C hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let M4 : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let M5 : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let F4 : Finset ℕ := (Finset.Icc 2 M4).image fun q ↦ q ^ 4
  let F5 : Finset ℕ := (Finset.Icc 2 M5 ×ˢ Finset.Icc 5 (Nat.log 2 n)).image fun qe ↦ qe.1 ^ qe.2
  have hsub : C ⊆ F4 ∪ F5 := by
    intro c hc
    obtain ⟨hc_icc, q, e, hq2, he4, rfl⟩ := hC c hc
    have hqn : q ^ e ≤ n := (Finset.mem_Icc.mp hc_icc).2
    by_cases he4_eq : e = 4
    · subst he4_eq
      refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hq2, ?_⟩))
      exact Nat.le_floor (by simpa using le_rpow_inv_of_pow_le (k := 4) (by decide) hqn)
    · have he5 : 5 ≤ e := by omega
      have hq5_le : q ^ 5 ≤ n := (Nat.pow_le_pow_right (by omega) he5).trans hqn
      have hqM5 : q ≤ M5 :=
        Nat.le_floor (by simpa using le_rpow_inv_of_pow_le (k := 5) (by decide) hq5_le)
      have h2e_le : 2 ^ e ≤ n := (Nat.pow_le_pow_left hq2 e).trans hqn
      have he_log : e ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr h2e_le
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q, e), ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hqM5⟩,
        Finset.mem_Icc.mpr ⟨he5, he_log⟩⟩
  have hF4_le : (#F4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hnat : #F4 ≤ M4 := by
      calc
        #F4 ≤ #(Finset.Icc 2 M4) := Finset.card_image_le
        _ ≤ M4 := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le _))
  have hF5_le : (#F5 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hnat : #F5 ≤ M5 * Nat.log 2 n := by
      calc
        #F5 ≤ #(Finset.Icc 2 M5 ×ˢ Finset.Icc 5 (Nat.log 2 n)) := Finset.card_image_le
        _ = #(Finset.Icc 2 M5) * #(Finset.Icc 5 (Nat.log 2 n)) := Finset.card_product _ _
        _ ≤ M5 * Nat.log 2 n := by
          refine Nat.mul_le_mul ?_ ?_ <;> rw [Nat.card_Icc] <;> omega
    calc
      (#F5 : ℝ) ≤ (M5 : ℝ) * (Nat.log 2 n : ℝ) := by exact_mod_cast hnat
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) :=
        mul_le_mul (Nat.floor_le (Real.rpow_nonneg hn_pos.le _)) hlog_n (Nat.cast_nonneg _)
          (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
  calc
    (#C : ℝ) ≤ (#(F4 ∪ F5) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ (#F4 : ℝ) + (#F5 : ℝ) := by exact_mod_cast Finset.card_union_le F4 F5
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) + (n : ℝ) ^ (1 / 4 : ℝ) := add_le_add hF4_le hF5_le
    _ = 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by ring

end PerfectPowers

end Papers.arxiv_2512_04916
