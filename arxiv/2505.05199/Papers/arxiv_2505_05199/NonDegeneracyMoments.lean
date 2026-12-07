module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Spectral Non-Degeneracy, Exact Moments, and Cumulant Recursion

Establishes the relationship between `M`-order spectral non-degeneracy (`IsNonDegenerateAtOrder`)
and rational affine independence (`AffineIndependent ℚ`), together with the exact time-averaged
moments of the spectral form factor (`exactSffMoment`), their modified Bessel generating function
(`momentGenFn`), the exact moment-cumulant recursion (`thm_moments_recursion`), explicit low-order
coefficients and closed forms, and the asymptotic Gaussian factorial moment limit under the
Lyapunov condition.

## Main declarations

- `Papers.arxiv_2505_05199.occupationNumber_eq_iff_exists_perm`,
  `Papers.arxiv_2505_05199.occupationNumber_eq_card_energy_eq`: equality of Bosonic occupation
  numbers characterizes tuple equivalence modulo permutations and matches energy-equality counts.
- `Papers.arxiv_2505_05199.isNonDegenerateAtOrder_one_iff_injective`,
  `Papers.arxiv_2505_05199.isNonDegenerateAtOrder_mono`: order-1 non-degeneracy equals
  injectivity, and `M`-order non-degeneracy is monotone (`M`-ND implies `N`-ND for `N ≤ M`).
- `Papers.arxiv_2505_05199.isNonDegenerateAtOrder_of_linearIndependent`: rational linear
  independence implies `M`-ND for all `M`.
- `Papers.arxiv_2505_05199.counterexample_appendix_D_lemma`: explicit counterexample
  `E = ![1, 2]` showing `∀ M, IsNonDegenerateAtOrder E M` does not imply `LinearIndependent ℚ E`.
- `Papers.arxiv_2505_05199.forall_isNonDegenerateAtOrder_iff_affineIndependent`,
  `Papers.arxiv_2505_05199.forall_pos_isNonDegenerateAtOrder_iff_affineIndependent`: sharp
  equivalence `(∀ M, IsNonDegenerateAtOrder E M) ↔ (∀ M ≥ 1, IsNonDegenerateAtOrder E M) ↔
  AffineIndependent ℚ E`.
- `Papers.arxiv_2505_05199.thm_moments_formula`,
  `Papers.arxiv_2505_05199.hasTimeAvg_sff_of_injective`: exact infinite-time average of
  `S(t) ^ k` under `p`-order non-degeneracy (`k ≤ p`) and `walkScale d ^ 2` for injective `E`.
- `Papers.arxiv_2505_05199.hasSum_momentGenFn`,
  `Papers.arxiv_2505_05199.hasTimeAvg_besselI_sffAmplitude_eq_momentGenFn`,
  `Papers.arxiv_2505_05199.momentGenFn_eq_prod_besselI`: modified Bessel generating function
  identities `B(z) = ∏ i, I₀(2 d_i √z)` and time-average representation `I₀(2 ‖χ(t)‖ √z)`.
- `Papers.arxiv_2505_05199.thm_moments_recursion`, `Papers.arxiv_2505_05199.thm_moments`:
  exact moment recursion via log-Bessel cumulants `besselLogCumulant` and weight power sums
  `weightPowerSum`.
- `Papers.arxiv_2505_05199.tendsto_exactSffMoment_div_pow_factorial`: asymptotic Gaussian limit
  `exactSffMoment (d n) m / (weightPowerSum (d n) 1) ^ m → m !` under the Lyapunov condition.

## Source correspondence

- `SFF_v5.tex` §III (`eq:M-ND-1`, `thm:moments`, `eq:moments0`, `eq:recursion`, `eq:moments1`,
  `eq:moments2`, asymptotic Gaussian moment limit), Appendix D
  (`sec:Non-degeneracy-and-independence`, `eq:M-ND`, `eq:occupation_mapping`, unnumbered Lemma),
  Appendix E (`sec:SFF_moments`, `eq:mu_k`, `eq:I_2m`, `eq:B-def`, `eq:B-res`, `eq:B_LE`, explicit
  `I_4` and `I_5`).

## Formalization Notes

The unnumbered Lemma in Appendix D of `arXiv:2505.05199v3` states that non-degeneracy at all
orders `M ∈ ℕ` is equivalent to `ℚ`-linear independence of `{E_k}`. Because the occupation-number
difference `m_k = n_k^α - n_k^β` always satisfies `∑_k m_k = 0`, non-degeneracy at all orders is
actually equivalent to `ℚ`-affine independence
(`forall_isNonDegenerateAtOrder_iff_affineIndependent`), and `counterexample_appendix_D_lemma`
exhibits `E = ![1, 2]` as a counterexample to the converse. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators Nat
open Filter Topology

/-! ### Part 1: Non-degeneracy, occupation numbers, and rational affine independence -/

private def fiberSigmaEquiv {D M : ℕ} (α : Fin M → Fin D) :
    (Σ k : Fin D, {i : Fin M // i ∈ Finset.univ.filter fun j : Fin M ↦ α j = k}) ≃ Fin M where
  toFun p := p.2.1
  invFun i := ⟨α i, ⟨i, by simp⟩⟩
  left_inv := fun ⟨k, ⟨i, hi⟩⟩ ↦ by
    have hik : α i = k := (Finset.mem_filter.mp hi).2
    subst hik; rfl
  right_inv _ := rfl

/-- Two tuples `α, β : Fin M → Fin D` have identical Bosonic occupation numbers if and only if
they differ by a permutation of `Fin M`. -/
theorem occupationNumber_eq_iff_exists_perm {D M : ℕ} (α β : Fin M → Fin D) :
    (∀ k : Fin D, occupationNumber α k = occupationNumber β k) ↔
      ∃ π : Equiv.Perm (Fin M), ∀ i : Fin M, α i = β (π i) := by
  classical
  constructor
  · intro hocc
    let eFiber (k : Fin D) :=
      (Finset.univ.filter fun i : Fin M ↦ α i = k).equivOfCardEq
        (by simpa [occupationNumber_def] using hocc k)
    let π : Equiv.Perm (Fin M) :=
      (fiberSigmaEquiv α).symm.trans ((Equiv.sigmaCongrRight eFiber).trans (fiberSigmaEquiv β))
    refine ⟨π, fun i ↦ ?_⟩
    have hβ : β (π i) = α i := (Finset.mem_filter.mp (eFiber (α i) ⟨i, by simp⟩).2).2
    exact hβ.symm
  · rintro ⟨π, hπ⟩ k
    simp only [occupationNumber_def]
    refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      (fun j hj ↦ ⟨π.symm j, ?_, π.apply_symm_apply j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hπ i, hi]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hπ (π.symm j), π.apply_symm_apply, hj]

/-- For an injective energy spectrum `E`, the number of tuple entries matching `E k` equals
the Bosonic occupation number `occupationNumber α k`. -/
theorem occupationNumber_eq_card_energy_eq {D M : ℕ} {E : Fin D → ℝ}
    (hE : Function.Injective E) (α : Fin M → Fin D) (k : Fin D) :
    (Finset.univ.filter fun i : Fin M ↦ E (α i) = E k).card = occupationNumber α k := by
  classical
  rw [occupationNumber_def]
  congr 1; ext i
  simp [hE.eq_iff]

/-- Non-degeneracy at order `1` is equivalent to injectivity of the energy spectrum `E`. -/
theorem isNonDegenerateAtOrder_one_iff_injective {D : ℕ} (E : Fin D → ℝ) :
    IsNonDegenerateAtOrder E 1 ↔ Function.Injective E := by
  rw [isNonDegenerateAtOrder_def]
  constructor
  · intro hnd i j hij
    obtain ⟨π, hπ⟩ := hnd (fun _ ↦ i) (fun _ ↦ j) (by simpa using hij)
    exact hπ 0
  · intro hE α β hsum
    refine ⟨Equiv.refl _, fun i ↦ ?_⟩
    fin_cases i
    simp only [Fin.sum_univ_one] at hsum
    exact hE hsum

/-- Non-degeneracy at order `M` implies non-degeneracy at every order `N ≤ M`. -/
theorem isNonDegenerateAtOrder_mono {D M N : ℕ} {E : Fin D → ℝ}
    (hM : IsNonDegenerateAtOrder E M) (hNM : N ≤ M) :
    IsNonDegenerateAtOrder E N := by
  classical
  rw [isNonDegenerateAtOrder_def] at hM ⊢
  intro α β hsum
  cases D with
  | zero =>
    cases N with
    | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
    | succ N' => exact Fin.elim0 (α ⟨0, Nat.zero_lt_succ N'⟩)
  | succ D' =>
    let e₀ : Fin (D' + 1) := ⟨0, Nat.zero_lt_succ D'⟩
    let eqv : Fin (N + (M - N)) ≃ Fin M := finCongr (Nat.add_sub_of_le hNM)
    let pad (γ : Fin N → Fin (D' + 1)) : Fin M → Fin (D' + 1) :=
      fun j ↦ Fin.addCases γ (fun _ ↦ e₀) (eqv.symm j)
    have hpad_sum : ∀ γ : Fin N → Fin (D' + 1),
        ∑ j : Fin M, E (pad γ j) = (∑ i : Fin N, E (γ i)) + ((M - N : ℕ) : ℝ) * E e₀ := by
      intro γ
      rw [← Equiv.sum_comp eqv (fun j ↦ E (pad γ j))]
      simp only [pad, Equiv.symm_apply_apply]
      rw [Fin.sum_univ_add]
      simp [Fin.addCases_left, Fin.addCases_right]
    have hpad_occ : ∀ (γ : Fin N → Fin (D' + 1)) (k : Fin (D' + 1)),
        occupationNumber (pad γ) k = occupationNumber γ k + if k = e₀ then M - N else 0 := by
      intro γ k
      simp only [occupationNumber_def, Finset.card_filter]
      rw [← Equiv.sum_comp eqv (fun j : Fin M ↦ if pad γ j = k then 1 else 0)]
      simp only [pad, Equiv.symm_apply_apply]
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      congr 1
      by_cases hk : k = e₀
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    have hoccPad := (occupationNumber_eq_iff_exists_perm (pad α) (pad β)).mpr
      (hM (pad α) (pad β) (by rw [hpad_sum α, hpad_sum β, hsum]))
    refine (occupationNumber_eq_iff_exists_perm α β).mp fun k ↦ ?_
    have hk := hoccPad k
    rw [hpad_occ α k, hpad_occ β k] at hk
    exact Nat.add_right_cancel hk

/-- Rational linear independence of the energy spectrum implies non-degeneracy at every
order `M`. -/
theorem isNonDegenerateAtOrder_of_linearIndependent {D : ℕ} {E : Fin D → ℝ}
    (hE : LinearIndependent ℚ E) (M : ℕ) :
    IsNonDegenerateAtOrder E M := by
  rw [isNonDegenerateAtOrder_def]
  intro α β hsum
  rw [sum_comp_eq_sum_occupationNumber E α, sum_comp_eq_sum_occupationNumber E β] at hsum
  have hlin : ∑ k : Fin D,
      (((occupationNumber α k : ℤ) - (occupationNumber β k : ℤ) : ℚ)) • E k = 0 := by
    have hdiff : ∑ k : Fin D,
        ((occupationNumber α k : ℝ) - (occupationNumber β k : ℝ)) * E k = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]; exact hsum
    simpa [Rat.smul_def] using hdiff
  have hcoeff := Fintype.linearIndependent_iff.mp hE _ hlin
  refine (occupationNumber_eq_iff_exists_perm α β).mp fun k ↦ ?_
  have hk_int : (occupationNumber α k : ℤ) - (occupationNumber β k : ℤ) = 0 := by
    exact_mod_cast hcoeff k
  omega

private lemma exists_tuple_occupationNumber {D M : ℕ} (f : Fin D → ℕ)
    (hf : ∑ k : Fin D, f k = M) :
    ∃ α : Fin M → Fin D, ∀ k : Fin D, occupationNumber α k = f k := by
  classical
  have hcard : Fintype.card (Fin M) = Fintype.card (Σ k : Fin D, Fin (f k)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]; simp_rw [Fintype.card_fin]; exact hf.symm
  let e : Fin M ≃ (Σ k : Fin D, Fin (f k)) := Fintype.equivOfCardEq hcard
  refine ⟨fun i ↦ (e i).1, fun k ↦ ?_⟩
  rw [occupationNumber_def]
  have hbij : (Finset.univ : Finset (Fin (f k))).card =
      (Finset.univ.filter fun i : Fin M ↦ (e i).1 = k).card := by
    refine Finset.card_bij (fun j _ ↦ e.symm ⟨k, j⟩) (fun j _ ↦ by simp)
      (fun j₁ _ j₂ _ h ↦ eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2) (fun i hi ↦ ?_)
    have hik : (e i).1 = k := (Finset.mem_filter.mp hi).2
    rcases he : e i with ⟨k', j⟩
    rw [he] at hik
    dsimp only at hik
    subst hik
    exact ⟨j, Finset.mem_univ j, by rw [← he, e.symm_apply_apply]⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- A real energy spectrum satisfies non-degeneracy at every order `M : ℕ` if and only if it is
affinely independent over `ℚ`. -/
theorem forall_isNonDegenerateAtOrder_iff_affineIndependent {D : ℕ} (E : Fin D → ℝ) :
    (∀ M : ℕ, IsNonDegenerateAtOrder E M) ↔ AffineIndependent ℚ E := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro hnd w hw_sum hw_vsub
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hw_vsub
    let L : ℕ := ∏ i : Fin D, (w i).den
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ (w i).den_pos).ne'
    let m : Fin D → ℤ := fun i ↦ (w i).num * ((L / (w i).den : ℕ) : ℤ)
    have hm_rat : ∀ i : Fin D, (m i : ℚ) = (L : ℚ) * w i := fun i ↦ by
      have hdvd : (w i).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (w i).den_pos.ne' : ((w i).den : ℚ) ≠ 0)
      calc
        (m i : ℚ) * ((w i).den : ℚ)
            = ((w i).num : ℚ) * (((L / (w i).den * (w i).den : ℕ) : ℚ)) := by
              simp only [m, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]; ring
        _ = ((w i).num : ℚ) * (L : ℚ) := by rw [Nat.div_mul_cancel hdvd]
        _ = (L : ℚ) * w i * ((w i).den : ℚ) := by rw [← Rat.mul_den_eq_num (w i)]; ring
    have hm_sum : ∑ i : Fin D, m i = 0 := by
      have hq : ((∑ i : Fin D, m i : ℤ) : ℚ) = 0 := by
        push_cast; simp_rw [hm_rat]; rw [← Finset.mul_sum, hw_sum, mul_zero]
      exact_mod_cast hq
    have hm_E : ∑ i : Fin D, (m i : ℝ) * E i = 0 := by
      have hrew : ∀ i : Fin D, (m i : ℝ) * E i = (L : ℝ) * (w i • E i) := fun i ↦ by
        rw [show (m i : ℝ) = ((m i : ℚ) : ℝ) by norm_cast, hm_rat i,
          Rat.cast_mul, Rat.cast_natCast, Rat.smul_def]
        ring
      simp_rw [hrew, ← Finset.mul_sum, hw_vsub, mul_zero]
    let pos : Fin D → ℕ := fun i ↦ (m i).toNat
    let neg : Fin D → ℕ := fun i ↦ (-m i).toNat
    have hsplit : ∀ i : Fin D, (pos i : ℤ) - (neg i : ℤ) = m i := fun i ↦ by
      simp only [pos, neg]; omega
    have hsum_eq : ∑ i : Fin D, pos i = ∑ i : Fin D, neg i := by
      have hz : ((∑ i : Fin D, pos i : ℕ) : ℤ) - ((∑ i : Fin D, neg i : ℕ) : ℤ) = 0 := by
        push_cast; rw [← Finset.sum_sub_distrib]; simpa [hsplit] using hm_sum
      omega
    obtain ⟨α, hα⟩ := exists_tuple_occupationNumber pos rfl
    obtain ⟨β, hβ⟩ := exists_tuple_occupationNumber neg hsum_eq.symm
    have hE_eq : ∑ j : Fin (∑ i, pos i), E (α j) = ∑ j : Fin (∑ i, pos i), E (β j) := by
      rw [sum_comp_eq_sum_occupationNumber E α, sum_comp_eq_sum_occupationNumber E β]
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin D,
          (occupationNumber α i : ℝ) * E i - (occupationNumber β i : ℝ) * E i =
            (m i : ℝ) * E i := fun i ↦ by
        rw [hα i, hβ i, ← sub_mul]
        congr 1
        exact_mod_cast hsplit i
      simp_rw [hterm]; exact hm_E
    have hocc := (occupationNumber_eq_iff_exists_perm α β).mpr (hnd _ α β hE_eq)
    intro i
    have hmi : m i = 0 := by have := hsplit i; have := hocc i; rw [hα i, hβ i] at this; omega
    exact (mul_eq_zero.mp (by rw [← hm_rat i, hmi, Int.cast_zero])).resolve_left hL_ne
  · intro haff M α β hsum
    rw [sum_comp_eq_sum_occupationNumber E α, sum_comp_eq_sum_occupationNumber E β] at hsum
    let w : Fin D → ℚ := fun k ↦ (occupationNumber α k : ℚ) - (occupationNumber β k : ℚ)
    have hw_sum : ∑ k : Fin D, w k = 0 := by
      simp only [w, Finset.sum_sub_distrib]
      rw [show (∑ k : Fin D, (occupationNumber α k : ℚ)) = (M : ℚ) from
          by exact_mod_cast sum_occupationNumber α,
        show (∑ k : Fin D, (occupationNumber β k : ℚ)) = (M : ℚ) from
          by exact_mod_cast sum_occupationNumber β, sub_self]
    have hw_vsub : Finset.univ.weightedVSub E w = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum]
      have hterm : ∀ k : Fin D,
          w k • E k = (occupationNumber α k : ℝ) * E k - (occupationNumber β k : ℝ) * E k :=
        fun k ↦ by simp only [w, Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, sub_eq_zero]; exact hsum
    have hw_zero := haff w hw_sum hw_vsub
    refine (occupationNumber_eq_iff_exists_perm α β).mp fun k ↦ ?_
    exact_mod_cast sub_eq_zero.mp (hw_zero k)

/-- A real energy spectrum satisfies non-degeneracy at every positive order `M ≥ 1` if and only if
it is affinely independent over `ℚ`. -/
theorem forall_pos_isNonDegenerateAtOrder_iff_affineIndependent {D : ℕ} (E : Fin D → ℝ) :
    (∀ M ≥ 1, IsNonDegenerateAtOrder E M) ↔ AffineIndependent ℚ E := by
  rw [← forall_isNonDegenerateAtOrder_iff_affineIndependent]
  refine ⟨fun h M ↦ ?_, fun h M _ ↦ h M⟩
  cases M with
  | zero => exact fun _ _ _ ↦ ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ M' => exact h (M' + 1) (Nat.succ_pos M')

/-- Counterexample showing that non-degeneracy at all orders `M : ℕ` does not imply rational linear
independence: the strictly increasing positive spectrum `E = ![1, 2]` satisfies `M`-order
non-degeneracy for every `M : ℕ` (being affinely independent over `ℚ`) yet is `ℚ`-linearly
dependent. -/
theorem counterexample_appendix_D_lemma :
    let E : Fin 2 → ℝ := ![1, 2]
    StrictMono E ∧ (∀ i, 0 < E i) ∧
      (∀ M : ℕ, IsNonDegenerateAtOrder E M) ∧ ¬ LinearIndependent ℚ E := by
  dsimp only
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · rw [forall_isNonDegenerateAtOrder_iff_affineIndependent, affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vsub
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hw_vsub
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def]
      at hw_sum hw_vsub
    have hsumR : (w 0 : ℝ) + (w 1 : ℝ) = 0 := by exact_mod_cast hw_sum
    have hw1R : (w 1 : ℝ) = 0 := by linarith
    have hw0R : (w 0 : ℝ) = 0 := by linarith
    intro i; fin_cases i
    · exact_mod_cast hw0R
    · exact_mod_cast hw1R
  · intro hli
    have hzero := Fintype.linearIndependent_iff.mp hli (![-2, 1] : Fin 2 → ℚ) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def]
      norm_num)
    have h1 := hzero 1
    norm_num at h1

/-! ### Part 2: Exact SFF moments via Bosonic occupation numbers -/

/-- The finite set of weak compositions `κ : Fin N → ℕ` summing to `k`. -/
def compositionFinset (N k : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (k + 1)).filter
    (fun κ ↦ ∑ i : Fin N, κ i = k)

@[simp]
lemma mem_compositionFinset {N k : ℕ} {κ : Fin N → ℕ} :
    κ ∈ compositionFinset N k ↔ ∑ i : Fin N, κ i = k := by
  simp only [compositionFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : κ i ≤ ∑ j : Fin N, κ j :=
    Finset.single_le_sum (f := κ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Exact `k`-th moment of the spectral form factor for weights `d`:
`I_k = (k!)² ∑_{∑ κ_i = k} ∏_i (d_i^{κ_i} / κ_i!)²`. -/
noncomputable def exactSffMoment {N : ℕ} (d : Fin N → ℝ) (k : ℕ) : ℝ :=
  (k ! : ℝ) ^ 2 * ∑ κ ∈ compositionFinset N k, ∏ i : Fin N, (d i ^ κ i / ((κ i)! : ℝ)) ^ 2

lemma exactSffMoment_def {N : ℕ} (d : Fin N → ℝ) (k : ℕ) :
    exactSffMoment d k =
      (k ! : ℝ) ^ 2 * ∑ κ ∈ compositionFinset N k, ∏ i : Fin N, (d i ^ κ i / ((κ i)! : ℝ)) ^ 2 :=
  rfl

@[simp]
lemma exactSffMoment_zero {N : ℕ} (d : Fin N → ℝ) : exactSffMoment d 0 = 1 := by
  rw [exactSffMoment_def]
  have hcomp : compositionFinset N 0 = {0} := by
    ext κ
    simp only [mem_compositionFinset, Finset.mem_singleton, Finset.sum_eq_zero_iff,
      Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]
  rw [hcomp]
  simp

/-- Multinomial form of the exact `k`-th moment of the spectral form factor. -/
theorem exactSffMoment_eq_sum_multinomial {N : ℕ} (d : Fin N → ℝ) (k : ℕ) :
    exactSffMoment d k =
      ∑ κ ∈ compositionFinset N k,
        ((k ! : ℝ) / ∏ i : Fin N, ((κ i)! : ℝ)) ^ 2 * ∏ i : Fin N, d i ^ (2 * κ i) := by
  rw [exactSffMoment_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hprod :
      ∏ i : Fin N, (d i ^ κ i / ((κ i)! : ℝ)) ^ 2 =
        (∏ i : Fin N, d i ^ (2 * κ i)) / (∏ i : Fin N, ((κ i)! : ℝ)) ^ 2 := by
    simp_rw [div_pow, Finset.prod_div_distrib, ← pow_mul, mul_comm _ 2, Finset.prod_pow]
  rw [hprod, div_pow]; ring

private lemma prod_comp_eq_prod_occupationNumber {N k : ℕ} (d : Fin N → ℝ) (s : Fin k → Fin N) :
    ∏ l : Fin k, d (s l) = ∏ i : Fin N, d i ^ occupationNumber s i := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := s) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2],
    Finset.prod_const, occupationNumber_def]

private lemma card_fiber_occupationNumber_mul {N k : ℕ} {κ : Fin N → ℕ}
    (hκ : ∑ i : Fin N, κ i = k) :
    (Finset.univ.filter fun s : Fin k → Fin N ↦ occupationNumber s = κ).card *
        (∏ i : Fin N, (κ i)!) = k ! := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_tuple_occupationNumber κ hκ
  let F := Finset.univ.filter fun s : Fin k → Fin N ↦ occupationNumber s = κ
  let Stab := Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ ∀ l : Fin k, s₀ (σ l) = s₀ l
  have hStab_card : Stab.card = ∏ i : Fin N, (κ i)! := by
    let A (i : Fin N) := Finset.univ.filter fun l : Fin k ↦ s₀ l = i
    let eStab : {σ : Equiv.Perm (Fin k) // σ ∈ Stab} ≃
        (∀ i : Fin N, Equiv.Perm {l : Fin k // l ∈ A i}) :=
      { toFun := fun ⟨σ, hσ⟩ i ↦
          let hσ' : ∀ l, s₀ (σ l) = s₀ l := (Finset.mem_filter.mp hσ).2
          { toFun := fun ⟨l, hl⟩ ↦ ⟨σ l, by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              rw [hσ' l, hl]⟩
            invFun := fun ⟨l, hl⟩ ↦ ⟨σ.symm l, by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              have hinv := hσ' (σ.symm l); rw [σ.apply_symm_apply] at hinv
              exact hinv.symm.trans hl⟩
            left_inv := fun ⟨l, _⟩ ↦ Subtype.ext (σ.symm_apply_apply l)
            right_inv := fun ⟨l, _⟩ ↦ Subtype.ext (σ.apply_symm_apply l) }
        invFun := fun τ ↦
          ⟨(fiberSigmaEquiv s₀).symm.trans ((Equiv.sigmaCongrRight τ).trans (fiberSigmaEquiv s₀)),
            by
              simp only [Stab, Finset.mem_filter, Finset.mem_univ, true_and]
              intro l; exact (Finset.mem_filter.mp (τ (s₀ l) ⟨l, by simp [A]⟩).2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext l; rfl
        right_inv := fun τ ↦ by
          funext i; ext ⟨l, hl⟩
          have hli : s₀ l = i := (Finset.mem_filter.mp hl).2
          subst hli; rfl }
    calc
      Stab.card = Fintype.card {σ : Equiv.Perm (Fin k) // σ ∈ Stab} := (Fintype.card_coe Stab).symm
      _ = Fintype.card (∀ i : Fin N, Equiv.Perm {l : Fin k // l ∈ A i}) :=
        Fintype.card_congr eStab
      _ = ∏ i : Fin N, Fintype.card (Equiv.Perm {l : Fin k // l ∈ A i}) := Fintype.card_pi
      _ = ∏ i : Fin N, (κ i)! := Finset.prod_congr rfl fun i _ ↦ by
        rw [Fintype.card_perm, Fintype.card_coe]
        simpa [A, occupationNumber_def] using congrArg Nat.factorial (hs₀ i)
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), (fun l ↦ s₀ (π l)) ∈ F := by
    intro π _
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    funext i; rw [← hs₀ i]
    exact ((occupationNumber_eq_iff_exists_perm (fun l ↦ s₀ (π l)) s₀).mpr ⟨π, fun _ ↦ rfl⟩) i
  have hfib : ∀ s ∈ F,
      (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (fun l ↦ s₀ (π l)) = s).card =
        Stab.card := by
    intro s hs
    obtain ⟨π₀, hπ₀⟩ := (occupationNumber_eq_iff_exists_perm s s₀).mp fun i ↦ by
      rw [(Finset.mem_filter.mp hs).2, hs₀ i]
    refine Finset.card_bij (fun π _ ↦ π * π₀⁻¹) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun σ hσ ↦ ⟨σ * π₀, ?_, mul_inv_cancel_right σ π₀⟩)
    · simp only [Stab, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro l
      have h1 : s₀ (π (π₀.symm l)) = s (π₀.symm l) := congrFun hπ (π₀.symm l)
      simpa [Equiv.Perm.mul_apply] using h1.trans ((hπ₀ (π₀.symm l)).trans (by simp))
    · simp only [Stab, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext l; simpa [Equiv.Perm.mul_apply] using (hσ (π₀ l)).trans (hπ₀ l).symm
  have htotal := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htotal
  rw [htotal, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hStab_card]

private lemma card_fiber_occupationNumber {N k : ℕ} {κ : Fin N → ℕ}
    (hκ : ∑ i : Fin N, κ i = k) :
    ((Finset.univ.filter fun s : Fin k → Fin N ↦ occupationNumber s = κ).card : ℝ) =
      (k ! : ℝ) / ∏ i : Fin N, ((κ i)! : ℝ) := by
  have hprod_ne : (∏ i : Fin N, ((κ i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (κ i))
  rw [eq_div_iff hprod_ne]
  exact_mod_cast card_fiber_occupationNumber_mul hκ

private lemma sff_pow_cast_complex {N : ℕ} (d E : Fin N → ℝ) (k : ℕ) (t : ℝ) :
    ((sff d E t ^ k : ℝ) : ℂ) =
      ∑ s : Fin k → Fin N, ∑ r : Fin k → Fin N,
        ((∏ l : Fin k, (d (s l) * d (r l)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) *
            (((∑ l : Fin k, E (s l)) - (∑ l : Fin k, E (r l)) : ℝ) : ℂ))) := by
  have hsff1 : ((sff d E t : ℝ) : ℂ) =
      ∑ p : Fin N × Fin N,
        ((d p.1 * d p.2 : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) * ((E p.1 - E p.2 : ℝ) : ℂ))) := by
    rw [sff_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      sffAmplitude_def, map_sum, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      show starRingEnd ℂ (-(Complex.I * (t : ℂ) * (E j : ℂ))) = Complex.I * (t : ℂ) * (E j : ℂ)
        by simp [mul_assoc]]
    have hexp :
        Complex.exp (Complex.I * (t : ℂ) * (E j : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (E i : ℂ))) =
            Complex.exp (-(Complex.I * (t : ℂ) * ((E i - E j : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (d j : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (E j : ℂ)) *
          ((d i : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E i : ℂ))))
          = ((d i * d j : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (t : ℂ) * (E j : ℂ)) *
                Complex.exp (-(Complex.I * (t : ℂ) * (E i : ℂ)))) := by push_cast; ring
      _ = ((d i * d j : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (t : ℂ) * ((E i - E j : ℝ) : ℂ))) := by rw [hexp]
  rw [Complex.ofReal_pow, hsff1, Fintype.sum_pow]
  let e : (Fin k → Fin N × Fin N) ≃ (Fin k → Fin N) × (Fin k → Fin N) :=
    { toFun := fun p ↦ (fun l ↦ (p l).1, fun l ↦ (p l).2)
      invFun := fun sr l ↦ (sr.1 l, sr.2 l)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let rhsFn : (Fin k → Fin N) × (Fin k → Fin N) → ℂ := fun sr ↦
    ((∏ l : Fin k, (d (sr.1 l) * d (sr.2 l)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (t : ℂ) *
        (((∑ l : Fin k, E (sr.1 l)) - (∑ l : Fin k, E (sr.2 l)) : ℝ) : ℂ)))
  have hprod_sum :
      (∑ s : Fin k → Fin N, ∑ r : Fin k → Fin N, rhsFn (s, r)) = ∑ sr, rhsFn sr :=
    (Fintype.sum_prod_type rhsFn).symm
  change _ = ∑ s : Fin k → Fin N, ∑ r : Fin k → Fin N, rhsFn (s, r)
  rw [hprod_sum]
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  simp only [rhsFn, e, Equiv.coe_fn_mk]
  congr 1
  · simp
  · congr 1
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    push_cast
    rw [Finset.sum_sub_distrib]

/-- Exact infinite-time moments of the spectral form factor: if `E` satisfies `p`-order
non-degeneracy, then for every `k ≤ p` the infinite time average of `S(t) ^ k` equals
`exactSffMoment d k`. -/
theorem thm_moments_formula {N p : ℕ} {d E : Fin N → ℝ}
    (hnd : IsNonDegenerateAtOrder E p) {k : ℕ} (hk : k ≤ p) :
    HasTimeAvg (fun t : ℝ ↦ sff d E t ^ k) (exactSffMoment d k) := by
  classical
  have hndk : IsNonDegenerateAtOrder E k := isNonDegenerateAtOrder_mono hnd hk
  have havgC :
      HasTimeAvg (fun t : ℝ ↦ ((sff d E t ^ k : ℝ) : ℂ))
        (∑ s : Fin k → Fin N, ∑ r : Fin k → Fin N,
          ((∏ l : Fin k, (d (s l) * d (r l)) : ℝ) : ℂ) *
            if (∑ l : Fin k, E (s l)) - (∑ l : Fin k, E (r l)) = 0 then 1 else 0) := by
    simp_rw [sff_pow_cast_complex]
    refine HasTimeAvg.finset_sum Finset.univ
      (fun s _ ↦ HasTimeAvg.finset_sum Finset.univ
        (fun r _ ↦ (hasTimeAvg_cexp_neg_I_mul _).const_mul_complex _)
        (fun _ _ T _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T))
      (fun _ _ T _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T)
  have havgR := havgC.re (fun T _ ↦
    (Complex.continuous_ofReal.comp ((continuous_sff d E).pow k)).intervalIntegrable 0 T)
  have hre_lhs : (fun t : ℝ ↦ (((sff d E t ^ k : ℝ) : ℂ)).re) = fun t ↦ sff d E t ^ k := by
    ext t; exact Complex.ofReal_re _
  rw [hre_lhs] at havgR
  have hre_rhs :
      (∑ s : Fin k → Fin N, ∑ r : Fin k → Fin N,
        ((∏ l : Fin k, (d (s l) * d (r l)) : ℝ) : ℂ) *
          if (∑ l : Fin k, E (s l)) - (∑ l : Fin k, E (r l)) = 0 then 1 else 0).re =
        exactSffMoment d k := by
    simp only [Complex.re_sum]
    have hterm : ∀ s r : Fin k → Fin N,
        (((∏ l : Fin k, (d (s l) * d (r l)) : ℝ) : ℂ) *
            if (∑ l : Fin k, E (s l)) - (∑ l : Fin k, E (r l)) = 0 then 1 else 0).re =
          if occupationNumber s = occupationNumber r then
            ∏ i : Fin N, d i ^ (2 * occupationNumber s i)
          else 0 := by
      intro s r
      have hiff : ((∑ l : Fin k, E (s l)) - (∑ l : Fin k, E (r l)) = 0) ↔
          occupationNumber s = occupationNumber r := by
        rw [sub_eq_zero]
        exact ⟨fun heq ↦ funext ((occupationNumber_eq_iff_exists_perm s r).mpr (hndk s r heq)),
          fun hocc ↦ by
            rw [sum_comp_eq_sum_occupationNumber E s, sum_comp_eq_sum_occupationNumber E r, hocc]⟩
      by_cases hocc : occupationNumber s = occupationNumber r
      · simp only [hiff.mpr hocc, hocc, ↓reduceIte, mul_one, Complex.ofReal_re]
        rw [Finset.prod_mul_distrib, prod_comp_eq_prod_occupationNumber d s,
          prod_comp_eq_prod_occupationNumber d r, hocc, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, two_mul]
      · simp [hocc, mt hiff.mp hocc]
    simp_rw [hterm]
    rw [exactSffMoment_eq_sum_multinomial,
      ← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin k → Fin N ↦ occupationNumber s)
        (t := compositionFinset N k) (fun s _ ↦ mem_compositionFinset.mpr (sum_occupationNumber s))]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    have hinner : ∀ s ∈ Finset.univ.filter (fun s : Fin k → Fin N ↦ occupationNumber s = κ),
        (∑ r : Fin k → Fin N,
          if occupationNumber s = occupationNumber r then
            ∏ i : Fin N, d i ^ (2 * occupationNumber s i)
          else 0) =
          ((Finset.univ.filter fun r : Fin k → Fin N ↦ occupationNumber r = κ).card : ℝ) *
            ∏ i : Fin N, d i ^ (2 * κ i) := by
      intro s hs
      rw [(Finset.mem_filter.mp hs).2, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      exact Finset.sum_congr rfl fun r _ ↦ by
        by_cases hr : occupationNumber r = κ
        · simp [hr]
        · simp [hr, Ne.symm hr]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← sq,
      card_fiber_occupationNumber (mem_compositionFinset.mp hκ)]
  rw [← hre_rhs]
  exact havgR

/-! ### Part 3: Modified Bessel generating function and cumulant series -/

/-- Entire power series `I(z) = ∑_{n=0}^∞ z^n / (n!)²`, equal to `I₀(2√z)` for `z ≥ 0`. -/
noncomputable def besselI0SeriesFn (z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / (n ! : ℝ) ^ 2

lemma besselI0SeriesFn_def (z : ℝ) :
    besselI0SeriesFn z = ∑' n : ℕ, z ^ n / (n ! : ℝ) ^ 2 :=
  rfl

private lemma besselI0SeriesFn_eq_ofScalarsSum :
    besselI0SeriesFn =
      FormalMultilinearSeries.ofScalarsSum (E := ℝ) (fun n : ℕ ↦ ((n ! : ℝ) ^ 2)⁻¹) := by
  ext z
  rw [besselI0SeriesFn_def, FormalMultilinearSeries.ofScalars_sum_eq]
  congr 1; ext n; simp [div_eq_inv_mul]

private lemma radius_besselI0Series :
    (FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ ((n ! : ℝ) ^ 2)⁻¹)).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto (𝕜 := ℝ) ℝ
    (fun n : ℕ ↦ ((n ! : ℝ) ^ 2)⁻¹) ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  · have hratio : (fun n : ℕ ↦ ‖(((n + 1)! : ℝ) ^ 2)⁻¹‖ / ‖((n ! : ℝ) ^ 2)⁻¹‖) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      ext n
      have hpos1 : (0 : ℝ) < (n ! : ℝ) ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < ((n + 1)! : ℝ) ^ 2 := by positivity
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos2.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hpos1.le),
        Nat.factorial_succ, Nat.cast_mul, mul_pow]
      field_simp [hpos1.ne']
    rw [hratio]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

private lemma hasFPowerSeriesOnBall_besselI0SeriesFn :
    HasFPowerSeriesOnBall besselI0SeriesFn
      (FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ ((n ! : ℝ) ^ 2)⁻¹)) 0 ⊤ := by
  rw [besselI0SeriesFn_eq_ofScalarsSum, ← radius_besselI0Series]
  exact FormalMultilinearSeries.hasFPowerSeriesOnBall _
    (by rw [radius_besselI0Series]; exact ENNReal.zero_lt_top)

/-- The defining power series of `besselI0SeriesFn` converges to `besselI0SeriesFn z` for every
`z : ℝ`. -/
theorem hasSum_besselI0SeriesFn (z : ℝ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n ! : ℝ) ^ 2) (besselI0SeriesFn z) := by
  have h := hasFPowerSeriesOnBall_besselI0SeriesFn.hasSum_sub (y := z) (by simp)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, div_eq_inv_mul, mul_comm] using h

private lemma summable_norm_besselI0SeriesFn (z : ℝ) :
    Summable (fun n : ℕ ↦ ‖z ^ n / (n ! : ℝ) ^ 2‖) := by
  convert (hasSum_besselI0SeriesFn |z|).summable using 1
  ext n
  rw [norm_div, norm_pow, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]

@[simp]
lemma besselI0SeriesFn_zero : besselI0SeriesFn 0 = 1 := by
  rw [besselI0SeriesFn_eq_ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_zero]; norm_num

/-- `besselI0SeriesFn` is real-analytic at every point of `ℝ`. -/
theorem analyticAt_besselI0SeriesFn (z : ℝ) : AnalyticAt ℝ besselI0SeriesFn z :=
  hasFPowerSeriesOnBall_besselI0SeriesFn.analyticAt_of_mem (by simp)

/-- For `z ≥ 0`, `besselI0SeriesFn z` coincides with the modified Bessel function `I₀(2√z)`. -/
theorem besselI0SeriesFn_eq_besselI {z : ℝ} (hz : 0 ≤ z) :
    besselI0SeriesFn z = Real.besselI 0 (2 * Real.sqrt z) := by
  have hb := Real.hasSum_besselI_natCast 0 (2 * Real.sqrt z)
  have hterm : (fun j : ℕ ↦
      (2 * Real.sqrt z / 2) ^ (2 * j + 0) / ((j ! : ℝ) * ((j + 0)! : ℝ))) =
      fun j : ℕ ↦ z ^ j / (j ! : ℝ) ^ 2 := by
    ext j
    rw [mul_div_cancel_left₀ _ two_ne_zero, add_zero, pow_mul, Real.sq_sqrt hz, add_zero, ← sq]
  rw [hterm, Nat.cast_zero] at hb
  exact (hasSum_besselI0SeriesFn z).unique hb

/-- Generating function `B(z) = ∏_i I(d_i² z)` of the exact moments `I_k / (k!)²`. -/
noncomputable def momentGenFn {N : ℕ} (d : Fin N → ℝ) (z : ℝ) : ℝ :=
  ∏ i : Fin N, besselI0SeriesFn (d i ^ 2 * z)

lemma momentGenFn_def {N : ℕ} (d : Fin N → ℝ) (z : ℝ) :
    momentGenFn d z = ∏ i : Fin N, besselI0SeriesFn (d i ^ 2 * z) :=
  rfl

@[simp]
lemma momentGenFn_zero {N : ℕ} (d : Fin N → ℝ) : momentGenFn d 0 = 1 := by
  simp [momentGenFn_def]

/-- Bessel product representation `B(z) = ∏_i I₀(2 |d_i| √z)` for `z ≥ 0`. -/
theorem momentGenFn_eq_prod_besselI_abs {N : ℕ} (d : Fin N → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    momentGenFn d z = ∏ i : Fin N, Real.besselI 0 (2 * |d i| * Real.sqrt z) := by
  rw [momentGenFn_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [besselI0SeriesFn_eq_besselI (mul_nonneg (sq_nonneg _) hz),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_assoc]

/-- Bessel product representation `B(z) = ∏_i I₀(2 d_i √z)` for nonnegative weights `d` and
`z ≥ 0`. -/
theorem momentGenFn_eq_prod_besselI {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    {z : ℝ} (hz : 0 ≤ z) :
    momentGenFn d z = ∏ i : Fin N, Real.besselI 0 (2 * d i * Real.sqrt z) := by
  rw [momentGenFn_eq_prod_besselI_abs d hz]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hd i)]

private lemma hasSum_composition_prod :
    ∀ {N : ℕ} (a : Fin N → ℝ),
      HasSum (fun k : ℕ ↦ ∑ κ ∈ compositionFinset N k, ∏ i : Fin N, a i ^ κ i / ((κ i)! : ℝ) ^ 2)
        (∏ i : Fin N, besselI0SeriesFn (a i))
  | 0, a => by
    have hfun : (fun k : ℕ ↦
        ∑ κ ∈ compositionFinset 0 k, ∏ i : Fin 0, a i ^ κ i / ((κ i)! : ℝ) ^ 2) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; by_cases hk : k = 0
      · subst hk
        have hcomp : compositionFinset 0 0 = {Fin.elim0} := by
          ext κ; simp only [mem_compositionFinset, Finset.mem_singleton, Finset.univ_eq_empty,
            Finset.sum_empty, true_iff]; ext i; exact Fin.elim0 i
        rw [hcomp]; simp
      · have hcomp : compositionFinset 0 k = ∅ := by
          ext κ; simp only [mem_compositionFinset, Finset.notMem_empty, iff_false,
            Finset.univ_eq_empty, Finset.sum_empty]; exact Ne.symm hk
        rw [hcomp]; simp [hk]
    rw [hfun]; simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | N + 1, a => by
    let f (m : ℕ) : ℝ := a 0 ^ m / (m ! : ℝ) ^ 2
    let g (m : ℕ) : ℝ :=
      ∑ κ ∈ compositionFinset N m, ∏ i : Fin N, a i.succ ^ κ i / ((κ i)! : ℝ) ^ 2
    have hf := hasSum_besselI0SeriesFn (a 0)
    have hg := hasSum_composition_prod (fun i : Fin N ↦ a i.succ)
    have hg_norm : Summable (fun m ↦ ‖g m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hasSum_composition_prod (fun i : Fin N ↦ |a i.succ|)).summable
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ ↦ ?_)
      rw [norm_prod]
      exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ by
        rw [norm_div, norm_pow, Real.norm_eq_abs, norm_pow,
          Real.norm_of_nonneg (Nat.cast_nonneg _)])
    have hmul :=
      hasSum_sum_range_mul_of_summable_norm (summable_norm_besselI0SeriesFn (a 0)) hg_norm
    rw [hf.tsum_eq, hg.tsum_eq,
      ← Fin.prod_univ_succ (fun i : Fin (N + 1) ↦ besselI0SeriesFn (a i))] at hmul
    have hcoeff : ∀ k : ℕ,
        (∑ j ∈ Finset.range (k + 1), a 0 ^ j / (j ! : ℝ) ^ 2 * g (k - j)) =
          ∑ κ ∈ compositionFinset (N + 1) k,
            ∏ i : Fin (N + 1), a i ^ κ i / ((κ i)! : ℝ) ^ 2 := by
      intro k
      have hmul_sum :
          (∑ j ∈ Finset.range (k + 1), a 0 ^ j / (j ! : ℝ) ^ 2 * g (k - j)) =
            ∑ p ∈ (Finset.range (k + 1)).sigma (fun j ↦ compositionFinset N (k - j)),
              a 0 ^ p.1 / (p.1 ! : ℝ) ^ 2 *
                ∏ i : Fin N, a i.succ ^ p.2 i / ((p.2 i)! : ℝ) ^ 2 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [g, Finset.mul_sum]
      rw [hmul_sum]
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun κ hκ ↦ ?_)
        (fun p _ ↦ by rw [Fin.prod_univ_succ]; simp)
      · simp only [Finset.mem_sigma, Finset.mem_range, mem_compositionFinset] at hp ⊢
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
      · have h1 : p₁.1 = p₂.1 := by simpa using congrFun heq 0
        have h2 : p₁.2 = p₂.2 := funext fun i ↦ by simpa using congrFun heq i.succ
        cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
      · have hsum := mem_compositionFinset.mp hκ
        rw [Fin.sum_univ_succ] at hsum
        refine ⟨⟨κ 0, fun i ↦ κ i.succ⟩, ?_, Fin.cons_self_tail κ⟩
        simp only [Finset.mem_sigma, Finset.mem_range, mem_compositionFinset]; omega
    convert hmul using 1
    ext k; exact (hcoeff k).symm

/-- Generating-function expansion: `∑_{k=0}^∞ (I_k / (k!)²) z^k = B(z)` for every `z : ℝ`. -/
theorem hasSum_momentGenFn {N : ℕ} (d : Fin N → ℝ) (z : ℝ) :
    HasSum (fun k : ℕ ↦ exactSffMoment d k / (k ! : ℝ) ^ 2 * z ^ k) (momentGenFn d z) := by
  have hterm : (fun k : ℕ ↦ exactSffMoment d k / (k ! : ℝ) ^ 2 * z ^ k) =
      fun k : ℕ ↦
        ∑ κ ∈ compositionFinset N k, ∏ i : Fin N, (d i ^ 2 * z) ^ κ i / ((κ i)! : ℝ) ^ 2 := by
    ext k
    rw [exactSffMoment_def,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rw [← mem_compositionFinset.mp hκ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm (κ i) 2]; ring
  rw [hterm, momentGenFn_def]
  exact hasSum_composition_prod (fun i : Fin N ↦ d i ^ 2 * z)

/-- Infinite-time average representation of `momentGenFn d z` via `besselI0SeriesFn`: if `E`
satisfies non-degeneracy at every order, then the time average of `besselI0SeriesFn (S(t) * z)`
equals `momentGenFn d z` for every `z : ℝ`. -/
theorem hasTimeAvg_besselI0SeriesFn_sff_mul {N : ℕ} (d : Fin N → ℝ) {E : Fin N → ℝ}
    (hnd : ∀ p : ℕ, IsNonDegenerateAtOrder E p) (z : ℝ) :
    HasTimeAvg (fun t : ℝ ↦ besselI0SeriesFn (sff d E t * z)) (momentGenFn d z) := by
  have hcont_I : Continuous besselI0SeriesFn :=
    continuous_iff_continuousAt.mpr fun x ↦ (analyticAt_besselI0SeriesFn x).continuousAt
  have hfi : ∀ T ≥ 0,
      IntervalIntegrable (fun t : ℝ ↦ besselI0SeriesFn (sff d E t * z))
        MeasureTheory.volume 0 T :=
    fun T _ ↦ (hcont_I.comp ((continuous_sff d E).mul continuous_const)).intervalIntegrable 0 T
  refine hasTimeAvg_of_timeAvg_bound hfi fun ε hε ↦ ?_
  set M : ℝ := (∑ j : Fin N, |d j|) ^ 2
  have hM_nn : 0 ≤ M := sq_nonneg _
  have hsff_le : ∀ t : ℝ, sff d E t ≤ M := fun t ↦ by
    rw [sff_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sffAmplitude_le d E t) 2
  have hmaj_sum := summable_norm_besselI0SeriesFn (M * |z|)
  have htail_lim :
      Tendsto (fun K : ℕ ↦ ∑' k : ℕ, ‖(M * |z|) ^ (k + K) / ((k + K)! : ℝ) ^ 2‖) atTop (𝓝 0) := by
    have hsub_eq :
        (fun K : ℕ ↦ ∑' k : ℕ, ‖(M * |z|) ^ (k + K) / ((k + K)! : ℝ) ^ 2‖) =
          fun K : ℕ ↦
            (∑' n : ℕ, ‖(M * |z|) ^ n / (n ! : ℝ) ^ 2‖) -
              ∑ k ∈ Finset.range K, ‖(M * |z|) ^ k / (k ! : ℝ) ^ 2‖ := funext fun K ↦ by
      linarith [hmaj_sum.sum_add_tsum_nat_add K]
    rw [hsub_eq]
    have hlim := (tendsto_const_nhds (x := ∑' n : ℕ, ‖(M * |z|) ^ n / (n ! : ℝ) ^ 2‖)).sub
      hmaj_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim
  have hpart_lim :
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, exactSffMoment d k / (k ! : ℝ) ^ 2 * z ^ k)
        atTop (𝓝 (momentGenFn d z)) :=
    (hasSum_momentGenFn d z).tendsto_sum_nat
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htail_lim ε hε
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hpart_lim ε hε
  set K : ℕ := max K₁ K₂
  have hK_tail : ∑' k : ℕ, ‖(M * |z|) ^ (k + K) / ((k + K)! : ℝ) ^ 2‖ ≤ ε := by
    have hlt := hK₁ K (le_max_left K₁ K₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hlt
    exact hlt.le
  have hK_part :
      ‖momentGenFn d z - ∑ k ∈ Finset.range K, exactSffMoment d k / (k ! : ℝ) ^ 2 * z ^ k‖ ≤
        ε := by
    have hlt := hK₂ K (le_max_right K₁ K₂)
    rw [dist_eq_norm, norm_sub_rev] at hlt
    exact hlt.le
  let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range K, (sff d E t) ^ k * z ^ k / (k ! : ℝ) ^ 2
  let Lg : ℝ := ∑ k ∈ Finset.range K, exactSffMoment d k / (k ! : ℝ) ^ 2 * z ^ k
  let C : ℝ := ∑' k : ℕ, ‖(M * |z|) ^ (k + K) / ((k + K)! : ℝ) ^ 2‖
  have hg_avg : HasTimeAvg g Lg := by
    refine HasTimeAvg.finset_sum (Finset.range K) (fun k _ ↦ ?_)
      (fun k _ T _ ↦
        ((((continuous_sff d E).pow k).mul continuous_const).div_const _).intervalIntegrable 0 T)
    have havg := (thm_moments_formula (d := d) (hnd k) le_rfl).smul (z ^ k / (k ! : ℝ) ^ 2)
    have hfn : (fun t : ℝ ↦ (z ^ k / (k ! : ℝ) ^ 2) • sff d E t ^ k) =
        fun t : ℝ ↦ sff d E t ^ k * z ^ k / (k ! : ℝ) ^ 2 := funext fun t ↦ by
      simp only [smul_eq_mul]; ring
    have hval : (z ^ k / (k ! : ℝ) ^ 2) • exactSffMoment d k =
        exactSffMoment d k / (k ! : ℝ) ^ 2 * z ^ k := by
      simp only [smul_eq_mul]; ring
    rwa [hfn, hval] at havg
  refine ⟨g, Lg, fun _ ↦ C, C,
    fun T _ ↦ (continuous_finsetSum _ fun k _ ↦
      (((continuous_sff d E).pow k).mul continuous_const).div_const _).intervalIntegrable 0 T,
    fun T _ ↦ intervalIntegrable_const,
    hg_avg, hasTimeAvg_const C, hK_part, hK_tail, fun t ↦ ?_⟩
  have hs_t := hasSum_besselI0SeriesFn (sff d E t * z)
  have hsub : besselI0SeriesFn (sff d E t * z) - g t =
      ∑' k : ℕ, (sff d E t * z) ^ (k + K) / ((k + K)! : ℝ) ^ 2 := by
    rw [← hs_t.tsum_eq, ← (hs_t.summable.sum_add_tsum_nat_add K)]
    have hsum_eq : ∑ k ∈ Finset.range K, (sff d E t * z) ^ k / (k ! : ℝ) ^ 2 = g t :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]
    rw [hsum_eq]; ring
  rw [hsub]
  have hs_shift :
      Summable (fun k : ℕ ↦ ‖(sff d E t * z) ^ (k + K) / ((k + K)! : ℝ) ^ 2‖) :=
    (summable_norm_besselI0SeriesFn (sff d E t * z)).comp_injective (add_left_injective K)
  have hs_maj :
      Summable (fun k : ℕ ↦ ‖(M * |z|) ^ (k + K) / ((k + K)! : ℝ) ^ 2‖) :=
    (summable_norm_besselI0SeriesFn (M * |z|)).comp_injective (add_left_injective K)
  refine (norm_tsum_le_tsum_norm hs_shift).trans (hs_shift.tsum_le_tsum (fun k ↦ ?_) hs_maj)
  rw [norm_div, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (sff_nonneg d E t), abs_of_nonneg (mul_nonneg hM_nn (abs_nonneg z))]
  exact pow_le_pow_left₀ (mul_nonneg (sff_nonneg d E t) (abs_nonneg z))
    (mul_le_mul_of_nonneg_right (hsff_le t) (abs_nonneg z)) (k + K)

/-- Infinite-time average Bessel generating identity: if `E` satisfies non-degeneracy at every
order and `z ≥ 0`, then the time average of `I₀(2 ‖χ(t)‖ √z)` equals `momentGenFn d z`. -/
theorem hasTimeAvg_besselI_sffAmplitude_eq_momentGenFn {N : ℕ} (d : Fin N → ℝ) {E : Fin N → ℝ}
    (hnd : ∀ p : ℕ, IsNonDegenerateAtOrder E p) {z : ℝ} (hz : 0 ≤ z) :
    HasTimeAvg (fun t : ℝ ↦ Real.besselI 0 (2 * ‖sffAmplitude d E t‖ * Real.sqrt z))
      (momentGenFn d z) := by
  have hfun : (fun t : ℝ ↦ Real.besselI 0 (2 * ‖sffAmplitude d E t‖ * Real.sqrt z)) =
      fun t : ℝ ↦ besselI0SeriesFn (sff d E t * z) := funext fun t ↦ by
    rw [besselI0SeriesFn_eq_besselI (mul_nonneg (sff_nonneg d E t) hz),
      sff_def, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc]
  rw [hfun]
  exact hasTimeAvg_besselI0SeriesFn_sff_mul d hnd z

/-- The generating function `momentGenFn d` is real-analytic at every point of `ℝ`. -/
theorem analyticAt_momentGenFn {N : ℕ} (d : Fin N → ℝ) (z : ℝ) :
    AnalyticAt ℝ (momentGenFn d) z := by
  have hfun : momentGenFn d = ∏ i ∈ (Finset.univ : Finset (Fin N)),
      fun w : ℝ ↦ besselI0SeriesFn (d i ^ 2 * w) := by ext w; simp [momentGenFn_def]
  rw [hfun]
  exact Finset.analyticAt_prod Finset.univ fun i _ ↦
    (analyticAt_besselI0SeriesFn (d i ^ 2 * z)).comp (analyticAt_const.mul analyticAt_id)

/-- The `k`-th derivative of the generating function `B` at `0` equals `I_k / k!`. -/
theorem iteratedDeriv_momentGenFn_zero {N : ℕ} (d : Fin N → ℝ) (k : ℕ) :
    iteratedDeriv k (momentGenFn d) 0 = exactSffMoment d k / (k ! : ℝ) := by
  have hp1 : HasFPowerSeriesAt (momentGenFn d)
      (FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ exactSffMoment d n / (n ! : ℝ) ^ 2)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun z ↦ ?_
    simpa [FormalMultilinearSeries.coeff_ofScalars, zero_add, mul_comm] using hasSum_momentGenFn d z
  have heq := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff k)
    ((analyticAt_momentGenFn d 0).hasFPowerSeriesAt.eq_formalMultilinearSeries hp1)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at heq
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_iff hfac] at heq
  rw [heq]; field_simp [hfac]

/-- Log-Bessel cumulant coefficient `a_n = d^n/dz^n [log I(z)] |_{z=0}`. -/
noncomputable def besselLogCumulant (n : ℕ) : ℝ :=
  iteratedDeriv n (fun z : ℝ ↦ Real.log (besselI0SeriesFn z)) 0

lemma besselLogCumulant_def (n : ℕ) :
    besselLogCumulant n = iteratedDeriv n (fun z : ℝ ↦ Real.log (besselI0SeriesFn z)) 0 :=
  rfl

@[simp]
lemma besselLogCumulant_zero : besselLogCumulant 0 = 0 := by
  simp [besselLogCumulant_def, iteratedDeriv_zero, besselI0SeriesFn_zero]

/-- `z ↦ log (besselI0SeriesFn z)` is real-analytic at `0`. -/
theorem analyticAt_log_besselI0SeriesFn_zero :
    AnalyticAt ℝ (fun z : ℝ ↦ Real.log (besselI0SeriesFn z)) 0 :=
  (analyticAt_log (by rw [besselI0SeriesFn_zero]; exact zero_lt_one)).comp
    (analyticAt_besselI0SeriesFn 0)

/-- Power-series expansion `log (besselI0SeriesFn z) = ∑_{n=1}^∞ a_n z^n / n!` in a neighborhood
of `0`. -/
theorem hasSum_log_besselI0_series :
    ∀ᶠ z : ℝ in 𝓝 (0 : ℝ),
      HasSum (fun n : ℕ ↦ besselLogCumulant (n + 1) * z ^ (n + 1) / ((n + 1)! : ℝ))
        (Real.log (besselI0SeriesFn z)) := by
  filter_upwards [hasFPowerSeriesAt_iff.mp analyticAt_log_besselI0SeriesFn_zero.hasFPowerSeriesAt]
    with z hz
  have hz' : HasSum (fun n : ℕ ↦ besselLogCumulant n * z ^ n / (n ! : ℝ))
      (Real.log (besselI0SeriesFn z)) := by
    convert hz using 1
    · ext n; simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
        besselLogCumulant_def]; ring
    · simp
  refine (Function.Injective.hasSum_iff Nat.succ_injective ?_).mpr hz'
  intro n hn
  cases n with
  | zero => simp
  | succ m => exact absurd ⟨m, rfl⟩ hn

/-- Power-series expansion `log (I₀(2√z)) = ∑_{n=1}^∞ a_n z^n / n!` for sufficiently small
`z ≥ 0`. -/
theorem hasSum_log_besselI_two_sqrt :
    ∀ᶠ z : ℝ in 𝓝[≥] (0 : ℝ),
      HasSum (fun n : ℕ ↦ besselLogCumulant (n + 1) * z ^ (n + 1) / ((n + 1)! : ℝ))
        (Real.log (Real.besselI 0 (2 * Real.sqrt z))) := by
  filter_upwards [nhdsWithin_le_nhds hasSum_log_besselI0_series, self_mem_nhdsWithin] with z hz h0
  rwa [← besselI0SeriesFn_eq_besselI h0]

/-! ### Part 4: Exact moment recursion -/

private lemma iteratedDeriv_comp_const_mul_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (c : ℝ) (q : ℕ) :
    iteratedDeriv q (fun z : ℝ ↦ f (c * z)) 0 = c ^ q * iteratedDeriv q f 0 := by
  have hcomp : AnalyticAt ℝ (fun z : ℝ ↦ f (c * z)) 0 :=
    (by simpa using hf : AnalyticAt ℝ f (c * 0)).comp (analyticAt_const.mul analyticAt_id)
  have hp1 : HasFPowerSeriesAt (fun z : ℝ ↦ f (c * z))
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ c ^ n * iteratedDeriv n f 0 / (n ! : ℝ)))
      0 := by
    rw [hasFPowerSeriesAt_iff]
    have hcont : Tendsto (fun z : ℝ ↦ c * z) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_const_mul c).continuousAt.tendsto (x := (0 : ℝ))
    filter_upwards [hcont.eventually (hasFPowerSeriesAt_iff.mp hf.hasFPowerSeriesAt)] with z hz
    convert hz using 1
    · ext n; simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_pow]; ring
    · simp
  have heq := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff q)
    (hcomp.hasFPowerSeriesAt.eq_formalMultilinearSeries hp1)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at heq
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))).mp heq

private lemma iteratedDeriv_log_momentGenFn_zero {N : ℕ} (d : Fin N → ℝ) (q : ℕ) :
    iteratedDeriv q (fun z : ℝ ↦ Real.log (momentGenFn d z)) 0 =
      besselLogCumulant q * weightPowerSum d q := by
  have hpos_each : ∀ i : Fin N, ∀ᶠ z : ℝ in 𝓝 (0 : ℝ), 0 < besselI0SeriesFn (d i ^ 2 * z) :=
    fun i ↦ (((analyticAt_besselI0SeriesFn (d i ^ 2 * 0)).comp
      (analyticAt_const.mul analyticAt_id)).continuousAt).eventually (Ioi_mem_nhds (by simp))
  have hlog_eq : (fun z : ℝ ↦ Real.log (momentGenFn d z)) =ᶠ[𝓝 (0 : ℝ)]
      fun z : ℝ ↦ ∑ i : Fin N, Real.log (besselI0SeriesFn (d i ^ 2 * z)) := by
    filter_upwards [Filter.eventually_all.mpr hpos_each] with z hz
    rw [momentGenFn_def, Real.log_prod fun i _ ↦ (hz i).ne']
  rw [hlog_eq.iteratedDeriv_eq q]
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ContDiffAt ℝ q (fun z : ℝ ↦ Real.log (besselI0SeriesFn (d i ^ 2 * z))) 0 := by
    intro i _
    have hcomp : AnalyticAt ℝ (fun z : ℝ ↦ Real.log (besselI0SeriesFn (d i ^ 2 * z))) 0 :=
      (by simpa using analyticAt_log_besselI0SeriesFn_zero :
        AnalyticAt ℝ (fun w : ℝ ↦ Real.log (besselI0SeriesFn w)) (d i ^ 2 * 0)).comp
        (analyticAt_const.mul analyticAt_id)
    exact hcomp.contDiffAt
  rw [iteratedDeriv_fun_sum hcd]
  have hterm : ∀ i : Fin N,
      iteratedDeriv q (fun z : ℝ ↦ Real.log (besselI0SeriesFn (d i ^ 2 * z))) 0 =
        besselLogCumulant q * d i ^ (2 * q) := fun i ↦ by
    rw [iteratedDeriv_comp_const_mul_zero analyticAt_log_besselI0SeriesFn_zero (d i ^ 2) q,
      besselLogCumulant_def, ← pow_mul, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum, weightPowerSum_def]

/-- Exact moment recursion expressing `I_p` in terms of lower moments `I_{p-q}`, log-Bessel
cumulants `a_q`, and weight power sums `X_q`. -/
theorem thm_moments_recursion {N : ℕ} (d : Fin N → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    exactSffMoment d p =
      (∑ q ∈ Finset.Icc 1 (p - 1),
        (Nat.choose (p - 1) (q - 1) : ℝ) * ((p ! : ℝ) / ((p - q)! : ℝ)) *
          besselLogCumulant q * weightPowerSum d q * exactSffMoment d (p - q)) +
      (p ! : ℝ) * besselLogCumulant p * weightPowerSum d p := by
  let B : ℝ → ℝ := momentGenFn d
  let L : ℝ → ℝ := fun z ↦ Real.log (B z)
  have hB_anal : ∀ z : ℝ, AnalyticAt ℝ B z := analyticAt_momentGenFn d
  have hL_anal : AnalyticAt ℝ L 0 := (analyticAt_log (by simp [B])).comp (hB_anal 0)
  have hB_pos : ∀ᶠ z : ℝ in 𝓝 (0 : ℝ), 0 < B z :=
    (hB_anal 0).continuousAt.eventually (Ioi_mem_nhds (by simp [B]))
  have hderiv_eq : deriv B =ᶠ[𝓝 (0 : ℝ)] (deriv L) * B := by
    filter_upwards [hB_pos] with z hz
    have hLd : HasDerivAt L (deriv B z / B z) z :=
      (hB_anal z).differentiableAt.hasDerivAt.log hz.ne'
    simp only [Pi.mul_apply, hLd.deriv, div_mul_cancel₀ _ hz.ne']
  set m : ℕ := p - 1
  have hpm : p = m + 1 := (Nat.sub_add_cancel hp).symm
  have hstep : iteratedDeriv p B 0 =
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℝ) * iteratedDeriv (i + 1) L 0 * iteratedDeriv (m - i) B 0 := by
    rw [hpm, iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq m,
      iteratedDeriv_mul hL_anal.deriv.contDiffAt (hB_anal 0).contDiffAt]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← iteratedDeriv_succ']
  rw [Finset.sum_range_succ] at hstep
  simp only [B, L, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, ← hpm,
    iteratedDeriv_zero, momentGenFn_zero, mul_one] at hstep
  simp_rw [iteratedDeriv_momentGenFn_zero, iteratedDeriv_log_momentGenFn_zero] at hstep
  have hmul_p := congrArg (fun x : ℝ ↦ (p ! : ℝ) * x) hstep
  change (p ! : ℝ) * (exactSffMoment d p / (p ! : ℝ)) = _ at hmul_p
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)),
    mul_add, Finset.mul_sum] at hmul_p
  rw [hmul_p]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨q - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hq ⊢; omega,
        by simp only [Finset.mem_Icc] at hq; omega⟩)
      (fun i hi ↦ by
        have him : i < m := Finset.mem_range.mp hi
        simp only [Nat.add_sub_cancel, show p - (i + 1) = m - i by omega]; ring)
  · ring

/-- Combined exact SFF moment theorem: under `p`-order non-degeneracy (`1 ≤ p`), every `k`-th
infinite-time moment (`k ≤ p`) equals `exactSffMoment d k`, and `exactSffMoment d p` satisfies the
exact cumulant recursion. -/
theorem thm_moments {N p : ℕ} {d E : Fin N → ℝ}
    (hnd : IsNonDegenerateAtOrder E p) (hp : 1 ≤ p) :
    (∀ k ≤ p, HasTimeAvg (fun t : ℝ ↦ sff d E t ^ k) (exactSffMoment d k)) ∧
      exactSffMoment d p =
        (∑ q ∈ Finset.Icc 1 (p - 1),
          (Nat.choose (p - 1) (q - 1) : ℝ) * ((p ! : ℝ) / ((p - q)! : ℝ)) *
            besselLogCumulant q * weightPowerSum d q * exactSffMoment d (p - q)) +
        (p ! : ℝ) * besselLogCumulant p * weightPowerSum d p :=
  ⟨fun _ hk ↦ thm_moments_formula hnd hk, thm_moments_recursion d hp⟩

/-! ### Part 5: Explicit cumulants `a₁`–`a₅`, moments `I₁`–`I₅`, and Gaussian limit -/

private lemma exactSffMoment_unit_one (k : ℕ) : exactSffMoment (![1] : Fin 1 → ℝ) k = 1 := by
  rw [exactSffMoment_def]
  have hcomp : compositionFinset 1 k = {![k]} := by
    ext κ; simp only [mem_compositionFinset, Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun hk ↦ by ext i; fin_cases i; exact hk, fun h ↦ by subst h; rfl⟩
  rw [hcomp, Finset.sum_singleton, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, one_pow, one_div]
  rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_pow]

private lemma weightPowerSum_unit_one (k : ℕ) : weightPowerSum (![1] : Fin 1 → ℝ) k = 1 := by
  simp [weightPowerSum_def]

private lemma sum_Icc_one_one (f : ℕ → ℝ) : ∑ q ∈ Finset.Icc 1 1, f q = f 1 := by simp

private lemma sum_Icc_one_two (f : ℕ → ℝ) : ∑ q ∈ Finset.Icc 1 2, f q = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]

private lemma sum_Icc_one_three (f : ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 3, f q = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_one_two]

private lemma sum_Icc_one_four (f : ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 4, f q = f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_one_three]

/-- First log-Bessel cumulant `a₁ = 1`. -/
theorem besselLogCumulant_one : besselLogCumulant 1 = 1 := by
  have h := thm_moments_recursion (![1] : Fin 1 → ℝ) (p := 1) (by omega)
  simp only [exactSffMoment_unit_one, weightPowerSum_unit_one] at h
  norm_num at h; linarith

/-- Second log-Bessel cumulant `a₂ = -1 / 2`. -/
theorem besselLogCumulant_two : besselLogCumulant 2 = -1 / 2 := by
  have h := thm_moments_recursion (![1] : Fin 1 → ℝ) (p := 2) (by omega)
  simp only [exactSffMoment_unit_one, weightPowerSum_unit_one,
    show (2 : ℕ) - 1 = 1 from rfl, sum_Icc_one_one, besselLogCumulant_one] at h
  norm_num [Nat.factorial] at h; linarith

/-- Third log-Bessel cumulant `a₃ = 2 / 3`. -/
theorem besselLogCumulant_three : besselLogCumulant 3 = 2 / 3 := by
  have h := thm_moments_recursion (![1] : Fin 1 → ℝ) (p := 3) (by omega)
  simp only [exactSffMoment_unit_one, weightPowerSum_unit_one,
    show (3 : ℕ) - 1 = 2 from rfl, sum_Icc_one_two,
    besselLogCumulant_one, besselLogCumulant_two] at h
  norm_num [Nat.factorial, Nat.choose] at h; linarith

/-- Fourth log-Bessel cumulant `a₄ = -11 / 8`. -/
theorem besselLogCumulant_four : besselLogCumulant 4 = -11 / 8 := by
  have h := thm_moments_recursion (![1] : Fin 1 → ℝ) (p := 4) (by omega)
  simp only [exactSffMoment_unit_one, weightPowerSum_unit_one,
    show (4 : ℕ) - 1 = 3 from rfl, sum_Icc_one_three,
    besselLogCumulant_one, besselLogCumulant_two, besselLogCumulant_three] at h
  norm_num [Nat.factorial, Nat.choose] at h; linarith

/-- Fifth log-Bessel cumulant `a₅ = 19 / 5`. -/
theorem besselLogCumulant_five : besselLogCumulant 5 = 19 / 5 := by
  have h := thm_moments_recursion (![1] : Fin 1 → ℝ) (p := 5) (by omega)
  simp only [exactSffMoment_unit_one, weightPowerSum_unit_one,
    show (5 : ℕ) - 1 = 4 from rfl, sum_Icc_one_four,
    besselLogCumulant_one, besselLogCumulant_two, besselLogCumulant_three,
    besselLogCumulant_four] at h
  norm_num [Nat.factorial, Nat.choose] at h; linarith

/-- Closed form for the first exact moment: `I₁ = X₁`. -/
theorem exactSffMoment_one {N : ℕ} (d : Fin N → ℝ) :
    exactSffMoment d 1 = weightPowerSum d 1 := by
  have h := thm_moments_recursion d (p := 1) (by omega)
  simp only [besselLogCumulant_one] at h; norm_num at h; exact h

/-- For an injective energy spectrum `E`, the infinite time average of the spectral form factor
`sff d E` equals `walkScale d ^ 2 = ∑_j d_j^2`. -/
theorem hasTimeAvg_sff_of_injective {N : ℕ} (d : Fin N → ℝ) {E : Fin N → ℝ}
    (hE : Function.Injective E) :
    HasTimeAvg (sff d E) (walkScale d ^ 2) := by
  have h := thm_moments_formula (d := d) ((isNonDegenerateAtOrder_one_iff_injective E).mpr hE)
    (le_refl 1)
  simpa only [pow_one, exactSffMoment_one, weightPowerSum_one, walkScale_sq] using h

/-- Closed form for the second exact moment: `I₂ = 2 X₁² - X₂`. -/
theorem exactSffMoment_two {N : ℕ} (d : Fin N → ℝ) :
    exactSffMoment d 2 = 2 * weightPowerSum d 1 ^ 2 - weightPowerSum d 2 := by
  have h := thm_moments_recursion d (p := 2) (by omega)
  simp only [show (2 : ℕ) - 1 = 1 from rfl, sum_Icc_one_one,
    besselLogCumulant_one, besselLogCumulant_two] at h
  norm_num [Nat.factorial] at h
  rw [exactSffMoment_one] at h; linarith

/-- For uniform weights `d = 1` on `Fin D`, the second exact moment is `I₂ = 2 D² - D`. -/
theorem exactSffMoment_two_const_one (D : ℕ) :
    exactSffMoment (fun _ : Fin D ↦ (1 : ℝ)) 2 = 2 * (D : ℝ) ^ 2 - (D : ℝ) := by
  rw [exactSffMoment_two]; simp [weightPowerSum_def]

/-- Closed form for the third exact moment: `I₃ = 6 X₁³ - 9 X₁ X₂ + 4 X₃`. -/
theorem exactSffMoment_three {N : ℕ} (d : Fin N → ℝ) :
    exactSffMoment d 3 =
      6 * weightPowerSum d 1 ^ 3 - 9 * weightPowerSum d 1 * weightPowerSum d 2 +
        4 * weightPowerSum d 3 := by
  have h := thm_moments_recursion d (p := 3) (by omega)
  simp only [show (3 : ℕ) - 1 = 2 from rfl, sum_Icc_one_two,
    besselLogCumulant_one, besselLogCumulant_two, besselLogCumulant_three] at h
  norm_num [Nat.factorial, Nat.choose] at h
  rw [exactSffMoment_one, exactSffMoment_two] at h; ring_nf at h ⊢; linarith

/-- Closed form for the fourth exact moment:
`I₄ = 24 X₁⁴ - 72 X₁² X₂ + 18 X₂² + 64 X₁ X₃ - 33 X₄`. -/
theorem exactSffMoment_four {N : ℕ} (d : Fin N → ℝ) :
    exactSffMoment d 4 =
      24 * weightPowerSum d 1 ^ 4 - 72 * weightPowerSum d 1 ^ 2 * weightPowerSum d 2 +
        18 * weightPowerSum d 2 ^ 2 + 64 * weightPowerSum d 1 * weightPowerSum d 3 -
        33 * weightPowerSum d 4 := by
  have h := thm_moments_recursion d (p := 4) (by omega)
  simp only [show (4 : ℕ) - 1 = 3 from rfl, sum_Icc_one_three,
    besselLogCumulant_one, besselLogCumulant_two, besselLogCumulant_three,
    besselLogCumulant_four] at h
  norm_num [Nat.factorial, Nat.choose] at h
  rw [exactSffMoment_one, exactSffMoment_two, exactSffMoment_three] at h; ring_nf at h ⊢; linarith

/-- Closed form for the fifth exact moment:
`I₅ = 120 X₁⁵ - 600 X₂ X₁³ + 800 X₃ X₁² + 450 X₂² X₁ - 825 X₄ X₁ - 400 X₂ X₃ + 456 X₅`. -/
theorem exactSffMoment_five {N : ℕ} (d : Fin N → ℝ) :
    exactSffMoment d 5 =
      120 * weightPowerSum d 1 ^ 5 - 600 * weightPowerSum d 2 * weightPowerSum d 1 ^ 3 +
        800 * weightPowerSum d 3 * weightPowerSum d 1 ^ 2 +
        450 * weightPowerSum d 2 ^ 2 * weightPowerSum d 1 -
        825 * weightPowerSum d 4 * weightPowerSum d 1 -
        400 * weightPowerSum d 2 * weightPowerSum d 3 +
        456 * weightPowerSum d 5 := by
  have h := thm_moments_recursion d (p := 5) (by omega)
  simp only [show (5 : ℕ) - 1 = 4 from rfl, sum_Icc_one_four,
    besselLogCumulant_one, besselLogCumulant_two, besselLogCumulant_three,
    besselLogCumulant_four, besselLogCumulant_five] at h
  norm_num [Nat.factorial, Nat.choose] at h
  rw [exactSffMoment_one, exactSffMoment_two, exactSffMoment_three, exactSffMoment_four] at h
  ring_nf at h ⊢; linarith

private lemma lyapunovRatio_le_rpow {N : ℕ} {d : Fin N → ℝ}
    (hd : 0 < weightPowerSum d 1) {q r : ℝ} (hq : 1 < q) (hr : 1 < r) :
    lyapunovRatio d r ≤ (lyapunovRatio d q) ^ ((r - 1) / q) := by
  set S : ℝ := ∑ j : Fin N, d j ^ 2
  have hS : 0 < S := by simpa [S, weightPowerSum_one] using hd
  let p : Fin N → ℝ := fun j ↦ d j ^ 2 / S
  have hp_nonneg : ∀ j : Fin N, 0 ≤ p j := fun j ↦ div_nonneg (sq_nonneg _) hS.le
  have hp_sum : ∑ j : Fin N, p j = 1 := by
    simp only [p, ← Finset.sum_div, S]; exact div_self hS.ne'
  have hR : ∀ s : ℝ, lyapunovRatio d s = ∑ j : Fin N, (p j) ^ s := fun s ↦ by
    rw [lyapunovRatio_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ (Real.div_rpow (sq_nonneg _) hS.le s).symm
  have hexp_nn : 0 ≤ (r - 1) / q := div_nonneg (sub_nonneg.mpr hr.le) (zero_le_one.trans hq.le)
  rw [hR r]
  calc
    ∑ j : Fin N, (p j) ^ r
        ≤ ∑ j : Fin N, p j * (lyapunovRatio d q) ^ ((r - 1) / q) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle_q : (p j) ^ q ≤ lyapunovRatio d q := by
            rw [hR q]
            exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hp_nonneg i) q)
              (Finset.mem_univ j)
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hp_nonneg j) q) hle_q hexp_nn
          rw [← Real.rpow_mul (hp_nonneg j), mul_div_cancel₀ _ (by linarith)] at hpow
          have hsplit : (p j) ^ r = p j * (p j) ^ (r - 1) := by
            by_cases hj : p j = 0
            · rw [hj, Real.zero_rpow (by linarith), zero_mul]
            · have hj_pos : 0 < p j := lt_of_le_of_ne (hp_nonneg j) (Ne.symm hj)
              conv_lhs => rw [show r = 1 + (r - 1) by ring]
              rw [Real.rpow_add hj_pos, Real.rpow_one]
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left hpow (hp_nonneg j)
    _ = (∑ j : Fin N, p j) * (lyapunovRatio d q) ^ ((r - 1) / q) := (Finset.sum_mul _ _ _).symm
    _ = (lyapunovRatio d q) ^ ((r - 1) / q) := by rw [hp_sum, one_mul]

private lemma tendsto_lyapunovRatio_of_exists {N : ℕ → ℕ} {d : ∀ n, Fin (N n) → ℝ}
    (hd : ∀ n, 0 < weightPowerSum (d n) 1)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n ↦ lyapunovRatio (d n) r) atTop (𝓝 0) := by
  rcases hlyap with ⟨q, hq, hq_lim⟩
  have hexp_pos : 0 < (r - 1) / q := div_pos (by linarith) (by linarith)
  have hupper : Tendsto (fun n ↦ (lyapunovRatio (d n) q) ^ ((r - 1) / q)) atTop (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const hexp_pos.le).tendsto 0
    simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcont.comp hq_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ lyapunovRatio_nonneg (d n) r) (fun n ↦ lyapunovRatio_le_rpow (hd n) hq hr)

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic Gaussian factorial limit: under the Lyapunov condition, the normalized `m`-th exact
moment `I_m / X₁^m` converges to `m!` as `n → ∞`. -/
theorem tendsto_exactSffMoment_div_pow_factorial
    {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < weightPowerSum (d n) 1)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (m : ℕ) :
    Tendsto (fun n ↦ exactSffMoment (d n) m / (weightPowerSum (d n) 1) ^ m)
      atTop (𝓝 (m ! : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero => simp
    | succ p' =>
      cases p' with
      | zero =>
        have hfun : (fun n ↦ exactSffMoment (d n) 1 / (weightPowerSum (d n) 1) ^ 1) =
            fun _ ↦ (1 : ℝ) := funext fun n ↦ by
          rw [exactSffMoment_one, pow_one, div_self (hd n).ne']
        rw [hfun]; simp
      | succ p'' =>
        set p : ℕ := p'' + 2
        have hrew : ∀ n : ℕ,
            exactSffMoment (d n) p / (weightPowerSum (d n) 1) ^ p =
              (∑ q ∈ Finset.Icc 1 (p - 1),
                (Nat.choose (p - 1) (q - 1) : ℝ) * ((p ! : ℝ) / ((p - q)! : ℝ)) *
                  besselLogCumulant q * lyapunovRatio (d n) (q : ℝ) *
                  (exactSffMoment (d n) (p - q) / (weightPowerSum (d n) 1) ^ (p - q))) +
              (p ! : ℝ) * besselLogCumulant p * lyapunovRatio (d n) (p : ℝ) := by
          intro n
          rw [thm_moments_recursion (d n) (by omega), add_div, Finset.sum_div]
          congr 1
          · refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hqp : q ≤ p := by have := (Finset.mem_Icc.mp hq).2; omega
            rw [show (weightPowerSum (d n) 1) ^ p =
                (weightPowerSum (d n) 1) ^ q * (weightPowerSum (d n) 1) ^ (p - q) from
                by rw [← pow_add, Nat.add_sub_of_le hqp], lyapunovRatio_nat]
            ring
          · rw [lyapunovRatio_nat]; ring
        simp_rw [hrew]
        have hlast : Tendsto
            (fun n ↦ (p ! : ℝ) * besselLogCumulant p * lyapunovRatio (d n) (p : ℝ))
            atTop (𝓝 0) := by
          have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
          simpa using (tendsto_lyapunovRatio_of_exists hd hlyap hp_gt).const_mul
            ((p ! : ℝ) * besselLogCumulant p)
        have hsum_lim : Tendsto (fun n ↦
            ∑ q ∈ Finset.Icc 1 (p - 1),
              (Nat.choose (p - 1) (q - 1) : ℝ) * ((p ! : ℝ) / ((p - q)! : ℝ)) *
                besselLogCumulant q * lyapunovRatio (d n) (q : ℝ) *
                (exactSffMoment (d n) (p - q) / (weightPowerSum (d n) 1) ^ (p - q)))
            atTop (𝓝 (∑ q ∈ Finset.Icc 1 (p - 1), if q = 1 then (p ! : ℝ) else 0)) := by
          refine tendsto_finset_sum_nhds (Finset.Icc 1 (p - 1)) fun q hq ↦ ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hih := ih (p - q) (by omega)
          by_cases hq_eq : q = 1
          · subst hq_eq
            simp only [↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
              besselLogCumulant_one, mul_one]
            have hR1 : ∀ n, lyapunovRatio (d n) 1 = 1 := fun n ↦
              lyapunovRatio_one (d n) (by simpa [weightPowerSum_one] using (hd n).ne')
            simp_rw [hR1, mul_one]
            have hval : ((p ! : ℝ) / ((p - 1)! : ℝ)) * ((p - 1)! : ℝ) = (p ! : ℝ) :=
              div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1)))
            simpa [hval] using hih.const_mul ((p ! : ℝ) / ((p - 1)! : ℝ))
          · simp only [hq_eq, ↓reduceIte]
            have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
            have hRq := tendsto_lyapunovRatio_of_exists hd hlyap hq_gt
            simpa [mul_assoc] using (hRq.const_mul
              ((Nat.choose (p - 1) (q - 1) : ℝ) * ((p ! : ℝ) / ((p - q)! : ℝ)) *
                besselLogCumulant q)).mul hih
        have hsum_val :
            (∑ q ∈ Finset.Icc 1 (p - 1), if q = 1 then (p ! : ℝ) else 0) = (p ! : ℝ) := by
          rw [Finset.sum_ite_eq']
          have hmem : (1 : ℕ) ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          simp [hmem]
        rw [hsum_val] at hsum_lim
        simpa using hsum_lim.add hlast

end Papers.arxiv_2505_05199
