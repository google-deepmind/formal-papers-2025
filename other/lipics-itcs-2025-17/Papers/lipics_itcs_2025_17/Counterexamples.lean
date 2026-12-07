module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Random Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.lipics_itcs_2025_17.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

Formalizes sharp counterexamples explaining the exact signed/threshold/prefactor repairs made in
the main formalization of `lipics-itcs-2025-17`, together with concrete non-vacuity witnesses on
the intended `[0, 1]`-valued low-degree polynomial domain:

* `lemma14_rademacher_counterexample`: refutes the unprefactored `exp (-K * t^2)` bound
  (`paper.md:263`) for every `K > 0` at small `t ∈ (0, 1)` (needed at `paper.md:604`).
* `lemma15_exp_tail_counterexample`: refutes the `exp (-C * log d / 8) * Var[f]` tail bound
  (`paper.md:273`) for all `C ≥ 200000` at `d = 4` using `f = χ_{Fin 4}`.
* `lemma20_signed_counterexample`: refutes the unsigned `p(ρ_j) ≥ a₁ / (2(k+1))` literal claim
  (`paper.md:398`) using `p(X) = -100 + X`.
* `lemma21_signed_counterexample`: refutes the unsigned noise lower bound (`paper.md:414`) using
  `f(x) = x₀` at `x₀ = false` (where `f(x₀) = 1` is the global maximum, so `f(z) - f(x₀) ≤ 0` and
  `noiseOp ρ f x₀ - f x₀ < 0` for all `ρ ∈ [-1/2, 1/2]`).
* `lemma21_restricted_coeff_counterexample`: refutes using unrestricted `f̂({i})` rather than the
  restricted `(f_S)̂({i})` in Lemma 21 (`paper.md:406`).
* `theorem28_var_threshold_counterexample`: refutes using `θ = Var[f]² / (d^C C^k)` in place of
  `θ = μ² / (d^C C^k)` (`paper.md:679`), for EVERY `C ≥ 2` and `k, d ≥ 1`.
* `parity_nonvacuity_witness`: explicit `[0, 1]`-valued polynomial `g ∈ lowDegree ℝ (Fin 2) 4` with
  `1 / 4 ≤ Var[g]` satisfying all hypotheses of Theorems 1/29, 5/30, and Corollary (`paper.md:62`).
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset Polynomial
open scoped BigOperators

public section

/-- **Refutation of unsigned Lemma 20 (`paper.md:398`)**: `p(X) = -100 + X` has degree `1` and
linear coefficient `a₁ = 1`, yet `p(ρ) < a₁ / (2 (k + 1))` for every `ρ ∈ [-1 / 2, 1 / 2]` and
every `k : ℕ`. -/
public theorem lemma20_signed_counterexample :
    ∃ p : ℝ[X], p.natDegree ≤ 1 ∧ p.coeff 1 = 1 ∧
      ∀ (k : ℕ) (ρ : Fin (k + 1) → ℝ),
        (∀ j, ρ j ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) →
        ∀ j, p.eval (ρ j) < p.coeff 1 / (2 * ((k : ℝ) + 1)) := by
  let p : ℝ[X] := Polynomial.C (-100 : ℝ) + Polynomial.X
  refine ⟨p, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
  · simp [p]
  · intro k ρ hρ j
    have hj := (hρ j).2
    have hcoeff : p.coeff 1 = 1 := by simp [p]
    have heval : p.eval (ρ j) = -100 + ρ j := by simp [p]
    have hrhs : 0 < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    rw [hcoeff, heval]
    linarith

/-- **Refutation of unsigned Lemma 21 (`paper.md:414`)**: `f(x) = signVal (x 0)` has degree `1`,
and at `x₀ = fun _ => false` (where its linear part `ℓ(x₀) = 1 > 0`), `f` attains its global
maximum `1`, so `f(z) - f(x₀) ≤ 0` everywhere and `noiseOp ρ f x₀ - f x₀ < 0` for all
`ρ ∈ [-1 / 2, 1 / 2]`. -/
public theorem lemma21_signed_counterexample :
    ∃ (f : (Fin 1 → Bool) → ℝ) (x₀ : Fin 1 → Bool),
      f ∈ lowDegree ℝ (Fin 1) 1 ∧
      fourierCoeff f {0} * chi ℝ {0} x₀ = 1 ∧
      (∀ z, f z - f x₀ ≤ 0) ∧
      (∀ ρ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), noiseOp ρ f x₀ - f x₀ < 0) := by
  let f : (Fin 1 → Bool) → ℝ := fun x => signVal (x 0)
  let x₀ : Fin 1 → Bool := fun _ => false
  refine ⟨f, x₀, ?_, ?_, ?_, ?_⟩
  · have hEq : f = chi ℝ {0} := funext fun x => by simp [f, chi_singleton]
    rw [hEq]
    exact chi_mem_lowDegree {0}
  · have hEq : f = chi ℝ {0} := funext fun x => by simp [f, chi_singleton]
    rw [hEq, fourierCoeff_chi]
    simp [x₀, chi_singleton, signVal_false]
  · intro z
    cases hz : z 0 <;> simp [f, x₀, hz, signVal_false, signVal_true]
  · intro ρ hρ
    have hEq : f = chi ℝ {0} := funext fun x => by simp [f, chi_singleton]
    rw [hEq, noiseOp_eq_sum]
    have hsum : ∑ S : Finset (Fin 1), ρ ^ #S * fourierCoeff (chi ℝ {0}) S * chi ℝ S x₀ = ρ := by
      rw [Finset.sum_eq_single {0}]
      · rw [fourierCoeff_chi]
        simp [x₀, chi_singleton, signVal_false]
      · intro S _ hS
        rw [fourierCoeff_chi]
        simp [hS.symm]
      · simp
    rw [hsum]
    have hx : chi ℝ {0} x₀ = 1 := by simp [x₀, chi_singleton, signVal_false]
    rw [hx]
    linarith [hρ.2]

/-- **Refutation of literal Theorem 28 with `θ = Var[f]² / (d^C C^k)` (`paper.md:679`)**:
for every `C ≥ 2` and `k, d ≥ 1`, there exist a finite coordinate type `Fin (m + 1)` and a
`[0, 1]`-valued degree-`1` polynomial `f` (`f ∈ lowDegree ℝ (Fin (m + 1)) d`) whose Fourier weight
outside `J = {j | Var[f]² / (d^C C^k) ≤ Inf_j[f]}` is positive (`μ := 1 / (32 m)`), yet its
Fourier weight above degree `k` vanishes identically (`0 < μ / (d^C C^k)`). -/
public theorem theorem28_var_threshold_counterexample (C k d : ℕ)
    (hC : 2 ≤ C) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∃ (m : ℕ) (f : (Fin (m + 1) → Bool) → ℝ) (μ : ℝ),
      f ∈ lowDegree ℝ (Fin (m + 1)) d ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < μ ∧
      let V : ℝ := 𝔼 x, (f x - 𝔼 z, f z) ^ 2
      let θVar : ℝ := V ^ 2 / ((d : ℝ) ^ C * (C : ℝ) ^ k)
      let J : Finset (Fin (m + 1)) := Finset.univ.filter fun j => θVar ≤ influence j f
      μ ≤ (∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2) ∧
      (∑ S with k < #S, fourierCoeff f S ^ 2) < μ / ((d : ℝ) ^ C * (C : ℝ) ^ k) := by
  set M : ℝ := (d : ℝ) ^ C * (C : ℝ) ^ k
  have hM_ge2 : (2 : ℝ) ≤ M := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ C := one_le_pow₀ (by exact_mod_cast hd)
    have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hC1 : (C : ℝ) ≤ (C : ℝ) ^ k := le_self_pow₀ (by linarith) (by omega)
    nlinarith
  set m : ℕ := Nat.ceil (16 * M) + 2
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hm_ge : 16 * M < (m : ℝ) := by
    have h1 : 16 * M ≤ (Nat.ceil (16 * M) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (Nat.ceil (16 * M) : ℝ) + 2 := by dsimp only [m]; push_cast; ring
    linarith
  let α : Fin (m + 1) → ℝ := Fin.cons (1 / 4 : ℝ) fun _ => 1 / (4 * (m : ℝ))
  let f : (Fin (m + 1) → Bool) → ℝ := fun x =>
    1 / 2 + ∑ i : Fin (m + 1), α i * signVal (x i)
  have hf_chi :
      f = (1 / 2 : ℝ) • chi ℝ ∅ + ∑ i : Fin (m + 1), α i • chi ℝ {i} := by
    funext x
    simp only [f, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, chi_empty, mul_one,
      chi_singleton]
  have hf_deg1 : f ∈ lowDegree ℝ (Fin (m + 1)) 1 := by
    rw [hf_chi]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (lowDegree_mono (by simp) (chi_mem_lowDegree ∅))) ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (chi_mem_lowDegree {i})
  have hf_deg : f ∈ lowDegree ℝ (Fin (m + 1)) d := lowDegree_mono hd hf_deg1
  have hf_rng (x : Fin (m + 1) → Bool) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    have hsum_abs : |∑ i : Fin (m + 1), α i * signVal (x i)| ≤ 1 / 2 := by
      calc |∑ i : Fin (m + 1), α i * signVal (x i)|
          ≤ ∑ i : Fin (m + 1), |α i * signVal (x i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (m + 1), |α i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hs : |signVal (x i)| = 1 := by cases x i <;> simp
            rw [abs_mul, hs, mul_one]
        _ = |α 0| + ∑ i : Fin m, |α i.succ| := Fin.sum_univ_succ _
        _ = 1 / 4 + ∑ _i : Fin m, (1 / (4 * (m : ℝ))) := by
            simp only [α, Fin.cons_zero, Fin.cons_succ]
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ = 1 / 4 + (m : ℝ) * (1 / (4 * (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 / 2 := by field_simp [hmR_pos.ne']; ring
    rw [abs_le] at hsum_abs
    exact ⟨by dsimp only [f]; linarith [hsum_abs.1], by dsimp only [f]; linarith [hsum_abs.2]⟩
  have hf_coeff (S : Finset (Fin (m + 1))) :
      fourierCoeff f S =
        if S = ∅ then 1 / 2 else if h : ∃ i, S = {i} then α h.choose else 0 := by
    let g_fn : (Fin (m + 1) → Bool) → ℝ := fun x =>
      (1 / 2 : ℝ) * chi ℝ ∅ x + ∑ i : Fin (m + 1), α i * chi ℝ {i} x
    have hfg : f = g_fn := by
      funext x; simp [f, g_fn, chi_empty, chi_singleton]
    have hadd : fourierCoeff f S =
        fourierCoeff (fun x => (1 / 2 : ℝ) * chi ℝ ∅ x) S +
          fourierCoeff (fun x => ∑ i : Fin (m + 1), α i * chi ℝ {i} x) S := by
      rw [hfg]
      exact fourierCoeff_add _ _ S
    rw [hadd, fourierCoeff_const_mul, fourierCoeff_chi]
    have hsum_eq :
        fourierCoeff (fun x => ∑ i : Fin (m + 1), α i * chi ℝ {i} x) S =
          ∑ i : Fin (m + 1), α i * (if {i} = S then 1 else 0) := by
      simp only [fourierCoeff, Finset.sum_mul, Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm :
          (𝔼 x : Fin (m + 1) → Bool, α i * chi ℝ {i} x * chi ℝ S x) =
            α i * fourierCoeff (chi ℝ {i}) S := by
        simp only [fourierCoeff, mul_assoc, ← Finset.mul_expect]
      rw [hterm, fourierCoeff_chi]
    rw [hsum_eq]
    by_cases hS0 : S = ∅
    · subst hS0
      simp only [↓reduceIte, mul_one]
      have h0 : ∑ i : Fin (m + 1), α i * (if ({i} : Finset (Fin (m + 1))) = ∅ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp
      rw [h0]
      simp
    · have h0S : (∅ : Finset (Fin (m + 1))) ≠ S := Ne.symm hS0
      simp only [hS0, h0S, ↓reduceIte, mul_zero, zero_add]
      by_cases hSing : ∃ i : Fin (m + 1), S = {i}
      · simp only [hSing, ↓reduceDIte]
        have hi0 := hSing.choose_spec
        rw [Finset.sum_eq_single hSing.choose]
        · rw [← hi0]; simp
        · intro j _ hj
          have hne : ({j} : Finset (Fin (m + 1))) ≠ S := fun heq =>
            hj (Finset.singleton_injective (heq.trans hi0))
          have h0' : (if ({j} : Finset (Fin (m + 1))) = S then (1 : ℝ) else 0) = 0 := by
            simp [hne]
          rw [h0', mul_zero]
        · simp
      · simp only [hSing, ↓reduceDIte]
        exact Finset.sum_eq_zero fun i _ => by
          have hne : ({i} : Finset (Fin (m + 1))) ≠ S := fun heq => hSing ⟨i, heq.symm⟩
          simp [hne]
  have hf_sing (i : Fin (m + 1)) : fourierCoeff f {i} = α i := by
    rw [hf_coeff {i}]
    have hne : ({i} : Finset (Fin (m + 1))) ≠ ∅ := Finset.singleton_ne_empty i
    have hex : ∃ j, ({i} : Finset (Fin (m + 1))) = {j} := ⟨i, rfl⟩
    simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
    congr 1
    exact (Finset.singleton_injective hex.choose_spec).symm
  have hinf_eq (i : Fin (m + 1)) : influence i f = α i ^ 2 := by
    rw [influence_eq_sum_fourierCoeff_sq, Finset.sum_eq_single {i}]
    · rw [hf_sing i]
    · intro S hS hSi
      have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
      have hne0 : S ≠ ∅ := Finset.ne_empty_of_mem hiS
      have hnotS : ¬ ∃ j, S = {j} := by
        rintro ⟨j, rfl⟩
        exact hSi (by simp [Finset.mem_singleton.1 hiS])
      rw [hf_coeff S]
      simp [hne0, hnotS]
    · intro hi
      exfalso
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩)
  have hsum_single : ∑ i : Fin (m + 1), α i ^ 2 = 1 / 16 + 1 / (16 * (m : ℝ)) := by
    rw [Fin.sum_univ_succ]
    simp only [α, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmR_pos.ne']
    ring
  have hV_eq : 𝔼 x, (f x - 𝔼 z, f z) ^ 2 = 1 / 16 + 1 / (16 * (m : ℝ)) := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    have hsub : (Finset.univ.image fun i : Fin (m + 1) => ({i} : Finset (Fin (m + 1)))) ⊆
        Finset.univ.filter fun S => S ≠ ∅ := by
      intro S hS
      rcases Finset.mem_image.1 hS with ⟨i, _, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_ne_empty i⟩
    have hsum_eq :
        (∑ S with S ≠ ∅, fourierCoeff f S ^ 2) =
          ∑ S ∈ Finset.univ.image (fun i : Fin (m + 1) => ({i} : Finset (Fin (m + 1)))),
            fourierCoeff f S ^ 2 := by
      refine (Finset.sum_subset hsub fun S hS hSn => ?_).symm
      have hS0 : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      have hnot : ¬∃ i, S = {i} := by
        rintro ⟨i, rfl⟩
        exact hSn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      rw [hf_coeff S]
      simp [hS0, hnot]
    rw [hsum_eq, Finset.sum_image fun i _ j _ hij => Finset.singleton_injective hij]
    simp_rw [hf_sing]
    exact hsum_single
  set μ : ℝ := 1 / (32 * (m : ℝ))
  refine ⟨m, f, μ, hf_deg, hf_rng, by positivity, ?_⟩
  intro V θVar J
  have hV_ge : (1 / 16 : ℝ) ≤ V := by
    have : 0 ≤ 1 / (16 * (m : ℝ)) := by positivity
    dsimp only [V]; rw [hV_eq]; linarith
  have hV_le : V ≤ 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have : 1 / (16 * (m : ℝ)) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    dsimp only [V]; rw [hV_eq]; linarith
  have hJ_eq : J = {0} := by
    ext i
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hi0
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hi0
      subst hj
      have hinf_j : influence j.succ f = (1 / (4 * (m : ℝ))) ^ 2 := by
        rw [hinf_eq]; simp [α]
      have hm2_gt : 16 * M < (m : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        nlinarith
      have hlt : influence j.succ f < θVar := by
        dsimp only [θVar]
        rw [hinf_j]
        calc (1 / (4 * (m : ℝ))) ^ 2 = 1 / (16 * (m : ℝ) ^ 2) := by ring
          _ < 1 / (16 * (16 * M)) := by gcongr
          _ = (1 / 16 : ℝ) ^ 2 / M := by ring
          _ ≤ V ^ 2 / M := by gcongr
      linarith
    · rintro rfl
      rw [hinf_eq]
      simp only [α, Fin.cons_zero]
      have hle : θVar ≤ 1 / 32 := by
        dsimp only [θVar]
        calc V ^ 2 / M ≤ (1 / 4 : ℝ) ^ 2 / 2 := by gcongr
          _ = 1 / 32 := by norm_num
      linarith
  refine ⟨?_, ?_⟩
  · have hsub :
        Finset.univ.image (fun j : Fin m => ({j.succ} : Finset (Fin (m + 1)))) ⊆
          Finset.univ.filter fun S => ¬S ⊆ J := by
      intro S hS
      rcases Finset.mem_image.1 hS with ⟨j, _, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hJ_eq]
      simp [Fin.succ_ne_zero j]
    have hnonneg :
        ∑ j : Fin m, fourierCoeff f {j.succ} ^ 2 ≤
          ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 := by
      calc ∑ j : Fin m, fourierCoeff f {j.succ} ^ 2
          = ∑ S ∈ Finset.univ.image (fun j : Fin m => ({j.succ} : Finset (Fin (m + 1)))),
              fourierCoeff f S ^ 2 := by
            rw [Finset.sum_image fun a _ b _ hab =>
              Fin.succ_injective _ (Finset.singleton_injective hab)]
        _ ≤ ∑ S with ¬S ⊆ J, fourierCoeff f S ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hsum_succ : ∑ j : Fin m, fourierCoeff f {j.succ} ^ 2 = 1 / (16 * (m : ℝ)) := by
      simp_rw [hf_sing]
      simp only [α, Fin.cons_succ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hmR_pos.ne']
      ring
    have hdouble : 1 / (16 * (m : ℝ)) = 2 * (1 / (32 * (m : ℝ))) := by ring
    have hpos32 : (0 : ℝ) < 1 / (32 * (m : ℝ)) := by positivity
    have hμ_le : μ ≤ 1 / (16 * (m : ℝ)) := by
      dsimp only [μ]; linarith
    linarith
  · have htail0 : ∑ S with k < #S, fourierCoeff f S ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSk : 1 < #S := lt_of_le_of_lt hk (Finset.mem_filter.1 hS).2
      have hne0 : S ≠ ∅ := (Finset.card_pos.1 (by omega : 0 < #S)).ne_empty
      have hnot : ¬∃ i, S = {i} := by
        rintro ⟨i, rfl⟩
        simp at hSk
      rw [hf_coeff S]
      simp [hne0, hnot]
    rw [htail0]
    exact div_pos (by positivity) (by linarith)

/-- **Intended-domain non-vacuity witness**: the parity indicator
`g(x) = (1 + x₀ x₁) / 2` on `Fin 2 → Bool` has degree at most `4` (`d ≥ 2`), maps into `[0, 1]`,
and satisfies `1 / 4 ≤ Var[g]` (`= 1 / 4`), witnesses all hypotheses of
`theorem29_random_restriction_junta`, `theorem30_random_restriction_influence`, and
`corollary_one_eps_sensitive_fraction`. -/
public theorem parity_nonvacuity_witness :
    let g : (Fin 2 → Bool) → ℝ := fun x => (1 + signVal (x 0) * signVal (x 1)) / 2
    g ∈ lowDegree ℝ (Fin 2) 4 ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      (1 : ℝ) / 4 ≤ 𝔼 x, (g x - 𝔼 z, g z) ^ 2 := by
  intro g
  have hg_chi : g = (1 / 2 : ℝ) • chi ℝ ∅ + (1 / 2 : ℝ) • chi ℝ ({0, 1} : Finset (Fin 2)) := by
    funext x
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, chi_empty, mul_one]
    have h01 : ({0, 1} : Finset (Fin 2)) = insert 0 {1} := rfl
    have hne : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hc : chi ℝ ({0, 1} : Finset (Fin 2)) x = signVal (x 0) * signVal (x 1) := by
      rw [h01, chi_eq_prod_signVal, Finset.prod_insert hne, Finset.prod_singleton]
    rw [hc]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hg_chi]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (lowDegree_mono (by simp) (chi_mem_lowDegree ∅))) ?_
    exact Submodule.smul_mem _ _ (lowDegree_mono (by decide : #({0, 1} : Finset (Fin 2)) ≤ 4)
      (chi_mem_lowDegree {0, 1}))
  · intro x
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [g, h0, h1, signVal_false, signVal_true]
  · have hvar : 𝔼 x, (g x - 𝔼 z, g z) ^ 2 = 1 / 4 := by
      have hg_fn : g = fun x => (1 / 2 : ℝ) * chi ℝ ∅ x +
          (1 / 2 : ℝ) * chi ℝ ({0, 1} : Finset (Fin 2)) x := by
        funext x; simp [hg_chi]
      have hf_coeff (S : Finset (Fin 2)) :
          fourierCoeff g S =
            (1 / 2 : ℝ) * (if ∅ = S then 1 else 0) +
              (1 / 2 : ℝ) * (if ({0, 1} : Finset (Fin 2)) = S then 1 else 0) := by
        rw [hg_fn, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul,
          fourierCoeff_chi, fourierCoeff_chi]
      rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
      simp_rw [hf_coeff]
      rw [Finset.sum_eq_single ({0, 1} : Finset (Fin 2))]
      · have hne0 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
        simp [hne0]; norm_num
      · intro S hS hne
        have hS0 : S ≠ ∅ := (Finset.mem_filter.1 hS).2
        simp [hS0.symm, hne.symm]
      · simp
    rw [hvar]

/-- **Refutation of unprefactored Lemma 14 (`paper.md:263`)**: for every `K > 0`, there exist a
Rademacher linear form `L(x) = ∑ i, a_i x_i` on `Fin 2 → Bool` and `t ∈ (0, 1)` (the small-`t`
regime used in the proof of Theorem 26 at `paper.md:604`) satisfying `|a_i| ≤ σ / (K t)` for all
`i`, yet `Pr[L(x) ≥ t σ] ≤ 1 / 4 < exp (-K t²)`. -/
public theorem lemma14_rademacher_counterexample (K : ℝ) (hK : 0 < K) :
    ∃ (a : Fin 2 → ℝ) (t : ℝ), 0 < t ∧ t < 1 ∧
      (∀ i, |a i| ≤ √(∑ j, a j ^ 2) / (K * t)) ∧
      (dens {x : Fin 2 → Bool | t * √(∑ j, a j ^ 2) ≤ ∑ i, a i * signVal (x i)} : ℝ) <
        Real.exp (-K * t ^ 2) := by
  let a : Fin 2 → ℝ := fun _ => 1
  let t : ℝ := 1 / (4 * (K + 1))
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by positivity)]
    linarith
  have hsum_sq : ∑ j : Fin 2, a j ^ 2 = 2 := by
    simp [a]
  have hsqrt_ge : (1 : ℝ) ≤ √(∑ j : Fin 2, a j ^ 2) := by
    rw [hsum_sq]
    exact Real.one_le_sqrt.2 (by norm_num)
  have hsqrt_pos : 0 < √(∑ j : Fin 2, a j ^ 2) := lt_of_lt_of_le zero_lt_one hsqrt_ge
  refine ⟨a, t, ht_pos, ht_lt, ?_, ?_⟩
  · intro i
    have hKt : K * t ≤ 1 := by
      dsimp only [t]
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have ha_eq : |a i| = 1 := by simp [a]
    rw [ha_eq]
    calc (1 : ℝ) ≤ √(∑ j : Fin 2, a j ^ 2) := hsqrt_ge
      _ ≤ √(∑ j : Fin 2, a j ^ 2) / (K * t) :=
          (le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right hsqrt_pos.le hKt)
  · have hsub :
        ({x : Fin 2 → Bool | t * √(∑ j : Fin 2, a j ^ 2) ≤ ∑ i, a i * signVal (x i)} :
          Finset (Fin 2 → Bool)) ⊆ ({fun _ => false} : Finset (Fin 2 → Bool)) := by
      intro x hx
      have hx' : t * √(∑ j : Fin 2, a j ^ 2) ≤ ∑ i : Fin 2, a i * signVal (x i) :=
        (Finset.mem_filter.1 hx).2
      have hpos : 0 < ∑ i : Fin 2, a i * signVal (x i) :=
        lt_of_lt_of_le (mul_pos ht_pos hsqrt_pos) hx'
      rw [Fin.sum_univ_two] at hpos
      simp only [a, one_mul] at hpos
      have hx0 : x 0 = false := by
        cases h0 : x 0 with
        | false => rfl
        | true =>
            exfalso
            have h1 : signVal (x 1) ≤ 1 := by cases x 1 <;> simp [signVal_false, signVal_true]
            rw [h0, signVal_true] at hpos
            linarith
      have hx1 : x 1 = false := by
        cases h1 : x 1 with
        | false => rfl
        | true =>
            exfalso
            have h0 : signVal (x 0) ≤ 1 := by cases x 0 <;> simp [signVal_false, signVal_true]
            rw [h1, signVal_true] at hpos
            linarith
      rw [Finset.mem_singleton]
      funext i
      fin_cases i <;> simp [hx0, hx1]
    have hdens_le :
        (dens {x : Fin 2 → Bool | t * √(∑ j : Fin 2, a j ^ 2) ≤ ∑ i, a i * signVal (x i)} : ℝ) ≤
          1 / 4 := by
      calc (dens {x : Fin 2 → Bool |
              t * √(∑ j : Fin 2, a j ^ 2) ≤ ∑ i, a i * signVal (x i)} : ℝ)
          ≤ (dens ({fun _ => false} : Finset (Fin 2 → Bool)) : ℝ) :=
              NNRat.cast_le.2 (dens_le_dens hsub)
        _ = 1 / 4 := by
              rw [dens, NNRat.cast_div, NNRat.cast_natCast, Finset.card_singleton,
                Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
              norm_num
    have hKt2 : K * t ^ 2 ≤ 1 / 16 := by
      dsimp only [t]
      have hK1 : K ≤ K + 1 := by linarith
      have h1K : (1 : ℝ) ≤ K + 1 := by linarith
      calc K * (1 / (4 * (K + 1))) ^ 2
          ≤ (K + 1) * (1 / (4 * (K + 1))) ^ 2 := by gcongr
        _ = 1 / (16 * (K + 1)) := by field_simp; ring
        _ ≤ 1 / 16 := by gcongr; linarith
    have hexp_ge : (15 / 16 : ℝ) ≤ Real.exp (-K * t ^ 2) := by
      have h1 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
      exact h1.trans (Real.exp_le_exp.2 (by linarith))
    calc (dens {x : Fin 2 → Bool |
            t * √(∑ j : Fin 2, a j ^ 2) ≤ ∑ i, a i * signVal (x i)} : ℝ)
        ≤ 1 / 4 := hdens_le
      _ < 15 / 16 := by norm_num
      _ ≤ Real.exp (-K * t ^ 2) := hexp_ge

/-- **Refutation of Lemma 15's literal `exp (-C log(d) / 8)` bound (`paper.md:273`)**:
for every `C ≥ 200000`, at degree `d = 4` the parity function `f = χ_{Fin 4}` satisfies
`Var[f] = 1` and survival probability `p = log 4 / (4 C) ∈ [0, 1]`, yet its expected random
restriction Fourier tail above level `log 4` strictly exceeds `exp (-C log(4) / 8) Var[f]`. -/
public theorem lemma15_exp_tail_counterexample (C : ℝ) (hC : 200000 ≤ C) :
    (let d : ℕ := 4
    let p : ℝ := Real.log d / (C * d)
    let f : (Fin 4 → Bool) → ℝ := chi ℝ Finset.univ
    2 ≤ d ∧ f ∈ lowDegree ℝ (Fin 4) d ∧ 0 ≤ p ∧ p ≤ 1 ∧
      0 < 𝔼 x, (f x - 𝔼 z, f z) ^ 2 ∧
      Real.exp (-C * Real.log d / 8) * 𝔼 x, (f x - 𝔼 z, f z) ^ 2 <
        bernoulliAverage p fun s => 𝔼 y,
          ∑ T with Real.log d < (#T : ℝ),
            fourierCoeff (restrictFun f (liveSet s) y) T ^ 2) := by
  intro d p f
  have hC_pos : 0 < C := by linarith
  have hlog4_gt1 : (1 : ℝ) < Real.log (d : ℝ) := by
    have h4 : Real.exp 1 < (d : ℝ) := by
      have := Real.exp_one_lt_d9
      norm_num [d] at this ⊢
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num [d])).2 h4
  have hlog4_lt2 : Real.log (d : ℝ) < 2 := by
    have h4 : (d : ℝ) < Real.exp 2 := by
      have hexp1 : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have hsq : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      simpa [d, ← Real.exp_nat_mul] using hsq
    exact (Real.log_lt_iff_lt_exp (by norm_num [d])).2 h4
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    have : 0 ≤ Real.log (d : ℝ) := by linarith
    positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by norm_num [d]; positivity) (by norm_num)]
    have hlog4_lt2' : Real.log 4 < 2 := by simpa [d] using hlog4_lt2
    norm_num [d]
    linarith
  have hp1 : p ≤ 1 := hp_le_half.trans (by norm_num)
  have hf_deg : f ∈ lowDegree ℝ (Fin 4) d := by
    simpa [d, f] using (chi_mem_lowDegree (F := ℝ) (Finset.univ : Finset (Fin 4)))
  have hvar_eq : 𝔼 x, (f x - 𝔼 z, f z) ^ 2 = 1 := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, Finset.sum_filter]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 4))]
    · have hne : (Finset.univ : Finset (Fin 4)) ≠ ∅ := by decide
      simp [f, fourierCoeff_chi, hne]
    · intro S _ hSne
      simp [f, fourierCoeff_chi, hSne.symm]
    · simp
  refine ⟨by decide, hf_deg, hp0, hp1, by rw [hvar_eq]; norm_num, ?_⟩
  rw [hvar_eq, mul_one]
  have hfilt_eq :
      (fun s : Fin 4 → Bool => 𝔼 y, ∑ T with Real.log (d : ℝ) < (#T : ℝ),
          fourierCoeff (restrictFun f (liveSet s) y) T ^ 2) =
        fun s : Fin 4 → Bool => if 2 ≤ #(liveSet s) then (1 : ℝ) else 0 := by
    funext s
    have hfilt :
        (Finset.univ.filter fun T : Finset (Fin 4) => Real.log (d : ℝ) < (#T : ℝ)) =
          Finset.univ.filter fun T : Finset (Fin 4) => 2 ≤ #T := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hT
        by_contra hlt
        have hle1 : #T ≤ 1 := by omega
        have hle1R : (#T : ℝ) ≤ 1 := by exact_mod_cast hle1
        linarith
      · intro hT
        have h2R : (2 : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hT
        linarith
    rw [hfilt, expect_sum_fourierCoeff_restrictFun_sq, Finset.sum_filter]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 4))]
    · simp [f, fourierCoeff_chi]
    · intro U _ hUne
      simp [f, fourierCoeff_chi, hUne.symm]
    · simp
  rw [hfilt_eq]
  let s₀ : Fin 4 → Bool := fun i => decide (i.val < 2)
  have hs₀_card : 2 ≤ #(liveSet s₀) := by
    have hcard : #(liveSet s₀) = 2 := by decide
    omega
  have hw_nn (s : Fin 4 → Bool) : 0 ≤ bernoulliWeight p s :=
    Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
  have hterm_le :
      bernoulliWeight p s₀ * (if 2 ≤ #(liveSet s₀) then (1 : ℝ) else 0) ≤
        bernoulliAverage p (fun s : Fin 4 → Bool => if 2 ≤ #(liveSet s) then (1 : ℝ) else 0) := by
    change bernoulliWeight p s₀ * (if 2 ≤ #(liveSet s₀) then (1 : ℝ) else 0) ≤
      ∑ s : Fin 4 → Bool, bernoulliWeight p s * (if 2 ≤ #(liveSet s) then (1 : ℝ) else 0)
    refine Finset.single_le_sum
      (f := fun s : Fin 4 → Bool => bernoulliWeight p s * (if 2 ≤ #(liveSet s) then (1 : ℝ) else 0))
      (fun s _ => mul_nonneg (hw_nn s) (by split_ifs <;> norm_num)) (Finset.mem_univ s₀)
  have hs₀_wt : bernoulliWeight p s₀ = p ^ 2 * (1 - p) ^ 2 := by
    simp only [bernoulliWeight, s₀, Fin.prod_univ_four]
    norm_num
    ring
  have hp_ge : 1 / (4 * C) ≤ p := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by simpa [d] using hlog4_gt1.le
    dsimp only [p, d]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    nlinarith
  have h1mp_ge : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  have hrhs_ge : (1 : ℝ) / (64 * C ^ 2) ≤
      bernoulliAverage p (fun s : Fin 4 → Bool => if 2 ≤ #(liveSet s) then (1 : ℝ) else 0) := by
    have hs₀_val : (if 2 ≤ #(liveSet s₀) then (1 : ℝ) else 0) = 1 := by simp [hs₀_card]
    rw [hs₀_val, mul_one, hs₀_wt] at hterm_le
    calc (1 : ℝ) / (64 * C ^ 2)
        = (1 / (4 * C)) ^ 2 * (1 / 2) ^ 2 := by ring
      _ ≤ p ^ 2 * (1 - p) ^ 2 := by gcongr
      _ ≤ bernoulliAverage p (fun s : Fin 4 → Bool => if 2 ≤ #(liveSet s) then (1 : ℝ) else 0) :=
        hterm_le
  have hlhs_le : Real.exp (-C * Real.log (d : ℝ) / 8) < (1 : ℝ) / (64 * C ^ 2) := by
    have hpow_le : (C / 8) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (C / 8) :=
      Real.pow_div_factorial_le_exp (C / 8) (by positivity) 3
    have hexp_ge : (C ^ 3 / 3072 : ℝ) ≤ Real.exp (C / 8) := by
      have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
      rw [hfac] at hpow_le
      linarith [show (C / 8) ^ 3 / 6 = C ^ 3 / 3072 by ring]
    have hexp_inv : Real.exp (-C / 8) ≤ 3072 / C ^ 3 := by
      rw [show -C / 8 = -(C / 8) by ring, Real.exp_neg, ← one_div]
      calc 1 / Real.exp (C / 8) ≤ 1 / (C ^ 3 / 3072) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp_ge
        _ = 3072 / C ^ 3 := by ring
    have hmono : Real.exp (-C * Real.log (d : ℝ) / 8) ≤ Real.exp (-C / 8) := by
      refine Real.exp_le_exp.2 ?_
      have h1 : C ≤ C * Real.log (d : ℝ) := le_mul_of_one_le_right hC_pos.le hlog4_gt1.le
      rw [show -C * Real.log (d : ℝ) / 8 = -(C * Real.log (d : ℝ)) / 8 by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg h1) (by norm_num)
    have hlt_frac : (3072 : ℝ) / C ^ 3 < 1 / (64 * C ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hltC : 64 * 3072 < C := by linarith
      nlinarith [sq_pos_of_pos hC_pos]
    exact hmono.trans_lt (hexp_inv.trans_lt hlt_frac)
  exact hlhs_le.trans_le hrhs_ge

/-- **Refutation of unrestricted-coefficient phrasing in Lemma 21 (`paper.md:406`)**:
`f(x) = x₀ (1 - x₁)` has degree `2`, `S = {0}`, and `x₀ = fun _ => false` satisfies
`∑ i ∈ S, f̂({i}) x₀(i) = 1`, yet `f(z) - f(x₀) = 0` for every `z` agreeing with `x₀` outside
`S`, showing the subset-restricted lemma requires `(f_S)̂({i})` rather than `f̂({i})`. -/
public theorem lemma21_restricted_coeff_counterexample :
    ∃ (f : (Fin 2 → Bool) → ℝ) (S : Finset (Fin 2)) (x₀ : Fin 2 → Bool),
      f ∈ lowDegree ℝ (Fin 2) 2 ∧
      ∑ i ∈ S, fourierCoeff f {i} * signVal (x₀ i) = 1 ∧
      ∀ z, f (S.piecewise z x₀) - f x₀ = 0 := by
  let f : (Fin 2 → Bool) → ℝ := fun x => signVal (x 0) * (1 - signVal (x 1))
  let S : Finset (Fin 2) := {0}
  let x₀ : Fin 2 → Bool := fun _ => false
  have hf_chi : f = chi ℝ {0} - chi ℝ ({0, 1} : Finset (Fin 2)) := by
    funext x
    have h01 : ({0, 1} : Finset (Fin 2)) = insert 0 {1} := rfl
    have hne : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    have hc : chi ℝ ({0, 1} : Finset (Fin 2)) x = signVal (x 0) * signVal (x 1) := by
      rw [h01, chi_eq_prod_signVal, Finset.prod_insert hne, Finset.prod_singleton]
    simp only [f, Pi.sub_apply, chi_singleton, hc]
    ring
  have hf_fn : f = fun x => chi ℝ {0} x - chi ℝ ({0, 1} : Finset (Fin 2)) x := hf_chi
  refine ⟨f, S, x₀, ?_, ?_, ?_⟩
  · rw [hf_chi]
    refine Submodule.sub_mem _
      (lowDegree_mono (by decide : #({0} : Finset (Fin 2)) ≤ 2) (chi_mem_lowDegree {0}))
      (lowDegree_mono (by decide : #({0, 1} : Finset (Fin 2)) ≤ 2)
        (chi_mem_lowDegree ({0, 1} : Finset (Fin 2))))
  · rw [hf_fn, Finset.sum_singleton, fourierCoeff_sub, fourierCoeff_chi, fourierCoeff_chi]
    have hne : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    simp [hne, x₀, signVal_false]
  · intro z
    have h1 : (S.piecewise z x₀) 1 = false := by
      have h1S : (1 : Fin 2) ∉ S := by decide
      simp [Finset.piecewise, h1S, x₀]
    simp [f, h1, x₀, signVal_false]

end

end Papers.lipics_itcs_2025_17
