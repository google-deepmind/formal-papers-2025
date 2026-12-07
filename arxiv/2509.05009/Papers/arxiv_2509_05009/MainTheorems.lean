module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, "Computing the Elementary
   Symmetric Polynomials in Positive Characteristics", arXiv:2509.05009v3,
   https://arxiv.org/abs/2509.05009v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_05009.BorderLowerBound

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Main Section 3 Theorems and Non-Vacuity Witnesses

Assembly of **Theorem 1.2** (`thm:esm_rep`) and **Theorem 1.3** (`thm:main`) of Ian Orzel,
*"Computing the Elementary Symmetric Polynomials in Positive Characteristics"*
(`arXiv:2509.05009v3`), both in quantitative form (`k * (p - 1) < n / (p + 1)`) and asymptotic
`k = o(n)` form, together with unconditional non-degenerate joint-hypothesis witnesses in
characteristics `2` and `3`.
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial

/-! ### Main Section 3 Theorems: Theorem 1.2 (`thm:esm_rep`) and Theorem 1.3 (`thm:main`) -/

section MainTheorems

/-- Algebra homomorphism specializing variables `i ≥ m` to `0`. -/
private noncomputable def restrictVars (K : Type*) [CommSemiring K] (n m : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval fun i : Fin n ↦ if h : i.val < m then X ⟨i.val, h⟩ else 0

private theorem restrictVars_isLinearForm {K : Type*} [CommSemiring K] {n m : ℕ}
    {g : MvPolynomial (Fin n) K} (hg : IsLinearForm g) :
    IsLinearForm (restrictVars K n m g) := by
  rw [hg.eq_sum_X, map_sum]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [map_mul, restrictVars, aeval_C, aeval_X]
  split_ifs with h
  · simpa using
      (isHomogeneous_C (Fin m) (g.coeff (Finsupp.single i 1))).mul (isHomogeneous_X K _)
  · simp [isHomogeneous_zero]

private theorem restrictVars_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n m : ℕ}
    (φ : R →+* S) (g : MvPolynomial (Fin n) R) :
    restrictVars S n m (MvPolynomial.map φ g) =
      MvPolynomial.map φ (restrictVars R n m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [restrictVars]
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [map_mul, map_mul, map_mul, map_X, map_mul, ih, restrictVars, restrictVars, aeval_X, aeval_X]
    split_ifs <;> simp

/-- Embedding `disjointBlocksPoly` into `n` variables when `ℓ * d ≤ n` cannot be
border-approximated by `Σ^[k] Sym_d` if the `ℓ * d`-variable polynomial cannot. -/
private theorem not_inBorderSumSym_of_restrict {F : Type*} [Field F] {n m k d : ℕ}
    (hmn : m ≤ n) {f_small : MvPolynomial (Fin m) F}
    (hnot : ¬ InBorderSumSym k d f_small) :
    ¬ InBorderSumSym k d (MvPolynomial.rename (Fin.castLE hmn) f_small) := by
  rintro ⟨P, ⟨c, sz, L, hL, hP⟩, N, Q, hB⟩
  have hproj_rename : restrictVars F n m (MvPolynomial.rename (Fin.castLE hmn) f_small) =
      f_small := by
    rw [restrictVars, aeval_rename]
    have hfun :
        ((fun i : Fin n ↦
          if h : i.val < m then (X ⟨i.val, h⟩ : MvPolynomial (Fin m) F) else 0) ∘
          Fin.castLE hmn) = X := by
      funext i; simp [i.isLt]
    rw [hfun, aeval_X_left, AlgHom.id_apply]
  apply hnot
  refine ⟨restrictVars (RatFunc F) n m P,
    ⟨c, sz, fun i j ↦ restrictVars (RatFunc F) n m (L i j),
      fun i j ↦ restrictVars_isLinearForm (hL i j), ?_⟩,
    N, restrictVars (Polynomial F) n m Q, ?_⟩
  · rw [← hP, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, restrictVars, aeval_C]
    congr 1
    simp only [esymm, map_sum, map_prod, aeval_X]
  · have h1 := congrArg (restrictVars (RatFunc F) n m) hB
    rw [map_add, map_mul, map_mul, restrictVars_map, restrictVars_map, hproj_rename] at h1
    simpa [restrictVars] using h1

/-- **Theorem 1.2 (quantitative form)** (`thm:esm_rep`, `main.tex`, L179–186):
if `char F = p ≠ 0`, then for every `n : ℕ` there exists a homogeneous polynomial
`f ∈ F[x₁,…,xₙ]` of degree `p + 1` that does not lie in `overline{Σ^[k] Sym}_{p+1}` (nor in
`Σ^[k] Sym_{p+1}`) for any `k` satisfying `k * (p - 1) < n / (p + 1)`. -/
theorem esm_rep_lower_bound {F : Type*} [Field F] (hchar : ringChar F ≠ 0) (n : ℕ) :
    let p := ringChar F
    ∃ f : MvPolynomial (Fin n) F, f.IsHomogeneous (p + 1) ∧
      ∀ k : ℕ, k * (p - 1) < n / (p + 1) →
        ¬ InBorderSumSym k (p + 1) f ∧ ¬ InSumSym k (p + 1) f := by
  intro p
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hchar
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP F p := ⟨ringChar.spec F⟩
  let ℓ := n / (p + 1)
  have hle : ℓ * (p + 1) ≤ n := Nat.div_mul_le_self n (p + 1)
  let f_small : MvPolynomial (Fin (ℓ * (p + 1))) F := disjointBlocksPoly F le_rfl
  let f : MvPolynomial (Fin n) F := MvPolynomial.rename (Fin.castLE hle) f_small
  have hf_hom : f.IsHomogeneous (p + 1) := by
    dsimp [f, f_small]
    rw [disjointBlocksPoly_eq_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    rw [map_prod]
    have hprod :
        (∏ j ∈ blockFinset le_rfl i,
          (MvPolynomial.rename (Fin.castLE hle)) (X j : MvPolynomial (Fin (ℓ * (p + 1))) F)
        ).IsHomogeneous (∑ _j ∈ blockFinset le_rfl i, 1) :=
      MvPolynomial.IsHomogeneous.prod (s := blockFinset le_rfl i)
        (φ := fun j ↦ MvPolynomial.rename (Fin.castLE hle) (X j)) (n := fun _ ↦ 1)
        (fun j _ ↦ by rw [rename_X]; exact isHomogeneous_X F _)
    simpa [card_blockFinset] using hprod
  refine ⟨f, hf_hom, fun k hk ↦ ?_⟩
  have hnot := (pos_char_not_in_border_sum_sym (F := F) (p := p) (ℓ := ℓ) (k := k) hk).1
  have hb := not_inBorderSumSym_of_restrict hle hnot
  exact ⟨hb, fun hs ↦ hb hs.toBorder⟩

/-- **Theorem 1.2 (asymptotic `k = o(n)` form)** (`thm:esm_rep`, `main.tex`, L179–186):
if `char F ≠ 0` and `k(n) = o(n)`, then for all sufficiently large `n` there is a homogeneous
polynomial `f ∈ F[x₁,…,xₙ]` of degree `d = char F + 1` not in `overline{Σ^[k(n)] Sym}_d`
(nor in `Σ^[k(n)] Sym_d`). -/
theorem esm_rep_not_littleO {F : Type*} [Field F] (hchar : ringChar F ≠ 0)
    (k : ℕ → ℕ)
    (hk : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ (k n : ℝ)) (fun n : ℕ ↦ (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (d : ℕ) (f : MvPolynomial (Fin n) F), f.IsHomogeneous d ∧
        ¬ InBorderSumSym (k n) d f ∧ ¬ InSumSym (k n) d f := by
  let p := ringChar F
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hchar
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 0 < p - 1 := by omega
    exact_mod_cast this
  let c : ℝ := (1 : ℝ) / (2 * ((p + 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := by positivity
  have hev := hk.bound hc_pos
  filter_upwards [hev, Filter.eventually_ge_atTop (2 * (p + 1))] with n hkn hn_ge
  obtain ⟨f, hf_hom, hf_lb⟩ := esm_rep_lower_bound hchar n
  refine ⟨p + 1, f, hf_hom, hf_lb (k n) ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hkn
  have hprod_pos : (0 : ℝ) < 2 * ((p + 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) := by positivity
  have hmul : ((k n : ℝ) * (2 * ((p + 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ))) ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hkn hprod_pos.le
    dsimp [c] at h1
    have hsimp : (1 : ℝ) / (2 * ((p + 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) * (n : ℝ) *
        (2 * ((p + 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ)) = (n : ℝ) := by
      field_simp [hprod_pos.ne']
    linarith
  have hnat : k n * (2 * (p + 1) * (p - 1)) ≤ n := by exact_mod_cast hmul
  have hdiv : 2 * (k n * (p - 1)) ≤ n / (p + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * (k n * (p - 1)) * (p + 1) = k n * (2 * (p + 1) * (p - 1)) := by ring
      _ ≤ n := hnat
  have hdiv_pos : 0 < n / (p + 1) := Nat.div_pos (by omega) (by omega)
  change k n * (p - 1) < n / (p + 1)
  set t := k n * (p - 1)
  omega

/-- **Theorem 1.3 (quantitative form)** (`thm:main`, `main.tex`, L191–193):
if `char F = p ≠ 0`, then for every `n : ℕ` there exists a homogeneous polynomial
`f ∈ F[x₁,…,xₙ]` of degree `p + 1` that is not in `overline{Σ^[k] Π Σ}` for any `k` satisfying
`k * (p - 1) < n / (p + 1)`. -/
theorem border_depth_three_lower_bound {F : Type*} [Field F] (hchar : ringChar F ≠ 0) (n : ℕ) :
    let p := ringChar F
    ∃ f : MvPolynomial (Fin n) F, f.IsHomogeneous (p + 1) ∧
      ∀ k : ℕ, k * (p - 1) < n / (p + 1) → ¬ InBorderDepthThree k f := by
  intro p
  obtain ⟨f, hf_hom, hf_lb⟩ := esm_rep_lower_bound hchar n
  refine ⟨f, hf_hom, fun k hk hd3 ↦ ?_⟩
  exact (hf_lb k hk).1 (border_depth_three_to_border_sum_sym hf_hom hd3)

/-- **Theorem 1.3 (asymptotic `k = o(n)` form)** (`thm:main`, `main.tex`, L191–193):
if `char F ≠ 0` and `k(n) = o(n)`, then for all sufficiently large `n` there exists a polynomial
`f ∈ F[x₁,…,xₙ]` that is not in `overline{Σ^[k(n)] Π Σ}`. -/
theorem border_depth_three_not_littleO {F : Type*} [Field F] (hchar : ringChar F ≠ 0)
    (k : ℕ → ℕ)
    (hk : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ (k n : ℝ)) (fun n : ℕ ↦ (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ f : MvPolynomial (Fin n) F, ¬ InBorderDepthThree (k n) f := by
  filter_upwards [esm_rep_not_littleO hchar k hk] with n ⟨d, f, hf_hom, hnot, _⟩
  exact ⟨f, fun hd3 ↦ hnot (border_depth_three_to_border_sum_sym hf_hom hd3)⟩

end MainTheorems

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

section NonVacuity

/-- Unconditional non-degenerate witness for Theorem 1.2 and Theorem 1.3 in characteristic `3`
(`n = 12, d = 4, k = 1`). -/
theorem nonvacuity_witness_char_three :
    ∃ (F : Type) (_ : Field F),
      ringChar F = 3 ∧
      1 * (ringChar F - 1) < 12 / (ringChar F + 1) ∧
      ∃ f : MvPolynomial (Fin 12) F, f.IsHomogeneous 4 ∧
        ¬ InBorderDepthThree 1 f ∧ ¬ InBorderSumSym 1 4 f := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hne : ringChar (ZMod 3) ≠ 0 := by omega
  obtain ⟨f, hf_hom, hf_lb⟩ := esm_rep_lower_bound (F := ZMod 3) hne 12
  have hk : 1 * (ringChar (ZMod 3) - 1) < 12 / (ringChar (ZMod 3) + 1) := by rw [hchar]; omega
  refine ⟨ZMod 3, inferInstance, hchar, hk, f, by rwa [hchar] at hf_hom,
    fun hd3 ↦ (hf_lb 1 hk).1 (border_depth_three_to_border_sum_sym hf_hom hd3),
    by simpa [hchar] using (hf_lb 1 hk).1⟩

/-- Unconditional non-degenerate witness for Theorem 1.2 and Theorem 1.3 in characteristic `2`
(`n = 6, d = 3, k = 1`). -/
theorem nonvacuity_witness_char_two :
    ∃ (F : Type) (_ : Field F),
      ringChar F = 2 ∧
      1 * (ringChar F - 1) < 6 / (ringChar F + 1) ∧
      ∃ f : MvPolynomial (Fin 6) F, f.IsHomogeneous 3 ∧
        ¬ InBorderDepthThree 1 f ∧ ¬ InBorderSumSym 1 3 f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hne : ringChar (ZMod 2) ≠ 0 := by omega
  obtain ⟨f, hf_hom, hf_lb⟩ := esm_rep_lower_bound (F := ZMod 2) hne 6
  have hk : 1 * (ringChar (ZMod 2) - 1) < 6 / (ringChar (ZMod 2) + 1) := by rw [hchar]; omega
  refine ⟨ZMod 2, inferInstance, hchar, hk, f, by rwa [hchar] at hf_hom,
    fun hd3 ↦ (hf_lb 1 hk).1 (border_depth_three_to_border_sum_sym hf_hom hd3),
    by simpa [hchar] using (hf_lb 1 hk).1⟩

end NonVacuity

end Papers.arxiv_2509_05009
