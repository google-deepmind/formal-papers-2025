module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03826.Approximation
public import Papers.arxiv_2508_03826.Automata
public import Papers.arxiv_2508_03826.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Stochastic Regular Expressions and the Discounted Kleene Star

Formalization of Section 5.2 (`main.tex:587-624`) and Appendix B Lemma `thrm:app:sre`
(`main.tex:826-871`) of Smayan Agarwal, Shobhit Singh, and Aalok Thakkar, *Identity Testing for
Stochastic Languages* (`arXiv:2508.03826`). The converse direction of Theorem
`thm:sre-equivalence` (`Stoch_{ℝ⁺}^{rat}(Σ) ⊆ SRE`) is proved in
`Papers.arxiv_2508_03826.KleeneSchutzenberger`.

## Main definitions

- `Papers.arxiv_2508_03826.cauchyPlus`: formal Kleene plus `f⁺(w) = ∑_{k<|w|} f^{(k+1)}(w)`.
- `Papers.arxiv_2508_03826.discountedKleeneStarProb` and
  `Papers.arxiv_2508_03826.discountedKleeneStar`: the discounted Kleene star `r^*_α`
  (`def:discounted-kleene`, `main.tex:591-596`).
- `Papers.arxiv_2508_03826.SRE`: inductive syntax of stochastic regular expressions
  (`main.tex:605-611`).
- `Papers.arxiv_2508_03826.SRE.eval`: recursive stochastic-language semantics `⟦r⟧`
  (`main.tex:613-615`).

## Main results

- `Papers.arxiv_2508_03826.cauchyProd_assoc`,
  `Papers.arxiv_2508_03826.cauchyPlus_eq_add_cauchyProd`,
  and `Papers.arxiv_2508_03826.unique_cauchy_fixpoint`: Cauchy algebra on `A⁺`.
- `Papers.arxiv_2508_03826.discountedKleeneStar_isStochastic`: proof that `r^*_α ∈ Stoch(Σ)`
  for every `r ∈ Stoch(Σ)` and `α ∈ (0, 1)` (`thrm:app:sre`, `main.tex:826-871`).
- `Papers.arxiv_2508_03826.geometricDist_eq_discountedKleeneStar_dirac`:
  `P_w^α = (δ_w)^*_α` (`main.tex:600`).
- `Papers.arxiv_2508_03826.SRE.eval_isNonnegRational`: every SRE denotes a non-negative
  rational stochastic language (`thm:sre-equivalence`, `⇐` direction).
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal Matrix
open Filter Topology

public section

section CauchyAlgebra

variable {A : Type*}

/-- Non-empty prefix of `w` of length `t + 1` for a split position `t : Fin (w.length - 1)`. -/
def takeSplit (w : NonemptyWord A) (t : Fin (w.length - 1)) : NonemptyWord A :=
  ⟨w.toList.take (t.1 + 1), by
    intro h; have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    have := t.2; have : w.toList.length = w.length := rfl; omega⟩

/-- Non-empty suffix of `w` after index `t + 1` for a split position `t : Fin (w.length - 1)`. -/
def dropSplit (w : NonemptyWord A) (t : Fin (w.length - 1)) : NonemptyWord A :=
  ⟨w.toList.drop (t.1 + 1), by
    intro h; have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    have := t.2; have : w.toList.length = w.length := rfl; omega⟩

/-- Underlying list of `takeSplit w t`. -/
@[simp]
theorem takeSplit_toList (w : NonemptyWord A) (t : Fin (w.length - 1)) :
    (takeSplit w t).toList = w.toList.take (t.1 + 1) := by rfl

/-- Underlying list of `dropSplit w t`. -/
@[simp]
theorem dropSplit_toList (w : NonemptyWord A) (t : Fin (w.length - 1)) :
    (dropSplit w t).toList = w.toList.drop (t.1 + 1) := by rfl

/-- Length of `takeSplit w t`. -/
@[simp]
theorem takeSplit_length (w : NonemptyWord A) (t : Fin (w.length - 1)) :
    (takeSplit w t).length = t.1 + 1 := by
  have ht := t.2
  have hw : w.toList.length = w.length := rfl
  change (w.toList.take (t.1 + 1)).length = t.1 + 1
  rw [List.length_take]
  omega

/-- Length of `dropSplit w t`. -/
@[simp]
theorem dropSplit_length (w : NonemptyWord A) (t : Fin (w.length - 1)) :
    (dropSplit w t).length = w.length - (t.1 + 1) := by
  change (w.toList.drop (t.1 + 1)).length = w.length - (t.1 + 1)
  rw [List.length_drop]
  rfl

/-- `cauchyProd` written via `takeSplit` and `dropSplit`. -/
theorem cauchyProd_eq_takeSplit_dropSplit (f g : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd f g w = ∑ t : Fin (w.length - 1), f (takeSplit w t) * g (dropSplit w t) :=
  cauchyProd_eq_sum_fin f g w

/-- Left-linearity of `cauchyProd` with respect to pointwise addition. -/
theorem cauchyProd_add_left (f₁ f₂ g : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd (fun u ↦ f₁ u + f₂ u) g w = cauchyProd f₁ g w + cauchyProd f₂ g w := by
  simp only [cauchyProd_eq_takeSplit_dropSplit _ _ w, add_mul, Finset.sum_add_distrib]

/-- Right-linearity of `cauchyProd` with respect to pointwise addition. -/
theorem cauchyProd_add_right (f g₁ g₂ : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd f (fun u ↦ g₁ u + g₂ u) w = cauchyProd f g₁ w + cauchyProd f g₂ w := by
  simp only [cauchyProd_eq_takeSplit_dropSplit _ _ w, mul_add, Finset.sum_add_distrib]

/-- Left-scaling of `cauchyProd`. -/
theorem cauchyProd_smul_left (c : ℝ) (f g : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd (fun u ↦ c * f u) g w = c * cauchyProd f g w := by
  simp only [cauchyProd_eq_takeSplit_dropSplit _ _ w, mul_assoc, Finset.mul_sum]

/-- Right-scaling of `cauchyProd`. -/
theorem cauchyProd_smul_right (c : ℝ) (f g : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd f (fun u ↦ c * g u) w = c * cauchyProd f g w := by
  simp only [cauchyProd_eq_takeSplit_dropSplit _ _ w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Left-zero law for `cauchyProd`. -/
@[simp]
theorem cauchyProd_zero_left (g : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd (0 : FormalSeries A ℝ) g w = 0 := by
  simp [cauchyProd_eq_takeSplit_dropSplit _ g w]

/-- Right-zero law for `cauchyProd`. -/
@[simp]
theorem cauchyProd_zero_right (f : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd f (0 : FormalSeries A ℝ) w = 0 := by
  simp [cauchyProd_eq_takeSplit_dropSplit f _ w]

/-- Scaling law for iterated Cauchy powers. -/
theorem cauchyPowSucc_smul (c : ℝ) (f : FormalSeries A ℝ) :
    ∀ n w, cauchyPowSucc (fun u ↦ c * f u) n w = c ^ (n + 1) * cauchyPowSucc f n w
  | 0, w => by simp
  | n + 1, w => by
    simp only [cauchyPowSucc_succ]
    have h1 : cauchyPowSucc (fun u ↦ c * f u) n =
        fun u ↦ c ^ (n + 1) * cauchyPowSucc f n u := funext (cauchyPowSucc_smul c f n)
    rw [h1, cauchyProd_smul_left, cauchyProd_smul_right, pow_succ']
    ring

/-- Associativity of the Cauchy product `cauchyProd` on `FormalSeries A ℝ`. -/
theorem cauchyProd_assoc (f g h : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyProd (cauchyProd f g) h w = cauchyProd f (cauchyProd g h) w := by
  rw [cauchyProd_eq_takeSplit_dropSplit, cauchyProd_eq_takeSplit_dropSplit]
  simp_rw [cauchyProd_eq_takeSplit_dropSplit, Finset.sum_mul, Finset.mul_sum]
  let I := Σ t₂ : Fin (w.length - 1), Fin ((takeSplit w t₂).length - 1)
  let J := Σ t₁ : Fin (w.length - 1), Fin ((dropSplit w t₁).length - 1)
  let e : I ≃ J :=
    { toFun := fun p ↦
        have hlen1 := takeSplit_length w p.1
        have h1 : p.2.1 < w.length - 1 := by have := p.2.2; have := p.1.2; omega
        have hlen2 : (dropSplit w ⟨p.2.1, h1⟩).length = w.length - (p.2.1 + 1) :=
          dropSplit_length w ⟨p.2.1, h1⟩
        have h2 : p.1.1 - (p.2.1 + 1) < (dropSplit w ⟨p.2.1, h1⟩).length - 1 := by
          have := p.2.2; have := p.1.2; omega
        ⟨⟨p.2.1, h1⟩, ⟨p.1.1 - (p.2.1 + 1), h2⟩⟩
      invFun := fun q ↦
        have hlen1 := dropSplit_length w q.1
        have h1 : q.1.1 + q.2.1 + 1 < w.length - 1 := by have := q.2.2; have := q.1.2; omega
        have hlen2 : (takeSplit w ⟨q.1.1 + q.2.1 + 1, h1⟩).length = q.1.1 + q.2.1 + 1 + 1 :=
          takeSplit_length w ⟨q.1.1 + q.2.1 + 1, h1⟩
        have h2 : q.1.1 < (takeSplit w ⟨q.1.1 + q.2.1 + 1, h1⟩).length - 1 := by omega
        ⟨⟨q.1.1 + q.2.1 + 1, h1⟩, ⟨q.1.1, h2⟩⟩
      left_inv := by
        rintro ⟨t₂, t₁⟩
        have hlen1 := takeSplit_length w t₂
        have ht₁ := t₁.2
        have hfst : (⟨t₁.1 + (t₂.1 - (t₁.1 + 1)) + 1, by
            have := t₂.2; omega⟩ : Fin (w.length - 1)) = t₂ := Fin.ext (by dsimp; omega)
        refine Sigma.ext hfst ?_
        refine (Fin.heq_ext_iff (by dsimp only; rw [hfst])).mpr ?_
        rfl
      right_inv := by
        rintro ⟨t₁, t₂⟩
        refine Sigma.ext (Fin.ext rfl) ?_
        refine (Fin.heq_ext_iff rfl).mpr ?_
        dsimp
        omega }
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  refine Fintype.sum_equiv e _ _ fun ⟨t₂, t₁⟩ ↦ ?_
  have hlen1 := takeSplit_length w t₂
  have ht₁ := t₁.2
  have ht₂ := t₂.2
  have h1 : takeSplit (takeSplit w t₂) t₁ = takeSplit w (e ⟨t₂, t₁⟩).1 := by
    apply NonemptyWord.ext
    simp only [takeSplit_toList]
    rw [List.take_take, Nat.min_eq_left (by omega)]
    rfl
  have h2 : dropSplit (takeSplit w t₂) t₁ =
      takeSplit (dropSplit w (e ⟨t₂, t₁⟩).1) (e ⟨t₂, t₁⟩).2 := by
    apply NonemptyWord.ext
    simp only [takeSplit_toList, dropSplit_toList]
    rw [List.drop_take]
    congr 1
    dsimp [e]
    omega
  have h3 : dropSplit w t₂ = dropSplit (dropSplit w (e ⟨t₂, t₁⟩).1) (e ⟨t₂, t₁⟩).2 := by
    apply NonemptyWord.ext
    simp only [dropSplit_toList]
    rw [List.drop_drop]
    congr 1
    dsimp [e]
    omega
  rw [h1, h2, h3, mul_assoc]

/-- Kleene plus series `f⁺(w) = ∑_{k=0}^{|w|-1} f^{(k+1)}(w)`. -/
def cauchyPlus (f : FormalSeries A ℝ) (w : NonemptyWord A) : ℝ :=
  ∑ k ∈ Finset.range w.length, cauchyPowSucc f k w

/-- Unfolding identity for `cauchyPlus`. -/
theorem cauchyPlus_eq (f : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyPlus f w = ∑ k ∈ Finset.range w.length, cauchyPowSucc f k w := by rfl

/-- Fixed-point equation `f⁺ = f + f · f⁺` on `A⁺`. -/
theorem cauchyPlus_eq_add_cauchyProd (f : FormalSeries A ℝ) (w : NonemptyWord A) :
    cauchyPlus f w = f w + cauchyProd f (cauchyPlus f) w := by
  rw [cauchyPlus_eq]
  have hlen : 1 ≤ w.length := w.one_le_length
  have hrange : w.length = (w.length - 1) + 1 := by omega
  conv_lhs => rw [hrange, Finset.sum_range_succ']
  simp only [cauchyPowSucc_zero, cauchyPowSucc_succ]
  rw [add_comm]
  congr 1
  simp_rw [cauchyProd_eq_takeSplit_dropSplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [cauchyPlus_eq]
  have hdv : (dropSplit w t).length ≤ w.length - 1 := by
    rw [dropSplit_length]; omega
  symm
  refine Finset.sum_subset (Finset.range_mono hdv) fun k hk hnot ↦ ?_
  have hge : (dropSplit w t).length ≤ k := by
    simp only [Finset.mem_range] at hnot; omega
  exact cauchyPowSucc_eq_zero_of_length_lt f k (dropSplit w t) (by omega)

/-- Uniqueness of solutions to `G = B + A · G` over `A⁺` (by strong induction on word length). -/
theorem unique_cauchy_fixpoint (A_ser B_ser G₁ G₂ : FormalSeries A ℝ)
    (h₁ : ∀ w, G₁ w = B_ser w + cauchyProd A_ser G₁ w)
    (h₂ : ∀ w, G₂ w = B_ser w + cauchyProd A_ser G₂ w) :
    ∀ w, G₁ w = G₂ w := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    rw [h₁ w, h₂ w, cauchyProd_eq_takeSplit_dropSplit, cauchyProd_eq_takeSplit_dropSplit]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hlt : (dropSplit w t).length < n := by
      rw [dropSplit_length, ← hn]; omega
    rw [ih _ hlt (dropSplit w t) rfl]

end CauchyAlgebra

section DiscountedKleeneStar

variable {A : Type*}

/-- Raw probability mass function of the discounted Kleene star `r^*_α`
(`def:discounted-kleene`, `main.tex:591-596`), expressed as the equivalent finite sum over
`k ∈ {0, ..., |w| - 1}`. -/
def discountedKleeneStarProb (r : FormalSeries A ℝ) (α : ℝ) (w : NonemptyWord A) : ℝ :=
  ∑ k ∈ Finset.range w.length, α * (1 - α) ^ k * cauchyPowSucc r k w

/-- Equivalence between `discountedKleeneStarProb` and the infinite series in
`def:discounted-kleene` (`main.tex:594`). -/
theorem hasSum_discountedKleeneStarProb (r : FormalSeries A ℝ) (α : ℝ) (w : NonemptyWord A) :
    HasSum (fun k : ℕ ↦ α * (1 - α) ^ k * cauchyPowSucc r k w)
      (discountedKleeneStarProb r α w) := by
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range w.length) fun k hk ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk
  rw [cauchyPowSucc_eq_zero_of_length_lt r k w (by omega), mul_zero]

/-- **Lemma (`thrm:app:sre`, `main.tex:826-871`)**: if `r ∈ Stoch(Σ)` and `α ∈ (0, 1)`, then
`r^*_α ∈ Stoch(Σ)`. -/
theorem discountedKleeneStar_isStochastic (r : StochasticLanguage A) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    IsStochasticLanguage (discountedKleeneStarProb r α) := by
  rw [isStochasticLanguage_iff]
  have hterm_nn : ∀ (k : ℕ) (w : NonemptyWord A),
      0 ≤ α * (1 - α) ^ k * cauchyPowSucc r k w := fun k w ↦
    mul_nonneg (mul_nonneg h0.le (pow_nonneg (by linarith) _))
      (cauchyPowSucc_nonneg r.apply_nonneg k w)
  have hprob_nn : ∀ w, 0 ≤ discountedKleeneStarProb r α w := fun w ↦
    Finset.sum_nonneg fun k _ ↦ hterm_nn k w
  refine ⟨hprob_nn, ?_⟩
  have henn : ∑' w : NonemptyWord A, ENNReal.ofReal (discountedKleeneStarProb r α w) = 1 := by
    have hinner : ∀ w : NonemptyWord A,
        ENNReal.ofReal (discountedKleeneStarProb r α w) =
          ∑' k : ℕ, ENNReal.ofReal (α * (1 - α) ^ k * cauchyPowSucc r k w) := by
      intro w
      rw [← (hasSum_discountedKleeneStarProb r α w).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hterm_nn k w)
        (hasSum_discountedKleeneStarProb r α w).summable
    simp_rw [hinner]
    rw [tsum_comm]
    have hslice : ∀ k : ℕ,
        (∑' w : NonemptyWord A, ENNReal.ofReal (α * (1 - α) ^ k * cauchyPowSucc r k w)) =
          ENNReal.ofReal (α * (1 - α) ^ k) := by
      intro k
      have hr : HasSum (fun w : NonemptyWord A ↦ r w) 1 := by
        simpa [StochasticLanguage.apply_eq_prob] using r.hasSum_one
      have hpow := (hasSum_cauchyPowSucc r.apply_nonneg hr k).mul_left (α * (1 - α) ^ k)
      rw [one_pow, mul_one] at hpow
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun w ↦ hterm_nn k w) hpow.summable, hpow.tsum_eq]
    simp_rw [hslice]
    have hgeom : HasSum (fun k : ℕ ↦ α * (1 - α) ^ k) 1 := by
      have h := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - α)
        (by linarith : 1 - α < 1)).mul_left α
      have hval : α * (1 - (1 - α))⁻¹ = 1 := by
        rw [sub_sub_cancel, mul_inv_cancel₀ h0.ne']
      rwa [hval] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg h0.le (pow_nonneg (by linarith) _))
      hgeom.summable, hgeom.tsum_eq, ENNReal.ofReal_one]
  have hsumm : Summable (discountedKleeneStarProb r α) := by
    have hto := ENNReal.summable_toReal
      (f := fun w ↦ ENNReal.ofReal (discountedKleeneStarProb r α w))
      (by rw [henn]; exact ENNReal.one_ne_top)
    exact hto.congr fun w ↦ ENNReal.toReal_ofReal (hprob_nn w)
  refine hsumm.hasSum_iff.mpr ?_
  have hof : ENNReal.ofReal (∑' w, discountedKleeneStarProb r α w) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg hprob_nn hsumm, henn, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hprob_nn) zero_le_one).mp hof

/-- The discounted Kleene star `r^*_α` as a `StochasticLanguage A` (`def:discounted-kleene`). -/
def discountedKleeneStar (r : StochasticLanguage A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    StochasticLanguage A where
  prob := discountedKleeneStarProb r α
  nonneg := (isStochasticLanguage_iff.mp (discountedKleeneStar_isStochastic r h0 h1)).1
  hasSum_one := (isStochasticLanguage_iff.mp (discountedKleeneStar_isStochastic r h0 h1)).2

/-- Pointwise evaluation of `discountedKleeneStar`. -/
theorem discountedKleeneStar_apply (r : StochasticLanguage A) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (w : NonemptyWord A) :
    discountedKleeneStar r α h0 h1 w =
      ∑ k ∈ Finset.range w.length, α * (1 - α) ^ k * cauchyPowSucc r k w := by rfl

/-- Relating `discountedKleeneStar` to `cauchyPlus` of the scaled series `(1 - α) • r`:
`r^*_α(w) = (α / (1 - α)) * cauchyPlus ((1 - α) • r) w`. -/
theorem discountedKleeneStar_eq_cauchyPlus (r : StochasticLanguage A) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1) (w : NonemptyWord A) :
    discountedKleeneStar r α h0 h1 w =
      (α / (1 - α)) * cauchyPlus (fun u ↦ (1 - α) * r u) w := by
  rw [discountedKleeneStar_apply r α h0 h1 w, cauchyPlus_eq _ w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cauchyPowSucc_smul, pow_succ']
  have hne : 1 - α ≠ 0 := by linarith
  field_simp

/-- Iterated Cauchy power of a Dirac distribution `δ_w` is `δ_{w^{k+1}}`. -/
theorem cauchyPowSucc_diracDist [DecidableEq A] (w : NonemptyWord A) :
    ∀ (k : ℕ) (u : NonemptyWord A),
      cauchyPowSucc (diracDist w) k u = if u = w.powSucc k then 1 else 0
  | 0, u => by
    by_cases h : u = w <;> simp [diracDist_apply, NonemptyWord.powSucc, h]
  | k + 1, u => by
    simp only [cauchyPowSucc_succ, cauchyProd_eq_takeSplit_dropSplit]
    simp_rw [cauchyPowSucc_diracDist w k]
    by_cases hu : u = w.powSucc (k + 1)
    · subst hu
      simp only [↓reduceIte]
      have hwlen : w.length - 1 < (w.powSucc (k + 1)).length - 1 := by
        simp only [NonemptyWord.length_powSucc]
        have hpos := w.length_pos
        have hmul : 2 * w.length ≤ (k + 1 + 1) * w.length :=
          Nat.mul_le_mul_right w.length (by omega)
        omega
      let t₀ : Fin ((w.powSucc (k + 1)).length - 1) := ⟨w.length - 1, hwlen⟩
      rw [Finset.sum_eq_single t₀]
      · have h1 : w.length - 1 + 1 = w.toList.length := by
          have hpos : 0 < w.toList.length := w.length_pos
          change w.toList.length - 1 + 1 = w.toList.length
          omega
        have htake : takeSplit (w.powSucc (k + 1)) t₀ = w := by
          apply NonemptyWord.ext
          change (w.toList ++ (w.powSucc k).toList).take (w.length - 1 + 1) = w.toList
          rw [h1, List.take_left]
        have hdrop : dropSplit (w.powSucc (k + 1)) t₀ = w.powSucc k := by
          apply NonemptyWord.ext
          change (w.toList ++ (w.powSucc k).toList).drop (w.length - 1 + 1) = (w.powSucc k).toList
          rw [h1, List.drop_left]
        rw [htake, hdrop]
        simp
      · intro t _ hne
        have hne_val : t.1 + 1 ≠ w.length := by
          intro heq
          apply hne
          apply Fin.ext
          change t.1 = w.length - 1
          omega
        have hne_w : takeSplit (w.powSucc (k + 1)) t ≠ w := by
          intro h
          have := congrArg NonemptyWord.length h
          rw [takeSplit_length] at this
          exact hne_val this
        rw [diracDist_of_ne hne_w, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases h1 : takeSplit u t = w
      · by_cases h2 : dropSplit u t = w.powSucc k
        · exfalso
          apply hu
          apply NonemptyWord.ext
          have hcat : u.toList = (takeSplit u t).toList ++ (dropSplit u t).toList := by
            simp only [takeSplit_toList, dropSplit_toList]
            exact (List.take_append_drop _ _).symm
          rw [hcat, h1, h2]
          rfl
        · simp [h2]
      · rw [diracDist_of_ne h1, zero_mul]

/-- Identity `P_w^α = (δ_w)^*_α` (`main.tex:600`). -/
theorem geometricDist_eq_discountedKleeneStar_dirac (w : NonemptyWord A) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1) :
    geometricDist w α h0 h1 = discountedKleeneStar (diracDist w) α h0 h1 := by
  classical
  ext u
  rw [← StochasticLanguage.apply_eq_prob, ← StochasticLanguage.apply_eq_prob,
    discountedKleeneStar_apply]
  simp_rw [cauchyPowSucc_diracDist w]
  by_cases hu : ∃ k : ℕ, u = w.powSucc k
  · rcases hu with ⟨k, rfl⟩
    rw [geometricDist_powSucc]
    have hk_lt : k < (w.powSucc k).length := by
      rw [NonemptyWord.length_powSucc]
      have := w.length_pos
      nlinarith
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : w.powSucc k ≠ w.powSucc j := fun h ↦
        hjk (NonemptyWord.powSucc_injective w h).symm
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk_lt) hnot
  · rw [geometricDist_of_not_powSucc w α h0 h1 hu]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : u ≠ w.powSucc k := fun h ↦ hu ⟨k, h⟩
    simp [hne]

end DiscountedKleeneStar

section SREDefinition

/-- **Definition (`main.tex:605-611`)**: Syntax of Stochastic Regular Expressions (SRE) over an
alphabet `A`. -/
inductive SRE (A : Type*) : Type _
  /-- Atomic Dirac symbol distribution `δ_a`. -/
  | char (a : A) : SRE A
  /-- Probabilistic choice `α r₁ + (1 - α) r₂` with `α ∈ (0, 1)`. -/
  | choice (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (r₁ r₂ : SRE A) : SRE A
  /-- Concatenation (Cauchy product) `r₁ · r₂`. -/
  | concat (r₁ r₂ : SRE A) : SRE A
  /-- Discounted Kleene star `r^*_α` with `α ∈ (0, 1)`. -/
  | star (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (r : SRE A) : SRE A

/-- Recursive stochastic-language semantics `⟦r⟧ ∈ Stoch(A)` of an SRE (`main.tex:613-615`). -/
noncomputable def SRE.eval {A : Type*} : SRE A → StochasticLanguage A
  | .char a => diracDist (NonemptyWord.singleton a)
  | .choice α h0 h1 r₁ r₂ => convexComb α h0.le h1.le r₁.eval r₂.eval
  | .concat r₁ r₂ => cauchyProdDist r₁.eval r₂.eval
  | .star α h0 h1 r => discountedKleeneStar r.eval α h0 h1

@[simp]
theorem SRE.eval_char {A : Type*} (a : A) :
    (SRE.char a).eval = diracDist (NonemptyWord.singleton a) := by
  rfl

@[simp]
theorem SRE.eval_choice {A : Type*} (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (r₁ r₂ : SRE A) :
    (SRE.choice α h0 h1 r₁ r₂).eval = convexComb α h0.le h1.le r₁.eval r₂.eval := by
  rfl

@[simp]
theorem SRE.eval_concat {A : Type*} (r₁ r₂ : SRE A) :
    (SRE.concat r₁ r₂).eval = cauchyProdDist r₁.eval r₂.eval := by
  rfl

@[simp]
theorem SRE.eval_star {A : Type*} (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (r : SRE A) :
    (SRE.star α h0 h1 r).eval = discountedKleeneStar r.eval α h0 h1 := by
  rfl

end SREDefinition

section SREToWeightedAutomaton

variable {A : Type*}

private noncomputable def waChar [DecidableEq A] (a : A) : WeightedAutomaton A (Fin 2) ℝ where
  initWeight := ![1, 0]
  transWeight p b q := if b = a ∧ p = 0 ∧ q = 1 then 1 else 0
  finalWeight := ![0, 1]

private lemma waChar_isNonneg [DecidableEq A] (a : A) : (waChar a).IsNonneg := by
  rw [WeightedAutomaton.isNonneg_iff]
  refine ⟨fun q ↦ by fin_cases q <;> simp [waChar],
    fun p b q ↦ by simp only [waChar]; split_ifs <;> norm_num,
    fun q ↦ by fin_cases q <;> simp [waChar]⟩

private lemma waChar_semantics [DecidableEq A] (a : A) :
    (waChar a).semantics = diracDist (NonemptyWord.singleton a) := by
  ext w
  rw [WeightedAutomaton.semantics_eq_matrix, diracDist_apply]
  rcases List.exists_cons_of_ne_nil w.nonempty with ⟨b, rest, hw⟩
  cases rest with
  | nil =>
    have hw_eq : w = NonemptyWord.singleton b := NonemptyWord.ext hw
    rw [hw_eq]
    simp only [NonemptyWord.toList_singleton, WeightedAutomaton.wordMat_cons,
      WeightedAutomaton.wordMat_nil, mul_one, WeightedAutomaton.transMat_apply, waChar, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    by_cases hba : b = a
    · subst hba; simp
    · have hne : NonemptyWord.singleton b ≠ NonemptyWord.singleton a := fun h ↦
        hba (by simpa [NonemptyWord.toList_singleton] using congrArg NonemptyWord.toList h)
      simp [hba, hne]
  | cons c rest' =>
    have hne : w ≠ NonemptyWord.singleton a := by
      intro h
      have hl := congrArg (fun x ↦ x.toList.length) h
      simp [hw, NonemptyWord.toList_singleton] at hl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rw [hw, WeightedAutomaton.wordMat_cons, WeightedAutomaton.wordMat_cons]
    have hprod0 : (waChar a).transMat b * (waChar a).transMat c = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, waChar, Fin.sum_univ_two]
    rw [← Matrix.mul_assoc, hprod0, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero]

private def waChoice {Q₁ Q₂ : Type*} (α : ℝ)
    (M₁ : WeightedAutomaton A Q₁ ℝ) (M₂ : WeightedAutomaton A Q₂ ℝ) :
    WeightedAutomaton A (Q₁ ⊕ Q₂) ℝ where
  initWeight := Sum.elim (fun q ↦ α * M₁.initWeight q) (fun q ↦ (1 - α) * M₂.initWeight q)
  transWeight p a q :=
    match p, q with
    | Sum.inl p₁, Sum.inl q₁ => M₁.transWeight p₁ a q₁
    | Sum.inr p₂, Sum.inr q₂ => M₂.transWeight p₂ a q₂
    | _, _ => 0
  finalWeight := Sum.elim M₁.finalWeight M₂.finalWeight

private lemma waChoice_isNonneg {Q₁ Q₂ : Type*} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (M₁ : WeightedAutomaton A Q₁ ℝ) (M₂ : WeightedAutomaton A Q₂ ℝ)
    (hM₁ : M₁.IsNonneg) (hM₂ : M₂.IsNonneg) :
    (waChoice α M₁ M₂).IsNonneg := by
  rw [WeightedAutomaton.isNonneg_iff] at hM₁ hM₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro (q₁ | q₂)
    · exact mul_nonneg h0 (hM₁.1 q₁)
    · exact mul_nonneg (by linarith) (hM₂.1 q₂)
  · rintro (p₁ | p₂) a (q₁ | q₂)
    · exact hM₁.2.1 p₁ a q₁
    · exact le_rfl
    · exact le_rfl
    · exact hM₂.2.1 p₂ a q₂
  · rintro (q₁ | q₂)
    · exact hM₁.2.2 q₁
    · exact hM₂.2.2 q₂

private lemma waChoice_wordMat {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [DecidableEq Q₁] [DecidableEq Q₂] (α : ℝ)
    (M₁ : WeightedAutomaton A Q₁ ℝ) (M₂ : WeightedAutomaton A Q₂ ℝ) (l : List A) :
    (waChoice α M₁ M₂).wordMat l = Matrix.fromBlocks (M₁.wordMat l) 0 0 (M₂.wordMat l) := by
  induction l with
  | nil =>
    simp [Matrix.fromBlocks_one]
  | cons a l ih =>
    rw [WeightedAutomaton.wordMat_cons, WeightedAutomaton.wordMat_cons,
      WeightedAutomaton.wordMat_cons, ih]
    have htr : (waChoice α M₁ M₂).transMat a =
        Matrix.fromBlocks (M₁.transMat a) 0 0 (M₂.transMat a) := by
      ext (i | i) (j | j) <;> simp [waChoice]
    rw [htr, Matrix.fromBlocks_multiply]
    simp

private lemma waChoice_semantics {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂] (α : ℝ)
    (M₁ : WeightedAutomaton A Q₁ ℝ) (M₂ : WeightedAutomaton A Q₂ ℝ) (w : NonemptyWord A) :
    (waChoice α M₁ M₂).semantics w = α * M₁.semantics w + (1 - α) * M₂.semantics w := by
  classical
  rw [WeightedAutomaton.semantics_eq_matrix, WeightedAutomaton.semantics_eq_matrix,
    WeightedAutomaton.semantics_eq_matrix, waChoice_wordMat]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, waChoice, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private def waConcat {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M₁ : WeightedAutomaton A Q₁ ℝ) (M₂ : WeightedAutomaton A Q₂ ℝ) :
    WeightedAutomaton A (Unit ⊕ (Q₁ ⊕ Q₂)) ℝ where
  initWeight := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  transWeight p a q :=
    match p, q with
    | Sum.inl (), Sum.inr (Sum.inl q₁) => ∑ r : Q₁, M₁.initWeight r * M₁.transWeight r a q₁
    | Sum.inr (Sum.inl p₁), Sum.inr (Sum.inl q₁) => M₁.transWeight p₁ a q₁
    | Sum.inr (Sum.inl p₁), Sum.inr (Sum.inr q₂) =>
        M₁.finalWeight p₁ * ∑ r : Q₂, M₂.initWeight r * M₂.transWeight r a q₂
    | Sum.inr (Sum.inr p₂), Sum.inr (Sum.inr q₂) => M₂.transWeight p₂ a q₂
    | _, _ => 0
  finalWeight := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) M₂.finalWeight)

private lemma waConcat_isNonneg {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M₁ : WeightedAutomaton A Q₁ ℝ) (M₂ : WeightedAutomaton A Q₂ ℝ)
    (hM₁ : M₁.IsNonneg) (hM₂ : M₂.IsNonneg) :
    (waConcat M₁ M₂).IsNonneg := by
  rw [WeightedAutomaton.isNonneg_iff] at hM₁ hM₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro (u | (q₁ | q₂)) <;> simp [waConcat]
  · rintro (u | (p₁ | p₂)) a (v | (q₁ | q₂))
    · exact le_rfl
    · exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM₁.1 r) (hM₁.2.1 r a q₁)
    · exact le_rfl
    · exact le_rfl
    · exact hM₁.2.1 p₁ a q₁
    · exact mul_nonneg (hM₁.2.2 p₁)
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM₂.1 r) (hM₂.2.1 r a q₂))
    · exact le_rfl
    · exact le_rfl
    · exact hM₂.2.1 p₂ a q₂
  · rintro (u | (q₁ | q₂))
    · exact le_rfl
    · exact le_rfl
    · exact hM₂.2.2 q₂

private lemma waConcat_semantics {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M₁ : WeightedAutomaton A Q₁ ℝ) (M₂ : WeightedAutomaton A Q₂ ℝ) (w : NonemptyWord A) :
    (waConcat M₁ M₂).semantics w = cauchyProd M₁.semantics M₂.semantics w := by
  classical
  let stepQ (u : Q₁ → ℝ) (v : Q₂ → ℝ) (l : List A) : (Q₁ → ℝ) × (Q₂ → ℝ) :=
    l.foldl
      (fun p a ↦
        (p.1 ᵥ* M₁.transMat a,
         (dotProduct p.1 M₁.finalWeight) • (M₂.initWeight ᵥ* M₂.transMat a) +
           p.2 ᵥ* M₂.transMat a))
      (u, v)
  have hvec : ∀ (l : List A) (u : Q₁ → ℝ) (v : Q₂ → ℝ),
      Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (Sum.elim u v) ᵥ* (waConcat M₁ M₂).wordMat l =
        Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (Sum.elim (stepQ u v l).1 (stepQ u v l).2) := by
    intro l
    induction l with
    | nil => intro u v; simp [stepQ]
    | cons a l ih =>
      intro u v
      rw [WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
      have h1 : Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (Sum.elim u v) ᵥ* (waConcat M₁ M₂).transMat a =
          Sum.elim (fun _ : Unit ↦ (0 : ℝ))
            (Sum.elim (u ᵥ* M₁.transMat a)
              ((dotProduct u M₁.finalWeight) • (M₂.initWeight ᵥ* M₂.transMat a) +
                v ᵥ* M₂.transMat a)) := by
        ext (x | (q₁ | q₂))
        · simp [Matrix.vecMul, dotProduct, waConcat]
        · simp [Matrix.vecMul, dotProduct, waConcat, Fintype.sum_sum_type]
        · simp only [Matrix.vecMul, dotProduct, WeightedAutomaton.transMat_apply, waConcat,
            Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
            zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [h1, ih]
      rfl
  have hfold_eval : ∀ (l : List A) (u : Q₁ → ℝ) (v : Q₂ → ℝ),
      dotProduct (stepQ u v l).2 M₂.finalWeight =
        dotProduct (v ᵥ* M₂.wordMat l) M₂.finalWeight +
          ∑ t : Fin l.length,
            dotProduct (u ᵥ* M₁.wordMat (l.take t.1)) M₁.finalWeight *
              M₂.semantics ⟨l.drop t.1, List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩ := by
    intro l
    induction l with
    | nil => intro u v; simp [stepQ]
    | cons a l ih =>
      intro u v
      change dotProduct
        (stepQ (u ᵥ* M₁.transMat a)
          ((dotProduct u M₁.finalWeight) • (M₂.initWeight ᵥ* M₂.transMat a) +
            v ᵥ* M₂.transMat a) l).2 M₂.finalWeight = _
      rw [ih]
      simp only [Matrix.add_vecMul, Matrix.smul_vecMul, add_dotProduct, smul_dotProduct,
        smul_eq_mul, Matrix.vecMul_vecMul, ← WeightedAutomaton.wordMat_cons]
      have hsplit_sum :
          (∑ t : Fin (a :: l).length,
            dotProduct (u ᵥ* M₁.wordMat ((a :: l).take t.1)) M₁.finalWeight *
              M₂.semantics ⟨(a :: l).drop t.1,
                List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩) =
          dotProduct u M₁.finalWeight *
              dotProduct (M₂.initWeight ᵥ* M₂.wordMat (a :: l)) M₂.finalWeight +
            ∑ t : Fin l.length,
              dotProduct (u ᵥ* M₁.wordMat (a :: l.take t.1)) M₁.finalWeight *
                M₂.semantics ⟨l.drop t.1,
                  List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩ := by
        rw [← Equiv.sum_comp (finCongr List.length_cons.symm), Fin.sum_univ_succ]
        congr 1
        have h0 : M₂.semantics ⟨(a :: l).drop 0, List.cons_ne_nil a l⟩ =
            dotProduct (M₂.initWeight ᵥ* M₂.wordMat (a :: l)) M₂.finalWeight := by
          rw [WeightedAutomaton.semantics_eq_matrix, Matrix.dotProduct_mulVec]
          rfl
        simpa using congrArg (dotProduct u M₁.finalWeight * ·) h0
      rw [hsplit_sum]
      ring
  rcases List.exists_cons_of_ne_nil w.nonempty with ⟨a, rest, hw⟩
  rw [WeightedAutomaton.semantics_eq_matrix, Matrix.dotProduct_mulVec, hw,
    WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
  have hinit : (waConcat M₁ M₂).initWeight ᵥ* (waConcat M₁ M₂).transMat a =
      Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (Sum.elim (M₁.initWeight ᵥ* M₁.transMat a) 0) := by
    ext (x | (q₁ | q₂))
    · simp [Matrix.vecMul, dotProduct, waConcat]
    · simp [Matrix.vecMul, dotProduct, waConcat, Fintype.sum_sum_type]
    · simp [Matrix.vecMul, dotProduct, waConcat]
  rw [hinit, hvec]
  have hdot : dotProduct
      (Sum.elim (fun _ : Unit ↦ (0 : ℝ))
        (Sum.elim (stepQ (M₁.initWeight ᵥ* M₁.transMat a) 0 rest).1
          (stepQ (M₁.initWeight ᵥ* M₁.transMat a) 0 rest).2))
      (waConcat M₁ M₂).finalWeight =
      dotProduct (stepQ (M₁.initWeight ᵥ* M₁.transMat a) 0 rest).2 M₂.finalWeight := by
    simp [dotProduct, waConcat, Fintype.sum_sum_type]
  rw [hdot, hfold_eval, Matrix.zero_vecMul, zero_dotProduct, zero_add,
    cauchyProd_eq_takeSplit_dropSplit]
  have hlen : rest.length = w.length - 1 := by
    have := congrArg List.length hw
    simp only [List.length_cons] at this
    change rest.length = w.toList.length - 1
    omega
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun t ↦ ?_
  have htake : (takeSplit w (finCongr hlen t)).toList = a :: rest.take t.1 := by
    simp only [takeSplit_toList, hw, finCongr_apply, Fin.val_cast, List.take_succ_cons]
  have hdrop : (dropSplit w (finCongr hlen t)).toList = rest.drop t.1 := by
    simp only [dropSplit_toList, hw, finCongr_apply, Fin.val_cast, List.drop_succ_cons]
  have hm1 : M₁.semantics (takeSplit w (finCongr hlen t)) =
      dotProduct (M₁.initWeight ᵥ* M₁.transMat a ᵥ* M₁.wordMat (rest.take t.1)) M₁.finalWeight := by
    rw [WeightedAutomaton.semantics_eq_matrix, Matrix.dotProduct_mulVec, htake,
      WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
  have hm2 : M₂.semantics (dropSplit w (finCongr hlen t)) =
      M₂.semantics ⟨rest.drop t.1, List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩ := by
    congr 1
    exact NonemptyWord.ext hdrop
  rw [hm1, hm2]

private def waStar {Q : Type*} [Fintype Q] (α : ℝ) (M : WeightedAutomaton A Q ℝ) :
    WeightedAutomaton A (Option Q) ℝ where
  initWeight q := match q with | none => 1 | some _ => 0
  transWeight p a q :=
    match p, q with
    | none, some q' => ∑ r : Q, M.initWeight r * M.transWeight r a q'
    | some p', some q' =>
        M.transWeight p' a q' +
          (1 - α) * M.finalWeight p' * ∑ r : Q, M.initWeight r * M.transWeight r a q'
    | _, none => 0
  finalWeight q := match q with | none => 0 | some q' => α * M.finalWeight q'

private lemma waStar_isNonneg {Q : Type*} [Fintype Q] {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (M : WeightedAutomaton A Q ℝ) (hM : M.IsNonneg) :
    (waStar α M).IsNonneg := by
  rw [WeightedAutomaton.isNonneg_iff] at hM ⊢
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | q) <;> simp [waStar]
  · rintro (_ | p) a (_ | q) <;> simp only [waStar]
    · exact le_rfl
    · exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM.1 r) (hM.2.1 r a q)
    · exact le_rfl
    · exact add_nonneg (hM.2.1 p a q)
        (mul_nonneg (mul_nonneg (by linarith) (hM.2.2 p))
          (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM.1 r) (hM.2.1 r a q)))
  · rintro (_ | q)
    · exact le_rfl
    · exact mul_nonneg h0 (hM.2.2 q)

private lemma waStar_semantics {Q : Type*} [Fintype Q] {α : ℝ} (h1 : α < 1)
    (M : WeightedAutomaton A Q ℝ) (w : NonemptyWord A) :
    (waStar α M).semantics w = discountedKleeneStarProb M.semantics α w := by
  classical
  let S (a : A) : Matrix Q Q ℝ :=
    Matrix.of fun p q ↦
      M.transWeight p a q +
        (1 - α) * M.finalWeight p * (M.initWeight ᵥ* M.transMat a) q
  let Swords (l : List A) : Matrix Q Q ℝ := (l.map S).prod
  have hvec : ∀ (l : List A) (u : Q → ℝ),
      (Option.elim' (0 : ℝ) u) ᵥ* (waStar α M).wordMat l =
        Option.elim' (0 : ℝ) (u ᵥ* Swords l) := by
    intro l
    induction l with
    | nil => intro u; simp [Swords]
    | cons a l ih =>
      intro u
      rw [WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
      have hstep : Option.elim' (0 : ℝ) u ᵥ* (waStar α M).transMat a =
          Option.elim' (0 : ℝ) (u ᵥ* S a) := by
        ext (_ | q)
        · simp [Matrix.vecMul, dotProduct, waStar]
        · simp [Matrix.vecMul, dotProduct, waStar, S, Fintype.sum_option]
      rw [hstep, ih]
      simp [Swords, Matrix.vecMul_vecMul]
  let T_aux : List A → ℝ
    | a :: rest => dotProduct ((M.initWeight ᵥ* M.transMat a) ᵥ* Swords rest) M.finalWeight
    | [] => 0
  let T : FormalSeries A ℝ := fun u ↦ T_aux u.toList
  have hW_eq : ∀ u : NonemptyWord A, (waStar α M).semantics u = α * T u := by
    intro u
    rcases List.exists_cons_of_ne_nil u.nonempty with ⟨a, rest, hu⟩
    rw [WeightedAutomaton.semantics_eq_matrix, Matrix.dotProduct_mulVec, hu,
      WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
    have hinit : (waStar α M).initWeight ᵥ* (waStar α M).transMat a =
        Option.elim' (0 : ℝ) (M.initWeight ᵥ* M.transMat a) := by
      ext (_ | q)
      · simp [Matrix.vecMul, dotProduct, waStar]
      · simp [Matrix.vecMul, dotProduct, waStar, Fintype.sum_option]
    rw [hinit, hvec]
    simp only [T, T_aux, hu, dotProduct, Fintype.sum_option, Option.elim'_none, Option.elim'_some,
      waStar, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hS_decomp : ∀ (l : List A) (u : Q → ℝ),
      dotProduct (u ᵥ* Swords l) M.finalWeight =
        dotProduct (u ᵥ* M.wordMat l) M.finalWeight +
          (1 - α) * ∑ t : Fin l.length,
            dotProduct (u ᵥ* M.wordMat (l.take t.1)) M.finalWeight *
              T ⟨l.drop t.1, List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩ := by
    intro l
    induction l with
    | nil => intro u; simp [Swords]
    | cons a l ih =>
      intro u
      have hScons : Swords (a :: l) = S a * Swords l := by simp [Swords]
      rw [hScons, ← Matrix.vecMul_vecMul]
      have hstep : u ᵥ* S a =
          u ᵥ* M.transMat a +
            ((1 - α) * dotProduct u M.finalWeight) • (M.initWeight ᵥ* M.transMat a) := by
        ext q
        simp only [Matrix.vecMul, dotProduct, S, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, WeightedAutomaton.transMat_apply]
        congr 1
        set vq : ℝ := ∑ x : Q, M.initWeight x * M.transWeight x a q
        calc ∑ p : Q, u p * ((1 - α) * M.finalWeight p * vq)
            = (∑ p : Q, u p * M.finalWeight p) * ((1 - α) * vq) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
          _ = (1 - α) * (∑ p : Q, u p * M.finalWeight p) * vq := by ring
      rw [hstep, Matrix.add_vecMul, Matrix.smul_vecMul, add_dotProduct, smul_dotProduct,
        smul_eq_mul, ih]
      have hsplit_sum :
          (∑ t : Fin (a :: l).length,
            dotProduct (u ᵥ* M.wordMat ((a :: l).take t.1)) M.finalWeight *
              T ⟨(a :: l).drop t.1, List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩) =
          dotProduct u M.finalWeight *
              dotProduct ((M.initWeight ᵥ* M.transMat a) ᵥ* Swords l) M.finalWeight +
            ∑ t : Fin l.length,
              dotProduct (u ᵥ* M.transMat a ᵥ* M.wordMat (l.take t.1)) M.finalWeight *
                T ⟨l.drop t.1, List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩ := by
        rw [← Equiv.sum_comp (finCongr List.length_cons.symm), Fin.sum_univ_succ]
        congr 1
        · simp [T, T_aux]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, List.take_succ_cons,
            WeightedAutomaton.wordMat_cons, Matrix.vecMul_vecMul, List.drop_succ_cons]
      rw [hsplit_sum, WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
      ring
  have hT_fix : ∀ u : NonemptyWord A,
      T u = M.semantics u + cauchyProd (fun z ↦ (1 - α) * M.semantics z) T u := by
    intro u
    rcases List.exists_cons_of_ne_nil u.nonempty with ⟨a, rest, hu⟩
    have hTu : T u = dotProduct ((M.initWeight ᵥ* M.transMat a) ᵥ* Swords rest) M.finalWeight := by
      simp [T, T_aux, hu]
    rw [hTu, hS_decomp, cauchyProd_smul_left, cauchyProd_eq_takeSplit_dropSplit]
    have hMu : M.semantics u =
        dotProduct (M.initWeight ᵥ* M.transMat a ᵥ* M.wordMat rest) M.finalWeight := by
      rw [WeightedAutomaton.semantics_eq_matrix, Matrix.dotProduct_mulVec, hu,
        WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
    rw [hMu]
    congr 2
    have hlen : rest.length = u.length - 1 := by
      have := congrArg List.length hu
      simp only [List.length_cons] at this
      change rest.length = u.toList.length - 1
      omega
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun t ↦ ?_
    have htake : (takeSplit u (finCongr hlen t)).toList = a :: rest.take t.1 := by
      simp only [takeSplit_toList, hu, finCongr_apply, Fin.val_cast, List.take_succ_cons]
    have hdrop : (dropSplit u (finCongr hlen t)).toList = rest.drop t.1 := by
      simp only [dropSplit_toList, hu, finCongr_apply, Fin.val_cast, List.drop_succ_cons]
    have hm1 : M.semantics (takeSplit u (finCongr hlen t)) =
        dotProduct (M.initWeight ᵥ* M.transMat a ᵥ* M.wordMat (rest.take t.1)) M.finalWeight := by
      rw [WeightedAutomaton.semantics_eq_matrix, Matrix.dotProduct_mulVec, htake,
        WeightedAutomaton.wordMat_cons, ← Matrix.vecMul_vecMul]
    have hm2 : T (dropSplit u (finCongr hlen t)) =
        T ⟨rest.drop t.1, List.drop_eq_nil_iff.not.mpr (by have := t.2; omega)⟩ := by
      congr 1; exact NonemptyWord.ext hdrop
    rw [hm1, hm2]
  let G : FormalSeries A ℝ := fun u ↦
    ∑ k ∈ Finset.range u.length, (1 - α) ^ k * cauchyPowSucc M.semantics k u
  have hG_fix : ∀ u : NonemptyWord A,
      G u = M.semantics u + cauchyProd (fun z ↦ (1 - α) * M.semantics z) G u := by
    intro u
    have hne : 1 - α ≠ 0 := by linarith
    have hrel : ∀ v : NonemptyWord A,
        (1 - α) * G v = cauchyPlus (fun z ↦ (1 - α) * M.semantics z) v := by
      intro v
      rw [cauchyPlus_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [cauchyPowSucc_smul, pow_succ']
      ring
    have hmul : (1 - α) * G u =
        (1 - α) * (M.semantics u + cauchyProd (fun z ↦ (1 - α) * M.semantics z) G u) := by
      rw [hrel u, cauchyPlus_eq_add_cauchyProd, mul_add, ← cauchyProd_smul_right]
      congr 1
      have : (fun v ↦ (1 - α) * G v) = cauchyPlus (fun z ↦ (1 - α) * M.semantics z) :=
        funext hrel
      rw [this]
    exact mul_left_cancel₀ hne hmul
  have hTG : T w = G w := unique_cauchy_fixpoint _ M.semantics T G hT_fix hG_fix w
  rw [hW_eq w, hTG]
  simp only [G, discountedKleeneStarProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Kleene–Schützenberger (`⇐`, `thm:sre-equivalence`, `main.tex:616-619`)**:
every stochastic regular expression `r` evaluates to a non-negative rational stochastic language. -/
theorem SRE.eval_isNonnegRational (r : SRE A) :
    IsNonnegRationalStochasticLanguage r.eval := by
  classical
  have hbuild : ∀ r : SRE A,
      ∃ (n : ℕ) (M : WeightedAutomaton A (Fin n) ℝ), M.IsNonneg ∧ M.semantics = r.eval := by
    intro r
    induction r with
    | char a =>
      exact ⟨2, waChar a, waChar_isNonneg a, waChar_semantics a⟩
    | choice α h0 h1 r₁ r₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, M₁, hnn₁, hsem₁⟩
      rcases ih₂ with ⟨n₂, M₂, hnn₂, hsem₂⟩
      let W := waChoice α M₁ M₂
      let e := Fintype.equivFin (Fin n₁ ⊕ Fin n₂)
      refine ⟨Fintype.card (Fin n₁ ⊕ Fin n₂), W.reindex e,
        W.reindex_isNonneg e (waChoice_isNonneg h0.le h1.le M₁ M₂ hnn₁ hnn₂), ?_⟩
      ext w
      rw [W.semantics_reindex e w, waChoice_semantics, hsem₁, hsem₂]
      simp [SRE.eval_choice, convexComb_apply]
    | concat r₁ r₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, M₁, hnn₁, hsem₁⟩
      rcases ih₂ with ⟨n₂, M₂, hnn₂, hsem₂⟩
      let W := waConcat M₁ M₂
      let e := Fintype.equivFin (Unit ⊕ (Fin n₁ ⊕ Fin n₂))
      refine ⟨Fintype.card (Unit ⊕ (Fin n₁ ⊕ Fin n₂)), W.reindex e,
        W.reindex_isNonneg e (waConcat_isNonneg M₁ M₂ hnn₁ hnn₂), ?_⟩
      ext w
      rw [W.semantics_reindex e w, waConcat_semantics, hsem₁, hsem₂]
      simp [SRE.eval_concat, cauchyProdDist_apply]
    | star α h0 h1 r ih =>
      rcases ih with ⟨n, M, hnn, hsem⟩
      let W := waStar α M
      let e := Fintype.equivFin (Option (Fin n))
      refine ⟨Fintype.card (Option (Fin n)), W.reindex e,
        W.reindex_isNonneg e (waStar_isNonneg h0.le h1.le M hnn), ?_⟩
      ext w
      rw [W.semantics_reindex e w, waStar_semantics h1 M w, hsem]
      rfl
  rcases hbuild r with ⟨n, M, hnn, hsem⟩
  rw [isNonnegRationalStochasticLanguage_iff]
  exact ⟨isStochasticLanguage_iff.mpr ⟨r.eval.nonneg, r.eval.hasSum_one⟩, n, M, hnn, hsem⟩

end SREToWeightedAutomaton

end

end Papers.arxiv_2508_03826
