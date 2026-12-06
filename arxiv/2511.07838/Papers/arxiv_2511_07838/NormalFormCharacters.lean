module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.Arborification
public import Papers.arxiv_2511_07838.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mould Character $\tilde{\Psi}$ and Normal-Form Building Blocks $\Psi^{n,r}_{m,a}$

Formalizes Section 4 (`\eqref{character_main}`, `\eqref{morphism_prop}`) and Section 5
(Definition `def_Phi` and the non-adaptive Remark) of `arXiv:2511.07838` under standard Lean
axioms. Example `ex_psi`, Proposition `partial_derivative`, and counterexamples to the printed
typos live in `Papers.arxiv_2511_07838.PartialDerivative`.

## Main declarations

- `wordPhaseSum`, `mouldChar`, `mouldChar_eq_exp_div_prod`, `mouldCharLin`, `IsNonResonantPair`,
  `mouldCharLin_shuffleWord`, `mouldCharLin_shuffleMul`: mould-calculus character $\tilde{\Psi}$
  and its shuffle morphism property on non-resonant words.
- `psiStepFactor`, `psiStepBasis`, `psiState`, `psiStateToExpPoly`, `psiStateTotalExpPoly`,
  `psiExpPoly`, `psiVal`, `psiIntermExpPoly`, `psiInterm`, `psiExpPolyLin`, `psiValLin`,
  `psiIntermExpPolyLin`, `psiIntermLin`: recursive `ExpPoly` construction of the normal-form
  characters $\Psi^{n,r}_{m,a}$, $\Psi^{n,r}_m$, and linear lifts to `WordAlg`.
- `trajEnd`, `trajWeights`, `validTrajs`, `trajProd`, `psiState_eq_neg_sum_validTrajs`,
  `psiVal_eq_sum_validTrajs`: explicit closed-form trajectory-sum formula matching
  `\eqref{Psi_m_ell}`.
- `adaptiveDomEval`, `adaptiveLowEval`, `adaptPsiExpPoly`, `adaptPsiVal`, `adaptPsiInterm`,
  `nonAdaptDomEval`, `nonAdaptLowEval`, `nonAdaptPsiExpPoly`, `nonAdaptPsiVal`: adaptive and
  non-adaptive instantiations of $\Psi^{n,r}_{m,a}$ and $\Psi^r_{m,a}$.

## Source correspondence

- Mould character `\eqref{character_main}` and shuffle morphism `\eqref{morphism_prop}`
  (`arXiv:2511.07838`, Section 4): `mouldChar`, `mouldChar_eq_exp_div_prod`,
  `mouldCharLin_shuffleWord`, `mouldCharLin_shuffleMul`.
- Definition `def_Phi` (`\eqref{Psi_m_ell}`, `\eqref{bound_Taylor_expansion}`,
  `\eqref{itermediate_psi}`, `\eqref{itermediate_psi_bis}`) and non-adaptive Remark
  (`arXiv:2511.07838`, Section 5): `psiState`, `psiExpPoly`, `psiVal`, `psiVal_eq_sum_validTrajs`,
  `psiInterm`, `adaptPsiVal`, `nonAdaptPsiVal`.

## Formalization Notes

- Section 5 (`arXiv:2511.07838`, Definition `def_Phi`):
  1. `\eqref{bound_Taylor_expansion}` writes the equality $p_j = r + j - 1 - m_j$ instead of the
     range $0 \le p_j \le r + j - 1 - m_j$ used in Example `ex_psi` and Proposition
     `partial_derivative`.
  2. Setting $q_j = -1$ literally in $i^{p_j + q_j - 1}$ when the dominant part vanishes yields
     $i^{p_j - 2} = -i^{p_j}$ instead of $+i^{p_j}$.
  3. `\eqref{itermediate_psi_bis}` writes
     $\Psi^{n,r}_{m,0}(w) = +i |\nabla|^\alpha(w) \mathbf{1}_{m=0} e^{it\mathscr{F}(w)}$
     instead of $\Psi^{n,r}_m(w) = -i |\nabla|^\alpha(w) \mathbf{1}_{m=0} e^{it\mathscr{F}(w)}$.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Mould character $\tilde{\Psi}$ and shuffle morphism -/

/-- Sum of evaluated phases $\sum_{j=1}^p \mathscr{F}(T_j)$ of the letters in a word `w`. -/
def wordPhaseSum {ι : Type*} (φ : DecTree ι → ℝ) (w : Word ι) : ℝ :=
  (w.map φ).sum

theorem wordPhaseSum_def {ι : Type*} (φ : DecTree ι → ℝ) (w : Word ι) :
    wordPhaseSum φ w = (w.map φ).sum := by rfl

@[simp]
theorem wordPhaseSum_nil {ι : Type*} (φ : DecTree ι → ℝ) : wordPhaseSum φ [] = 0 := by
  simp [wordPhaseSum_def]

@[simp]
theorem wordPhaseSum_cons {ι : Type*} (φ : DecTree ι → ℝ) (T : DecTree ι) (w : Word ι) :
    wordPhaseSum φ (T :: w) = φ T + wordPhaseSum φ w := by
  simp [wordPhaseSum_def]

/-- Mould-calculus character $\tilde{\Psi}(w)(t)$ defined recursively from right to left on words
$w = [T_p, \dots, T_1]$. -/
noncomputable def mouldChar {ι : Type*} (φ : DecTree ι → ℝ) : Word ι → ℝ → ℂ
  | [], _ => 1
  | T :: w, t =>
      (Complex.exp (Complex.I * (t : ℂ) * (φ T : ℂ)) / (wordPhaseSum φ (T :: w) : ℂ)) *
        mouldChar φ w t

@[simp]
theorem mouldChar_nil {ι : Type*} (φ : DecTree ι → ℝ) (t : ℝ) : mouldChar φ [] t = 1 := by rfl

/-- Recursive step equation of `mouldChar` on a non-empty word `T :: w`. -/
theorem mouldChar_cons {ι : Type*} (φ : DecTree ι → ℝ) (T : DecTree ι) (w : Word ι) (t : ℝ) :
    mouldChar φ (T :: w) t =
      (Complex.exp (Complex.I * (t : ℂ) * (φ T : ℂ)) / (wordPhaseSum φ (T :: w) : ℂ)) *
        mouldChar φ w t := by rfl

/-- Closed-form expression for the mould character $\tilde{\Psi}(w)(t)$ as a single exponential
divided by the product of right-anchored partial phase sums. -/
theorem mouldChar_eq_exp_div_prod {ι : Type*} (φ : DecTree ι → ℝ) (w : Word ι) (t : ℝ) :
    mouldChar φ w t =
      Complex.exp (Complex.I * (t : ℂ) * (wordPhaseSum φ w : ℂ)) /
        ∏ m ∈ Finset.Icc 1 w.length, (wordPhaseSum φ (wordPrefix m w) : ℂ) := by
  induction w with
  | nil => simp
  | cons T w ih =>
    rw [mouldChar_cons, ih, div_mul_div_comm, ← Complex.exp_add, wordPhaseSum_cons]
    congr 1
    · congr 1; push_cast; ring
    · rw [List.length_cons, Finset.prod_Icc_succ_top (by omega : 1 ≤ w.length + 1), mul_comm]
      have hlen : wordPrefix (w.length + 1) (T :: w) = T :: w := by
        simpa [List.length_cons] using wordPrefix_length (T :: w)
      rw [hlen, wordPhaseSum_cons]
      congr 1
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [wordPrefix_cons_of_le T (Finset.mem_Icc.mp hm).2]

/-- Linear extension of `mouldChar φ · t` to the shuffle word algebra `WordAlg ι`. -/
noncomputable def mouldCharLin {ι : Type*} (φ : DecTree ι → ℝ) (t : ℝ) : WordAlg ι →ₗ[ℂ] ℂ :=
  liftWordLin fun w ↦ mouldChar φ w t

@[simp]
theorem mouldCharLin_wordBasis {ι : Type*} (φ : DecTree ι → ℝ) (t : ℝ) (w : Word ι) :
    mouldCharLin φ t (wordBasis w) = mouldChar φ w t := by
  simp [mouldCharLin]

/-- Non-resonance condition on a pair of words `(u, v)`: every non-empty sum of a right-anchored
suffix of `u` and a right-anchored suffix of `v` has nonzero total phase. -/
def IsNonResonantPair {ι : Type*} (φ : DecTree ι → ℝ) (u v : Word ι) : Prop :=
  ∀ u' v', u' <:+ u → v' <:+ v → (u' ≠ [] ∨ v' ≠ []) →
    wordPhaseSum φ u' + wordPhaseSum φ v' ≠ 0

theorem isNonResonantPair_def {ι : Type*} (φ : DecTree ι → ℝ) (u v : Word ι) :
    IsNonResonantPair φ u v ↔
      ∀ u' v', u' <:+ u → v' <:+ v → (u' ≠ [] ∨ v' ≠ []) →
        wordPhaseSum φ u' + wordPhaseSum φ v' ≠ 0 := Iff.rfl

private lemma shuffleWord_support_phaseSum {ι : Type*} (φ : DecTree ι → ℝ) (u v : Word ι) :
    ∀ w ∈ (shuffleWord u v).support, wordPhaseSum φ w = wordPhaseSum φ u + wordPhaseSum φ v := by
  classical
  have aux : ∀ n (u v : Word ι), u.length + v.length ≤ n →
      ∀ w ∈ (shuffleWord u v).support, wordPhaseSum φ w = wordPhaseSum φ u + wordPhaseSum φ v := by
    intro n
    induction n with
    | zero =>
      intro u v hlen w hw
      cases u with
      | nil =>
        cases v with
        | nil =>
          simp only [shuffleWord_nil_left, wordBasis_def] at hw
          have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
          subst heq; simp
        | cons _ _ => simp at hlen
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u v hlen w hw
      cases u with
      | nil =>
        simp only [shuffleWord_nil_left, wordBasis_def] at hw
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
        subst heq; simp
      | cons a u' =>
        cases v with
        | nil =>
          simp only [shuffleWord_nil_right, wordBasis_def] at hw
          have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
          subst heq; simp
        | cons b v' =>
          rw [shuffleWord_cons_cons] at hw
          rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
          · rw [prependWordAlg_eq_mapDomain] at h1
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨w', hw', rfl⟩
            have hih := ih u' (b :: v') (by simp at hlen ⊢; omega) w' hw'
            simp only [wordPhaseSum_cons, hih]; ring
          · rw [prependWordAlg_eq_mapDomain] at h2
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨w', hw', rfl⟩
            have hih := ih (a :: u') v' (by simp at hlen ⊢; omega) w' hw'
            simp only [wordPhaseSum_cons, hih]; ring
  exact aux (u.length + v.length) u v le_rfl

private lemma mouldCharLin_prepend_of_const_phaseSum {ι : Type*} (φ : DecTree ι → ℝ) (t : ℝ)
    (a : DecTree ι) (s : ℝ) (x : WordAlg ι) (hx : ∀ w ∈ x.support, wordPhaseSum φ w = s) :
    mouldCharLin φ t (prependWordAlg a x) =
      (Complex.exp (Complex.I * (t : ℂ) * (φ a : ℂ)) / ((φ a + s : ℝ) : ℂ)) *
        mouldCharLin φ t x := by
  have hxsum : x = ∑ w ∈ x.support, x w • wordBasis w := by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp [Finsupp.sum, wordBasis_def]
  conv_lhs => rw [hxsum]
  conv_rhs => rw [hxsum]
  simp only [map_sum, map_smul, prependWordAlg_wordBasis, mouldCharLin_wordBasis, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [mouldChar_cons, wordPhaseSum_cons, hx w hw]
  ring

/-- Shuffle morphism property $\tilde{\Psi}(u \shuffle v)(t) = \tilde{\Psi}(u)(t)\tilde{\Psi}(v)(t)$
on non-resonant word pairs `(u, v)`. -/
theorem mouldCharLin_shuffleWord {ι : Type*} (φ : DecTree ι → ℝ) {u v : Word ι}
    (h : IsNonResonantPair φ u v) (t : ℝ) :
    mouldCharLin φ t (shuffleWord u v) = mouldChar φ u t * mouldChar φ v t := by
  have aux : ∀ n (u v : Word ι), u.length + v.length ≤ n → IsNonResonantPair φ u v →
      mouldCharLin φ t (shuffleWord u v) = mouldChar φ u t * mouldChar φ v t := by
    intro n
    induction n with
    | zero =>
      intro u v hlen _
      cases u with
      | nil => simp
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u v hlen hnr
      cases u with
      | nil => simp
      | cons a u' =>
        cases v with
        | nil => simp
        | cons b v' =>
          rw [shuffleWord_cons_cons, map_add]
          have hnr1 : IsNonResonantPair φ u' (b :: v') := fun x y hx hy hne ↦
            hnr x y (hx.trans (List.suffix_cons a u')) hy hne
          have hnr2 : IsNonResonantPair φ (a :: u') v' := fun x y hx hy hne ↦
            hnr x y hx (hy.trans (List.suffix_cons b v')) hne
          have hA : wordPhaseSum φ (a :: u') ≠ 0 := by
            simpa using hnr (a :: u') [] List.suffix_rfl List.nil_suffix (Or.inl (by simp))
          have hB : wordPhaseSum φ (b :: v') ≠ 0 := by
            simpa using hnr [] (b :: v') List.nil_suffix List.suffix_rfl (Or.inr (by simp))
          have hAB : wordPhaseSum φ (a :: u') + wordPhaseSum φ (b :: v') ≠ 0 :=
            hnr (a :: u') (b :: v') List.suffix_rfl List.suffix_rfl (Or.inl (by simp))
          have h1 := mouldCharLin_prepend_of_const_phaseSum φ t a
            (wordPhaseSum φ u' + wordPhaseSum φ (b :: v')) (shuffleWord u' (b :: v'))
            (shuffleWord_support_phaseSum φ u' (b :: v'))
          have h2 := mouldCharLin_prepend_of_const_phaseSum φ t b
            (wordPhaseSum φ (a :: u') + wordPhaseSum φ v') (shuffleWord (a :: u') v')
            (shuffleWord_support_phaseSum φ (a :: u') v')
          have ih1 := ih u' (b :: v') (by simp at hlen ⊢; omega) hnr1
          have ih2 := ih (a :: u') v' (by simp at hlen ⊢; omega) hnr2
          rw [h1, h2, ih1, ih2]
          have hsum1 : φ a + (wordPhaseSum φ u' + wordPhaseSum φ (b :: v')) =
              wordPhaseSum φ (a :: u') + wordPhaseSum φ (b :: v') := by
            simp only [wordPhaseSum_cons]; ring
          have hsum2 : φ b + (wordPhaseSum φ (a :: u') + wordPhaseSum φ v') =
              wordPhaseSum φ (a :: u') + wordPhaseSum φ (b :: v') := by
            simp only [wordPhaseSum_cons]; ring
          rw [hsum1, hsum2, mouldChar_cons φ a u' t, mouldChar_cons φ b v' t]
          have hAC : (wordPhaseSum φ (a :: u') : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
          have hBC : (wordPhaseSum φ (b :: v') : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
          have hABC : ((wordPhaseSum φ (a :: u') + wordPhaseSum φ (b :: v') : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr hAB
          rw [Complex.ofReal_add] at hABC ⊢
          field_simp [hAC, hBC, hABC]
  exact aux (u.length + v.length) u v le_rfl h

/-- Bilinear shuffle morphism property of `mouldCharLin` on elements of `WordAlg ι` with pairwise
non-resonant supports. -/
theorem mouldCharLin_shuffleMul {ι : Type*} (φ : DecTree ι → ℝ) {x y : WordAlg ι}
    (h : ∀ u ∈ x.support, ∀ v ∈ y.support, IsNonResonantPair φ u v) (t : ℝ) :
    mouldCharLin φ t (shuffleMul x y) = mouldCharLin φ t x * mouldCharLin φ t y := by
  have hx : x = ∑ u ∈ x.support, x u • wordBasis u := by
    conv_lhs => rw [← Finsupp.sum_single x]
    simp [Finsupp.sum, wordBasis_def]
  have hy : y = ∑ v ∈ y.support, y v • wordBasis v := by
    conv_lhs => rw [← Finsupp.sum_single y]
    simp [Finsupp.sum, wordBasis_def]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, shuffleMul_wordBasis,
    mouldCharLin_wordBasis, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [mouldCharLin_shuffleWord φ (h u hu v hv) t]; ring

/-! ### 2. Normal-form characters $\Psi^{n,r}_{m,a}$, $\Psi^{n,r}_m$,
and closed-form trajectories -/

/-- Single-step algebraic factor contributed by letter `T` at step `(m, ms)` with Taylor order `p`
and IBP index `q` (using the repaired $+i^p$ factor when the dominant phase vanishes). -/
noncomputable def psiStepFactor {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (T : DecTree ι) (w : Word ι) (m : ℕ) (ms : List ℕ) (p : ℕ) (q : ℤ) : ℂ := by
  classical
  exact if domSplit (T :: w) (m :: ms) = 0 then
    (Complex.I * μ T.rootLabel.2 T.rootFreq) * Complex.I ^ p *
      (Nat.choose (m + p) p : ℂ) * (lowSplit (T :: w) (m :: ms) : ℂ) ^ p
  else
    (Complex.I * μ T.rootLabel.2 T.rootFreq) * Complex.I ^ ((p : ℤ) + q - 1) *
      (Nat.choose (m + p) p : ℂ) *
      ((lowSplit (T :: w) (m :: ms) : ℂ) ^ p / (domSplit (T :: w) (m :: ms) : ℂ) ^ (q.toNat + 1))

theorem psiStepFactor_of_dom_eq_zero {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {T : DecTree ι} {w : Word ι} {m : ℕ} {ms : List ℕ}
    (h0 : domSplit (T :: w) (m :: ms) = 0) (p : ℕ) (q : ℤ) :
    psiStepFactor domSplit lowSplit μ T w m ms p q =
      (Complex.I * μ T.rootLabel.2 T.rootFreq) * Complex.I ^ p *
        (Nat.choose (m + p) p : ℂ) * (lowSplit (T :: w) (m :: ms) : ℂ) ^ p := by
  classical simp [psiStepFactor, h0]

theorem psiStepFactor_of_dom_ne_zero {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {T : DecTree ι} {w : Word ι} {m : ℕ} {ms : List ℕ}
    (h0 : domSplit (T :: w) (m :: ms) ≠ 0) (p : ℕ) (q : ℤ) :
    psiStepFactor domSplit lowSplit μ T w m ms p q =
      (Complex.I * μ T.rootLabel.2 T.rootFreq) * Complex.I ^ ((p : ℤ) + q - 1) *
        (Nat.choose (m + p) p : ℂ) *
        ((lowSplit (T :: w) (m :: ms) : ℂ) ^ p /
          (domSplit (T :: w) (m :: ms) : ℂ) ^ (q.toNat + 1)) := by
  classical simp [psiStepFactor, h0]

/-- Single-step state transition on a basis state `(m, ms)` when prepending `T` to `w`. -/
noncomputable def psiStepBasis {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) (m : ℕ) (ms : List ℕ) : (ℕ × List ℕ) →₀ ℂ := by
  classical
  exact if m ≤ r + w.length then
    ∑ p ∈ Finset.range (r + w.length - m + 1),
      if domSplit (T :: w) (m :: ms) = 0 then
        Finsupp.single (m + p + 1, m :: ms)
          (psiStepFactor domSplit lowSplit μ T w m ms p (-1))
      else
        ∑ q ∈ Finset.range (m + p + 1),
          Finsupp.single (m + p - q, m :: ms)
            (psiStepFactor domSplit lowSplit μ T w m ms p (q : ℤ))
  else 0

theorem psiStepBasis_of_le {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {r m : ℕ} {T : DecTree ι} {w : Word ι} (hm : m ≤ r + w.length) (ms : List ℕ) :
    psiStepBasis domSplit lowSplit μ r T w m ms = by
      classical
      exact ∑ p ∈ Finset.range (r + w.length - m + 1),
        if domSplit (T :: w) (m :: ms) = 0 then
          Finsupp.single (m + p + 1, m :: ms)
            (psiStepFactor domSplit lowSplit μ T w m ms p (-1))
        else
          ∑ q ∈ Finset.range (m + p + 1),
            Finsupp.single (m + p - q, m :: ms)
              (psiStepFactor domSplit lowSplit μ T w m ms p (q : ℤ)) := by
  classical simp [psiStepBasis, hm]

private noncomputable def psiStepLin {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) :
    ((ℕ × List ℕ) →₀ ℂ) →ₗ[ℂ] ((ℕ × List ℕ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun p ↦
    LinearMap.toSpanSingleton ℂ ((ℕ × List ℕ) →₀ ℂ) (psiStepBasis domSplit lowSplit μ r T w p.1 p.2)

private lemma psiStepLin_single {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) (m : ℕ) (ms : List ℕ) (c : ℂ) :
    psiStepLin domSplit lowSplit μ r T w (Finsupp.single (m, ms) c) =
      c • psiStepBasis domSplit lowSplit μ r T w m ms := by
  simp [psiStepLin]

/-- Recursive trajectory-coefficient state `(m, m̂) ↦ c` for a word `w` at Taylor order `r`. -/
noncomputable def psiState {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) : Word ι → ((ℕ × List ℕ) →₀ ℂ)
  | [] => Finsupp.single (0, []) (-1 : ℂ)
  | T :: w => psiStepLin domSplit lowSplit μ r T w (psiState domSplit lowSplit μ r w)

@[simp]
theorem psiState_nil {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ) (r : ℕ) :
    psiState domSplit lowSplit μ r [] = Finsupp.single (0, []) (-1 : ℂ) := by rfl

/-- Recursive unfolding of `psiState` on a non-empty word `T :: w`. -/
theorem psiState_cons {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) :
    psiState domSplit lowSplit μ r (T :: w) =
      (psiState domSplit lowSplit μ r w).sum fun p c ↦
        c • psiStepBasis domSplit lowSplit μ r T w p.1 p.2 := by
  rfl

private lemma mem_support_finset_sum_iff {α β γ : Type*} [AddCommMonoid β]
    {s : Finset γ} {f : γ → α →₀ β} {x : α} (hx : x ∈ (∑ k ∈ s, f k).support) :
    ∃ k ∈ s, x ∈ (f k).support := by
  classical
  induction s using Finset.induction with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨k, hk, hxk⟩
      exact ⟨k, Finset.mem_insert_of_mem hk, hxk⟩

private lemma psiStepBasis_support {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (T : DecTree ι) (w : Word ι) (m : ℕ) (ms : List ℕ)
    {p : ℕ × List ℕ} (hp : p ∈ (psiStepBasis domSplit lowSplit μ r T w m ms).support) :
    p.1 ≤ r + (T :: w).length ∧ p.2 = m :: ms := by
  classical
  by_cases hm : m ≤ r + w.length
  · rw [psiStepBasis_of_le domSplit lowSplit μ hm] at hp
    rcases mem_support_finset_sum_iff hp with ⟨k, hk, hkp⟩
    have hk' : k ≤ r + w.length - m := by
      have := Finset.mem_range.mp hk; omega
    by_cases hdom : domSplit (T :: w) (m :: ms) = 0
    · rw [ite_eq_left hdom] at hkp
      have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hkp)
      subst heq
      exact ⟨by simp only [List.length_cons]; omega, rfl⟩
    · rw [ite_eq_right hdom] at hkp
      rcases mem_support_finset_sum_iff hkp with ⟨q, _, hqp⟩
      have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hqp)
      subst heq
      exact ⟨by simp only [List.length_cons]; omega, rfl⟩
  · have h0 : psiStepBasis domSplit lowSplit μ r T w m ms = 0 := by
      unfold psiStepBasis; exact ite_eq_right hm
    rw [h0] at hp; simp at hp

/-- Every entry `(m, ms)` in the support of `psiState ... r w` satisfies `m ≤ r + w.length` and
`ms.length = w.length`. -/
theorem psiState_support_invariants {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (w : Word ι) {p : ℕ × List ℕ}
    (hp : p ∈ (psiState domSplit lowSplit μ r w).support) :
    p.1 ≤ r + w.length ∧ p.2.length = w.length := by
  classical
  induction w generalizing p with
  | nil =>
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    subst heq; simp
  | cons T w ih =>
    rw [psiState_cons, Finsupp.sum] at hp
    rcases mem_support_finset_sum_iff hp with ⟨p', hp', hmem⟩
    have hstep := psiStepBasis_support domSplit lowSplit μ r T w p'.1 p'.2
      (Finsupp.support_smul hmem)
    have hprev := ih hp'
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, List.length_cons, List.length_cons, hprev.2]

/-- Linear map extracting the degree-`m` `ExpPoly` contribution from a trajectory state. -/
noncomputable def psiStateToExpPoly {ι : Type*}
    (domSplit : Word ι → List ℕ → ℝ) (w : Word ι) (m : ℕ) (a : Bool) :
    ((ℕ × List ℕ) →₀ ℂ) →ₗ[ℂ] ExpPoly :=
  Finsupp.lsum ℂ fun p ↦
    LinearMap.toSpanSingleton ℂ ExpPoly
      (if p.1 = m then
        ((m.factorial : ℂ)⁻¹) •
          (expBasis m (domSplit w p.2) - if a ∧ m = 0 then expBasis 0 0 else 0)
      else 0)

theorem psiStateToExpPoly_single {ι : Type*}
    (domSplit : Word ι → List ℕ → ℝ) (w : Word ι) (m : ℕ) (a : Bool)
    (k : ℕ) (ms : List ℕ) (c : ℂ) :
    psiStateToExpPoly domSplit w m a (Finsupp.single (k, ms) c) =
      if k = m then
        (c / (m.factorial : ℂ)) •
          (expBasis m (domSplit w ms) - if a ∧ m = 0 then expBasis 0 0 else 0)
      else 0 := by
  simp only [psiStateToExpPoly, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  by_cases h : k = m
  · rw [ite_eq_left h, ite_eq_left h, smul_smul, div_eq_mul_inv]
  · rw [ite_eq_right h, ite_eq_right h, smul_zero]

/-- Linear map summing all degrees of a trajectory state into a single `ExpPoly`. -/
noncomputable def psiStateTotalExpPoly {ι : Type*}
    (domSplit : Word ι → List ℕ → ℝ) (w : Word ι) :
    ((ℕ × List ℕ) →₀ ℂ) →ₗ[ℂ] ExpPoly :=
  Finsupp.lsum ℂ fun p ↦
    LinearMap.toSpanSingleton ℂ ExpPoly
      (((p.1.factorial : ℂ)⁻¹) • expBasis p.1 (domSplit w p.2))

theorem psiStateTotalExpPoly_single {ι : Type*}
    (domSplit : Word ι → List ℕ → ℝ) (w : Word ι) (k : ℕ) (ms : List ℕ) (c : ℂ) :
    psiStateTotalExpPoly domSplit w (Finsupp.single (k, ms) c) =
      (c / (k.factorial : ℂ)) • expBasis k (domSplit w ms) := by
  simp only [psiStateTotalExpPoly, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, smul_smul,
    div_eq_mul_inv]

private lemma sum_psiStateToExpPoly_eq_total {ι : Type*}
    (domSplit : Word ι → List ℕ → ℝ) (w : Word ι) (M : ℕ)
    (st : (ℕ × List ℕ) →₀ ℂ) (hst : ∀ p ∈ st.support, p.1 ≤ M) :
    ∑ m ∈ Finset.range (M + 1), psiStateToExpPoly domSplit w m false st =
      psiStateTotalExpPoly domSplit w st := by
  have hstSum : st = ∑ p ∈ st.support, Finsupp.single p (st p) := by
    conv_lhs => rw [← Finsupp.sum_single st]
    rfl
  conv_lhs => rw [hstSum]
  conv_rhs => rw [hstSum]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases p with ⟨k, ms⟩
  rw [psiStateTotalExpPoly_single]
  have hle : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hst _ hp))
  calc
    ∑ m ∈ Finset.range (M + 1),
        psiStateToExpPoly domSplit w m false (Finsupp.single (k, ms) (st (k, ms)))
      = ∑ m ∈ Finset.range (M + 1),
          if k = m then (st (k, ms) / (m.factorial : ℂ)) • expBasis m (domSplit w ms) else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [psiStateToExpPoly_single]; simp
    _ = (st (k, ms) / (k.factorial : ℂ)) • expBasis k (domSplit w ms) := by
          simp [hle]

/-- Exponential-polynomial normal-form character $\Psi_{m,a}(w) \in \mathcal{C}$ for a splitting
`(domSplit, lowSplit)`, operator weight `μ`, Taylor order `r`, degree `m`, and boundary flag
`a : Bool` (`false` for $a = 0$, `true` for $a = 1$). -/
noncomputable def psiExpPoly {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (w : Word ι) : ExpPoly :=
  if w = [] then 0
  else psiStateToExpPoly domSplit w m a (psiState domSplit lowSplit μ r w)

@[simp]
theorem psiExpPoly_nil {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) :
    psiExpPoly domSplit lowSplit μ r m a [] = 0 := by simp [psiExpPoly]

theorem psiExpPoly_def {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (w : Word ι) :
    psiExpPoly domSplit lowSplit μ r m a w =
      if w = [] then 0
      else psiStateToExpPoly domSplit w m a (psiState domSplit lowSplit μ r w) := by rfl

private lemma finsupp_eq_sum_single {α β : Type*} [AddCommMonoid β] (f : α →₀ β) :
    f = ∑ p ∈ f.support, Finsupp.single p (f p) := by
  conv_lhs => rw [← Finsupp.sum_single f]
  rfl

theorem psiExpPoly_eq_zero_of_gt {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {r m : ℕ} (a : Bool) {w : Word ι} (hm : r + w.length < m) :
    psiExpPoly domSplit lowSplit μ r m a w = 0 := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [psiExpPoly, ite_eq_right hw, finsupp_eq_sum_single (psiState domSplit lowSplit μ r w),
      map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases p with ⟨k, ms⟩
    have hle := (psiState_support_invariants domSplit lowSplit μ r w hp).1
    rw [psiStateToExpPoly_single, ite_eq_right (by omega)]

/-- Evaluated normal-form character $\Psi_{m,a}(w)(t) \in \mathbb{C}$. -/
noncomputable def psiVal {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (w : Word ι) (t : ℝ) : ℂ :=
  evalExpPoly t (psiExpPoly domSplit lowSplit μ r m a w)

theorem psiVal_def {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (w : Word ι) (t : ℝ) :
    psiVal domSplit lowSplit μ r m a w t =
      evalExpPoly t (psiExpPoly domSplit lowSplit μ r m a w) := by rfl

@[simp]
theorem psiVal_nil {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (t : ℝ) :
    psiVal domSplit lowSplit μ r m a [] t = 0 := by simp [psiVal_def]

theorem psiVal_eq_zero_of_gt {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {r m : ℕ} (a : Bool) {w : Word ι} (hm : r + w.length < m) (t : ℝ) :
    psiVal domSplit lowSplit μ r m a w t = 0 := by
  simp [psiVal_def, psiExpPoly_eq_zero_of_gt domSplit lowSplit μ a hm]

/-- For `m ≠ 0`, the boundary flag `a` has no effect on `psiExpPoly`. -/
theorem psiExpPoly_of_ne_zero {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) {m : ℕ} (hm : m ≠ 0) (a : Bool) (w : Word ι) :
    psiExpPoly domSplit lowSplit μ r m a w = psiExpPoly domSplit lowSplit μ r m false w := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [psiExpPoly, psiExpPoly, ite_eq_right hw, ite_eq_right hw]
    have hfn : psiStateToExpPoly domSplit w m a = psiStateToExpPoly domSplit w m false := by
      ext ⟨k, ms⟩; simp [psiStateToExpPoly, hm]
    rw [hfn]

/-- For `m ≠ 0`, `psiVal` vanishes at `t = 0`. -/
theorem psiVal_zero_of_ne_zero {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) {m : ℕ} (hm : m ≠ 0) (a : Bool) (w : Word ι) :
    psiVal domSplit lowSplit μ r m a w 0 = 0 := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [psiVal_def, psiExpPoly, ite_eq_right hw,
      finsupp_eq_sum_single (psiState domSplit lowSplit μ r w), map_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rcases p with ⟨k, ms⟩
    rw [psiStateToExpPoly_single]
    by_cases hkm : k = m
    · subst hkm
      rw [ite_eq_left rfl, ite_eq_right (fun h ↦ hm h.2), sub_zero, map_smul,
        evalExpPoly_expBasis, Complex.ofReal_zero, zero_pow hm]
      simp
    · rw [ite_eq_right hkm, map_zero]

/-- At `m = 0`, `a = true` subtracts the `t = 0` value of `psiVal ... 0 false`. -/
theorem psiVal_zero_true_eq_sub {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (w : Word ι) (t : ℝ) :
    psiVal domSplit lowSplit μ r 0 true w t =
      psiVal domSplit lowSplit μ r 0 false w t - psiVal domSplit lowSplit μ r 0 false w 0 := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [psiVal_def, psiVal_def, psiVal_def, psiExpPoly, psiExpPoly, ite_eq_right hw,
      ite_eq_right hw, finsupp_eq_sum_single (psiState domSplit lowSplit μ r w),
      map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨k, ms⟩
    rw [psiStateToExpPoly_single, psiStateToExpPoly_single]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true, ite_false, true_and, Bool.false_eq_true, false_and, sub_zero, map_smul,
        map_sub, evalExpPoly_expBasis, expBasis_zero_zero, map_one, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_mul, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        smul_eq_mul]
      ring
    · rw [ite_eq_right hk0, ite_eq_right hk0]
      simp

@[simp]
theorem psiVal_zero_true_at_zero {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (w : Word ι) :
    psiVal domSplit lowSplit μ r 0 true w 0 = 0 := by
  rw [psiVal_zero_true_eq_sub, sub_self]

/-- Formal derivative of `psiExpPoly` is independent of the boundary flag `a`. -/
theorem derivExpPoly_psiExpPoly_indep_a {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (w : Word ι) :
    derivExpPoly (psiExpPoly domSplit lowSplit μ r m a w) =
      derivExpPoly (psiExpPoly domSplit lowSplit μ r m false w) := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [psiExpPoly, psiExpPoly, ite_eq_right hw, ite_eq_right hw,
      finsupp_eq_sum_single (psiState domSplit lowSplit μ r w), map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨k, ms⟩
    rw [psiStateToExpPoly_single, psiStateToExpPoly_single]
    by_cases hkm : k = m
    · have hfalse : (if false = true ∧ m = 0 then expBasis 0 0 else (0 : ExpPoly)) = 0 :=
        ite_eq_right (by simp)
      rw [ite_eq_left hkm, ite_eq_left hkm, hfalse, sub_zero]
      by_cases ha : a = true ∧ m = 0
      · rw [ite_eq_left ha, map_smul, map_smul, map_sub, expBasis_zero_zero]
        have hd1 : derivExpPoly (1 : ExpPoly) = 0 := by
          change derivExpPoly (AddMonoidAlgebra.single (0, 0) (1 : ℂ)) = 0
          simp
        rw [hd1, sub_zero]
      · rw [ite_eq_right ha, sub_zero]
    · rw [ite_eq_right hkm, ite_eq_right hkm]

/-- Fundamental theorem of calculus for `m = 0`: integrating $\partial_t \Psi_{0,0}(w)$ from `0`
to `t` yields $\Psi_{0,1}(w)(t)$. -/
theorem integral_deriv_psiVal_zero {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (w : Word ι) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, evalExpPoly s (derivExpPoly (psiExpPoly domSplit lowSplit μ r 0 false w)) =
      psiVal domSplit lowSplit μ r 0 true w t := by
  rw [psiVal_zero_true_eq_sub, psiVal_def, psiVal_def]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_evalExpPoly _ s)
    ((continuous_evalExpPoly _).intervalIntegrable 0 t)

/-- Fundamental theorem of calculus for `m ≠ 0`: integrating $\partial_t \Psi_{m,0}(w)$ from `0`
to `t` yields $\Psi_{m,0}(w)(t)$. -/
theorem integral_deriv_psiVal_of_ne_zero {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) {m : ℕ} (hm : m ≠ 0) (w : Word ι) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, evalExpPoly s (derivExpPoly (psiExpPoly domSplit lowSplit μ r m false w)) =
      psiVal domSplit lowSplit μ r m false w t := by
  have h0 : evalExpPoly 0 (psiExpPoly domSplit lowSplit μ r m false w) = 0 :=
    psiVal_zero_of_ne_zero domSplit lowSplit μ r hm false w
  rw [psiVal_def, ← sub_zero (evalExpPoly t _), ← h0]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_evalExpPoly _ s)
    ((continuous_evalExpPoly _).intervalIntegrable 0 t)

/-- Intermediate exponential-polynomial character $\Psi_m(w) \in \mathcal{C}$ (using the repaired
single-letter sign $-i |\nabla|^\alpha(T) \mathbf{1}_{m=0} e^{it\mathscr{F}(T)}$). -/
noncomputable def psiIntermExpPoly {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) : Word ι → ExpPoly
  | [] => 0
  | [T] =>
      if m = 0 then (-Complex.I * μ T.rootLabel.2 T.rootFreq) • expBasis 0 (ωLetter T) else 0
  | T :: T' :: w' =>
      (Complex.I * μ T.rootLabel.2 T.rootFreq) •
        (expBasis 0 (ωLetter T) * psiExpPoly domSplit lowSplit μ r m false (T' :: w'))

@[simp]
theorem psiIntermExpPoly_nil {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) :
    psiIntermExpPoly ωLetter domSplit lowSplit μ r m [] = 0 := by rfl

theorem psiIntermExpPoly_singleton {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (T : DecTree ι) :
    psiIntermExpPoly ωLetter domSplit lowSplit μ r m [T] =
      if m = 0 then
        (-Complex.I * μ T.rootLabel.2 T.rootFreq) • expBasis 0 (ωLetter T)
      else 0 := by rfl

theorem psiIntermExpPoly_cons_cons {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (T T' : DecTree ι) (w' : Word ι) :
    psiIntermExpPoly ωLetter domSplit lowSplit μ r m (T :: T' :: w') =
      (Complex.I * μ T.rootLabel.2 T.rootFreq) •
        (expBasis 0 (ωLetter T) * psiExpPoly domSplit lowSplit μ r m false (T' :: w')) := by rfl

theorem psiIntermExpPoly_cons_eq {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (hdomNil : domSplit [] [] = 0)
    (r m : ℕ) (T : DecTree ι) (w : Word ι) :
    psiIntermExpPoly ωLetter domSplit lowSplit μ r m (T :: w) =
      (Complex.I * μ T.rootLabel.2 T.rootFreq) •
        (expBasis 0 (ωLetter T) *
          psiStateToExpPoly domSplit w m false (psiState domSplit lowSplit μ r w)) := by
  cases w with
  | nil =>
    rw [psiIntermExpPoly_singleton, psiState_nil, psiStateToExpPoly_single]
    by_cases hm : m = 0
    · subst hm
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by simp), sub_zero, hdomNil,
        mul_smul_comm, expBasis_mul_expBasis, zero_add, add_zero, smul_smul]
      simp [neg_mul]
    · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm), mul_zero, smul_zero]
  | cons T' w' =>
    rw [psiIntermExpPoly_cons_cons, psiExpPoly, ite_eq_right (List.cons_ne_nil _ _)]

/-- Evaluated intermediate character $\Psi_m(w)(t) \in \mathbb{C}$. -/
noncomputable def psiInterm {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (w : Word ι) (t : ℝ) : ℂ :=
  evalExpPoly t (psiIntermExpPoly ωLetter domSplit lowSplit μ r m w)

theorem psiInterm_def {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (w : Word ι) (t : ℝ) :
    psiInterm ωLetter domSplit lowSplit μ r m w t =
      evalExpPoly t (psiIntermExpPoly ωLetter domSplit lowSplit μ r m w) := by rfl

@[simp]
theorem psiInterm_nil {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (t : ℝ) :
    psiInterm ωLetter domSplit lowSplit μ r m [] t = 0 := by simp [psiInterm_def]

theorem psiInterm_singleton {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (T : DecTree ι) (t : ℝ) :
    psiInterm ωLetter domSplit lowSplit μ r m [T] t =
      if m = 0 then
        -Complex.I * μ T.rootLabel.2 T.rootFreq *
          Complex.exp (Complex.I * (t : ℂ) * (ωLetter T : ℂ))
      else 0 := by
  rw [psiInterm_def, psiIntermExpPoly_singleton]
  split_ifs <;> simp

theorem psiInterm_cons_of_ne_nil {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (T : DecTree ι) {w : Word ι} (hw : w ≠ [])
    (t : ℝ) :
    psiInterm ωLetter domSplit lowSplit μ r m (T :: w) t =
      Complex.I * μ T.rootLabel.2 T.rootFreq *
        Complex.exp (Complex.I * (t : ℂ) * (ωLetter T : ℂ)) *
        psiVal domSplit lowSplit μ r m false w t := by
  cases w with
  | nil => exact absurd rfl hw
  | cons T' w' =>
    simp [psiInterm_def, psiIntermExpPoly_cons_cons, psiVal_def, mul_assoc]

/-- Linear lift of `psiExpPoly` to `WordAlg ι`. -/
noncomputable def psiExpPolyLin {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) : WordAlg ι →ₗ[ℂ] ExpPoly :=
  liftWordLin (psiExpPoly domSplit lowSplit μ r m a)

@[simp]
theorem psiExpPolyLin_wordBasis {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (w : Word ι) :
    psiExpPolyLin domSplit lowSplit μ r m a (wordBasis w) =
      psiExpPoly domSplit lowSplit μ r m a w := by simp [psiExpPolyLin]

/-- Linear lift of `psiVal` at time `t` to `WordAlg ι`. -/
noncomputable def psiValLin {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (t : ℝ) : WordAlg ι →ₗ[ℂ] ℂ :=
  liftWordLin fun w ↦ psiVal domSplit lowSplit μ r m a w t

@[simp]
theorem psiValLin_wordBasis {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) (t : ℝ) (w : Word ι) :
    psiValLin domSplit lowSplit μ r m a t (wordBasis w) =
      psiVal domSplit lowSplit μ r m a w t := by simp [psiValLin]

/-- Linear lift of `psiIntermExpPoly` to `WordAlg ι`. -/
noncomputable def psiIntermExpPolyLin {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) : WordAlg ι →ₗ[ℂ] ExpPoly :=
  liftWordLin (psiIntermExpPoly ωLetter domSplit lowSplit μ r m)

@[simp]
theorem psiIntermExpPolyLin_wordBasis {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (w : Word ι) :
    psiIntermExpPolyLin ωLetter domSplit lowSplit μ r m (wordBasis w) =
      psiIntermExpPoly ωLetter domSplit lowSplit μ r m w := by simp [psiIntermExpPolyLin]

/-- Linear lift of `psiInterm` at time `t` to `WordAlg ι`. -/
noncomputable def psiIntermLin {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (t : ℝ) : WordAlg ι →ₗ[ℂ] ℂ :=
  liftWordLin fun w ↦ psiInterm ωLetter domSplit lowSplit μ r m w t

@[simp]
theorem psiIntermLin_wordBasis {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (r m : ℕ) (t : ℝ) (w : Word ι) :
    psiIntermLin ωLetter domSplit lowSplit μ r m t (wordBasis w) =
      psiInterm ωLetter domSplit lowSplit μ r m w t := by simp [psiIntermLin]

/-- Bridge theorem equating the sum over `0 ≤ m ≤ M` of `psiExpPoly ... false w` to
`psiStateTotalExpPoly` whenever `r + w.length ≤ M`. -/
theorem sum_psiExpPoly_eq_stateTotal {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    {r M : ℕ} {w : Word ι} (hM : r + w.length ≤ M) (hw : w ≠ []) :
    (∑ m ∈ Finset.range (M + 1), psiExpPoly domSplit lowSplit μ r m false w) =
      psiStateTotalExpPoly domSplit w (psiState domSplit lowSplit μ r w) := by
  have h1 : ∀ m ∈ Finset.range (M + 1),
      psiExpPoly domSplit lowSplit μ r m false w =
        psiStateToExpPoly domSplit w m false (psiState domSplit lowSplit μ r w) := by
    intro m _; rw [psiExpPoly, ite_eq_right hw]
  rw [Finset.sum_congr rfl h1]
  exact sum_psiStateToExpPoly_eq_total domSplit w M _ fun p hp ↦
    (psiState_support_invariants domSplit lowSplit μ r w hp).1.trans hM

/-- Bridge theorem equating `∑ m ∈ Finset.range (M + 1), psiIntermExpPoly ... (T :: w)` to the
`psiStateTotalExpPoly` expression on `w`. -/
theorem sum_psiIntermExpPoly_eq_stateTotal {ι : Type*}
    (ωLetter : DecTree ι → ℝ) (domSplit lowSplit : Word ι → List ℕ → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (hdomNil : domSplit [] [] = 0)
    {r M : ℕ} (T : DecTree ι) (w : Word ι) (hM : r + w.length ≤ M) :
    (∑ m ∈ Finset.range (M + 1), psiIntermExpPoly ωLetter domSplit lowSplit μ r m (T :: w)) =
      (Complex.I * μ T.rootLabel.2 T.rootFreq) •
        (expBasis 0 (ωLetter T) *
          psiStateTotalExpPoly domSplit w (psiState domSplit lowSplit μ r w)) := by
  have hcongr : ∀ m ∈ Finset.range (M + 1),
      psiIntermExpPoly ωLetter domSplit lowSplit μ r m (T :: w) =
        (Complex.I * μ T.rootLabel.2 T.rootFreq) •
          (expBasis 0 (ωLetter T) *
            psiStateToExpPoly domSplit w m false (psiState domSplit lowSplit μ r w)) :=
    fun m _ ↦ psiIntermExpPoly_cons_eq ωLetter domSplit lowSplit μ hdomNil r m T w
  rw [Finset.sum_congr rfl hcongr, ← Finset.smul_sum, ← Finset.mul_sum,
    sum_psiStateToExpPoly_eq_total domSplit w M _ fun p hp ↦
      (psiState_support_invariants domSplit lowSplit μ r w hp).1.trans hM]

/-! ### 3. Explicit closed-form trajectory sum matching `\eqref{Psi_m_ell}` -/

/-- Final monomial weight $m_{|w|+1}$ determined by right-to-left step lists `(ps, qs)`. -/
def trajEnd : List ℕ → List ℤ → ℕ
  | [], [] => 0
  | p :: ps, q :: qs => ((trajEnd ps qs : ℤ) + (p : ℤ) - q).toNat
  | _, _ => 0

@[simp] theorem trajEnd_nil : trajEnd [] [] = 0 := by rfl

theorem trajEnd_cons (p : ℕ) (ps : List ℕ) (q : ℤ) (qs : List ℤ) :
    trajEnd (p :: ps) (q :: qs) = ((trajEnd ps qs : ℤ) + (p : ℤ) - q).toNat := by rfl

/-- Right-to-left weight history $\hat{m} = [m_{|w|}, \dots, m_1]$ (`m_1 = 0`) determined by
`(ps, qs)`. -/
def trajWeights : List ℕ → List ℤ → List ℕ
  | [], [] => []
  | _ :: ps, _ :: qs => trajEnd ps qs :: trajWeights ps qs
  | _, _ => []

@[simp] theorem trajWeights_nil : trajWeights [] [] = [] := by rfl

theorem trajWeights_cons (p : ℕ) (ps : List ℕ) (q : ℤ) (qs : List ℤ) :
    trajWeights (p :: ps) (q :: qs) = trajEnd ps qs :: trajWeights ps qs := by rfl

/-- Finite set of all admissible step-index trajectories `(ps, qs)` on a word `w` at order `r`. -/
noncomputable def validTrajs {ι : Type*} (domSplit : Word ι → List ℕ → ℝ) (r : ℕ) :
    Word ι → Finset (List ℕ × List ℤ)
  | [] => {([], [])}
  | T :: w => by
      classical
      exact (validTrajs domSplit r w).biUnion fun pq ↦
        let m := trajEnd pq.1 pq.2
        let ms := m :: trajWeights pq.1 pq.2
        (Finset.range (r + w.length - m + 1)).biUnion fun p ↦
          if domSplit (T :: w) ms = 0 then
            {(p :: pq.1, (-1 : ℤ) :: pq.2)}
          else
            (Finset.range (m + p + 1)).image fun q : ℕ ↦ (p :: pq.1, (q : ℤ) :: pq.2)

@[simp]
theorem validTrajs_nil {ι : Type*} (domSplit : Word ι → List ℕ → ℝ) (r : ℕ) :
    validTrajs domSplit r [] = {([], [])} := by rfl

theorem validTrajs_cons {ι : Type*} (domSplit : Word ι → List ℕ → ℝ) (r : ℕ)
    (T : DecTree ι) (w : Word ι) :
    validTrajs domSplit r (T :: w) = by
      classical
      exact (validTrajs domSplit r w).biUnion fun pq ↦
        let m := trajEnd pq.1 pq.2
        let ms := m :: trajWeights pq.1 pq.2
        (Finset.range (r + w.length - m + 1)).biUnion fun p ↦
          if domSplit (T :: w) ms = 0 then
            {(p :: pq.1, (-1 : ℤ) :: pq.2)}
          else
            (Finset.range (m + p + 1)).image fun q : ℕ ↦ (p :: pq.1, (q : ℤ) :: pq.2) := by rfl

/-- Product of single-step factors along a trajectory `(ps, qs)` on a word `w`. -/
noncomputable def trajProd {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ) :
    Word ι → List ℕ → List ℤ → ℂ
  | [], _, _ => 1
  | T :: w, p :: ps, q :: qs =>
      psiStepFactor domSplit lowSplit μ T w (trajEnd ps qs) (trajWeights ps qs) p q *
        trajProd domSplit lowSplit μ w ps qs
  | _ :: _, _, _ => 0

@[simp]
theorem trajProd_nil {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (ps : List ℕ) (qs : List ℤ) :
    trajProd domSplit lowSplit μ [] ps qs = 1 := by rfl

theorem trajProd_cons {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (T : DecTree ι) (w : Word ι) (p : ℕ) (ps : List ℕ) (q : ℤ) (qs : List ℤ) :
    trajProd domSplit lowSplit μ (T :: w) (p :: ps) (q :: qs) =
      psiStepFactor domSplit lowSplit μ T w (trajEnd ps qs) (trajWeights ps qs) p q *
        trajProd domSplit lowSplit μ w ps qs := by rfl

/-- Admissible trajectories satisfy `m_{j+1} = ∑_{ℓ ≤ j} (p_ℓ - q_ℓ)` and `m_{|w|+1} ≤ r + |w|`. -/
theorem validTrajs_invariants {ι : Type*} (domSplit : Word ι → List ℕ → ℝ) (r : ℕ) (w : Word ι)
    {pq : List ℕ × List ℤ} (hpq : pq ∈ validTrajs domSplit r w) :
    pq.1.length = w.length ∧ pq.2.length = w.length ∧
      (trajWeights pq.1 pq.2).length = w.length ∧ trajEnd pq.1 pq.2 ≤ r + w.length ∧
      (trajEnd pq.1 pq.2 : ℤ) = (pq.1.map (fun n : ℕ ↦ (n : ℤ))).sum - pq.2.sum := by
  classical
  induction w generalizing pq with
  | nil =>
    rw [validTrajs_nil, Finset.mem_singleton] at hpq
    subst hpq; simp
  | cons T w ih =>
    unfold validTrajs at hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨pq', hpq', hmem⟩
    obtain ⟨hl1, hl2, hlw, hle, hsum⟩ := ih hpq'
    rcases Finset.mem_biUnion.mp hmem with ⟨p, hp, hq⟩
    have hp' : p ≤ r + w.length - trajEnd pq'.1 pq'.2 := by
      have := Finset.mem_range.mp hp; omega
    split_ifs at hq with hdom
    · rw [Finset.mem_singleton] at hq
      subst hq
      have hte : trajEnd (p :: pq'.1) ((-1 : ℤ) :: pq'.2) = trajEnd pq'.1 pq'.2 + p + 1 := by
        rw [trajEnd_cons]; omega
      refine ⟨by simp [hl1], by simp [hl2], by simp [trajWeights_cons, hlw],
        by simp [hte]; omega, ?_⟩
      simp only [hte, List.map_cons, List.sum_cons]
      omega
    · rcases Finset.mem_image.mp hq with ⟨q, hq', rfl⟩
      have hqle : q ≤ trajEnd pq'.1 pq'.2 + p := by
        have := Finset.mem_range.mp hq'; omega
      have hte : trajEnd (p :: pq'.1) ((q : ℤ) :: pq'.2) = trajEnd pq'.1 pq'.2 + p - q := by
        rw [trajEnd_cons]; omega
      refine ⟨by simp [hl1], by simp [hl2], by simp [trajWeights_cons, hlw],
        by simp [hte]; omega, ?_⟩
      simp only [hte, List.map_cons, List.sum_cons]
      omega

/-- Equivalence between the recursive `psiState` and the negative sum over all `validTrajs`. -/
theorem psiState_eq_neg_sum_validTrajs {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (w : Word ι) :
    psiState domSplit lowSplit μ r w =
      - ∑ pq ∈ validTrajs domSplit r w,
          Finsupp.single (trajEnd pq.1 pq.2, trajWeights pq.1 pq.2)
            (trajProd domSplit lowSplit μ w pq.1 pq.2) := by
  classical
  induction w with
  | nil => simp [psiState_nil]
  | cons T w ih =>
    change psiStepLin domSplit lowSplit μ r T w (psiState domSplit lowSplit μ r w) = _
    rw [ih, map_neg, map_sum]
    congr 1
    have hdisj1 : Set.PairwiseDisjoint (validTrajs domSplit r w : Set (List ℕ × List ℤ))
        fun pq ↦
          let m := trajEnd pq.1 pq.2
          let ms := m :: trajWeights pq.1 pq.2
          (Finset.range (r + w.length - m + 1)).biUnion fun p ↦
            if domSplit (T :: w) ms = 0 then {(p :: pq.1, (-1 : ℤ) :: pq.2)}
            else (Finset.range (m + p + 1)).image fun q : ℕ ↦ (p :: pq.1, (q : ℤ) :: pq.2) := by
      intro pq₁ _ pq₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_biUnion.mp hx₁ with ⟨p₁, _, h₁⟩
      rcases Finset.mem_biUnion.mp hx₂ with ⟨p₂, _, h₂⟩
      have ht1 : (x.1.tail, x.2.tail) = pq₁ := by
        split_ifs at h₁
        · rw [Finset.mem_singleton] at h₁; subst h₁; rfl
        · rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩; rfl
      have ht2 : (x.1.tail, x.2.tail) = pq₂ := by
        split_ifs at h₂
        · rw [Finset.mem_singleton] at h₂; subst h₂; rfl
        · rcases Finset.mem_image.mp h₂ with ⟨_, _, rfl⟩; rfl
      exact hne (ht1.symm.trans ht2)
    conv_rhs => unfold validTrajs
    rw [Finset.sum_biUnion hdisj1]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hmle : trajEnd pq.1 pq.2 ≤ r + w.length :=
      (validTrajs_invariants domSplit r w hpq).2.2.2.1
    rw [psiStepLin_single, psiStepBasis_of_le domSplit lowSplit μ hmle, Finset.smul_sum]
    have hdisj2 : Set.PairwiseDisjoint
        (Finset.range (r + w.length - trajEnd pq.1 pq.2 + 1) : Set ℕ) fun p ↦
          if domSplit (T :: w) (trajEnd pq.1 pq.2 :: trajWeights pq.1 pq.2) = 0 then
            {(p :: pq.1, (-1 : ℤ) :: pq.2)}
          else
            (Finset.range (trajEnd pq.1 pq.2 + p + 1)).image fun q : ℕ ↦
              (p :: pq.1, (q : ℤ) :: pq.2) := by
      intro p₁ _ p₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      have hh1 : x.1.head? = some p₁ := by
        split_ifs at hx₁
        · rw [Finset.mem_singleton] at hx₁; subst hx₁; rfl
        · rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩; rfl
      have hh2 : x.1.head? = some p₂ := by
        split_ifs at hx₂
        · rw [Finset.mem_singleton] at hx₂; subst hx₂; rfl
        · rcases Finset.mem_image.mp hx₂ with ⟨_, _, rfl⟩; rfl
      exact hne (Option.some.inj (hh1.symm.trans hh2))
    rw [Finset.sum_biUnion hdisj2]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hdom
    · rw [Finset.sum_singleton, Finsupp.smul_single, smul_eq_mul, trajProd_cons, trajWeights_cons]
      have hte : trajEnd (p :: pq.1) ((-1 : ℤ) :: pq.2) = trajEnd pq.1 pq.2 + p + 1 := by
        rw [trajEnd_cons]; omega
      rw [hte, mul_comm]
    · rw [Finset.smul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqle : q ≤ trajEnd pq.1 pq.2 + p := by
          have := Finset.mem_range.mp hq; omega
        rw [Finsupp.smul_single, smul_eq_mul, trajProd_cons, trajWeights_cons]
        have hte : trajEnd (p :: pq.1) ((q : ℤ) :: pq.2) = trajEnd pq.1 pq.2 + p - q := by
          rw [trajEnd_cons]; omega
        rw [hte, mul_comm]
      · intro q₁ _ q₂ _ heq
        have h := congrArg (fun x : List ℕ × List ℤ ↦ x.2.head?) heq
        simp only [List.head?_cons, Option.some.injEq, Nat.cast_inj] at h
        exact h

/-- Explicit closed-form trajectory sum for $\Psi_{m,a}(w)(t)$ matching `\eqref{Psi_m_ell}`. -/
theorem psiVal_eq_sum_validTrajs {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r m : ℕ) (a : Bool) {w : Word ι} (hw : w ≠ []) (t : ℝ) :
    psiVal domSplit lowSplit μ r m a w t =
      - ((t : ℂ) ^ m / (m.factorial : ℂ)) *
        ∑ pq ∈ (validTrajs domSplit r w).filter (fun pq ↦ trajEnd pq.1 pq.2 = m),
          trajProd domSplit lowSplit μ w pq.1 pq.2 *
            (Complex.exp (Complex.I * (t : ℂ) * (domSplit w (trajWeights pq.1 pq.2) : ℂ)) -
              if a ∧ m = 0 then 1 else 0) := by
  classical
  rw [psiVal_def, psiExpPoly, ite_eq_right hw, psiState_eq_neg_sum_validTrajs, map_neg, map_sum,
    map_neg, map_sum, Finset.sum_filter, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [psiStateToExpPoly_single]
  by_cases hte : trajEnd pq.1 pq.2 = m
  · rw [ite_eq_left hte, ite_eq_left hte]
    by_cases ha : a = true ∧ m = 0
    · rw [ite_eq_left ha, ite_eq_left ha]
      simp only [map_smul, map_sub, evalExpPoly_expBasis, expBasis_zero_zero, map_one, smul_eq_mul,
        ha.2, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    · rw [ite_eq_right ha, ite_eq_right ha]
      simp only [map_smul, sub_zero, evalExpPoly_expBasis, smul_eq_mul]
      ring
  · rw [ite_eq_right hte, ite_eq_right hte, map_zero, mul_zero]

/-! ### 4. Adaptive and non-adaptive instantiations -/

/-- Evaluated regularity-adaptive dominant phase $\mathscr{F}_{\mathrm{dom}}^{n,r}(w, m)$. -/
noncomputable def adaptiveDomEval {ι : Type*} {d : ℕ} (n : ℕ) (r : ℤ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (w : Word ι) (ms : List ℕ) : ℝ :=
  evalFreqPoly κ (adaptWordDom n r αOrd (treePhase P) w ms)

theorem adaptiveDomEval_def {ι : Type*} {d : ℕ} (n : ℕ) (r : ℤ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (w : Word ι) (ms : List ℕ) :
    adaptiveDomEval n r αOrd P κ w ms =
      evalFreqPoly κ (adaptWordDom n r αOrd (treePhase P) w ms) := by rfl

/-- Evaluated regularity-adaptive lower phase $\mathscr{F}_{\mathrm{low}}^{n,r}(w, m)$. -/
noncomputable def adaptiveLowEval {ι : Type*} {d : ℕ} (n : ℕ) (r : ℤ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (w : Word ι) (ms : List ℕ) : ℝ :=
  evalFreqPoly κ (adaptWordLow n r αOrd (treePhase P) w ms)

theorem adaptiveLowEval_def {ι : Type*} {d : ℕ} (n : ℕ) (r : ℤ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (w : Word ι) (ms : List ℕ) :
    adaptiveLowEval n r αOrd P κ w ms =
      evalFreqPoly κ (adaptWordLow n r αOrd (treePhase P) w ms) := by rfl

@[simp]
theorem adaptiveDomEval_nil {ι : Type*} {d : ℕ} (n : ℕ) (r : ℤ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ) (ms : List ℕ) :
    adaptiveDomEval n r αOrd P κ [] ms = 0 := by simp [adaptiveDomEval]

@[simp]
theorem adaptiveDomEval_add_adaptiveLowEval {ι : Type*} {d : ℕ} (n : ℕ) (r : ℤ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (T : DecTree ι) (w : Word ι) (m : ℕ) (ms : List ℕ) :
    adaptiveDomEval n r αOrd P κ (T :: w) (m :: ms) +
        adaptiveLowEval n r αOrd P κ (T :: w) (m :: ms) =
      evalFreqPoly κ (treePhase P T) + adaptiveDomEval n r αOrd P κ w ms := by
  simp only [adaptiveDomEval, adaptiveLowEval, ← map_add, adaptWordDom_add_adaptWordLow_cons]

/-- Regularity-adaptive exponential-polynomial character $\Psi^{n,r}_{m,a}(w)$. -/
noncomputable def adaptPsiExpPoly {ι : Type*} {d : ℕ} (n r : ℕ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) : ExpPoly :=
  psiExpPoly (adaptiveDomEval n (r : ℤ) αOrd P κ) (adaptiveLowEval n (r : ℤ) αOrd P κ) μ r m a w

theorem adaptPsiExpPoly_def {ι : Type*} {d : ℕ} (n r : ℕ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) :
    adaptPsiExpPoly n r αOrd P κ μ m a w =
      psiExpPoly (adaptiveDomEval n (r : ℤ) αOrd P κ)
        (adaptiveLowEval n (r : ℤ) αOrd P κ) μ r m a w := by rfl

/-- Evaluated regularity-adaptive character $\Psi^{n,r}_{m,a}(w)(t)$. -/
noncomputable def adaptPsiVal {ι : Type*} {d : ℕ} (n r : ℕ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) (t : ℝ) : ℂ :=
  psiVal (adaptiveDomEval n (r : ℤ) αOrd P κ) (adaptiveLowEval n (r : ℤ) αOrd P κ) μ r m a w t

theorem adaptPsiVal_def {ι : Type*} {d : ℕ} (n r : ℕ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) (t : ℝ) :
    adaptPsiVal n r αOrd P κ μ m a w t =
      psiVal (adaptiveDomEval n (r : ℤ) αOrd P κ)
        (adaptiveLowEval n (r : ℤ) αOrd P κ) μ r m a w t := by rfl

/-- Evaluated regularity-adaptive intermediate character $\Psi^{n,r}_m(w)(t)$. -/
noncomputable def adaptPsiInterm {ι : Type*} {d : ℕ} (n r : ℕ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (w : Word ι) (t : ℝ) : ℂ :=
  psiInterm (fun T ↦ evalFreqPoly κ (treePhase P T))
    (adaptiveDomEval n (r : ℤ) αOrd P κ) (adaptiveLowEval n (r : ℤ) αOrd P κ) μ r m w t

theorem adaptPsiInterm_def {ι : Type*} {d : ℕ} (n r : ℕ) (αOrd : ℝ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (w : Word ι) (t : ℝ) :
    adaptPsiInterm n r αOrd P κ μ m w t =
      psiInterm (fun T ↦ evalFreqPoly κ (treePhase P T))
        (adaptiveDomEval n (r : ℤ) αOrd P κ) (adaptiveLowEval n (r : ℤ) αOrd P κ) μ r m w t := by
  rfl

/-- Evaluated non-adaptive dominant phase $\mathscr{F}_{\mathrm{dom}}(w)$. -/
noncomputable def nonAdaptDomEval {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (w : Word ι) (_ : List ℕ) : ℝ :=
  evalFreqPoly κ (wordDom (treePhase P) w)

/-- Evaluated non-adaptive lower phase $\mathscr{F}_{\mathrm{low}}(w)$. -/
noncomputable def nonAdaptLowEval {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (w : Word ι) (_ : List ℕ) : ℝ :=
  evalFreqPoly κ (wordLow (treePhase P) w)

@[simp]
theorem nonAdaptDomEval_nil {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ) (ms : List ℕ) :
    nonAdaptDomEval P κ [] ms = 0 := by simp [nonAdaptDomEval]

@[simp]
theorem nonAdaptDomEval_add_nonAdaptLowEval {ι : Type*} {d : ℕ}
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (T : DecTree ι) (w : Word ι) (m : ℕ) (ms : List ℕ) :
    nonAdaptDomEval P κ (T :: w) (m :: ms) + nonAdaptLowEval P κ (T :: w) (m :: ms) =
      evalFreqPoly κ (treePhase P T) + nonAdaptDomEval P κ w ms := by
  simp only [nonAdaptDomEval, nonAdaptLowEval, ← map_add, wordDom_add_wordLow_cons]

/-- Non-adaptive normal-form character $\Psi^r_{m,a}(w)$ in `ExpPoly`. -/
noncomputable def nonAdaptPsiExpPoly {ι : Type*} {d : ℕ} (r : ℕ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) : ExpPoly :=
  psiExpPoly (nonAdaptDomEval P κ) (nonAdaptLowEval P κ) μ r m a w

theorem nonAdaptPsiExpPoly_def {ι : Type*} {d : ℕ} (r : ℕ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) :
    nonAdaptPsiExpPoly r P κ μ m a w =
      psiExpPoly (nonAdaptDomEval P κ) (nonAdaptLowEval P κ) μ r m a w := by rfl

/-- Evaluated non-adaptive normal-form character $\Psi^r_{m,a}(w)(t)$. -/
noncomputable def nonAdaptPsiVal {ι : Type*} {d : ℕ} (r : ℕ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) (t : ℝ) : ℂ :=
  psiVal (nonAdaptDomEval P κ) (nonAdaptLowEval P κ) μ r m a w t

theorem nonAdaptPsiVal_def {ι : Type*} {d : ℕ} (r : ℕ)
    (P : EdgeType → SymFreq ι → FreqPoly ι d) (κ : ι → Fin d → ℤ)
    (μ : EdgeParity → SymFreq ι → ℂ) (m : ℕ) (a : Bool) (w : Word ι) (t : ℝ) :
    nonAdaptPsiVal r P κ μ m a w t =
      psiVal (nonAdaptDomEval P κ) (nonAdaptLowEval P κ) μ r m a w t := by rfl

end Papers.arxiv_2511_07838
