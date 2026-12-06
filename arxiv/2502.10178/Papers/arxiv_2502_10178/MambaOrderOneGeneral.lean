module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.VocabMambaDefs
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Tactic.FinCases

/-!
# General-Vocabulary Order-1 MambaZero Representation Theorem (Theorem 1)

Formalizes the constructive proof of Theorem 1 (`theory.tex:40-46`, proof
`appendix.tex:124-154`) from `arXiv:2502.10178v2` for an arbitrary finite alphabet `Fin S`
(`0 < S`) using `MambaZeroVocabParams S (2 * S) 1 S 2`, together with its exact `S = 2` binary
specialization on `MambaZeroParams 4 1 2 2` under standard Lean axioms.

## Main declarations

- Explicit witness and parameter identities: `order1VocabWitness`, `order1VocabWitness_aParam`,
  `order1VocabWitness_convC_one_eq_zero`, `order1VocabWitness_delta`,
  `order1VocabWitness_decay`, `order1VocabWitness_b_zero`, `order1VocabWitness_b_succ`,
  `order1VocabWitness_c`.
- Closed forms and main theorems: `order1VocabWitness_state_entry`,
  `order1VocabWitness_output_even`, `order1VocabWitness_output_odd`, `order1VocabWitness_logit_eq`,
  `order1VocabWitness_prob_eq`, `mambaZeroVocab_represents_order1_laplacian`,
  `mambaZero_represents_order1_laplacian_exact`.

## Source correspondence

From `arXiv:2502.10178v2`:
- `theory.tex` (Theorem 1, `theory.tex:40-46`): exact order-`1` representation of the
  add-`β` Laplacian estimator with `N = S`, `d = 2S`, `e = 1`, `w = 2`, and `KL = 0`.
- `appendix.tex` (`Appendix C.2`, `appendix.tex:124-154`): explicit `2S`-dimensional
  interleaved embedding witness, hidden state accumulation, logit formula, and exact normalization.

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

/-! ### Explicit order-`1` witness over `Fin S` (`appendix.tex:126-135`) -/

/-- Explicit `MambaZeroVocabParams S (2 * S) 1 S 2` parameter witness for Theorem `thm:order1`
(`theory.tex:40-46`, `appendix.tex:124-154`). Token `i : Fin S` embeds at even coordinate `2 * i`,
`wX` shifts even coordinates `2 * i` to odd coordinates `2 * i + 1`, `wB` and `wC` project onto the
`S` even embedding coordinates, `convX` and `convC` retain lag `0`, `convB` retains lag `1`, and
`wL` places `β` on even coordinates and `1` on matching odd entries `(j, 2 * j + 1)`.
Note that `appendix.tex:134` informally writes `W_B, W_C = I_{S × S}` for the `S × (2 * S)`
coordinate projection onto the `S` even embedding coordinates, writes `D_X^{(1)} = 0` for
`D_B^{(1)} = 0`, and writes `e_i` for `e_j` in `appendix.tex:147`. -/
noncomputable def order1VocabWitness (S : ℕ) (β : ℝ) : MambaZeroVocabParams S (2 * S) 1 S 2 where
  emb i r := if r.1 = 2 * i.1 then 1 else 0
  wO := Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0
  aParam := 0
  wDelta := 0
  delta := Real.log (Real.exp 1 - 1)
  wX := Matrix.of fun r c ↦ if r.1 = c.1 + 1 ∧ c.1 % 2 = 0 then 1 else 0
  wB := Matrix.of fun r c ↦ if c.1 = 2 * r.1 then 1 else 0
  wC := Matrix.of fun r c ↦ if c.1 = 2 * r.1 then 1 else 0
  convX _ ℓ := if ℓ.1 = 0 then 1 else 0
  convB _ ℓ := if ℓ.1 = 1 then 1 else 0
  convC _ ℓ := if ℓ.1 = 0 then 1 else 0
  wL := Matrix.of fun j r ↦ if r.1 % 2 = 0 then β else if r.1 = 2 * j.1 + 1 then 1 else 0

/-- `order1VocabWitness` satisfies `aParam = 0` (`a_t = 1`). -/
lemma order1VocabWitness_aParam (S : ℕ) (β : ℝ) : (order1VocabWitness S β).aParam = 0 := by rfl

/-- `order1VocabWitness` satisfies `convC i ℓ = 0` at lag `ℓ = 1` (`w_C = 1`). -/
lemma order1VocabWitness_convC_one_eq_zero (S : ℕ) (β : ℝ) (i : Fin S) (ℓ : Fin 2)
    (hℓ : ℓ.1 = 1) : (order1VocabWitness S β).convC i ℓ = 0 := by
  dsimp only [order1VocabWitness]
  simp [hℓ]

/-! ### Selective vectors and state recurrence (`appendix.tex:136-143`) -/

/-- Step size `Δ_t = 1` for `order1VocabWitness` (`appendix.tex:126`). -/
lemma order1VocabWitness_delta (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ) :
    mambaZeroVocabDelta (order1VocabWitness S β) x s = 1 := by
  rw [mambaZeroVocabDelta_def]
  have hdot :
      dotProduct (order1VocabWitness S β).wDelta ((order1VocabWitness S β).emb (x s)) = 0 := by
    simp [order1VocabWitness, dotProduct]
  have hdel : (order1VocabWitness S β).delta = Real.log (Real.exp 1 - 1) := by rfl
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  rw [hdot, zero_add, hdel, Real.exp_log (sub_pos.mpr hexp), add_sub_cancel, Real.log_exp]

/-- State decay `a_t = 1` for `order1VocabWitness` (`appendix.tex:126`). -/
lemma order1VocabWitness_decay (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ) :
    mambaZeroVocabDecay (order1VocabWitness S β) x s = 1 := by
  rw [mambaZeroVocabDecay_def, order1VocabWitness_aParam]
  simp

private lemma order1VocabWitness_wX_mulVec (S : ℕ) (β : ℝ) (i : Fin S)
    (r : Fin (1 * (2 * S))) :
    (order1VocabWitness S β).wX.mulVec ((order1VocabWitness S β).emb i) r =
      if r.1 = 2 * i.1 + 1 then 1 else 0 := by
  rw [Matrix.mulVec, dotProduct]
  dsimp only [order1VocabWitness, Matrix.of_apply]
  have h2i : 2 * i.1 < 2 * S := by have := i.isLt; omega
  rw [Finset.sum_eq_single ⟨2 * i.1, h2i⟩]
  · have hmod : (2 * i.1) % 2 = 0 := Nat.mul_mod_right 2 i.1
    simp [hmod]
  · intro c _ hc
    have hne : c.1 ≠ 2 * i.1 := fun h ↦ hc (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma order1VocabWitness_wB_mulVec (S : ℕ) (β : ℝ) (i u : Fin S) :
    (order1VocabWitness S β).wB.mulVec ((order1VocabWitness S β).emb i) u =
      if i = u then 1 else 0 := by
  rw [Matrix.mulVec, dotProduct]
  dsimp only [order1VocabWitness, Matrix.of_apply]
  have h2i : 2 * i.1 < 2 * S := by have := i.isLt; omega
  rw [Finset.sum_eq_single ⟨2 * i.1, h2i⟩]
  · simp only [↓reduceIte, mul_one]
    by_cases h : i = u
    · subst h; simp
    · have hne : 2 * i.1 ≠ 2 * u.1 := fun heq ↦ h (Fin.ext (by omega))
      simp [h, hne]
  · intro c _ hc
    have hne : c.1 ≠ 2 * i.1 := fun h ↦ hc (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma order1VocabWitness_xTilde (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ)
    (r : Fin (1 * (2 * S))) :
    mambaZeroVocabXTilde (order1VocabWitness S β) x s r =
      if r.1 = 2 * (x s).1 + 1 then 1 else 0 := by
  rw [mambaZeroVocabXTilde_def]
  dsimp only
  rw [order1VocabWitness_delta, one_mul, causalConv_def, Fin.sum_univ_two]
  have h0 : (order1VocabWitness S β).convX r 0 = 1 := by rfl
  have h1 : (order1VocabWitness S β).convX r 1 = 0 := by rfl
  simp only [Fin.isValue, Fin.val_zero, zero_le, ↓reduceIte, h0, one_mul, tsub_zero, Fin.val_one,
    h1, zero_mul, ite_self, add_zero]
  exact order1VocabWitness_wX_mulVec S β (x s) r

/-- Initial selective vector `b_1 = 0` for `order1VocabWitness` (`appendix.tex:140`). -/
lemma order1VocabWitness_b_zero (S : ℕ) (β : ℝ) (x : ℕ → Fin S) :
    mambaZeroVocabB (order1VocabWitness S β) x 0 = 0 := by
  ext u
  rw [mambaZeroVocabB_def, causalConv_def, Fin.sum_univ_two]
  have h0 : (order1VocabWitness S β).convB u 0 = 0 := by rfl
  simp [h0]

/-- Selective vector `b_{τ + 1}` projects onto the previous token `x_τ` (`appendix.tex:134,
140`). -/
lemma order1VocabWitness_b_succ (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (τ : ℕ) :
    mambaZeroVocabB (order1VocabWitness S β) x (τ + 1) = fun u ↦ if x τ = u then 1 else 0 := by
  ext u
  rw [mambaZeroVocabB_def, causalConv_def, Fin.sum_univ_two]
  have h0 : (order1VocabWitness S β).convB u 0 = 0 := by rfl
  have h1 : (order1VocabWitness S β).convB u 1 = 1 := by rfl
  have hle : 1 ≤ τ + 1 := Nat.succ_le_succ (Nat.zero_le τ)
  simp only [Fin.isValue, Fin.val_zero, zero_le, ↓reduceIte, h0, zero_mul, zero_add, Fin.val_one,
    hle, Nat.add_sub_cancel, h1, one_mul]
  exact order1VocabWitness_wB_mulVec S β (x τ) u

/-- Selective vector `c_s` projects onto the current token `x_s` (`appendix.tex:134, 140`). -/
lemma order1VocabWitness_c (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ) :
    mambaZeroVocabC (order1VocabWitness S β) x s = fun u ↦ if x s = u then 1 else 0 := by
  ext u
  rw [mambaZeroVocabC_def, causalConv_def, Fin.sum_univ_two]
  have h0 : (order1VocabWitness S β).convC u 0 = 1 := by rfl
  have h1 : (order1VocabWitness S β).convC u 1 = 0 :=
    order1VocabWitness_convC_one_eq_zero S β u 1 rfl
  simp only [Fin.isValue, Fin.val_zero, zero_le, ↓reduceIte, h0, one_mul, tsub_zero, Fin.val_one,
    h1, zero_mul, ite_self, add_zero]
  rw [show (order1VocabWitness S β).wC = (order1VocabWitness S β).wB from rfl]
  exact order1VocabWitness_wB_mulVec S β (x s) u

/-! ### Closed-form hidden state, output, logits, and probabilities (`appendix.tex:138-154`) -/

/-- Closed-form entry `(r, u)` of the hidden state `H_{s + 1}` (`appendix.tex:138-140`). -/
theorem order1VocabWitness_state_entry (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ)
    (r : Fin (1 * (2 * S))) (u : Fin S) :
    mambaZeroVocabState (order1VocabWitness S β) x (s + 1) r u =
      ∑ τ ∈ Finset.range s, if r.1 = 2 * (x (τ + 1)).1 + 1 ∧ x τ = u then 1 else 0 := by
  induction s with
  | zero =>
    rw [mambaZeroVocabState_succ, mambaZeroVocabState_zero, order1VocabWitness_decay, one_smul,
      zero_add, Matrix.vecMulVec_apply, order1VocabWitness_b_zero, Pi.zero_apply, mul_zero,
      Finset.range_zero, Finset.sum_empty]
  | succ s ih =>
    rw [mambaZeroVocabState_succ, order1VocabWitness_decay, one_smul, Matrix.add_apply, ih,
      Matrix.vecMulVec_apply, order1VocabWitness_xTilde, order1VocabWitness_b_succ,
      Finset.sum_range_succ]
    congr 1
    by_cases h1 : r.1 = 2 * (x (s + 1)).1 + 1 <;> by_cases h2 : x s = u <;> simp [h1, h2]

private lemma order1VocabWitness_output_eq (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ)
    (r : Fin (2 * S)) :
    mambaZeroVocabOutput (order1VocabWitness S β) x (s + 1) r =
      ∑ τ ∈ Finset.range s, if r.1 = 2 * (x (τ + 1)).1 + 1 ∧ x τ = x s then 1 else 0 := by
  rw [mambaZeroVocabOutput_succ, Matrix.mulVec, dotProduct]
  have hrlt : r.1 < 1 * (2 * S) := by have := r.isLt; omega
  have hwO : (order1VocabWitness S β).wO = Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0 := rfl
  rw [hwO]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨r.1, hrlt⟩]
  · simp only [↓reduceIte, one_mul, Matrix.mulVec, dotProduct, order1VocabWitness_c]
    rw [Finset.sum_eq_single (x s)]
    · simp only [↓reduceIte, mul_one]
      exact order1VocabWitness_state_entry S β x s ⟨r.1, hrlt⟩ (x s)
    · intro u _ hu
      simp [hu.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro c _ hc
    have hne : r.1 ≠ c.1 := fun h ↦ hc (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Even coordinates of `mambaZeroVocabOutput` vanish for `order1VocabWitness`
(`appendix.tex:141-147`). -/
theorem order1VocabWitness_output_even (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ)
    (r : Fin (2 * S)) (hr : r.1 % 2 = 0) :
    mambaZeroVocabOutput (order1VocabWitness S β) x (s + 1) r = 0 := by
  rw [order1VocabWitness_output_eq]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hne : r.1 ≠ 2 * (x (τ + 1)).1 + 1 := by omega
  simp [hne]

/-- Odd coordinate `2 * j + 1` of `mambaZeroVocabOutput` equals the transition count `n_{x_s, j}`
(`appendix.tex:141-147`). -/
theorem order1VocabWitness_output_odd (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ) (j : Fin S) :
    mambaZeroVocabOutput (order1VocabWitness S β) x (s + 1) ⟨2 * j.1 + 1, by omega⟩ =
      (vocabTransitionCount S 1 (s + 1) (fun i ↦ x i.1) (fun _ ↦ x s) j : ℝ) := by
  rw [order1VocabWitness_output_eq, vocabTransitionCount_one_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hiff : (2 * j.1 + 1 = 2 * (x (τ + 1)).1 + 1 ∧ x τ = x s) ↔
      (x τ = x s ∧ x (τ + 1) = j) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, Fin.ext (by omega)⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h2], h1⟩
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hiff]

/-- Closed-form logit `W_ℓ (e_{x_s} + o_{s+1})` equals `n_{x_s, j} + β`
(`appendix.tex:144-148`). -/
theorem order1VocabWitness_logit_eq (S : ℕ) (β : ℝ) (x : ℕ → Fin S) (s : ℕ) (j : Fin S) :
    mambaZeroVocabLogit (order1VocabWitness S β) x (s + 1) j =
      (vocabTransitionCount S 1 (s + 1) (fun i ↦ x i.1) (fun _ ↦ x s) j : ℝ) + β := by
  rw [mambaZeroVocabLogit_succ, Matrix.mulVec, dotProduct]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hwL : (order1VocabWitness S β).wL =
      Matrix.of fun a r ↦ if r.1 % 2 = 0 then β else if r.1 = 2 * a.1 + 1 then 1 else 0 := rfl
  have hemb_sum :
      (∑ r : Fin (2 * S),
        (order1VocabWitness S β).wL j r * (order1VocabWitness S β).emb (x s) r) = β := by
    have h2x : 2 * (x s).1 < 2 * S := by have := (x s).isLt; omega
    rw [Finset.sum_eq_single ⟨2 * (x s).1, h2x⟩]
    · rw [hwL]
      have hmod : (2 * (x s).1) % 2 = 0 := Nat.mul_mod_right 2 (x s).1
      have hemb1 : (order1VocabWitness S β).emb (x s) ⟨2 * (x s).1, h2x⟩ = 1 := by
        dsimp only [order1VocabWitness]; simp
      simp [hmod, hemb1]
    · intro r _ hr
      have hne : r.1 ≠ 2 * (x s).1 := fun h ↦ hr (Fin.ext h)
      have hemb0 : (order1VocabWitness S β).emb (x s) r = 0 := by
        dsimp only [order1VocabWitness]; simp [hne]
      rw [hemb0, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hout_sum :
      (∑ r : Fin (2 * S),
        (order1VocabWitness S β).wL j r *
          mambaZeroVocabOutput (order1VocabWitness S β) x (s + 1) r) =
        (vocabTransitionCount S 1 (s + 1) (fun i ↦ x i.1) (fun _ ↦ x s) j : ℝ) := by
    have h2j : 2 * j.1 + 1 < 2 * S := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨2 * j.1 + 1, h2j⟩]
    · rw [hwL]
      have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      simp only [Matrix.of_apply, hmod, ↓reduceIte, one_mul]
      exact order1VocabWitness_output_odd S β x s j
    · intro r _ hr
      by_cases hmod : r.1 % 2 = 0
      · rw [order1VocabWitness_output_even S β x s r hmod, mul_zero]
      · have hne : r.1 ≠ 2 * j.1 + 1 := fun h ↦ hr (Fin.ext h)
        rw [hwL]
        simp [hmod, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hemb_sum, hout_sum, add_comm]

/-- Exact predicted probabilities of `order1VocabWitness` equal add-`β` Laplacian smoothing
(`appendix.tex:150-154`). -/
theorem order1VocabWitness_prob_eq {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (x : ℕ → Fin S) (t : ℕ) (ht : 1 ≤ t) (j : Fin S) :
    mambaZeroVocabProb (order1VocabWitness S β) x t j =
      vocabLaplacianProb S 1 t ht β (fun i ↦ x i.1) j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [mambaZeroVocabProb_def, vocabLaplacianProb_def]
  have hpos : ∀ i : Fin S, 0 < mambaZeroVocabLogit (order1VocabWitness S β) x (s + 1) i := by
    intro i
    rw [order1VocabWitness_logit_eq]
    positivity
  have hden :
      (∑ i : Fin S, |mambaZeroVocabLogit (order1VocabWitness S β) x (s + 1) i|) =
        (vocabContextCount S 1 (s + 1) (fun i ↦ x i.1) (fun _ ↦ x s) : ℝ) +
          (S : ℝ) * β := by
    calc (∑ i : Fin S, |mambaZeroVocabLogit (order1VocabWitness S β) x (s + 1) i|)
        = ∑ i : Fin S, mambaZeroVocabLogit (order1VocabWitness S β) x (s + 1) i :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hpos i)
      _ = ∑ i : Fin S,
            ((vocabTransitionCount S 1 (s + 1) (fun a ↦ x a.1) (fun _ ↦ x s) i : ℝ) + β) :=
          Finset.sum_congr rfl fun i _ ↦ order1VocabWitness_logit_eq S β x s i
      _ = (vocabContextCount S 1 (s + 1) (fun a ↦ x a.1) (fun _ ↦ x s) : ℝ) + (S : ℝ) * β := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, vocabContextCount_def, Nat.cast_sum]
  have hlast : vocabLastContext S 1 (s + 1) ht (fun i ↦ x i.1) = fun _ ↦ x s := by
    ext k
    fin_cases k
    rw [vocabLastContext_apply]
    simp
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hden_pos :
      0 < (vocabContextCount S 1 (s + 1) (fun i ↦ x i.1) (fun _ ↦ x s) : ℝ) + (S : ℝ) * β := by
    positivity
  rw [order1VocabWitness_logit_eq, hlast, div_eq_div_iff (by rw [hden]; exact hden_pos.ne')
    hden_pos.ne', hden]

/-! ### Main representation theorems (`thm:order1`, `theory.tex:40-46`) -/

/-- Theorem `thm:order1` (`theory.tex:40-46`, proof `appendix.tex:124-154`): for every alphabet
size `S > 0` and smoothing constant `β > 0`, `MambaZero` with `N = S`, `d = 2 * S`, `e = 1`,
and `w = 2` exactly represents the order-`1` add-`β` Laplacian estimator with `KL = 0`. -/
theorem mambaZeroVocab_represents_order1_laplacian {S : ℕ} (hS : 0 < S)
    {β : ℝ} (hβ : 0 < β) :
    ∃ θ : MambaZeroVocabParams S (2 * S) 1 S 2,
      0 ≤ θ.aParam ∧ (∀ i ℓ, ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      ∀ (x : ℕ → Fin S) (t : ℕ) (ht : 1 ≤ t),
        (∀ j, 0 < mambaZeroVocabLogit θ x t j) ∧
        (∀ j, mambaZeroVocabProb θ x t j =
          vocabLaplacianProb S 1 t ht β (fun i ↦ x i.1) j) ∧
        InformationTheory.discreteKLDiv
          (vocabLaplacianProb S 1 t ht β (fun i ↦ x i.1))
          (mambaZeroVocabProb θ x t) = 0 := by
  refine ⟨order1VocabWitness S β, ?_, order1VocabWitness_convC_one_eq_zero S β, ?_⟩
  · rw [order1VocabWitness_aParam]
  · intro x t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hlogit : ∀ j : Fin S, 0 < mambaZeroVocabLogit (order1VocabWitness S β) x (s + 1) j :=
      fun j ↦ by rw [order1VocabWitness_logit_eq]; positivity
    have hprob : ∀ j : Fin S,
        mambaZeroVocabProb (order1VocabWitness S β) x (s + 1) j =
          vocabLaplacianProb S 1 (s + 1) ht β (fun i ↦ x i.1) j :=
      fun j ↦ order1VocabWitness_prob_eq hS hβ x (s + 1) ht j
    refine ⟨hlogit, hprob, ?_⟩
    rw [show mambaZeroVocabProb (order1VocabWitness S β) x (s + 1) =
          vocabLaplacianProb S 1 (s + 1) ht β (fun i ↦ x i.1) from funext hprob,
        InformationTheory.discreteKLDiv_self]

/-- Binary (`S = 2`) specialization of Theorem `thm:order1` (`theory.tex:40-46`) on
`MambaZeroParams 4 1 2 2` via `toMambaZeroParams`, achieving exact zero KL divergence (`KL = 0`)
against `laplacianProb 1`. -/
theorem mambaZero_represents_order1_laplacian_exact {β : ℝ} (hβ : 0 < β) :
    ∃ θ : MambaZeroParams 4 1 2 2,
      0 ≤ θ.aParam ∧ (∀ i ℓ, ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      ∀ (x : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t),
        (∀ b, 0 < mambaZeroLogit θ x t b) ∧
        (∀ b, mambaZeroProb θ x t b = laplacianProb 1 t ht β (fun i ↦ x i.1) b) ∧
        InformationTheory.discreteKLDiv
          (laplacianProb 1 t ht β (fun i ↦ x i.1)) (mambaZeroProb θ x t) = 0 := by
  obtain ⟨θv, ha, hconv, hmain⟩ :=
    mambaZeroVocab_represents_order1_laplacian (S := 2) (by decide) hβ
  refine ⟨toMambaZeroParams θv, ha, hconv, fun x t ht ↦ ?_⟩
  obtain ⟨hlogit, hprob, _⟩ := hmain (fun i ↦ boolToFin2 (x i)) t ht
  have hprob_eq : ∀ b : Bool,
      mambaZeroProb (toMambaZeroParams θv) x t b =
        laplacianProb 1 t ht β (fun i ↦ x i.1) b := fun b ↦ by
    rw [mambaZeroProb_toMambaZeroParams, hprob (boolToFin2 b),
      vocabLaplacianProb_two_eq_laplacianProb]
  refine ⟨fun b ↦ ?_, hprob_eq, ?_⟩
  · rw [mambaZeroLogit_toMambaZeroParams]
    exact hlogit b
  · rw [show mambaZeroProb (toMambaZeroParams θv) x t =
          laplacianProb 1 t ht β (fun i ↦ x i.1) from funext hprob_eq,
        InformationTheory.discreteKLDiv_self]

end Papers.arxiv_2502_10178
