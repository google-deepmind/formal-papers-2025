module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Periodic Helicoid Seam Matching Predicates

This module defines the lag-`1` (`IsStepSeam`) and lag-`(d + 1)` (`IsLagSeam`) periodic
helicoid seam matching predicates and their recursive step-splitting equivalences, shared across
the square, triangular, and hexagonal helicoid formalizations of `arXiv:2503.17698`.

## Main declarations

* `IsStepSeam`, `isStepSeam_succ_iff`: lag-`1` helicoid seam matching and step-peeling.
* `IsLagSeam`, `isLagSeam_succ_iff`: lag-`(d + 1)` queue seam matching and step-peeling.
* `init_comp_snoc`: `Fin.init` cancellation lemma for `Fin.snoc` projections.

## Source correspondence

* `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698`):
  Section 3.1a (lines 436–540) and Subsection 5.1 (lines 1855–1942).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

/-! ### Lag-`1` and lag-`(d + 1)` periodic helicoid seam predicates -/

/-- Lag-`1` seam matching along an `n`-step helicoid strip between `topPin` and `botPin`. -/
structure IsStepSeam {α : Type*} (n : ℕ) (topPin botPin : α)
    (consPins prodPins : Fin n → α) : Prop where
  /-- On an empty `0`-step strip, `topPin = botPin`. -/
  zero_eq : n = 0 → topPin = botPin
  /-- Step `0` consumes `topPin`. -/
  cons_zero_eq : ∀ k : Fin n, k.val = 0 → consPins k = topPin
  /-- Step `k` produces the pin consumed at step `k + 1`. -/
  prod_eq_cons : ∀ k k' : Fin n, k'.val = k.val + 1 → prodPins k = consPins k'
  /-- The final step produces `botPin`. -/
  prod_last_eq : ∀ k : Fin n, k.val + 1 = n → prodPins k = botPin
lemma isStepSeam_succ_iff {α : Type*} {n : ℕ} {topPin botPin : α}
    {consPins prodPins : Fin (n + 1) → α} :
    IsStepSeam (n + 1) topPin botPin consPins prodPins ↔
      prodPins (Fin.last n) = botPin ∧
        IsStepSeam n topPin (consPins (Fin.last n)) (Fin.init consPins) (Fin.init prodPins) := by
  constructor
  · intro h
    refine ⟨h.prod_last_eq (Fin.last n) (by simp [Fin.val_last]),
      fun hn ↦ ?_, fun k hk ↦ ?_, fun k k' hkk' ↦ ?_, fun k hk ↦ ?_⟩
    · subst hn; exact (h.cons_zero_eq (Fin.last 0) (by simp)).symm
    · exact h.cons_zero_eq k.castSucc (by simpa [Fin.val_castSucc] using hk)
    · exact h.prod_eq_cons k.castSucc k'.castSucc (by simpa [Fin.val_castSucc] using hkk')
    · exact h.prod_eq_cons k.castSucc (Fin.last n)
        (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
  · rintro ⟨hLast, hInit⟩
    refine ⟨fun h ↦ by omega, fun k hk ↦ ?_, fun k k' hkk' ↦ ?_, fun k hk ↦ ?_⟩
    · refine Fin.lastCases (fun hn ↦ ?_) (fun k₀ hk₀ ↦ ?_) k hk
      · simp only [Fin.val_last] at hn; subst hn; exact (hInit.zero_eq rfl).symm
      · exact hInit.cons_zero_eq k₀ (by simpa [Fin.val_castSucc] using hk₀)
    · refine Fin.lastCases (fun hlt ↦ ?_) (fun k₀ hk₀ ↦ ?_) k hkk'
      · have hk' := k'.isLt; simp only [Fin.val_last] at hlt; omega
      · refine Fin.lastCases (fun hlast ↦ ?_) (fun k₀' hstep ↦ ?_) k' hk₀
        · exact hInit.prod_last_eq k₀
            (by simp only [Fin.val_last, Fin.val_castSucc] at hlast; omega)
        · exact hInit.prod_eq_cons k₀ k₀' (by simpa [Fin.val_castSucc] using hstep)
    · rw [show k = Fin.last n from Fin.ext (by simp only [Fin.val_last]; omega)]; exact hLast

/-- Lag-`(d + 1)` queue seam matching along an `n`-step helicoid strip between boundary words
`topPins` and `botPins` of width `d + 1`. -/
structure IsLagSeam {α : Type*} (d n : ℕ) (topPins botPins : Fin (d + 1) → α)
    (consPins prodPins : Fin n → α) : Prop where
  /-- Steps `< d + 1` consume the corresponding entries of `topPins`. -/
  cons_eq_top : ∀ (i : Fin (d + 1)) (k : Fin n), k.val = i.val → consPins k = topPins i
  /-- When `n < d + 1`, unconsumed entries of `topPins` pass directly to `botPins`. -/
  bot_eq_top : ∀ i j : Fin (d + 1), n + j.val = i.val → botPins j = topPins i
  /-- Each step `k` produces the pin consumed `d + 1` steps later. -/
  prod_eq_cons : ∀ k k' : Fin n, k'.val = k.val + (d + 1) → prodPins k = consPins k'
  /-- The final `d + 1` steps emit `botPins`. -/
  bot_eq_prod : ∀ (k : Fin n) (j : Fin (d + 1)),
    n + j.val = k.val + (d + 1) → botPins j = prodPins k
lemma isLagSeam_succ_iff {α : Type*} {d n : ℕ} {topPins botPins : Fin (d + 1) → α}
    {consPins prodPins : Fin (n + 1) → α} :
    IsLagSeam d (n + 1) topPins botPins consPins prodPins ↔
      prodPins (Fin.last n) = botPins (Fin.last d) ∧
        IsLagSeam d n topPins (Fin.cons (consPins (Fin.last n)) (Fin.init botPins))
          (Fin.init consPins) (Fin.init prodPins) := by
  constructor
  · intro h
    refine ⟨(h.bot_eq_prod (Fin.last n) (Fin.last d)
      (by simp only [Fin.val_last]; omega)).symm, fun i k hik ↦
        h.cons_eq_top i k.castSucc (by simpa [Fin.val_castSucc] using hik), ?_, fun k k' hkk' ↦
        h.prod_eq_cons k.castSucc k'.castSucc (by simpa [Fin.val_castSucc] using hkk'), ?_⟩
    · intro i j hij; refine Fin.cases (fun hi0 ↦ ?_) (fun m hm ↦ ?_) j hij
      · simp only [Fin.val_zero] at hi0; simpa only [Fin.cons_zero] using
          h.cons_eq_top i (Fin.last n) (by simp only [Fin.val_last]; omega)
      · simpa only [Fin.cons_succ, Fin.init_def] using
          h.bot_eq_top i m.castSucc (by simp only [Fin.val_succ, Fin.val_castSucc] at hm ⊢; omega)
    · intro k j hkj; refine Fin.cases (fun hk0 ↦ ?_) (fun m hm ↦ ?_) j hkj
      · simp only [Fin.val_zero] at hk0; simpa only [Fin.cons_zero, Fin.init_def] using
          (h.prod_eq_cons k.castSucc (Fin.last n)
            (by simp only [Fin.val_last, Fin.val_castSucc]; omega)).symm
      · simpa only [Fin.cons_succ, Fin.init_def] using h.bot_eq_prod k.castSucc m.castSucc
          (by simp only [Fin.val_succ, Fin.val_castSucc] at hm ⊢; omega)
  · rintro ⟨hLast, hInit⟩; refine ⟨?_, ?_, ?_, ?_⟩
    · intro i k hik; refine Fin.lastCases (fun hni ↦ ?_) (fun k₀ hk₀ ↦ ?_) k hik
      · simp only [Fin.val_last] at hni
        simpa only [Fin.cons_zero] using hInit.bot_eq_top i 0 (by simp only [Fin.val_zero]; omega)
      · exact hInit.cons_eq_top i k₀ (by simpa [Fin.val_castSucc] using hk₀)
    · intro i j hij; refine Fin.lastCases (fun hlast ↦ ?_) (fun m hm ↦ ?_) j hij
      · have hi := i.isLt; simp only [Fin.val_last] at hlast; omega
      · simpa only [Fin.cons_succ, Fin.init_def] using
          hInit.bot_eq_top i m.succ (by simp only [Fin.val_castSucc, Fin.val_succ] at hm ⊢; omega)
    · intro k k' hkk'; refine Fin.lastCases (fun hlast ↦ ?_) (fun k₀ hk₀ ↦ ?_) k hkk'
      · have hk' := k'.isLt; simp only [Fin.val_last] at hlast; omega
      · refine Fin.lastCases (fun hlast' ↦ ?_) (fun k₀' hstep ↦ ?_) k' hk₀
        · simp only [Fin.val_last, Fin.val_castSucc] at hlast'
          simpa only [Fin.cons_zero, Fin.init_def] using
            (hInit.bot_eq_prod k₀ 0 (by simp only [Fin.val_zero]; omega)).symm
        · exact hInit.prod_eq_cons k₀ k₀' (by simpa [Fin.val_castSucc] using hstep)
    · intro k j hkj; refine Fin.lastCases (fun hlast ↦ ?_) (fun m hm ↦ ?_) j hkj
      · rw [show k = Fin.last n from Fin.ext (by simp only [Fin.val_last] at hlast ⊢; omega)]
        exact hLast.symm
      · refine Fin.lastCases (fun hklast ↦ ?_) (fun k₀ hk₀ ↦ ?_) k hm
        · have hm' := m.isLt; simp only [Fin.val_last, Fin.val_castSucc] at hklast; omega
        · simpa only [Fin.cons_succ, Fin.init_def] using hInit.bot_eq_prod k₀ m.succ
            (by simp only [Fin.val_castSucc, Fin.val_succ] at hk₀ ⊢; omega)

/-- Truncating a `Fin.snoc` sequence composed with `g` recovers `g ∘ f`. -/
lemma init_comp_snoc {α β : Type*} {n : ℕ} (f : Fin n → α) (x : α) (g : α → β) :
    Fin.init (fun k ↦ g (Fin.snoc (α := fun _ ↦ α) f x k)) = fun k ↦ g (f k) := by
  ext k; simp [Fin.init_def]

end Papers.arxiv_2503_17698
