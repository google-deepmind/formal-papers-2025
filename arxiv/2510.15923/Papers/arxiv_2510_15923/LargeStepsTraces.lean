module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15923.AlgorithmTraces
public import Papers.arxiv_2510_15923.Basic
public import Papers.arxiv_2510_15923.Algorithms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Instrumented Execution Traces for the Large Steps Algorithm

This module implements instrumented execution traces for the Large Steps decomposition and vector
Zeckendorf algorithm (Appendix A, Proposition 2.8 of `arXiv:2510.15923v2`): building the negative
`k`-bonacci vector table up to `M`, filtering `{n | ‖X_{-n}‖₂ ≤ 2‖v‖₂}`, iteratively finding the
closest table vector and falling back to `smallStepsDecompTrace`, and running `vecGreedyTrace`.

## Main declarations

- `filterCost`, `kbonacciVecTableTrace`, `smallStepsDecompTrace`, `closestInTableTrace`,
  `largeStepsLoopTrace`, `largeStepsBoundTrace`, `largeStepsAlgTrace`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_15923

/-- Filter a list while charging `c` elementary operations per element inspection. -/
def filterCost {α : Type*} (p : α → Bool) (c : ℕ) : List α → AlgTrace (List α)
  | [] => ⟨[], 0⟩
  | a :: as =>
    let sub := filterCost p c as
    ⟨if p a then a :: sub.val else sub.val, c + sub.steps⟩

theorem filterCost_val {α : Type*} (p : α → Bool) (c : ℕ) (l : List α) :
    (filterCost p c l).val = l.filter p := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [filterCost, List.filter_cons, ih]

theorem filterCost_steps {α : Type*} (p : α → Bool) (c : ℕ) (l : List α) :
    (filterCost p c l).steps = l.length * c := by
  induction l with
  | nil => simp [filterCost]
  | cons a as ih => simp [filterCost, ih, Nat.succ_mul]; omega

private lemma mem_range'_one {a len b : ℕ} : b ∈ List.range' a len ↔ a ≤ b ∧ b < a + len := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨b - a, by omega, by omega⟩

private lemma pairwise_lt_range' (a len : ℕ) : (List.range' a len).Pairwise (· < ·) := by
  induction len generalizing a with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun b hb ↦ (mem_range'_one.mp hb).1, ih (a + 1)⟩

/-- Instrumented dynamic-programming table of negative `k`-bonacci vectors `[X_0, X_{-1}, …,
X_{-M}]`, charging `1` vector step (`k` ops for the `k - 1` additions + subtraction) per entry. -/
def kbonacciVecTableTrace (k M : ℕ) (hk : 2 ≤ k) : AlgTrace (ℕ → Fin (k - 1) → ℤ) :=
  match M with
  | 0 => ⟨fun _ ↦ 0, 0⟩
  | t + 1 =>
    let n := t + 1
    let prev := kbonacciVecTableTrace k t hk
    if _ : n < k then
      ⟨Function.update prev.val n (Pi.single ⟨n - 1, by omega⟩ 1), prev.steps + 1⟩
    else if _ : n = k then
      ⟨Function.update prev.val n (fun _ ↦ -1), prev.steps + (k - 1)⟩
    else
      let sumStep := foldlCost
        (fun acc (j : Fin (k - 1)) ↦ ⟨acc + prev.val (n - k + j.1 + 1), 1⟩)
        0 (List.finRange (k - 1))
      ⟨Function.update prev.val n (prev.val (n - k) - sumStep.val),
        prev.steps + sumStep.steps + 1⟩

theorem kbonacciVecTableTrace_spec (k M : ℕ) (hk : 2 ≤ k) :
    (∀ n ≤ M, (kbonacciVecTableTrace k M hk).val n = kbonacciVec k (-(n : ℤ))) ∧
    (kbonacciVecTableTrace k M hk).steps ≤ k * M := by
  induction M with
  | zero =>
    refine ⟨fun n hn ↦ ?_, by simp [kbonacciVecTableTrace]⟩
    have : n = 0 := by omega
    subst this; simp [kbonacciVecTableTrace]
  | succ t ih =>
    let n := t + 1
    rw [kbonacciVecTableTrace]
    by_cases hn_lt : n < k
    · rw [dite_eq_left hn_lt]
      refine ⟨fun s hs ↦ ?_, by dsimp only [n]; have := ih.2; nlinarith⟩
      by_cases hsn : s = n
      · subst hsn; dsimp only [n]; rw [Function.update_self]
        exact (kbonacciVec_neg_of_mem_Icc (by omega) (by omega)).symm
      · dsimp only [n] at hsn ⊢; rw [Function.update_of_ne hsn]; exact ih.1 s (by omega)
    · rw [dite_eq_right hn_lt]
      by_cases hn_eq : n = k
      · rw [dite_eq_left hn_eq]
        refine ⟨fun s hs ↦ ?_, by dsimp only [n]; have := ih.2; have := Nat.sub_le k 1; nlinarith⟩
        by_cases hsn : s = n
        · subst hsn; dsimp only [n]; rw [Function.update_self]
          rw [show t + 1 = k from hn_eq]; exact (kbonacciVec_neg_self hk).symm
        · dsimp only [n] at hsn ⊢; rw [Function.update_of_ne hsn]; exact ih.1 s (by omega)
      · rw [dite_eq_right hn_eq]
        set prev := kbonacciVecTableTrace k t hk
        set sumStep := foldlCost
          (fun acc (j : Fin (k - 1)) ↦ ⟨acc + prev.val (n - k + j.1 + 1), 1⟩)
          0 (List.finRange (k - 1))
        have hsum_val : sumStep.val = ∑ j : Fin (k - 1), prev.val (n - k + j.1 + 1) := by
          dsimp only [sumStep]; rw [foldlCost_val]
          have hgen : ∀ (l : List (Fin (k - 1))) (init : Fin (k - 1) → ℤ)
              (g : Fin (k - 1) → Fin (k - 1) → ℤ),
              l.foldl (fun acc j ↦ acc + g j) init = init + (l.map g).sum := by
            intro l; induction l with
            | nil => intro init _; simp
            | cons x xs ihl => intro init g; simp [ihl, add_assoc]
          rw [hgen, zero_add, Fin.sum_univ_def]
        have hsum_steps : sumStep.steps = k - 1 := by
          dsimp only [sumStep]
          rw [foldlCost_steps_eq _ 1 (fun _ _ ↦ rfl), List.length_finRange, mul_one]
        have hkn : k < n := by omega
        have hrec := kbonacciVec_recurrence hk (-((n - k : ℕ) : ℤ))
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk', Icc_insert_right (by omega), ← hk', Finset.sum_insert (by simp; omega)] at hrec
        have hneg_k : -((n - k : ℕ) : ℤ) - (k : ℤ) = -(n : ℤ) := by omega
        have hsum_eq : ∑ i ∈ Finset.Icc 1 (k - 1),
            kbonacciVec k (-((n - k : ℕ) : ℤ) - (i : ℤ)) =
            ∑ j : Fin (k - 1), prev.val (n - k + j.1 + 1) :=
          Finset.sum_bij (fun i hi ↦ ⟨i - 1, by rw [Finset.mem_Icc] at hi; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              rw [Finset.mem_Icc] at hi₁ hi₂
              have := congrArg Fin.val heq; simp at this; omega)
            (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Fin.ext (by simp)⟩)
            (fun i hi ↦ by
              rw [Finset.mem_Icc] at hi
              rw [ih.1 (n - k + (i - 1) + 1) (by omega)]
              congr 1; omega)
        have hvec_eq : prev.val (n - k) - sumStep.val = kbonacciVec k (-(n : ℤ)) := by
          rw [hsum_val, ih.1 (n - k) (by omega), ← hsum_eq]
          rw [hneg_k] at hrec; exact sub_eq_of_eq_add hrec
        refine ⟨fun s hs ↦ ?_, ?_⟩
        · by_cases hsn : s = n
          · subst hsn; dsimp only [n] at hvec_eq ⊢
            rw [Function.update_self, hvec_eq]
          · dsimp only [n] at hsn ⊢; rw [Function.update_of_ne hsn]; exact ih.1 s (by omega)
        · dsimp only [n]; rw [hsum_steps]; have := ih.2; nlinarith

private lemma foldl_min_decide' {m : ℕ} (hm : 0 < m) (v : Fin m → ℤ) :
    ((List.finRange m).foldl
      (fun (acc : ℤ × Bool) i ↦ (min acc.1 (v i), acc.2 || decide (v i < 0)))
      (v ⟨0, hm⟩, false)) =
    (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v, decide (∃ i : Fin m, v i < 0)) := by
  have hgen : ∀ (l : List (Fin m)) (init : ℤ × Bool),
      l.foldl (fun (acc : ℤ × Bool) i ↦ (min acc.1 (v i), acc.2 || decide (v i < 0))) init =
      (l.foldl (fun a i ↦ min a (v i)) init.1, init.2 || l.any (fun i ↦ decide (v i < 0))) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  rw [hgen]; ext
  · change (List.finRange m).foldl (fun a i ↦ min a (v i)) (v ⟨0, hm⟩) =
      Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v
    have hmem : ∀ (l : List (Fin m)) (a : ℤ),
        (∀ x ∈ l, l.foldl (fun s i ↦ min s (v i)) a ≤ v x) ∧
        l.foldl (fun s i ↦ min s (v i)) a ≤ a ∧
        (l.foldl (fun s i ↦ min s (v i)) a = a ∨
          ∃ x ∈ l, l.foldl (fun s i ↦ min s (v i)) a = v x) := by
      intro l; induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a; simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := ih (min a (v x))
        refine ⟨fun y hy ↦ ?_, le_trans h2 (min_le_left _ _), ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_trans h2 (min_le_right _ _)
          · exact h1 y hy'
        · rcases h3 with heq | ⟨z, hz, heq⟩
          · rcases min_choice a (v x) with hmin | hmin
            · left; rw [heq, hmin]
            · right; exact ⟨x, by simp, by rw [heq, hmin]⟩
          · right; exact ⟨z, by simp [hz], heq⟩
    obtain ⟨h1, _, h3⟩ := hmem (List.finRange m) (v ⟨0, hm⟩)
    apply le_antisymm
    · exact Finset.le_inf' _ _ fun i _ ↦ h1 i (List.mem_finRange i)
    · rcases h3 with heq | ⟨x, _, heq⟩
      · rw [heq]; exact Finset.inf'_le _ (Finset.mem_univ _)
      · rw [heq]; exact Finset.inf'_le _ (Finset.mem_univ _)
  · rw [Bool.false_or]
    by_cases hex : ∃ i : Fin m, v i < 0
    · rw [decide_eq_true hex, List.any_eq_true]
      obtain ⟨i, hi⟩ := hex; exact ⟨i, List.mem_finRange i, decide_eq_true hi⟩
    · rw [decide_eq_false hex, List.any_eq_false]
      intro i _; rw [decide_eq_true_eq]; exact fun hi ↦ hex ⟨i, hi⟩

/-- Instrumented Small Steps index-list generator returning `smallStepsDecomp k hk v`. -/
def smallStepsDecompTrace (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : AlgTrace (List ℕ) :=
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  let scan := foldlCost (fun (acc : ℤ × Bool) i ↦ ⟨(min acc.1 (v i), acc.2 || decide (v i < 0)), 2⟩)
    (v i₀, false) (List.finRange (k - 1))
  let vm := scan.val.1
  if scan.val.2 then
    let res := List.replicate (-vm).toNat k ++
      (List.finRange (k - 1)).flatMap fun i ↦ List.replicate (v i - vm).toNat (i.1 + 1)
    ⟨res, scan.steps + res.length + k⟩
  else
    let res := (List.finRange (k - 1)).flatMap fun i ↦ List.replicate (v i).toNat (i.1 + 1)
    ⟨res, scan.steps + res.length + k⟩

theorem smallStepsDecompTrace_spec (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (smallStepsDecompTrace k hk v).val = smallStepsDecomp k hk v ∧
    (smallStepsDecompTrace k hk v).steps ≤ 3 * k + (smallStepsDecomp k hk v).length := by
  dsimp only [smallStepsDecompTrace]
  rw [smallStepsDecomp_def]
  have hscan_val : (foldlCost (fun (acc : ℤ × Bool) i ↦
      ⟨(min acc.1 (v i), acc.2 || decide (v i < 0)), 2⟩) (v ⟨0, by omega⟩, false)
      (List.finRange (k - 1))).val =
      (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v,
        decide (∃ i : Fin (k - 1), v i < 0)) := by
    rw [foldlCost_val]; exact foldl_min_decide' (by omega) v
  have hscan_steps : (foldlCost (fun (acc : ℤ × Bool) i ↦
      ⟨(min acc.1 (v i), acc.2 || decide (v i < 0)), 2⟩) (v ⟨0, by omega⟩, false)
      (List.finRange (k - 1))).steps = (k - 1) * 2 := by
    rw [foldlCost_steps_eq _ 2 (fun _ _ ↦ rfl), List.length_finRange]
  rw [hscan_val]
  by_cases hneg : ∃ i : Fin (k - 1), v i < 0
  · simp only [hneg, decide_true, ↓reduceIte, hscan_steps]; exact ⟨trivial, by omega⟩
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, hscan_steps]
    exact ⟨trivial, by omega⟩

/-- Instrumented scan over a sorted table of indices to find the closest `k`-bonacci vector to
`v` in squared Euclidean norm (ties broken by earliest/smallest index). -/
def closestInTableTrace (k : ℕ) (tbl : ℕ → Fin (k - 1) → ℤ) (v : Fin (k - 1) → ℤ)
    (table : List ℕ) : AlgTrace (Option (ℕ × ℕ)) :=
  foldlCost (fun best n ↦
    let d := vecNormSq (v - tbl n)
    match best with
    | none => ⟨some (n, d), k⟩
    | some (nb, db) => ⟨if d < db then some (n, d) else some (nb, db), k⟩) none table

theorem closestInTableTrace_steps (k : ℕ) (tbl : ℕ → Fin (k - 1) → ℤ) (v : Fin (k - 1) → ℤ)
    (table : List ℕ) : (closestInTableTrace k tbl v table).steps = table.length * k := by
  dsimp only [closestInTableTrace]
  exact foldlCost_steps_eq _ k (fun acc _ ↦ by cases acc <;> rfl) none table

theorem closestInTableTrace_spec (k : ℕ) (tbl : ℕ → Fin (k - 1) → ℤ) (v : Fin (k - 1) → ℤ)
    {table : List ℕ} (hsorted : table.Pairwise (· < ·)) (hne : table ≠ []) :
    ∃ n₁ ∈ table,
      (closestInTableTrace k tbl v table).val = some (n₁, vecNormSq (v - tbl n₁)) ∧
      (∀ m ∈ table, vecNormSq (v - tbl n₁) ≤ vecNormSq (v - tbl m)) ∧
      (∀ m ∈ table, vecNormSq (v - tbl m) ≤ vecNormSq (v - tbl n₁) → n₁ ≤ m) := by
  let step : Option (ℕ × ℕ) → ℕ → Option (ℕ × ℕ) := fun best n ↦
    let d := vecNormSq (v - tbl n)
    match best with
    | none => some (n, d)
    | some (nb, db) => if d < db then some (n, d) else some (nb, db)
  have hgen : ∀ (l : List ℕ) (nb db : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, nb < x) →
      ∃ n₁ d₁, l.foldl step (some (nb, db)) = some (n₁, d₁) ∧
        ((n₁ = nb ∧ d₁ = db) ∨ (n₁ ∈ l ∧ d₁ = vecNormSq (v - tbl n₁))) ∧
        d₁ ≤ db ∧ (∀ m ∈ l, d₁ ≤ vecNormSq (v - tbl m)) ∧
        (d₁ = db → n₁ = nb) ∧ (∀ m ∈ l, vecNormSq (v - tbl m) ≤ d₁ → n₁ ≤ m) := by
    intro l; induction l with
    | nil =>
      intro nb db _ _
      exact ⟨nb, db, rfl, Or.inl ⟨rfl, rfl⟩, le_rfl, by simp, fun _ ↦ rfl, by simp⟩
    | cons x xs ih =>
      intro nb db hpw hlt
      rw [List.pairwise_cons] at hpw
      have hnb_x : nb < x := hlt x (by simp)
      simp only [List.foldl_cons, step]
      by_cases hdx : vecNormSq (v - tbl x) < db
      · rw [ite_eq_left hdx]
        obtain ⟨n₁, d₁, heq, hmem, hd1, hmin, heq_nb, htie⟩ :=
          ih x (vecNormSq (v - tbl x)) hpw.2 (fun y hy ↦ hpw.1 y hy)
        refine ⟨n₁, d₁, heq, ?_, by omega, fun m hm ↦ ?_, fun hdb ↦ by omega, fun m hm hle ↦ ?_⟩
        · rcases hmem with ⟨rfl, rfl⟩ | ⟨hm1, hm2⟩
          · exact Or.inr ⟨by simp, rfl⟩
          · exact Or.inr ⟨by simp [hm1], hm2⟩
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact hd1
          · exact hmin m hm'
        · rcases List.mem_cons.mp hm with rfl | hm'
          · rw [heq_nb (le_antisymm hd1 hle)]
          · exact htie m hm' hle
      · rw [ite_eq_right hdx]
        obtain ⟨n₁, d₁, heq, hmem, hd1, hmin, heq_nb, htie⟩ :=
          ih nb db hpw.2 (fun y hy ↦ hlt y (by simp [hy]))
        refine ⟨n₁, d₁, heq, ?_, hd1, fun m hm ↦ ?_, heq_nb, fun m hm hle ↦ ?_⟩
        · rcases hmem with ⟨rfl, rfl⟩ | ⟨hm1, hm2⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨by simp [hm1], hm2⟩
        · rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · exact hmin m hm'
        · rcases List.mem_cons.mp hm with rfl | hm'
          · have hdb : d₁ = db := by omega
            rw [heq_nb hdb]; exact hnb_x.le
          · exact htie m hm' hle
  rcases table with _ | ⟨x, xs⟩
  · exact absurd rfl hne
  · rw [List.pairwise_cons] at hsorted
    dsimp only [closestInTableTrace]; rw [foldlCost_val]
    have hstep_eq : ∀ a b,
        (match a with
          | none => (⟨some (b, vecNormSq (v - tbl b)), k⟩ : AlgTrace _)
          | some (nb, db) =>
            ⟨if vecNormSq (v - tbl b) < db then some (b, vecNormSq (v - tbl b))
              else some (nb, db), k⟩).val = step a b := fun a b ↦ by
      cases a <;> rfl
    simp_rw [hstep_eq]
    rw [List.foldl_cons]
    obtain ⟨n₁, d₁, heq, hmem, hd1, hmin, _, htie⟩ :=
      hgen xs x (vecNormSq (v - tbl x)) hsorted.2 hsorted.1
    have hn1_mem : n₁ ∈ x :: xs := by
      rcases hmem with ⟨rfl, _⟩ | ⟨hm1, _⟩ <;> simp [*]
    have hd1_eq : d₁ = vecNormSq (v - tbl n₁) := by
      rcases hmem with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    subst hd1_eq
    refine ⟨n₁, hn1_mem, heq, fun m hm ↦ ?_, fun m hm hle ↦ ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm'
      · exact hd1
      · exact hmin m hm'
    · rcases List.mem_cons.mp hm with hmx | hm'
      · rcases hmem with ⟨rfl, _⟩ | ⟨hm1, _⟩
        · exact hmx.symm.le
        · have hle_x : vecNormSq (v - tbl x) ≤ vecNormSq (v - tbl n₁) := by rwa [← hmx]
          have := hmin n₁ hm1
          have h1 := htie n₁ hm1 le_rfl
          omega
      · exact htie m hm' hle

/-- Instrumented Large Steps decomposition loop using precomputed table `tbl` and `table`. -/
def largeStepsLoopTrace (k : ℕ) (hk : 2 ≤ k) (tbl : ℕ → Fin (k - 1) → ℤ) (table : List ℕ)
    (v : Fin (k - 1) → ℤ) : AlgTrace (List ℕ) :=
  if _ : v = 0 then ⟨[], 0⟩
  else
    let best := closestInTableTrace k tbl v table
    match best.val with
    | none =>
      let ss := smallStepsDecompTrace k hk v
      ⟨ss.val, best.steps + ss.steps⟩
    | some (n₁, d₁) =>
      if _ : d₁ < vecNormSq v then
        let v' := v - tbl n₁
        if _ : vecNormSq v' < vecNormSq v then
          let sub := largeStepsLoopTrace k hk tbl table v'
          ⟨n₁ :: sub.val, best.steps + 2 * k + sub.steps⟩
        else ⟨[], 0⟩
      else
        let ss := smallStepsDecompTrace k hk v
        ⟨ss.val, best.steps + 2 * k + ss.steps⟩
termination_by vecNormSq v
decreasing_by assumption

private lemma vecNormSq_le_four_mul_iff {m : ℕ} (u w : Fin m → ℤ) :
    vecNormSq u ≤ 4 * vecNormSq w ↔ vecEuclidNorm u ≤ 2 * vecEuclidNorm w := by
  have hcast : (vecNormSq u : ℝ) ≤ 4 * (vecNormSq w : ℝ) ↔ vecNormSq u ≤ 4 * vecNormSq w := by
    exact_mod_cast Iff.rfl
  rw [← hcast, ← sq_vecEuclidNorm, ← sq_vecEuclidNorm]
  constructor
  · intro h
    have hsq : vecEuclidNorm u ^ 2 ≤ (2 * vecEuclidNorm w) ^ 2 := by linarith
    exact (sq_le_sq₀ (vecEuclidNorm_nonneg u)
      (mul_nonneg (by norm_num) (vecEuclidNorm_nonneg w))).mp hsq
  · intro h
    have hsq : vecEuclidNorm u ^ 2 ≤ (2 * vecEuclidNorm w) ^ 2 :=
      pow_le_pow_left₀ (vecEuclidNorm_nonneg u) h 2
    linarith

private lemma mem_table_of_vecNormSq_lt {k : ℕ} {v₀ v : Fin (k - 1) → ℤ} {table : List ℕ}
    (hv_le : vecNormSq v ≤ vecNormSq v₀)
    (htab : ∀ m : ℕ, 1 ≤ m → vecNormSq (kbonacciVec k (-(m : ℤ))) ≤ 4 * vecNormSq v₀ →
      m ∈ table)
    {m : ℕ} (hm : 1 ≤ m) (hdec : vecNormSq (v - kbonacciVec k (-(m : ℤ))) < vecNormSq v) :
    m ∈ table := by
  apply htab m hm
  rw [vecNormSq_le_four_mul_iff]
  have h1 : vecEuclidNorm v ≤ vecEuclidNorm v₀ := by
    rw [vecEuclidNorm_def, vecEuclidNorm_def]; exact Real.sqrt_le_sqrt (by exact_mod_cast hv_le)
  have h2 : vecEuclidNorm (v - kbonacciVec k (-(m : ℤ))) < vecEuclidNorm v := by
    rw [vecEuclidNorm_def, vecEuclidNorm_def]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hdec)
  have h3 : vecEuclidNorm (kbonacciVec k (-(m : ℤ))) ≤
      vecEuclidNorm v + vecEuclidNorm (v - kbonacciVec k (-(m : ℤ))) := by
    conv_lhs => rw [show kbonacciVec k (-(m : ℤ)) = v - (v - kbonacciVec k (-(m : ℤ))) by
      ext i; simp]
    rw [vecEuclidNorm_eq_euclideanNorm, vecEuclidNorm_eq_euclideanNorm,
      vecEuclidNorm_eq_euclideanNorm]
    have heq : WithLp.toLp 2 (fun i ↦ ((v - (v - kbonacciVec k (-(m : ℤ)))) i : ℝ)) =
        WithLp.toLp 2 (fun i ↦ (v i : ℝ)) -
          WithLp.toLp 2 (fun i ↦ ((v - kbonacciVec k (-(m : ℤ))) i : ℝ)) := by ext i; simp
    rw [heq]; exact norm_sub_le _ _
  linarith

theorem largeStepsLoopTrace_spec {k : ℕ} (hk : 2 ≤ k) {tbl : ℕ → Fin (k - 1) → ℤ}
    {table : List ℕ} (hsorted : table.Pairwise (· < ·))
    (htbl : ∀ n ∈ table, 1 ≤ n ∧ tbl n = kbonacciVec k (-(n : ℤ)))
    {v₀ v : Fin (k - 1) → ℤ} (hv_le : vecNormSq v ≤ vecNormSq v₀)
    (htab : ∀ m : ℕ, 1 ≤ m → vecNormSq (kbonacciVec k (-(m : ℤ))) ≤ 4 * vecNormSq v₀ →
      m ∈ table) :
    (largeStepsLoopTrace k hk tbl table v).val = largeStepsDecomp k hk v ∧
    (largeStepsLoopTrace k hk tbl table v).steps ≤
      (largeStepsDecomp k hk v).length * (table.length * k + 3 * k + 1) + 3 * k := by
  generalize hs : vecNormSq v = s
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    rw [largeStepsLoopTrace, largeStepsDecomp_def]
    by_cases hv : v = 0
    · rw [dite_eq_left hv, ite_eq_left hv]; simp
    · rw [dite_eq_right hv, ite_eq_right hv]; dsimp only
      have h1_mem : 1 ∈ table := by
        apply htab 1 le_rfl
        have h1_vec : kbonacciVec k (-(1 : ℕ) : ℤ) = Pi.single ⟨0, by omega⟩ 1 := by
          simpa using kbonacciVec_neg_of_mem_Icc (k := k) (i := 1) le_rfl (by omega)
        have h1_sq : vecNormSq (kbonacciVec k (-(1 : ℕ) : ℤ)) = 1 := by
          rw [h1_vec, vecNormSq_def]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 1)))]
          have h0 : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (k - 1)),
              (((Pi.single ⟨0, by omega⟩ (1 : ℤ) : Fin (k - 1) → ℤ) i).natAbs ^ 2) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]; simp
          simp [h0]
        have hv_pos : 1 ≤ vecNormSq v := vecNormSq_pos_iff.mpr hv
        omega
      have hne_tab : table ≠ [] := List.ne_nil_of_mem h1_mem
      obtain ⟨n₁, hn1_mem, hbest_val, hmin, htie⟩ :=
        closestInTableTrace_spec k tbl v hsorted hne_tab
      have hbest_steps : (closestInTableTrace k tbl v table).steps = table.length * k :=
        closestInTableTrace_steps k tbl v table
      rw [hbest_val]; dsimp only
      have hn1_pos : 1 ≤ n₁ := (htbl n₁ hn1_mem).1
      have htbl_n1 : tbl n₁ = kbonacciVec k (-(n₁ : ℤ)) := (htbl n₁ hn1_mem).2
      by_cases hdec : vecNormSq (v - tbl n₁) < vecNormSq v
      · rw [dite_eq_left hdec, dite_eq_left hdec]; dsimp only
        have hn1_eq : n₁ = closestKbonacciIndex k v := by
          apply le_antisymm
          · apply htie (closestKbonacciIndex k v)
            · exact mem_table_of_vecNormSq_lt hv_le htab (one_le_closestKbonacciIndex k v) (by
                have hle := vecNormSq_sub_closestKbonacciIndex_le k v hn1_pos
                rw [← htbl_n1] at hle; omega)
            · rw [(htbl _ (mem_table_of_vecNormSq_lt hv_le htab (one_le_closestKbonacciIndex k v)
                (by have hle := vecNormSq_sub_closestKbonacciIndex_le k v hn1_pos
                    rw [← htbl_n1] at hle; omega))).2]
              rw [htbl_n1]; exact vecNormSq_sub_closestKbonacciIndex_le k v hn1_pos
          · apply closestKbonacciIndex_le_of_vecNormSq_le hn1_pos
            rw [← htbl_n1]
            have hm_mem := mem_table_of_vecNormSq_lt hv_le htab (one_le_closestKbonacciIndex k v)
              (by have hle := vecNormSq_sub_closestKbonacciIndex_le k v hn1_pos
                  rw [← htbl_n1] at hle; omega)
            have hle := hmin (closestKbonacciIndex k v) hm_mem
            rwa [(htbl _ hm_mem).2] at hle
        rw [← hn1_eq, ← htbl_n1, ite_eq_left hdec]
        have hih := ih (vecNormSq (v - tbl n₁)) (hs ▸ hdec) (le_trans hdec.le hv_le) rfl
        refine ⟨congrArg (n₁ :: ·) hih.1, ?_⟩
        rw [List.length_cons, hbest_steps]
        have h2 := hih.2
        nlinarith
      · rw [dite_eq_right hdec]
        have hndec : ¬ vecNormSq (v - kbonacciVec k (-(closestKbonacciIndex k v : ℤ))) <
            vecNormSq v := by
          intro hlt
          have hm_mem := mem_table_of_vecNormSq_lt hv_le htab (one_le_closestKbonacciIndex k v) hlt
          have hle := hmin (closestKbonacciIndex k v) hm_mem
          rw [(htbl _ hm_mem).2] at hle
          omega
        rw [ite_eq_right hndec]
        have hss := smallStepsDecompTrace_spec k hk v
        refine ⟨hss.1, ?_⟩
        rw [hbest_steps]
        have h1_len : 1 ≤ (smallStepsDecomp k hk v).length := by
          have hne_ss : smallStepsDecomp k hk v ≠ [] := fun hemp ↦
            hv (by rw [← sum_smallStepsDecomp hk v, hemp]; simp)
          exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hne_ss).ne'
        nlinarith [hss.2]

/-- Instrumented Large Steps bound computation (`j_{lsb}`) using table horizon `M`. -/
def largeStepsBoundTrace (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (M : ℕ) : AlgTrace ℕ :=
  let tbl := kbonacciVecTableTrace k M hk
  let filt := filterCost (fun (n : ℕ) ↦ decide (vecNormSq (tbl.val n) ≤ 4 * vecNormSq v)) k
    (List.range' 1 M)
  let decomp := largeStepsLoopTrace k hk tbl.val filt.val v
  let j := k * (decomp.val.length - 1) + decomp.val.foldr max 0
  ⟨j, tbl.steps + filt.steps + decomp.steps + 2 * decomp.val.length + 1⟩

theorem largeStepsBoundTrace_spec {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (M : ℕ)
    (hM : ∀ n : ℕ, 1 ≤ n → vecEuclidNorm (kbonacciVec k (-(n : ℤ))) ≤ 2 * vecEuclidNorm v →
      n ≤ M) :
    (largeStepsBoundTrace k hk v M).val = largeStepsBound k hk v ∧
    (largeStepsBoundTrace k hk v M).steps ≤
      2 * k * M +
        (largeStepsDecomp k hk v).length *
          (k * ((List.range' 1 M).filter (fun (n : ℕ) ↦
            decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v))).length +
            3 * k + 3) +
        3 * k + 1 := by
  dsimp only [largeStepsBoundTrace]
  have htbl := kbonacciVecTableTrace_spec k M hk
  set tbl := kbonacciVecTableTrace k M hk
  have hfilt_val : (filterCost (fun (n : ℕ) ↦ decide (vecNormSq (tbl.val n) ≤ 4 * vecNormSq v)) k
      (List.range' 1 M)).val =
      (List.range' 1 M).filter
        (fun (n : ℕ) ↦ decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v)) := by
    rw [filterCost_val]
    refine List.filter_congr fun n hn ↦ ?_
    rw [mem_range'_one] at hn
    rw [htbl.1 n (by omega)]
  have hfilt_steps : (filterCost (fun (n : ℕ) ↦ decide (vecNormSq (tbl.val n) ≤ 4 * vecNormSq v)) k
      (List.range' 1 M)).steps = k * M := by
    rw [filterCost_steps, List.length_range', mul_comm]
  set table := (List.range' 1 M).filter
    (fun (n : ℕ) ↦ decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v))
  have hsorted : table.Pairwise (· < ·) := (pairwise_lt_range' 1 M).filter _
  have htbl_mem : ∀ n ∈ table, 1 ≤ n ∧ tbl.val n = kbonacciVec k (-(n : ℤ)) := fun n hn ↦ by
    have hr := mem_range'_one.mp (List.mem_filter.mp hn).1
    exact ⟨hr.1, htbl.1 n (by omega)⟩
  have htab : ∀ m : ℕ, 1 ≤ m → vecNormSq (kbonacciVec k (-(m : ℤ))) ≤ 4 * vecNormSq v →
      m ∈ table := fun m hm hsq ↦ by
    have hmM := hM m hm ((vecNormSq_le_four_mul_iff _ _).mp hsq)
    exact List.mem_filter.mpr ⟨mem_range'_one.mpr ⟨hm, by omega⟩, decide_eq_true hsq⟩
  have hloop := largeStepsLoopTrace_spec hk hsorted htbl_mem le_rfl htab
  rw [← hfilt_val] at hloop
  refine ⟨?_, ?_⟩
  · rw [hloop.1, ← largeStepsBound_def]
  · rw [hfilt_steps, hloop.1, hfilt_val]
    have hloop_s := hloop.2
    rw [hfilt_val] at hloop_s
    have htbl_s := htbl.2
    have hmul : (largeStepsDecomp k hk v).length * (table.length * k) =
        (largeStepsDecomp k hk v).length * (k * table.length) := by ring
    linarith

/-- Instrumented Large Steps algorithm: computes `j_{lsb}` via `largeStepsBoundTrace` and
executes `vecGreedyTrace`. -/
def largeStepsAlgTrace (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (M : ℕ) : AlgTrace (ℕ →₀ ℕ) :=
  let b := largeStepsBoundTrace k hk v M
  let g := vecGreedyTrace k v b.val
  ⟨g.val, b.steps + g.steps⟩

theorem largeStepsAlgTrace_val {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0)
    (M : ℕ) (hM : ∀ n : ℕ, 1 ≤ n → vecEuclidNorm (kbonacciVec k (-(n : ℤ))) ≤ 2 * vecEuclidNorm v →
      n ≤ M) :
    (largeStepsAlgTrace k hk v M).val = satisfyingRep k hk v := by
  dsimp only [largeStepsAlgTrace]
  rw [vecGreedyTrace_spec hk, (largeStepsBoundTrace_spec hk v M hM).1]
  exact vecZeckendorfGreedy_largeStepsBound hk hv

theorem largeStepsAlgTrace_steps_le {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (M : ℕ)
    (hM : ∀ n : ℕ, 1 ≤ n → vecEuclidNorm (kbonacciVec k (-(n : ℤ))) ≤ 2 * vecEuclidNorm v →
      n ≤ M) :
    (largeStepsAlgTrace k hk v M).steps ≤
      2 * k * M +
        (largeStepsDecomp k hk v).length *
          (k * ((List.range' 1 M).filter (fun (n : ℕ) ↦
            decide (vecNormSq (kbonacciVec k (-(n : ℤ))) ≤ 4 * vecNormSq v))).length +
            3 * k + 3) +
        3 * k + 1 +
        (k * (largeStepsBound k hk v + 2) +
          (k + (kbonacciDot k ((largeStepsBound k hk v : ℤ) + 2) v).natAbs /
            kbonacciNat k (largeStepsBound k hk v + 2)) + 2 * largeStepsBound k hk v) := by
  dsimp only [largeStepsAlgTrace]
  have hb := largeStepsBoundTrace_spec hk v M hM
  have hg := vecGreedyTrace_steps_le hk v (largeStepsBoundTrace k hk v M).val
  rw [hb.1] at hg ⊢
  omega

theorem largeStepsAlgTrace_steps_eq (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (M : ℕ) :
    (largeStepsAlgTrace k hk v M).steps =
      (largeStepsBoundTrace k hk v M).steps +
        (vecGreedyTrace k v (largeStepsBoundTrace k hk v M).val).steps := by rfl

end Papers.arxiv_2510_15923

end
