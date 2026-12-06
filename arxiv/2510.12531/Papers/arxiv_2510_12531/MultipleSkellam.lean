module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2510_12531.FiniteJumpProcesses

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Multidimensional $n$-Group and $3$-Group Interacting Skellam Processes (Section 2.1.1)

Formalizes Section 2.1.1 (lines 373–387) of Cinque and Orsingher (*Interacting point processes*,
`arXiv:2510.12531`):
- nonzero sign vectors `SignStep n` ($3^n - 1$) and canonical positive half `PosSignStep n`
  ($(3^n - 1)/2$) parametrizing the independent classical Skellam components (`card_posSignStep`);
- general $n$-group interacting Skellam processes (`IsNGroupInteractingSkellamProcess`), their
  joint complex Laurent PGF (`mvComplexLaurentPGF_sub`, `mvComplexLaurentPGF_eval`), their
  $(3^n - 1)/2$ classical Skellam decomposition (`identDistrib_finset_skellam_sum`,
  `identDistrib_eval_skellam_sum`), coordinate marginal laws
  (`isNonhomogeneousSkellamProcess_coord`), and existence
  (`exists_isNGroupInteractingSkellamProcess`);
- explicit $3$-group interacting Skellam model `(2.17)` with all $13$ Skellam components and $15$
  rate functions (`IsThreeGroupInteractingSkellamProcess`, `identDistrib_finset_decomposition`)
  and its order-$3$ generalized Skellam signed-sum property
  (`isGeneralizedSkellamProcess_signed_sum`).

## Source correspondence

- Section 2.1.1, lines 373–387,
  including Eq. `(2.17)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. General $n$-group interacting Skellam model (Section 2.1.1, lines 373–387) -/

/-- A nonzero sign-jump vector $v \in \{-1, 0, 1\}^n \setminus \{0\}$ representing a simultaneous
single-unit change across $n$ interacting groups (Section 2.1.1). -/
@[expose]
def SignStep (n : ℕ) : Type :=
  {v : Fin n → ℤ // (∀ i : Fin n, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ v ≠ 0}

instance instDecidableEqSignStep (n : ℕ) : DecidableEq (SignStep n) :=
  inferInstanceAs
    (DecidableEq {v : Fin n → ℤ // (∀ i : Fin n, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ v ≠ 0})

/-- Encoding of the three elementary coordinate jumps `{-1, 0, 1}` by `Fin 3`. -/
@[expose]
def signVal : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

/-- Equivalence between `Fin n → Fin 3` and `{-1, 0, 1}`-valued tuples on `Fin n`. -/
@[expose]
def signTupleEquiv (n : ℕ) :
    (Fin n → Fin 3) ≃ {v : Fin n → ℤ // ∀ i : Fin n, v i = -1 ∨ v i = 0 ∨ v i = 1} where
  toFun f := ⟨fun i : Fin n ↦ signVal (f i), fun i : Fin n ↦ by
    generalize h : f i = a; fin_cases a <;> simp [signVal, h]⟩
  invFun v i := if v.1 i = -1 then 0 else if v.1 i = 0 then 1 else 2
  left_inv f := by
    ext i; change (if signVal (f i) = -1 then (0 : Fin 3) else
      if signVal (f i) = 0 then 1 else 2).1 = (f i).1
    generalize h : f i = a; fin_cases a <;> simp [signVal]
  right_inv v := by
    apply Subtype.ext; ext i; rcases v.2 i with h | h | h <;> simp [signVal, h]

instance instFintypeSignStep (n : ℕ) : Fintype (SignStep n) :=
  Fintype.ofEquiv {f : Fin n → Fin 3 // (signTupleEquiv n f).1 ≠ 0}
    { toFun := fun f ↦ ⟨(signTupleEquiv n f.1).1, (signTupleEquiv n f.1).2, f.2⟩
      invFun := fun s ↦
        ⟨(signTupleEquiv n).symm ⟨s.1, s.2.1⟩, by
          rw [(signTupleEquiv n).apply_symm_apply]; exact s.2.2⟩
      left_inv := fun f ↦ Subtype.ext ((signTupleEquiv n).symm_apply_apply f.1)
      right_inv := fun s ↦ by
        have h := (signTupleEquiv n).apply_symm_apply ⟨s.1, s.2.1⟩
        exact @Subtype.ext (Fin n → ℤ) _ _ _ (congrArg (fun x ↦ x.1) h) }

instance instNegSignStep (n : ℕ) : Neg (SignStep n) where
  neg s := ⟨-s.1, ⟨fun i ↦ by
    rcases s.2.1 i with h | h | h <;> simp [Pi.neg_apply, h], neg_ne_zero.mpr s.2.2⟩⟩

@[simp]
lemma SignStep.val_neg {n : ℕ} (s : SignStep n) : (-s).1 = -s.1 := by rfl

/-- Option-bijection between `SignStep n` plus `none` (the zero step) and `Fin n → Fin 3`. -/
@[expose]
def optionSignStepEquiv (n : ℕ) : Option (SignStep n) ≃ (Fin n → Fin 3) where
  toFun
    | none => fun _ ↦ 1
    | some s => (signTupleEquiv n).symm ⟨s.1, s.2.1⟩
  invFun f :=
    if h : (signTupleEquiv n f).1 = 0 then none
    else some ⟨(signTupleEquiv n f).1, (signTupleEquiv n f).2, h⟩
  left_inv x := by
    cases x with
    | none =>
      have h0 : (signTupleEquiv n fun _ ↦ 1).1 = 0 := by ext i; rfl
      simp [h0]
    | some s =>
      have h := (signTupleEquiv n).apply_symm_apply ⟨s.1, s.2.1⟩
      have hne : (signTupleEquiv n ((signTupleEquiv n).symm ⟨s.1, s.2.1⟩)).1 ≠ 0 := by
        rw [h]; exact s.2.2
      simp only [hne, ↓reduceDIte]
      exact congrArg some (@Subtype.ext (Fin n → ℤ) _ _ _ (congrArg (fun y ↦ y.1) h))
  right_inv f := by
    by_cases h : (signTupleEquiv n f).1 = 0
    · simp only [h, ↓reduceDIte]
      ext i
      have hi : signVal (f i) = 0 := congrFun h i
      generalize hfi : f i = a at hi ⊢
      fin_cases a <;> simp [signVal] at hi ⊢
    · simp only [h, ↓reduceDIte]
      exact (signTupleEquiv n).symm_apply_apply f

/-- There are $3^n - 1$ nonzero sign-jump vectors in $\{-1, 0, 1\}^n \setminus \{0\}$. -/
theorem card_signStep (n : ℕ) : Fintype.card (SignStep n) = 3 ^ n - 1 := by
  have h := Fintype.card_congr (optionSignStepEquiv n)
  rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- Every `SignStep` has at least one nonzero coordinate. -/
theorem SignStep.exists_ne_zero {n : ℕ} (s : SignStep n) : ∃ i : Fin n, s.1 i ≠ 0 := by
  by_contra hall; push Not at hall; exact s.2.2 (funext hall)

/-- First nonzero coordinate of a `SignStep`. -/
@[expose]
def SignStep.leadIdx {n : ℕ} (s : SignStep n) : Fin n :=
  Fin.find (fun i : Fin n ↦ s.1 i ≠ 0) s.exists_ne_zero

private lemma leadIdx_neg {n : ℕ} (s : SignStep n) : (-s).leadIdx = s.leadIdx := by
  rw [SignStep.leadIdx, Fin.find_eq_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hspec := Fin.find_spec s.exists_ne_zero
    simpa [SignStep.leadIdx] using hspec
  · have hmin := Fin.find_min s.exists_ne_zero hj
    simpa using hmin

private lemma apply_leadIdx_eq_one_or_neg_one {n : ℕ} (s : SignStep n) :
    s.1 s.leadIdx = 1 ∨ s.1 s.leadIdx = -1 := by
  have hne : s.1 s.leadIdx ≠ 0 := Fin.find_spec s.exists_ne_zero
  rcases s.2.1 s.leadIdx with h | h | h
  · exact Or.inr h
  · exact absurd h hne
  · exact Or.inl h

/-- Canonical positive half of `SignStep n`: nonzero sign vectors in $\{-1, 0, 1\}^n$ whose first
nonzero coordinate equals $+1$, parametrizing the $(3^n - 1)/2$ classical Skellam processes in
Section 2.1.1. -/
@[expose]
def PosSignStep (n : ℕ) : Type :=
  {s : SignStep n // s.1 s.leadIdx = 1}

instance instDecidableEqPosSignStep (n : ℕ) : DecidableEq (PosSignStep n) :=
  inferInstanceAs (DecidableEq {s : SignStep n // s.1 s.leadIdx = 1})

instance instFintypePosSignStep (n : ℕ) : Fintype (PosSignStep n) :=
  Subtype.fintype (fun s : SignStep n ↦ s.1 s.leadIdx = 1)

private def posNegSignStepEquiv (n : ℕ) : PosSignStep n ⊕ PosSignStep n ≃ SignStep n where
  toFun
    | Sum.inl s => s.1
    | Sum.inr s => -s.1
  invFun u :=
    if h : u.1 u.leadIdx = 1 then Sum.inl ⟨u, h⟩
    else Sum.inr ⟨-u, by
      rcases apply_leadIdx_eq_one_or_neg_one u with h1 | hneg
      · exact absurd h1 h
      · rw [leadIdx_neg, SignStep.val_neg, Pi.neg_apply, hneg]; norm_num⟩
  left_inv x := by
    cases x with
    | inl s =>
      simp only [s.2, ↓reduceDIte]
      rfl
    | inr s =>
      have hneg : (-s.1).1 (-s.1).leadIdx = -1 := by
        rw [leadIdx_neg, SignStep.val_neg, Pi.neg_apply, s.2]
      have hne1 : (-s.1).1 (-s.1).leadIdx ≠ 1 := by omega
      simp only [hne1, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Subtype.ext; ext i; simp
  right_inv u := by
    by_cases h : u.1 u.leadIdx = 1
    · simp [h]
    · simp only [h, ↓reduceDIte]; apply Subtype.ext; ext i; simp

/-- **Cardinality of `PosSignStep n` (Section 2.1.1, line 386)**: an $n$-group interacting
Skellam model with unit-step interactions decomposes into $(3^n - 1) / 2$ classical Skellam
components. -/
theorem card_posSignStep (n : ℕ) : Fintype.card (PosSignStep n) = (3 ^ n - 1) / 2 := by
  have hsum := Fintype.card_congr (posNegSignStepEquiv n)
  rw [Fintype.card_sum, card_signStep] at hsum
  omega

/-- For $n = 2$ groups, there are $(3^2 - 1)/2 = 4$ classical Skellam processes (Theorem 2.1). -/
theorem card_posSignStep_two : Fintype.card (PosSignStep 2) = 4 := by
  rw [card_posSignStep]; norm_num

/-- For $n = 3$ groups, there are $(3^3 - 1)/2 = 13$ classical Skellam processes (Eq. `(2.17)`). -/
theorem card_posSignStep_three : Fintype.card (PosSignStep 3) = 13 := by
  rw [card_posSignStep]; norm_num

/-- An **$n$-group interacting Skellam-type process** (Section 2.1.1, lines 373–387) is a
$\mathbb{Z}^n$-valued process $N$ starting a.s. at $n_0$, with independent increments,
left-continuity in probability, and infinitesimal transition rates `rPos s t` along $+s$ and
`rNeg s t` along $-s$ (`s : PosSignStep n`), with stay rate $1 - \sum_s (r^+(s, t) + r^-(s, t))$.
-/
def IsNGroupInteractingSkellamProcess (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ → Ω → (Fin n → ℤ)) (n₀ : Fin n → ℤ)
    (rPos rNeg : PosSignStep n → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) ∧
    (∀ᵐ ω ∂P, N 0 ω = n₀) ∧
    HasIndepIncrements (fun t : ℝ≥0 ↦ N t) P ∧
    (∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0)) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t →
      (∀ s : PosSignStep n,
        HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = s.1.1})
          (rPos s t) (Ici 0) 0 ∧
        HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = -s.1.1})
          (rNeg s t) (Ici 0) 0) ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω = N t ω})
        (-∑ s : PosSignStep n, (rPos s t + rNeg s t)) (Ici 0) 0

theorem isNGroupInteractingSkellamProcess_iff (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ → Ω → (Fin n → ℤ)) (n₀ : Fin n → ℤ)
    (rPos rNeg : PosSignStep n → ℝ → ℝ) :
    IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg ↔
      IsProbabilityMeasure P ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)) ∧
        (∀ᵐ ω ∂P, N 0 ω = n₀) ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ N t) P ∧
        (∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | N t ω ≠ N s ω}) (𝓝[<] t) (𝓝 0)) ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t →
          (∀ s : PosSignStep n,
            HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = s.1.1})
              (rPos s t) (Ici 0) 0 ∧
            HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = -s.1.1})
              (rNeg s t) (Ici 0) 0) ∧
          HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω = N t ω})
            (-∑ s : PosSignStep n, (rPos s t + rNeg s t)) (Ici 0) 0 := by rfl

private lemma rFun_pos_eq {n : ℕ} (rPos rNeg : PosSignStep n → ℝ → ℝ) (s : PosSignStep n) (t : ℝ) :
    (∑ s' : PosSignStep n,
      ((if s'.1.1 = s.1.1 then rPos s' t else 0) +
        (if -s'.1.1 = s.1.1 then rNeg s' t else 0))) = rPos s t := by
  rw [Finset.sum_eq_single s]
  · have hne : -s.1.1 ≠ s.1.1 := fun h ↦ by
      have h1 : (-s.1.1) s.1.leadIdx = s.1.1 s.1.leadIdx := congrFun h _
      rw [Pi.neg_apply, s.2] at h1; omega
    simp [hne]
  · intro s' _ hs'
    have h1 : s'.1.1 ≠ s.1.1 := fun h ↦ hs' (Subtype.ext (Subtype.ext h))
    have h2 : -s'.1.1 ≠ s.1.1 := fun h ↦ by
      have h12 := congrArg (posNegSignStepEquiv n).symm (Subtype.ext h : -s'.1 = s.1)
      have hL : (posNegSignStepEquiv n).symm (-s'.1) = Sum.inr s' :=
        (posNegSignStepEquiv n).symm_apply_apply (Sum.inr s')
      have hR : (posNegSignStepEquiv n).symm s.1 = Sum.inl s :=
        (posNegSignStepEquiv n).symm_apply_apply (Sum.inl s)
      rw [hL, hR] at h12; cases h12
    simp [h1, h2]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma rFun_neg_eq {n : ℕ} (rPos rNeg : PosSignStep n → ℝ → ℝ) (s : PosSignStep n) (t : ℝ) :
    (∑ s' : PosSignStep n,
      ((if s'.1.1 = -s.1.1 then rPos s' t else 0) +
        (if -s'.1.1 = -s.1.1 then rNeg s' t else 0))) = rNeg s t := by
  rw [Finset.sum_eq_single s]
  · have hne : s.1.1 ≠ -s.1.1 := fun h ↦ by
      have h1 : s.1.1 s.1.leadIdx = (-s.1.1) s.1.leadIdx := congrFun h _
      rw [Pi.neg_apply, s.2] at h1; omega
    simp [hne]
  · intro s' _ hs'
    have h1 : s'.1.1 ≠ -s.1.1 := fun h ↦ by
      have h12 := congrArg (posNegSignStepEquiv n).symm (Subtype.ext h : s'.1 = -s.1)
      have hL : (posNegSignStepEquiv n).symm s'.1 = Sum.inl s' :=
        (posNegSignStepEquiv n).symm_apply_apply (Sum.inl s')
      have hR : (posNegSignStepEquiv n).symm (-s.1) = Sum.inr s :=
        (posNegSignStepEquiv n).symm_apply_apply (Sum.inr s)
      rw [hL, hR] at h12; cases h12
    have h2 : -s'.1.1 ≠ -s.1.1 := fun h ↦ hs' (Subtype.ext (Subtype.ext (neg_inj.mp h)))
    simp [h1, h2]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma mvComplexLaurentPGF_of_nGroup {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → (Fin n → ℤ)} {n₀ : Fin n → ℤ}
    {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hN : IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg)
    (hcontPos : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hcontNeg : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0))
    {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖z i‖ = 1) :
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      mvComplexLaurentPGF (fun ω ↦ N t ω - N s ω) P z =
        Complex.exp (-∑ s' : PosSignStep n,
          ((cumulativeRate (rPos s') s t : ℂ) * (1 - ∏ i, z i ^ (s'.1.1 i)) +
            (cumulativeRate (rNeg s') s t : ℂ) * (1 - ∏ i, z i ^ (-s'.1.1 i))))) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t →
      mvComplexLaurentPGF (N t) P z =
        (∏ i : Fin n, z i ^ (n₀ i)) * Complex.exp (-∑ s' : PosSignStep n,
          ((cumulativeRate (rPos s') 0 t : ℂ) * (1 - ∏ i, z i ^ (s'.1.1 i)) +
            (cumulativeRate (rNeg s') 0 t : ℂ) * (1 - ∏ i, z i ^ (-s'.1.1 i))))) := by
  classical
  have := hN.1
  let e := posNegSignStepEquiv n
  let J : Finset (Fin n → ℤ) := Finset.univ.image fun u : SignStep n ↦ u.1
  have h0J : (0 : Fin n → ℤ) ∉ J := by
    simp only [J, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u hu; exact u.2.2 hu
  let rFun : (Fin n → ℤ) → ℝ → ℝ := fun v t ↦
    ∑ s : PosSignStep n,
      ((if s.1.1 = v then rPos s t else 0) + (if -s.1.1 = v then rNeg s t else 0))
  have hinj_u : Function.Injective (fun u : SignStep n ↦ u.1) := fun _ _ h ↦ Subtype.ext h
  have hr_sum_eval : ∀ t, (∑ v ∈ J, rFun v t) = ∑ s : PosSignStep n, (rPos s t + rNeg s t) := by
    intro t
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj_u h), ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [e, posNegSignStepEquiv, Equiv.coe_fn_mk, SignStep.val_neg]
    simp_rw [rFun, rFun_pos_eq, rFun_neg_eq, ← Finset.sum_add_distrib]
  have hcont_r : ∀ v ∈ J, ContinuousOn (rFun v) (Ici 0) := fun v _ ↦
    continuousOn_finsetSum Finset.univ fun s _ ↦
      ContinuousOn.add
        (by split_ifs <;> [exact hcontPos s; exact continuousOn_const])
        (by split_ifs <;> [exact hcontNeg s; exact continuousOn_const])
  have hjump_J : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ v ∈ J,
      HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω - N t ω = v}) (rFun v t) (Ici 0) 0 := by
    intro t ht v hv
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    rcases e.surjective u with ⟨s, hs⟩
    rcases s with s | s
    · have hu : u.1 = s.1.1 := by
        simpa [e, posNegSignStepEquiv] using (congrArg Subtype.val hs).symm
      rw [hu, show rFun s.1.1 t = rPos s t from rFun_pos_eq rPos rNeg s t]
      exact ((hN.2.2.2.2.2 ht).1 s).1
    · have hu : u.1 = -s.1.1 := by
        simpa [e, posNegSignStepEquiv, SignStep.val_neg] using (congrArg Subtype.val hs).symm
      rw [hu, show rFun (-s.1.1) t = rNeg s t from rFun_neg_eq rPos rNeg s t]
      exact ((hN.2.2.2.2.2 ht).1 s).2
  have hstay_J : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | N (t + δ) ω = N t ω})
        (-∑ v ∈ J, rFun v t) (Ici 0) 0 := fun t ht ↦ by
    rw [hr_sum_eval t]; exact (hN.2.2.2.2.2 ht).2
  have hbase := mvComplexLaurentPGF_of_infinitesimal_jumps h0J hcont_r hN.2.1 hN.2.2.1
    hN.2.2.2.1 hN.2.2.2.2.1 hjump_J hstay_J hz
  have hsum_rate : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (∑ v ∈ J, (cumulativeRate (rFun v) a b : ℂ) * (1 - ∏ i, z i ^ (v i))) =
        ∑ s' : PosSignStep n,
          ((cumulativeRate (rPos s') a b : ℂ) * (1 - ∏ i, z i ^ (s'.1.1 i)) +
            (cumulativeRate (rNeg s') a b : ℂ) * (1 - ∏ i, z i ^ (-s'.1.1 i))) := by
    intro a b _ _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj_u h), ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [e, posNegSignStepEquiv, Equiv.coe_fn_mk, SignStep.val_neg]
    have hc1 : ∀ s' : PosSignStep n,
        cumulativeRate (rFun s'.1.1) a b = cumulativeRate (rPos s') a b := fun s' ↦ by
      rw [cumulativeRate_def, cumulativeRate_def]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ rFun_pos_eq rPos rNeg s' τ
    have hc2 : ∀ s' : PosSignStep n,
        cumulativeRate (rFun (-s'.1.1)) a b = cumulativeRate (rNeg s') a b := fun s' ↦ by
      rw [cumulativeRate_def, cumulativeRate_def]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ rFun_neg_eq rPos rNeg s' τ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [hc1 s', hc2 s']; simp [Pi.neg_apply]
  refine ⟨fun s t hs hst ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hbase.1 hs hst, hsum_rate hs hst]
  · rw [hbase.2 ht, hsum_rate le_rfl ht]

/-- Joint complex Laurent PGF of the increment $N(t) - N(s)$ on the unit torus $\forall i,\,
\|z_i\| = 1$ for an $n$-group interacting Skellam process (Section 2.1.1). -/
theorem IsNGroupInteractingSkellamProcess.mvComplexLaurentPGF_sub {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → (Fin n → ℤ)} {n₀ : Fin n → ℤ}
    {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hN : IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg)
    (hcontPos : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hcontNeg : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖z i‖ = 1) :
    mvComplexLaurentPGF (fun ω ↦ N t ω - N s ω) P z =
      Complex.exp (-∑ s' : PosSignStep n,
        ((cumulativeRate (rPos s') s t : ℂ) * (1 - ∏ i, z i ^ (s'.1.1 i)) +
          (cumulativeRate (rNeg s') s t : ℂ) * (1 - ∏ i, z i ^ (-s'.1.1 i)))) :=
  (mvComplexLaurentPGF_of_nGroup hN hcontPos hcontNeg hz).1 hs hst

/-- Joint complex Laurent PGF of $N(t)$ on the unit torus $\forall i,\, \|z_i\| = 1$ for an
$n$-group interacting Skellam process (Section 2.1.1). -/
theorem IsNGroupInteractingSkellamProcess.mvComplexLaurentPGF_eval {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → (Fin n → ℤ)} {n₀ : Fin n → ℤ}
    {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hN : IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg)
    (hcontPos : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hcontNeg : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) {z : Fin n → ℂ} (hz : ∀ i : Fin n, ‖z i‖ = 1) :
    mvComplexLaurentPGF (N t) P z =
      (∏ i : Fin n, z i ^ (n₀ i)) * Complex.exp (-∑ s' : PosSignStep n,
        ((cumulativeRate (rPos s') 0 t : ℂ) * (1 - ∏ i, z i ^ (s'.1.1 i)) +
          (cumulativeRate (rNeg s') 0 t : ℂ) * (1 - ∏ i, z i ^ (-s'.1.1 i)))) :=
  (mvComplexLaurentPGF_of_nGroup hN hcontPos hcontNeg hz).2 ht

/-- **Finite-dimensional $(3^n - 1)/2$ classical Skellam decomposition (Section 2.1.1, line 386)**:
any $n$-group interacting Skellam process $N$ agrees in finite-dimensional distribution (over every
finite time set $I \subseteq [0, \infty)$) with
$n_0 + \sum_{s \in \mathrm{PosSignStep}\,n} S_s \cdot s$,
where $(S_s)$ are $(3^n - 1)/2$ mutually independent classical non-homogeneous Skellam processes
with rates $(r^+(s), r^-(s))$. -/
theorem IsNGroupInteractingSkellamProcess.identDistrib_finset_skellam_sum {n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {N : ℝ → Ω → (Fin n → ℤ)} {n₀ : Fin n → ℤ}
    {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hN : IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg)
    (hrPos_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rPos s r)
    (hrNeg_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rNeg s r)
    (hrPos_cont : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hrNeg_cont : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0))
    {S : PosSignStep n → ℝ → Ω' → ℤ}
    (hS : ∀ s : PosSignStep n, IsNonhomogeneousSkellamProcess Q (S s) 0 (rPos s) (rNeg s))
    (hind : iIndepFun (fun (s : PosSignStep n) ω' (t : ℝ≥0) ↦ S s t ω') Q)
    (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : I) ↦ N (t : ℝ) ω)
      (fun ω' (t : I) i ↦ n₀ i + ∑ s : PosSignStep n, S s (t : ℝ) ω' * s.1.1 i) P Q := by
  classical
  have := hN.1
  let Y : ℝ → Ω' → (Fin n → ℤ) := fun t ω' i ↦ n₀ i + ∑ s : PosSignStep n, S s t ω' * s.1.1 i
  have hmY : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (Y t) := fun t ht ↦
    measurable_pi_iff.mpr fun i ↦ measurable_const.add
      (Finset.measurable_sum Finset.univ fun s _ ↦
        ((hS s).measurable_eval ht).mul measurable_const)
  have hY0 : ∀ᵐ ω' ∂Q, Y 0 ω' = n₀ := by
    filter_upwards [ae_all_iff.mpr fun s ↦ (hS s).ae_zero] with ω' hω'
    ext i; simp [Y, hω']
  have hY_ii : HasIndepIncrements (fun t : ℝ≥0 ↦ Y t) Q := by
    have hpi := hasIndepIncrements_pi_of_iIndepFun
      (fun s t ht ↦ (hS s).measurable_eval ht) (fun s ↦ (hS s).hasIndepIncrements) hind
    let ψ : (PosSignStep n → ℤ) →+ (Fin n → ℤ) :=
      { toFun := fun f i ↦ ∑ s : PosSignStep n, f s * s.1.1 i
        map_zero' := by ext i; simp
        map_add' := fun f g ↦ by ext i; simp [add_mul, Finset.sum_add_distrib] }
    have hmap := hpi.map' (f := ψ) Measurable.of_discrete
    intro k t ht
    refine (hmap k t ht).congr fun j ↦ Eventually.of_forall fun ω' ↦ ?_
    ext i; dsimp [ψ, Y]; ring
  refine identDistrib_finset_of_hasIndepIncrements_init hN.2.2.2.1 hY_ii hN.2.1 hmY hN.2.2.1 hY0
    (fun s t hs hst ↦ ?_) I
  have hmNs : Measurable (fun ω ↦ N t ω - N s ω) := (hN.2.1 (hs.trans hst)).sub (hN.2.1 hs)
  have hmYs : Measurable (fun ω' ↦ Y t ω' - Y s ω') := (hmY (hs.trans hst)).sub (hmY hs)
  refine identDistrib_of_mvComplexLaurentPGF_sphere_eq hmNs.aemeasurable hmYs.aemeasurable
    fun z hz ↦ ?_
  rw [hN.mvComplexLaurentPGF_sub hrPos_cont hrNeg_cont hs hst hz]
  have hz_ne : ∀ i : Fin n, z i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (by rw [hz i]; exact one_ne_zero)
  let hs_nn : ℝ≥0 := ⟨s, hs⟩
  let ht_nn : ℝ≥0 := ⟨t, hs.trans hst⟩
  have hind_sub : iIndepFun (fun (s' : PosSignStep n) ω' ↦ S s' t ω' - S s' s ω') Q :=
    hind.comp (fun _ f ↦ f ht_nn - f hs_nn) fun _ ↦
      (measurable_pi_apply ht_nn).sub (measurable_pi_apply hs_nn)
  let φ : PosSignStep n → ℤ → ℂ := fun s' k ↦ (∏ i : Fin n, z i ^ (s'.1.1 i)) ^ k
  have hYdiff : ∀ ω', (∏ i : Fin n, z i ^ (Y t ω' i - Y s ω' i)) =
      ∏ s' : PosSignStep n, φ s' (S s' t ω' - S s' s ω') := by
    intro ω'
    have heq1 : ∀ i : Fin n, Y t ω' i - Y s ω' i =
        ∑ s' : PosSignStep n, (S s' t ω' - S s' s ω') * s'.1.1 i := fun i ↦ by
      dsimp [Y]; simp [← Finset.sum_sub_distrib, sub_mul]
    simp_rw [heq1, complex_zpow_sum Finset.univ (hz_ne _)]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun s' _ ↦ ?_
    dsimp [φ]; rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_mul, mul_comm]
  have hind_φ : iIndepFun (fun s' ω' ↦ φ s' (S s' t ω' - S s' s ω')) Q :=
    hind_sub.comp φ fun _ ↦ Measurable.of_discrete
  have hmeas_φ : ∀ s' : PosSignStep n,
      AEStronglyMeasurable (fun ω' ↦ φ s' (S s' t ω' - S s' s ω')) Q := fun s' ↦
    (Measurable.of_discrete.comp
      (((hS s').measurable_eval (hs.trans hst)).sub
        ((hS s').measurable_eval hs))).aestronglyMeasurable
  rw [mvComplexLaurentPGF_apply]
  change _ = ∫ ω', ∏ i : Fin n, z i ^ (Y t ω' i - Y s ω' i) ∂Q
  simp_rw [hYdiff, hind_φ.integral_fun_prod_eq_prod_integral hmeas_φ]
  have hfactor : ∀ s' : PosSignStep n,
      (∫ ω', φ s' (S s' t ω' - S s' s ω') ∂Q) =
        Complex.exp (-((cumulativeRate (rPos s') s t : ℂ) * (1 - ∏ i, z i ^ (s'.1.1 i)) +
          (cumulativeRate (rNeg s') s t : ℂ) * (1 - ∏ i, z i ^ (-s'.1.1 i)))) := by
    intro s'
    have hlaw := (hS s').hasLaw_sub hs hst
    let w : ℂ := ∏ i : Fin n, z i ^ (s'.1.1 i)
    have hw_ne : w ≠ 0 := by
      dsimp [w]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hz_ne i)
    have hwinv : w⁻¹ = ∏ i : Fin n, z i ^ (-s'.1.1 i) := by
      dsimp [w]; rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ (zpow_neg (z i) (s'.1.1 i)).symm
    have hpgf : (∫ ω', φ s' (S s' t ω' - S s' s ω') ∂Q) =
        complexLaurentPGF id (TauCeti.Probability.skellamMeasure
          (cumulativeRate (rPos s') s t).toNNReal (cumulativeRate (rNeg s') s t).toNNReal) w := by
      rw [complexLaurentPGF_apply]
      change ∫ ω', w ^ (S s' t ω' - S s' s ω') ∂Q = _
      exact hlaw.integral_comp Measurable.of_discrete.aestronglyMeasurable
    rw [hpgf, skellamMeasure_complexLaurentPGF _ _ hw_ne,
      Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hrPos_nn s') hs t),
      Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hrNeg_nn s') hs t), hwinv]
    congr 1; ring
  simp_rw [hfactor, ← Complex.exp_sum, Finset.sum_neg_distrib]

/-- Marginal equality in law at any single time `t ≥ 0` for the $(3^n - 1)/2$ classical Skellam
decomposition of an $n$-group interacting Skellam process. -/
theorem IsNGroupInteractingSkellamProcess.identDistrib_eval_skellam_sum {n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {N : ℝ → Ω → (Fin n → ℤ)} {n₀ : Fin n → ℤ}
    {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hN : IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg)
    (hrPos_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rPos s r)
    (hrNeg_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rNeg s r)
    (hrPos_cont : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hrNeg_cont : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0))
    {S : PosSignStep n → ℝ → Ω' → ℤ}
    (hS : ∀ s : PosSignStep n, IsNonhomogeneousSkellamProcess Q (S s) 0 (rPos s) (rNeg s))
    (hind : iIndepFun (fun (s : PosSignStep n) ω' (t : ℝ≥0) ↦ S s t ω') Q)
    {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (N t)
      (fun ω' i ↦ n₀ i + ∑ s : PosSignStep n, S s t ω' * s.1.1 i) P Q := by
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  exact (hN.identDistrib_finset_skellam_sum hrPos_nn hrNeg_nn hrPos_cont hrNeg_cont hS hind
    {t₀}).comp (measurable_pi_apply ⟨t₀, Finset.mem_singleton_self t₀⟩)

/-- Coordinate positive jump rate of the `i`-th component of an $n$-group interacting Skellam
process. -/
def nGroupCoordPosRate {n : ℕ} (rPos rNeg : PosSignStep n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ s : PosSignStep n,
    ((if s.1.1 i = 1 then rPos s t else 0) + (if s.1.1 i = -1 then rNeg s t else 0))

/-- Coordinate negative jump rate of the `i`-th component of an $n$-group interacting Skellam
process. -/
def nGroupCoordNegRate {n : ℕ} (rPos rNeg : PosSignStep n → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ s : PosSignStep n,
    ((if s.1.1 i = -1 then rPos s t else 0) + (if s.1.1 i = 1 then rNeg s t else 0))

/-- Every coordinate $N_i$ of an $n$-group interacting Skellam process is a non-homogeneous
classical
Skellam process (Section 2.1.1, lines 375 and 386). -/
theorem IsNGroupInteractingSkellamProcess.isNonhomogeneousSkellamProcess_coord {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → (Fin n → ℤ)}
    {n₀ : Fin n → ℤ} {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hN : IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg)
    (hrPos_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rPos s r)
    (hrNeg_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rNeg s r)
    (hrPos_cont : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hrNeg_cont : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0))
    (i : Fin n) :
    IsNonhomogeneousSkellamProcess P (fun t ω ↦ N t ω i) (n₀ i)
      (nGroupCoordPosRate rPos rNeg i) (nGroupCoordNegRate rPos rNeg i) := by
  rw [isNonhomogeneousSkellamProcess_iff]
  have := hN.1
  refine ⟨hN.1, fun t ht ↦ (measurable_pi_apply i).comp (hN.2.1 ht),
    hN.2.2.1.mono fun ω hω ↦ congrFun hω i, ?_, ?_⟩
  · let πᵢ : (Fin n → ℤ) →+ ℤ :=
      { toFun := fun f ↦ f i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact hN.2.2.2.1.map' (f := πᵢ) Measurable.of_discrete
  · intro a b ha hab
    have hm : Measurable (fun ω ↦ N b ω i - N a ω i) :=
      ((measurable_pi_apply i).comp (hN.2.1 (ha.trans hab))).sub
        ((measurable_pi_apply i).comp (hN.2.1 ha))
    have hpos_nn : 0 ≤ cumulativeRate (nGroupCoordPosRate rPos rNeg i) a b :=
      cumulativeRate_nonneg_of_nonnegOn (fun r hr ↦ Finset.sum_nonneg fun s _ ↦ add_nonneg
        (by split_ifs <;> [exact hrPos_nn s r hr; exact le_rfl])
        (by split_ifs <;> [exact hrNeg_nn s r hr; exact le_rfl])) ha b
    have hneg_nn : 0 ≤ cumulativeRate (nGroupCoordNegRate rPos rNeg i) a b :=
      cumulativeRate_nonneg_of_nonnegOn (fun r hr ↦ Finset.sum_nonneg fun s _ ↦ add_nonneg
        (by split_ifs <;> [exact hrPos_nn s r hr; exact le_rfl])
        (by split_ifs <;> [exact hrNeg_nn s r hr; exact le_rfl])) ha b
    have hid : IdentDistrib (fun ω ↦ N b ω i - N a ω i) id P
        (TauCeti.Probability.skellamMeasure
          (cumulativeRate (nGroupCoordPosRate rPos rNeg i) a b).toNNReal
          (cumulativeRate (nGroupCoordNegRate rPos rNeg i) a b).toNNReal) := by
      refine identDistrib_of_complexLaurentPGF_sphere_eq hm.aemeasurable aemeasurable_id
        fun z hz ↦ ?_
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
      let zvec : Fin n → ℂ := fun j ↦ if j = i then z else 1
      have hzvec : ∀ j : Fin n, ‖zvec j‖ = 1 := fun j ↦ by
        dsimp [zvec]; split_ifs <;> simp [hz]
      have hsub_pgf : complexLaurentPGF (fun ω ↦ N b ω i - N a ω i) P z =
          mvComplexLaurentPGF (fun ω ↦ N b ω - N a ω) P zvec := by
        rw [complexLaurentPGF_apply, mvComplexLaurentPGF_apply]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.sub_apply]
        rw [Finset.prod_eq_single i]
        · simp [zvec]
        · intro j _ hji; simp [zvec, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsub_pgf, hN.mvComplexLaurentPGF_sub hrPos_cont hrNeg_cont ha hab hzvec,
        skellamMeasure_complexLaurentPGF _ _ hz_ne,
        Real.coe_toNNReal _ hpos_nn, Real.coe_toNNReal _ hneg_nn]
      congr 1
      have hint_ite : ∀ (c : Prop) [Decidable c] (f : ℝ → ℝ), ContinuousOn f (Ici 0) →
          IntegrableOn (fun t ↦ if c then f t else 0) (Ioc a b) := fun c _ f hf ↦ by
        split_ifs
        · exact (integrableOn_Ioc_of_continuousOn_Ici hf b).mono_set (Ioc_subset_Ioc_left ha)
        · exact integrableOn_zero
      have hcPos : cumulativeRate (nGroupCoordPosRate rPos rNeg i) a b =
          ∑ s : PosSignStep n,
            ((if s.1.1 i = 1 then cumulativeRate (rPos s) a b else 0) +
              (if s.1.1 i = -1 then cumulativeRate (rNeg s) a b else 0)) := by
        rw [cumulativeRate_def]; simp_rw [nGroupCoordPosRate]
        rw [integral_finsetSum Finset.univ
          (f := fun (s : PosSignStep n) r ↦
            (if s.1.1 i = 1 then rPos s r else 0) + (if s.1.1 i = -1 then rNeg s r else 0))
          fun s _ ↦ (hint_ite _ _ (hrPos_cont s)).add (hint_ite _ _ (hrNeg_cont s))]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_add (hint_ite _ _ (hrPos_cont s)) (hint_ite _ _ (hrNeg_cont s))]
        split_ifs <;> simp [cumulativeRate_def]
      have hcNeg : cumulativeRate (nGroupCoordNegRate rPos rNeg i) a b =
          ∑ s : PosSignStep n,
            ((if s.1.1 i = -1 then cumulativeRate (rPos s) a b else 0) +
              (if s.1.1 i = 1 then cumulativeRate (rNeg s) a b else 0)) := by
        rw [cumulativeRate_def]; simp_rw [nGroupCoordNegRate]
        rw [integral_finsetSum Finset.univ
          (f := fun (s : PosSignStep n) r ↦
            (if s.1.1 i = -1 then rPos s r else 0) + (if s.1.1 i = 1 then rNeg s r else 0))
          fun s _ ↦ (hint_ite _ _ (hrPos_cont s)).add (hint_ite _ _ (hrNeg_cont s))]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_add (hint_ite _ _ (hrPos_cont s)) (hint_ite _ _ (hrNeg_cont s))]
        split_ifs <;> simp [cumulativeRate_def]
      rw [hcPos, hcNeg]
      have hterm : ∀ s : PosSignStep n,
          -((cumulativeRate (rPos s) a b : ℂ) * (1 - ∏ j, zvec j ^ (s.1.1 j)) +
              (cumulativeRate (rNeg s) a b : ℂ) * (1 - ∏ j, zvec j ^ (-s.1.1 j))) =
            (((if s.1.1 i = 1 then cumulativeRate (rPos s) a b else 0) +
                (if s.1.1 i = -1 then cumulativeRate (rNeg s) a b else 0) : ℝ) : ℂ) * (z - 1) +
              (((if s.1.1 i = -1 then cumulativeRate (rPos s) a b else 0) +
                (if s.1.1 i = 1 then cumulativeRate (rNeg s) a b else 0) : ℝ) : ℂ) *
                (z⁻¹ - 1) := by
        intro s
        have hp1 : (∏ j : Fin n, zvec j ^ (s.1.1 j)) = z ^ (s.1.1 i) := by
          rw [Finset.prod_eq_single i]
          · simp [zvec]
          · intro j _ hji; simp [zvec, hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hp2 : (∏ j : Fin n, zvec j ^ (-s.1.1 j)) = z ^ (-s.1.1 i) := by
          rw [Finset.prod_eq_single i]
          · simp [zvec]
          · intro j _ hji; simp [zvec, hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hp1, hp2]
        rcases s.1.2.1 i with h | h | h <;> simp [h, zpow_neg] <;> ring
      rw [← Finset.sum_neg_distrib]
      have hpush₁ : (((∑ s : PosSignStep n,
          ((if s.1.1 i = 1 then cumulativeRate (rPos s) a b else 0) +
            (if s.1.1 i = -1 then cumulativeRate (rNeg s) a b else 0))) : ℝ) : ℂ) * (z - 1) =
          ∑ s : PosSignStep n,
            (((if s.1.1 i = 1 then cumulativeRate (rPos s) a b else 0) +
              (if s.1.1 i = -1 then cumulativeRate (rNeg s) a b else 0) : ℝ) : ℂ) * (z - 1) := by
        push_cast; rw [Finset.sum_mul]
      have hpush₂ : (((∑ s : PosSignStep n,
          ((if s.1.1 i = -1 then cumulativeRate (rPos s) a b else 0) +
            (if s.1.1 i = 1 then cumulativeRate (rNeg s) a b else 0))) : ℝ) : ℂ) * (z⁻¹ - 1) =
          ∑ s : PosSignStep n,
            (((if s.1.1 i = -1 then cumulativeRate (rPos s) a b else 0) +
              (if s.1.1 i = 1 then cumulativeRate (rNeg s) a b else 0) : ℝ) : ℂ) *
              (z⁻¹ - 1) := by
        push_cast; rw [Finset.sum_mul]
      rw [hpush₁, hpush₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hterm s
    exact ⟨hm.aemeasurable, by simpa using hid.map_eq⟩

/-- Existence (non-vacuity) of an $n$-group interacting Skellam process for any continuous
nonnegative rate families $(r^+, r^-)$ and initial vector $n_0 \in \mathbb{Z}^n$. -/
theorem exists_isNGroupInteractingSkellamProcess (n : ℕ) (n₀ : Fin n → ℤ)
    {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hrPos_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rPos s r)
    (hrNeg_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rNeg s r)
    (hrPos_cont : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hrNeg_cont : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → (Fin n → ℤ)),
      IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg := by
  classical
  have := isProbabilityMeasure_unitPoissonLaw
  let κ := PosSignStep n ⊕ PosSignStep n
  let ρ : κ → ℝ → ℝ := Sum.elim rPos rNeg
  let step : κ → (Fin n → ℤ) := Sum.elim (fun s ↦ s.1.1) (fun s ↦ -s.1.1)
  have hstep : ∀ c : κ, step c ≠ 0 := fun
    | Sum.inl s => s.1.2.2
    | Sum.inr s => neg_ne_zero.mpr s.1.2.2
  have hρ_nn : ∀ c : κ, ∀ r ≥ 0, 0 ≤ ρ c r := fun
    | Sum.inl s => hrPos_nn s
    | Sum.inr s => hrNeg_nn s
  have hρ_cont : ∀ c : κ, ContinuousOn (ρ c) (Ici 0) := fun
    | Sum.inl s => hrPos_cont s
    | Sum.inr s => hrNeg_cont s
  have hρ_int : ∀ c : κ, ∀ t ≥ 0, IntegrableOn (ρ c) (Ioc 0 t) := fun c t _ ↦
    integrableOn_Ioc_of_continuousOn_Ici (hρ_cont c) t
  let P : Measure (κ → Measure (ℝ × ℝ)) := Measure.pi fun _ ↦ unitPoissonLaw
  let M : κ → ℝ → (κ → Measure (ℝ × ℝ)) → ℕ :=
    fun c t ω ↦ unitPoissonTimeChange (ρ c) t (ω c)
  have hM : ∀ c : κ, IsNonhomogeneousPoissonProcess P (M c) (ρ c) :=
    fun c ↦ isNonhomogeneousPoissonProcess_comp_eval hρ_nn hρ_int c
  have hind : iIndepFun (fun (c : κ) ω (t : ℝ≥0) ↦ M c t ω) P :=
    (iIndepFun_pi (μ := fun _ : κ ↦ unitPoissonLaw) fun _ ↦ aemeasurable_id).comp
      (fun c ω (t : ℝ≥0) ↦ unitPoissonTimeChange (ρ c) t ω) fun c ↦
        measurable_pi_iff.mpr fun t ↦
          ((isNonhomogeneousPoissonProcess_unitPoissonTimeChange (hρ_nn c)
            (hρ_int c)).measurable_eval t.2)
  have hinf := infinitesimal_jumps_of_iIndepFun_poisson step n₀ hstep hρ_nn hρ_cont hM hind
  refine ⟨κ → Measure (ℝ × ℝ), inferInstance, P,
    fun t ω i ↦ n₀ i + ∑ c : κ, (M c t ω : ℤ) * step c i, ?_⟩
  refine ⟨inferInstance, hinf.1, hinf.2.1, hinf.2.2.1, hinf.2.2.2.1, fun t ht ↦ ⟨fun s ↦ ?_, ?_⟩⟩
  · have hpos := (hinf.2.2.2.2.1 ht) s.1.1 s.1.2.2
    have hrpos : (∑ c : κ, if step c = s.1.1 then ρ c t else 0) = rPos s t := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact rFun_pos_eq rPos rNeg s t
    have hneg := (hinf.2.2.2.2.1 ht) (-s.1.1) (neg_ne_zero.mpr s.1.2.2)
    have hrneg : (∑ c : κ, if step c = -s.1.1 then ρ c t else 0) = rNeg s t := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact rFun_neg_eq rPos rNeg s t
    exact ⟨hrpos ▸ hpos, hrneg ▸ hneg⟩
  · have hstay := hinf.2.2.2.2.2 ht
    have hsum : (∑ c : κ, ρ c t) = ∑ s : PosSignStep n, (rPos s t + rNeg s t) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
    exact hsum ▸ hstay

/-! ### 2. Explicit 3-group model `(2.17)` and order-3 signed sums (lines 375–384) -/

/-- The $13$ positive sign steps `Fin 13` corresponding to the $13$ Skellam processes
$S_1, S_2, S_3, S_{1,2}, S_{1,-2}, S_{1,3}, S_{1,-3}, S_{2,3}, S_{2,-3}, S_{1,2,3},
S_{1,-2,3}, S_{1,2,-3}, S_{1,-2,-3}$ in Eq. `(2.17)`. -/
@[expose]
def threeGroupStepVec : Fin 13 → (Fin 3 → ℤ)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 0]
  | 4 => ![1, -1, 0]
  | 5 => ![1, 0, 1]
  | 6 => ![1, 0, -1]
  | 7 => ![0, 1, 1]
  | 8 => ![0, 1, -1]
  | 9 => ![1, 1, 1]
  | 10 => ![1, -1, 1]
  | 11 => ![1, 1, -1]
  | 12 => ![1, -1, -1]

lemma threeGroupStepVec_range (k : Fin 13) (i : Fin 3) :
    threeGroupStepVec k i = -1 ∨ threeGroupStepVec k i = 0 ∨ threeGroupStepVec k i = 1 := by
  fin_cases k <;> fin_cases i <;> decide

lemma threeGroupStepVec_ne_zero (k : Fin 13) : threeGroupStepVec k ≠ 0 := fun h ↦ by
  have hz : ∀ i : Fin 3, threeGroupStepVec k i = 0 := congrFun h
  fin_cases k <;> first
    | exact absurd (hz 0) (by decide)
    | exact absurd (hz 1) (by decide)
    | exact absurd (hz 2) (by decide)

lemma threeGroupStepVec_lead (k : Fin 13) :
    let s : SignStep 3 :=
      ⟨threeGroupStepVec k, threeGroupStepVec_range k, threeGroupStepVec_ne_zero k⟩
    s.1 s.leadIdx = 1 := by
  intro s
  change threeGroupStepVec k s.leadIdx = 1
  have h1 : ∀ (m : Fin 13), threeGroupStepVec m 0 = 1 →
      threeGroupStepVec m
        (SignStep.leadIdx ⟨threeGroupStepVec m, threeGroupStepVec_range m,
          threeGroupStepVec_ne_zero m⟩) = 1 := by
    intro m hm
    have hidx : SignStep.leadIdx
        ⟨threeGroupStepVec m, threeGroupStepVec_range m, threeGroupStepVec_ne_zero m⟩ = 0 :=
      (Fin.find_eq_iff _).mpr
        ⟨by change threeGroupStepVec m 0 ≠ 0; rw [hm]; decide,
         fun j hj ↦ Fin.elim0 ⟨j.1, hj⟩⟩
    rw [hidx, hm]
  fin_cases k
  · exact h1 0 rfl
  · have hidx : s.leadIdx = 1 := (Fin.find_eq_iff _).mpr
      ⟨by change threeGroupStepVec 1 1 ≠ 0; decide, fun j hj ↦ by
        fin_cases j <;> first
          | exact absurd hj (by decide)
          | (change ¬threeGroupStepVec 1 0 ≠ 0; decide)⟩
    change threeGroupStepVec 1 s.leadIdx = 1; rw [hidx]; decide
  · have hidx : s.leadIdx = 2 := (Fin.find_eq_iff _).mpr
      ⟨by change threeGroupStepVec 2 2 ≠ 0; decide, fun j hj ↦ by
        fin_cases j <;> first
          | exact absurd hj (by decide)
          | (change ¬(0 : ℤ) ≠ 0; decide)⟩
    change threeGroupStepVec 2 s.leadIdx = 1; rw [hidx]; decide
  · exact h1 3 rfl
  · exact h1 4 rfl
  · exact h1 5 rfl
  · exact h1 6 rfl
  · have hidx : s.leadIdx = 1 := (Fin.find_eq_iff _).mpr
      ⟨by change threeGroupStepVec 7 1 ≠ 0; decide, fun j hj ↦ by
        fin_cases j <;> first
          | exact absurd hj (by decide)
          | (change ¬threeGroupStepVec 7 0 ≠ 0; decide)⟩
    change threeGroupStepVec 7 s.leadIdx = 1; rw [hidx]; decide
  · have hidx : s.leadIdx = 1 := (Fin.find_eq_iff _).mpr
      ⟨by change threeGroupStepVec 8 1 ≠ 0; decide, fun j hj ↦ by
        fin_cases j <;> first
          | exact absurd hj (by decide)
          | (change ¬threeGroupStepVec 8 0 ≠ 0; decide)⟩
    change threeGroupStepVec 8 s.leadIdx = 1; rw [hidx]; decide
  · exact h1 9 rfl
  · exact h1 10 rfl
  · exact h1 11 rfl
  · exact h1 12 rfl

/-- Embedding of the $13$ named components of Eq. `(2.17)` into `PosSignStep 3`. -/
@[expose]
def threeGroupPosStep (k : Fin 13) : PosSignStep 3 :=
  ⟨⟨threeGroupStepVec k, threeGroupStepVec_range k, threeGroupStepVec_ne_zero k⟩,
    threeGroupStepVec_lead k⟩

/-- Explicit bijection `Fin 13 ≃ PosSignStep 3` matching the $13$ Skellam terms of `(2.17)`. -/
@[expose]
noncomputable def threeGroupPosStepEquiv : Fin 13 ≃ PosSignStep 3 :=
  Equiv.ofBijective threeGroupPosStep <| by
    have hinj : Function.Injective threeGroupPosStep := fun a b hab ↦ by
      have hvec : ∀ i : Fin 3, threeGroupStepVec a i = threeGroupStepVec b i :=
        congrFun (congrArg (fun x : PosSignStep 3 ↦ x.1.1) hab)
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd (hvec 0) (by decide)
        | exact absurd (hvec 1) (by decide)
        | exact absurd (hvec 2) (by decide)
    exact (Fintype.bijective_iff_injective_and_card threeGroupPosStep).mpr
      ⟨hinj, by rw [Fintype.card_fin, card_posSignStep_three]⟩

/-- Positive jump rates for the $13$ Skellam processes in the $3$-group model `(2.17)` (L381). -/
@[expose]
def threeGroupPosRate (lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
    eta₂₁ eta₃₁ eta₂₃ eta₃₂ : ℝ → ℝ) (k : Fin 13) (t : ℝ) : ℝ :=
  match k with
  | 0 => lam₁ t * delta₂ t * delta₃ t
  | 1 => delta₁ t * lam₂ t * delta₃ t
  | 2 => delta₁ t * delta₂ t * lam₃ t
  | 3 => lam₁ t * lam₂ t * delta₃ t
  | 4 => lam₁ t * mu₂ t * delta₃ t + eta₂₁ t * delta₃ t
  | 5 => lam₁ t * delta₂ t * lam₃ t
  | 6 => lam₁ t * delta₂ t * mu₃ t + delta₂ t * eta₃₁ t
  | 7 => delta₁ t * lam₂ t * lam₃ t
  | 8 => delta₁ t * lam₂ t * mu₃ t + delta₁ t * eta₃₂ t
  | 9 => lam₁ t * lam₂ t * lam₃ t
  | 10 => lam₁ t * mu₂ t * lam₃ t + eta₂₁ t * lam₃ t + lam₁ t * eta₂₃ t
  | 11 => lam₁ t * lam₂ t * mu₃ t + lam₁ t * eta₃₂ t + eta₃₁ t * lam₂ t
  | 12 => lam₁ t * mu₂ t * mu₃ t + eta₂₁ t * mu₃ t + eta₃₁ t * mu₂ t

/-- Negative jump rates for the $13$ Skellam processes in the $3$-group model `(2.17)` (L381). -/
@[expose]
def threeGroupNegRate (lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
    eta₁₂ eta₁₃ eta₂₃ eta₃₂ : ℝ → ℝ) (k : Fin 13) (t : ℝ) : ℝ :=
  match k with
  | 0 => mu₁ t * delta₂ t * delta₃ t
  | 1 => delta₁ t * mu₂ t * delta₃ t
  | 2 => delta₁ t * delta₂ t * mu₃ t
  | 3 => mu₁ t * mu₂ t * delta₃ t
  | 4 => mu₁ t * lam₂ t * delta₃ t + eta₁₂ t * delta₃ t
  | 5 => mu₁ t * delta₂ t * mu₃ t
  | 6 => mu₁ t * delta₂ t * lam₃ t + delta₂ t * eta₁₃ t
  | 7 => delta₁ t * mu₂ t * mu₃ t
  | 8 => delta₁ t * mu₂ t * lam₃ t + delta₁ t * eta₂₃ t
  | 9 => mu₁ t * mu₂ t * mu₃ t
  | 10 => mu₁ t * lam₂ t * mu₃ t + eta₁₂ t * mu₃ t + mu₁ t * eta₃₂ t
  | 11 => mu₁ t * mu₂ t * lam₃ t + mu₁ t * eta₂₃ t + eta₁₃ t * mu₂ t
  | 12 => mu₁ t * lam₂ t * lam₃ t + eta₁₂ t * lam₃ t + eta₁₃ t * lam₂ t

/-- **3-group interacting Skellam process (Section 2.1.1, Eq. `(2.17)`, lines 375–382)**:
specializes `IsNGroupInteractingSkellamProcess 3` along `threeGroupPosStepEquiv` with the exact
$13$ rate pairs of `(2.17)`. -/
def IsThreeGroupInteractingSkellamProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ → Ω → (Fin 3 → ℤ)) (n₀ : Fin 3 → ℤ)
    (lam₁ lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
      eta₁₂ eta₂₁ eta₁₃ eta₃₁ eta₂₃ eta₃₂ : ℝ → ℝ) : Prop :=
  IsNGroupInteractingSkellamProcess 3 P N n₀
    (fun s ↦ threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
      eta₂₁ eta₃₁ eta₂₃ eta₃₂ (threeGroupPosStepEquiv.symm s))
    (fun s ↦ threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
      eta₁₂ eta₁₃ eta₂₃ eta₃₂ (threeGroupPosStepEquiv.symm s))

/-- Existence (non-vacuity) of a $3$-group interacting Skellam process for any continuous
nonnegative rate functions and initial vector $n_0 \in \mathbb{Z}^3$. -/
theorem exists_isThreeGroupInteractingSkellamProcess (n₀ : Fin 3 → ℤ)
    {lam₁ lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
      eta₁₂ eta₂₁ eta₁₃ eta₃₁ eta₂₃ eta₃₂ : ℝ → ℝ}
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hlam₃ : ∀ r ≥ 0, 0 ≤ lam₃ r) (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r)
    (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r) (hmu₃ : ∀ r ≥ 0, 0 ≤ mu₃ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (hdelta₃ : ∀ r ≥ 0, 0 ≤ delta₃ r) (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r)
    (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r) (heta₁₃ : ∀ r ≥ 0, 0 ≤ eta₁₃ r)
    (heta₃₁ : ∀ r ≥ 0, 0 ≤ eta₃₁ r) (heta₂₃ : ∀ r ≥ 0, 0 ≤ eta₂₃ r)
    (heta₃₂ : ∀ r ≥ 0, 0 ≤ eta₃₂ r)
    (hclam₁ : ContinuousOn lam₁ (Ici 0)) (hclam₂ : ContinuousOn lam₂ (Ici 0))
    (hclam₃ : ContinuousOn lam₃ (Ici 0)) (hcmu₁ : ContinuousOn mu₁ (Ici 0))
    (hcmu₂ : ContinuousOn mu₂ (Ici 0)) (hcmu₃ : ContinuousOn mu₃ (Ici 0))
    (hcdelta₁ : ContinuousOn delta₁ (Ici 0)) (hcdelta₂ : ContinuousOn delta₂ (Ici 0))
    (hcdelta₃ : ContinuousOn delta₃ (Ici 0)) (hceta₁₂ : ContinuousOn eta₁₂ (Ici 0))
    (hceta₂₁ : ContinuousOn eta₂₁ (Ici 0)) (hceta₁₃ : ContinuousOn eta₁₃ (Ici 0))
    (hceta₃₁ : ContinuousOn eta₃₁ (Ici 0)) (hceta₂₃ : ContinuousOn eta₂₃ (Ici 0))
    (hceta₃₂ : ContinuousOn eta₃₂ (Ici 0)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → (Fin 3 → ℤ)),
      IsThreeGroupInteractingSkellamProcess P N n₀
        lam₁ lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₁₂ eta₂₁ eta₁₃ eta₃₁ eta₂₃ eta₃₂ := by
  refine exists_isNGroupInteractingSkellamProcess 3 n₀
    (fun s r hr ↦ ?_) (fun s r hr ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
  · have h1 := hlam₁ r hr; have h2 := hlam₂ r hr; have h3 := hlam₃ r hr
    have h4 := hmu₂ r hr; have h5 := hmu₃ r hr; have h6 := hdelta₁ r hr
    have h7 := hdelta₂ r hr; have h8 := hdelta₃ r hr; have h9 := heta₂₁ r hr
    have h10 := heta₃₁ r hr; have h11 := heta₂₃ r hr; have h12 := heta₃₂ r hr
    generalize threeGroupPosStepEquiv.symm s = k
    fin_cases k <;> dsimp [threeGroupPosRate] <;> positivity
  · have h1 := hlam₂ r hr; have h2 := hlam₃ r hr; have h3 := hmu₁ r hr
    have h4 := hmu₂ r hr; have h5 := hmu₃ r hr; have h6 := hdelta₁ r hr
    have h7 := hdelta₂ r hr; have h8 := hdelta₃ r hr; have h9 := heta₁₂ r hr
    have h10 := heta₁₃ r hr; have h11 := heta₂₃ r hr; have h12 := heta₃₂ r hr
    generalize threeGroupPosStepEquiv.symm s = k
    fin_cases k <;> dsimp [threeGroupNegRate] <;> positivity
  · generalize threeGroupPosStepEquiv.symm s = k
    fin_cases k <;>
      change ContinuousOn (fun t ↦ threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₂₁ eta₃₁ eta₂₃ eta₃₂ _ t) (Ici 0) <;>
      dsimp [threeGroupPosRate] <;> fun_prop
  · generalize threeGroupPosStepEquiv.symm s = k
    fin_cases k <;>
      change ContinuousOn (fun t ↦ threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₁₂ eta₁₃ eta₂₃ eta₃₂ _ t) (Ici 0) <;>
      dsimp [threeGroupNegRate] <;> fun_prop

/-- Explicit $3$-group Skellam combination `(2.17)` forming $(N_1, N_2, N_3)$ from $13$
independent classical non-homogeneous Skellam processes $S_0, \dots, S_{12}$ matching
$S_1, S_2, S_3, S_{1,2}, S_{1,-2}, S_{1,3}, S_{1,-3}, S_{2,3}, S_{2,-3}, S_{1,2,3},
S_{1,-2,3}, S_{1,2,-3}, S_{1,-2,-3}$. -/
def threeGroupSkellamCombination (n₀ : Fin 3 → ℤ) (S : Fin 13 → ℤ) : Fin 3 → ℤ
  | 0 => n₀ 0 + (S 0 + S 3 + S 4 + S 5 + S 6 + S 9 + S 10 + S 11 + S 12)
  | 1 => n₀ 1 + (S 1 + S 3 - S 4 + S 7 + S 8 + S 9 - S 10 + S 11 - S 12)
  | 2 => n₀ 2 + (S 2 + S 5 - S 6 + S 7 - S 8 + S 9 + S 10 - S 11 - S 12)

private lemma threeGroupSkellamCombination_eq_sum (n₀ : Fin 3 → ℤ) (S : Fin 13 → ℤ) :
    threeGroupSkellamCombination n₀ S =
      fun i ↦ n₀ i + ∑ s : PosSignStep 3, S (threeGroupPosStepEquiv.symm s) * s.1.1 i := by
  ext i
  rw [← Equiv.sum_comp threeGroupPosStepEquiv]
  simp only [Equiv.symm_apply_apply]
  have hval : ∀ k : Fin 13, (threeGroupPosStepEquiv k).1.1 i = threeGroupStepVec k i :=
    fun _ ↦ rfl
  simp_rw [hval]
  fin_cases i <;> simp [threeGroupSkellamCombination, threeGroupStepVec, Fin.sum_univ_succ] <;>
    ring

/-- **3-group Skellam decomposition (Eq. `(2.17)`, finite-dimensional)**:
a $3$-group interacting Skellam process matches in finite-dimensional law the explicit linear
combination `threeGroupSkellamCombination` of $13$ independent classical non-homogeneous Skellam
processes with rates `(threeGroupPosRate, threeGroupNegRate)`. -/
theorem IsThreeGroupInteractingSkellamProcess.identDistrib_finset_decomposition
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {N : ℝ → Ω → (Fin 3 → ℤ)} {n₀ : Fin 3 → ℤ}
    {lam₁ lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
      eta₁₂ eta₂₁ eta₁₃ eta₃₁ eta₂₃ eta₃₂ : ℝ → ℝ}
    (hN : IsThreeGroupInteractingSkellamProcess P N n₀
      lam₁ lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃ eta₁₂ eta₂₁ eta₁₃ eta₃₁ eta₂₃ eta₃₂)
    (hrPos_nn : ∀ k : Fin 13, ∀ r ≥ 0,
      0 ≤ threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₂₁ eta₃₁ eta₂₃ eta₃₂ k r)
    (hrNeg_nn : ∀ k : Fin 13, ∀ r ≥ 0,
      0 ≤ threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₁₂ eta₁₃ eta₂₃ eta₃₂ k r)
    (hrPos_cont : ∀ k : Fin 13, ContinuousOn
      (threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₂₁ eta₃₁ eta₂₃ eta₃₂ k) (Ici 0))
    (hrNeg_cont : ∀ k : Fin 13, ContinuousOn
      (threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₁₂ eta₁₃ eta₂₃ eta₃₂ k) (Ici 0))
    {S : Fin 13 → ℝ → Ω' → ℤ}
    (hS : ∀ k : Fin 13, IsNonhomogeneousSkellamProcess Q (S k) 0
      (threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₂₁ eta₃₁ eta₂₃ eta₃₂ k)
      (threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₁₂ eta₁₃ eta₂₃ eta₃₂ k))
    (hind : iIndepFun (fun (k : Fin 13) ω' (t : ℝ≥0) ↦ S k t ω') Q)
    (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : I) ↦ N (t : ℝ) ω)
      (fun ω' (t : I) ↦ threeGroupSkellamCombination n₀ (fun k ↦ S k (t : ℝ) ω')) P Q := by
  have hcomb : (fun ω' (t : I) ↦ threeGroupSkellamCombination n₀ (fun k ↦ S k (t : ℝ) ω')) =
      fun ω' (t : I) i ↦ n₀ i + ∑ s : PosSignStep 3,
        S (threeGroupPosStepEquiv.symm s) (t : ℝ) ω' * s.1.1 i := by
    ext ω' t i; exact congrFun (threeGroupSkellamCombination_eq_sum n₀ (fun k ↦ S k (t : ℝ) ω')) i
  rw [hcomb]
  exact hN.identDistrib_finset_skellam_sum
    (fun s ↦ hrPos_nn _) (fun s ↦ hrNeg_nn _) (fun s ↦ hrPos_cont _) (fun s ↦ hrNeg_cont _)
    (fun s ↦ hS _) (hind.precomp threeGroupPosStepEquiv.symm.injective) I

/-- Signed-sum jump set $\{-3, -2, -1, 1, 2, 3\}$ of order $3$ (line 383). -/
@[expose]
def orderThreeJumpSet : Finset ℤ := {-3, -2, -1, 1, 2, 3}

/-- Rate function for the order-$3$ generalized Skellam process $a N_1 + b N_2 + c N_3$
($a, b, c \in \{-1, 1\}$) at jump $m \in \{-3, -2, -1, 1, 2, 3\}$. -/
def nGroupLinearJumpRate {n : ℕ} (rPos rNeg : PosSignStep n → ℝ → ℝ) (w : Fin n → ℤ)
    (m : ℤ) (t : ℝ) : ℝ :=
  ∑ s : PosSignStep n,
    ((if ∑ i : Fin n, w i * s.1.1 i = m then rPos s t else 0) +
      (if ∑ i : Fin n, w i * (-s.1.1 i) = m then rNeg s t else 0))

private theorem isGeneralizedSkellamProcess_linear_of_nGroup {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → (Fin n → ℤ)} {n₀ : Fin n → ℤ}
    {rPos rNeg : PosSignStep n → ℝ → ℝ}
    (hN : IsNGroupInteractingSkellamProcess n P N n₀ rPos rNeg)
    (hrPos_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rPos s r)
    (hrNeg_nn : ∀ s : PosSignStep n, ∀ r ≥ 0, 0 ≤ rNeg s r)
    (hrPos_cont : ∀ s : PosSignStep n, ContinuousOn (rPos s) (Ici 0))
    (hrNeg_cont : ∀ s : PosSignStep n, ContinuousOn (rNeg s) (Ici 0))
    (w : Fin n → ℤ) (J : Finset ℤ)
    (hJ : ∀ s : PosSignStep n, (∑ i : Fin n, w i * s.1.1 i) ∈ J ∨ ∑ i : Fin n, w i * s.1.1 i = 0)
    (hJneg : ∀ s : PosSignStep n,
      (∑ i : Fin n, w i * (-s.1.1 i)) ∈ J ∨ ∑ i : Fin n, w i * (-s.1.1 i) = 0) :
    IsGeneralizedSkellamProcess P (fun t ω ↦ ∑ i : Fin n, w i * N t ω i)
      (∑ i : Fin n, w i * n₀ i) J (nGroupLinearJumpRate rPos rNeg w) := by
  classical
  have := hN.1
  let X : ℝ → Ω → ℤ := fun t ω ↦ ∑ i : Fin n, w i * N t ω i
  let π : (Fin n → ℤ) →+ ℤ :=
    { toFun := fun f ↦ ∑ i : Fin n, w i * f i
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [mul_add, Finset.sum_add_distrib] }
  have hmX : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t) := fun t ht ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp (hN.2.1 ht))
  rw [isGeneralizedSkellamProcess_iff]
  refine ⟨hN.1, hmX, hN.2.2.1.mono fun ω hω ↦ by simp [hω],
    hN.2.2.2.1.map' (f := π) Measurable.of_discrete, ?_⟩
  intro a b ha hab u hu
  have := isProbabilityMeasure_unitPoissonLaw
  let κ := PosSignStep n ⊕ PosSignStep n
  let ρ : κ → ℝ → ℝ := Sum.elim rPos rNeg
  have hρ_nn : ∀ c : κ, ∀ r ≥ 0, 0 ≤ ρ c r := fun
    | Sum.inl s => hrPos_nn s
    | Sum.inr s => hrNeg_nn s
  have hρ_cont : ∀ c : κ, ContinuousOn (ρ c) (Ici 0) := fun
    | Sum.inl s => hrPos_cont s
    | Sum.inr s => hrNeg_cont s
  have hρ_int : ∀ c : κ, ∀ t ≥ 0, IntegrableOn (ρ c) (Ioc 0 t) := fun c t _ ↦
    integrableOn_Ioc_of_continuousOn_Ici (hρ_cont c) t
  let Q : Measure (κ → Measure (ℝ × ℝ)) := Measure.pi fun _ ↦ unitPoissonLaw
  let M : κ → ℝ → (κ → Measure (ℝ × ℝ)) → ℕ :=
    fun c t ω' ↦ unitPoissonTimeChange (ρ c) t (ω' c)
  have hM : ∀ c : κ, IsNonhomogeneousPoissonProcess Q (M c) (ρ c) :=
    fun c ↦ isNonhomogeneousPoissonProcess_comp_eval hρ_nn hρ_int c
  have hindM : iIndepFun (fun (c : κ) ω' (t : ℝ≥0) ↦ M c t ω') Q :=
    (iIndepFun_pi (μ := fun _ : κ ↦ unitPoissonLaw) fun _ ↦ aemeasurable_id).comp
      (fun c ω' (t : ℝ≥0) ↦ unitPoissonTimeChange (ρ c) t ω') fun c ↦
        measurable_pi_iff.mpr fun t ↦
          ((isNonhomogeneousPoissonProcess_unitPoissonTimeChange (hρ_nn c)
            (hρ_int c)).measurable_eval t.2)
  let S : PosSignStep n → ℝ → (κ → Measure (ℝ × ℝ)) → ℤ := fun s t ω' ↦
    (M (Sum.inl s) t ω' : ℤ) - (M (Sum.inr s) t ω' : ℤ)
  have hS : ∀ s, IsNonhomogeneousSkellamProcess Q (S s) 0 (rPos s) (rNeg s) := fun s ↦ by
    have hind2 : IndepFun (fun ω' (t : ℝ≥0) ↦ M (Sum.inl s) t ω')
        (fun ω' (t : ℝ≥0) ↦ M (Sum.inr s) t ω') Q := hindM.indepFun (by simp)
    have hsub := isNonhomogeneousSkellamProcess_of_indep_poisson 0
      (hM (Sum.inl s)) (hM (Sum.inr s)) hind2
    have hfun : (fun t ω' ↦ (0 : ℤ) + (M (Sum.inl s) t ω' : ℤ) - (M (Sum.inr s) t ω' : ℤ)) =
        S s := by ext t ω'; simp [S]
    rwa [hfun] at hsub
  have hindS : iIndepFun (fun (s : PosSignStep n) ω' (t : ℝ≥0) ↦ S s t ω') Q := by
    let B : PosSignStep n → Set κ := fun s ↦ {Sum.inl s, Sum.inr s}
    have hdisj : Pairwise fun s₁ s₂ ↦ Disjoint (B s₁) (B s₂) := fun s₁ s₂ hne ↦
      Set.disjoint_left.mpr fun c hc1 hc2 ↦ by
        rcases hc1 with rfl | rfl <;> rcases hc2 with h | h <;> cases h <;> exact hne rfl
    have hmeas_c : ∀ c : κ, Measurable (fun ω' (t : ℝ≥0) ↦ M c t ω') := fun c ↦
      measurable_pi_iff.mpr fun t ↦ (hM c).measurable_eval t.2
    let eF := (Fintype.equivFin (PosSignStep n)).symm
    have hfin := iIndepFun_fin_of_disjoint_blocks hindM hmeas_c (fun k ↦ B (eF k))
      (fun k f t ↦ (f ⟨Sum.inl (eF k), Or.inl rfl⟩ t : ℤ) -
        (f ⟨Sum.inr (eF k), Or.inr rfl⟩ t : ℤ))
      (fun j k hjk ↦ hdisj (eF.injective.ne hjk))
      (fun k ↦ measurable_pi_iff.mpr fun t ↦
        (Measurable.of_discrete.comp ((measurable_pi_apply t).comp (measurable_pi_apply _))).sub
          (Measurable.of_discrete.comp ((measurable_pi_apply t).comp (measurable_pi_apply _))))
    exact (hfin.precomp (Fintype.equivFin (PosSignStep n)).injective).congr
      fun s ↦ Eventually.of_forall fun ω' ↦ by ext t; simp [S, eF]
  let c₀ : κ → ℤ := Sum.elim (fun s ↦ ∑ i, w i * s.1.1 i) (fun s ↦ ∑ i, w i * (-s.1.1 i))
  let Y : (κ → Measure (ℝ × ℝ)) → ℤ := fun ω' ↦ ∑ c : κ, c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ))
  have hid_fin := hN.identDistrib_finset_skellam_sum hrPos_nn hrNeg_nn hrPos_cont hrNeg_cont hS
    hindS
    {⟨a, ha⟩, ⟨b, ha.trans hab⟩}
  have hid_XY : IdentDistrib (fun ω ↦ X b ω - X a ω) Y P Q := by
    let ψ_t : (({⟨a, ha⟩, ⟨b, ha.trans hab⟩} : Finset ℝ≥0) → (Fin n → ℤ)) → ℤ :=
      fun f ↦ π (f ⟨⟨b, ha.trans hab⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ -
        f ⟨⟨a, ha⟩, Finset.mem_insert_self _ _⟩)
    have hL : (ψ_t ∘ fun ω (t : ({⟨a, ha⟩, ⟨b, ha.trans hab⟩} : Finset ℝ≥0)) ↦ N (t : ℝ) ω) =
        fun ω ↦ X b ω - X a ω := by
      ext ω
      change (∑ i : Fin n, w i * (N b ω i - N a ω i)) =
        ∑ i : Fin n, w i * N b ω i - ∑ i : Fin n, w i * N a ω i
      simp [mul_sub, Finset.sum_sub_distrib]
    have hR : (ψ_t ∘ fun ω' (t : ({⟨a, ha⟩, ⟨b, ha.trans hab⟩} : Finset ℝ≥0)) i ↦
          n₀ i + ∑ s : PosSignStep n, S s (t : ℝ) ω' * s.1.1 i) = Y := by
      ext ω'
      change (∑ i : Fin n, w i *
          ((n₀ i + ∑ s : PosSignStep n, ((M (Sum.inl s) b ω' : ℤ) - (M (Sum.inr s) b ω' : ℤ)) *
            s.1.1 i) -
          (n₀ i + ∑ s : PosSignStep n, ((M (Sum.inl s) a ω' : ℤ) - (M (Sum.inr s) a ω' : ℤ)) *
            s.1.1 i))) =
        ∑ c : κ, c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ))
      rw [Fintype.sum_sum_type]
      have hlhs : (∑ i : Fin n, w i *
          ((n₀ i + ∑ s : PosSignStep n, ((M (Sum.inl s) b ω' : ℤ) - (M (Sum.inr s) b ω' : ℤ)) *
            s.1.1 i) -
          (n₀ i + ∑ s : PosSignStep n, ((M (Sum.inl s) a ω' : ℤ) - (M (Sum.inr s) a ω' : ℤ)) *
            s.1.1 i))) =
          ∑ s : PosSignStep n, (∑ i : Fin n, w i * s.1.1 i) *
            (((M (Sum.inl s) b ω' : ℤ) - (M (Sum.inl s) a ω' : ℤ)) -
              ((M (Sum.inr s) b ω' : ℤ) - (M (Sum.inr s) a ω' : ℤ))) := by
        have hsub1 : ∀ i, (n₀ i + ∑ s : PosSignStep n,
              ((M (Sum.inl s) b ω' : ℤ) - (M (Sum.inr s) b ω' : ℤ)) * s.1.1 i) -
            (n₀ i + ∑ s : PosSignStep n,
              ((M (Sum.inl s) a ω' : ℤ) - (M (Sum.inr s) a ω' : ℤ)) * s.1.1 i) =
            ∑ s : PosSignStep n,
              (((M (Sum.inl s) b ω' : ℤ) - (M (Sum.inl s) a ω' : ℤ)) -
                ((M (Sum.inr s) b ω' : ℤ) - (M (Sum.inr s) a ω' : ℤ))) * s.1.1 i := fun i ↦ by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        simp_rw [hsub1, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlhs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hneg_w : (∑ i : Fin n, w i * -s.1.1 i) = -(∑ i : Fin n, w i * s.1.1 i) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [c₀, Sum.elim_inl, Sum.elim_inr, hneg_w]; ring
    rw [← hL, ← hR]
    exact hid_fin.comp (Measurable.of_discrete (f := ψ_t))
  let ha_nn : ℝ≥0 := ⟨a, ha⟩
  let hb_nn : ℝ≥0 := ⟨b, ha.trans hab⟩
  have hind_sub : iIndepFun (fun (c : κ) ω' ↦ (M c b ω' : ℤ) - (M c a ω' : ℤ)) Q :=
    hindM.comp (fun _ f ↦ (f hb_nn : ℤ) - (f ha_nn : ℤ)) fun _ ↦
      (Measurable.of_discrete.comp (measurable_pi_apply hb_nn)).sub
        (Measurable.of_discrete.comp (measurable_pi_apply ha_nn))
  have hterm_int : ∀ c : κ,
      Integrable (fun ω' ↦ u ^ (c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ)))) Q := fun c ↦ by
    have hlaw := (hM c).hasLaw_int_sub ha hab
    have hint_p := integrable_pow_poissonMeasure_real (cumulativeRate (ρ c) a b).toNNReal (u ^ c₀ c)
    have hint_map : Integrable (fun k : ℤ ↦ u ^ (c₀ c * k))
        ((poissonMeasure (cumulativeRate (ρ c) a b).toNNReal).map (Nat.cast : ℕ → ℤ)) := by
      rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable]
      exact hint_p.congr (Eventually.of_forall fun m ↦ by
        dsimp only [Function.comp_apply]; rw [zpow_mul, zpow_natCast])
    rwa [← hlaw.map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      hlaw.aemeasurable] at hint_map
  have hterm_pgf : ∀ c : κ,
      laurentPGF (fun ω' ↦ c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ))) Q u =
        Real.exp (-(cumulativeRate (ρ c) a b * (1 - u ^ c₀ c))) := fun c ↦ by
    have hlaw := (hM c).hasLaw_sub ha hab
    have hcongr : (fun ω' ↦ u ^ (c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ)))) =ᵐ[Q]
        fun ω' ↦ (u ^ c₀ c) ^ (M c b ω' - M c a ω') := by
      filter_upwards [(hM c).ae_le ha hab] with ω' hle
      rw [← Int.ofNat_sub hle, zpow_mul, zpow_natCast]
    rw [laurentPGF_apply, integral_congr_ae hcongr]
    change ∫ m, ((fun m : ℕ ↦ (u ^ c₀ c) ^ m) ∘ fun ω' ↦ M c b ω' - M c a ω') m ∂Q = _
    rw [hlaw.integral_comp Measurable.of_discrete.aestronglyMeasurable]
    have hlp := laurentPGF_natCast_poissonMeasure (cumulativeRate (ρ c) a b).toNNReal (u ^ c₀ c)
    rw [laurentPGF_apply] at hlp
    simp only [zpow_natCast] at hlp
    rw [hlp, Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hρ_nn c) ha b)]
    congr 1; ring
  have hprod_eq : (fun ω' ↦ u ^ Y ω') =
      fun ω' ↦ ∏ c : κ, u ^ (c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ))) := by
    ext ω'
    dsimp [Y]
    induction (Finset.univ : Finset κ) using Finset.induction with
    | empty => simp
    | insert a s ha' ih => rw [Finset.sum_insert ha', Finset.prod_insert ha', zpow_add₀ hu, ih]
  have hind_u : iIndepFun (fun (c : κ) ω' ↦ u ^ (c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ)))) Q :=
    hind_sub.comp (fun c k ↦ u ^ (c₀ c * k)) fun _ ↦ Measurable.of_discrete
  have hint_Y : Integrable (fun ω' ↦ u ^ Y ω') Q := by
    rw [hprod_eq]
    refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun c _ ↦
      (hterm_int c).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : ∀ ω', ‖∏ c : κ, u ^ (c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ)))‖ₑ =
        ∏ c : κ, ‖u ^ (c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ)))‖ₑ := fun ω' ↦ by
      induction (Finset.univ : Finset κ) using Finset.induction with
      | empty => simp
      | insert a s ha' ih => rw [Finset.prod_insert ha', Finset.prod_insert ha', eNorm_mul, ih]
    simp_rw [hen]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Q) (Finset.univ : Finset κ)
      (fun (c : κ) ω' ↦ ‖u ^ (c₀ c * ((M c b ω' : ℤ) - (M c a ω' : ℤ)))‖ₑ)
      (hind_u.comp (fun _ x ↦ ‖x‖ₑ) fun _ ↦ measurable_eNorm)
      (fun c ↦ (Measurable.of_discrete (f := fun k : ℤ ↦ ‖u ^ (c₀ c * k)‖ₑ)).comp
        ((Measurable.of_discrete.comp ((hM c).measurable_eval (ha.trans hab))).sub
          (Measurable.of_discrete.comp ((hM c).measurable_eval ha))))]
    exact ENNReal.prod_lt_top fun c _ ↦ hasFiniteIntegral_iff_eNorm.mp (hterm_int c).2
  have hint_X : Integrable (fun ω ↦ u ^ (X b ω - X a ω)) P := by
    have hm1 : Measurable (fun k : ℤ ↦ u ^ k) := Measurable.of_discrete
    exact (hid_XY.symm.comp hm1).integrable_iff.mp hint_Y
  refine ⟨hint_X, ?_⟩
  rw [laurentPGF_apply]
  change (∫ ω, u ^ (X b ω - X a ω) ∂P) = _
  rw [show (∫ ω, u ^ (X b ω - X a ω) ∂P) = ∫ ω', u ^ Y ω' ∂Q from
    (hid_XY.comp (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))).integral_eq]
  rw [hprod_eq, hind_u.integral_fun_prod_eq_prod_integral fun c ↦
    (hterm_int c).aestronglyMeasurable]
  simp_rw [← laurentPGF_apply, hterm_pgf, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  have hc₀_mem : ∀ c : κ, c₀ c ∈ J ∨ c₀ c = 0 := fun
    | Sum.inl s => hJ s
    | Sum.inr s => hJneg s
  have hint_c : ∀ m : ℤ,
      cumulativeRate (nGroupLinearJumpRate rPos rNeg w m) a b =
        ∑ c : κ, if c₀ c = m then cumulativeRate (ρ c) a b else 0 := by
    intro m
    rw [cumulativeRate_def]
    simp_rw [nGroupLinearJumpRate]
    have hint_ite : ∀ (p : Prop) [Decidable p] (f : ℝ → ℝ), ContinuousOn f (Ici 0) →
        IntegrableOn (fun τ ↦ if p then f τ else 0) (Ioc a b) := fun p _ f hf ↦ by
      split_ifs
      · exact (integrableOn_Ioc_of_continuousOn_Ici hf b).mono_set (Ioc_subset_Ioc_left ha)
      · exact integrableOn_zero
    let f : PosSignStep n → ℝ → ℝ := fun s τ ↦
      (if ∑ i, w i * s.1.1 i = m then rPos s τ else 0) +
        (if ∑ i, w i * (-s.1.1 i) = m then rNeg s τ else 0)
    have hf : ∀ s, IntegrableOn (f s) (Ioc a b) := fun s ↦
      (hint_ite _ _ (hrPos_cont s)).add (hint_ite _ _ (hrNeg_cont s))
    change (∫ τ in Ioc a b, ∑ s : PosSignStep n, f s τ) = _
    rw [integral_finsetSum Finset.univ fun s _ ↦ hf s]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [f]
    rw [integral_add (hint_ite _ _ (hrPos_cont s)) (hint_ite _ _ (hrNeg_cont s))]
    simp only [c₀, ρ, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib]
    split_ifs <;> simp [cumulativeRate_def]
  simp_rw [hint_c, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases hc₀_mem c with hm | hm
  · rw [Finset.sum_eq_single (c₀ c)]
    · simp
    · intro m _ hmm; simp [Ne.symm hmm]
    · exact fun h ↦ absurd hm h
  · rw [hm, Finset.sum_eq_zero]
    · simp
    · intro m _; split_ifs with h0
      · subst h0; simp
      · ring

/-- **Signed sum of $3$-group components (Section 2.1.1, line 383)**:
for any signs $a, b, c \in \{-1, 1\}$, the linear combination $a N_1 + b N_2 + c N_3$ of a $3$-group
interacting Skellam process is a non-homogeneous generalized Skellam process of order $3$ (jump
set $\{-3, -2, -1, 1, 2, 3\}$). -/
theorem IsThreeGroupInteractingSkellamProcess.isGeneralizedSkellamProcess_signed_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → (Fin 3 → ℤ)} {n₀ : Fin 3 → ℤ}
    {lam₁ lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
      eta₁₂ eta₂₁ eta₁₃ eta₃₁ eta₂₃ eta₃₂ : ℝ → ℝ}
    (hN : IsThreeGroupInteractingSkellamProcess P N n₀
      lam₁ lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃ eta₁₂ eta₂₁ eta₁₃ eta₃₁ eta₂₃ eta₃₂)
    (hrPos_nn : ∀ k : Fin 13, ∀ r ≥ 0,
      0 ≤ threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₂₁ eta₃₁ eta₂₃ eta₃₂ k r)
    (hrNeg_nn : ∀ k : Fin 13, ∀ r ≥ 0,
      0 ≤ threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₁₂ eta₁₃ eta₂₃ eta₃₂ k r)
    (hrPos_cont : ∀ k : Fin 13, ContinuousOn
      (threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₂₁ eta₃₁ eta₂₃ eta₃₂ k) (Ici 0))
    (hrNeg_cont : ∀ k : Fin 13, ContinuousOn
      (threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
        eta₁₂ eta₁₃ eta₂₃ eta₃₂ k) (Ici 0))
    {a b c : ℤ} (ha : a ∈ ({-1, 1} : Finset ℤ)) (hb : b ∈ ({-1, 1} : Finset ℤ))
    (hc : c ∈ ({-1, 1} : Finset ℤ)) :
    IsGeneralizedSkellamProcess P
      (fun t ω ↦ a * N t ω 0 + b * N t ω 1 + c * N t ω 2)
      (a * n₀ 0 + b * n₀ 1 + c * n₀ 2) orderThreeJumpSet
      (nGroupLinearJumpRate
        (fun s ↦ threeGroupPosRate lam₁ lam₂ lam₃ mu₂ mu₃ delta₁ delta₂ delta₃
          eta₂₁ eta₃₁ eta₂₃ eta₃₂ (threeGroupPosStepEquiv.symm s))
        (fun s ↦ threeGroupNegRate lam₂ lam₃ mu₁ mu₂ mu₃ delta₁ delta₂ delta₃
          eta₁₂ eta₁₃ eta₂₃ eta₃₂ (threeGroupPosStepEquiv.symm s))
        ![a, b, c]) := by
  have hsum : (fun t ω ↦ a * N t ω 0 + b * N t ω 1 + c * N t ω 2) =
      fun t ω ↦ ∑ i : Fin 3, ![a, b, c] i * N t ω i := by
    ext t ω; simp [Fin.sum_univ_three]
  have hinit : a * n₀ 0 + b * n₀ 1 + c * n₀ 2 = ∑ i : Fin 3, ![a, b, c] i * n₀ i := by
    simp [Fin.sum_univ_three]
  rw [hsum, hinit]
  have hmem : ∀ v : Fin 3 → ℤ, (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) →
      (∑ i : Fin 3, ![a, b, c] i * v i) ∈ orderThreeJumpSet ∨
        ∑ i : Fin 3, ![a, b, c] i * v i = 0 := by
    intro v hv
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, orderThreeJumpSet, Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb' <;>
      rcases Finset.mem_insert.mp hc with rfl | hc' <;>
      (try rw [Finset.mem_singleton.mp ha']) <;>
      (try rw [Finset.mem_singleton.mp hb']) <;>
      (try rw [Finset.mem_singleton.mp hc']) <;>
      rcases hv 0 with h0 | h0 | h0 <;>
      rcases hv 1 with h1 | h1 | h1 <;>
      rcases hv 2 with h2 | h2 | h2 <;>
      simp [h0, h1, h2]
  exact isGeneralizedSkellamProcess_linear_of_nGroup hN (fun s ↦ hrPos_nn _) (fun s ↦ hrNeg_nn _)
    (fun s ↦ hrPos_cont _) (fun s ↦ hrNeg_cont _) ![a, b, c] orderThreeJumpSet
    (fun s ↦ hmem s.1.1 s.1.2.1)
    (fun s ↦ hmem (-s.1.1) fun i ↦ by rcases s.1.2.1 i with h | h | h <;> simp [Pi.neg_apply, h])

end Papers.arxiv_2510_12531
