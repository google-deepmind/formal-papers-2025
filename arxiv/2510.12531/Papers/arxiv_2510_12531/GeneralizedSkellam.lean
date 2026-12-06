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

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Bidimensional Generalized Skellam-Type Interacting Processes (Section 2.1.2)

Formalizes Section 2.1.2 (lines 390–439) of Cinque and Orsingher (*Interacting point processes*,
`arXiv:2510.12531v1`); Remark 2.5 (order `K`, lines 441–452) is formalized in `OrderKSkellam`:
- infinitesimal model `(2.19)` (`IsBidimGeneralizedSkellamProcess`) and explicit
  independent-Poisson witness (`exists_isBidimGeneralizedSkellamProcess`);
- Theorem 2.2 `(2.20)`–`(2.22)`: joint complex Laurent PGF (`mvComplexLaurentPGF_sub`,
  `mvComplexLaurentPGF_eval`), joint independent-Poisson laws (`identDistrib_sub`,
  `identDistrib_finset`, `identDistrib_fin`, `identDistrib_eval`), marginal generalized Skellam
  laws (`marginal_fst`, `marginal_snd`), and definitional API (`bidimGeneralizedSkellamSum₁_def`,
  `bidimGeneralizedSkellamSum₂_def`, `bidimMarginalJumpSet₁_def`, `bidimMarginalRate₁_def`).

## Source correspondence

- Eqs. `(2.18)`–`(2.19)`, lines 390–420.
- Theorem 2.2, `(2.20)`–`(2.22)`,
  lines 423–439.

## Formalization Notes

- Eq. `(2.19)` (`arXiv:2510.12531v1`, line 412): $\delta_i^1(t)$ is a typographical slip for
  $\delta^1(t)$.
- Eqs. `(2.20)`–`(2.21)` (`arXiv:2510.12531v1`, lines 426–427): stated without $(n_1, n_2)$
  (exact for $(n_1, n_2) = (0, 0)$); Theorem 2.2 includes initial shifts $n_1, n_2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Bidimensional generalized Skellam model `(2.19)` -/

/-- Infinitesimal jump rate of step `v : ℤ × ℤ` at time `t` in model `(2.19)`. -/
@[expose]
def bidimGeneralizedSkellamStepRate (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ)
    (v : ℤ × ℤ) (t : ℝ) : ℝ :=
  (if v.1 ∈ I₁ ∧ v.2 ∈ I₂ then lam₁ v.1 t * lam₂ v.2 t else 0) +
    (if v.1 ∈ I₁ ∧ v.2 = 0 then lam₁ v.1 t * delta₂ t else 0) +
    (if v.1 = 0 ∧ v.2 ∈ I₂ then delta₁ t * lam₂ v.2 t else 0) +
    (if v.1 < 0 ∧ v.2 = -v.1 ∧ v.1.natAbs ∈ N₁ then eta₁₂ v.1.natAbs t else 0) +
    (if v.2 < 0 ∧ v.1 = -v.2 ∧ v.2.natAbs ∈ N₂ then eta₂₁ v.2.natAbs t else 0)

lemma bidimGeneralizedSkellamStepRate_def (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ)
    (v : ℤ × ℤ) (t : ℝ) :
    bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v t =
      (if v.1 ∈ I₁ ∧ v.2 ∈ I₂ then lam₁ v.1 t * lam₂ v.2 t else 0) +
        (if v.1 ∈ I₁ ∧ v.2 = 0 then lam₁ v.1 t * delta₂ t else 0) +
        (if v.1 = 0 ∧ v.2 ∈ I₂ then delta₁ t * lam₂ v.2 t else 0) +
        (if v.1 < 0 ∧ v.2 = -v.1 ∧ v.1.natAbs ∈ N₁ then eta₁₂ v.1.natAbs t else 0) +
        (if v.2 < 0 ∧ v.1 = -v.2 ∧ v.2.natAbs ∈ N₂ then eta₂₁ v.2.natAbs t else 0) := by rfl

/-- Total infinitesimal jump rate in the `(0, 0)` stay probability of `(2.19)`. -/
@[expose]
def bidimGeneralizedSkellamTotalRate (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ I₁, ∑ j ∈ I₂, lam₁ i t * lam₂ j t) + (∑ i ∈ I₁, lam₁ i t * delta₂ t) +
    (∑ j ∈ I₂, delta₁ t * lam₂ j t) + (∑ h ∈ N₁, eta₁₂ h t) + (∑ k ∈ N₂, eta₂₁ k t)

lemma bidimGeneralizedSkellamTotalRate_def (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (t : ℝ) :
    bidimGeneralizedSkellamTotalRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t =
      (∑ i ∈ I₁, ∑ j ∈ I₂, lam₁ i t * lam₂ j t) + (∑ i ∈ I₁, lam₁ i t * delta₂ t) +
        (∑ j ∈ I₂, delta₁ t * lam₂ j t) + (∑ h ∈ N₁, eta₁₂ h t) +
        (∑ k ∈ N₂, eta₂₁ k t) := by rfl

/-- Finite support of nonzero jump steps in `(2.19)`. -/
@[expose]
def bidimGeneralizedSkellamJumpSet (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ) : Finset (ℤ × ℤ) :=
  (I₁ ×ˢ I₂) ∪ (I₁.image (·, (0 : ℤ))) ∪ (I₂.image ((0 : ℤ), ·)) ∪
    (N₁.image fun h : ℕ ↦ (-(h : ℤ), (h : ℤ))) ∪ (N₂.image fun k : ℕ ↦ ((k : ℤ), -(k : ℤ)))

theorem zero_notMem_bidimGeneralizedSkellamJumpSet {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (h0I₁ : (0 : ℤ) ∉ I₁) (h0I₂ : (0 : ℤ) ∉ I₂) (h0N₁ : 0 ∉ N₁) (h0N₂ : 0 ∉ N₂) :
    (0, 0) ∉ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂ := by
  simp only [bidimGeneralizedSkellamJumpSet, Finset.mem_union, Finset.mem_product,
    Finset.mem_image, Prod.mk.injEq, not_or, not_and, not_exists]
  exact ⟨⟨⟨⟨fun h _ ↦ h0I₁ h, fun i hi h1 _ ↦ h0I₁ (h1 ▸ hi)⟩,
    fun j hj _ h2 ↦ h0I₂ (h2 ▸ hj)⟩, fun h hm h1 _ ↦ h0N₁ ((by omega : h = 0) ▸ hm)⟩,
    fun k hk h1 _ ↦ h0N₂ ((by omega : k = 0) ▸ hk)⟩

/-- A **bidimensional generalized Skellam-type interacting process** (`Eq. (2.19)`) is a
$\mathbb{Z}^2$-valued process $(X_1, X_2)$ starting a.s. at $(n_1, n_2)$, with independent
increments, left-continuity in probability, and the infinitesimal jump rates `(2.19)`. -/
def IsBidimGeneralizedSkellamProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₁ X₂ : ℝ → Ω → ℤ) (n₁ n₂ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X₁ t) ∧ Measurable (X₂ t)) ∧
    (∀ᵐ ω ∂P, X₁ 0 ω = n₁ ∧ X₂ 0 ω = n₂) ∧
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (X₁ t ω, X₂ t ω)) P ∧
    (∀ ⦃t : ℝ⦄, 0 < t → Tendsto
      (fun s ↦ P.real {ω | X₁ t ω - X₁ s ω ≠ 0 ∨ X₂ t ω - X₂ s ω ≠ 0}) (𝓝[<] t) (𝓝 0)) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t →
      (∀ v ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂,
        HasDerivWithinAt
          (fun δ ↦ P.real {ω | X₁ (t + δ) ω - X₁ t ω = v.1 ∧ X₂ (t + δ) ω - X₂ t ω = v.2})
          (bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v t)
          (Ici 0) 0) ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | X₁ (t + δ) ω = X₁ t ω ∧ X₂ (t + δ) ω = X₂ t ω})
        (-(bidimGeneralizedSkellamTotalRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t))
        (Ici 0) 0

theorem isBidimGeneralizedSkellamProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X₁ X₂ : ℝ → Ω → ℤ) (n₁ n₂ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) :
    IsBidimGeneralizedSkellamProcess P X₁ X₂ n₁ n₂ I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂
        eta₁₂ eta₂₁ ↔
      IsProbabilityMeasure P ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X₁ t) ∧ Measurable (X₂ t)) ∧
        (∀ᵐ ω ∂P, X₁ 0 ω = n₁ ∧ X₂ 0 ω = n₂) ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (X₁ t ω, X₂ t ω)) P ∧
        (∀ ⦃t : ℝ⦄, 0 < t → Tendsto
          (fun s ↦ P.real {ω | X₁ t ω - X₁ s ω ≠ 0 ∨ X₂ t ω - X₂ s ω ≠ 0}) (𝓝[<] t) (𝓝 0)) ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t →
          (∀ v ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂,
            HasDerivWithinAt
              (fun δ ↦ P.real {ω | X₁ (t + δ) ω - X₁ t ω = v.1 ∧ X₂ (t + δ) ω - X₂ t ω = v.2})
              (bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂
                lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v t) (Ici 0) 0) ∧
          HasDerivWithinAt (fun δ ↦ P.real {ω | X₁ (t + δ) ω = X₁ t ω ∧ X₂ (t + δ) ω = X₂ t ω})
            (-(bidimGeneralizedSkellamTotalRate I₁ I₂ N₁ N₂
              lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t)) (Ici 0) 0 := by rfl

private abbrev BidimIdx (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ) : Type :=
  I₁ ⊕ I₂ ⊕ (I₁ × I₂) ⊕ N₁ ⊕ N₂

/-- Packs the five independent Poisson families `(N₁I, N₂I, NI, N₁N, N₂N)` of `(2.20)`–`(2.22)`
into a single indexed family on `I₁ ⊕ I₂ ⊕ (I₁ × I₂) ⊕ N₁ ⊕ N₂`. -/
@[expose]
def bidimPoissonFamily {Ω' : Type*} {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (N₁I : I₁ → ℝ → Ω' → ℕ) (N₂I : I₂ → ℝ → Ω' → ℕ) (NI : I₁ → I₂ → ℝ → Ω' → ℕ)
    (N₁N : N₁ → ℝ → Ω' → ℕ) (N₂N : N₂ → ℝ → Ω' → ℕ) :
    (I₁ ⊕ I₂ ⊕ (I₁ × I₂) ⊕ N₁ ⊕ N₂) → ℝ → Ω' → ℕ
  | .inl h => N₁I h | .inr (.inl k) => N₂I k | .inr (.inr (.inl hk)) => NI hk.1 hk.2
  | .inr (.inr (.inr (.inl h))) => N₁N h | .inr (.inr (.inr (.inr k))) => N₂N k

private def bidimStep (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ) : BidimIdx I₁ I₂ N₁ N₂ → ℤ × ℤ
  | .inl h => (h.1, 0) | .inr (.inl k) => (0, k.1) | .inr (.inr (.inl hk)) => (hk.1.1, hk.2.1)
  | .inr (.inr (.inr (.inl h))) => (-(h.1 : ℤ), (h.1 : ℤ))
  | .inr (.inr (.inr (.inr k))) => ((k.1 : ℤ), -(k.1 : ℤ))

private def bidimRate {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) :
    BidimIdx I₁ I₂ N₁ N₂ → ℝ → ℝ
  | .inl h => fun t ↦ lam₁ h.1 t * delta₂ t | .inr (.inl k) => fun t ↦ delta₁ t * lam₂ k.1 t
  | .inr (.inr (.inl hk)) => fun t ↦ lam₁ hk.1.1 t * lam₂ hk.2.1 t
  | .inr (.inr (.inr (.inl h))) => fun t ↦ eta₁₂ h.1 t
  | .inr (.inr (.inr (.inr k))) => fun t ↦ eta₂₁ k.1 t

private lemma bidimStep_ne_zero {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (h0I₁ : (0 : ℤ) ∉ I₁) (h0I₂ : (0 : ℤ) ∉ I₂) (h0N₁ : 0 ∉ N₁) (h0N₂ : 0 ∉ N₂)
    (c : BidimIdx I₁ I₂ N₁ N₂) : bidimStep I₁ I₂ N₁ N₂ c ≠ (0, 0) := by
  intro heq; rcases c with h | k | ⟨h, k⟩ | h | k
  all_goals simp only [bidimStep, Prod.mk.injEq] at heq; first
    | exact h0I₁ (heq.1 ▸ h.2) | exact h0I₂ (heq.2 ▸ k.2)
    | exact h0N₁ ((by omega : h.1 = 0) ▸ h.2) | exact h0N₂ ((by omega : k.1 = 0) ▸ k.2)

private lemma bidimStep_mem_jumpSet {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (c : BidimIdx I₁ I₂ N₁ N₂) :
    bidimStep I₁ I₂ N₁ N₂ c ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂ := by
  rcases c with h | k | ⟨h, k⟩ | h | k <;> simp [bidimStep, bidimGeneralizedSkellamJumpSet]

private lemma sum_bidimRate_eq_totalRate {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (t : ℝ) :
    (∑ c : BidimIdx I₁ I₂ N₁ N₂,
        bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c t) =
      bidimGeneralizedSkellamTotalRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, bidimRate,
    bidimGeneralizedSkellamTotalRate]
  rw [Finset.sum_coe_sort I₁ (fun x ↦ lam₁ x t * delta₂ t),
    Finset.sum_coe_sort I₂ (fun y ↦ delta₁ t * lam₂ y t),
    Finset.sum_coe_sort N₁ (fun h ↦ eta₁₂ h t), Finset.sum_coe_sort N₂ (fun k ↦ eta₂₁ k t)]
  have hprod : (∑ x : ↑I₁, ∑ y : ↑I₂, lam₁ x.1 t * lam₂ y.1 t) =
      ∑ x ∈ I₁, ∑ y ∈ I₂, lam₁ x t * lam₂ y t := by
    rw [Finset.sum_coe_sort I₁ (fun x ↦ ∑ y : ↑I₂, lam₁ x t * lam₂ y.1 t)]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_coe_sort I₂ (fun y ↦ lam₁ x t * lam₂ y t)
  rw [hprod]; ring

private lemma sum_ite_coe {α : Type*} (s : Finset α) {p : s → ℤ × ℤ} (q : α → ℤ × ℤ)
    {f : s → ℝ} (g : α → ℝ) (v : ℤ × ℤ) [∀ x : s, Decidable (p x = v)]
    [∀ x : α, Decidable (q x = v)] (hpq : ∀ x : s, p x = q x.1) (hfg : ∀ x : s, f x = g x.1) :
    (∑ x : s, if p x = v then f x else 0) = ∑ x ∈ s, if q x = v then g x else 0 := by
  rw [← Finset.sum_coe_sort s (fun x ↦ if q x = v then g x else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : p x = v <;> by_cases h2 : q x.1 = v <;> simp_all

private lemma sum_bidimRate_ite_eq_stepRate {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (h0N₁ : 0 ∉ N₁) (h0N₂ : 0 ∉ N₂) (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ)
    (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (v : ℤ × ℤ) (t : ℝ) :
    (∑ c : BidimIdx I₁ I₂ N₁ N₂,
        if bidimStep I₁ I₂ N₁ N₂ c = v then
          bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
            lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c t
        else 0) =
      bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v t := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, bidimGeneralizedSkellamStepRate]
  have s1 : (∑ h : ↑I₁, if bidimStep I₁ I₂ N₁ N₂ (.inl h) = v then
        bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ (.inl h) t else 0) =
      if v.1 ∈ I₁ ∧ v.2 = 0 then lam₁ v.1 t * delta₂ t else 0 := by
    refine (sum_ite_coe I₁ (·, (0 : ℤ)) (fun h ↦ lam₁ h t * delta₂ t) v ?_ ?_).trans ?_ <;>
      [exact fun _ ↦ rfl; exact fun _ ↦ rfl; by_cases h2 : v.2 = 0 <;>
        simp [Prod.ext_iff, eq_comm (a := (0 : ℤ)), h2, Finset.sum_ite_eq']]
  have s2 : (∑ k : ↑I₂, if bidimStep I₁ I₂ N₁ N₂ (.inr (.inl k)) = v then
        bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ (.inr (.inl k)) t else 0) =
      if v.1 = 0 ∧ v.2 ∈ I₂ then delta₁ t * lam₂ v.2 t else 0 := by
    refine (sum_ite_coe I₂ ((0 : ℤ), ·) (fun k ↦ delta₁ t * lam₂ k t) v ?_ ?_).trans ?_ <;>
      [exact fun _ ↦ rfl; exact fun _ ↦ rfl; by_cases h1 : v.1 = 0 <;>
        simp [Prod.ext_iff, eq_comm (a := (0 : ℤ)), h1, Finset.sum_ite_eq']]
  have s3 : (∑ h : ↑I₁, ∑ k : ↑I₂, if bidimStep I₁ I₂ N₁ N₂ (.inr (.inr (.inl (h, k)))) = v then
        bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ (.inr (.inr (.inl (h, k)))) t else 0) =
      if v.1 ∈ I₁ ∧ v.2 ∈ I₂ then lam₁ v.1 t * lam₂ v.2 t else 0 := by
    have hcongr : (∑ h : ↑I₁, ∑ k : ↑I₂,
          if bidimStep I₁ I₂ N₁ N₂ (.inr (.inr (.inl (h, k)))) = v then
            bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
              lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ (.inr (.inr (.inl (h, k)))) t else 0) =
        ∑ h ∈ I₁, ∑ k ∈ I₂, if (h, k) = v then lam₁ h t * lam₂ k t else 0 := by
      rw [← Finset.sum_coe_sort I₁
        (fun h ↦ ∑ k ∈ I₂, if (h, k) = v then lam₁ h t * lam₂ k t else 0)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      refine sum_ite_coe I₂ (h.1, ·) (fun k ↦ lam₁ h.1 t * lam₂ k t) v ?_ ?_ <;> exact fun _ ↦ rfl
    rw [hcongr]
    have hin : ∀ h, (∑ k ∈ I₂, if (h, k) = v then lam₁ h t * lam₂ k t else 0) =
        if h = v.1 ∧ v.2 ∈ I₂ then lam₁ h t * lam₂ v.2 t else 0 := fun h ↦ by
      by_cases hh : h = v.1 <;> simp [Prod.ext_iff, hh, Finset.sum_ite_eq']
    simp_rw [hin]; by_cases h2 : v.2 ∈ I₂ <;> simp [h2, Finset.sum_ite_eq']
  have s4 : (∑ h : ↑N₁, if bidimStep I₁ I₂ N₁ N₂ (.inr (.inr (.inr (.inl h)))) = v then
        bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ (.inr (.inr (.inr (.inl h)))) t else 0) =
      if v.1 < 0 ∧ v.2 = -v.1 ∧ v.1.natAbs ∈ N₁ then eta₁₂ v.1.natAbs t else 0 := by
    refine (sum_ite_coe N₁ (fun h ↦ (-(h : ℤ), (h : ℤ))) (fun h ↦ eta₁₂ h t) v
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
    · by_cases hv : v.1 < 0 ∧ v.2 = -v.1
      · have hite : ∀ h : ℕ, (if (-(h : ℤ), (h : ℤ)) = v then eta₁₂ h t else 0) =
            if h = v.1.natAbs then eta₁₂ h t else 0 :=
          fun h ↦ if_congr (by simp only [Prod.ext_iff]; omega) rfl rfl
        simp_rw [hite, Finset.sum_ite_eq']; simp [hv.1, hv.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hv]
        refine Finset.sum_eq_zero fun h hh ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
        have : h ≠ 0 := fun e ↦ h0N₁ (e ▸ hh)
        simp only [Prod.ext_iff] at heq; exact (hv ⟨by omega, by omega⟩).elim
  have s5 : (∑ k : ↑N₂, if bidimStep I₁ I₂ N₁ N₂ (.inr (.inr (.inr (.inr k)))) = v then
        bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ (.inr (.inr (.inr (.inr k)))) t else 0) =
      if v.2 < 0 ∧ v.1 = -v.2 ∧ v.2.natAbs ∈ N₂ then eta₂₁ v.2.natAbs t else 0 := by
    refine (sum_ite_coe N₂ (fun k ↦ ((k : ℤ), -(k : ℤ))) (fun k ↦ eta₂₁ k t) v
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
    · by_cases hv : v.2 < 0 ∧ v.1 = -v.2
      · have hite : ∀ k : ℕ, (if ((k : ℤ), -(k : ℤ)) = v then eta₂₁ k t else 0) =
            if k = v.2.natAbs then eta₂₁ k t else 0 :=
          fun k ↦ if_congr (by simp only [Prod.ext_iff]; omega) rfl rfl
        simp_rw [hite, Finset.sum_ite_eq']; simp [hv.1, hv.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hv]
        refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
        have : k ≠ 0 := fun e ↦ h0N₂ (e ▸ hk)
        simp only [Prod.ext_iff] at heq; exact (hv ⟨by omega, by omega⟩).elim
  rw [s1, s2, s3, s4, s5]; ring

/-- Summing `bidimGeneralizedSkellamStepRate` over `bidimGeneralizedSkellamJumpSet` recovers
`bidimGeneralizedSkellamTotalRate`. -/
theorem sum_bidimGeneralizedSkellamStepRate_eq_totalRate {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (h0N₁ : 0 ∉ N₁) (h0N₂ : 0 ∉ N₂) (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ delta₂ : ℝ → ℝ)
    (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (t : ℝ) :
    (∑ v ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂,
        bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v t) =
      bidimGeneralizedSkellamTotalRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t := by
  classical
  simp_rw [← sum_bidimRate_ite_eq_stepRate (I₁ := I₁) (I₂ := I₂) h0N₁ h0N₂
    lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ _ t]
  rw [Finset.sum_comm, ← sum_bidimRate_eq_totalRate lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [eq_comm (a := bidimStep I₁ I₂ N₁ N₂ c), Finset.sum_ite_eq']
  simp [bidimStep_mem_jumpSet c]

private lemma bidimRate_nonneg {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    {lam₁ lam₂ : ℤ → ℝ → ℝ} {delta₁ delta₂ : ℝ → ℝ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
    (hl₁ : ∀ h ∈ I₁, ∀ r ≥ 0, 0 ≤ lam₁ h r) (hl₂ : ∀ k ∈ I₂, ∀ r ≥ 0, 0 ≤ lam₂ k r)
    (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (he₁₂ : ∀ h ∈ N₁, ∀ r ≥ 0, 0 ≤ eta₁₂ h r) (he₂₁ : ∀ k ∈ N₂, ∀ r ≥ 0, 0 ≤ eta₂₁ k r) :
    ∀ (c : BidimIdx I₁ I₂ N₁ N₂) (r : ℝ), 0 ≤ r →
      0 ≤ bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
        lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c r
  | .inl h, r, hr => mul_nonneg (hl₁ h.1 h.2 r hr) (hd₂ r hr)
  | .inr (.inl k), r, hr => mul_nonneg (hd₁ r hr) (hl₂ k.1 k.2 r hr)
  | .inr (.inr (.inl hk)), r, hr => mul_nonneg (hl₁ hk.1.1 hk.1.2 r hr) (hl₂ hk.2.1 hk.2.2 r hr)
  | .inr (.inr (.inr (.inl h))), r, hr => he₁₂ h.1 h.2 r hr
  | .inr (.inr (.inr (.inr k))), r, hr => he₂₁ k.1 k.2 r hr

private lemma bidimRate_continuousOn {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    {lam₁ lam₂ : ℤ → ℝ → ℝ} {delta₁ delta₂ : ℝ → ℝ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
    (hcl₁ : ∀ h ∈ I₁, ContinuousOn (lam₁ h) (Ici 0))
    (hcl₂ : ∀ k ∈ I₂, ContinuousOn (lam₂ k) (Ici 0))
    (hcd₁ : ContinuousOn delta₁ (Ici 0)) (hcd₂ : ContinuousOn delta₂ (Ici 0))
    (hce₁₂ : ∀ h ∈ N₁, ContinuousOn (eta₁₂ h) (Ici 0))
    (hce₂₁ : ∀ k ∈ N₂, ContinuousOn (eta₂₁ k) (Ici 0)) :
    ∀ c : BidimIdx I₁ I₂ N₁ N₂, ContinuousOn (bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁)
      (N₂ := N₂) lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c) (Ici 0)
  | .inl h => (hcl₁ h.1 h.2).mul hcd₂
  | .inr (.inl k) => hcd₁.mul (hcl₂ k.1 k.2)
  | .inr (.inr (.inl hk)) => (hcl₁ hk.1.1 hk.1.2).mul (hcl₂ hk.2.1 hk.2.2)
  | .inr (.inr (.inr (.inl h))) => hce₁₂ h.1 h.2
  | .inr (.inr (.inr (.inr k))) => hce₂₁ k.1 k.2

private lemma isBidimGeneralizedSkellamProcess_of_iIndepFun_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n₁ n₂ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (h0I₁ : (0 : ℤ) ∉ I₁) (h0I₂ : (0 : ℤ) ∉ I₂) (h0N₁ : 0 ∉ N₁) (h0N₂ : 0 ∉ N₂)
    {lam₁ lam₂ : ℤ → ℝ → ℝ} {delta₁ delta₂ : ℝ → ℝ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
    (hl₁ : ∀ h ∈ I₁, ∀ r ≥ 0, 0 ≤ lam₁ h r) (hl₂ : ∀ k ∈ I₂, ∀ r ≥ 0, 0 ≤ lam₂ k r)
    (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (he₁₂ : ∀ h ∈ N₁, ∀ r ≥ 0, 0 ≤ eta₁₂ h r) (he₂₁ : ∀ k ∈ N₂, ∀ r ≥ 0, 0 ≤ eta₂₁ k r)
    (hcl₁ : ∀ h ∈ I₁, ContinuousOn (lam₁ h) (Ici 0))
    (hcl₂ : ∀ k ∈ I₂, ContinuousOn (lam₂ k) (Ici 0))
    (hcd₁ : ContinuousOn delta₁ (Ici 0)) (hcd₂ : ContinuousOn delta₂ (Ici 0))
    (hce₁₂ : ∀ h ∈ N₁, ContinuousOn (eta₁₂ h) (Ici 0))
    (hce₂₁ : ∀ k ∈ N₂, ContinuousOn (eta₂₁ k) (Ici 0))
    {M : BidimIdx I₁ I₂ N₁ N₂ → ℝ → Ω → ℕ}
    (hM : ∀ c, IsNonhomogeneousPoissonProcess P (M c)
      (bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
        lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c))
    (hind : iIndepFun (fun c ω (t : ℝ≥0) ↦ M c t ω) P) :
    IsBidimGeneralizedSkellamProcess P
      (fun t ω ↦ n₁ + ∑ c, (M c t ω : ℤ) * (bidimStep I₁ I₂ N₁ N₂ c).1)
      (fun t ω ↦ n₂ + ∑ c, (M c t ω : ℤ) * (bidimStep I₁ I₂ N₁ N₂ c).2)
      n₁ n₂ I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ := by
  classical
  let κ := BidimIdx I₁ I₂ N₁ N₂
  let step : κ → Fin 2 → ℤ := fun c ↦ ![(bidimStep I₁ I₂ N₁ N₂ c).1, (bidimStep I₁ I₂ N₁ N₂ c).2]
  have hinf := infinitesimal_jumps_of_iIndepFun_poisson step ![n₁, n₂]
    (fun c h0 ↦ bidimStep_ne_zero h0I₁ h0I₂ h0N₁ h0N₂ c
      (Prod.ext (by simpa [step] using congrFun h0 0) (by simpa [step] using congrFun h0 1)))
    (bidimRate_nonneg hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁)
    (bidimRate_continuousOn hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁) hM hind
  let X₁ : ℝ → Ω → ℤ := fun t ω ↦ n₁ + ∑ c : κ, (M c t ω : ℤ) * (bidimStep I₁ I₂ N₁ N₂ c).1
  let X₂ : ℝ → Ω → ℤ := fun t ω ↦ n₂ + ∑ c : κ, (M c t ω : ℤ) * (bidimStep I₁ I₂ N₁ N₂ c).2
  refine ⟨inferInstance, fun t ht ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, fun t ht ↦ ⟨fun v hv ↦ ?_, ?_⟩⟩
  · exact measurable_const.add (Finset.measurable_sum Finset.univ fun c _ ↦
      (Measurable.of_discrete.comp ((hM c).measurable_eval ht)).mul measurable_const)
  · exact measurable_const.add (Finset.measurable_sum Finset.univ fun c _ ↦
      (Measurable.of_discrete.comp ((hM c).measurable_eval ht)).mul measurable_const)
  · filter_upwards [ae_all_iff.mpr fun c ↦ (hM c).ae_zero] with ω hω
    exact ⟨by simp [hω], by simp [hω]⟩
  · let φ : (Fin 2 → ℤ) →+ ℤ × ℤ :=
      { toFun := fun f ↦ (f 0, f 1), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    intro n t ht
    exact (hinf.2.2.1.map' (f := φ) Measurable.of_discrete n t ht).congr fun _ ↦
      Eventually.of_forall fun _ ↦ rfl
  · intro t ht
    refine (hinf.2.2.2.1 ht).congr fun s ↦ congrArg P.real ?_
    ext ω; simp only [mem_ofPred_eq, ne_eq, sub_eq_zero, not_and_or, funext_iff,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, step]; rfl
  · have hv2 : ![v.1, v.2] ≠ 0 := fun h0 ↦ zero_notMem_bidimGeneralizedSkellamJumpSet
      h0I₁ h0I₂ h0N₁ h0N₂ ((Prod.ext (by simpa using congrFun h0 0)
        (by simpa using congrFun h0 1) : v = (0, 0)) ▸ hv)
    have hrate : (∑ c, if step c = ![v.1, v.2] then
          bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
            lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c t else 0) =
        bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v t := by
      rw [← sum_bidimRate_ite_eq_stepRate h0N₁ h0N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v t]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have heq : step c = ![v.1, v.2] ↔ bidimStep I₁ I₂ N₁ N₂ c = v := by
        simp [step, funext_iff, Fin.forall_fin_two, Prod.ext_iff]
      by_cases hc : bidimStep I₁ I₂ N₁ N₂ c = v <;> simp [hc, heq]
    rw [← hrate]
    refine ((hinf.2.2.2.2.1 ht) ![v.1, v.2] hv2).congr_of_eventuallyEq_of_mem
      (Eventually.of_forall fun δ ↦ congrArg P.real <| by
        ext ω; simp only [mem_ofPred_eq, Pi.sub_apply, funext_iff, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, step]; rfl) self_mem_Ici
  · rw [← sum_bidimRate_eq_totalRate lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t]
    refine (hinf.2.2.2.2.2 ht).congr_of_eventuallyEq_of_mem
      (Eventually.of_forall fun δ ↦ congrArg P.real <| by
        ext ω; simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, step]; rfl) self_mem_Ici

/-- Non-vacuity witness for `IsBidimGeneralizedSkellamProcess` realized by independent
time-changed Poisson processes. -/
theorem exists_isBidimGeneralizedSkellamProcess (n₁ n₂ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (h0I₁ : (0 : ℤ) ∉ I₁) (h0I₂ : (0 : ℤ) ∉ I₂) (h0N₁ : 0 ∉ N₁) (h0N₂ : 0 ∉ N₂)
    {lam₁ lam₂ : ℤ → ℝ → ℝ} {delta₁ delta₂ : ℝ → ℝ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
    (hl₁ : ∀ h ∈ I₁, ∀ r ≥ 0, 0 ≤ lam₁ h r) (hl₂ : ∀ k ∈ I₂, ∀ r ≥ 0, 0 ≤ lam₂ k r)
    (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (he₁₂ : ∀ h ∈ N₁, ∀ r ≥ 0, 0 ≤ eta₁₂ h r) (he₂₁ : ∀ k ∈ N₂, ∀ r ≥ 0, 0 ≤ eta₂₁ k r)
    (hcl₁ : ∀ h ∈ I₁, ContinuousOn (lam₁ h) (Ici 0))
    (hcl₂ : ∀ k ∈ I₂, ContinuousOn (lam₂ k) (Ici 0))
    (hcd₁ : ContinuousOn delta₁ (Ici 0)) (hcd₂ : ContinuousOn delta₂ (Ici 0))
    (hce₁₂ : ∀ h ∈ N₁, ContinuousOn (eta₁₂ h) (Ici 0))
    (hce₂₁ : ∀ k ∈ N₂, ContinuousOn (eta₂₁ k) (Ici 0)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₁ X₂ : ℝ → Ω → ℤ),
      IsBidimGeneralizedSkellamProcess P X₁ X₂ n₁ n₂ I₁ I₂ N₁ N₂
        lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ := by
  have := isProbabilityMeasure_unitPoissonLaw
  let ρ := bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
    lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁
  have hρ_nn := bidimRate_nonneg hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁
  have hρ_int : ∀ c, ∀ t ≥ 0, IntegrableOn (ρ c) (Ioc 0 t) := fun c t _ ↦
    integrableOn_Ioc_of_continuousOn_Ici
      (bidimRate_continuousOn hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁ c) t
  let Ω₀ := BidimIdx I₁ I₂ N₁ N₂ → Measure (ℝ × ℝ)
  let P : Measure Ω₀ := Measure.pi fun _ ↦ unitPoissonLaw
  let M : BidimIdx I₁ I₂ N₁ N₂ → ℝ → Ω₀ → ℕ := fun c t ω ↦ unitPoissonTimeChange (ρ c) t (ω c)
  have hM : ∀ c, IsNonhomogeneousPoissonProcess P (M c) (ρ c) :=
    isNonhomogeneousPoissonProcess_comp_eval hρ_nn hρ_int
  have hind : iIndepFun (fun c ω (t : ℝ≥0) ↦ M c t ω) P :=
    (iIndepFun_pi (μ := fun _ : BidimIdx I₁ I₂ N₁ N₂ ↦ unitPoissonLaw)
      fun _ ↦ aemeasurable_id).comp (fun c ω (t : ℝ≥0) ↦ unitPoissonTimeChange (ρ c) t ω)
      fun c ↦ measurable_pi_iff.mpr fun t ↦ (isNonhomogeneousPoissonProcess_unitPoissonTimeChange
        (hρ_nn c) (hρ_int c)).measurable_eval t.2
  exact ⟨Ω₀, inferInstance, P, _, _, isBidimGeneralizedSkellamProcess_of_iIndepFun_poisson n₁ n₂
    I₁ I₂ N₁ N₂ h0I₁ h0I₂ h0N₁ h0N₂ hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hM hind⟩

/-! ### 2. Joint complex PGF, Theorem 2.2 `(2.20)`–`(2.22)`, and marginals -/

/-- First coordinate Poisson-sum formula `(2.20)` (including initial state `n₁`). -/
@[expose]
def bidimGeneralizedSkellamSum₁ (n₁ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (N₁I : I₁ → ℕ) (NI : I₁ → I₂ → ℕ) (N₁N : N₁ → ℕ) (N₂N : N₂ → ℕ) : ℤ :=
  n₁ + ∑ h : I₁, (h : ℤ) * (N₁I h : ℤ) + ∑ h : I₁, (h : ℤ) * ∑ k : I₂, (NI h k : ℤ) +
    ∑ h : N₁, (-(h : ℤ)) * (N₁N h : ℤ) + ∑ k : N₂, (k : ℤ) * (N₂N k : ℤ)

lemma bidimGeneralizedSkellamSum₁_def (n₁ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (N₁I : I₁ → ℕ) (NI : I₁ → I₂ → ℕ) (N₁N : N₁ → ℕ) (N₂N : N₂ → ℕ) :
    bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ N₁I NI N₁N N₂N =
      n₁ + ∑ h : I₁, (h : ℤ) * (N₁I h : ℤ) + ∑ h : I₁, (h : ℤ) * ∑ k : I₂, (NI h k : ℤ) +
        ∑ h : N₁, (-(h : ℤ)) * (N₁N h : ℤ) + ∑ k : N₂, (k : ℤ) * (N₂N k : ℤ) := rfl

/-- Second coordinate Poisson-sum formula `(2.21)` (including initial state `n₂`). -/
@[expose]
def bidimGeneralizedSkellamSum₂ (n₂ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (N₂I : I₂ → ℕ) (NI : I₁ → I₂ → ℕ) (N₁N : N₁ → ℕ) (N₂N : N₂ → ℕ) : ℤ :=
  n₂ + ∑ k : I₂, (k : ℤ) * (N₂I k : ℤ) + ∑ k : I₂, (k : ℤ) * ∑ h : I₁, (NI h k : ℤ) +
    ∑ h : N₁, (h : ℤ) * (N₁N h : ℤ) + ∑ k : N₂, (-(k : ℤ)) * (N₂N k : ℤ)

lemma bidimGeneralizedSkellamSum₂_def (n₂ : ℤ) (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (N₂I : I₂ → ℕ) (NI : I₁ → I₂ → ℕ) (N₁N : N₁ → ℕ) (N₂N : N₂ → ℕ) :
    bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ N₂I NI N₁N N₂N =
      n₂ + ∑ k : I₂, (k : ℤ) * (N₂I k : ℤ) + ∑ k : I₂, (k : ℤ) * ∑ h : I₁, (NI h k : ℤ) +
        ∑ h : N₁, (h : ℤ) * (N₁N h : ℤ) + ∑ k : N₂, (-(k : ℤ)) * (N₂N k : ℤ) := rfl

private lemma bidimSum_kappa_eq {Ω' : Type*} (n₁ n₂ : ℤ) {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    (N₁I : I₁ → ℝ → Ω' → ℕ) (N₂I : I₂ → ℝ → Ω' → ℕ) (NI : I₁ → I₂ → ℝ → Ω' → ℕ)
    (N₁N : N₁ → ℝ → Ω' → ℕ) (N₂N : N₂ → ℝ → Ω' → ℕ) (t : ℝ) (ω' : Ω') :
    (bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · t ω') (NI · · t ω')
        (N₁N · t ω') (N₂N · t ω'),
      bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · t ω') (NI · · t ω')
        (N₁N · t ω') (N₂N · t ω')) =
      (n₁ + ∑ c : BidimIdx I₁ I₂ N₁ N₂,
          (bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω' : ℤ) * (bidimStep I₁ I₂ N₁ N₂ c).1,
        n₂ + ∑ c : BidimIdx I₁ I₂ N₁ N₂,
          (bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω' : ℤ) * (bidimStep I₁ I₂ N₁ N₂ c).2) := by
  apply Prod.ext <;> simp only [bidimGeneralizedSkellamSum₁, bidimGeneralizedSkellamSum₂,
    Fintype.sum_sum_type, Fintype.sum_prod_type, bidimPoissonFamily, bidimStep, mul_zero,
    Finset.sum_const_zero, Finset.mul_sum]
  · simp_rw [mul_comm (_ : ℤ) (_ : ℤ)]; ring
  · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [mul_comm (_ : ℤ) (_ : ℤ)]; ring

/-- Marginal jump set of the first component `X₁` in `(2.19)`. -/
@[expose]
def bidimMarginalJumpSet₁ (I₁ : Finset ℤ) (N₁ N₂ : Finset ℕ) : Finset ℤ :=
  I₁ ∪ N₁.image (fun h : ℕ ↦ -(h : ℤ)) ∪ N₂.image (fun k : ℕ ↦ (k : ℤ))

lemma bidimMarginalJumpSet₁_def (I₁ : Finset ℤ) (N₁ N₂ : Finset ℕ) :
    bidimMarginalJumpSet₁ I₁ N₁ N₂ =
      I₁ ∪ N₁.image (fun h : ℕ ↦ -(h : ℤ)) ∪ N₂.image (fun k : ℕ ↦ (k : ℤ)) := rfl

/-- Marginal jump set of the second component `X₂` in `(2.19)`. -/
@[expose]
def bidimMarginalJumpSet₂ (I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ) : Finset ℤ :=
  bidimMarginalJumpSet₁ I₂ N₂ N₁

/-- Marginal jump rate of `X₁` at nonzero jump `m : ℤ` in `(2.19)`. -/
@[expose]
def bidimMarginalRate₁ (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  (if m ∈ I₁ then lam₁ m t * (delta₂ t + ∑ k ∈ I₂, lam₂ k t) else 0) +
    (if m < 0 ∧ m.natAbs ∈ N₁ then eta₁₂ m.natAbs t else 0) +
    (if 0 < m ∧ m.natAbs ∈ N₂ then eta₂₁ m.natAbs t else 0)

lemma bidimMarginalRate₁_def (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₂ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (m : ℤ) (t : ℝ) :
    bidimMarginalRate₁ I₁ I₂ N₁ N₂ lam₁ lam₂ delta₂ eta₁₂ eta₂₁ m t =
      (if m ∈ I₁ then lam₁ m t * (delta₂ t + ∑ k ∈ I₂, lam₂ k t) else 0) +
        (if m < 0 ∧ m.natAbs ∈ N₁ then eta₁₂ m.natAbs t else 0) +
        (if 0 < m ∧ m.natAbs ∈ N₂ then eta₂₁ m.natAbs t else 0) := rfl

/-- Marginal jump rate of `X₂` at nonzero jump `m : ℤ` in `(2.19)`. -/
@[expose]
def bidimMarginalRate₂ (I₁ I₂ : Finset ℤ) (N₁ N₂ : Finset ℕ)
    (lam₁ lam₂ : ℤ → ℝ → ℝ) (delta₁ : ℝ → ℝ) (eta₁₂ eta₂₁ : ℕ → ℝ → ℝ) (m : ℤ) (t : ℝ) : ℝ :=
  bidimMarginalRate₁ I₂ I₁ N₂ N₁ lam₂ lam₁ delta₁ eta₂₁ eta₁₂ m t

/-- Swap symmetry of `IsBidimGeneralizedSkellamProcess` under exchanging components `(X₁, X₂)`. -/
theorem IsBidimGeneralizedSkellamProcess.swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ}
    {lam₁ lam₂ : ℤ → ℝ → ℝ} {delta₁ delta₂ : ℝ → ℝ} {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
    (hproc : IsBidimGeneralizedSkellamProcess P X₁ X₂ n₁ n₂ I₁ I₂ N₁ N₂
      lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁) :
    IsBidimGeneralizedSkellamProcess P X₂ X₁ n₂ n₁ I₂ I₁ N₂ N₁
      lam₂ lam₁ delta₂ delta₁ eta₂₁ eta₁₂ := by
  have := hproc.1; rcases hproc with ⟨hP, hm, h0, hind, hleft, hderiv⟩
  refine ⟨hP, fun t ht ↦ ⟨(hm ht).2, (hm ht).1⟩, h0.mono fun _ hω ↦ ⟨hω.2, hω.1⟩,
    fun m grid hmono ↦ ((hind m grid hmono).comp (fun _ ↦ Prod.swap) fun _ ↦ measurable_swap).congr
      fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun t ht ↦ (hleft ht).congr fun s ↦ congrArg P.real (by ext ω; simp [or_comm]),
    fun t ht ↦ ⟨fun v hv ↦ ?_, ?_⟩⟩
  · have hv' : (v.2, v.1) ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂ := by
      simp only [bidimGeneralizedSkellamJumpSet, Finset.mem_union, Finset.mem_product,
        Finset.mem_image, Prod.ext_iff] at hv ⊢
      rcases hv with (((⟨h2, h1⟩ | ⟨j, hj, hj2, hj1⟩) | ⟨i, hi, hi2, hi1⟩) |
        ⟨k, hk, hk2, hk1⟩) | ⟨h, hh, hh2, hh1⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨j, hj, hj1, hj2⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, hi1, hi2⟩)))
      · exact Or.inr ⟨k, hk, hk1, hk2⟩
      · exact Or.inl (Or.inr ⟨h, hh, hh1, hh2⟩)
    have hset : ∀ δ, {ω | X₂ (t + δ) ω - X₂ t ω = v.1 ∧ X₁ (t + δ) ω - X₁ t ω = v.2} =
        {ω | X₁ (t + δ) ω - X₁ t ω = v.2 ∧ X₂ (t + δ) ω - X₂ t ω = v.1} :=
      fun _ ↦ by ext ω; simp [and_comm]
    have hrate : bidimGeneralizedSkellamStepRate I₂ I₁ N₂ N₁ lam₂ lam₁ delta₂ delta₁ eta₂₁ eta₁₂
          v t =
        bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁
          (v.2, v.1) t := by simp only [bidimGeneralizedSkellamStepRate, and_comm, mul_comm]; ring
    have h := (hderiv ht).1 (v.2, v.1) hv'; simp_rw [← hset] at h; rwa [← hrate] at h
  · have hset : ∀ δ, {ω | X₂ (t + δ) ω = X₂ t ω ∧ X₁ (t + δ) ω = X₁ t ω} =
        {ω | X₁ (t + δ) ω = X₁ t ω ∧ X₂ (t + δ) ω = X₂ t ω} := fun _ ↦ by ext ω; simp [and_comm]
    have hrate :
        bidimGeneralizedSkellamTotalRate I₂ I₁ N₂ N₁ lam₂ lam₁ delta₂ delta₁ eta₂₁ eta₁₂ t =
        bidimGeneralizedSkellamTotalRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t := by
      simp only [bidimGeneralizedSkellamTotalRate]
      rw [Finset.sum_comm (s := I₂) (t := I₁)]; simp only [mul_comm]; ring
    have h := (hderiv ht).2; simp_rw [← hset] at h; rwa [← hrate] at h

private lemma complexLaurentPGF_sum_poisson {Ω' κ : Type*} [MeasurableSpace Ω'] [Fintype κ]
    {Q : Measure Ω'} {M : κ → ℝ → Ω' → ℕ} {ρ : κ → ℝ → ℝ}
    (coeff : κ → ℤ) (hρ_nn : ∀ c : κ, ∀ r ≥ 0, 0 ≤ ρ c r)
    (hM : ∀ c : κ, IsNonhomogeneousPoissonProcess Q (M c) (ρ c))
    (hind : iIndepFun (fun c ω' (t : ℝ≥0) ↦ M c t ω') Q)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    complexLaurentPGF (fun ω' ↦ ∑ c : κ, coeff c * ((M c t ω' : ℤ) - (M c s ω' : ℤ))) Q z =
      Complex.exp (-∑ c : κ, (cumulativeRate (ρ c) s t : ℂ) * (1 - z ^ coeff c)) := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let hs_nn : ℝ≥0 := ⟨s, hs⟩; let ht_nn : ℝ≥0 := ⟨t, hs.trans hst⟩
  have hind_sub : iIndepFun (fun c ω' ↦ M c t ω' - M c s ω') Q :=
    hind.comp (fun _ f ↦ f ht_nn - f hs_nn) fun _ ↦
      (measurable_pi_apply ht_nn).sub (measurable_pi_apply hs_nn)
  have hind_z : iIndepFun (fun c ω' ↦ (z ^ coeff c) ^ (M c t ω' - M c s ω')) Q :=
    hind_sub.comp (fun c n ↦ (z ^ coeff c) ^ n) fun _ ↦ Measurable.of_discrete
  have hcongr : (fun ω' ↦ z ^ ∑ c : κ, coeff c * ((M c t ω' : ℤ) - (M c s ω' : ℤ))) =ᵐ[Q]
      fun ω' ↦ ∏ c : κ, (z ^ coeff c) ^ (M c t ω' - M c s ω') := by
    filter_upwards [ae_all_iff.mpr fun c ↦ (hM c).ae_le hs hst] with ω' hle
    rw [complex_zpow_sum Finset.univ hz_ne]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [← Int.ofNat_sub (hle c), zpow_mul, zpow_natCast]
  have hm_z : ∀ c : κ, AEStronglyMeasurable
      (fun ω' ↦ (z ^ coeff c) ^ (M c t ω' - M c s ω')) Q := fun c ↦
    (Measurable.of_discrete.comp (((hM c).measurable_eval (hs.trans hst)).sub
      ((hM c).measurable_eval hs))).aestronglyMeasurable
  rw [complexLaurentPGF_apply, integral_congr_ae hcongr,
    hind_z.integral_fun_prod_eq_prod_integral hm_z]
  have hfac : ∀ c : κ, (∫ ω', (z ^ coeff c) ^ (M c t ω' - M c s ω') ∂Q) =
      Complex.exp (-((cumulativeRate (ρ c) s t : ℂ) * (1 - z ^ coeff c))) := fun c ↦ by
    change ∫ ω', ((fun n : ℕ ↦ (z ^ coeff c) ^ n) ∘ fun ω' ↦ M c t ω' - M c s ω') ω' ∂Q = _
    rw [((hM c).hasLaw_sub hs hst).integral_comp Measurable.of_discrete.aestronglyMeasurable,
      poissonMeasure_complexPGF,
      Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hρ_nn c) hs t)]
    congr 1; ring
  simp_rw [hfac, ← Complex.exp_sum, Finset.sum_neg_distrib]

section BidimTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
  {I₁ I₂ : Finset ℤ} {N₁ N₂ : Finset ℕ} {lam₁ lam₂ : ℤ → ℝ → ℝ} {delta₁ delta₂ : ℝ → ℝ}
  {eta₁₂ eta₂₁ : ℕ → ℝ → ℝ}
  (hproc : IsBidimGeneralizedSkellamProcess P X₁ X₂ n₁ n₂ I₁ I₂ N₁ N₂
    lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁)
  (h0I₁ : (0 : ℤ) ∉ I₁) (h0I₂ : (0 : ℤ) ∉ I₂) (h0N₁ : 0 ∉ N₁) (h0N₂ : 0 ∉ N₂)
  (hcl₁ : ∀ h ∈ I₁, ContinuousOn (lam₁ h) (Ici 0))
  (hcl₂ : ∀ k ∈ I₂, ContinuousOn (lam₂ k) (Ici 0))
  (hcd₁ : ContinuousOn delta₁ (Ici 0)) (hcd₂ : ContinuousOn delta₂ (Ici 0))
  (hce₁₂ : ∀ h ∈ N₁, ContinuousOn (eta₁₂ h) (Ici 0))
  (hce₂₁ : ∀ k ∈ N₂, ContinuousOn (eta₂₁ k) (Ici 0))

section PGFOnly

include hproc h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁

private lemma bidim_mvComplexLaurentPGF {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      mvComplexLaurentPGF (fun ω ↦ ![X₁ t ω - X₁ s ω, X₂ t ω - X₂ s ω]) P ![z₁, z₂] =
        Complex.exp (-(∑ h ∈ I₁, (cumulativeRate (fun r ↦ lam₁ h r * delta₂ r) s t : ℂ) *
            (1 - z₁ ^ h) +
          ∑ k ∈ I₂, (cumulativeRate (fun r ↦ delta₁ r * lam₂ k r) s t : ℂ) * (1 - z₂ ^ k) +
          ∑ h ∈ I₁, ∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) s t : ℂ) *
            (1 - z₁ ^ h * z₂ ^ k) +
          ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) s t : ℂ) * (1 - z₁ ^ (-(h : ℤ)) * z₂ ^ (h : ℤ)) +
          ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) s t : ℂ) *
            (1 - z₁ ^ (k : ℤ) * z₂ ^ (-(k : ℤ)))))) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t →
      mvComplexLaurentPGF (fun ω ↦ ![X₁ t ω, X₂ t ω]) P ![z₁, z₂] =
        (z₁ ^ n₁ * z₂ ^ n₂) * Complex.exp (-(∑ h ∈ I₁,
            (cumulativeRate (fun r ↦ lam₁ h r * delta₂ r) 0 t : ℂ) * (1 - z₁ ^ h) +
          ∑ k ∈ I₂, (cumulativeRate (fun r ↦ delta₁ r * lam₂ k r) 0 t : ℂ) * (1 - z₂ ^ k) +
          ∑ h ∈ I₁, ∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) 0 t : ℂ) *
            (1 - z₁ ^ h * z₂ ^ k) +
          ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) 0 t : ℂ) * (1 - z₁ ^ (-(h : ℤ)) * z₂ ^ (h : ℤ)) +
          ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) 0 t : ℂ) *
            (1 - z₁ ^ (k : ℤ) * z₂ ^ (-(k : ℤ)))))) := by
  classical
  have := hproc.1
  let X : ℝ → Ω → Fin 2 → ℤ := fun t ω ↦ ![X₁ t ω, X₂ t ω]
  let J : Finset (Fin 2 → ℤ) :=
    (bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂).image fun v ↦ ![v.1, v.2]
  have h0J : (0 : Fin 2 → ℤ) ∉ J := by
    simp only [J, Finset.mem_image, not_exists, not_and]; intro v hv h0
    exact zero_notMem_bidimGeneralizedSkellamJumpSet h0I₁ h0I₂ h0N₁ h0N₂
      ((Prod.ext (by simpa using congrFun h0 0)
        (by simpa using congrFun h0 1) : v = (0, 0)) ▸ hv)
  let rFun : (Fin 2 → ℤ) → ℝ → ℝ := fun u t ↦
    bidimGeneralizedSkellamStepRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ (u 0, u 1) t
  have hcont_r : ∀ u ∈ J, ContinuousOn (rFun u) (Ici 0) := fun u _ ↦ by
    dsimp only [rFun, bidimGeneralizedSkellamStepRate]
    refine (((ContinuousOn.add ?_ ?_).add ?_).add ?_).add ?_
    · split_ifs with h <;> [exact (hcl₁ _ h.1).mul (hcl₂ _ h.2); exact continuousOn_const]
    · split_ifs with h <;> [exact (hcl₁ _ h.1).mul hcd₂; exact continuousOn_const]
    · split_ifs with h <;> [exact hcd₁.mul (hcl₂ _ h.2); exact continuousOn_const]
    · split_ifs with h <;> [exact hce₁₂ _ h.2.2; exact continuousOn_const]
    · split_ifs with h <;> [exact hce₂₁ _ h.2.2; exact continuousOn_const]
  have hii : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P := by
    let φ : (ℤ × ℤ) →+ (Fin 2 → ℤ) :=
      { toFun := fun p ↦ ![p.1, p.2]
        map_zero' := by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    intro m t ht
    exact (hproc.2.2.2.1.map' (f := φ) Measurable.of_discrete m t ht).congr fun _ ↦
      Eventually.of_forall fun _ ↦ rfl
  have hinj : ∀ a ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂,
      ∀ b ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂,
        (![a.1, a.2] : Fin 2 → ℤ) = ![b.1, b.2] → a = b := fun _ _ _ _ h ↦
    Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
  have hbase := mvComplexLaurentPGF_of_infinitesimal_jumps (x₀ := ![n₁, n₂]) (z := ![z₁, z₂])
    h0J hcont_r (fun t ht ↦ measurable_pi_iff.mpr
      fun i ↦ Fin.cases (hproc.2.1 ht).1 (Fin.cases (hproc.2.1 ht).2 finZeroElim) i)
    (hproc.2.2.1.mono fun ω hω ↦ by ext i; fin_cases i <;> simp [X, hω]) hii
    (fun t ht ↦ (hproc.2.2.2.2.1 ht).congr fun s ↦ congrArg P.real <| by
      ext ω; simp [X, funext_iff, Fin.forall_fin_two, sub_eq_zero]; tauto)
    (fun t ht u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      have hset : ∀ δ, {ω | X (t + δ) ω - X t ω = ![v.1, v.2]} =
          {ω | X₁ (t + δ) ω - X₁ t ω = v.1 ∧ X₂ (t + δ) ω - X₂ t ω = v.2} := fun δ ↦ by
        ext ω; simp [X, funext_iff, Fin.forall_fin_two]
      have h := (hproc.2.2.2.2.2 ht).1 v hv
      simp_rw [← hset] at h; exact h)
    (fun t ht ↦ by
      have hsum_J : (∑ u ∈ J, rFun u t) =
          bidimGeneralizedSkellamTotalRate I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t := by
        rw [Finset.sum_image hinj]
        exact sum_bidimGeneralizedSkellamStepRate_eq_totalRate h0N₁ h0N₂
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ t
      have hset : ∀ δ, {ω | X (t + δ) ω = X t ω} =
          {ω | X₁ (t + δ) ω = X₁ t ω ∧ X₂ (t + δ) ω = X₂ t ω} := fun δ ↦ by
        ext ω; simp [X, funext_iff, Fin.forall_fin_two]
      have h := (hproc.2.2.2.2.2 ht).2
      simp_rw [← hset] at h; rwa [← hsum_J] at h)
    (fun i ↦ by fin_cases i <;> assumption)
  have hsum_exp : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (∑ u ∈ J, (cumulativeRate (rFun u) a b : ℂ) * (1 - ∏ i : Fin 2, ![z₁, z₂] i ^ (u i))) =
        ∑ h ∈ I₁, (cumulativeRate (fun r ↦ lam₁ h r * delta₂ r) a b : ℂ) * (1 - z₁ ^ h) +
        ∑ k ∈ I₂, (cumulativeRate (fun r ↦ delta₁ r * lam₂ k r) a b : ℂ) * (1 - z₂ ^ k) +
        ∑ h ∈ I₁, ∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) a b : ℂ) *
          (1 - z₁ ^ h * z₂ ^ k) +
        ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) a b : ℂ) * (1 - z₁ ^ (-(h : ℤ)) * z₂ ^ (h : ℤ)) +
        ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) a b : ℂ) *
          (1 - z₁ ^ (k : ℤ) * z₂ ^ (-(k : ℤ))) := by
    intro a b ha _
    rw [Finset.sum_image hinj]
    have hcr : ∀ v : ℤ × ℤ, cumulativeRate (rFun ![v.1, v.2]) a b =
        ∑ c : BidimIdx I₁ I₂ N₁ N₂, if bidimStep I₁ I₂ N₁ N₂ c = v then
          cumulativeRate (bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
            lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c) a b else 0 := fun v ↦ by
      dsimp only [rFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [cumulativeRate_def, setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦
          (sum_bidimRate_ite_eq_stepRate h0N₁ h0N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ v τ).symm,
        integral_finsetSum Finset.univ fun c _ ↦ by
          split_ifs
          · exact (integrableOn_Ioc_of_continuousOn_Ici
              (bidimRate_continuousOn hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁ c) b).mono_set
              (Ioc_subset_Ioc_left ha)
          · exact integrableOn_zero]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp [cumulativeRate_def]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hcr, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    have hcoll : ∀ c : BidimIdx I₁ I₂ N₁ N₂,
        (∑ v ∈ bidimGeneralizedSkellamJumpSet I₁ I₂ N₁ N₂,
          if bidimStep I₁ I₂ N₁ N₂ c = v then
            (cumulativeRate (bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
              lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c) a b : ℂ) * (1 - z₁ ^ v.1 * z₂ ^ v.2)
          else 0) =
          (cumulativeRate (bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
            lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c) a b : ℂ) *
            (1 - z₁ ^ (bidimStep I₁ I₂ N₁ N₂ c).1 * z₂ ^ (bidimStep I₁ I₂ N₁ N₂ c).2) := fun c ↦ by
      simp_rw [eq_comm (a := bidimStep I₁ I₂ N₁ N₂ c), Finset.sum_ite_eq']
      simp [bidimStep_mem_jumpSet c]
    simp_rw [hcoll, Fintype.sum_sum_type, Fintype.sum_prod_type, bidimStep, bidimRate, zpow_zero,
      mul_one, one_mul]
    rw [Finset.sum_coe_sort I₁
        (fun h ↦ (cumulativeRate (fun t ↦ lam₁ h t * delta₂ t) a b : ℂ) * (1 - z₁ ^ h)),
      Finset.sum_coe_sort I₂
        (fun k ↦ (cumulativeRate (fun t ↦ delta₁ t * lam₂ k t) a b : ℂ) * (1 - z₂ ^ k)),
      Finset.sum_coe_sort N₁
        (fun h ↦ (cumulativeRate (eta₁₂ h) a b : ℂ) * (1 - z₁ ^ (-(h : ℤ)) * z₂ ^ (h : ℤ))),
      Finset.sum_coe_sort N₂
        (fun k ↦ (cumulativeRate (eta₂₁ k) a b : ℂ) * (1 - z₁ ^ (k : ℤ) * z₂ ^ (-(k : ℤ))))]
    have hdp : (∑ x : ↑I₁, ∑ y : ↑I₂,
        (cumulativeRate (fun t ↦ lam₁ x.1 t * lam₂ y.1 t) a b : ℂ) * (1 - z₁ ^ x.1 * z₂ ^ y.1)) =
        ∑ x ∈ I₁, ∑ y ∈ I₂,
          (cumulativeRate (fun t ↦ lam₁ x t * lam₂ y t) a b : ℂ) * (1 - z₁ ^ x * z₂ ^ y) := by
      rw [Finset.sum_coe_sort I₁ (fun x ↦ ∑ y : ↑I₂,
        (cumulativeRate (fun t ↦ lam₁ x t * lam₂ y.1 t) a b : ℂ) * (1 - z₁ ^ x * z₂ ^ y.1))]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_coe_sort I₂ (fun y ↦
        (cumulativeRate (fun t ↦ lam₁ x t * lam₂ y t) a b : ℂ) * (1 - z₁ ^ x * z₂ ^ y))
    rw [hdp]; ring
  refine ⟨fun s t hs hst ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hbase.1 hs hst; rw [hsum_exp hs hst] at h1; exact h1
  · have h2 := hbase.2 ht; rw [hsum_exp le_rfl ht, Fin.prod_univ_two] at h2; exact h2

/-- Joint complex Laurent PGF of `(X₁ t - X₁ s, X₂ t - X₂ s)` on `‖z₁‖ = ‖z₂‖ = 1`. -/
theorem IsBidimGeneralizedSkellamProcess.mvComplexLaurentPGF_sub {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    mvComplexLaurentPGF (fun ω ↦ ![X₁ t ω - X₁ s ω, X₂ t ω - X₂ s ω]) P ![z₁, z₂] =
      Complex.exp (-(∑ h ∈ I₁, (cumulativeRate (fun r ↦ lam₁ h r * delta₂ r) s t : ℂ) *
          (1 - z₁ ^ h) +
        ∑ k ∈ I₂, (cumulativeRate (fun r ↦ delta₁ r * lam₂ k r) s t : ℂ) * (1 - z₂ ^ k) +
        ∑ h ∈ I₁, ∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) s t : ℂ) *
          (1 - z₁ ^ h * z₂ ^ k) +
        ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) s t : ℂ) * (1 - z₁ ^ (-(h : ℤ)) * z₂ ^ (h : ℤ)) +
        ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) s t : ℂ) * (1 - z₁ ^ (k : ℤ) * z₂ ^ (-(k : ℤ))))) :=
  (bidim_mvComplexLaurentPGF hproc h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hz₁ hz₂).1 hs hst

/-- Joint complex Laurent PGF of `(X₁ t, X₂ t)` on `‖z₁‖ = ‖z₂‖ = 1`. -/
theorem IsBidimGeneralizedSkellamProcess.mvComplexLaurentPGF_eval {t : ℝ} (ht : 0 ≤ t)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    mvComplexLaurentPGF (fun ω ↦ ![X₁ t ω, X₂ t ω]) P ![z₁, z₂] =
      (z₁ ^ n₁ * z₂ ^ n₂) * Complex.exp (-(∑ h ∈ I₁,
          (cumulativeRate (fun r ↦ lam₁ h r * delta₂ r) 0 t : ℂ) * (1 - z₁ ^ h) +
        ∑ k ∈ I₂, (cumulativeRate (fun r ↦ delta₁ r * lam₂ k r) 0 t : ℂ) * (1 - z₂ ^ k) +
        ∑ h ∈ I₁, ∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) 0 t : ℂ) *
          (1 - z₁ ^ h * z₂ ^ k) +
        ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) 0 t : ℂ) * (1 - z₁ ^ (-(h : ℤ)) * z₂ ^ (h : ℤ)) +
        ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) 0 t : ℂ) * (1 - z₁ ^ (k : ℤ) * z₂ ^ (-(k : ℤ))))) :=
  (bidim_mvComplexLaurentPGF hproc h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hz₁ hz₂).2 ht

end PGFOnly

variable
  (hl₁ : ∀ h ∈ I₁, ∀ r ≥ 0, 0 ≤ lam₁ h r) (hl₂ : ∀ k ∈ I₂, ∀ r ≥ 0, 0 ≤ lam₂ k r)
  (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
  (he₁₂ : ∀ h ∈ N₁, ∀ r ≥ 0, 0 ≤ eta₁₂ h r) (he₂₁ : ∀ k ∈ N₂, ∀ r ≥ 0, 0 ≤ eta₂₁ k r)

include hproc h0I₁ h0I₂ h0N₁ h0N₂ hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁

omit hd₁ in
/-- First component `X₁` of `(2.19)` is a non-homogeneous generalized Skellam process. -/
theorem IsBidimGeneralizedSkellamProcess.marginal_fst :
    IsGeneralizedSkellamProcess P X₁ n₁ (bidimMarginalJumpSet₁ I₁ N₁ N₂)
      (bidimMarginalRate₁ I₁ I₂ N₁ N₂ lam₁ lam₂ delta₂ eta₁₂ eta₂₁) := by
  classical
  have := hproc.1
  let J₁ := bidimMarginalJumpSet₁ I₁ N₁ N₂
  let r₁ := bidimMarginalRate₁ I₁ I₂ N₁ N₂ lam₁ lam₂ delta₂ eta₁₂ eta₂₁
  have hr₁_nn : ∀ m ∈ J₁, ∀ r ≥ 0, 0 ≤ r₁ m r := fun m _ r hr ↦ by
    dsimp only [r₁, bidimMarginalRate₁]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · split_ifs with hm <;> [exact mul_nonneg (hl₁ m hm r hr)
        (add_nonneg (hd₂ r hr) (Finset.sum_nonneg fun k hk ↦ hl₂ k hk r hr)); exact le_rfl]
    · split_ifs with hm <;> [exact he₁₂ m.natAbs hm.2 r hr; exact le_rfl]
    · split_ifs with hm <;> [exact he₂₁ m.natAbs hm.2 r hr; exact le_rfl]
  have hr₁_cont : ∀ m : ℤ, ContinuousOn (r₁ m) (Ici 0) := fun m ↦ by
    dsimp only [r₁, bidimMarginalRate₁]
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · split_ifs with hm <;> [exact (hcl₁ m hm).mul
        (hcd₂.add (continuousOn_finsetSum I₂ fun k hk ↦ hcl₂ k hk)); exact continuousOn_const]
    · split_ifs with hm <;> [exact hce₁₂ m.natAbs hm.2; exact continuousOn_const]
    · split_ifs with hm <;> [exact hce₂₁ m.natAbs hm.2; exact continuousOn_const]
  have hr₁_int : ∀ m ∈ J₁, ∀ t ≥ 0, IntegrableOn (r₁ m) (Ioc 0 t) := fun m _ t _ ↦
    integrableOn_Ioc_of_continuousOn_Ici (hr₁_cont m) t
  have := isProbabilityMeasure_unitPoissonLaw
  let Q : Measure (J₁ → Measure (ℝ × ℝ)) := Measure.pi fun _ ↦ unitPoissonLaw
  let M : J₁ → ℝ → (J₁ → Measure (ℝ × ℝ)) → ℕ :=
    fun m t ω' ↦ unitPoissonTimeChange (r₁ m.1) t (ω' m)
  have hM : ∀ m : J₁, IsNonhomogeneousPoissonProcess Q (M m) (r₁ m.1) :=
    fun m ↦ isNonhomogeneousPoissonProcess_comp_eval (fun j ↦ hr₁_nn j.1 j.2)
      (fun j ↦ hr₁_int j.1 j.2) m
  have hindM : iIndepFun (fun (m : J₁) ω' (t : ℝ≥0) ↦ M m t ω') Q :=
    (iIndepFun_pi (μ := fun _ : J₁ ↦ unitPoissonLaw) fun _ ↦ aemeasurable_id).comp
      (fun m ω' (t : ℝ≥0) ↦ unitPoissonTimeChange (r₁ m.1) t ω') fun m ↦
        measurable_pi_iff.mpr fun t ↦ (isNonhomogeneousPoissonProcess_unitPoissonTimeChange
          (hr₁_nn m.1 m.2) (hr₁_int m.1 m.2)).measurable_eval t.2
  let S₁ : ℝ → (J₁ → Measure (ℝ × ℝ)) → ℤ :=
    fun t ω' ↦ n₁ + ∑ m : J₁, (m.1 : ℤ) * (M m t ω' : ℤ)
  have hS₁ : IsGeneralizedSkellamProcess Q S₁ n₁ J₁ r₁ :=
    isGeneralizedSkellamProcess_of_iIndepFun_poisson n₁ hr₁_nn hM hindM
  rcases (isGeneralizedSkellamProcess_iff _ _ _ _ _).mp hS₁ with ⟨_, hmS₁, _, _, hpgfS₁⟩
  let π₁ : (ℤ × ℤ) →+ ℤ := { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine (isGeneralizedSkellamProcess_iff _ _ _ _ _).mpr
    ⟨hproc.1, fun t ht ↦ (hproc.2.1 ht).1, hproc.2.2.1.mono fun _ h ↦ h.1,
      fun m g hg ↦ (hproc.2.2.2.1.map' (f := π₁) Measurable.of_discrete m g hg).congr fun _ ↦
        Eventually.of_forall fun _ ↦ rfl, fun {s t} hs hst {u} hu ↦ ?_⟩
  have hid : IdentDistrib (fun ω ↦ X₁ t ω - X₁ s ω) (fun ω' ↦ S₁ t ω' - S₁ s ω') P Q := by
    refine identDistrib_of_complexLaurentPGF_sphere_eq
      ((hproc.2.1 (hs.trans hst)).1.sub (hproc.2.1 hs).1).aemeasurable
      ((hmS₁ (hs.trans hst)).sub (hmS₁ hs)).aemeasurable fun z hz ↦ ?_
    have hL : complexLaurentPGF (fun ω ↦ X₁ t ω - X₁ s ω) P z =
        mvComplexLaurentPGF (fun ω ↦ ![X₁ t ω - X₁ s ω, X₂ t ω - X₂ s ω]) P ![z, 1] := by
      rw [complexLaurentPGF_apply, mvComplexLaurentPGF_apply]; simp [Fin.prod_univ_two]
    have hR : complexLaurentPGF (fun ω' ↦ S₁ t ω' - S₁ s ω') Q z =
        Complex.exp (-∑ m ∈ J₁, (cumulativeRate (r₁ m) s t : ℂ) * (1 - z ^ m)) := by
      have hdiff : (fun ω' ↦ S₁ t ω' - S₁ s ω') =
          fun ω' ↦ ∑ m : J₁, (m.1 : ℤ) * ((M m t ω' : ℤ) - (M m s ω' : ℤ)) := by
        ext ω'; simp [S₁, mul_sub, Finset.sum_sub_distrib]
      rw [hdiff, complexLaurentPGF_sum_poisson (fun m : J₁ ↦ (m.1 : ℤ))
        (fun m ↦ hr₁_nn m.1 m.2) hM hindM hs hst hz]
      congr 2; exact Finset.sum_coe_sort J₁ (fun m ↦ (cumulativeRate (r₁ m) s t : ℂ) * (1 - z ^ m))
    rw [hL, hR, hproc.mvComplexLaurentPGF_sub h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
      hs hst hz norm_one]
    congr 2
    have hI₂ : (∑ k ∈ I₂, (cumulativeRate (fun r ↦ delta₁ r * lam₂ k r) s t : ℂ) *
        (1 - (1 : ℂ) ^ k)) = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
    have hprod : (∑ h ∈ I₁, ∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) s t : ℂ) *
          (1 - z ^ h * (1 : ℂ) ^ k)) =
        ∑ h ∈ I₁, (∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) s t : ℂ)) *
          (1 - z ^ h) :=
      Finset.sum_congr rfl fun h _ ↦ by simp [Finset.sum_mul]
    have hsum_A : ∀ h ∈ I₁,
        cumulativeRate (fun r ↦ lam₁ h r * delta₂ r) s t +
          ∑ k ∈ I₂, cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) s t =
        cumulativeRate (fun r ↦ lam₁ h r * (delta₂ r + ∑ k ∈ I₂, lam₂ k r)) s t := fun h hh ↦ by
      have hint_d : IntegrableOn (fun r ↦ lam₁ h r * delta₂ r) (Ioc s t) :=
        (integrableOn_Ioc_of_continuousOn_Ici ((hcl₁ h hh).mul hcd₂) t).mono_set
          (Ioc_subset_Ioc_left hs)
      have hint_k : ∀ k ∈ I₂, IntegrableOn (fun r ↦ lam₁ h r * lam₂ k r) (Ioc s t) := fun k hk ↦
        (integrableOn_Ioc_of_continuousOn_Ici ((hcl₁ h hh).mul (hcl₂ k hk)) t).mono_set
          (Ioc_subset_Ioc_left hs)
      have hint_sum : IntegrableOn (fun r ↦ ∑ k ∈ I₂, lam₁ h r * lam₂ k r) (Ioc s t) :=
        (integrableOn_Ioc_of_continuousOn_Ici
          (continuousOn_finsetSum I₂ fun k hk ↦ (hcl₁ h hh).mul (hcl₂ k hk)) t).mono_set
          (Ioc_subset_Ioc_left hs)
      simp_rw [cumulativeRate_def]
      rw [← integral_finsetSum I₂ hint_k, ← integral_add hint_d hint_sum]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by
        simp only [mul_add, Finset.mul_sum]
    rw [hI₂, add_zero, hprod]; simp only [one_zpow, mul_one]
    have hL_simpl :
        (∑ h ∈ I₁, (cumulativeRate (fun r ↦ lam₁ h r * delta₂ r) s t : ℂ) * (1 - z ^ h) +
          ∑ h ∈ I₁, (∑ k ∈ I₂, (cumulativeRate (fun r ↦ lam₁ h r * lam₂ k r) s t : ℂ)) *
            (1 - z ^ h) +
          ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) s t : ℂ) * (1 - z ^ (-(h : ℤ))) +
          ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) s t : ℂ) * (1 - z ^ (k : ℤ))) =
        (∑ h ∈ I₁, (cumulativeRate (fun r ↦ lam₁ h r * (delta₂ r + ∑ k ∈ I₂, lam₂ k r)) s t : ℂ) *
            (1 - z ^ h) +
          ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) s t : ℂ) * (1 - z ^ (-(h : ℤ))) +
          ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) s t : ℂ) * (1 - z ^ (k : ℤ))) := by
      congr 2; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, hsum_A h hh]
    rw [hL_simpl]
    let a : ℤ → ℝ → ℝ := fun m r ↦
      if m ∈ I₁ then lam₁ m r * (delta₂ r + ∑ k ∈ I₂, lam₂ k r) else 0
    let b : ℤ → ℝ → ℝ := fun m r ↦ if m < 0 ∧ m.natAbs ∈ N₁ then eta₁₂ m.natAbs r else 0
    let c : ℤ → ℝ → ℝ := fun m r ↦ if 0 < m ∧ m.natAbs ∈ N₂ then eta₂₁ m.natAbs r else 0
    have hcr : ∀ m : ℤ, cumulativeRate (r₁ m) s t = cumulativeRate (a m) s t +
        cumulativeRate (b m) s t + cumulativeRate (c m) s t := fun m ↦ by
      have ha_int : IntegrableOn (a m) (Ioc s t) := by
        by_cases hm : m ∈ I₁ <;> simp only [a, hm, ↓reduceIte] <;>
          [exact (integrableOn_Ioc_of_continuousOn_Ici ((hcl₁ m hm).mul (hcd₂.add
            (continuousOn_finsetSum I₂ fun k hk ↦ hcl₂ k hk))) t).mono_set
            (Ioc_subset_Ioc_left hs); exact integrableOn_zero]
      have hb_int : IntegrableOn (b m) (Ioc s t) := by
        by_cases hm : m < 0 ∧ m.natAbs ∈ N₁ <;> simp only [b, hm, ↓reduceIte] <;>
          [exact (integrableOn_Ioc_of_continuousOn_Ici (hce₁₂ _ hm.2) t).mono_set
            (Ioc_subset_Ioc_left hs); exact integrableOn_zero]
      have hc_int : IntegrableOn (c m) (Ioc s t) := by
        by_cases hm : 0 < m ∧ m.natAbs ∈ N₂ <;> simp only [c, hm, ↓reduceIte] <;>
          [exact (integrableOn_Ioc_of_continuousOn_Ici (hce₂₁ _ hm.2) t).mono_set
            (Ioc_subset_Ioc_left hs); exact integrableOn_zero]
      have hab_int : IntegrableOn (fun r ↦ a m r + b m r) (Ioc s t) := ha_int.add hb_int
      simp_rw [cumulativeRate_def]
      rw [← integral_add ha_int hb_int, ← integral_add hab_int hc_int]; rfl
    simp_rw [hcr, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ m ∈ J₁, (cumulativeRate (a m) s t : ℂ) * (1 - z ^ m)) =
        ∑ h ∈ I₁, (cumulativeRate (fun r ↦ lam₁ h r * (delta₂ r + ∑ k ∈ I₂, lam₂ k r)) s t : ℂ) *
          (1 - z ^ h) := by
      have hsub : I₁ ⊆ J₁ := Finset.subset_union_left.trans Finset.subset_union_left
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun m hm ↦ by simp [a, hm, cumulativeRate_def]
      · exact fun m _ hm ↦ by simp [a, hm, cumulativeRate_def]
    have h2 : (∑ m ∈ J₁, (cumulativeRate (b m) s t : ℂ) * (1 - z ^ m)) =
        ∑ h ∈ N₁, (cumulativeRate (eta₁₂ h) s t : ℂ) * (1 - z ^ (-(h : ℤ))) := by
      have hsub : N₁.image (fun h : ℕ ↦ -(h : ℤ)) ⊆ J₁ :=
        Finset.subset_union_right.trans Finset.subset_union_left
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
        exact Finset.sum_congr rfl fun h hh ↦ by
          simp [b, Nat.pos_of_ne_zero fun e ↦ h0N₁ (e ▸ hh), hh, cumulativeRate_def]
      · intro m _ hm
        have hnot : ¬ (m < 0 ∧ m.natAbs ∈ N₁) := fun hbad ↦ hm (Finset.mem_image.mpr
          ⟨m.natAbs, hbad.2, neg_eq_iff_eq_neg.mpr (Int.ofNat_natAbs_of_nonpos hbad.1.le)⟩)
        simp [b, hnot, cumulativeRate_def]
    have h3 : (∑ m ∈ J₁, (cumulativeRate (c m) s t : ℂ) * (1 - z ^ m)) =
        ∑ k ∈ N₂, (cumulativeRate (eta₂₁ k) s t : ℂ) * (1 - z ^ (k : ℤ)) := by
      have hsub : N₂.image (fun k : ℕ ↦ (k : ℤ)) ⊆ J₁ := Finset.subset_union_right
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
        exact Finset.sum_congr rfl fun k hk ↦ by
          simp [c, Nat.pos_of_ne_zero fun e ↦ h0N₂ (e ▸ hk), hk, cumulativeRate_def]
      · intro m _ hm
        have hnot : ¬ (0 < m ∧ m.natAbs ∈ N₂) := fun hbad ↦ hm (Finset.mem_image.mpr
          ⟨m.natAbs, hbad.2, Int.ofNat_natAbs_of_nonneg hbad.1.le⟩)
        simp [c, hnot, cumulativeRate_def]
    rw [h1, h2, h3]
  have hS := hpgfS₁ hs hst hu
  refine ⟨(hid.symm.comp (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))).integrable_iff.mp hS.1,
    ?_⟩
  rw [laurentPGF_apply]
  change (∫ ω, ((fun k : ℤ ↦ u ^ k) ∘ fun ω ↦ X₁ t ω - X₁ s ω) ω ∂P) = _
  rw [(hid.comp (Measurable.of_discrete (f := fun k : ℤ ↦ u ^ k))).integral_eq]; exact hS.2

omit hd₂ in
/-- Second component `X₂` of `(2.19)` is a non-homogeneous generalized Skellam process. -/
theorem IsBidimGeneralizedSkellamProcess.marginal_snd :
    IsGeneralizedSkellamProcess P X₂ n₂ (bidimMarginalJumpSet₂ I₂ N₁ N₂)
      (bidimMarginalRate₂ I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ eta₁₂ eta₂₁) :=
  hproc.swap.marginal_fst h0I₂ h0I₁ h0N₂ h0N₁ hcl₂ hcl₁ hcd₂ hcd₁ hce₂₁ hce₁₂
    hl₂ hl₁ hd₁ he₂₁ he₁₂

section JointPoissonLaws

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N₁I : I₁ → ℝ → Ω' → ℕ} {N₂I : I₂ → ℝ → Ω' → ℕ} {NI : I₁ → I₂ → ℝ → Ω' → ℕ}
  {N₁N : N₁ → ℝ → Ω' → ℕ} {N₂N : N₂ → ℝ → Ω' → ℕ}
  (hN₁I : ∀ h : I₁, IsNonhomogeneousPoissonProcess Q (N₁I h) (fun r ↦ lam₁ h.1 r * delta₂ r))
  (hN₂I : ∀ k : I₂, IsNonhomogeneousPoissonProcess Q (N₂I k) (fun r ↦ delta₁ r * lam₂ k.1 r))
  (hNI : ∀ h : I₁, ∀ k : I₂,
    IsNonhomogeneousPoissonProcess Q (NI h k) (fun r ↦ lam₁ h.1 r * lam₂ k.1 r))
  (hN₁N : ∀ h : N₁, IsNonhomogeneousPoissonProcess Q (N₁N h) (eta₁₂ h.1))
  (hN₂N : ∀ k : N₂, IsNonhomogeneousPoissonProcess Q (N₂N k) (eta₂₁ k.1))
  (hind : iIndepFun (fun c ω' (t : ℝ≥0) ↦ bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω') Q)

include hN₁I hN₂I hNI hN₁N hN₂N hind

omit [MeasurableSpace Ω] hproc in
private lemma bidim_witness_proc :
    IsBidimGeneralizedSkellamProcess Q
      (fun t ω' ↦ bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂
        (N₁I · t ω') (NI · · t ω') (N₁N · t ω') (N₂N · t ω'))
      (fun t ω' ↦ bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂
        (N₂I · t ω') (NI · · t ω') (N₁N · t ω') (N₂N · t ω'))
      n₁ n₂ I₁ I₂ N₁ N₂ lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ := by
  have hM : ∀ c : BidimIdx I₁ I₂ N₁ N₂,
      IsNonhomogeneousPoissonProcess Q (bidimPoissonFamily N₁I N₂I NI N₁N N₂N c)
        (bidimRate (I₁ := I₁) (I₂ := I₂) (N₁ := N₁) (N₂ := N₂)
          lam₁ lam₂ delta₁ delta₂ eta₁₂ eta₂₁ c) := fun
    | .inl h => hN₁I h | .inr (.inl k) => hN₂I k | .inr (.inr (.inl hk)) => hNI hk.1 hk.2
    | .inr (.inr (.inr (.inl h))) => hN₁N h | .inr (.inr (.inr (.inr k))) => hN₂N k
  have h := isBidimGeneralizedSkellamProcess_of_iIndepFun_poisson n₁ n₂ I₁ I₂ N₁ N₂
    h0I₁ h0I₂ h0N₁ h0N₂ hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁ hM hind
  have heq1 : (fun t ω' ↦ n₁ + ∑ c, (bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω' : ℤ) *
      (bidimStep I₁ I₂ N₁ N₂ c).1) = fun t ω' ↦ bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂
      (N₁I · t ω') (NI · · t ω') (N₁N · t ω') (N₂N · t ω') := funext fun t ↦ funext fun ω' ↦
    (congrArg Prod.fst (bidimSum_kappa_eq n₁ n₂ N₁I N₂I NI N₁N N₂N t ω')).symm
  have heq2 : (fun t ω' ↦ n₂ + ∑ c, (bidimPoissonFamily N₁I N₂I NI N₁N N₂N c t ω' : ℤ) *
      (bidimStep I₁ I₂ N₁ N₂ c).2) = fun t ω' ↦ bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂
      (N₂I · t ω') (NI · · t ω') (N₁N · t ω') (N₂N · t ω') := funext fun t ↦ funext fun ω' ↦
    (congrArg Prod.snd (bidimSum_kappa_eq n₁ n₂ N₁I N₂I NI N₁N N₂N t ω')).symm
  rwa [heq1, heq2] at h

/-- Increment equality in law for Theorem 2.2 (`(2.20)`–`(2.22)`). -/
theorem IsBidimGeneralizedSkellamProcess.identDistrib_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IdentDistrib (fun ω ↦ (X₁ t ω - X₁ s ω, X₂ t ω - X₂ s ω))
      (fun ω' ↦
        (bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · t ω') (NI · · t ω')
            (N₁N · t ω') (N₂N · t ω') -
          bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · s ω') (NI · · s ω')
            (N₁N · s ω') (N₂N · s ω'),
          bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · t ω') (NI · · t ω')
            (N₁N · t ω') (N₂N · t ω') -
          bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · s ω') (NI · · s ω')
            (N₁N · s ω') (N₂N · s ω'))) P Q := by
  have := hproc.1
  have hY := bidim_witness_proc h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hN₁I hN₂I hNI hN₁N hN₂N hind (n₁ := n₁) (n₂ := n₂)
  have hid : IdentDistrib (fun ω ↦ ![X₁ t ω - X₁ s ω, X₂ t ω - X₂ s ω])
      (fun ω' ↦ ![bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · t ω') (NI · · t ω')
          (N₁N · t ω') (N₂N · t ω') -
        bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · s ω') (NI · · s ω')
          (N₁N · s ω') (N₂N · s ω'),
        bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · t ω') (NI · · t ω')
          (N₁N · t ω') (N₂N · t ω') -
        bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · s ω') (NI · · s ω')
          (N₁N · s ω') (N₂N · s ω')]) P Q := by
    refine identDistrib_of_mvComplexLaurentPGF_sphere_eq
      (measurable_pi_iff.mpr fun i ↦ Fin.cases ((hproc.2.1 (hs.trans hst)).1.sub (hproc.2.1 hs).1)
        (Fin.cases ((hproc.2.1 (hs.trans hst)).2.sub (hproc.2.1 hs).2) finZeroElim) i).aemeasurable
      (measurable_pi_iff.mpr fun i ↦ Fin.cases ((hY.2.1 (hs.trans hst)).1.sub (hY.2.1 hs).1)
        (Fin.cases ((hY.2.1 (hs.trans hst)).2.sub (hY.2.1 hs).2) finZeroElim) i).aemeasurable
      fun z hz ↦ ?_
    rw [show z = ![z 0, z 1] from by ext i; fin_cases i <;> rfl]
    rw [hproc.mvComplexLaurentPGF_sub h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
        hs hst (hz 0) (hz 1),
      hY.mvComplexLaurentPGF_sub h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
        hs hst (hz 0) (hz 1)]
  exact hid.comp (Measurable.of_discrete (f := fun v : Fin 2 → ℤ ↦ (v 0, v 1)))

/-- Finite-dimensional equality in law (`T : Finset ℝ≥0`) for Theorem 2.2 (`(2.20)`–`(2.22)`). -/
theorem IsBidimGeneralizedSkellamProcess.identDistrib_finset (T : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : T) ↦ (X₁ (t : ℝ) ω, X₂ (t : ℝ) ω))
      (fun ω' (t : T) ↦
        (bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · (t : ℝ) ω') (NI · · (t : ℝ) ω')
            (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω'),
          bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · (t : ℝ) ω') (NI · · (t : ℝ) ω')
            (N₁N · (t : ℝ) ω') (N₂N · (t : ℝ) ω'))) P Q := by
  have hY := bidim_witness_proc h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hN₁I hN₂I hNI hN₁N hN₂N hind (n₁ := n₁) (n₂ := n₂)
  exact identDistrib_finset_of_hasIndepIncrements_init (x₀ := (n₁, n₂)) hproc.2.2.2.1 hY.2.2.2.1
    (fun t ht ↦ (hproc.2.1 ht).1.prodMk (hproc.2.1 ht).2)
    (fun t ht ↦ (hY.2.1 ht).1.prodMk (hY.2.1 ht).2)
    (hproc.2.2.1.mono fun _ ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
    (hY.2.2.1.mono fun _ ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
    (fun s t hs hst ↦ hproc.identDistrib_sub h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
      hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hN₁I hN₂I hNI hN₁N hN₂N hind hs hst) T

/-- Tuple-indexed finite-dimensional equality in law (`Fin m → ℝ≥0`) for Theorem 2.2. -/
theorem IsBidimGeneralizedSkellamProcess.identDistrib_fin {m : ℕ} (t : Fin m → ℝ≥0) :
    IdentDistrib (fun ω (i : Fin m) ↦ (X₁ (t i : ℝ) ω, X₂ (t i : ℝ) ω))
      (fun ω' (i : Fin m) ↦
        (bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · (t i : ℝ) ω') (NI · · (t i : ℝ) ω')
            (N₁N · (t i : ℝ) ω') (N₂N · (t i : ℝ) ω'),
          bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · (t i : ℝ) ω') (NI · · (t i : ℝ) ω')
            (N₁N · (t i : ℝ) ω') (N₂N · (t i : ℝ) ω'))) P Q :=
  (hproc.identDistrib_finset h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hN₁I hN₂I hNI hN₁N hN₂N hind (Finset.univ.image t)).comp
    (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- Single-time joint equality in law at `t ≥ 0` for Theorem 2.2 (`(2.20)`–`(2.22)`). -/
theorem IsBidimGeneralizedSkellamProcess.identDistrib_eval {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ (X₁ t ω, X₂ t ω))
      (fun ω' ↦
        (bidimGeneralizedSkellamSum₁ n₁ I₁ I₂ N₁ N₂ (N₁I · t ω') (NI · · t ω')
            (N₁N · t ω') (N₂N · t ω'),
          bidimGeneralizedSkellamSum₂ n₂ I₁ I₂ N₁ N₂ (N₂I · t ω') (NI · · t ω')
            (N₁N · t ω') (N₂N · t ω'))) P Q := by
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  convert (hproc.identDistrib_finset h0I₁ h0I₂ h0N₁ h0N₂ hcl₁ hcl₂ hcd₁ hcd₂ hce₁₂ hce₂₁
    hl₁ hl₂ hd₁ hd₂ he₁₂ he₂₁ hN₁I hN₂I hNI hN₁N hN₂N hind ({t₀} : Finset ℝ≥0)).comp
    (measurable_pi_apply (⟨t₀, Finset.mem_singleton_self t₀⟩ : ({t₀} : Finset ℝ≥0))) <;> rfl

end JointPoissonLaws

end BidimTheorems

end Papers.arxiv_2510_12531
