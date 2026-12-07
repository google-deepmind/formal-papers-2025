module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan De Gregorio, David Sánchez, Raúl
   Toral, "Information-theoretic analysis of temporal dependence in discrete stochastic
   processes: Application to precipitation predictability", arXiv:2510.11276 (v2),
   https://arxiv.org/abs/2510.11276, DOI: https://doi.org/10.1063/5.0307092. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11276.BinaryMarkov
public import Papers.arxiv_2510_11276.Defs
public import Papers.arxiv_2510_11276.PredictabilityGain

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Periodic-Stride Transition Chains

Formalization of the general periodic-stride analysis in Appendix B (`\label{sec:AppB}`, Eqs.
(B1)–(B11), Proposition 5 `\label{prop:general}`) of Juan De Gregorio, David Sánchez, and Raúl
Toral, *"Information-theoretic analysis of temporal dependence in discrete stochastic processes:
Application to precipitation predictability"* (`arXiv:2510.11276v2`), formalized under standard Lean
axioms, together with sharp repairs for Proposition 5.

## Main declarations

- `blockProb_stationary_balance`: stationary $m$-block balance equations (Eq. (B1)).
- `strideEquiv`, `HasPeriodicTransitionStride`, `HasResidueClassFactorization`,
  `IsStationaryBlockLaw`, `productBlockPMF`, `isStationaryBlockLaw_product_of_reduced`,
  `unique_isStationaryBlockLaw_of_pos`, `predictabilityGain_eq_zero_of_residueClassFactorization`,
  `predictabilityGain_eq_zero_of_unique_periodicStride`,
  `predictabilityGain_eq_zero_of_pos_periodicStride`: periodic-stride transition condition
  (Eq. (B2)), residue-class product factorization (Eq. (B5)), uniqueness under positive
  transition kernels, and sharp repairs of Proposition 5 (`\label{prop:general}`).
- `isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw`,
  `blockProb_orderMarkovProcess_succ_eq`, `condTransProb_orderMarkovProcess_eq`: stationary block
  law criterion and exact `(m + 1)`-block / conditional transition formulas for
  `orderMarkovProcess`.

## Source correspondence

Corresponds to Appendix B (`\label{sec:AppB}`, Eqs. (B1)–(B11), Proposition 5) of
`main_v1.tex` (`arXiv:2510.11276v2`). Concrete Fig. 7 benchmarks
and the Proposition 5 counterexample live in `PeriodicBenchmarks.lean`. See
`README.md#formalization-notes` for the repaired Proposition 5 hypotheses.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_11276

section PeriodicStrideChains

/-- Coordinate bijection `Fin τ × Fin q ≃ Fin m` sending `(k, j) ↦ k + j * τ` when `q * τ = m`. -/
def strideEquiv {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m) :
    (Fin τ × Fin q) ≃ Fin m where
  toFun p := ⟨p.1.1 + p.2.1 * τ, by
    have hp1 := p.1.2; have hp2 := p.2.2
    calc p.1.1 + p.2.1 * τ < τ + p.2.1 * τ := Nat.add_lt_add_right hp1 _
      _ = (p.2.1 + 1) * τ := by ring
      _ ≤ q * τ := Nat.mul_le_mul_right τ hp2
      _ = m := hqm⟩
  invFun i := (⟨i.1 % τ, Nat.mod_lt i.1 hτ⟩, ⟨i.1 / τ, by
    have hi : i.1 < q * τ := hqm ▸ i.2
    exact (Nat.div_lt_iff_lt_mul hτ).2 (by simpa [mul_comm] using hi)⟩)
  left_inv p := by
    ext
    · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    · dsimp; rw [Nat.add_mul_div_right _ _ hτ, Nat.div_eq_of_lt p.1.2, zero_add]
  right_inv i := by
    ext; dsimp; exact Nat.mod_add_div' i.1 τ

/-- Stationary $m$-block balance identity: for a strictly stationary process on a finite alphabet
and `1 ≤ m`, each `m`-block probability equals the sum over predecessor `m`-blocks shifting into
it. -/
theorem blockProb_stationary_balance {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [DecidableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m : ℕ} (hm : 1 ≤ m) (v : Fin m → α) :
    blockProb μ X m v = ∑ u : Fin m → α,
      if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
      then blockProb μ X (m + 1)
        (Fin.snoc u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) : Fin (m + 1) → α)
      else 0 := by
  rw [← sum_blockProb_cons hX v]
  let P : (Fin m → α) → Prop :=
    fun u ↦ ∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩
  let g : α → Fin m → α := fun x i ↦ (Fin.cons x v : Fin (m + 1) → α) i.castSucc
  have hg_snoc : ∀ x : α,
      (Fin.snoc (g x) (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) : Fin (m + 1) → α) =
        Fin.cons x v := by
    intro x; ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Fin.snoc_last]
      have hlast : Fin.last m = (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).succ := by
        ext; dsimp; omega
      rw [hlast, Fin.cons_succ]
    · rw [Fin.snoc_castSucc]
  have hg_P : ∀ x : α, P (g x) := fun x i ↦ by
    have hi : (⟨i.1 + 1, by omega⟩ : Fin m).castSucc = (⟨i.1, by omega⟩ : Fin m).succ :=
      Fin.ext rfl
    dsimp only [g]; rw [hi, Fin.cons_succ]
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ by
    simpa [g] using congrFun h ⟨0, hm⟩
  have hmem : ∀ u : Fin m → α, u ∈ (Finset.univ : Finset α).image g ↔ P u := by
    intro u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ hg_P x, fun hu ↦ ⟨u ⟨0, hm⟩, funext fun i ↦ ?_⟩⟩
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext hi
      subst hi0; rfl
    · have his : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
      dsimp only [g]; rw [his, Fin.cons_succ, hu ⟨i.1 - 1, by omega⟩]
      exact congrArg u (Fin.ext (by dsimp; omega))
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Fin m → α)).filter P =
      (Finset.univ : Finset α).image g := by
    ext u; simp [hmem u]
  rw [hfilt, Finset.sum_image (fun x₁ _ x₂ _ h ↦ hg_inj h)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hg_snoc x]

/-- Periodic-stride transition condition: `m`th-order conditional transition probabilities depend
only on the `m / τ` coordinates at multiples of `τ`. -/
def HasPeriodicTransitionStride {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : ℕ → Ω → α) (m τ : ℕ) : Prop :=
  ∃ (hτ : 1 ≤ τ) (q : ℕ) (hqm : q * τ = m),
    ∀ (u v : Fin m → α) (y : α),
      0 < blockProb μ X m u → 0 < blockProb μ X m v →
        (∀ j : Fin q, u (strideEquiv hτ hqm (⟨0, hτ⟩, j)) =
          v (strideEquiv hτ hqm (⟨0, hτ⟩, j))) →
        condTransProb μ X m u y = condTransProb μ X m v y

/-- Definitional expansion of `HasPeriodicTransitionStride`. -/
lemma hasPeriodicTransitionStride_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : ℕ → Ω → α) (m τ : ℕ) :
    HasPeriodicTransitionStride μ X m τ =
      (∃ (hτ : 1 ≤ τ) (q : ℕ) (hqm : q * τ = m),
        ∀ (u v : Fin m → α) (y : α),
          0 < blockProb μ X m u → 0 < blockProb μ X m v →
            (∀ j : Fin q, u (strideEquiv hτ hqm (⟨0, hτ⟩, j)) =
              v (strideEquiv hτ hqm (⟨0, hτ⟩, j))) →
            condTransProb μ X m u y = condTransProb μ X m v y) := rfl

/-- Residue-class product factorization of `m`-block probabilities across residue classes modulo
`τ`. -/
def HasResidueClassFactorization {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : ℕ → Ω → α) (m τ : ℕ) : Prop :=
  ∃ (hτ : 1 ≤ τ) (q : ℕ) (hqm : q * τ = m) (f : (Fin q → α) → ℝ),
    ∀ w : Fin m → α, blockProb μ X m w =
      ∏ k : Fin τ, f (fun j : Fin q ↦ w (strideEquiv hτ hqm (k, j)))

/-- Definitional expansion of `HasResidueClassFactorization`. -/
lemma hasResidueClassFactorization_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : ℕ → Ω → α) (m τ : ℕ) :
    HasResidueClassFactorization μ X m τ =
      (∃ (hτ : 1 ≤ τ) (q : ℕ) (hqm : q * τ = m) (f : (Fin q → α) → ℝ),
        ∀ w : Fin m → α, blockProb μ X m w =
          ∏ k : Fin τ, f (fun j : Fin q ↦ w (strideEquiv hτ hqm (k, j)))) := rfl

/-- Stationary `m`-block distribution predicate for an `m`th-order transition kernel `Q`. -/
def IsStationaryBlockLaw {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) : Prop :=
  ∀ v : Fin m → α, (π v).toReal = ∑ u : Fin m → α,
    (π u).toReal * (if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
      then (Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).toReal else 0)

/-- Definitional expansion of `IsStationaryBlockLaw`. -/
lemma isStationaryBlockLaw_def {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α)) :
    IsStationaryBlockLaw hm Q π =
      (∀ v : Fin m → α, (π v).toReal = ∑ u : Fin m → α,
        (π u).toReal * (if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
          then (Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).toReal else 0)) := rfl

private def finSuccEquiv (α : Type*) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, fun i ↦ w i.succ)
  left_inv _ := Prod.ext rfl rfl
  right_inv w := funext fun i ↦ by
    induction i using Fin.cases with
    | zero => rfl
    | succ _ => rfl

private def tupleStrideEquiv {α : Type*} {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m) :
    (Fin τ → Fin q → α) ≃ (Fin m → α) where
  toFun g i := g ((strideEquiv hτ hqm).symm i).1 ((strideEquiv hτ hqm).symm i).2
  invFun w k j := w (strideEquiv hτ hqm (k, j))
  left_inv g := by
    ext k j
    exact congrArg (fun p : Fin τ × Fin q ↦ g p.1 p.2) ((strideEquiv hτ hqm).left_inv (k, j))
  right_inv w := by
    ext i
    exact congrArg w ((strideEquiv hτ hqm).right_inv i)

private lemma tupleStrideEquiv_apply_stride {α : Type*} {τ q m : ℕ} (hτ : 1 ≤ τ)
    (hqm : q * τ = m) (g : Fin τ → Fin q → α) (k : Fin τ) (j : Fin q) :
    tupleStrideEquiv hτ hqm g (strideEquiv hτ hqm (k, j)) = g k j :=
  congrArg (fun p : Fin τ × Fin q ↦ g p.1 p.2) ((strideEquiv hτ hqm).left_inv (k, j))

private def strideLen (τ r : ℕ) (k : Fin τ) : ℕ :=
  if k.1 < r % τ then r / τ + 1 else r / τ

private lemma strideLen_le {τ q m r : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m) (hrm : r ≤ m)
    (k : Fin τ) : strideLen τ r k ≤ q := by
  have hdiv : r % τ + r / τ * τ = r := Nat.mod_add_div' r τ
  dsimp only [strideLen]
  split_ifs with hk
  · have hlt : r / τ * τ < q * τ := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  · have hle : r / τ * τ ≤ q * τ := by omega
    exact Nat.le_of_mul_le_mul_right hle hτ

private lemma fin_heq_of_eq {m n : ℕ} (hmn : m = n) {a : Fin m} {b : Fin n}
    (hab : a.1 = b.1) : a ≍ b := by
  subst hmn; exact heq_of_eq (Fin.ext hab)

private def prefixStrideEquiv {τ : ℕ} (hτ : 1 ≤ τ) (r : ℕ) :
    ((k : Fin τ) × Fin (strideLen τ r k)) ≃ Fin r where
  toFun p := ⟨p.1.1 + p.2.1 * τ, by
    have hp1 := p.1.2; have hp2 := p.2.2
    have hdiv : r % τ + r / τ * τ = r := Nat.mod_add_div' r τ
    dsimp only [strideLen] at hp2
    split_ifs at hp2 with hk
    · have h2 : p.2.1 ≤ r / τ := Nat.lt_succ_iff.mp hp2
      have h3 : p.2.1 * τ ≤ r / τ * τ := Nat.mul_le_mul_right τ h2
      omega
    · have h2 : p.2.1 + 1 ≤ r / τ := hp2
      have h3 : (p.2.1 + 1) * τ ≤ (r / τ) * τ := Nat.mul_le_mul_right τ h2
      have h4 : p.2.1 * τ + τ = (p.2.1 + 1) * τ := by ring
      omega⟩
  invFun i := ⟨⟨i.1 % τ, Nat.mod_lt i.1 hτ⟩, ⟨i.1 / τ, by
    have hi := i.2
    have hdiv_i : i.1 % τ + i.1 / τ * τ = i.1 := Nat.mod_add_div' i.1 τ
    have hdiv_r : r % τ + r / τ * τ = r := Nat.mod_add_div' r τ
    dsimp only [strideLen]
    split_ifs with hk
    · by_contra! hge
      have h1 : (r / τ + 1) * τ ≤ (i.1 / τ) * τ := Nat.mul_le_mul_right τ hge
      have h2 : (r / τ + 1) * τ = r / τ * τ + τ := by ring
      have hmod : r % τ < τ := Nat.mod_lt r hτ
      omega
    · by_contra! hge
      have h1 : (r / τ) * τ ≤ (i.1 / τ) * τ := Nat.mul_le_mul_right τ hge
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨k, j⟩
    have hk_val : (k.1 + j.1 * τ) % τ = k.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
    have hk_eq : (⟨(k.1 + j.1 * τ) % τ, Nat.mod_lt _ hτ⟩ : Fin τ) = k := Fin.ext hk_val
    refine Sigma.ext hk_eq (fin_heq_of_eq (congrArg (strideLen τ r) hk_eq) ?_)
    dsimp; rw [Nat.add_mul_div_right _ _ hτ, Nat.div_eq_of_lt k.2, zero_add]
  right_inv i := by
    ext; dsimp; exact Nat.mod_add_div' i.1 τ

private def prefixPiStrideEquiv (α : Type*) {τ : ℕ} (hτ : 1 ≤ τ) (r : ℕ) :
    (∀ k : Fin τ, Fin (strideLen τ r k) → α) ≃ (Fin r → α) where
  toFun g i := g ((prefixStrideEquiv hτ r).symm i).1 ((prefixStrideEquiv hτ r).symm i).2
  invFun z k j := z (prefixStrideEquiv hτ r ⟨k, j⟩)
  left_inv g := by
    ext k j
    exact congrArg (fun p : (k' : Fin τ) × Fin (strideLen τ r k') ↦ g p.1 p.2)
      ((prefixStrideEquiv hτ r).left_inv ⟨k, j⟩)
  right_inv z := by
    ext i
    exact congrArg z ((prefixStrideEquiv hτ r).right_inv i)

private lemma prefixPiStrideEquiv_apply_stride {α : Type*} {τ : ℕ} (hτ : 1 ≤ τ) (r : ℕ)
    (g : ∀ k : Fin τ, Fin (strideLen τ r k) → α) (k : Fin τ) (j : Fin (strideLen τ r k)) :
    prefixPiStrideEquiv α hτ r g (prefixStrideEquiv hτ r ⟨k, j⟩) = g k j :=
  congrArg (fun p : (k' : Fin τ) × Fin (strideLen τ r k') ↦ g p.1 p.2)
    ((prefixStrideEquiv hτ r).left_inv ⟨k, j⟩)

private lemma blockProb_eq_sum_prefix {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [DecidableEq α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) {r m : ℕ} (hrm : r ≤ m) (z : Fin r → α) :
    blockProb μ X r z = ∑ w : Fin m → α,
      if (∀ i : Fin r, w ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ = z i)
      then blockProb μ X m w else 0 := by
  induction m, hrm using Nat.le_induction with
  | base =>
    have heq : ∀ w : Fin r → α, (∀ i : Fin r, w ⟨i.1, i.2⟩ = z i) ↔ w = z :=
      fun w ↦ ⟨fun h ↦ funext h, fun h i ↦ h ▸ rfl⟩
    simp_rw [heq]; rw [Fintype.sum_ite_eq']
  | succ m hm ih =>
    rw [ih, ← (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α)).sum_comp,
      Fintype.sum_prod_type (f := fun q : α × (Fin m → α) ↦
        if (∀ i : Fin r, Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α) q
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ_of_le hm)⟩ = z i)
        then blockProb μ X (m + 1) (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α) q) else 0),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcond : ∀ y : α,
        (∀ i : Fin r,
          (Fin.snoc w y : Fin (m + 1) → α) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ_of_le hm)⟩ = z i) ↔
          (∀ i : Fin r, w ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = z i) := by
      intro y
      refine forall_congr' fun i ↦ ?_
      have hi : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ_of_le hm)⟩ : Fin (m + 1)) =
          (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin m).castSucc := rfl
      rw [hi, Fin.snoc_castSucc]
    simp_rw [Fin.snocEquiv_apply, hcond]
    by_cases hw : ∀ i : Fin r, w ⟨i.1, lt_of_lt_of_le i.2 hm⟩ = z i
    · rw [ite_eq_left hw]
      simp only [ite_eq_left hw]
      exact (sum_blockProb_snoc hX w).symm
    · simp [hw]

private lemma normalize_factor_nonneg_and_sum {τ : ℕ} (hτ : 1 ≤ τ) {H : Type*} [Fintype H]
    (f : H → ℝ) (hnonneg : ∀ g : Fin τ → H, 0 ≤ ∏ k : Fin τ, f (g k))
    (hsum1 : ∑ g : Fin τ → H, ∏ k : Fin τ, f (g k) = 1) :
    ∃ f' : H → ℝ, (∀ h, 0 ≤ f' h) ∧ (∑ h, f' h = 1) ∧
      (∀ g : Fin τ → H, ∏ k : Fin τ, f' (g k) = ∏ k : Fin τ, f (g k)) := by
  have hpow : (∑ h : H, f h) ^ τ = 1 := by
    rw [← Finset.card_fin τ, ← Finset.prod_const,
      Fintype.prod_sum (fun (_ : Fin τ) (h : H) ↦ f h)]
    exact hsum1
  have hS_ne : ∑ h : H, f h ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  let c : ℝ := (∑ h : H, f h)⁻¹
  let f' : H → ℝ := fun h ↦ c * f h
  have hc_pow : c ^ τ = 1 := by
    change ((∑ h : H, f h)⁻¹) ^ τ = 1
    rw [inv_pow, hpow, inv_one]
  have hf'_sum : ∑ h : H, f' h = 1 := by
    simp only [f', ← Finset.mul_sum]; exact inv_mul_cancel₀ hS_ne
  have hf'_prod : ∀ g : Fin τ → H, ∏ k : Fin τ, f' (g k) = ∏ k : Fin τ, f (g k) := by
    intro g
    simp only [f', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hc_pow, one_mul]
  have hf'_nn : ∀ h : H, 0 ≤ f' h := by
    intro h₁
    by_contra! hlt
    have hex : ∃ h₂ : H, 0 < f' h₂ := by
      by_contra! hle
      have hsum_le : ∑ h : H, f' h ≤ 0 := Finset.sum_nonpos fun h _ ↦ hle h
      linarith
    obtain ⟨h₂, hh₂⟩ := hex
    let g : Fin τ → H := fun k ↦ if k.1 = 0 then h₁ else h₂
    have hprod_nonneg : 0 ≤ ∏ k : Fin τ, f' (g k) := (hf'_prod g).symm ▸ hnonneg g
    obtain ⟨τ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ ≠ 0)
    rw [Fin.prod_univ_succ] at hprod_nonneg
    have h0_eq : g 0 = h₁ := rfl
    have hrest_pos : 0 < ∏ k : Fin τ', f' (g k.succ) :=
      Finset.prod_pos fun k _ ↦ by
        have hk : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
        simpa [g, hk] using hh₂
    rw [h0_eq] at hprod_nonneg
    have hneg : f' h₁ * ∏ k : Fin τ', f' (g k.succ) < 0 :=
      mul_neg_of_neg_of_pos hlt hrest_pos
    linarith
  exact ⟨f', hf'_nn, hf'_sum, hf'_prod⟩

private def marginalFactor {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℕ} (f : (Fin q → α) → ℝ) (L : ℕ) (v : Fin L → α) : ℝ :=
  if hLq : L ≤ q then
    ∑ h : Fin q → α, if (∀ j : Fin L, h ⟨j.1, lt_of_lt_of_le j.2 hLq⟩ = v j) then f h else 0
  else 0

private lemma marginalFactor_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℕ} {f : (Fin q → α) → ℝ} (hf : ∀ h, 0 ≤ f h) (L : ℕ) (v : Fin L → α) :
    0 ≤ marginalFactor f L v := by
  dsimp only [marginalFactor]
  split_ifs with hLq
  · exact Finset.sum_nonneg fun h _ ↦ by split_ifs <;> [exact hf h; exact le_rfl]
  · exact le_rfl

private lemma sum_marginalFactor {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℕ} {f : (Fin q → α) → ℝ} (hf_sum : ∑ h, f h = 1) {L : ℕ} (hLq : L ≤ q) :
    ∑ v : Fin L → α, marginalFactor f L v = 1 := by
  simp only [marginalFactor, dite_eq_left hLq]
  rw [Finset.sum_comm]
  have huniq : ∀ h : Fin q → α,
      (∑ v : Fin L → α,
        if (∀ j : Fin L, h ⟨j.1, lt_of_lt_of_le j.2 hLq⟩ = v j) then f h else 0) = f h := by
    intro h
    let v₀ : Fin L → α := fun j ↦ h ⟨j.1, lt_of_lt_of_le j.2 hLq⟩
    have heq : ∀ v : Fin L → α,
        (∀ j : Fin L, h ⟨j.1, lt_of_lt_of_le j.2 hLq⟩ = v j) ↔ v₀ = v :=
      fun v ↦ ⟨fun hv ↦ funext hv, fun hv j ↦ hv ▸ rfl⟩
    simp_rw [heq]
    exact Fintype.sum_ite_eq v₀ (fun _ ↦ f h)
  simp_rw [huniq, hf_sum]

private lemma shannon_sum_prod {τ : ℕ} {β : Fin τ → Type*} [∀ k, Fintype (β k)]
    (p : ∀ k : Fin τ, β k → ℝ) (hp_nn : ∀ k x, 0 ≤ p k x)
    (hp_sum : ∀ k, ∑ x : β k, p k x = 1) :
    (-∑ g : ∀ k : Fin τ, β k, (∏ k : Fin τ, p k (g k)) * Real.log (∏ k : Fin τ, p k (g k))) =
      ∑ k : Fin τ, (-∑ x : β k, p k x * Real.log (p k x)) := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    let e : (β 0 × (∀ k : Fin τ, β k.succ)) ≃ (∀ k : Fin (τ + 1), β k) :=
      { toFun := fun q k ↦ Fin.cases q.1 q.2 k
        invFun := fun g ↦ (g 0, fun k ↦ g k.succ)
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun g ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    let Q : (∀ k : Fin τ, β k.succ) → ℝ := fun g' ↦ ∏ k : Fin τ, p k.succ (g' k)
    have hQ_sum : ∑ g' : ∀ k : Fin τ, β k.succ, Q g' = 1 := by
      dsimp only [Q]
      rw [← Fintype.prod_sum (fun (k : Fin τ) (x : β k.succ) ↦ p k.succ x)]
      exact Finset.prod_eq_one fun k _ ↦ hp_sum k.succ
    have hprod_eq : ∀ x (g' : ∀ k : Fin τ, β k.succ),
        (∏ k : Fin (τ + 1), p k (e (x, g') k)) = p 0 x * Q g' := fun x g' ↦ by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hprod_eq]
    have hterm : ∀ x (g' : ∀ k : Fin τ, β k.succ),
        (p 0 x * Q g') * Real.log (p 0 x * Q g') =
          (p 0 x * Real.log (p 0 x)) * Q g' + p 0 x * (Q g' * Real.log (Q g')) := by
      intro x g'
      by_cases hx : p 0 x = 0
      · simp [hx]
      · by_cases hg : Q g' = 0
        · simp [hg]
        · rw [Real.log_mul hx hg]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ x : β 0, ∑ g' : ∀ k : Fin τ, β k.succ, (p 0 x * Real.log (p 0 x)) * Q g') =
        ∑ x : β 0, p 0 x * Real.log (p 0 x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hQ_sum, mul_one]
    have hs2 : (∑ x : β 0, ∑ g' : ∀ k : Fin τ, β k.succ, p 0 x * (Q g' * Real.log (Q g'))) =
        ∑ g' : ∀ k : Fin τ, β k.succ, Q g' * Real.log (Q g') := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g' _ ↦ by rw [← Finset.sum_mul, hp_sum 0, one_mul]
    rw [hs1, hs2, neg_add, Fin.sum_univ_succ]
    congr 1
    exact ih (fun k ↦ p k.succ) (fun k x ↦ hp_nn k.succ x) (fun k ↦ hp_sum k.succ)

private lemma blockProb_eq_prod_marginalFactor {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [DecidableEq α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) {τ q m r : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m)
    (hrm : r ≤ m) (f : (Fin q → α) → ℝ)
    (hfac : ∀ w : Fin m → α,
      blockProb μ X m w = ∏ k : Fin τ, f (fun j : Fin q ↦ w (strideEquiv hτ hqm (k, j))))
    (g : ∀ k : Fin τ, Fin (strideLen τ r k) → α) :
    blockProb μ X r (prefixPiStrideEquiv α hτ r g) =
      ∏ k : Fin τ, marginalFactor f (strideLen τ r k) (g k) := by
  rw [blockProb_eq_sum_prefix hX hrm, ← (tupleStrideEquiv hτ hqm).sum_comp]
  have hmatch : ∀ h : Fin τ → Fin q → α,
      (∀ i : Fin r,
        tupleStrideEquiv hτ hqm h ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ = prefixPiStrideEquiv α hτ r g i) ↔
        ∀ k : Fin τ, ∀ j : Fin (strideLen τ r k),
          h k ⟨j.1, lt_of_lt_of_le j.2 (strideLen_le hτ hqm hrm k)⟩ = g k j := by
    intro h
    refine ⟨fun hi k j ↦ ?_, fun hkj i ↦ ?_⟩
    · have hij := hi (prefixStrideEquiv hτ r ⟨k, j⟩)
      have hidx : (⟨(prefixStrideEquiv hτ r ⟨k, j⟩).1,
          lt_of_lt_of_le (prefixStrideEquiv hτ r ⟨k, j⟩).2 hrm⟩ : Fin m) =
          strideEquiv hτ hqm (k, ⟨j.1, lt_of_lt_of_le j.2 (strideLen_le hτ hqm hrm k)⟩) := rfl
      rw [hidx, tupleStrideEquiv_apply_stride, prefixPiStrideEquiv_apply_stride] at hij
      exact hij
    · obtain ⟨⟨k, j⟩, rfl⟩ := (prefixStrideEquiv hτ r).surjective i
      have hidx : (⟨(prefixStrideEquiv hτ r ⟨k, j⟩).1,
          lt_of_lt_of_le (prefixStrideEquiv hτ r ⟨k, j⟩).2 hrm⟩ : Fin m) =
          strideEquiv hτ hqm (k, ⟨j.1, lt_of_lt_of_le j.2 (strideLen_le hτ hqm hrm k)⟩) := rfl
      rw [hidx, tupleStrideEquiv_apply_stride, hkj k j, prefixPiStrideEquiv_apply_stride]
  have hsummand : ∀ h : Fin τ → Fin q → α,
      (if (∀ i : Fin r,
          tupleStrideEquiv hτ hqm h ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ = prefixPiStrideEquiv α hτ r g i)
        then blockProb μ X m (tupleStrideEquiv hτ hqm h) else 0) =
        ∏ k : Fin τ,
          if (∀ j : Fin (strideLen τ r k),
            h k ⟨j.1, lt_of_lt_of_le j.2 (strideLen_le hτ hqm hrm k)⟩ = g k j)
          then f (h k) else 0 := by
    intro h
    by_cases hp : ∀ k : Fin τ, ∀ j : Fin (strideLen τ r k),
        h k ⟨j.1, lt_of_lt_of_le j.2 (strideLen_le hτ hqm hrm k)⟩ = g k j
    · have hp' : ∀ i : Fin r,
          tupleStrideEquiv hτ hqm h ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ =
            prefixPiStrideEquiv α hτ r g i := (hmatch h).2 hp
      rw [ite_eq_left hp', hfac (tupleStrideEquiv hτ hqm h)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk_arg : (fun j : Fin q ↦ tupleStrideEquiv hτ hqm h (strideEquiv hτ hqm (k, j))) =
          h k := funext fun j ↦ tupleStrideEquiv_apply_stride hτ hqm h k j
      rw [hk_arg, ite_eq_left (hp k)]
    · have hp' : ¬ ∀ i : Fin r,
          tupleStrideEquiv hτ hqm h ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ =
            prefixPiStrideEquiv α hτ r g i := fun h0 ↦ hp ((hmatch h).1 h0)
      rw [ite_eq_right hp']
      push Not at hp; obtain ⟨k₀, hk₀⟩ := hp
      have hnk : ¬ ∀ j : Fin (strideLen τ r k₀),
          h k₀ ⟨j.1, lt_of_lt_of_le j.2 (strideLen_le hτ hqm hrm k₀)⟩ = g k₀ j :=
        fun h0 ↦ hk₀.choose_spec (h0 hk₀.choose)
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hnk)).symm
  simp_rw [hsummand]
  rw [← Fintype.prod_sum (fun (k : Fin τ) (hk : Fin q → α) ↦
    if (∀ j : Fin (strideLen τ r k),
      hk ⟨j.1, lt_of_lt_of_le j.2 (strideLen_le hτ hqm hrm k)⟩ = g k j)
    then f hk else 0)]
  exact Finset.prod_congr rfl fun k _ ↦ by
    simp only [marginalFactor, dite_eq_left (strideLen_le hτ hqm hrm k)]

/-- Periodic-stride zero predictability gain from residue-class factorization: for a strictly
stationary process on a finite alphabet with Markov memory `m` whose `m`-block distribution factors
across residue classes modulo `τ`, `predictabilityGain μ X u` vanishes for every `u : ℕ` not of
the form `k * τ - 1` with `1 ≤ k ≤ m / τ` (equivalently `¬ (u < m ∧ τ ∣ u + 1)`). -/
theorem predictabilityGain_eq_zero_of_residueClassFactorization
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → α} (hX : IsStationaryProcess X μ) {m τ : ℕ}
    (hm : HasMarkovMemory μ X m) (hfac : HasResidueClassFactorization μ X m τ)
    (u : ℕ) (hu : ¬ (u < m ∧ τ ∣ u + 1)) :
    predictabilityGain μ X u = 0 := by
  classical
  by_cases hmu : m ≤ u
  · exact (hasMarkovMemory_iff_forall_predictabilityGain_eq_zero hX m).1 hm u hmu
  · have hum : u < m := Nat.lt_of_not_ge hmu
    have hdvd : ¬ (τ ∣ u + 1) := fun h ↦ hu ⟨hum, h⟩
    rcases hfac with ⟨hτ, q, hqm, f₀, hf₀⟩
    have hτ2 : 2 ≤ τ := by
      by_contra! hlt
      have hτ1 : τ = 1 := by omega
      subst hτ1; exact hdvd (one_dvd _)
    have hq1 : 1 ≤ q := by
      by_contra! hlt
      have hq0 : q = 0 := by omega
      subst hq0; simp at hqm; omega
    have hprod_eq : ∀ g : Fin τ → (Fin q → α),
        blockProb μ X m (tupleStrideEquiv hτ hqm g) = ∏ k : Fin τ, f₀ (g k) := fun g ↦ by
      rw [hf₀]
      exact Finset.prod_congr rfl fun k _ ↦ congrArg f₀ (funext fun j ↦
        tupleStrideEquiv_apply_stride hτ hqm g k j)
    have hf_nonneg : ∀ g : Fin τ → (Fin q → α), 0 ≤ ∏ k : Fin τ, f₀ (g k) := fun g ↦
      hprod_eq g ▸ blockProb_nonneg μ X m (tupleStrideEquiv hτ hqm g)
    have hf_sum1 : ∑ g : Fin τ → (Fin q → α), ∏ k : Fin τ, f₀ (g k) = 1 := by
      have hsum := sum_blockProb_eq_one hX.aemeasurable m
      rw [← (tupleStrideEquiv hτ hqm).sum_comp] at hsum
      simpa [hprod_eq] using hsum
    obtain ⟨f, hf_nn, hf_sum, hf_prod⟩ := normalize_factor_nonneg_and_sum hτ f₀ hf_nonneg hf_sum1
    have hf_fac : ∀ w : Fin m → α,
        blockProb μ X m w =
          ∏ k : Fin τ, f (fun j : Fin q ↦ w (strideEquiv hτ hqm (k, j))) := fun w ↦ by
      rw [hf₀ w]; exact (hf_prod ((tupleStrideEquiv hτ hqm).symm w)).symm
    let E : ℕ → ℝ :=
      fun L ↦ -∑ v : Fin L → α, marginalFactor f L v * Real.log (marginalFactor f L v)
    have hH : ∀ r : ℕ, r ≤ m → blockEntropy μ X r = ∑ k : Fin τ, E (strideLen τ r k) := by
      intro r hrm
      rw [blockEntropy_eq_sum, ← (prefixPiStrideEquiv α hτ r).sum_comp]
      simp_rw [blockProb_eq_prod_marginalFactor hX.aemeasurable hτ hqm hrm f hf_fac]
      exact shannon_sum_prod
        (fun k v ↦ marginalFactor f (strideLen τ r k) v)
        (fun k v ↦ marginalFactor_nonneg hf_nn (strideLen τ r k) v)
        (fun k ↦ sum_marginalFactor hf_sum (strideLen_le hτ hqm hrm k))
    let s : ℕ := u / τ
    let c : ℕ := u % τ
    have huc : s * τ + c = u := by rw [mul_comm]; exact Nat.div_add_mod u τ
    have hc_lt : c < τ := Nat.mod_lt u hτ
    have hc2_le : c + 2 ≤ τ := by
      by_contra! hgt
      have hc_eq : c + 1 = τ := by omega
      exact hdvd ⟨s + 1, by
        calc u + 1 = s * τ + c + 1 := by rw [huc]
          _ = s * τ + (c + 1) := by ring
          _ = s * τ + τ := by rw [hc_eq]
          _ = τ * (s + 1) := by ring⟩
    have hs_lt : s < q := by
      by_contra! hge
      have h1 : q * τ ≤ s * τ := Nat.mul_le_mul_right τ hge
      omega
    have hmul_le : (s + 1) * τ ≤ m := hqm ▸ Nat.mul_le_mul_right τ hs_lt
    have hst_add : s * τ + τ = (s + 1) * τ := by ring
    have hu2_le : u + 2 ≤ m := by omega
    have hlen_lt : ∀ d : ℕ, d < τ → ∀ k : Fin τ,
        strideLen τ (s * τ + d) k = if k.1 < d then s + 1 else s := fun d hd k ↦ by
      have hdiv : (s * τ + d) / τ = s := by
        rw [mul_comm s τ, Nat.mul_add_div hτ, Nat.div_eq_of_lt hd, add_zero]
      have hmod : (s * τ + d) % τ = d := by
        rw [mul_comm s τ, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      simp only [strideLen, hdiv, hmod]
    have hlen0 : ∀ k : Fin τ, strideLen τ u k = if k.1 < c then s + 1 else s :=
      huc ▸ hlen_lt c hc_lt
    have hlen1 : ∀ k : Fin τ, strideLen τ (u + 1) k = if k.1 < c + 1 then s + 1 else s := by
      rw [show u + 1 = s * τ + (c + 1) by omega]
      exact hlen_lt (c + 1) (by omega)
    have hlen2 : ∀ k : Fin τ, strideLen τ (u + 2) k = if k.1 < c + 2 then s + 1 else s := by
      intro k
      by_cases hc2_eq : c + 2 = τ
      · have hu2 : u + 2 = (s + 1) * τ := by
          calc u + 2 = s * τ + (c + 2) := by omega
            _ = s * τ + τ := by rw [hc2_eq]
            _ = (s + 1) * τ := by ring
        have hk_lt : k.1 < c + 2 := by omega
        simp only [strideLen, hu2, Nat.mul_div_left _ hτ, Nat.mul_mod_left,
          Nat.not_lt_zero, ↓reduceIte, hk_lt]
      · rw [show u + 2 = s * τ + (c + 2) by omega]
        exact hlen_lt (c + 2) (by omega) k
    rw [predictabilityGain_def, hH (u + 2) hu2_le, hH (u + 1) (by omega), hH u hum.le]
    simp_rw [hlen0, hlen1, hlen2, apply_ite E]
    let kc : Fin τ := ⟨c, hc_lt⟩
    let kc1 : Fin τ := ⟨c + 1, by omega⟩
    have hkc_ne : kc ≠ kc1 := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [kc, kc1] at hval; omega
    let term : Fin τ → ℝ := fun k ↦
      (if k.1 < c + 2 then E (s + 1) else E s) -
        2 * (if k.1 < c + 1 then E (s + 1) else E s) +
        (if k.1 < c then E (s + 1) else E s)
    have hcomb : (∑ k : Fin τ, if k.1 < c + 2 then E (s + 1) else E s) -
        2 * (∑ k : Fin τ, if k.1 < c + 1 then E (s + 1) else E s) +
        (∑ k : Fin τ, if k.1 < c then E (s + 1) else E s) = ∑ k : Fin τ, term k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hcomb, neg_eq_zero]
    have hterm_other : ∀ k : Fin τ, k ≠ kc → k ≠ kc1 → term k = 0 := by
      intro k hk0 hk1
      have hv0 : k.1 ≠ c := fun h ↦ hk0 (Fin.ext h)
      have hv1 : k.1 ≠ c + 1 := fun h ↦ hk1 (Fin.ext h)
      dsimp only [term]
      rcases lt_or_gt_of_ne hv0 with hlt | hgt
      · have h1 : k.1 < c + 1 := by omega
        have h2 : k.1 < c + 2 := by omega
        simp [hlt, h1, h2]; ring
      · have h0 : ¬ (k.1 < c) := by omega
        have h1 : ¬ (k.1 < c + 1) := by omega
        have h2 : ¬ (k.1 < c + 2) := by omega
        simp [h0, h1, h2]; ring
    have hkc_val : term kc = -(E (s + 1) - E s) := by
      dsimp only [term, kc]; simp [Nat.lt_succ_self c, show c < c + 2 by omega]; ring
    have hkc1_val : term kc1 = E (s + 1) - E s := by
      dsimp only [term, kc1]
      simp [show ¬ (c + 1 < c) by omega, Nat.lt_succ_self (c + 1)]; ring
    have hsum_pair : ∑ k : Fin τ, term k = term kc + term kc1 := by
      rw [(Finset.add_sum_erase Finset.univ term (Finset.mem_univ kc)).symm]
      congr 1
      have hmem1 : kc1 ∈ Finset.univ.erase kc :=
        Finset.mem_erase.2 ⟨hkc_ne.symm, Finset.mem_univ kc1⟩
      rw [(Finset.add_sum_erase (Finset.univ.erase kc) term hmem1).symm,
        Finset.sum_eq_zero, add_zero]
      intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      exact hterm_other k hk.2.1 hk.1
    rw [hsum_pair, hkc_val, hkc1_val]; ring

/-- Residue-class product distribution on `Fin m → α` built from a reduced `(m / τ)`-block
probability mass function `π_red`. -/
def productBlockPMF {α : Type*} [Fintype α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m) (π_red : PMF (Fin q → α)) :
    PMF (Fin m → α) :=
  PMF.ofFintype (fun w ↦ ∏ k : Fin τ, π_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (k, j))))
    (by
      rw [← (tupleStrideEquiv hτ hqm).sum_comp]
      have hsimp : ∀ g : Fin τ → Fin q → α,
          (∏ k : Fin τ,
            π_red (fun j : Fin q ↦ tupleStrideEquiv hτ hqm g (strideEquiv hτ hqm (k, j)))) =
            ∏ k : Fin τ, π_red (g k) :=
        fun g ↦ Finset.prod_congr rfl fun k _ ↦ by
          congr 1; ext j; exact tupleStrideEquiv_apply_stride hτ hqm g k j
      simp_rw [hsimp, ← Fintype.prod_sum (fun (_ : Fin τ) (h : Fin q → α) ↦ π_red h)]
      exact Finset.prod_eq_one fun k _ ↦ by simpa using π_red.tsum_coe)

/-- Pointwise evaluation of `productBlockPMF`. -/
@[simp]
lemma productBlockPMF_apply {α : Type*} [Fintype α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m) (π_red : PMF (Fin q → α)) (w : Fin m → α) :
    productBlockPMF hτ hqm π_red w =
      ∏ k : Fin τ, π_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (k, j))) := rfl

/-- The residue-class product distribution `productBlockPMF hτ hqm π_red` solves the full
`m`-block stationary equation whenever the reduced `(m / τ)`-order factor `π_red` satisfies
`IsStationaryBlockLaw hq Q_red π_red`. -/
theorem isStationaryBlockLaw_product_of_reduced {α : Type*} [Fintype α] [DecidableEq α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    (hπ_red : IsStationaryBlockLaw hq Q_red π_red) :
    IsStationaryBlockLaw hm
      (fun w ↦ Q_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j))))
      (productBlockPMF hτ hqm π_red) := by
  obtain ⟨τ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ ≠ 0)
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  intro v
  have hpi_toReal : ∀ w : Fin m → α,
      (productBlockPMF hτ hqm π_red w).toReal =
        ∏ k : Fin (τ' + 1), (π_red (fun j : Fin (q' + 1) ↦ w (strideEquiv hτ hqm (k, j)))).toReal :=
    fun w ↦ by simp [productBlockPMF, ENNReal.toReal_prod]
  have hm_eq : m = q' * (τ' + 1) + (τ' + 1) := by
    calc m = (q' + 1) * (τ' + 1) := hqm.symm
      _ = q' * (τ' + 1) + (τ' + 1) := by ring
  rw [hpi_toReal v, ← (tupleStrideEquiv hτ hqm).sum_comp]
  let vs : Fin (τ' + 1) → Fin (q' + 1) → α := (tupleStrideEquiv hτ hqm).symm v
  have hshift_iff : ∀ g : Fin (τ' + 1) → Fin (q' + 1) → α,
      (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = tupleStrideEquiv hτ hqm g ⟨i.1 + 1, by omega⟩) ↔
        (∀ k : Fin τ', g k.succ = vs k.castSucc) ∧
          (∀ j : Fin q', vs (Fin.last τ') j.castSucc = g 0 j.succ) := by
    intro g
    refine ⟨fun hi ↦ ⟨fun k ↦ funext fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hk, hj⟩ i ↦ ?_⟩
    · have hk1 : k.1 + 1 < τ' + 1 := k.succ.2
      have hj_le : j.1 ≤ q' := Nat.lt_succ_iff.mp j.2
      have hmul : j.1 * (τ' + 1) ≤ q' * (τ' + 1) := Nat.mul_le_mul_right (τ' + 1) hj_le
      have hstep := hi ⟨k.1 + j.1 * (τ' + 1), by omega⟩
      have hl : (⟨k.1 + j.1 * (τ' + 1), by omega⟩ : Fin m) =
          strideEquiv hτ hqm (k.castSucc, j) := rfl
      have hr : (⟨k.1 + j.1 * (τ' + 1) + 1, by omega⟩ : Fin m) =
          strideEquiv hτ hqm (k.succ, j) := by
        ext; dsimp [strideEquiv]; ring
      rw [hl, hr, tupleStrideEquiv_apply_stride] at hstep
      exact hstep.symm
    · have hj_le : j.1 + 1 ≤ q' := j.2
      have hmul : (j.1 + 1) * (τ' + 1) ≤ q' * (τ' + 1) := Nat.mul_le_mul_right (τ' + 1) hj_le
      have hstep1 : τ' + j.1 * (τ' + 1) + 1 = (j.1 + 1) * (τ' + 1) := by ring
      have hstep := hi ⟨τ' + j.1 * (τ' + 1), by omega⟩
      have hl : (⟨τ' + j.1 * (τ' + 1), by omega⟩ : Fin m) =
          strideEquiv hτ hqm (Fin.last τ', j.castSucc) := rfl
      have hr : (⟨τ' + j.1 * (τ' + 1) + 1, by omega⟩ : Fin m) =
          strideEquiv hτ hqm (0, j.succ) := by
        ext; dsimp [strideEquiv]; ring
      rw [hl, hr, tupleStrideEquiv_apply_stride] at hstep
      exact hstep
    · have hi1 : i.1 + 1 < m := by omega
      let p := (strideEquiv hτ hqm).symm ⟨i.1 + 1, hi1⟩
      have hp_eq : (⟨i.1 + 1, hi1⟩ : Fin m) = strideEquiv hτ hqm p :=
        ((strideEquiv hτ hqm).right_inv ⟨i.1 + 1, hi1⟩).symm
      have hp_val : p.1.1 + p.2.1 * (τ' + 1) = i.1 + 1 := congrArg Fin.val hp_eq.symm
      by_cases hp0 : p.1.1 = 0
      · have hp2_pos : 1 ≤ p.2.1 := by
          by_contra! hle
          have h0 : p.2.1 = 0 := by omega
          rw [hp0, h0] at hp_val; simp at hp_val
        have hp2_mul : p.2.1 * (τ' + 1) = (p.2.1 - 1) * (τ' + 1) + (τ' + 1) := by
          calc p.2.1 * (τ' + 1) = ((p.2.1 - 1) + 1) * (τ' + 1) := by rw [Nat.sub_add_cancel hp2_pos]
            _ = (p.2.1 - 1) * (τ' + 1) + (τ' + 1) := by ring
        let j : Fin q' := ⟨p.2.1 - 1, by have := p.2.2; omega⟩
        have hl : (⟨i.1, by omega⟩ : Fin m) = strideEquiv hτ hqm (Fin.last τ', j.castSucc) := by
          ext; dsimp [strideEquiv, j]; omega
        have hp_mk : p = (0, j.succ) :=
          Prod.ext (Fin.ext hp0) (Fin.ext (by dsimp [j]; omega))
        rw [hl, hp_eq, hp_mk, tupleStrideEquiv_apply_stride]
        exact hj j
      · let k : Fin τ' := ⟨p.1.1 - 1, by have := p.1.2; omega⟩
        have hl : (⟨i.1, by omega⟩ : Fin m) = strideEquiv hτ hqm (k.castSucc, p.2) := by
          ext; dsimp [strideEquiv, k]; omega
        have hp_mk : p = (k.succ, p.2) :=
          Prod.ext (Fin.ext (by dsimp [k]; omega)) rfl
        rw [hl, hp_eq, hp_mk, tupleStrideEquiv_apply_stride]
        exact (congrFun (hk k) p.2).symm
  rw [← (finSuccEquiv (Fin (q' + 1) → α) τ').sum_comp, Fintype.sum_prod_type]
  have hsum_align :
      (∑ x : Fin (q' + 1) → α, ∑ y : Fin τ' → Fin (q' + 1) → α,
        (productBlockPMF hτ hqm π_red
          (tupleStrideEquiv hτ hqm (finSuccEquiv (Fin (q' + 1) → α) τ' (x, y)))).toReal *
          (if (∀ i : Fin (m - 1),
              v ⟨i.1, by omega⟩ =
                tupleStrideEquiv hτ hqm (finSuccEquiv (Fin (q' + 1) → α) τ' (x, y))
                  ⟨i.1 + 1, by omega⟩)
            then (Q_red (fun j : Fin (q' + 1) ↦
              tupleStrideEquiv hτ hqm (finSuccEquiv (Fin (q' + 1) → α) τ' (x, y))
                (strideEquiv hτ hqm (⟨0, hτ⟩, j)))
              (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).toReal
            else 0)) =
      ∑ g₀ : Fin (q' + 1) → α, ∑ gr : Fin τ' → Fin (q' + 1) → α,
        (productBlockPMF hτ hqm π_red (tupleStrideEquiv hτ hqm (Fin.cons g₀ gr))).toReal *
          (if (∀ i : Fin (m - 1),
              v ⟨i.1, by omega⟩ = tupleStrideEquiv hτ hqm (Fin.cons g₀ gr) ⟨i.1 + 1, by omega⟩)
            then (Q_red (fun j : Fin (q' + 1) ↦
              tupleStrideEquiv hτ hqm (Fin.cons g₀ gr) (strideEquiv hτ hqm (⟨0, hτ⟩, j)))
              (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).toReal
            else 0) :=
    Finset.sum_congr rfl fun g₀ _ ↦ Finset.sum_congr rfl fun gr _ ↦ by
      dsimp only [finSuccEquiv, Equiv.coe_fn_mk]
      congr 1
  rw [hsum_align]
  have hlast_eq : v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = vs (Fin.last τ') (Fin.last q') := by
    have hidx : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) =
        strideEquiv hτ hqm (Fin.last τ', Fin.last q') := by
      ext; dsimp [strideEquiv]; omega
    rw [hidx]; rfl
  have hsummand : ∀ (g₀ : Fin (q' + 1) → α) (gr : Fin τ' → Fin (q' + 1) → α),
      (productBlockPMF hτ hqm π_red (tupleStrideEquiv hτ hqm (Fin.cons g₀ gr))).toReal *
        (if (∀ i : Fin (m - 1),
            v ⟨i.1, by omega⟩ = tupleStrideEquiv hτ hqm (Fin.cons g₀ gr) ⟨i.1 + 1, by omega⟩)
          then (Q_red (fun j : Fin (q' + 1) ↦
            tupleStrideEquiv hτ hqm (Fin.cons g₀ gr) (strideEquiv hτ hqm (⟨0, hτ⟩, j)))
            (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).toReal
          else 0) =
        (if gr = (fun k : Fin τ' ↦ vs k.castSucc) then
          ((π_red g₀).toReal *
            (if (∀ j : Fin q', vs (Fin.last τ') j.castSucc = g₀ j.succ)
              then (Q_red g₀ (vs (Fin.last τ') (Fin.last q'))).toReal else 0)) *
          ∏ k : Fin τ', (π_red (vs k.castSucc)).toReal
        else 0) := by
    intro g₀ gr
    have hpi_prod :
        (productBlockPMF hτ hqm π_red (tupleStrideEquiv hτ hqm (Fin.cons g₀ gr))).toReal =
          (π_red g₀).toReal * ∏ k : Fin τ', (π_red (gr k)).toReal := by
      rw [hpi_toReal]
      simp_rw [tupleStrideEquiv_apply_stride]
      rw [Fin.prod_univ_succ]; rfl
    have hQ_arg : (fun j : Fin (q' + 1) ↦
        tupleStrideEquiv hτ hqm (Fin.cons g₀ gr) (strideEquiv hτ hqm (⟨0, hτ⟩, j))) = g₀ := by
      ext j
      have h0 : (⟨0, hτ⟩ : Fin (τ' + 1)) = 0 := rfl
      rw [h0, tupleStrideEquiv_apply_stride]; rfl
    rw [hpi_prod, hQ_arg, hlast_eq]
    by_cases hcond : ∀ i : Fin (m - 1),
        v ⟨i.1, by omega⟩ = tupleStrideEquiv hτ hqm (Fin.cons g₀ gr) ⟨i.1 + 1, by omega⟩
    · rw [ite_eq_left hcond]
      obtain ⟨hgr_fun, hj⟩ := (hshift_iff (Fin.cons g₀ gr)).1 hcond
      have hgr : gr = fun k : Fin τ' ↦ vs k.castSucc := funext hgr_fun
      subst hgr
      have hj' : ∀ j : Fin q', vs (Fin.last τ') j.castSucc = g₀ j.succ := hj
      simp only [↓reduceIte]
      rw [ite_eq_left hj']
      ring
    · rw [ite_eq_right hcond, mul_zero]
      by_cases hgr : gr = fun k : Fin τ' ↦ vs k.castSucc
      · subst hgr
        simp only [↓reduceIte]
        have hnj : ¬ (∀ j : Fin q', vs (Fin.last τ') j.castSucc = g₀ j.succ) := fun hj ↦
          hcond ((hshift_iff (Fin.cons g₀ (fun k : Fin τ' ↦ vs k.castSucc))).2 ⟨fun _ ↦ rfl, hj⟩)
        rw [ite_eq_right hnj, mul_zero, zero_mul]
      · rw [ite_eq_right hgr]
  simp_rw [hsummand]
  have hcollapse :
      (∑ g₀ : Fin (q' + 1) → α, ∑ gr : Fin τ' → Fin (q' + 1) → α,
        if gr = (fun k : Fin τ' ↦ vs k.castSucc) then
          ((π_red g₀).toReal *
            (if (∀ j : Fin q', vs (Fin.last τ') j.castSucc = g₀ j.succ)
              then (Q_red g₀ (vs (Fin.last τ') (Fin.last q'))).toReal else 0)) *
          ∏ k : Fin τ', (π_red (vs k.castSucc)).toReal
        else 0) =
      (∑ g₀ : Fin (q' + 1) → α, (π_red g₀).toReal *
        (if (∀ j : Fin q', vs (Fin.last τ') j.castSucc = g₀ j.succ)
          then (Q_red g₀ (vs (Fin.last τ') (Fin.last q'))).toReal else 0)) *
        ∏ k : Fin τ', (π_red (vs k.castSucc)).toReal := by
    classical
    simp_rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul]
  rw [hcollapse]
  have hred_eq : (∑ g₀ : Fin (q' + 1) → α, (π_red g₀).toReal *
      (if (∀ j : Fin q', vs (Fin.last τ') j.castSucc = g₀ j.succ)
        then (Q_red g₀ (vs (Fin.last τ') (Fin.last q'))).toReal else 0)) =
      (π_red (vs (Fin.last τ'))).toReal := by
    rw [hπ_red (vs (Fin.last τ'))]
    refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
    congr 1
  rw [hred_eq, mul_comm]
  have hprod_vs :
      (∏ k : Fin (τ' + 1), (π_red fun j ↦ v ((strideEquiv hτ hqm) (k, j))).toReal) =
        ∏ k : Fin (τ' + 1), (π_red (vs k)).toReal := rfl
  rw [hprod_vs]
  exact Fin.prod_univ_castSucc fun k ↦ (π_red (vs k)).toReal

private def stepMatrix {α : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (u v : Fin m → α) : ℝ :=
  if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
  then (Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)).toReal else 0

private lemma stepMatrix_nonneg {α : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (u v : Fin m → α) : 0 ≤ stepMatrix hm Q u v := by
  dsimp only [stepMatrix]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma sum_stepMatrix {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (u : Fin m → α) :
    ∑ v : Fin m → α, stepMatrix hm Q u v = 1 := by
  have h1 : ∀ v : Fin m → α,
      stepMatrix hm Q u v =
        ∑ y : α, if shiftStep u y = v then (Q u y).toReal else 0 := by
    intro v
    dsimp only [stepMatrix]
    by_cases hinit : ∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩
    · rw [ite_eq_left hinit]
      let y₀ : α := v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have heq : ∀ y : α, shiftStep u y = v ↔ y₀ = y := fun y ↦ by
        rw [shiftStep_eq_iff hm u v y]
        exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hinit, hy.symm⟩⟩
      simp_rw [heq]
      exact (Fintype.sum_ite_eq y₀ (fun y ↦ (Q u y).toReal)).symm
    · rw [ite_eq_right hinit]
      symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
      exact ite_eq_right (fun h ↦ hinit ((shiftStep_eq_iff hm u v y).1 h).1)
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y : α, (∑ v : Fin m → α, if shiftStep u y = v then (Q u y).toReal else 0) =
      (Q u y).toReal := fun y ↦ Fintype.sum_ite_eq (shiftStep u y) (fun _ ↦ (Q u y).toReal)
  simp_rw [h2, ← ENNReal.toReal_sum fun y _ ↦ (Q u).apply_ne_top y]
  exact (ENNReal.toReal_eq_one_iff _).2 (by simpa using (Q u).tsum_coe)

private def stepMatrixPow {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) : ℕ → (Fin m → α) → (Fin m → α) → ℝ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ w : Fin m → α, stepMatrix hm Q u w * stepMatrixPow hm Q k w v

private lemma stepMatrixPow_nonneg {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (k : ℕ) (u v : Fin m → α) :
    0 ≤ stepMatrixPow hm Q k u v := by
  induction k generalizing u v with
  | zero => dsimp only [stepMatrixPow]; split_ifs <;> norm_num
  | succ k ih =>
    dsimp only [stepMatrixPow]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (stepMatrix_nonneg hm Q u w) (ih w v)

private lemma sum_stepMatrixPow {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (Q : (Fin m → α) → PMF α) (k : ℕ) (u : Fin m → α) :
    ∑ v : Fin m → α, stepMatrixPow hm Q k u v = 1 := by
  induction k generalizing u with
  | zero =>
    dsimp only [stepMatrixPow]
    rw [Finset.sum_eq_single u (fun v _ hv ↦ ite_eq_right hv.symm)
      (fun hu ↦ (hu (Finset.mem_univ u)).elim), ite_eq_left rfl]
  | succ k ih =>
    simp_rw [stepMatrixPow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one, sum_stepMatrix]

private lemma isStationaryBlockLaw_mul_stepMatrixPow {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α))
    (hπ : IsStationaryBlockLaw hm Q π) (k : ℕ) (v : Fin m → α) :
    (π v).toReal = ∑ u : Fin m → α, (π u).toReal * stepMatrixPow hm Q k u v := by
  induction k generalizing v with
  | zero =>
    dsimp only [stepMatrixPow]
    rw [Finset.sum_eq_single v
      (fun u _ hu ↦ by rw [ite_eq_right hu, mul_zero])
      (fun hv ↦ (hv (Finset.mem_univ v)).elim), ite_eq_left rfl, mul_one]
  | succ k ih =>
    rw [ih v]
    conv_lhs =>
      arg 2; ext w
      rw [hπ w, Finset.sum_mul]
    simp_rw [mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm

private lemma stepMatrixPow_pos_of_pos {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (Q : (Fin m → α) → PMF α) (hQ : ∀ u y, 0 < (Q u y).toReal)
    {k : ℕ} (hkm : k ≤ m) (u v : Fin m → α)
    (hreach : ∀ i : Fin (m - k), v ⟨i.1, by omega⟩ = u ⟨i.1 + k, by omega⟩) :
    0 < stepMatrixPow hm Q k u v := by
  induction k generalizing u v with
  | zero =>
    have huv : u = v := funext fun i ↦ (hreach ⟨i.1, by omega⟩).symm
    subst huv
    dsimp only [stepMatrixPow]
    rw [ite_eq_left rfl]
    exact zero_lt_one
  | succ k ih =>
    have hkm' : k ≤ m := by omega
    let y : α := v ⟨m - 1 - k, by omega⟩
    let w : Fin m → α := shiftStep u y
    have huw : 0 < stepMatrix hm Q u w := by
      dsimp only [stepMatrix, w]
      have hcond : ∀ i : Fin (m - 1),
          shiftStep u y ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩ := fun i ↦ by
        have hi2 := i.2
        exact shiftStep_apply_lt u y (i := ⟨i.1, by omega⟩) (by dsimp; omega)
      rw [ite_eq_left hcond, shiftStep_apply_last hm u y]
      exact hQ u y
    have hwv : 0 < stepMatrixPow hm Q k w v := by
      refine ih hkm' w v fun i ↦ ?_
      have hi2 := i.2
      by_cases hi : i.1 + 1 < m - k
      · dsimp only [w]
        rw [shiftStep_apply_lt u y (i := ⟨i.1 + k, by omega⟩) (by dsimp; omega)]
        exact hreach ⟨i.1, by omega⟩
      · have hik : (⟨i.1 + k, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
          ext; dsimp; omega
        dsimp only [w]
        rw [hik, shiftStep_apply_last hm u y]
        exact congrArg v (Fin.ext (by dsimp; omega))
    dsimp only [stepMatrixPow]
    exact lt_of_lt_of_le (mul_pos huw hwv)
      (Finset.single_le_sum
        (fun w' _ ↦ mul_nonneg (stepMatrix_nonneg hm Q u w') (stepMatrixPow_nonneg hm Q k w' v))
        (Finset.mem_univ w))

private lemma abs_sum_lt_of_pos_neg {ι : Type*} [Fintype ι] (f : ι → ℝ)
    {i₁ i₂ : ι} (h1 : 0 < f i₁) (h2 : f i₂ < 0) :
    |∑ i : ι, f i| < ∑ i : ι, |f i| := by
  classical
  have hne : i₁ ≠ i₂ := fun h ↦ by subst h; linarith
  have hs1 : ∑ i : ι, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
    have ha := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁)).symm
    have hb := (Finset.add_sum_erase (Finset.univ.erase i₁) f
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₂⟩)).symm
    rw [ha, hb]; ring
  have hs2 : ∑ i : ι, |f i| = |f i₁| + |f i₂| + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, |f i| := by
    have ha := (Finset.add_sum_erase Finset.univ (fun i ↦ |f i|) (Finset.mem_univ i₁)).symm
    have hb := (Finset.add_sum_erase (Finset.univ.erase i₁) (fun i ↦ |f i|)
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₂⟩)).symm
    rw [ha, hb]; ring
  have hpair : |f i₁ + f i₂| < |f i₁| + |f i₂| := by
    rw [abs_of_pos h1, abs_of_neg h2]
    rcases le_total 0 (f i₁ + f i₂) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hrest : |∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i| ≤
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, |f i| := Finset.abs_sum_le_sum_abs _ _
  calc |∑ i : ι, f i|
      = |(f i₁ + f i₂) + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i| := by rw [hs1]
    _ ≤ |f i₁ + f i₂| + |∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i| := abs_add_le _ _
    _ < (|f i₁| + |f i₂|) + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, |f i| :=
        add_lt_add_of_lt_of_le hpair hrest
    _ = ∑ i : ι, |f i| := hs2.symm

/-- Uniqueness of the stationary `m`-block distribution when the `m`th-order transition kernel
`Q` has strictly positive transition probabilities. -/
theorem unique_isStationaryBlockLaw_of_pos {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (Q : (Fin m → α) → PMF α) (hQ : ∀ u y, 0 < (Q u y).toReal)
    {π₁ π₂ : PMF (Fin m → α)} (hπ₁ : IsStationaryBlockLaw hm Q π₁)
    (hπ₂ : IsStationaryBlockLaw hm Q π₂) :
    π₁ = π₂ := by
  classical
  have hm_pos : ∀ u v : Fin m → α, 0 < stepMatrixPow hm Q m u v :=
    fun u v ↦ stepMatrixPow_pos_of_pos hm Q hQ le_rfl u v (fun i ↦ by
      have hi := i.2; omega)
  let Δ : (Fin m → α) → ℝ := fun v ↦ (π₁ v).toReal - (π₂ v).toReal
  have hΔ_eq : ∀ v : Fin m → α, Δ v = ∑ u : Fin m → α, Δ u * stepMatrixPow hm Q m u v := by
    intro v
    dsimp only [Δ]
    rw [isStationaryBlockLaw_mul_stepMatrixPow hm Q π₁ hπ₁ m v,
      isStationaryBlockLaw_mul_stepMatrixPow hm Q π₂ hπ₂ m v, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hsum1 : ∑ u : Fin m → α, (π₁ u).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun u _ ↦ π₁.apply_ne_top u]
    exact (ENNReal.toReal_eq_one_iff _).2 (by simpa using π₁.tsum_coe)
  have hsum2 : ∑ u : Fin m → α, (π₂ u).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun u _ ↦ π₂.apply_ne_top u]
    exact (ENNReal.toReal_eq_one_iff _).2 (by simpa using π₂.tsum_coe)
  have hΔ_sum : ∑ u : Fin m → α, Δ u = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
  have hΔ_zero : ∀ u : Fin m → α, Δ u = 0 := by
    by_contra! hne
    obtain ⟨u₀, hu₀⟩ := hne
    have hpos : ∃ u₁ : Fin m → α, 0 < Δ u₁ := by
      rcases lt_or_gt_of_ne hu₀ with hlt | hgt
      · by_contra! hle
        have hs : ∑ u : Fin m → α, Δ u < ∑ _u : Fin m → α, (0 : ℝ) :=
          Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨u₀, Finset.mem_univ u₀, hlt⟩
        simp at hs
        linarith
      · exact ⟨u₀, hgt⟩
    have hneg : ∃ u₂ : Fin m → α, Δ u₂ < 0 := by
      by_contra! hge
      obtain ⟨u₁, hu₁⟩ := hpos
      have hs : 0 < ∑ u : Fin m → α, Δ u :=
        Finset.sum_pos' (fun u _ ↦ hge u) ⟨u₁, Finset.mem_univ u₁, hu₁⟩
      linarith
    obtain ⟨u₁, hu₁⟩ := hpos
    obtain ⟨u₂, hu₂⟩ := hneg
    have hlt_v : ∀ v : Fin m → α, |Δ v| < ∑ u : Fin m → α, |Δ u| * stepMatrixPow hm Q m u v := by
      intro v
      rw [hΔ_eq v]
      have h1 : 0 < Δ u₁ * stepMatrixPow hm Q m u₁ v := mul_pos hu₁ (hm_pos u₁ v)
      have h2 : Δ u₂ * stepMatrixPow hm Q m u₂ v < 0 := mul_neg_of_neg_of_pos hu₂ (hm_pos u₂ v)
      have hstrict := abs_sum_lt_of_pos_neg (fun u ↦ Δ u * stepMatrixPow hm Q m u v) h1 h2
      refine lt_of_lt_of_eq hstrict (Finset.sum_congr rfl fun u _ ↦ ?_)
      rw [abs_mul, abs_of_pos (hm_pos u v)]
    have hsum_lt : ∑ v : Fin m → α, |Δ v| <
        ∑ v : Fin m → α, ∑ u : Fin m → α, |Δ u| * stepMatrixPow hm Q m u v :=
      Finset.sum_lt_sum_of_nonempty ⟨u₀, Finset.mem_univ u₀⟩ (fun v _ ↦ hlt_v v)
    rw [Finset.sum_comm] at hsum_lt
    simp_rw [← Finset.mul_sum, sum_stepMatrixPow, mul_one] at hsum_lt
    exact lt_irrefl _ hsum_lt
  ext v
  have hv_real : (π₁ v).toReal = (π₂ v).toReal := sub_eq_zero.mp (hΔ_zero v)
  exact (ENNReal.toReal_eq_toReal_iff' (π₁.apply_ne_top v) (π₂.apply_ne_top v)).1 hv_real

/-- Periodic-stride zero predictability gain (uniqueness version): if a strictly stationary
process `X` on a finite alphabet has Markov memory `m`, its `m`th-order transition probabilities
factor through a reduced `(m / τ)`-order kernel `Q_red` with stationary law `π_red`, and the full
`m`-block stationary equation has a unique solution, then the `m`-block distribution of `X` has
residue-class product form and `predictabilityGain μ X u = 0` for every `u : ℕ` not of the form
`k * τ - 1` (`1 ≤ k ≤ m / τ`). -/
theorem predictabilityGain_eq_zero_of_unique_periodicStride
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] [DecidableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m τ q : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q)
    (hm : 1 ≤ m) (hqm : q * τ = m) (hmem : HasMarkovMemory μ X m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    (hπ_red : IsStationaryBlockLaw hq Q_red π_red)
    (hker : ∀ (w : Fin m → α) (y : α), 0 < blockProb μ X m w →
      condTransProb μ X m w y =
        (Q_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j))) y).toReal)
    (huniq : ∀ π₁ π₂ : PMF (Fin m → α),
      IsStationaryBlockLaw hm
        (fun w ↦ Q_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j)))) π₁ →
      IsStationaryBlockLaw hm
        (fun w ↦ Q_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j)))) π₂ →
      π₁ = π₂) :
    HasResidueClassFactorization μ X m τ ∧
      ∀ u : ℕ, ¬ (u < m ∧ τ ∣ u + 1) → predictabilityGain μ X u = 0 := by
  let Q : (Fin m → α) → PMF α :=
    fun w ↦ Q_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j)))
  let π_X : PMF (Fin m → α) :=
    realPMF (blockProb μ X m) (blockProb_nonneg μ X m)
      (sum_blockProb_eq_one hX.aemeasurable m)
  have hπ_X : IsStationaryBlockLaw hm Q π_X := by
    intro v
    rw [realPMF_toReal, blockProb_stationary_balance hX hm v]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [realPMF_toReal]
    by_cases hcond : ∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      let y : α := v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      rw [blockProb_snoc_eq_mul_condTransProb hX.aemeasurable m u y]
      by_cases hu : blockProb μ X m u = 0
      · simp [hu]
      · have hu_pos : 0 < blockProb μ X m u :=
          lt_of_le_of_ne (blockProb_nonneg μ X m u) (Ne.symm hu)
        rw [hker u y hu_pos]
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  have hpi_prod := isStationaryBlockLaw_product_of_reduced hτ hq hm hqm Q_red π_red hπ_red
  have hpi_eq : π_X = productBlockPMF hτ hqm π_red := huniq π_X _ hπ_X hpi_prod
  have hfac : HasResidueClassFactorization μ X m τ := by
    refine ⟨hτ, q, hqm, fun h ↦ (π_red h).toReal, fun w ↦ ?_⟩
    have hw_real := congrArg ENNReal.toReal (congrFun (congrArg DFunLike.coe hpi_eq) w)
    rw [realPMF_toReal] at hw_real
    simpa [productBlockPMF, ENNReal.toReal_prod] using hw_real
  exact ⟨hfac, fun u hu ↦ predictabilityGain_eq_zero_of_residueClassFactorization hX hmem hfac u hu⟩

/-- Periodic-stride zero predictability gain (strictly positive reduced kernel): if `Q_red` has
strictly positive transition probabilities, the full `m`-block stationary equation automatically
has a unique solution and `predictabilityGain μ X u = 0` for all `u` not of the form
`k * τ - 1`. -/
theorem predictabilityGain_eq_zero_of_pos_periodicStride
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] [DecidableEq α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m τ q : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q)
    (hm : 1 ≤ m) (hqm : q * τ = m) (hmem : HasMarkovMemory μ X m)
    (Q_red : (Fin q → α) → PMF α) (hQ_pos : ∀ z y, 0 < (Q_red z y).toReal)
    (π_red : PMF (Fin q → α)) (hπ_red : IsStationaryBlockLaw hq Q_red π_red)
    (hker : ∀ (w : Fin m → α) (y : α), 0 < blockProb μ X m w →
      condTransProb μ X m w y =
        (Q_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j))) y).toReal) :
    HasResidueClassFactorization μ X m τ ∧
      ∀ u : ℕ, ¬ (u < m ∧ τ ∣ u + 1) → predictabilityGain μ X u = 0 :=
  predictabilityGain_eq_zero_of_unique_periodicStride hX hτ hq hm hqm hmem Q_red π_red hπ_red
    hker fun _ _ h1 h2 ↦ unique_isStationaryBlockLaw_of_pos hm _ (fun _ y ↦ hQ_pos _ y) h1 h2

/-- Strict stationarity of `orderMarkovProcess hm` under `markovChainLaw π.toMeasure
(orderMarkovKernel Q)` whenever `π` satisfies `IsStationaryBlockLaw hm Q π`. -/
theorem isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α))
    (hπ : IsStationaryBlockLaw hm Q π) :
    IsStationaryProcess (orderMarkovProcess hm)
      (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q)) := by
  refine isStationaryProcess_orderMarkovProcess hm Q π fun v ↦ ?_
  have hne : ∀ u : Fin m → α,
      (π u * (if (∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩)
        then Q u (v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) else 0)) ≠ ⊤ := fun u ↦ by
    refine ENNReal.mul_ne_top (π.apply_ne_top u) ?_
    split_ifs <;> [exact (Q u).apply_ne_top _; exact ENNReal.zero_ne_top]
  rw [← ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top v) (ENNReal.sum_ne_top.2 fun u _ ↦ hne u),
    ENNReal.toReal_sum fun u _ ↦ hne u, hπ v]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.toReal_mul]
  congr 1
  by_cases hc : ∀ i : Fin (m - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc, ENNReal.toReal_zero]

/-- Exact `(m + 1)`-block probability formula `P(z, y) = (π z).toReal * (Q z y).toReal` for
`orderMarkovProcess hm`. -/
theorem blockProb_orderMarkovProcess_succ_eq
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {m : ℕ} (hm : 1 ≤ m) (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α))
    (z : Fin m → α) (y : α) :
    blockProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) (m + 1) (Fin.snoc z y : Fin (m + 1) → α) =
      (π z).toReal * (Q z y).toReal := by
  let w : Fin (m + 1) → α := Fin.snoc z y
  change blockProb _ _ (m + 1) w = _
  rw [blockProb_orderMarkovProcess_ge hm Q π (Nat.le_succ m) w]
  have hz_eq : (fun j : Fin m ↦ w ⟨j.1, lt_trans j.2 (Nat.lt_succ_self m)⟩) = z :=
    funext fun j ↦ by
      have hj : (⟨j.1, lt_trans j.2 (Nat.lt_succ_self m)⟩ : Fin (m + 1)) = j.castSucc := rfl
      dsimp only [w]; rw [hj, Fin.snoc_castSucc]
  have hprod : (∏ t : Fin (m + 1 - m),
      (Q (fun j : Fin m ↦ w ⟨t.1 + j.1, by omega⟩) (w ⟨t.1 + m, by omega⟩)).toReal) =
      (Q z y).toReal := by
    let t₀ : Fin (m + 1 - m) := ⟨0, by omega⟩
    refine (Finset.prod_eq_single t₀
      (fun t _ ht ↦ absurd (Fin.ext (by have := t.2; dsimp [t₀]; omega)) ht)
      (fun hmem ↦ absurd (Finset.mem_univ t₀) hmem)).trans ?_
    have h0 : (fun j : Fin m ↦ w ⟨t₀.1 + j.1, by omega⟩) = z :=
      funext fun j ↦ by
        have hj : (⟨t₀.1 + j.1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
          Fin.ext (by dsimp [t₀]; omega)
        dsimp only [w]; rw [hj, Fin.snoc_castSucc]
    have hm' : w ⟨t₀.1 + m, by omega⟩ = y := by
      have hm_eq : (⟨t₀.1 + m, by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by dsimp [t₀]; omega)
      dsimp only [w]; rw [hm_eq, Fin.snoc_last]
    rw [h0, hm']
  rw [hz_eq, hprod]

/-- For `orderMarkovProcess hm`, `condTransProb μ X m z y = (Q z y).toReal` whenever
`0 < blockProb μ X m z`. -/
theorem condTransProb_orderMarkovProcess_eq
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {m : ℕ} (hm : 1 ≤ m) (Q : (Fin m → α) → PMF α) (π : PMF (Fin m → α))
    (z : Fin m → α) (y : α)
    (hz : 0 < blockProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) m z) :
    condTransProb (TauCeti.Probability.markovChainLaw π.toMeasure (orderMarkovKernel Q))
      (orderMarkovProcess hm) m z y = (Q z y).toReal := by
  rw [condTransProb_def, blockProb_orderMarkovProcess_succ_eq hm Q π z y,
    blockProb_orderMarkovProcess_eq hm Q π z]
  rw [blockProb_orderMarkovProcess_eq hm Q π z] at hz
  exact mul_div_cancel_left₀ _ hz.ne'

end PeriodicStrideChains

end Papers.arxiv_2510_11276

end
