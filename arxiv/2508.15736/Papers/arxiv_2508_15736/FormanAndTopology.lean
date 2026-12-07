module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong Zheng, "Connecting Discrete Morse
   Functions via Birth-Death Transitions", arXiv:2508.15736, https://arxiv.org/abs/2508.15736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15736.BirthDeathHomotopy
public import Papers.arxiv_2508_15736.MorseFunctionComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-!
# Alternative Proofs of Forman's Theorems and Topology of the Space of Morse Functions

Formalization of Section 5 of Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death
Transitions* (`arXiv:2508.15736v2`):

1. **Theorem 5.1 and Remark 5.3**:
   Composing the chain homotopy equivalences along `BirthDeathSequence.onlyBirthToBot` with
   `discreteMorseChainComplexBotIso` yields `discreteMorseHomotopyEquivBot`, inducing homology
   isomorphisms `morseHomologyIsoSimplicial` and `morseHomologyLinearEquivSimplicial` over any
   associative unital ring `R`, specialized to `ℚ` (Theorem 5.1) and `ℤ` (Remark 5.3, where
   every simplicial birth-death incidence coefficient satisfies `|bd.sign ℤ| = 1`).
2. **Theorem 5.2**:
   The alternating critical-cell sum `altCritSumField` / `altCritSum` is invariant under
   `BirthDeathPair`, `BirthDeathStep`, and `BirthDeathSequence`, agrees with `K.eulerChar` at `⊥`,
   and therefore equals the alternating sum of Betti numbers over any division ring `𝔽` (and in
   particular `ℚ`).
3. **Definition 5.4, Proposition 5.5, and Theorem 5.6**:
   The elementary step relation `IsBirthDeathTransitionStep` and its reflexive-transitive closure
   `TransitivelyConnected` define an equivalence relation on `MorseFunction K` for any simplicial
   complex `K`; on any finite `K`, the quotient `Quotient (morseFunctionSetoid K)` is a unique
   point inhabited by `dimMorseFunction K`.
4. **Corollary 5.7 (and Remark 5.8)**:
   For any simplicial complex `K` (without finiteness hypotheses), `K.DiscreteGradientField` is
   path-connected and connected in both `Topology.WithUpperSet` and `Topology.WithLowerSet`, and
   `orderComplex K.DiscreteGradientField` is a simplicial cone with apex `⊥` whose geometric
   realization is contractible (hence path-connected and connected).
-/

public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex

universe u v

namespace Papers.arxiv_2508_15736

variable {ι : Type u}

/-! ### 1. Theorem 5.1 and Remark 5.3: Discrete Morse Homology Isomorphism -/

/-- Chain homotopy equivalence of a `BirthDeathStep` over any ring `R` (Theorem 3.6). -/
def BirthDeathStep.toHomotopyEquiv [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} :
    BirthDeathStep K V₁ V₂ →
      HomotopyEquiv (K.discreteMorseChainComplex R V₁) (K.discreteMorseChainComplex R V₂)
  | .birth bd => birthDeathHomotopyEquiv bd R
  | .death bd => (birthDeathHomotopyEquiv bd R).symm

/-- Evaluation of `BirthDeathStep.toHomotopyEquiv` on `.birth`. -/
@[simp] theorem BirthDeathStep.toHomotopyEquiv_birth [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m) :
    (BirthDeathStep.birth bd).toHomotopyEquiv R = birthDeathHomotopyEquiv bd R := by rfl

/-- Evaluation of `BirthDeathStep.toHomotopyEquiv` on `.death`. -/
@[simp] theorem BirthDeathStep.toHomotopyEquiv_death [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₂ V₁ m) :
    (BirthDeathStep.death bd).toHomotopyEquiv R = (birthDeathHomotopyEquiv bd R).symm := by rfl

/-- Compose chain homotopy equivalences along a finite `BirthDeathSequence`. -/
def BirthDeathSequence.toHomotopyEquiv [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] :
    ∀ {V₁ V₂ : K.DiscreteGradientField}, BirthDeathSequence K V₁ V₂ →
      HomotopyEquiv (K.discreteMorseChainComplex R V₁) (K.discreteMorseChainComplex R V₂)
  | _, _, .nil V => HomotopyEquiv.refl (K.discreteMorseChainComplex R V)
  | _, _, .cons s r => (s.toHomotopyEquiv R).trans (r.toHomotopyEquiv R)

/-- Evaluation of `BirthDeathSequence.toHomotopyEquiv` on `.nil`. -/
@[simp] theorem BirthDeathSequence.toHomotopyEquiv_nil [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) :
    (BirthDeathSequence.nil V).toHomotopyEquiv R =
      HomotopyEquiv.refl (K.discreteMorseChainComplex R V) := by rfl

/-- Evaluation of `BirthDeathSequence.toHomotopyEquiv` on `.cons`. -/
@[simp] theorem BirthDeathSequence.toHomotopyEquiv_cons [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ V₃ : K.DiscreteGradientField}
    (s : BirthDeathStep K V₁ V₂) (r : BirthDeathSequence K V₂ V₃) :
    (BirthDeathSequence.cons s r).toHomotopyEquiv R =
      (s.toHomotopyEquiv R).trans (r.toHomotopyEquiv R) := by rfl

/-- Chain homotopy equivalence `C_*^V(K; R) ≃ C_*(K; R)` built from
`BirthDeathSequence.onlyBirthToBot V` (Theorem 4.6) and `discreteMorseChainComplexBotIso`. -/
def discreteMorseHomotopyEquivBot [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    HomotopyEquiv (K.discreteMorseChainComplex R V) (TauCeti.orderedSimplicialChainComplex K R) :=
  ((BirthDeathSequence.onlyBirthToBot V).toHomotopyEquiv R).trans
    (HomotopyEquiv.ofIso (K.discreteMorseChainComplexBotIso R))

/-- Definitional equation for `discreteMorseHomotopyEquivBot`. -/
theorem discreteMorseHomotopyEquivBot_def [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    discreteMorseHomotopyEquivBot R V =
      ((BirthDeathSequence.onlyBirthToBot V).toHomotopyEquiv R).trans
        (HomotopyEquiv.ofIso (K.discreteMorseChainComplexBotIso R)) := by rfl

/-- **Theorem 5.1 (categorical homology isomorphism over `R`)**: discrete Morse homology is
isomorphic to ordered simplicial homology in every degree `q`. -/
def morseHomologyIsoSimplicial [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (q : ℕ) :
    (K.discreteMorseChainComplex R (K.gradientFieldOfMorse hf)).homology q ≅
      (TauCeti.orderedSimplicialChainComplex K R).homology q :=
  (discreteMorseHomotopyEquivBot R (K.gradientFieldOfMorse hf)).toHomologyIso q

/-- Definitional equation for `morseHomologyIsoSimplicial`. -/
theorem morseHomologyIsoSimplicial_def [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (q : ℕ) :
    morseHomologyIsoSimplicial R hf q =
      (discreteMorseHomotopyEquivBot R (K.gradientFieldOfMorse hf)).toHomologyIso q := by rfl

/-- **Theorem 5.1 (`R`-linear homology equivalence)** with `K.SimplicialHomology R q`. -/
def morseHomologyLinearEquivSimplicial [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (q : ℕ) :
    ((K.discreteMorseChainComplex R (K.gradientFieldOfMorse hf)).homology q : Type (max u v))
      ≃ₗ[R] K.SimplicialHomology R q :=
  (morseHomologyIsoSimplicial R hf q).toLinearEquiv.trans
    (K.orderedSimplicialChainComplexHomologyEquiv R q)

/-- Definitional equation for `morseHomologyLinearEquivSimplicial`. -/
theorem morseHomologyLinearEquivSimplicial_def [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (q : ℕ) :
    morseHomologyLinearEquivSimplicial R hf q =
      (morseHomologyIsoSimplicial R hf q).toLinearEquiv.trans
        (K.orderedSimplicialChainComplexHomologyEquiv R q) := by rfl

/-- **Theorem 5.1 (`birth-death_transitions.tex:1293-1304`, rational homology isomorphism)**. -/
def morseHomologyIsoSimplicialRat [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) (q : ℕ) :
    (K.discreteMorseChainComplex ℚ (K.gradientFieldOfMorse hf)).homology q ≅
      (TauCeti.orderedSimplicialChainComplex K ℚ).homology q :=
  morseHomologyIsoSimplicial ℚ hf q

/-- **Theorem 5.1 (`birth-death_transitions.tex:1293-1304`, rational `ℚ`-linear equivalence)**. -/
def morseHomologyLinearEquivSimplicialRat [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) (q : ℕ) :
    ((K.discreteMorseChainComplex ℚ (K.gradientFieldOfMorse hf)).homology q : Type u) ≃ₗ[ℚ]
      K.SimplicialHomology ℚ q :=
  morseHomologyLinearEquivSimplicial ℚ hf q

/-- **Remark 5.3 (integral categorical isomorphism)** over `ℤ`. -/
def morseHomologyIsoSimplicialInt [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) (q : ℕ) :
    (K.discreteMorseChainComplex ℤ (K.gradientFieldOfMorse hf)).homology q ≅
      (TauCeti.orderedSimplicialChainComplex K ℤ).homology q :=
  morseHomologyIsoSimplicial ℤ hf q

/-- **Remark 5.3 (integral `ℤ`-linear equivalence)** with `K.SimplicialHomology ℤ q`. -/
def morseHomologyLinearEquivSimplicialInt [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) (q : ℕ) :
    ((K.discreteMorseChainComplex ℤ (K.gradientFieldOfMorse hf)).homology q : Type u) ≃ₗ[ℤ]
      K.SimplicialHomology ℤ q :=
  morseHomologyLinearEquivSimplicial ℤ hf q

/-- **Remark 5.3 (`k ∈ {1, -1}`)**: any simplicial birth-death incidence sign is `1` or `-1`. -/
theorem birthDeathPair_sign_eq_one_or_neg_one [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] : bd.sign R = 1 ∨ bd.sign R = -1 := by
  obtain ⟨j, hj⟩ := (bd.upperCell.exists_face_eq_iff_subset bd.lowerCell).mpr bd.lower_subset_upper
  rw [BirthDeathPair.sign_def, ← hj, K.incidenceSign_apply_face]
  rcases Nat.even_or_odd (j : ℕ) with he | ho
  · exact Or.inl he.neg_one_pow
  · exact Or.inr ho.neg_one_pow

/-- **Remark 5.3 (`|k| = 1`)**: over `ℤ`, every simplicial birth-death pair satisfies
`|bd.sign ℤ| = 1`, so Theorem 3.6 and Theorem 5.1 hold integrally. -/
theorem birthDeathPair_sign_abs [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m) :
    |bd.sign ℤ| = 1 := by
  rcases birthDeathPair_sign_eq_one_or_neg_one bd ℤ with h | h <;> simp [h]

/-- **Remark 5.3**: the direct Morse boundary coefficient `n^{V₂}(σ̃, α̃)` of a birth-death pair
satisfies `|n^{V₂}(σ̃, α̃)| = 1` over `ℤ`. -/
theorem morseBoundaryCoeff_pair_abs [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) :
    |K.morseBoundaryCoeff ℤ V₂ m bd.upperCell bd.lowerCell| = 1 := by
  rw [bd.morseBoundaryCoeff_pair ℤ]
  exact birthDeathPair_sign_abs bd

/-! ### 2. Theorem 5.2: Discrete Morse Equality -/

/-- Alternating sum of critical-cell cardinalities `∑ᶠ q, (-1)^q * #Cr_q(V)`. -/
def altCritSumField (K : AbstractSimplicialComplex ι) (V : K.DiscreteGradientField) : ℤ :=
  ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (Nat.card (K.CriticalCell V q) : ℤ)

/-- Definitional equation for `altCritSumField`. -/
theorem altCritSumField_def (K : AbstractSimplicialComplex ι) (V : K.DiscreteGradientField) :
    altCritSumField K V =
      ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (Nat.card (K.CriticalCell V q) : ℤ) := by rfl

/-- Alternating sum of critical-cell cardinalities `∑ᶠ q, (-1)^q * #Cr_q(f)`. -/
def altCritSum (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ) : ℤ :=
  ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (Nat.card (K.criticalCells f q) : ℤ)

/-- Definitional equation for `altCritSum`. -/
theorem altCritSum_def (K : AbstractSimplicialComplex ι) (f : TauCeti.SetLike.Face K → ℝ) :
    altCritSum K f = ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (Nat.card (K.criticalCells f q) : ℤ) := by rfl

/-- For any discrete Morse function `f`, `altCritSum K f` agrees with
`altCritSumField K (K.gradientFieldOfMorse hf)`. -/
theorem altCritSum_eq_altCritSumField {K : AbstractSimplicialComplex ι}
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) :
    altCritSum K f = altCritSumField K (K.gradientFieldOfMorse hf) := by
  rw [altCritSum_def, altCritSumField_def]
  exact congrArg finsum (funext fun q ↦ by
    rw [Nat.card_congr (K.criticalCellEquivCriticalCells hf q)])

private lemma finite_faces_of_finite_face {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] : K.faces.Finite := by
  have himg : K.faces = Subtype.val '' (Set.univ : Set (TauCeti.SetLike.Face K)) := by
    ext σ; exact ⟨fun hσ ↦ ⟨⟨σ, hσ⟩, trivial, rfl⟩, fun ⟨τ, _, hτ⟩ ↦ hτ ▸ τ.2⟩
  rw [himg]; exact Set.finite_univ.image Subtype.val

private lemma isEmpty_criticalCell_of_bound {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) {d q : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) (hq : d ≤ q) :
    IsEmpty (K.CriticalCell V q) :=
  ⟨fun c ↦ by have := hd c.1.1.1 c.1.1.2; have := c.1.2; omega⟩

/-- Bounded-sum formula for `altCritSumField` when all faces of `K` have card `≤ d`. -/
theorem altCritSumField_eq_sum_range {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) :
    altCritSumField K V =
      ∑ q ∈ Finset.range d, (-1 : ℤ) ^ q * (Nat.card (K.CriticalCell V q) : ℤ) := by
  rw [altCritSumField_def, finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
  intro q hq
  rw [Function.mem_support] at hq; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hqd
  have : IsEmpty (K.CriticalCell V q) := isEmpty_criticalCell_of_bound V hd (Nat.le_of_not_lt hqd)
  exact hq (by simp)

/-- Bounded-sum formula for `altCritSum` when all faces of `K` have card `≤ d`. -/
theorem altCritSum_eq_sum_range {K : AbstractSimplicialComplex ι}
    (f : TauCeti.SetLike.Face K → ℝ) {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) :
    altCritSum K f =
      ∑ q ∈ Finset.range d, (-1 : ℤ) ^ q * (Nat.card (K.criticalCells f q) : ℤ) := by
  rw [altCritSum_def, finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
  intro q hq
  rw [Function.mem_support] at hq; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hqd
  have : IsEmpty (K.criticalCells f q) :=
    ⟨fun c ↦ by have := hd c.1.1.1 c.1.1.2; have := c.1.2; omega⟩
  exact hq (by simp)

/-- Invariance of `altCritSumField` across a single `BirthDeathPair`. -/
theorem altCritSumField_eq_of_birthDeathPair {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) :
    altCritSumField K V₁ = altCritSumField K V₂ := by
  have hK : K.faces.Finite := finite_faces_of_finite_face
  let d := hK.toFinset.sup Finset.card
  let N := max d (m + 2)
  have hN : ∀ σ ∈ K, σ.card ≤ N := fun σ hσ ↦
    (Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hσ)).trans (le_max_left _ _)
  have hdiff : ∀ q : ℕ,
      ((-1 : ℤ) ^ q * (Nat.card (K.CriticalCell V₂ q) : ℤ) -
        (-1 : ℤ) ^ q * (Nat.card (K.CriticalCell V₁ q) : ℤ)) =
      (if q = m then (-1 : ℤ) ^ m else 0) +
        (if q = m + 1 then (-1 : ℤ) ^ (m + 1) else 0) := by
    intro q
    by_cases hqm : q = m
    · subst hqm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_lt (Nat.lt_succ_self q))),
        add_zero, bd.card_criticalCell_lower]
      push_cast; ring
    · by_cases hqn : q = m + 1
      · subst hqn
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqm),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          zero_add, bd.card_criticalCell_upper]
        push_cast; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqm),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hqn),
          add_zero, bd.card_criticalCell_eq_of_ne hqm hqn, sub_self]
  have hmN : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hmnN : m + 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hsub : altCritSumField K V₂ - altCritSumField K V₁ = 0 := by
    rw [altCritSumField_eq_sum_range V₂ hN, altCritSumField_eq_sum_range V₁ hN,
      ← Finset.sum_sub_distrib]
    simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', hmN, hmnN, ↓reduceIte,
      pow_succ]
    ring
  exact (sub_eq_zero.mp hsub).symm

/-- Invariance of `altCritSumField` across a `BirthDeathStep`. -/
theorem altCritSumField_eq_of_birthDeathStep {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField}
    (s : BirthDeathStep K V₁ V₂) :
    altCritSumField K V₁ = altCritSumField K V₂ := by
  cases s with
  | birth bd => exact altCritSumField_eq_of_birthDeathPair bd
  | death bd => exact (altCritSumField_eq_of_birthDeathPair bd).symm

/-- Invariance of `altCritSumField` along any finite `BirthDeathSequence`. -/
theorem altCritSumField_eq_of_birthDeathSequence {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] :
    ∀ {V₁ V₂ : K.DiscreteGradientField}, BirthDeathSequence K V₁ V₂ →
      altCritSumField K V₁ = altCritSumField K V₂
  | _, _, .nil _ => rfl
  | _, _, .cons s rest =>
    (altCritSumField_eq_of_birthDeathStep s).trans
      (altCritSumField_eq_of_birthDeathSequence rest)

/-- For `⊥`, every simplex is critical, so `altCritSumField K ⊥ = K.eulerChar`. -/
theorem altCritSumField_bot_eq_eulerChar (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    altCritSumField K ⊥ = K.eulerChar := by
  have hK : K.faces.Finite := finite_faces_of_finite_face
  let d := hK.toFinset.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hσ)
  have hcard : ∀ q : ℕ, Nat.card (K.CriticalCell ⊥ q) = K.faceCount q := fun q ↦ by
    let e : K.CriticalCell ⊥ q ≃ K.RealizationCell q :=
      ⟨Subtype.val, fun c ↦ ⟨c, K.isCriticalFace_bot c.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, K.natCard_realizationCell_eq_faceCount]
  rw [altCritSumField_eq_sum_range ⊥ hd, K.eulerChar_eq_sum_faceCount hK hd]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hcard q]

/-- On finite `K`, `altCritSum K f = K.eulerChar` for any discrete Morse function `f`. -/
theorem altCritSum_eq_eulerChar {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) : altCritSum K f = K.eulerChar := by
  rw [altCritSum_eq_altCritSumField hf]
  obtain ⟨seq⟩ := morse_birthDeathSequence hf K.isDiscreteMorse_dimDiscreteMorse
  rw [altCritSumField_eq_of_birthDeathSequence seq, K.gradientFieldOfMorse_dimDiscreteMorse,
    altCritSumField_bot_eq_eulerChar]

/-- **Theorem 5.2 (general division-ring form)**: alternating sum of Betti numbers over `𝔽`
equals `altCritSum K f`. -/
theorem morse_equality {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) (𝔽 : Type v) [DivisionRing 𝔽] :
    ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (K.bettiNumber 𝔽 q : ℤ) = altCritSum K f := by
  rw [← K.eulerChar_eq_finsum_bettiNumber 𝔽, altCritSum_eq_eulerChar hf]

/-- **Theorem 5.2**: rational Morse equality over `ℚ`. -/
theorem morse_equality_rat {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) :
    ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (K.bettiNumber ℚ q : ℤ) = altCritSum K f :=
  morse_equality hf ℚ

/-- **Theorem 5.2 (finite-range form)** over `Finset.range d` for any division ring `𝔽`. -/
theorem morse_equality_range {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    ∑ q ∈ Finset.range d, (-1 : ℤ) ^ q * (K.bettiNumber 𝔽 q : ℤ) =
      ∑ q ∈ Finset.range d, (-1 : ℤ) ^ q * (Nat.card (K.criticalCells f q) : ℤ) := by
  rw [← K.eulerChar_eq_sum_bettiNumber 𝔽 hd, ← altCritSum_eq_sum_range f hd,
    altCritSum_eq_eulerChar hf]

/-- **Theorem 5.2 (rational finite-range form)**: specialization of `morse_equality_range` to `ℚ`.
-/
theorem morse_equality_rat_range {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) :
    ∑ q ∈ Finset.range d, (-1 : ℤ) ^ q * (K.bettiNumber ℚ q : ℤ) =
      ∑ q ∈ Finset.range d, (-1 : ℤ) ^ q * (Nat.card (K.criticalCells f q) : ℤ) :=
  morse_equality_range hf ℚ hd

/-! ### 3. Definition 5.4, Proposition 5.5, and Theorem 5.6: Space of Discrete Morse Functions -/

/-- The set `ℱ` of all discrete Morse functions `f : K → ℝ` on `K`. -/
abbrev MorseFunction (K : AbstractSimplicialComplex ι) : Type u :=
  {f : TauCeti.SetLike.Face K → ℝ // K.IsDiscreteMorse f}

/-- The canonical dimension Morse function `K.dimDiscreteMorse` as an element of
`MorseFunction K`. -/
def dimMorseFunction (K : AbstractSimplicialComplex ι) : MorseFunction K :=
  ⟨K.dimDiscreteMorse, K.isDiscreteMorse_dimDiscreteMorse⟩

/-- `MorseFunction K` is nonempty for every simplicial complex `K`. -/
theorem nonempty_morseFunction (K : AbstractSimplicialComplex ι) :
    Nonempty (MorseFunction K) :=
  ⟨dimMorseFunction K⟩

/-- **Definition 5.4 (one transition step)**: `f₁` and `f₂` either induce the same gradient
field (so the connectedness homomorphism is the identity) or differ by a `BirthDeathStep`. -/
def IsBirthDeathTransitionStep (K : AbstractSimplicialComplex ι)
    (f₁ f₂ : MorseFunction K) : Prop :=
  K.gradientFieldOfMorse f₁.2 = K.gradientFieldOfMorse f₂.2 ∨
    Nonempty (BirthDeathStep K (K.gradientFieldOfMorse f₁.2) (K.gradientFieldOfMorse f₂.2))

/-- Definitional equation for `IsBirthDeathTransitionStep`. -/
theorem isBirthDeathTransitionStep_def (K : AbstractSimplicialComplex ι)
    (f₁ f₂ : MorseFunction K) :
    IsBirthDeathTransitionStep K f₁ f₂ =
      (K.gradientFieldOfMorse f₁.2 = K.gradientFieldOfMorse f₂.2 ∨
        Nonempty (BirthDeathStep K (K.gradientFieldOfMorse f₁.2)
          (K.gradientFieldOfMorse f₂.2))) := by rfl

/-- Characterization of `IsBirthDeathTransitionStep`. -/
@[simp] theorem isBirthDeathTransitionStep_iff (K : AbstractSimplicialComplex ι)
    (f₁ f₂ : MorseFunction K) :
    IsBirthDeathTransitionStep K f₁ f₂ ↔
      K.gradientFieldOfMorse f₁.2 = K.gradientFieldOfMorse f₂.2 ∨
        Nonempty (BirthDeathStep K (K.gradientFieldOfMorse f₁.2)
          (K.gradientFieldOfMorse f₂.2)) := by rfl

/-- `IsBirthDeathTransitionStep` is reflexive. -/
theorem isBirthDeathTransitionStep_refl (K : AbstractSimplicialComplex ι)
    (f : MorseFunction K) : IsBirthDeathTransitionStep K f f :=
  Or.inl rfl

/-- `IsBirthDeathTransitionStep` is symmetric. -/
theorem isBirthDeathTransitionStep_symm {K : AbstractSimplicialComplex ι}
    {f₁ f₂ : MorseFunction K} (h : IsBirthDeathTransitionStep K f₁ f₂) :
    IsBirthDeathTransitionStep K f₂ f₁ :=
  h.imp Eq.symm (Nonempty.map BirthDeathStep.symm)

private lemma connectednessLinear_bijective_of_eq {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {V₁ V₂ : K.DiscreteGradientField} (h : V₁ = V₂) (q : ℕ) :
    Function.Bijective (connectednessLinear K R V₁ V₂ q) := by
  subst h
  rw [connectednessLinear_self_eq_id]
  exact Function.bijective_id

/-- When two discrete Morse functions induce the same gradient vector field, the connectedness
homomorphism `morseConnectednessLinear` between their discrete Morse chain groups is bijective
in every degree `q`. -/
theorem morseConnectednessLinear_bijective_of_gradientField_eq
    {K : AbstractSimplicialComplex ι} [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] {f₁ f₂ : MorseFunction K}
    (h : K.gradientFieldOfMorse f₁.2 = K.gradientFieldOfMorse f₂.2) (q : ℕ) :
    Function.Bijective (morseConnectednessLinear K R f₁.2 f₂.2 q) := by
  rw [morseConnectednessLinear_def]
  exact (morseChainEquivGradient K R f₂.2 q).symm.bijective.comp
    ((connectednessLinear_bijective_of_eq R h q).comp
      (morseChainEquivGradient K R f₁.2 q).bijective)

/-- **Definition 5.4 (`\stackrel{T}{\sim}`)**: `f₁` and `f₂` are transitively connected if they
are connected by a finite chain of `IsBirthDeathTransitionStep` steps. -/
def TransitivelyConnected (K : AbstractSimplicialComplex ι)
    (f₁ f₂ : MorseFunction K) : Prop :=
  Relation.ReflTransGen (IsBirthDeathTransitionStep K) f₁ f₂

/-- Definitional equation for `TransitivelyConnected`. -/
theorem transitivelyConnected_def (K : AbstractSimplicialComplex ι)
    (f₁ f₂ : MorseFunction K) :
    TransitivelyConnected K f₁ f₂ =
      Relation.ReflTransGen (IsBirthDeathTransitionStep K) f₁ f₂ := by rfl

/-- **Definition 5.4 (explicit finite sequence characterization)**: `f₁` and `f₂` are
transitively connected if and only if there exists a finite birth-death transition sequence
`[f₁, ..., fₙ]` from `f₁` to `f₂`. -/
theorem transitivelyConnected_iff_exists_list (K : AbstractSimplicialComplex ι)
    (f₁ f₂ : MorseFunction K) :
    TransitivelyConnected K f₁ f₂ ↔
      ∃ L : List (MorseFunction K),
        L.head? = some f₁ ∧ L.getLast? = some f₂ ∧
          ∀ (i : ℕ) (hi : i + 1 < L.length), IsBirthDeathTransitionStep K L[i] L[i + 1] := by
  constructor
  · intro h
    rw [transitivelyConnected_def] at h
    induction h with
    | refl =>
      exact ⟨[f₁], rfl, rfl, fun i hi ↦ by simp at hi⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hhead, hlast, hstep⟩ := ih
      have hne : L ≠ [] := fun he ↦ by simp [he] at hhead
      refine ⟨L ++ [c], ?_, ?_, fun i hi ↦ ?_⟩
      · rwa [List.head?_append_of_ne_nil L hne]
      · simp
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
          exact hstep i hil
        · have hieq : i = L.length - 1 := by omega
          have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
          have hlast_eq : L[L.length - 1]'(Nat.sub_lt hpos one_pos) = b := by
            rw [← Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)]
            exact (List.getLast_eq_getElem hne).symm
          subst hieq
          rw [List.getElem_append_left (Nat.sub_lt hpos one_pos),
            List.getElem_append_right (by omega)]
          have hsub : L.length - 1 + 1 - L.length = 0 := by omega
          simp only [hlast_eq, hsub, List.getElem_cons_zero]
          exact hbc
  · rintro ⟨L, hhead, hlast, hstep⟩
    induction L generalizing f₁ with
    | nil => simp at hhead
    | cons x xs ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact Relation.ReflTransGen.refl
      | cons y ys =>
        have hxy : IsBirthDeathTransitionStep K x y := hstep 0 (by simp)
        have htail : TransitivelyConnected K y f₂ :=
          ih y rfl (by simpa using hlast) fun i hi ↦ hstep (i + 1) (by simpa using hi)
        exact Relation.ReflTransGen.head hxy htail

/-- **Proposition 5.5**: transitive connectedness is an equivalence relation on `MorseFunction K`
for any simplicial complex `K` (including infinite complexes). -/
theorem transitivelyConnected_equivalence (K : AbstractSimplicialComplex ι) :
    Equivalence (TransitivelyConnected K) where
  refl _ := Relation.ReflTransGen.refl
  symm h := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.head (isBirthDeathTransitionStep_symm hbc) ih
  trans h₁ h₂ := Relation.ReflTransGen.trans h₁ h₂

private lemma transitivelyConnected_of_le_sequence {K : AbstractSimplicialComplex ι}
    {L : List (MorseFunction K)}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L.length), IsBirthDeathTransitionStep K L[i] L[i + 1]) :
    ∀ (d j : ℕ) (hjk : j + d < L.length),
      TransitivelyConnected K (L[j]'(by omega)) (L[j + d]'hjk)
  | 0, _, _ => Relation.ReflTransGen.refl
  | d + 1, j, hjk => by
    have ih := transitivelyConnected_of_le_sequence hstep d j (by omega)
    exact Relation.ReflTransGen.tail ih (hstep (j + d) hjk)

/-- Any two discrete Morse functions occurring in a birth-death transition sequence are
transitively connected. -/
theorem transitivelyConnected_of_mem_sequence {K : AbstractSimplicialComplex ι}
    {L : List (MorseFunction K)}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L.length), IsBirthDeathTransitionStep K L[i] L[i + 1])
    {j k : ℕ} (hj : j < L.length) (hk : k < L.length) :
    TransitivelyConnected K L[j] L[k] := by
  rcases le_total j k with hjk | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    exact transitivelyConnected_of_le_sequence hstep d j hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact (transitivelyConnected_equivalence K).symm
      (transitivelyConnected_of_le_sequence hstep d k hj)

/-- Setoid of discrete Morse functions on `K` modulo transitive connectedness. -/
def morseFunctionSetoid (K : AbstractSimplicialComplex ι) : Setoid (MorseFunction K) where
  r := TransitivelyConnected K
  iseqv := transitivelyConnected_equivalence K

/-- Any `BirthDeathSequence` connecting the gradient fields of `f₁, f₂ : MorseFunction K` on a
finite complex `K` lifts to `TransitivelyConnected K f₁ f₂`. -/
theorem transitivelyConnected_of_birthDeathSequence {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] :
    ∀ {V₁ V₂ : K.DiscreteGradientField}, BirthDeathSequence K V₁ V₂ →
      ∀ {f₁ f₂ : MorseFunction K},
        K.gradientFieldOfMorse f₁.2 = V₁ → K.gradientFieldOfMorse f₂.2 = V₂ →
        TransitivelyConnected K f₁ f₂
  | _, _, .nil _, f₁, f₂, h₁, h₂ =>
    Relation.ReflTransGen.single (Or.inl (h₁.trans h₂.symm))
  | _, _, .cons (V₂ := V') s rest, f₁, f₂, h₁, h₂ => by
    obtain ⟨g, hg, hgf⟩ := K.exists_isDiscreteMorse_of_discreteGradientField V'
    let fm : MorseFunction K := ⟨g, hg⟩
    have hs : IsBirthDeathTransitionStep K f₁ fm := by
      rw [isBirthDeathTransitionStep_iff, h₁, hgf]
      exact Or.inr ⟨s⟩
    exact Relation.ReflTransGen.head hs
      (transitivelyConnected_of_birthDeathSequence rest hgf h₂)

/-- **Theorem 5.6 (pairwise connectivity)**: on any finite simplicial complex `K`, any two
discrete Morse functions are transitively connected. -/
theorem transitivelyConnected_of_finite (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (f₁ f₂ : MorseFunction K) :
    TransitivelyConnected K f₁ f₂ := by
  obtain ⟨seq⟩ := morse_birthDeathSequence f₁.2 f₂.2
  exact transitivelyConnected_of_birthDeathSequence seq rfl rfl

/-- **Theorem 5.6 (singleton quotient)**: on a finite simplicial complex `K`, the quotient
`ℱ / \stackrel{T}{\sim}` is a subsingleton. -/
theorem subsingleton_morseFunction_quotient (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    Subsingleton (Quotient (morseFunctionSetoid K)) :=
  ⟨Quotient.ind₂ fun f₁ f₂ ↦ Quotient.sound (transitivelyConnected_of_finite K f₁ f₂)⟩

/-- **Theorem 5.6**: on a finite simplicial complex `K`, the quotient `ℱ / \stackrel{T}{\sim}`
consists of a single point (`Unique`), inhabited by `dimMorseFunction K`. -/
theorem unique_morseFunction_quotient (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    Nonempty (Unique (Quotient (morseFunctionSetoid K))) :=
  ⟨@uniqueOfSubsingleton _ (subsingleton_morseFunction_quotient K)
    (Quotient.mk (morseFunctionSetoid K) (dimMorseFunction K))⟩

/-! ### 4. Corollary 5.7 and Remark 5.8: Connectedness of `M(K)` under Poset Topology -/

/-- **Corollary 5.7 (upper-set Alexandrov topology)**: for any simplicial complex `K`, the
augmented complex of discrete Morse functions `K.DiscreteGradientField` equipped with the upper-set
poset topology `Topology.WithUpperSet` is path-connected. -/
theorem pathConnectedSpace_withUpperSet_discreteGradientField
    (K : AbstractSimplicialComplex ι) :
    PathConnectedSpace (Topology.WithUpperSet K.DiscreteGradientField) := by
  refine ⟨⟨Topology.WithUpperSet.toUpperSet ⊥⟩, fun x y ↦ ?_⟩
  have hx : Joined x (Topology.WithUpperSet.toUpperSet (⊥ : K.DiscreteGradientField)) := by
    have hsp : x ⤳ Topology.WithUpperSet.toUpperSet (⊥ : K.DiscreteGradientField) := by
      simpa using Topology.WithUpperSet.toUpperSet_specializes_toUpperSet.mpr
        (bot_le : (⊥ : K.DiscreteGradientField) ≤ Topology.WithUpperSet.ofUpperSet x)
    exact joinedIn_univ.mp (hsp.joinedIn (Set.mem_univ _) (Set.mem_univ _))
  have hy : Joined y (Topology.WithUpperSet.toUpperSet (⊥ : K.DiscreteGradientField)) := by
    have hsp : y ⤳ Topology.WithUpperSet.toUpperSet (⊥ : K.DiscreteGradientField) := by
      simpa using Topology.WithUpperSet.toUpperSet_specializes_toUpperSet.mpr
        (bot_le : (⊥ : K.DiscreteGradientField) ≤ Topology.WithUpperSet.ofUpperSet y)
    exact joinedIn_univ.mp (hsp.joinedIn (Set.mem_univ _) (Set.mem_univ _))
  exact hx.trans hy.symm

/-- **Corollary 5.7 (upper-set Alexandrov topology, connectedness)**: `Topology.WithUpperSet
K.DiscreteGradientField` is connected for any simplicial complex `K`. -/
theorem connectedSpace_withUpperSet_discreteGradientField
    (K : AbstractSimplicialComplex ι) :
    ConnectedSpace (Topology.WithUpperSet K.DiscreteGradientField) :=
  let _ := pathConnectedSpace_withUpperSet_discreteGradientField K
  inferInstance

/-- **Corollary 5.7 (lower-set Alexandrov topology)**: for any simplicial complex `K`,
`Topology.WithLowerSet K.DiscreteGradientField` is path-connected. -/
theorem pathConnectedSpace_withLowerSet_discreteGradientField
    (K : AbstractSimplicialComplex ι) :
    PathConnectedSpace (Topology.WithLowerSet K.DiscreteGradientField) := by
  refine ⟨⟨Topology.WithLowerSet.toLowerSet ⊥⟩, fun x y ↦ ?_⟩
  have hx : Joined (Topology.WithLowerSet.toLowerSet (⊥ : K.DiscreteGradientField)) x := by
    have hsp : Topology.WithLowerSet.toLowerSet (⊥ : K.DiscreteGradientField) ⤳ x := by
      simpa using Topology.WithLowerSet.toLowerSet_specializes_toLowerSet.mpr
        (bot_le : (⊥ : K.DiscreteGradientField) ≤ Topology.WithLowerSet.ofLowerSet x)
    exact joinedIn_univ.mp (hsp.joinedIn (Set.mem_univ _) (Set.mem_univ _))
  have hy : Joined (Topology.WithLowerSet.toLowerSet (⊥ : K.DiscreteGradientField)) y := by
    have hsp : Topology.WithLowerSet.toLowerSet (⊥ : K.DiscreteGradientField) ⤳ y := by
      simpa using Topology.WithLowerSet.toLowerSet_specializes_toLowerSet.mpr
        (bot_le : (⊥ : K.DiscreteGradientField) ≤ Topology.WithLowerSet.ofLowerSet y)
    exact joinedIn_univ.mp (hsp.joinedIn (Set.mem_univ _) (Set.mem_univ _))
  exact hx.symm.trans hy

/-- **Corollary 5.7 (lower-set Alexandrov topology, connectedness)**: `Topology.WithLowerSet
K.DiscreteGradientField` is connected for any simplicial complex `K`. -/
theorem connectedSpace_withLowerSet_discreteGradientField
    (K : AbstractSimplicialComplex ι) :
    ConnectedSpace (Topology.WithLowerSet K.DiscreteGradientField) :=
  let _ := pathConnectedSpace_withLowerSet_discreteGradientField K
  inferInstance

/-- **Corollary 5.7 (cone structure of `M(K)`)**: for any simplicial complex `K`, the order
complex of `K.DiscreteGradientField` is a simplicial cone with apex `⊥` (`\tilde{\emptyset}`). -/
theorem isCone_orderComplex_discreteGradientField (K : AbstractSimplicialComplex ι)
    [DecidableEq K.DiscreteGradientField] :
    PreAbstractSimplicialComplex.IsCone
      (TauCeti.AbstractSimplicialComplex.orderComplex
        K.DiscreteGradientField).toPreAbstractSimplicialComplex ⊥ where
  apex_mem := by
    rw [mem_toPreAbstractSimplicialComplex]
    exact (TauCeti.AbstractSimplicialComplex.orderComplex K.DiscreteGradientField).singleton_mem ⊥
  insert_mem σ hσ := by
    rw [mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff'] at hσ ⊢
    refine ⟨Finset.insert_nonempty ⊥ σ, fun p hp q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Or.inl bot_le
    · rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Or.inr bot_le
      · exact hσ.2 p hp' q hq'

/-- **Corollary 5.7 (contractibility of `|M(K)|`)**: for any simplicial complex `K`, the
geometric realization of the order complex of `K.DiscreteGradientField` is contractible. -/
theorem contractibleSpace_realization_orderComplex_discreteGradientField
    (K : AbstractSimplicialComplex ι) :
    ContractibleSpace
      (AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex K.DiscreteGradientField)) := by
  classical
  exact AbstractSimplicialComplex.contractibleSpace_realization_of_isCone
    (isCone_orderComplex_discreteGradientField K)

/-- **Corollary 5.7 (path-connectedness of `|M(K)|`)**: for any simplicial complex `K`, the
geometric realization of the order complex of `K.DiscreteGradientField` is path-connected. -/
theorem pathConnectedSpace_realization_orderComplex_discreteGradientField
    (K : AbstractSimplicialComplex ι) :
    PathConnectedSpace
      (AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex K.DiscreteGradientField)) :=
  let _ := contractibleSpace_realization_orderComplex_discreteGradientField K
  inferInstance

/-- **Corollary 5.7 (connectedness of `|M(K)|`)**: for any simplicial complex `K`, the geometric
realization of the order complex of `K.DiscreteGradientField` is connected. -/
theorem connectedSpace_realization_orderComplex_discreteGradientField
    (K : AbstractSimplicialComplex ι) :
    ConnectedSpace
      (AbstractSimplicialComplex.Realization
        (TauCeti.AbstractSimplicialComplex.orderComplex K.DiscreteGradientField)) :=
  let _ := pathConnectedSpace_realization_orderComplex_discreteGradientField K
  inferInstance

/-- **Poset identification with `WithBot (Face (tildeMorseComplex K))`**: on any finite
simplicial complex `K`, `augMorseComplexEquiv K` is an order isomorphism identifying `M(K)`
as the non-augmented complex `tildeMorseComplex K` with a bottom element `⊥` (`\tilde{\emptyset}`)
adjoined. -/
def augMorseComplexOrderIso (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    WithBot (TauCeti.SetLike.Face (tildeMorseComplex K)) ≃o K.DiscreteGradientField where
  toEquiv := augMorseComplexEquiv K
  map_rel_iff' {a b} := by
    cases a with
    | bot =>
      change augMorseComplexEquiv K none ≤ augMorseComplexEquiv K b ↔ _
      rw [augMorseComplexEquiv_none]
      exact iff_of_true bot_le bot_le
    | coe σ₁ =>
      cases b with
      | bot =>
        change augMorseComplexEquiv K (some σ₁) ≤ augMorseComplexEquiv K none ↔ _
        rw [augMorseComplexEquiv_some, augMorseComplexEquiv_none, le_bot_iff, le_bot_iff]
        exact iff_of_false (faceToDiscreteGradientField_ne_bot σ₁) WithBot.coe_ne_bot
      | coe σ₂ =>
        change augMorseComplexEquiv K (some σ₁) ≤ augMorseComplexEquiv K (some σ₂) ↔ _
        rw [augMorseComplexEquiv_some, augMorseComplexEquiv_some, WithBot.coe_le_coe]
        exact faceToDiscreteGradientField_le_iff

/-- Non-vacuity witness instantiating Theorem 5.1, Theorem 5.2, Remark 5.3, Theorem 5.6, and
Corollary 5.7 on `example38Complex` (`Fin 6` hexagon with one filled triangle) and `∂Δ²`. -/
theorem section5_nonvacuity_witness :
    |example38BirthDeath.sign ℤ| = 1 ∧
    altCritSumField example38Complex example38Field₁ = 0 ∧
    altCritSumField example38Complex example38Field₂ = 0 ∧
    (standardSuccSimplexBoundary 1).bettiNumber ℚ 1 = 1 ∧
    Nonempty (Unique (Quotient (morseFunctionSetoid (standardSuccSimplexBoundary 1)))) ∧
    ConnectedSpace
      (Topology.WithUpperSet (standardSuccSimplexBoundary 1).DiscreteGradientField) := by
  have : Finite (TauCeti.SetLike.Face example38Complex) := Subtype.finite
  have : Finite (TauCeti.SetLike.Face (standardSuccSimplexBoundary 1)) := Subtype.finite
  obtain ⟨h10, h11, h12, h1ge⟩ := example38Field₁_card_criticalCells
  have hle : ∀ σ ∈ example38Complex, σ.card ≤ 3 := fun σ hσ ↦ by
    rcases (mem_example38Complex_iff σ).mp hσ with ⟨_, h | h | h | h | h | h | h⟩ <;>
      have hc := Finset.card_le_card h <;> simp at hc <;> omega
  have hsum₁ : altCritSumField example38Complex example38Field₁ = 0 := by
    rw [altCritSumField_eq_sum_range example38Field₁ hle, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h10, h11, h12]
    norm_num
  have hsum₂ : altCritSumField example38Complex example38Field₂ = 0 := by
    rw [← altCritSumField_eq_of_birthDeathPair example38BirthDeath, hsum₁]
  exact ⟨birthDeathPair_sign_abs example38BirthDeath, hsum₁, hsum₂,
    bettiNumber_standardSuccSimplexBoundary_one_one ℚ,
    unique_morseFunction_quotient (standardSuccSimplexBoundary 1),
    connectedSpace_withUpperSet_discreteGradientField (standardSuccSimplexBoundary 1)⟩

attribute [nolint defsWithUnderscore]
  BirthDeathStep.toHomotopyEquiv BirthDeathSequence.toHomotopyEquiv discreteMorseHomotopyEquivBot
  morseHomologyIsoSimplicial morseHomologyLinearEquivSimplicial morseHomologyIsoSimplicialRat
  morseHomologyLinearEquivSimplicialRat morseHomologyIsoSimplicialInt
  morseHomologyLinearEquivSimplicialInt altCritSumField altCritSum MorseFunction dimMorseFunction
  IsBirthDeathTransitionStep TransitivelyConnected morseFunctionSetoid augMorseComplexOrderIso

end Papers.arxiv_2508_15736
