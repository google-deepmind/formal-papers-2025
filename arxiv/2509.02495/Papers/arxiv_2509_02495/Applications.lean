module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Mierzewski, "Probabilistically
   stable revision and comparative probability: a representation theorem and applications",
   arXiv:2509.02495 (v1), https://arxiv.org/abs/2509.02495. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02495.ComparativeCorollaries
public import Papers.arxiv_2509_02495.SelectionOrder

/-!
# Applications: Ratio Comparative Probability, Stability Modal Logics, and Simple Voting Games

Sections 5.1--5.4 of Krzysztof Mierzewski, *Probabilistically stable revision and comparative
probability: a representation theorem and applications* (`arXiv:2509.02495v1`).

## Main declarations

- `RatioRepresents`, `IsRatioRepresentable`, `IsRegularRatioRepresentable`, `SatisfiesRatioScott`,
  `SatisfiesBooleanScottT`, `SatisfiesBooleanRatioScott`,
  `IsConfigBalanced`, `isBalancedSeq_replicate_iff_isConfigBalanced`,
  `satisfiesBooleanScottT_iff_satisfiesScottT`,
  `satisfiesBooleanRatioScott_iff_satisfiesRatioScott`,
  `counterexample_ratioScott_not_booleanRatioScott`,
  `exists_regularRatioRepresentable_not_isRatioRepresentable`.
- `KBSFormula`, `kbs_valid_rm`, `kbs_valid_s4`, `kbs_valid_sm`, `TypFormula`, `sigmaDepth`,
  `typFormula_hasDepth_iff`, `not_typ_idempotent_nonRationalizableDist`.
- `SimpleVotingGame`, `IsQuotaRepresentable`, `blockingGame`,
  `exists_simultaneous_quota_blockingGame_iff`,
  `exists_simultaneous_quota_blockingGame_iff_satisfiesSelScott`,
  `isQuotaRepresentable_blockingGame`, `IsStablyDecisive`, `isStablyDecisive_stableRevisionOp`,
  `collegeCouncilOp_table`, `collegeCouncil_blockingGame_simultaneous_quota`,
  `not_isRepresentableSelection_two_thirds_collegeCouncilOp`.

## Source correspondence

- Section 5.1 (`main.tex:1539-1609`): ratio comparative probability and Boolean $t$-balancedness.
- Section 5.2 (`main.tex:1611-1645`): modal logic $\mathcal{L}_{\mathsf{KBS}}$, $\nabla$, depth.
- Sections 5.3--5.4 (`main.tex:1646-1733`): simple voting games, Lockean sets, College Council.

## Formalization Notes

- Section 5.1 (`main.tex:1547-1549, 1598-1608`): `SatisfiesBooleanScottT` and
  `SatisfiesBooleanRatioScott` follow `main.tex:1598-1605` verbatim (using `SelDomWeak σ` and
  `¬ rel (B i) (A i)` in the `false` branch). For selection dominance, `SelDomStrict` is
  unconditionally irreflexive, so `satisfiesBooleanScottT_iff_satisfiesScottT` holds with no
  extra hypotheses; for an arbitrary binary relation `rel`, `SatisfiesBooleanRatioScott` implies
  `SatisfiesRatioScott`, and the converse requires irreflexivity `∀ X, ¬ rel X X`
  (`satisfiesBooleanRatioScott_iff_satisfiesRatioScott`, refuted without irreflexivity at
  $p = 2, q = 1$ by `counterexample_ratioScott_not_booleanRatioScott`).
- Section 5.2 (`main.tex:1640-1642`): $\min\{n \in \mathbb{N} \mid \sigma^n(A) = A\}$ at
  `main.tex:1640` is $0$ at $n = 0$ and for $n \ge 1$ under `(S2)` holds iff $\sigma(A) = A$
  (`iterate_eq_self_iff_of_selS2`, `nonRationalizableDist_no_pos_iter_univ`); `main.tex:1642`
  characterizes $\min\{n \mid \sigma^{n+1}(A) = \sigma^n(A)\}$ (`sigmaDepth`,
  `typFormula_hasDepth_iff`).
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*}

private lemma isRegularProbDist_normalize [Fintype Ω] [Nonempty Ω] {m : Ω → ℝ}
    (hm : ∀ ω, 0 < m ω) : IsRegularProbDist (fun ω ↦ m ω / ∑ x : Ω, m x) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hZ : 0 < ∑ x : Ω, m x := Finset.sum_pos (fun x _ ↦ hm x) ⟨ω₀, Finset.mem_univ ω₀⟩
  rw [isRegularProbDist_iff, isProbDist_iff]
  exact ⟨⟨fun x ↦ (div_pos (hm x) hZ).le, by rw [← Finset.sum_div, div_self hZ.ne']⟩,
    fun x ↦ div_pos (hm x) hZ⟩

/-! ### Section 5.1: Ratio Comparative Probability and Boolean $t$-Balancedness -/

/-- A weight function $\mu$ $k$-represents `rel` if `rel A B` iff $k \cdot \mu(B) < \mu(A)$. -/
def RatioRepresents [Fintype Ω] (μ : Ω → ℝ) (k : ℝ) (rel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A B : Set Ω, rel A B ↔ k * eventProb μ B < eventProb μ A
lemma ratioRepresents_iff [Fintype Ω] {μ : Ω → ℝ} {k : ℝ} {rel : Set Ω → Set Ω → Prop} :
    RatioRepresents μ k rel ↔ ∀ A B : Set Ω, rel A B ↔ k * eventProb μ B < eventProb μ A := Iff.rfl
/-- An event relation `rel` is $k$-representable by a probability distribution. -/
def IsRatioRepresentable [Fintype Ω] (k : ℝ) (rel : Set Ω → Set Ω → Prop) : Prop :=
  ∃ μ : Ω → ℝ, IsProbDist μ ∧ RatioRepresents μ k rel
lemma isRatioRepresentable_iff [Fintype Ω] {k : ℝ} {rel : Set Ω → Set Ω → Prop} :
    IsRatioRepresentable k rel ↔ ∃ μ : Ω → ℝ, IsProbDist μ ∧ RatioRepresents μ k rel := Iff.rfl
/-- An event relation `rel` is $k$-representable by a regular probability distribution. -/
def IsRegularRatioRepresentable [Fintype Ω] (k : ℝ) (rel : Set Ω → Set Ω → Prop) : Prop :=
  ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ RatioRepresents μ k rel
lemma isRegularRatioRepresentable_iff [Fintype Ω] {k : ℝ} {rel : Set Ω → Set Ω → Prop} :
    IsRegularRatioRepresentable k rel ↔
      ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ RatioRepresents μ k rel := Iff.rfl
lemma IsRegularRatioRepresentable.isRatioRepresentable [Fintype Ω] {k : ℝ}
    {rel : Set Ω → Set Ω → Prop} (h : IsRegularRatioRepresentable k rel) :
    IsRatioRepresentable k rel := let ⟨μ, hμ, hrep⟩ := h; ⟨μ, hμ.isProbDist, hrep⟩
/-- Left multiplicity $l_b$ (`q` for `true`, `p` for `false`). -/
def leftMult (p q : ℕ) (b : Bool) : ℕ := if b then q else p
/-- Right multiplicity $r_b$ (`p` for `true`, `q` for `false`). -/
def rightMult (p q : ℕ) (b : Bool) : ℕ := if b then p else q
/-- Configuration-weighted balancedness $\mathbb{B}_t(f, A, B)$ (`main.tex:1577-1592`). -/
def IsConfigBalanced {n : ℕ} (p q : ℕ) (f : Fin n → Bool) (A B : Fin n → Set Ω) : Prop := by
  classical exact ∀ ω : Ω, (∑ i : Fin n, if ω ∈ A i then leftMult p q (f i) else 0) =
    ∑ i : Fin n, if ω ∈ B i then rightMult p q (f i) else 0
lemma isConfigBalanced_iff {n : ℕ} {p q : ℕ} {f : Fin n → Bool} {A B : Fin n → Set Ω}
    [∀ i ω, Decidable (ω ∈ A i)] [∀ i ω, Decidable (ω ∈ B i)] :
    IsConfigBalanced p q f A B ↔ ∀ ω : Ω,
      (∑ i : Fin n, if ω ∈ A i then leftMult p q (f i) else 0) =
        ∑ i : Fin n, if ω ∈ B i then rightMult p q (f i) else 0 := by
  unfold IsConfigBalanced; refine forall_congr' fun ω ↦ eq_iff_iff.mp (congrArg₂ Eq ?_ ?_) <;>
    (refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> rfl)
private lemma not_isConfigBalanced_of_bounds [Fintype Ω] {m : ℕ} (μ : Ω → ℝ) {p q : ℕ}
    {f : Fin (m + 1) → Bool} {A B : Fin (m + 1) → Set Ω}
    (hle : ∀ i, (rightMult p q (f i) : ℝ) * eventProb μ (B i) ≤
      (leftMult p q (f i) : ℝ) * eventProb μ (A i))
    (hlt : (rightMult p q (f (Fin.last m)) : ℝ) * eventProb μ (B (Fin.last m)) <
      (leftMult p q (f (Fin.last m)) : ℝ) * eventProb μ (A (Fin.last m))) :
    ¬ IsConfigBalanced p q f A B := by
  classical
  rw [isConfigBalanced_iff]; intro hcfg
  have key : ∀ (w : Bool → ℕ) (S : Fin (m + 1) → Set Ω), (∑ i, (w (f i) : ℝ) * eventProb μ (S i)) =
      ∑ ω : Ω, ((∑ i, if ω ∈ S i then w (f i) else 0 : ℕ) : ℝ) * μ ω := fun w S ↦ by
    simp_rw [eventProb_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have heq := (key (leftMult p q) A).trans
    ((Finset.sum_congr rfl fun ω _ ↦ by rw [hcfg ω]).trans (key (rightMult p q) B).symm)
  linarith [Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨Fin.last m, Finset.mem_univ _, hlt⟩]
/-- Left replicated sequence of length $n(p + q)$ padded with $\emptyset$ (`main.tex:1577`). -/
def replicateLeft {n : ℕ} (p q : ℕ) (f : Fin n → Bool) (A : Fin n → Set Ω)
    (idx : Fin (n * (p + q))) : Set Ω :=
  let pair := finProdFinEquiv.symm idx; if pair.2.1 < leftMult p q (f pair.1) then A pair.1 else ∅
/-- Right replicated sequence of length $n(p + q)$ padded with $\emptyset$ (`main.tex:1577`). -/
def replicateRight {n : ℕ} (p q : ℕ) (f : Fin n → Bool) (B : Fin n → Set Ω)
    (idx : Fin (n * (p + q))) : Set Ω :=
  let pair := finProdFinEquiv.symm idx; if pair.2.1 < rightMult p q (f pair.1) then B pair.1 else ∅
private lemma card_lt_of_le {M c : ℕ} (hc : c ≤ M) :
    (Finset.univ.filter (fun j : Fin M ↦ j.1 < c)).card = c := by
  rw [← Fintype.card_coe]; refine (Fintype.card_congr ?_).trans (Fintype.card_fin c)
  exact { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.trans_le hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl }
/-- Equivalence between `IsBalancedSeq` of replicated sequences and `IsConfigBalanced`. -/
theorem isBalancedSeq_replicate_iff_isConfigBalanced {n : ℕ} (p q : ℕ) (f : Fin n → Bool)
    (A B : Fin n → Set Ω) :
    IsBalancedSeq (replicateLeft p q f A) (replicateRight p q f B) ↔
      IsConfigBalanced p q f A B := by
  classical
  have occ_rep : ∀ (w : Bool → ℕ) (hw : ∀ b, w b ≤ p + q) (S : Fin n → Set Ω) (ω : Ω),
      occCount (fun idx : Fin (n * (p + q)) ↦ let pair := finProdFinEquiv.symm idx
        if pair.2.1 < w (f pair.1) then S pair.1 else ∅) ω =
      ∑ i : Fin n, if ω ∈ S i then w (f i) else 0 := fun w hw S ω ↦ by
    rw [occCount_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Equiv.symm_apply_apply]
    by_cases hω : ω ∈ S i
    · have hflt : (∑ j : Fin (p + q), if ω ∈ (if j.1 < w (f i) then S i else ∅) then 1 else 0) =
          (Finset.univ.filter (fun j : Fin (p + q) ↦ j.1 < w (f i))).card := by
        rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j.1 < w (f i) <;> simp [hj, hω]
      rw [hflt, card_lt_of_le (hw (f i))]; simp [hω]
    · simp only [hω, ↓reduceIte]; exact Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j.1 < w (f i) <;> simp [hj, hω]
  rw [isBalancedSeq_iff, isConfigBalanced_iff]; refine forall_congr' fun ω ↦ ?_
  unfold replicateLeft replicateRight
  rw [occ_rep (leftMult p q) (fun b ↦ by cases b <;> dsimp [leftMult] <;> omega) A ω,
    occ_rep (rightMult p q) (fun b ↦ by cases b <;> dsimp [rightMult] <;> omega) B ω]

/-- Ratio $(p, q)$-balancedness $A \equiv^k_0 B$ ($k = p / q \ge 1$, `main.tex:1549`). -/
def IsRatioBalanced {n : ℕ} (rel : Set Ω → Set Ω → Prop) (p q : ℕ) (A B : Fin n → Set Ω) : Prop :=
  by classical exact ∀ ω : Ω,
    q * (∑ i, if ω ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
      p * (∑ i, if ω ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0) =
    p * (∑ i, if ω ∈ B i ∧ rel (A i) (B i) then 1 else 0) +
      q * (∑ i, if ω ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0)
/-- The ratio cancellation axiom `(Scott[k])` for $k = p / q$ (`main.tex:1547`). -/
def SatisfiesRatioScott (rel : Set Ω → Set Ω → Prop) (p q : ℕ) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), IsRatioBalanced rel p q A B →
    (∀ i, i < Fin.last m → rel (A i) (B i) ∨ ¬ rel (B i) (A i)) →
    ¬ rel (A (Fin.last m)) (B (Fin.last m))
lemma satisfiesRatioScott_iff {rel : Set Ω → Set Ω → Prop} {p q : ℕ} :
    SatisfiesRatioScott rel p q ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), IsRatioBalanced rel p q A B →
        (∀ i, i < Fin.last m → rel (A i) (B i) ∨ ¬ rel (B i) (A i)) →
        ¬ rel (A (Fin.last m)) (B (Fin.last m)) := Iff.rfl
/-- The Boolean cancellation scheme `(S[t])` (`main.tex:1598`) for selection dominance. -/
def SatisfiesBooleanScottT (σ : Set Ω → Set Ω) (p q : ℕ) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool), f (Fin.last m) = true →
    (∀ i, if f i then SelDomStrict σ (A i) (B i) else SelDomWeak σ (A i) (B i)) →
    ¬ IsConfigBalanced p q f A B
lemma satisfiesBooleanScottT_iff {σ : Set Ω → Set Ω} {p q : ℕ} :
    SatisfiesBooleanScottT σ p q ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool), f (Fin.last m) = true →
        (∀ i, if f i then SelDomStrict σ (A i) (B i) else SelDomWeak σ (A i) (B i)) →
        ¬ IsConfigBalanced p q f A B := Iff.rfl
/-- The Boolean cancellation scheme `(S[t])` for a comparative ratio relation `rel`. -/
def SatisfiesBooleanRatioScott (rel : Set Ω → Set Ω → Prop) (p q : ℕ) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool), f (Fin.last m) = true →
    (∀ i, if f i then rel (A i) (B i) else ¬ rel (B i) (A i)) →
    ¬ IsConfigBalanced p q f A B
lemma satisfiesBooleanRatioScott_iff {rel : Set Ω → Set Ω → Prop} {p q : ℕ} :
    SatisfiesBooleanRatioScott rel p q ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool), f (Fin.last m) = true →
        (∀ i, if f i then rel (A i) (B i) else ¬ rel (B i) (A i)) →
        ¬ IsConfigBalanced p q f A B := Iff.rfl
private lemma configSum_eq_weightedOcc {n : ℕ} (sp wp : Set Ω → Set Ω → Prop) (u v : ℕ)
    (A B S : Fin n → Set Ω) (f : Fin n → Bool)
    (hf : ∀ i, if f i then sp (A i) (B i) else ¬ sp (A i) (B i) ∧ wp (A i) (B i)) (ω : Ω)
    [∀ i, Decidable (ω ∈ S i)] [∀ i, Decidable (sp (A i) (B i))] [∀ i, Decidable (wp (A i) (B i))] :
    (∑ i : Fin n, if ω ∈ S i then (if f i then u else v) else 0) =
      u * (∑ i : Fin n, if ω ∈ S i ∧ sp (A i) (B i) then 1 else 0) +
      v * (∑ i : Fin n, if ω ∈ S i ∧ ¬ sp (A i) (B i) ∧ wp (A i) (B i) then 1 else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hf i; cases hfi : f i <;> simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hi <;>
    (by_cases hω : ω ∈ S i <;> simp_all)
/-- Equivalence between `IsConfigBalanced` and `IsTBalanced` under a matching profile. -/
theorem isConfigBalanced_iff_isTBalanced {n : ℕ} (σ : Set Ω → Set Ω) (p q : ℕ)
    (A B : Fin n → Set Ω) (f : Fin n → Bool)
    (hf : ∀ i : Fin n, if f i then SelDomStrict σ (A i) (B i)
      else ¬ SelDomStrict σ (A i) (B i) ∧ SelDomWeak σ (A i) (B i)) :
    IsConfigBalanced p q f A B ↔ IsTBalanced σ p q A B := by
  classical
  rw [isConfigBalanced_iff, isTBalanced_iff]; refine forall_congr' fun ω ↦ ?_
  rw [occStrictA_def, occWeakA_def, occStrictB_def, occWeakB_def,
    ← configSum_eq_weightedOcc (SelDomStrict σ) (SelDomWeak σ) q p A B A f hf ω,
    ← configSum_eq_weightedOcc (SelDomStrict σ) (SelDomWeak σ) p q A B B f hf ω]; rfl
private lemma booleanScott_to_scott (sp wp : Set Ω → Set Ω → Prop) (p q : ℕ)
    (bal : ∀ {n}, (Fin n → Set Ω) → (Fin n → Set Ω) → Prop)
    (hiff : ∀ {m : ℕ} (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool),
      (∀ i, if f i then sp (A i) (B i) else ¬ sp (A i) (B i) ∧ wp (A i) (B i)) →
      (IsConfigBalanced p q f A B ↔ bal A B))
    (hB : ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool), f (Fin.last m) = true →
      (∀ i, if f i then sp (A i) (B i) else wp (A i) (B i)) → ¬ IsConfigBalanced p q f A B) :
    ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), bal A B →
      (∀ i, i < Fin.last m → sp (A i) (B i) ∨ wp (A i) (B i)) →
      ¬ sp (A (Fin.last m)) (B (Fin.last m)) := by
  classical
  intro m A B hbal hdom hlast
  let f : Fin (m + 1) → Bool := fun i ↦ decide (sp (A i) (B i))
  have hf : ∀ i, if f i then sp (A i) (B i) else ¬ sp (A i) (B i) ∧ wp (A i) (B i) := fun i ↦ by
    by_cases hs : sp (A i) (B i)
    · simp [f, hs]
    · simp [f, hs,
        ((lt_or_eq_of_le (Fin.le_last i)).elim (hdom i) fun h ↦ h ▸ Or.inl hlast).resolve_left hs]
  refine hB m A B f (decide_eq_true hlast) (fun i ↦ ?_) ((hiff A B f hf).mpr hbal)
  have hi := hf i; cases hfi : f i <;> simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  exacts [hi.2, hi]
private lemma booleanScott_of_scott (sp wp : Set Ω → Set Ω → Prop) (p q : ℕ)
    (bal : ∀ {n}, (Fin n → Set Ω) → (Fin n → Set Ω) → Prop)
    (hdiag : ∀ X Y : Set Ω, sp X Y → wp X Y → (¬ sp X X ∧ wp X X) ∧ (¬ sp Y Y ∧ wp Y Y))
    (hiff : ∀ {m : ℕ} (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool),
      (∀ i, if f i then sp (A i) (B i) else ¬ sp (A i) (B i) ∧ wp (A i) (B i)) →
      (IsConfigBalanced p q f A B ↔ bal A B))
    (hS : ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), bal A B →
      (∀ i, i < Fin.last m → sp (A i) (B i) ∨ wp (A i) (B i)) →
      ¬ sp (A (Fin.last m)) (B (Fin.last m))) :
    ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool), f (Fin.last m) = true →
      (∀ i, if f i then sp (A i) (B i) else wp (A i) (B i)) → ¬ IsConfigBalanced p q f A B := by
  classical
  intro m A B f hflast hf hcfg
  let entries (i : Fin m) : List (Set Ω × Set Ω × Bool) :=
    let j := i.castSucc
    if f j then [(A j, B j, true)]
    else if sp (A j) (B j) then [(A j, B j, true), (A j, A j, false), (B j, B j, false)]
    else [(A j, B j, false)]
  let pref : List (Set Ω × Set Ω × Bool) := (List.finRange m).flatMap entries
  let all : List (Set Ω × Set Ω × Bool) := pref ++ [(A (Fin.last m), B (Fin.last m), true)]
  have hall_len : all.length = pref.length + 1 := by simp [all]
  let A' : Fin (pref.length + 1) → Set Ω := fun k ↦ (all[k.1]'(k.2.trans_eq hall_len.symm)).1
  let B' : Fin (pref.length + 1) → Set Ω := fun k ↦ (all[k.1]'(k.2.trans_eq hall_len.symm)).2.1
  let f' : Fin (pref.length + 1) → Bool := fun k ↦ (all[k.1]'(k.2.trans_eq hall_len.symm)).2.2
  have hlast_sp : sp (A (Fin.last m)) (B (Fin.last m)) := by simpa [hflast] using hf (Fin.last m)
  have hall_mem : ∀ x ∈ all, if x.2.2 then sp x.1 x.2.1 else ¬ sp x.1 x.2.1 ∧ wp x.1 x.2.1 := by
    intro x hx
    rcases List.mem_append.mp hx with hpref | hlast_mem
    · obtain ⟨i, _, hxi⟩ := List.mem_flatMap.mp hpref
      have hi := hf i.castSucc
      dsimp only [entries] at hxi
      cases hfi : f i.castSucc
      · simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hi hxi
        by_cases hsp : sp (A i.castSucc) (B i.castSucc)
        · simp only [hsp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxi
          obtain ⟨hX, hY⟩ := hdiag _ _ hsp hi
          rcases hxi with rfl | rfl | rfl <;> simp [hsp, hX, hY]
        · simp only [hsp, ↓reduceIte, List.mem_singleton] at hxi
          subst hxi; simp [hsp, hi]
      · simp only [hfi, ↓reduceIte, List.mem_singleton] at hxi
        subst hxi; simpa [hfi] using hi
    · rw [List.mem_singleton.mp hlast_mem]; exact hlast_sp
  have hf' : ∀ k, if f' k then sp (A' k) (B' k) else ¬ sp (A' k) (B' k) ∧ wp (A' k) (B' k) :=
    fun k ↦ hall_mem _ (List.getElem_mem _)
  have hcfg' : IsConfigBalanced p q f' A' B' := by
    rw [isConfigBalanced_iff] at hcfg ⊢
    intro ω
    let lTerm (X : Set Ω) (b : Bool) : ℕ := if ω ∈ X then leftMult p q b else 0
    let rTerm (Y : Set Ω) (b : Bool) : ℕ := if ω ∈ Y then rightMult p q b else 0
    have hpref_sum : ∃ C : ℕ,
        (pref.map fun x ↦ lTerm x.1 x.2.2).sum =
          ((List.finRange m).map fun i ↦ lTerm (A i.castSucc) (f i.castSucc)).sum + C ∧
        (pref.map fun x ↦ rTerm x.2.1 x.2.2).sum =
          ((List.finRange m).map fun i ↦ rTerm (B i.castSucc) (f i.castSucc)).sum + C := by
      have hind : ∀ L : List (Fin m), ∃ C : ℕ,
          ((L.flatMap entries).map fun x ↦ lTerm x.1 x.2.2).sum =
            (L.map fun i ↦ lTerm (A i.castSucc) (f i.castSucc)).sum + C ∧
          ((L.flatMap entries).map fun x ↦ rTerm x.2.1 x.2.2).sum =
            (L.map fun i ↦ rTerm (B i.castSucc) (f i.castSucc)).sum + C := by
        intro L; induction L with
        | nil => exact ⟨0, by simp⟩
        | cons i L ih =>
          obtain ⟨C, ihL, ihR⟩ := ih
          have hent : ∃ c : ℕ,
              ((entries i).map fun x ↦ lTerm x.1 x.2.2).sum =
                lTerm (A i.castSucc) (f i.castSucc) + c ∧
              ((entries i).map fun x ↦ rTerm x.2.1 x.2.2).sum =
                rTerm (B i.castSucc) (f i.castSucc) + c := by
            dsimp only [entries]
            cases hfi : f i.castSucc
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hsp : sp (A i.castSucc) (B i.castSucc)
              · simp only [hsp, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil, add_zero]
                refine ⟨(if ω ∈ A i.castSucc then q else 0) +
                  (if ω ∈ B i.castSucc then p else 0), ?_, ?_⟩ <;>
                · dsimp [lTerm, rTerm, leftMult, rightMult]
                  split_ifs <;> omega
              · simp [hsp, lTerm, rTerm]
            · simp [lTerm, rTerm]
          obtain ⟨c, hcl, hcr⟩ := hent
          refine ⟨c + C, ?_, ?_⟩ <;>
          · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ihL, ihR, hcl, hcr]; omega
      exact hind (List.finRange m)
    obtain ⟨C, hCL, hCR⟩ := hpref_sum
    have hsum_eq : ∀ {k : ℕ} (g : Fin k → ℕ),
        (∑ i : Fin k, g i) = ((List.finRange k).map g).sum := fun g ↦ by
      rw [← Fin.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]; rfl
    have hL_all : (∑ k : Fin (pref.length + 1), lTerm (A' k) (f' k)) =
        (all.map fun x ↦ lTerm x.1 x.2.2).sum := by
      rw [← Fin.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hall_len]) fun j hj _ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_map]
    have hR_all : (∑ k : Fin (pref.length + 1), rTerm (B' k) (f' k)) =
        (all.map fun x ↦ rTerm x.2.1 x.2.2).sum := by
      rw [← Fin.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hall_len]) fun j hj _ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_map]
    have hω := hcfg ω
    change (∑ i : Fin (m + 1), lTerm (A i) (f i)) =
      ∑ i : Fin (m + 1), rTerm (B i) (f i) at hω
    rw [Fin.sum_univ_castSucc, hsum_eq (fun i : Fin m ↦ lTerm (A i.castSucc) (f i.castSucc)),
      Fin.sum_univ_castSucc, hsum_eq (fun i : Fin m ↦ rTerm (B i.castSucc) (f i.castSucc))] at hω
    change (∑ k : Fin (pref.length + 1), lTerm (A' k) (f' k)) =
      ∑ k : Fin (pref.length + 1), rTerm (B' k) (f' k)
    rw [hL_all, hR_all]
    simp only [all, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hCL, hCR]
    have hlastL : lTerm (A (Fin.last m)) true = lTerm (A (Fin.last m)) (f (Fin.last m)) := by
      rw [hflast]
    have hlastR : rTerm (B (Fin.last m)) true = rTerm (B (Fin.last m)) (f (Fin.last m)) := by
      rw [hflast]
    rw [hlastL, hlastR]; omega
  refine hS pref.length A' B' ((hiff A' B' f' hf').mp hcfg') (fun k _ ↦ ?_) ?_
  · have hk := hf' k; cases hfk : f' k <;> simp only [hfk, Bool.false_eq_true, ↓reduceIte] at hk
    exacts [Or.inr hk.2, Or.inl hk]
  · have hlast_get : all[pref.length]'(by simp [all]) =
        (A (Fin.last m), B (Fin.last m), true) := by simp [all]
    change sp (all[pref.length]'(by simp [all])).1 (all[pref.length]'(by simp [all])).2.1
    rw [hlast_get]; exact hlast_sp
/-- Exact equivalence between Boolean `(S[t])` and `SatisfiesScottT`. -/
theorem satisfiesBooleanScottT_iff_satisfiesScottT (σ : Set Ω → Set Ω) (p q : ℕ) :
    SatisfiesBooleanScottT σ p q ↔ SatisfiesScottT σ p q := by
  unfold SatisfiesBooleanScottT; rw [satisfiesScottT_iff]; simp_rw [selDomStar_iff]
  refine ⟨booleanScott_to_scott (SelDomStrict σ) (SelDomWeak σ) p q
      (fun A B ↦ IsTBalanced σ p q A B)
      (fun A B f hf ↦ isConfigBalanced_iff_isTBalanced σ p q A B f hf),
    booleanScott_of_scott (SelDomStrict σ) (SelDomWeak σ) p q (fun A B ↦ IsTBalanced σ p q A B)
      (fun X Y ⟨a, ha, _⟩ ⟨b, hb, _⟩ ↦ ?_)
      (fun A B f hf ↦ isConfigBalanced_iff_isTBalanced σ p q A B f hf)⟩
  subst ha hb
  exact ⟨⟨selDomStrict_irrefl σ {a}, ⟨a, rfl, fun hd ↦ (selStateDom_iff.mp hd).1 rfl⟩⟩,
    ⟨selDomStrict_irrefl σ {b}, ⟨b, rfl, fun hd ↦ (selStateDom_iff.mp hd).1 rfl⟩⟩⟩
private lemma isConfigBalanced_iff_isRatioBalanced {m : ℕ} (rel : Set Ω → Set Ω → Prop)
    (p q : ℕ) (A B : Fin (m + 1) → Set Ω) (f : Fin (m + 1) → Bool)
    (hf : ∀ i, if f i then rel (A i) (B i) else ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i)) :
    IsConfigBalanced p q f A B ↔ IsRatioBalanced rel p q A B := by
  classical
  rw [isConfigBalanced_iff]; unfold IsRatioBalanced; refine forall_congr' fun ω ↦ ?_
  rw [← configSum_eq_weightedOcc rel (fun X Y ↦ ¬ rel Y X) q p A B A f hf ω,
    ← configSum_eq_weightedOcc rel (fun X Y ↦ ¬ rel Y X) p q A B B f hf ω]; rfl
/-- Boolean `(S[t])` for `rel` unconditionally implies `SatisfiesRatioScott`. -/
theorem SatisfiesBooleanRatioScott.satisfiesRatioScott {rel : Set Ω → Set Ω → Prop} {p q : ℕ}
    (hB : SatisfiesBooleanRatioScott rel p q) : SatisfiesRatioScott rel p q :=
  booleanScott_to_scott rel (fun X Y ↦ ¬ rel Y X) p q (fun A B ↦ IsRatioBalanced rel p q A B)
    (fun A B f hf ↦ isConfigBalanced_iff_isRatioBalanced rel p q A B f hf) hB
/-- Equivalence between Boolean `(S[t])` for an irreflexive relation `rel` and
`SatisfiesRatioScott`. -/
theorem satisfiesBooleanRatioScott_iff_satisfiesRatioScott (rel : Set Ω → Set Ω → Prop)
    (p q : ℕ) (hirr : ∀ X : Set Ω, ¬ rel X X) :
    SatisfiesBooleanRatioScott rel p q ↔ SatisfiesRatioScott rel p q :=
  ⟨SatisfiesBooleanRatioScott.satisfiesRatioScott,
    booleanScott_of_scott rel (fun X Y ↦ ¬ rel Y X) p q (fun A B ↦ IsRatioBalanced rel p q A B)
      (fun X Y _ _ ↦ ⟨⟨hirr X, hirr X⟩, ⟨hirr Y, hirr Y⟩⟩)
      (fun A B f hf ↦ isConfigBalanced_iff_isRatioBalanced rel p q A B f hf)⟩
/-- Probabilistic soundness of Boolean `(S[t])` for `k = p / q` (`0 < q`). -/
theorem satisfiesBooleanRatioScott_of_ratioRepresents [Fintype Ω] {μ : Ω → ℝ} {p q : ℕ}
    {rel : Set Ω → Set Ω → Prop} (hq : 0 < q) (hrep : RatioRepresents μ ((p : ℝ) / q) rel) :
    SatisfiesBooleanRatioScott rel p q := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  intro m A B f hflast hf; refine not_isConfigBalanced_of_bounds μ (fun i ↦ ?_) ?_
  · have hi := hf i; cases hfi : f i <;> simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hi
    · have h := not_lt.mp ((hrep (B i) (A i)).not.mp hi)
      rw [div_mul_eq_mul_div, le_div_iff₀ hqR] at h; dsimp [leftMult, rightMult]; linarith
    · have h := (hrep (A i) (B i)).mp hi
      rw [div_mul_eq_mul_div, div_lt_iff₀ hqR] at h; dsimp [leftMult, rightMult]; linarith
  · have h := (hrep _ _).mp (by simpa [hflast] using hf (Fin.last m))
    rw [div_mul_eq_mul_div, div_lt_iff₀ hqR] at h; rw [hflast]
    dsimp [leftMult, rightMult]; linarith
/-- Probabilistic soundness of `(Scott[k])` for $k = p / q$ (`0 < q`). -/
theorem satisfiesRatioScott_of_ratioRepresents [Fintype Ω] {μ : Ω → ℝ} {p q : ℕ}
    {rel : Set Ω → Set Ω → Prop} (hq : 0 < q) (hrep : RatioRepresents μ ((p : ℝ) / q) rel) :
    SatisfiesRatioScott rel p q :=
  (satisfiesBooleanRatioScott_of_ratioRepresents hq hrep).satisfiesRatioScott
/-- Counterexample on `Fin 2` ($p = 2$, $q = 1$) showing that without irreflexivity
($\forall X,\, \neg \text{rel } X\, X$), `SatisfiesRatioScott rel 2 1` does not entail
`SatisfiesBooleanRatioScott rel 2 1`. -/
theorem counterexample_ratioScott_not_booleanRatioScott :
    ∃ rel : Set (Fin 2) → Set (Fin 2) → Prop,
      SatisfiesRatioScott rel 2 1 ∧ ¬ SatisfiesBooleanRatioScott rel 2 1 := by
  classical
  let rel : Set (Fin 2) → Set (Fin 2) → Prop := fun X Y ↦
    let a0 := (0 : Fin 2) ∈ X; let a1 := (1 : Fin 2) ∈ X
    let b0 := (0 : Fin 2) ∈ Y; let b1 := (1 : Fin 2) ∈ Y
    (a0 ∧ ¬ a1 ∧ ¬ b0 ∧ b1) ∨ (a0 ∧ a1 ∧ b0 ∧ ¬ b1) ∨ (a0 ∧ ¬ a1 ∧ b0 ∧ ¬ b1) ∨
      (¬ a0 ∧ a1 ∧ ¬ b0 ∧ b1) ∨ (a0 ∧ a1 ∧ b0 ∧ b1) ∨ (¬ a0 ∧ ¬ a1 ∧ (b0 ∨ b1)) ∨
      (¬ a0 ∧ a1 ∧ b0 ∧ b1)
  refine ⟨rel, fun m A B hbal hdom hlast ↦ ?_, fun hB ↦ ?_⟩
  · have hdom_all : ∀ i : Fin (m + 1), rel (A i) (B i) ∨ ¬ rel (B i) (A i) := fun i ↦
      (lt_or_eq_of_le (Fin.le_last i)).elim (hdom i) fun h ↦ h ▸ Or.inl hlast
    have hle_all : ∀ i : Fin (m + 1),
        (if (0 : Fin 2) ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
          (if (1 : Fin 2) ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
          2 * ((if (0 : Fin 2) ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0) +
            (if (1 : Fin 2) ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0)) ≤
        2 * ((if (0 : Fin 2) ∈ B i ∧ rel (A i) (B i) then 1 else 0) +
            (if (1 : Fin 2) ∈ B i ∧ rel (A i) (B i) then 1 else 0)) +
          ((if (0 : Fin 2) ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0) +
            (if (1 : Fin 2) ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0)) ∧
        ((if (0 : Fin 2) ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
          (if (1 : Fin 2) ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
          2 * ((if (0 : Fin 2) ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0) +
            (if (1 : Fin 2) ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0)) =
        2 * ((if (0 : Fin 2) ∈ B i ∧ rel (A i) (B i) then 1 else 0) +
            (if (1 : Fin 2) ∈ B i ∧ rel (A i) (B i) then 1 else 0)) +
          ((if (0 : Fin 2) ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0) +
            (if (1 : Fin 2) ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0)) →
          ((¬ (0 : Fin 2) ∈ A i ∧ ¬ (1 : Fin 2) ∈ A i ∧ ¬ (0 : Fin 2) ∈ B i ∧
              ¬ (1 : Fin 2) ∈ B i) ∨
            ((0 : Fin 2) ∈ A i ∧ (1 : Fin 2) ∈ A i ∧ (0 : Fin 2) ∈ B i ∧
              ¬ (1 : Fin 2) ∈ B i))) := fun i ↦ by
      have hi := hdom_all i
      by_cases ha0 : (0 : Fin 2) ∈ A i <;> by_cases ha1 : (1 : Fin 2) ∈ A i <;>
        by_cases hb0 : (0 : Fin 2) ∈ B i <;> by_cases hb1 : (1 : Fin 2) ∈ B i <;>
        simp [rel, ha0, ha1, hb0, hb1] at hi ⊢
    have h0 := hbal 0; have h1 := hbal 1
    have hsum : ∑ i : Fin (m + 1),
        ((if (0 : Fin 2) ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
          (if (1 : Fin 2) ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
          2 * ((if (0 : Fin 2) ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0) +
            (if (1 : Fin 2) ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0))) =
        ∑ i : Fin (m + 1),
        (2 * ((if (0 : Fin 2) ∈ B i ∧ rel (A i) (B i) then 1 else 0) +
            (if (1 : Fin 2) ∈ B i ∧ rel (A i) (B i) then 1 else 0)) +
          ((if (0 : Fin 2) ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0) +
            (if (1 : Fin 2) ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0))) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
    have heq_each : ∀ i : Fin (m + 1),
        (¬ (0 : Fin 2) ∈ A i ∧ ¬ (1 : Fin 2) ∈ A i ∧ ¬ (0 : Fin 2) ∈ B i ∧
          ¬ (1 : Fin 2) ∈ B i) ∨
        ((0 : Fin 2) ∈ A i ∧ (1 : Fin 2) ∈ A i ∧ (0 : Fin 2) ∈ B i ∧
          ¬ (1 : Fin 2) ∈ B i) := fun i ↦ by
      refine (hle_all i).2 ?_
      by_contra hne
      have hlt := lt_of_le_of_ne (hle_all i).1 hne
      have := Finset.sum_lt_sum (fun j _ ↦ (hle_all j).1) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have h1_lt : ∑ i : Fin (m + 1),
        (2 * (if (1 : Fin 2) ∈ B i ∧ rel (A i) (B i) then 1 else 0) +
          (if (1 : Fin 2) ∈ B i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0)) <
        ∑ i : Fin (m + 1),
        ((if (1 : Fin 2) ∈ A i ∧ rel (A i) (B i) then 1 else 0) +
          2 * (if (1 : Fin 2) ∈ A i ∧ ¬ rel (A i) (B i) ∧ ¬ rel (B i) (A i) then 1 else 0)) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨Fin.last m, Finset.mem_univ _, ?_⟩
      · rcases heq_each i with ⟨ha0, ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb0, hb1⟩ <;>
          simp [rel, ha0, ha1, hb0, hb1]
      · rcases heq_each (Fin.last m) with ⟨ha0, ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb0, hb1⟩
        · exfalso; simp [rel, ha0, ha1, hb0, hb1] at hlast
        · simp [rel, ha0, ha1, hb0, hb1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1_lt
    simp only [one_mul] at h1; linarith
  · let A : Fin 3 → Set (Fin 2) := ![{0}, {0, 1}, {0}]
    let B : Fin 3 → Set (Fin 2) := ![{1}, {0}, {0}]
    let f : Fin 3 → Bool := ![false, true, true]
    refine hB 2 A B f rfl (fun i ↦ ?_) ?_
    · fin_cases i <;> simp [A, B, f, rel]
    · rw [isConfigBalanced_iff]; intro ω
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases ω <;> simp [A, B, f, leftMult, rightMult]

/-- **Corollary (`main.tex:1558`).** Whenever $1 \le k < q$, there exists a regularly
$k$-representable comparative probability relation on a finite state space that is not
$q$-representable. -/
theorem exists_regularRatioRepresentable_not_isRatioRepresentable {k q : ℝ} (hk1 : 1 ≤ k)
    (hkq : k < q) : ∃ (N : ℕ) (rel : Set (Fin N) → Set (Fin N) → Prop),
      IsRegularRatioRepresentable k rel ∧ ¬ IsRatioRepresentable q rel := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1; have hq_pos : 0 < q := hk_pos.trans hkq
  let s : ℝ := (k + q) / 2; let δ : ℝ := q / s - 1
  have hks : k < s := by dsimp [s]; linarith
  have hs_pos : 0 < s := hk_pos.trans hks
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hs_pos).mpr (by dsimp [s]; linarith))
  obtain ⟨d, hd⟩ := exists_nat_gt ((3 * s) / (k * δ))
  have hsd : s ≤ s ^ (d + 1) := by
    rw [pow_succ']; exact le_mul_of_one_le_right hs_pos.le (one_le_pow₀ (by linarith))
  have hdiv_gap : s ^ (d + 1) / k + 2 < q ^ d := by
    have hd_mul := (div_lt_iff₀ (mul_pos hk_pos hδ)).mp hd
    have hb := mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) d) hk_pos.le
    have h1 : 3 * s < k * q ^ d / s ^ d := by
      rw [mul_div_assoc, ← div_pow, show q / s = 1 + δ by dsimp [δ]; ring]; linarith
    have h2 : 3 * s ^ (d + 1) < k * q ^ d := by
      have := (lt_div_iff₀ (pow_pos hs_pos d)).mp h1; rw [pow_succ']; linarith
    have h3 : (s ^ (d + 1) + 2 * k) / k < q ^ d := (div_lt_iff₀ hk_pos).mpr (by linarith)
    rwa [add_div, mul_div_cancel_right₀ _ hk_pos.ne'] at h3
  let n : ℕ := ⌊s ^ (d + 1) / k⌋₊ + 1
  have hn2 : 2 ≤ n := Nat.succ_le_succ
    (Nat.le_floor (by simpa using (one_le_div hk_pos).mpr (by linarith)))
  have hn_eq : (n : ℝ) = (⌊s ^ (d + 1) / k⌋₊ : ℝ) + 1 := by
    change ((⌊s ^ (d + 1) / k⌋₊ + 1 : ℕ) : ℝ) = _; push_cast; rfl
  have hsn : s ^ (d + 1) < (n : ℝ) * k :=
    (div_lt_iff₀ hk_pos).mp (hn_eq ▸ Nat.lt_floor_add_one _)
  have hnq : (n : ℝ) < q ^ d := by
    linarith [Nat.floor_le (div_nonneg (pow_nonneg hs_pos.le (d + 1)) hk_pos.le)]
  let e : Fin (d + 1) ⊕ Fin n ≃ Fin (d + 1 + n) := finSumFinEquiv
  let w : Fin (d + 1 + n) → ℝ := fun x ↦ match e.symm x with | .inl r => s ^ (r.1 + 1) | .inr _ => 1
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by
    dsimp only [w]; cases e.symm x <;> [exact pow_pos hs_pos _; exact one_pos]
  have _ : Nonempty (Fin (d + 1 + n)) := ⟨e (.inl 0)⟩
  have hZ_pos : 0 < ∑ x, w x := Finset.sum_pos (fun x _ ↦ hw_pos x) ⟨e (.inl 0), Finset.mem_univ _⟩
  let rel : Set (Fin (d + 1 + n)) → Set (Fin (d + 1 + n)) → Prop :=
    fun A B ↦ k * eventProb w B < eventProb w A
  refine ⟨d + 1 + n, rel, ⟨fun x ↦ w x / ∑ y, w y, isRegularProbDist_normalize hw_pos, fun A B ↦ by
    dsimp only [rel]; rw [eventProb_div_const, eventProb_div_const, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hZ_pos]⟩, ?_⟩
  rintro ⟨ν, hν, hrep⟩
  let b : Fin (d + 1) → Fin (d + 1 + n) := fun r ↦ e (.inl r)
  let c : Fin n → Fin (d + 1 + n) := fun j ↦ e (.inr j); let C := Set.range c
  have sum_C : ∀ f : Fin (d + 1 + n) → ℝ, eventProb f C = ∑ j : Fin n, f (c j) := fun f ↦ by
    classical
    rw [eventProb_def, ← e.sum_comp, Fintype.sum_sum_type]
    have h1 : ∀ r : Fin (d + 1), e (.inl r) ∉ C := fun r ⟨j, hj⟩ ↦ by cases e.injective hj
    simp [h1, show ∀ j : Fin n, e (.inr j) ∈ C from fun j ↦ ⟨j, rfl⟩, c]
  have hbc : ∀ j : Fin n, rel {b 0} {c j} := fun j ↦ by
    dsimp [rel]; simp only [eventProb_singleton, w, b, c, Equiv.symm_apply_apply]; simp; linarith
  have hbb : ∀ (r : ℕ) (hr : r < d), rel {b ⟨r + 1, by omega⟩} {b ⟨r, by omega⟩} := fun r hr ↦ by
    dsimp [rel]; simp only [eventProb_singleton, w, b, Equiv.symm_apply_apply, pow_succ' s (r + 1)]
    exact mul_lt_mul_of_pos_right hks (pow_pos hs_pos (r + 1))
  have hnot_top : ¬ rel {b ⟨d, by omega⟩} C := by
    dsimp [rel]; rw [not_lt, eventProb_singleton, sum_C w]; simp [w, b, c]; linarith
  have hν_chain : ∀ (r : ℕ) (hr : r ≤ d), q ^ r * ν (b 0) ≤ ν (b ⟨r, by omega⟩) := fun r ↦ by
    induction r with
    | zero => intro _; simp
    | succ r ih => intro hr; rw [pow_succ']; nlinarith [
        mul_le_mul_of_nonneg_left (ih (by omega)) hq_pos.le,
        (show q * ν (b ⟨r, by omega⟩) < ν (b ⟨r + 1, by omega⟩) by
          simpa using (hrep {b ⟨r + 1, by omega⟩} {b ⟨r, by omega⟩}).mp (hbb r (by omega)))]
  have hsum_c : q * eventProb ν C < (n : ℝ) * ν (b 0) := by
    rw [sum_C ν, Finset.mul_sum]; simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦
        (show q * ν (c j) < ν (b 0) by simpa using (hrep {b 0} {c j}).mp (hbc j))
  have h1 : q ^ (d + 1) * eventProb ν C < (n : ℝ) * (q ^ d * ν (b 0)) := by
    have := mul_lt_mul_of_pos_left hsum_c (pow_pos hq_pos d); rw [pow_succ']; linarith
  have h3 : ν (b ⟨d, by omega⟩) ≤ q * eventProb ν C :=
    not_lt.mp (by simpa using (hrep {b ⟨d, by omega⟩} C).not.mp hnot_top)
  have h4 : (n : ℝ) * q ≤ q ^ (d + 1) := by
    rw [pow_succ]; exact (mul_lt_mul_of_pos_right hnq hq_pos).le
  linarith [mul_le_mul_of_nonneg_left (hν_chain d le_rfl) (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h4 (eventProb_nonneg hν.nonneg C)]

/-! ### Section 5.2: Modal Logic $\mathcal{L}_{\mathsf{KBS}}$, Typicality $\nabla$, and Depth -/

/-- Formulas of the modal logic $\mathcal{L}_{\mathsf{KBS}}$ (`main.tex:1615`). -/
inductive KBSFormula (α : Type*) : Type _ where
  | atom : α → KBSFormula α | and : KBSFormula α → KBSFormula α → KBSFormula α
  | neg : KBSFormula α → KBSFormula α | know : KBSFormula α → KBSFormula α
  | condBel : KBSFormula α → KBSFormula α → KBSFormula α
  | condStrong : KBSFormula α → KBSFormula α → KBSFormula α
/-- Disjunction abbreviation in $\mathcal{L}_{\mathsf{KBS}}$. -/
def KBSFormula.or {α : Type*} (φ ψ : KBSFormula α) : KBSFormula α := .neg (.and (.neg φ) (.neg ψ))
/-- Material implication abbreviation in $\mathcal{L}_{\mathsf{KBS}}$. -/
def KBSFormula.imp {α : Type*} (φ ψ : KBSFormula α) : KBSFormula α := .or (.neg φ) ψ
/-- Truth-set valuation for $\mathcal{L}_{\mathsf{KBS}}$ (`main.tex:1618-1621`). -/
def KBSFormula.sem {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) : KBSFormula α → Set Ω
  | .atom p => val p | .and φ ψ => sem σ val φ ∩ sem σ val ψ | .neg φ => (sem σ val φ)ᶜ
  | .know φ => {_ω : Ω | sem σ val φ = Set.univ}
  | .condBel φ ψ => {_ω : Ω | σ (sem σ val φ) ⊆ sem σ val ψ}
  | .condStrong φ ψ => {_ω : Ω | σ (sem σ val φ) = sem σ val ψ}
@[simp] lemma KBSFormula.sem_atom {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) (p : α) :
    KBSFormula.sem σ val (.atom p) = val p := by rfl
@[simp] lemma KBSFormula.sem_and {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : KBSFormula α) :
    KBSFormula.sem σ val (.and φ ψ) = KBSFormula.sem σ val φ ∩ KBSFormula.sem σ val ψ := by rfl
@[simp] lemma KBSFormula.sem_neg {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ : KBSFormula α) :
    KBSFormula.sem σ val (.neg φ) = (KBSFormula.sem σ val φ)ᶜ := by rfl
@[simp] lemma KBSFormula.sem_know {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ : KBSFormula α) :
    KBSFormula.sem σ val (.know φ) = {_ω : Ω | KBSFormula.sem σ val φ = Set.univ} := by rfl
@[simp] lemma KBSFormula.sem_condBel {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : KBSFormula α) :
    KBSFormula.sem σ val (.condBel φ ψ) =
      {_ω : Ω | σ (KBSFormula.sem σ val φ) ⊆ KBSFormula.sem σ val ψ} := by rfl
@[simp] lemma KBSFormula.sem_condStrong {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : KBSFormula α) :
    KBSFormula.sem σ val (.condStrong φ ψ) =
      {_ω : Ω | σ (KBSFormula.sem σ val φ) = KBSFormula.sem σ val ψ} := by rfl
@[simp] lemma KBSFormula.sem_or {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : KBSFormula α) :
    KBSFormula.sem σ val (.or φ ψ) = KBSFormula.sem σ val φ ∪ KBSFormula.sem σ val ψ := by
  ext; simp [KBSFormula.or, KBSFormula.sem]
@[simp] lemma KBSFormula.sem_imp {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : KBSFormula α) : KBSFormula.sem σ val (.imp φ ψ) =
      {ω : Ω | ω ∈ KBSFormula.sem σ val φ → ω ∈ KBSFormula.sem σ val ψ} := by
  ext; simp [KBSFormula.imp, imp_iff_not_or, KBSFormula.sem]
/-- Semantic validity of `(RM)` in $\mathcal{L}_{\mathsf{KBS}}$ under `(S3)` (`main.tex:1624`). -/
theorem kbs_valid_rm {α : Type*} {σ : Set Ω → Set Ω} (h3 : SelS3 σ) (val : α → Set Ω)
    (φ ψ θ : KBSFormula α) :
    KBSFormula.sem σ val (.imp (.and (.condBel φ θ) (.neg (.condBel φ (.neg ψ))))
      (.condBel (.and φ ψ) θ)) = Set.univ := by
  ext ω; simp only [KBSFormula.sem_imp, KBSFormula.sem, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rintro ⟨hθ, hnot⟩; rw [Set.not_subset] at hnot; obtain ⟨x, hx, hnn⟩ := hnot
  exact (h3 _ _ ⟨x, hx, not_not.mp hnn⟩).trans (Set.inter_subset_left.trans hθ)

/-- Finite disjunction in $\mathcal{L}_{\mathsf{KBS}}$. -/
def KBSFormula.finDisj {α : Type*} : ∀ {n : ℕ}, (Fin (n + 1) → KBSFormula α) → KBSFormula α
  | 0, ψ => ψ 0 | _ + 1, ψ => .or (KBSFormula.finDisj (fun i ↦ ψ i.castSucc)) (ψ (Fin.last _))
/-- Finite conjunction in $\mathcal{L}_{\mathsf{KBS}}$. -/
def KBSFormula.finConj {α : Type*} : ∀ {n : ℕ}, (Fin (n + 1) → KBSFormula α) → KBSFormula α
  | 0, ψ => ψ 0 | _ + 1, ψ => .and (KBSFormula.finConj (fun i ↦ ψ i.castSucc)) (ψ (Fin.last _))
private lemma sem_finDisj {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) :
    ∀ {n : ℕ} (ψ : Fin (n + 1) → KBSFormula α),
      KBSFormula.sem σ val (KBSFormula.finDisj ψ) = ⋃ i, KBSFormula.sem σ val (ψ i)
  | 0, _ => by ext; simp [KBSFormula.finDisj]
  | _ + 1, _ => by ext; simp [KBSFormula.finDisj, sem_finDisj, Fin.exists_fin_succ']
private lemma sem_finConj {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) :
    ∀ {n : ℕ} (ψ : Fin (n + 1) → KBSFormula α),
      KBSFormula.sem σ val (KBSFormula.finConj ψ) = ⋂ i, KBSFormula.sem σ val (ψ i)
  | 0, _ => by ext; simp [KBSFormula.finConj]
  | _ + 1, _ => by ext; simp [KBSFormula.finConj, sem_finConj, Fin.forall_fin_succ']
/-- Semantic validity of `(S4_n)` in $\mathcal{L}_{\mathsf{KBS}}$ under `(S4)` (`main.tex:1625`). -/
theorem kbs_valid_s4 {α : Type*} {σ : Set Ω → Set Ω} (h4 : SelS4 σ) (val : α → Set Ω) (n : ℕ)
    (φ : KBSFormula α) (ψ : Fin (n + 1) → KBSFormula α) :
    KBSFormula.sem σ val (.imp (KBSFormula.finConj fun i ↦ .condStrong (.or φ (ψ i)) (ψ i))
      (.condBel (.or (KBSFormula.finDisj ψ) φ) (KBSFormula.finDisj ψ))) = Set.univ := by
  ext ω; simp only [KBSFormula.sem_imp, sem_finConj, sem_finDisj, KBSFormula.sem_or,
    KBSFormula.sem, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro hall; rw [Set.union_comm]; exact h4 n _ _ hall
/-- Semantic validity of `(SM)` in $\mathcal{L}_{\mathsf{KBS}}$ under `(S1)`--`(S3)`. -/
theorem kbs_valid_sm {α : Type*} {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) (h3 : SelS3 σ)
    (val : α → Set Ω) (φ γ ψ : KBSFormula α) :
    KBSFormula.sem σ val (.imp (.and (.condStrong (.and φ γ) ψ) (.condBel φ ψ))
      (.condStrong φ ψ)) = Set.univ := by
  ext ω; simp only [KBSFormula.sem_imp, KBSFormula.sem, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_univ, iff_true]
  rintro ⟨heq, hsub⟩
  set A := KBSFormula.sem σ val φ; set C := KBSFormula.sem σ val γ; set B := KBSFormula.sem σ val ψ
  rcases B.eq_empty_or_nonempty with hB0 | hBne
  · rw [hB0] at hsub ⊢; exact Set.subset_empty_iff.mp hsub
  · have hBAC : B ⊆ A ∩ C := heq ▸ h2 (A ∩ C)
    have hne : (σ A ∩ C).Nonempty := by
      rw [Set.inter_eq_self_of_subset_left (hsub.trans (hBAC.trans Set.inter_subset_right))]
      exact h1.nonempty (hBne.mono (hBAC.trans Set.inter_subset_left))
    exact Set.Subset.antisymm hsub (heq ▸ (h3 A C hne).trans Set.inter_subset_left)

/-- Formulas of the typicality modal language with $\nabla \varphi$ (`main.tex:1630-1636`). -/
inductive TypFormula (α : Type*) : Type _ where
  | atom : α → TypFormula α | and : TypFormula α → TypFormula α → TypFormula α
  | neg : TypFormula α → TypFormula α | know : TypFormula α → TypFormula α
  | typ : TypFormula α → TypFormula α
/-- Material implication in `TypFormula`. -/
def TypFormula.imp {α : Type*} (φ ψ : TypFormula α) : TypFormula α := .neg (.and φ (.neg ψ))
/-- Material equivalence in `TypFormula`. -/
def TypFormula.iff {α : Type*} (φ ψ : TypFormula α) : TypFormula α := .and (.imp φ ψ) (.imp ψ φ)
/-- Iterated typicality $\nabla^n \varphi$. -/
def TypFormula.iterTyp {α : Type*} : ℕ → TypFormula α → TypFormula α
  | 0, φ => φ | n + 1, φ => .typ (TypFormula.iterTyp n φ)
@[simp] lemma TypFormula.iterTyp_zero {α : Type*} (φ : TypFormula α) :
    TypFormula.iterTyp 0 φ = φ := by rfl
@[simp] lemma TypFormula.iterTyp_succ {α : Type*} (n : ℕ) (φ : TypFormula α) :
    TypFormula.iterTyp (n + 1) φ = .typ (TypFormula.iterTyp n φ) := by rfl
/-- Truth-set semantics for `TypFormula` (`main.tex:1632`). -/
def TypFormula.sem {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) : TypFormula α → Set Ω
  | .atom p => val p | .and φ ψ => sem σ val φ ∩ sem σ val ψ | .neg φ => (sem σ val φ)ᶜ
  | .know φ => {_ω : Ω | sem σ val φ = Set.univ} | .typ φ => σ (sem σ val φ)
@[simp] lemma TypFormula.sem_atom {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) (p : α) :
    TypFormula.sem σ val (.atom p) = val p := by rfl
@[simp] lemma TypFormula.sem_and {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : TypFormula α) :
    TypFormula.sem σ val (.and φ ψ) = TypFormula.sem σ val φ ∩ TypFormula.sem σ val ψ := by rfl
@[simp] lemma TypFormula.sem_neg {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ : TypFormula α) :
    TypFormula.sem σ val (.neg φ) = (TypFormula.sem σ val φ)ᶜ := by rfl
@[simp] lemma TypFormula.sem_know {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ : TypFormula α) :
    TypFormula.sem σ val (.know φ) = {_ω : Ω | TypFormula.sem σ val φ = Set.univ} := by rfl
@[simp] lemma TypFormula.sem_typ {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ : TypFormula α) :
    TypFormula.sem σ val (.typ φ) = σ (TypFormula.sem σ val φ) := by rfl
@[simp] lemma TypFormula.sem_imp {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : TypFormula α) : TypFormula.sem σ val (.imp φ ψ) =
      {ω : Ω | ω ∈ TypFormula.sem σ val φ → ω ∈ TypFormula.sem σ val ψ} := by
  ext; simp [TypFormula.imp, TypFormula.sem, imp_iff_not_or]
@[simp] lemma TypFormula.sem_iff {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : TypFormula α) : TypFormula.sem σ val (.iff φ ψ) =
      {ω : Ω | ω ∈ TypFormula.sem σ val φ ↔ ω ∈ TypFormula.sem σ val ψ} := by
  ext; simp [TypFormula.iff, iff_iff_implies_and_implies]
@[simp] lemma TypFormula.sem_iterTyp {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) :
    ∀ (n : ℕ) (φ : TypFormula α),
      TypFormula.sem σ val (TypFormula.iterTyp n φ) = σ^[n] (TypFormula.sem σ val φ)
  | 0, _ => rfl
  | _ + 1, _ => by
    rw [TypFormula.iterTyp, TypFormula.sem, TypFormula.sem_iterTyp, Function.iterate_succ_apply']
/-- Definability of $\mathsf{B}^\varphi \psi$ as $\mathsf{K}(\nabla \varphi \to \psi)$. -/
theorem typ_def_condBel {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) (φ ψ : TypFormula α)
    (ω : Ω) : ω ∈ TypFormula.sem σ val (.know (.imp (.typ φ) ψ)) ↔
      σ (TypFormula.sem σ val φ) ⊆ TypFormula.sem σ val ψ := by
  simp [TypFormula.sem, Set.eq_univ_iff_forall, Set.subset_def]
/-- Definability of $\mathsf{S}^\varphi \psi$ via $\nabla \varphi \leftrightarrow \psi$. -/
theorem typ_def_condStrong {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω) (φ ψ : TypFormula α)
    (ω : Ω) : ω ∈ TypFormula.sem σ val (.know (.iff (.typ φ) ψ)) ↔
      σ (TypFormula.sem σ val φ) = TypFormula.sem σ val ψ := by simp [TypFormula.sem, Set.ext_iff]
/-- Equivalence of $\mathsf{K}(\nabla \varphi \leftrightarrow \nabla \psi)$ with sameness of
non-monotonic consequences (`main.tex:1636-1638`). -/
theorem typ_same_conseq_iff {α : Type*} (σ : Set Ω → Set Ω) (val : α → Set Ω)
    (φ ψ : TypFormula α) (ω : Ω) : ω ∈ TypFormula.sem σ val (.know (.iff (.typ φ) (.typ ψ))) ↔
      (∀ X : Set Ω, σ (TypFormula.sem σ val φ) ⊆ X ↔ σ (TypFormula.sem σ val ψ) ⊆ X) := by
  rw [typ_def_condStrong]; dsimp [TypFormula.sem]
  exact ⟨fun h _ ↦ by rw [h], fun h ↦ Set.Subset.antisymm ((h _).mpr Set.Subset.rfl)
    ((h _).mp Set.Subset.rfl)⟩

/-- Under `(S2)`, $\sigma^n(A) = A$ for $n \ge 1$ holds iff $\sigma(A) = A$. -/
theorem iterate_eq_self_iff_of_selS2 {σ : Set Ω → Set Ω} (h2 : SelS2 σ) {n : ℕ} (hn : 1 ≤ n)
    (A : Set Ω) : σ^[n] A = A ↔ σ A = A := by
  have hmono : ∀ k : ℕ, σ^[k + 1] A ⊆ σ A := fun k ↦ by
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih => exact Set.Subset.trans (by rw [Function.iterate_succ_apply']; exact h2 _) ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn; clear hn
  refine ⟨fun heq ↦ Set.Subset.antisymm (h2 A) fun x hx ↦ hmono k (heq.symm ▸ hx), fun hfix ↦ ?_⟩
  induction k with | zero => exact hfix | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
/-- Counterexample showing `{n ≥ 1 | σ^[n] univ = univ}` is empty on `nonRationalizableDist`. -/
theorem nonRationalizableDist_no_pos_iter_univ : ∀ n : ℕ, 1 ≤ n →
    (stableRevisionOp nonRationalizableDist (1 / 2))^[n] Set.univ ≠ Set.univ := by
  have h2 := selS2_stableRevisionOp isRegularProbDist_nonRationalizableDist.isProbDist
    le_rfl (by norm_num)
  intro n hn heq
  rw [iterate_eq_self_iff_of_selS2 h2 hn, stableRevisionOp_nonRationalizableDist_univ] at heq
  have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := heq.symm ▸ Set.mem_univ 2; norm_num at hmem
/-- On a finite state space under `(S2)`, the descending sequence $\sigma^n(A)$ stabilizes. -/
theorem exists_sigma_iter_eq_of_selS2 [Finite Ω] {σ : Set Ω → Set Ω} (h2 : SelS2 σ) (A : Set Ω) :
    ∃ n : ℕ, σ^[n + 1] A = σ^[n] A := by
  classical
  let _ := Fintype.ofFinite Ω; by_contra! hne
  have hcard : ∀ k : ℕ, (σ^[k + 1] A).toFinset.card < (σ^[k] A).toFinset.card := fun k ↦
    Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
      (ssubset_of_subset_of_ne (by rw [Function.iterate_succ_apply']; exact h2 _) (hne k)))
  have hbound : ∀ k : ℕ, k + (σ^[k] A).toFinset.card ≤ Fintype.card Ω := fun k ↦ by
    induction k with
    | zero => simpa using Finset.card_le_univ _
    | succ k ih => have := hcard k; omega
  have := hbound (Fintype.card Ω + 1); omega

/-- Stabilization $\sigma$-depth $\min\{n \in \mathbb{N} \mid \sigma^{n+1}(A) = \sigma^n(A)\}$. -/
noncomputable def sigmaDepth (σ : Set Ω → Set Ω) (A : Set Ω) : ℕ :=
  sInf {n : ℕ | σ^[n + 1] A = σ^[n] A}
lemma sigmaDepth_def (σ : Set Ω → Set Ω) (A : Set Ω) :
    sigmaDepth σ A = sInf {n : ℕ | σ^[n + 1] A = σ^[n] A} := by rfl
/-- Characterization of `sigmaDepth σ ⟦φ⟧ = n + 1` by the typicality formula (`main.tex:1642`). -/
theorem typFormula_hasDepth_iff [Finite Ω] {α : Type*} {σ : Set Ω → Set Ω} (h2 : SelS2 σ)
    (val : α → Set Ω) (φ : TypFormula α) (n : ℕ) (ω : Ω) :
    ω ∈ TypFormula.sem σ val (.and (.neg (.know (.imp (.iterTyp n φ) (.iterTyp (n + 1) φ))))
      (.know (.imp (.iterTyp (n + 1) φ) (.iterTyp (n + 2) φ)))) ↔
      sigmaDepth σ (TypFormula.sem σ val φ) = n + 1 := by
  set A := TypFormula.sem σ val φ
  have hknow : ∀ k : ℕ,
      (TypFormula.sem σ val (.imp (.iterTyp k φ) (.iterTyp (k + 1) φ)) = Set.univ) ↔
        σ^[k + 1] A = σ^[k] A := fun k ↦ by
    simp only [TypFormula.sem_imp, TypFormula.sem_iterTyp, Set.eq_univ_iff_forall,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ Set.Subset.antisymm (by rw [Function.iterate_succ_apply']; exact h2 _) h,
      fun h x hx ↦ h.symm ▸ hx⟩
  simp only [TypFormula.sem, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, hknow]
  let hex : {k : ℕ | σ^[k + 1] A = σ^[k] A}.Nonempty := exists_sigma_iter_eq_of_selS2 h2 A
  have hprop : ∀ k : ℕ, σ^[k + 1] A = σ^[k] A → ∀ m ≥ k, σ^[m + 1] A = σ^[m] A := by
    intro k hk m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simpa using hk
    | succ d ih =>
      rw [← add_assoc k d 1]
      exact (Function.iterate_succ_apply' σ _ A).trans
        ((congrArg σ (ih (Nat.le_add_right k d))).trans (Function.iterate_succ_apply' σ _ A).symm)
  unfold sigmaDepth; refine ⟨fun ⟨hne, heq⟩ ↦ le_antisymm (Nat.sInf_le heq) ?_, fun hd ↦ ?_⟩
  · by_contra! hlt; exact hne (hprop _ (Nat.sInf_mem hex) n (by omega))
  · refine ⟨fun hn ↦ ?_, hd ▸ Nat.sInf_mem hex⟩
    have := Nat.sInf_le (s := {k | σ^[k + 1] A = σ^[k] A}) hn; omega
/-- Failure of typicality idempotence $\nabla \varphi \to \nabla \nabla \varphi$. -/
theorem not_typ_idempotent_nonRationalizableDist :
    TypFormula.sem (stableRevisionOp nonRationalizableDist (1 / 2)) (fun _ : Unit ↦ Set.univ)
      (.imp (.typ (.atom ())) (.typ (.typ (.atom ())))) ≠ Set.univ := by
  intro heq; have h1 := (Set.ext_iff.mp heq 1).mpr trivial
  simp only [TypFormula.sem_imp, TypFormula.sem, stableRevisionOp_nonRationalizableDist_univ,
    stableRevisionOp_nonRationalizableDist_pair, Set.mem_ofPred_eq] at h1
  have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h1 (by simp); norm_num at this

/-! ### Sections 5.3--5.4: Simple Voting Games, Lockean Sets & the College Council -/

/-- Simple voting game $(P, \mathcal{W})$ with upward-closed winning sets (`main.tex:1648`). -/
structure SimpleVotingGame (Ω : Type*) where
  /-- Collection of winning coalitions. -/
  winning : Set (Set Ω)
  /-- Closure of winning coalitions under supersets. -/
  upward_closed : ∀ ⦃X Y : Set Ω⦄, X ∈ winning → X ⊆ Y → Y ∈ winning
/-- Quota-weight representability of a simple voting game (`main.tex:1648`). -/
def IsQuotaRepresentable [Fintype Ω] (G : SimpleVotingGame Ω) : Prop :=
  ∃ (m : Ω → ℝ) (q : ℝ), (∀ ω, 0 < m ω) ∧ ∀ X : Set Ω, X ∈ G.winning ↔ q ≤ eventProb m X

lemma isQuotaRepresentable_def [Fintype Ω] (G : SimpleVotingGame Ω) :
    IsQuotaRepresentable G =
      ∃ (m : Ω → ℝ) (q : ℝ), (∀ ω, 0 < m ω) ∧ ∀ X : Set Ω, X ∈ G.winning ↔ q ≤ eventProb m X :=
  by rfl

lemma isQuotaRepresentable_iff [Fintype Ω] {G : SimpleVotingGame Ω} :
    IsQuotaRepresentable G ↔
      ∃ (m : Ω → ℝ) (q : ℝ), (∀ ω, 0 < m ω) ∧ ∀ X : Set Ω, X ∈ G.winning ↔ q ≤ eventProb m X :=
  Iff.rfl

/-- Blocking coalitions / Lockean set $\{X \mid \omega \not\succ_\sigma X\}$ (`main.tex:1651`). -/
def blockingCoalitions (σ : Set Ω → Set Ω) (ω : Ω) : Set (Set Ω) := {X | ¬ SelStateDom σ ω X}

lemma mem_blockingCoalitions_iff {σ : Set Ω → Set Ω} {ω : Ω} {X : Set Ω} :
    X ∈ blockingCoalitions σ ω ↔ ¬ SelStateDom σ ω X := Iff.rfl

/-- Upward closure of all `blockingCoalitions σ ω` is equivalent to `(M1)` (`main.tex:1651`). -/
theorem upward_closed_blockingCoalitions_iff_selM1 (σ : Set Ω → Set Ω) :
    (∀ (ω : Ω) ⦃X Y : Set Ω⦄, X ∈ blockingCoalitions σ ω → X ⊆ Y →
      Y ∈ blockingCoalitions σ ω) ↔ SelM1 σ := by
  rw [selM1_iff]
  exact ⟨fun h ω X Y hωX hYX ↦ Classical.byContradiction fun hnot ↦ h ω hnot hYX hωX,
    fun h ω X Y hnot hXY hωY ↦ hnot (h ω Y X hωY hXY)⟩

/-- Coordinated blocking simple voting game $G_\omega = (\Omega, \mathcal{D}_\omega^c)$. -/
def blockingGame (σ : Set Ω → Set Ω) (hM1 : SelM1 σ) (ω : Ω) : SimpleVotingGame Ω :=
  ⟨blockingCoalitions σ ω, (upward_closed_blockingCoalitions_iff_selM1 σ).mpr hM1 ω⟩

@[simp]
lemma blockingGame_winning (σ : Set Ω → Set Ω) (hM1 : SelM1 σ) (ω : Ω) :
    (blockingGame σ hM1 ω).winning = blockingCoalitions σ ω := by rfl

lemma mem_blockingGame_iff {σ : Set Ω → Set Ω} {hM1 : SelM1 σ} {ω : Ω} {X : Set Ω} :
    X ∈ (blockingGame σ hM1 ω).winning ↔ ¬ SelStateDom σ ω X := Iff.rfl

/-- Simultaneous quota representation of the blocking games / Lockean sets is equivalent to regular
probabilistic representation of state dominance at $t = 1/2$ (`main.tex:1653-1656, 1730-1733`). -/
theorem exists_simultaneous_quota_iff_exists_regular_stateDom_rep [Fintype Ω] [Nonempty Ω]
    (σ : Set Ω → Set Ω) :
    (∃ m : Ω → ℝ, (∀ ω, 0 < m ω) ∧
      ∀ (ω : Ω) (X : Set Ω), X ∈ blockingCoalitions σ ω ↔ m ω ≤ eventProb m X) ↔
    (∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ ∀ (ω : Ω) (X : Set Ω),
      SelStateDom σ ω X ↔ SelStateDom (stableRevisionOp μ (1 / 2)) ω X) := by
  refine ⟨fun ⟨m, hm_pos, hquota⟩ ↦ ?_, fun ⟨μ, hμ, heq⟩ ↦ ⟨μ, hμ.pos, fun ω X ↦ ?_⟩⟩
  · obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    have hZ : 0 < ∑ x : Ω, m x := Finset.sum_pos (fun x _ ↦ hm_pos x) ⟨ω₀, Finset.mem_univ ω₀⟩
    have hμ := isRegularProbDist_normalize hm_pos; refine ⟨_, hμ, fun ω X ↦ ?_⟩
    have hiff := (hquota ω X).not
    simp only [blockingCoalitions, Set.mem_ofPred_eq, not_not, not_le] at hiff
    rw [selStateDom_stableRevisionOp_half_iff hμ.isProbDist, hiff, eventProb_div_const,
      div_lt_div_iff_of_pos_right hZ]
    exact ⟨fun hlt ↦ ⟨fun hωX ↦ not_le_of_gt hlt
      (single_le_eventProb (fun x ↦ (hm_pos x).le) hωX), hlt⟩, fun h ↦ h.2⟩
  · simp only [blockingCoalitions, Set.mem_ofPred_eq, heq,
      selStateDom_stableRevisionOp_half_iff hμ.isProbDist, not_and, not_lt]
    exact ⟨fun h ↦ by by_cases hωX : ω ∈ X; exacts [single_le_eventProb hμ.nonneg hωX, h hωX],
      fun hle _ ↦ hle⟩

/-- Simultaneous quota representation stated directly on `blockingGame σ hM1 ω`
(`main.tex:1653`). -/
theorem exists_simultaneous_quota_blockingGame_iff [Fintype Ω] [Nonempty Ω] {σ : Set Ω → Set Ω}
    (hM1 : SelM1 σ) :
    (∃ m : Ω → ℝ, (∀ ω, 0 < m ω) ∧
      ∀ (ω : Ω) (X : Set Ω), X ∈ (blockingGame σ hM1 ω).winning ↔ m ω ≤ eventProb m X) ↔
    (∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ ∀ (ω : Ω) (X : Set Ω),
      SelStateDom σ ω X ↔ SelStateDom (stableRevisionOp μ (1 / 2)) ω X) :=
  exists_simultaneous_quota_iff_exists_regular_stateDom_rep σ

/-- Under `(S1)`, `(S2)`, and `(M1)`, simultaneous quota representation of the coordinated blocking
games `blockingGame σ hM1 ω` is equivalent to `(Scott)` on $\succcurlyeq^\ast_\sigma$
(`main.tex:1655, 1668`). -/
theorem exists_simultaneous_quota_blockingGame_iff_satisfiesSelScott [Fintype Ω] [Nonempty Ω]
    {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) (hM1 : SelM1 σ) :
    (∃ m : Ω → ℝ, (∀ ω, 0 < m ω) ∧
      ∀ (ω : Ω) (X : Set Ω), X ∈ (blockingGame σ hM1 ω).winning ↔ m ω ≤ eventProb m X) ↔
    SatisfiesSelScott σ := by
  rw [exists_simultaneous_quota_blockingGame_iff hM1]
  refine ⟨fun ⟨μ, hμ, heq⟩ ↦ ?_, exists_regular_stateDom_rep_of_s1_s2_scott h1 h2⟩
  have hstar : SelDomStar σ = SelDomStar (stableRevisionOp μ (1 / 2)) := by
    ext A B; simp only [selDomStar_iff, selDomStrict_iff, selDomWeak_iff, heq]
  rw [satisfiesSelScott_iff, hstar, ← satisfiesSelScott_iff]
  exact satisfiesSelScott_stableRevisionOp hμ

/-- Axioms `(M1)` and `(Sc)` suffice for each individual blocking game `blockingGame σ hM1 ω` to
admit a positive-weight quota representation (`main.tex:1667`). -/
theorem isQuotaRepresentable_blockingGame [Fintype Ω] {σ : Set Ω → Set Ω} (hM1 : SelM1 σ)
    (hSc : SelSc σ) (ω : Ω) :
    IsQuotaRepresentable (blockingGame σ hM1 ω) := by
  classical
  have _ : Nonempty Ω := ⟨ω⟩
  by_cases hdom_ex : ∃ Y : Set Ω, SelStateDom σ ω Y
  · obtain ⟨Y₀, hY₀⟩ := hdom_ex
    let ltRel : Set Ω → Set Ω → Prop := fun Y X ↦ SelStateDom σ ω Y ∧ ¬ SelStateDom σ ω X
    have hFish : SatisfiesFishburn ltRel := by
      rw [satisfiesFishburn_iff]
      intro k A B hle hinit hlast
      have hall : ∀ i : Fin (k + 1), SelStateDom σ ω (B i) ∧ ¬ SelStateDom σ ω (A i) := fun i ↦ by
        rcases eq_or_ne i (Fin.last k) with rfl | hne
        · exact hlast
        · exact hinit i (Fin.lt_last_iff_ne_last.mpr hne)
      have hT : ∀ x : Ω, ∃ T : Finset (Fin (k + 1)),
          T ⊆ Finset.univ.filter (fun i ↦ x ∈ B i) ∧ T.card = occCount A x := fun x ↦ by
        refine Finset.exists_subset_card_eq ?_
        rw [Finset.card_filter, ← occCount_def]
        exact hle x
      choose T hT_sub hT_card using hT
      let B' : Fin (k + 1) → Set Ω := fun i ↦ {x : Ω | i ∈ T x}
      have hbal : IsBalancedSeq B' A := fun x ↦ by
        rw [occCount_def, ← Finset.card_filter]
        have hflt : Finset.univ.filter (fun i ↦ x ∈ B' i) = T x := by ext i; simp [B']
        rw [hflt, hT_card x]
      have hB'_dom : ∀ i : Fin (k + 1), SelStateDom σ ω (B' i) := fun i ↦
        hM1 ω (B i) (B' i) (hall i).1 fun x hx ↦ (Finset.mem_filter.mp (hT_sub x hx)).2
      obtain ⟨i, hi⟩ := hSc k B' A (fun _ ↦ ω) hbal hB'_dom
      exact (hall i).2 hi
    obtain ⟨m₀, hm₀, hrep⟩ := partiallyRepresentable_iff.mp
      (partiallyRepresentable_iff_satisfiesFishburn.mpr hFish)
    have hW_ne : (Finset.univ.filter fun X : Set Ω ↦ ¬ SelStateDom σ ω X).Nonempty :=
      ⟨{ω}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd ↦ (selStateDom_iff.mp hd).1 rfl⟩⟩
    have hL_ne : (Finset.univ.filter fun Y : Set Ω ↦ SelStateDom σ ω Y).Nonempty :=
      ⟨Y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY₀⟩⟩
    let q₀ : ℝ := (Finset.univ.filter fun X : Set Ω ↦ ¬ SelStateDom σ ω X).inf' hW_ne (eventProb m₀)
    let M : ℝ := (Finset.univ.filter fun Y : Set Ω ↦ SelStateDom σ ω Y).sup' hL_ne (eventProb m₀)
    have hMq₀ : M < q₀ := by
      rw [Finset.sup'_lt_iff]
      intro Y hY
      rw [Finset.lt_inf'_iff]
      intro X hX
      exact partiallyRepresents_iff.mp hrep Y X
        ⟨(Finset.mem_filter.mp hY).2, (Finset.mem_filter.mp hX).2⟩
    let N : ℝ := Fintype.card Ω
    have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
    let ε : ℝ := (q₀ - M) / (N + 1)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hMq₀) (by linarith)
    refine ⟨fun x ↦ m₀ x + ε, q₀, fun x ↦ add_pos_of_nonneg_of_pos (hm₀.nonneg x) hε_pos,
      fun X ↦ ?_⟩
    rw [mem_blockingGame_iff]
    have hev_eq : eventProb (fun x ↦ m₀ x + ε) X =
        eventProb m₀ X + (Finset.univ.filter (· ∈ X)).card * ε := by
      rw [eventProb_def, eventProb_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    refine ⟨fun hnot ↦ ?_, fun hge hdom ↦ ?_⟩
    · have hq_le : q₀ ≤ eventProb m₀ X :=
        Finset.inf'_le (eventProb m₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hnot⟩)
      have hadd_nn : 0 ≤ ((Finset.univ.filter (· ∈ X)).card : ℝ) * ε :=
        mul_nonneg (Nat.cast_nonneg _) hε_pos.le
      linarith
    · have hle_M : eventProb m₀ X ≤ M :=
        Finset.le_sup' (eventProb m₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hdom⟩)
      have hcard_le : ((Finset.univ.filter (· ∈ X)).card : ℝ) ≤ N :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
      have hmul_lt : ((Finset.univ.filter (· ∈ X)).card : ℝ) * ε < q₀ - M := by
        calc
          ((Finset.univ.filter (· ∈ X)).card : ℝ) * ε ≤ N * ε :=
            mul_le_mul_of_nonneg_right hcard_le hε_pos.le
          _ = N * (q₀ - M) / (N + 1) := by ring
          _ < q₀ - M := by
            rw [div_lt_iff₀ (by linarith)]
            nlinarith [sub_pos.mpr hMq₀]
      linarith
  · push Not at hdom_ex
    refine ⟨fun _ ↦ 1, 0, fun _ ↦ zero_lt_one, fun X ↦ ?_⟩
    rw [mem_blockingGame_iff]
    exact ⟨fun _ ↦ eventProb_nonneg (fun _ ↦ zero_le_one) X, fun _ ↦ hdom_ex X⟩

/-- Stably decisive coalition $C \subseteq X$ at threshold $t$ (`main.tex:1671-1673`). -/
def IsStablyDecisive [Fintype Ω] (m : Ω → ℝ) (t : ℝ) (X C : Set Ω) : Prop :=
  C ⊆ X ∧ (X.Nonempty → C.Nonempty) ∧
    ∀ Y ⊆ X, (Y ∩ C).Nonempty → t * eventProb m Y < eventProb m (Y ∩ C)
lemma isStablyDecisive_iff [Fintype Ω] {m : Ω → ℝ} {t : ℝ} {X C : Set Ω} :
    IsStablyDecisive m t X C ↔
      C ⊆ X ∧ (X.Nonempty → C.Nonempty) ∧
        ∀ Y ⊆ X, (Y ∩ C).Nonempty → t * eventProb m Y < eventProb m (Y ∩ C) := Iff.rfl
/-- Under regular $\mu$ and $t \in [1/2, 1)$, $\sigma_{\mu, t}(X)$ is stably decisive for $X$. -/
theorem isStablyDecisive_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ)
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (X : Set Ω) :
    IsStablyDecisive μ t X (stableRevisionOp μ t X) := by
  set C := stableRevisionOp μ t X
  refine ⟨stableRevisionOp_subset hμ.isProbDist ht0 ht1 X, fun hX ↦
    (stableRevisionOp_nonempty_iff hμ.isProbDist ht0 ht1 X).mpr ((eventProb_pos_iff hμ X).mpr hX),
    fun Y hYX ⟨ω, hωY, hωC⟩ ↦ ?_⟩
  have hgt := ((stableRevisionOp_eq_iff hμ.isProbDist ht0 ht1
    ((eventProb_pos_iff hμ X).mpr ⟨ω, hYX hωY⟩) C).mp rfl).2.2.1 ω hωC
  have hdiff := eventProb_mono hμ.nonneg (show Y \ C ⊆ X \ C from fun _ ⟨h1, h2⟩ ↦ ⟨hYX h1, h2⟩)
  have hmul : (t / (1 - t)) * eventProb μ (Y \ C) < eventProb μ (Y ∩ C) :=
    (mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) (sub_pos.mpr ht1).le)).trans_lt
      (hgt.trans_le (single_le_eventProb hμ.nonneg ⟨hωY, hωC⟩))
  rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr ht1)] at hmul
  linarith [congrArg (t * ·) (eventProb_inter_add_diff μ Y C)]
/-- Under regular $\mu$ and $t \in [1/2, 1)$, $\sigma_{\mu, t}(X)$ is contained in every stably
decisive coalition for $X$ (`main.tex:1673`). -/
theorem stableRevisionOp_subset_of_isStablyDecisive [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsRegularProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {X C : Set Ω}
    (hC : IsStablyDecisive μ t X C) : stableRevisionOp μ t X ⊆ C := by
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · rw [stableRevisionOp_empty]; exact Set.empty_subset C
  · rw [stableRevisionOp_eq_tauRule_condProbDist t ((eventProb_pos_iff hμ X).mpr hXne)]
    refine tauRule_subset_of_isProbStable ((isProbStable_condProbDist_iff hμ (by linarith) ht1
      hXne hC.1).mpr ⟨hC.2.1 hXne, fun ω hωC ↦ ?_⟩)
    let Y : Set Ω := (X \ C) ∪ {ω}
    have hYC : Y ∩ C = {ω} := Set.ext fun z ↦
      ⟨fun ⟨hz, hzC⟩ ↦ hz.resolve_left fun h ↦ h.2 hzC, fun hz ↦ ⟨Or.inr hz, hz ▸ hωC⟩⟩
    have hlt := hC.2.2 Y (Set.union_subset Set.sdiff_subset
      (Set.singleton_subset_iff.mpr (hC.1 hωC))) (hYC ▸ Set.singleton_nonempty ω)
    rw [hYC, eventProb_singleton, eventProb_union_singleton μ fun h : ω ∈ X \ C ↦ h.2 hωC] at hlt
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr ht1)]; linarith

/-- Real department voting weights `(30, 25, 10, 4, 3, 2, 2)` of the College Council. -/
def collegeCouncilWeights : Fin 7 → ℝ := ![30, 25, 10, 4, 3, 2, 2]
lemma collegeCouncilWeights_def : collegeCouncilWeights = ![30, 25, 10, 4, 3, 2, 2] := by rfl
/-- Normalized probability distribution of the College Council (`total weight = 76`). -/
noncomputable def collegeCouncilDist : Fin 7 → ℝ := fun i ↦ collegeCouncilWeights i / 76
lemma collegeCouncilDist_def (i : Fin 7) :
    collegeCouncilDist i = collegeCouncilWeights i / 76 := by rfl
/-- Simple-majority selection operator $\sigma$ of the College Council (`main.tex:1695`). -/
@[expose]
noncomputable def collegeCouncilOp : Set (Fin 7) → Set (Fin 7) :=
  stableRevisionOp collegeCouncilDist (1 / 2)
/-- `collegeCouncilDist` is a regular probability distribution on `Fin 7`. -/
theorem isRegularProbDist_collegeCouncilDist : IsRegularProbDist collegeCouncilDist := by
  rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_seven]
  refine ⟨⟨fun i ↦ ?_, by norm_num [collegeCouncilDist, collegeCouncilWeights]⟩, fun i ↦ ?_⟩ <;>
    fin_cases i <;> norm_num [collegeCouncilDist, collegeCouncilWeights]

/-- The department weights `collegeCouncilWeights` simultaneously quota-represent all seven
coordinated blocking games `blockingGame collegeCouncilOp ... ω`. -/
theorem collegeCouncil_blockingGame_simultaneous_quota :
    let hM1 : SelM1 collegeCouncilOp :=
      selM1_stableRevisionOp isRegularProbDist_collegeCouncilDist le_rfl (by norm_num)
    ∀ (ω : Fin 7) (X : Set (Fin 7)),
      (X ∈ (blockingGame collegeCouncilOp hM1 ω).winning ↔
        collegeCouncilWeights ω ≤ eventProb collegeCouncilWeights X) ∧
      IsQuotaRepresentable (blockingGame collegeCouncilOp hM1 ω) := by
  dsimp only
  let hM1 : SelM1 collegeCouncilOp :=
    selM1_stableRevisionOp isRegularProbDist_collegeCouncilDist le_rfl (by norm_num)
  have hw_pos : ∀ i : Fin 7, 0 < collegeCouncilWeights i := fun i ↦ by
    fin_cases i <;> norm_num [collegeCouncilWeights]
  have hiff_all : ∀ (ω : Fin 7) (X : Set (Fin 7)),
      X ∈ (blockingGame collegeCouncilOp hM1 ω).winning ↔
        collegeCouncilWeights ω ≤ eventProb collegeCouncilWeights X := fun ω X ↦ by
    rw [mem_blockingGame_iff, collegeCouncilOp,
      selStateDom_stableRevisionOp_half_iff isRegularProbDist_collegeCouncilDist.isProbDist,
      not_and, not_lt]
    have hdiv : eventProb collegeCouncilDist X = eventProb collegeCouncilWeights X / 76 :=
      eventProb_div_const collegeCouncilWeights 76 X
    have hω_div : collegeCouncilDist ω = collegeCouncilWeights ω / 76 := rfl
    rw [hdiv, hω_div, div_le_div_iff_of_pos_right (by norm_num)]
    refine ⟨fun h ↦ ?_, fun hle _ ↦ hle⟩
    by_cases hωX : ω ∈ X
    · exact single_le_eventProb (fun i ↦ (hw_pos i).le) hωX
    · exact h hωX
  exact fun ω X ↦ ⟨hiff_all ω X, ⟨collegeCouncilWeights, collegeCouncilWeights ω, hw_pos,
    hiff_all ω⟩⟩

private lemma collegeCouncilOp_eq_iff {S B : Set (Fin 7)} (hSne : S.Nonempty) :
    collegeCouncilOp S = B ↔ B ⊆ S ∧ B.Nonempty ∧
      (∀ ω ∈ B, eventProb collegeCouncilWeights (S \ B) < collegeCouncilWeights ω) ∧
      ∀ X, X ⊂ B → X.Nonempty →
        ∃ ω ∈ X, collegeCouncilWeights ω ≤ eventProb collegeCouncilWeights (S \ X) := by
  have hreg := isRegularProbDist_collegeCouncilDist
  rw [collegeCouncilOp, stableRevisionOp_eq_iff hreg.isProbDist le_rfl (by norm_num)
    ((eventProb_pos_iff hreg S).mpr hSne) B]; unfold collegeCouncilDist
  simp only [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, one_mul, eventProb_div_const,
    div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 76),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 76)]
private lemma pair_sdiff_sub {S X : Set (Fin 7)} {u v : Fin 7} (hsub : X ⊆ {u, v})
    (hne : X ≠ {u, v}) (hu : u ∈ X) : S \ {u} ⊆ S \ X := fun z ⟨hzS, hzu⟩ ↦
  ⟨hzS, fun hzX ↦ (show z = u ∨ z = v by simpa using hsub hzX).elim hzu fun hzv ↦
    hne (Set.Subset.antisymm hsub fun w hw ↦ by
      rcases hw with rfl | hwv <;> [exact hu; exact (Set.mem_singleton_iff.mp hwv) ▸ hzv ▸ hzX])⟩
private lemma cc_pair_core {S : Set (Fin 7)} {a b : Fin 7} (haS : a ∈ S) (hbS : b ∈ S)
    (hgt_a : eventProb collegeCouncilWeights (S \ {a, b}) < collegeCouncilWeights a)
    (hgt_b : eventProb collegeCouncilWeights (S \ {a, b}) < collegeCouncilWeights b)
    (hmin_a : collegeCouncilWeights a ≤ eventProb collegeCouncilWeights (S \ {a}))
    (hmin_b : collegeCouncilWeights b ≤ eventProb collegeCouncilWeights (S \ {b})) :
    collegeCouncilOp S = {a, b} := by
  have hw_nn : ∀ i : Fin 7, 0 ≤ collegeCouncilWeights i := fun i ↦ by
    fin_cases i <;> norm_num [collegeCouncilWeights]
  rw [collegeCouncilOp_eq_iff ⟨a, haS⟩]
  refine ⟨fun z hz ↦ by rcases hz with rfl | hzb <;> [exact haS;
    exact (Set.mem_singleton_iff.mp hzb) ▸ hbS], ⟨a, by simp⟩, fun ω hω ↦ ?_,
    fun X hX ⟨x, hx⟩ ↦ ⟨x, hx, ?_⟩⟩
  · rcases hω with hωa | hωb <;> [exact hωa ▸ hgt_a; exact (Set.mem_singleton_iff.mp hωb) ▸ hgt_b]
  · rcases (show x = a ∨ x = b by simpa using hX.subset hx) with hxa | hxb
    · rw [hxa] at hx ⊢
      exact hmin_a.trans (eventProb_mono hw_nn (pair_sdiff_sub hX.subset hX.ne hx))
    · rw [hxb] at hx ⊢; have hX' : X ⊂ {b, a} := by simpa [Set.pair_comm] using hX
      exact hmin_b.trans (eventProb_mono hw_nn (pair_sdiff_sub hX'.subset hX'.ne hx))

/-- Verification of all five College Council cores and failure of `Or` (`main.tex:1702-1711`). -/
theorem collegeCouncilOp_table :
    collegeCouncilOp Set.univ = {0, 1} ∧ collegeCouncilOp {0, 1} = {0} ∧
    collegeCouncilOp {5, 6} = {5, 6} ∧ collegeCouncilOp {2, 3, 4} = {2} ∧
    collegeCouncilOp {2, 3, 4, 5, 6} = {2, 3, 4, 5, 6} ∧
    collegeCouncilOp ({5, 6} ∪ {2, 3, 4}) ≠
      collegeCouncilOp {5, 6} ∪ collegeCouncilOp {2, 3, 4} := by
  have hreg := isRegularProbDist_collegeCouncilDist
  have hw_nn : ∀ i : Fin 7, 0 ≤ collegeCouncilWeights i := fun i ↦ by
    fin_cases i <;> norm_num [collegeCouncilWeights]
  have h1 : collegeCouncilOp Set.univ = {0, 1} := by
    refine cc_pair_core trivial trivial ?_ ?_ ?_ ?_ <;>
      norm_num [eventProb_def, Fin.sum_univ_seven, collegeCouncilWeights]
  have h2 : collegeCouncilOp {0, 1} = {0} := by
    rw [show ({0, 1} : Set (Fin 7)) = {1} ∪ {0} by ext z; fin_cases z <;> simp, collegeCouncilOp,
      stableRevisionOp_union_singleton_eq_singleton_iff hreg.isProbDist le_rfl (by norm_num)
        (by simp), eventProb_singleton]; norm_num [collegeCouncilDist, collegeCouncilWeights]
  have h3 : collegeCouncilOp {5, 6} = {5, 6} := by
    refine cc_pair_core (by simp) (by simp) ?_ ?_ ?_ ?_ <;>
      norm_num [eventProb_def, Fin.sum_univ_seven, collegeCouncilWeights]
  have h4 : collegeCouncilOp {2, 3, 4} = {2} := by
    rw [show ({2, 3, 4} : Set (Fin 7)) = {3, 4} ∪ {2} by ext z; fin_cases z <;> simp,
      collegeCouncilOp, stableRevisionOp_union_singleton_eq_singleton_iff hreg.isProbDist le_rfl
        (by norm_num) (by simp), eventProb_pair _ (by decide)]
    norm_num [collegeCouncilDist, collegeCouncilWeights]
  have h5 : collegeCouncilOp {2, 3, 4, 5, 6} = {2, 3, 4, 5, 6} := by
    set S : Set (Fin 7) := {2, 3, 4, 5, 6}; rw [collegeCouncilOp_eq_iff ⟨2, by simp [S]⟩]
    refine ⟨Set.Subset.rfl, ⟨2, by simp [S]⟩, fun ω hω ↦ ?_, fun X hX ⟨x, hx⟩ ↦ ?_⟩
    · rw [Set.sdiff_self, eventProb_empty]; fin_cases ω <;> simp_all [S, collegeCouncilWeights]
    · obtain ⟨y, hyS, hyX⟩ := Set.exists_of_ssubset hX
      have hy_le := single_le_eventProb hw_nn (show y ∈ S \ X from ⟨hyS, hyX⟩)
      by_cases h56X : (5 : Fin 7) ∈ X ∨ (6 : Fin 7) ∈ X
      · rcases h56X with h5 | h6 <;> [refine ⟨5, h5, ?_⟩; refine ⟨6, h6, ?_⟩] <;>
          (fin_cases y <;> simp_all [S, collegeCouncilWeights] <;> linarith)
      rw [not_or] at h56X; by_cases h2X : (2 : Fin 7) ∈ X
      · have h56 := eventProb_mono hw_nn (show ({5, 6} : Set (Fin 7)) ⊆ S \ X from
          fun z hz ↦ by fin_cases z <;> simp_all [S])
        rw [eventProb_pair _ (by decide)] at h56
        by_cases h34X : (3 : Fin 7) ∈ X ∨ (4 : Fin 7) ∈ X
        · rcases h34X with h3 | h4 <;> [refine ⟨3, h3, ?_⟩; refine ⟨4, h4, ?_⟩] <;>
            (norm_num [collegeCouncilWeights] at h56 ⊢; linarith)
        · rw [not_or] at h34X; refine ⟨2, h2X, ?_⟩
          have hle := eventProb_mono hw_nn (show ({3, 4, 5, 6} : Set (Fin 7)) ⊆ S \ X from
            fun z hz ↦ by fin_cases z <;> simp_all [S])
          norm_num [eventProb_def, Fin.sum_univ_seven, collegeCouncilWeights] at hle ⊢; linarith
      · refine ⟨x, hx, ?_⟩
        have hle := single_le_eventProb hw_nn (show (2 : Fin 7) ∈ S \ X from ⟨by simp [S], h2X⟩)
        have hxS := hX.subset hx; fin_cases x <;> simp_all [S, collegeCouncilWeights] <;> linarith
  refine ⟨h1, h2, h3, h4, h5, fun heq ↦ ?_⟩
  rw [show ({5, 6} : Set (Fin 7)) ∪ {2, 3, 4} = {2, 3, 4, 5, 6} by ext z; fin_cases z <;> simp,
    h5, h3, h4] at heq
  have h3mem : (3 : Fin 7) ∈ ({5, 6} : Set (Fin 7)) ∪ {2} := heq ▸ (by simp); simp at h3mem

/-- Probabilistic soundness of `(Scott[t])` for $t = p / (p + q)$ (`0 < q ≤ p`). -/
theorem satisfiesScottT_of_representsSelection [Fintype Ω] {μ : Ω → ℝ} {σ : Set Ω → Set Ω}
    {p q : ℕ} (hμ : IsProbDist μ) (hq : 0 < q) (hqp : q ≤ p)
    (hrep : RepresentsSelection μ ((p : ℝ) / (p + q)) σ) : SatisfiesScottT σ p q := by
  rw [← satisfiesBooleanScottT_iff_satisfiesScottT]; let t : ℝ := (p : ℝ) / (p + q)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hpqR : (q : ℝ) ≤ p := Nat.cast_le.mpr hqp
  have hden : (0 : ℝ) < (p : ℝ) + q := by linarith
  have ht0 : 1 / 2 ≤ t := by dsimp [t]; rw [div_le_div_iff₀ zero_lt_two hden]; linarith
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one hden]; linarith
  have hodds : t / (1 - t) = (p : ℝ) / q := by dsimp [t]; field_simp [hden.ne', hqR.ne']; ring
  have hdom_iff : ∀ (x : Ω) (X : Set Ω),
      SelStateDom σ x X ↔ x ∉ X ∧ ((p : ℝ) / q) * eventProb μ X < μ x := fun x X ↦ by
    rw [selStateDom_iff, representsSelection_iff.mp hrep (X ∪ {x}), ← selStateDom_iff,
      selStateDom_stableRevisionOp_iff_of_isProbDist hμ ht0 ht1, hodds]
  have hstrict_lt : ∀ {X Y : Set Ω}, SelDomStrict σ X Y →
      (p : ℝ) * eventProb μ Y < (q : ℝ) * eventProb μ X := fun ⟨a, ha, hdom⟩ ↦ by
    have hlt := ((hdom_iff a _).mp hdom).2
    rw [div_mul_eq_mul_div, div_lt_iff₀ hqR] at hlt; rw [ha, eventProb_singleton]; linarith
  intro m A B f hflast hf; refine not_isConfigBalanced_of_bounds μ (fun i ↦ ?_) ?_
  · have hi := hf i; cases hfi : f i <;> simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hi
    · obtain ⟨b, hb, hnot⟩ := hi; rw [hb, eventProb_singleton]; dsimp [leftMult, rightMult]
      by_cases hbA : b ∈ A i
      · exact (mul_le_mul_of_nonneg_right hpqR (hμ.nonneg b)).trans
          (mul_le_mul_of_nonneg_left (single_le_eventProb hμ.nonneg hbA) (Nat.cast_nonneg p))
      · rw [hdom_iff, not_and] at hnot
        have h := not_lt.mp (hnot hbA); rw [div_mul_eq_mul_div, le_div_iff₀ hqR] at h; linarith
    · dsimp [leftMult, rightMult]; exact (hstrict_lt hi).le
  · rw [hflast]; exact hstrict_lt (by simpa [hflast] using hf (Fin.last m))
/-- Explicit violation of `(Scott[2/3])` (`p = 2, q = 1`) by `collegeCouncilOp`. -/
theorem collegeCouncilOp_not_satisfiesScottT_two_one :
    ¬ SatisfiesScottT collegeCouncilOp 2 1 := by
  rw [← satisfiesBooleanScottT_iff_satisfiesScottT]
  have hprob := isRegularProbDist_collegeCouncilDist.isProbDist
  let A : Fin 4 → Set (Fin 7) := ![{4}, {4}, {5, 6}, {3}]
  let B : Fin 4 → Set (Fin 7) := ![{5}, {6}, {3}, {4}]
  let f : Fin 4 → Bool := ![true, true, false, true]
  have hs : ∀ (x y : Fin 7), x ≠ y → collegeCouncilWeights y < collegeCouncilWeights x →
      SelDomStrict collegeCouncilOp {x} {y} := fun x y hxy hlt ↦ by
    rw [collegeCouncilOp, selDomStrict_singleton_iff,
      selStateDom_stableRevisionOp_half_iff hprob, Set.mem_singleton_iff, eventProb_singleton]
    exact ⟨hxy, div_lt_div_of_pos_right hlt (by norm_num)⟩
  have hw2 : SelDomWeak collegeCouncilOp (A 2) (B 2) := by
    dsimp [A, B, collegeCouncilOp]; rw [selDomWeak_singleton_iff,
      selStateDom_stableRevisionOp_half_iff hprob, eventProb_pair _ (by decide)]
    rintro ⟨_, hlt⟩; norm_num [collegeCouncilDist, collegeCouncilWeights] at hlt
  intro hB; refine hB 3 A B f rfl (fun i ↦ ?_) ?_
  · fin_cases i <;> [exact hs 4 5 (by decide) (by norm_num [collegeCouncilWeights]);
      exact hs 4 6 (by decide) (by norm_num [collegeCouncilWeights]); exact hw2;
      exact hs 3 4 (by decide) (by norm_num [collegeCouncilWeights])]
  · classical
    rw [isConfigBalanced_iff]; intro ω; rw [Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases ω <;> simp [A, B, f, leftMult, rightMult]
/-- The College Council majority operator cannot arise from $2/3$-supermajority voting. -/
theorem not_isRepresentableSelection_two_thirds_collegeCouncilOp :
    ¬ IsRepresentableSelection (2 / 3) collegeCouncilOp ∧
    ¬ IsRegularRepresentableSelection (2 / 3) collegeCouncilOp := by
  have hnot : ¬ IsRepresentableSelection (2 / 3) collegeCouncilOp := fun h ↦ by
    obtain ⟨ν, hν, hrep⟩ := isRepresentableSelection_iff.mp h
    exact collegeCouncilOp_not_satisfiesScottT_two_one (satisfiesScottT_of_representsSelection
      hν (by omega) (by omega) (by convert hrep using 2; norm_num))
  exact ⟨hnot, fun hreg ↦ hnot hreg.isRepresentableSelection⟩
end Papers.arxiv_2509_02495
