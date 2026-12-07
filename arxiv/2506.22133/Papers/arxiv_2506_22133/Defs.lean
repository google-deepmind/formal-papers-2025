module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.WithBot

/-!
# Core Definitions for Undominated Committees and Lindahl Equilibria

This module introduces the shared social-choice and market-equilibrium definitions used throughout
the formalization of Song, Nguyen, and Lin, *A few good choices* (`arXiv:2506.22133v2`).

## Main declarations

- `Papers.«arxiv-2506.22133».prefers`, `prefersLe`, `extPref`, `prefersExt`, `prefersExtLe`:
  strict and weak individual preferences over candidates `A` and over `WithBot A` (`A ∪ {∅}` with
  the outside option `⊥` strictly least preferred).
- `Papers.«arxiv-2506.22133».prefersAll`, `IsAlphaUndominated`, `IsCondorcetWinningSet`:
  $\alpha$-undominated committees and Condorcet winning sets ($\alpha = 1/2$).
- `Papers.«arxiv-2506.22133».TPrefersCommittee`, `TPrefersCandidate`, `IsTAlphaUndominated`:
  $t$-preference relations and $(t, \alpha)$-undominated sets.
- `Papers.«arxiv-2506.22133».voterDemand`, `randomDemandProb`, `producerFeasible`,
  `producerRevenue`, `producerOptimal`, `scaledProducerFeasible`, `scaledProducerOptimal`:
  individual random demand and producer optimization sets.
- `Papers.«arxiv-2506.22133».IsLEO`, `IsScaledLEO`:
  Lindahl equilibrium with ordinal preferences (LEO) and scaled LEO ($s$-SLEO).
- `Papers.«arxiv-2506.22133».boundaryCandidate`, `IsCovered`, `IsTCovered`, `IsStrictTCovered`,
  `omega`: boundary candidates, covering notions, and the Chernoff decay factor $\omega(\gamma, t)$.

## Source correspondence

- `framework.tex:1-92` (`def:LEO`, `leo-1`, `leo-2`, `leo-3`)
- `condorcet.tex:5-14, 110-128` (`def:boundary`, $\alpha$-undominated set, covered voter)
- `generalized.tex:9-25, 85-113, 165, 206-213` (`def:sSLEO`, `def:boundary-sleo`, `def:t-cover`,
  $(t, \alpha)$-undominated set, $\omega(\gamma, t)$)

## Formalization notes

In `generalized.tex:211-213` (`def:t-cover`), defining $t$-covering via strict preference
$C \succ_v^t a_v$ conflicts with `claim:deviating_people` (`generalized.tex:217-224`); we define
`IsTCovered` using weak preference $\succeq_v$ (matching Section 3's covering notion) and retain
`IsStrictTCovered` for the counterexample in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

open MeasureTheory

/-! ### Individual preferences over `A` and `WithBot A` -/

section Preferences

variable {V A : Type*}

/-- Voter `v` strictly prefers candidate `a` to candidate `b` under the preference profile `pref`,
written $a \succ_v b$ (meaning `b < a` in the linear order `pref v`). -/
def prefers (pref : V → LinearOrder A) (v : V) (a b : A) : Prop :=
  (pref v).lt b a

lemma prefers_def (pref : V → LinearOrder A) (v : V) (a b : A) :
    prefers pref v a b = (pref v).lt b a :=
  rfl

@[simp, grind =]
lemma prefers_iff {pref : V → LinearOrder A} {v : V} {a b : A} :
    prefers pref v a b ↔ (pref v).lt b a :=
  Iff.rfl

/-- Voter `v` weakly prefers candidate `a` to candidate `b` under `pref`,
written $a \succeq_v b$. -/
def prefersLe (pref : V → LinearOrder A) (v : V) (a b : A) : Prop :=
  (pref v).le b a

lemma prefersLe_def (pref : V → LinearOrder A) (v : V) (a b : A) :
    prefersLe pref v a b = (pref v).le b a :=
  rfl

@[simp, grind =]
lemma prefersLe_iff {pref : V → LinearOrder A} {v : V} {a b : A} :
    prefersLe pref v a b ↔ (pref v).le b a :=
  Iff.rfl

lemma prefers_irrefl (pref : V → LinearOrder A) (v : V) (a : A) :
    ¬ prefers pref v a a := by
  let _ : LinearOrder A := pref v
  exact lt_irrefl a

lemma prefers_asymm {pref : V → LinearOrder A} {v : V} {a b : A}
    (h : prefers pref v a b) : ¬ prefers pref v b a := by
  let _ : LinearOrder A := pref v
  exact lt_asymm h

lemma prefers_trans {pref : V → LinearOrder A} {v : V} {a b c : A}
    (hab : prefers pref v a b) (hbc : prefers pref v b c) :
    prefers pref v a c := by
  let _ : LinearOrder A := pref v
  exact lt_trans hbc hab

lemma prefers_of_prefers_of_prefersLe {pref : V → LinearOrder A} {v : V} {a b c : A}
    (hab : prefers pref v a b) (hbc : prefersLe pref v b c) :
    prefers pref v a c := by
  let _ : LinearOrder A := pref v
  exact lt_of_le_of_lt hbc hab

lemma prefers_of_prefersLe_of_prefers {pref : V → LinearOrder A} {v : V} {a b c : A}
    (hab : prefersLe pref v a b) (hbc : prefers pref v b c) :
    prefers pref v a c := by
  let _ : LinearOrder A := pref v
  exact lt_of_lt_of_le hbc hab

lemma prefersLe_of_prefers {pref : V → LinearOrder A} {v : V} {a b : A}
    (h : prefers pref v a b) : prefersLe pref v a b := by
  let _ : LinearOrder A := pref v
  exact le_of_lt h

lemma prefers_iff_prefersLe_and_ne {pref : V → LinearOrder A} {v : V} {a b : A} :
    prefers pref v a b ↔ prefersLe pref v a b ∧ a ≠ b := by
  let _ : LinearOrder A := pref v
  exact ⟨fun h ↦ ⟨le_of_lt h, ne_of_gt h⟩, fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne.symm⟩

/-- Extended linear order on `WithBot A` ($A \cup \{\emptyset\}$) placing the outside option `⊥`
strictly below every candidate in `A`. -/
@[instance_reducible]
def extPref (pref : V → LinearOrder A) (v : V) : LinearOrder (WithBot A) :=
  let _ : LinearOrder A := pref v
  inferInstance

/-- Strict preference on `WithBot A` extending `prefers pref v` with `⊥` least preferred. -/
def prefersExt (pref : V → LinearOrder A) (v : V) (x y : WithBot A) : Prop :=
  (extPref pref v).lt y x

lemma prefersExt_def (pref : V → LinearOrder A) (v : V) (x y : WithBot A) :
    prefersExt pref v x y = (extPref pref v).lt y x :=
  rfl

/-- Weak preference on `WithBot A` extending `prefersLe pref v` with `⊥` least preferred. -/
def prefersExtLe (pref : V → LinearOrder A) (v : V) (x y : WithBot A) : Prop :=
  (extPref pref v).le y x

lemma prefersExtLe_def (pref : V → LinearOrder A) (v : V) (x y : WithBot A) :
    prefersExtLe pref v x y = (extPref pref v).le y x :=
  rfl

@[simp, grind =]
lemma prefersExt_coe_coe {pref : V → LinearOrder A} {v : V} {a b : A} :
    prefersExt pref v (a : WithBot A) (b : WithBot A) ↔ prefers pref v a b := by
  let _ : LinearOrder A := pref v
  exact WithBot.coe_lt_coe

@[simp]
lemma prefersExt_coe_bot {pref : V → LinearOrder A} {v : V} (a : A) :
    prefersExt pref v (a : WithBot A) ⊥ := by
  let _ : LinearOrder A := pref v
  exact WithBot.bot_lt_coe a

@[simp]
lemma not_prefersExt_bot {pref : V → LinearOrder A} {v : V} (x : WithBot A) :
    ¬ prefersExt pref v ⊥ x := by
  let _ : LinearOrder A := pref v
  exact not_lt_bot

@[simp, grind =]
lemma prefersExtLe_coe_coe {pref : V → LinearOrder A} {v : V} {a b : A} :
    prefersExtLe pref v (a : WithBot A) (b : WithBot A) ↔ prefersLe pref v a b := by
  let _ : LinearOrder A := pref v
  exact WithBot.coe_le_coe

@[simp]
lemma prefersExtLe_bot {pref : V → LinearOrder A} {v : V} (x : WithBot A) :
    prefersExtLe pref v x ⊥ := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact bot_le (a := x)

lemma prefersExt_irrefl (pref : V → LinearOrder A) (v : V) (x : WithBot A) :
    ¬ prefersExt pref v x x := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact lt_irrefl x

lemma prefersExtLe_refl (pref : V → LinearOrder A) (v : V) (x : WithBot A) :
    prefersExtLe pref v x x := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact le_rfl

lemma prefersExt_trans {pref : V → LinearOrder A} {v : V} {x y z : WithBot A}
    (hxy : prefersExt pref v x y) (hyz : prefersExt pref v y z) :
    prefersExt pref v x z := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact lt_trans hyz hxy

lemma prefersExtLe_trans {pref : V → LinearOrder A} {v : V} {x y z : WithBot A}
    (hxy : prefersExtLe pref v x y) (hyz : prefersExtLe pref v y z) :
    prefersExtLe pref v x z := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact le_trans hyz hxy

lemma prefersExt_of_prefersExt_of_prefersExtLe {pref : V → LinearOrder A} {v : V}
    {x y z : WithBot A} (hxy : prefersExt pref v x y) (hyz : prefersExtLe pref v y z) :
    prefersExt pref v x z := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact lt_of_le_of_lt hyz hxy

lemma prefersExt_of_prefersExtLe_of_prefersExt {pref : V → LinearOrder A} {v : V}
    {x y z : WithBot A} (hxy : prefersExtLe pref v x y) (hyz : prefersExt pref v y z) :
    prefersExt pref v x z := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact lt_of_lt_of_le hyz hxy

lemma prefersExtLe_of_prefersExt {pref : V → LinearOrder A} {v : V} {x y : WithBot A}
    (h : prefersExt pref v x y) : prefersExtLe pref v x y := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact le_of_lt h

lemma prefersExt_total_or_eq (pref : V → LinearOrder A) (v : V) (x y : WithBot A) :
    prefersExt pref v x y ∨ x = y ∨ prefersExt pref v y x := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  rcases lt_trichotomy y x with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

lemma not_prefersExt_iff {pref : V → LinearOrder A} {v : V} {x y : WithBot A} :
    ¬ prefersExt pref v x y ↔ prefersExtLe pref v y x := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact not_lt

lemma not_prefersExtLe_iff {pref : V → LinearOrder A} {v : V} {x y : WithBot A} :
    ¬ prefersExtLe pref v x y ↔ prefersExt pref v y x := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact not_le

lemma prefersExt_iff_prefersExtLe_and_ne {pref : V → LinearOrder A} {v : V} {x y : WithBot A} :
    prefersExt pref v x y ↔ prefersExtLe pref v x y ∧ x ≠ y := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  exact ⟨fun h ↦ ⟨le_of_lt h, ne_of_gt h⟩, fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne.symm⟩

end Preferences

/-! ### Undominated committees and Condorcet winning sets -/

section Undominance

variable {V A : Type*}

/-- Voter `v` strictly prefers candidate `a` to every candidate in committee `C` ($a \succ_v C$). -/
def prefersAll (pref : V → LinearOrder A) (v : V) (a : A) (C : Finset A) : Prop :=
  ∀ c ∈ C, prefers pref v a c

lemma prefersAll_def (pref : V → LinearOrder A) (v : V) (a : A) (C : Finset A) :
    prefersAll pref v a C = ∀ c ∈ C, prefers pref v a c :=
  rfl

@[simp, grind =]
lemma prefersAll_iff {pref : V → LinearOrder A} {v : V} {a : A} {C : Finset A} :
    prefersAll pref v a C ↔ ∀ c ∈ C, prefers pref v a c :=
  Iff.rfl

lemma prefersAll_anti {pref : V → LinearOrder A} {v : V} {a : A} {C C' : Finset A}
    (hCC' : C ⊆ C') (h : prefersAll pref v a C') : prefersAll pref v a C :=
  fun c hc ↦ h c (hCC' hc)

/-- A committee $C \subseteq A$ is an $\alpha$-undominated set if for every outside candidate
$a \in A \setminus C$, at most $\lfloor \alpha |V| \rfloor$ voters strictly prefer $a$ to every
member of $C$. -/
def IsAlphaUndominated [Fintype V] (pref : V → LinearOrder A) (α : ℝ) (C : Finset A) : Prop :=
  ∀ a : A, a ∉ C →
    (Set.ncard {v : V | prefersAll pref v a C} : ℤ) ≤ ⌊α * (Fintype.card V : ℝ)⌋

lemma isAlphaUndominated_def [Fintype V] (pref : V → LinearOrder A) (α : ℝ) (C : Finset A) :
    IsAlphaUndominated pref α C =
      ∀ a : A, a ∉ C →
        (Set.ncard {v : V | prefersAll pref v a C} : ℤ) ≤ ⌊α * (Fintype.card V : ℝ)⌋ :=
  rfl

lemma isAlphaUndominated_iff_real [Fintype V] {pref : V → LinearOrder A} {α : ℝ} {C : Finset A} :
    IsAlphaUndominated pref α C ↔
      ∀ a : A, a ∉ C →
        (Set.ncard {v : V | prefersAll pref v a C} : ℝ) ≤ α * (Fintype.card V : ℝ) := by
  simp only [IsAlphaUndominated, Int.le_floor, Int.cast_natCast]

lemma IsAlphaUndominated.mono [Fintype V] {pref : V → LinearOrder A} {α : ℝ}
    {C C' : Finset A} (hC : IsAlphaUndominated pref α C) (hsub : C ⊆ C') :
    IsAlphaUndominated pref α C' := by
  rw [isAlphaUndominated_iff_real] at hC ⊢
  intro a ha'
  have ha : a ∉ C := fun h ↦ ha' (hsub h)
  have hle : Set.ncard {v : V | prefersAll pref v a C'} ≤
      Set.ncard {v : V | prefersAll pref v a C} :=
    Set.ncard_le_ncard (fun v hv ↦ prefersAll_anti hsub hv) (Set.toFinite _)
  exact le_trans (Nat.cast_le.mpr hle) (hC a ha)

lemma IsAlphaUndominated.mono_alpha [Fintype V] {pref : V → LinearOrder A} {α₁ α₂ : ℝ}
    {C : Finset A} (hC : IsAlphaUndominated pref α₁ C) (hα : α₁ ≤ α₂) :
    IsAlphaUndominated pref α₂ C := by
  rw [isAlphaUndominated_iff_real] at hC ⊢
  intro a ha
  exact (hC a ha).trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))

/-- A Condorcet winning set is a $1/2$-undominated committee. -/
def IsCondorcetWinningSet [Fintype V] (pref : V → LinearOrder A) (C : Finset A) : Prop :=
  IsAlphaUndominated pref (1 / 2) C

lemma isCondorcetWinningSet_def [Fintype V] (pref : V → LinearOrder A) (C : Finset A) :
    IsCondorcetWinningSet pref C = IsAlphaUndominated pref (1 / 2) C :=
  rfl

@[simp, grind =]
lemma isCondorcetWinningSet_iff [Fintype V] {pref : V → LinearOrder A} {C : Finset A} :
    IsCondorcetWinningSet pref C ↔ IsAlphaUndominated pref (1 / 2) C :=
  Iff.rfl

/-- Voter `v` $t$-prefers committee `C` to candidate `a` ($C \succ_v^t a$) if at least $t$
candidates in `C` are strictly preferred by `v` to `a`. -/
def TPrefersCommittee (pref : V → LinearOrder A) (t : ℕ) (v : V) (C : Finset A) (a : A) : Prop :=
  t ≤ Set.ncard {c : A | c ∈ C ∧ prefers pref v c a}

lemma tPrefersCommittee_def (pref : V → LinearOrder A) (t : ℕ) (v : V) (C : Finset A) (a : A) :
    TPrefersCommittee pref t v C a = (t ≤ Set.ncard {c : A | c ∈ C ∧ prefers pref v c a}) :=
  rfl

@[simp, grind =]
lemma tPrefersCommittee_iff {pref : V → LinearOrder A} {t : ℕ} {v : V} {C : Finset A} {a : A} :
    TPrefersCommittee pref t v C a ↔ t ≤ Set.ncard {c : A | c ∈ C ∧ prefers pref v c a} :=
  Iff.rfl

/-- Voter `v` $t$-prefers candidate `a` to committee `C` ($a \succ_v^t C$) if fewer than $t$
candidates in `C` are strictly preferred by `v` to `a`. -/
def TPrefersCandidate (pref : V → LinearOrder A) (t : ℕ) (v : V) (a : A) (C : Finset A) : Prop :=
  ¬ TPrefersCommittee pref t v C a

lemma tPrefersCandidate_def (pref : V → LinearOrder A) (t : ℕ) (v : V) (a : A) (C : Finset A) :
    TPrefersCandidate pref t v a C = ¬ TPrefersCommittee pref t v C a :=
  rfl

@[simp, grind =]
lemma tPrefersCandidate_iff {pref : V → LinearOrder A} {t : ℕ} {v : V} {a : A} {C : Finset A} :
    TPrefersCandidate pref t v a C ↔ Set.ncard {c : A | c ∈ C ∧ prefers pref v c a} < t := by
  simp [TPrefersCandidate, TPrefersCommittee]

lemma tPrefersCandidate_anti {pref : V → LinearOrder A} {t : ℕ} {v : V} {a : A}
    {C C' : Finset A} (hsub : C ⊆ C') (h : TPrefersCandidate pref t v a C') :
    TPrefersCandidate pref t v a C := by
  rw [tPrefersCandidate_iff] at h ⊢
  have hle : Set.ncard {c : A | c ∈ C ∧ prefers pref v c a} ≤
      Set.ncard {c : A | c ∈ C' ∧ prefers pref v c a} :=
    Set.ncard_le_ncard (fun c ⟨hc, hp⟩ ↦ ⟨hsub hc, hp⟩) (C'.finite_toSet.subset fun _ h ↦ h.1)
  exact lt_of_le_of_lt hle h

lemma tPrefersCandidate_one_iff {pref : V → LinearOrder A} {v : V} {a : A} {C : Finset A}
    (ha : a ∉ C) :
    TPrefersCandidate pref 1 v a C ↔ prefersAll pref v a C := by
  have hfin : {c : A | c ∈ C ∧ prefers pref v c a}.Finite :=
    C.finite_toSet.subset fun _ h ↦ h.1
  rw [tPrefersCandidate_iff, Nat.lt_one_iff, Set.ncard_eq_zero hfin,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h c hc
    have hnot : ¬ prefers pref v c a := fun hca ↦ h c ⟨hc, hca⟩
    have hne : a ≠ c := fun heq ↦ ha (heq ▸ hc)
    let _ : LinearOrder A := pref v
    exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  · intro h c ⟨hc, hca⟩
    exact prefers_asymm (h c hc) hca

/-- A subset $C \subseteq A$ with $|C| \ge t$ is a $(t, \alpha)$-undominated set if for every
$a \in A \setminus C$, at most $\lfloor \alpha |V| \rfloor$ voters $t$-prefer $a$ to $C$. -/
def IsTAlphaUndominated [Fintype V] (pref : V → LinearOrder A) (t : ℕ) (α : ℝ)
    (C : Finset A) : Prop :=
  t ≤ C.card ∧
    ∀ a : A, a ∉ C →
      (Set.ncard {v : V | TPrefersCandidate pref t v a C} : ℤ) ≤ ⌊α * (Fintype.card V : ℝ)⌋

lemma isTAlphaUndominated_def [Fintype V] (pref : V → LinearOrder A) (t : ℕ) (α : ℝ)
    (C : Finset A) :
    IsTAlphaUndominated pref t α C =
      (t ≤ C.card ∧
        ∀ a : A, a ∉ C →
          (Set.ncard {v : V | TPrefersCandidate pref t v a C} : ℤ) ≤
            ⌊α * (Fintype.card V : ℝ)⌋) :=
  rfl

lemma isTAlphaUndominated_iff_real [Fintype V] {pref : V → LinearOrder A} {t : ℕ} {α : ℝ}
    {C : Finset A} :
    IsTAlphaUndominated pref t α C ↔
      t ≤ C.card ∧
        ∀ a : A, a ∉ C →
          (Set.ncard {v : V | TPrefersCandidate pref t v a C} : ℝ) ≤ α * (Fintype.card V : ℝ) := by
  simp only [IsTAlphaUndominated, Int.le_floor, Int.cast_natCast]

lemma isTAlphaUndominated_one_iff [Fintype V] {pref : V → LinearOrder A} {α : ℝ} {C : Finset A} :
    IsTAlphaUndominated pref 1 α C ↔ 1 ≤ C.card ∧ IsAlphaUndominated pref α C := by
  simp only [IsTAlphaUndominated, IsAlphaUndominated]
  constructor
  · rintro ⟨hcard, h⟩
    refine ⟨hcard, fun a ha ↦ ?_⟩
    have heq : {v : V | TPrefersCandidate pref 1 v a C} = {v : V | prefersAll pref v a C} := by
      ext v
      exact tPrefersCandidate_one_iff ha
    rw [← heq]
    exact h a ha
  · rintro ⟨hcard, h⟩
    refine ⟨hcard, fun a ha ↦ ?_⟩
    have heq : {v : V | TPrefersCandidate pref 1 v a C} = {v : V | prefersAll pref v a C} := by
      ext v
      exact tPrefersCandidate_one_iff ha
    rw [heq]
    exact h a ha

lemma IsTAlphaUndominated.mono [Fintype V] {pref : V → LinearOrder A} {t : ℕ} {α : ℝ}
    {C C' : Finset A} (hC : IsTAlphaUndominated pref t α C) (hsub : C ⊆ C') :
    IsTAlphaUndominated pref t α C' := by
  rw [isTAlphaUndominated_iff_real] at hC ⊢
  refine ⟨hC.1.trans (Finset.card_le_card hsub), fun a ha' ↦ ?_⟩
  have ha : a ∉ C := fun h ↦ ha' (hsub h)
  have hle : Set.ncard {v : V | TPrefersCandidate pref t v a C'} ≤
      Set.ncard {v : V | TPrefersCandidate pref t v a C} :=
    Set.ncard_le_ncard (fun v hv ↦ tPrefersCandidate_anti hsub hv) (Set.toFinite _)
  exact le_trans (Nat.cast_le.mpr hle) (hC.2 a ha)

lemma IsTAlphaUndominated.mono_alpha [Fintype V] {pref : V → LinearOrder A} {t : ℕ}
    {α₁ α₂ : ℝ} {C : Finset A} (hC : IsTAlphaUndominated pref t α₁ C) (hα : α₁ ≤ α₂) :
    IsTAlphaUndominated pref t α₂ C := by
  rw [isTAlphaUndominated_iff_real] at hC ⊢
  exact ⟨hC.1, fun a ha ↦ (hC.2 a ha).trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))⟩

/-- Any committee $C$ of size at most $k$ can be enlarged to a committee of exact size $k$
whenever $k \le |A|$. -/
lemma exists_superset_card_eq [Fintype A] {C : Finset A} {k : ℕ}
    (hCk : C.card ≤ k) (hkA : k ≤ Fintype.card A) :
    ∃ C' : Finset A, C ⊆ C' ∧ C'.card = k := by
  classical
  have hsub : k - C.card ≤ (Finset.univ \ C).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hsub
  refine ⟨C ∪ D, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint C D :=
    Finset.disjoint_left.mpr fun a haC haD ↦ (Finset.mem_sdiff.mp (hDsub haD)).2 haC
  rw [Finset.card_union_of_disjoint hdisj, hDcard]
  omega

end Undominance

/-! ### Voter demand, producer optimization, LEO, and scaled LEO -/

section LindahlEquilibrium

variable {V A : Type*}

/-- Voter `v`'s demand at personalized price vector `pv : WithBot A → ℝ` and realized income `b`:
the most preferred affordable alternative in $A \cup \{\emptyset\}$, defaulting to `⊥` if no option
is affordable. -/
noncomputable def voterDemand [Fintype A] (pref : V → LinearOrder A) (v : V)
    (pv : WithBot A → ℝ) (b : ℝ) : WithBot A := by
  classical
  let _ : LinearOrder (WithBot A) := extPref pref v
  let S : Finset (WithBot A) := Finset.univ.filter fun x ↦ pv x ≤ b
  exact if h : S.Nonempty then S.max' h else ⊥

lemma voterDemand_affordable [Fintype A] {pref : V → LinearOrder A} {v : V}
    {pv : WithBot A → ℝ} {b : ℝ} (hbot : pv ⊥ ≤ b) :
    pv (voterDemand pref v pv b) ≤ b := by
  classical
  let _ : LinearOrder (WithBot A) := extPref pref v
  let S : Finset (WithBot A) := Finset.univ.filter fun x ↦ pv x ≤ b
  have hne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩⟩
  have hmem : S.max' hne ∈ S := Finset.max'_mem S hne
  simpa [voterDemand, S, hne] using (Finset.mem_filter.mp hmem).2

lemma prefersExtLe_voterDemand [Fintype A] {pref : V → LinearOrder A} {v : V}
    {pv : WithBot A → ℝ} {b : ℝ} {x : WithBot A} (hx : pv x ≤ b) :
    prefersExtLe pref v (voterDemand pref v pv b) x := by
  classical
  let _ : LinearOrder (WithBot A) := extPref pref v
  let S : Finset (WithBot A) := Finset.univ.filter fun y ↦ pv y ≤ b
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hne : S.Nonempty := ⟨x, hxS⟩
  have hle : x ≤ S.max' hne := Finset.le_max' S x hxS
  simpa [voterDemand, S, hne, prefersExtLe] using hle

lemma voterDemand_eq_iff [Fintype A] {pref : V → LinearOrder A} {v : V}
    {pv : WithBot A → ℝ} {b : ℝ} {x : WithBot A} (hbot : pv ⊥ ≤ b) :
    voterDemand pref v pv b = x ↔ pv x ≤ b ∧ ∀ y : WithBot A, prefersExt pref v y x → b < pv y := by
  constructor
  · intro heq
    refine ⟨heq ▸ voterDemand_affordable hbot, fun y hyx ↦ ?_⟩
    by_contra hle
    have hpy : pv y ≤ b := not_lt.mp hle
    have hxy : prefersExtLe pref v x y := heq ▸ prefersExtLe_voterDemand hpy
    exact prefersExt_irrefl pref v x (prefersExt_of_prefersExtLe_of_prefersExt hxy hyx)
  · rintro ⟨hpx, hgt⟩
    have hd_aff : pv (voterDemand pref v pv b) ≤ b := voterDemand_affordable hbot
    have hd_ge : prefersExtLe pref v (voterDemand pref v pv b) x := prefersExtLe_voterDemand hpx
    by_contra hne
    have hd_gt : prefersExt pref v (voterDemand pref v pv b) x :=
      prefersExt_iff_prefersExtLe_and_ne.mpr ⟨hd_ge, hne⟩
    exact (not_lt.mpr hd_aff) (hgt _ hd_gt)

/-- Random demand probability $\Pr[\mathcal{D}_v(\mathbf{p}_v, \mathcal{I}) = x]$ under income
measure $\mu$. -/
noncomputable def randomDemandProb [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ)
    (v : V) (pv : WithBot A → ℝ) (x : WithBot A) : ℝ :=
  μ.real {b : ℝ | voterDemand pref v pv b = x}

lemma randomDemandProb_def [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ)
    (v : V) (pv : WithBot A → ℝ) (x : WithBot A) :
    randomDemandProb pref μ v pv x = μ.real {b : ℝ | voterDemand pref v pv b = x} :=
  rfl

lemma randomDemandProb_nonneg [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ)
    (v : V) (pv : WithBot A → ℝ) (x : WithBot A) :
    0 ≤ randomDemandProb pref μ v pv x :=
  measureReal_nonneg

lemma randomDemandProb_le_one [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (v : V) (pv : WithBot A → ℝ) (x : WithBot A) :
    randomDemandProb pref μ v pv x ≤ 1 := by
  simp [randomDemandProb]

/-- Producer feasible region $\Gamma(B) = \{z \in \mathbb{R}_+^A \mid \sum_{a \in A} z_a = B\}$
for LEO. -/
def producerFeasible [Fintype A] (B : ℝ) : Set (A → ℝ) :=
  {z | (∀ a, 0 ≤ z a) ∧ ∑ a : A, z a = B}

lemma producerFeasible_def [Fintype A] (B : ℝ) :
    producerFeasible (A := A) B = {z | (∀ a, 0 ≤ z a) ∧ ∑ a : A, z a = B} :=
  rfl

@[simp, grind =]
lemma mem_producerFeasible_iff [Fintype A] {B : ℝ} {z : A → ℝ} :
    z ∈ producerFeasible B ↔ (∀ a, 0 ≤ z a) ∧ ∑ a : A, z a = B :=
  Iff.rfl

/-- Total producer revenue $\sum_{a \in A} (\sum_{v \in V} p_{v,a}) z_a$. -/
def producerRevenue [Fintype V] [Fintype A] (p : V → WithBot A → ℝ) (z : A → ℝ) : ℝ :=
  ∑ a : A, (∑ v : V, p v (a : WithBot A)) * z a

lemma producerRevenue_def [Fintype V] [Fintype A] (p : V → WithBot A → ℝ) (z : A → ℝ) :
    producerRevenue p z = ∑ a : A, (∑ v : V, p v (a : WithBot A)) * z a :=
  rfl

/-- Set of revenue-maximizing allocations $\mathcal{P}(B, \mathbf{p})$ for LEO. -/
def producerOptimal [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) : Set (A → ℝ) :=
  {y ∈ producerFeasible B | ∀ z ∈ producerFeasible B, producerRevenue p z ≤ producerRevenue p y}

lemma producerOptimal_def [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) :
    producerOptimal B p =
      {y ∈ producerFeasible B |
        ∀ z ∈ producerFeasible B, producerRevenue p z ≤ producerRevenue p y} :=
  rfl

@[simp, grind =]
lemma mem_producerOptimal_iff [Fintype V] [Fintype A] {B : ℝ} {p : V → WithBot A → ℝ}
    {y : A → ℝ} :
    y ∈ producerOptimal B p ↔
      y ∈ producerFeasible B ∧
        ∀ z ∈ producerFeasible B, producerRevenue p z ≤ producerRevenue p y :=
  Iff.rfl

/-- Producer feasible region $\Gamma^S(B) = \{z \in [0, 1]^A \mid \sum_{a \in A} z_a = B\}$
for scaled LEO ($s$-SLEO). -/
def scaledProducerFeasible [Fintype A] (B : ℝ) : Set (A → ℝ) :=
  {z | (∀ a, 0 ≤ z a ∧ z a ≤ 1) ∧ ∑ a : A, z a = B}

lemma scaledProducerFeasible_def [Fintype A] (B : ℝ) :
    scaledProducerFeasible (A := A) B = {z | (∀ a, 0 ≤ z a ∧ z a ≤ 1) ∧ ∑ a : A, z a = B} :=
  rfl

@[simp, grind =]
lemma mem_scaledProducerFeasible_iff [Fintype A] {B : ℝ} {z : A → ℝ} :
    z ∈ scaledProducerFeasible B ↔ (∀ a, 0 ≤ z a ∧ z a ≤ 1) ∧ ∑ a : A, z a = B :=
  Iff.rfl

/-- Set of revenue-maximizing allocations $\mathcal{P}^S(B, \mathbf{p})$ for $s$-SLEO. -/
def scaledProducerOptimal [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) :
    Set (A → ℝ) :=
  {y ∈ scaledProducerFeasible B |
    ∀ z ∈ scaledProducerFeasible B, producerRevenue p z ≤ producerRevenue p y}

lemma scaledProducerOptimal_def [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) :
    scaledProducerOptimal B p =
      {y ∈ scaledProducerFeasible B |
        ∀ z ∈ scaledProducerFeasible B, producerRevenue p z ≤ producerRevenue p y} :=
  rfl

@[simp, grind =]
lemma mem_scaledProducerOptimal_iff [Fintype V] [Fintype A] {B : ℝ} {p : V → WithBot A → ℝ}
    {y : A → ℝ} :
    y ∈ scaledProducerOptimal B p ↔
      y ∈ scaledProducerFeasible B ∧
        ∀ z ∈ scaledProducerFeasible B, producerRevenue p z ≤ producerRevenue p y :=
  Iff.rfl

/-- A triple $(\mathbf{x}, \mathbf{y}, \mathbf{p})$ is a Lindahl equilibrium with ordinal
preferences (LEO) for income distribution $\mu$ and budget $B > 0$ (`def:LEO`). -/
def IsLEO [Fintype V] [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ) (B : ℝ)
    (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ) : Prop :=
  (∀ v a, p v a ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v, p v ⊥ = 0) ∧
  (∀ v a, x v a ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ a, y a ∈ Set.Icc (0 : ℝ) B) ∧
  (∀ v a, x v a = randomDemandProb pref μ v (p v) a) ∧
  (∀ v (a : A), x v (a : WithBot A) ≤ y a ∧ (x v (a : WithBot A) < y a → p v (a : WithBot A) = 0)) ∧
  y ∈ producerOptimal B p

lemma isLEO_def [Fintype V] [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ) (B : ℝ)
    (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ) :
    IsLEO pref μ B x y p =
      ((∀ v a, p v a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v, p v ⊥ = 0) ∧
      (∀ v a, x v a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a, y a ∈ Set.Icc (0 : ℝ) B) ∧
      (∀ v a, x v a = randomDemandProb pref μ v (p v) a) ∧
      (∀ v (a : A),
        x v (a : WithBot A) ≤ y a ∧ (x v (a : WithBot A) < y a → p v (a : WithBot A) = 0)) ∧
      y ∈ producerOptimal B p) :=
  rfl

/-- A triple $(\mathbf{x}, \mathbf{y}, \mathbf{p})$ is an $s$-scaled Lindahl equilibrium with
ordinal preferences ($s$-SLEO) for income distribution $\mu$, budget $B > 0$, and scale $s > 0$
(`def:sSLEO`). -/
def IsScaledLEO [Fintype V] [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ) (B s : ℝ)
    (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ) : Prop :=
  (∀ v a, p v a ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v, p v ⊥ = 0) ∧
  (∀ v a, x v a ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ a, y a ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ v a, x v a = randomDemandProb pref μ v (p v) a) ∧
  (∀ v (a : A),
    s * x v (a : WithBot A) ≤ y a ∧ (s * x v (a : WithBot A) < y a → p v (a : WithBot A) = 0)) ∧
  y ∈ scaledProducerOptimal B p

lemma isScaledLEO_def [Fintype V] [Fintype A] (pref : V → LinearOrder A) (μ : Measure ℝ)
    (B s : ℝ) (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ) :
    IsScaledLEO pref μ B s x y p =
      ((∀ v a, p v a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v, p v ⊥ = 0) ∧
      (∀ v a, x v a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a, y a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v a, x v a = randomDemandProb pref μ v (p v) a) ∧
      (∀ v (a : A),
        s * x v (a : WithBot A) ≤ y a ∧
          (s * x v (a : WithBot A) < y a → p v (a : WithBot A) = 0)) ∧
      y ∈ scaledProducerOptimal B p) :=
  rfl

end LindahlEquilibrium

/-! ### Boundary candidates, covering notions, and Chernoff factor `omega` -/

section CoveringAndOmega

variable {V A : Type*}

/-- The boundary candidate
$a_v = \max_{\succ_v}\{a \in A \cup \{\emptyset\} \mid p_{v,a} \le 1 - \varepsilon\}$
(`def:boundary`, `def:boundary-sleo`). -/
noncomputable def boundaryCandidate [Fintype A] (pref : V → LinearOrder A) (v : V)
    (pv : WithBot A → ℝ) (ε : ℝ) : WithBot A :=
  voterDemand pref v pv (1 - ε)

lemma boundaryCandidate_def [Fintype A] (pref : V → LinearOrder A) (v : V)
    (pv : WithBot A → ℝ) (ε : ℝ) :
    boundaryCandidate pref v pv ε = voterDemand pref v pv (1 - ε) :=
  rfl

lemma boundaryCandidate_price_le [Fintype A] {pref : V → LinearOrder A} {v : V}
    {pv : WithBot A → ℝ} {ε : ℝ} (hbot : pv ⊥ = 0) (hε : ε ≤ 1) :
    pv (boundaryCandidate pref v pv ε) ≤ 1 - ε :=
  voterDemand_affordable (by linarith)

lemma high_price_of_prefersExt_boundary [Fintype A] {pref : V → LinearOrder A} {v : V}
    {pv : WithBot A → ℝ} {ε : ℝ} {x : WithBot A} (hbot : pv ⊥ = 0) (hε : ε ≤ 1)
    (h : prefersExt pref v x (boundaryCandidate pref v pv ε)) :
    1 - ε < pv x :=
  ((voterDemand_eq_iff (by linarith)).mp rfl).2 x h

/-- Voter `v` is covered by committee `C` if there exists $c \in C$ with $c \succeq_v a_v$
(`condorcet.tex:127`). -/
def IsCovered [Fintype A] (pref : V → LinearOrder A) (p : V → WithBot A → ℝ) (ε : ℝ)
    (C : Finset A) (v : V) : Prop :=
  ∃ c ∈ C, prefersExtLe pref v (c : WithBot A) (boundaryCandidate pref v (p v) ε)

lemma isCovered_def [Fintype A] (pref : V → LinearOrder A) (p : V → WithBot A → ℝ) (ε : ℝ)
    (C : Finset A) (v : V) :
    IsCovered pref p ε C v =
      ∃ c ∈ C, prefersExtLe pref v (c : WithBot A) (boundaryCandidate pref v (p v) ε) :=
  rfl

@[simp, grind =]
lemma isCovered_iff [Fintype A] {pref : V → LinearOrder A} {p : V → WithBot A → ℝ} {ε : ℝ}
    {C : Finset A} {v : V} :
    IsCovered pref p ε C v ↔
      ∃ c ∈ C, prefersExtLe pref v (c : WithBot A) (boundaryCandidate pref v (p v) ε) :=
  Iff.rfl

/-- Voter `v` is $t$-covered by committee `C` (repaired weak form of `def:t-cover`, matching
Section 3's covering definition) if at least $t$ members $c \in C$ satisfy $c \succeq_v a_v$. -/
def IsTCovered [Fintype A] (pref : V → LinearOrder A) (p : V → WithBot A → ℝ) (ε : ℝ)
    (t : ℕ) (C : Finset A) (v : V) : Prop :=
  t ≤ Set.ncard {c : A | c ∈ C ∧ prefersExtLe pref v (c : WithBot A)
    (boundaryCandidate pref v (p v) ε)}

lemma isTCovered_def [Fintype A] (pref : V → LinearOrder A) (p : V → WithBot A → ℝ) (ε : ℝ)
    (t : ℕ) (C : Finset A) (v : V) :
    IsTCovered pref p ε t C v =
      (t ≤ Set.ncard {c : A | c ∈ C ∧ prefersExtLe pref v (c : WithBot A)
        (boundaryCandidate pref v (p v) ε)}) :=
  rfl

@[simp, grind =]
lemma isTCovered_iff [Fintype A] {pref : V → LinearOrder A} {p : V → WithBot A → ℝ} {ε : ℝ}
    {t : ℕ} {C : Finset A} {v : V} :
    IsTCovered pref p ε t C v ↔
      t ≤ Set.ncard {c : A | c ∈ C ∧ prefersExtLe pref v (c : WithBot A)
        (boundaryCandidate pref v (p v) ε)} :=
  Iff.rfl

/-- Literal strict $t$-covering condition from `def:t-cover` (`generalized.tex:212`): at least $t$
members $c \in C$ satisfy $c \succ_v a_v$. Retained to exhibit the counterexample to literal
`claim:deviating_people` in `Errata.lean`. -/
def IsStrictTCovered [Fintype A] (pref : V → LinearOrder A) (p : V → WithBot A → ℝ) (ε : ℝ)
    (t : ℕ) (C : Finset A) (v : V) : Prop :=
  t ≤ Set.ncard {c : A | c ∈ C ∧ prefersExt pref v (c : WithBot A)
    (boundaryCandidate pref v (p v) ε)}

lemma isStrictTCovered_def [Fintype A] (pref : V → LinearOrder A) (p : V → WithBot A → ℝ) (ε : ℝ)
    (t : ℕ) (C : Finset A) (v : V) :
    IsStrictTCovered pref p ε t C v =
      (t ≤ Set.ncard {c : A | c ∈ C ∧ prefersExt pref v (c : WithBot A)
        (boundaryCandidate pref v (p v) ε)}) :=
  rfl

/-- The Chernoff tail decay function
$$\omega(\gamma, t) =
\left(\frac{e^{-(\gamma t - t + 1)/(\gamma t)}}{
  \bigl((t - 1)/(\gamma t)\bigr)^{(t - 1)/(\gamma t)}}\right)^{\gamma t}$$
from `claim:rounding-probability` (`generalized.tex:165`). -/
noncomputable def omega (γ : ℝ) (t : ℕ) : ℝ :=
  (Real.exp (-((γ * (t : ℝ) - (t : ℝ) + 1) / (γ * (t : ℝ)))) /
    (((t : ℝ) - 1) / (γ * (t : ℝ))) ^ (((t : ℝ) - 1) / (γ * (t : ℝ)))) ^ (γ * (t : ℝ))

lemma omega_def (γ : ℝ) (t : ℕ) :
    omega γ t =
      (Real.exp (-((γ * (t : ℝ) - (t : ℝ) + 1) / (γ * (t : ℝ)))) /
        (((t : ℝ) - 1) / (γ * (t : ℝ))) ^ (((t : ℝ) - 1) / (γ * (t : ℝ)))) ^ (γ * (t : ℝ)) :=
  rfl

/-- Simplified closed form of $\omega(\gamma, t)$ for $\gamma \ge 1$ and $t \ge 2$:
$\omega(\gamma, t) = e^{-(\gamma t - t + 1)} \left(\frac{\gamma t}{t - 1}\right)^{t - 1}$. -/
theorem omega_eq {γ : ℝ} {t : ℕ} (hγ : 1 ≤ γ) (ht : 2 ≤ t) :
    omega γ t =
      Real.exp (-(γ * (t : ℝ) - (t : ℝ) + 1)) * ((γ * (t : ℝ)) / ((t : ℝ) - 1)) ^ (t - 1) := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hgt_pos : 0 < γ * (t : ℝ) := by positivity
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith
  have hq_pos : 0 < ((t : ℝ) - 1) / (γ * (t : ℝ)) := div_pos ht1_pos hgt_pos
  have hden_pos : 0 < (((t : ℝ) - 1) / (γ * (t : ℝ))) ^ (((t : ℝ) - 1) / (γ * (t : ℝ))) :=
    Real.rpow_pos_of_pos hq_pos _
  rw [omega_def, Real.div_rpow (Real.exp_nonneg _) (le_of_lt hden_pos),
    ← Real.exp_mul, ← Real.rpow_mul (le_of_lt hq_pos)]
  have hmul1 : -((γ * (t : ℝ) - (t : ℝ) + 1) / (γ * (t : ℝ))) * (γ * (t : ℝ)) =
      -(γ * (t : ℝ) - (t : ℝ) + 1) := by
    field_simp [hgt_pos.ne']
  have hmul2 : ((t : ℝ) - 1) / (γ * (t : ℝ)) * (γ * (t : ℝ)) = ((t - 1 : ℕ) : ℝ) := by
    rw [div_mul_cancel₀ _ hgt_pos.ne', Nat.cast_sub (by omega), Nat.cast_one]
  rw [hmul1, hmul2, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, inv_div]

/-- Product-power form of $\omega(\gamma, t)$:
$\omega(\gamma, t) = (u e^{1 - u})^{t - 1}$ with $u = \frac{\gamma t}{t - 1}$. -/
theorem omega_eq_pow {γ : ℝ} {t : ℕ} (hγ : 1 ≤ γ) (ht : 2 ≤ t) :
    omega γ t =
      (((γ * (t : ℝ)) / ((t : ℝ) - 1)) * Real.exp (1 - (γ * (t : ℝ)) / ((t : ℝ) - 1))) ^
        (t - 1) := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith
  rw [omega_eq hγ ht, mul_pow, ← Real.exp_nat_mul, mul_comm]
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  congr 1
  field_simp [ht1_pos.ne']
  ring

theorem omega_pos {γ : ℝ} {t : ℕ} (hγ : 1 ≤ γ) (ht : 2 ≤ t) :
    0 < omega γ t := by
  rw [omega_eq hγ ht]
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith
  positivity

theorem omega_lt_one {γ : ℝ} {t : ℕ} (hγ : 1 ≤ γ) (ht : 2 ≤ t) :
    omega γ t < 1 := by
  rw [omega_eq_pow hγ ht]
  set u : ℝ := (γ * (t : ℝ)) / ((t : ℝ) - 1)
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have ht1_pos : 0 < (t : ℝ) - 1 := by linarith
  have hu_gt : 1 < u := by
    rw [one_lt_div ht1_pos]
    nlinarith
  have hbase_lt : u * Real.exp (1 - u) < 1 := by
    have h1 : 1 - u < 0 := by linarith
    have hexp : u < Real.exp (u - 1) := by
      have := Real.add_one_lt_exp (show u - 1 ≠ 0 by linarith)
      linarith
    have hmul : u * Real.exp (1 - u) < Real.exp (u - 1) * Real.exp (1 - u) :=
      mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
    rwa [← Real.exp_add, show (u - 1) + (1 - u) = 0 by ring, Real.exp_zero] at hmul
  have hbase_nn : 0 ≤ u * Real.exp (1 - u) := by positivity
  exact pow_lt_one₀ hbase_nn hbase_lt (by omega)

end CoveringAndOmega

end Papers.arxiv_2506_22133
