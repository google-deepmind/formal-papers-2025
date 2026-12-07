module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19923.Contraction
public import Papers.arxiv_2502_19923.RationalFixedPoint

/-!
# Arbitrary-Dimension Sign Abstraction and Decidability for Comparable Targets

Formalization of Sections 3.1 and 3.2 of Varonka and
Watanabe (`arXiv:2502.19923v3`), together with effective decidability when $t \neq \mu\Phi$:
1. Three-valued sign-transition operators `signStepBelowMax` (`eq:phi-below`) and
   `signStepAboveMin` (`eq:psi-above`) for monotone trajectories approaching $\mu\Phi$ from below
   ($s \leq \mu\Phi_{\max}$) or above ($\mu\Phi_{\min} \leq s$), well-definedness of sign
   abstractions (`Lemma \ref{phi-below}`, `Lemma \ref{psi-above}`), finite $3^d$ pigeonhole orbit
   bounds, and computable decision procedures (`Proposition \ref{below-decid}`).
2. Tight-action neighborhood radius $\delta = 1/(2D)$ around $t = \mu\Phi$
   (`Lemma \ref{nbhd-tight}`), effectively computable eventual tightness bound $N$
   (`Corollary \ref{event-tight}`), tight-action sign-transition operators `signStepAboveMax`
   (`eq:phi-above`) and `signStepBelowMin` (`eq:psi-below`), well-definedness in $U_\delta(t)$
   (`Lemma \ref{abstr-with-tight}`), and computable decision procedures for all comparable
   instances (`Proposition \ref{above-decid}`, `Theorem \ref{compar-decid}`) as well as all
   non-fixed-point targets (`Proposition \ref{t-not-fp}`).

## Main declarations

- `Papers.arxiv_2502_19923.signStepBelowMax`, `Papers.arxiv_2502_19923.signStepAboveMin`,
  `Papers.arxiv_2502_19923.signAbstraction_maxBellmanOp_eq_of_le`,
  `Papers.arxiv_2502_19923.signAbstraction_minBellmanOp_eq_of_ge`: sign abstraction evolution
  for `s ≤ μΦ_max` and `μΦ_min ≤ s` (`Lemma \ref{phi-below}`, `Lemma \ref{psi-above}`).
- `Papers.arxiv_2502_19923.exists_iterate_eq_iff_le_card_sign`,
  `Papers.arxiv_2502_19923.decidableIsBORYes_max_of_le`,
  `Papers.arxiv_2502_19923.decidableIsBORYes_min_of_ge`: finite $3^d$ sign-orbit bound and
  computable decision procedures (`Proposition \ref{below-decid}`).
- `Papers.arxiv_2502_19923.exists_delta_tight_actions`,
  `Papers.arxiv_2502_19923.exists_bound_eventually_tight`: tight-action ball $U_\delta(t)$ and
  effective eventual tightness (`Lemma \ref{nbhd-tight}`, `Corollary \ref{event-tight}`).
- `Papers.arxiv_2502_19923.signStepAboveMax`, `Papers.arxiv_2502_19923.signStepBelowMin`,
  `Papers.arxiv_2502_19923.signAbstraction_bellmanOp_eq_in_nbhd`: sign abstraction evolution in
  $U_\delta(t)$ (`Lemma \ref{abstr-with-tight}`).
- `Papers.arxiv_2502_19923.decidableIsBORYes_of_comparable`,
  `Papers.arxiv_2502_19923.decidableIsBORYes_of_ne_fixedPoint`,
  `Papers.arxiv_2502_19923.decidableIsBORYes_of_ne_or_comparable`: computable decision
  procedures for comparable BOR instances (`Proposition \ref{above-decid}`,
  `Theorem \ref{compar-decid}`) and non-fixed-point targets (`Proposition \ref{t-not-fp}`).

## Source correspondence

Corresponds to `main.tex`, Sections 3.1 and 3.2 (lines 338–668):
- `main.tex:365-390` (`Lemma \ref{phi-below}`, `eq:phi-below`): `signStepBelowMax`,
  `signAbstraction_maxBellmanOp_eq_signStepBelowMax`, `signAbstraction_maxBellmanOp_eq_of_le`.
- `main.tex:391-410` (`Lemma \ref{psi-above}`, `eq:psi-above`): `signStepAboveMin`,
  `signAbstraction_minBellmanOp_eq_signStepAboveMin`, `signAbstraction_minBellmanOp_eq_of_ge`.
- `main.tex:412-427` (`Proposition \ref{below-decid}`): `exists_iterate_eq_iff_le_card_sign`,
  `decidableIsBORYes_max_of_le`, `decidableIsBORYes_min_of_ge`.
- `main.tex:541-590` (`Lemma \ref{nbhd-tight}`): `exists_delta_tight_actions`.
- `main.tex:594-598` (`Corollary \ref{event-tight}`): `exists_bound_eventually_tight`.
- `main.tex:608-649` (`Lemma \ref{abstr-with-tight}`, `eq:phi-above`, `eq:psi-below`):
  `signStepAboveMax`, `signStepBelowMin`, `signAbstraction_bellmanOp_eq_in_nbhd`.
- `main.tex:650-668` (`Proposition \ref{above-decid}`, `Theorem \ref{compar-decid}`):
  `decidableIsBORYes_of_comparable`, `decidableIsBORYes_of_ne_fixedPoint`,
  `decidableIsBORYes_of_ne_or_comparable`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2502_19923

section ArbitraryDim

variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

/-! ### Iterate Casting and Order Invariance -/

/-- `((bellmanOp M kind)^[n])` commutes with `toRealVec`. -/
@[simp, grind =]
lemma iterate_bellmanOp_toRealVec (M : ReachMDP S Act) (kind : BellmanKind) (n : ℕ)
    (x : M.NonSink → ℚ) :
    ((bellmanOp M kind)^[n]) (toRealVec x) = toRealVec (((bellmanOpRat M kind)^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, bellmanOp_toRealVec]

/-- `toRealVec` is injective. -/
lemma toRealVec_inj {ι : Type*} {x y : ι → ℚ} (h : toRealVec x = toRealVec y) : x = y := by
  funext i
  have hi := congrFun h i
  simp only [toRealVec_apply, Rat.cast_inj] at hi
  exact hi

/-- If `x ≤ t` and `t` is a fixed point of `bellmanOp M kind`, then `Φ^[n] x ≤ t` for all `n`. -/
lemma iterate_bellmanOp_le_of_le (M : ReachMDP S Act) (kind : BellmanKind)
    {t x : M.NonSink → ℝ} (hfp : bellmanOp M kind t = t) (hx : x ≤ t) (n : ℕ) :
    ((bellmanOp M kind)^[n]) x ≤ t := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      bellmanOp M kind (((bellmanOp M kind)^[n]) x) ≤ bellmanOp M kind t :=
        bellmanOp_mono M kind ih
      _ = t := hfp

/-- If `t ≤ x` and `t` is a fixed point of `bellmanOp M kind`, then `t ≤ Φ^[n] x` for all `n`. -/
lemma le_iterate_bellmanOp_of_le (M : ReachMDP S Act) (kind : BellmanKind)
    {t x : M.NonSink → ℝ} (hfp : bellmanOp M kind t = t) (hx : t ≤ x) (n : ℕ) :
    t ≤ ((bellmanOp M kind)^[n]) x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      t = bellmanOp M kind t := hfp.symm
      _ ≤ bellmanOp M kind (((bellmanOp M kind)^[n]) x) := bellmanOp_mono M kind ih

/-! ### Private `Sign3` Lattice Fold Helpers -/

private lemma sign3_neg_le (c : Sign3) : .neg ≤ c := by
  cases c <;> simp [Sign3.le_iff_toInt_le]

private lemma sign3_le_pos (c : Sign3) : c ≤ .pos := by
  cases c <;> simp [Sign3.le_iff_toInt_le]

private lemma fold_max_neg_le_zero {α : Type*} (s : Finset α) (g : α → Sign3)
    (hg : ∀ a ∈ s, g a ≤ .zero) :
    s.fold max .neg g ≤ .zero := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.fold_empty]
    exact sign3_neg_le .zero
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma fold_max_neg_eq_zero_iff {α : Type*} (s : Finset α) (g : α → Sign3)
    (hg : ∀ a ∈ s, g a ≤ .zero) :
    s.fold max .neg g = .zero ↔ ∃ a ∈ s, g a = .zero := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have hga : g a ≤ .zero := hg a (Finset.mem_insert_self a s)
    have hrest : s.fold max .neg g ≤ .zero :=
      fold_max_neg_le_zero s g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hmax :
        max (g a) (s.fold max .neg g) = .zero ↔ g a = .zero ∨ s.fold max .neg g = .zero := by
      cases h1 : g a <;> cases h2 : s.fold max .neg g <;> simp_all [Sign3.le_iff_toInt_le]
    rw [hmax, ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
    simp

private lemma zero_le_fold_min_pos {α : Type*} (s : Finset α) (g : α → Sign3)
    (hg : ∀ a ∈ s, .zero ≤ g a) :
    .zero ≤ s.fold min .pos g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.fold_empty]
    exact sign3_le_pos .zero
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_min (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma fold_min_pos_eq_zero_iff {α : Type*} (s : Finset α) (g : α → Sign3)
    (hg : ∀ a ∈ s, .zero ≤ g a) :
    s.fold min .pos g = .zero ↔ ∃ a ∈ s, g a = .zero := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have hga : .zero ≤ g a := hg a (Finset.mem_insert_self a s)
    have hrest : .zero ≤ s.fold min .pos g :=
      zero_le_fold_min_pos s g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hmin :
        min (g a) (s.fold min .pos g) = .zero ↔ g a = .zero ∨ s.fold min .pos g = .zero := by
      cases h1 : g a <;> cases h2 : s.fold min .pos g <;> simp_all [Sign3.le_iff_toInt_le]
    rw [hmin, ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
    simp

private lemma zero_le_fold_max_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → Sign3)
    (hg : ∀ a ∈ s, .zero ≤ g a) :
    .zero ≤ s.fold max .neg g := by
  classical
  obtain ⟨a, ha⟩ := hs
  have hle : g a ≤ s.fold max .neg g := by
    induction s using Finset.induction_on with
    | empty => simp at ha
    | @insert b s hb ih =>
      rw [Finset.fold_insert hb]
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih (fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)) has)
  exact (hg a ha).trans hle

private lemma fold_max_neg_eq_zero_iff_forall {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : α → Sign3) (hg : ∀ a ∈ s, .zero ≤ g a) :
    s.fold max .neg g = .zero ↔ ∀ a ∈ s, g a = .zero := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have hga : .zero ≤ g a := hg a (Finset.mem_insert_self a s)
    by_cases hs_ne : s.Nonempty
    · have hrest : .zero ≤ s.fold max .neg g :=
        zero_le_fold_max_neg s hs_ne g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      have hmax :
          max (g a) (s.fold max .neg g) = .zero ↔ g a = .zero ∧ s.fold max .neg g = .zero := by
        cases h1 : g a <;> cases h2 : s.fold max .neg g <;> simp_all [Sign3.le_iff_toInt_le]
      rw [hmax, ih hs_ne fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
      simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simp only [Finset.fold_empty]
      cases h1 : g a <;> simp_all [Sign3.le_iff_toInt_le]

private lemma fold_min_pos_le_zero {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → Sign3)
    (hg : ∀ a ∈ s, g a ≤ .zero) :
    s.fold min .pos g ≤ .zero := by
  classical
  obtain ⟨a, ha⟩ := hs
  have hle : s.fold min .pos g ≤ g a := by
    induction s using Finset.induction_on with
    | empty => simp at ha
    | @insert b s hb ih =>
      rw [Finset.fold_insert hb]
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact min_le_left _ _
      · exact min_le_of_right_le (ih (fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)) has)
  exact hle.trans (hg a ha)

private lemma fold_min_pos_eq_zero_iff_forall {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : α → Sign3) (hg : ∀ a ∈ s, g a ≤ .zero) :
    s.fold min .pos g = .zero ↔ ∀ a ∈ s, g a = .zero := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have hga : g a ≤ .zero := hg a (Finset.mem_insert_self a s)
    by_cases hs_ne : s.Nonempty
    · have hrest : s.fold min .pos g ≤ .zero :=
        fold_min_pos_le_zero s hs_ne g fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      have hmin :
          min (g a) (s.fold min .pos g) = .zero ↔ g a = .zero ∧ s.fold min .pos g = .zero := by
        cases h1 : g a <;> cases h2 : s.fold min .pos g <;> simp_all [Sign3.le_iff_toInt_le]
      rw [hmin, ih hs_ne fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]
      simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simp only [Finset.fold_empty]
      cases h1 : g a <;> simp_all [Sign3.le_iff_toInt_le]

private lemma actionVal_eq_of_le_iff_forall_nonSinkSucc (M : ReachMDP S Act) (s : M.NonSink)
    (a : Act s.1) {x t : M.NonSink → ℝ} (hx : x ≤ t) :
    actionVal M s a x = actionVal M s a t ↔ ∀ j ∈ M.nonSinkSucc s a, x j = t j := by
  have hdiff :
      actionVal M s a t - actionVal M s a x =
        ∑ j : M.NonSink, (M.prob s.1 a j.1 : ℝ) * (t j - x j) := by
    simp only [actionVal_def, mul_sub, Finset.sum_sub_distrib]
    ring
  have hnonneg : ∀ j ∈ (Finset.univ : Finset M.NonSink),
      0 ≤ (M.prob s.1 a j.1 : ℝ) * (t j - x j) := fun j _ ↦
    mul_nonneg (Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a j.1)) (sub_nonneg.mpr (hx j))
  rw [eq_comm, ← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h j hj ↦ ?_, fun h j _ ↦ ?_⟩
  · have hmul := h j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hmul with hp | hsub
    · exact absurd (Rat.cast_eq_zero.mp hp) ((M.mem_nonSinkSucc_iff s a j).mp hj)
    · exact (sub_eq_zero.mp hsub).symm
  · by_cases hp : M.prob s.1 a j.1 = 0
    · simp [hp]
    · have hj : j ∈ M.nonSinkSucc s a := (M.mem_nonSinkSucc_iff s a j).mpr hp
      simp [h j hj]

/-! ### Section 3.1: Sign Abstraction Below $\mu\Phi_{\max}$ and Above $\mu\Phi_{\min}$ -/

/-- Abstract sign-transition operator for `Φ_max` below the fixed point (`eq:phi-below`,
`main.tex:385-387`):
`ε'_s = max_{α ∈ Act_s tight} min_{j ∈ succ(α)} ε_j`. -/
def signStepBelowMax (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (eps : M.NonSink → Sign3) (s : M.NonSink) : Sign3 :=
  let tightActs := Finset.univ.filter fun a : Act s.1 ↦ IsTightActionRat M tRat s a
  tightActs.fold max .neg fun a ↦
    if h : (M.nonSinkSucc s a).Nonempty then
      (M.nonSinkSucc s a).inf' h eps
    else
      .zero

/-- Abstract sign-transition operator for `Φ_min` above the fixed point (`eq:psi-above`,
`main.tex:404-406`):
`ε'_s = min_{α ∈ Act_s tight} max_{j ∈ succ(α)} ε_j`. -/
def signStepAboveMin (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (eps : M.NonSink → Sign3) (s : M.NonSink) : Sign3 :=
  let tightActs := Finset.univ.filter fun a : Act s.1 ↦ IsTightActionRat M tRat s a
  tightActs.fold min .pos fun a ↦
    if h : (M.nonSinkSucc s a).Nonempty then
      (M.nonSinkSucc s a).sup' h eps
    else
      .zero

/-- Exact sign-transition identity (`eq:phi-below`) for `maxBellmanOp` on vectors `x ≤ t`. -/
theorem signAbstraction_maxBellmanOp_eq_signStepBelowMax (M : ReachMDP S Act)
    (tRat : M.NonSink → ℚ) (hfp : maxBellmanOp M (toRealVec tRat) = toRealVec tRat)
    {x : M.NonSink → ℝ} (hx : x ≤ toRealVec tRat) :
    signAbstraction (toRealVec tRat) (maxBellmanOp M x) =
      signStepBelowMax M tRat (signAbstraction (toRealVec tRat) x) := by
  ext s
  set t := toRealVec tRat
  set eps := signAbstraction t x
  have hmax_le : maxBellmanOp M x ≤ t := by
    calc
      maxBellmanOp M x ≤ maxBellmanOp M t := by
        rw [← bellmanOp_max, ← bellmanOp_max]
        exact bellmanOp_mono M .max hx
      _ = t := hfp
  have hinner_le : ∀ a : Act s.1,
      (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) ≤
        .zero := by
    intro a
    split_ifs with hne
    · obtain ⟨j, hj⟩ := hne
      refine (Finset.inf'_le eps hj).trans ?_
      have hne_pos : eps j ≠ .pos := signAbstraction_ne_pos_of_le hx j
      cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
    · exact le_rfl
  have hinner_zero : ∀ a : Act s.1,
      (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) =
        .zero ↔ ∀ j ∈ M.nonSinkSucc s a, x j = t j := by
    intro a
    by_cases hne : (M.nonSinkSucc s a).Nonempty
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) =
            (M.nonSinkSucc s a).inf' hne eps := by
        split_ifs
        rfl
      rw [hif]
      refine ⟨fun hinf j hj ↦ ?_, fun hall ↦ ?_⟩
      · have hge : .zero ≤ eps j := hinf ▸ Finset.inf'_le eps hj
        have hne_pos : eps j ≠ .pos := signAbstraction_ne_pos_of_le hx j
        have heq0 : eps j = .zero := by
          cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
        exact (signAbstraction_eq_zero_iff t x j).mp heq0
      · refine le_antisymm ?_ (Finset.le_inf' hne _ fun j hj ↦ ?_)
        · have hle0 := hinner_le a
          rwa [hif] at hle0
        · have heq0 : eps j = .zero := (signAbstraction_eq_zero_iff t x j).mpr (hall j hj)
          rw [heq0]
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) =
            .zero := by
        split_ifs
        rfl
      rw [hif]
      simp only [true_iff]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hzero_iff :
      signAbstraction t (maxBellmanOp M x) s = .zero ↔
        signStepBelowMax M tRat eps s = .zero := by
    rw [signAbstraction_eq_zero_iff]
    unfold signStepBelowMax
    dsimp only
    rw [fold_max_neg_eq_zero_iff _ _ fun a _ ↦ hinner_le a]
    refine ⟨fun hmax_eq ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M .max x s
      rw [bellmanOp_max, hmax_eq] at ha
      have ha_le_t : actionVal M s a t ≤ t s := by
        rw [← congrFun hfp s, maxBellmanOp_apply]
        exact Finset.le_sup' (fun b ↦ actionVal M s b t) (Finset.mem_univ a)
      have hact_eq : actionVal M s a x = actionVal M s a t :=
        le_antisymm (actionVal_mono M s a hx) (ha ▸ ha_le_t)
      have htight_real : IsTightAction M (toRealVec tRat) s a :=
        (isTightAction_iff M (toRealVec tRat) s a).mpr (ha.symm.trans hact_eq).symm
      have htight : IsTightActionRat M tRat s a :=
        (isTightAction_toRealVec_iff M tRat s a).mp htight_real
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, htight⟩, ?_⟩
      exact (hinner_zero a).mpr ((actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx).mp hact_eq)
    · rintro ⟨a, ha_mem, ha_inner⟩
      have htight_rat : IsTightActionRat M tRat s a := (Finset.mem_filter.mp ha_mem).2
      have htight : actionVal M s a t = t s :=
        (isTightAction_iff M (toRealVec tRat) s a).mp
          ((isTightAction_toRealVec_iff M tRat s a).mpr htight_rat)
      have hact_eq : actionVal M s a x = actionVal M s a t :=
        (actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx).mpr ((hinner_zero a).mp ha_inner)
      refine le_antisymm (hmax_le s) ?_
      rw [← htight, ← hact_eq, maxBellmanOp_apply]
      exact Finset.le_sup' (fun b ↦ actionVal M s b x) (Finset.mem_univ a)
  have h1 : signAbstraction t (maxBellmanOp M x) s ≠ .pos :=
    signAbstraction_ne_pos_of_le hmax_le s
  have h2 : signStepBelowMax M tRat eps s ≤ .zero :=
    fold_max_neg_le_zero _ _ fun a _ ↦ hinner_le a
  cases h_lhs : signAbstraction t (maxBellmanOp M x) s <;>
    cases h_rhs : signStepBelowMax M tRat eps s <;>
    simp_all [Sign3.le_iff_toInt_le]

/-- `Lemma \ref{phi-below}` (`main.tex:365-369`): for `x ≤ t` and `y ≤ t` with
`t = toRealVec tRat = μΦ_max`, `f(x) = f(y)` implies `f(Φ_max(x)) = f(Φ_max(y))`. -/
theorem signAbstraction_maxBellmanOp_eq_of_le (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (hfp : maxBellmanOp M (toRealVec tRat) = toRealVec tRat)
    {x y : M.NonSink → ℝ} (hx : x ≤ toRealVec tRat) (hy : y ≤ toRealVec tRat)
    (hsign : signAbstraction (toRealVec tRat) x = signAbstraction (toRealVec tRat) y) :
    signAbstraction (toRealVec tRat) (maxBellmanOp M x) =
      signAbstraction (toRealVec tRat) (maxBellmanOp M y) := by
  rw [signAbstraction_maxBellmanOp_eq_signStepBelowMax M tRat hfp hx,
    signAbstraction_maxBellmanOp_eq_signStepBelowMax M tRat hfp hy, hsign]

/-- Exact sign-transition identity (`eq:psi-above`) for `minBellmanOp` on vectors `t ≤ x`. -/
theorem signAbstraction_minBellmanOp_eq_signStepAboveMin (M : ReachMDP S Act)
    (tRat : M.NonSink → ℚ) (hfp : minBellmanOp M (toRealVec tRat) = toRealVec tRat)
    {x : M.NonSink → ℝ} (hx : toRealVec tRat ≤ x) :
    signAbstraction (toRealVec tRat) (minBellmanOp M x) =
      signStepAboveMin M tRat (signAbstraction (toRealVec tRat) x) := by
  ext s
  set t := toRealVec tRat
  set eps := signAbstraction t x
  have hmin_ge : t ≤ minBellmanOp M x := by
    calc
      t = minBellmanOp M t := hfp.symm
      _ ≤ minBellmanOp M x := by
        rw [← bellmanOp_min, ← bellmanOp_min]
        exact bellmanOp_mono M .min hx
  have hinner_ge : ∀ a : Act s.1,
      .zero ≤
        if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero := by
    intro a
    split_ifs with hne
    · obtain ⟨j, hj⟩ := hne
      refine le_trans ?_ (Finset.le_sup' eps hj)
      have hne_neg : eps j ≠ .neg := signAbstraction_ne_neg_of_ge hx j
      cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
    · exact le_rfl
  have hinner_zero : ∀ a : Act s.1,
      (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero) =
        .zero ↔ ∀ j ∈ M.nonSinkSucc s a, x j = t j := by
    intro a
    by_cases hne : (M.nonSinkSucc s a).Nonempty
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero) =
            (M.nonSinkSucc s a).sup' hne eps := by
        split_ifs
        rfl
      rw [hif]
      refine ⟨fun hsup j hj ↦ ?_, fun hall ↦ ?_⟩
      · have hle : eps j ≤ .zero := hsup ▸ Finset.le_sup' eps hj
        have hne_neg : eps j ≠ .neg := signAbstraction_ne_neg_of_ge hx j
        have heq0 : eps j = .zero := by
          cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
        exact (signAbstraction_eq_zero_iff t x j).mp heq0
      · refine le_antisymm (Finset.sup'_le hne _ fun j hj ↦ ?_) ?_
        · have heq0 : eps j = .zero := (signAbstraction_eq_zero_iff t x j).mpr (hall j hj)
          rw [heq0]
        · have hge0 := hinner_ge a
          rwa [hif] at hge0
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero) =
            .zero := by
        split_ifs
        rfl
      rw [hif]
      simp only [true_iff]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hzero_iff :
      signAbstraction t (minBellmanOp M x) s = .zero ↔
        signStepAboveMin M tRat eps s = .zero := by
    rw [signAbstraction_eq_zero_iff]
    unfold signStepAboveMin
    dsimp only
    rw [fold_min_pos_eq_zero_iff _ _ fun a _ ↦ hinner_ge a]
    refine ⟨fun hmin_eq ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M .min x s
      rw [bellmanOp_min, hmin_eq] at ha
      have ht_le_a : t s ≤ actionVal M s a t := by
        rw [← congrFun hfp s, minBellmanOp_apply]
        exact Finset.inf'_le (fun b ↦ actionVal M s b t) (Finset.mem_univ a)
      have hact_eq : actionVal M s a t = actionVal M s a x :=
        le_antisymm (actionVal_mono M s a hx) (ha.symm ▸ ht_le_a)
      have htight_real : IsTightAction M (toRealVec tRat) s a :=
        (isTightAction_iff M (toRealVec tRat) s a).mpr (ha.symm.trans hact_eq.symm).symm
      have htight : IsTightActionRat M tRat s a :=
        (isTightAction_toRealVec_iff M tRat s a).mp htight_real
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, htight⟩, ?_⟩
      exact (hinner_zero a).mpr fun j hj ↦
        ((actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx).mp hact_eq j hj).symm
    · rintro ⟨a, ha_mem, ha_inner⟩
      have htight_rat : IsTightActionRat M tRat s a := (Finset.mem_filter.mp ha_mem).2
      have htight : actionVal M s a t = t s :=
        (isTightAction_iff M (toRealVec tRat) s a).mp
          ((isTightAction_toRealVec_iff M tRat s a).mpr htight_rat)
      have hact_eq : actionVal M s a t = actionVal M s a x :=
        (actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx).mpr fun j hj ↦
          ((hinner_zero a).mp ha_inner j hj).symm
      refine le_antisymm ?_ (hmin_ge s)
      rw [← htight, hact_eq, minBellmanOp_apply]
      exact Finset.inf'_le (fun b ↦ actionVal M s b x) (Finset.mem_univ a)
  have h1 : signAbstraction t (minBellmanOp M x) s ≠ .neg :=
    signAbstraction_ne_neg_of_ge hmin_ge s
  have h2 : .zero ≤ signStepAboveMin M tRat eps s :=
    zero_le_fold_min_pos _ _ fun a _ ↦ hinner_ge a
  cases h_lhs : signAbstraction t (minBellmanOp M x) s <;>
    cases h_rhs : signStepAboveMin M tRat eps s <;>
    simp_all [Sign3.le_iff_toInt_le]

/-- `Lemma \ref{psi-above}` (`main.tex:391-395`): for `t ≤ x` and `t ≤ y` with
`t = toRealVec tRat = μΦ_min`, `f(x) = f(y)` implies `f(Φ_min(x)) = f(Φ_min(y))`. -/
theorem signAbstraction_minBellmanOp_eq_of_ge (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (hfp : minBellmanOp M (toRealVec tRat) = toRealVec tRat)
    {x y : M.NonSink → ℝ} (hx : toRealVec tRat ≤ x) (hy : toRealVec tRat ≤ y)
    (hsign : signAbstraction (toRealVec tRat) x = signAbstraction (toRealVec tRat) y) :
    signAbstraction (toRealVec tRat) (minBellmanOp M x) =
      signAbstraction (toRealVec tRat) (minBellmanOp M y) := by
  rw [signAbstraction_minBellmanOp_eq_signStepAboveMin M tRat hfp hx,
    signAbstraction_minBellmanOp_eq_signStepAboveMin M tRat hfp hy, hsign]

/-! ### Finite Sign-Orbit Pigeonhole and Decidability (`Proposition \ref{below-decid}`) -/

private lemma exists_iterate_eq_iff_lt_card_of_fintype {α : Type*} [Fintype α]
    (step : α → α) (a₀ target : α) :
    (∃ n : ℕ, (step^[n]) a₀ = target) ↔ (∃ n < Fintype.card α, (step^[n]) a₀ = target) := by
  classical
  refine ⟨fun hex ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  let m : ℕ := Nat.find hex
  have hm_eq : (step^[m]) a₀ = target := Nat.find_spec hex
  refine ⟨m, ?_, hm_eq⟩
  by_contra hnot
  have hcard_le : Fintype.card α ≤ m := not_lt.mp hnot
  have hlt_card : Fintype.card α < Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) ↦ (step^[k.1]) a₀) hlt_card
  have h_strict : ∀ u v : Fin (m + 1), u.1 < v.1 →
      (step^[u.1]) a₀ = (step^[v.1]) a₀ → False := by
    intro u v huv huv_eq
    have hv_le : v.1 ≤ m := Nat.lt_succ_iff.mp v.2
    have hsplit : m - v.1 + v.1 = m := Nat.sub_add_cancel hv_le
    have hreach : (step^[m - v.1 + u.1]) a₀ = target := by
      rw [Function.iterate_add_apply, huv_eq, ← Function.iterate_add_apply, hsplit, hm_eq]
    have hlt_m : m - v.1 + u.1 < m := by omega
    exact Nat.find_min hex hlt_m hreach
  rcases lt_trichotomy i.1 j.1 with hlt | heq_idx | hgt
  · exact h_strict i j hlt heq
  · exact hij (Fin.ext heq_idx)
  · exact h_strict j i hgt heq.symm

/-- Pigeonhole bound on sign-abstraction orbits (`main.tex:422-425`): `target` is reached along the
orbit of `step` iff it is reached in strictly fewer than `Fintype.card (M.NonSink → Sign3)`
steps. -/
theorem exists_iterate_eq_iff_lt_card_sign (M : ReachMDP S Act)
    (step : (M.NonSink → Sign3) → (M.NonSink → Sign3)) (eps₀ target : M.NonSink → Sign3) :
    (∃ n : ℕ, (step^[n]) eps₀ = target) ↔
      (∃ n < Fintype.card (M.NonSink → Sign3), (step^[n]) eps₀ = target) :=
  exists_iterate_eq_iff_lt_card_of_fintype step eps₀ target

/-- Pigeonhole bound on sign-abstraction orbits: `target` is reached along the orbit of `step`
iff it is reached in at most `Fintype.card (M.NonSink → Sign3) = 3 ^ d` steps. -/
theorem exists_iterate_eq_iff_le_card_sign (M : ReachMDP S Act)
    (step : (M.NonSink → Sign3) → (M.NonSink → Sign3)) (eps₀ target : M.NonSink → Sign3) :
    (∃ n : ℕ, (step^[n]) eps₀ = target) ↔
      (∃ n ≤ Fintype.card (M.NonSink → Sign3), (step^[n]) eps₀ = target) := by
  rw [exists_iterate_eq_iff_lt_card_sign]
  exact ⟨fun ⟨n, hlt, hn⟩ ↦ ⟨n, Nat.le_of_lt hlt, hn⟩,
    fun ⟨n, _, hn⟩ ↦ (exists_iterate_eq_iff_lt_card_sign M step eps₀ target).mp ⟨n, hn⟩⟩

/-- Cardinality of the three-valued sign space `(M.NonSink → Sign3)` is `3 ^ d`. -/
lemma card_sign_vec_eq (M : ReachMDP S Act) :
    Fintype.card (M.NonSink → Sign3) = 3 ^ Fintype.card M.NonSink := by
  rw [Fintype.card_fun]
  rfl

/-- Equivalence between `IsBORYes M .max sRat tRat` and bounded reachability of `0` under
`signStepBelowMax` when `sRat ≤ tRat` and `toRealVec tRat` is a fixed point of `maxBellmanOp M`. -/
theorem isBORYes_max_iff_of_le (M : ReachMDP S Act) {sRat tRat : M.NonSink → ℚ}
    (hfp : maxBellmanOp M (toRealVec tRat) = toRealVec tRat) (hst : sRat ≤ tRat) :
    IsBORYes M .max sRat tRat ↔
      ∃ n ≤ Fintype.card (M.NonSink → Sign3),
        ((signStepBelowMax M tRat)^[n]) (signAbstractionRat tRat sRat) = (fun _ ↦ .zero) := by
  set s := toRealVec sRat
  set t := toRealVec tRat
  have hst_r : s ≤ t := fun i ↦ by
    simpa only [s, t, toRealVec_apply] using Rat.cast_mono (K := ℝ) (hst i)
  have hfp_bell : bellmanOp M .max t = t := by
    rw [bellmanOp_max]
    exact hfp
  have horbit : ∀ n : ℕ,
      signAbstraction t (((bellmanOp M .max)^[n]) s) =
        ((signStepBelowMax M tRat)^[n]) (signAbstraction t s) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bellmanOp_max]
      have hle_n : ((bellmanOp M .max)^[n]) s ≤ t :=
        iterate_bellmanOp_le_of_le M .max hfp_bell hst_r n
      rw [signAbstraction_maxBellmanOp_eq_signStepBelowMax M tRat hfp hle_n, ih]
  rw [isBORYes_iff, ← exists_iterate_eq_iff_le_card_sign M (signStepBelowMax M tRat)]
  refine exists_congr fun n ↦ ?_
  rw [← signAbstraction_eq_const_zero_iff t (((bellmanOp M .max)^[n]) s), horbit n,
    signAbstraction_toRealVec]

/-- `Proposition \ref{below-decid}` (`main.tex:412-416`, `.max` case): computable decision
procedure for `IsBORYes M .max sRat tRat` when `sRat ≤ tRat` and `toRealVec tRat = μΦ_max`. -/
def decidableIsBORYes_max_of_le (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    {sRat tRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M .max) (hst : sRat ≤ tRat) :
    Decidable (IsBORYes M .max sRat tRat) := by
  have hfp : maxBellmanOp M (toRealVec tRat) = toRealVec tRat := by
    rw [ht, ← bellmanOp_max, bellmanOp_uniqueFixedPoint M hnec .max]
  exact decidable_of_iff
    (∃ n ≤ Fintype.card (M.NonSink → Sign3),
      ((signStepBelowMax M tRat)^[n]) (signAbstractionRat tRat sRat) = (fun _ ↦ .zero))
    (isBORYes_max_iff_of_le M hfp hst).symm

/-- Equivalence between `IsBORYes M .min sRat tRat` and bounded reachability of `0` under
`signStepAboveMin` when `tRat ≤ sRat` and `toRealVec tRat` is a fixed point of `minBellmanOp M`. -/
theorem isBORYes_min_iff_of_ge (M : ReachMDP S Act) {sRat tRat : M.NonSink → ℚ}
    (hfp : minBellmanOp M (toRealVec tRat) = toRealVec tRat) (hts : tRat ≤ sRat) :
    IsBORYes M .min sRat tRat ↔
      ∃ n ≤ Fintype.card (M.NonSink → Sign3),
        ((signStepAboveMin M tRat)^[n]) (signAbstractionRat tRat sRat) = (fun _ ↦ .zero) := by
  set s := toRealVec sRat
  set t := toRealVec tRat
  have hts_r : t ≤ s := fun i ↦ by
    simpa only [s, t, toRealVec_apply] using Rat.cast_mono (K := ℝ) (hts i)
  have hfp_bell : bellmanOp M .min t = t := by
    rw [bellmanOp_min]
    exact hfp
  have horbit : ∀ n : ℕ,
      signAbstraction t (((bellmanOp M .min)^[n]) s) =
        ((signStepAboveMin M tRat)^[n]) (signAbstraction t s) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bellmanOp_min]
      have hge_n : t ≤ ((bellmanOp M .min)^[n]) s :=
        le_iterate_bellmanOp_of_le M .min hfp_bell hts_r n
      rw [signAbstraction_minBellmanOp_eq_signStepAboveMin M tRat hfp hge_n, ih]
  rw [isBORYes_iff, ← exists_iterate_eq_iff_le_card_sign M (signStepAboveMin M tRat)]
  refine exists_congr fun n ↦ ?_
  rw [← signAbstraction_eq_const_zero_iff t (((bellmanOp M .min)^[n]) s), horbit n,
    signAbstraction_toRealVec]

/-- `Proposition \ref{below-decid}` (`main.tex:412-416`, `.min` case): computable decision
procedure for `IsBORYes M .min sRat tRat` when `tRat ≤ sRat` and `toRealVec tRat = μΦ_min`. -/
def decidableIsBORYes_min_of_ge (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    {sRat tRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M .min) (hts : tRat ≤ sRat) :
    Decidable (IsBORYes M .min sRat tRat) := by
  have hfp : minBellmanOp M (toRealVec tRat) = toRealVec tRat := by
    rw [ht, ← bellmanOp_min, bellmanOp_uniqueFixedPoint M hnec .min]
  exact decidable_of_iff
    (∃ n ≤ Fintype.card (M.NonSink → Sign3),
      ((signStepAboveMin M tRat)^[n]) (signAbstractionRat tRat sRat) = (fun _ ↦ .zero))
    (isBORYes_min_iff_of_ge M hfp hts).symm

/-! ### Section 3.2: Tight-Action Neighborhood and Eventual Tightness -/

/-- Inside the `tightActionThresholdRat M tRat` ball around a rational fixed point `tRat`, every
coordinate `bellmanOp M kind x s` is realized by a tight action at `toRealVec tRat`. -/
lemma exists_tight_action_of_linfDist_lt (M : ReachMDP S Act) (kind : BellmanKind)
    (tRat : M.NonSink → ℚ) (hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat)
    {x : M.NonSink → ℝ} (hx : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    (s : M.NonSink) :
    ∃ a : Act s.1,
      IsTightAction M (toRealVec tRat) s a ∧
      bellmanOp M kind x s = actionVal M s a x := by
  obtain ⟨a, ha⟩ := exists_actionVal_eq_bellmanOp M kind x s
  exact ⟨a, isTightAction_of_actionVal_eq_bellmanOp_of_linfDist_lt M kind tRat hfp hx ha, ha.symm⟩

/-- `Lemma \ref{nbhd-tight}` (`main.tex:541-550`): there exists `δ > 0` (explicitly
`tightActionThresholdRat M (computeUniqueFixedPoint M kind)`) such that for every `x` in the
`δ`-neighborhood of `uniqueFixedPoint M kind`, `bellmanOp M kind x s` is realized by a tight
action at every non-sink state `s`. -/
theorem exists_delta_tight_actions (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) :
    ∃ δ : ℚ, 0 < δ ∧
      ∀ x : M.NonSink → ℝ, linfDist x (uniqueFixedPoint M kind) < (δ : ℝ) →
        ∀ s : M.NonSink, ∃ a : Act s.1,
          IsTightAction M (uniqueFixedPoint M kind) s a ∧
          bellmanOp M kind x s = actionVal M s a x := by
  let tRat := computeUniqueFixedPoint M kind
  have ht : toRealVec tRat = uniqueFixedPoint M kind :=
    computeUniqueFixedPoint_spec M hnec kind
  have hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat := by
    rw [ht, bellmanOp_uniqueFixedPoint M hnec kind]
  refine ⟨tightActionThresholdRat M tRat, tightActionThresholdRat_pos M tRat, fun x hx s ↦ ?_⟩
  rw [← ht] at hx ⊢
  exact exists_tight_action_of_linfDist_lt M kind tRat hfp hx s

/-- Explicit step bound `N = convergenceStepBoundRat M δ` from which every iterate `Φ^[n] s`
(`n ≥ N`) lies in the tight-action neighborhood of `uniqueFixedPoint M kind`. -/
theorem eventually_tight_of_ge_convergenceStepBoundRat (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind)
    {s : M.NonSink → ℝ} (hs : s ∈ unitCube M.NonSink) :
    let δ : ℚ := tightActionThresholdRat M (computeUniqueFixedPoint M kind)
    let N : ℕ := convergenceStepBoundRat M δ
    ∀ n ≥ N, ∀ i : M.NonSink, ∃ a : Act i.1,
      IsTightAction M (uniqueFixedPoint M kind) i a ∧
      bellmanOp M kind (((bellmanOp M kind)^[n]) s) i =
        actionVal M i a (((bellmanOp M kind)^[n]) s) := by
  dsimp only
  let tRat := computeUniqueFixedPoint M kind
  let δ : ℚ := tightActionThresholdRat M tRat
  let N : ℕ := convergenceStepBoundRat M δ
  have ht : toRealVec tRat = uniqueFixedPoint M kind :=
    computeUniqueFixedPoint_spec M hnec kind
  have hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat := by
    rw [ht, bellmanOp_uniqueFixedPoint M hnec kind]
  intro n hn i
  have hdist_lt : linfDist (((bellmanOp M kind)^[n]) s) (toRealVec tRat) < (δ : ℝ) := by
    rw [ht]
    exact (antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint M hnec kind s hn).trans_lt
      (linfDist_iterate_convergenceStepBoundRat_lt M hnec kind
        (tightActionThresholdRat_pos M tRat) hs)
  rw [← ht]
  exact exists_tight_action_of_linfDist_lt M kind tRat hfp hdist_lt i

/-- `Corollary \ref{event-tight}` (`main.tex:594-598`): for any `s ∈ unitCube M.NonSink`, there
exists an effectively computable `N : ℕ` (`convergenceStepBoundRat M δ`) such that for all
`n ≥ N`, `Φ^{n+1}(s)` is obtained by applying only tight actions to `Φ^n(s)`. -/
theorem exists_bound_eventually_tight (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) {s : M.NonSink → ℝ} (hs : s ∈ unitCube M.NonSink) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i : M.NonSink, ∃ a : Act i.1,
      IsTightAction M (uniqueFixedPoint M kind) i a ∧
      bellmanOp M kind (((bellmanOp M kind)^[n]) s) i =
        actionVal M i a (((bellmanOp M kind)^[n]) s) :=
  ⟨convergenceStepBoundRat M (tightActionThresholdRat M (computeUniqueFixedPoint M kind)),
    eventually_tight_of_ge_convergenceStepBoundRat M hnec kind hs⟩

/-! ### Section 3.2: Sign Abstraction in $U_\delta(t)$ (`Lemma \ref{abstr-with-tight}`) -/

/-- Abstract sign-transition operator for `Φ_max` above the fixed point inside `U_δ(t)`
(`eq:phi-above`, `main.tex:632-634`):
`ε'_s = max_{α ∈ Act_s tight} max_{j ∈ succ(α)} ε_j`. -/
def signStepAboveMax (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (eps : M.NonSink → Sign3) (s : M.NonSink) : Sign3 :=
  let tightActs := Finset.univ.filter fun a : Act s.1 ↦ IsTightActionRat M tRat s a
  tightActs.fold max .neg fun a ↦
    if h : (M.nonSinkSucc s a).Nonempty then
      (M.nonSinkSucc s a).sup' h eps
    else
      .zero

/-- Abstract sign-transition operator for `Φ_min` below the fixed point inside `U_δ(t)`
(`eq:psi-below`, `main.tex:643-645`):
`ε'_s = min_{α ∈ Act_s tight} min_{j ∈ succ(α)} ε_j`. -/
def signStepBelowMin (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (eps : M.NonSink → Sign3) (s : M.NonSink) : Sign3 :=
  let tightActs := Finset.univ.filter fun a : Act s.1 ↦ IsTightActionRat M tRat s a
  tightActs.fold min .pos fun a ↦
    if h : (M.nonSinkSucc s a).Nonempty then
      (M.nonSinkSucc s a).inf' h eps
    else
      .zero

/-- Exact sign-transition identity (`eq:phi-above`) for `maxBellmanOp` on vectors `t ≤ x` inside
the tight-action neighborhood `U_δ(t)`. -/
theorem signAbstraction_maxBellmanOp_eq_signStepAboveMax (M : ReachMDP S Act)
    (tRat : M.NonSink → ℚ) (hfp : maxBellmanOp M (toRealVec tRat) = toRealVec tRat)
    {x : M.NonSink → ℝ}
    (hx_nbhd : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    (hx_ge : toRealVec tRat ≤ x) :
    signAbstraction (toRealVec tRat) (maxBellmanOp M x) =
      signStepAboveMax M tRat (signAbstraction (toRealVec tRat) x) := by
  ext s
  set t := toRealVec tRat
  set eps := signAbstraction t x
  let tightActs := Finset.univ.filter fun a : Act s.1 ↦ IsTightActionRat M tRat s a
  have hfp_bell : bellmanOp M .max (toRealVec tRat) = toRealVec tRat := by
    rw [bellmanOp_max]
    exact hfp
  have htight_ne : tightActs.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := exists_actionVal_eq_bellmanOp M .max t s
    rw [bellmanOp_max, hfp] at ha₀
    have htight_real : IsTightAction M (toRealVec tRat) s a₀ :=
      (isTightAction_iff M (toRealVec tRat) s a₀).mpr ha₀
    exact ⟨a₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ a₀, (isTightAction_toRealVec_iff M tRat s a₀).mp htight_real⟩⟩
  have hmax_ge : t ≤ maxBellmanOp M x := by
    calc
      t = maxBellmanOp M t := hfp.symm
      _ ≤ maxBellmanOp M x := by
        rw [← bellmanOp_max, ← bellmanOp_max]
        exact bellmanOp_mono M .max hx_ge
  have hinner_ge : ∀ a : Act s.1,
      .zero ≤
        if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero := by
    intro a
    split_ifs with hne
    · obtain ⟨j, hj⟩ := hne
      refine le_trans ?_ (Finset.le_sup' eps hj)
      have hne_neg : eps j ≠ .neg := signAbstraction_ne_neg_of_ge hx_ge j
      cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
    · exact le_rfl
  have hinner_zero : ∀ a : Act s.1,
      (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero) =
        .zero ↔ ∀ j ∈ M.nonSinkSucc s a, x j = t j := by
    intro a
    by_cases hne : (M.nonSinkSucc s a).Nonempty
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero) =
            (M.nonSinkSucc s a).sup' hne eps := by
        split_ifs
        rfl
      rw [hif]
      refine ⟨fun hsup j hj ↦ ?_, fun hall ↦ ?_⟩
      · have hle : eps j ≤ .zero := hsup ▸ Finset.le_sup' eps hj
        have hne_neg : eps j ≠ .neg := signAbstraction_ne_neg_of_ge hx_ge j
        have heq0 : eps j = .zero := by
          cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
        exact (signAbstraction_eq_zero_iff t x j).mp heq0
      · refine le_antisymm (Finset.sup'_le hne _ fun j hj ↦ ?_) ?_
        · have heq0 : eps j = .zero := (signAbstraction_eq_zero_iff t x j).mpr (hall j hj)
          rw [heq0]
        · have hge0 := hinner_ge a
          rwa [hif] at hge0
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).sup' h eps else .zero) =
            .zero := by
        split_ifs
        rfl
      rw [hif]
      simp only [true_iff]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hzero_iff :
      signAbstraction t (maxBellmanOp M x) s = .zero ↔
        signStepAboveMax M tRat eps s = .zero := by
    rw [signAbstraction_eq_zero_iff]
    unfold signStepAboveMax
    dsimp only
    rw [fold_max_neg_eq_zero_iff_forall tightActs htight_ne _ fun a _ ↦ hinner_ge a]
    refine ⟨fun hmax_eq a ha_mem ↦ ?_, fun hall_tight ↦ ?_⟩
    · have htight_rat : IsTightActionRat M tRat s a := (Finset.mem_filter.mp ha_mem).2
      have htight : actionVal M s a t = t s :=
        (isTightAction_iff M (toRealVec tRat) s a).mp
          ((isTightAction_toRealVec_iff M tRat s a).mpr htight_rat)
      have ha_le_max : actionVal M s a x ≤ t s := by
        rw [← hmax_eq, maxBellmanOp_apply]
        exact Finset.le_sup' (fun b ↦ actionVal M s b x) (Finset.mem_univ a)
      have hact_eq : actionVal M s a t = actionVal M s a x :=
        le_antisymm (actionVal_mono M s a hx_ge) (htight ▸ ha_le_max)
      exact (hinner_zero a).mpr fun j hj ↦
        ((actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx_ge).mp hact_eq j hj).symm
    · obtain ⟨a, ha_tight, ha_val⟩ :=
        exists_tight_action_of_linfDist_lt M .max tRat hfp_bell hx_nbhd s
      have ha_mem : a ∈ tightActs :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, (isTightAction_toRealVec_iff M tRat s a).mp ha_tight⟩
      have hact_eq : actionVal M s a t = actionVal M s a x :=
        (actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx_ge).mpr fun j hj ↦
          ((hinner_zero a).mp (hall_tight a ha_mem) j hj).symm
      have htight_eq : actionVal M s a t = t s :=
        (isTightAction_iff M (toRealVec tRat) s a).mp ha_tight
      rw [← bellmanOp_max, ha_val, ← hact_eq, htight_eq]
  have h1 : signAbstraction t (maxBellmanOp M x) s ≠ .neg :=
    signAbstraction_ne_neg_of_ge hmax_ge s
  have h2 : .zero ≤ signStepAboveMax M tRat eps s :=
    zero_le_fold_max_neg tightActs htight_ne _ fun a _ ↦ hinner_ge a
  cases h_lhs : signAbstraction t (maxBellmanOp M x) s <;>
    cases h_rhs : signStepAboveMax M tRat eps s <;>
    simp_all [Sign3.le_iff_toInt_le]

/-- Exact sign-transition identity (`eq:psi-below`) for `minBellmanOp` on vectors `x ≤ t` inside
the tight-action neighborhood `U_δ(t)`. -/
theorem signAbstraction_minBellmanOp_eq_signStepBelowMin (M : ReachMDP S Act)
    (tRat : M.NonSink → ℚ) (hfp : minBellmanOp M (toRealVec tRat) = toRealVec tRat)
    {x : M.NonSink → ℝ}
    (hx_nbhd : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    (hx_le : x ≤ toRealVec tRat) :
    signAbstraction (toRealVec tRat) (minBellmanOp M x) =
      signStepBelowMin M tRat (signAbstraction (toRealVec tRat) x) := by
  ext s
  set t := toRealVec tRat
  set eps := signAbstraction t x
  let tightActs := Finset.univ.filter fun a : Act s.1 ↦ IsTightActionRat M tRat s a
  have hfp_bell : bellmanOp M .min (toRealVec tRat) = toRealVec tRat := by
    rw [bellmanOp_min]
    exact hfp
  have htight_ne : tightActs.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := exists_actionVal_eq_bellmanOp M .min t s
    rw [bellmanOp_min, hfp] at ha₀
    have htight_real : IsTightAction M (toRealVec tRat) s a₀ :=
      (isTightAction_iff M (toRealVec tRat) s a₀).mpr ha₀
    exact ⟨a₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ a₀, (isTightAction_toRealVec_iff M tRat s a₀).mp htight_real⟩⟩
  have hmin_le : minBellmanOp M x ≤ t := by
    calc
      minBellmanOp M x ≤ minBellmanOp M t := by
        rw [← bellmanOp_min, ← bellmanOp_min]
        exact bellmanOp_mono M .min hx_le
      _ = t := hfp
  have hinner_le : ∀ a : Act s.1,
      (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) ≤
        .zero := by
    intro a
    split_ifs with hne
    · obtain ⟨j, hj⟩ := hne
      refine (Finset.inf'_le eps hj).trans ?_
      have hne_pos : eps j ≠ .pos := signAbstraction_ne_pos_of_le hx_le j
      cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
    · exact le_rfl
  have hinner_zero : ∀ a : Act s.1,
      (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) =
        .zero ↔ ∀ j ∈ M.nonSinkSucc s a, x j = t j := by
    intro a
    by_cases hne : (M.nonSinkSucc s a).Nonempty
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) =
            (M.nonSinkSucc s a).inf' hne eps := by
        split_ifs
        rfl
      rw [hif]
      refine ⟨fun hinf j hj ↦ ?_, fun hall ↦ ?_⟩
      · have hge : .zero ≤ eps j := hinf ▸ Finset.inf'_le eps hj
        have hne_pos : eps j ≠ .pos := signAbstraction_ne_pos_of_le hx_le j
        have heq0 : eps j = .zero := by
          cases he : eps j <;> simp_all [Sign3.le_iff_toInt_le]
        exact (signAbstraction_eq_zero_iff t x j).mp heq0
      · refine le_antisymm ?_ (Finset.le_inf' hne _ fun j hj ↦ ?_)
        · have hle0 := hinner_le a
          rwa [hif] at hle0
        · have heq0 : eps j = .zero := (signAbstraction_eq_zero_iff t x j).mpr (hall j hj)
          rw [heq0]
    · have hif :
          (if h : (M.nonSinkSucc s a).Nonempty then (M.nonSinkSucc s a).inf' h eps else .zero) =
            .zero := by
        split_ifs
        rfl
      rw [hif]
      simp only [true_iff]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hzero_iff :
      signAbstraction t (minBellmanOp M x) s = .zero ↔
        signStepBelowMin M tRat eps s = .zero := by
    rw [signAbstraction_eq_zero_iff]
    unfold signStepBelowMin
    dsimp only
    rw [fold_min_pos_eq_zero_iff_forall tightActs htight_ne _ fun a _ ↦ hinner_le a]
    refine ⟨fun hmin_eq a ha_mem ↦ ?_, fun hall_tight ↦ ?_⟩
    · have htight_rat : IsTightActionRat M tRat s a := (Finset.mem_filter.mp ha_mem).2
      have htight : actionVal M s a t = t s :=
        (isTightAction_iff M (toRealVec tRat) s a).mp
          ((isTightAction_toRealVec_iff M tRat s a).mpr htight_rat)
      have hmin_le_a : t s ≤ actionVal M s a x := by
        rw [← hmin_eq, minBellmanOp_apply]
        exact Finset.inf'_le (fun b ↦ actionVal M s b x) (Finset.mem_univ a)
      have hact_eq : actionVal M s a x = actionVal M s a t :=
        le_antisymm (actionVal_mono M s a hx_le) (htight ▸ hmin_le_a)
      exact (hinner_zero a).mpr
        ((actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx_le).mp hact_eq)
    · obtain ⟨a, ha_tight, ha_val⟩ :=
        exists_tight_action_of_linfDist_lt M .min tRat hfp_bell hx_nbhd s
      have ha_mem : a ∈ tightActs :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, (isTightAction_toRealVec_iff M tRat s a).mp ha_tight⟩
      have hact_eq : actionVal M s a x = actionVal M s a t :=
        (actionVal_eq_of_le_iff_forall_nonSinkSucc M s a hx_le).mpr
          ((hinner_zero a).mp (hall_tight a ha_mem))
      have htight_eq : actionVal M s a t = t s :=
        (isTightAction_iff M (toRealVec tRat) s a).mp ha_tight
      rw [← bellmanOp_min, ha_val, hact_eq, htight_eq]
  have h1 : signAbstraction t (minBellmanOp M x) s ≠ .pos :=
    signAbstraction_ne_pos_of_le hmin_le s
  have h2 : signStepBelowMin M tRat eps s ≤ .zero :=
    fold_min_pos_le_zero tightActs htight_ne _ fun a _ ↦ hinner_le a
  cases h_lhs : signAbstraction t (minBellmanOp M x) s <;>
    cases h_rhs : signStepBelowMin M tRat eps s <;>
    simp_all [Sign3.le_iff_toInt_le]

/-- `Lemma \ref{abstr-with-tight}` (`main.tex:608-615`): inside the tight-action neighborhood
`U_δ(t)`, for `t ≤ x, y` (when `kind = .max`) or `x, y ≤ t` (when `kind = .min`), equal sign
abstractions `f(x) = f(y)` imply `f(Φ(x)) = f(Φ(y))`. -/
theorem signAbstraction_bellmanOp_eq_in_nbhd (M : ReachMDP S Act) (kind : BellmanKind)
    (tRat : M.NonSink → ℚ) (hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat)
    {x y : M.NonSink → ℝ}
    (hx_nbhd : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    (hy_nbhd : linfDist y (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    (hcomp : match kind with
      | .max => toRealVec tRat ≤ x ∧ toRealVec tRat ≤ y
      | .min => x ≤ toRealVec tRat ∧ y ≤ toRealVec tRat)
    (hsign : signAbstraction (toRealVec tRat) x = signAbstraction (toRealVec tRat) y) :
    signAbstraction (toRealVec tRat) (bellmanOp M kind x) =
      signAbstraction (toRealVec tRat) (bellmanOp M kind y) := by
  cases kind
  · have hfp_max : maxBellmanOp M (toRealVec tRat) = toRealVec tRat := by
      rw [← bellmanOp_max]
      exact hfp
    rw [bellmanOp_max, bellmanOp_max,
      signAbstraction_maxBellmanOp_eq_signStepAboveMax M tRat hfp_max hx_nbhd hcomp.1,
      signAbstraction_maxBellmanOp_eq_signStepAboveMax M tRat hfp_max hy_nbhd hcomp.2, hsign]
  · have hfp_min : minBellmanOp M (toRealVec tRat) = toRealVec tRat := by
      rw [← bellmanOp_min]
      exact hfp
    rw [bellmanOp_min, bellmanOp_min,
      signAbstraction_minBellmanOp_eq_signStepBelowMin M tRat hfp_min hx_nbhd hcomp.1,
      signAbstraction_minBellmanOp_eq_signStepBelowMin M tRat hfp_min hy_nbhd hcomp.2, hsign]

/-- General form of `Lemma \ref{abstr-with-tight}` for arbitrary `x, y ∈ U_δ(t)` comparable
with `t = toRealVec tRat`: `f(x) = f(y)` implies `f(Φ(x)) = f(Φ(y))`. -/
theorem signAbstraction_bellmanOp_eq_of_vecComparable_in_nbhd (M : ReachMDP S Act)
    (kind : BellmanKind) (tRat : M.NonSink → ℚ)
    (hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat)
    {x y : M.NonSink → ℝ}
    (hx_nbhd : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    (hy_nbhd : linfDist y (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    (hx_comp : VecComparable (toRealVec tRat) x) (hy_comp : VecComparable (toRealVec tRat) y)
    (hsign : signAbstraction (toRealVec tRat) x = signAbstraction (toRealVec tRat) y) :
    signAbstraction (toRealVec tRat) (bellmanOp M kind x) =
      signAbstraction (toRealVec tRat) (bellmanOp M kind y) := by
  have hxy_of_ge_le : ∀ {a b : M.NonSink → ℝ},
      toRealVec tRat ≤ a → b ≤ toRealVec tRat →
      signAbstraction (toRealVec tRat) a = signAbstraction (toRealVec tRat) b → a = b := by
    intro a b hta hbt hab
    ext i
    have hzero : signAbstraction (toRealVec tRat) a i = .zero := by
      have ha_ne := signAbstraction_ne_neg_of_ge hta i
      have hb_ne := signAbstraction_ne_pos_of_le hbt i
      rw [← hab] at hb_ne
      cases h : signAbstraction (toRealVec tRat) a i <;> simp_all
    have ha_eq : a i = toRealVec tRat i := (signAbstraction_eq_zero_iff _ _ _).mp hzero
    have hb_eq : b i = toRealVec tRat i :=
      (signAbstraction_eq_zero_iff _ _ _).mp (hab ▸ hzero)
    exact ha_eq.trans hb_eq.symm
  rcases (vecComparable_iff _ _).mp hx_comp with htx | hxt <;>
    rcases (vecComparable_iff _ _).mp hy_comp with hty | hyt
  · cases kind
    · exact signAbstraction_bellmanOp_eq_in_nbhd M .max tRat hfp hx_nbhd hy_nbhd ⟨htx, hty⟩ hsign
    · have hfp_min : minBellmanOp M (toRealVec tRat) = toRealVec tRat := by
        rw [← bellmanOp_min]
        exact hfp
      rw [bellmanOp_min, bellmanOp_min]
      exact signAbstraction_minBellmanOp_eq_of_ge M tRat hfp_min htx hty hsign
  · rw [hxy_of_ge_le htx hyt hsign]
  · rw [hxy_of_ge_le hty hxt hsign.symm]
  · cases kind
    · have hfp_max : maxBellmanOp M (toRealVec tRat) = toRealVec tRat := by
        rw [← bellmanOp_max]
        exact hfp
      rw [bellmanOp_max, bellmanOp_max]
      exact signAbstraction_maxBellmanOp_eq_of_le M tRat hfp_max hxt hyt hsign
    · exact signAbstraction_bellmanOp_eq_in_nbhd M .min tRat hfp hx_nbhd hy_nbhd ⟨hxt, hyt⟩ hsign

/-! ### Computable Decision Procedures (`Proposition \ref{above-decid}`, `\ref{compar-decid}`) -/

private lemma linfDist_iterate_lt_of_scaled_bound (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (kind : BellmanKind)
    {sRat tRat : M.NonSink → ℚ} (ht : toRealVec tRat = uniqueFixedPoint M kind)
    {eps : ℚ} (heps : 0 < eps) :
    let K : ℕ := Nat.ceil (linfDistRat sRat tRat) + 1
    let N : ℕ := convergenceStepBoundRat M (eps / (K : ℚ))
    ∀ n ≥ N, linfDist (((bellmanOp M kind)^[n]) (toRealVec sRat)) (uniqueFixedPoint M kind) <
      (eps : ℝ) := by
  dsimp only
  let K : ℕ := Nat.ceil (linfDistRat sRat tRat) + 1
  let N : ℕ := convergenceStepBoundRat M (eps / (K : ℚ))
  set d := Fintype.card M.NonSink
  by_cases hd : d = 0
  · have hemp : IsEmpty M.NonSink := Fintype.card_eq_zero_iff.mp hd
    intro n _
    have hzero :
        linfDist (((bellmanOp M kind)^[n]) (toRealVec sRat)) (uniqueFixedPoint M kind) = 0 := by
      rw [linfDist_eq_zero_iff]
      funext i
      exact hemp.elim i
    rw [hzero]
    exact Rat.cast_pos.mpr heps
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hK_pos_nat : 0 < K := Nat.succ_pos _
    have hK_pos_q : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK_pos_nat
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
    have hepsK_pos : 0 < eps / (K : ℚ) := div_pos heps hK_pos_q
    have hdist_le_K : linfDist (toRealVec sRat) (uniqueFixedPoint M kind) ≤ (K : ℝ) := by
      rw [← ht, linfDist_toRealVec]
      have hceil : linfDistRat sRat tRat ≤ (Nat.ceil (linfDistRat sRat tRat) : ℚ) :=
        Nat.le_ceil _
      have hq_le : linfDistRat sRat tRat ≤ (K : ℚ) := by
        dsimp only [K]
        push_cast
        linarith
      exact Rat.cast_mono hq_le
    set c : ℝ := 1 - (minPosProb M : ℝ) ^ d
    have hB_pos : (0 : ℝ) < (minPosProb M : ℝ) := Rat.cast_pos.mpr (minPosProb_pos M)
    have hB_le1 : (minPosProb M : ℝ) ≤ 1 := by
      simpa only [Rat.cast_one] using Rat.cast_mono (K := ℝ) (minPosProb_le_one M)
    have hc_nonneg : 0 ≤ c := by
      dsimp only [c]
      linarith [pow_le_one₀ hB_pos.le hB_le1 (n := d)]
    set r : ℚ := 1 - (minPosProb M) ^ d
    have hr_nonneg : 0 ≤ r := by
      dsimp only [r]
      linarith [pow_le_one₀ (minPosProb_pos M).le (minPosProb_le_one M) (n := d)]
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      linarith [pow_pos (minPosProb_pos M) d]
    have hpow_lt : c ^ (N / d) < ((eps / (K : ℚ) : ℚ) : ℝ) := by
      by_cases hr_pos : 0 < r
      · let delta : ℚ := (1 - r) / r
        let q : ℕ := Nat.ceil (1 / ((eps / (K : ℚ)) * delta)) + 1
        have hN_eq : N = d * q := by
          dsimp only [N]
          rw [convergenceStepBoundRat_def]
          dsimp only
          split_ifs with h
          · rfl
          · exact absurd ⟨hr_pos, hepsK_pos⟩ h
        have hdelta_pos : 0 < delta := div_pos (sub_pos.mpr hr_lt1) hr_pos
        have hq_gt : 1 / ((eps / (K : ℚ)) * delta) < (q : ℚ) := by
          have hceil := Nat.le_ceil (1 / ((eps / (K : ℚ)) * delta))
          push_cast [q]
          linarith
        have hq_delta : 1 / (eps / (K : ℚ)) < (q : ℚ) * delta := by
          have h1 : 1 < (q : ℚ) * ((eps / (K : ℚ)) * delta) :=
            (div_lt_iff₀ (mul_pos hepsK_pos hdelta_pos)).mp hq_gt
          rw [div_lt_iff₀ hepsK_pos]
          linarith [show (q : ℚ) * ((eps / (K : ℚ)) * delta) =
            (q : ℚ) * delta * (eps / (K : ℚ)) by ring]
        have hbern : 1 + (q : ℚ) * delta ≤ (1 + delta) ^ q :=
          one_add_mul_le_pow (by linarith) q
        have h1_add : 1 + delta = 1 / r := by
          dsimp only [delta]
          field_simp [ne_of_gt hr_pos]
          ring
        have hr_pow_lt : r ^ q < eps / (K : ℚ) := by
          have h1 : 1 / (eps / (K : ℚ)) < (1 / r) ^ q := by
            rw [← h1_add]
            linarith
          rw [one_div_pow] at h1
          have hpos_rq : 0 < r ^ q := pow_pos hr_pos q
          simpa only [one_mul] using (div_lt_div_iff₀ hepsK_pos hpos_rq).mp h1
        rw [hN_eq, Nat.mul_div_right q hd_pos]
        have hc_eq : c = (r : ℝ) := by simp [c, r]
        rw [hc_eq, ← Rat.cast_pow]
        exact Rat.cast_lt.mpr hr_pow_lt
      · have hr_eq0 : r = 0 := le_antisymm (not_lt.mp hr_pos) hr_nonneg
        have hN_eq : N = d := by
          dsimp only [N]
          rw [convergenceStepBoundRat_def]
          dsimp only
          split_ifs with h
          · exact absurd h.1 hr_pos
          · rfl
        rw [hN_eq, Nat.div_self hd_pos, pow_one]
        have hc_eq0 : c = 0 := by
          have hq0 : (r : ℝ) = 0 := by exact_mod_cast hr_eq0
          simpa [c, r] using hq0
        rw [hc_eq0]
        exact Rat.cast_pos.mpr hepsK_pos
    intro n hn
    calc
      linfDist (((bellmanOp M kind)^[n]) (toRealVec sRat)) (uniqueFixedPoint M kind)
        ≤ linfDist (((bellmanOp M kind)^[N]) (toRealVec sRat)) (uniqueFixedPoint M kind) :=
          antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint M hnec kind (toRealVec sRat) hn
      _ ≤ c ^ (N / d) * linfDist (toRealVec sRat) (uniqueFixedPoint M kind) :=
          linfDist_iterate_bellmanOp_uniqueFixedPoint_le M hnec kind (toRealVec sRat) N
      _ ≤ c ^ (N / d) * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hdist_le_K (pow_nonneg hc_nonneg _)
      _ < ((eps / (K : ℚ) : ℚ) : ℝ) * (K : ℝ) :=
          mul_lt_mul_of_pos_right hpow_lt hK_pos_r
      _ = (eps : ℝ) := by
          rw [Rat.cast_div, Rat.cast_natCast, div_mul_cancel₀ _ hK_pos_r.ne']

/-- `Proposition \ref{above-decid}` (`main.tex:449-455`, `.max` case): computable decision
procedure for `IsBORYes M .max sRat tRat` when `tRat ≤ sRat` and `toRealVec tRat = μΦ_max`. -/
def decidableIsBORYes_max_of_ge (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    {sRat tRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M .max) (hts : tRat ≤ sRat) :
    Decidable (IsBORYes M .max sRat tRat) := by
  let δ : ℚ := tightActionThresholdRat M tRat
  let K : ℕ := Nat.ceil (linfDistRat sRat tRat) + 1
  let N : ℕ := convergenceStepBoundRat M (δ / (K : ℚ))
  let sN : M.NonSink → ℚ := ((bellmanOpRat M .max)^[N]) sRat
  let B : ℕ := Fintype.card (M.NonSink → Sign3)
  have hiff : IsBORYes M .max sRat tRat ↔
      (∃ n < N, ((bellmanOpRat M .max)^[n]) sRat = tRat) ∨
      (∃ k ≤ B,
        ((signStepAboveMax M tRat)^[k]) (signAbstractionRat tRat sN) = (fun _ ↦ .zero)) := by
    have hfp : maxBellmanOp M (toRealVec tRat) = toRealVec tRat := by
      rw [ht, ← bellmanOp_max, bellmanOp_uniqueFixedPoint M hnec .max]
    have hfp_bell : bellmanOp M .max (toRealVec tRat) = toRealVec tRat := by
      rw [bellmanOp_max]
      exact hfp
    have hts_r : toRealVec tRat ≤ toRealVec sRat := fun i ↦ by
      simpa only [toRealVec_apply] using Rat.cast_mono (K := ℝ) (hts i)
    have hnbhd : ∀ m ≥ N,
        linfDist (((bellmanOp M .max)^[m]) (toRealVec sRat)) (toRealVec tRat) < (δ : ℝ) := by
      intro m hm
      rw [ht]
      exact linfDist_iterate_lt_of_scaled_bound M hnec .max ht
        (tightActionThresholdRat_pos M tRat) m hm
    have horbit : ∀ k : ℕ,
        signAbstraction (toRealVec tRat) (((bellmanOp M .max)^[k]) (toRealVec sN)) =
          ((signStepAboveMax M tRat)^[k]) (signAbstraction (toRealVec tRat) (toRealVec sN)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bellmanOp_max]
        have hstep_eq :
            ((bellmanOp M .max)^[k]) (toRealVec sN) =
              ((bellmanOp M .max)^[k + N]) (toRealVec sRat) := by
          dsimp only [sN]
          rw [← iterate_bellmanOp_toRealVec, ← Function.iterate_add_apply]
        have hk_nbhd :
            linfDist (((bellmanOp M .max)^[k]) (toRealVec sN)) (toRealVec tRat) < (δ : ℝ) := by
          rw [hstep_eq]
          exact hnbhd (k + N) (Nat.le_add_left N k)
        have hk_ge : toRealVec tRat ≤ ((bellmanOp M .max)^[k]) (toRealVec sN) := by
          rw [hstep_eq]
          exact le_iterate_bellmanOp_of_le M .max hfp_bell hts_r (k + N)
        rw [signAbstraction_maxBellmanOp_eq_signStepAboveMax M tRat hfp hk_nbhd hk_ge, ih]
    rw [isBORYes_iff, ← exists_iterate_eq_iff_le_card_sign M (signStepAboveMax M tRat)]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn⟩
      by_cases hlt : n < N
      · refine Or.inl ⟨n, hlt, toRealVec_inj ?_⟩
        rw [← iterate_bellmanOp_toRealVec, hn]
      · refine Or.inr ⟨n - N, ?_⟩
        have hsplit : n - N + N = n := Nat.sub_add_cancel (not_lt.mp hlt)
        have hreach : ((bellmanOp M .max)^[n - N]) (toRealVec sN) = toRealVec tRat := by
          dsimp only [sN]
          rw [← iterate_bellmanOp_toRealVec, ← Function.iterate_add_apply, hsplit, hn]
        rw [← signAbstraction_toRealVec, ← horbit (n - N),
          signAbstraction_eq_const_zero_iff, hreach]
    · rintro (⟨n, _, hn⟩ | ⟨k, hk⟩)
      · refine ⟨n, ?_⟩
        rw [iterate_bellmanOp_toRealVec, hn]
      · rw [← signAbstraction_toRealVec, ← horbit k, signAbstraction_eq_const_zero_iff] at hk
        refine ⟨k + N, ?_⟩
        rw [Function.iterate_add_apply, iterate_bellmanOp_toRealVec]
        exact hk
  exact decidable_of_iff _ hiff.symm

/-- `Proposition \ref{above-decid}` (`main.tex:449-455`, `.min` case): computable decision
procedure for `IsBORYes M .min sRat tRat` when `sRat ≤ tRat` and `toRealVec tRat = μΦ_min`. -/
def decidableIsBORYes_min_of_le (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    {sRat tRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M .min) (hst : sRat ≤ tRat) :
    Decidable (IsBORYes M .min sRat tRat) := by
  let δ : ℚ := tightActionThresholdRat M tRat
  let K : ℕ := Nat.ceil (linfDistRat sRat tRat) + 1
  let N : ℕ := convergenceStepBoundRat M (δ / (K : ℚ))
  let sN : M.NonSink → ℚ := ((bellmanOpRat M .min)^[N]) sRat
  let B : ℕ := Fintype.card (M.NonSink → Sign3)
  have hiff : IsBORYes M .min sRat tRat ↔
      (∃ n < N, ((bellmanOpRat M .min)^[n]) sRat = tRat) ∨
      (∃ k ≤ B,
        ((signStepBelowMin M tRat)^[k]) (signAbstractionRat tRat sN) = (fun _ ↦ .zero)) := by
    have hfp : minBellmanOp M (toRealVec tRat) = toRealVec tRat := by
      rw [ht, ← bellmanOp_min, bellmanOp_uniqueFixedPoint M hnec .min]
    have hfp_bell : bellmanOp M .min (toRealVec tRat) = toRealVec tRat := by
      rw [bellmanOp_min]
      exact hfp
    have hst_r : toRealVec sRat ≤ toRealVec tRat := fun i ↦ by
      simpa only [toRealVec_apply] using Rat.cast_mono (K := ℝ) (hst i)
    have hnbhd : ∀ m ≥ N,
        linfDist (((bellmanOp M .min)^[m]) (toRealVec sRat)) (toRealVec tRat) < (δ : ℝ) := by
      intro m hm
      rw [ht]
      exact linfDist_iterate_lt_of_scaled_bound M hnec .min ht
        (tightActionThresholdRat_pos M tRat) m hm
    have horbit : ∀ k : ℕ,
        signAbstraction (toRealVec tRat) (((bellmanOp M .min)^[k]) (toRealVec sN)) =
          ((signStepBelowMin M tRat)^[k]) (signAbstraction (toRealVec tRat) (toRealVec sN)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bellmanOp_min]
        have hstep_eq :
            ((bellmanOp M .min)^[k]) (toRealVec sN) =
              ((bellmanOp M .min)^[k + N]) (toRealVec sRat) := by
          dsimp only [sN]
          rw [← iterate_bellmanOp_toRealVec, ← Function.iterate_add_apply]
        have hk_nbhd :
            linfDist (((bellmanOp M .min)^[k]) (toRealVec sN)) (toRealVec tRat) < (δ : ℝ) := by
          rw [hstep_eq]
          exact hnbhd (k + N) (Nat.le_add_left N k)
        have hk_le : ((bellmanOp M .min)^[k]) (toRealVec sN) ≤ toRealVec tRat := by
          rw [hstep_eq]
          exact iterate_bellmanOp_le_of_le M .min hfp_bell hst_r (k + N)
        rw [signAbstraction_minBellmanOp_eq_signStepBelowMin M tRat hfp hk_nbhd hk_le, ih]
    rw [isBORYes_iff, ← exists_iterate_eq_iff_le_card_sign M (signStepBelowMin M tRat)]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn⟩
      by_cases hlt : n < N
      · refine Or.inl ⟨n, hlt, toRealVec_inj ?_⟩
        rw [← iterate_bellmanOp_toRealVec, hn]
      · refine Or.inr ⟨n - N, ?_⟩
        have hsplit : n - N + N = n := Nat.sub_add_cancel (not_lt.mp hlt)
        have hreach : ((bellmanOp M .min)^[n - N]) (toRealVec sN) = toRealVec tRat := by
          dsimp only [sN]
          rw [← iterate_bellmanOp_toRealVec, ← Function.iterate_add_apply, hsplit, hn]
        rw [← signAbstraction_toRealVec, ← horbit (n - N),
          signAbstraction_eq_const_zero_iff, hreach]
    · rintro (⟨n, _, hn⟩ | ⟨k, hk⟩)
      · refine ⟨n, ?_⟩
        rw [iterate_bellmanOp_toRealVec, hn]
      · rw [← signAbstraction_toRealVec, ← horbit k, signAbstraction_eq_const_zero_iff] at hk
        refine ⟨k + N, ?_⟩
        rw [Function.iterate_add_apply, iterate_bellmanOp_toRealVec]
        exact hk
  exact decidable_of_iff _ hiff.symm

/-- `Theorem \ref{compar-decid}` (`main.tex:662-668`): computable decision procedure for all BOR
instances `(Φ, sRat, tRat)` where `tRat` represents the unique fixed point `μΦ` and `sRat` is
comparable with `tRat` (`sRat ≤ tRat` or `tRat ≤ sRat`). -/
def decidableIsBORYes_of_comparable (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) {sRat tRat : M.NonSink → ℚ}
    (ht : toRealVec tRat = uniqueFixedPoint M kind)
    (hcomp : VecComparable sRat tRat) :
    Decidable (IsBORYes M kind sRat tRat) :=
  match kind with
  | .max =>
    if hst : sRat ≤ tRat then
      decidableIsBORYes_max_of_le M hnec ht hst
    else
      decidableIsBORYes_max_of_ge M hnec ht
        (((vecComparable_iff sRat tRat).mp hcomp).resolve_left hst)
  | .min =>
    if hts : tRat ≤ sRat then
      decidableIsBORYes_min_of_ge M hnec ht hts
    else
      decidableIsBORYes_min_of_le M hnec ht
        (((vecComparable_iff sRat tRat).mp hcomp).resolve_right hts)

/-- Computable decision procedure for all BOR instances `(Φ, sRat, tRat)` with
`sRat ∈ [0, 1]^{S_d}` when `toRealVec tRat ≠ μΦ` (`Proposition \ref{t-not-fp}`). -/
def decidableIsBORYes_of_ne_fixedPoint (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) {sRat tRat : M.NonSink → ℚ}
    (hs : ∀ i, sRat i ∈ Set.Icc (0 : ℚ) 1)
    (hne : toRealVec tRat ≠ uniqueFixedPoint M kind) :
    Decidable (IsBORYes M kind sRat tRat) := by
  let gap : ℚ := linfDistRat (bellmanOpRat M kind tRat) tRat
  let eps : ℚ := gap / 2
  let N : ℕ := convergenceStepBoundRat M eps
  have hiff : IsBORYes M kind sRat tRat ↔
      ∃ n < N, ((bellmanOpRat M kind)^[n]) sRat = tRat := by
    have hbell_ne : bellmanOpRat M kind tRat ≠ tRat := by
      intro heq
      have hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat := by
        rw [bellmanOp_toRealVec, heq]
      exact hne (eq_uniqueFixedPoint_of_bellmanOp_eq M hnec kind hfp)
    have hgap_pos : 0 < gap :=
      lt_of_le_of_ne (linfDistRat_nonneg _ _)
        (Ne.symm (mt (linfDistRat_eq_zero_iff _ _).mp hbell_ne))
    have heps_pos : 0 < eps := half_pos hgap_pos
    have heps_le : (eps : ℝ) ≤ linfDist (toRealVec tRat) (uniqueFixedPoint M kind) := by
      have htri :
          (gap : ℝ) ≤ 2 * linfDist (toRealVec tRat) (uniqueFixedPoint M kind) := by
        have h1 :
            linfDist (bellmanOp M kind (toRealVec tRat)) (toRealVec tRat) ≤
              linfDist (bellmanOp M kind (toRealVec tRat)) (uniqueFixedPoint M kind) +
                linfDist (uniqueFixedPoint M kind) (toRealVec tRat) :=
          linfDist_triangle _ _ _
        have h2 :
            linfDist (bellmanOp M kind (toRealVec tRat)) (uniqueFixedPoint M kind) ≤
              linfDist (toRealVec tRat) (uniqueFixedPoint M kind) :=
          linfDist_bellmanOp_uniqueFixedPoint_le M hnec kind (toRealVec tRat)
        have h3 :
            linfDist (uniqueFixedPoint M kind) (toRealVec tRat) =
              linfDist (toRealVec tRat) (uniqueFixedPoint M kind) :=
          linfDist_comm _ _
        have hgap_r :
            (gap : ℝ) = linfDist (bellmanOp M kind (toRealVec tRat)) (toRealVec tRat) := by
          dsimp only [gap]
          rw [← linfDist_toRealVec, bellmanOp_toRealVec]
        linarith
      dsimp only [eps]
      rw [Rat.cast_div, Rat.cast_ofNat]
      linarith
    have hs_cube : toRealVec sRat ∈ unitCube M.NonSink := by
      rw [mem_unitCube_iff]
      intro i
      refine ⟨?_, ?_⟩
      · simpa only [toRealVec_apply] using Rat.cast_nonneg.mpr (hs i).1
      · simpa only [toRealVec_apply, Rat.cast_one] using Rat.cast_mono (K := ℝ) (hs i).2
    rw [isBORYes_iff]
    refine ⟨?_, fun ⟨n, _, hn⟩ ↦ ⟨n, by rw [iterate_bellmanOp_toRealVec, hn]⟩⟩
    rintro ⟨n, hn⟩
    by_cases hlt : n < N
    · exact ⟨n, hlt, toRealVec_inj (by rw [← iterate_bellmanOp_toRealVec, hn])⟩
    · exfalso
      have hge : N ≤ n := not_lt.mp hlt
      have hdist_lt :
          linfDist (((bellmanOp M kind)^[n]) (toRealVec sRat)) (uniqueFixedPoint M kind) <
            linfDist (toRealVec tRat) (uniqueFixedPoint M kind) :=
        (antitone_linfDist_iterate_bellmanOp_uniqueFixedPoint M hnec kind
          (toRealVec sRat) hge).trans_lt
          ((linfDist_iterate_convergenceStepBoundRat_lt M hnec kind
            heps_pos hs_cube).trans_le heps_le)
      rw [hn] at hdist_lt
      exact lt_irrefl _ hdist_lt
  exact decidable_of_iff _ hiff.symm

/-- Combined computable decision procedure for all BOR instances `(Φ, sRat, tRat)` with
`sRat ∈ [0, 1]^{S_d}` whenever either `toRealVec tRat ≠ μΦ` (`Proposition \ref{t-not-fp}`) or
`sRat` is comparable with `tRat` (`Theorem \ref{compar-decid}`). -/
def decidableIsBORYes_of_ne_or_comparable (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) {sRat tRat : M.NonSink → ℚ}
    (hs : ∀ i, sRat i ∈ Set.Icc (0 : ℚ) 1)
    (hne_or_comp : toRealVec tRat ≠ uniqueFixedPoint M kind ∨ VecComparable sRat tRat) :
    Decidable (IsBORYes M kind sRat tRat) :=
  if hfpRat : bellmanOpRat M kind tRat = tRat then
    have ht : toRealVec tRat = uniqueFixedPoint M kind := by
      apply eq_uniqueFixedPoint_of_bellmanOp_eq M hnec kind
      rw [bellmanOp_toRealVec, hfpRat]
    decidableIsBORYes_of_comparable M hnec kind ht (hne_or_comp.resolve_left (not_not.mpr ht))
  else
    have hne : toRealVec tRat ≠ uniqueFixedPoint M kind := by
      intro ht
      apply hfpRat
      apply toRealVec_inj
      rw [← bellmanOp_toRealVec, ht, bellmanOp_uniqueFixedPoint M hnec kind]
    decidableIsBORYes_of_ne_fixedPoint M hnec kind hs hne

end ArbitraryDim

end Papers.arxiv_2502_19923
