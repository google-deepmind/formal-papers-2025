module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04236.SystemI

/-! # Infinite-Play Block Induction and Twisted Separation for System I

Infinite-play analysis of Alice's System I McMullen strategy `sysIStrategy` for `x ↦ γ x mod 1`
(`2 ≤ γ`, `0 < β < 1 / 3`) from `arXiv:2512.04236v1` under standard Lean axioms.

## Main declarations

- `sysIPlayState`, `sysIPlayConstants`, `sysI_init_round_two`: Moore-machine state trajectory,
  canonical play constants `SysIConstants γ β (2 * (B 2).radius)`, and initial boundary-trim
  guarantees at round `2`.
- `sysI_block_step`: single-block transition theorem from `.atLevelStart` at level `m₀` to
  `.atLevelStart` at `nextNonTypeILevel γ m₀ (B t₀) + 1`, establishing both Case II vertex
  removal and Case III median-halving/radius-shrinking estimates.
- `sysILevelRound`, `sysILevelBall`: `0`-indexed level-start game round and starting Bob ball
  along any legal McMullen play against `sysIStrategy`.
- `sysI_statement_s1`, `sysI_lemmanoconsec2`, `sysI_statement_ih2`,
  `diam_iterate_sysILevelBall_ge_beta_mul_rho`, `sysI_statement_ih3_window`,
  `sysI_statement_ih3`, `sysI_indlemma`: level trichotomy, non-consecutive Type-II separation by
  Type-III levels, projected diameter lower bounds, bounded Type-III gaps, and combined inductive
  invariants for all levels.
- `sysI_resultprop`: uniform positive separation `δ > 0` of iterates `(systemIMap γ)^[m] x` from
  twisted targets `f m (B_start m).center` on Type-III exit balls and along `⋂ t, (B t).toSet`,
  together with `(B_start m).radius → 0` and `(B_start m).center → x`.

## Source correspondence

- `main-4.tex` (`arXiv:2512.04236v1`, Section 2.2 `secproof2`,
  `main-4.tex:345-507`): Statement 1 (`s1`), Statement 2 (`ih.2`), Statement 3 (`ih.3`), Lemma 1
  (`indlemma`), Lemma 2 (`lemmanoconsec2`), Case III projection recovery (`Iradiusproj`) and
  target separation (`Iresult!`), and Proposition 5 (`Iresultprop`).

## Formalization notes

- Branch order in Statement 2 (`sysI_statement_ih2`) and exit-ball / play-intersection scope in
  Proposition 5 (`sysI_resultprop`) follow the repaired formulations documented in
  `README.md` (`## Formalization Notes`) and witnessed in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric Set Topology
open MetricSchmidtGame McMullenGame

/-! ### Play state, initial rounds (`t = 0, 1, 2`), and global interior-ball bounds -/

/-- State trajectory of Alice's System I Moore controller along a sequence of Bob balls `B`. -/
noncomputable def sysIPlayState (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (B : ℕ → ClosedBall UnitInterval) : ℕ → SysIState γ β :=
  machineState (sysIInitState γ β) (sysIStep γ β f hγ hβ0) B

theorem sysIPlayState_def (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (B : ℕ → ClosedBall UnitInterval) :
    sysIPlayState γ β f hγ hβ0 B =
      machineState (sysIInitState γ β) (sysIStep γ β f hγ hβ0) B := by rfl

@[simp] theorem sysIPlayState_zero (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (B : ℕ → ClosedBall UnitInterval) :
    sysIPlayState γ β f hγ hβ0 B 0 = sysIInitState γ β := by
  rw [sysIPlayState_def, machineState_zero]

@[simp] theorem sysIPlayState_succ (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (B : ℕ → ClosedBall UnitInterval) (t : ℕ) :
    sysIPlayState γ β f hγ hβ0 B (t + 1) =
      (sysIStep γ β f hγ hβ0 (sysIPlayState γ β f hγ hβ0 B t) (B t)).2 := by
  rw [sysIPlayState_def, machineState_succ]

/-- Alice's move at round `t` under `sysIStrategy` in terms of `sysIStep` and `sysIPlayState`. -/
theorem playAlice_sysIStrategy (γ : ℕ) (β : ℝ) (f : ℕ → UnitInterval → UnitInterval)
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (B : ℕ → ClosedBall UnitInterval) (t : ℕ) :
    playAlice (sysIStrategy γ β f hγ hβ0) B t =
      ⟨(sysIStep γ β f hγ hβ0 (sysIPlayState γ β f hγ hβ0 B t) (B t)).1,
        β * (B t).radius⟩ := by
  rw [sysIStrategy_def, playAlice_machineStrategy, ← sysIPlayState_def]

/-- Canonical `SysIConstants γ β (2 * (B 2).radius)` selected by `sysIStrategy` upon observing
`B 2` along a legal McMullen play. -/
noncomputable def sysIPlayConstants {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    SysIConstants γ β (2 * (B 2).radius) :=
  (chooseSysIRhoExpK_of_pos hγ hβ0 (hplay.isPosBall_bob 2).radius_pos).choose

/-- At round `2` of a legal play, `chooseSysIRhoExpK` agrees with `sysIPlayConstants`. -/
theorem chooseSysIRhoExpK_eq_sysIPlayConstants {γ : ℕ} {β : ℝ}
    {f : ℕ → UnitInterval → UnitInterval} (hγ : 2 ≤ γ) (hβ0 : 0 < β)
    {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    chooseSysIRhoExpK γ β hγ hβ0 (B 2) =
      ((sysIPlayConstants hγ hβ0 hplay).rho, (sysIPlayConstants hγ hβ0 hplay).expK) :=
  (chooseSysIRhoExpK_of_pos hγ hβ0 (hplay.isPosBall_bob 2).radius_pos).choose_spec

/-- After the two preliminary boundary-trimming rounds (`t = 0, 1`), `B 2` is an `IsInteriorBall`
free of order-`0` vertices of `systemIMap (γ : ℝ)` with `β ^ 2 * (B 0).radius ≤ (B 2).radius`,
and `sysIPlayState` enters `.atLevelStart` at level `0`. -/
theorem sysI_init_round_two {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    sysIPlayState γ β f hγ hβ0 B 2 = ⟨.atLevelStart, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ ∧
      IsInteriorBall (B 2) ∧
      β ^ 2 * (B 0).radius ≤ (B 2).radius ∧
      ∀ z ∈ (B 2).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) 0 z := by
  obtain ⟨hB0, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  have hst1 : sysIPlayState γ β f hγ hβ0 B 1 = ⟨.trimOne, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ := by
    rw [sysIPlayState_succ, sysIPlayState_zero, sysIInitState_def, sysIStep_trimZero]
  have hst2 : sysIPlayState γ β f hγ hβ0 B 2 =
      ⟨.atLevelStart, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩⟩ := by
    rw [sysIPlayState_succ, hst1, sysIStep_trimOne]
  have hA0 : playAlice (sysIStrategy γ β f hγ hβ0) B 0 = ⟨unitZero, β * (B 0).radius⟩ := by
    rw [playAlice_sysIStrategy, sysIPlayState_zero, sysIInitState_def, sysIStep_trimZero]
  have hA1 : playAlice (sysIStrategy γ β f hγ hβ0) B 1 = ⟨unitOne, β * (B 1).radius⟩ := by
    rw [playAlice_sysIStrategy, hst1, sysIStep_trimOne]
  obtain ⟨hInt2, hRad2⟩ :=
    isInteriorBall_after_boundary_trim hβ0 hB0 (hA0 ▸ hBob 0) (hA1 ▸ hBob 1)
  refine ⟨hst2, hInt2, hRad2, fun z hz hv ↦ ?_⟩
  rw [isOrderVertex_iff] at hv
  have hz_pos := (hInt2.coe_mem_Ioo hz).1
  have hz_zero : (z : ℝ) = 0 := by simpa using congrArg Subtype.val hv
  linarith

private lemma isInteriorBall_of_two_le {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))
    {t : ℕ} (ht : 2 ≤ t) : IsInteriorBall (B t) :=
  (((sysI_init_round_two hγ hβ0 hplay).2.1).of_subset
    (hplay.isPosBall_bob t) (hplay.antitone_bob ht)).1

private lemma radius_le_of_two_le {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))
    {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (hle : t₁ ≤ t₂) : (B t₂).radius ≤ (B t₁).radius :=
  ((isInteriorBall_of_two_le hγ hβ0 hplay ht₁).of_subset
    (hplay.isPosBall_bob t₂) (hplay.antitone_bob hle)).2.2.2

private lemma radius_ge_pow_beta_mul {β : ℝ} (hβ0 : 0 < β)
    {B A : ℕ → ClosedBall UnitInterval} (hplay : IsLegalAbsPlay β B A) (t d : ℕ) :
    β ^ d * (B t).radius ≤ (B (t + d)).radius := by
  obtain ⟨_, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  induction d with
  | zero => simp
  | succ j ih =>
    calc β ^ (j + 1) * (B t).radius = β * (β ^ j * (B t).radius) := by ring
      _ ≤ β * (B (t + j)).radius := mul_le_mul_of_nonneg_left ih hβ0.le
      _ ≤ (B (t + j + 1)).radius := (hBob (t + j)).2.2

private lemma diam_unitInterval_le_one (S : Set UnitInterval) : Metric.diam S ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun u _ v _ ↦ ?_
  rw [dist_unitInterval_eq, abs_le]
  exact ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩

private lemma activeTargets_subset_self {β : ℝ} {P : ClosedBall UnitInterval}
    {F : Finset UnitInterval} : activeTargets β P F ⊆ F :=
  fun _ hz ↦ (mem_activeTargets_iff.mp hz).1

/-! ### Case III shrinking loop & single-block transition (`sysI_block_step`) -/

private def sysICaseIIIDone (γ : ℕ) (β : ℝ) (F : Finset UnitInterval) (m' : ℕ)
    (P : ClosedBall UnitInterval) : Prop :=
  (γ : ℝ) ^ m' * (2 * P.radius) < 1 / (γ : ℝ) ∧ activeTargets β P F = ∅

private lemma sysICaseIIIDone_iff {γ : ℕ} {β : ℝ} {F : Finset UnitInterval} {m' : ℕ}
    {P : ClosedBall UnitInterval} :
    sysICaseIIIDone γ β F m' P ↔
      (γ : ℝ) ^ m' * (2 * P.radius) < 1 / (γ : ℝ) ∧ activeTargets β P F = ∅ := .rfl

private lemma not_isOrderVertex_nextNonTypeILevel {γ : ℕ} (hγ : 2 ≤ γ) {m₀ : ℕ}
    {P : ClosedBall UnitInterval} (hP : IsInteriorBall P)
    (hFree₀ : ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m₀ z) :
    ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) (nextNonTypeILevel γ m₀ P) z := by
  obtain ⟨hm₀_le, hTypeI, _⟩ := nextNonTypeILevel_spec hγ m₀ hP
  rcases eq_or_lt_of_le hm₀_le with heq | hlt
  · rwa [← heq]
  · have hI := hTypeI (nextNonTypeILevel γ m₀ P - 1) (by omega) (by omega)
    rw [isSysITypeI_iff, show nextNonTypeILevel γ m₀ P - 1 + 1 = nextNonTypeILevel γ m₀ P
      by omega] at hI
    exact hI

private lemma sysI_init_rho_expK_eq {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))
    {t₀ m₀ ek₀ : ℕ} {rh₀ : ℝ}
    (hRk : (m₀ = 0 → t₀ = 2) ∧ (m₀ ≠ 0 → rh₀ = (sysIPlayConstants hγ hβ0 hplay).rho ∧
      ek₀ = (sysIPlayConstants hγ hβ0 hplay).expK)) :
    (if m₀ = 0 then (chooseSysIRhoExpK γ β hγ hβ0 (B t₀)).1 else rh₀) =
        (sysIPlayConstants hγ hβ0 hplay).rho ∧
      (if m₀ = 0 then (chooseSysIRhoExpK γ β hγ hβ0 (B t₀)).2 else ek₀) =
        (sysIPlayConstants hγ hβ0 hplay).expK := by
  by_cases hm0 : m₀ = 0
  · simp only [hm0, ↓reduceIte, hRk.1 hm0]
    rw [chooseSysIRhoExpK_eq_sysIPlayConstants hγ hβ0 hplay]
    exact ⟨rfl, rfl⟩
  · simp only [hm0, ↓reduceIte, (hRk.2 hm0).1, (hRk.2 hm0).2, and_self]

/-- Single-round behaviour inside Case III before `sysICaseIIIDone` holds: Alice plays
median-or-center and remains in `.caseIIIShrink F`, halving `activeTargets` and shrinking radius
once `activeTargets = ∅`. -/
private lemma sysI_caseIII_shrink_step {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))
    {t₀ m₀ ek₀ : ℕ} {rh₀ : ℝ} {hi₀ : ℕ → ClosedBall UnitInterval} (ht₀ : 2 ≤ t₀)
    (hst₀ : sysIPlayState γ β f hγ hβ0 B t₀ = ⟨.atLevelStart, m₀, rh₀, ek₀, hi₀⟩)
    (hRk : (m₀ = 0 → t₀ = 2) ∧ (m₀ ≠ 0 → rh₀ = (sysIPlayConstants hγ hβ0 hplay).rho ∧
      ek₀ = (sysIPlayConstants hγ hβ0 hplay).expK))
    (hIII_ge : (β / 2) / (γ : ℝ) ≤
      (γ : ℝ) ^ nextNonTypeILevel γ m₀ (B t₀) * (2 * (B t₀).radius)) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let m' := nextNonTypeILevel γ m₀ (B t₀)
    let hi₁ := extendHist hi₀ m₀ (B t₀)
    let F := buildSysITargets γ f hi₁ m' pSys.expK
    ∀ r : ℕ, (∀ j ≤ r, ¬ sysICaseIIIDone γ β F m' (B (t₀ + j))) →
      sysIPlayState γ β f hγ hβ0 B (t₀ + r + 1) =
        ⟨.caseIIIShrink F, m', pSys.rho, pSys.expK, hi₁⟩ ∧
      (activeTargets β (B (t₀ + r + 1)) F).card ≤
        (activeTargets β (B (t₀ + r)) F).card / 2 ∧
      (activeTargets β (B (t₀ + r)) F = ∅ →
        (B (t₀ + r + 1)).radius ≤ (1 / 2) * (B (t₀ + r)).radius) := by
  classical
  intro pSys m' hi₁ F
  obtain ⟨_, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  obtain ⟨hrho_eq, hek_eq⟩ := sysI_init_rho_expK_eq hγ hβ0 hplay hRk
  have hnot_II : ¬ ((γ : ℝ) ^ m' * (2 * (B t₀).radius) < (β / 2) / (γ : ℝ)) := not_lt.mpr hIII_ge
  have hstep0 : ¬ sysICaseIIIDone γ β F m' (B t₀) →
      sysIStep γ β f hγ hβ0 (sysIPlayState γ β f hγ hβ0 B t₀) (B t₀) =
        ((if (activeTargets β (B t₀) F).Nonempty then
            finsetMedian (B t₀).center (activeTargets β (B t₀) F) else (B t₀).center),
          ⟨.caseIIIShrink F, m', pSys.rho, pSys.expK, hi₁⟩) := by
    intro hnot0
    rw [sysICaseIIIDone_iff] at hnot0
    rw [hst₀, sysIStep_atLevelStart]
    dsimp only
    rw [hrho_eq, hek_eq]
    change (if (γ : ℝ) ^ m' * (2 * (B t₀).radius) < (β / 2) / (γ : ℝ) then _
      else if ¬ ((γ : ℝ) ^ m' * (2 * (B t₀).radius) < 1 / (γ : ℝ) ∧
        activeTargets β (B t₀) F = ∅) then _ else _) = _
    simp only [hnot_II, hnot0, not_false_eq_true, ↓reduceIte]
    rfl
  have hmed_effects : ∀ s : ℕ, 2 ≤ s →
      playAlice (sysIStrategy γ β f hγ hβ0) B s =
        ⟨if (activeTargets β (B s) F).Nonempty then
            finsetMedian (B s).center (activeTargets β (B s) F) else (B s).center,
          β * (B s).radius⟩ →
      (activeTargets β (B (s + 1)) F).card ≤ (activeTargets β (B s) F).card / 2 ∧
        (activeTargets β (B s) F = ∅ → (B (s + 1)).radius ≤ (1 / 2) * (B s).radius) := by
    intro s hs hAs
    have hInts : IsInteriorBall (B s) := isInteriorBall_of_two_le hγ hβ0 hplay hs
    have hBs_move := hAs ▸ hBob s
    refine ⟨?_, fun hemp ↦ ?_⟩
    · by_cases hne : (activeTargets β (B s) F).Nonempty
      · simp only [hne, ↓reduceIte] at hBs_move
        exact card_activeTargets_le_half hβ0 hInts F hBs_move
      · have hemp : activeTargets β (B s) F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hsub := activeTargets_subset_of_nested hβ0.le hInts (hplay.isPosBall_bob (s + 1))
          (hplay.antitone_bob (Nat.le_succ s)) F
        rw [hemp, Finset.subset_empty] at hsub
        simp [hsub, hemp]
    · have hne : ¬ (activeTargets β (B s) F).Nonempty := by simp [hemp]
      simp only [hne, ↓reduceIte] at hBs_move
      have hle := radius_le_half_of_center_move hβ0 hInts hBs_move
      exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hInts.isPosBall.radius_pos.le)
  intro r
  induction r with
  | zero =>
    intro hnot
    have hnot0 : ¬ sysICaseIIIDone γ β F m' (B t₀) := by simpa using hnot 0 le_rfl
    have hst_next : sysIPlayState γ β f hγ hβ0 B (t₀ + 1) =
        ⟨.caseIIIShrink F, m', pSys.rho, pSys.expK, hi₁⟩ := by
      rw [sysIPlayState_succ, hstep0 hnot0]
    have hA_t0 : playAlice (sysIStrategy γ β f hγ hβ0) B t₀ =
        ⟨if (activeTargets β (B t₀) F).Nonempty then
            finsetMedian (B t₀).center (activeTargets β (B t₀) F) else (B t₀).center,
          β * (B t₀).radius⟩ := by
      rw [playAlice_sysIStrategy, hstep0 hnot0]
    simpa [Nat.add_zero] using And.intro hst_next (hmed_effects t₀ ht₀ hA_t0)
  | succ j ih =>
    intro hnot
    have hprev := (ih (fun i hi ↦ hnot i (Nat.le_succ_of_le hi))).1
    have hnot_r : ¬ ((γ : ℝ) ^ m' * (2 * (B (t₀ + j + 1)).radius) < 1 / (γ : ℝ) ∧
        activeTargets β (B (t₀ + j + 1)) F = ∅) := by
      have h := hnot (j + 1) le_rfl
      rwa [sysICaseIIIDone_iff, show t₀ + (j + 1) = t₀ + j + 1 by omega] at h
    have hstep_r : sysIStep γ β f hγ hβ0
        (sysIPlayState γ β f hγ hβ0 B (t₀ + (j + 1))) (B (t₀ + (j + 1))) =
        ((if (activeTargets β (B (t₀ + (j + 1))) F).Nonempty then
            finsetMedian (B (t₀ + (j + 1))).center (activeTargets β (B (t₀ + (j + 1))) F)
          else (B (t₀ + (j + 1))).center),
          ⟨.caseIIIShrink F, m', pSys.rho, pSys.expK, hi₁⟩) := by
      rw [show t₀ + (j + 1) = t₀ + j + 1 by omega, hprev, sysIStep_caseIIIShrink]
      dsimp only
      simp only [hnot_r, not_false_eq_true, ↓reduceIte]
    have hst_next : sysIPlayState γ β f hγ hβ0 B (t₀ + (j + 1) + 1) =
        ⟨.caseIIIShrink F, m', pSys.rho, pSys.expK, hi₁⟩ := by
      rw [sysIPlayState_succ, hstep_r]
    have hA_r : playAlice (sysIStrategy γ β f hγ hβ0) B (t₀ + (j + 1)) =
        ⟨if (activeTargets β (B (t₀ + (j + 1))) F).Nonempty then
            finsetMedian (B (t₀ + (j + 1))).center (activeTargets β (B (t₀ + (j + 1))) F)
          else (B (t₀ + (j + 1))).center,
          β * (B (t₀ + (j + 1))).radius⟩ := by
      rw [playAlice_sysIStrategy, hstep_r]
    exact ⟨hst_next, hmed_effects (t₀ + (j + 1)) (by omega) hA_r⟩

/-- Single-block transition theorem for System I: starting in `.atLevelStart` at round `t₀ ≥ 2`
and level `m₀` on an order-`m₀` vertex-free ball `B t₀`, Alice fast-forwards past Type-I levels to
`m' = nextNonTypeILevel γ m₀ (B t₀)` and returns to `.atLevelStart` at level `m' + 1` at some
round `t₁ > t₀` with an order-`(m' + 1)` vertex-free ball `B t₁` satisfying the Case II vertex
removal or Case III projected diameter and backward target-separation bounds. -/
theorem sysI_block_step {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))
    {t₀ m₀ ek₀ : ℕ} {rh₀ : ℝ} {hi₀ : ℕ → ClosedBall UnitInterval} (ht₀ : 2 ≤ t₀)
    (hst₀ : sysIPlayState γ β f hγ hβ0 B t₀ = ⟨.atLevelStart, m₀, rh₀, ek₀, hi₀⟩)
    (hFree₀ : ∀ z ∈ (B t₀).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m₀ z)
    (hRk : (m₀ = 0 → t₀ = 2) ∧ (m₀ ≠ 0 → rh₀ = (sysIPlayConstants hγ hβ0 hplay).rho ∧
      ek₀ = (sysIPlayConstants hγ hβ0 hplay).expK)) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let m' := nextNonTypeILevel γ m₀ (B t₀)
    let hi₁ := extendHist hi₀ m₀ (B t₀)
    ∃ t₁ : ℕ, t₀ < t₁ ∧
      sysIPlayState γ β f hγ hβ0 B t₁ = ⟨.atLevelStart, m' + 1, pSys.rho, pSys.expK, hi₁⟩ ∧
      (IsInteriorBall (B t₁) ∧ (B t₁).toSet ⊆ (B t₀).toSet) ∧
      (∀ z ∈ (B t₁).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) (m' + 1) z) ∧
      ((γ : ℝ) ^ m' * (2 * (B t₀).radius) < (β / 2) / (γ : ℝ) →
        IsSysITypeII γ β m' (B t₀) ∧ t₁ = t₀ + 1 ∧ β * (B t₀).radius ≤ (B t₁).radius ∧
        ∃ v ∈ (B t₀).toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m' + 1) v ∧
          playAlice (sysIStrategy γ β f hγ hβ0) B t₀ = ⟨v, β * (B t₀).radius⟩) ∧
      ((β / 2) / (γ : ℝ) ≤ (γ : ℝ) ^ m' * (2 * (B t₀).radius) →
        IsSysITypeIII γ β m' (B t₀) ∧
        pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m' + 1] '' (B t₁).toSet) ∧
        2 * (B t₁).radius < 1 / (γ : ℝ) ^ (m' + 1) ∧
        ∀ j ∈ Finset.Icc (m' + 1 - 2 ^ pSys.expK) m',
          IsInteriorBall (hi₁ j) →
          (∀ z ∈ (hi₁ j).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) j z) →
          ∀ x ∈ (B t₁).toSet, x ∈ (hi₁ j).toSet →
            (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ (m' - j) ≤
              dist ((systemIMap (γ : ℝ))^[j] x) (f j (hi₁ j).center)) := by
  classical
  intro pSys m' hi₁
  obtain ⟨_, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  have hγ1 : 1 ≤ γ := by omega
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ1
  have hInt₀ : IsInteriorBall (B t₀) := isInteriorBall_of_two_le hγ hβ0 hplay ht₀
  have hFree_m' : ∀ z ∈ (B t₀).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m' z :=
    not_isOrderVertex_nextNonTypeILevel hγ hInt₀ hFree₀
  obtain ⟨_, _, hex_v⟩ := nextNonTypeILevel_spec hγ m₀ hInt₀
  have hdiam_m' := diam_image_iterate_systemIMap hγ1 hInt₀ hFree_m'
  obtain ⟨hrho_eq, hek_eq⟩ := sysI_init_rho_expK_eq hγ hβ0 hplay hRk
  have hclear_vertex : ∀ s : ℕ, 2 ≤ s →
      (γ : ℝ) ^ (m' + 1) * (2 * (B s).radius) < 1 →
      playAlice (sysIStrategy γ β f hγ hβ0) B s =
        ⟨pickOrderVertexOrCenter γ (m' + 1) (B s), β * (B s).radius⟩ →
      ∀ z ∈ (B (s + 1)).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) (m' + 1) z := by
    intro s hs hlt1 hAs z hz hv
    have hInts : IsInteriorBall (B s) := isInteriorBall_of_two_le hγ hβ0 hplay hs
    have hBs_move := hAs ▸ hBob s
    have hz_in_Bs : z ∈ (B s).toSet := (hBs_move.2.1 hz).1
    obtain ⟨hp_mem, hp_v⟩ := pickOrderVertexOrCenter_spec hz_in_Bs hv
    have heq := subsingleton_orderVertices_of_diam_lt hγ1 hInts hlt1 hz_in_Bs hp_mem hv hp_v
    exact (hBs_move.2.1 hz).2
      (heq ▸ ClosedBall.center_mem_toSet (mul_pos hβ0 hInts.isPosBall.radius_pos).le)
  by_cases hII : (γ : ℝ) ^ m' * (2 * (B t₀).radius) < (β / 2) / (γ : ℝ)
  · have hstep_II : sysIStep γ β f hγ hβ0 (sysIPlayState γ β f hγ hβ0 B t₀) (B t₀) =
        (pickOrderVertexOrCenter γ (m' + 1) (B t₀),
          ⟨.atLevelStart, m' + 1, pSys.rho, pSys.expK, hi₁⟩) := by
      rw [hst₀, sysIStep_atLevelStart]; dsimp only; rw [hrho_eq, hek_eq]
      change (if (γ : ℝ) ^ m' * (2 * (B t₀).radius) < (β / 2) / (γ : ℝ) then _ else _) = _
      simp only [hII, ↓reduceIte]; rfl
    have hA_t0 : playAlice (sysIStrategy γ β f hγ hβ0) B t₀ =
        ⟨pickOrderVertexOrCenter γ (m' + 1) (B t₀), β * (B t₀).radius⟩ := by
      rw [playAlice_sysIStrategy, hstep_II]
    have hlt1 : (γ : ℝ) ^ (m' + 1) * (2 * (B t₀).radius) < 1 := by
      rw [pow_succ', mul_assoc]
      have hmul := mul_lt_mul_of_pos_left hII hγ_pos
      rw [mul_div_cancel₀ _ hγ_pos.ne'] at hmul; linarith
    obtain ⟨z₀, hz₀_mem, hz₀_v⟩ := hex_v
    obtain ⟨hv_mem, hv_vert⟩ := pickOrderVertexOrCenter_spec hz₀_mem hz₀_v
    have hTypeII : IsSysITypeII γ β m' (B t₀) := isSysITypeII_iff.mpr
      ⟨hFree_m', ⟨z₀, ⟨hz₀_mem, hz₀_v⟩, fun z ⟨hz_mem, hz_v⟩ ↦
        subsingleton_orderVertices_of_diam_lt hγ1 hInt₀ hlt1 hz_mem hz₀_mem hz_v hz₀_v⟩,
        hdiam_m'.symm ▸ hII⟩
    refine ⟨t₀ + 1, Nat.lt_succ_self t₀, ?_, ?_, hclear_vertex t₀ ht₀ hlt1 hA_t0, ?_,
      fun hge ↦ absurd hII (not_lt.mpr hge)⟩
    · rw [sysIPlayState_succ, hstep_II]
    · exact ⟨isInteriorBall_of_two_le hγ hβ0 hplay (by omega),
        hplay.antitone_bob (Nat.le_succ t₀)⟩
    · exact fun _ ↦ ⟨hTypeII, rfl, (hBob t₀).2.2, pickOrderVertexOrCenter γ (m' + 1) (B t₀),
        hv_mem, hv_vert, hA_t0⟩
  · have hIII_ge : (β / 2) / (γ : ℝ) ≤ (γ : ℝ) ^ m' * (2 * (B t₀).radius) := not_lt.mp hII
    have hTypeIII : IsSysITypeIII γ β m' (B t₀) :=
      isSysITypeIII_iff.mpr ⟨hFree_m', hex_v, hdiam_m'.symm ▸ hIII_ge⟩
    set F := buildSysITargets γ f hi₁ m' pSys.expK
    have hloop := sysI_caseIII_shrink_step hγ hβ0 hplay ht₀ hst₀ hRk hIII_ge
    have hex_done : ∃ r : ℕ, sysICaseIIIDone γ β F m' (B (t₀ + r)) := by
      by_contra hnever
      push Not at hnever
      let K := pSys.expK + 1
      have hcard_zero : (activeTargets β (B (t₀ + K)) F).card = 0 := by
        refine eq_zero_of_halving_steps (c := fun r ↦ (activeTargets β (B (t₀ + r)) F).card)
          (K := K) (fun r _ ↦ ?_) ?_
        · simpa [Nat.add_assoc] using (hloop r (fun j _ ↦ hnever j)).2.1
        · exact (Finset.card_le_card activeTargets_subset_self).trans_lt
            (card_buildSysITargets_lt γ f hi₁ m' pSys.expK)
      have hemp_K : activeTargets β (B (t₀ + K)) F = ∅ := Finset.card_eq_zero.mp hcard_zero
      have hemp_after : ∀ s : ℕ, activeTargets β (B (t₀ + K + s)) F = ∅ := fun s ↦ by
        have hsub := activeTargets_subset_of_nested hβ0.le
          (isInteriorBall_of_two_le hγ hβ0 hplay (by omega : 2 ≤ t₀ + K))
          (hplay.isPosBall_bob (t₀ + K + s)) (hplay.antitone_bob (by omega)) F
        rwa [hemp_K, Finset.subset_empty] at hsub
      have hrad_shrink : ∀ s : ℕ,
          (B (t₀ + K + s)).radius ≤ (1 / 2) ^ s * (B (t₀ + K)).radius := fun s ↦ by
        induction s with
        | zero => simp
        | succ u ihu =>
          have hstep_u := (hloop (K + u) (fun j _ ↦ hnever j)).2.2
          have hemp_u : activeTargets β (B (t₀ + (K + u))) F = ∅ := by
            simpa [Nat.add_assoc] using hemp_after u
          have h1 : (B (t₀ + K + (u + 1))).radius ≤ (1 / 2) * (B (t₀ + K + u)).radius := by
            simpa [Nat.add_assoc] using hstep_u hemp_u
          calc (B (t₀ + K + (u + 1))).radius ≤ (1 / 2) * (B (t₀ + K + u)).radius := h1
            _ ≤ (1 / 2) * ((1 / 2) ^ u * (B (t₀ + K)).radius) :=
                mul_le_mul_of_nonneg_left ihu (by norm_num)
            _ = (1 / 2) ^ (u + 1) * (B (t₀ + K)).radius := by rw [pow_succ']; ring
      obtain ⟨S, hS⟩ := exists_nat_gt ((γ : ℝ) ^ (m' + 1))
      have hpowS : (γ : ℝ) ^ (m' + 1) < (2 : ℝ) ^ S :=
        hS.trans_le (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
      obtain ⟨_, hKL, hKR⟩ :=
        isInteriorBall_iff.mp (isInteriorBall_of_two_le hγ hβ0 hplay (by omega : 2 ≤ t₀ + K))
      have h2rK_lt1 : 2 * (B (t₀ + K)).radius < 1 := by
        have := ballRight_sub_ballLeft (B (t₀ + K)); linarith
      have hrad_lt : (γ : ℝ) ^ m' * (2 * (B (t₀ + (K + S))).radius) < 1 / (γ : ℝ) := by
        have hleS : (B (t₀ + (K + S))).radius ≤ (1 / 2) ^ S * (B (t₀ + K)).radius := by
          simpa [Nat.add_assoc] using hrad_shrink S
        have hγm_pos : 0 < (γ : ℝ) ^ m' := pow_pos hγ_pos m'
        calc (γ : ℝ) ^ m' * (2 * (B (t₀ + (K + S))).radius)
            ≤ (γ : ℝ) ^ m' * (2 * ((1 / 2) ^ S * (B (t₀ + K)).radius)) :=
              mul_le_mul_of_nonneg_left (by linarith) hγm_pos.le
          _ < (γ : ℝ) ^ m' * ((1 / 2) ^ S * 1) :=
              mul_lt_mul_of_pos_left (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) S])
                hγm_pos
          _ = (γ : ℝ) ^ m' / (2 : ℝ) ^ S := by rw [mul_one, one_div, inv_pow, div_eq_mul_inv]
          _ < 1 / (γ : ℝ) := by
              rw [div_lt_div_iff₀ (by positivity) hγ_pos, one_mul, ← pow_succ]; exact hpowS
      have hemp_S : activeTargets β (B (t₀ + (K + S))) F = ∅ := by
        simpa [Nat.add_assoc] using hemp_after S
      exact hnever (K + S) ⟨hrad_lt, hemp_S⟩
    let H := Nat.find hex_done
    obtain ⟨hRad_H, hAct_H⟩ :
        (γ : ℝ) ^ m' * (2 * (B (t₀ + H)).radius) < 1 / (γ : ℝ) ∧
          activeTargets β (B (t₀ + H)) F = ∅ :=
      sysICaseIIIDone_iff.mp (Nat.find_spec hex_done)
    have hmin_H : ∀ r < H, ¬ sysICaseIIIDone γ β F m' (B (t₀ + r)) :=
      fun r hr ↦ Nat.find_min hex_done hr
    have hex_rad : ∃ ℓ : ℕ, (γ : ℝ) ^ m' * (2 * (B (t₀ + ℓ)).radius) < 1 / (γ : ℝ) :=
      ⟨H, hRad_H⟩
    let L := Nat.find hex_rad
    have hL_le_H : L ≤ H := Nat.find_min' hex_rad hRad_H
    have hL_spec : (γ : ℝ) ^ m' * (2 * (B (t₀ + L)).radius) < 1 / (γ : ℝ) :=
      Nat.find_spec hex_rad
    have hHL_bound : H - L ≤ pSys.expK + 1 := by
      by_contra hgt
      push Not at hgt
      let K := pSys.expK + 1
      have hcard0 : (activeTargets β (B (t₀ + L + K)) F).card = 0 := by
        refine eq_zero_of_halving_steps (c := fun j ↦ (activeTargets β (B (t₀ + L + j)) F).card)
          (K := K) (fun j hj ↦ ?_) ?_
        · simpa [Nat.add_assoc] using (hloop (L + j) (fun i hi ↦ hmin_H i (by omega))).2.1
        · exact (Finset.card_le_card activeTargets_subset_self).trans_lt
            (card_buildSysITargets_lt γ f hi₁ m' pSys.expK)
      have hemp_LK : activeTargets β (B (t₀ + (L + K))) F = ∅ := by
        simpa [Nat.add_assoc] using Finset.card_eq_zero.mp hcard0
      have hrad_LK : (γ : ℝ) ^ m' * (2 * (B (t₀ + (L + K))).radius) < 1 / (γ : ℝ) := by
        have hle_r := radius_le_of_two_le hγ hβ0 hplay (by omega : 2 ≤ t₀ + L)
          (by omega : t₀ + L ≤ t₀ + (L + K))
        exact (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hγ_pos.le m')).trans_lt hL_spec
      exact hmin_H (L + K) (by omega) ⟨hrad_LK, hemp_LK⟩
    have hRad_H_ge : (β ^ (pSys.expK + 2) / 2) / (γ : ℝ) ≤
        (γ : ℝ) ^ m' * (2 * (B (t₀ + H)).radius) := by
      have hγm_nn : 0 ≤ (γ : ℝ) ^ m' := pow_nonneg hγ_pos.le m'
      rcases Nat.eq_zero_or_pos L with hL0 | hLpos
      · have hpow_le : β ^ (pSys.expK + 1) ≤ β ^ H :=
          pow_le_pow_of_le_one hβ0.le (by linarith) (by omega)
        have hrad_ge := radius_ge_pow_beta_mul hβ0 hplay t₀ H
        calc (β ^ (pSys.expK + 2) / 2) / (γ : ℝ)
            = β ^ (pSys.expK + 1) * ((β / 2) / (γ : ℝ)) := by ring
          _ ≤ β ^ H * ((γ : ℝ) ^ m' * (2 * (B t₀).radius)) :=
              mul_le_mul hpow_le hIII_ge (by positivity) (by positivity)
          _ = (γ : ℝ) ^ m' * (2 * (β ^ H * (B t₀).radius)) := by ring
          _ ≤ (γ : ℝ) ^ m' * (2 * (B (t₀ + H)).radius) :=
              mul_le_mul_of_nonneg_left (by linarith) hγm_nn
      · let d := H - (L - 1)
        have hpow_le : β ^ (pSys.expK + 2) ≤ β ^ d :=
          pow_le_pow_of_le_one hβ0.le (by linarith) (by omega)
        have hnot_prev : 1 / (γ : ℝ) ≤ (γ : ℝ) ^ m' * (2 * (B (t₀ + (L - 1))).radius) :=
          not_lt.mp (Nat.find_min hex_rad (by omega : L - 1 < L))
        have hrad_ge : β ^ d * (B (t₀ + (L - 1))).radius ≤ (B (t₀ + H)).radius := by
          have h := radius_ge_pow_beta_mul hβ0 hplay (t₀ + (L - 1)) d
          rwa [show t₀ + (L - 1) + d = t₀ + H by omega] at h
        have hhalf_le : (β ^ (pSys.expK + 2) / 2) / (γ : ℝ) ≤
            β ^ (pSys.expK + 2) * (1 / (γ : ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (by linarith [pow_pos hβ0 (pSys.expK + 2)])
            (by positivity)
        calc (β ^ (pSys.expK + 2) / 2) / (γ : ℝ)
            ≤ β ^ (pSys.expK + 2) * (1 / (γ : ℝ)) := hhalf_le
          _ ≤ β ^ d * ((γ : ℝ) ^ m' * (2 * (B (t₀ + (L - 1))).radius)) :=
              mul_le_mul hpow_le hnot_prev (by positivity) (by positivity)
          _ = (γ : ℝ) ^ m' * (2 * (β ^ d * (B (t₀ + (L - 1))).radius)) := by ring
          _ ≤ (γ : ℝ) ^ m' * (2 * (B (t₀ + H)).radius) :=
              mul_le_mul_of_nonneg_left (by linarith) hγm_nn
    have hstep_H : sysIStep γ β f hγ hβ0
        (sysIPlayState γ β f hγ hβ0 B (t₀ + H)) (B (t₀ + H)) =
        (pickOrderVertexOrCenter γ (m' + 1) (B (t₀ + H)),
          ⟨.atLevelStart, m' + 1, pSys.rho, pSys.expK, hi₁⟩) := by
      rcases Nat.eq_zero_or_pos H with hH0 | hHpos
      · have hRad0 : (γ : ℝ) ^ m' * (2 * (B t₀).radius) < 1 / (γ : ℝ) := by
          simpa [hH0] using hRad_H
        have hAct0 : activeTargets β (B t₀) F = ∅ := by simpa [hH0] using hAct_H
        rw [hH0, Nat.add_zero, hst₀, sysIStep_atLevelStart]; dsimp only; rw [hrho_eq, hek_eq]
        change (if (γ : ℝ) ^ m' * (2 * (B t₀).radius) < (β / 2) / (γ : ℝ) then _
          else if ¬ ((γ : ℝ) ^ m' * (2 * (B t₀).radius) < 1 / (γ : ℝ) ∧
            activeTargets β (B t₀) F = ∅) then _ else _) = _
        simp only [hII, hRad0, hAct0, and_self, not_true_eq_false, ↓reduceIte]; rfl
      · obtain ⟨H', hH'⟩ := Nat.exists_eq_add_of_le' hHpos
        have hst_H := (hloop H' (fun j hj ↦ hmin_H j (by omega))).1
        have hRad' : (γ : ℝ) ^ m' * (2 * (B (t₀ + H' + 1)).radius) < 1 / (γ : ℝ) := by
          rwa [show t₀ + H' + 1 = t₀ + H by omega]
        have hAct' : activeTargets β (B (t₀ + H' + 1)) F = ∅ := by
          rwa [show t₀ + H' + 1 = t₀ + H by omega]
        rw [show t₀ + H = t₀ + H' + 1 by omega, hst_H, sysIStep_caseIIIShrink]
        change (if ¬ ((γ : ℝ) ^ m' * (2 * (B (t₀ + H' + 1)).radius) < 1 / (γ : ℝ) ∧
            activeTargets β (B (t₀ + H' + 1)) F = ∅) then _ else _) = _
        simp only [hRad', hAct', and_self, not_true_eq_false, ↓reduceIte]; rfl
    let t₁ := t₀ + H + 1
    have hA_H : playAlice (sysIStrategy γ β f hγ hβ0) B (t₀ + H) =
        ⟨pickOrderVertexOrCenter γ (m' + 1) (B (t₀ + H)), β * (B (t₀ + H)).radius⟩ := by
      rw [playAlice_sysIStrategy, hstep_H]
    have hlt1_H : (γ : ℝ) ^ (m' + 1) * (2 * (B (t₀ + H)).radius) < 1 := by
      rw [pow_succ', mul_assoc]
      have hmul := mul_lt_mul_of_pos_left hRad_H hγ_pos
      rwa [mul_one_div_cancel hγ_pos.ne'] at hmul
    have hFree_t1 : ∀ z ∈ (B t₁).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) (m' + 1) z :=
      hclear_vertex (t₀ + H) (by omega) hlt1_H hA_H
    have hInt_t1 : IsInteriorBall (B t₁) := isInteriorBall_of_two_le hγ hβ0 hplay (by omega)
    refine ⟨t₁, by omega, ?_, ⟨hInt_t1, hplay.antitone_bob (by omega)⟩, hFree_t1,
      fun hlt ↦ absurd hlt hII, fun _ ↦ ⟨hTypeIII, ?_, ?_, ?_⟩⟩
    · rw [sysIPlayState_succ, hstep_H]
    · rw [diam_image_iterate_systemIMap hγ1 hInt_t1 hFree_t1]
      have hrad_t1 : β * (B (t₀ + H)).radius ≤ (B t₁).radius := (hBob (t₀ + H)).2.2
      calc pSys.rho ≤ β ^ (pSys.expK + 3) / 2 := pSys.proj_bound
        _ = β * (γ : ℝ) * ((β ^ (pSys.expK + 2) / 2) / (γ : ℝ)) := by
            field_simp [hγ_pos.ne']; ring
        _ ≤ β * (γ : ℝ) * ((γ : ℝ) ^ m' * (2 * (B (t₀ + H)).radius)) :=
            mul_le_mul_of_nonneg_left hRad_H_ge (by positivity)
        _ = (γ : ℝ) ^ (m' + 1) * (2 * (β * (B (t₀ + H)).radius)) := by rw [pow_succ']; ring
        _ ≤ (γ : ℝ) ^ (m' + 1) * (2 * (B t₁).radius) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hγ_pos.le (m' + 1))
    · have hle_t1 := radius_le_of_two_le hγ hβ0 hplay (by omega : 2 ≤ t₀ + H)
        (by omega : t₀ + H ≤ t₁)
      have hlt_H_div := (lt_div_iff₀' (pow_pos hγ_pos (m' + 1))).mpr hlt1_H
      linarith
    · intro j hj hInt_j hFree_j x hx_t1 hx_j
      have hj_le : j ≤ m' := (Finset.mem_Icc.mp hj).2
      have hz_mem : sysIClampPoint γ j (hi₁ j) (f j (hi₁ j).center) ∈ F :=
        mem_buildSysITargets_of_mem_Icc f hi₁ hj
      have hx_tH : x ∈ (B (t₀ + H)).toSet := hplay.antitone_bob (by omega) hx_t1
      have hInt_tH := isInteriorBall_of_two_le hγ hβ0 hplay (by omega : 2 ≤ t₀ + H)
      have hdist_gt :=
        dist_gt_of_activeTargets_empty hβ0 hInt_tH.isPosBall.radius_pos hAct_H hz_mem hx_tH
      have hclamp :=
        (sysIClampPoint_mem_and_bound hγ1 hInt_j hFree_j (f j (hi₁ j).center)).2 x hx_j
      have hrad_tH_ge : (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ m' ≤
          (β / 2) * (B (t₀ + H)).radius := by
        rw [div_le_iff₀' (pow_pos hγ_pos m'),
          show (γ : ℝ) ^ m' * ((β / 2) * (B (t₀ + H)).radius) =
            (β / 4) * ((γ : ℝ) ^ m' * (2 * (B (t₀ + H)).radius)) by ring]
        calc β ^ (pSys.expK + 3) / (8 * (γ : ℝ))
            = (β / 4) * ((β ^ (pSys.expK + 2) / 2) / (γ : ℝ)) := by ring
          _ ≤ (β / 4) * ((γ : ℝ) ^ m' * (2 * (B (t₀ + H)).radius)) :=
              mul_le_mul_of_nonneg_left hRad_H_ge (by positivity)
      have hpow_split : (γ : ℝ) ^ m' = (γ : ℝ) ^ j * (γ : ℝ) ^ (m' - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      have hγj_nn : 0 ≤ (γ : ℝ) ^ j := pow_nonneg hγ_pos.le j
      calc (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ (m' - j)
          = (γ : ℝ) ^ j * ((β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ m') := by
              rw [hpow_split]; field_simp [pow_ne_zero j hγ_pos.ne']
        _ ≤ (γ : ℝ) ^ j * ((β / 2) * (B (t₀ + H)).radius) :=
            mul_le_mul_of_nonneg_left hrad_tH_ge hγj_nn
        _ ≤ (γ : ℝ) ^ j * dist x (sysIClampPoint γ j (hi₁ j) (f j (hi₁ j).center)) :=
            mul_le_mul_of_nonneg_left hdist_gt.le hγj_nn
        _ ≤ dist ((systemIMap (γ : ℝ))^[j] x) (f j (hi₁ j).center) := hclamp

/-! ### Block sequence & level-indexed starting schedule (`sysILevelRound`, `sysILevelBall`) -/

section BlockSchedule

variable {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
  (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
  (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))

private def IsSysIBlockStart (t m : ℕ) (rh : ℝ) (ek : ℕ)
    (hi : ℕ → ClosedBall UnitInterval) : Prop :=
  2 ≤ t ∧
    sysIPlayState γ β f hγ hβ0 B t = ⟨.atLevelStart, m, rh, ek, hi⟩ ∧
    (∀ z ∈ (B t).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z) ∧
    ((m = 0 → t = 2) ∧ (m ≠ 0 → rh = (sysIPlayConstants hγ hβ0 hplay).rho ∧
      ek = (sysIPlayConstants hγ hβ0 hplay).expK))

private noncomputable def sysIBlockSeq :
    ℕ → { q : ℕ × ℕ × ℝ × ℕ × (ℕ → ClosedBall UnitInterval) //
      IsSysIBlockStart hγ hβ0 hplay q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 }
  | 0 =>
    ⟨(2, 0, 1, 0, fun _ ↦ ⟨unitZero, 1⟩),
      let h0 := sysI_init_round_two hγ hβ0 hplay
      ⟨le_rfl, h0.1, h0.2.2.2, ⟨fun _ ↦ rfl, fun hne ↦ absurd rfl hne⟩⟩⟩
  | b + 1 =>
    let prev := sysIBlockSeq b
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let m' := nextNonTypeILevel γ prev.1.2.1 (B prev.1.1)
    let hi₁ := extendHist prev.1.2.2.2.2 prev.1.2.1 (B prev.1.1)
    let hstep := sysI_block_step hγ hβ0 hβ1 hplay prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2
    have ht₁ := hstep.choose_spec
    ⟨(hstep.choose, m' + 1, pSys.rho, pSys.expK, hi₁),
      ⟨prev.2.1.trans (Nat.le_of_lt ht₁.1), ht₁.2.1, ht₁.2.2.2.1,
        ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero m'), fun _ ↦ ⟨rfl, rfl⟩⟩⟩⟩

private noncomputable def sysIBlockRound (b : ℕ) : ℕ :=
  (sysIBlockSeq hγ hβ0 hβ1 hplay b).1.1

private noncomputable def sysIBlockLevel (b : ℕ) : ℕ :=
  (sysIBlockSeq hγ hβ0 hβ1 hplay b).1.2.1

private noncomputable def sysIBlockHist (b : ℕ) : ℕ → ClosedBall UnitInterval :=
  (sysIBlockSeq hγ hβ0 hβ1 hplay b).1.2.2.2.2

private lemma sysIBlockRound_two_le (b : ℕ) : 2 ≤ sysIBlockRound hγ hβ0 hβ1 hplay b :=
  (sysIBlockSeq hγ hβ0 hβ1 hplay b).2.1

private lemma sysIBlockRound_vertexFree (b : ℕ) :
    ∀ z ∈ (B (sysIBlockRound hγ hβ0 hβ1 hplay b)).toSet,
      ¬ IsOrderVertex (systemIMap (γ : ℝ)) (sysIBlockLevel hγ hβ0 hβ1 hplay b) z :=
  (sysIBlockSeq hγ hβ0 hβ1 hplay b).2.2.2.1

private lemma sysIBlockLevel_zero : sysIBlockLevel hγ hβ0 hβ1 hplay 0 = 0 := rfl
private lemma sysIBlockRound_zero : sysIBlockRound hγ hβ0 hβ1 hplay 0 = 2 := rfl

private lemma sysIBlockLevel_succ (b : ℕ) :
    sysIBlockLevel hγ hβ0 hβ1 hplay (b + 1) =
      nextNonTypeILevel γ (sysIBlockLevel hγ hβ0 hβ1 hplay b)
        (B (sysIBlockRound hγ hβ0 hβ1 hplay b)) + 1 := rfl

private lemma sysIBlockHist_succ (b : ℕ) :
    sysIBlockHist hγ hβ0 hβ1 hplay (b + 1) =
      extendHist (sysIBlockHist hγ hβ0 hβ1 hplay b)
        (sysIBlockLevel hγ hβ0 hβ1 hplay b) (B (sysIBlockRound hγ hβ0 hβ1 hplay b)) := rfl

private lemma sysIBlock_step_spec (b : ℕ) :
    let t₀ := sysIBlockRound hγ hβ0 hβ1 hplay b
    let m₀ := sysIBlockLevel hγ hβ0 hβ1 hplay b
    let t₁ := sysIBlockRound hγ hβ0 hβ1 hplay (b + 1)
    let hi₁ := sysIBlockHist hγ hβ0 hβ1 hplay (b + 1)
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let m' := nextNonTypeILevel γ m₀ (B t₀)
    t₀ < t₁ ∧
      ((γ : ℝ) ^ m' * (2 * (B t₀).radius) < (β / 2) / (γ : ℝ) →
        IsSysITypeII γ β m' (B t₀) ∧ t₁ = t₀ + 1 ∧ β * (B t₀).radius ≤ (B t₁).radius ∧
        ∃ v ∈ (B t₀).toSet, IsOrderVertex (systemIMap (γ : ℝ)) (m' + 1) v ∧
          playAlice (sysIStrategy γ β f hγ hβ0) B t₀ = ⟨v, β * (B t₀).radius⟩) ∧
      ((β / 2) / (γ : ℝ) ≤ (γ : ℝ) ^ m' * (2 * (B t₀).radius) →
        IsSysITypeIII γ β m' (B t₀) ∧
        pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m' + 1] '' (B t₁).toSet) ∧
        2 * (B t₁).radius < 1 / (γ : ℝ) ^ (m' + 1) ∧
        ∀ j ∈ Finset.Icc (m' + 1 - 2 ^ pSys.expK) m',
          IsInteriorBall (hi₁ j) →
          (∀ z ∈ (hi₁ j).toSet, ¬ IsOrderVertex (systemIMap (γ : ℝ)) j z) →
          ∀ x ∈ (B t₁).toSet, x ∈ (hi₁ j).toSet →
            (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ (m' - j) ≤
              dist ((systemIMap (γ : ℝ))^[j] x) (f j (hi₁ j).center)) := by
  let prev := sysIBlockSeq hγ hβ0 hβ1 hplay b
  have h := (sysI_block_step hγ hβ0 hβ1 hplay prev.2.1 prev.2.2.1 prev.2.2.2.1
    prev.2.2.2.2).choose_spec
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private lemma strictMono_sysIBlockLevel : StrictMono (sysIBlockLevel hγ hβ0 hβ1 hplay) := by
  refine strictMono_nat_of_lt_succ fun b ↦ ?_
  rw [sysIBlockLevel_succ]
  have hInt := isInteriorBall_of_two_le hγ hβ0 hplay (sysIBlockRound_two_le hγ hβ0 hβ1 hplay b)
  exact Nat.lt_succ_of_le
    (nextNonTypeILevel_spec hγ (sysIBlockLevel hγ hβ0 hβ1 hplay b) hInt).1

private lemma strictMono_sysIBlockRound : StrictMono (sysIBlockRound hγ hβ0 hβ1 hplay) :=
  strictMono_nat_of_lt_succ fun b ↦ (sysIBlock_step_spec hγ hβ0 hβ1 hplay b).1

private lemma exists_lt_sysIBlockLevel_succ (m : ℕ) :
    ∃ b : ℕ, m < sysIBlockLevel hγ hβ0 hβ1 hplay (b + 1) :=
  ⟨m, (Nat.lt_succ_self m).trans_le ((strictMono_sysIBlockLevel hγ hβ0 hβ1 hplay).id_le (m + 1))⟩

private noncomputable def sysILevelBlock (m : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lt_sysIBlockLevel_succ hγ hβ0 hβ1 hplay m)

private lemma sysILevelBlock_spec (m : ℕ) :
    sysIBlockLevel hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay m) ≤ m ∧
      m < sysIBlockLevel hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay m + 1) := by
  classical
  set hex := exists_lt_sysIBlockLevel_succ hγ hβ0 hβ1 hplay m
  refine ⟨?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · change sysIBlockLevel hγ hβ0 hβ1 hplay (Nat.find hex) ≤ m
    rw [h0, sysIBlockLevel_zero]; exact Nat.zero_le m
  · obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hpos
    have hmin := Nat.find_min hex (show b' < Nat.find hex by omega)
    change sysIBlockLevel hγ hβ0 hβ1 hplay (Nat.find hex) ≤ m
    rw [hb']; exact not_lt.mp hmin

private lemma sysILevelBlock_eq_iff {m b : ℕ} :
    sysILevelBlock hγ hβ0 hβ1 hplay m = b ↔
      sysIBlockLevel hγ hβ0 hβ1 hplay b ≤ m ∧ m < sysIBlockLevel hγ hβ0 hβ1 hplay (b + 1) := by
  have hsm := (strictMono_sysIBlockLevel hγ hβ0 hβ1 hplay).monotone
  obtain ⟨hlo, hhi⟩ := sysILevelBlock_spec hγ hβ0 hβ1 hplay m
  set b₀ := sysILevelBlock hγ hβ0 hβ1 hplay m
  refine ⟨fun h ↦ h ▸ ⟨hlo, hhi⟩, fun ⟨hb_lo, hb_hi⟩ ↦ ?_⟩
  rcases lt_trichotomy b₀ b with hlt | rfl | hgt
  · exact absurd (hb_lo.trans' (hsm (Nat.succ_le_of_lt hlt))) (not_le.mpr hhi)
  · rfl
  · exact absurd (hlo.trans' (hsm (Nat.succ_le_of_lt hgt))) (not_le.mpr hb_hi)

end BlockSchedule

/-- Game round `t ≥ 2` at which `B t` serves as the starting ball of `0`-indexed level `m` along
a legal McMullen play against `sysIStrategy`. -/
noncomputable def sysILevelRound {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) : ℕ :=
  sysIBlockRound hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay m)

/-- Starting Bob ball `B (sysILevelRound ... m)` at `0`-indexed level `m` along a legal McMullen
play against `sysIStrategy`. -/
noncomputable def sysILevelBall {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    ClosedBall UnitInterval :=
  B (sysILevelRound hγ hβ0 hβ1 hplay m)

theorem sysILevelBall_def {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    sysILevelBall hγ hβ0 hβ1 hplay m = B (sysILevelRound hγ hβ0 hβ1 hplay m) := by rfl

/-- Every level-start round occurs after the two initial boundary-trimming rounds (`2 ≤ t`). -/
theorem two_le_sysILevelRound {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    2 ≤ sysILevelRound hγ hβ0 hβ1 hplay m :=
  sysIBlockRound_two_le hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay m)

/-- The level-start round index `sysILevelRound` is monotone in the level `m`. -/
theorem monotone_sysILevelRound {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    Monotone (sysILevelRound hγ hβ0 hβ1 hplay) := by
  intro m₁ m₂ hm
  refine (strictMono_sysIBlockRound hγ hβ0 hβ1 hplay).monotone ?_
  by_contra hgt; push Not at hgt
  have h1 := (sysILevelBlock_spec hγ hβ0 hβ1 hplay m₁).1
  have h2 := (sysILevelBlock_spec hγ hβ0 hβ1 hplay m₂).2
  have hle : sysIBlockLevel hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay m₂ + 1) ≤
      sysIBlockLevel hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay m₁) :=
    (strictMono_sysIBlockLevel hγ hβ0 hβ1 hplay).monotone hgt
  omega

/-- At level `0`, the starting ball `sysILevelBall ... 0` equals `B 2`. -/
theorem sysILevelBall_zero {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    sysILevelBall hγ hβ0 hβ1 hplay 0 = B 2 := by
  have hb0 : sysILevelBlock hγ hβ0 hβ1 hplay 0 = 0 := by
    rw [sysILevelBlock_eq_iff, sysIBlockLevel_zero]
    exact ⟨le_rfl, strictMono_sysIBlockLevel hγ hβ0 hβ1 hplay Nat.zero_lt_one⟩
  change B (sysIBlockRound hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay 0)) = B 2
  rw [hb0, sysIBlockRound_zero]

/-- Starting balls are nested (`m₁ ≤ m₂ → (B_start m₂).toSet ⊆ (B_start m₁).toSet`). -/
theorem sysILevelBall_subset_of_le {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (sysILevelBall hγ hβ0 hβ1 hplay m₂).toSet ⊆ (sysILevelBall hγ hβ0 hβ1 hplay m₁).toSet :=
  hplay.antitone_bob (monotone_sysILevelRound hγ hβ0 hβ1 hplay hm)

/-- Every level-start ball `sysILevelBall ... m` is an interior closed ball in `(0, 1)`. -/
theorem isInteriorBall_sysILevelBall {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    IsInteriorBall (sysILevelBall hγ hβ0 hβ1 hplay m) :=
  isInteriorBall_of_two_le hγ hβ0 hplay (two_le_sysILevelRound hγ hβ0 hβ1 hplay m)

/-- Every level-start ball `sysILevelBall ... m` contains no order-`m` vertices of
`systemIMap`. -/
theorem not_isOrderVertex_sysILevelBall {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    ∀ z ∈ (sysILevelBall hγ hβ0 hβ1 hplay m).toSet,
      ¬ IsOrderVertex (systemIMap (γ : ℝ)) m z := by
  obtain ⟨hlo, hhi⟩ := sysILevelBlock_spec hγ hβ0 hβ1 hplay m
  set b := sysILevelBlock hγ hβ0 hβ1 hplay m
  rw [sysIBlockLevel_succ] at hhi
  change ∀ z ∈ (B (sysIBlockRound hγ hβ0 hβ1 hplay b)).toSet, _
  rcases eq_or_lt_of_le hlo with heq | hlt
  · rw [← heq]; exact sysIBlockRound_vertexFree hγ hβ0 hβ1 hplay b
  · have hInt := isInteriorBall_of_two_le hγ hβ0 hplay (sysIBlockRound_two_le hγ hβ0 hβ1 hplay b)
    have hTypeI := (nextNonTypeILevel_spec hγ (sysIBlockLevel hγ hβ0 hβ1 hplay b) hInt).2.1
      (m - 1) (by omega) (by omega)
    rw [isSysITypeI_iff, show m - 1 + 1 = m by omega] at hTypeI
    exact hTypeI

/-! ### Level-step transitions across Type I, Type II, and Type III -/

section LevelSteps

variable {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
  (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
  (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))

private lemma sysIBlockHist_eq_sysILevelBall :
    ∀ (b j : ℕ), j < sysIBlockLevel hγ hβ0 hβ1 hplay b →
      sysIBlockHist hγ hβ0 hβ1 hplay b j = sysILevelBall hγ hβ0 hβ1 hplay j
  | 0, _, hj => absurd hj (by simp [sysIBlockLevel_zero])
  | b + 1, j, hj => by
    rw [sysIBlockHist_succ, extendHist_def]
    by_cases hlt : j < sysIBlockLevel hγ hβ0 hβ1 hplay b
    · simp only [hlt, ↓reduceIte]
      exact sysIBlockHist_eq_sysILevelBall b j hlt
    · simp only [hlt, ↓reduceIte]
      have hb : sysILevelBlock hγ hβ0 hβ1 hplay j = b :=
        (sysILevelBlock_eq_iff hγ hβ0 hβ1 hplay).mpr ⟨not_lt.mp hlt, hj⟩
      change _ = B (sysIBlockRound hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay j))
      rw [hb]

private lemma sysILevelBall_blockLevel (b : ℕ) :
    sysILevelBall hγ hβ0 hβ1 hplay (sysIBlockLevel hγ hβ0 hβ1 hplay b) =
      B (sysIBlockRound hγ hβ0 hβ1 hplay b) := by
  have hb : sysILevelBlock hγ hβ0 hβ1 hplay (sysIBlockLevel hγ hβ0 hβ1 hplay b) = b :=
    (sysILevelBlock_eq_iff hγ hβ0 hβ1 hplay).mpr
      ⟨le_rfl, strictMono_sysIBlockLevel hγ hβ0 hβ1 hplay (Nat.lt_succ_self b)⟩
  change B (sysIBlockRound hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay _)) = _
  rw [hb]

private lemma not_isSysITypeII_of_typeI {m : ℕ} {P : ClosedBall UnitInterval}
    (hI : IsSysITypeI γ m P) : ¬ IsSysITypeII γ β m P := by
  rw [isSysITypeI_iff] at hI; rw [isSysITypeII_iff]
  rintro ⟨_, ⟨z, ⟨hz, hv⟩, _⟩, _⟩; exact hI z hz hv

private lemma not_isSysITypeIII_of_typeI {m : ℕ} {P : ClosedBall UnitInterval}
    (hI : IsSysITypeI γ m P) : ¬ IsSysITypeIII γ β m P := by
  rw [isSysITypeI_iff] at hI; rw [isSysITypeIII_iff]
  rintro ⟨_, ⟨z, hz, hv⟩, _⟩; exact hI z hz hv

private lemma eq_nextNonTypeILevel_of_not_typeI {m : ℕ}
    (hnotI : ¬ IsSysITypeI γ m (sysILevelBall hγ hβ0 hβ1 hplay m)) :
    let b := sysILevelBlock hγ hβ0 hβ1 hplay m
    m = nextNonTypeILevel γ (sysIBlockLevel hγ hβ0 hβ1 hplay b)
          (B (sysIBlockRound hγ hβ0 hβ1 hplay b)) ∧
      sysILevelBall hγ hβ0 hβ1 hplay (m + 1) =
        B (sysIBlockRound hγ hβ0 hβ1 hplay (b + 1)) := by
  obtain ⟨hlo, hhi⟩ := sysILevelBlock_spec hγ hβ0 hβ1 hplay m
  set b := sysILevelBlock hγ hβ0 hβ1 hplay m
  rw [sysIBlockLevel_succ] at hhi
  have hInt := isInteriorBall_of_two_le hγ hβ0 hplay (sysIBlockRound_two_le hγ hβ0 hβ1 hplay b)
  have hm_eq : m = nextNonTypeILevel γ (sysIBlockLevel hγ hβ0 hβ1 hplay b)
      (B (sysIBlockRound hγ hβ0 hβ1 hplay b)) := by
    by_contra hne
    exact hnotI ((nextNonTypeILevel_spec hγ (sysIBlockLevel hγ hβ0 hβ1 hplay b) hInt).2.1
      m hlo (by omega))
  refine ⟨hm_eq, ?_⟩
  have hblk_eq : m + 1 = sysIBlockLevel hγ hβ0 hβ1 hplay (b + 1) := by
    rw [sysIBlockLevel_succ, hm_eq]
  rw [hblk_eq, sysILevelBall_blockLevel]

private lemma sysI_typeI_step {m : ℕ}
    (hI : IsSysITypeI γ m (sysILevelBall hγ hβ0 hβ1 hplay m)) :
    sysILevelBall hγ hβ0 hβ1 hplay (m + 1) = sysILevelBall hγ hβ0 hβ1 hplay m ∧
      Metric.diam ((systemIMap (γ : ℝ))^[m + 1] ''
          (sysILevelBall hγ hβ0 hβ1 hplay (m + 1)).toSet) =
        (γ : ℝ) * Metric.diam ((systemIMap (γ : ℝ))^[m] ''
          (sysILevelBall hγ hβ0 hβ1 hplay m).toSet) := by
  obtain ⟨hlo, hhi⟩ := sysILevelBlock_spec hγ hβ0 hβ1 hplay m
  set b := sysILevelBlock hγ hβ0 hβ1 hplay m
  rw [sysIBlockLevel_succ] at hhi
  have hInt := isInteriorBall_of_two_le hγ hβ0 hplay (sysIBlockRound_two_le hγ hβ0 hβ1 hplay b)
  obtain ⟨_, _, z, hz, hv⟩ :=
    nextNonTypeILevel_spec hγ (sysIBlockLevel hγ hβ0 hβ1 hplay b) hInt
  have hm_ne : m ≠ nextNonTypeILevel γ (sysIBlockLevel hγ hβ0 hβ1 hplay b)
      (B (sysIBlockRound hγ hβ0 hβ1 hplay b)) := fun heq ↦ by
    have hI' : ∀ w ∈ (B (sysIBlockRound hγ hβ0 hβ1 hplay b)).toSet,
        ¬ IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) w := isSysITypeI_iff.mp hI
    exact hI' z hz (heq ▸ hv)
  have hm1_lt : m + 1 < sysIBlockLevel hγ hβ0 hβ1 hplay (b + 1) := by
    rw [sysIBlockLevel_succ]; omega
  have hb1 : sysILevelBlock hγ hβ0 hβ1 hplay (m + 1) = b :=
    (sysILevelBlock_eq_iff hγ hβ0 hβ1 hplay).mpr ⟨by omega, hm1_lt⟩
  have hball_eq : sysILevelBall hγ hβ0 hβ1 hplay (m + 1) = sysILevelBall hγ hβ0 hβ1 hplay m := by
    change B (sysIBlockRound hγ hβ0 hβ1 hplay (sysILevelBlock hγ hβ0 hβ1 hplay (m + 1))) =
      B (sysIBlockRound hγ hβ0 hβ1 hplay b)
    rw [hb1]
  refine ⟨hball_eq, ?_⟩
  have hγ1 : 1 ≤ γ := by omega
  rw [diam_image_iterate_systemIMap hγ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay (m + 1))
      (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay (m + 1)),
    diam_image_iterate_systemIMap hγ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m)
      (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay m),
    hball_eq, pow_succ']
  ring

private lemma sysI_typeII_step {m : ℕ}
    (hII : IsSysITypeII γ β m (sysILevelBall hγ hβ0 hβ1 hplay m)) :
    β * (sysILevelBall hγ hβ0 hβ1 hplay m).radius ≤
        (sysILevelBall hγ hβ0 hβ1 hplay (m + 1)).radius ∧
      β * (γ : ℝ) * Metric.diam ((systemIMap (γ : ℝ))^[m] ''
          (sysILevelBall hγ hβ0 hβ1 hplay m).toSet) ≤
        Metric.diam ((systemIMap (γ : ℝ))^[m + 1] ''
          (sysILevelBall hγ hβ0 hβ1 hplay (m + 1)).toSet) ∧
      ∃ v ∈ (sysILevelBall hγ hβ0 hβ1 hplay m).toSet,
        IsOrderVertex (systemIMap (γ : ℝ)) (m + 1) v ∧
        (sysILevelBall hγ hβ0 hβ1 hplay (m + 1)).toSet ⊆
          (sysILevelBall hγ hβ0 hβ1 hplay m).toSet \
            (⟨v, β * (sysILevelBall hγ hβ0 hβ1 hplay m).radius⟩ :
              ClosedBall UnitInterval).toSet := by
  obtain ⟨_, _, hBob⟩ := (isLegalAbsPlay_iff _ _ _).mp hplay
  obtain ⟨hm_eq, hbm1⟩ :=
    eq_nextNonTypeILevel_of_not_typeI hγ hβ0 hβ1 hplay (fun hI ↦ not_isSysITypeII_of_typeI hI hII)
  set b := sysILevelBlock hγ hβ0 hβ1 hplay m
  set m' := nextNonTypeILevel γ (sysIBlockLevel hγ hβ0 hβ1 hplay b)
    (B (sysIBlockRound hγ hβ0 hβ1 hplay b))
  have hstep := sysIBlock_step_spec hγ hβ0 hβ1 hplay b
  have hγ1 : 1 ≤ γ := by omega
  have hlt_diam : (γ : ℝ) ^ m' * (2 * (B (sysIBlockRound hγ hβ0 hβ1 hplay b)).radius) <
      (β / 2) / (γ : ℝ) := by
    have hd := (isSysITypeII_iff.mp hII).2.2
    rw [diam_image_iterate_systemIMap hγ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m)
      (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay m)] at hd
    rwa [← hm_eq]
  obtain ⟨_, ht1_eq, hrad_ge, v, hv_mem, hv_vert, hA_eq⟩ := hstep.2.1 hlt_diam
  have hbm : sysILevelBall hγ hβ0 hβ1 hplay m = B (sysIBlockRound hγ hβ0 hβ1 hplay b) := rfl
  have hrad' : β * (sysILevelBall hγ hβ0 hβ1 hplay m).radius ≤
      (sysILevelBall hγ hβ0 hβ1 hplay (m + 1)).radius := by
    rw [hbm1, hbm]; exact hrad_ge
  refine ⟨hrad', ?_, v, ?_, ?_, ?_⟩
  · rw [diam_image_iterate_systemIMap hγ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay (m + 1))
        (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay (m + 1)),
      diam_image_iterate_systemIMap hγ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m)
        (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay m), pow_succ']
    calc β * (γ : ℝ) * ((γ : ℝ) ^ m * (2 * (sysILevelBall hγ hβ0 hβ1 hplay m).radius))
        = (γ : ℝ) * (γ : ℝ) ^ m * (2 * (β * (sysILevelBall hγ hβ0 hβ1 hplay m).radius)) := by ring
      _ ≤ (γ : ℝ) * (γ : ℝ) ^ m * (2 * (sysILevelBall hγ hβ0 hβ1 hplay (m + 1)).radius) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rwa [hbm]
  · rwa [hm_eq]
  · rw [hbm1, ht1_eq, hbm]
    have hmove := hBob (sysIBlockRound hγ hβ0 hβ1 hplay b)
    rw [hA_eq] at hmove
    exact hmove.2.1

private lemma sysI_typeIII_step {m : ℕ}
    (hIII : IsSysITypeIII γ β m (sysILevelBall hγ hβ0 hβ1 hplay m)) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m + 1] '' (B_start (m + 1)).toSet) ∧
      ∀ j ∈ Finset.Icc (m + 1 - 2 ^ pSys.expK) m,
        ∀ x ∈ (B_start (m + 1)).toSet,
          (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ (m - j) ≤
            dist ((systemIMap (γ : ℝ))^[j] x) (f j (B_start j).center) := by
  intro pSys B_start
  obtain ⟨hm_eq, hbm1⟩ := eq_nextNonTypeILevel_of_not_typeI hγ hβ0 hβ1 hplay
    (fun hI ↦ not_isSysITypeIII_of_typeI hI hIII)
  set b := sysILevelBlock hγ hβ0 hβ1 hplay m
  set m' := nextNonTypeILevel γ (sysIBlockLevel hγ hβ0 hβ1 hplay b)
    (B (sysIBlockRound hγ hβ0 hβ1 hplay b))
  have hstep := sysIBlock_step_spec hγ hβ0 hβ1 hplay b
  have hγ1 : 1 ≤ γ := by omega
  have hge_diam : (β / 2) / (γ : ℝ) ≤
      (γ : ℝ) ^ m' * (2 * (B (sysIBlockRound hγ hβ0 hβ1 hplay b)).radius) := by
    have hd := (isSysITypeIII_iff.mp hIII).2.2
    rw [diam_image_iterate_systemIMap hγ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m)
      (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay m)] at hd
    rwa [← hm_eq]
  obtain ⟨_, hproj, _, hsep⟩ := hstep.2.2 hge_diam
  refine ⟨by dsimp only [B_start]; rw [hbm1, hm_eq]; exact hproj, fun j hj x hx ↦ ?_⟩
  have hj_lt_b1 : j < sysIBlockLevel hγ hβ0 hβ1 hplay (b + 1) := by
    have hj_le_m : j ≤ m := (Finset.mem_Icc.mp hj).2
    rw [sysIBlockLevel_succ]; omega
  have hhi_eq : sysIBlockHist hγ hβ0 hβ1 hplay (b + 1) j = B_start j :=
    sysIBlockHist_eq_sysILevelBall hγ hβ0 hβ1 hplay (b + 1) j hj_lt_b1
  have hj_m' : j ∈ Finset.Icc (m' + 1 - 2 ^ pSys.expK) m' := hm_eq ▸ hj
  have hx_j : x ∈ (B_start j).toSet :=
    sysILevelBall_subset_of_le hγ hβ0 hβ1 hplay
      ((Finset.mem_Icc.mp hj).2.trans (Nat.le_succ m)) hx
  have hInt_hi : IsInteriorBall (sysIBlockHist hγ hβ0 hβ1 hplay (b + 1) j) :=
    hhi_eq.symm ▸ isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay j
  have hFree_hi : ∀ z ∈ (sysIBlockHist hγ hβ0 hβ1 hplay (b + 1) j).toSet,
      ¬ IsOrderVertex (systemIMap (γ : ℝ)) j z :=
    hhi_eq.symm ▸ not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay j
  have hx_t1 : x ∈ (B (sysIBlockRound hγ hβ0 hβ1 hplay (b + 1))).toSet := hbm1 ▸ hx
  have hbound := hsep j hj_m' hInt_hi hFree_hi x hx_t1 (hhi_eq.symm ▸ hx_j)
  change (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ (m' - j) ≤
    dist ((systemIMap (γ : ℝ))^[j] x)
      (f j (sysIBlockHist hγ hβ0 hβ1 hplay (b + 1) j).center) at hbound
  rwa [← hm_eq, hhi_eq] at hbound

end LevelSteps

/-! ### Level invariants, Type-III gap bounds, and uniform target separation -/

/-- Along any legal McMullen play against `sysIStrategy`, every `0`-indexed level `m` belongs to
`IsSysITypeI`, `IsSysITypeII`, or `IsSysITypeIII`. -/
theorem sysI_statement_s1 {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    IsSysITypeI γ m (B_start m) ∨ IsSysITypeII γ β m (B_start m) ∨
      IsSysITypeIII γ β m (B_start m) :=
  sysI_trichotomy hγ hβ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m)
    (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay m)

/-- Between any two Type-II levels `n < m` along a legal play against `sysIStrategy`, there is at
least one intermediate Type-III level `k` (`n < k < m`). -/
theorem sysI_lemmanoconsec2 {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B))
    {n m : ℕ} (hnm : n < m)
    (hn : IsSysITypeII γ β n (sysILevelBall hγ hβ0 hβ1 hplay n))
    (hm : IsSysITypeII γ β m (sysILevelBall hγ hβ0 hβ1 hplay m)) :
    ∃ k : ℕ, n < k ∧ k < m ∧ IsSysITypeIII γ β k (sysILevelBall hγ hβ0 hβ1 hplay k) := by
  classical
  let B_start := sysILevelBall hγ hβ0 hβ1 hplay
  by_contra hnoIII
  push Not at hnoIII
  have hex_II : ∃ d : ℕ, IsSysITypeII γ β (n + 1 + d) (B_start (n + 1 + d)) :=
    ⟨m - (n + 1), by simpa [show n + 1 + (m - (n + 1)) = m by omega] using hm⟩
  let d₀ := Nat.find hex_II
  let m₀ := n + 1 + d₀
  have hm₀_II : IsSysITypeII γ β m₀ (B_start m₀) := Nat.find_spec hex_II
  have hm₀_le : m₀ ≤ m := by
    have hd_le : d₀ ≤ m - (n + 1) :=
      Nat.find_min' hex_II (by simpa [show n + 1 + (m - (n + 1)) = m by omega] using hm)
    omega
  have hball_eq : ∀ s ≤ d₀, B_start (n + 1 + s) = B_start (n + 1) := by
    intro s hs
    induction s with
    | zero => rfl
    | succ j ih =>
      have hnotII : ¬ IsSysITypeII γ β (n + 1 + j) (B_start (n + 1 + j)) :=
        Nat.find_min hex_II (by omega)
      have hnotIII : ¬ IsSysITypeIII γ β (n + 1 + j) (B_start (n + 1 + j)) :=
        hnoIII (n + 1 + j) (by omega) (by omega)
      have hI : IsSysITypeI γ (n + 1 + j) (B_start (n + 1 + j)) := by
        rcases sysI_statement_s1 hγ hβ0 hβ1 hplay (n + 1 + j) with h1 | h2 | h3
        · exact h1
        · exact absurd h2 hnotII
        · exact absurd h3 hnotIII
      have hstepI : B_start (n + 1 + j + 1) = B_start (n + 1 + j) :=
        (sysI_typeI_step hγ hβ0 hβ1 hplay hI).1
      rw [show n + 1 + (j + 1) = n + 1 + j + 1 by omega, hstepI, ih (by omega)]
  have hBm₀_eq : sysILevelBall hγ hβ0 hβ1 hplay m₀ = sysILevelBall hγ hβ0 hβ1 hplay (n + 1) :=
    hball_eq d₀ le_rfl
  obtain ⟨hrad_n, _, v₁, hv₁_mem, hv₁_vert, hsub_n⟩ := sysI_typeII_step hγ hβ0 hβ1 hplay hn
  obtain ⟨_, ⟨v₂, ⟨hv₂_mem, hv₂_vert⟩, _⟩, hm₀_diam_lt⟩ := isSysITypeII_iff.mp hm₀_II
  have hv₂_n1 : v₂ ∈ (sysILevelBall hγ hβ0 hβ1 hplay (n + 1)).toSet := hBm₀_eq ▸ hv₂_mem
  have hv₂_in_sdiff := hsub_n hv₂_n1
  have hInt_n := isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay n
  have hInt_m₀ := isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m₀
  have hv₁_ne_v₂ : v₁ ≠ v₂ := fun heq ↦ hv₂_in_sdiff.2
    (heq ▸ ClosedBall.center_mem_toSet (mul_pos hβ0 hInt_n.isPosBall.radius_pos).le)
  have hγ1 : 1 ≤ γ := by omega
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ1
  have hdist_ge := dist_ge_inv_pow_of_isOrderVertex_systemIMap hγ1 (by omega : n + 1 ≤ m₀ + 1)
    (hInt_n.coe_mem_Ioo hv₁_mem).2 (hInt_m₀.coe_mem_Ioo hv₂_mem).2 hv₁_vert hv₂_vert hv₁_ne_v₂
  have hdist_le : dist v₁ v₂ ≤ 2 * (B_start n).radius := by
    rw [← hInt_n.diam_toSet]
    exact Metric.dist_le_diam_of_mem
      (IsCompact.isBounded (B_start n).isClosed_toSet.isCompact) hv₁_mem hv₂_in_sdiff.1
  have h2rn_ge : 1 / (γ : ℝ) ^ (m₀ + 1) ≤ 2 * (B_start n).radius := hdist_ge.trans hdist_le
  have h2rm₀_ge : β * (2 * (B_start n).radius) ≤ 2 * (B_start m₀).radius := by
    change β * (2 * (sysILevelBall hγ hβ0 hβ1 hplay n).radius) ≤
      2 * (sysILevelBall hγ hβ0 hβ1 hplay m₀).radius
    rw [hBm₀_eq]; linarith
  rw [diam_image_iterate_systemIMap hγ1 hInt_m₀
    (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay m₀)] at hm₀_diam_lt
  have hγm₀_pos : 0 < (γ : ℝ) ^ m₀ := pow_pos hγ_pos m₀
  have hdiam_ge : β / (γ : ℝ) ≤ (γ : ℝ) ^ m₀ * (2 * (B_start m₀).radius) := by
    calc β / (γ : ℝ)
        = (γ : ℝ) ^ m₀ * (β * (1 / (γ : ℝ) ^ (m₀ + 1))) := by
            rw [pow_succ]; field_simp [hγ_pos.ne', hγm₀_pos.ne']
      _ ≤ (γ : ℝ) ^ m₀ * (β * (2 * (B_start n).radius)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2rn_ge hβ0.le) hγm₀_pos.le
      _ ≤ (γ : ℝ) ^ m₀ * (2 * (B_start m₀).radius) :=
          mul_le_mul_of_nonneg_left h2rm₀_ge hγm₀_pos.le
  linarith [div_lt_div_of_pos_right (show β / 2 < β by linarith) hγ_pos]

/-- Monotonicity of projected diameters across a Type-III-free level interval `[a, a + d)`. -/
private lemma diam_growth_without_typeIII {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) {a d : ℕ}
    (hnoIII : ∀ k, a ≤ k → k < a + d →
      ¬ IsSysITypeIII γ β k (sysILevelBall hγ hβ0 hβ1 hplay k)) :
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    ((∀ k, a ≤ k → k < a + d → ¬ IsSysITypeII γ β k (B_start k)) →
      Metric.diam ((systemIMap (γ : ℝ))^[a + d] '' (B_start (a + d)).toSet) =
        (γ : ℝ) ^ d * Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet)) ∧
    β * (γ : ℝ) ^ d * Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet) ≤
      Metric.diam ((systemIMap (γ : ℝ))^[a + d] '' (B_start (a + d)).toSet) := by
  classical
  intro B_start
  have hpure : ∀ s t : ℕ,
      (∀ k, s ≤ k → k < s + t → ¬ IsSysITypeIII γ β k (B_start k)) →
      (∀ k, s ≤ k → k < s + t → ¬ IsSysITypeII γ β k (B_start k)) →
      Metric.diam ((systemIMap (γ : ℝ))^[s + t] '' (B_start (s + t)).toSet) =
        (γ : ℝ) ^ t * Metric.diam ((systemIMap (γ : ℝ))^[s] '' (B_start s).toSet) := by
    intro s t
    induction t with
    | zero => intros; simp
    | succ j ih =>
      intro h3 h2
      have hIj : IsSysITypeI γ (s + j) (B_start (s + j)) := by
        rcases sysI_statement_s1 hγ hβ0 hβ1 hplay (s + j) with hI | hII | hIII
        · exact hI
        · exact absurd hII (h2 (s + j) (by omega) (by omega))
        · exact absurd hIII (h3 (s + j) (by omega) (by omega))
      rw [show s + (j + 1) = (s + j) + 1 by omega, (sysI_typeI_step hγ hβ0 hβ1 hplay hIj).2,
        ih (fun k hk1 hk2 ↦ h3 k hk1 (by omega)) (fun k hk1 hk2 ↦ h2 k hk1 (by omega)), pow_succ']
      ring
  refine ⟨hpure a d hnoIII, ?_⟩
  by_cases hexII : ∃ k, a ≤ k ∧ k < a + d ∧ IsSysITypeII γ β k (B_start k)
  · obtain ⟨k₂, hk₂_lo, hk₂_hi, hk₂_II⟩ := hexII
    have hnoII_other : ∀ k, a ≤ k → k < a + d → k ≠ k₂ → ¬ IsSysITypeII γ β k (B_start k) := by
      intro k hk_lo hk_hi hne hk_II
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k₃, hk₃_1, hk₃_2, hk₃_III⟩ :=
          sysI_lemmanoconsec2 hγ hβ0 hβ1 hplay hlt hk_II hk₂_II
        exact hnoIII k₃ (by omega) (by omega) hk₃_III
      · obtain ⟨k₃, hk₃_1, hk₃_2, hk₃_III⟩ :=
          sysI_lemmanoconsec2 hγ hβ0 hβ1 hplay hgt hk₂_II hk_II
        exact hnoIII k₃ (by omega) (by omega) hk₃_III
    let d₁ := k₂ - a
    let d₂ := a + d - (k₂ + 1)
    have hleft := hpure a d₁ (fun k hk1 hk2 ↦ hnoIII k hk1 (by omega))
      (fun k hk1 hk2 ↦ hnoII_other k hk1 (by omega) (by omega))
    have hmid := (sysI_typeII_step hγ hβ0 hβ1 hplay hk₂_II).2.1
    have hright := hpure (k₂ + 1) d₂ (fun k hk1 hk2 ↦ hnoIII k (by omega) (by omega))
      (fun k hk1 hk2 ↦ hnoII_other k (by omega) (by omega) (by omega))
    rw [show a + d₁ = k₂ by omega] at hleft
    rw [show k₂ + 1 + d₂ = a + d by omega] at hright
    rw [hright]
    calc β * (γ : ℝ) ^ d * Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet)
        = (γ : ℝ) ^ d₂ * (β * (γ : ℝ) * ((γ : ℝ) ^ d₁ *
            Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet))) := by
            rw [show d = d₂ + 1 + d₁ by omega, pow_add, pow_add, pow_one]; ring
      _ = (γ : ℝ) ^ d₂ * (β * (γ : ℝ) *
            Metric.diam ((systemIMap (γ : ℝ))^[k₂] '' (B_start k₂).toSet)) := by rw [← hleft]
      _ ≤ (γ : ℝ) ^ d₂ *
            Metric.diam ((systemIMap (γ : ℝ))^[k₂ + 1] '' (B_start (k₂ + 1)).toSet) :=
          mul_le_mul_of_nonneg_left hmid (pow_nonneg (Nat.cast_nonneg γ) d₂)
  · push Not at hexII
    rw [hpure a d hnoIII hexII]
    have hnn : 0 ≤ (γ : ℝ) ^ d * Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg γ) d) Metric.diam_nonneg
    nlinarith

/-- For every level `m`, the projected diameter `Metric.diam ((systemIMap γ)^[m] '' (B_start m))`
is at least `pSys.rho` when no Type-II level occurs after the last Type-III level before `m`, and
is unconditionally at least `β * pSys.rho`. -/
theorem sysI_statement_ih2 {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    (¬ (∃ k₂ < m, IsSysITypeII γ β k₂ (B_start k₂) ∧
        ∀ k₃, k₂ < k₃ → k₃ < m → ¬ IsSysITypeIII γ β k₃ (B_start k₃)) →
      pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet)) ∧
    β * pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet) := by
  classical
  intro pSys B_start
  have hanchor : ∃ a ≤ m,
      pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet) ∧
      (∀ k, a ≤ k → k < m → ¬ IsSysITypeIII γ β k (B_start k)) := by
    let S3 := (Finset.range m).filter (fun k ↦ IsSysITypeIII γ β k (B_start k))
    by_cases hS3 : S3.Nonempty
    · let j₀ := S3.max' hS3
      have hj₀_mem := Finset.max'_mem S3 hS3
      have hj₀_lt : j₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_III : IsSysITypeIII γ β j₀ (B_start j₀) := (Finset.mem_filter.mp hj₀_mem).2
      refine ⟨j₀ + 1, hj₀_lt, (sysI_typeIII_step hγ hβ0 hβ1 hplay hj₀_III).1,
        fun k hk1 hk2 h3 ↦ ?_⟩
      have hk_le : k ≤ j₀ := Finset.le_max' S3 k
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, h3⟩)
      omega
    · have hno3 : ∀ k < m, ¬ IsSysITypeIII γ β k (B_start k) := fun k hk h3 ↦
        hS3 ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, h3⟩⟩
      have h0_diam : pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[0] '' (B_start 0).toSet) := by
        rw [diam_image_iterate_systemIMap (by omega)
          (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay 0)
          (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay 0),
          pow_zero, one_mul, sysILevelBall_zero]
        exact pSys.rho_le_d0
      exact ⟨0, Nat.zero_le m, h0_diam, fun k _ hk ↦ hno3 k hk⟩
  obtain ⟨a, ha_le, ha_rho, hno3⟩ := hanchor
  have hgrow := diam_growth_without_typeIII hγ hβ0 hβ1 hplay (a := a) (d := m - a)
    (fun k hk1 hk2 ↦ hno3 k hk1 (by omega))
  have h1_le_pow : (1 : ℝ) ≤ (γ : ℝ) ^ (m - a) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ γ by omega))
  refine ⟨fun hnotII ↦ ?_, ?_⟩
  · have hnoII : ∀ k, a ≤ k → k < a + (m - a) → ¬ IsSysITypeII γ β k (B_start k) := by
      intro k hk1 hk2 hkII
      exact hnotII ⟨k, by omega, hkII, fun k₃ hk₃_1 hk₃_2 ↦ hno3 k₃ (by omega) hk₃_2⟩
    have h1 := hgrow.1 hnoII
    rw [Nat.add_sub_of_le ha_le] at h1
    rw [h1]
    calc pSys.rho = 1 * pSys.rho := (one_mul _).symm
      _ ≤ (γ : ℝ) ^ (m - a) * Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet) :=
          mul_le_mul h1_le_pow ha_rho pSys.rho_pos.le (by positivity)
  · have h2 := hgrow.2
    rw [Nat.add_sub_of_le ha_le] at h2
    calc β * pSys.rho ≤ β * 1 * pSys.rho := by linarith
      _ ≤ β * (γ : ℝ) ^ (m - a) * Metric.diam ((systemIMap (γ : ℝ))^[a] '' (B_start a).toSet) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1_le_pow hβ0.le) ha_rho
            pSys.rho_pos.le (by positivity)
      _ ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet) := h2

/-- Unconditional lower bound `β * pSys.rho ≤ diam ((systemIMap γ)^[m] '' (B_start m).toSet)` for
all levels `m`. -/
theorem diam_iterate_sysILevelBall_ge_beta_mul_rho {γ : ℕ} {β : ℝ}
    {f : ℕ → UnitInterval → UnitInterval} (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3)
    {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    β * pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet) :=
  (sysI_statement_ih2 hγ hβ0 hβ1 hplay m).2

private lemma exists_typeIII_of_diam_ge_rho {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) {m₀ : ℕ}
    (hrho : (sysIPlayConstants hγ hβ0 hplay).rho ≤
      Metric.diam ((systemIMap (γ : ℝ))^[m₀] '' (sysILevelBall hγ hβ0 hβ1 hplay m₀).toSet)) :
    ∃ k : ℕ, m₀ ≤ k ∧ k < m₀ + (2 ^ (sysIPlayConstants hγ hβ0 hplay).expK - 1) ∧
      IsSysITypeIII γ β k (sysILevelBall hγ hβ0 hβ1 hplay k) := by
  let pSys := sysIPlayConstants hγ hβ0 hplay
  let B_start := sysILevelBall hγ hβ0 hβ1 hplay
  let d := 2 ^ pSys.expK - 1
  by_contra hnoIII
  push Not at hnoIII
  have hgrow := (diam_growth_without_typeIII hγ hβ0 hβ1 hplay (a := m₀) (d := d) hnoIII).2
  have hle1 : Metric.diam ((systemIMap (γ : ℝ))^[m₀ + d] '' (B_start (m₀ + d)).toSet) ≤ 1 :=
    diam_unitInterval_le_one _
  have hgt1 : 1 < Metric.diam ((systemIMap (γ : ℝ))^[m₀ + d] '' (B_start (m₀ + d)).toSet) := by
    calc (1 : ℝ) < β * (γ : ℝ) ^ d * pSys.rho := pSys.expand_bound
      _ ≤ β * (γ : ℝ) ^ d * Metric.diam ((systemIMap (γ : ℝ))^[m₀] '' (B_start m₀).toSet) :=
          mul_le_mul_of_nonneg_left hrho (by positivity)
      _ ≤ Metric.diam ((systemIMap (γ : ℝ))^[m₀ + d] '' (B_start (m₀ + d)).toSet) := hgrow
  linarith

/-- Every level window `[m, m + 2 ^ pSys.expK)` contains at least one Type-III level `k`. -/
theorem sysI_statement_ih3_window {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) (m : ℕ) :
    ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ (sysIPlayConstants hγ hβ0 hplay).expK ∧
      IsSysITypeIII γ β k (sysILevelBall hγ hβ0 hβ1 hplay k) := by
  classical
  let pSys := sysIPlayConstants hγ hβ0 hplay
  let B_start := sysILevelBall hγ hβ0 hβ1 hplay
  have h2pos : 1 ≤ 2 ^ (sysIPlayConstants hγ hβ0 hplay).expK := Nat.one_le_two_pow
  by_cases hII_prev : ∃ k₂ < m, IsSysITypeII γ β k₂ (B_start k₂) ∧
      ∀ k₃, k₂ < k₃ → k₃ < m → ¬ IsSysITypeIII γ β k₃ (B_start k₃)
  · obtain ⟨k₂, hk₂_lt, hk₂_II, hk₂_no3⟩ := hII_prev
    let d := 2 ^ (sysIPlayConstants hγ hβ0 hplay).expK - 1
    by_contra hnoIII
    push Not at hnoIII
    have hno3_d : ∀ k, m ≤ k → k < m + d → ¬ IsSysITypeIII γ β k (B_start k) :=
      fun k hk1 hk2 ↦ hnoIII k hk1 (by omega)
    have hno2_d : ∀ k, m ≤ k → k < m + d → ¬ IsSysITypeII γ β k (B_start k) := by
      intro k hk1 hk2 hk_II
      obtain ⟨k₃, hk₃_1, hk₃_2, hk₃_III⟩ :=
        sysI_lemmanoconsec2 hγ hβ0 hβ1 hplay (show k₂ < k by omega) hk₂_II hk_II
      by_cases hlt_m : k₃ < m
      · exact hk₂_no3 k₃ hk₃_1 hlt_m hk₃_III
      · exact hno3_d k₃ (by omega) (by omega) hk₃_III
    have hpure := (diam_growth_without_typeIII hγ hβ0 hβ1 hplay (a := m) (d := d) hno3_d).1 hno2_d
    have hih2 := diam_iterate_sysILevelBall_ge_beta_mul_rho hγ hβ0 hβ1 hplay m
    have hle1 : Metric.diam ((systemIMap (γ : ℝ))^[m + d] '' (B_start (m + d)).toSet) ≤ 1 :=
      diam_unitInterval_le_one _
    have hgt1 : 1 < Metric.diam ((systemIMap (γ : ℝ))^[m + d] '' (B_start (m + d)).toSet) := by
      rw [hpure]
      calc (1 : ℝ) < β * (γ : ℝ) ^ d * pSys.rho := pSys.expand_bound
        _ = (γ : ℝ) ^ d * (β * pSys.rho) := by ring
        _ ≤ (γ : ℝ) ^ d * Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet) :=
            mul_le_mul_of_nonneg_left hih2 (by positivity)
    linarith
  · have hih2 := (sysI_statement_ih2 hγ hβ0 hβ1 hplay m).1 hII_prev
    obtain ⟨k, hk1, hk2, hk3⟩ := exists_typeIII_of_diam_ge_rho hγ hβ0 hβ1 hplay hih2
    exact ⟨k, hk1, by omega, hk3⟩

/-- Bounded Type-III gaps along a legal play against `sysIStrategy`: every window
`[m, m + 2 ^ pSys.expK)` contains a Type-III level, and any two Type-III levels `n, m` with
`2 ^ pSys.expK ≤ m - n` admit an intermediate Type-III level `k` (`n < k < m`). -/
theorem sysI_statement_ih3 {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    (∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧ IsSysITypeIII γ β k (B_start k)) ∧
    (∀ n m : ℕ, IsSysITypeIII γ β n (B_start n) → IsSysITypeIII γ β m (B_start m) →
      2 ^ pSys.expK ≤ m - n → ∃ k : ℕ, n < k ∧ k < m ∧ IsSysITypeIII γ β k (B_start k)) := by
  intro pSys B_start
  refine ⟨sysI_statement_ih3_window hγ hβ0 hβ1 hplay, fun n m hn _ hgap ↦ ?_⟩
  have hrho_n1 := (sysI_typeIII_step hγ hβ0 hβ1 hplay hn).1
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_typeIII_of_diam_ge_rho hγ hβ0 hβ1 hplay hrho_n1
  change k < n + 1 + (2 ^ pSys.expK - 1) at hk2
  have h2pos : 1 ≤ 2 ^ pSys.expK := Nat.one_le_two_pow
  exact ⟨k, by omega, by omega, hk3⟩

/-- Combined level trichotomy, projected diameter lower bounds, and Type-III gap bounds for all
levels `m, n : ℕ` along any legal McMullen play against `sysIStrategy`. -/
theorem sysI_indlemma {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    (∀ m : ℕ, IsSysITypeI γ m (B_start m) ∨ IsSysITypeII γ β m (B_start m) ∨
      IsSysITypeIII γ β m (B_start m)) ∧
    (∀ m : ℕ,
      (¬ (∃ k₂ < m, IsSysITypeII γ β k₂ (B_start k₂) ∧
          ∀ k₃, k₂ < k₃ → k₃ < m → ¬ IsSysITypeIII γ β k₃ (B_start k₃)) →
        pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet)) ∧
      β * pSys.rho ≤ Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet)) ∧
    (∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧ IsSysITypeIII γ β k (B_start k)) ∧
    (∀ n m : ℕ, IsSysITypeIII γ β n (B_start n) → IsSysITypeIII γ β m (B_start m) →
      2 ^ pSys.expK ≤ m - n → ∃ k : ℕ, n < k ∧ k < m ∧ IsSysITypeIII γ β k (B_start k)) := by
  have h3 := sysI_statement_ih3 hγ hβ0 hβ1 hplay
  exact ⟨sysI_statement_s1 hγ hβ0 hβ1 hplay, sysI_statement_ih2 hγ hβ0 hβ1 hplay, h3.1, h3.2⟩

/-- Uniform target separation along any legal McMullen play against `sysIStrategy`: there exists
`δ > 0` such that:
1. for every `m : ℕ`, there is a Type-III level `k ∈ [m, m + 2 ^ pSys.expK)` whose exit ball
   `B_start (k + 1)` satisfies `δ ≤ dist ((systemIMap γ)^[m] x) (f m (B_start m).center)` for all
   `x ∈ (B_start (k + 1)).toSet`;
2. consequently, every `x ∈ ⋂ t, (B t).toSet` satisfies
   `δ ≤ dist ((systemIMap γ)^[m] x) (f m (B_start m).center)` for all `m : ℕ`;
3. `(B_start m).radius → 0` as `m → ∞`, so `(B_start m).center → x` for every
   `x ∈ ⋂ t, (B t).toSet`. -/
theorem sysI_resultprop {γ : ℕ} {β : ℝ} {f : ℕ → UnitInterval → UnitInterval}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) {B : ℕ → ClosedBall UnitInterval}
    (hplay : IsLegalAbsPlay β B (playAlice (sysIStrategy γ β f hγ hβ0) B)) :
    let pSys := sysIPlayConstants hγ hβ0 hplay
    let B_start := sysILevelBall hγ hβ0 hβ1 hplay
    ∃ δ : ℝ, 0 < δ ∧
      (∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧
        IsSysITypeIII γ β k (B_start k) ∧
        ∀ x ∈ (B_start (k + 1)).toSet,
          δ ≤ dist ((systemIMap (γ : ℝ))^[m] x) (f m (B_start m).center)) ∧
      (∀ x ∈ ⋂ t : ℕ, (B t).toSet, ∀ m : ℕ,
        δ ≤ dist ((systemIMap (γ : ℝ))^[m] x) (f m (B_start m).center)) ∧
      Filter.Tendsto (fun m ↦ (B_start m).radius) atTop (𝓝 0) ∧
      (∀ x ∈ ⋂ t : ℕ, (B t).toSet,
        Filter.Tendsto (fun m ↦ (B_start m).center) atTop (𝓝 x)) := by
  intro pSys B_start
  have hγ1 : 1 ≤ γ := by omega
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ1
  have hγ_ge1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ1
  let δ : ℝ := (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ (2 ^ pSys.expK - 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hexit : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k < m + 2 ^ pSys.expK ∧
      IsSysITypeIII γ β k (B_start k) ∧
      ∀ x ∈ (B_start (k + 1)).toSet,
        δ ≤ dist ((systemIMap (γ : ℝ))^[m] x) (f m (B_start m).center) := by
    intro m
    obtain ⟨k, hmk, hkm, hkIII⟩ := sysI_statement_ih3_window hγ hβ0 hβ1 hplay m
    change k < m + 2 ^ pSys.expK at hkm
    have h2pos : 1 ≤ 2 ^ pSys.expK := Nat.one_le_two_pow
    have hm_Icc : m ∈ Finset.Icc (k + 1 - 2 ^ pSys.expK) k :=
      Finset.mem_Icc.mpr ⟨by omega, hmk⟩
    have hsep := (sysI_typeIII_step hγ hβ0 hβ1 hplay hkIII).2 m hm_Icc
    refine ⟨k, hmk, hkm, hkIII, fun x hx ↦ ?_⟩
    have hpow_le : (γ : ℝ) ^ (k - m) ≤ (γ : ℝ) ^ (2 ^ pSys.expK - 1) :=
      pow_le_pow_right₀ hγ_ge1 (by omega)
    have hdiv_le : δ ≤ (β ^ (pSys.expK + 3) / (8 * (γ : ℝ))) / (γ : ℝ) ^ (k - m) := by
      dsimp [δ]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hγ_pos _) hpow_le
    exact hdiv_le.trans (hsep x hx)
  have hrad_tendsto : Filter.Tendsto (fun m ↦ (B_start m).radius) atTop (𝓝 0) := by
    have h1_lt_γ : (1 : ℝ) < (γ : ℝ) := by
      have : (2 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
      linarith
    have hinv_lt1 : (1 / (γ : ℝ)) < 1 := (div_lt_one hγ_pos).mpr h1_lt_γ
    have hpow_zero :
        Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / (γ : ℝ)) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1).const_mul
        (1 / 2 : ℝ)
    refine squeeze_zero
      (fun m ↦ (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m).isPosBall.radius_nonneg)
      (fun m ↦ ?_) hpow_zero
    have hd_le1 : Metric.diam ((systemIMap (γ : ℝ))^[m] '' (B_start m).toSet) ≤ 1 :=
      diam_unitInterval_le_one _
    rw [diam_image_iterate_systemIMap hγ1 (isInteriorBall_sysILevelBall hγ hβ0 hβ1 hplay m)
      (not_isOrderVertex_sysILevelBall hγ hβ0 hβ1 hplay m)] at hd_le1
    have h2r_le : 2 * (B_start m).radius ≤ (1 / (γ : ℝ)) ^ m := by
      rw [one_div, inv_pow, ← one_div, le_div_iff₀' (pow_pos hγ_pos m)]
      exact hd_le1
    linarith
  refine ⟨δ, hδ_pos, hexit, fun x hx m ↦ ?_, hrad_tendsto, fun x hx ↦ ?_⟩
  · obtain ⟨k, _, _, _, hkx⟩ := hexit m
    exact hkx x (Set.mem_iInter.mp hx (sysILevelRound hγ hβ0 hβ1 hplay (k + 1)))
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hrad_tendsto
    rw [dist_comm]
    exact ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hx (sysILevelRound hγ hβ0 hβ1 hplay m))

end Papers.arxiv_2512_04236
