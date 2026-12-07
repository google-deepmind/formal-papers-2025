module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.OracleRates
public import Papers.arxiv_2511_03708.Variational.System

/-!
# Regret Inflation Upper Bound via Greedy `RoBIN`

Formalizes the concrete fixed-grid `RoBIN` policy (`rbalgPolicy`, constructed from `roBINPolicy` and
the optimal variational grid `optGridStd`), the budgeted upper bound `robin_upper_bound_with_budget`
over arbitrary compact margin knowledge sets `K ⊆ marginKnowledgeSet d β`, the general-`K`
fixed-grid upper bound `robin_fixedGrid_upper_bound`, and Theorem 2 (`thm_c_ratio_upper`).

## Main declarations

- `Papers.arxiv_2511_03708.rbalgPolicy`
- `Papers.arxiv_2511_03708.rbalgPolicy_isFixedGrid`
- `Papers.arxiv_2511_03708.robin_upper_bound_with_budget`
- `Papers.arxiv_2511_03708.robin_fixedGrid_upper_bound`
- `Papers.arxiv_2511_03708.thm_c_ratio_upper`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 4.2–4.3 (`Theorem 2`, lines 845–853): greedy `RoBIN` schedule and regret inflation
  upper bound.
- Section 6.2 (`Theorem 4`, lines 1923–1934): fixed-grid upper bound for general compact `K`.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Real-power, variational-interior, and batch-grid helpers -/

section GreedyHelpers

private theorem geom_sum_range_le_two_mul_last {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ}
    (ha_nn : ∀ s, 0 ≤ a s) (hstep : ∀ s, s + 1 < n → 2 * a s ≤ a (s + 1)) :
    ∑ s ∈ Finset.range n, a s ≤ 2 * a (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · simp; linarith [ha_nn 0]
    · have ih' := ih (by omega) fun s hs ↦ hstep s (by omega)
      rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel] at ih' ⊢
      linarith [hstep k (by omega)]

private theorem rpow_le_rpow_of_le_of_one_le {U T x E : ℝ} (hU1 : 1 ≤ U) (hUT : U ≤ T)
    (hxE : x ≤ E) (hE : 0 ≤ E) : U ^ x ≤ T ^ E := by
  have hT1 : 1 ≤ T := hU1.trans hUT
  by_cases hx : 0 ≤ x
  · exact (Real.rpow_le_rpow (by linarith) hUT hx).trans (Real.rpow_le_rpow_of_exponent_le hT1 hxE)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hU1 (not_le.mp hx).le).trans
      (Real.one_le_rpow hT1 hE)

private theorem batchGamma_mem_of_ne_top {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β)
    {α : ℝ≥0∞} (hα : α ∈ marginKnowledgeSet d β) (htop : α ≠ ⊤) :
    α.toReal ≤ (d : ℝ) / β ∧ 0 < batchGamma d β α ∧ batchGamma d β α < 1 := by
  have hle : α ≤ ENNReal.ofReal ((d : ℝ) / β) := by
    rw [marginKnowledgeSet_def] at hα
    exact hα.elim (fun h ↦ h.2) fun h ↦ absurd (Set.mem_singleton_iff.mp h) htop
  have hγ := batchGamma_mem_gammaInterval hd hβ0 hle; rw [gammaInterval_def] at hγ
  refine ⟨?_, lt_of_lt_of_le (gMin_pos hd hβ0) hγ.1, lt_of_le_of_lt hγ.2 (gMax_lt_one hd hβ0)⟩
  lift α to ℝ≥0 using htop with a; rw [ENNReal.coe_toReal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by rwa [ENNReal.ofReal_coe_nnreal])

private theorem oracleExponent_nonneg {d M : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β)
    {α : ℝ≥0∞} (hα : α ∈ marginKnowledgeSet d β) : 0 ≤ oracleExponent d M β α := by
  by_cases htop : α = ⊤
  · subst htop; simp [oracleExponent_top]
  · obtain ⟨_, hg0, hg1⟩ := batchGamma_mem_of_ne_top hd hβ0 hα htop
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ absurd h htop, hFun_def]
    exact div_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr (pow_le_one₀ hg0.le hg1.le))

private theorem isValidBatchGrid_of_deltas {M T : ℕ} (hM : 2 ≤ M) (Δ : ℕ → ℕ)
    (hΔ_ge1 : ∀ i, 1 ≤ Δ i) (hΔ_sum_lt : ∑ i ∈ Finset.Icc 1 (M - 1), Δ i < T) :
    let tG := fun k ↦ if k = 0 then 0 else if k < M then ∑ i ∈ Finset.Icc 1 k, Δ i else T
    IsValidBatchGrid M T tG ∧ tG 1 = Δ 1 ∧ tG M = T ∧
      ∀ i ∈ Finset.Icc 1 (M - 1), tG i - tG (i - 1) = Δ i := by
  intro tG
  have hstep (k : ℕ) : ∑ s ∈ Finset.Icc 1 (k + 1), Δ s = Δ (k + 1) + ∑ s ∈ Finset.Icc 1 k, Δ s := by
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
  refine ⟨?_, by simp [tG, show 1 < M by omega], by simp [tG, show M ≠ 0 by omega], ?_⟩
  · rw [isValidBatchGrid_def]; refine ⟨rfl, by simp [tG, show M ≠ 0 by omega], fun b _ ↦ ?_⟩
    rcases b with _ | b
    · simp only [tG, zero_add, Nat.one_ne_zero, ↓reduceIte, show 1 < M by omega, Finset.Icc_self,
        Finset.sum_singleton]; exact hΔ_ge1 1
    · by_cases hlast : b + 2 = M
      · rw [hlast]; simp only [tG, Nat.succ_ne_zero, show b + 1 < M by omega, lt_irrefl,
          show M ≠ 0 by omega, ↓reduceIte]
        exact (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))).trans_lt
          hΔ_sum_lt
      · simp only [tG, Nat.succ_ne_zero, show b + 1 < M by omega, show b + 2 < M by omega,
          ↓reduceIte, hstep (b + 1)]; linarith [hΔ_ge1 (b + 2)]
  · intro i hi; obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi
    rcases eq_or_lt_of_le hi1 with rfl | _
    · simp [tG, show 1 < M by omega]
    · simp only [tG, show i ≠ 0 by omega, show i - 1 ≠ 0 by omega, show i < M by omega,
        show i - 1 < M by omega, ↓reduceIte]
      have hst := hstep (i - 1); rw [show (i - 1) + 1 = i by omega] at hst; rw [hst]; omega

private theorem uExt_bounds_of_uGrid {M₁ : ℕ} (hM₁ : 2 ≤ M₁)
    {u : EuclideanSpace ℝ (Fin (M₁ - 1))} (hu : u ∈ uGrid M₁) :
    ∀ k ≤ M₁, 0 ≤ uExt M₁ u k ∧ uExt M₁ u k ≤ 1 := fun k hk ↦ by
  rcases k with _ | m
  · simp
  · by_cases hm : m < M₁ - 1
    · rw [uExt_succ u ⟨m, hm⟩]; exact (mem_uGrid_iff.mp hu).2 ⟨m, hm⟩
    · rw [show m + 1 = M₁ by omega, uExt_M (by omega)]; exact ⟨zero_le_one, le_rfl⟩

private theorem payoff_le_psiObj {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_sub : K ⊆ marginKnowledgeSet d β) {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : u ∈ uGrid M) {α : ℝ≥0∞} (hα : α ∈ K) : payoff d M β u α ≤ psiObj d M β K u := by
  have hu_bnd := uExt_bounds_of_uGrid hM hu
  have hbdd : BddAbove ((fun a ↦ payoff d M β u a) '' K) := by
    refine ⟨1, ?_⟩; rintro _ ⟨a, ha, rfl⟩; dsimp only
    by_cases htop : a = ⊤
    · subst htop; rw [payoff_top]; exact (hu_bnd 1 (by omega)).2
    · obtain ⟨_, hg0, hg1⟩ := batchGamma_mem_of_ne_top hd hβ0 (hK_sub ha) htop
      rw [payoff_eq_of_ne_top (by omega) htop]
      have hfun_nn : 0 ≤ hFun M (batchGamma d β a) := by
        rw [hFun_eq_inv_geomPoly hg1.ne]
        exact inv_nonneg.mpr (zero_le_one.trans (geomPoly_pos (by omega) hg0.le))
      have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i : Fin M ↦ etaBranchOfGamma M i u (batchGamma d β a)) ≤ 1 :=
        Finset.sup'_le _ _ fun i _ ↦ by
          rw [etaBranchOfGamma_def]
          linarith [(hu_bnd (i.val + 1) i.isLt).2, mul_nonneg hg0.le (hu_bnd i.val i.isLt.le).1]
      linarith
  rw [psiObj_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hα)

private theorem optExp_nonneg {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) : 0 ≤ optExp d M β K := by
  obtain ⟨u, hu, _, _⟩ := exists_isMinOn_psiObj hd (by omega : 1 ≤ M) hβ0 hK_ne hK_comp hK_sub
  rcases hK_ne with ⟨α₀, hα₀⟩
  linarith [payoff_nonneg_of_mem_uGrid hd hM hβ0 hu (hK_sub hα₀),
    payoff_le_psiObj hd hM hβ0 hK_sub hu hα₀]

private theorem singleton_uGridInterior_of_ne_top {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    {β : ℝ} (hβ0 : 0 < β) {α₀ : ℝ≥0∞} (hα₀ : α₀ ∈ marginKnowledgeSet d β) (hα₀_top : α₀ ≠ ⊤) :
    ∃ u ∈ uGridInterior M, payoff d M β u α₀ = 0 := by
  obtain ⟨_, hg_pos, hg_lt⟩ := batchGamma_mem_of_ne_top hd hβ0 hα₀ hα₀_top
  set g : ℝ := batchGamma d β α₀; let S : ℝ := geomPoly M g
  have hS_pos : 1 ≤ S := geomPoly_pos (by omega : 1 ≤ M) hg_pos.le
  let u : EuclideanSpace ℝ (Fin (M - 1)) :=
    (WithLp.equiv 2 _).symm fun i ↦ (∑ j ∈ Finset.range (i.val + 1), g ^ j) / S
  have hsum_lt : ∀ a b, a < b → ∑ j ∈ Finset.range a, g ^ j < ∑ j ∈ Finset.range b, g ^ j :=
    fun a b hab ↦ Finset.sum_lt_sum_of_subset (Finset.range_mono hab.le)
      (Finset.mem_range.mpr hab) Finset.notMem_range_self (pow_pos hg_pos a)
      (fun _ _ _ ↦ pow_nonneg hg_pos.le _)
  have hu_int : u ∈ uGridInterior M := by
    rw [mem_uGridInterior_iff]
    refine ⟨fun i₁ i₂ hlt ↦ div_lt_div_of_pos_right (hsum_lt _ _ (by omega)) (by linarith),
      fun i ↦ ⟨div_pos (lt_of_eq_of_lt (Finset.sum_range_zero _).symm
        (hsum_lt 0 _ (Nat.succ_pos _))) (by linarith), ?_⟩⟩
    change (∑ j ∈ Finset.range (i.val + 1), g ^ j) / S < 1
    rw [div_lt_one (by linarith)]; change _ < geomPoly M g; rw [geomPoly_def]
    exact hsum_lt _ _ (by omega)
  refine ⟨u, hu_int, ?_⟩
  have hgeom (k : ℕ) (hk : k ≤ M) : uExt M u k = (∑ j ∈ Finset.range k, g ^ j) / S := by
    rcases k with _ | m
    · simp
    · by_cases hm : m < M - 1
      · change uExt M u (Fin.val ⟨m, hm⟩ + 1) = _; rw [uExt_succ]; rfl
      · rw [show m + 1 = M by omega, uExt_M (by omega),
          show ∑ j ∈ Finset.range M, g ^ j = S from (geomPoly_def M g).symm, div_self (by linarith)]
  have hbranch (i : Fin M) : etaBranchOfGamma M i u g = hFun M g := by
    rw [etaBranchOfGamma_def, hFun_eq_inv_geomPoly hg_lt.ne, hgeom (i.val + 1) i.isLt,
      hgeom i.val i.isLt.le]
    have hrec : ∑ j ∈ Finset.range (i.val + 1), g ^ j =
        1 + g * ∑ j ∈ Finset.range i.val, g ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [← pow_succ']; ring
    rw [show ((∑ j ∈ Finset.range (i.val + 1), g ^ j) / S -
      g * ((∑ j ∈ Finset.range i.val, g ^ j) / S)) = 1 / S by rw [hrec]; ring, one_div]
  rw [payoff_eq_of_ne_top (by omega : 0 < M) hα₀_top]
  have hsup_eq : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun i : Fin M ↦ etaBranchOfGamma M i u g) = hFun M g := by
    rw [show (fun i : Fin M ↦ etaBranchOfGamma M i u g) = fun _ ↦ hFun M g from funext hbranch]
    exact Finset.sup'_const _ _
  dsimp only [g] at hsup_eq; rw [hsup_eq, sub_self]

private theorem exists_uGridInterior_le_optExp {d M₁ : ℕ} (hd : 1 ≤ d) (hM₁ : 2 ≤ M₁)
    {β : ℝ} (hβ0 : 0 < β) {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) (hfin : ∃ α₀ ∈ K, α₀ ≠ ⊤) :
    ∃ u ∈ uGridInterior M₁, ∀ α ∈ K, payoff d M₁ β u α ≤ optExp d M₁ β K := by
  by_cases hnt : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂
  · obtain ⟨u, hu, hmin, hopt⟩ :=
      exists_isMinOn_psiObj hd (by omega : 1 ≤ M₁) hβ0 hK_ne hK_comp hK_sub
    obtain ⟨hint, _⟩ := isMinOn_psiObj_mem_uGridInterior hd hM₁ hβ0 hnt hK_comp hK_sub hu hmin
    exact ⟨u, hint, fun α hα ↦ hopt ▸ payoff_le_psiObj hd hM₁ hβ0 hK_sub hu hα⟩
  · rcases hfin with ⟨α₀, hα₀, hα₀_top⟩
    obtain ⟨u, hint, hpay0⟩ := singleton_uGridInterior_of_ne_top hd hM₁ hβ0 (hK_sub hα₀) hα₀_top
    have hopt0 := optExp_nonneg hd hM₁ hβ0 hK_ne hK_comp hK_sub
    refine ⟨u, hint, fun α hα ↦ ?_⟩
    have heq : α = α₀ := by by_contra hne; exact hnt ⟨α, hα, α₀, hα₀, hne⟩
    subst heq; linarith

private theorem uExt_diff_le_exponent_of_payoff_le {d M₁ : ℕ} (hM₁ : 2 ≤ M₁) {β : ℝ}
    {K : Set ℝ≥0∞} {u : EuclideanSpace ℝ (Fin (M₁ - 1))} {α : ℝ≥0∞}
    (hpay : payoff d M₁ β u α ≤ optExp d M₁ β K) :
    (uExt M₁ u 1 ≤ oracleExponent d M₁ β α + optExp d M₁ β K) ∧
    (α ≠ ⊤ → ∀ j : Fin M₁, uExt M₁ u (j.val + 1) - batchGamma d β α * uExt M₁ u j.val ≤
      oracleExponent d M₁ β α + optExp d M₁ β K) := by
  by_cases htop : α = ⊤
  · subst htop; rw [payoff_top] at hpay; rw [oracleExponent_top, zero_add]
    exact ⟨hpay, fun h ↦ absurd rfl h⟩
  · have hM1_pos : 0 < M₁ := by omega
    rw [payoff_eq_of_ne_top hM1_pos htop] at hpay
    have hor : oracleExponent d M₁ β α = hFun M₁ (batchGamma d β α) := by
      rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ absurd h htop]
    have hfin : ∀ j : Fin M₁, uExt M₁ u (j.val + 1) - batchGamma d β α * uExt M₁ u j.val ≤
        oracleExponent d M₁ β α + optExp d M₁ β K := fun j ↦ by
      have hsup := Finset.le_sup' (f := fun i : Fin M₁ ↦
        etaBranchOfGamma M₁ i u (batchGamma d β α)) (Finset.mem_univ j)
      rw [etaBranchOfGamma_def] at hsup; linarith
    exact ⟨by simpa [uExt_zero, mul_zero, sub_zero] using hfin ⟨0, hM1_pos⟩, fun _ ↦ hfin⟩

end GreedyHelpers

/-! ### Greedy index chain and adaptive side-count recursion -/

section GreedyChain

/-- Greedy index chain selecting indices where `X` grows by at least a factor of `4`. -/
noncomputable def greedyList (M₁ : ℕ) (X : ℕ → ℝ) : ℕ → ℕ → ℝ → List ℕ
  | 0, k, _ => [k]
  | fuel + 1, k, target =>
    let S := (Finset.Icc (k + 1) (M₁ - 1)).filter fun j ↦ 4 * target ≤ X j
    if hS : S.Nonempty then k :: greedyList M₁ X fuel (S.min' hS) (X (S.min' hS)) else [k]

theorem greedyList_def (M₁ : ℕ) (X : ℕ → ℝ) (fuel k : ℕ) (target : ℝ) :
    greedyList M₁ X fuel k target =
      match fuel with
      | 0 => [k]
      | fuel' + 1 =>
        let S := (Finset.Icc (k + 1) (M₁ - 1)).filter fun j ↦ 4 * target ≤ X j
        if hS : S.Nonempty then k :: greedyList M₁ X fuel' (S.min' hS) (X (S.min' hS))
        else [k] := by
  cases fuel <;> rfl

/-- Threshold sequence extracted along a greedy index chain `L`. -/
noncomputable def greedyVal (X : ℕ → ℝ) (L : List ℕ) (t₀ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then t₀ else X (L.getD s 1)

theorem greedyVal_def (X : ℕ → ℝ) (L : List ℕ) (t₀ : ℝ) (s : ℕ) :
    greedyVal X L t₀ s = if s = 0 then t₀ else X (L.getD s 1) := by rfl

private theorem greedyList_spec (M₁ : ℕ) (X : ℕ → ℝ) (hM₁ : 2 ≤ M₁) (hX_nn : ∀ j, 0 ≤ X j) :
    ∀ (fuel k : ℕ) (target : ℝ), 1 ≤ k → k ≤ M₁ - 1 → M₁ - 1 - k ≤ fuel → X k ≤ target →
      let L := greedyList M₁ X fuel k target
      1 ≤ L.length ∧ k + L.length ≤ M₁ ∧ L.getD 0 1 = k ∧
      (∀ s < L.length, 1 ≤ L.getD s 1 ∧ L.getD s 1 ≤ M₁ - 1) ∧
      (∀ s, s + 1 < L.length → 4 * greedyVal X L target s ≤ greedyVal X L target (s + 1)) ∧
      (∀ s, s + 1 < L.length → let j := L.getD (s + 1) 1 - 1
        1 ≤ j ∧ j + 1 = L.getD (s + 1) 1 ∧ j + 1 ≤ M₁ - 1 ∧
          X j ≤ 4 * greedyVal X L target s) ∧
      X (M₁ - 1) ≤ 4 * greedyVal X L target (L.length - 1) := by
  intro fuel; induction fuel with
  | zero =>
    intro k target hk1 hkM _ htarg
    simp only [greedyList, List.length_singleton, le_refl, true_and]
    refine ⟨by omega, rfl, fun s hs ↦ ?_, fun _ hs ↦ by omega, fun _ hs ↦ by omega, ?_⟩
    · obtain rfl : s = 0 := by omega
      simpa using ⟨hk1, hkM⟩
    · simp only [Nat.sub_self, greedyVal, ↓reduceIte]
      rw [show k = M₁ - 1 by omega] at htarg; linarith [(hX_nn (M₁ - 1)).trans htarg]
  | succ fuel ih =>
    intro k target hk1 hkM hfuel htarg
    let S := (Finset.Icc (k + 1) (M₁ - 1)).filter fun j ↦ 4 * target ≤ X j
    by_cases hS : S.Nonempty
    · let k' := S.min' hS
      obtain ⟨hk'_icc, hk'_val⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
      obtain ⟨hk'_lo, hk'_hi⟩ := Finset.mem_Icc.mp hk'_icc
      rcases ih k' (X k') (by omega) hk'_hi (by omega) le_rfl with
        ⟨_, hL'_len, hL'_hd, hL'_mem, hL'_grow, hL'_pred, hL'_tail⟩
      set L' := greedyList M₁ X fuel k' (X k')
      have hL_eq : greedyList M₁ X (fuel + 1) k target = k :: L' := by
        dsimp only [greedyList]; split_ifs <;> [rfl; contradiction]
      rw [hL_eq]
      have hval_succ (m : ℕ) : greedyVal X (k :: L') target (m + 1) = greedyVal X L' (X k') m := by
        dsimp [greedyVal]; rcases m with _ | m
        · rw [List.getD_cons_succ, hL'_hd]; simp
        · rw [List.getD_cons_succ]; rfl
      refine ⟨by simp, by simp only [List.length_cons]; omega, by simp,
        fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
      · rcases s with _ | m
        · simpa using ⟨hk1, hkM⟩
        · simpa [List.getD_cons_succ] using hL'_mem m (by simpa using hs)
      · rcases s with _ | m
        · rw [zero_add, hval_succ 0]; simp only [greedyVal, ↓reduceIte]; exact hk'_val
        · rw [hval_succ m, hval_succ (m + 1)]; exact hL'_grow m (by simpa using hs)
      · rcases s with _ | m
        · dsimp only; rw [zero_add, List.getD_cons_succ, hL'_hd]; simp only [greedyVal, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, ?_⟩
          by_cases hjk : k' - 1 = k
          · rw [hjk]; linarith [(hX_nn k).trans htarg]
          · by_contra hgt; push Not at hgt
            have hle := Finset.min'_le S (k' - 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt.le⟩)
            change k' ≤ k' - 1 at hle; omega
        · rw [List.getD_cons_succ, hval_succ m]; exact hL'_pred m (by simpa using hs)
      · rw [show (k :: L').length - 1 = (L'.length - 1) + 1 by simp only [List.length_cons]; omega,
          hval_succ (L'.length - 1)]; exact hL'_tail
    · have hL_eq : greedyList M₁ X (fuel + 1) k target = [k] := by
        dsimp only [greedyList]; split_ifs with h <;> [exact absurd h hS; rfl]
      rw [hL_eq]; simp only [List.length_singleton, le_refl, true_and]
      refine ⟨by omega, rfl, fun s hs ↦ ?_, fun _ hs ↦ by omega, fun _ hs ↦ by omega, ?_⟩
      · obtain rfl : s = 0 := by omega
        simpa using ⟨hk1, hkM⟩
      · simp only [Nat.sub_self, greedyVal, ↓reduceIte]
        by_cases hk_last : k = M₁ - 1
        · rw [← hk_last]; linarith [(hX_nn k).trans htarg]
        · by_contra hgt; push Not at hgt
          exact hS ⟨M₁ - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hgt.le⟩⟩

/-- Adaptive grid side-count recursion driven by greedy threshold sequence `Y`. -/
noncomputable def adaptiveRecN (r : ℕ) (Y : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | s + 1 =>
      if s < r then adaptiveRecN r Y s * Nat.floor (Y s / (adaptiveRecN r Y s : ℝ))
      else adaptiveRecN r Y s

theorem adaptiveRecN_def (r : ℕ) (Y : ℕ → ℝ) (s : ℕ) :
    adaptiveRecN r Y s =
      match s with
      | 0 => 1
      | s' + 1 =>
        if s' < r then adaptiveRecN r Y s' * Nat.floor (Y s' / (adaptiveRecN r Y s' : ℝ))
        else adaptiveRecN r Y s' := by
  cases s <;> rfl

private theorem adaptiveRecN_spec {r G₀ : ℕ} {Y : ℕ → ℝ} (hr : 1 ≤ r) (hG₀_ge4 : 4 ≤ G₀)
    (hG₀ : 2 * (G₀ : ℝ) ≤ Y 0) (hY_step : ∀ s, s + 1 < r → 4 * Y s ≤ Y (s + 1)) :
    let g : ℕ → ℕ := fun l ↦ if l < r then Nat.floor (Y l / (adaptiveRecN r Y l : ℝ)) else 1
    (∀ i, gridSideCount g i = adaptiveRecN r Y i) ∧
    (∀ i ≤ r, 1 ≤ adaptiveRecN r Y i ∧ 4 ^ i ≤ adaptiveRecN r Y i ∧
      (1 ≤ i → (1 / 2 : ℝ) * Y (i - 1) ≤ (adaptiveRecN r Y i : ℝ) ∧
        (adaptiveRecN r Y i : ℝ) ≤ Y (i - 1))) ∧
    G₀ ≤ g 0 ∧ (∀ l < r, 4 ≤ g l) ∧ (∀ l, 1 ≤ g l) := by
  intro g
  have hG₀_r : (4 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_ge4
  have hY0 : (8 : ℝ) ≤ Y 0 := by linarith
  have hY_ge4 (l : ℕ) (hl : l < r) (hm_ub : 1 ≤ l → (adaptiveRecN r Y l : ℝ) ≤ Y (l - 1)) :
      4 * (adaptiveRecN r Y l : ℝ) ≤ Y l := by
    rcases l with _ | k
    · simp [adaptiveRecN]; linarith
    · exact (mul_le_mul_of_nonneg_left (hm_ub (Nat.succ_pos k)) (by norm_num)).trans
        (by simpa [Nat.add_sub_cancel] using hY_step k (by omega))
  have hinv : ∀ i ≤ r, 1 ≤ adaptiveRecN r Y i ∧ 4 ^ i ≤ adaptiveRecN r Y i ∧
      (1 ≤ i → (1 / 2 : ℝ) * Y (i - 1) ≤ (adaptiveRecN r Y i : ℝ) ∧
        (adaptiveRecN r Y i : ℝ) ≤ Y (i - 1)) := by
    intro i hi; induction i with
    | zero => simp [adaptiveRecN]
    | succ m ih =>
      rcases ih (by omega) with ⟨hm1, hm4, hm_bnd⟩
      have hm_lt : m < r := by omega
      have hm_pos : (0 : ℝ) < adaptiveRecN r Y m := Nat.cast_pos.mpr hm1
      have hYm_ge := hY_ge4 m hm_lt fun h ↦ (hm_bnd h).2
      have hYm_pos : 0 < Y m := by linarith
      set f := Nat.floor (Y m / (adaptiveRecN r Y m : ℝ))
      have hf_ge4 : 4 ≤ f := Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by norm_num; linarith))
      have hstep_eq : adaptiveRecN r Y (m + 1) = adaptiveRecN r Y m * f := by
        rw [adaptiveRecN, ite_eq_left_iff.mpr fun h ↦ absurd hm_lt h]
      have hub : (adaptiveRecN r Y (m + 1) : ℝ) ≤ Y m := by
        rw [hstep_eq, Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hYm_pos.le hm_pos.le))
          hm_pos.le).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
      have hlb : (1 / 2 : ℝ) * Y m ≤ (adaptiveRecN r Y (m + 1) : ℝ) := by
        have hfl := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (Y m / (adaptiveRecN r Y m : ℝ)))
        have hmul : (adaptiveRecN r Y m : ℝ) * (Y m / (adaptiveRecN r Y m : ℝ) - 1) ≤
            (adaptiveRecN r Y (m + 1) : ℝ) := by
          rw [hstep_eq, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hfl.le hm_pos.le
        rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne', mul_one] at hmul; linarith
      refine ⟨by rw [hstep_eq]; exact Nat.mul_pos hm1 (by omega),
        by rw [hstep_eq, pow_succ]; exact Nat.mul_le_mul hm4 hf_ge4, fun _ ↦ ?_⟩
      rw [Nat.add_sub_cancel]; exact ⟨hlb, hub⟩
  have hrec_eq : ∀ i, gridSideCount g i = adaptiveRecN r Y i := fun i ↦ by
    induction i with
    | zero => rw [gridSideCount_zero, adaptiveRecN]
    | succ l ih => rw [gridSideCount_succ, ih, adaptiveRecN]; dsimp [g]; split_ifs <;> [rfl; simp]
  have hg_ge4 : ∀ l < r, 4 ≤ g l := fun l hl ↦ by
    dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
    have h4 := hY_ge4 l hl (fun h ↦ ((hinv l (by omega)).2.2 h).2)
    exact Nat.le_floor ((le_div_iff₀ (Nat.cast_pos.mpr (hinv l (by omega)).1)).mpr
      (by norm_num; linarith))
  refine ⟨hrec_eq, hinv, ?_, hg_ge4, fun l ↦ ?_⟩
  · dsimp [g]; split_ifs
    · rw [adaptiveRecN, Nat.cast_one, div_one]; exact Nat.le_floor (by linarith)
    · omega
  · by_cases hl : l < r
    · exact le_trans (by norm_num) (hg_ge4 l hl)
    · dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]

end GreedyChain

/-! ### Schedule bounds and greedy `RoBIN` regret theorem -/

section GreedyScheduleBounds

private theorem clen_u_bounds {d T : ℕ} (hT2 : 2 ≤ T) {cLow D thresh : ℝ}
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d)
    (hD_ge1 : 1 ≤ D) (hth_ge1 : 1 ≤ thresh)
    (hT_ge : max 2 (Nat.ceil ((4 * (192 * ((3 : ℝ) ^ d / cLow)) * thresh ^ D) ^ 2)) ≤ T) :
    let Clen_coef := 120 * ((3 : ℝ) ^ d / cLow)
    let C_len := 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow)
    let U := (T : ℝ) / (4 * C_len)
    1 ≤ C_len ∧ C_len ≤ Clen_coef * Real.log T ∧ thresh ≤ U ^ (1 / D) ∧ 1 ≤ U ∧ U ≤ T := by
  intro Clen_coef C_len U
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hcLow_ratio : (1 : ℝ) ≤ (3 : ℝ) ^ d / cLow := (one_le_div hcLow_pos).mpr <|
    hcLow.trans ((pow_le_one₀ (by norm_num) (by norm_num)).trans (one_le_pow₀ (by norm_num)))
  let Klog := 192 * ((3 : ℝ) ^ d / cLow)
  have hKlog_pos : 0 < Klog := by positivity
  have hlog_four := one_le_log_four_mul_cube_of_one_le hT1
  have hC_ge1 : 1 ≤ C_len := by dsimp [C_len]; nlinarith
  have hT_rt : 0 < (T : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hC_ub : C_len ≤ Klog * (T : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hT_rt; rw [Real.log_rpow hT_pos] at h1
    have h2 : 1 ≤ (T : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hT_ge1 (by norm_num)
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_rt : Real.log (4 * (T : ℝ) ^ 3) ≤ 8 * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_pos hT_pos 3).ne', Real.log_pow]; push_cast; linarith
    dsimp [C_len, Klog]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_rt (by norm_num))
      (by positivity)).trans_eq (by ring)
  have hClen_log : C_len ≤ Clen_coef * Real.log T := by
    have h5 := log_four_mul_cube_le_five_mul_log hT2
    dsimp [C_len, Clen_coef]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num))
      (by positivity)).trans_eq (by ring)
  have hth_pow_U : thresh ^ D ≤ U := by
    have hceil_le : (Nat.ceil ((4 * Klog * thresh ^ D) ^ 2) : ℝ) ≤ (T : ℝ) := by
      dsimp [Klog]; exact_mod_cast (le_max_right 2 _).trans hT_ge
    have h2 := Real.rpow_le_rpow (sq_nonneg _) ((Nat.le_ceil _).trans hceil_le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hT_split : (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hT_pos]; norm_num
    calc thresh ^ D ≤ (T : ℝ) ^ (1 / 2 : ℝ) / (4 * Klog) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = ((T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ)) /
            (4 * (Klog * (T : ℝ) ^ (1 / 2 : ℝ))) := by field_simp [hKlog_pos.ne', hT_rt.ne']
      _ = (T : ℝ) / (4 * (Klog * (T : ℝ) ^ (1 / 2 : ℝ))) := by rw [← hT_split]
      _ ≤ (T : ℝ) / (4 * C_len) := by gcongr
  have hth_UD : thresh ≤ U ^ (1 / D) := by
    have h1 := Real.rpow_le_rpow (by positivity) hth_pow_U (by positivity : 0 ≤ 1 / D)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hD_pos.ne', Real.rpow_one] at h1
  exact ⟨hC_ge1, hClen_log, hth_UD, (Real.one_le_rpow hth_ge1 hD_pos.le).trans hth_pow_U,
    div_le_self hT_pos.le (by linarith)⟩

private theorem binWidth_rpow_neg_le {D : ℝ} {Y : ℕ → ℝ} {g recN : ℕ → ℕ} (hD_pos : 0 < D)
    (hrec_eq : ∀ i, gridSideCount g i = recN i) {i : ℕ}
    (hi_ub : (recN i : ℝ) ≤ Y (i - 1)) : (binWidth g i) ^ (-D) ≤ (Y (i - 1)) ^ D := by
  rw [binWidth_def, hrec_eq, Real.inv_rpow (Nat.cast_nonneg _),
    Real.rpow_neg (Nat.cast_nonneg _), inv_inv]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hi_ub hD_pos.le

private theorem greedy_delta_sum_lt {r T : ℕ} {C_len U D : ℝ} {Y : ℕ → ℝ} {g recN : ℕ → ℕ}
    (hr : 1 ≤ r) (hC_ge1 : 1 ≤ C_len) (hU_ge1 : 1 ≤ U) (hD_ge1 : 1 ≤ D)
    (hU_def : U = (T : ℝ) / (4 * C_len)) (hY_nn : ∀ s, 0 ≤ Y s) (hY_last : Y (r - 1) ≤ U ^ (1 / D))
    (hY_step : ∀ s, s + 1 < r → 4 * Y s ≤ Y (s + 1)) (hrec_eq : ∀ i, gridSideCount g i = recN i)
    (hrec_inv : ∀ i ≤ r, 4 ^ i ≤ recN i ∧
      (1 ≤ i → (1 / 2 : ℝ) * Y (i - 1) ≤ (recN i : ℝ) ∧ (recN i : ℝ) ≤ Y (i - 1))) :
    ∑ i ∈ Finset.Icc 1 r, Nat.ceil (C_len * (binWidth g i) ^ (-D)) < T := by
  have hC_pos : 0 < C_len := by linarith
  have hU_pos : 0 < U := by linarith
  have hD_pos : 0 < D := by linarith
  have hT_eq : 4 * C_len * U = T := by rw [hU_def]; field_simp [hC_pos.ne']
  have ha_step : ∀ s, s + 1 < r → 2 * (Y s) ^ D ≤ (Y (s + 1)) ^ D := fun s hs ↦ by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ D :=
      (Real.rpow_one 4).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hD_ge1)
    have hpow := Real.rpow_le_rpow (mul_nonneg (by norm_num) (hY_nn s)) (hY_step s hs) hD_pos.le
    rw [Real.mul_rpow (by norm_num) (hY_nn s)] at hpow; nlinarith [Real.rpow_nonneg (hY_nn s) D]
  have hsum_Y : ∑ s ∈ Finset.range r, (Y s) ^ D ≤ 2 * U := by
    have hsum := geom_sum_range_le_two_mul_last hr (fun s ↦ Real.rpow_nonneg (hY_nn s) D) ha_step
    have hlast : (Y (r - 1)) ^ D ≤ U := by
      have h1 := Real.rpow_le_rpow (hY_nn (r - 1)) hY_last hD_pos.le
      rwa [← Real.rpow_mul hU_pos.le, one_div_mul_cancel hD_pos.ne', Real.rpow_one] at h1
    linarith
  have hbij : ∑ i ∈ Finset.Icc 1 r, (Y (i - 1)) ^ D = ∑ s ∈ Finset.range r, (Y s) ^ D :=
    Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by
        have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1; omega)
      (fun s hs ↦ ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hs⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_real : (∑ i ∈ Finset.Icc 1 r, (Nat.ceil (C_len * (binWidth g i) ^ (-D)) : ℝ)) ≤
      (r : ℝ) + (T : ℝ) / 2 := by
    have h1 : ∀ i ∈ Finset.Icc 1 r,
        (Nat.ceil (C_len * (binWidth g i) ^ (-D)) : ℝ) ≤ 1 + C_len * (Y (i - 1)) ^ D :=
      fun i hi ↦ (Nat.ceil_lt_add_one (mul_nonneg hC_pos.le
        (Real.rpow_nonneg (binWidth_nonneg g i) (-D)))).le.trans (by
          rw [add_comm]; gcongr; exact binWidth_rpow_neg_le hD_pos hrec_eq
            ((hrec_inv i (Finset.mem_Icc.mp hi).2).2 (Finset.mem_Icc.mp hi).1).2)
    calc _ ≤ ∑ i ∈ Finset.Icc 1 r, (1 + C_len * (Y (i - 1)) ^ D) := Finset.sum_le_sum h1
      _ = (r : ℝ) + C_len * ∑ s ∈ Finset.range r, (Y s) ^ D := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            ← Finset.mul_sum, hbij]; simp
      _ ≤ (r : ℝ) + (T : ℝ) / 2 := by linarith [mul_le_mul_of_nonneg_left hsum_Y hC_pos.le]
  have h2pow_fn : ∀ n : ℕ, 2 * n ≤ 4 ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have := Nat.one_le_pow m 4 (by decide); rw [pow_succ]
      calc 2 * (m + 1) = 2 * m + 2 := by ring
        _ ≤ 4 ^ m + 2 * 4 ^ m := by linarith
        _ ≤ 4 ^ m * 4 := by linarith
  have h4_le : ((4 ^ r : ℕ) : ℝ) ≤ (recN r : ℝ) := by exact_mod_cast (hrec_inv r le_rfl).1
  have hrec_le_U : (recN r : ℝ) ≤ U := ((hrec_inv r le_rfl).2 hr).2.trans (hY_last.trans
    ((Real.rpow_le_rpow_of_exponent_le hU_ge1 ((div_le_one hD_pos).mpr hD_ge1)).trans_eq
      (Real.rpow_one U)))
  have hU_lt_T : U < T := by nlinarith
  have hr_cast : (r : ℝ) ≤ ((4 ^ r : ℕ) : ℝ) / 2 := by
    have : (2 : ℝ) * (r : ℝ) ≤ ((4 ^ r : ℕ) : ℝ) := by exact_mod_cast h2pow_fn r
    linarith
  exact_mod_cast (by linarith :
    (∑ i ∈ Finset.Icc 1 r, (Nat.ceil (C_len * (binWidth g i) ^ (-D)) : ℝ)) < T)

private theorem roBIN_radius_le_of_g0 {β L δ₀ : ℝ} {d M_act G₀ : ℕ} {g : ℕ → ℕ}
    (hβ0 : 0 < β) (hL : 0 < L) (hδ₀ : 0 < δ₀) (hG₀_pos : 0 < G₀)
    (hg1 : ∀ l, 1 ≤ g l) (hg_zero : G₀ ≤ g 0)
    (hG₀_ceil : Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β)) ≤ G₀) :
    ∀ i ∈ Finset.Icc 2 M_act, roBINBufferConst β L d * (binWidth g (i - 1)) ^ β ≤ δ₀ := by
  intro i hi
  have hbuf_pos := roBINBufferConst_pos hL.le d (β := β)
  have hG₀_r : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr hG₀_pos
  have hw1_eq : binWidth g 1 = (g 0 : ℝ)⁻¹ := by
    rw [binWidth_def, gridSideCount_succ, gridSideCount_zero, one_mul]
  have hpow_le : (binWidth g (i - 1)) ^ β ≤ (G₀ : ℝ) ^ (-β) :=
    (Real.rpow_le_rpow (binWidth_nonneg g _)
      (binWidth_anti hg1 (by have := (Finset.mem_Icc.mp hi).1; omega : 1 ≤ i - 1)) hβ0.le).trans
      (by rw [hw1_eq, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg hG₀_r.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hG₀_r _)
            (Real.rpow_le_rpow hG₀_r.le (by exact_mod_cast hg_zero) hβ0.le))
  have hdiv_nn := div_nonneg hbuf_pos.le hδ₀.le
  have hge : (roBINBufferConst β L d / δ₀) ^ (1 / β) ≤ (G₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hG₀_ceil)
  have hpow_ge : roBINBufferConst β L d / δ₀ ≤ (G₀ : ℝ) ^ β := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn _) hge hβ0.le
    rwa [← Real.rpow_mul hdiv_nn, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
  refine (mul_le_mul_of_nonneg_left hpow_le hbuf_pos.le).trans ?_
  rw [Real.rpow_neg hG₀_r.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hG₀_r β)]
  linarith [(div_le_iff₀ hδ₀).mp hpow_ge]

private theorem batch_regret_term_le {U T D Clen_coef C_len γ u_hi u_lo Y_prev E k_coef len : ℝ}
    {rec_b : ℕ} (hU_pos : 0 < U) (hU_ge1 : 1 ≤ U) (hU_le_T : U ≤ T) (hD_pos : 0 < D)
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hC_len_pos : 0 < C_len)
    (hClen_log : C_len ≤ Clen_coef * Real.log T) (hE_nn : 0 ≤ E) (hk_nn : 0 ≤ k_coef)
    (hlen_le : len ≤ k_coef * C_len * U ^ u_hi) (hrec_pos : 1 ≤ rec_b)
    (hrec_lb : (1 / 2 : ℝ) * Y_prev ≤ (rec_b : ℝ)) (hX_le : U ^ (u_lo / D) ≤ 4 * Y_prev)
    (hu_exp : u_hi - γ * u_lo ≤ E) :
    len * ((rec_b : ℝ)⁻¹) ^ (γ * D) ≤
      k_coef * Clen_coef * 8 ^ D * Real.log T * (T : ℝ) ^ E := by
  set X_lo := U ^ (u_lo / D)
  have hX_pos : 0 < X_lo := Real.rpow_pos_of_pos hU_pos _
  have hrec_rp : (0 : ℝ) < (rec_b : ℝ) := Nat.cast_pos.mpr hrec_pos
  have hbw_le : (rec_b : ℝ)⁻¹ ≤ 8 * X_lo⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hrec_rp hX_pos]; linarith
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hrec_rp.le) hbw_le (mul_nonneg hγ_pos.le hD_pos.le)
  rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hX_pos.le)] at hpow
  have h8_le : (8 : ℝ) ^ (γ * D) ≤ (8 : ℝ) ^ D :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_of_le_one_left hD_pos.le hγ_lt1.le)
  have hX_pow : (X_lo⁻¹) ^ (γ * D) = U ^ (-(γ * u_lo)) := by
    dsimp [X_lo]; rw [← Real.rpow_neg hU_pos.le, ← Real.rpow_mul hU_pos.le]
    congr 1; field_simp [hD_pos.ne']
  have hw_le : ((rec_b : ℝ)⁻¹) ^ (γ * D) ≤ 8 ^ D * U ^ (-(γ * u_lo)) := hpow.trans (by
    rw [hX_pow]; exact mul_le_mul_of_nonneg_right h8_le (Real.rpow_nonneg hU_pos.le _))
  have hU_exp := rpow_le_rpow_of_le_of_one_le hU_ge1 hU_le_T hu_exp hE_nn
  have hlog_nn : 0 ≤ Clen_coef * Real.log T := hC_len_pos.le.trans hClen_log
  calc len * ((rec_b : ℝ)⁻¹) ^ (γ * D)
      ≤ (k_coef * C_len * U ^ u_hi) * (8 ^ D * U ^ (-(γ * u_lo))) :=
        mul_le_mul hlen_le hw_le (Real.rpow_nonneg (inv_nonneg.mpr hrec_rp.le) _) (by positivity)
    _ = k_coef * C_len * 8 ^ D * U ^ (u_hi - γ * u_lo) := by
        rw [sub_eq_add_neg, Real.rpow_add hU_pos]; ring
    _ ≤ k_coef * (Clen_coef * Real.log T) * 8 ^ D * (T : ℝ) ^ E := by gcongr
    _ = _ := by ring

/-- Valid `M`-batch `RoBIN` schedule on the trivial split grid (`g ≡ 1`, `t_k = k` for `k < M`),
used in the finite small-horizon regime `T < T₀`. -/
noncomputable def roBINSmallPolicy (β L : ℝ) (d M T : ℕ) : BatchedPolicy d M T :=
  roBINPolicy β L d M T (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun k ↦ if k < M then k else T)
    (fun _ ↦ 0)

theorem roBINSmallPolicy_def (β L : ℝ) (d M T : ℕ) :
    roBINSmallPolicy β L d M T =
      roBINPolicy β L d M T (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun k ↦ if k < M then k else T)
        (fun _ ↦ 0) := by rfl

theorem isFixedGrid_roBINSmallPolicy (β L : ℝ) (d M T : ℕ) :
    (roBINSmallPolicy β L d M T).IsFixedGrid :=
  isFixedGrid_roBINPolicy _ _ _ _ _ _ _ _ _

/-- Concrete fixed-grid `RoBIN` policy constructed from an interior variational grid
`u ∈ uGridInterior M₁`, greedy split factors `g`, and refined `M`-batch grid `tGrid₂`
(falling back to a valid `M`-batch `RoBIN` schedule when `T < T₀`). -/
noncomputable def roBINRefinedPolicy (d M₁ M T : ℕ) (β L cLow δ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin (M₁ - 1))) : BatchedPolicy d M T :=
  let D : ℝ := 2 * β + (d : ℝ)
  let Klog : ℝ := 192 * ((3 : ℝ) ^ d / cLow)
  let G₀ : ℕ := max 4 (Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β)))
  let T₀ : ℕ := max 2 (Nat.ceil ((4 * Klog * (2 * (G₀ : ℝ)) ^ D) ^ 2))
  if T < T₀ then roBINSmallPolicy β L d M T
  else
    let C_len : ℝ := 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow)
    let U : ℝ := (T : ℝ) / (4 * C_len)
    let X : ℕ → ℝ := fun j ↦ U ^ (uExt M₁ u j / D)
    let Y₀ : ℝ := max (2 * (G₀ : ℝ)) (X 1)
    let ks := greedyList M₁ X M₁ 1 Y₀
    let r := ks.length
    let M_act := r + 1
    let Y := greedyVal X ks Y₀
    let recN := adaptiveRecN r Y
    let g : ℕ → ℕ := fun l ↦ max 1 (if l < r then Nat.floor (Y l / (recN l : ℝ)) else 1)
    let hg1 : ∀ l, 1 ≤ g l := fun _ ↦ le_max_left _ _
    let Δ : ℕ → ℕ := fun i ↦ Nat.ceil (C_len * (binWidth g i) ^ (-D))
    let tGrid₁ : ℕ → ℕ :=
      fun k ↦ if k = 0 then 0 else if k < M_act then ∑ i ∈ Finset.Icc 1 k, Δ i else T
    let tGrid₂ : ℕ → ℕ :=
      @dite (ℕ → ℕ) (1 ≤ M_act ∧ M_act ≤ M ∧ M ≤ T ∧ IsValidBatchGrid M_act T tGrid₁)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_validBatchGrid_refinement h.1 h.2.1 h.2.2.1 h.2.2.2))
        (fun _ k ↦ if k < M then k else T)
    refinePolicy (M₂ := M) (roBINPolicy β L d M_act T g hg1 tGrid₁ (roBINMinCount β T g))
      tGrid₁ tGrid₂

theorem roBINRefinedPolicy_def (d M₁ M T : ℕ) (β L cLow δ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin (M₁ - 1))) :
    roBINRefinedPolicy d M₁ M T β L cLow δ₀ u =
      let D : ℝ := 2 * β + (d : ℝ)
      let Klog : ℝ := 192 * ((3 : ℝ) ^ d / cLow)
      let G₀ : ℕ := max 4 (Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β)))
      let T₀ : ℕ := max 2 (Nat.ceil ((4 * Klog * (2 * (G₀ : ℝ)) ^ D) ^ 2))
      if T < T₀ then roBINSmallPolicy β L d M T
      else
        let C_len : ℝ := 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow)
        let U : ℝ := (T : ℝ) / (4 * C_len)
        let X : ℕ → ℝ := fun j ↦ U ^ (uExt M₁ u j / D)
        let Y₀ : ℝ := max (2 * (G₀ : ℝ)) (X 1)
        let ks := greedyList M₁ X M₁ 1 Y₀
        let r := ks.length
        let M_act := r + 1
        let Y := greedyVal X ks Y₀
        let recN := adaptiveRecN r Y
        let g : ℕ → ℕ := fun l ↦ max 1 (if l < r then Nat.floor (Y l / (recN l : ℝ)) else 1)
        let hg1 : ∀ l, 1 ≤ g l := fun _ ↦ le_max_left _ _
        let Δ : ℕ → ℕ := fun i ↦ Nat.ceil (C_len * (binWidth g i) ^ (-D))
        let tGrid₁ : ℕ → ℕ :=
          fun k ↦ if k = 0 then 0 else if k < M_act then ∑ i ∈ Finset.Icc 1 k, Δ i else T
        let tGrid₂ : ℕ → ℕ :=
          @dite (ℕ → ℕ) (1 ≤ M_act ∧ M_act ≤ M ∧ M ≤ T ∧ IsValidBatchGrid M_act T tGrid₁)
            (Classical.propDecidable _)
            (fun h ↦
              Classical.choose (exists_validBatchGrid_refinement h.1 h.2.1 h.2.2.1 h.2.2.2))
            (fun _ k ↦ if k < M then k else T)
        refinePolicy (M₂ := M) (roBINPolicy β L d M_act T g hg1 tGrid₁ (roBINMinCount β T g))
          tGrid₁ tGrid₂ := by rfl

theorem isFixedGrid_roBINRefinedPolicy (d M₁ M T : ℕ) (β L cLow δ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin (M₁ - 1))) :
    (roBINRefinedPolicy d M₁ M T β L cLow δ₀ u).IsFixedGrid := by
  dsimp only [roBINRefinedPolicy]
  split_ifs
  · exact isFixedGrid_roBINSmallPolicy β L d M T
  all_goals exact isFixedGrid_refinePolicy _ _ _

/-- Concrete fixed-grid `RoBIN` policy (`Theorem 2`, `main.tex:845–853`) over the full
margin knowledge set `[0, d / β] ∪ {∞}`, instantiated at the unique variational minimizer
`optGridStd d M β`. -/
noncomputable def rbalgPolicy (d M T : ℕ) (β L cLow δ₀ : ℝ) : BatchedPolicy d M T :=
  roBINRefinedPolicy d M M T β L cLow δ₀ (optGridStd d M β)

theorem rbalgPolicy_def (d M T : ℕ) (β L cLow δ₀ : ℝ) :
    rbalgPolicy d M T β L cLow δ₀ =
      roBINRefinedPolicy d M M T β L cLow δ₀ (optGridStd d M β) := by rfl

theorem rbalgPolicy_isFixedGrid (d M T : ℕ) (β L cLow δ₀ : ℝ) :
    (rbalgPolicy d M T β L cLow δ₀).IsFixedGrid :=
  isFixedGrid_roBINRefinedPolicy d M M T β L cLow δ₀ (optGridStd d M β)

private theorem greedy_robin_regret_bound {d M₁ M T : ℕ} (hd : 1 ≤ d) (hM₁ : 2 ≤ M₁)
    (hM₁M : M₁ ≤ M) (hMT : M ≤ T) (hT2 : 2 ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀)
    {K : Set ℝ≥0∞} (hK_sub : K ⊆ marginKnowledgeSet d β)
    {u : EuclideanSpace ℝ (Fin (M₁ - 1))} (hu : u ∈ uGridInterior M₁)
    (hu_opt : ∀ α ∈ K, payoff d M₁ β u α ≤ optExp d M₁ β K) (hopt_nn : 0 ≤ optExp d M₁ β K)
    (hT_ge : max 2 (Nat.ceil ((4 * (192 * ((3 : ℝ) ^ d / cLow)) *
      (2 * ((max 4 (Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β))) : ℕ) : ℝ)) ^
        (2 * β + (d : ℝ))) ^ 2)) ≤ T) :
    let D := 2 * β + (d : ℝ)
    let Cbuf := max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + (d : ℝ) / β)
    let Clen_coef := 120 * ((3 : ℝ) ^ d / cLow)
    let G₀ := max 4 (Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β)))
    let c_greedy := 4 * Clen_coef * (2 * (G₀ : ℝ)) ^ D + Cbuf * (6 * Clen_coef * 8 ^ D)
    ∀ α ∈ K, ∀ P ∈ envClass d β L cLow cHigh δ₀ D₀ α,
      expectedRegret P (roBINRefinedPolicy d M₁ M T β L cLow δ₀ u) ≤
        c_greedy * (M₁ : ℝ) * Real.log T *
          (T : ℝ) ^ (oracleExponent d M₁ β α + optExp d M₁ β K) := by
  intro D Cbuf Clen_coef G₀ c_greedy
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_ge1 : 1 ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hbuf_ge1 : 1 ≤ roBINBufferConst β L d := by
    rw [roBINBufferConst_def]
    linarith [mul_nonneg hL.le (Real.rpow_nonneg (Nat.cast_nonneg d) (β / 2))]
  have hG₀_ge4 : 4 ≤ G₀ := le_max_left _ _
  have hG₀_r : (4 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀_ge4
  have h2G₀_ge1 : (1 : ℝ) ≤ 2 * (G₀ : ℝ) := by linarith
  let C_len : ℝ := 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow)
  let U : ℝ := (T : ℝ) / (4 * C_len)
  obtain ⟨hC_len_ge1, hClen_log, h2G_le_UD, hU_ge1, hU_le_T⟩ :=
    clen_u_bounds hT2 hcLow_pos hcLow hD_ge1 h2G₀_ge1 hT_ge
  have hC_len_pos : 0 < C_len := lt_of_lt_of_le zero_lt_one hC_len_ge1
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hu_bnd := uExt_bounds_of_uGrid hM₁ (uGridInterior_subset_uGrid M₁ hu)
  let X : ℕ → ℝ := fun j ↦ U ^ (uExt M₁ u j / D)
  have hX_pos : ∀ j, 0 < X j := fun j ↦ Real.rpow_pos_of_pos hU_pos _
  have hX_ge1 : ∀ j ≤ M₁, 1 ≤ X j :=
    fun j hj ↦ Real.one_le_rpow hU_ge1 (div_nonneg (hu_bnd j hj).1 hD_pos.le)
  let Y₀ : ℝ := max (2 * (G₀ : ℝ)) (X 1); have hY₀_ge : 2 * (G₀ : ℝ) ≤ Y₀ := le_max_left _ _
  have hY₀_le_mul : Y₀ ≤ 2 * (G₀ : ℝ) * X 1 := max_le
    (le_mul_of_one_le_right (by positivity) (hX_ge1 1 (by omega)))
    (le_mul_of_one_le_left (hX_pos 1).le h2G₀_ge1)
  rcases greedyList_spec M₁ X hM₁ (fun j ↦ (hX_pos j).le) M₁ 1 Y₀ le_rfl (by omega)
    (by omega) (le_max_right _ _) with ⟨hr_pos, hr_len, _, hks_mem, hks_grow, hks_pred, hks_tail⟩
  set ks := greedyList M₁ X M₁ 1 Y₀; set r := ks.length
  set M_act := r + 1; set Y := greedyVal X ks Y₀
  have hY_ge1 : ∀ s, 1 ≤ Y s := fun s ↦ by
    rcases s with _ | m
    · change 1 ≤ Y₀; linarith
    · change 1 ≤ X (ks.getD (m + 1) 1)
      by_cases hm : m + 1 < r
      · exact hX_ge1 _ (by have := (hks_mem (m + 1) hm).2; omega)
      · have hnot : ks[m + 1]? = none := List.getElem?_eq_none (by omega)
        simp only [List.getD, hnot, Option.getD_none]; exact hX_ge1 1 (by omega)
  have hY_nn : ∀ s, 0 ≤ Y s := fun s ↦ zero_le_one.trans (hY_ge1 s)
  have hY_last_le : Y (r - 1) ≤ U ^ (1 / D) := by
    have hX_ub : ∀ j ≤ M₁, X j ≤ U ^ (1 / D) := fun j hj ↦
      Real.rpow_le_rpow_of_exponent_le hU_ge1 (div_le_div_of_nonneg_right (hu_bnd j hj).2 hD_pos.le)
    rcases eq_or_lt_of_le hr_pos with h1 | hgt
    · rw [← h1, Nat.sub_self]; exact max_le h2G_le_UD (hX_ub 1 (by omega))
    · rw [show r - 1 = (r - 2) + 1 by omega]; change X (ks.getD (r - 2 + 1) 1) ≤ _
      rw [show r - 2 + 1 = r - 1 by omega]
      exact hX_ub _ (by have := (hks_mem (r - 1) (by omega)).2; omega)
  set recN := adaptiveRecN r Y
  obtain ⟨hrec_eq_raw, hrec_inv_raw, hg_zero_raw, hg_ge4_raw, hg1_raw⟩ :=
    adaptiveRecN_spec hr_pos hG₀_ge4 (show 2 * (G₀ : ℝ) ≤ Y 0 from hY₀_ge) hks_grow
  let g_raw : ℕ → ℕ := fun l ↦ if l < r then Nat.floor (Y l / (recN l : ℝ)) else 1
  let g : ℕ → ℕ := fun l ↦ max 1 (g_raw l)
  have hg_eq : g = g_raw := funext fun l ↦ max_eq_right (hg1_raw l)
  have hg1 : ∀ l, 1 ≤ g l := fun _ ↦ le_max_left _ _
  have hrec_eq : ∀ i, gridSideCount g i = recN i := fun i ↦ by rw [hg_eq]; exact hrec_eq_raw i
  have hrec_inv : ∀ i ≤ r, 1 ≤ recN i ∧ 4 ^ i ≤ recN i ∧
      (1 ≤ i → (1 / 2 : ℝ) * Y (i - 1) ≤ (recN i : ℝ) ∧ (recN i : ℝ) ≤ Y (i - 1)) :=
    hrec_inv_raw
  have hg_zero : G₀ ≤ g 0 := by rw [hg_eq]; exact hg_zero_raw
  have hg_ge4 : ∀ l < r, 4 ≤ g l := fun l hl ↦ by rw [hg_eq]; exact hg_ge4_raw l hl
  let Δ : ℕ → ℕ := fun i ↦ Nat.ceil (C_len * (binWidth g i) ^ (-D))
  have hΔ_sum_lt : ∑ i ∈ Finset.Icc 1 (M_act - 1), Δ i < T := by
    rw [show M_act - 1 = r by omega]
    exact greedy_delta_sum_lt hr_pos hC_len_ge1 hU_ge1 hD_ge1 rfl hY_nn hY_last_le hks_grow
      hrec_eq fun i hi ↦ ⟨(hrec_inv i hi).2.1, (hrec_inv i hi).2.2⟩
  let tGrid₁ : ℕ → ℕ :=
    fun k ↦ if k = 0 then 0 else if k < M_act then ∑ i ∈ Finset.Icc 1 k, Δ i else T
  obtain ⟨hv₁, ht1_raw, htM_raw, htGrid₁_sub⟩ := isValidBatchGrid_of_deltas (by omega) Δ
    (fun i ↦ Nat.ceil_pos.mpr (mul_pos hC_len_pos (Real.rpow_pos_of_pos (binWidth_pos hg1 i) _)))
    hΔ_sum_lt
  have hcond_ref : 1 ≤ M_act ∧ M_act ≤ M ∧ M ≤ T ∧ IsValidBatchGrid M_act T tGrid₁ :=
    ⟨by omega, by omega, hMT, hv₁⟩
  let tGrid₂ : ℕ → ℕ :=
    Classical.choose (exists_validBatchGrid_refinement hcond_ref.1 hcond_ref.2.1
      hcond_ref.2.2.1 hcond_ref.2.2.2)
  have htGrid₂_spec : IsValidBatchGrid M T tGrid₂ ∧
      ∀ j ≤ M_act, ∃ k ≤ M, tGrid₂ k = tGrid₁ j :=
    Classical.choose_spec (exists_validBatchGrid_refinement hcond_ref.1 hcond_ref.2.1
      hcond_ref.2.2.1 hcond_ref.2.2.2)
  obtain ⟨hv₂, hsub⟩ := htGrid₂_spec
  let pol₁ := roBINPolicy β L d M_act T g hg1 tGrid₁ (roBINMinCount β T g)
  let pol := refinePolicy (M₂ := M) pol₁ tGrid₁ tGrid₂
  have hpol_eq : roBINRefinedPolicy d M₁ M T β L cLow δ₀ u = pol := by
    dsimp only [roBINRefinedPolicy]
    split_ifs with hT
    · exact absurd hT (Nat.not_lt.mpr hT_ge)
    · rfl
  intro α hα P hP
  rw [hpol_eq]
  have href := expectedRegret_refinePolicy P pol₁
    (roBINPolicy_nextEnd β L d M_act T g hg1 tGrid₁ (roBINMinCount β T g)) hv₁ hv₂ hsub
  have hg2 : ∀ l, l < M_act - 1 → 2 ≤ g l := fun l hl ↦ le_trans (by norm_num) (hg_ge4 l (by omega))
  have hlen_cond : ∀ b ∈ Finset.Icc 1 (M_act - 1),
      2 * max (roBINMinCount β T g b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
        ((3 : ℝ) ^ d / cLow) * (binWidth g b) ^ (-(d : ℝ)) ≤
        ((tGrid₁ b - tGrid₁ (b - 1) : ℕ) : ℝ) := fun b hb ↦ by
    rw [htGrid₁_sub b hb]
    have hpow : (binWidth g b) ^ (-(2 * β)) * (binWidth g b) ^ (-(d : ℝ)) =
        (binWidth g b) ^ (-D) := by
      rw [← Real.rpow_add (binWidth_pos hg1 b)]; dsimp [D]; congr 1; ring
    have hmax := max_roBINMinCount_le hβ0 hT1 hg1 b
    have hcoef_nn : 0 ≤ (3 : ℝ) ^ d / cLow * (binWidth g b) ^ (-(d : ℝ)) :=
      mul_nonneg (div_nonneg (pow_nonneg (by norm_num) d) hcLow_pos.le)
        (Real.rpow_nonneg (binWidth_nonneg g b) _)
    calc _ = 2 * max (roBINMinCount β T g b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
          ((3 : ℝ) ^ d / cLow * (binWidth g b) ^ (-(d : ℝ))) := by ring
      _ ≤ 2 * (12 * Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β))) *
            ((3 : ℝ) ^ d / cLow * (binWidth g b) ^ (-(d : ℝ))) := by gcongr
      _ = C_len * (binWidth g b) ^ (-D) := by dsimp [C_len]; rw [← hpow]; ring
      _ ≤ (Δ b : ℝ) := Nat.le_ceil _
  set E : ℝ := oracleExponent d M₁ β α + optExp d M₁ β K
  have hE_nn : 0 ≤ E := add_nonneg (oracleExponent_nonneg hd hβ0 (hK_sub hα)) hopt_nn
  have hu_pay := uExt_diff_le_exponent_of_payoff_le hM₁ (hu_opt α hα)
  have hΔ_Y_le : ∀ i ∈ Finset.Icc 1 r, (Δ i : ℝ) ≤ 2 * C_len * (Y (i - 1)) ^ D := fun i hi ↦ by
    have hceil := (Nat.ceil_lt_add_one (mul_nonneg hC_len_pos.le
      (Real.rpow_nonneg (binWidth_nonneg g i) (-D)))).le
    have hbw_le := binWidth_rpow_neg_le hD_pos hrec_eq
      ((hrec_inv i (Finset.mem_Icc.mp hi).2).2.2 (Finset.mem_Icc.mp hi).1).2
    have h1_le : 1 ≤ C_len * (Y (i - 1)) ^ D := (one_mul (1 : ℝ)).symm.trans_le
      (mul_le_mul hC_len_ge1 (Real.one_le_rpow (hY_ge1 (i - 1)) hD_pos.le)
        zero_le_one hC_len_pos.le)
    linarith [mul_le_mul_of_nonneg_left hbw_le hC_len_pos.le]
  have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  have hTE_nn : 0 ≤ (T : ℝ) ^ E := Real.rpow_nonneg hT_pos.le _
  have ht1_bnd : (tGrid₁ 1 : ℝ) ≤
      2 * Clen_coef * (2 * (G₀ : ℝ)) ^ D * Real.log T * (T : ℝ) ^ E := by
    rw [show (tGrid₁ 1 : ℝ) = (Δ 1 : ℝ) from by exact_mod_cast ht1_raw]
    have hY₀_pow : Y₀ ^ D ≤ (2 * (G₀ : ℝ)) ^ D * U ^ (uExt M₁ u 1) := by
      have hpow := Real.rpow_le_rpow (by linarith) hY₀_le_mul hD_pos.le
      rw [Real.mul_rpow (by positivity) (hX_pos 1).le] at hpow
      have hX1 : (X 1) ^ D = U ^ (uExt M₁ u 1) := by
        dsimp [X]; rw [← Real.rpow_mul hU_pos.le, div_mul_cancel₀ _ hD_pos.ne']
      rwa [hX1] at hpow
    have hΔ1_raw := hΔ_Y_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr_pos⟩)
    rw [Nat.sub_self] at hΔ1_raw; change (Δ 1 : ℝ) ≤ 2 * C_len * Y₀ ^ D at hΔ1_raw
    have hΔ1 : (Δ 1 : ℝ) ≤ 2 * C_len * ((2 * (G₀ : ℝ)) ^ D * U ^ (uExt M₁ u 1)) :=
      hΔ1_raw.trans (mul_le_mul_of_nonneg_left hY₀_pow (by positivity))
    have hU_bnd := rpow_le_rpow_of_le_of_one_le hU_ge1 hU_le_T hu_pay.1 hE_nn
    have hX_nn : 0 ≤ (2 * (G₀ : ℝ)) ^ D * U ^ (uExt M₁ u 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hU_pos.le _)
    calc (Δ 1 : ℝ) ≤ 2 * (Clen_coef * Real.log T) * ((2 * (G₀ : ℝ)) ^ D * (T : ℝ) ^ E) :=
          hΔ1.trans (by gcongr)
      _ = _ := by ring
  have ht1_m1 : 2 * (tGrid₁ 1 : ℝ) ≤
      4 * Clen_coef * (2 * (G₀ : ℝ)) ^ D * ((M₁ : ℝ) * Real.log T * (T : ℝ) ^ E) := by
    have h1m : 1 * Real.log T * (T : ℝ) ^ E ≤ (M₁ : ℝ) * Real.log T * (T : ℝ) ^ E := by gcongr
    have h4nn : 0 ≤ 4 * Clen_coef * (2 * (G₀ : ℝ)) ^ D := by positivity
    have hbase : 2 * (tGrid₁ 1 : ℝ) ≤
        4 * Clen_coef * (2 * (G₀ : ℝ)) ^ D * (1 * Real.log T * (T : ℝ) ^ E) := by linarith
    exact hbase.trans (mul_le_mul_of_nonneg_left h1m h4nn)
  by_cases htop : α = ⊤
  · subst htop
    have hreg := lem_basedb_regret_top hT1 (by omega) (hP : P ∈ envClass d β L cLow cHigh δ₀ D₀ ⊤)
      hg1 hg2 hv₁ (fun r _ ↦ two_le_roBINMinCount β T g r)
      (fun b _ ↦ roBINMinCount_rate_le hT1 hg1 b) hlen_cond
      (roBIN_radius_le_of_g0 hβ0 hL hδ₀.1 (by omega : 0 < G₀) hg1 hg_zero (le_max_right 4 _))
    have hnn : 0 ≤ Cbuf * (6 * Clen_coef * 8 ^ D) * (M₁ : ℝ) * Real.log T * (T : ℝ) ^ E := by
      positivity
    calc expectedRegret P pol = expectedRegret P pol₁ := href
      _ ≤ 2 * (tGrid₁ 1 : ℝ) := hreg
      _ ≤ c_greedy * (M₁ : ℝ) * Real.log T * (T : ℝ) ^ E := by dsimp [c_greedy]; linarith
  · obtain ⟨hα_le, hγ_pos, hγ_lt1⟩ := batchGamma_mem_of_ne_top hd hβ0 (hK_sub hα) htop
    set γ : ℝ := batchGamma d β α
    have hreg := lem_basedb_regret_finite hT1 (by omega) hP htop hα_le hg1 hg2 hv₁
      (fun r _ ↦ two_le_roBINMinCount β T g r) (fun b _ ↦ roBINMinCount_rate_le hT1 hg1 b)
      hlen_cond
    have hexp_γ : β * (1 + α.toReal) = γ * D := by
      dsimp [γ, D]; rw [batchGamma_def]; field_simp [hD_pos.ne']; ring
    have hbatch_mid : ∀ i ∈ Finset.Icc 2 r,
        ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) ≤
          2 * Clen_coef * 8 ^ D * Real.log T * (T : ℝ) ^ E := fun i hi ↦ by
      have hi2 := (Finset.mem_Icc.mp hi).1; have hir := (Finset.mem_Icc.mp hi).2
      rw [htGrid₁_sub i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hexp_γ, binWidth_def, hrec_eq]
      rcases hks_pred (i - 2) (by omega) with ⟨_, hj1_eq, _, hXj_le⟩
      set j : ℕ := ks.getD (i - 2 + 1) 1 - 1
      have hY_eq : Y (i - 1) = X (j + 1) := by
        rw [show i - 1 = i - 2 + 1 by omega]; change X (ks.getD (i - 2 + 1) 1) = _; rw [← hj1_eq]
      have hΔ_ub : (Δ i : ℝ) ≤ 2 * C_len * U ^ (uExt M₁ u (j + 1)) := by
        have h1 := hΔ_Y_le i (Finset.mem_Icc.mpr ⟨by omega, hir⟩)
        have hX_pow : (X (j + 1)) ^ D = U ^ (uExt M₁ u (j + 1)) := by
          dsimp [X]; rw [← Real.rpow_mul hU_pos.le, div_mul_cancel₀ _ hD_pos.ne']
        rwa [hY_eq, hX_pow] at h1
      have hinv_i1 := hrec_inv (i - 1) (by omega); have hlb_i1 := (hinv_i1.2.2 (by omega)).1
      rw [show (i - 1) - 1 = i - 2 by omega] at hlb_i1
      exact batch_regret_term_le hU_pos hU_ge1 hU_le_T hD_pos hγ_pos hγ_lt1 hC_len_pos hClen_log
        hE_nn (by norm_num) hΔ_ub hinv_i1.1 hlb_i1 hXj_le (hu_pay.2 htop ⟨j, by omega⟩)
    have hbatch_last : ((tGrid₁ M_act - tGrid₁ r : ℕ) : ℝ) * (binWidth g r) ^ (β * (1 + α.toReal)) ≤
        4 * Clen_coef * 8 ^ D * Real.log T * (T : ℝ) ^ E := by
      rw [hexp_γ, binWidth_def, hrec_eq]
      have ht_le : ((tGrid₁ M_act - tGrid₁ r : ℕ) : ℝ) ≤ 4 * C_len * U ^ (uExt M₁ u M₁) := by
        have ht_sub : ((tGrid₁ M_act - tGrid₁ r : ℕ) : ℝ) ≤ (T : ℝ) := by
          rw [show tGrid₁ M_act = T from htM_raw]; exact_mod_cast Nat.sub_le T _
        have hT_eq : (T : ℝ) = 4 * C_len * U ^ (uExt M₁ u M₁) := by
          rw [uExt_M (by omega), Real.rpow_one]; dsimp [U]; field_simp [hC_len_pos.ne']
        linarith
      have hinv_r := hrec_inv r le_rfl
      have hU_exp : uExt M₁ u M₁ - γ * uExt M₁ u (M₁ - 1) ≤ E := by
        simpa [show M₁ - 1 + 1 = M₁ by omega] using hu_pay.2 htop ⟨M₁ - 1, by omega⟩
      exact batch_regret_term_le hU_pos hU_ge1 hU_le_T hD_pos hγ_pos hγ_lt1 hC_len_pos hClen_log
        hE_nn (by norm_num) ht_le hinv_r.1 (hinv_r.2.2 hr_pos).1 hks_tail hU_exp
    have hsum_batches : ∑ i ∈ Finset.Icc 2 M_act,
        ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) ≤
        6 * Clen_coef * 8 ^ D * (M₁ : ℝ) * Real.log T * (T : ℝ) ^ E := by
      have hins : Finset.Icc 2 M_act = insert M_act (Finset.Icc 2 r) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp; omega), show M_act - 1 = r by omega]
      have hcard : ((Finset.Icc 2 r).card : ℝ) ≤ M₁ := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : r + 1 - 2 ≤ M₁)
      have hmid : ∑ i ∈ Finset.Icc 2 r,
          ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) ≤
          (M₁ : ℝ) * (2 * Clen_coef * 8 ^ D * Real.log T * (T : ℝ) ^ E) :=
        (Finset.sum_le_sum hbatch_mid).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity))
      have hlast_m : 4 * Clen_coef * 8 ^ D * Real.log T * (T : ℝ) ^ E ≤
          (M₁ : ℝ) * (4 * Clen_coef * 8 ^ D * Real.log T * (T : ℝ) ^ E) :=
        le_mul_of_one_le_left (by positivity) hM1_ge1
      linarith
    have hCbuf_le :
        max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + α.toReal) ≤ Cbuf :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbuf_ge1 (by linarith))
        (le_trans hD₀.le (le_max_left _ _))
    calc expectedRegret P pol = expectedRegret P pol₁ := href
      _ ≤ 2 * (tGrid₁ 1 : ℝ) + Cbuf * ∑ i ∈ Finset.Icc 2 M_act,
            ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) :=
          hreg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCbuf_le
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (binWidth_nonneg g _) _))))
      _ ≤ 4 * Clen_coef * (2 * (G₀ : ℝ)) ^ D * ((M₁ : ℝ) * Real.log T * (T : ℝ) ^ E) +
            Cbuf * (6 * Clen_coef * 8 ^ D * (M₁ : ℝ) * Real.log T * (T : ℝ) ^ E) := by gcongr
      _ = c_greedy * (M₁ : ℝ) * Real.log T * (T : ℝ) ^ E := by dsimp [c_greedy]; ring

end GreedyScheduleBounds

/-! ### Budgeted, general-`K`, and standard-`K` `RoBIN` regret upper bounds -/

section MainUpperBounds

/-- **Budgeted fixed-grid `RoBIN` upper bound**: for every compact `K ⊆ [0, d / β] ∪ {∞}` and
every batch budget
`2 ≤ M₁ ≤ M ≤ T`, there exists an `M`-batch fixed-grid policy achieving worst-case regret at most
`c₂ * M₁ * (log T) * T^{oracleExponent d M₁ β α + optExp d M₁ β K}` for every `α ∈ K`. -/
theorem robin_upper_bound_with_budget {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M₁ M T : ℕ) (K : Set ℝ≥0∞),
        2 ≤ M₁ → M₁ ≤ M → M ≤ T → 2 ≤ T →
        K.Nonempty → IsCompact K → K ⊆ marginKnowledgeSet d β →
        ∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          ∀ α ∈ K, ∀ P ∈ envClass d β L cLow cHigh δ₀ D₀ α,
            expectedRegret P pol ≤
              c₂ * (M₁ : ℝ) * Real.log T *
                (T : ℝ) ^ (oracleExponent d M₁ β α + optExp d M₁ β K) := by
  obtain ⟨c₂t, hc2t, htop_pol⟩ := proposition_oracle_rate_top_policy hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀
  let D : ℝ := 2 * β + (d : ℝ)
  let Cbuf : ℝ := max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + (d : ℝ) / β)
  let Klog : ℝ := 192 * ((3 : ℝ) ^ d / cLow)
  let Clen_coef : ℝ := 120 * ((3 : ℝ) ^ d / cLow)
  let G₀ : ℕ := max 4 (Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β)))
  let T₀ : ℕ := max 2 (Nat.ceil ((4 * Klog * (2 * (G₀ : ℝ)) ^ D) ^ 2))
  let c_greedy : ℝ := 4 * Clen_coef * (2 * (G₀ : ℝ)) ^ D + Cbuf * (6 * Clen_coef * 8 ^ D)
  let c₂ : ℝ := max c₂t (max ((T₀ : ℝ) / (2 * Real.log 2)) c_greedy)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c₂, lt_of_lt_of_le hc2t (le_max_left _ _),
    fun M₁ M T K hM₁ hM₁M hMT hT2 hK_ne hK_comp hK_sub ↦ ?_⟩
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hM1_ge2 : (2 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have hM1_ge1 : (1 : ℝ) ≤ M₁ := by linarith
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  have hopt_nn : 0 ≤ optExp d M₁ β K := optExp_nonneg hd hM₁ hβ0 hK_ne hK_comp hK_sub
  by_cases hfin : ∃ α₀ ∈ K, α₀ ≠ ⊤
  · by_cases hT_small : T < T₀
    · refine ⟨roBINSmallPolicy β L d M T, isFixedGrid_roBINSmallPolicy β L d M T,
        fun α hα P _ ↦ ?_⟩
      have hT_lt : (T : ℝ) ≤ T₀ := by exact_mod_cast hT_small.le
      have hTh_ge1 : 1 ≤ (T : ℝ) ^ (oracleExponent d M₁ β α + optExp d M₁ β K) :=
        Real.one_le_rpow hT_ge1 (add_nonneg (oracleExponent_nonneg hd hβ0 (hK_sub hα)) hopt_nn)
      have hcT_le : (T₀ : ℝ) / (2 * Real.log 2) ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
      calc expectedRegret P (roBINSmallPolicy β L d M T)
          ≤ T := (expectedRegret_mem_Icc P _).2
        _ ≤ T₀ := hT_lt
        _ = ((T₀ : ℝ) / (2 * Real.log 2)) * 2 * Real.log 2 * 1 := by field_simp [hlog2_pos.ne']
        _ ≤ c₂ * (M₁ : ℝ) * Real.log T *
              (T : ℝ) ^ (oracleExponent d M₁ β α + optExp d M₁ β K) := by gcongr
    · push Not at hT_small
      obtain ⟨u, hu, hu_opt⟩ := exists_uGridInterior_le_optExp hd hM₁ hβ0 hK_ne hK_comp hK_sub hfin
      have hreg := greedy_robin_regret_bound (cHigh := cHigh) hd hM₁ hM₁M hMT hT2 hβ0 hL
        hcLow_pos hcLow hδ₀ hD₀ hK_sub hu hu_opt hopt_nn hT_small
      refine ⟨roBINRefinedPolicy d M₁ M T β L cLow δ₀ u,
        isFixedGrid_roBINRefinedPolicy d M₁ M T β L cLow δ₀ u, fun α hα P hP ↦ ?_⟩
      have hc_le : c_greedy ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
      exact (hreg α hα P hP).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg M₁)) hlogT_nn)
        (Real.rpow_nonneg (Nat.cast_nonneg T) _))
  · push Not at hfin
    obtain ⟨pol, hfix, hreg⟩ := htop_pol M T (by omega) hMT hT2
    refine ⟨pol, hfix, fun α hα P hP ↦ ?_⟩
    have hα_top : α = ⊤ := hfin α hα; subst hα_top
    have hP' : P ∈ envClass d β L cLow cHigh δ₀ D₀ ⊤ := hP
    have hTh_ge1 : 1 ≤ (T : ℝ) ^ (oracleExponent d M₁ β ⊤ + optExp d M₁ β K) := by
      rw [oracleExponent_top, zero_add]; exact Real.one_le_rpow hT_ge1 hopt_nn
    calc expectedRegret P pol ≤ c₂t * Real.log T := hreg P hP'
      _ = c₂t * 1 * Real.log T * 1 := by ring
      _ ≤ c₂ * (M₁ : ℝ) * Real.log T *
            (T : ℝ) ^ (oracleExponent d M₁ β ⊤ + optExp d M₁ β K) := by
          gcongr; exact le_max_left _ _

/-- **General-`K` fixed-grid regret inflation upper bound**:
for every nonempty compact `K ⊆ marginKnowledgeSet d β` and every `2 ≤ M ≤ T`, there exists a
fixed-grid `M`-batch `RoBIN` policy achieving
`regretInflation d M T β L cLow cHigh δ₀ D₀ K pol ≤ c₂ * M^5 * log T * T^{optExp d M β K}`. -/
theorem robin_fixedGrid_upper_bound {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M T : ℕ) (K : Set ℝ≥0∞),
        2 ≤ M → M ≤ T → 2 ≤ T →
        K.Nonempty → IsCompact K → K ⊆ marginKnowledgeSet d β →
        ∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          regretInflation d M T β L cLow cHigh δ₀ D₀ K pol ≤
            c₂ * (M : ℝ) ^ (5 : ℕ) * Real.log T * (T : ℝ) ^ optExp d M β K := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  obtain ⟨c₁_or, _, hc1_or, _, hor⟩ := proposition_oracle_rate hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hδ₀_gap hD₀
  obtain ⟨c₂_ub, hc2_ub, hub⟩ := robin_upper_bound_with_budget hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀_pos
  refine ⟨c₂_ub / c₁_or, div_pos hc2_ub hc1_or, fun M T K hM hMT hT2 hK_ne hK_comp hK_sub ↦ ?_⟩
  obtain ⟨pol, hfix, hreg⟩ := hub M M T K hM le_rfl hMT hT2 hK_ne hK_comp hK_sub
  refine ⟨pol, hfix, ?_⟩
  rw [regretInflation_def]; refine csSup_le (hK_ne.image _) ?_
  rintro _ ⟨α, hα, rfl⟩; dsimp only
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hsup_le : sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) ≤
      c₂_ub * (M : ℝ) * Real.log T * (T : ℝ) ^ (oracleExponent d M β α + optExp d M β K) := by
    by_cases hne : ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α).Nonempty
    · exact csSup_le hne fun _ ⟨P, hP, hEq⟩ ↦ hEq ▸ hreg α hα P hP
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity
  have hor_lo := (hor M T α hM hMT hT2 (hK_sub hα)).1
  have hor_pos : 0 < c₁_or * (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α := by positivity
  refine (div_le_div₀ (by positivity) hsup_le hor_pos hor_lo).trans_eq ?_
  have hT_split : (T : ℝ) ^ (oracleExponent d M β α + optExp d M β K) =
      (T : ℝ) ^ oracleExponent d M β α * (T : ℝ) ^ optExp d M β K := Real.rpow_add hT_pos _ _
  have hM_pow : (M : ℝ) ^ (-4 : ℝ) = ((M : ℝ) ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hM_pos.le, Real.rpow_natCast]
  have hT_pow_ne : (T : ℝ) ^ oracleExponent d M β α ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  rw [hT_split, hM_pow]; field_simp [hc1_or.ne', hM_pos.ne', hT_pow_ne]

/-- **Theorem 2** (`main.tex:845–853`): the concrete fixed-grid `RoBIN` policy `rbalgPolicy`
achieves regret inflation at most `c₂ * M^5 * log T * T^{\psi_M^\star}` over
`marginKnowledgeSet d β = [0, d / β] ∪ {∞}`. -/
theorem thm_c_ratio_upper {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M T : ℕ), 2 ≤ M → M ≤ T → 2 ≤ T →
        (rbalgPolicy d M T β L cLow δ₀).IsFixedGrid ∧
          regretInflation d M T β L cLow cHigh δ₀ D₀ (marginKnowledgeSet d β)
            (rbalgPolicy d M T β L cLow δ₀) ≤
            c₂ * (M : ℝ) ^ (5 : ℕ) * Real.log T * (T : ℝ) ^ optExpStd d M β := by
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (bumpConst_pos β hL) _)) hD₀
  obtain ⟨c₁_or, _, hc1_or, _, hor⟩ := proposition_oracle_rate hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hδ₀_gap hD₀
  let D : ℝ := 2 * β + (d : ℝ)
  let Cbuf : ℝ := max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + (d : ℝ) / β)
  let Klog : ℝ := 192 * ((3 : ℝ) ^ d / cLow)
  let Clen_coef : ℝ := 120 * ((3 : ℝ) ^ d / cLow)
  let G₀ : ℕ := max 4 (Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β)))
  let T₀ : ℕ := max 2 (Nat.ceil ((4 * Klog * (2 * (G₀ : ℝ)) ^ D) ^ 2))
  let c_greedy : ℝ := 4 * Clen_coef * (2 * (G₀ : ℝ)) ^ D + Cbuf * (6 * Clen_coef * 8 ^ D)
  let c₂_ub : ℝ := max ((T₀ : ℝ) / (2 * Real.log 2)) c_greedy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2_ub : 0 < c₂_ub := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (by omega : 0 < T₀))
    (mul_pos (by norm_num) hlog2_pos)) (le_max_left _ _)
  refine ⟨c₂_ub / c₁_or, div_pos hc2_ub hc1_or, fun M T hM hMT hT2 ↦ ?_⟩
  refine ⟨rbalgPolicy_isFixedGrid d M T β L cLow δ₀, ?_⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  have hopt_nn : 0 ≤ optExp d M β (marginKnowledgeSet d β) := optExp_nonneg hd hM hβ0
    (nonempty_marginKnowledgeSet d β) (isCompact_marginKnowledgeSet d β) Subset.rfl
  have hreg_all : ∀ α ∈ marginKnowledgeSet d β,
      ∀ P ∈ envClass d β L cLow cHigh δ₀ D₀ α,
        expectedRegret P (rbalgPolicy d M T β L cLow δ₀) ≤
          c₂_ub * (M : ℝ) * Real.log T *
            (T : ℝ) ^ (oracleExponent d M β α + optExpStd d M β) := by
    by_cases hT_small : T < T₀
    · intro α hα P _
      have hpol_small : rbalgPolicy d M T β L cLow δ₀ = roBINSmallPolicy β L d M T := by
        dsimp only [rbalgPolicy, roBINRefinedPolicy]
        split_ifs with h
        · rfl
        · exact absurd hT_small h
      rw [hpol_small]
      have hT_lt : (T : ℝ) ≤ T₀ := by exact_mod_cast hT_small.le
      have hTh_ge1 : 1 ≤ (T : ℝ) ^ (oracleExponent d M β α + optExpStd d M β) :=
        Real.one_le_rpow hT_ge1 (add_nonneg (oracleExponent_nonneg hd hβ0 hα)
          (by simpa [optExpStd_def] using hopt_nn))
      have hcT_le : (T₀ : ℝ) / (2 * Real.log 2) ≤ c₂_ub := le_max_left _ _
      calc expectedRegret P (roBINSmallPolicy β L d M T)
          ≤ T := (expectedRegret_mem_Icc P _).2
        _ ≤ T₀ := hT_lt
        _ = ((T₀ : ℝ) / (2 * Real.log 2)) * 2 * Real.log 2 * 1 := by field_simp [hlog2_pos.ne']
        _ ≤ c₂_ub * (M : ℝ) * Real.log T *
              (T : ℝ) ^ (oracleExponent d M β α + optExpStd d M β) := by gcongr
    · push Not at hT_small
      have hu_int : optGridStd d M β ∈ uGridInterior M := optGridStd_mem_uGridInterior hd hM hβ0
      have hu_opt : ∀ α ∈ marginKnowledgeSet d β,
          payoff d M β (optGridStd d M β) α ≤ optExp d M β (marginKnowledgeSet d β) := by
        intro α hα
        have hpay := payoff_le_psiObj hd hM hβ0 Subset.rfl
          (uGridInterior_subset_uGrid M hu_int) hα
        have hpsi : psiObj d M β (marginKnowledgeSet d β) (optGridStd d M β) =
            optExp d M β (marginKnowledgeSet d β) := by
          simpa [psiStd_def, optExpStd_def] using psiStd_optGridStd hd hM hβ0
        exact hpay.trans_eq hpsi
      have hreg := greedy_robin_regret_bound (cHigh := cHigh) hd hM le_rfl hMT hT2 hβ0 hL
        hcLow_pos hcLow hδ₀ hD₀_pos Subset.rfl hu_int hu_opt hopt_nn hT_small
      intro α hα P hP
      have hc_le : c_greedy ≤ c₂_ub := le_max_right _ _
      simpa [rbalgPolicy, optExpStd_def] using (hreg α hα P hP).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg M)) hlog_nn)
          (Real.rpow_nonneg hT_pos.le _))
  rw [regretInflation_def]
  refine csSup_le ((nonempty_marginKnowledgeSet d β).image _) ?_
  rintro _ ⟨α, hα, rfl⟩; dsimp only
  have hsup_le : sSup ((fun P ↦ expectedRegret P (rbalgPolicy d M T β L cLow δ₀)) ''
        envClass d β L cLow cHigh δ₀ D₀ α) ≤
      c₂_ub * (M : ℝ) * Real.log T * (T : ℝ) ^ (oracleExponent d M β α + optExpStd d M β) := by
    by_cases hne : ((fun P ↦ expectedRegret P (rbalgPolicy d M T β L cLow δ₀)) ''
        envClass d β L cLow cHigh δ₀ D₀ α).Nonempty
    · exact csSup_le hne fun _ ⟨P, hP, hEq⟩ ↦ hEq ▸ hreg_all α hα P hP
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity
  have hor_lo := (hor M T α hM hMT hT2 hα).1
  have hor_pos : 0 < c₁_or * (M : ℝ) ^ (-4 : ℝ) * (T : ℝ) ^ oracleExponent d M β α := by positivity
  refine (div_le_div₀ (by positivity) hsup_le hor_pos hor_lo).trans_eq ?_
  have hT_split : (T : ℝ) ^ (oracleExponent d M β α + optExpStd d M β) =
      (T : ℝ) ^ oracleExponent d M β α * (T : ℝ) ^ optExpStd d M β := Real.rpow_add hT_pos _ _
  have hM_pow : (M : ℝ) ^ (-4 : ℝ) = ((M : ℝ) ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hM_pos.le, Real.rpow_natCast]
  have hT_pow_ne : (T : ℝ) ^ oracleExponent d M β α ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  rw [hT_split, hM_pow]; field_simp [hc1_or.ne', hM_pos.ne', hT_pow_ne]

end MainUpperBounds

end Papers.arxiv_2511_03708
