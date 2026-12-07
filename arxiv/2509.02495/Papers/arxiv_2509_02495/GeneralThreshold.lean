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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2509_02495.SelectionOrder

/-!
# Threshold Separation and the General Rational-Threshold Representation Theorem

Formalizes Sections 4.6--4.7 of Krzysztof Mierzewski (`arXiv:2509.02495v1`).
## Main declarations
- Section 4.6: `ThresholdChainConstraints`, `exists_representable_thresholdChainConstraints_iff`,
  `exists_regularRepresentable_thresholdChainConstraints_iff`, `threeStatePowerDist`,
  `exists_pow_sub_nat_mul_eq_zero_btwn`, `dense_solutions_pow_sub_nat_mul_in_Ici_one`,
  `exists_regularRepresentable_not_representable_of_lt`.
- Section 4.7: `isTBalanced_iff_of_mul_eq`, `satisfiesScottT_iff_of_mul_eq`, `SatisfiesScottRat`,
  `isTBalanced_one_one_iff_isBalancedSeq`, `satisfiesSelScott_iff_satisfiesScottT_one_one`,
  `satisfiesScottT_stableRevisionOp`, `exists_regular_stateDom_rep_of_s1_s2_scottT`,
  `isRegularRepresentableSelection_div_iff`, `isRegularRepresentableSelection_rat_iff`,
  `exists_rat_representsSelection`, `representsSelection_threshold_set_eq_Ico`,
  `representsSelection_threshold_set_eq_Ico_one`, `counterexample_threshold_interval_odds_vs_prob`.
## Source correspondence
Sections 4.6--4.7 (`main.tex:1310-1535`): Proposition 40--Observation 46,
Footnotes 17--19.
## Formalization Notes
In `arXiv:2509.02495v1` (`main.tex:1528-1534`), $[\alpha, \beta)$ bounds the odds $q / (1 - q)$,
giving $[\alpha / (\alpha + 1), \beta / (\beta + 1))$, with no upper bound if all $\ell_\omega = 0$.
-/
public section
namespace Papers.arxiv_2509_02495
open ProbabilityTheory
open scoped BigOperators Matrix
variable {Ω : Type*}
private lemma odds_ge_one {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : 1 ≤ t / (1 - t) := by
  rw [le_div_iff₀ (sub_pos.mpr ht1)]; linarith
private lemma odds_inv_props {r : ℝ} (hr : 1 ≤ r) : 1 / 2 ≤ r / (r + 1) ∧ r / (r + 1) < 1 ∧ (r / (r
    + 1)) / (1 - r / (r + 1)) = r := by
  have hp : 0 < r + 1 := by linarith
  refine ⟨by rw [le_div_iff₀ hp]; linarith, by rw [div_lt_one hp]; linarith, by
    rw [show 1 - r / (r + 1) = 1 / (r + 1) by field_simp [hp.ne']; ring,
      div_div_div_cancel_right₀ hp.ne', div_one]⟩
private lemma regProb_of_pos [Fintype Ω] [Nonempty Ω] {w : Ω → ℝ} (hw : ∀ x, 0 < w x) :
    IsRegularProbDist (fun x ↦ w x / ∑ y, w y) := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›; have hZ := Finset.sum_pos (fun x _ ↦ hw x) ⟨x₀, Finset.mem_univ x₀⟩
  exact isRegularProbDist_iff.mpr ⟨isProbDist_iff.mpr ⟨fun x ↦ (div_pos (hw x) hZ).le,
    by rw [← Finset.sum_div]; exact div_self hZ.ne'⟩, fun x ↦ div_pos (hw x) hZ⟩
private lemma pair_sel_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t)
    (ht1 : t < 1) {a b : Ω} (hab : a ≠ b) : stableRevisionOp μ t {a, b} = {a} ↔ (t / (1 - t)) * μ b
    < μ a := by
  rw [Set.pair_comm, ← Set.singleton_union, stableRevisionOp_union_singleton_eq_singleton_iff hμ ht0
    ht1 (by simp [hab]), eventProb_singleton]
/-! ### Section 4.6: Representability at Different Thresholds -/
/-- Chain-dominance constraints `(2)`--`(4)` on $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n$. -/
def ThresholdChainConstraints (m n : ℕ) (hm : 1 ≤ m)
    (σ : Set (Fin m ⊕ Fin n) → Set (Fin m ⊕ Fin n)) : Prop :=
  (∀ (i : Fin m) (hi : i.1 + 1 < m), σ {Sum.inl i, Sum.inl ⟨i.1 + 1, hi⟩} = {Sum.inl i}) ∧
  (∀ j : Fin n, σ {Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, Sum.inr j} =
    {Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩}) ∧
  σ ({Sum.inl ⟨0, hm⟩} ∪ Set.range Sum.inr) ≠ {Sum.inl ⟨0, hm⟩}
lemma thresholdChainConstraints_iff {m n : ℕ} {hm : 1 ≤ m}
    {σ : Set (Fin m ⊕ Fin n) → Set (Fin m ⊕ Fin n)} :
    ThresholdChainConstraints m n hm σ ↔
      (∀ (i : Fin m) (hi : i.1 + 1 < m), σ {Sum.inl i, Sum.inl ⟨i.1 + 1, hi⟩} = {Sum.inl i}) ∧
      (∀ j : Fin n, σ {Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, Sum.inr j} =
        {Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩}) ∧
      σ ({Sum.inl ⟨0, hm⟩} ∪ Set.range Sum.inr) ≠ {Sum.inl ⟨0, hm⟩} := Iff.rfl
private lemma eventProb_inr {m n : ℕ} (μ : Fin m ⊕ Fin n → ℝ) : eventProb μ (Set.range Sum.inr) = ∑
    j : Fin n, μ (Sum.inr j) := by
  classical
  rw [eventProb_def, Fintype.sum_sum_type, Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp
private lemma pow_lt_of_rep {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t <
    1) {σ} (hrep : IsRepresentableSelection t σ) (hc : ThresholdChainConstraints m n hm σ) : (t /
    (1 - t)) ^ m - (n : ℝ) * (t / (1 - t)) < 0 := by
  obtain ⟨μ, hμ, hμσ⟩ := hrep; obtain rfl := funext (representsSelection_iff.mp hμσ)
  obtain ⟨hc1, hc2, hc3⟩ := hc; let k := t / (1 - t)
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (odds_ge_one ht0 ht1)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ μ (Sum.inr j)) ⟨⟨0, hn⟩,
    Finset.mem_univ _⟩
  have hch (r : ℕ) (hr : r < m) : k ^ r * μ (Sum.inl ⟨r, hr⟩) ≤ μ (Sum.inl ⟨0, hm⟩) := by
    induction r with | zero => simp | succ r ih =>
      have h1 := (pair_sel_iff hμ ht0 ht1 (by simp [Fin.ext_iff])).mp (hc1 ⟨r, by omega⟩ hr)
      rw [pow_succ, mul_assoc]; nlinarith [ih (Nat.lt_of_succ_lt hr), pow_pos hk r, (h1 : k * μ
        (Sum.inl ⟨r + 1, hr⟩) < μ (Sum.inl ⟨r, _⟩))]
  have hpow : k ^ m * μ (Sum.inr j₀) < μ (Sum.inl ⟨0, hm⟩) := by
    have h2 := (pair_sel_iff hμ ht0 ht1 (by simp)).mp (hc2 j₀)
    rw [show k ^ m = k ^ (m - 1) * k by rw [← pow_succ, Nat.sub_add_cancel hm], mul_assoc]
    nlinarith [hch (m - 1) (Nat.sub_lt hm Nat.zero_lt_one), pow_pos hk (m - 1), (h2 : k * μ _ < _)]
  have hlast : μ (Sum.inl ⟨0, hm⟩) ≤ k * eventProb μ (Set.range Sum.inr) := not_lt.mp fun hlt ↦ hc3
    ((Set.union_comm _ _) ▸ (stableRevisionOp_union_singleton_eq_singleton_iff hμ ht0 ht1
    (by simp)).mpr hlt); have hsum : eventProb μ (Set.range Sum.inr) ≤ (n : ℝ) * μ (Sum.inr j₀) :=
    (eventProb_inr μ).trans_le (by simpa using Finset.sum_le_sum fun j h ↦ hj₀ j h)
  by_contra hge; nlinarith [mul_le_mul_of_nonneg_left hsum hk.le, hμ.nonneg (Sum.inr j₀)]
private lemma regRep_of_pow_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 :
    t < 1) (hlt : (t / (1 - t)) ^ m - (n : ℝ) * (t / (1 - t)) < 0) : ∃ σ,
    IsRegularRepresentableSelection t σ ∧ ThresholdChainConstraints m n hm σ := by
  let k := t / (1 - t); have hk : 0 < k := lt_of_lt_of_le zero_lt_one (odds_ge_one ht0 ht1)
  let gm (r : ℕ) : ℝ := ∑ j ∈ Finset.range r, k ^ j; have hgp : 0 < gm m := lt_of_lt_of_le
    (by simp) (Finset.single_le_sum (fun j _ ↦ pow_nonneg hk.le j) (Finset.mem_range.mpr hm))
  let ε := ((n : ℝ) * k - k ^ m) / gm m; have hε : 0 < ε := div_pos (by linarith) hgp
  let w : Fin m ⊕ Fin n → ℝ := Sum.elim (fun i ↦ k ^ (m - i.1) + ε * gm (m - i.1)) (fun _ ↦ 1)
  have hw : ∀ x, 0 < w x := Sum.forall.mpr ⟨fun _ ↦ add_pos_of_pos_of_nonneg (pow_pos hk _)
    (mul_nonneg hε.le (Finset.sum_nonneg fun j _ ↦ pow_nonneg hk.le j)), fun _ ↦ zero_lt_one⟩
  let Z := ∑ x, w x; let μ (x : Fin m ⊕ Fin n) := w x / Z
  have hμ : IsRegularProbDist μ := @regProb_of_pos _ _ ⟨Sum.inr ⟨0, hn⟩⟩ _ hw
  have hZ : 0 < Z := Finset.sum_pos (fun x _ ↦ hw x) ⟨Sum.inr ⟨0, hn⟩, Finset.mem_univ _⟩
  have hp {a b : Fin m ⊕ Fin n} (hab : a ≠ b) (h : k * w b < w a) : stableRevisionOp μ t {a, b} =
    {a} := (pair_sel_iff hμ.isProbDist ht0 ht1 hab).mpr
    (by change k * (w b / Z) < w a / Z; rwa [← mul_div_assoc, div_lt_div_iff_of_pos_right hZ])
  refine ⟨stableRevisionOp μ t, ⟨μ, hμ, representsSelection_iff.mpr fun _ ↦ rfl⟩, fun i hi ↦ hp
    (by simp [Fin.ext_iff]) ?_, fun j ↦ hp (by simp) ?_, fun heq ↦ ?_⟩
  · dsimp [w]; rw [show m - i.1 = m - (i.1 + 1) + 1 by omega, pow_succ',
      show gm (m - (i.1 + 1) + 1) = k * gm (m - (i.1 + 1)) + 1 by
        dsimp [gm]; rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ']]; linarith
  · dsimp [w]; rw [show m - (m - 1) = 1 by omega, pow_one, show gm 1 = 1 by simp [gm]]; linarith
  · rw [Set.union_comm, stableRevisionOp_union_singleton_eq_singleton_iff hμ.isProbDist ht0 ht1
      (by simp)] at heq; change k * eventProb μ (Set.range Sum.inr) < w (Sum.inl ⟨0, hm⟩) / Z at heq
    rw [show eventProb μ (Set.range Sum.inr) = (n : ℝ) / Z by
      rw [eventProb_inr]; simp [μ, w, div_eq_mul_inv], show w (Sum.inl ⟨0, hm⟩) = (n : ℝ) * k by
        dsimp [w, ε]; rw [div_mul_cancel₀ _ hgp.ne']; ring, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hZ] at heq; linarith
/-- Observation 41 (regular form, `main.tex:1328`). -/
theorem exists_regularRepresentable_thresholdChainConstraints_iff {m n : ℕ} (hm : 1 ≤ m) (hn :
    1 ≤ n) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : (∃ σ, IsRegularRepresentableSelection t σ ∧
      ThresholdChainConstraints m n hm σ) ↔ (t / (1 - t)) ^ m - (n : ℝ) * (t / (1 - t)) < 0 :=
  ⟨fun ⟨_, hr, hc⟩ ↦ pow_lt_of_rep hm hn ht0 ht1 hr.isRepresentableSelection hc,
    regRep_of_pow_lt hm hn ht0 ht1⟩
/-- Observation 41 (`main.tex:1328`). -/
theorem exists_representable_thresholdChainConstraints_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t :
    ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) : (∃ σ, IsRepresentableSelection t σ ∧
      ThresholdChainConstraints m n hm σ) ↔ (t / (1 - t)) ^ m - (n : ℝ) * (t / (1 - t)) < 0 :=
  ⟨fun ⟨_, hr, hc⟩ ↦ pow_lt_of_rep hm hn ht0 ht1 hr hc, fun hlt ↦
    let ⟨σ, hr, hc⟩ := regRep_of_pow_lt hm hn ht0 ht1 hlt; ⟨σ, hr.isRepresentableSelection, hc⟩⟩
/-- Density lemma (interval form, `main.tex:1353`). -/
theorem exists_pow_sub_nat_mul_eq_zero_btwn {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : ∃ (m n : ℕ) (x :
    ℝ), 2 ≤ m ∧ 1 < n ∧ a < x ∧ x < b ∧ x ^ m - (n : ℝ) * x = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab; obtain ⟨d, hd⟩ := exists_nat_gt (1 / (b - a))
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans (div_pos zero_lt_one hba) hd))
  have hpow (r : ℕ) : (r : ℝ) * (b - a) ≤ b ^ r - a ^ r := by
    induction r with | zero => simp | succ r ih =>
      push_cast; nlinarith [one_le_pow₀ (ha.trans hab.le) (n := r), pow_le_pow_left₀ (by linarith)
        hab.le r, show b ^ (r + 1) - a ^ (r + 1) = b ^ r * (b - a) + (b ^ r - a ^ r) * a by ring]
  have had1 : 1 ≤ a ^ d := one_le_pow₀ ha; let n : ℕ := ⌊a ^ d⌋₊ + 1
  have hn_gt : a ^ d < (n : ℝ) := (by exact_mod_cast Nat.lt_floor_add_one (a ^ d))
  obtain ⟨x, ⟨hax, hxb⟩, hxd⟩ := intermediate_value_Ioo hab.le (continuous_pow d).continuousOn
    ⟨hn_gt, by
      linarith [lt_of_lt_of_le ((div_lt_iff₀ hba).mp hd) (hpow d), Nat.floor_le
        (zero_le_one.trans had1), show (n : ℝ) = (⌊a ^ d⌋₊ : ℝ) + 1 by push_cast [n]; rfl]⟩
  exact ⟨d + 1, n, x, by omega, by exact_mod_cast lt_of_le_of_lt had1 hn_gt, hax, hxb, by
    dsimp only at hxd; rw [pow_succ, ← sub_mul, hxd, sub_self, zero_mul]⟩
/-- Density lemma (`main.tex:1353`). -/
theorem dense_solutions_pow_sub_nat_mul_in_Ici_one : Set.Ici (1 : ℝ) ⊆ closure {x : ℝ | 1 ≤ x ∧ ∃ m
    n : ℕ, x ^ m - (n : ℝ) * x = 0} := by
  intro y hy; rw [mem_closure_iff_nhds]; intro U hU
  obtain ⟨p, ⟨hpy, hyp⟩, hpU⟩ := (nhds_basis_Ioo y).mem_iff.mp hU
  obtain ⟨m, n, x, _, _, hyx, hxp, hr⟩ := exists_pow_sub_nat_mul_eq_zero_btwn hy hyp
  exact ⟨x, hpU ⟨lt_trans hpy hyx, hxp⟩, le_trans hy hyx.le, m, n, hr⟩
/-- Proposition 40 (`main.tex:1316`). -/
theorem exists_regularRepresentable_not_representable_of_lt {t q : ℝ} (ht0 : 1 / 2 ≤ t) (htq : t <
    q) (hq1 : q < 1) : ∃ (N : ℕ) (σ : Set (Fin N) → Set (Fin N)), IsRegularRepresentableSelection t
    σ ∧ ¬ IsRepresentableSelection q σ := by
  have ht1 : t < 1 := lt_trans htq hq1; have hq0 : 1 / 2 ≤ q := le_trans ht0 htq.le
  let kt := t / (1 - t); let kq := q / (1 - q); have hkt1 : 1 ≤ kt := odds_ge_one ht0 ht1
  have hkt0 : 0 < kt := lt_of_lt_of_le zero_lt_one hkt1; have hkt_kq : kt < kq :=
    (by dsimp [kt, kq]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith)
  obtain ⟨m, n, x₀, hm2, hn1, hkt_x, hx_kq, hz⟩ := exists_pow_sub_nat_mul_eq_zero_btwn hkt1 hkt_kq
  have hm1 : 1 ≤ m := (by omega); have hx₀0 : 0 < x₀ := lt_trans hkt0 hkt_x; have hnx : (n : ℝ) = x₀
    ^ (m - 1) := mul_right_cancel₀ hx₀0.ne' (by rw [← pow_succ, Nat.sub_add_cancel hm1]; linarith)
  have hlt_iff {y : ℝ} (hy : 0 < y) : y ^ m - (n : ℝ) * y < 0 ↔ y < x₀ := by
    rw [hnx, show y ^ m = y ^ (m - 1) * y by rw [← pow_succ, Nat.sub_add_cancel hm1], ← sub_mul,
      ← pow_lt_pow_iff_left₀ hy.le hx₀0.le (n := m - 1) (by omega)]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  obtain ⟨σ₀, ⟨μ₀, hμ₀, hrep₀⟩, hc1, hc2, hc3⟩ :=
    (exists_regularRepresentable_thresholdChainConstraints_iff hm1 hn1.le ht0 ht1).mpr ((hlt_iff
    hkt0).mpr hkt_x); obtain rfl := funext (representsSelection_iff.mp hrep₀)
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv; let pull (ν : Fin (m + n) → ℝ) x := ν (e x)
  have hev (ν : Fin (m + n) → ℝ) (X : Set (Fin m ⊕ Fin n)) :
      eventProb (pull ν) X = eventProb ν (e '' X) := by
    classical
    rw [eventProb_def, eventProb_def, ← e.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [pull]
  have hpP {ν} (hν : IsProbDist ν) : IsProbDist (pull ν) := isProbDist_iff.mpr ⟨fun x ↦
    hν.nonneg (e x), by rw [← eventProb_univ_eq_sum, hev, Set.image_univ, Equiv.range_eq_univ,
      eventProb_univ hν]⟩
  have hsing {ν} (hν : IsProbDist ν) {r} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) {X ω} (hωX : ω ∉ X) :
      stableRevisionOp (pull ν) r (insert ω X) = {ω} ↔
        stableRevisionOp ν r (insert (e ω) (e '' X)) = {e ω} := by
    rw [← Set.singleton_union, ← Set.singleton_union, Set.union_comm, Set.union_comm {e ω},
      stableRevisionOp_union_singleton_eq_singleton_iff (hpP hν) hr0 hr1 hωX,
      stableRevisionOp_union_singleton_eq_singleton_iff hν hr0 hr1 (by simpa using hωX), hev]
  let μ₁ y := μ₀ (e.symm y); have hpull₁ : pull μ₁ = μ₀ := (by ext x; simp [pull, μ₁])
  have hμ₁ : IsRegularProbDist μ₁ := isRegularProbDist_iff.mpr ⟨isProbDist_iff.mpr
    ⟨fun y ↦ hμ₀.isProbDist.nonneg _, by rw [e.symm.sum_comp μ₀, hμ₀.isProbDist.sum_eq_one]⟩,
      fun y ↦ hμ₀.pos _⟩
  refine ⟨m + n, stableRevisionOp μ₁ t, ⟨μ₁, hμ₁, representsSelection_iff.mpr fun _ ↦ rfl⟩, fun ⟨ν,
    hν, hrepν⟩ ↦ ?_⟩
  have htr {X ω} (hωX : ω ∉ X) : stableRevisionOp (pull ν) q (insert ω X) = {ω} ↔
      stableRevisionOp μ₀ t (insert ω X) = {ω} := by
    rw [hsing hν hq0 hq1 hωX, ← representsSelection_iff.mp hrepν, ← hsing hμ₁.isProbDist ht0 ht1
      hωX, hpull₁]
  exact not_lt.mpr hx_kq.le ((hlt_iff (hx₀0.trans hx_kq)).mp
    ((exists_representable_thresholdChainConstraints_iff hm1 hn1.le hq0 hq1).mp
      ⟨stableRevisionOp (pull ν) q, ⟨pull ν, hpP hν, representsSelection_iff.mpr fun _ ↦ rfl⟩,
        fun i hi ↦ (htr (by simp [Fin.ext_iff])).mpr (hc1 i hi),
        fun j ↦ (htr (by simp)).mpr (hc2 j), fun h0 ↦ hc3 (by
          rw [Set.singleton_union] at h0 ⊢; exact (htr (by simp)).mp h0)⟩))
/-- Normalized $(1, k, k^2)$ distribution on `Fin 3` with $k = t / (1 - t)$ (`main.tex:1369`). -/
noncomputable def threeStatePowerDist (t : ℝ) : Fin 3 → ℝ :=
  let k := t / (1 - t); let Z := 1 + k + k ^ 2; ![1 / Z, k / Z, k ^ 2 / Z]
lemma threeStatePowerDist_def (t : ℝ) :
    threeStatePowerDist t =
      let k := t / (1 - t); let Z := 1 + k + k ^ 2; ![1 / Z, k / Z, k ^ 2 / Z] := by rfl
theorem isRegularProbDist_threeStatePowerDist {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    IsRegularProbDist (threeStatePowerDist t) := by
  have hk : 0 < t / (1 - t) := lt_of_lt_of_le zero_lt_one (odds_ge_one ht0 ht1)
  convert regProb_of_pos (w := ![1, t / (1 - t), (t / (1 - t)) ^ 2])
    (fun i ↦ by fin_cases i <;> dsimp <;> positivity) using 1
  ext i; rw [threeStatePowerDist, Fin.sum_univ_three]; fin_cases i <;> rfl
/-- Observation (`main.tex:1364-1373`). -/
theorem threeStatePowerDist_not_trans_not_scott_not_half_rep {t : ℝ} (ht_gt : 1 / 2 < t) (ht1 :
    t < 1) : let σ := stableRevisionOp (threeStatePowerDist t) t
    IsRegularRepresentableSelection t σ ∧ SelDomWeak σ {1} {2} ∧ SelDomWeak σ {0} {1} ∧
      SelDomStrict σ {2} {0} ∧ ¬ (∀ x y z : Fin 3, SelDomWeak σ {y} {x} → SelDomWeak σ {z} {y} →
        SelDomWeak σ {z} {x}) ∧ ¬ SatisfiesSelScott σ ∧ ¬ IsRepresentableSelection (1 / 2) σ := by
  intro σ; have ht0 : 1 / 2 ≤ t := ht_gt.le; let k := t / (1 - t); let Z := 1 + k + k ^ 2
  have hμ := isRegularProbDist_threeStatePowerDist ht0 ht1
  have hk_gt : 1 < k := (by dsimp [k]; rw [one_lt_div (by linarith)]; linarith)
  have hZ : 0 < Z := (by dsimp [Z]; linarith [sq_nonneg k])
  have hd (a b : Fin 3) {wa wb : ℝ} (ha : threeStatePowerDist t a = wa / Z)
      (hb : threeStatePowerDist t b = wb / Z) :
      SelStateDom σ a {b} ↔ a ∉ ({b} : Set (Fin 3)) ∧ k * wb < wa :=
    (selStateDom_stableRevisionOp_iff hμ ht0 ht1 a {b}).trans (and_congr_right fun _ ↦ by
      rw [eventProb_singleton, ha, hb, ← mul_div_assoc, div_lt_div_iff_of_pos_right hZ])
  have hw12 := selDomWeak_singleton_iff.mpr (mt (hd 2 1 rfl rfl).mp fun ⟨_, h⟩ ↦ by nlinarith)
  have hw01 := selDomWeak_singleton_iff.mpr (mt (hd 1 0 rfl rfl).mp fun ⟨_, h⟩ ↦ by linarith)
  have hs20 := selDomStrict_singleton_iff.mpr ((hd 2 0 rfl rfl).mpr ⟨by simp, by nlinarith⟩)
  have hnsc : ¬ SatisfiesSelScott σ := fun hsc ↦ by
    let A : Fin 3 → Set (Fin 3) := ![{1}, {0}, {2}]; let B : Fin 3 → Set (Fin 3) := ![{2}, {1}, {0}]
    have hbal : IsBalancedSeq A B := isBalancedSeq_iff.mpr fun ω ↦ by
      classical
      rw [occCount_def, occCount_def, Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases ω <;> simp [A, B]
    exact notLtOfGe_iff.mp (notLtOfGe_selDom σ) {0} {2} ((satisfiesSelScott_iff.mp hsc) 2 A B hbal
      (fun i ↦ by fin_cases i <;> [exact Or.inr hw12; exact Or.inr hw01; exact Or.inl hs20]) 2) hs20
  refine ⟨⟨_, hμ, representsSelection_iff.mpr fun _ ↦ rfl⟩, hw12, hw01, hs20, fun htr ↦
    (selDomWeak_singleton_iff.mp (htr 2 1 0 hw12 hw01)) (selDomStrict_singleton_iff.mp hs20), hnsc,
    fun ⟨ν, hν, hrepν⟩ ↦ ?_⟩
  have h1_σ : SelS1 σ := (selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ
  rw [funext (representsSelection_iff.mp hrepν)] at h1_σ hnsc
  exact hnsc (satisfiesSelScott_stableRevisionOp ((selS1_stableRevisionOp_iff_isRegularProbDist hν
    le_rfl (by norm_num)).mp h1_σ))
/-! ### Section 4.7: Ratio Invariance and Comparison with Ordinary Balancedness at $t = 1/2$ -/
/-- Ratio-representation invariance of `IsTBalanced` (`main.tex:1405`, Footnote 17). -/
theorem isTBalanced_iff_of_mul_eq {n : ℕ} {σ : Set Ω → Set Ω} {p₁ q₁ p₂ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂
    : 0 < q₂) (hmul : p₁ * q₂ = p₂ * q₁) (A B : Fin n → Set Ω) : IsTBalanced σ p₁ q₁ A B ↔
    IsTBalanced σ p₂ q₂ A B := by
  rw [isTBalanced_iff, isTBalanced_iff]; have hs {a₁ b₁ a₂ b₂ sA wA sB wB : ℕ} (hb₁ : 0 < b₁) (h :
    a₁ * b₂ = a₂ * b₁) (heq : b₁ * sA + a₁ * wA = a₁ * sB + b₁ * wB) : b₂ * sA + a₂ * wA = a₂ * sB +
    b₂ * wB := (by zify at hb₁ h heq ⊢; nlinarith)
  exact ⟨fun h ω ↦ hs hq₁ hmul (h ω), fun h ω ↦ hs hq₂ hmul.symm (h ω)⟩
/-- Ratio-representation invariance of `SatisfiesScottT` (`main.tex:1405`, Footnote 17). -/
theorem satisfiesScottT_iff_of_mul_eq {σ : Set Ω → Set Ω} {p₁ q₁ p₂ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0
    < q₂) (hmul : p₁ * q₂ = p₂ * q₁) : SatisfiesScottT σ p₁ q₁ ↔ SatisfiesScottT σ p₂ q₂ := by
  rw [satisfiesScottT_iff, satisfiesScottT_iff]; exact forall_congr' fun _ ↦
    forall_congr' fun A ↦ forall_congr' fun B ↦ by rw [isTBalanced_iff_of_mul_eq hq₁ hq₂ hmul A B]
/-- When $A_i \succcurlyeq^\ast_\sigma B_i$ for all $i$, `IsTBalanced σ 1 1` is `IsBalancedSeq`. -/
theorem isTBalanced_one_one_iff_isBalancedSeq {n : ℕ} {σ : Set Ω → Set Ω} {A B : Fin n → Set Ω}
    (hall : ∀ i : Fin n, SelDomStar σ (A i) (B i)) : IsTBalanced σ 1 1 A B ↔ IsBalancedSeq A B := by
  classical
  have hp (X : Fin n → Set Ω) (ω : Ω) : (∑ i : Fin n, if ω ∈ X i ∧ SelDomStrict σ (A i) (B i)
      then 1 else 0) + (∑ i : Fin n, if ω ∈ X i ∧ ¬ SelDomStrict σ (A i) (B i) ∧
        SelDomWeak σ (A i) (B i) then 1 else 0) = occCount X ω := by
    rw [occCount_def, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hω : ω ∈ X i <;> [by_cases hs : SelDomStrict σ (A i) (B i) <;>
      simp [hω, hs, (selDomStar_iff.mp (hall i)).resolve_left]; simp [hω]]
  rw [isTBalanced_iff, isBalancedSeq_iff]; exact forall_congr' fun ω ↦ by
    simp only [one_mul, occStrictA_def, occWeakA_def, occStrictB_def, occWeakB_def, hp]
/-- `SatisfiesSelScott σ` unconditionally implies `SatisfiesScottT σ 1 1`. -/
theorem satisfiesScottT_one_one_of_satisfiesSelScott {σ : Set Ω → Set Ω} (hScott : SatisfiesSelScott
    σ) : SatisfiesScottT σ 1 1 := by
  have hS := satisfiesSPlus_iff.mp (satisfiesSPlus_of_satisfiesJointScott (notLtOfGe_selDom σ)
    (compA1_selDom σ) hScott); exact satisfiesScottT_iff.mpr fun m A B hb hi hl ↦ hS m A B
    ((isTBalanced_one_one_iff_isBalancedSeq fun i ↦ (eq_or_ne i (Fin.last m)).elim (fun h ↦ h ▸
    Or.inl hl) fun hne ↦ hi i (Fin.lt_last_iff_ne_last.mpr hne)).mp hb) hi hl
private lemma pair_ne_singleton {x₁ x₂ : Ω} (h : x₁ ≠ x₂) (ω : Ω) : ({x₁, x₂} : Set Ω) ≠ {ω} :=
  fun he ↦ h ((Set.mem_singleton_iff.mp (he ▸ Set.mem_insert x₁ {x₂})).trans
    (Set.mem_singleton_iff.mp (he ▸ Set.mem_insert_of_mem x₁ rfl)).symm)
private lemma not_star_pair {x₁ x₂ y₁ y₂ : Ω} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (σ : Set Ω → Set Ω) : ¬
    SelDomStar σ {x₁, x₂} {y₁, y₂} ∧ ¬ SelDomStrict σ {x₁, x₂} {y₁, y₂} ∧ ¬ SelDomWeak σ {x₁, x₂}
    {y₁, y₂} := by
  have h : ¬ SelDomStar σ {x₁, x₂} {y₁, y₂} := fun hs ↦ hs.elim (fun ⟨ω, hA, _⟩ ↦ pair_ne_singleton
    hx ω hA) (fun ⟨ω, hB, _⟩ ↦ pair_ne_singleton hy ω hB)
  exact ⟨h, fun x ↦ h (Or.inl x), fun x ↦ h (Or.inr x)⟩
/-- Without `(S1)`, `SatisfiesScottT σ 1 1` does not imply `SatisfiesSelScott σ`. -/
theorem exists_satisfiesScottT_one_one_not_satisfiesSelScott : ∃ σ : Set (Fin 2) → Set (Fin 2),
    SelS2 σ ∧ SatisfiesScottT σ 1 1 ∧ ¬ SatisfiesSelScott σ := by
  let σ : Set (Fin 2) → Set (Fin 2) := fun _ ↦ ∅
  have hnd (ω : Fin 2) (X : Set (Fin 2)) : ¬ SelStateDom σ ω X := fun hd ↦ absurd
    (selStateDom_iff.mp hd).2 (Set.singleton_ne_empty _).symm; refine ⟨σ, fun _ ↦ Set.empty_subset
    _, satisfiesScottT_iff.mpr fun _ _ _ _ _ ⟨ω, _, hd⟩ ↦ hnd ω _ hd, fun hsc ↦ ?_⟩
  let A : Fin 2 → Set (Fin 2) := ![{0, 1}, ∅]; let B : Fin 2 → Set (Fin 2) := ![{0}, {1}]
  have hbal : IsBalancedSeq A B := isBalancedSeq_iff.mpr fun ω ↦ by
    classical
    rw [occCount_def, occCount_def, Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases ω <;> simp [A, B]
  rcases (satisfiesSelScott_iff.mp hsc) 1 A B hbal
    (fun i ↦ by fin_cases i <;> exact Or.inr (selDomWeak_singleton_iff.mpr (hnd _ _))) 0 with
    ⟨ω, _, hd⟩ | ⟨ω, h01, _⟩
  exacts [hnd ω _ hd, pair_ne_singleton (by decide : (0 : Fin 2) ≠ 1) ω h01]
private noncomputable def fin4Dist : Fin 4 → ℝ := ![4 / 10, 2 / 10, 1 / 10, 3 / 10]
private lemma reg_fin4Dist : IsRegularProbDist fin4Dist := by
  rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_four]
  refine ⟨⟨fun i ↦ ?_, by norm_num [fin4Dist]⟩, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [fin4Dist]
/-- Footnote 18, first sequence (`main.tex:1423`). -/
theorem exists_isBalancedSeq_not_isTBalanced_one_one : ∃ σ : Set (Fin 4) → Set (Fin 4),
    let A : Fin 3 → Set (Fin 4) := ![{1, 2}, {0}, {3}]; let B := ![{0, 3}, {1}, {2}]
    IsRegularRepresentableSelection (1 / 2) σ ∧ SelDomStrict σ {0} {1} ∧ SelDomStrict σ {3} {2} ∧
      ¬ SelDomStar σ {1, 2} {0, 3} ∧ ¬ SelDomStar σ {0, 3} {1, 2} ∧
      IsBalancedSeq A B ∧ ¬ IsTBalanced σ 1 1 A B := by
  classical
  have hμ := reg_fin4Dist; let σ := stableRevisionOp fin4Dist (1 / 2)
  have hs {a b : Fin 4} (hne : a ∉ ({b} : Set (Fin 4))) (h : fin4Dist b < fin4Dist a) :
      SelDomStrict σ {a} {b} := selDomStrict_singleton_iff.mpr
    ((selStateDom_stableRevisionOp_half_iff hμ.isProbDist a {b}).mpr ⟨hne, by simpa using h⟩)
  have hs01 := hs (a := 0) (b := 1) (by decide) (by norm_num [fin4Dist])
  have hinc := not_star_pair (x₁ := 1) (x₂ := 2) (y₁ := 0) (y₂ := 3) (by decide) (by decide) σ
  refine ⟨σ, ⟨_, hμ, representsSelection_iff.mpr fun _ ↦ rfl⟩, hs01, hs (by decide)
    (by norm_num [fin4Dist]), hinc.1, (not_star_pair (by decide) (by decide) σ).1,
    isBalancedSeq_iff.mpr fun ω ↦ by
      rw [occCount_def, occCount_def, Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases ω <;> simp,
    fun h ↦ by
      have h1 := isTBalanced_iff.mp h 1
      simp only [occStrictA_def, occWeakA_def, occStrictB_def, occWeakB_def, Fin.sum_univ_three]
        at h1; simp [hs01, hinc.2.1, hinc.2.2] at h1⟩
/-- Footnote 18, second sequence (`main.tex:1423`). -/
theorem exists_isTBalanced_one_one_not_isBalancedSeq : ∃ σ : Set (Fin 4) → Set (Fin 4),
    let A : Fin 2 → Set (Fin 4) := ![{0}, {1, 2}]; let B := ![{0}, {2, 3}]
    IsRegularRepresentableSelection (1 / 2) σ ∧ SelDomWeak σ {0} {0} ∧
      ¬ SelDomStar σ {1, 2} {2, 3} ∧ ¬ SelDomStar σ {2, 3} {1, 2} ∧
      IsTBalanced σ 1 1 A B ∧ ¬ IsBalancedSeq A B := by
  classical
  have hμ := reg_fin4Dist; let σ := stableRevisionOp fin4Dist (1 / 2)
  have hw00 : SelDomWeak σ {0} {0} := selDomWeak_singleton_iff.mpr fun hd ↦ (selStateDom_iff.mp
    hd).1 (Set.mem_singleton 0)
  have hinc := not_star_pair (x₁ := 1) (x₂ := 2) (y₁ := 2) (y₂ := 3) (by decide) (by decide) σ
  refine ⟨σ, ⟨_, hμ, representsSelection_iff.mpr fun _ ↦ rfl⟩, hw00, hinc.1,
    (not_star_pair (by decide) (by decide) σ).1, isTBalanced_iff.mpr fun ω ↦ by
      simp only [occStrictA_def, occWeakA_def, occStrictB_def, occWeakB_def, Fin.sum_univ_two]
      fin_cases ω <;> simp [hw00, selDomStrict_irrefl σ {0}, hinc.2.1, hinc.2.2], fun h ↦ by
      have h1 := isBalancedSeq_iff.mp h 1
      rw [occCount_def, occCount_def, Fin.sum_univ_two, Fin.sum_univ_two] at h1; simp at h1⟩
/-! ### Section 4.7: General Representation Theorem for Rational Thresholds -/
private lemma div_add_bounds {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) : 1 / 2 ≤ (p : ℝ) / (p + q) ∧ (p :
    ℝ) / (p + q) < 1 ∧ ((p : ℝ) / (p + q)) / (1 - (p : ℝ) / (p + q)) = (p : ℝ) / q := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [show (p : ℝ) / (p + q) = ((p : ℝ) / q) / ((p : ℝ) / q + 1) by
    field_simp [hq0.ne', (add_pos_of_nonneg_of_pos (Nat.cast_nonneg p) hq0).ne']]
  exact odds_inv_props ((one_le_div hq0).mpr (Nat.cast_le.mpr hqp))
/-- Probabilistic soundness of `(Scott[t])` (`main.tex:1439-1452`). -/
theorem satisfiesScottT_stableRevisionOp [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {p q : ℕ} (hq :
    0 < q) (hqp : q ≤ p) : SatisfiesScottT (stableRevisionOp μ ((p : ℝ) / (p + q))) p q := by
  classical
  obtain ⟨ht0, ht1, hodds⟩ := div_add_bounds hq hqp; have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let σ := stableRevisionOp μ ((p : ℝ) / (p + q)); rw [satisfiesScottT_iff]; intro m A B hbal hi hl
  let S (i : Fin (m + 1)) := SelDomStrict σ (A i) (B i); let W i := ¬ S i ∧ SelDomWeak σ (A i) (B i)
  let tm (c₁ c₂ : ℕ) (X : Fin (m + 1) → Set Ω) (i : Fin (m + 1)) : ℝ :=
    c₁ * (if S i then eventProb μ (X i) else 0) + c₂ * if W i then eventProb μ (X i) else 0
  have hslt (i : Fin (m + 1)) (hs : S i) : tm p q B i < tm q p A i := by
    obtain ⟨a, ha, hdom⟩ := selDomStrict_iff.mp hs; have hnw : ¬ W i := fun h ↦ h.1 hs
    have hgt := ((selStateDom_stableRevisionOp_iff_of_isProbDist hμ ht0 ht1 a (B i)).mp hdom).2
    rw [hodds, div_mul_eq_mul_div, div_lt_iff₀ hq0] at hgt
    simp only [tm, hs, hnw, ↓reduceIte, ha, eventProb_singleton]; linarith
  have hRL (i : Fin (m + 1)) : tm p q B i ≤ tm q p A i := if hs : S i then (hslt i hs).le else by
    have hw : SelDomWeak σ (A i) (B i) := ((selDomStar_iff.mp ((eq_or_ne i (Fin.last m)).elim (fun h
      ↦ h ▸ Or.inl hl) fun hne ↦ hi i (Fin.lt_last_iff_ne_last.mpr hne))).resolve_left hs)
    obtain ⟨b, hb, hnd⟩ := selDomWeak_iff.mp hw; simp only [tm, hs, show W i from ⟨hs, hw⟩,
      ↓reduceIte, hb, eventProb_singleton, mul_zero, zero_add]
    if hbA : b ∈ A i then nlinarith [single_le_eventProb hμ.nonneg hbA, hμ.nonneg b,
      (Nat.cast_le.mpr hqp : (q : ℝ) ≤ p)]
    else
      rw [selStateDom_stableRevisionOp_iff_of_isProbDist hμ ht0 ht1, not_and, not_lt, hodds,
        div_mul_eq_mul_div, le_div_iff₀ hq0] at hnd; linarith [hnd hbA]
  have hse (c₁ c₂ : ℕ) (X : Fin (m + 1) → Set Ω) : (∑ i, tm c₁ c₂ X i) = ∑ ω : Ω,
      ((c₁ * (∑ i, if ω ∈ X i ∧ S i then 1 else 0) +
        c₂ * (∑ i, if ω ∈ X i ∧ W i then 1 else 0) : ℕ) : ℝ) * μ ω := by
    have hI (i : Fin (m + 1)) : tm c₁ c₂ X i = ∑ ω, ((if ω ∈ X i ∧ S i then (c₁ : ℝ) else 0) +
        if ω ∈ X i ∧ W i then (c₂ : ℝ) else 0) * μ ω := by
      by_cases hs : S i <;> by_cases hw : W i <;>
        simp [tm, hs, hw, eventProb_def, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul]
    simp_rw [hI]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib]; congr 1; push_cast; congr 1 <;>
      rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hseq : (∑ i, tm q p A i) = ∑ i, tm p q B i := (hse q p A).trans
    ((Finset.sum_congr rfl fun ω _ ↦ by
      have hb := isTBalanced_iff.mp hbal ω
      rw [occStrictA_def, occWeakA_def, occStrictB_def, occWeakB_def] at hb; rw [hb]).trans
      (hse p q B).symm)
  linarith [Finset.sum_lt_sum (fun i _ ↦ hRL i) ⟨Fin.last m, Finset.mem_univ _, hslt _ hl⟩]
private lemma clear_rat_denoms {I : Type*} [Finite I] (u : I → ℚ) (hu : 0 ≤ u) : ∃ (d : ℕ) (c : I →
    ℕ), 0 < d ∧ ∀ i : I, (d : ℚ) * u i = (c i : ℚ) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I; let d : ℕ := ∏ i : I, (u i).den
  refine ⟨d, fun i ↦ (u i).num.toNat * (d / (u i).den), Finset.prod_pos fun i _ ↦ (u i).den_pos, fun
    i ↦ ?_⟩; have hmul : (u i).den * (d / (u i).den) = d := Nat.mul_div_cancel'
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have htn : ((u i).num.toNat : ℚ) = u i * (u i).den := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hu i)), ← Rat.mul_den_eq_num]
  calc (d : ℚ) * u i = ((u i).den * (d / (u i).den) : ℕ) * u i := by rw [hmul]
    _ = ((u i).num.toNat * (d / (u i).den) : ℕ) := by push_cast; rw [htn]; ring
/-- Motzkin state-dominance representation (`main.tex:1454-1515` & Footnote 19). -/
lemma exists_regular_stateDom_rep_of_s1_s2_scottT [Fintype Ω] [Nonempty Ω] {σ : Set Ω → Set Ω} (h1 :
    SelS1 σ) (h2 : SelS2 σ) {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) (hScott : SatisfiesScottT σ p q) :
    ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ ∀ (ω : Ω) (X : Set Ω), SelStateDom σ ω X ↔ SelStateDom
    (stableRevisionOp μ ((p : ℝ) / (p + q))) ω X := by
  classical
  obtain ⟨ht0, ht1, hodds⟩ := div_add_bounds hq hqp
  let Sp (x : Set Ω × Set Ω) := SelDomStrict σ x.1 x.2; let Wp x := ¬ Sp x ∧ SelDomWeak σ x.1 x.2
  let dM (P : Set Ω × Set Ω → Prop) (c₁ c₂ : ℕ) : Matrix {x // P x} Ω ℚ :=
    Matrix.of fun i x ↦ (if x ∈ i.1.1 then (c₁ : ℚ) else 0) - if x ∈ i.1.2 then (c₂ : ℚ) else 0
  let SW := {r // Wp r}; let SS := {s // Sp s}; let M₁ := dM Wp p q; let M₂ := dM Sp q p
  have hfeas : ∃ μ : Ω → ℝ, 0 ≤ M₁.map (Rat.cast : ℚ → ℝ) *ᵥ μ ∧
      ∀ s : SS, 0 < (M₂.map (Rat.cast : ℚ → ℝ) *ᵥ μ) s := by
    rw [motzkin_transposition]; rintro ⟨α, β, hα, hβ, ⟨s₀, hs₀⟩, hM⟩
    obtain ⟨d, c, hd_pos, hc⟩ := clear_rat_denoms (Sum.elim α β) (Sum.forall.mpr ⟨hα, hβ⟩)
    let aW (r : SW) := c (Sum.inl r); let bS (s : SS) := c (Sum.inr s)
    have hb₀ : 0 < bS s₀ := Nat.cast_pos.mp ((show (d : ℚ) * β s₀ = (bS s₀ : ℚ) by
      simpa [bS] using hc (Sum.inr s₀)) ▸ mul_pos (Nat.cast_pos.mpr hd_pos) hs₀)
    let Idx := (Σ r : SW, Fin (aW r)) ⊕ (Σ s : SS, Fin (bS s))
    let z₀ : Idx := Sum.inr ⟨s₀, ⟨0, hb₀⟩⟩; have _ : Nonempty Idx := ⟨z₀⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos (α := Idx))
    let e₀ := (finCongr hm).symm.trans (Fintype.equivFin Idx).symm
    let e := (Equiv.swap (Fin.last m) (e₀.symm z₀)).trans e₀
    let pI : Idx → Set Ω × Set Ω := Sum.elim (fun r ↦ r.1.1) (fun s ↦ s.1.1)
    let A (i : Fin (m + 1)) := (pI (e i)).1; let B (i : Fin (m + 1)) := (pI (e i)).2
    let ind (S : Set Ω) (ω : Ω) : ℕ := if ω ∈ S then 1 else 0
    have hsi (g : Set Ω × Set Ω → ℕ) : (∑ i, g (A i, B i)) =
        (∑ r : SW, aW r * g r.1) + ∑ s : SS, bS s * g s.1 := by
      rw [show (∑ i, g (A i, B i)) = ∑ z : Idx, g (pI z) from e.sum_comp (fun z ↦ g (pI z)),
        Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]; simp [pI]
    have htV {P : Set Ω × Set Ω → Prop} [Fintype {x // P x}] (c₁ c₂ : ℕ) (γ : {x // P x} → ℚ)
        (w : {x // P x} → ℕ) (hw : ∀ i, (d : ℚ) * γ i = w i) (ω : Ω) : (d : ℚ) *
          ((dM P c₁ c₂)ᵀ *ᵥ γ) ω = c₁ * ((∑ i, w i * ind i.1.1 ω : ℕ) : ℚ) -
            c₂ * ((∑ i, w i * ind i.1.2 ω : ℕ) : ℚ) := by
      simp only [dM, ind, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Finset.mul_sum, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (d : ℚ), mul_assoc, hw i]; split_ifs <;> simp; ring
    have hcntS (pr : Set Ω × Set Ω → Set Ω) (ω : Ω) : (∑ i, if ω ∈ pr (A i, B i) ∧
        Sp (A i, B i) then 1 else 0) = ∑ s : SS, bS s * ind (pr s.1) ω := by
      rw [hsi (fun x ↦ if ω ∈ pr x ∧ Sp x then 1 else 0), Finset.sum_eq_zero fun (r : SW) _ ↦ by
        simp [r.2.1], zero_add]; exact Finset.sum_congr rfl fun s _ ↦ by simp [ind, s.2]
    have hcntW (pr : Set Ω × Set Ω → Set Ω) (ω : Ω) : (∑ i, if ω ∈ pr (A i, B i) ∧
        Wp (A i, B i) then 1 else 0) = ∑ r : SW, aW r * ind (pr r.1) ω := by
      rw [hsi (fun x ↦ if ω ∈ pr x ∧ Wp x then 1 else 0), Finset.sum_eq_zero fun (s : SS) _ ↦ by
        simp [Wp, s.2], add_zero]; exact Finset.sum_congr rfl fun r _ ↦ by simp [ind, r.2]
    have hbal : IsTBalanced σ p q A B := isTBalanced_iff.mpr fun ω ↦ by
      have hω0 : (d : ℚ) * ((M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β) ω) = 0 :=
        (congrArg ((d : ℚ) * ·) (congrFun hM ω)).trans (mul_zero _)
      dsimp only [M₁, M₂] at hω0; rw [Pi.add_apply, mul_add, htV p q α aW (fun r ↦ hc (Sum.inl r))
        ω, htV q p β bS (fun s ↦ hc (Sum.inr s)) ω] at hω0
      rw [occStrictA_def, occWeakA_def, occStrictB_def, occWeakB_def, hcntS Prod.fst ω, hcntW
        Prod.fst ω, hcntS Prod.snd ω, hcntW Prod.snd ω]
      exact Nat.cast_injective (R := ℚ) (by simp only [Nat.cast_add, Nat.cast_mul]; linarith)
    exact (satisfiesScottT_iff.mp hScott) m A B hbal (fun i _ ↦ by
        dsimp [A, B]; rcases e i with ⟨r, _⟩ | ⟨s, _⟩; exacts [Or.inr r.2.2, Or.inl s.2])
      (by simpa [A, B, pI, e, z₀] using s₀.2)
  obtain ⟨μ, hM₁, hM₂⟩ := hfeas; have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmV {P : Set Ω × Set Ω → Prop} (c₁ c₂ : ℕ) (i : {x // P x}) :
      ((dM P c₁ c₂).map (Rat.cast : ℚ → ℝ) *ᵥ μ) i =
        c₁ * eventProb μ i.1.1 - c₂ * eventProb μ i.1.2 := by
    simp only [dM, eventProb_def, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hstr {C D : Set Ω} (hs : SelDomStrict σ C D) :
      (p : ℝ) * eventProb μ D < (q : ℝ) * eventProb μ C :=
    let s : SS := ⟨(C, D), hs⟩; (by linarith [hM₂ s, hmV q p s])
  have hwk {C D : Set Ω} (hns : ¬ SelDomStrict σ C D) (hw : SelDomWeak σ C D) :
      (q : ℝ) * eventProb μ D ≤ (p : ℝ) * eventProb μ C :=
    let r : SW := ⟨(C, D), ⟨hns, hw⟩⟩; (by linarith [show (0 : ℝ) ≤ _ from hM₁ r, hmV p q r])
  have hμ_pos (ω : Ω) : 0 < μ ω := pos_of_mul_pos_right
    (by simpa using hstr (selDomStrict_singleton_iff.mpr (selStateDom_empty h1 h2 ω))) hq0.le
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›; let Z := ∑ ω, μ ω; have hμ' := regProb_of_pos hμ_pos
  have hZ : 0 < Z := Finset.sum_pos (fun ω _ ↦ hμ_pos ω) ⟨ω₀, Finset.mem_univ ω₀⟩
  refine ⟨fun ω ↦ μ ω / Z, hμ', fun ω X ↦ ?_⟩
  rw [selStateDom_stableRevisionOp_iff hμ' ht0 ht1, hodds, eventProb_div_const,
    show ((p : ℝ) / q) * (eventProb μ X / Z) < μ ω / Z ↔ (p : ℝ) * eventProb μ X < (q : ℝ) * μ ω by
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hZ, div_mul_eq_mul_div, div_lt_iff₀ hq0,
        mul_comm (μ ω)]]
  refine ⟨fun hd ↦ ⟨(selStateDom_iff.mp hd).1, by simpa using hstr (selDomStrict_singleton_iff.mpr
    hd)⟩, fun ⟨_, hlt⟩ ↦ by_contra fun hnd ↦ if hs : SelDomStrict σ X {ω} then ?_ else
      by linarith [by simpa using hwk hs (selDomWeak_singleton_iff.mpr hnd)]⟩
  obtain ⟨x, rfl, hxω⟩ := selDomStrict_iff.mp hs
  have hgx := hstr (selDomStrict_singleton_iff.mpr hxω); simp only [eventProb_singleton] at hgx hlt
  nlinarith [hμ_pos ω, hμ_pos x, (Nat.cast_le.mpr hqp : (q : ℝ) ≤ p)]
/-- On a finite space under `(S1)` and `(S2)`, `SatisfiesSelScott σ ↔ SatisfiesScottT σ 1 1`. -/
theorem satisfiesSelScott_iff_satisfiesScottT_one_one [Finite Ω] {σ : Set Ω → Set Ω} (h1 : SelS1 σ)
    (h2 : SelS2 σ) : SatisfiesSelScott σ ↔ SatisfiesScottT σ 1 1 := by
  refine ⟨satisfiesScottT_one_one_of_satisfiesSelScott, fun hT ↦ ?_⟩; let _ := Fintype.ofFinite Ω
  refine (isEmpty_or_nonempty Ω).elim (fun he ↦ satisfiesSelScott_iff.mpr fun _ _ _ _ ha ↦
    (ha 0).elim (fun ⟨ω, _⟩ ↦ he.elim ω) fun ⟨ω, _⟩ ↦ he.elim ω) fun _ ↦ ?_
  obtain ⟨μ, hμ, hd⟩ := exists_regular_stateDom_rep_of_s1_s2_scottT h1 h2 zero_lt_one le_rfl hT
  rw [show ((1 : ℕ) : ℝ) / ((1 : ℕ) + (1 : ℕ)) = 1 / 2 by norm_num] at hd
  have hst (A B : Set Ω) : SelDomStar σ A B ↔ SelDomStar (stableRevisionOp μ (1 / 2)) A B :=
    (by simp only [selDomStar_iff, selDomStrict_iff, selDomWeak_iff, hd])
  have hS := satisfiesSelScott_stableRevisionOp hμ; rw [satisfiesSelScott_iff] at hS ⊢
  exact fun m A B hb hall i ↦ (hst _ _).mpr (hS m A B hb (fun j ↦ (hst _ _).mp (hall j)) i)
/-- Theorem 4.5 (ratio form, `main.tex:1427`). -/
theorem isRegularRepresentableSelection_div_iff [Fintype Ω] [Nonempty Ω] {p q : ℕ} (hq : 0 < q) (hqp
    : q ≤ p) (σ : Set Ω → Set Ω) : IsRegularRepresentableSelection ((p : ℝ) / (p + q)) σ ↔ SelS1 σ ∧
    SelS2 σ ∧ SelS3 σ ∧ SelS4 σ ∧ SatisfiesScottT σ p q := by
  let t := (p : ℝ) / (p + q); obtain ⟨ht0, ht1, _⟩ := div_add_bounds hq hqp
  refine ⟨fun ⟨μ, hμ, hrep⟩ ↦ ?_, fun ⟨h1, h2, h3, h4, hScott⟩ ↦ ?_⟩
  · obtain rfl := funext (representsSelection_iff.mp hrep)
    exact ⟨(selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ,
      selS2_stableRevisionOp hμ.isProbDist ht0 ht1, selS3_stableRevisionOp hμ.isProbDist ht0 ht1,
      selS4_stableRevisionOp hμ.isProbDist ht0 ht1, satisfiesScottT_stableRevisionOp hμ.isProbDist
      hq hqp⟩
  · obtain ⟨μ, hμ, heq⟩ := exists_regular_stateDom_rep_of_s1_s2_scottT h1 h2 hq hqp hScott
    let σ' := stableRevisionOp μ t
    have hp (Y : Set Ω) (x : Ω) (hxY : x ∉ Y) : σ (Y ∪ {x}) = {x} ↔ σ' (Y ∪ {x}) = {x} :=
      ((and_iff_right hxY).symm.trans (selStateDom_iff.symm.trans ((heq x Y).trans
      (selStateDom_iff.trans (and_iff_right hxY)))))
    refine ⟨μ, hμ, representsSelection_iff.mpr fun A ↦ ?_⟩; obtain ⟨hsub, hne, hi, hii⟩ :=
      (sel_apply_eq_iff_of_s1_s4 ((selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0
      ht1).mpr hμ) (selS2_stableRevisionOp hμ.isProbDist ht0 ht1) (selS3_stableRevisionOp
      hμ.isProbDist ht0 ht1) (selS4_stableRevisionOp hμ.isProbDist ht0 ht1) A (σ' A)).mp rfl
    refine (sel_apply_eq_iff_of_s1_s4 h1 h2 h3 h4 A (σ' A)).mpr ⟨hsub, hne, fun b hb ↦ (hp (A \ σ'
      A) b (fun h ↦ h.2 hb)).mpr (hi b hb), fun X hX hXne ↦ ?_⟩
    obtain ⟨x, hxX, hxne⟩ := hii X hX hXne
    exact ⟨x, hxX, fun hxeq ↦ hxne ((hp (A \ X) x (fun h ↦ h.2 hxX)).mp hxeq)⟩
/-- Canonical rational-threshold cancellation axiom `(Scott[t])` for $t \in \mathbb{Q}$. -/
def SatisfiesScottRat (t : ℚ) (σ : Set Ω → Set Ω) : Prop :=
  SatisfiesScottT σ (t / (1 - t)).num.natAbs (t / (1 - t)).den
lemma satisfiesScottRat_iff {t : ℚ} {σ : Set Ω → Set Ω} :
    SatisfiesScottRat t σ ↔ SatisfiesScottT σ (t / (1 - t)).num.natAbs (t / (1 - t)).den := Iff.rfl
private lemma rat_odds_nat_rep {t : ℚ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    let r := t / (1 - t); 0 < r.den ∧ r.den ≤ r.num.natAbs ∧
      (t : ℝ) = (r.num.natAbs : ℝ) / ((r.num.natAbs : ℝ) + (r.den : ℝ)) := by
  intro r; have h1t : 0 < 1 - t := sub_pos.mpr ht1; have hd : 0 < r.den := r.den_pos
  have hr1 : 1 ≤ r := (by dsimp [r]; rw [le_div_iff₀ h1t]; linarith)
  have hnum : (r.num.natAbs : ℚ) = r * r.den := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (by linarith)), ←
      Rat.mul_den_eq_num]
  have hc : (r.num.natAbs : ℚ) * (1 - t) = t * r.den :=
    (by rw [hnum, mul_right_comm, div_mul_cancel₀ _ h1t.ne']); have hsp : (0 : ℚ) < r.num.natAbs +
    r.den := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr hd)
  have ht_r := congrArg (Rat.cast : ℚ → ℝ) ((eq_div_iff hsp.ne').mpr
    (by linarith : t * (r.num.natAbs + r.den) = r.num.natAbs)); push_cast at ht_r
  exact ⟨hd, by exact_mod_cast (show (r.den : ℚ) ≤ r.num.natAbs by
    nlinarith [(Nat.cast_pos (α := ℚ)).mpr hd]), ht_r⟩
/-- Ratio-representation independence of `SatisfiesScottRat`. -/
theorem satisfiesScottRat_iff_satisfiesScottT {t : ℚ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {p q : ℕ} (hq
    : 0 < q) (ht_eq : (t : ℝ) = (p : ℝ) / ((p : ℝ) + (q : ℝ))) (σ : Set Ω → Set Ω) :
    SatisfiesScottRat t σ ↔ SatisfiesScottT σ p q := by
  obtain ⟨hd, _, hrep⟩ := rat_odds_nat_rep ht0 ht1; rw [satisfiesScottRat_iff]
  refine satisfiesScottT_iff_of_mul_eq hd hq ?_; have heq_r := hrep.symm.trans ht_eq
  rw [div_eq_div_iff (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr hd)).ne'
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.mpr hq)).ne'] at heq_r
  exact_mod_cast (show ((t / (1 - t)).num.natAbs : ℝ) * q = p * (t / (1 - t)).den by linarith)
/-- Theorem 4.5 (`main.tex:1427`). -/
theorem isRegularRepresentableSelection_rat_iff [Fintype Ω] [Nonempty Ω] {t : ℚ} (ht0 : 1 / 2 ≤ t)
    (ht1 : t < 1) (σ : Set Ω → Set Ω) : IsRegularRepresentableSelection (t : ℝ) σ ↔ SelS1 σ ∧ SelS2
    σ ∧ SelS3 σ ∧ SelS4 σ ∧ SatisfiesScottRat t σ := by
  obtain ⟨hd, hle, hrep⟩ := rat_odds_nat_rep ht0 ht1; rw [hrep, satisfiesScottRat_iff]
  exact isRegularRepresentableSelection_div_iff hd hle σ
/-! ### Section 4.7: Rational Threshold Sufficiency and Threshold Interval Characterization -/
private lemma representsSelection_iff_odds [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t q : ℝ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) {σ : Set Ω → Set Ω} (hrep :
    RepresentsSelection μ t σ) : RepresentsSelection μ q σ ↔ ∀ (ω : Ω) (X : Set Ω), ω ∉ X → ((q / (1
    - q)) * eventProb μ X < μ ω ↔ SelStateDom σ ω X) := by
  obtain rfl := funext (representsSelection_iff.mp hrep)
  refine ⟨fun hqr ω X hωX ↦ by rw [funext (representsSelection_iff.mp hqr),
    selStateDom_stableRevisionOp_iff_of_isProbDist hμ hq0 hq1, and_iff_right hωX],
    fun hiff ↦ representsSelection_iff.mpr fun A ↦ ?_⟩
  have ho (ω : Ω) (X : Set Ω) (hωX : ω ∉ X) : (q / (1 - q)) * eventProb μ X < μ ω ↔
      (t / (1 - t)) * eventProb μ X < μ ω := (hiff ω X hωX).trans
    ((selStateDom_stableRevisionOp_iff_of_isProbDist hμ ht0 ht1 ω X).trans (and_iff_right hωX))
  refine (eq_or_lt_of_le (eventProb_nonneg hμ.nonneg A)).elim (fun h0 ↦ by simp only
    [stableRevisionOp_of_eventProb_le_zero _ h0.symm.le]) fun hpos ↦ ?_
  obtain ⟨hBA, hBne, hgt, hmin⟩ :=
    (stableRevisionOp_eq_iff hμ ht0 ht1 hpos (stableRevisionOp μ t A)).mp rfl
  symm; rw [stableRevisionOp_eq_iff hμ hq0 hq1 hpos]
  refine ⟨hBA, hBne, fun ω hωB ↦ (ho ω _ (fun (h : ω ∈ A \ _) ↦ h.2 hωB)).mpr (hgt ω hωB), fun X
    hXB hXne ↦ ?_⟩; obtain ⟨ω, hωX, hle⟩ := hmin X hXB hXne
  exact ⟨ω, hωX, not_lt.mp ((ho ω _ (fun (h : ω ∈ A \ X) ↦ h.2 hωX)).not.mpr (not_lt.mpr hle))⟩
/-- Proposition 45 (measure-preserving form, `main.tex:1519-1525`). -/
theorem exists_rat_representsSelection [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht0 : 1
    / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω} (hrep : RepresentsSelection μ t σ) : ∃ q : ℚ, 1 / 2 ≤
    q ∧ q < 1 ∧ RepresentsSelection μ (q : ℝ) σ := by
  classical
  let k := t / (1 - t); have hk1 : 1 ≤ k := odds_ge_one ht0 ht1
  let S : Finset ℝ := insert (k + 1) ((Finset.univ.filter fun p : Ω × Set Ω ↦ p.1 ∉ p.2 ∧
    0 < eventProb μ p.2 ∧ k * eventProb μ p.2 < μ p.1).image fun p ↦ μ p.1 / eventProb μ p.2)
  have hkS : k < S.min' (Finset.insert_nonempty _ _) := (Finset.lt_min'_iff _ _).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy; · linarith
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (lt_div_iff₀ (Finset.mem_filter.mp hp).2.2.1).mpr (Finset.mem_filter.mp hp).2.2.2
  obtain ⟨r, hkr, hrU⟩ := exists_rat_btwn hkS
  obtain ⟨hq0_r, hq1_r, hq_odds⟩ := odds_inv_props (r := (r : ℝ)) (hk1.trans hkr.le)
  let q : ℚ := r / (r + 1); have hqr : (q : ℝ) = r / (r + 1) := (by dsimp [q]; push_cast; rfl)
  rw [← hqr] at hq0_r hq1_r hq_odds
  refine ⟨q, by exact_mod_cast (show ((1 / 2 : ℚ) : ℝ) ≤ q by push_cast; exact hq0_r),
    by exact_mod_cast hq1_r, (representsSelection_iff_odds hμ ht0 ht1 hq0_r hq1_r hrep).mpr
      fun ω X hωX ↦ ?_⟩
  rw [hq_odds, funext (representsSelection_iff.mp hrep),
    selStateDom_stableRevisionOp_iff_of_isProbDist hμ ht0 ht1, and_iff_right hωX]
  exact (eq_or_lt_of_le (eventProb_nonneg hμ.nonneg X)).elim (fun h0 ↦ by rw [← h0, mul_zero,
    mul_zero]) fun hXpos ↦ ⟨fun hlt_r ↦ lt_trans (mul_lt_mul_of_pos_right hkr hXpos) hlt_r,
      fun hlt_k ↦ (lt_div_iff₀ hXpos).mp (lt_of_lt_of_le hrU (Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(ω, X), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hωX, hXpos, hlt_k⟩, rfl⟩))))⟩
/-- Proposition 45 (`main.tex:1519`). -/
theorem exists_rat_isRepresentableSelection [Fintype Ω] {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ :
    Set Ω → Set Ω} (h : IsRepresentableSelection t σ) : ∃ q : ℚ, 1 / 2 ≤ q ∧ q < 1 ∧
      IsRepresentableSelection (q : ℝ) σ :=
  let ⟨μ, hμ, hr⟩ := h; let ⟨q, h0, h1, hq⟩ := exists_rat_representsSelection hμ ht0 ht1 hr
  ⟨q, h0, h1, μ, hμ, hq⟩
/-- Proposition 45 (regular form). -/
theorem exists_rat_isRegularRepresentableSelection [Fintype Ω] {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t <
    1) {σ : Set Ω → Set Ω} (h : IsRegularRepresentableSelection t σ) : ∃ q : ℚ, 1 / 2 ≤ q ∧ q < 1 ∧
      IsRegularRepresentableSelection (q : ℝ) σ :=
  let ⟨μ, hμ, hr⟩ := h
  let ⟨q, h0, h1, hq⟩ := exists_rat_representsSelection hμ.isProbDist ht0 ht1 hr
  ⟨q, h0, h1, μ, hμ, hq⟩
/-- Minimum probability mass $r_\omega = \min\{\mu(X) \mid X \succeq_\sigma \{\omega\}\}$. -/
noncomputable def minUndominatedMass [Fintype Ω] (μ : Ω → ℝ) (σ : Set Ω → Set Ω) (ω : Ω) : ℝ := by
  classical
  exact (Finset.univ.filter fun X ↦ SelDomWeak σ X {ω}).inf' (show (Finset.univ.filter fun X ↦
    SelDomWeak σ X {ω}).Nonempty from ⟨{ω}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      selDomWeak_singleton_iff.mpr fun hd ↦ (selStateDom_iff.mp hd).1 rfl⟩⟩) (eventProb μ)
/-- Maximum probability mass $\ell_\omega = \max\{\mu(X) \mid \omega \succ_\sigma X\}$. -/
noncomputable def maxDominatedMass [Fintype Ω] (μ : Ω → ℝ) (σ : Set Ω → Set Ω) (ω : Ω) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun X ↦ SelStateDom σ ω X).Nonempty then
    (Finset.univ.filter fun X ↦ SelStateDom σ ω X).sup' h (eventProb μ) else 0
/-- Lower odds bound $\alpha = \max_{\omega \in \Omega} (\mu(\omega) / r_\omega)$. -/
noncomputable def lowerThresholdOdds [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (σ : Set Ω → Set Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ω : Ω ↦ μ ω / minUndominatedMass μ σ ω
lemma lowerThresholdOdds_def [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (σ : Set Ω → Set Ω) :
    lowerThresholdOdds μ σ =
      Finset.univ.sup' Finset.univ_nonempty fun ω : Ω ↦ μ ω / minUndominatedMass μ σ ω := by rfl
/-- Upper odds bound $\beta = \min\{\mu(\omega) / \ell_\omega \mid \ell_\omega > 0\}$. -/
noncomputable def upperThresholdOdds [Fintype Ω] (μ : Ω → ℝ) (σ : Set Ω → Set Ω) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun ω ↦ 0 < maxDominatedMass μ σ ω).Nonempty then
    (Finset.univ.filter fun ω ↦ 0 < maxDominatedMass μ σ ω).inf' h
      (fun ω ↦ μ ω / maxDominatedMass μ σ ω) else 0
lemma upperThresholdOdds_def [Fintype Ω] (μ : Ω → ℝ) (σ : Set Ω → Set Ω)
    [DecidablePred fun ω : Ω ↦ 0 < maxDominatedMass μ σ ω] :
    upperThresholdOdds μ σ =
      if h : (Finset.univ.filter fun ω ↦ 0 < maxDominatedMass μ σ ω).Nonempty then
        (Finset.univ.filter fun ω ↦ 0 < maxDominatedMass μ σ ω).inf' h
          (fun ω ↦ μ ω / maxDominatedMass μ σ ω) else 0 := by
  unfold upperThresholdOdds
  have hfilt : @Finset.filter Ω (fun ω ↦ 0 < maxDominatedMass μ σ ω)
      (Classical.decPred _) Finset.univ =
      Finset.univ.filter fun ω ↦ 0 < maxDominatedMass μ σ ω := by
    ext ω; simp
  simp only [hfilt]
private lemma lt_le_minUndom [Fintype Ω] (μ : Ω → ℝ) (σ : Set Ω → Set Ω) (ω : Ω) {c : ℝ} :
    (c < minUndominatedMass μ σ ω ↔ ∀ X, SelDomWeak σ X {ω} → c < eventProb μ X) ∧
      (c ≤ minUndominatedMass μ σ ω ↔ ∀ X, SelDomWeak σ X {ω} → c ≤ eventProb μ X) := by
  unfold minUndominatedMass; simp only [Finset.lt_inf'_iff, Finset.le_inf'_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
private lemma minUndom_pos_le [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {σ : Set Ω → Set Ω}
    (h1 : SelS1 σ) (h2 : SelS2 σ) (ω : Ω) : 0 < minUndominatedMass μ σ ω ∧ minUndominatedMass μ σ ω
    ≤ μ ω := ⟨(lt_le_minUndom μ σ ω).1.mpr fun X hX ↦ (eventProb_pos_iff hμ X).mpr
  (Set.nonempty_iff_ne_empty.mpr fun he ↦ (selDomWeak_singleton_iff.mp hX) (he ▸ selStateDom_empty
    h1 h2 ω)), ((lt_le_minUndom μ σ ω).2.mp le_rfl {ω} (selDomWeak_singleton_iff.mpr fun hd ↦
      (selStateDom_iff.mp hd).1 rfl)).trans (eventProb_singleton μ ω).le⟩
lemma one_le_lowerThresholdOdds [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {σ :
    Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) : 1 ≤ lowerThresholdOdds μ σ := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›; obtain ⟨hr_pos, hr_le⟩ := minUndom_pos_le hμ h1 h2 ω₀
  exact ((one_le_div hr_pos).mpr hr_le).trans (Finset.le_sup' (fun ω : Ω ↦ μ ω / minUndominatedMass
    μ σ ω) (Finset.mem_univ ω₀))
private lemma rep_iff_lowerOdds_and_dom [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist
    μ) {t q : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) {σ : Set Ω → Set Ω}
    (hrep : RepresentsSelection μ t σ) : SelS1 σ ∧ SelS2 σ ∧ (RepresentsSelection μ q σ ↔
    lowerThresholdOdds μ σ ≤ q / (1 - q) ∧ ∀ (ω : Ω) (X : Set Ω), SelStateDom σ ω X → (q / (1 - q))
    * eventProb μ X < μ ω) := by
  have hσ := funext (representsSelection_iff.mp hrep); have h1 : SelS1 σ := hσ ▸
    (selS1_stableRevisionOp_iff_isRegularProbDist hμ.isProbDist ht0 ht1).mpr hμ
  have h2 : SelS2 σ := hσ ▸ selS2_stableRevisionOp hμ.isProbDist ht0 ht1; let k := q / (1 - q)
  have hk1 : 1 ≤ k := odds_ge_one hq0 hq1; have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  refine ⟨h1, h2, ?_⟩; rw [representsSelection_iff_odds hμ.isProbDist ht0 ht1 hq0 hq1 hrep]
  have hlo : lowerThresholdOdds μ σ ≤ k ↔
      ∀ (ω : Ω) (X : Set Ω), ω ∉ X → ¬ SelStateDom σ ω X → μ ω ≤ k * eventProb μ X := by
    unfold lowerThresholdOdds; rw [Finset.sup'_le_iff]
    refine ⟨fun hall ω X _ hnd ↦ ?_, fun hall ω _ ↦ ?_⟩
    · nlinarith [(div_le_iff₀ (minUndom_pos_le hμ h1 h2 ω).1).mp (hall ω (Finset.mem_univ ω)),
        (lt_le_minUndom μ σ ω).2.mp le_rfl X (selDomWeak_singleton_iff.mpr hnd)]
    · rw [div_le_iff₀ (minUndom_pos_le hμ h1 h2 ω).1, mul_comm k, ← div_le_iff₀ hk0,
        (lt_le_minUndom μ σ ω).2]; intro X hX; rw [div_le_iff₀ hk0, mul_comm]
      if hωX : ω ∈ X then
        nlinarith [single_le_eventProb hμ.nonneg hωX, eventProb_nonneg hμ.nonneg X, hk1]
      else exact hall ω X hωX (selDomWeak_singleton_iff.mp hX)
  rw [hlo]; exact ⟨fun h ↦ ⟨fun ω X hωX hn ↦ not_lt.mp (hn ∘ (h ω X hωX).mp), fun ω X hd ↦ (h ω X
    (selStateDom_iff.mp hd).1).mpr hd⟩, fun ⟨hle, hlt⟩ ω X hωX ↦ ⟨fun hq ↦ by_contra fun hn ↦
    not_lt_of_ge (hle ω X hωX hn) hq, hlt ω X⟩⟩
private lemma maxDom_lt_le [Fintype Ω] (μ : Ω → ℝ) {σ : Set Ω → Set Ω} (h1 : SelS1 σ) (h2 : SelS2 σ)
    (ω : Ω) {c : ℝ} : (maxDominatedMass μ σ ω < c ↔ ∀ X, SelStateDom σ ω X → eventProb μ X < c) ∧
    (maxDominatedMass μ σ ω ≤ c ↔ ∀ X, SelStateDom σ ω X → eventProb μ X ≤ c) := by
  classical
  have hD : (Finset.univ.filter fun X ↦ SelStateDom σ ω X).Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ ∅, selStateDom_empty h1 h2 ω⟩⟩
  unfold maxDominatedMass; simp [hD, Finset.sup'_lt_iff, Finset.sup'_le_iff]
private lemma lt_upperOdds_iff [Fintype Ω] {μ : Ω → ℝ} (hμ : IsRegularProbDist μ) {σ : Set Ω → Set
    Ω} (h1 : SelS1 σ) (h2 : SelS2 σ) (hdom : ∃ (ω : Ω) (X : Set Ω), X.Nonempty ∧ SelStateDom σ ω X)
    {k : ℝ} (hk0 : 0 < k) : k < upperThresholdOdds μ σ ↔ ∀ (ω : Ω) (X : Set Ω), SelStateDom σ ω X →
    k * eventProb μ X < μ ω := by
  classical
  obtain ⟨ω₀, X₀, hX₀, hd₀⟩ := hdom; have hP : (Finset.univ.filter fun ω ↦ 0 < maxDominatedMass μ σ
    ω).Nonempty := ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, ((eventProb_pos_iff hμ X₀).mpr
    hX₀).trans_le ((maxDom_lt_le μ h1 h2 ω₀).2.mp le_rfl X₀ hd₀)⟩⟩; unfold upperThresholdOdds
  simp only [hP, ↓reduceDIte, Finset.lt_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hall ω X hd ↦ X.eq_empty_or_nonempty.elim (fun h ↦ by simp [h, hμ.pos ω]) ?_,
    fun hall ω hp ↦ ?_⟩
  · intro hne; have hle := (maxDom_lt_le μ h1 h2 ω).2.mp le_rfl X hd
    have hp := ((eventProb_pos_iff hμ X).mpr hne).trans_le hle
    nlinarith [(lt_div_iff₀ hp).mp (hall ω hp)]
  · rw [lt_div_iff₀ hp, mul_comm, ← lt_div_iff₀ hk0, (maxDom_lt_le μ h1 h2 ω).1]
    exact fun X hd ↦ by rw [lt_div_iff₀ hk0, mul_comm]; exact hall ω X hd
private lemma le_odds_iff {a q : ℝ} (ha : 1 ≤ a) : (1 / 2 ≤ q ∧ q < 1 ∧ a ≤ q / (1 - q)) ↔ q ∈
    Set.Ico (a / (a + 1)) 1 := by
  have hap : 0 < a + 1 := by linarith
  refine ⟨fun ⟨_, hq1, hle⟩ ↦ ⟨?_, hq1⟩, fun ⟨hlo, hq1⟩ ↦ ⟨(odds_inv_props ha).1.trans hlo, hq1,
    ?_⟩⟩
  · rw [div_le_iff₀ hap]; rw [le_div_iff₀ (sub_pos.mpr hq1)] at hle; linarith
  · rw [le_div_iff₀ (sub_pos.mpr hq1)]; rw [div_le_iff₀ hap] at hlo; linarith
private lemma mem_Ico_odds_iff {a b q : ℝ} (ha : 1 ≤ a) (hab : a < b) : (1 / 2 ≤ q ∧ q < 1 ∧ q / (1
    - q) ∈ Set.Ico a b) ↔ q ∈ Set.Ico (a / (a + 1)) (b / (b + 1)) := by
  have hbp : 0 < b + 1 := by linarith
  have hlt {q : ℝ} (hq1 : q < 1) : q / (1 - q) < b ↔ q < b / (b + 1) := by
    rw [div_lt_iff₀ (sub_pos.mpr hq1), lt_div_iff₀ hbp]; constructor <;> intro h <;> linarith
  refine ⟨fun ⟨hq0, hq1, h1, h2⟩ ↦ ⟨((le_odds_iff ha).mp ⟨hq0, hq1, h1⟩).1, (hlt hq1).mp h2⟩, fun
    ⟨hlo, hhi⟩ ↦ ?_⟩; obtain ⟨hq0, hq1, h1⟩ := (le_odds_iff ha).mpr ⟨hlo, hhi.trans (odds_inv_props
    (ha.trans hab.le)).2.1⟩; exact ⟨hq0, hq1, h1, (hlt hq1).mpr hhi⟩
/-- Threshold interval characterization (nonempty dominated case, `main.tex:1528-1534`). -/
theorem representsSelection_threshold_set_eq_Ico [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ} (hμ :
    IsRegularProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω} (hrep :
    RepresentsSelection μ t σ) (hdom : ∃ (ω : Ω) (X : Set Ω), X.Nonempty ∧ SelStateDom σ ω X) :
    let α := lowerThresholdOdds μ σ; let β := upperThresholdOdds μ σ
    1 ≤ α ∧ α < β ∧ (∀ {q : ℝ}, 1 / 2 ≤ q → q < 1 → (RepresentsSelection μ q σ ↔ q / (1 - q) ∈
      Set.Ico α β)) ∧ {q : ℝ | 1 / 2 ≤ q ∧ q < 1 ∧ RepresentsSelection μ q σ} = Set.Ico (α / (α +
      1)) (β / (β + 1)) := by
  intro α β; obtain ⟨h1, h2, _⟩ := rep_iff_lowerOdds_and_dom hμ ht0 ht1 ht0 ht1 hrep
  have hα1 := one_le_lowerThresholdOdds hμ h1 h2; have hodds {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1)
    : RepresentsSelection μ q σ ↔ q / (1 - q) ∈ Set.Ico α β := ((rep_iff_lowerOdds_and_dom hμ ht0
    ht1 hq0 hq1 hrep).2.2).trans (and_congr_right fun _ ↦ (lt_upperOdds_iff hμ h1 h2 hdom
    (lt_of_lt_of_le zero_lt_one (odds_ge_one hq0 hq1))).symm)
  have ht_mem := (hodds ht0 ht1).mp hrep; have hαβ : α < β := lt_of_le_of_lt ht_mem.1 ht_mem.2
  exact ⟨hα1, hαβ, hodds, Set.ext fun q ↦ (and_congr_right fun hq0 ↦ and_congr_right fun hq1 ↦ hodds
    hq0 hq1).trans (mem_Ico_odds_iff hα1 hαβ)⟩
/-- Threshold interval characterization (empty-only dominated case). -/
theorem representsSelection_threshold_set_eq_Ico_one [Fintype Ω] [Nonempty Ω] {μ : Ω → ℝ} (hμ :
    IsRegularProbDist μ) {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) {σ : Set Ω → Set Ω} (hrep :
    RepresentsSelection μ t σ) (hndom : ¬ ∃ (ω : Ω) (X : Set Ω), X.Nonempty ∧ SelStateDom σ ω X) :
    let α := lowerThresholdOdds μ σ; 1 ≤ α ∧
      (∀ {q : ℝ}, 1 / 2 ≤ q → q < 1 → (RepresentsSelection μ q σ ↔ α ≤ q / (1 - q))) ∧
      {q : ℝ | 1 / 2 ≤ q ∧ q < 1 ∧ RepresentsSelection μ q σ} = Set.Ico (α / (α + 1)) 1 := by
  intro α; obtain ⟨h1, h2, _⟩ := rep_iff_lowerOdds_and_dom hμ ht0 ht1 ht0 ht1 hrep
  have hα1 := one_le_lowerThresholdOdds hμ h1 h2; have hodds {q : ℝ} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1)
    : RepresentsSelection μ q σ ↔ α ≤ q / (1 - q) :=
    ((rep_iff_lowerOdds_and_dom hμ ht0 ht1 hq0 hq1 hrep).2.2).trans (and_iff_left fun ω X hd ↦
      X.eq_empty_or_nonempty.elim (fun h0 ↦ by simp [h0, hμ.pos ω])
        fun hXne ↦ False.elim (hndom ⟨ω, X, hXne, hd⟩))
  exact ⟨hα1, hodds, Set.ext fun q ↦ (and_congr_right fun hq0 ↦ and_congr_right fun hq1 ↦ hodds hq0
    hq1).trans (le_odds_iff hα1)⟩
/-- Witness on `Fin 2` ($\mu = (2/3, 1/3)$, $t = 1/2$) for `main.tex:1528-1534`. -/
theorem counterexample_threshold_interval_odds_vs_prob : let μ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let σ := stableRevisionOp μ (1 / 2); IsRegularProbDist μ ∧ RepresentsSelection μ (1 / 2) σ ∧
      SelStateDom σ 0 {1} ∧ maxDominatedMass μ σ 1 = 0 ∧
      {q : ℝ | 1 / 2 ≤ q ∧ q < 1 ∧ RepresentsSelection μ q σ} ≠
        Set.Ico (lowerThresholdOdds μ σ) (upperThresholdOdds μ σ) := by
  intro μ σ; have hμ : IsRegularProbDist μ := by
    rw [isRegularProbDist_iff, isProbDist_iff, Fin.sum_univ_two]
    refine ⟨⟨fun i ↦ ?_, by norm_num [μ]⟩, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num [μ]
  have hrep : RepresentsSelection μ (1 / 2) σ := representsSelection_iff.mpr fun _ ↦ rfl
  obtain ⟨h1, h2, _⟩ := rep_iff_lowerOdds_and_dom hμ le_rfl (by norm_num) le_rfl (by norm_num) hrep
  have hd01 : SelStateDom σ 0 {1} := (selStateDom_stableRevisionOp_half_iff hμ.isProbDist 0 {1}).mpr
    ⟨by simp, by rw [eventProb_singleton]; norm_num [μ]⟩
  have hℓ1 : maxDominatedMass μ σ 1 = 0 := le_antisymm
    ((maxDom_lt_le μ h1 h2 1 (c := 0)).2.mpr fun X hd ↦ by
      obtain ⟨h1X, hlt⟩ := (selStateDom_stableRevisionOp_half_iff hμ.isProbDist 1 X).mp hd
      have hX0 : X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        fin_cases x <;> dsimp at hx <;> [linarith [single_le_eventProb hμ.nonneg hx,
          show μ 0 = 2 / 3 from rfl, show μ 1 = 1 / 3 from rfl]; exact h1X hx]
      rw [hX0, eventProb_empty])
    (eventProb_empty μ ▸ (maxDom_lt_le μ h1 h2 1).2.mp le_rfl ∅ (selStateDom_empty h1 h2 1))
  obtain ⟨_, hαβ, _, _⟩ := representsSelection_threshold_set_eq_Ico hμ le_rfl (by norm_num) hrep ⟨0,
    {1}, Set.singleton_nonempty 1, hd01⟩
  exact ⟨hμ, hrep, hd01, hℓ1, fun hset' ↦ by linarith [(hset' ▸ ⟨le_rfl, hαβ⟩ : lowerThresholdOdds
    μ σ ∈ {q : ℝ | 1 / 2 ≤ q ∧ q < 1 ∧ RepresentsSelection μ q σ}).2.1]⟩
end Papers.arxiv_2509_02495
