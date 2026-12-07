module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2503_21318.FundMatSeries

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Appendix A: Constructive Taylor Series for $\Phi(t)$ and $Q(t)$

Formalizes Appendix A of `arXiv:2503.21318v2`, establishing closed-form series and recursive block
expressions for all higher time derivatives $\frac{d^l}{dt^l}\Phi(t)$ and
$\frac{d^l}{dt^l}Q(t)$ of `TauCeti.dysonSeriesLeft J t` and `hillQ N ω Jc t`.

## Main declarations

* **Part 1 — Higher derivatives of $\Phi(t)$ (`\label{lem:app:Phi:Jn}`, `\label{eq:app:Phi:JPhi}`,
  `\label{eq:app:Phi:Jn:dot}`, `\label{eq:app:Phi:Jn:J}`)**:
  `jDerivMat`, `jDerivMat_def`, `jDerivMat_zero`, `jDerivMat_one`,
  `summable_norm_lpOp_jDerivMatTerm`, `summable_norm_jDerivMatTerm`,
  `hasDerivAt_jDerivMat_split`, `jDerivMat_mul_eq`, `hasDerivAt_jDerivMat`,
  `iteratedDeriv_dysonSeriesLeft`.
* **Part 2 — Higher derivatives of $Q(t)$ (`\label{lem:app:Q:An}`, `\label{eq:app:Q:Qdot}`,
  `\label{eq:app:Q:An:recursive}`, `\label{eq:app:Q:Ajk}`, `\label{eq:app:Q:Ajk:set}`)**:
  `eligiblePathSet`, `eligiblePathSet_def`, `mem_eligiblePathSet`, `finite_eligiblePathSet`,
  `iUnion_eligiblePathSet_eq_eligibleSet`, `mem_eligiblePathSet_one_iff`,
  `eligiblePathSet_one_erratum_counterexample`, `qDerivMat`, `qDerivMat_def`, `qDerivMat_zero`,
  `qDerivMat_succ`, `qDerivMat_one`, `qDerivMat_one_eq_ofBlocks`, `iteratedDeriv_hillQ`,
  `iteratedDeriv_hillQ_zero`, `colBlockEntry_qDerivMat_mul_hillStack`, `blockEntry_qDerivMat_eq`.

## Source correspondence

* `main.tex` (`arXiv:2503.21318v2`):
  `\label{lem:app:Phi:Jn}` (L1378--L1425), `\label{eq:app:Phi:JPhi}` (L1381),
  `\label{eq:app:Phi:Jn:dot}` (L1396--L1408), `\label{eq:app:Phi:Jn:J}` (L1410--L1422),
  `\label{lem:app:Q:An}` (L1435--L1448), `\label{eq:app:Q:Qdot}` (L1438),
  `\label{eq:app:Q:Ajk}` (L1442), `\label{eq:app:Q:Ajk:set}` (L1446),
  `\label{eq:app:Q:An:recursive}` (L1458), and block contraction at `t = 0` (L1465).

## Formalization notes

* **Lemma 11 proof**: prose states $\mathcal{A}_{jk}^{(1)}$ contains $p = k - j$, whereas the
  definition of $\mathcal{A}_{jk}^{(m)}$ requires $k = j - p_1$, so $p_1 = j - k$
  (`mem_eligiblePathSet_one_iff`; counterexample `eligiblePathSet_one_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open scoped Matrix Matrix.Norms.Operator Finset Topology ENNReal

/-! ### Shared multi-index and index-tuple helpers -/

section Helpers

private lemma partialSum_last {m : ℕ} (q : Fin (m + 1) → ℤ) :
    partialSum q (Fin.last m) = ∑ k : Fin (m + 1), q k := by
  rw [partialSum_eq_sum_Iic]; congr 1; ext k; simp [Fin.le_last]

private lemma partialSum_snoc_castSucc {m : ℕ} (q : Fin m → ℤ) (r : ℤ) (k : Fin m) :
    partialSum (Fin.snoc q r) k.castSucc = partialSum q k := by
  rw [partialSum_def, Fin.sum_univ_castSucc, partialSum_def]
  simp only [not_le_of_gt (Fin.castSucc_lt_last k), ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff]

private lemma sum_snoc {m : ℕ} (q : Fin m → ℤ) (r : ℤ) :
    ∑ k : Fin (m + 1), Fin.snoc q r k = (∑ k : Fin m, q k) + r := by
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp [Fin.snoc_castSucc]

private lemma sum_mul_natIndexFinset_eq_filter_pos (m L : ℕ) (q : Fin (m + 1) → ℤ) :
    ((∑ k : Fin (m + 1), q k : ℤ) : ℂ) *
        (∑ α ∈ natIndexFinset (m + 1) L, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k) =
      ∑ α ∈ (natIndexFinset (m + 1) (L + 1)).filter (fun α ↦ 0 < α (Fin.last m)),
        ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun α _ ↦ Function.update α (Fin.last m) (α (Fin.last m) + 1))
    (fun β _ ↦ Function.update β (Fin.last m) (β (Fin.last m) - 1)) ?_ ?_ ?_ ?_ ?_
  · intro α hα; refine Finset.mem_filter.2 ⟨mem_natIndexFinset.2 ?_, by simp⟩
    rw [Fin.sum_univ_castSucc, Function.update_self, Finset.sum_congr rfl fun k _ ↦
      Function.update_of_ne (Fin.castSucc_lt_last k).ne _ _, ← mem_natIndexFinset.1 hα,
      Fin.sum_univ_castSucc]; ring
  · intro β hβ; rcases Finset.mem_filter.1 hβ with ⟨hβL, _⟩; rw [mem_natIndexFinset] at hβL ⊢
    rw [Fin.sum_univ_castSucc, Function.update_self, Finset.sum_congr rfl fun k _ ↦
      Function.update_of_ne (Fin.castSucc_lt_last k).ne _ _]
    rw [Fin.sum_univ_castSucc] at hβL; omega
  · intro α _; ext k; by_cases hk : k = Fin.last m <;> simp [hk, Function.update_of_ne]
  · intro β hβ; have hβpos : 0 < β (Fin.last m) := (Finset.mem_filter.1 hβ).2
    ext k; by_cases hk : k = Fin.last m
    · subst hk; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hk]
  · intro α _; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Function.update_self,
      ← partialSum_last q]
    have hcast : ∏ k : Fin m, (partialSum q k.castSucc : ℂ) ^
          Function.update α (Fin.last m) (α (Fin.last m) + 1) k.castSucc =
        ∏ k : Fin m, (partialSum q k.castSucc : ℂ) ^ α k.castSucc :=
      Finset.prod_congr rfl fun k _ ↦ by rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne]
    rw [hcast, pow_succ']; ring

private lemma sum_natIndexFinset_snoc_eq_filter_zero (m L : ℕ) (q : Fin m → ℤ) (r : ℤ) :
    (∑ α ∈ natIndexFinset m L, ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) =
      ∑ α ∈ (natIndexFinset (m + 1) L).filter (fun α ↦ α (Fin.last m) = 0),
        ∏ k : Fin (m + 1), (partialSum (Fin.snoc q r) k : ℂ) ^ α k := by
  refine Finset.sum_bij' (fun α _ ↦ Fin.snoc α 0) (fun β _ k ↦ β k.castSucc) ?_ ?_ ?_ ?_ ?_
  · intro α hα; refine Finset.mem_filter.2 ⟨mem_natIndexFinset.2 ?_, by simp⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
    simpa [Fin.snoc_castSucc] using mem_natIndexFinset.1 hα
  · intro β hβ; rcases Finset.mem_filter.1 hβ with ⟨hβL, hβ0⟩; rw [mem_natIndexFinset] at hβL ⊢
    rw [Fin.sum_univ_castSucc, hβ0, add_zero] at hβL; exact hβL
  · intro α _; ext k; simp [Fin.snoc_castSucc]
  · intro β hβ; have hβ0 : β (Fin.last m) = 0 := (Finset.mem_filter.1 hβ).2
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [Fin.snoc_last, Fin.snoc_castSucc, hβ0]
  · intro α _; rw [Fin.prod_univ_castSucc, Fin.snoc_last, pow_zero, mul_one]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [Fin.snoc_castSucc, partialSum_snoc_castSucc]

private lemma filter_pos_zero (l : ℕ) :
    (natIndexFinset (l + 1) 0).filter
      (fun α ↦ 0 < l + 1 ∧ ∀ h : 0 < l + 1, 0 < α ⟨l, Nat.sub_lt h zero_lt_one⟩) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro α hα hcond
  have h0 := Finset.sum_eq_zero_iff.1 (mem_natIndexFinset.1 hα) ⟨l, Nat.lt_succ_self l⟩
    (Finset.mem_univ _)
  have hpos := hcond.2 (Nat.succ_pos l); omega

private lemma filter_zero_one {l : ℕ} (hl : 1 ≤ l) :
    (natIndexFinset 1 l).filter (fun α ↦ 0 < 1 → α 0 = 0) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro α hα h0
  have hsum := mem_natIndexFinset.1 hα; rw [Fin.sum_univ_one] at hsum
  have hzero := h0 Nat.zero_lt_one; omega

private lemma natIndexFinset_filter_not_eq {m r : ℕ} (hm : 1 ≤ m) :
    (natIndexFinset m r).filter
        (fun α ↦ ∀ h : 0 < m, α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩ = 0) =
      (natIndexFinset m r).filter
        (fun α ↦ ¬ (0 < m ∧ ∀ h : 0 < m, 0 < α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩)) := by
  have hm0 : 0 < m := hm
  refine Finset.filter_congr fun α _ ↦ ⟨fun h ⟨_, hp⟩ ↦ ?_, fun h _ ↦ ?_⟩
  · have h1 := h hm0; have h2 := hp hm0; omega
  · by_contra hne; exact h ⟨hm0, fun _ ↦ Nat.pos_of_ne_zero hne⟩

private lemma sum_Icc_insert_top_zero {β : Type*} [AddCommMonoid β] (f : ℕ → β) (l : ℕ)
    (hf : f (l + 1) = 0) : ∑ m ∈ Finset.Icc 1 l, f m = ∑ m ∈ Finset.Icc 1 (l + 1), f m := by
  rw [show Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) from by
    ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), hf, zero_add]

private lemma sum_Icc_insert_bot_zero {β : Type*} [AddCommMonoid β] (f : ℕ → β) (l : ℕ)
    (hf : f 1 = 0) : ∑ m ∈ Finset.Icc 2 (l + 1), f m = ∑ m ∈ Finset.Icc 1 (l + 1), f m := by
  rw [show Finset.Icc 1 (l + 1) = insert 1 (Finset.Icc 2 (l + 1)) from by
    ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), hf, zero_add]

private lemma sum_Icc_shift_succ {β : Type*} [AddCommMonoid β] (l : ℕ) (f : ℕ → β) :
    ∑ m ∈ Finset.Icc 1 l, f (m + 1) = ∑ m ∈ Finset.Icc 2 (l + 1), f m :=
  Finset.sum_bij' (fun m _ ↦ m + 1) (fun m _ ↦ m - 1)
    (fun _ hm ↦ Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hm; omega,
      by have := Finset.mem_Icc.1 hm; omega⟩)
    (fun _ hm ↦ Finset.mem_Icc.2 ⟨by have := Finset.mem_Icc.1 hm; omega,
      by have := Finset.mem_Icc.1 hm; omega⟩)
    (fun _ _ ↦ by omega) (fun _ hm ↦ by have := Finset.mem_Icc.1 hm; omega) (fun _ _ ↦ rfl)

end Helpers

/-! ### Part 1: Higher derivatives of $\Phi(t)$ -/

section PhiHigherDerivs

/-- The matrix factor $\mathbf{J}^{(l)}(t)$ appearing in $\frac{d^l}{dt^l}\Phi(t) =
\mathbf{J}^{(l)}(t) \Phi(t)$. -/
noncomputable def jDerivMat (l : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ m ∈ Finset.Icc 1 l, (Complex.I * (ω : ℂ)) ^ (l - m) •
    ∑' q : Fin m → ℤ,
      (∑ α ∈ natIndexFinset m (l - m), ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) •
        (Complex.exp (Complex.I * ((∑ k : Fin m, q k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) •
          fourierProd Jc q)

/-- Definitional unfolding of `jDerivMat`. -/
theorem jDerivMat_def (l : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    jDerivMat l ω Jc t =
      ∑ m ∈ Finset.Icc 1 l, (Complex.I * (ω : ℂ)) ^ (l - m) •
        ∑' q : Fin m → ℤ,
          (∑ α ∈ natIndexFinset m (l - m), ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) •
            (Complex.exp (Complex.I * ((∑ k : Fin m, q k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) •
              fourierProd Jc q) := rfl

/-- Evaluation of `jDerivMat` at `l = 0`. -/
@[simp, grind =]
theorem jDerivMat_zero {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    jDerivMat 0 ω Jc t = 0 := by simp [jDerivMat_def]

/-- Base identity $\mathbf{J}^{(1)}(t) = \mathbf{J}(t)$ from the Fourier series of `J`. -/
theorem jDerivMat_one {n : ℕ} {ω : ℝ} {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    (t : ℝ) : jDerivMat 1 ω Jc t = J t := by
  rw [jDerivMat_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_smul]
  have h1 : natIndexFinset 1 0 = {fun _ : Fin 1 ↦ 0} := by
    ext α; simp [mem_natIndexFinset, funext_iff, Fin.forall_fin_one]
  rw [show (fun q : Fin 1 → ℤ ↦
        (∑ α ∈ natIndexFinset 1 0, ∏ k : Fin 1, (partialSum q k : ℂ) ^ α k) •
          (Complex.exp (Complex.I * ((∑ k : Fin 1, q k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) •
            fourierProd Jc q)) =
      fun q : Fin 1 → ℤ ↦ Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc (q 0) from
    funext fun q ↦ by simp [h1]]
  exact ((Equiv.funUnique (Fin 1) ℤ).tsum_eq
    (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k)).trans
    (hJ t).tsum_eq

private lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma norm_exp_I_int_mul_ofReal (k : ℤ) (ω s : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ) =
      (((k : ℝ) * ω * s : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private def intIndexSigmaEquiv (m : ℕ) : (Fin m → ℤ) ≃ Σ M : ℕ, ↥(intIndexFinset m M) where
  toFun q := ⟨∑ k, (q k).natAbs, ⟨q, mem_intIndexFinset.2 rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨M, ⟨q, hq⟩⟩; have hsum : ∑ k, (q k).natAbs = M := mem_intIndexFinset.1 hq
    subst hsum; rfl

private lemma norm_lpOp_fourierProd_decay_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {a b : ℝ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (q : Fin m → ℤ) : ‖lpOp p (fourierProd Jc q)‖ ≤
      a ^ m * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
  refine (norm_lpOp_fourierProd_le p Jc q).trans
    ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hdecay (q k))).trans_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, show ∑ k : Fin m, -b * |(q k : ℝ)| = ((∑ k : Fin m, (q k).natAbs : ℕ) : ℝ) *
      (-b) by rw [← Finset.mul_sum, Nat.cast_sum,
        Finset.sum_congr rfl fun k _ ↦ (natAbs_cast_real (q k)).symm, mul_comm], Real.exp_nat_mul]

private noncomputable def jDerivMajorant (m r d : ℕ) (a b : ℝ) (q : Fin m → ℤ) : ℝ :=
  (#(natIndexFinset m r) : ℝ) * a ^ m * ((∑ k : Fin m, (q k).natAbs : ℕ) : ℝ) ^ (d + r) *
    (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs)

private lemma summable_jDerivMajorant {m : ℕ} (hm : 1 ≤ m) (r d : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) : Summable (jDerivMajorant m r d a b) := by
  let g : (Σ M : ℕ, ↥(intIndexFinset m M)) → ℝ := fun x ↦ jDerivMajorant m r d a b x.2.1
  suffices h : Summable g from (intIndexSigmaEquiv m).summable_iff.2 h
  have hx : |Real.exp (-b)| < 1 :=
    abs_lt.2 ⟨by linarith [Real.exp_pos (-b)], Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb)⟩
  have hfib : Summable fun M : ℕ ↦ ((#(natIndexFinset m r) : ℝ) * a ^ m * (2 : ℝ) ^ m) *
      (((M + (m - 1)).choose (m - 1) : ℝ) * (M : ℝ) ^ (d + r) * (Real.exp (-b)) ^ M) := by
    simpa only [Real.rpow_natCast] using
      (summable_choose_mul_rpow_mul_pow (m - 1) (Nat.cast_nonneg (d + r)) hx).mul_left _
  refine (summable_sigma_of_nonneg fun _ ↦ by dsimp [g, jDerivMajorant]; positivity).2
    ⟨fun _ ↦ Summable.of_finite, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [g, jDerivMajorant]; positivity) (fun M ↦ ?_) hfib⟩
  rw [tsum_fintype]
  have hc : ∀ q : ↥(intIndexFinset m M), g ⟨M, q⟩ = (#(natIndexFinset m r) : ℝ) * a ^ m *
      (M : ℝ) ^ (d + r) * (Real.exp (-b)) ^ M :=
    fun q ↦ by dsimp [g, jDerivMajorant]; rw [mem_intIndexFinset.1 q.2]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard1 := card_intIndexFinset_le m M
  rw [← card_natIndexFinset_eq_multichoose, card_natIndexFinset_eq_choose hm M] at hcard1
  have hcard : (#(intIndexFinset m M) : ℝ) ≤ (2 : ℝ) ^ m * ((M + (m - 1)).choose (m - 1) : ℝ) := by
    rw [show M + m - 1 = M + (m - 1) by omega] at hcard1; exact_mod_cast hcard1
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

private noncomputable def jLevelTerm {n m : ℕ} (S : Finset (Fin m → ℕ)) (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (q : Fin m → ℤ) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (∑ α ∈ S, ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) •
    (Complex.exp (Complex.I * ((∑ k : Fin m, q k : ℤ) : ℂ) * (ω : ℂ) * (s : ℂ)) •
      fourierProd Jc q)

private lemma norm_lpOp_jLevelTerm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m r : ℕ} {S : Finset (Fin m → ℕ)} (hS : S ⊆ natIndexFinset m r)
    (d : ℕ) (s : ℝ) (q : Fin m → ℤ) :
    ‖lpOp p ((((∑ k : Fin m, q k : ℤ) : ℂ) ^ d) • jLevelTerm S ω Jc q s)‖ ≤
      jDerivMajorant m r d a b q := by
  let L1 : ℝ := ((∑ k : Fin m, (q k).natAbs : ℕ) : ℝ)
  have hL1 : ∑ j : Fin m, |(q j : ℝ)| = L1 := by
    dsimp [L1]; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (natAbs_cast_real (q k)).symm
  have hsum_le : |((∑ k : Fin m, q k : ℤ) : ℝ)| ≤ L1 := by
    rw [Int.cast_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq hL1
  have hS_le : ‖∑ α ∈ S, ∏ k : Fin m, (partialSum q k : ℂ) ^ α k‖ ≤
      (#(natIndexFinset m r) : ℝ) * L1 ^ r := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (g := fun _ ↦ L1 ^ r)
      fun α hα ↦ ?_) ?_)
    · rw [norm_prod]
      calc ∏ k : Fin m, ‖(partialSum q k : ℂ) ^ α k‖
          = ∏ k : Fin m, |(partialSum q k : ℝ)| ^ α k :=
            Finset.prod_congr rfl fun k _ ↦ by rw [norm_pow, Complex.norm_intCast]
        _ ≤ ∏ k : Fin m, L1 ^ α k := by gcongr with k; exact (abs_partialSum_le q k).trans_eq hL1
        _ = L1 ^ ∑ k : Fin m, α k := Finset.prod_pow_eq_pow_sum _ _ _
        _ = L1 ^ r := by rw [mem_natIndexFinset.1 (hS hα)]
    · rw [Finset.sum_const, nsmul_eq_mul]; gcongr
  dsimp [jLevelTerm]
  rw [lpOp_smul, lpOp_smul, lpOp_smul, norm_smul, norm_smul, norm_smul,
    norm_exp_I_int_mul_ofReal, one_mul, norm_pow, Complex.norm_intCast, ← mul_assoc]
  have h1 : |((∑ k : Fin m, q k : ℤ) : ℝ)| ^ d *
      ‖∑ α ∈ S, ∏ k : Fin m, (partialSum q k : ℂ) ^ α k‖ ≤ (#(natIndexFinset m r) : ℝ) *
      L1 ^ (d + r) :=
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsum_le d) hS_le (norm_nonneg _)
      (by positivity)).trans_eq (by rw [pow_add]; ring)
  exact (mul_le_mul h1 (norm_lpOp_fourierProd_decay_le p hdecay q) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [jDerivMajorant]; ring)

private lemma summable_norm_lpOp_jLevelTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (S : Finset (Fin m → ℕ)) (hS : S ⊆ natIndexFinset m r)
    (t : ℝ) : Summable fun q : Fin m → ℤ ↦ ‖lpOp p (jLevelTerm S ω Jc q t)‖ := by
  have ha0 : 0 ≤ a := by simpa using (norm_nonneg (lpOp p (Jc 0))).trans (hdecay 0)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun q ↦ by simpa only [pow_zero, one_smul] using norm_lpOp_jLevelTerm_le p hdecay hS 0 t q)
    (summable_jDerivMajorant hm r 0 ha0 hb)

private lemma summable_jDeriv_subset (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (S : Finset (Fin m → ℕ)) (hS : S ⊆ natIndexFinset m r)
    (t : ℝ) : Summable fun q : Fin m → ℤ ↦ jLevelTerm S ω Jc q t :=
  ((summable_norm_iff_summable_norm_lpOp p).2
    (summable_norm_lpOp_jLevelTerm p hb hdecay hm S hS t)).of_norm

/-- Level-`m` absolute summability in `lpOp p` norm of the series inside `jDerivMat`. -/
theorem summable_norm_lpOp_jDerivMatTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (t : ℝ) :
    Summable fun q : Fin m → ℤ ↦ ‖lpOp p
      ((∑ α ∈ natIndexFinset m r, ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) •
        (Complex.exp (Complex.I * ((∑ k : Fin m, q k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) •
          fourierProd Jc q))‖ :=
  summable_norm_lpOp_jLevelTerm p hb hdecay hm _ (Finset.Subset.refl _) t

/-- Level-`m` absolute summability in `Matrix.Norms.Operator` norm of the series inside
`jDerivMat`. -/
theorem summable_norm_jDerivMatTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (t : ℝ) :
    Summable fun q : Fin m → ℤ ↦
      ‖(∑ α ∈ natIndexFinset m r, ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) •
        (Complex.exp (Complex.I * ((∑ k : Fin m, q k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) •
          fourierProd Jc q)‖ :=
  (summable_norm_iff_summable_norm_lpOp p).2
    (summable_norm_lpOp_jDerivMatTerm p hb hdecay hm r t)

private lemma hasDerivAt_jDerivMat_level (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (m r : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑' q, jLevelTerm (natIndexFinset (m + 1) r) ω Jc q s)
      ((Complex.I * (ω : ℂ)) • ∑' q, jLevelTerm
        ((natIndexFinset (m + 1) (r + 1)).filter fun α ↦ 0 < α (Fin.last m)) ω Jc q t) t := by
  have hm : 1 ≤ m + 1 := Nat.succ_pos m
  have ha0 : 0 ≤ a := by simpa using (norm_nonneg (lpOp p (Jc 0))).trans (hdecay 0)
  let g' : (Fin (m + 1) → ℤ) → ℝ → Matrix (Fin n) (Fin n) ℂ := fun q s ↦ (Complex.I * (ω : ℂ)) •
    ((((∑ k : Fin (m + 1), q k : ℤ) : ℂ) ^ 1) • jLevelTerm (natIndexFinset (m + 1) r) ω Jc q s)
  have hpt (q : Fin (m + 1) → ℤ) (s : ℝ) :
      HasDerivAt (jLevelTerm (natIndexFinset (m + 1) r) ω Jc q) (g' q s) s := by
    let c : ℂ := Complex.I * ((∑ k : Fin (m + 1), q k : ℤ) : ℂ) * (ω : ℂ)
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (s : ℂ)) * c) s := by
      simpa only [Function.comp_def] using
        (Complex.hasDerivAt_exp _).comp s (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul c)
    let L : ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ := LinearMap.mkContinuous
      { toFun := fun z ↦ z • fourierProd Jc q, map_add' := fun z₁ z₂ ↦ add_smul z₁ z₂ _
        map_smul' := fun r z ↦ by
          change ((r : ℂ) * z) • fourierProd Jc q = (r : ℂ) • (z • fourierProd Jc q)
          rw [smul_smul] }
      ‖fourierProd Jc q‖ fun z ↦ le_of_eq ((norm_smul z _).trans (mul_comm _ _))
    refine ((L.hasFDerivAt.comp_hasDerivAt s hexp).const_smul
      (∑ α ∈ natIndexFinset (m + 1) r, ∏ k : Fin (m + 1), (partialSum q k : ℂ) ^ α k)).congr_deriv
      ?_
    dsimp only [L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, g', jLevelTerm, c]
    simp only [pow_one, smul_smul]; congr 1; ring
  have hbound (q : Fin (m + 1) → ℤ) (s : ℝ) (_ : s ∈ (Set.univ : Set ℝ)) :
      ‖lpOp p (g' q s)‖ ≤ |ω| * jDerivMajorant (m + 1) r 1 a b q := by
    dsimp [g']; rw [lpOp_smul, norm_smul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_lpOp_jLevelTerm_le p hdecay (Finset.Subset.refl _) 1 s q) (abs_nonneg ω)
  have htsum_lp := hasDerivAt_tsum_of_isPreconnected
    ((summable_jDerivMajorant hm r 1 ha0 hb).mul_left |ω|) isOpen_univ isPreconnected_univ
    (fun q s _ ↦ (hasDerivAt_lpOp_iff p).2 (hpt q s)) hbound (Set.mem_univ 0)
    ((summable_iff_summable_lpOp p).1
      (summable_jDeriv_subset p hb hdecay hm _ (Finset.Subset.refl _) 0)) (Set.mem_univ t)
  have htsum : HasDerivAt (fun s : ℝ ↦ ∑' q, jLevelTerm (natIndexFinset (m + 1) r) ω Jc q s)
      (∑' q, g' q t) t := by rw [← hasDerivAt_lpOp_iff p]; simpa only [lpOp_tsum]
  refine htsum.congr_deriv ?_
  have hsum_g' : Summable fun q : Fin (m + 1) → ℤ ↦
      ((((∑ k : Fin (m + 1), q k : ℤ) : ℂ) ^ 1) •
        jLevelTerm (natIndexFinset (m + 1) r) ω Jc q t) :=
    ((summable_norm_iff_summable_norm_lpOp p).2 (Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun q ↦ norm_lpOp_jLevelTerm_le p hdecay (Finset.Subset.refl _)
        1 t q) (summable_jDerivMajorant hm r 1 ha0 hb))).of_norm
  rw [show (fun q ↦ g' q t) = fun q ↦ (Complex.I * (ω : ℂ)) • _ from rfl,
    hsum_g'.tsum_const_smul (Complex.I * (ω : ℂ))]
  exact congrArg ((Complex.I * (ω : ℂ)) • ·) (tsum_congr fun q ↦ by
    dsimp [jLevelTerm]; rw [pow_one, smul_smul, sum_mul_natIndexFinset_eq_filter_pos])

/-- Explicit derivative series of $\mathbf{J}^{(l)}(t)$. -/
theorem hasDerivAt_jDerivMat_split (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (l : ℕ) (t : ℝ) :
    HasDerivAt (jDerivMat l ω Jc)
      (∑ m ∈ Finset.Icc 1 l, (Complex.I * (ω : ℂ)) ^ (l + 1 - m) •
        ∑' q : Fin m → ℤ,
          (∑ α ∈ (natIndexFinset m (l + 1 - m)).filter
            (fun α ↦ 0 < m ∧ ∀ h : 0 < m, 0 < α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩),
              ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) •
            (Complex.exp (Complex.I * ((∑ k : Fin m, q k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) •
              fourierProd Jc q)) t := by
  rw [show jDerivMat l ω Jc = fun s : ℝ ↦ ∑ m ∈ Finset.Icc 1 l, (Complex.I * (ω : ℂ)) ^ (l - m) •
      ∑' q : Fin m → ℤ, jLevelTerm (natIndexFinset m (l - m)) ω Jc q s from
    funext fun s ↦ jDerivMat_def l ω Jc s]
  refine HasDerivAt.fun_sum fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1; have hml : m ≤ l := (Finset.mem_Icc.1 hm).2
  obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm1); subst hm_eq
  refine ((hasDerivAt_jDerivMat_level p hb hdecay m' (l - (m' + 1)) t).const_smul
    ((Complex.I * (ω : ℂ)) ^ (l - (m' + 1)))).congr_deriv ?_
  rw [smul_smul, ← pow_succ, show l - (m' + 1) + 1 = l + 1 - (m' + 1) by omega]
  exact congrArg (_ • ·) (tsum_congr fun q ↦ congrArg (· • _)
    (Finset.sum_congr (Finset.filter_congr fun α _ ↦ by simp [Fin.last]) fun _ _ ↦ rfl))

/-- Explicit series expansion of $\mathbf{J}^{(l)}(t)\mathbf{J}(t)$. -/
theorem jDerivMat_mul_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    (l : ℕ) (t : ℝ) :
    jDerivMat l ω Jc t * J t =
      ∑ m ∈ Finset.Icc 2 (l + 1), (Complex.I * (ω : ℂ)) ^ (l + 1 - m) •
        ∑' q : Fin m → ℤ,
          (∑ α ∈ (natIndexFinset m (l + 1 - m)).filter
            (fun α ↦ ∀ h : 0 < m, α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩ = 0),
              ∏ k : Fin m, (partialSum q k : ℂ) ^ α k) •
            (Complex.exp (Complex.I * ((∑ k : Fin m, q k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) •
              fourierProd Jc q) := by
  rw [jDerivMat_def, Finset.sum_mul, ← sum_Icc_shift_succ l]
  have hJ_norm : Summable fun r : ℤ ↦
      ‖Complex.exp (Complex.I * (r : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc r‖ :=
    (summable_norm_of_decay p hb hdecay).congr fun r ↦ by
      rw [norm_smul, norm_exp_I_int_mul_ofReal, one_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  rw [smul_mul_assoc, show l + 1 - (m + 1) = l - m by omega, ← (hJ t).tsum_eq]
  refine congrArg (_ • ·) ?_
  have hmul := tsum_mul_tsum_of_summable_norm
    (summable_norm_jDerivMatTerm p (ω := ω) hb hdecay hm1 (l - m) t) hJ_norm
  let e : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) :=
    { toFun := fun x ↦ Fin.snoc x.1 x.2, invFun := fun q ↦ (Fin.init q, q (Fin.last m))
      left_inv := fun ⟨q, r⟩ ↦ by simp, right_inv := fun q ↦ Fin.snoc_init_self q }
  refine hmul.trans ((e.symm.tsum_eq _).symm.trans (tsum_congr fun q ↦ ?_))
  dsimp [e]; have hsnoc : Fin.snoc (Fin.init q) (q (Fin.last m)) = q := Fin.snoc_init_self q
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← fourierProd_snoc, hsnoc,
    sum_natIndexFinset_snoc_eq_filter_zero m (l - m) (Fin.init q) (q (Fin.last m)), hsnoc]
  refine congrArg₂ (· • ·)
    (Finset.sum_congr (Finset.filter_congr fun α _ ↦ by simp [Fin.last]) fun _ _ ↦ rfl) ?_
  have hq_sum : ∑ k : Fin (m + 1), q k = (∑ k : Fin m, Fin.init q k) + q (Fin.last m) := by
    rw [← sum_snoc (Fin.init q) (q (Fin.last m)), hsnoc]
  rw [smul_smul, ← Complex.exp_add, hq_sum]; congr 2; push_cast; ring

/-- Recursive differential identity
$\frac{d}{dt}\mathbf{J}^{(l)}(t) = \mathbf{J}^{(l+1)}(t) - \mathbf{J}^{(l)}(t)\mathbf{J}(t)$
for `1 ≤ l`. -/
theorem hasDerivAt_jDerivMat (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    {l : ℕ} (hl : 1 ≤ l) (t : ℝ) :
    HasDerivAt (jDerivMat l ω Jc) (jDerivMat (l + 1) ω Jc t - jDerivMat l ω Jc t * J t) t := by
  refine (hasDerivAt_jDerivMat_split p hb hdecay l t).congr_deriv ?_
  symm; rw [sub_eq_iff_eq_add, jDerivMat_mul_eq p hb hdecay hJ l t, jDerivMat_def]
  let S1 (m : ℕ) := (natIndexFinset m (l + 1 - m)).filter
    fun α ↦ 0 < m ∧ ∀ h : 0 < m, 0 < α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩
  let S2 (m : ℕ) := (natIndexFinset m (l + 1 - m)).filter
    fun α ↦ ∀ h : 0 < m, α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩ = 0
  let f1 (m : ℕ) := (Complex.I * (ω : ℂ)) ^ (l + 1 - m) • ∑' q, jLevelTerm (S1 m) ω Jc q t
  let f2 (m : ℕ) := (Complex.I * (ω : ℂ)) ^ (l + 1 - m) • ∑' q, jLevelTerm (S2 m) ω Jc q t
  change _ = (∑ m ∈ Finset.Icc 1 l, f1 m) + (∑ m ∈ Finset.Icc 2 (l + 1), f2 m)
  rw [sum_Icc_insert_top_zero f1 l
      (by dsimp [f1, S1, jLevelTerm]; rw [Nat.sub_self, filter_pos_zero]; simp),
    sum_Icc_insert_bot_zero f2 l (by dsimp [f2, S2, jLevelTerm]; rw [filter_zero_one hl]; simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  dsimp [f1, f2]; rw [← smul_add]; congr 1
  have hs1 := summable_jDeriv_subset p (ω := ω) hb hdecay hm1 (S1 m) (Finset.filter_subset _ _) t
  have hs2 := summable_jDeriv_subset p (ω := ω) hb hdecay hm1 (S2 m) (Finset.filter_subset _ _) t
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun q ↦ by
    dsimp [jLevelTerm, S1, S2]
    rw [← add_smul, natIndexFinset_filter_not_eq hm1, Finset.sum_filter_add_sum_filter_not]

/-- **Higher derivatives of the fundamental solution matrix**: for all `1 ≤ l` and `t : ℝ`,
$\frac{d^l}{dt^l}\Phi(t) = \mathbf{J}^{(l)}(t) \Phi(t)$. -/
theorem iteratedDeriv_dysonSeriesLeft (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    {l : ℕ} (hl : 1 ≤ l) (t : ℝ) :
    iteratedDeriv l (TauCeti.dysonSeriesLeft J) t =
      jDerivMat l ω Jc t * TauCeti.dysonSeriesLeft J t := by
  have hJ_cont : Continuous J := hasSum_fourierSeries_continuous p hb hdecay hJ
  induction l, hl using Nat.le_induction generalizing t with
  | base => rw [iteratedDeriv_one, (fundMat_hasDerivAt hJ_cont t).deriv, jDerivMat_one hJ t]
  | succ l hl ih =>
    have hfun : iteratedDeriv l (TauCeti.dysonSeriesLeft J) =
        fun s ↦ jDerivMat l ω Jc s * TauCeti.dysonSeriesLeft J s := funext ih
    have hd : HasDerivAt (fun s ↦ jDerivMat l ω Jc s * TauCeti.dysonSeriesLeft J s)
        (jDerivMat (l + 1) ω Jc t * TauCeti.dysonSeriesLeft J t) t := by
      refine ((hasDerivAt_jDerivMat p hb hdecay hJ hl t).mul
        (fundMat_hasDerivAt hJ_cont t)).congr_deriv ?_
      rw [sub_mul, mul_assoc, sub_add_cancel]
    rw [iteratedDeriv_succ, hfun, hd.deriv]

end PhiHigherDerivs

/-! ### Part 2: Higher derivatives of $Q(t)$ -/

section QHigherDerivs

/-- The block-restricted eligible index path set $\mathcal{A}_{jk}^{(m)}$: tuples `q : Fin m → ℤ`
in `eligibleSet N (j : ℝ) m` whose total sum is `j - k`. -/
def eligiblePathSet (N : ℕ) (j k : ℤ) (m : ℕ) : Set (Fin m → ℤ) :=
  { q | ∑ i : Fin m, q i = j - k ∧ q ∈ eligibleSet N (j : ℝ) m }

/-- Definitional unfolding of `eligiblePathSet`. -/
theorem eligiblePathSet_def (N : ℕ) (j k : ℤ) (m : ℕ) :
    eligiblePathSet N j k m = { q | ∑ i : Fin m, q i = j - k ∧ q ∈ eligibleSet N (j : ℝ) m } :=
  rfl

/-- Membership characterization for `eligiblePathSet`. -/
@[simp, grind =]
theorem mem_eligiblePathSet {N : ℕ} {j k : ℤ} {m : ℕ} {q : Fin m → ℤ} :
    q ∈ eligiblePathSet N j k m ↔
      ∑ i : Fin m, q i = j - k ∧ q ∈ eligibleSet N (j : ℝ) m := Iff.rfl

/-- Finiteness of `eligiblePathSet`. -/
theorem finite_eligiblePathSet (N : ℕ) (j k : ℤ) (m : ℕ) : (eligiblePathSet N j k m).Finite :=
  (finite_eligibleSet N (j : ℝ) m).subset fun _ h ↦ h.2

private lemma sub_mem_blockIdx_of_abs_le {N : ℕ} {a b : ℤ}
    (h : |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ)) : a - b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  have hle : -((N : ℤ) : ℝ) ≤ ((a - b : ℤ) : ℝ) ∧ ((a - b : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
    simpa only [Int.cast_sub, Int.cast_natCast] using abs_le.1 h
  have hlo : ((-(N : ℤ) : ℤ) : ℝ) ≤ ((a - b : ℤ) : ℝ) := by simpa only [Int.cast_neg] using hle.1
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast hlo, by exact_mod_cast hle.2⟩

/-- For `1 ≤ m` and `j : BlockIdx N`, the union of $\mathcal{A}_{jk}^{(m)}$ over `k : BlockIdx N`
equals `eligibleSet N (j.1 : ℝ) m`. -/
theorem iUnion_eligiblePathSet_eq_eligibleSet {N m : ℕ} (hm : 1 ≤ m) (j : BlockIdx N) :
    (⋃ k : BlockIdx N, eligiblePathSet N j.1 k.1 m) = eligibleSet N (j.1 : ℝ) m := by
  ext q; simp only [Set.mem_iUnion, mem_eligiblePathSet]
  refine ⟨fun ⟨_, _, hq⟩ ↦ hq, fun hq ↦ ?_⟩
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hlast : partialSum q last = ∑ i : Fin m, q i := by
    rw [partialSum_eq_sum_Iic]; congr 1; ext i; simp [Finset.mem_Iic, Fin.le_def, last]; omega
  have hmem := mem_eligibleSet.1 hq last; rw [hlast] at hmem
  exact ⟨⟨j.1 - ∑ i : Fin m, q i, sub_mem_blockIdx_of_abs_le hmem⟩, by ring, hq⟩

/-- Characterization of $\mathcal{A}_{jk}^{(1)}$: for `j, k : BlockIdx N`,
`q ∈ eligiblePathSet N j.1 k.1 1 ↔ q 0 = j.1 - k.1`. -/
theorem mem_eligiblePathSet_one_iff {N : ℕ} (j k : BlockIdx N) (q : Fin 1 → ℤ) :
    q ∈ eligiblePathSet N j.1 k.1 1 ↔ q 0 = j.1 - k.1 := by
  rw [mem_eligiblePathSet, Fin.sum_univ_one]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_eligibleSet.2 fun w ↦ ?_⟩⟩
  rw [Fin.eq_zero w, partialSum_zero, h]; have hk := Finset.mem_Icc.1 k.2
  rw [show (j.1 : ℝ) - ((j.1 - k.1 : ℤ) : ℝ) = (k.1 : ℝ) by push_cast; ring]
  exact abs_le.2 ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩

/-- Counterexample showing that `q 0 = k - j` does not lie in `eligiblePathSet N j k 1` at
`N = 1`, `j = 1`, `k = 0`. -/
theorem eligiblePathSet_one_erratum_counterexample :
    (fun _ : Fin 1 ↦ (0 : ℤ) - (1 : ℤ)) ∉ eligiblePathSet 1 1 0 1 := by
  intro h; have hsum := h.1; simp at hsum

/-- Recursive matrix factor $\mathbf{A}^{(l)}$ in $\frac{d^l}{dt^l} Q(t) =
e^{i\omega D t} \mathbf{A}^{(l)} e^{H t} W$. -/
noncomputable def qDerivMat : ℕ → (N n : ℕ) → ℝ → (ℤ → Matrix (Fin n) (Fin n) ℂ) →
    Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ
  | 0, _, _, _, _ => 1
  | l + 1, N, n, ω, Jc =>
    let A := qDerivMat l N n ω Jc
    (Complex.I * (ω : ℂ)) • (hillDiag N n * A - A * hillDiag N n) +
      A * (hillMatrix N ω Jc + (Complex.I * (ω : ℂ)) • hillDiag N n)

/-- Definitional unfolding of `qDerivMat`. -/
theorem qDerivMat_def :
    qDerivMat = fun l N n ω Jc ↦ match l with
      | 0 => 1
      | l' + 1 =>
        let A := qDerivMat l' N n ω Jc
        (Complex.I * (ω : ℂ)) • (hillDiag N n * A - A * hillDiag N n) +
          A * (hillMatrix N ω Jc + (Complex.I * (ω : ℂ)) • hillDiag N n) := by
  funext l N n ω Jc; cases l <;> rfl

/-- Base case $\mathbf{A}^{(0)} = I$. -/
@[simp, grind =]
theorem qDerivMat_zero (N n : ℕ) (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    qDerivMat 0 N n ω Jc = 1 := rfl

/-- Recursive step for `qDerivMat`. -/
theorem qDerivMat_succ (l N n : ℕ) (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    qDerivMat (l + 1) N n ω Jc =
      (Complex.I * (ω : ℂ)) • (hillDiag N n * qDerivMat l N n ω Jc -
          qDerivMat l N n ω Jc * hillDiag N n) +
        qDerivMat l N n ω Jc * (hillMatrix N ω Jc + (Complex.I * (ω : ℂ)) • hillDiag N n) := rfl

/-- First-order identity $\mathbf{A}^{(1)} = H + i\omega D$. -/
theorem qDerivMat_one (N n : ℕ) (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    qDerivMat 1 N n ω Jc = hillMatrix N ω Jc + (Complex.I * (ω : ℂ)) • hillDiag N n := by
  simp [qDerivMat_succ]

/-- Block-Toeplitz form $\mathbf{A}^{(1)}_{jk} = \mathbf{J}_{j-k}$. -/
theorem qDerivMat_one_eq_ofBlocks (N n : ℕ) (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    qDerivMat 1 N n ω Jc = ofBlocks fun j k ↦ Jc (j.1 - k.1) := by
  rw [qDerivMat_one, hillMatrix_def, sub_add_cancel]

/-- **Higher derivatives of `hillQ`**: for all `l : ℕ` and `t : ℝ`,
$\frac{d^l}{dt^l} Q(t) = e^{i\omega D t} \mathbf{A}^{(l)} e^{H t} W$. -/
theorem iteratedDeriv_hillQ (N n : ℕ) (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (l : ℕ) (t : ℝ) :
    iteratedDeriv l (hillQ N ω Jc) t =
      NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) *
        qDerivMat l N n ω Jc * NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) *
        hillStack N n := by
  induction l generalizing t with
  | zero => rw [iteratedDeriv_zero, hillQ_def, qDerivMat_zero, Matrix.mul_one]
  | succ l ih =>
    have hfun : iteratedDeriv l (hillQ N ω Jc) = fun s : ℝ ↦
        NormedSpace.exp ((Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n) *
          qDerivMat l N n ω Jc * NormedSpace.exp ((s : ℝ) • hillMatrix N ω Jc) *
          hillStack N n := funext ih
    let X := (Complex.I * (ω : ℂ)) • hillDiag N n
    let A := qDerivMat l N n ω Jc; let H := hillMatrix N ω Jc
    have hX_smul (s : ℝ) : s • X = (Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n := by
      dsimp [X]; rw [← Complex.coe_smul, smul_smul]; congr 1; ring
    let Rmul : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ →L[ℝ]
        Matrix (BlockIdx N × Fin n) (Fin n) ℂ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M * hillStack N n, map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ _
          map_smul' := fun r M ↦ Matrix.smul_mul r M _ }
        ‖hillStack N n‖ fun M ↦ (Matrix.linfty_opNorm_mul M _).trans_eq (mul_comm _ _)
    have hrec : X * A + A * H = qDerivMat (l + 1) N n ω Jc := by
      rw [qDerivMat_succ]; dsimp [X, A, H]
      rw [smul_sub, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]; abel
    have hLHS : (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n) *
          A * NormedSpace.exp (s • H) * hillStack N n) =
        fun s : ℝ ↦ Rmul ((NormedSpace.exp (s • X) * A) * NormedSpace.exp (s • H)) := by
      funext s; simp only [hX_smul s]; rfl
    have hd : HasDerivAt (fun s : ℝ ↦ Rmul (NormedSpace.exp (s • X) * A * NormedSpace.exp (s • H)))
        (Rmul ((NormedSpace.exp (t • X) * X * A) * NormedSpace.exp (t • H) +
          (NormedSpace.exp (t • X) * A) * (H * NormedSpace.exp (t • H)))) t :=
      Rmul.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).mul_const A).mul
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) H t))
    rw [iteratedDeriv_succ, hfun, hLHS, hd.deriv]
    change ((NormedSpace.exp (t • X) * X * A) * NormedSpace.exp (t • H) +
        (NormedSpace.exp (t • X) * A) * (H * NormedSpace.exp (t • H))) * hillStack N n = _
    rw [hX_smul t]; simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, ← hrec]; rfl

/-- Evaluation at `t = 0`: $\frac{d^l}{dt^l} Q(0) = \mathbf{A}^{(l)} W$. -/
theorem iteratedDeriv_hillQ_zero (N n l : ℕ) (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    iteratedDeriv l (hillQ N ω Jc) 0 = qDerivMat l N n ω Jc * hillStack N n := by
  rw [iteratedDeriv_hillQ, Complex.ofReal_zero, mul_zero, zero_smul, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]

/-- Block sum expression for the `j`-th block of $\mathbf{A}^{(l)} W$. -/
theorem colBlockEntry_qDerivMat_mul_hillStack {N n : ℕ} (l : ℕ) (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (j : BlockIdx N) :
    colBlockEntry (qDerivMat l N n ω Jc * hillStack N n) j =
      ∑ k : BlockIdx N, blockEntry (qDerivMat l N n ω Jc) j k := by
  rw [colBlockEntry_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [colBlockEntry_hillStack, Matrix.mul_one]

private lemma partialSum_init_eq_castSucc {m : ℕ} (q : Fin (m + 1) → ℤ) (i : Fin m) :
    partialSum (Fin.init q) i = partialSum q i.castSucc := by
  have hsnoc := partialSum_snoc_castSucc (Fin.init q) (q (Fin.last m)) i
  rw [Fin.snoc_init_self] at hsnoc; exact hsnoc.symm

private lemma sum_init_eq_partialSum {m : ℕ} (hm : 1 ≤ m) (q : Fin (m + 1) → ℤ) :
    ∑ i : Fin m, Fin.init q i =
      partialSum q ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm zero_lt_one)⟩ := by
  rw [partialSum_def, Fin.sum_univ_castSucc]
  simp only [show ¬ Fin.last m ≤ ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm zero_lt_one)⟩ from by
    simp [Fin.le_def]; omega, ↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [show i.castSucc ≤ ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm zero_lt_one)⟩ from by
      simp [Fin.le_def]; omega]; rfl

/-- **Explicit block entry formula for `qDerivMat`**: for `1 ≤ l` and `j, k : BlockIdx N`,
$\mathbf{A}^{(l)}_{jk} = \sum_{m=1}^l (i\omega)^{l-m} \sum_{\mathbf{p} \in \mathcal{A}_{jk}^{(m)}}
\sum_{|\alpha| = l-m} [p_1, \dots, p_1 + \dots + p_m]^\alpha \mathcal{J}_{\mathbf{p}}$. -/
theorem blockEntry_qDerivMat_eq {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {l : ℕ} (hl : 1 ≤ l) (j k : BlockIdx N) :
    blockEntry (qDerivMat l N n ω Jc) j k =
      ∑ m ∈ Finset.Icc 1 l, (Complex.I * (ω : ℂ)) ^ (l - m) •
        ∑ q ∈ (finite_eligiblePathSet N j.1 k.1 m).toFinset,
          (∑ α ∈ natIndexFinset m (l - m), ∏ i : Fin m, (partialSum q i : ℂ) ^ α i) •
            fourierProd Jc q := by
  classical
  induction l, hl using Nat.le_induction generalizing j k with
  | base =>
    rw [qDerivMat_one_eq_ofBlocks, blockEntry_ofBlocks, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, pow_zero, one_smul]
    have hset : (finite_eligiblePathSet N j.1 k.1 1).toFinset = {fun _ : Fin 1 ↦ j.1 - k.1} := by
      ext q; simp only [Set.Finite.mem_toFinset, mem_eligiblePathSet_one_iff j k,
        Finset.mem_singleton, funext_iff, Fin.forall_fin_one]
    have hnat : natIndexFinset 1 0 = {fun _ : Fin 1 ↦ 0} := by
      ext α; simp [mem_natIndexFinset, funext_iff, Fin.forall_fin_one]
    rw [hset, Finset.sum_singleton, hnat, Finset.sum_singleton]; simp
  | succ l hl ih =>
    have hblock : blockEntry (qDerivMat (l + 1) N n ω Jc) j k =
        ((Complex.I * (ω : ℂ)) * ((j.1 - k.1 : ℤ) : ℂ)) •
            blockEntry (qDerivMat l N n ω Jc) j k +
          ∑ r : BlockIdx N, blockEntry (qDerivMat l N n ω Jc) j r * Jc (r.1 - k.1) := by
      rw [qDerivMat_succ, blockEntry_add, blockEntry_smul, blockEntry_sub, hillDiag_def,
        blockEntry_blockDiag_mul, blockEntry_mul_blockDiag, blockEntry_mul]
      have h1 : (Complex.I * (ω : ℂ)) • (((j.1 : ℤ) : ℂ) • blockEntry (qDerivMat l N n ω Jc) j k -
            ((k.1 : ℤ) : ℂ) • blockEntry (qDerivMat l N n ω Jc) j k) =
          ((Complex.I * (ω : ℂ)) * ((j.1 - k.1 : ℤ) : ℂ)) •
            blockEntry (qDerivMat l N n ω Jc) j k := by rw [← sub_smul, smul_smul, Int.cast_sub]
      have h2 (r : BlockIdx N) : blockEntry (hillMatrix N ω Jc + (Complex.I * (ω : ℂ)) •
            blockDiag fun i : BlockIdx N ↦ ((i.1 : ℤ) : ℂ)) r k = Jc (r.1 - k.1) := by
        rw [← hillDiag_def, hillMatrix_def, sub_add_cancel, blockEntry_ofBlocks]
      rw [h1]; simp_rw [h2]
    let S1 (m : ℕ) := (natIndexFinset m (l + 1 - m)).filter
      fun α ↦ 0 < m ∧ ∀ h : 0 < m, 0 < α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩
    let S2 (m : ℕ) := (natIndexFinset m (l + 1 - m)).filter
      fun α ↦ ∀ h : 0 < m, α ⟨m - 1, Nat.sub_lt h zero_lt_one⟩ = 0
    let f1 (m : ℕ) := (Complex.I * (ω : ℂ)) ^ (l + 1 - m) •
      ∑ q ∈ (finite_eligiblePathSet N j.1 k.1 m).toFinset,
        (∑ α ∈ S1 m, ∏ i : Fin m, (partialSum q i : ℂ) ^ α i) • fourierProd Jc q
    let f2 (m : ℕ) := (Complex.I * (ω : ℂ)) ^ (l + 1 - m) •
      ∑ q ∈ (finite_eligiblePathSet N j.1 k.1 m).toFinset,
        (∑ α ∈ S2 m, ∏ i : Fin m, (partialSum q i : ℂ) ^ α i) • fourierProd Jc q
    have hterm1 : ((Complex.I * (ω : ℂ)) * ((j.1 - k.1 : ℤ) : ℂ)) •
        blockEntry (qDerivMat l N n ω Jc) j k = ∑ m ∈ Finset.Icc 1 l, f1 m := by
      rw [ih j k, Finset.smul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1; have hml : m ≤ l := (Finset.mem_Icc.1 hm).2
      obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hm1)
      subst hm_eq; rw [smul_smul, mul_assoc, mul_comm ((j.1 - k.1 : ℤ) : ℂ), ← mul_assoc,
        ← smul_smul, ← pow_succ', show l - (m' + 1) + 1 = l + 1 - (m' + 1) by omega,
        Finset.smul_sum]
      refine congrArg (_ • ·) (Finset.sum_congr rfl fun q hq ↦ ?_)
      have hq_sum : ∑ i : Fin (m' + 1), q i = j.1 - k.1 := ((Set.Finite.mem_toFinset _).1 hq).1
      rw [smul_smul, ← hq_sum, sum_mul_natIndexFinset_eq_filter_pos,
        show l - (m' + 1) + 1 = l + 1 - (m' + 1) by omega]
      dsimp only [S1]
      exact congrArg (· • _) (Finset.sum_congr (Finset.filter_congr fun α _ ↦ by simp [Fin.last])
        fun _ _ ↦ rfl)
    have hterm2 : ∑ r : BlockIdx N, blockEntry (qDerivMat l N n ω Jc) j r * Jc (r.1 - k.1) =
        ∑ m ∈ Finset.Icc 2 (l + 1), f2 m := by
      simp_rw [ih j _, Finset.sum_mul, smul_mul_assoc]; rw [Finset.sum_comm, ← sum_Icc_shift_succ l]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      dsimp [f2]; rw [← Finset.smul_sum, show l + 1 - (m + 1) = l - m by omega]
      refine congrArg (_ • ·) ?_; simp_rw [Finset.sum_mul, smul_mul_assoc]
      refine (Finset.sum_sigma' (Finset.univ : Finset (BlockIdx N))
        (fun r ↦ (finite_eligiblePathSet N j.1 r.1 m).toFinset)
        (fun r q ↦ (∑ α ∈ natIndexFinset m (l - m), ∏ i : Fin m, (partialSum q i : ℂ) ^ α i) •
          (fourierProd Jc q * Jc (r.1 - k.1)))).trans ?_
      refine Finset.sum_bij' (fun x _ ↦ Fin.snoc x.2 (x.1.1 - k.1))
        (fun q hq ↦
          let r_mem : j.1 - ∑ i : Fin m, Fin.init q i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
            have hmem := mem_eligibleSet.1 ((Set.Finite.mem_toFinset _).1 hq).2
              ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm1 zero_lt_one)⟩
            rw [← sum_init_eq_partialSum hm1 q] at hmem; exact sub_mem_blockIdx_of_abs_le hmem
          ⟨⟨j.1 - ∑ i : Fin m, Fin.init q i, r_mem⟩, Fin.init q⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨r, q'⟩ hx
        rcases (Set.Finite.mem_toFinset _).1 (Finset.mem_sigma.1 hx).2 with ⟨hq'_sum, hq'_elig⟩
        refine (Set.Finite.mem_toFinset _).2 ⟨by rw [sum_snoc, hq'_sum]; ring,
          mem_eligibleSet.2 fun w ↦ Fin.lastCases ?_ (fun i ↦ ?_) w⟩
        · rw [partialSum_last, sum_snoc, hq'_sum]; have hk := Finset.mem_Icc.1 k.2
          rw [show (j.1 : ℝ) - ((j.1 - r.1 + (r.1 - k.1) : ℤ) : ℝ) = (k.1 : ℝ) by push_cast; ring]
          exact abs_le.2 ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
        · rw [partialSum_snoc_castSucc]; exact mem_eligibleSet.1 hq'_elig i
      · intro q hq; have hq_elig := ((Set.Finite.mem_toFinset _).1 hq).2
        refine Finset.mem_sigma.2 ⟨Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 ⟨by ring,
          mem_eligibleSet.2 fun i ↦ ?_⟩⟩
        rw [partialSum_init_eq_castSucc]; exact mem_eligibleSet.1 hq_elig i.castSucc
      · rintro ⟨r, q'⟩ hx
        have hq'_sum := ((Set.Finite.mem_toFinset _).1 (Finset.mem_sigma.1 hx).2).1
        have hinit : Fin.init (Fin.snoc q' (r.1 - k.1) : Fin (m + 1) → ℤ) = q' := by simp
        exact Sigma.ext (Subtype.ext (by dsimp; rw [hinit, hq'_sum]; ring)) (heq_of_eq hinit)
      · intro q hq
        have hq_sum : ∑ i : Fin (m + 1), q i = j.1 - k.1 := ((Set.Finite.mem_toFinset _).1 hq).1
        have hlast_eq : (j.1 - ∑ i : Fin m, Fin.init q i) - k.1 = q (Fin.last m) := by
          have hs := Fin.sum_univ_castSucc q
          have hinit_sum : ∑ i : Fin m, q i.castSucc = ∑ i : Fin m, Fin.init q i := rfl; linarith
        dsimp; rw [hlast_eq, Fin.snoc_init_self]
      · rintro ⟨r, q'⟩ _; dsimp
        rw [fourierProd_snoc, sum_natIndexFinset_snoc_eq_filter_zero m (l - m) q' (r.1 - k.1)]
        dsimp only [S2]; rw [show l + 1 - (m + 1) = l - m by omega]
        exact congrArg (· • _) (Finset.sum_congr (Finset.filter_congr fun α _ ↦ by simp [Fin.last])
          fun _ _ ↦ rfl)
    rw [hblock, hterm1, hterm2,
      sum_Icc_insert_top_zero f1 l (by dsimp [f1, S1]; rw [Nat.sub_self, filter_pos_zero l]; simp),
      sum_Icc_insert_bot_zero f2 l (by dsimp [f2, S2]; rw [filter_zero_one hl]; simp),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    dsimp [f1, f2]; rw [← smul_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [S1, S2]; rw [← add_smul, natIndexFinset_filter_not_eq hm1,
      Finset.sum_filter_add_sum_filter_not]

end QHigherDerivs

end Papers.arxiv_2503_21318
