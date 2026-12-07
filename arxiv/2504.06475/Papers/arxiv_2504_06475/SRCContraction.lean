module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06475.SRC
public import Papers.arxiv_2504_06475.TailIsometries

/-!
# Tensor-Network Contraction Identities for Algorithm 1 (`arXiv:2504.06475v2`)

Establishes the deterministic tensor-network contraction identities linking Algorithm 1
(`SRC.lean`) and MPS tail isometries (`TailIsometries.lean`) to the matrix unfoldings of `H |ψ⟩`
(Appendix B of `arXiv:2504.06475v2`):

1. **MPO–MPS unfolding factorization**: `mpoMpsPrefix`, `mpoMpsSuffix`, and
   `suffixPrefixUnfolding_mpoApplyMPS_eq`.
2. **Algorithm 1 contraction identities**: `khatriRaoPrefix`, `srcPrefixSketch_eq_khatriRao`,
   `srcUnfoldingOfEnv_eq_of_suffixEnv_eq`, `srcSuffixEnv_step_eq_tail_mul`,
   `srcSuffixEnv_eq_tail_mul`, `srcUnfoldingSketch_eq`, `firstCore_contraction_eq_tailProj`, and
   `srcCompress_eval_eq_tailProj`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped BigOperators ComplexOrder Matrix
open Matrix TensorTrain

section ContractionIdentities

private lemma sum_headTailEquiv {n k d : ℕ} (hk : k < n) {R : Type*} [AddCommMonoid R]
    (f : (Fin (n - k) → Fin d) → R) :
    (∑ row : Fin (n - k) → Fin d, f row) =
      ∑ s : Fin d, ∑ row' : Fin (n - (k + 1)) → Fin d,
        f ((headTailEquiv hk (Fin d)).symm (s, row')) :=
  (Fintype.sum_equiv (headTailEquiv hk (Fin d)).symm _ f fun _ ↦ rfl).symm.trans
    (Fintype.sum_prod_type _)

private lemma sum_appendLastEquiv {k d : ℕ} {R : Type*} [AddCommMonoid R]
    (f : (Fin (k + 1) → Fin d) → R) :
    (∑ col : Fin (k + 1) → Fin d, f col) =
      ∑ col' : Fin k → Fin d, ∑ s : Fin d, f (appendLast col' s) :=
  (Fintype.sum_equiv (appendLastEquiv k (Fin d))
    (fun p ↦ f (appendLast p.1 p.2)) f fun _ ↦ by simp).symm.trans
    (Fintype.sum_prod_type fun p ↦ f (appendLast p.1 p.2))

private lemma sum_splitIndex {n k d : ℕ} (hk : k ≤ n) {R : Type*} [AddCommMonoid R]
    (f : (Fin n → Fin d) → R) :
    (∑ t : Fin n → Fin d, f t) =
      ∑ p : Fin k → Fin d, ∑ q : Fin (n - k) → Fin d, f ((splitIndex n k hk).symm (p, q)) :=
  (Fintype.sum_equiv (splitIndex n k hk).symm _ f fun _ ↦ rfl).symm.trans
    (Fintype.sum_prod_type _)

private lemma sum_finProdFinEquiv {a b : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin (a * b) → R) :
    (∑ i : Fin (a * b), f i) = ∑ s : Fin a, ∑ β : Fin b, f (finProdFinEquiv (s, β)) :=
  (Fintype.sum_equiv finProdFinEquiv _ f fun _ ↦ rfl).symm.trans (Fintype.sum_prod_type _)

/-- Prefix contraction matrix `(D_k × χ_k) × d^k` of the MPO–MPS product `H |ψ⟩` at cut `k ≤ n`. -/
def mpoMpsPrefix {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin (D ⟨k, Nat.lt_succ_of_le hk⟩) × Fin (χ ⟨k, Nat.lt_succ_of_le hk⟩))
      (Fin k → Fin d) ℂ :=
  Matrix.of fun (b, c) col ↦
    ∑ tpre : Fin k → Fin d,
      H.prefixMat k hk (padPrefix hk d hd col) (padPrefix hk d hd tpre) ⟨0, NeZero.pos (D 0)⟩ b *
        ψ.prefixMat k hk (padPrefix hk d hd tpre) ⟨0, NeZero.pos (χ 0)⟩ c

/-- Suffix contraction matrix `d^{n - k} × (D_k × χ_k)` of `H |ψ⟩` at cut `k ≤ n`. -/
def mpoMpsSuffix {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D (Fin.last n))] [NeZero (χ (Fin.last n))] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin (n - k) → Fin d)
      (Fin (D ⟨k, Nat.lt_succ_of_le hk⟩) × Fin (χ ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ :=
  Matrix.of fun row (b, c) ↦
    ∑ tsuf : Fin (n - k) → Fin d,
      H.suffixMat k hk (padSuffix hk d hd row) (padSuffix hk d hd tsuf)
        b ⟨0, NeZero.pos (D (Fin.last n))⟩ *
      ψ.suffixMat k hk (padSuffix hk d hd tsuf) c ⟨0, NeZero.pos (χ (Fin.last n))⟩

/-- Entrywise evaluation of `mpoMpsPrefix`. -/
@[simp]
theorem mpoMpsPrefix_apply {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) (k : ℕ) (hk : k ≤ n)
    (b : Fin (D ⟨k, Nat.lt_succ_of_le hk⟩)) (c : Fin (χ ⟨k, Nat.lt_succ_of_le hk⟩))
    (col : Fin k → Fin d) :
    mpoMpsPrefix H ψ hd k hk (b, c) col =
      ∑ tpre : Fin k → Fin d,
        H.prefixMat k hk (padPrefix hk d hd col) (padPrefix hk d hd tpre)
          ⟨0, NeZero.pos (D 0)⟩ b *
        ψ.prefixMat k hk (padPrefix hk d hd tpre) ⟨0, NeZero.pos (χ 0)⟩ c := by rfl

/-- Entrywise evaluation of `mpoMpsSuffix`. -/
@[simp]
theorem mpoMpsSuffix_apply {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D (Fin.last n))] [NeZero (χ (Fin.last n))] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) (k : ℕ) (hk : k ≤ n) (row : Fin (n - k) → Fin d)
    (b : Fin (D ⟨k, Nat.lt_succ_of_le hk⟩)) (c : Fin (χ ⟨k, Nat.lt_succ_of_le hk⟩)) :
    mpoMpsSuffix H ψ hd k hk row (b, c) =
      ∑ tsuf : Fin (n - k) → Fin d,
        H.suffixMat k hk (padSuffix hk d hd row) (padSuffix hk d hd tsuf)
          b ⟨0, NeZero.pos (D (Fin.last n))⟩ *
        ψ.suffixMat k hk (padSuffix hk d hd tsuf) c ⟨0, NeZero.pos (χ (Fin.last n))⟩ := by rfl

private lemma mpoMpsPrefix_zero {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) (col : Fin 0 → Fin d)
    (b : Fin (D ⟨0, Nat.zero_lt_succ n⟩)) (c : Fin (χ ⟨0, Nat.zero_lt_succ n⟩)) :
    mpoMpsPrefix H ψ hd 0 (Nat.zero_le n) (b, c) col =
      if b.1 = 0 ∧ c.1 = 0 then 1 else 0 := by
  simp only [mpoMpsPrefix, Matrix.of_apply]
  have hsub : Subsingleton (Fin 0 → Fin d) := ⟨fun x y ↦ funext fun i ↦ Fin.elim0 i⟩
  rw [Finset.sum_eq_single col (fun q _ hq ↦ absurd (Subsingleton.elim q col) hq)
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  rw [TTOperator.prefixMat_zero, TTDecomposition.prefixMat_zero, Matrix.one_apply, Matrix.one_apply]
  have hb : (⟨0, NeZero.pos (D 0)⟩ : Fin (D ⟨0, Nat.zero_lt_succ n⟩)) = b ↔ b.1 = 0 :=
    ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
  have hc : (⟨0, NeZero.pos (χ 0)⟩ : Fin (χ ⟨0, Nat.zero_lt_succ n⟩)) = c ↔ c.1 = 0 :=
    ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
  rw [if_congr hb rfl rfl, if_congr hc rfl rfl]
  by_cases h1 : b.1 = 0 <;> by_cases h2 : c.1 = 0 <;> simp [h1, h2]

/-- Exact rank-revealing matrix factorization of `suffixPrefixUnfolding k hk (mpoApplyMPS H ψ)`
as `mpoMpsSuffix H ψ hd k hk * mpoMpsPrefix H ψ hd k hk`. -/
theorem suffixPrefixUnfolding_mpoApplyMPS_eq {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    suffixPrefixUnfolding k hk (mpoApplyMPS H ψ) =
      mpoMpsSuffix H ψ hd k hk * mpoMpsPrefix H ψ hd k hk := by
  ext row col
  rw [suffixPrefixUnfolding_apply, mpoApplyMPS_apply, sum_splitIndex hk,
    Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mpoMpsSuffix, mpoMpsPrefix, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    arg 2; ext b; rw [Finset.sum_comm]
    arg 2; ext tsuf; rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext tsuf; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tpre _ ↦ ?_
  refine Finset.sum_congr rfl fun tsuf _ ↦ ?_
  let s' := (splitIndex n k hk).symm (col, row)
  let t' := (splitIndex n k hk).symm (tpre, tsuf)
  have hHpre : H.prefixMat k hk (padPrefix hk d hd col) (padPrefix hk d hd tpre) =
      H.prefixMat k hk s' t' :=
    mpoPrefixMat_eq_of_eq_lt H k hk (fun q hq ↦ by simp [s', hq]) (fun q hq ↦ by simp [t', hq])
  have hHsuf : H.suffixMat k hk (padSuffix hk d hd row) (padSuffix hk d hd tsuf) =
      H.suffixMat k hk s' t' :=
    mpoSuffixMat_eq_of_eq_ge H k hk
      (fun q hq ↦ by simp [s', hq, show ¬ q.1 < k by omega])
      (fun q hq ↦ by simp [t', hq, show ¬ q.1 < k by omega])
  have hψpre : ψ.prefixMat k hk (padPrefix hk d hd tpre) = ψ.prefixMat k hk t' :=
    ψ.prefixMat_eq_of_eq_lt k hk fun q hq ↦ by simp [t', hq]
  have hψsuf : ψ.suffixMat k hk (padSuffix hk d hd tsuf) = ψ.suffixMat k hk t' :=
    ψ.suffixMat_eq_of_eq_ge k hk fun q hq ↦ by
      have hnot : ¬ q.1 < k := by omega
      simp [t', hq, hnot]
  rw [hHpre, hHsuf, hψpre, hψsuf,
    H.eval_eq_prefixMat_mul_suffixMat k hk s' t', ψ.eval_eq_prefixMat_mul_suffixMat k hk t',
    Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma mpoMpsPrefix_succ_appendLast {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) (j : Fin n) (col : Fin j.1 → Fin d) (s : Fin d)
    (f₀ : Fin (D j.succ)) (h₀ : Fin (χ j.succ)) :
    mpoMpsPrefix H ψ hd (j.1 + 1) j.2 (f₀, h₀) (appendLast col s) =
      ∑ d₀ : Fin (D j.castSucc), ∑ e₀ : Fin (χ j.castSucc), ∑ t : Fin d,
        mpoMpsPrefix H ψ hd j.1 j.2.le (d₀, e₀) col *
          H.cores j d₀ s t f₀ * ψ.cores j e₀ t h₀ := by
  simp only [mpoMpsPrefix, Matrix.of_apply]
  rw [sum_appendLastEquiv]
  have hinner : ∀ (tpre₀ : Fin j.1 → Fin d) (t : Fin d),
      H.prefixMat (j.1 + 1) j.2 (padPrefix j.2 d hd (appendLast col s))
          (padPrefix j.2 d hd (appendLast tpre₀ t)) ⟨0, NeZero.pos (D 0)⟩ f₀ *
        ψ.prefixMat (j.1 + 1) j.2 (padPrefix j.2 d hd (appendLast tpre₀ t))
          ⟨0, NeZero.pos (χ 0)⟩ h₀ =
        ∑ d₀ : Fin (D j.castSucc), ∑ e₀ : Fin (χ j.castSucc),
          H.prefixMat j.1 j.2.le (padPrefix j.2.le d hd col) (padPrefix j.2.le d hd tpre₀)
            ⟨0, NeZero.pos (D 0)⟩ d₀ *
          ψ.prefixMat j.1 j.2.le (padPrefix j.2.le d hd tpre₀) ⟨0, NeZero.pos (χ 0)⟩ e₀ *
          H.cores j d₀ s t f₀ * ψ.cores j e₀ t h₀ := fun tpre₀ t ↦ by
    have hHp : H.prefixMat (j.1 + 1) j.2
        (padPrefix j.2 d hd (appendLast col s)) (padPrefix j.2 d hd (appendLast tpre₀ t)) =
        H.prefixMat j.1 j.2.le (padPrefix j.2.le d hd col) (padPrefix j.2.le d hd tpre₀) *
          H.slice j s t := by
      rw [TTOperator.prefixMat_succ]
      congr 1
      · exact mpoPrefixMat_eq_of_eq_lt H j.1 j.2.le
          (fun _ hq ↦ padPrefix_appendLast_apply_lt j.2 hd col s hq)
          (fun _ hq ↦ padPrefix_appendLast_apply_lt j.2 hd tpre₀ t hq)
      · congr 1
        · exact padPrefix_appendLast_at j.2 hd col s
        · exact padPrefix_appendLast_at j.2 hd tpre₀ t
    have hψp : ψ.prefixMat (j.1 + 1) j.2 (padPrefix j.2 d hd (appendLast tpre₀ t)) =
        ψ.prefixMat j.1 j.2.le (padPrefix j.2.le d hd tpre₀) * ψ.slice j t := by
      rw [ψ.prefixMat_succ]
      congr 1
      · exact ψ.prefixMat_eq_of_eq_lt j.1 j.2.le
          fun _ hq ↦ padPrefix_appendLast_apply_lt j.2 hd tpre₀ t hq
      · congr 1; exact padPrefix_appendLast_at j.2 hd tpre₀ t
    rw [hHp, hψp, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    simp only [TTOperator.slice_apply, ψ.slice_apply]; ring
  rw [Finset.sum_congr rfl fun tpre₀ _ ↦ Finset.sum_congr rfl fun t _ ↦ hinner tpre₀ t]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext e₀; arg 2; ext t
    rw [Finset.sum_mul, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext tpre₀; rw [Finset.sum_comm]
    arg 2; ext d₀; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  rw [Finset.sum_comm]

private lemma mpoMpsSuffix_step {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D (Fin.last n))] [NeZero (χ (Fin.last n))] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) {k : ℕ} (hk : k < n) (s : Fin d) (row' : Fin (n - (k + 1)) → Fin d)
    (b : Fin (D ⟨k, Nat.lt_succ_of_le hk.le⟩)) (a : Fin (χ ⟨k, Nat.lt_succ_of_le hk.le⟩)) :
    mpoMpsSuffix H ψ hd k hk.le ((headTailEquiv hk (Fin d)).symm (s, row')) (b, a) =
      ∑ f : Fin (D ⟨k + 1, Nat.succ_lt_succ hk⟩), ∑ h : Fin (χ ⟨k + 1, Nat.succ_lt_succ hk⟩),
        ∑ t : Fin d, H.cores ⟨k, hk⟩ b s t f * ψ.cores ⟨k, hk⟩ a t h *
          mpoMpsSuffix H ψ hd (k + 1) hk row' (f, h) := by
  simp only [mpoMpsSuffix, Matrix.of_apply]
  rw [sum_headTailEquiv hk]
  have hterm : ∀ (t : Fin d) (tsuf' : Fin (n - (k + 1)) → Fin d),
      H.suffixMat k hk.le (padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (s, row')))
          (padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (t, tsuf')))
          b ⟨0, NeZero.pos (D (Fin.last n))⟩ *
        ψ.suffixMat k hk.le (padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (t, tsuf')))
          a ⟨0, NeZero.pos (χ (Fin.last n))⟩ =
        ∑ f : Fin (D ⟨k + 1, Nat.succ_lt_succ hk⟩), ∑ h : Fin (χ ⟨k + 1, Nat.succ_lt_succ hk⟩),
          H.cores ⟨k, hk⟩ b s t f * ψ.cores ⟨k, hk⟩ a t h *
            (H.suffixMat (k + 1) hk (padSuffix hk d hd row') (padSuffix hk d hd tsuf')
              f ⟨0, NeZero.pos (D (Fin.last n))⟩ *
            ψ.suffixMat (k + 1) hk (padSuffix hk d hd tsuf') h ⟨0, NeZero.pos (χ (Fin.last n))⟩) :=
    fun t tsuf' ↦ by
      have hHs : H.suffixMat k hk.le
          (padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (s, row')))
          (padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (t, tsuf'))) =
          H.slice ⟨k, hk⟩ s t *
            H.suffixMat (k + 1) hk (padSuffix hk d hd row') (padSuffix hk d hd tsuf') := by
        rw [H.suffixMat_eq_slice_mul k hk]
        congr 1
        · congr 1
          · exact padSuffix_headTail_zero hk hd s row'
          · exact padSuffix_headTail_zero hk hd t tsuf'
        · exact mpoSuffixMat_eq_of_eq_ge H (k + 1) hk
            (fun _ hq ↦ padSuffix_headTail_apply_ge hk hd s row' hq)
            (fun _ hq ↦ padSuffix_headTail_apply_ge hk hd t tsuf' hq)
      have hψs : ψ.suffixMat k hk.le
          (padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (t, tsuf'))) =
          ψ.slice ⟨k, hk⟩ t * ψ.suffixMat (k + 1) hk (padSuffix hk d hd tsuf') := by
        rw [ψ.suffixMat_eq_slice_mul k hk]
        congr 1
        · congr 1; exact padSuffix_headTail_zero hk hd t tsuf'
        · exact ψ.suffixMat_eq_of_eq_ge (k + 1) hk
            fun _ hq ↦ padSuffix_headTail_apply_ge hk hd t tsuf' hq
      rw [hHs, hψs, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by
        simp only [TTOperator.slice_apply, ψ.slice_apply]; ring
  rw [Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun tsuf' _ ↦ hterm t tsuf']
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext t; rw [Finset.sum_comm]
    arg 2; ext f; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]

/-- Khatri–Rao product of the first `k` random sketching matrices `Ω^{(0)}, ..., Ω^{(k - 1)}`. -/
def khatriRaoPrefix {n d χBar : ℕ}
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (k : ℕ) (hk : k ≤ n - 1) :
    Matrix (Fin k → Fin d) (Fin χBar) ℂ :=
  Matrix.piKhatriRao fun i : Fin k ↦ Ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Entrywise evaluation of `khatriRaoPrefix`. -/
@[simp]
theorem khatriRaoPrefix_apply {n d χBar : ℕ}
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (k : ℕ) (hk : k ≤ n - 1)
    (col : Fin k → Fin d) (a : Fin χBar) :
    khatriRaoPrefix Ω k hk col a =
      ∏ i : Fin k, Ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ (col i) a :=
  Matrix.piKhatriRao_apply _ col a

/-- Step equation of `khatriRaoPrefix` under `appendLast`. -/
theorem khatriRaoPrefix_succ_appendLast {n d χBar : ℕ}
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (k : ℕ) (hk : k + 1 ≤ n - 1)
    (col₀ : Fin k → Fin d) (s : Fin d) (a : Fin χBar) :
    khatriRaoPrefix Ω (k + 1) hk (appendLast col₀ s) a =
      khatriRaoPrefix Ω k (Nat.le_of_succ_le hk) col₀ a * Ω ⟨k, hk⟩ s a := by
  simp only [khatriRaoPrefix_apply, Fin.prod_univ_castSucc, appendLast_castSucc, appendLast_last]
  rfl

/-- Exact contraction identity for `srcPrefixSketch`:
`srcPrefixSketch H ψ Ω k hk a b c = (mpoMpsPrefix H ψ hd k _ * khatriRaoPrefix Ω k hk) (b, c) a`. -/
theorem srcPrefixSketch_eq_khatriRao {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (χ 0)] (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d) (k : ℕ) (hk : k ≤ n - 1)
    (a : Fin χBar) (b : Fin (D ⟨k, by omega⟩)) (c : Fin (χ ⟨k, by omega⟩)) :
    srcPrefixSketch H ψ Ω k hk a b c =
      (mpoMpsPrefix H ψ hd k (by omega) * khatriRaoPrefix Ω k hk) (b, c) a := by
  induction k with
  | zero =>
    rw [srcPrefixSketch_zero, Matrix.mul_apply]
    have hsub : Subsingleton (Fin 0 → Fin d) := ⟨fun x y ↦ funext fun i ↦ Fin.elim0 i⟩
    let col₀ : Fin 0 → Fin d := fun i ↦ Fin.elim0 i
    rw [Finset.sum_eq_single col₀ (fun q _ hne ↦ absurd (Subsingleton.elim q col₀) hne)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    rw [mpoMpsPrefix_zero H ψ hd col₀ b c]
    simp
  | succ k ih =>
    rw [srcPrefixSketch_succ, Matrix.mul_apply, sum_appendLastEquiv]
    have hlhs : ∀ (b₀ : Fin (D ⟨k, by omega⟩)) (c₀ : Fin (χ ⟨k, by omega⟩)) (s t : Fin d),
        srcPrefixSketch H ψ Ω k (Nat.le_of_succ_le hk) a b₀ c₀ *
            Ω ⟨k, hk⟩ s a * H.cores ⟨k, by omega⟩ b₀ s t b * ψ.cores ⟨k, by omega⟩ c₀ t c =
          ∑ col₀ : Fin k → Fin d,
            mpoMpsPrefix H ψ hd k (by omega) (b₀, c₀) col₀ *
              H.cores ⟨k, by omega⟩ b₀ s t b * ψ.cores ⟨k, by omega⟩ c₀ t c *
              (khatriRaoPrefix Ω k (Nat.le_of_succ_le hk) col₀ a * Ω ⟨k, hk⟩ s a) :=
      fun b₀ c₀ s t ↦ by
        rw [ih (Nat.le_of_succ_le hk) b₀ c₀, Matrix.mul_apply,
          Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun col₀ _ ↦ by ring
    have hrhs : ∀ (col₀ : Fin k → Fin d) (s : Fin d),
        mpoMpsPrefix H ψ hd (k + 1) (by omega) (b, c) (appendLast col₀ s) *
          khatriRaoPrefix Ω (k + 1) hk (appendLast col₀ s) a =
        ∑ d₀ : Fin (D ⟨k, by omega⟩), ∑ e₀ : Fin (χ ⟨k, by omega⟩), ∑ t : Fin d,
          mpoMpsPrefix H ψ hd k (by omega) (d₀, e₀) col₀ *
            H.cores ⟨k, by omega⟩ d₀ s t b * ψ.cores ⟨k, by omega⟩ e₀ t c *
            (khatriRaoPrefix Ω k (Nat.le_of_succ_le hk) col₀ a * Ω ⟨k, hk⟩ s a) :=
      fun col₀ s ↦ by
        rw [mpoMpsPrefix_succ_appendLast H ψ hd ⟨k, by omega⟩ col₀ s b c,
          khatriRaoPrefix_succ_appendLast Ω k hk col₀ s a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
        rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun c₀ _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ hlhs b₀ c₀ s t]
    rw [Finset.sum_congr rfl fun col₀ _ ↦ Finset.sum_congr rfl fun s _ ↦ hrhs col₀ s]
    conv_lhs =>
      arg 2; ext b₀; arg 2; ext c₀; arg 2; ext s; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₀; arg 2; ext c₀; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₀; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext col₀; rw [Finset.sum_comm]
      arg 2; ext d₀; rw [Finset.sum_comm]

/-- Contraction identity relating `srcUnfoldingOfEnv` to `tailStepIsometry` and
`suffixPrefixUnfolding` whenever `Snext` equals `Eᴴ * mpoMpsSuffix`. -/
theorem srcUnfoldingOfEnv_eq_of_suffixEnv_eq {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d) (j : Fin n)
    (E : Matrix (Fin (n - (j.1 + 1)) → Fin d) (Fin (srcRank d χBar n j.succ)) ℂ)
    (Snext : Fin (χ j.succ) → Fin (D j.succ) → Fin (srcRank d χBar n j.succ) → ℂ)
    (hS : ∀ h₀ f₀ β,
      Snext h₀ f₀ β = (Eᴴ * mpoMpsSuffix H ψ hd (j.1 + 1) j.2) β (f₀, h₀)) :
    srcUnfoldingOfEnv H ψ Ω j Snext =
      (tailStepIsometry j.2 E)ᴴ * suffixPrefixUnfolding j.1 j.2.le (mpoApplyMPS H ψ) *
        khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2) := by
  let U := tailStepIsometry j.2 E
  have hUH_T : ∀ (s : Fin d) (β : Fin (srcRank d χBar n j.succ)) (col : Fin j.1 → Fin d),
      (Uᴴ * suffixPrefixUnfolding j.1 j.2.le (mpoApplyMPS H ψ)) (finProdFinEquiv (s, β)) col =
        ∑ d₀ : Fin (D j.castSucc), ∑ e₀ : Fin (χ j.castSucc), ∑ f₀ : Fin (D j.succ),
          ∑ t : Fin d, ∑ h₀ : Fin (χ j.succ),
            mpoMpsPrefix H ψ hd j.1 j.2.le (d₀, e₀) col *
              H.cores j d₀ s t f₀ * ψ.cores j e₀ t h₀ * Snext h₀ f₀ β := fun s β col ↦ by
    rw [Matrix.mul_apply, sum_headTailEquiv j.2]
    rw [Finset.sum_eq_single s
      (fun s₁ _ hne ↦ Finset.sum_eq_zero fun row₁' _ ↦ by
        simp [U, tailStepIsometry_apply, hne])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp only [Matrix.conjTranspose_apply, U, tailStepIsometry_apply, ite_true]
    have hterm : ∀ row₁' : Fin (n - (j.1 + 1)) → Fin d,
        suffixPrefixUnfolding j.1 j.2.le (mpoApplyMPS H ψ)
            ((headTailEquiv j.2 (Fin d)).symm (s, row₁')) col =
          ∑ f₀ : Fin (D j.succ), ∑ h₀ : Fin (χ j.succ),
            mpoMpsSuffix H ψ hd (j.1 + 1) j.2 row₁' (f₀, h₀) *
              mpoMpsPrefix H ψ hd (j.1 + 1) j.2 (f₀, h₀) (appendLast col s) := fun row₁' ↦ by
      conv_lhs => rw [suffixPrefixUnfolding_apply, splitIndex_symm_headTail_eq_appendLast]
      rw [← suffixPrefixUnfolding_apply (j.1 + 1) j.2 (mpoApplyMPS H ψ) row₁' (appendLast col s),
        suffixPrefixUnfolding_mpoApplyMPS_eq H ψ hd (j.1 + 1) j.2,
        Matrix.mul_apply, Fintype.sum_prod_type]; rfl
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hfactor : (∑ f₀ : Fin (D j.succ), ∑ row₁' : Fin (n - (j.1 + 1)) → Fin d,
          ∑ h₀ : Fin (χ j.succ), star (E row₁' β) *
            (mpoMpsSuffix H ψ hd (j.1 + 1) j.2 row₁' (f₀, h₀) *
              mpoMpsPrefix H ψ hd (j.1 + 1) j.2 (f₀, h₀) (appendLast col s))) =
        ∑ f₀ : Fin (D j.succ), ∑ h₀ : Fin (χ j.succ),
          Snext h₀ f₀ β * mpoMpsPrefix H ψ hd (j.1 + 1) j.2 (f₀, h₀) (appendLast col s) := by
      refine Finset.sum_congr rfl fun f₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
      rw [hS h₀ f₀ β, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun row₁' _ ↦ by simp only [Matrix.conjTranspose_apply]; ring
    rw [hfactor]
    simp_rw [mpoMpsPrefix_succ_appendLast H ψ hd j, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext f₀; rw [Finset.sum_comm]
      arg 2; ext d₀; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₀ _ ↦ Finset.sum_congr rfl fun f₀ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun h₀ _ ↦ by ring
  ext rowIdx a
  obtain ⟨⟨s, β⟩, rfl⟩ := finProdFinEquiv.surjective rowIdx
  simp only [srcUnfoldingOfEnv_apply, Equiv.symm_apply_apply]
  rw [Matrix.mul_apply]
  conv_rhs =>
    arg 2; ext col; rw [hUH_T s β col, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext col; rw [Finset.sum_mul]
  conv_rhs =>
    arg 2; ext d₀; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext e₀; arg 2; ext col; rw [Finset.sum_mul]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext e₀; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext e₀; arg 2; ext f₀; arg 2; ext col; rw [Finset.sum_mul]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext e₀; arg 2; ext f₀; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext e₀; arg 2; ext f₀; arg 2; ext t; arg 2; ext col; rw [Finset.sum_mul]
  conv_rhs =>
    arg 2; ext d₀; arg 2; ext e₀; arg 2; ext f₀; arg 2; ext t; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  refine Finset.sum_congr rfl fun f₀ _ ↦ ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  rw [srcPrefixSketch_eq_khatriRao H ψ Ω hd j.1 (Nat.le_pred_of_lt j.2) a d₀ e₀,
    Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun col _ ↦ by ring

/-- Generic suffix-environment step identity shared between Algorithm 1 (`srcCompress`) and the
linear-combination variant (`srcLinearCombo`). -/
theorem srcSuffixEnv_step_eq_tail_mul {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D (Fin.last n))] [NeZero (χ (Fin.last n))] (H : MPO n d D) (ψ : MPS n d χ)
    (hd : 0 < d) {k : ℕ} (hk0 : 0 < k) (hlt : k < n)
    (Q : Matrix (Fin (d * srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩))
      (Fin (min (d * srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩) χBar)) ℂ)
    (E_next : Matrix (Fin (n - (k + 1)) → Fin d)
      (Fin (srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩)) ℂ)
    (E_curr : Matrix (Fin (n - k) → Fin d)
      (Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hlt.le⟩)) ℂ)
    (hE : E_curr = tailStepIsometry hlt E_next *
      Q.submatrix id (Fin.cast (srcRank_interior_eq d χBar ⟨k, hlt⟩ hk0)))
    (Snext : Fin (χ ⟨k + 1, Nat.succ_lt_succ hlt⟩) → Fin (D ⟨k + 1, Nat.succ_lt_succ hlt⟩) →
      Fin (srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩) → ℂ)
    (hSnext : ∀ h f e,
      Snext h f e = (E_nextᴴ * mpoMpsSuffix H ψ hd (k + 1) hlt) e (f, h))
    (a : Fin (χ ⟨k, Nat.lt_succ_of_le hlt.le⟩))
    (b : Fin (D ⟨k, Nat.lt_succ_of_le hlt.le⟩))
    (c : Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hlt.le⟩)) :
    (∑ s : Fin d, ∑ e : Fin (srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩),
        ∑ f : Fin (D ⟨k + 1, Nat.succ_lt_succ hlt⟩), ∑ t : Fin d,
        ∑ h : Fin (χ ⟨k + 1, Nat.succ_lt_succ hlt⟩),
          star (Q (finProdFinEquiv (s, e))
              (Fin.cast (srcRank_interior_eq d χBar ⟨k, hlt⟩ hk0) c)) *
            H.cores ⟨k, hlt⟩ b s t f * ψ.cores ⟨k, hlt⟩ a t h * Snext h f e) =
      (E_currᴴ * mpoMpsSuffix H ψ hd k hlt.le) c (b, a) := by
  rw [hE, Matrix.mul_apply, sum_headTailEquiv hlt]
  have hrow_term : ∀ (s : Fin d) (row' : Fin (n - (k + 1)) → Fin d),
      (tailStepIsometry hlt E_next *
          Q.submatrix id (Fin.cast (srcRank_interior_eq d χBar ⟨k, hlt⟩ hk0)))
          ((headTailEquiv hlt (Fin d)).symm (s, row')) c =
        ∑ e : Fin (srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩),
          E_next row' e *
            Q (finProdFinEquiv (s, e))
              (Fin.cast (srcRank_interior_eq d χBar ⟨k, hlt⟩ hk0) c) := fun s row' ↦ by
    rw [Matrix.mul_apply, sum_finProdFinEquiv]
    rw [Finset.sum_eq_single s
      (fun s₀ _ hne ↦ Finset.sum_eq_zero fun e _ ↦ by simp [tailStepIsometry_apply, hne.symm])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp [tailStepIsometry_apply]
  simp only [Matrix.conjTranspose_apply]
  simp_rw [hrow_term, mpoMpsSuffix_step H ψ hd hlt, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  symm
  conv_lhs =>
    arg 2; ext s; rw [Finset.sum_comm]
    arg 2; ext e; rw [Finset.sum_comm]
    arg 2; ext f; rw [Finset.sum_comm]
    arg 2; ext h; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hSnext h f e, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun row' _ ↦ by simp only [Matrix.conjTranspose_apply]; ring

/-- Exact contraction identity for `srcSuffixEnv`: for `η = srcCompress χBar H ψ Ω` and
`0 < k ≤ n`, `srcSuffixEnv H ψ Ω k hk0 hk a b c` equals
`((mpsTailMat η hd k hk)ᴴ * mpoMpsSuffix H ψ hd k hk) c (b, a)`. -/
theorem srcSuffixEnv_eq_tail_mul {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ n)
    (a : Fin (χ ⟨k, Nat.lt_succ_of_le hk⟩))
    (b : Fin (D ⟨k, Nat.lt_succ_of_le hk⟩))
    (c : Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hk⟩)) :
    srcSuffixEnv H ψ Ω k hk0 hk a b c =
      ((mpsTailMat (srcCompress χBar H ψ Ω) hd k hk)ᴴ * mpoMpsSuffix H ψ hd k hk) c (b, a) := by
  have hgen : ∀ (m k : ℕ) (hk0 : 0 < k) (hk : k ≤ n), n - k = m →
      ∀ (a : Fin (χ ⟨k, Nat.lt_succ_of_le hk⟩))
        (b : Fin (D ⟨k, Nat.lt_succ_of_le hk⟩))
        (c : Fin (srcRank d χBar n ⟨k, Nat.lt_succ_of_le hk⟩)),
      srcSuffixEnv H ψ Ω k hk0 hk a b c =
        ((mpsTailMat (srcCompress χBar H ψ Ω) hd k hk)ᴴ * mpoMpsSuffix H ψ hd k hk) c (b, a) := by
    intro m
    induction m with
    | zero =>
      intro k hk0 hk hm a b c
      have hkn : k = n := by omega
      subst k
      have hn : 0 < n := hk0
      have hc2 : c.1 < srcRank d χBar n (Fin.last n) := c.2
      rw [srcRank_last] at hc2
      have hc0 : c = ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩ :=
        Fin.ext (Nat.lt_one_iff.mp hc2)
      rw [hc0]
      change srcSuffixEnv H ψ Ω n hn le_rfl a b ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩ = _
      rw [srcSuffixEnv_last hn, Matrix.mul_apply]
      have hsub : Subsingleton (Fin (n - n) → Fin d) :=
        ⟨fun x y ↦ funext fun i ↦ Fin.elim0 (by simpa using i)⟩
      let row₀ : Fin (n - n) → Fin d := fun i ↦ Fin.elim0 (by simpa using i)
      rw [Finset.sum_eq_single row₀ (fun r _ hne ↦ absurd (Subsingleton.elim r row₀) hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [Matrix.conjTranspose_apply, mpsTailMat_last, mpoMpsSuffix, Matrix.of_apply,
        ite_true, star_one, one_mul]
      rw [Finset.sum_eq_single row₀ (fun r _ hne ↦ absurd (Subsingleton.elim r row₀) hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [TTOperator.suffixMat_last, TTDecomposition.suffixMat_last, Matrix.one_apply]
      have ha : (a = ⟨0, NeZero.pos (χ (Fin.last n))⟩) ↔ a.1 = 0 :=
        ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
      have hb : (b = ⟨0, NeZero.pos (D (Fin.last n))⟩) ↔ b.1 = 0 :=
        ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0 <;> simp [ha, hb, ha0, hb0]
    | succ m ih =>
      intro k hk0 hk hm a b c
      have hlt : k < n := by omega
      let j : Fin n := ⟨k, hlt⟩
      rw [srcSuffixEnv_step H ψ Ω hk0 hlt a b c]
      refine srcSuffixEnv_step_eq_tail_mul H ψ hd hk0 hlt
        (thinQ (srcUnfoldingSketch H ψ Ω j))
        (mpsTailMat (srcCompress χBar H ψ Ω) hd (k + 1) hlt)
        (mpsTailMat (srcCompress χBar H ψ Ω) hd k hlt.le) ?_
        (srcSuffixEnv H ψ Ω (k + 1) (Nat.succ_pos k) hlt)
        (fun h f e ↦ ih (k + 1) (Nat.succ_pos k) hlt (by omega) h f e) a b c
      rw [mpsTailMat_eq_tailStepIsometry_mul (srcCompress χBar H ψ Ω) hd hlt]
      congr 1
      ext idx α
      obtain ⟨⟨s, β⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Equiv.symm_apply_apply,
        Fin.cast_refl]
      exact srcCompress_cores_pos H ψ Ω (j := j) hk0 α s β
  exact hgen (n - k) k hk0 hk rfl a b c

/-- Exact matrix characterization of Algorithm 1's unfolding sketch `srcUnfoldingSketch H ψ Ω j`:
`srcUnfoldingSketch H ψ Ω j = (tailStepIsometry j.2 E_{j+1})ᴴ * T_j * Ω_{< j}`. -/
theorem srcUnfoldingSketch_eq {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d) (j : Fin n) :
    srcUnfoldingSketch H ψ Ω j =
      (tailStepIsometry j.2 (mpsTailMat (srcCompress χBar H ψ Ω) hd (j.1 + 1) j.2))ᴴ *
        suffixPrefixUnfolding j.1 j.2.le (mpoApplyMPS H ψ) *
        khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2) := by
  rw [srcUnfoldingSketch_def]
  exact srcUnfoldingOfEnv_eq_of_suffixEnv_eq H ψ Ω hd j
    (mpsTailMat (srcCompress χBar H ψ Ω) hd (j.1 + 1) j.2)
    (srcSuffixEnv H ψ Ω (j.1 + 1) (Nat.succ_pos j.1) j.2)
    (fun h₀ f₀ β ↦ srcSuffixEnv_eq_tail_mul H ψ Ω hd (Nat.succ_pos j.1) j.2 h₀ f₀ β)

/-- Generic first-site contraction identity: contracting site `0` with `Snext = E₁ᴴ * mpoMpsSuffix`
and `E₁` yields `(E₁ * E₁ᴴ * suffixPrefixUnfolding 1 hn T) row' (fun _ ↦ s)`. -/
theorem firstCore_contraction_eq_tailProj {n d r₁ : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) (hd : 0 < d) (hn : 0 < n)
    (E₁ : Matrix (Fin (n - 1) → Fin d) (Fin r₁) ℂ)
    (Snext : Fin (χ ⟨1, Nat.succ_lt_succ hn⟩) → Fin (D ⟨1, Nat.succ_lt_succ hn⟩) → Fin r₁ → ℂ)
    (hSnext : ∀ h₀ f₀ β, Snext h₀ f₀ β = (E₁ᴴ * mpoMpsSuffix H ψ hd 1 hn) β (f₀, h₀))
    (s : Fin d) (row' : Fin (n - 1) → Fin d) :
    (∑ β : Fin r₁, (∑ f₀ : Fin (D ⟨1, Nat.succ_lt_succ hn⟩), ∑ t : Fin d,
        ∑ h₀ : Fin (χ ⟨1, Nat.succ_lt_succ hn⟩),
          H.cores ⟨0, hn⟩ ⟨0, NeZero.pos (D 0)⟩ s t f₀ *
            ψ.cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ 0)⟩ t h₀ *
            Snext h₀ f₀ β) * E₁ row' β) =
      (E₁ * E₁ᴴ * suffixPrefixUnfolding 1 hn (mpoApplyMPS H ψ)) row' (fun _ ↦ s) := by
  have hpre : ∀ (f₀ : Fin (D ⟨1, Nat.succ_lt_succ hn⟩))
      (h₀ : Fin (χ ⟨1, Nat.succ_lt_succ hn⟩)),
      mpoMpsPrefix H ψ hd 1 hn (f₀, h₀) (fun _ ↦ s) =
        ∑ t : Fin d, H.cores ⟨0, hn⟩ ⟨0, NeZero.pos (D 0)⟩ s t f₀ *
          ψ.cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ 0)⟩ t h₀ := fun f₀ h₀ ↦ by
    let col₀ : Fin 0 → Fin d := fun i ↦ Fin.elim0 i
    have happend : (fun _ : Fin 1 ↦ s) = appendLast col₀ s := funext fun i ↦ by
      have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [hi, appendLast_last]
    rw [happend, mpoMpsPrefix_succ_appendLast H ψ hd ⟨0, hn⟩ col₀ s f₀ h₀]
    rw [Finset.sum_eq_single ⟨0, NeZero.pos (D 0)⟩
      (fun d₀ _ hne ↦ Finset.sum_eq_zero fun e₀ _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [mpoMpsPrefix_zero H ψ hd col₀ d₀ e₀]
        have hdne : d₀.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp [hdne])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    rw [Finset.sum_eq_single ⟨0, NeZero.pos (χ 0)⟩
      (fun e₀ _ hne ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [mpoMpsPrefix_zero H ψ hd col₀ ⟨0, NeZero.pos (D 0)⟩ e₀]
        have hene : e₀.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp [hene])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change mpoMpsPrefix H ψ hd 0 (Nat.zero_le n)
        (⟨0, NeZero.pos (D 0)⟩, ⟨0, NeZero.pos (χ 0)⟩) col₀ *
        H.cores ⟨0, hn⟩ ⟨0, NeZero.pos (D 0)⟩ s t f₀ *
        ψ.cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ 0)⟩ t h₀ = _
    rw [mpoMpsPrefix_zero]
    simp
  rw [suffixPrefixUnfolding_mpoApplyMPS_eq H ψ hd 1 hn, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_comm (E₁ row' β), ← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun f₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  rw [hSnext h₀ f₀ β, hpre f₀ h₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Exact output identity for Algorithm 1: for `hn : 0 < n` and `hd : 0 < d`, evaluating
`srcCompress χBar H ψ Ω` at `i : Fin n → Fin d` applies the rank-`r_1` projector `E₁ * E₁ᴴ` to
`suffixPrefixUnfolding 1 hn (mpoApplyMPS H ψ)`. -/
theorem srcCompress_eval_eq_tailProj {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ)
    (hn : 0 < n) (hd : 0 < d) (i : Fin n → Fin d) :
    (srcCompress χBar H ψ Ω).eval i =
      let E₁ := mpsTailMat (srcCompress χBar H ψ Ω) hd 1 hn
      (E₁ * E₁ᴴ * suffixPrefixUnfolding 1 hn (mpoApplyMPS H ψ))
        (fun q : Fin (n - 1) ↦ i ⟨1 + q.1, by omega⟩) (fun _ ↦ i ⟨0, hn⟩) := by
  let η := srcCompress χBar H ψ Ω
  rw [TTDecomposition.eval_eq_prefixMat_mul_suffixMat η 1 hn i, Matrix.mul_apply]
  have h0 : ∀ β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩),
      η.prefixMat 1 hn i ⟨0, NeZero.pos (srcRank d χBar n 0)⟩ β =
        ∑ f₀ : Fin (D ⟨1, Nat.succ_lt_succ hn⟩), ∑ t : Fin d,
          ∑ h₀ : Fin (χ ⟨1, Nat.succ_lt_succ hn⟩),
            H.cores ⟨0, hn⟩ ⟨0, NeZero.pos (D 0)⟩ (i ⟨0, hn⟩) t f₀ *
              ψ.cores ⟨0, hn⟩ ⟨0, NeZero.pos (χ 0)⟩ t h₀ *
              srcSuffixEnv H ψ Ω 1 Nat.zero_lt_one hn h₀ f₀ β := fun β ↦ by
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
      TTDecomposition.slice_apply]
    change η.cores ⟨0, hn⟩ ⟨0, NeZero.pos (srcRank d χBar n 0)⟩ (i ⟨0, hn⟩) β = _
    exact srcCompress_cores_zero H ψ Ω hn ⟨0, NeZero.pos (srcRank d χBar n 0)⟩ (i ⟨0, hn⟩) β
  have hsuf : ∀ β : Fin (srcRank d χBar n ⟨1, Nat.succ_lt_succ hn⟩),
      η.suffixMat 1 hn i β ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩ =
        mpsTailMat η hd 1 hn (fun q : Fin (n - 1) ↦ i ⟨1 + q.1, by omega⟩) β := fun β ↦ by
    rw [mpsTailMat_apply]
    have heq := TTDecomposition.suffixMat_eq_of_eq_ge η 1 hn
      (i := i) (j := padSuffix hn d hd fun q : Fin (n - 1) ↦ i ⟨1 + q.1, by omega⟩)
      fun q hq ↦ by simp [padSuffix_apply_ge hn hd _ hq, Nat.add_sub_of_le hq]
    exact congrFun (congrFun heq β) ⟨0, NeZero.pos (srcRank d χBar n (Fin.last n))⟩
  rw [Finset.sum_congr rfl fun β _ ↦ by rw [h0 β, hsuf β]]
  exact firstCore_contraction_eq_tailProj H ψ hd hn (mpsTailMat η hd 1 hn)
    (srcSuffixEnv H ψ Ω 1 Nat.zero_lt_one hn)
    (fun h₀ f₀ β ↦ srcSuffixEnv_eq_tail_mul H ψ Ω hd Nat.zero_lt_one hn h₀ f₀ β)
    (i ⟨0, hn⟩) (fun q : Fin (n - 1) ↦ i ⟨1 + q.1, by omega⟩)

end ContractionIdentities

end Papers.arxiv_2504_06475

end

end
