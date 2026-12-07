module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Zalinescu, "On the definition of
   "almost LUR (ALUR)" notion", arXiv:2502.11637, https://arxiv.org/abs/2502.11637. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11637.DefinitionsAndCritique

/-!
# Relative Compactness of Sequences, CWALUR Points, and `[ZhZhLi17, Theorems 2.1 & 2.2]`

This module formalizes Zălinescu's analysis (`arXiv:2502.11637v2`, lines 903–1161) of CWALUR and
nearly rotund points from Zhang–Zhou–Liu `[ZhZhLi17]`:

1. **Relative compactness of sequences** (`evenOddRealSeq`,
   `evenOddRealSeq_has_convergent_subseq`, `not_isCompact_closure_range_evenOddRealSeq`):
   Zălinescu's explicit sequence $y_n = n$ ($n$ even), $y_n = 1/n$ ($n$ odd) in $\mathbb{R}$,
   showing that merely admitting *one* convergent subsequence ($y_{2k+1} \to 0$) does not make
   $\{y_n\}$ relatively compact (`IsCompact (closure (Set.range y))`).
2. **Remark 1(ii)–(iii) cluster-to-subsequence upgrade**
   (`remarkR1_weakCluster_subsequence_upgrade`): answering Zălinescu's question affirmatively for
   norm-bounded sequences in any real normed space—if every weak-$^*$ cluster point of
   $\{J_X(y_n)\}$ in $X^{**}$ belongs to $J_X(X)$, then $\{y_n\}$ has weakly compact closure and
   every weak cluster point of $\{y_n\}$ is the weak limit of a subsequence.
3. **Remark 2 constant-bidual simplification** (`remarkR2_constant_bidual_iteratedLimit`):
   noting that $\lim_m \lim_n ((x + x^{**})/2)(x_m^*) = 1$ simplifies directly to
   $\lim_m ((x + x^{**})/2)(x_m^*) = 1$.
4. **`[ZhZhLi17, Theorem 2.1]`** (`zhZhLi17_theorem2_1`) and **`[ZhZhLi17, Theorem 2.2]`**
   (`zhZhLi17_theorem2_2`): the five-way and four-way equivalences for nearly rotund and CWALUR
   points formulated with $\lim_m \liminf_n$.

## Main declarations

* `Papers.arxiv_2502_11637.evenOddRealSeq`,
  `Papers.arxiv_2502_11637.evenOddRealSeq_has_convergent_subseq`,
  `Papers.arxiv_2502_11637.not_isCompact_closure_range_evenOddRealSeq`: Zălinescu's counterexample
  sequence in `ℝ`.
* `Papers.arxiv_2502_11637.remarkR1_weakCluster_subsequence_upgrade`: affirmative resolution of
  Remark 1(ii)–(iii) via weak metrizability of separable weakly compact sets.
* `Papers.arxiv_2502_11637.remarkR2_constant_bidual_iteratedLimit`: constant-inner-sequence
  simplification from Remark 2.
* `Papers.arxiv_2502_11637.zhZhLi17_theorem2_1`: five-way equivalence
  `(1) ↔ (2) ↔ (3) ↔ (4) ↔ (5)` of `[ZhZhLi17, Theorem 2.1]`.
* `Papers.arxiv_2502_11637.zhZhLi17_theorem2_2`: four-way equivalence
  `(1) ↔ (2') ↔ (3') ↔ (4')` of `[ZhZhLi17, Theorem 2.2]`.

## Source correspondence

- `main.tex` (`arXiv:2502.11637v2`):
  - Lines 982–990: `evenOddRealSeq`, `evenOddRealSeq_has_convergent_subseq`,
    `not_isCompact_closure_range_evenOddRealSeq`.
  - Lines 994–1048: `zhZhLi17_theorem2_1` (`[ZhZhLi17, Theorem 2.1]`).
  - Lines 1056–1084: `remarkR1_weakCluster_subsequence_upgrade` (Remark 1(ii)–(iii)).
  - Lines 1086–1139: `zhZhLi17_theorem2_2` (`[ZhZhLi17, Theorem 2.2]`),
    `remarkR2_constant_bidual_iteratedLimit`.
-/

public section

open Bornology Filter Function Metric NormedSpace Set Topology

namespace Papers.arxiv_2502_11637

section RelativeCompactnessExample

/-- Zălinescu's counterexample sequence (`arXiv:2502.11637v2`, lines 988–990):
`y n = n` for `n` even and `y n = 1 / n` for `n` odd. -/
noncomputable def evenOddRealSeq (n : ℕ) : ℝ :=
  if Even n then (n : ℝ) else 1 / (n : ℝ)

/-- The odd-indexed subsequence `n ↦ evenOddRealSeq (2 * n + 1)` converges to `0` in `ℝ`. -/
theorem evenOddRealSeq_has_convergent_subseq :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (evenOddRealSeq ∘ σ) atTop (𝓝 0) := by
  refine ⟨fun k ↦ 2 * k + 1,
    fun a b hab ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab (by decide)) 1, ?_⟩
  have heq : (evenOddRealSeq ∘ fun k ↦ 2 * k + 1) = fun k : ℕ ↦ (2 * (k : ℝ) + 1)⁻¹ := by
    ext k
    have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
    simp [evenOddRealSeq, hnot, Nat.cast_add, Nat.cast_mul, one_div]
  rw [heq]
  have hden : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  exact tendsto_inv_atTop_zero.comp hden

/-- Despite possessing a convergent subsequence, `evenOddRealSeq` is unbounded and hence does not
have compact closure in `ℝ` (`arXiv:2502.11637v2`, lines 988–990). -/
theorem not_isCompact_closure_range_evenOddRealSeq :
    ¬ IsCompact (closure (Set.range evenOddRealSeq)) := by
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have hmem : ((2 * k : ℕ) : ℝ) ∈ closure (Set.range evenOddRealSeq) := by
    refine subset_closure ⟨2 * k, ?_⟩
    simp [evenOddRealSeq]
  have hle : ‖((2 * k : ℕ) : ℝ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_two] at hle
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

end RelativeCompactnessExample

section BidualAndCWALUR

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Remark R1(ii)–(iii) cluster-to-subsequence upgrade** (`arXiv:2502.11637v2`, lines 1065–1084):
if `{y_n}` is a norm-bounded sequence in `X` such that every weak-$^*$ cluster point of
`{J_X(y_n)}` in `X^{**}` lies in `J_X(X)`, then `{y_n}` has weakly compact closure in `X` and
every weak cluster point `y ∈ X` of `{y_n}` is the weak limit of a subsequence of `{y_n}`. -/
theorem remarkR1_weakCluster_subsequence_upgrade
    {y : ℕ → X} (hb : Bornology.IsBounded (Set.range y))
    (hcl : ∀ φ : WeakDual ℝ (StrongDual ℝ X),
      MapClusterPt φ atTop (fun n ↦ inclusionInDoubleDualWeak ℝ X (toWeakSpace ℝ X (y n))) →
      φ ∈ Set.range (inclusionInDoubleDualWeak ℝ X)) :
    IsCompact (closure (toWeakSpace ℝ X '' Set.range y)) ∧
      ∀ y₀ : X, MapClusterPt (toWeakSpace ℝ X y₀) atTop (fun n ↦ toWeakSpace ℝ X (y n)) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun n ↦ toWeakSpace ℝ X (y (σ n))) atTop (𝓝 (toWeakSpace ℝ X y₀)) :=
  NormedSpace.tendsto_subseq_toWeakSpace_of_forall_weakStar_cluster hb hcl

/-- **Remark R2 constant-bidual simplification** (`arXiv:2502.11637v2`, lines 1127–1139):
when the inner sequence is constant `x^{**}`, the iterated limit
`lim_m lim_n ((x + x^{**}) / 2)(x_m^*) = 1` reduces to `lim_m ((x + x^{**}) / 2)(x_m^*) = 1`. -/
theorem remarkR2_constant_bidual_iteratedLimit (x : X) (φ : StrongDual ℝ (StrongDual ℝ X))
    (f : ℕ → StrongDual ℝ X) :
    iteratedLimit
        (fun m (_ : ℕ) ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ X x + φ)) (f m)) 1 ↔
      Tendsto (fun m ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ X x + φ)) (f m)) atTop (𝓝 1) := by
  rw [iteratedLimit_iff]
  refine ⟨fun ⟨μ, hrow, hlim⟩ ↦ ?_, fun ht ↦ ⟨_, fun _ ↦ tendsto_const_nhds, ht⟩⟩
  have hμ : μ = fun m ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ X x + φ)) (f m) := by
    ext m
    exact (tendsto_const_nhds_iff.1 (hrow m)).symm
  rwa [← hμ]

/-- **`[ZhZhLi17, Theorem 2.1]` under $\lim_m \liminf_n$** (`arXiv:2502.11637v2`, lines 994–1048):
for a real normed space `X` and `x ∈ S_X`, conditions (1)–(5) are equivalent. -/
theorem zhZhLi17_theorem2_1 (x : X) (hx : ‖x‖ = 1) :
    List.TFAE
      [ isNearlyRotundPoint x,
        ∀ (x'' : ℕ → StrongDual ℝ (StrongDual ℝ X)) (f : ℕ → StrongDual ℝ X),
          (∀ n, ‖x'' n‖ ≤ 1) → (∀ m, ‖f m‖ ≤ 1) →
          Filter.IsLimLiminf
            (fun m n ↦ ((1 / 2 : ℝ) • (inclusionInDoubleDual ℝ X x + x'' n)) (f m)) 1 →
          ∀ φ : WeakDual ℝ (StrongDual ℝ X),
            MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
            φ ∈ Set.range (inclusionInDoubleDualWeak ℝ X),
        ∀ (c : ℕ → StrongDual ℝ X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (inclusionInDoubleDual ℝ X x '' ⋃ n, ball (c n) (r n)) →
          ∀ y'' : ℕ → StrongDual ℝ (StrongDual ℝ X), (∀ n, ‖y'' n‖ = 1) →
          BddBelow (Set.range fun n ↦ sInf (y'' n '' ball (c n) (r n))) →
          ∀ φ : WeakDual ℝ (StrongDual ℝ X),
            MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (y'' n)) →
            φ ∈ Set.range (inclusionInDoubleDualWeak ℝ X),
        ∀ (c : ℕ → StrongDual ℝ X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (inclusionInDoubleDual ℝ X x '' ⋃ n, ball (c n) (r n)) →
          ∀ y : ℕ → X, (∀ n, ‖y n‖ = 1) →
          BddBelow (Set.range fun n ↦
            sInf ((fun f : StrongDual ℝ X ↦ f (y n)) '' ball (c n) (r n))) →
          IsCompact (closure (toWeakSpace ℝ X '' Set.range y)),
        ∀ (c : ℕ → StrongDual ℝ X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (inclusionInDoubleDual ℝ X x '' ⋃ n, ball (c n) (r n)) →
          ∀ φ : StrongDual ℝ (StrongDual ℝ X), ‖φ‖ = 1 →
          BddBelow (φ '' ⋃ n, ball (c n) (r n)) →
          φ ∈ Set.range (inclusionInDoubleDual ℝ X) ] := by
  have h8 := NormedSpace.tfae_isNearlyRotundPoint_bidual x hx
  tfae_have 1 ↔ 2 := h8.out 1 2
  tfae_have 2 ↔ 3 := h8.out 2 4
  tfae_have 3 ↔ 4 := h8.out 4 6
  tfae_have 4 ↔ 5 := h8.out 6 8
  tfae_finish

/-- **`[ZhZhLi17, Theorem 2.2]` under $\lim_m \liminf_n$** (`arXiv:2502.11637v2`, lines 1086–1115):
for a real normed space `X` and `x ∈ S_X`, conditions (1), (2'), (3'), and (4') are equivalent. -/
theorem zhZhLi17_theorem2_2 (x : X) (hx : ‖x‖ = 1) :
    List.TFAE
      [ isNearlyRotundPoint x,
        isCWALURPoint x,
        ∀ φ : StrongDual ℝ (StrongDual ℝ X), ‖φ‖ = 1 →
          (∃ f : ℕ → StrongDual ℝ X, (∀ n, ‖f n‖ = 1) ∧
            Tendsto (fun n ↦ φ (f n)) atTop (𝓝 1) ∧
            Tendsto (fun n ↦ f n x) atTop (𝓝 1)) →
          φ ∈ Set.range (inclusionInDoubleDual ℝ X),
        ∀ x'' : ℕ → StrongDual ℝ (StrongDual ℝ X), (∀ n, ‖x'' n‖ ≤ 1) →
          isAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (inclusionInDoubleDual ℝ X x + x'' n))
            (inclusionInDoubleDual ℝ (StrongDual ℝ X) '' closedBall (0 : StrongDual ℝ X) 1) →
          ∀ φ : WeakDual ℝ (StrongDual ℝ X),
            MapClusterPt φ atTop (fun n ↦ StrongDual.toWeakDual (x'' n)) →
            φ ∈ Set.range (inclusionInDoubleDualWeak ℝ X) ] := by
  have h8 := NormedSpace.tfae_isNearlyRotundPoint_bidual x hx
  tfae_have 1 ↔ 2 := h8.out 1 3
  tfae_have 2 ↔ 3 := h8.out 3 5
  tfae_have 3 ↔ 4 := h8.out 5 7
  tfae_finish

end BidualAndCWALUR

end Papers.arxiv_2502_11637
