module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Savelii
   Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov, "Variance Reduction Methods Do Not Need to
   Compute Full Gradients: Improved Efficiency through Shuffling", arXiv:2502.14648 (v2),
   https://arxiv.org/abs/2502.14648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_14648.ZeroChainFunction
public import Papers.arxiv_2502_14648.NoFullGradSVRG
public import Papers.arxiv_2502_14648.NoFullGradSARAH

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Lower Bounds for First-Order Finite-Sum Optimization

Formalization of the first-order oracle lower bound for smooth non-convex finite-sum optimization
in `arXiv:2502.14648v2` under standard Lean axioms, together with Krylov/span and zero-respecting
transcript instantiations for both `No Full Grad SVRG` and `No Full Grad SARAH`, the
modulo-`n` block-partitioned zero-chain construction, random-reshuffling hit-time combinatorics,
and genuine-carrier counterexamples to two literal intermediate claims in the appendix proof.

## Main declarations

* `Papers.arxiv_2502_14648.IsZeroRespectingTranscript`,
  `Papers.arxiv_2502_14648.IsFirstOrderTranscriptFrom.isZeroRespectingTranscript`,
  `Papers.arxiv_2502_14648.zeroChainProg_le_of_isZeroRespectingTranscript`,
  `Papers.arxiv_2502_14648.nfgSvrg_exists_isFirstOrderTranscriptFrom`,
  `Papers.arxiv_2502_14648.nfgSvrgPoint_exists_isFirstOrderTranscriptFrom`,
  `Papers.arxiv_2502_14648.nfgSarah_exists_isFirstOrderTranscriptFrom`:
  zero-respecting component-gradient transcripts, inclusion of Krylov/span transcripts initialized
  at `0`, zero-chain coordinate progress bound, and exact transcript instantiations for both
  shuffling variance-reduction algorithms on arbitrary real modules.
* `Papers.arxiv_2502_14648.lowerBoundBlock`,
  `Papers.arxiv_2502_14648.sum_lowerBoundBlock`,
  `Papers.arxiv_2502_14648.lowerBoundComp`,
  `Papers.arxiv_2502_14648.lowerBoundCompGrad`,
  `Papers.arxiv_2502_14648.hasLipschitzGrad_lowerBoundComp`,
  `Papers.arxiv_2502_14648.finiteSumObj_lowerBoundComp`,
  `Papers.arxiv_2502_14648.finiteSumGrad_lowerBoundComp`,
  `Papers.arxiv_2502_14648.bddBelow_range_lowerBoundComp`,
  `Papers.arxiv_2502_14648.lowerBoundComp_suboptimality_le`,
  `Papers.arxiv_2502_14648.zeroChainProg_lowerBoundCompGrad_le`,
  `Papers.arxiv_2502_14648.zeroChainProg_lowerBoundCompGrad_le_of_mod_ne`,
  `Papers.arxiv_2502_14648.zeroChainProg_lowerBoundCompGrad_zero_eq_one`,
  `Papers.arxiv_2502_14648.norm_sq_finiteSumGrad_lowerBoundComp_ge_of_prog_lt`:
  modulo-`n` block-partitioned Arjevani–Carmon zero-chain finite-sum instance, component
  `L`-smoothness, suboptimality bound, block progress bounds, and full-gradient norm lower bound.
* `Papers.arxiv_2502_14648.shuffling_hit_prob_eq_inv`,
  `Papers.arxiv_2502_14648.shuffling_expected_queries_eq`,
  `Papers.arxiv_2502_14648.lowerBoundComp_prog_eq_counterexample`,
  `Papers.arxiv_2502_14648.lowerBoundComp_shuffling_two_calls_prog_two`:
  exact uniform-permutation hit probabilities and expected epoch query counts, together with
  genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 2)` for two deterministic claims in
  the appendix proof.
* `Papers.arxiv_2502_14648.uniformZeroChainComp`,
  `Papers.arxiv_2502_14648.uniformZeroChainCompGrad`,
  `Papers.arxiv_2502_14648.thm_lower_bound_deterministic`,
  `Papers.arxiv_2502_14648.thm_lower_bound_randomized`,
  `Papers.arxiv_2502_14648.nfgSvrg_lower_bound_oracle_calls`,
  `Papers.arxiv_2502_14648.nfgSarah_lower_bound_oracle_calls`:
  deterministic and randomized `Ω(L * Δ / ε^2)` component-gradient oracle lower bounds for any
  zero-respecting or Krylov/span first-order method, specialized to `No Full Grad SVRG` and
  `No Full Grad SARAH`.

## Source correspondence

From `aistats2026.tex` (`arXiv:2502.14648v2`):
* Section `\ref{sec:lower_bound_main}`, Theorem `\ref{thm:lower}`:
  `thm_lower_bound_deterministic`, `thm_lower_bound_randomized`.
* Appendix Section `\ref{sec:lower_bound}`, Proof of Theorem `\ref{thm:lower}`
  (including `\eqref{thlb:ineq1}`):
  `lowerBoundBlock`, `lowerBoundComp`, `lowerBoundCompGrad`, `hasLipschitzGrad_lowerBoundComp`,
  `lowerBoundComp_suboptimality_le`, `zeroChainProg_lowerBoundCompGrad_le_of_mod_ne`,
  `shuffling_hit_prob_eq_inv`, `shuffling_expected_queries_eq`,
  `norm_sq_finiteSumGrad_lowerBoundComp_ge_of_prog_lt`, `uniformZeroChainComp`,
  `uniformZeroChainCompGrad`.

## Formalization Notes

Two intermediate deterministic claims in the appendix proof of Theorem `\ref{thm:lower}`
(`aistats2026.tex`, lines 1451 and 1459 of `arXiv:2502.14648v2`)
do not hold literally as written:
1. Line 1451 writes `\text{prog}(\nabla f_i(x)) = \text{prog}(x) + 1` whenever
   `i = \text{prog}(x) \bmod n`. Because `\Psi(z) = 0` for `|z| \le 1/2`, when the leading nonzero
   coordinate has magnitude `\le C / 2` the active component gradient vanishes; the sharp general
   relation is `\le` (`zeroChainProg_lowerBoundCompGrad_le`), witnessed on `n = d = 2`, `L = 152`,
   `C = 1` by `lowerBoundComp_prog_eq_counterexample`, with equality at `x = 0`, `i = 0` proved in
   `zeroChainProg_lowerBoundCompGrad_zero_eq_one`.
2. Line 1459 deduces from the expected epoch hit count `(n + 1) / 2 \le n` that `T` shuffling
   oracle calls can change at most `T / n` coordinates of `x`. Under a favorable shuffling
   permutation (e.g. `\pi = \mathrm{id}`), `2` oracle calls on `n = d = 2`, `L = 152`, `C = 1`
   reach `\text{prog}(\hat{x}) = 2 > 2 / 2` (`lowerBoundComp_shuffling_two_calls_prog_two`).
   Theorem `\ref{thm:lower}` itself (`N_c = \Omega(L \Delta / \varepsilon^2)`) holds in full
   generality for all deterministic and randomized zero-respecting / Krylov first-order algorithms
   via the replicated zero-chain instance `uniformZeroChainComp`
   (`f_i(x) = (L C^2 / L_0) l(x / C)`), which matches the `n`-independent
   `\Omega(L \Delta / \varepsilon^2)` bound stated in Theorem `\ref{thm:lower}`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_14648

universe u

/-! ### Zero-respecting first-order transcripts and Algorithm 1 / 2 instantiations -/

section Transcripts

/-- An `N`-query transcript `(idx, x, xHat)` on `EuclideanSpace ℝ (Fin d)` is zero-respecting for
component gradients `g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` if every
nonzero coordinate of each query point `x t` (`t < N`) and of the output `xHat` appeared as a
nonzero coordinate in an earlier queried component gradient `g (idx r) (x r)`. -/
def IsZeroRespectingTranscript {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (idx : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d)) (N : ℕ) : Prop :=
  (∀ t < N, ∀ k : Fin d, x t k ≠ 0 → ∃ r < t, g (idx r) (x r) k ≠ 0) ∧
    (∀ k : Fin d, xHat k ≠ 0 → ∃ r < N, g (idx r) (x r) k ≠ 0)

/-- Defining formula for `IsZeroRespectingTranscript`. -/
theorem isZeroRespectingTranscript_def {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (idx : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    IsZeroRespectingTranscript g idx x xHat N =
      ((∀ t < N, ∀ k : Fin d, x t k ≠ 0 → ∃ r < t, g (idx r) (x r) k ≠ 0) ∧
        (∀ k : Fin d, xHat k ≠ 0 → ∃ r < N, g (idx r) (x r) k ≠ 0)) := by rfl

/-- Characterization of `IsZeroRespectingTranscript`. -/
@[simp]
theorem isZeroRespectingTranscript_iff {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (idx : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    IsZeroRespectingTranscript g idx x xHat N ↔
      (∀ t < N, ∀ k : Fin d, x t k ≠ 0 → ∃ r < t, g (idx r) (x r) k ≠ 0) ∧
        (∀ k : Fin d, xHat k ≠ 0 → ∃ r < N, g (idx r) (x r) k ≠ 0) := by rfl

private def coordZeroSubmodule (d : ℕ) (k : Fin d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {v | v k = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hv ⊢
    rw [hv, mul_zero]

private theorem exists_lt_coord_ne_zero_of_mem_span {n d m : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (idx : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Submodule.span ℝ (Set.range fun r : Fin m ↦ g (idx r.1) (x r.1)))
    {k : Fin d} (hvk : v k ≠ 0) :
    ∃ r < m, g (idx r) (x r) k ≠ 0 := by
  by_contra! hall
  have hle : Submodule.span ℝ (Set.range fun r : Fin m ↦ g (idx r.1) (x r.1)) ≤
      coordZeroSubmodule d k := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    exact hall r.1 r.2
  exact hvk (hle hv)

/-- Every Krylov/span first-order transcript on `EuclideanSpace ℝ (Fin d)` initialized at `0` is
zero-respecting. -/
theorem IsFirstOrderTranscriptFrom.isZeroRespectingTranscript {n d : ℕ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {idx : ℕ → Fin n} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {xHat : EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (htr : IsFirstOrderTranscriptFrom g 0 idx x xHat N) :
    IsZeroRespectingTranscript g idx x xHat N := by
  rw [isFirstOrderTranscriptFrom_iff] at htr
  refine ⟨fun t ht k hxk ↦ ?_, fun k hxHat ↦ ?_⟩
  · have hmem := htr.1 t ht
    rw [sub_zero] at hmem
    exact exists_lt_coord_ne_zero_of_mem_span g idx x hmem hxk
  · have hmem := htr.2
    rw [sub_zero] at hmem
    exact exists_lt_coord_ne_zero_of_mem_span g idx x hmem hxHat

/-- If every component gradient advances `zeroChainProg` by at most `1`, then any `N`-query
zero-respecting transcript satisfies `zeroChainProg d (x t) ≤ t` for all `t < N` and
`zeroChainProg d xHat ≤ N`. -/
theorem zeroChainProg_le_of_isZeroRespectingTranscript {n d : ℕ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin n, ∀ z : EuclideanSpace ℝ (Fin d),
      zeroChainProg d (g i z) ≤ zeroChainProg d z + 1)
    {idx : ℕ → Fin n} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {xHat : EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (htr : IsZeroRespectingTranscript g idx x xHat N) :
    (∀ t < N, zeroChainProg d (x t) ≤ t) ∧ zeroChainProg d xHat ≤ N := by
  rw [isZeroRespectingTranscript_iff] at htr
  have ht_prog : ∀ t < N, zeroChainProg d (x t) ≤ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rw [zeroChainProg_le_iff]
      intro k hk
      by_contra hxk
      obtain ⟨r, hrt, hgr⟩ := htr.1 t ht k hxk
      have hr_prog : zeroChainProg d (x r) ≤ r := ih r hrt (hrt.trans ht)
      have hstep : zeroChainProg d (g (idx r) (x r)) ≤ k.1 :=
        (hg (idx r) (x r)).trans (by omega)
      exact hgr (coord_eq_zero_of_zeroChainProg_le hstep)
  refine ⟨ht_prog, ?_⟩
  rw [zeroChainProg_le_iff]
  intro k hk
  by_contra hxHat
  obtain ⟨r, hrN, hgr⟩ := htr.2 k hxHat
  have hr_prog : zeroChainProg d (x r) ≤ r := ht_prog r hrN
  have hstep : zeroChainProg d (g (idx r) (x r)) ≤ k.1 :=
    (hg (idx r) (x r)).trans (by omega)
  exact hgr (coord_eq_zero_of_zeroChainProg_le hstep)

private theorem nfgSvrg_inner_validQueries {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H) (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ)
    {qs : List (Fin n × H)} (hval : ValidFirstOrderQueries g x₀ qs)
    (hω : nfgSvrgRef g γ x₀ π s - x₀ ∈ queryListSpan g qs)
    (hv : nfgSvrgApprox g γ x₀ π s ∈ queryListSpan g qs) :
    ∀ (t : ℕ) (ht : t ≤ n), ∃ qs' : List (Fin n × H),
      qs'.length = qs.length + 2 * t ∧
      ValidFirstOrderQueries g x₀ qs' ∧
      queryListSpan g qs ≤ queryListSpan g qs' ∧
      nfgSvrgPoint g γ x₀ π s t - x₀ ∈ queryListSpan g qs' ∧
      ∀ (r : ℕ) (hr : r < t),
        g (π s ⟨r, lt_of_lt_of_le hr ht⟩) (nfgSvrgPoint g γ x₀ π s r) ∈ queryListSpan g qs' := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨qs, by simp, hval, le_rfl, by rw [nfgSvrgPoint_zero]; exact hω,
      fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    have htn : t < n := Nat.lt_of_succ_le ht
    obtain ⟨qs_t, hlen, hval_t, hmono_t, hxt, hprev⟩ := ih htn.le
    let i : Fin n := π s ⟨t, htn⟩
    let xt : H := nfgSvrgPoint g γ x₀ π s t
    let ω : H := nfgSvrgRef g γ x₀ π s
    let qs₁ : List (Fin n × H) := qs_t ++ [(i, xt)]
    let qs₂ : List (Fin n × H) := qs₁ ++ [(i, ω)]
    have hval₁ : ValidFirstOrderQueries g x₀ qs₁ :=
      validFirstOrderQueries_append_singleton hval_t hxt i
    have hω₁ : ω - x₀ ∈ queryListSpan g qs₁ :=
      queryListSpan_le_append_left g qs_t _ (hmono_t hω)
    have hval₂ : ValidFirstOrderQueries g x₀ qs₂ :=
      validFirstOrderQueries_append_singleton hval₁ hω₁ i
    have hle₁₂ : queryListSpan g qs_t ≤ queryListSpan g qs₂ :=
      (queryListSpan_le_append_left g qs_t _).trans (queryListSpan_le_append_left g qs₁ _)
    have hmono₂ : queryListSpan g qs ≤ queryListSpan g qs₂ := hmono_t.trans hle₁₂
    have hg_xt : g i xt ∈ queryListSpan g qs₂ :=
      queryListSpan_le_append_left g qs₁ _
        (mem_queryListSpan_of_mem (p := (i, xt)) (by simp [qs₁]))
    have hg_ω : g i ω ∈ queryListSpan g qs₂ :=
      mem_queryListSpan_of_mem (p := (i, ω)) (by simp [qs₂])
    have hest : nfgSvrgGradEst g γ x₀ π s ⟨t, htn⟩ ∈ queryListSpan g qs₂ := by
      rw [nfgSvrgGradEst_def, nfgSvrgStepV_def]
      exact (queryListSpan g qs₂).add_mem
        ((queryListSpan g qs₂).sub_mem hg_xt hg_ω) (hmono₂ hv)
    have hxt_next : nfgSvrgPoint g γ x₀ π s (t + 1) - x₀ ∈ queryListSpan g qs₂ := by
      rw [nfgSvrgPoint_succ g γ x₀ π s htn, sub_right_comm]
      exact (queryListSpan g qs₂).sub_mem (hle₁₂ hxt)
        ((queryListSpan g qs₂).smul_mem γ hest)
    refine ⟨qs₂, ?_, hval₂, hmono₂, hxt_next, fun r hr ↦ ?_⟩
    · simp only [qs₂, qs₁, List.length_append, List.length_singleton, hlen]
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
      · exact hle₁₂ (hprev r hlt)
      · exact hg_xt

private theorem nfgSvrg_epoch_validQueries {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (S : ℕ) :
    ∃ qs : List (Fin n × H),
      qs.length = 2 * n * S ∧
      ValidFirstOrderQueries g x₀ qs ∧
      nfgSvrgRef g γ x₀ π S - x₀ ∈ queryListSpan g qs ∧
      nfgSvrgApprox g γ x₀ π S ∈ queryListSpan g qs := by
  induction S with
  | zero =>
    refine ⟨[], by simp, validFirstOrderQueries_nil g x₀, ?_, ?_⟩
    · rw [nfgSvrgRef_zero, sub_self]
      exact (queryListSpan g []).zero_mem
    · rw [nfgSvrgApprox_zero]
      exact (queryListSpan g []).zero_mem
  | succ s ih =>
    obtain ⟨qs, hlen, hval, hω, hv⟩ := ih
    obtain ⟨qs', hlen', hval', _, hx_end, hprev⟩ :=
      nfgSvrg_inner_validQueries g γ x₀ π s hval hω hv n le_rfl
    refine ⟨qs', by rw [hlen', hlen]; ring, hval', ?_, ?_⟩
    · simpa [nfgSvrgRef_succ] using hx_end
    · rw [nfgSvrgApprox_succ_eq_avg hn]
      exact (queryListSpan g qs').smul_mem _
        ((queryListSpan g qs').sum_mem fun r _ ↦ hprev r.1 r.2)

/-- Every epoch reference iterate `nfgSvrgRef g γ x₀ π S` of `No Full Grad SVRG` is generated by a
valid Krylov/span first-order transcript from `x₀` using `2 * n * S` component-gradient queries
(hence `nfgSvrgOracleCalls n S = 2 * n * (S + 1)` queries for `nfgSvrgRef g γ x₀ π (S + 1)`). -/
theorem nfgSvrg_exists_isFirstOrderTranscriptFrom {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (S : ℕ) :
    ∃ (idx : ℕ → Fin n) (x : ℕ → H),
      IsFirstOrderTranscriptFrom g x₀ idx x (nfgSvrgRef g γ x₀ π S) (2 * n * S) := by
  rw [exists_isFirstOrderTranscriptFrom_iff_validFirstOrderQueries hn]
  obtain ⟨qs, hlen, hval, hω, _⟩ := nfgSvrg_epoch_validQueries hn g γ x₀ π S
  exact ⟨qs, hlen, hval, hω⟩

/-- Every inner iterate `nfgSvrgPoint g γ x₀ π s t` (`t ≤ n`) of `No Full Grad SVRG` is generated
by a valid Krylov/span first-order transcript from `x₀` using `2 * n * s + 2 * t`
component-gradient queries. -/
theorem nfgSvrgPoint_exists_isFirstOrderTranscriptFrom {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) {t : ℕ} (ht : t ≤ n) :
    ∃ (idx : ℕ → Fin n) (x : ℕ → H),
      IsFirstOrderTranscriptFrom g x₀ idx x
        (nfgSvrgPoint g γ x₀ π s t) (2 * n * s + 2 * t) := by
  rw [exists_isFirstOrderTranscriptFrom_iff_validFirstOrderQueries hn]
  obtain ⟨qs, hlen, hval, hω, hv⟩ := nfgSvrg_epoch_validQueries hn g γ x₀ π s
  obtain ⟨qs', hlen', hval', _, hxt, _⟩ :=
    nfgSvrg_inner_validQueries g γ x₀ π s hval hω hv t ht
  exact ⟨qs', by rw [hlen', hlen], hval', hxt⟩

private theorem nfgSarah_inner_validQueries {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ)
    {qs : List (Fin n × H)} (hval : ValidFirstOrderQueries g x₀ qs)
    (hx : nfgSarahEpochX g γ π x₀ s - x₀ ∈ queryListSpan g qs)
    (hv : nfgSarahEpochV g γ π x₀ s ∈ queryListSpan g qs) :
    ∀ (t : ℕ) (ht : t ≤ n), ∃ qs' : List (Fin n × H),
      qs'.length = qs.length + 2 * t ∧
      ValidFirstOrderQueries g x₀ qs' ∧
      nfgSarahInnerX g γ π x₀ s t - x₀ ∈ queryListSpan g qs' ∧
      nfgSarahInnerX g γ π x₀ s (t + 1) - x₀ ∈ queryListSpan g qs' ∧
      nfgSarahInnerV g γ π x₀ s t ∈ queryListSpan g qs' ∧
      ∀ (r : ℕ) (hr : r < t),
        g (π s ⟨r, lt_of_lt_of_le hr ht⟩) (nfgSarahInnerX g γ π x₀ s (r + 1)) ∈
          queryListSpan g qs' := by
  intro t
  induction t with
  | zero =>
    intro _
    have hx1 : nfgSarahInnerX g γ π x₀ s 1 - x₀ ∈ queryListSpan g qs := by
      rw [nfgSarahInnerX_one, sub_right_comm]
      exact (queryListSpan g qs).sub_mem hx ((queryListSpan g qs).smul_mem γ hv)
    exact ⟨qs, by simp, hval, by rw [nfgSarahInnerX_zero]; exact hx, hx1,
      by rw [nfgSarahInnerV_zero]; exact hv, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    have htn : t < n := Nat.lt_of_succ_le ht
    obtain ⟨qs_t, hlen, hval_t, hxt, hxt1, hvt, hprev⟩ := ih htn.le
    let i : Fin n := π s ⟨t, htn⟩
    let xCurr : H := nfgSarahInnerX g γ π x₀ s (t + 1)
    let xPrev : H := nfgSarahInnerX g γ π x₀ s t
    let qs₁ : List (Fin n × H) := qs_t ++ [(i, xCurr)]
    let qs₂ : List (Fin n × H) := qs₁ ++ [(i, xPrev)]
    have hval₁ : ValidFirstOrderQueries g x₀ qs₁ :=
      validFirstOrderQueries_append_singleton hval_t hxt1 i
    have hval₂ : ValidFirstOrderQueries g x₀ qs₂ :=
      validFirstOrderQueries_append_singleton hval₁
        (queryListSpan_le_append_left g qs_t _ hxt) i
    have hle₁₂ : queryListSpan g qs_t ≤ queryListSpan g qs₂ :=
      (queryListSpan_le_append_left g qs_t _).trans (queryListSpan_le_append_left g qs₁ _)
    have hg_curr : g i xCurr ∈ queryListSpan g qs₂ :=
      queryListSpan_le_append_left g qs₁ _
        (mem_queryListSpan_of_mem (p := (i, xCurr)) (by simp [qs₁]))
    have hg_prev : g i xPrev ∈ queryListSpan g qs₂ :=
      mem_queryListSpan_of_mem (p := (i, xPrev)) (by simp [qs₂])
    have hvt_next : nfgSarahInnerV g γ π x₀ s (t + 1) ∈ queryListSpan g qs₂ := by
      rw [nfgSarahInnerV_succ g γ π x₀ s t htn]
      exact (queryListSpan g qs₂).add_mem (hle₁₂ hvt)
        ((queryListSpan g qs₂).smul_mem _
          ((queryListSpan g qs₂).sub_mem hg_curr hg_prev))
    have hxt2 : nfgSarahInnerX g γ π x₀ s (t + 2) - x₀ ∈ queryListSpan g qs₂ := by
      rw [nfgSarahInnerX_succ_of_le g γ π x₀ s (t + 1) ht, sub_right_comm]
      exact (queryListSpan g qs₂).sub_mem (hle₁₂ hxt1)
        ((queryListSpan g qs₂).smul_mem γ hvt_next)
    refine ⟨qs₂, ?_, hval₂, hle₁₂ hxt1, hxt2, hvt_next, fun r hr ↦ ?_⟩
    · simp only [qs₂, qs₁, List.length_append, List.length_singleton, hlen]
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | rfl
      · exact hle₁₂ (hprev r hlt)
      · exact hg_curr

/-- Every outer iterate `nfgSarahEpochX g γ π x₀ (S + 1)` of `No Full Grad SARAH` is generated by
a valid Krylov/span first-order transcript from `x₀` using `n + 2 * n * S` component-gradient
queries (`n` component queries at `x₀` in epoch `0` plus `2 * n` component queries in each epoch
`1, …, S`). -/
theorem nfgSarah_exists_isFirstOrderTranscriptFrom {H : Type*} [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (S : ℕ) :
    ∃ (idx : ℕ → Fin n) (x : ℕ → H),
      IsFirstOrderTranscriptFrom g x₀ idx x
        (nfgSarahEpochX g γ π x₀ (S + 1)) (n + 2 * n * S) := by
  rw [exists_isFirstOrderTranscriptFrom_iff_validFirstOrderQueries hn]
  suffices h : ∃ qs : List (Fin n × H),
      qs.length = n + 2 * n * S ∧
      ValidFirstOrderQueries g x₀ qs ∧
      nfgSarahEpochX g γ π x₀ (S + 1) - x₀ ∈ queryListSpan g qs ∧
      nfgSarahEpochV g γ π x₀ (S + 1) ∈ queryListSpan g qs by
    obtain ⟨qs, hlen, hval, hx, _⟩ := h
    exact ⟨qs, hlen, hval, hx⟩
  induction S with
  | zero =>
    let qs₀ : List (Fin n × H) := [] ++ List.ofFn (fun i : Fin n ↦ (i, x₀))
    have hval₀ : ValidFirstOrderQueries g x₀ qs₀ :=
      validFirstOrderQueries_append_ofFn_const (validFirstOrderQueries_nil g x₀) (by simp) id
    refine ⟨qs₀, by simp [qs₀], hval₀, ?_, ?_⟩
    · rw [nfgSarahEpochX_one, sub_self]
      exact (queryListSpan g qs₀).zero_mem
    · rw [nfgSarahEpochV_one hn, TauCeti.finiteSumGrad_def]
      refine (queryListSpan g qs₀).smul_mem _ ((queryListSpan g qs₀).sum_mem fun i _ ↦ ?_)
      exact mem_queryListSpan_of_mem (p := (i, x₀)) (by simp [qs₀])
  | succ s ih =>
    obtain ⟨qs, hlen, hval, hx, hv⟩ := ih
    obtain ⟨qs', hlen', hval', _, hx_end, _, hprev⟩ :=
      nfgSarah_inner_validQueries g γ π x₀ (s + 1) hval hx hv n le_rfl
    refine ⟨qs', by rw [hlen', hlen]; ring, hval', ?_, ?_⟩
    · exact nfgSarahEpochX_succ g γ π x₀ (s + 1) ▸ hx_end
    · rw [nfgSarahEpochV_succ hn]
      exact (queryListSpan g qs').smul_mem _
        ((queryListSpan g qs').sum_mem fun r _ ↦ hprev r.1 r.2)

end Transcripts

/-! ### Block-partitioned zero-chain finite-sum problem -/

section BlockPartitionedZeroChain

/-- Residue-class coordinate block `{j : Fin d | j.1 % n = i.1}` assigned to component `i : Fin n`
in the finite-sum zero-chain decomposition. -/
def lowerBoundBlock (n d : ℕ) (i : Fin n) : Finset (Fin d) :=
  Finset.univ.filter (fun j : Fin d ↦ j.1 % n = i.1)

/-- Defining formula for `lowerBoundBlock`. -/
theorem lowerBoundBlock_def (n d : ℕ) (i : Fin n) :
    lowerBoundBlock n d i = Finset.univ.filter (fun j : Fin d ↦ j.1 % n = i.1) := by rfl

/-- Membership characterization for `lowerBoundBlock`. -/
@[simp]
theorem mem_lowerBoundBlock {n d : ℕ} {i : Fin n} {j : Fin d} :
    j ∈ lowerBoundBlock n d i ↔ j.1 % n = i.1 := by
  simp [lowerBoundBlock_def]

/-- Partitioning `Fin d` into the residue-class blocks `lowerBoundBlock n d i` (`0 < n`) preserves
sums over `Fin d`. -/
theorem sum_lowerBoundBlock {M : Type*} [AddCommMonoid M] {n d : ℕ} (hn : 0 < n)
    (φ : Fin d → M) :
    ∑ i : Fin n, ∑ j ∈ lowerBoundBlock n d i, φ j = ∑ j : Fin d, φ j := by
  let modIdx : Fin d → Fin n := fun j ↦ ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d)))
    (t := (Finset.univ : Finset (Fin n))) (g := modIdx) (fun _ _ ↦ Finset.mem_univ _) φ
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hfib
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [modIdx, Fin.ext_iff]

/-- Scaled residue-block component objective
`f_i(x) = (L * C ^ 2 / 152) * ∑_{j ≡ i (mod n)} l_j(x / C)`. -/
def lowerBoundComp (n d : ℕ) (L C : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (L * C ^ 2 / 152) * ∑ j ∈ lowerBoundBlock n d i, zeroChainComp d j.1 (C⁻¹ • x)

/-- Defining formula for `lowerBoundComp`. -/
theorem lowerBoundComp_def (n d : ℕ) (L C : ℝ) (i : Fin n) :
    lowerBoundComp n d L C i = fun x ↦
      (L * C ^ 2 / 152) * ∑ j ∈ lowerBoundBlock n d i, zeroChainComp d j.1 (C⁻¹ • x) := by rfl

/-- Pointwise evaluation of `lowerBoundComp`. -/
@[simp]
theorem lowerBoundComp_apply (n d : ℕ) (L C : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    lowerBoundComp n d L C i x =
      (L * C ^ 2 / 152) * ∑ j ∈ lowerBoundBlock n d i, zeroChainComp d j.1 (C⁻¹ • x) := by rfl

/-- Explicit Euclidean gradient
`∇ f_i(x) = (L * C / 152) • ∑_{j ≡ i (mod n)} ∇ l_j(x / C)` of `lowerBoundComp`. -/
def lowerBoundCompGrad (n d : ℕ) (L C : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (L * C / 152) • ∑ j ∈ lowerBoundBlock n d i, zeroChainCompGrad d j.1 (C⁻¹ • x)

/-- Defining formula for `lowerBoundCompGrad`. -/
theorem lowerBoundCompGrad_def (n d : ℕ) (L C : ℝ) (i : Fin n) :
    lowerBoundCompGrad n d L C i = fun x ↦
      (L * C / 152) • ∑ j ∈ lowerBoundBlock n d i, zeroChainCompGrad d j.1 (C⁻¹ • x) := by rfl

/-- Pointwise evaluation of `lowerBoundCompGrad`. -/
@[simp]
theorem lowerBoundCompGrad_apply (n d : ℕ) (L C : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    lowerBoundCompGrad n d L C i x =
      (L * C / 152) • ∑ j ∈ lowerBoundBlock n d i, zeroChainCompGrad d j.1 (C⁻¹ • x) := by rfl

private theorem hasLipschitzGrad_rescaled_152 {d : ℕ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : TauCeti.HasLipschitzGrad 152 Φ G) :
    TauCeti.HasLipschitzGrad L
      (fun x ↦ (L * C ^ 2 / 152) * Φ (C⁻¹ • x))
      (fun x ↦ (L * C / 152) • G (C⁻¹ • x)) := by
  rw [TauCeti.hasLipschitzGrad_iff] at hΦ ⊢
  refine ⟨hL.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let scaleCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      C⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    have hcomp := ((hΦ.2.1 (C⁻¹ • x)).comp x scaleCLM.hasFDerivAt).const_mul (L * C ^ 2 / 152)
    refine hcomp.congr_fderiv ?_
    ext v
    change (L * C ^ 2 / 152) * ⟪G (C⁻¹ • x), C⁻¹ • v⟫ = ⟪(L * C / 152) • G (C⁻¹ • x), v⟫
    rw [real_inner_smul_right, real_inner_smul_left]
    field_simp [hC.ne']
  · have hscale_pos : 0 ≤ L * C / 152 := by positivity
    have hC_inv : 0 ≤ C⁻¹ := inv_nonneg.2 hC.le
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hscale_pos]
    have hlip := hΦ.2.2 (C⁻¹ • x) (C⁻¹ • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hC_inv] at hlip
    calc
      (L * C / 152) * ‖G (C⁻¹ • x) - G (C⁻¹ • y)‖ ≤
          (L * C / 152) * (152 * (C⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hlip hscale_pos
      _ = L * ‖x - y‖ := by
        field_simp [hC.ne']

/-- Every residue-block component `lowerBoundComp n d L C i` (`0 < L`, `0 < C`) is globally
`L`-smooth with gradient `lowerBoundCompGrad n d L C i`. -/
theorem hasLipschitzGrad_lowerBoundComp {n d : ℕ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (i : Fin n) :
    TauCeti.HasLipschitzGrad L (lowerBoundComp n d L C i) (lowerBoundCompGrad n d L C i) :=
  hasLipschitzGrad_rescaled_152 hL hC
    (hasLipschitzGrad_sum_zeroChainComp d (lowerBoundBlock n d i))

/-- Finite-sum objective identity `f(x) = (L * C ^ 2 / (n * 152)) * l(x / C)` for
`lowerBoundComp` (`0 < n`). -/
theorem finiteSumObj_lowerBoundComp {n d : ℕ} (hn : 0 < n) (L C : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.finiteSumObj (lowerBoundComp n d L C) x =
      (L * C ^ 2 / (n * 152)) * zeroChain d (C⁻¹ • x) := by
  rw [TauCeti.finiteSumObj_def]
  simp only [lowerBoundComp_apply, ← Finset.mul_sum]
  rw [sum_lowerBoundBlock hn, ← zeroChain_def]
  ring

/-- Finite-sum gradient identity `∇ f(x) = (L * C / (n * 152)) • ∇ l(x / C)` for
`lowerBoundCompGrad` (`0 < n`). -/
theorem finiteSumGrad_lowerBoundComp {n d : ℕ} (hn : 0 < n) (L C : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.finiteSumGrad (lowerBoundCompGrad n d L C) x =
      (L * C / (n * 152)) • zeroChainGrad d (C⁻¹ • x) := by
  rw [TauCeti.finiteSumGrad_def]
  simp only [lowerBoundCompGrad_apply, ← Finset.smul_sum]
  rw [sum_lowerBoundBlock hn, ← zeroChainGrad_def, smul_smul]
  congr 1
  ring

/-- For `0 < n`, `0 < L`, and `0 < C`, the finite-sum objective
`TauCeti.finiteSumObj (lowerBoundComp n d L C)` is bounded below on `EuclideanSpace ℝ (Fin d)`. -/
theorem bddBelow_range_lowerBoundComp {n d : ℕ} (hn : 0 < n) {L C : ℝ}
    (hL : 0 < L) (hC : 0 < C) :
    BddBelow (Set.range (TauCeti.finiteSumObj (lowerBoundComp n d L C))) := by
  have hc_nn : 0 ≤ L * C ^ 2 / (n * 152) := by positivity
  refine ⟨(L * C ^ 2 / (n * 152)) * (zeroChain d 0 - 12 * (d : ℝ)), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [finiteSumObj_lowerBoundComp hn]
  exact mul_le_mul_of_nonneg_left (by linarith [zeroChain_zero_sub_le d (C⁻¹ • x)]) hc_nn

/-- Suboptimality upper bound
`f(0) - inf_x f(x) ≤ L * C ^ 2 * 12 * d / (n * 152)` for `lowerBoundComp`
(`0 < n`, `0 < L`, `0 < C`). -/
theorem lowerBoundComp_suboptimality_le {n d : ℕ} (hn : 0 < n) {L C : ℝ}
    (hL : 0 < L) (hC : 0 < C) :
    TauCeti.finiteSumObj (lowerBoundComp n d L C) 0 -
        sInf (Set.range (TauCeti.finiteSumObj (lowerBoundComp n d L C))) ≤
      L * C ^ 2 * 12 * d / (n * 152) := by
  have hc_nn : 0 ≤ L * C ^ 2 / (n * 152) := by positivity
  suffices hle :
      TauCeti.finiteSumObj (lowerBoundComp n d L C) 0 - L * C ^ 2 * 12 * d / (n * 152) ≤
        sInf (Set.range (TauCeti.finiteSumObj (lowerBoundComp n d L C))) by
    linarith
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  rw [finiteSumObj_lowerBoundComp hn L C 0, finiteSumObj_lowerBoundComp hn L C x, smul_zero]
  have hdiff :
      (L * C ^ 2 / (n * 152)) * (zeroChain d 0 - zeroChain d (C⁻¹ • x)) ≤
        (L * C ^ 2 / (n * 152)) * (12 * (d : ℝ)) :=
    mul_le_mul_of_nonneg_left (zeroChain_zero_sub_le d (C⁻¹ • x)) hc_nn
  linarith [show (L * C ^ 2 / (n * 152)) * (12 * (d : ℝ)) =
      L * C ^ 2 * 12 * d / (n * 152) by ring]

private theorem zeroChainProg_smul_le {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    zeroChainProg d (c • v) ≤ zeroChainProg d v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [zeroChainProg_smul hc]

/-- Every block component gradient `lowerBoundCompGrad n d L C i x` increases `zeroChainProg` by
at most `1`. -/
theorem zeroChainProg_lowerBoundCompGrad_le {n d : ℕ} (L C : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainProg d (lowerBoundCompGrad n d L C i x) ≤ zeroChainProg d x + 1 := by
  rw [lowerBoundCompGrad_apply]
  refine (zeroChainProg_smul_le _ _).trans ?_
  exact (zeroChainProg_sum_zeroChainCompGrad_le (C⁻¹ • x) (lowerBoundBlock n d i)).trans
    (Nat.add_le_add_right (zeroChainProg_smul_le C⁻¹ x) 1)

/-- When `0 < C` and `i.1 ≠ zeroChainProg d x % n`, the `i`-th block gradient
`lowerBoundCompGrad n d L C i x` cannot advance `zeroChainProg` beyond `zeroChainProg d x`. -/
theorem zeroChainProg_lowerBoundCompGrad_le_of_mod_ne {n d : ℕ} {C : ℝ} (L : ℝ) (hC : 0 < C)
    {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} (hi : i.1 ≠ zeroChainProg d x % n) :
    zeroChainProg d (lowerBoundCompGrad n d L C i x) ≤ zeroChainProg d x := by
  have hCinv : C⁻¹ ≠ 0 := inv_ne_zero hC.ne'
  have hprog_eq : zeroChainProg d (C⁻¹ • x) = zeroChainProg d x := zeroChainProg_smul hCinv x
  rw [lowerBoundCompGrad_apply]
  refine (zeroChainProg_smul_le _ _).trans ?_
  refine (zeroChainProg_sum_zeroChainCompGrad_le_of_notMem (C⁻¹ • x) (lowerBoundBlock n d i)
    fun _ ↦ ?_).trans_eq hprog_eq
  rw [mem_lowerBoundBlock]
  simpa [hprog_eq] using hi.symm

/-- At `x = 0`, the `0`-th block gradient `lowerBoundCompGrad n d L C i 0` (`i.1 = 0`, `0 < d`,
`0 < L`, `0 < C`) achieves exact unit progress `zeroChainProg d (lowerBoundCompGrad n d L C i 0)
= 1`. -/
theorem zeroChainProg_lowerBoundCompGrad_zero_eq_one {n d : ℕ} (hd : 0 < d) {L C : ℝ}
    (hL : 0 < L) (hC : 0 < C) {i : Fin n} (hi : i.1 = 0) :
    zeroChainProg d (lowerBoundCompGrad n d L C i 0) = 1 := by
  have hle : zeroChainProg d (lowerBoundCompGrad n d L C i 0) ≤ 1 := by
    simpa using zeroChainProg_lowerBoundCompGrad_le L C i 0
  have hpos : ¬ zeroChainProg d (lowerBoundCompGrad n d L C i 0) ≤ 0 := by
    rw [zeroChainProg_le_iff]
    push Not
    refine ⟨⟨0, hd⟩, Nat.zero_le _, ?_⟩
    rw [lowerBoundCompGrad_apply, smul_zero, PiLp.smul_apply, smul_eq_mul]
    have hsum_eq : (∑ j ∈ lowerBoundBlock n d i, zeroChainCompGrad d j.1 0) =
        zeroChainCompGrad d 0 0 := by
      have hmem0 : (⟨0, hd⟩ : Fin d) ∈ lowerBoundBlock n d i := by
        simp [hi]
      rw [← Finset.add_sum_erase _ _ hmem0]
      have herase : ∑ j ∈ (lowerBoundBlock n d i).erase ⟨0, hd⟩,
          zeroChainCompGrad d j.1 0 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjne : j ≠ ⟨0, hd⟩ := (Finset.mem_erase.1 hj).1
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hjne (Fin.ext h0)
        exact zeroChainCompGrad_eq_zero_of_zeroChainProg_lt j (by simpa using hjpos)
      simp [herase]
    rw [hsum_eq, zeroChainCompGrad_coord]
    simp only [↓reduceIte, zeroChainPsi_one, neg_mul, one_mul, PiLp.zero_apply]
    exact mul_ne_zero (by positivity) (neg_ne_zero.2 (zeroChainPhiDeriv_pos 0).ne')
  omega

/-- Whenever `zeroChainProg d x < d` (`0 < n`, `0 < d`, `0 < L`, `0 < C`), the full gradient of
`lowerBoundComp` satisfies
`(L * C / (n * 152)) ^ 2 ≤ ‖TauCeti.finiteSumGrad (lowerBoundCompGrad n d L C) x‖ ^ 2`. -/
theorem norm_sq_finiteSumGrad_lowerBoundComp_ge_of_prog_lt {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {L C : ℝ} (hL : 0 < L) (hC : 0 < C) {x : EuclideanSpace ℝ (Fin d)}
    (hprog : zeroChainProg d x < d) :
    (L * C / (n * 152)) ^ 2 ≤
      ‖TauCeti.finiteSumGrad (lowerBoundCompGrad n d L C) x‖ ^ 2 := by
  have hprog' : zeroChainProg d (C⁻¹ • x) < d := by
    rwa [zeroChainProg_smul (inv_ne_zero hC.ne')]
  have hlast := last_coord_eq_zero_of_zeroChainProg_lt hd hprog'
  have hnorm1 := one_le_norm_zeroChainGrad_norm_of_last_eq_zero hd hlast
  have hcoeff_pos : 0 < L * C / (n * 152) := by positivity
  have hnorm_ge : L * C / (n * 152) ≤
      ‖TauCeti.finiteSumGrad (lowerBoundCompGrad n d L C) x‖ := by
    rw [finiteSumGrad_lowerBoundComp hn, norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
    exact le_mul_of_one_le_right hcoeff_pos.le hnorm1
  exact pow_le_pow_left₀ hcoeff_pos.le hnorm_ge 2

end BlockPartitionedZeroChain

/-! ### Shuffling combinatorics and genuine-carrier counterexamples -/

section ShufflingAndCounterexamples

private theorem card_filter_perm_apply_eq {n : ℕ} (t i₁ i₂ : Fin n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₁)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₂)).card := by
  refine Finset.card_bij (fun π _ ↦ Equiv.swap i₁ i₂ * π) ?_ ?_ ?_
  · intro π hπ
    have hπt : π t = i₁ := (Finset.mem_filter.1 hπ).2
    simp [Equiv.Perm.mul_apply, hπt]
  · intro π₁ _ π₂ _ hmul
    exact mul_left_cancel hmul
  · intro σ hσ
    have hσt : σ t = i₂ := (Finset.mem_filter.1 hσ).2
    refine ⟨Equiv.swap i₁ i₂ * σ, ?_, ?_⟩
    · simp [Equiv.Perm.mul_apply, hσt]
    · ext k
      simp

/-- Under a uniformly random permutation `π : Equiv.Perm (Fin n)` (`0 < n`), the probability that
inner step `t : Fin n` selects target component `i₀ : Fin n` is `1 / n`. -/
theorem shuffling_hit_prob_eq_inv {n : ℕ} (t i₀ : Fin n) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₀)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      1 / (n : ℝ) := by
  have hn : 0 < n := Fin.pos t
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := (Nat.cast_pos.2 hcard_pos).ne'
  have hpart : Fintype.card (Equiv.Perm (Fin n)) =
      n * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₀)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n)))
      (f := fun π : Equiv.Perm (Fin n) ↦ π t) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hfib
    rw [hfib, Finset.sum_congr rfl fun i _ ↦ card_filter_perm_apply_eq t i i₀]
    simp
  have hpart_real : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (n : ℝ) * ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₀)).card : ℝ) := by
    exact_mod_cast hpart
  rw [div_eq_div_iff hcard_ne hn_ne, hpart_real]
  ring

private theorem sum_range_add_one_eq (m : ℕ) :
    ∑ r ∈ Finset.range m, ((r : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_Icc_one_cast_eq (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ih, Nat.cast_succ]
    ring

/-- Expected 1-based position `(π.symm i₀).1 + 1` of any target index `i₀ : Fin n` under a
uniformly random permutation `π : Equiv.Perm (Fin n)`: equals `∑_{k=1}^n k / n = (n + 1) / 2 ≤ n`.
-/
theorem shuffling_expected_queries_eq {n : ℕ} (i₀ : Fin n) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n), (((π.symm i₀).1 : ℝ) + 1) =
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (n : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (n : ℝ) = ((n : ℝ) + 1) / 2 ∧
      ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
  have hn : 0 < n := Fin.pos i₀
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := (Finset.univ : Finset (Fin n)))
    (g := fun π : Equiv.Perm (Fin n) ↦ π.symm i₀) (fun _ _ ↦ Finset.mem_univ _)
    (fun π : Equiv.Perm (Fin n) ↦ (((π.symm i₀).1 : ℝ) + 1))).symm
  have hinner : ∀ t : Fin n,
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.symm i₀ = t),
          (((π.symm i₀).1 : ℝ) + 1) =
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₀)).card : ℝ) *
          ((t.1 : ℝ) + 1) := by
    intro t
    have hcongr : (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.symm i₀ = t),
          (((π.symm i₀).1 : ℝ) + 1)) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.symm i₀ = t),
          ((t.1 : ℝ) + 1) :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.1 hπ).2]
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.symm i₀ = t) =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π t = i₀ := by
      ext π
      rw [Finset.mem_filter, Finset.mem_filter, Equiv.symm_apply_eq, eq_comm]
    rw [hcongr, hfilt, Finset.sum_const, nsmul_eq_mul]
  have havg : (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (((π.symm i₀).1 : ℝ) + 1) =
      ((n : ℝ) + 1) / 2 := by
    rw [hfib, Finset.sum_congr rfl fun t _ ↦ hinner t, Finset.mul_sum]
    have hterm : ∀ t : Fin n,
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          (((Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₀)).card : ℝ) *
            ((t.1 : ℝ) + 1)) = ((t.1 : ℝ) + 1) / (n : ℝ) := by
      intro t
      have hprob := shuffling_hit_prob_eq_inv t i₀
      calc
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
            (((Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₀)).card : ℝ) *
              ((t.1 : ℝ) + 1)) =
            (((Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π t = i₀)).card : ℝ) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) * ((t.1 : ℝ) + 1) := by ring
        _ = (1 / (n : ℝ)) * ((t.1 : ℝ) + 1) := by rw [hprob]
        _ = ((t.1 : ℝ) + 1) / (n : ℝ) := by ring
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t,
      Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ((r : ℝ) + 1) / (n : ℝ)) n]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_range_add_one_eq]
    field_simp [hn_ne]
  have hicc : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (n : ℝ) = ((n : ℝ) + 1) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_Icc_one_cast_eq]
    field_simp [hn_ne]
  have hle : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    linarith
  exact ⟨havg.trans hicc.symm, hicc, hle⟩

/-- **Genuine-carrier counterexample** (`n = 2`, `d = 2`, `L = 152`, `C = 1`): at
`x = EuclideanSpace.single 0 (1 / 4 : ℝ)`, we have `zeroChainProg 2 x = 1` and
`(1 : Fin 2).1 = zeroChainProg 2 x % 2`, yet `lowerBoundCompGrad 2 2 152 1 1 x = 0`, so
`zeroChainProg 2 (lowerBoundCompGrad 2 2 152 1 1 x) = 0 < zeroChainProg 2 x + 1`. -/
theorem lowerBoundComp_prog_eq_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 4 : ℝ)
    (∀ i : Fin 2,
      TauCeti.HasLipschitzGrad 152 (lowerBoundComp 2 2 152 1 i)
        (lowerBoundCompGrad 2 2 152 1 i)) ∧
      zeroChainProg 2 x = 1 ∧
      (1 : Fin 2).1 = zeroChainProg 2 x % 2 ∧
      lowerBoundCompGrad 2 2 152 1 1 x = 0 ∧
      zeroChainProg 2 (lowerBoundCompGrad 2 2 152 1 1 x) < zeroChainProg 2 x + 1 := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 4 : ℝ)
  have hsmooth : ∀ i : Fin 2,
      TauCeti.HasLipschitzGrad 152 (lowerBoundComp 2 2 152 1 i)
        (lowerBoundCompGrad 2 2 152 1 i) :=
    hasLipschitzGrad_lowerBoundComp (by norm_num) zero_lt_one
  have hx_prog : zeroChainProg 2 x = 1 := by
    have hle : zeroChainProg 2 x ≤ 1 := by
      rw [zeroChainProg_le_iff]
      intro k hk
      have hk1 : k = 1 := Fin.ext (by omega)
      subst hk1
      simp [x]
    have hgt : ¬ zeroChainProg 2 x ≤ 0 := by
      rw [zeroChainProg_le_iff]
      push Not
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp [x]
    omega
  have hblk1 : lowerBoundBlock 2 2 1 = {1} := by
    ext j
    fin_cases j <;> simp
  have hgrad0 : lowerBoundCompGrad 2 2 152 1 1 x = 0 := by
    rw [lowerBoundCompGrad_apply, hblk1, Finset.sum_singleton]
    have hx0 : x 0 = 1 / 4 := by simp [x]
    ext k
    simp only [inv_one, one_smul, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Fin.val_one]
    rw [zeroChainCompGrad_coord]
    fin_cases k
    · simp only [Fin.mk_zero, one_ne_zero, ↓reduceIte, zero_add, Nat.one_lt_ofNat,
        and_self, ↓reduceDIte, hx0, zeroChainPsiDeriv_of_le (z := -(1 / 4 : ℝ)) (by norm_num),
        zeroChainPsiDeriv_of_le (z := (1 / 4 : ℝ)) (by norm_num)]
      ring
    · simp only [Fin.mk_one, Fin.val_one, ↓reduceIte, one_ne_zero, Nat.sub_self,
        show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hx0,
        zeroChainPsi_of_le (z := -(1 / 4 : ℝ)) (by norm_num),
        zeroChainPsi_of_le (z := (1 / 4 : ℝ)) (by norm_num)]
      ring
  refine ⟨hsmooth, hx_prog, ?_, hgrad0, ?_⟩
  · rw [hx_prog]
    rfl
  · rw [hgrad0, hx_prog, zeroChainProg_zero]
    omega

/-- **Genuine-carrier counterexample** (`n = 2`, `d = 2`, `L = 152`, `C = 1`): under the shuffling
permutation `π₀ = Equiv.refl (Fin 2)`, `2` sequential component-gradient queries from `0` produce
an output `xHat` satisfying `IsFirstOrderTranscriptFrom (lowerBoundCompGrad 2 2 152 1) 0 ... 2`
with `zeroChainProg 2 xHat = 2 > 2 / 2`, disproving the literal deterministic bound `T / n` on the
number of modified coordinates after `T` shuffling oracle calls. -/
theorem lowerBoundComp_shuffling_two_calls_prog_two :
    let g := lowerBoundCompGrad 2 2 152 1
    let π₀ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let idx : ℕ → Fin 2 := fun t ↦ if h : t < 2 then π₀ ⟨t, h⟩ else 0
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t = 0 then 0 else -g (π₀ 0) 0
    let xHat : EuclideanSpace ℝ (Fin 2) := x 1 - g (π₀ 1) (x 1)
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 152 (lowerBoundComp 2 2 152 1 i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj (lowerBoundComp 2 2 152 1))) ∧
      IsFirstOrderTranscriptFrom g 0 idx x xHat 2 ∧
      zeroChainProg 2 xHat = 2 ∧
      2 / 2 < zeroChainProg 2 xHat := by
  dsimp only
  set g := lowerBoundCompGrad 2 2 152 1
  set π₀ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  set idx : ℕ → Fin 2 := fun t ↦ if h : t < 2 then π₀ ⟨t, h⟩ else 0
  set x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then 0 else -g (π₀ 0) 0
  set xHat : EuclideanSpace ℝ (Fin 2) := x 1 - g (π₀ 1) (x 1)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 152 (lowerBoundComp 2 2 152 1 i) (g i) :=
    hasLipschitzGrad_lowerBoundComp (by norm_num) zero_lt_one
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj (lowerBoundComp 2 2 152 1))) :=
    bddBelow_range_lowerBoundComp (by omega) (by norm_num) zero_lt_one
  have htr : IsFirstOrderTranscriptFrom g 0 idx x xHat 2 := by
    rw [isFirstOrderTranscriptFrom_iff]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · interval_cases t
      · simp [x]
      · have hmem0 : g (idx 0) (x 0) ∈
            Submodule.span ℝ (Set.range fun r : Fin 1 ↦ g (idx r.1) (x r.1)) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hx1 : x 1 - 0 = -g (idx 0) (x 0) := by simp [x, idx, π₀]
        rw [hx1]
        exact neg_mem hmem0
    · have hmem0 : g (idx 0) (x 0) ∈
          Submodule.span ℝ (Set.range fun r : Fin 2 ↦ g (idx r.1) (x r.1)) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hmem1 : g (idx 1) (x 1) ∈
          Submodule.span ℝ (Set.range fun r : Fin 2 ↦ g (idx r.1) (x r.1)) :=
        Submodule.subset_span ⟨1, rfl⟩
      have hxHat_eq : xHat - 0 = -g (idx 0) (x 0) - g (idx 1) (x 1) := by
        simp [xHat, x, idx, π₀]
      rw [hxHat_eq]
      exact sub_mem (neg_mem hmem0) hmem1
  have hblk0 : lowerBoundBlock 2 2 0 = {0} := by ext j; fin_cases j <;> simp
  have hblk1 : lowerBoundBlock 2 2 1 = {1} := by ext j; fin_cases j <;> simp
  have hx1_coord0 : (1 : ℝ) < x 1 0 := by
    have hg0 : g 0 0 0 = -zeroChainPhiDeriv 0 := by
      simp only [g, lowerBoundCompGrad_apply, hblk0, Finset.sum_singleton, inv_one, smul_zero,
        PiLp.smul_apply, smul_eq_mul]
      rw [zeroChainCompGrad_coord]
      simp [zeroChainPsi_one]
    have hx10 : x 1 0 = zeroChainPhiDeriv 0 := by
      simp [x, π₀, hg0]
    rw [hx10]
    exact one_lt_zeroChainPhiDeriv_of_abs_lt_one (by norm_num)
  have hx1_coord1 : x 1 1 = 0 := by
    have hg01 : g 0 0 1 = 0 := by
      simp only [g, lowerBoundCompGrad_apply, hblk0, Finset.sum_singleton, inv_one, smul_zero,
        PiLp.smul_apply, smul_eq_mul]
      rw [zeroChainCompGrad_coord]
      simp
    simp [x, π₀, hg01]
  have hxHat_coord1_pos : 0 < xHat 1 := by
    have hg11 : g 1 (x 1) 1 = -zeroChainPsi (x 1 0) * zeroChainPhiDeriv 0 := by
      simp only [g, lowerBoundCompGrad_apply, hblk1, Finset.sum_singleton, inv_one, one_smul,
        PiLp.smul_apply, smul_eq_mul]
      rw [zeroChainCompGrad_coord]
      simp only [Fin.val_one, ↓reduceIte, one_ne_zero, Nat.sub_self,
        show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hx1_coord1, neg_zero,
        zeroChainPsi_of_le (z := -(x 1 0)) (by linarith)]
      ring
    have hxHat1 : xHat 1 = zeroChainPsi (x 1 0) * zeroChainPhiDeriv 0 := by
      simp [xHat, π₀, hx1_coord1, hg11]
    rw [hxHat1]
    exact mul_pos (zeroChainPsi_pos_iff.2 (by linarith)) (zeroChainPhiDeriv_pos 0)
  have hprog2 : zeroChainProg 2 xHat = 2 := by
    have hle2 : zeroChainProg 2 xHat ≤ 2 := zeroChainProg_le 2 xHat
    have hgt1 : ¬ zeroChainProg 2 xHat ≤ 1 := by
      rw [zeroChainProg_le_iff]
      push Not
      exact ⟨1, le_rfl, hxHat_coord1_pos.ne'⟩
    omega
  refine ⟨hsmooth, hbdd, htr, hprog2, ?_⟩
  rw [hprog2]
  omega

end ShufflingAndCounterexamples

/-! ### Deterministic and randomized `Ω(L * Δ / ε^2)` first-order oracle lower bounds -/

section LowerBoundTheorems

/-- Replicated scaled Arjevani–Carmon zero-chain finite-sum problem
`f_i(x) = (L * C ^ 2 / 152) * l(x / C)`. -/
def uniformZeroChainComp (n d : ℕ) (L C : ℝ) : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun _ x ↦ (L * C ^ 2 / 152) * zeroChain d (C⁻¹ • x)

/-- Defining formula for `uniformZeroChainComp`. -/
theorem uniformZeroChainComp_def (n d : ℕ) (L C : ℝ) :
    uniformZeroChainComp n d L C =
      fun _ x ↦ (L * C ^ 2 / 152) * zeroChain d (C⁻¹ • x) := by rfl

/-- Pointwise evaluation of `uniformZeroChainComp`. -/
@[simp]
theorem uniformZeroChainComp_apply (n d : ℕ) (L C : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    uniformZeroChainComp n d L C i x = (L * C ^ 2 / 152) * zeroChain d (C⁻¹ • x) := by rfl

/-- Explicit Euclidean component gradient
`∇ f_i(x) = (L * C / 152) • ∇ l(x / C)` for `uniformZeroChainComp`. -/
def uniformZeroChainCompGrad (n d : ℕ) (L C : ℝ) :
    Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun _ x ↦ (L * C / 152) • zeroChainGrad d (C⁻¹ • x)

/-- Defining formula for `uniformZeroChainCompGrad`. -/
theorem uniformZeroChainCompGrad_def (n d : ℕ) (L C : ℝ) :
    uniformZeroChainCompGrad n d L C =
      fun _ x ↦ (L * C / 152) • zeroChainGrad d (C⁻¹ • x) := by rfl

/-- Pointwise evaluation of `uniformZeroChainCompGrad`. -/
@[simp]
theorem uniformZeroChainCompGrad_apply (n d : ℕ) (L C : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    uniformZeroChainCompGrad n d L C i x = (L * C / 152) • zeroChainGrad d (C⁻¹ • x) := by rfl

private theorem finiteSumObj_uniformZeroChainComp {n d : ℕ} (hn : 0 < n) (L C : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.finiteSumObj (uniformZeroChainComp n d L C) x =
      (L * C ^ 2 / 152) * zeroChain d (C⁻¹ • x) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  rw [TauCeti.finiteSumObj_def]
  simp [hn_ne]

private theorem finiteSumGrad_uniformZeroChainComp {n d : ℕ} (hn : 0 < n) (L C : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.finiteSumGrad (uniformZeroChainCompGrad n d L C) x =
      (L * C / 152) • zeroChainGrad d (C⁻¹ • x) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  rw [TauCeti.finiteSumGrad_def]
  simp only [uniformZeroChainCompGrad_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

private theorem zeroChainProg_uniformZeroChainCompGrad_le {n d : ℕ} (L C : ℝ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin d)) :
    zeroChainProg d (uniformZeroChainCompGrad n d L C i z) ≤ zeroChainProg d z + 1 := by
  rw [uniformZeroChainCompGrad_apply]
  refine (zeroChainProg_smul_le _ _).trans ?_
  exact (zeroChainProg_zeroChainGrad_le (C⁻¹ • z)).trans
    (Nat.add_le_add_right (zeroChainProg_smul_le C⁻¹ z) 1)

private theorem uniformZeroChainComp_properties {n : ℕ} (hn : 0 < n) {L Δ ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hregime : 7296 * ε ^ 2 ≤ L * Δ) :
    let C : ℝ := 2 * 152 * ε / L
    let d : ℕ := Nat.floor (L * Δ / (7296 * ε ^ 2))
    let f := uniformZeroChainComp n d L C
    let g := uniformZeroChainCompGrad n d L C
    0 < d ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      TauCeti.finiteSumObj f 0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ Δ ∧
      ∀ {N_c : ℕ} {idx : ℕ → Fin n} {x : ℕ → EuclideanSpace ℝ (Fin d)}
        {xHat : EuclideanSpace ℝ (Fin d)},
        N_c < d → IsZeroRespectingTranscript g idx x xHat N_c →
          2 * ε ≤ ‖TauCeti.finiteSumGrad g xHat‖ := by
  dsimp only
  set C : ℝ := 2 * 152 * ε / L
  set d : ℕ := Nat.floor (L * Δ / (7296 * ε ^ 2))
  set f := uniformZeroChainComp n d L C
  set g := uniformZeroChainCompGrad n d L C
  have hC : 0 < C := by positivity
  have hden_pos : 0 < 7296 * ε ^ 2 := by positivity
  have hquot_ge_one : 1 ≤ L * Δ / (7296 * ε ^ 2) := (one_le_div hden_pos).2 hregime
  have hd_pos : 0 < d := Nat.floor_pos.2 hquot_ge_one
  have hd_le : (d : ℝ) ≤ L * Δ / (7296 * ε ^ 2) :=
    Nat.floor_le (zero_le_one.trans hquot_ge_one)
  have hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i) := fun _ ↦
    hasLipschitzGrad_rescaled_152 hL hC (hasLipschitzGrad_zeroChain d)
  have hval_diff : ∀ y : EuclideanSpace ℝ (Fin d),
      TauCeti.finiteSumObj f 0 - TauCeti.finiteSumObj f y ≤ Δ := by
    intro y
    rw [finiteSumObj_uniformZeroChainComp hn L C 0, finiteSumObj_uniformZeroChainComp hn L C y,
      smul_zero]
    have hcoeff_nn : 0 ≤ L * C ^ 2 / 152 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (zeroChain_zero_sub_le d (C⁻¹ • y)) hcoeff_nn
    have h2 : (L * C ^ 2 / 152) * (12 * (d : ℝ)) = (7296 * ε ^ 2 / L) * (d : ℝ) := by
      dsimp only [C]
      field_simp [hL.ne']
      ring
    have h3 : (7296 * ε ^ 2 / L) * (d : ℝ) ≤
        (7296 * ε ^ 2 / L) * (L * Δ / (7296 * ε ^ 2)) :=
      mul_le_mul_of_nonneg_left hd_le (by positivity)
    have h4 : (7296 * ε ^ 2 / L) * (L * Δ / (7296 * ε ^ 2)) = Δ := by
      field_simp [hL.ne', hε.ne']
    linarith
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) := by
    refine ⟨TauCeti.finiteSumObj f 0 - Δ, ?_⟩
    rintro _ ⟨y, rfl⟩
    linarith [hval_diff y]
  have hsubopt : TauCeti.finiteSumObj f 0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ Δ := by
    suffices TauCeti.finiteSumObj f 0 - Δ ≤ sInf (Set.range (TauCeti.finiteSumObj f)) by linarith
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    linarith [hval_diff y]
  refine ⟨hd_pos, hsmooth, hbdd, hsubopt, fun {N_c idx x xHat} hlt hzr ↦ ?_⟩
  have hprog_le : zeroChainProg d xHat ≤ N_c :=
    (zeroChainProg_le_of_isZeroRespectingTranscript
      (zeroChainProg_uniformZeroChainCompGrad_le L C) hzr).2
  have hprog_lt : zeroChainProg d (C⁻¹ • xHat) < d := by
    rw [zeroChainProg_smul (inv_ne_zero hC.ne')]
    exact lt_of_le_of_lt hprog_le hlt
  have hlast := last_coord_eq_zero_of_zeroChainProg_lt hd_pos hprog_lt
  have hnorm1 := one_le_norm_zeroChainGrad_norm_of_last_eq_zero hd_pos hlast
  have hscale_eq : L * C / 152 = 2 * ε := by
    dsimp only [C]
    field_simp [hL.ne']
  rw [finiteSumGrad_uniformZeroChainComp hn, hscale_eq, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hnorm1

private theorem rate_bounds_of_floor_le {L Δ ε : ℝ} (hε : 0 < ε) {N_c : ℕ}
    (hd_le : Nat.floor (L * Δ / (7296 * ε ^ 2)) ≤ N_c) :
    L * Δ / (7296 * ε ^ 2) < (N_c : ℝ) + 1 ∧
      (14592 * ε ^ 2 ≤ L * Δ → (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) ≤ (N_c : ℝ)) := by
  have hcast : (Nat.floor (L * Δ / (7296 * ε ^ 2)) : ℝ) ≤ (N_c : ℝ) := Nat.cast_le.2 hd_le
  have hlt : L * Δ / (7296 * ε ^ 2) < (Nat.floor (L * Δ / (7296 * ε ^ 2)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  refine ⟨by linarith, fun h14592 ↦ ?_⟩
  have hden : 0 < 7296 * ε ^ 2 := by positivity
  have htwo_le : 2 ≤ L * Δ / (7296 * ε ^ 2) := by
    rw [le_div_iff₀ hden]
    linarith
  have hhalf : (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) = (L * Δ / (7296 * ε ^ 2)) / 2 := by
    field_simp [hε.ne']
    ring
  linarith

/-- **Deterministic first-order finite-sum lower bound:** for any `0 < n`, `0 < L`, and `0 < ε`
with `7296 * ε ^ 2 ≤ L * Δ`, there exists an `n`-component finite-sum problem `(f, g)` on
`EuclideanSpace ℝ (Fin d)` (`0 < d`) whose components are `L`-smooth and whose finite-sum
objective satisfies `f(0) - inf_x f(x) ≤ Δ`, such that every deterministic zero-respecting
transcript (and hence every Krylov/span first-order transcript initialized at `0`) achieving
`‖∇ f(xHat)‖ ≤ ε` uses at least `d = ⌊L * Δ / (7296 * ε ^ 2)⌋` component-gradient oracle calls. -/
theorem thm_lower_bound_deterministic {n : ℕ} (hn : 0 < n) {L Δ ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hregime : 7296 * ε ^ 2 ≤ L * Δ) :
    ∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      0 < d ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      TauCeti.finiteSumObj f 0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ Δ ∧
      (∀ (N_c : ℕ) (idx : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d))
        (xHat : EuclideanSpace ℝ (Fin d)),
        IsZeroRespectingTranscript g idx x xHat N_c →
          ‖TauCeti.finiteSumGrad g xHat‖ ≤ ε →
            d ≤ N_c ∧ L * Δ / (7296 * ε ^ 2) < (N_c : ℝ) + 1 ∧
              (14592 * ε ^ 2 ≤ L * Δ → (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) ≤ (N_c : ℝ))) ∧
      (∀ (N_c : ℕ) (idx : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d))
        (xHat : EuclideanSpace ℝ (Fin d)),
        IsFirstOrderTranscriptFrom g 0 idx x xHat N_c →
          ‖TauCeti.finiteSumGrad g xHat‖ ≤ ε →
            d ≤ N_c ∧ L * Δ / (7296 * ε ^ 2) < (N_c : ℝ) + 1 ∧
              (14592 * ε ^ 2 ≤ L * Δ → (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) ≤ (N_c : ℝ))) := by
  have hprops := uniformZeroChainComp_properties hn hL hε hregime
  dsimp only at hprops
  set C : ℝ := 2 * 152 * ε / L
  set d : ℕ := Nat.floor (L * Δ / (7296 * ε ^ 2))
  obtain ⟨hd_pos, hsmooth, hbdd, hsubopt, hgrad_lb⟩ := hprops
  have hzr_bound : ∀ (N_c : ℕ) (idx : ℕ → Fin n) (x : ℕ → EuclideanSpace ℝ (Fin d))
      (xHat : EuclideanSpace ℝ (Fin d)),
      IsZeroRespectingTranscript (uniformZeroChainCompGrad n d L C) idx x xHat N_c →
        ‖TauCeti.finiteSumGrad (uniformZeroChainCompGrad n d L C) xHat‖ ≤ ε →
          d ≤ N_c ∧ L * Δ / (7296 * ε ^ 2) < (N_c : ℝ) + 1 ∧
            (14592 * ε ^ 2 ≤ L * Δ → (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) ≤ (N_c : ℝ)) := by
    intro N_c idx x xHat hzr hacc
    have hd_le : d ≤ N_c := by
      by_contra hlt
      have h2ε := hgrad_lb (Nat.lt_of_not_ge hlt) hzr
      linarith
    exact ⟨hd_le, rate_bounds_of_floor_le hε hd_le⟩
  refine ⟨d, uniformZeroChainComp n d L C, uniformZeroChainCompGrad n d L C,
    hd_pos, hsmooth, hbdd, hsubopt, hzr_bound, ?_⟩
  intro N_c idx x xHat hfo hacc
  exact hzr_bound N_c idx x xHat hfo.isZeroRespectingTranscript hacc

/-- **Randomized first-order finite-sum lower bound:** for any `0 < n`, `0 < L`, and `0 < ε` with
`7296 * ε ^ 2 ≤ L * Δ`, there exists a single `n`-component finite-sum problem `(f, g)` on
`EuclideanSpace ℝ (Fin d)` (`0 < d`) satisfying `L`-smoothness and `f(0) - inf_x f(x) ≤ Δ` such
that for every probability space `(Ω, μ)` and every `N_c`-query randomized zero-respecting
transcript (and hence every randomized Krylov/span first-order transcript initialized at `0`)
achieving `𝔼[‖∇ f(xHat)‖ ^ 2] ≤ ε ^ 2`, we have `d ≤ N_c` and `N_c = Ω(L * Δ / ε ^ 2)`. -/
theorem thm_lower_bound_randomized {n : ℕ} (hn : 0 < n) {L Δ ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hregime : 7296 * ε ^ 2 ≤ L * Δ) :
    ∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      0 < d ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      TauCeti.finiteSumObj f 0 - sInf (Set.range (TauCeti.finiteSumObj f)) ≤ Δ ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N_c : ℕ) (idx : Ω → ℕ → Fin n) (x : Ω → ℕ → EuclideanSpace ℝ (Fin d))
        (xHat : Ω → EuclideanSpace ℝ (Fin d)),
        (∀ ω, IsZeroRespectingTranscript g (idx ω) (x ω) (xHat ω) N_c) →
          Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2) μ →
            ∫ ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2 ∂μ ≤ ε ^ 2 →
              d ≤ N_c ∧ L * Δ / (7296 * ε ^ 2) < (N_c : ℝ) + 1 ∧
                (14592 * ε ^ 2 ≤ L * Δ → (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) ≤ (N_c : ℝ))) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N_c : ℕ) (idx : Ω → ℕ → Fin n) (x : Ω → ℕ → EuclideanSpace ℝ (Fin d))
        (xHat : Ω → EuclideanSpace ℝ (Fin d)),
        (∀ ω, IsFirstOrderTranscriptFrom g 0 (idx ω) (x ω) (xHat ω) N_c) →
          Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2) μ →
            ∫ ω, ‖TauCeti.finiteSumGrad g (xHat ω)‖ ^ 2 ∂μ ≤ ε ^ 2 →
              d ≤ N_c ∧ L * Δ / (7296 * ε ^ 2) < (N_c : ℝ) + 1 ∧
                (14592 * ε ^ 2 ≤ L * Δ → (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) ≤ (N_c : ℝ))) := by
  have hprops := uniformZeroChainComp_properties hn hL hε hregime
  dsimp only at hprops
  set C : ℝ := 2 * 152 * ε / L
  set d : ℕ := Nat.floor (L * Δ / (7296 * ε ^ 2))
  obtain ⟨hd_pos, hsmooth, hbdd, hsubopt, hgrad_lb⟩ := hprops
  have hzr_rand : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N_c : ℕ) (idx : Ω → ℕ → Fin n) (x : Ω → ℕ → EuclideanSpace ℝ (Fin d))
      (xHat : Ω → EuclideanSpace ℝ (Fin d)),
      (∀ ω, IsZeroRespectingTranscript (uniformZeroChainCompGrad n d L C)
        (idx ω) (x ω) (xHat ω) N_c) →
        Integrable (fun ω ↦
          ‖TauCeti.finiteSumGrad (uniformZeroChainCompGrad n d L C) (xHat ω)‖ ^ 2) μ →
          ∫ ω, ‖TauCeti.finiteSumGrad (uniformZeroChainCompGrad n d L C) (xHat ω)‖ ^ 2 ∂μ ≤
            ε ^ 2 →
            d ≤ N_c ∧ L * Δ / (7296 * ε ^ 2) < (N_c : ℝ) + 1 ∧
              (14592 * ε ^ 2 ≤ L * Δ → (1 / 14592 : ℝ) * (L * Δ / ε ^ 2) ≤ (N_c : ℝ)) := by
    intro Ω _ μ _ N_c idx x xHat hzr hint hexp
    have hd_le : d ≤ N_c := by
      by_contra hlt
      have hpt : ∀ ω : Ω, 4 * ε ^ 2 ≤
          ‖TauCeti.finiteSumGrad (uniformZeroChainCompGrad n d L C) (xHat ω)‖ ^ 2 := by
        intro ω
        have h2ε := hgrad_lb (Nat.lt_of_not_ge hlt) (hzr ω)
        have hsq := pow_le_pow_left₀ (by positivity) h2ε 2
        linarith [show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
      have hint_le : ∫ _ω : Ω, (4 * ε ^ 2 : ℝ) ∂μ ≤
          ∫ ω, ‖TauCeti.finiteSumGrad (uniformZeroChainCompGrad n d L C) (xHat ω)‖ ^ 2 ∂μ :=
        integral_mono (integrable_const (4 * ε ^ 2)) hint hpt
      have hconst : ∫ _ω : Ω, (4 * ε ^ 2 : ℝ) ∂μ = 4 * ε ^ 2 := by simp
      rw [hconst] at hint_le
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith
    exact ⟨hd_le, rate_bounds_of_floor_le hε hd_le⟩
  refine ⟨d, uniformZeroChainComp n d L C, uniformZeroChainCompGrad n d L C,
    hd_pos, hsmooth, hbdd, hsubopt, hzr_rand, ?_⟩
  intro Ω _ μ _ N_c idx x xHat hfo hint hexp
  exact hzr_rand μ N_c idx x xHat (fun ω ↦ (hfo ω).isZeroRespectingTranscript) hint hexp

/-- Explicit instantiation of the lower bound on `No Full Grad SVRG` initialized at `0`: for any
stepsize `γ : ℝ` and shuffling schedule `π : ℕ → Equiv.Perm (Fin n)`, reaching
`‖∇ f(ω_{S+1})‖ ≤ ε` on `uniformZeroChainComp` requires
`nfgSvrgOracleCalls n S = 2 * n * (S + 1) ≥ ⌊L * Δ / (7296 * ε ^ 2)⌋` component-gradient calls. -/
theorem nfgSvrg_lower_bound_oracle_calls {n : ℕ} (hn : 0 < n) {L Δ ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hregime : 7296 * ε ^ 2 ≤ L * Δ) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (S : ℕ)
    (hacc :
      let C := 2 * 152 * ε / L
      let d := Nat.floor (L * Δ / (7296 * ε ^ 2))
      let g := uniformZeroChainCompGrad n d L C
      ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ 0 π (S + 1))‖ ≤ ε) :
    Nat.floor (L * Δ / (7296 * ε ^ 2)) ≤ nfgSvrgOracleCalls n S ∧
      L * Δ / (7296 * ε ^ 2) < (nfgSvrgOracleCalls n S : ℝ) + 1 := by
  have hprops := uniformZeroChainComp_properties hn hL hε hregime
  dsimp only at hprops hacc
  set C : ℝ := 2 * 152 * ε / L
  set d : ℕ := Nat.floor (L * Δ / (7296 * ε ^ 2))
  set g := uniformZeroChainCompGrad n d L C
  obtain ⟨_, _, _, _, hgrad_lb⟩ := hprops
  obtain ⟨idx, x, hfo⟩ := nfgSvrg_exists_isFirstOrderTranscriptFrom hn g γ 0 π (S + 1)
  have hd_le : d ≤ nfgSvrgOracleCalls n S := by
    rw [nfgSvrgOracleCalls_def]
    by_contra hlt
    have h2ε := hgrad_lb (Nat.lt_of_not_ge hlt) hfo.isZeroRespectingTranscript
    linarith
  exact ⟨hd_le, (rate_bounds_of_floor_le hε hd_le).1⟩

/-- Explicit instantiation of the lower bound on `No Full Grad SARAH` initialized at `0`: for any
stepsize `γ : ℝ` and shuffling schedule `π : ℕ → Equiv.Perm (Fin n)`, reaching
`‖∇ f(x_{S+1}^0)‖ ≤ ε` on `uniformZeroChainComp` requires
`n + 2 * n * S ≥ ⌊L * Δ / (7296 * ε ^ 2)⌋` component-gradient calls. -/
theorem nfgSarah_lower_bound_oracle_calls {n : ℕ} (hn : 0 < n) {L Δ ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hregime : 7296 * ε ^ 2 ≤ L * Δ) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (S : ℕ)
    (hacc :
      let C := 2 * 152 * ε / L
      let d := Nat.floor (L * Δ / (7296 * ε ^ 2))
      let g := uniformZeroChainCompGrad n d L C
      ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π 0 (S + 1))‖ ≤ ε) :
    Nat.floor (L * Δ / (7296 * ε ^ 2)) ≤ n + 2 * n * S ∧
      L * Δ / (7296 * ε ^ 2) < ((n + 2 * n * S : ℕ) : ℝ) + 1 := by
  have hprops := uniformZeroChainComp_properties hn hL hε hregime
  dsimp only at hprops hacc
  set C : ℝ := 2 * 152 * ε / L
  set d : ℕ := Nat.floor (L * Δ / (7296 * ε ^ 2))
  set g := uniformZeroChainCompGrad n d L C
  obtain ⟨_, _, _, _, hgrad_lb⟩ := hprops
  obtain ⟨idx, x, hfo⟩ := nfgSarah_exists_isFirstOrderTranscriptFrom hn g γ 0 π S
  have hd_le : d ≤ n + 2 * n * S := by
    by_contra hlt
    have h2ε := hgrad_lb (Nat.lt_of_not_ge hlt) hfo.isZeroRespectingTranscript
    linarith
  exact ⟨hd_le, (rate_bounds_of_floor_le hε hd_le).1⟩

end LowerBoundTheorems

end Papers.arxiv_2502_14648

end
