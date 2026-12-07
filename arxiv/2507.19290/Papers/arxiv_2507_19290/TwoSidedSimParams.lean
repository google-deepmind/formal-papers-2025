module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_19290.HutchinsonSketching
public import Mathlib.Probability.UniformOn

import all Papers.arxiv_2507_19290.QueryModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Two-Sided Simulation Parameters and Query-Tree Combinators

Helper combinators, uniform mask sampling bounds, and query-schedule bounds for
`\label{alg:two_sided_simulation}` (Section 3.2 of `arXiv:2507.19290v2`, L443–483):

1. **Query-schedule parameters (`twoSidedCoreRounds`, `twoSidedSimQueries`)**: handles `|F| = 1`
   with `0` queries, `2 ≤ |F| < 16` via `oneSidedHutchAlg`, and `16 ≤ |F|` via the two-sided
   simulation schedule `s = ⌈√(log |F| / log 2)⌉`, `r = max 2 ⌈log |F| / log log |F|⌉`,
   `ℓ = O(log (log |F| / δ) / ε ^ 2)`, `q = max 1 ⌈2 ^ s * log (8 (s + 1) r / δ)⌉`, and
   `m = O(√(log |F|) * log (log |F| / δ) / ε ^ 2)`.
2. **Adaptive two-sided algorithm (`twoSidedSimAlg`, `isMeasurable_twoSidedSimAlg`)**: precomputes
   the left sketch `W = Ψᵀ * A` using `m` queries to `Aᵀ`, then adaptively searches for
   representative sets `R_i` across at most `s + 1` rounds, issuing `ℓ` right queries to `A`
   when some sketch `Π^{i, j}` lacks a low-error representative.
3. **Correctness and query complexity (`thm_main_opt_known`, `exists_two_sided_sim_alg`)**:
   proves the four concentration/sampling bounds (left sketch invariance, optimal survival,
   bad-candidate detection, and representative sampling) to establish `‖A - B̃‖_F ≤ (3 + ε) * M`
   with probability `> 1 - δ` in `O(√(log |F|) * log (log |F| / δ) / ε ^ 2)` queries.
4. **Source erratum check (`alg_two_sided_simulation_q_erratum`)**: witnesses failure of the
   paper's `q = 2 ^ (1.5 * √(log |F|) * log (log |F| / δ))` formula when `log (log |F| / δ)` is
   small.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{alg:two_sided_simulation}` (L443–483): `twoSidedSimAlg`, `twoSidedSimQueries`.
  - `\label{thm:main_opt_known}` (L486–635): `twoSidedSimQueries_le`, `thm_main_opt_known`,
    `exists_two_sided_sim_alg`.

## Formalization Notes

- `\label{alg:two_sided_simulation}` (L454, L614): the paper sets
  `q = 2 ^ (1.5 * √(log |F|) * log (log |F| / δ))`, which fails `q / 2 ^ √(log |F|) ≥ 1.5 * ...`
  for small `log (log |F| / δ)` (`alg_two_sided_simulation_q_erratum`), and L614 inverts `δ` in
  `1 / (δ * log^{1.5} |F|)`. Taking `q = max 1 ⌈2 ^ s * log (8 (s + 1) r / δ)⌉` preserves the
  `O(√(log |F|) * log (log |F| / δ) / ε ^ 2)` query bound and yields `exp (-q / 2 ^ s) ≤ ...`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. Query-Tree Combinators, Index Helpers, and Uniform Sampling -/

section Helpers

/-- Pull back the randomness space of an `AdaptiveMatvecAlg` along `f : Ω' → Ω`. -/
def AdaptiveMatvecAlg.comap {n m : ℕ} {Ω Ω' Out : Type*} (f : Ω' → Ω)
    (alg : AdaptiveMatvecAlg n m Ω Out) : AdaptiveMatvecAlg n m Ω' Out where
  step k ω' prev := alg.step k (f ω') prev
  output ω' ans := alg.output (f ω') ans

private lemma evalPrefix_comap {n m : ℕ} {Ω Ω' Out : Type*} (f : Ω' → Ω)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω' : Ω') (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (alg.comap f).evalPrefix ω' A k hk = alg.evalPrefix (f ω') A k hk
  | 0, _ => funext fun j ↦ Fin.elim0 j
  | k + 1, hk => by
    have ih := evalPrefix_comap f alg ω' A k (Nat.le_of_succ_le hk)
    funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [AdaptiveMatvecAlg.evalPrefix_last, AdaptiveMatvecAlg.evalPrefix_last, ih]; rfl
    · rw [AdaptiveMatvecAlg.evalPrefix_castSucc, AdaptiveMatvecAlg.evalPrefix_castSucc, ih]

/-- Executing `alg.comap f` on `ω'` matches executing `alg` on `f ω'`. -/
@[simp] theorem AdaptiveMatvecAlg.run_comap {n m : ℕ} {Ω Ω' Out : Type*} (f : Ω' → Ω)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω' : Ω') (A : Matrix (Fin n) (Fin n) ℝ) :
    (alg.comap f).run ω' A = alg.run (f ω') A := by
  have hev : (alg.comap f).evalAnswers ω' A = alg.evalAnswers (f ω') A :=
    evalPrefix_comap f alg ω' A m le_rfl
  rw [AdaptiveMatvecAlg.run_def, AdaptiveMatvecAlg.run_def, hev]; rfl

/-- Pullback preserves joint measurability when `f` is measurable. -/
theorem AdaptiveMatvecAlg.isMeasurable_comap {n m : ℕ} {Ω Ω' Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Out]
    {f : Ω' → Ω} (hf : Measurable f) {alg : AdaptiveMatvecAlg n m Ω Out}
    (halg : alg.IsMeasurable) : (alg.comap f).IsMeasurable :=
  ⟨fun k ↦ (halg.step_measurable k).comp (hf.prodMap measurable_id),
    halg.output_measurable.comp (hf.prodMap measurable_id)⟩

/-- Recast the fixed query count `m₁` of an `AdaptiveMatvecAlg` along `hm : m₁ = m₂`. -/
def AdaptiveMatvecAlg.castQueries {n m₁ m₂ : ℕ} {Ω Out : Type*} (hm : m₁ = m₂)
    (alg : AdaptiveMatvecAlg n m₁ Ω Out) : AdaptiveMatvecAlg n m₂ Ω Out :=
  hm ▸ alg

/-- Recasting query count preserves `run`. -/
@[simp] theorem AdaptiveMatvecAlg.run_castQueries {n m₁ m₂ : ℕ} {Ω Out : Type*} (hm : m₁ = m₂)
    (alg : AdaptiveMatvecAlg n m₁ Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    (alg.castQueries hm).run ω A = alg.run ω A := by
  subst hm; rfl

/-- Recasting query count preserves `IsMeasurable`. -/
theorem AdaptiveMatvecAlg.isMeasurable_castQueries {n m₁ m₂ : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] (hm : m₁ = m₂)
    {alg : AdaptiveMatvecAlg n m₁ Ω Out} (halg : alg.IsMeasurable) :
    (alg.castQueries hm).IsMeasurable := by
  subst hm; exact halg

/-- Frobenius norm is invariant under matrix transpose. -/
lemma frobenius_norm_transpose {m' n' : Type*} [Fintype m'] [Fintype n']
    (M : Matrix m' n' ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖Mᵀ‖) = (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
    simp_rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

/-- First index `j : Fin k` where `p j = true`. -/
def finPickFirstTrue : ∀ (k : ℕ), 0 < k → (Fin k → Bool) → Fin k
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _ => 0
  | k + 2, _, p =>
    if p 0 then 0 else (finPickFirstTrue (k + 1) (Nat.succ_pos k) (fun i ↦ p i.succ)).succ

/-- `finPickFirstTrue` returns a `true` index whenever one exists. -/
lemma finPickFirstTrue_spec :
    ∀ (k : ℕ) (hk : 0 < k) (p : Fin k → Bool),
      (∃ j : Fin k, p j = true) → p (finPickFirstTrue k hk p) = true
  | 0, hk, _, ⟨j, _⟩ => Fin.elim0 j
  | 1, _, p, ⟨j, hj⟩ => by simpa [finPickFirstTrue, Fin.eq_zero j] using hj
  | k + 2, _, p, ⟨j, hj⟩ => by
    dsimp only [finPickFirstTrue]; split_ifs with h0
    · exact h0
    · refine finPickFirstTrue_spec (k + 1) (Nat.succ_pos k) (fun i ↦ p i.succ) ?_
      exact Fin.cases (fun h ↦ absurd h h0) (fun j' h ↦ ⟨j', h⟩) j hj

/-- Active candidate subset `{idx : Fin K | mask idx = true}`. -/
def maskSet {K : ℕ} (mask : Fin K → Bool) : Finset (Fin K) :=
  Finset.univ.filter fun idx ↦ mask idx = true

/-- Definitional unfolding of `maskSet`. -/
lemma maskSet_def {K : ℕ} (mask : Fin K → Bool) :
    maskSet mask = Finset.univ.filter fun idx ↦ mask idx = true := by rfl

/-- Uniform index sampler from `maskSet mask` parameterized by `Fin K.factorial`. -/
def maskSampleIdx {K : ℕ} (hK : 0 < K) (mask : Fin K → Bool) (u : Fin K.factorial) :
    Fin K :=
  let S := maskSet mask
  if hS : S.Nonempty then S.orderEmbOfFin rfl ⟨u.1 % S.card, Nat.mod_lt _ hS.card_pos⟩
  else ⟨0, hK⟩

/-- `maskSampleIdx` lands inside `maskSet mask` when nonempty. -/
lemma maskSampleIdx_mem {K : ℕ} (hK : 0 < K) (mask : Fin K → Bool)
    (hS : (maskSet mask).Nonempty) (u : Fin K.factorial) :
    maskSampleIdx hK mask u ∈ maskSet mask := by
  simp only [maskSampleIdx, hS, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem (maskSet mask) rfl _

/-- Active candidate index minimizing `score` over `maskSet mask`. -/
def maskBestIdx {K : ℕ} (hK : 0 < K) (mask : Fin K → Bool) (score : Fin K → ℝ) : Fin K :=
  let S := maskSet mask
  if hS : S.Nonempty then
    (finArgminPair S.card hS.card_pos (fun k ↦ score (S.orderEmbOfFin rfl k))
      (fun k ↦ S.orderEmbOfFin rfl k)).2
  else ⟨0, hK⟩

/-- Definitional unfolding of `maskBestIdx`. -/
lemma maskBestIdx_def {K : ℕ} (hK : 0 < K) (mask : Fin K → Bool) (score : Fin K → ℝ) :
    maskBestIdx hK mask score =
      let S := maskSet mask
      if hS : S.Nonempty then
        (finArgminPair S.card hS.card_pos (fun k ↦ score (S.orderEmbOfFin rfl k))
          (fun k ↦ S.orderEmbOfFin rfl k)).2
      else ⟨0, hK⟩ := by rfl

/-- Attainment and optimality of `maskBestIdx` over `maskSet mask`. -/
lemma maskBestIdx_spec {K : ℕ} (hK : 0 < K) (mask : Fin K → Bool)
    (hS : (maskSet mask).Nonempty) (score : Fin K → ℝ) :
    maskBestIdx hK mask score ∈ maskSet mask ∧
      ∀ idx ∈ maskSet mask, score (maskBestIdx hK mask score) ≤ score idx := by
  let S := maskSet mask
  obtain ⟨k, hkEq, hkMin⟩ := finArgminPair_mem_and_min S.card hS.card_pos
    (fun k ↦ score (S.orderEmbOfFin rfl k)) (fun k ↦ S.orderEmbOfFin rfl k)
  have hval : maskBestIdx hK mask score = S.orderEmbOfFin rfl k := by
    simp only [maskBestIdx, hS, ↓reduceDIte]; exact congrArg Prod.snd hkEq
  rw [hval]; refine ⟨Finset.orderEmbOfFin_mem S rfl k, fun idx hidx ↦ ?_⟩
  have hmem : idx ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hidx
  obtain ⟨k', rfl⟩ := hmem
  exact hkMin k'

/-- Exact miss probability of a single uniform sample avoiding `S'`. -/
lemma uniformOn_maskSampleIdx_notMem {K : ℕ} (hK : 0 < K) (mask : Fin K → Bool)
    (hS : (maskSet mask).Nonempty) {S' : Finset (Fin K)} (hS' : S' ⊆ maskSet mask) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K.factorial))).real
      {u | maskSampleIdx hK mask u ∉ S'} = 1 - (S'.card : ℝ) / ((maskSet mask).card : ℝ) := by
  classical
  let S := maskSet mask; let k := S.card; let N := K.factorial
  have hk_pos : 0 < k := hS.card_pos
  have hdvd : k ∣ N :=
    Nat.dvd_factorial hk_pos ((Finset.card_le_univ S).trans_eq (Fintype.card_fin K))
  have hN_eq : N / k * k = N := Nat.div_mul_cancel hdvd
  let eFin : Fin (N / k) × Fin k ≃ Fin N := finProdFinEquiv.trans (finCongr hN_eq)
  have heFin_val (a : Fin (N / k)) (b : Fin k) :
      maskSampleIdx hK mask (eFin (a, b)) = S.orderEmbOfFin rfl b := by
    simp only [maskSampleIdx, hS, ↓reduceDIte]
    refine congrArg (S.orderEmbOfFin rfl) (Fin.ext ?_)
    change (b.1 + k * a.1) % k = b.1; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  let T : Finset (Fin N) := Finset.univ.filter fun u ↦ maskSampleIdx hK mask u ∉ S'
  let R : Finset (Fin k) := Finset.univ.filter fun r ↦ S.orderEmbOfFin rfl r ∉ S'
  have hpre : T = (Finset.univ ×ˢ R).map eFin.toEmbedding := by
    ext u; refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
    · rcases h_ab : eFin.symm u with ⟨a, b⟩
      have hu' : eFin (a, b) = u := by rw [← h_ab]; exact eFin.apply_symm_apply u
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [← hu', heFin_val] at hu
      exact Finset.mem_map.mpr ⟨(a, b), by simp [R, hu], hu'⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.mp h
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, R] at hab
      simp [T, heFin_val, hab]
  have hR_card : R.card + S'.card = k := by
    let emb := S.orderEmbOfFin rfl
    have himg : (Finset.univ.filter fun r : Fin k ↦ emb r ∈ S').image emb = S' := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ?_⟩
      have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hS' hx
      obtain ⟨r, rfl⟩ := hmem
      exact ⟨r, hx, rfl⟩
    have hin : (Finset.univ.filter fun r : Fin k ↦ emb r ∈ S').card = S'.card := by
      rw [← Finset.card_image_of_injective _ emb.injective, himg]
    simpa [R, emb, hin, add_comm] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun r : Fin k ↦ emb r ∈ S')
  have hT_card : T.card = (N / k) * R.card := by
    rw [hpre, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hmeas_eq : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))).real
      {u | maskSampleIdx hK mask u ∉ S'} = (T.card : ℝ) / (N : ℝ) := by
    rw [show {u : Fin N | maskSampleIdx hK mask u ∉ S'} = (T : Set (Fin N)) by ext; simp [T],
      measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset,
      Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hR_real : (R.card : ℝ) = (k : ℝ) - (S'.card : ℝ) := by
    rw [show R.card = k - S'.card by omega, Nat.cast_sub (Finset.card_le_card hS')]
  have hN_real : ((N / k : ℕ) : ℝ) * (k : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
  have hq_ne : ((N / S.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos K) hdvd) hk_pos).ne'
  rw [hmeas_eq, hT_card, Nat.cast_mul, hR_real, ← hN_real]
  dsimp only [k, S] at hq_ne ⊢
  rw [mul_div_mul_left _ _ hq_ne, sub_div, div_self (Nat.cast_pos.mpr hk_pos).ne']

/-- Exponential upper bound on `q` i.i.d. samples missing `S'`. -/
lemma uniformOn_pi_maskSample_all_notMem_le {K q : ℕ} (hK : 0 < K) (mask : Fin K → Bool)
    (hS : (maskSet mask).Nonempty) {S' : Finset (Fin K)} (hS' : S' ⊆ maskSet mask) :
    (Measure.pi fun _ : Fin q ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin K.factorial))).real
      {x | ∀ t : Fin q, maskSampleIdx hK mask (x t) ∉ S'} ≤
      Real.exp (-(q : ℝ) * ((S'.card : ℝ) / ((maskSet mask).card : ℝ))) := by
  let _ : Nonempty (Fin K.factorial) := ⟨⟨0, Nat.factorial_pos K⟩⟩
  let μ₀ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin K.factorial))
  let Pq := Measure.pi fun _ : Fin q ↦ μ₀
  have : IsProbabilityMeasure μ₀ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  have : IsProbabilityMeasure Pq := inferInstance
  have hind : iIndepFun (fun (t : Fin q) (x : Fin q → Fin K.factorial) ↦ x t) Pq :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  let ev (t : Fin q) : Set (Fin q → Fin K.factorial) := {x | maskSampleIdx hK mask (x t) ∉ S'}
  have hev (t : Fin q) : MeasurableSet[MeasurableSpace.comap (fun x ↦ x t) inferInstance] (ev t) :=
    ⟨{u : Fin K.factorial | maskSampleIdx hK mask u ∉ S'}, trivial, rfl⟩
  have hev_prob (t : Fin q) : Pq.real (ev t) = 1 - (S'.card : ℝ) / ((maskSet mask).card : ℝ) := by
    rw [show ev t = (fun x : Fin q → Fin K.factorial ↦ x t) ⁻¹'
        {u | maskSampleIdx hK mask u ∉ S'} from rfl, measureReal_def,
      ((measurePreserving_eval (fun _ : Fin q ↦ μ₀) t).measure_preimage
        (MeasurableSet.of_discrete).nullMeasurableSet), ← measureReal_def]
    exact uniformOn_maskSampleIdx_notMem hK mask hS hS'
  have hprob_eq : Pq.real {x | ∀ t : Fin q, maskSampleIdx hK mask (x t) ∉ S'} =
      (1 - (S'.card : ℝ) / ((maskSet mask).card : ℝ)) ^ q := by
    rw [show {x : Fin q → Fin K.factorial | ∀ t : Fin q, maskSampleIdx hK mask (x t) ∉ S'} =
        ⋂ t : Fin q, ev t by ext; simp [ev],
      measureReal_def, hind.meas_iInter hev, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hev_prob, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1sub_nn : 0 ≤ 1 - (S'.card : ℝ) / ((maskSet mask).card : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hS.card_pos)]
    exact_mod_cast Finset.card_le_card hS'
  have hstep : 1 - (S'.card : ℝ) / ((maskSet mask).card : ℝ) ≤
      Real.exp (-((S'.card : ℝ) / ((maskSet mask).card : ℝ))) := by
    linarith [Real.add_one_le_exp (-((S'.card : ℝ) / ((maskSet mask).card : ℝ)))]
  rw [hprob_eq]
  exact (pow_le_pow_left₀ h1sub_nn hstep q).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)

/-- Maximum of a `Fin k → ℝ` function (`0 < k`). -/
def finMax : ∀ (k : ℕ), 0 < k → (Fin k → ℝ) → ℝ
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, f => f 0
  | k + 2, _, f =>
    max (finMax (k + 1) (Nat.succ_pos k) fun j ↦ f j.castSucc) (f (Fin.last (k + 1)))

/-- Characterization of `finMax k hk f ≤ c`. -/
lemma finMax_le_iff :
    ∀ (k : ℕ) (hk : 0 < k) (f : Fin k → ℝ) (c : ℝ),
      finMax k hk f ≤ c ↔ ∀ j : Fin k, f j ≤ c
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, f, c => by simp [finMax, Fin.forall_fin_one]
  | k + 2, _, f, c => by
    simp only [finMax, max_le_iff, finMax_le_iff]
    exact ⟨fun ⟨h1, h2⟩ j ↦ Fin.lastCases h2 h1 j,
      fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last (k + 1))⟩⟩

/-- Measurability of `finMax`. -/
lemma measurable_finMax {α : Type*} [MeasurableSpace α] :
    ∀ (k : ℕ) (hk : 0 < k) (f : Fin k → α → ℝ),
      (∀ j, Measurable (f j)) → Measurable fun a ↦ finMax k hk (fun j ↦ f j a)
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _f, hf => hf 0
  | k + 2, _, f, hf =>
    (measurable_finMax (k + 1) (Nat.succ_pos k) (fun j ↦ f j.castSucc)
      fun j ↦ hf j.castSucc).max (hf (Fin.last (k + 1)))

/-- Measurability of `a ↦ g (f a) a` for countable codomain `β`. -/
lemma measurable_apply_of_countable {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Measurable f) {g : β → α → γ} (hg : ∀ b, Measurable (g b)) :
    Measurable fun a ↦ g (f a) a := by
  intro s hs
  rw [show (fun a ↦ g (f a) a) ⁻¹' s = ⋃ b : β, (f ⁻¹' {b}) ∩ (g b ⁻¹' s) by ext; simp]
  exact MeasurableSet.iUnion fun b ↦ (hf (measurableSet_singleton b)).inter (hg b hs)

/-- Measurability of `decide (p a)` from measurable `{a | p a}`. -/
lemma measurable_decide_set {α : Type*} [MeasurableSpace α] {p : α → Prop}
    [DecidablePred p] (hp : MeasurableSet {a | p a}) : Measurable fun a ↦ decide (p a) := by
  rw [show (fun a ↦ decide (p a)) = fun a ↦ if p a then true else false by
    ext a; by_cases ha : p a <;> simp [ha]]
  exact Measurable.ite hp measurable_const measurable_const

/-- Prefix agreement of `AdaptiveMatvecAlg.evalPrefix` across lengths. -/
lemma evalPrefix_eq_of_le {n m : ℕ} {Ω Out : Type*}
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ m) (j : Fin k),
      alg.evalPrefix ω A k' hk' ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ =
        alg.evalPrefix ω A k (hk.trans hk') j
  | k, 0, hk, _, j => by have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; exact Fin.elim0 j
  | k, k' + 1, hk, hk', j => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hk_le : k ≤ k' := Nat.lt_succ_iff.mp hlt
      have ih := evalPrefix_eq_of_le alg ω A hk_le (Nat.le_of_succ_le hk') j
      have hcast : (⟨j.1, lt_of_lt_of_le j.isLt hk⟩ : Fin (k' + 1)) =
          (⟨j.1, lt_of_lt_of_le j.isLt hk_le⟩ : Fin k').castSucc := rfl
      rw [hcast, alg.evalPrefix_castSucc ω A hk' _, ih]
    · rfl

/-- Pointwise agreement of `Fin.insertNth` away from the inserted slot. -/
lemma insertNth_eq_of_ne {α : Type*} {n : ℕ} (i : Fin (n + 1)) (u₁ u₂ : α)
    (r : Fin n → α) {t : Fin (n + 1)} (ht : t ≠ i) :
    @Fin.insertNth n (fun _ ↦ α) i u₁ r t = @Fin.insertNth n (fun _ ↦ α) i u₂ r t := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

end Helpers

/-! ### 2. Query-Schedule Parameters and Complexity Bounds -/

section Parameters

/-- Number of adaptive outer simulation rounds (`s = ⌈√(log |F| / log 2)⌉`) for `16 ≤ |F|`. -/
def twoSidedCoreRounds {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  Nat.ceil (Real.sqrt (Real.log (F.card : ℝ) / Real.log 2))

/-- Number of independent right sketches per round (`r = max 2 ⌈log |F| / log log |F|⌉`). -/
def twoSidedCoreRightSketches {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  max 2 (Nat.ceil (Real.log (F.card : ℝ) / Real.log (Real.log (F.card : ℝ))))

/-- Columns per right sketch `ℓ = O(log (log |F| / δ) / ε ^ 2)` in `alg:two_sided_simulation`. -/
def twoSidedCoreRightCols {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  let s := twoSidedCoreRounds F
  let r := twoSidedCoreRightSketches F
  max 1 (Nat.ceil (41 * Real.log (8 * (s + 1 : ℝ) *
    max (r : ℝ) (Real.log (F.card : ℝ)) / δ) / (ε / 48) ^ 2))

/-- Sample size `q = max 1 ⌈2 ^ s * log (8 (s + 1) r / δ)⌉` per active round. -/
def twoSidedCoreSampleSize {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (δ : ℝ) : ℕ :=
  let s := twoSidedCoreRounds F
  let r := twoSidedCoreRightSketches F
  max 1 (Nat.ceil ((2 : ℝ) ^ s * Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ)))

/-- Left sketch columns `m = O(√(log |F|) * log (log |F| / δ) / ε ^ 2)` for `Ψ`. -/
def twoSidedCoreLeftCols {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  let s := twoSidedCoreRounds F
  let r := twoSidedCoreRightSketches F
  let q := twoSidedCoreSampleSize F δ
  max 1 (Nat.ceil (41 * Real.log (8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) / δ) /
    (ε / 16) ^ 2))

/-- Total two-sided matvec queries issued in the `16 ≤ |F|` branch. -/
def twoSidedCoreQueries {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  twoSidedCoreLeftCols F ε δ + (twoSidedCoreRounds F + 1) * twoSidedCoreRightCols F ε δ

/-- Definitional unfolding of `twoSidedCoreQueries`. -/
lemma twoSidedCoreQueries_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    twoSidedCoreQueries F ε δ =
      twoSidedCoreLeftCols F ε δ +
        (twoSidedCoreRounds F + 1) * twoSidedCoreRightCols F ε δ := by rfl

/-- Total adaptive matvec query budget for `twoSidedSimAlg`, handling `|F| ≤ 1` (`0` queries),
`2 ≤ |F| < 16` (one-sided Hutchinson fallback), and `16 ≤ |F|` (two-sided simulation). -/
def twoSidedSimQueries {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) : ℕ :=
  if F.card ≤ 1 then 0
  else if F.card < 16 then oneSidedHutchQueries F ε δ
  else twoSidedCoreQueries F ε δ

/-- Definitional unfolding of `twoSidedSimQueries`. -/
lemma twoSidedSimQueries_def {n : ℕ} (F : Finset (Matrix (Fin n) (Fin n) ℝ)) (ε δ : ℝ) :
    twoSidedSimQueries F ε δ =
      if F.card ≤ 1 then 0
      else if F.card < 16 then oneSidedHutchQueries F ε δ
      else twoSidedCoreQueries F ε δ := by rfl

/-- Logarithmic bounds for `16 ≤ K` and `δ ∈ (0, 1)`. -/
lemma core_L_props {K : ℕ} (hK : 16 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := Real.log (K : ℝ)
    Real.exp 1 < L ∧ 0 < L ∧ 1 < Real.log L ∧ Real.log L < L ∧
      1 < L / Real.log L ∧ 1 < Real.log (L / δ) ∧ 48 < (L / δ) ^ 4 := by
  intro L
  have hL_gt_exp : Real.exp 1 < L := by
    have h16 : Real.exp 1 < Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
    exact h16.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hK))
  have hL_pos : 0 < L := (Real.exp_pos 1).trans hL_gt_exp
  have hlogL_gt1 : 1 < Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hL_gt_exp
  have hlogL_lt_L : Real.log L < L := (Real.log_le_sub_one_of_pos hL_pos).trans_lt (by linarith)
  have hLδ_gt : Real.exp 1 < L / δ := hL_gt_exp.trans ((lt_div_iff₀ hδ0).mpr (by nlinarith))
  have h27 : (2.7 : ℝ) < L / δ := lt_trans (by linarith [Real.exp_one_gt_d9]) hLδ_gt
  have hpow4 : (48 : ℝ) < (L / δ) ^ 4 := by
    have h4 := pow_lt_pow_left₀ h27 (by norm_num) (by norm_num : 4 ≠ 0)
    linarith [show (48 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
  exact ⟨hL_gt_exp, hL_pos, hlogL_gt1, hlogL_lt_L,
    (one_lt_div (zero_lt_one.trans hlogL_gt1)).mpr hlogL_lt_L,
    by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hLδ_gt, hpow4⟩

/-- Parameter lower bounds for the `16 ≤ |F|` two-sided simulation core. -/
lemma core_param_bounds {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : 16 ≤ F.card) {ε δ : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let s := twoSidedCoreRounds F; let r := twoSidedCoreRightSketches F
    let ℓ := twoSidedCoreRightCols F ε δ; let q := twoSidedCoreSampleSize F δ
    let m := twoSidedCoreLeftCols F ε δ; let L := Real.log (F.card : ℝ)
    (2 ≤ s ∧ (s : ℝ) ≤ 2 * Real.sqrt L ∧ (s + 1 : ℝ) ≤ 3 * Real.sqrt L ∧
      (F.card : ℝ) < (2 : ℝ) ^ ((s + 1) * s)) ∧
    (2 ≤ r ∧ (r : ℝ) ≤ 2 * L ∧ (F.card : ℝ) ≤ L ^ r) ∧
    (41 * Real.log (2 / (δ / (4 * (s + 1 : ℝ) * (r : ℝ)))) / (ε / 12) ^ 2 ≤ (ℓ : ℝ) ∧
      41 * Real.log (2 / (δ / (4 * (s + 1 : ℝ) * L))) / (ε / 48) ^ 2 ≤ (ℓ : ℝ)) ∧
    (2 : ℝ) ^ s * Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ) ≤ (q : ℝ) ∧
    41 * Real.log (2 / (δ / (4 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ)))) /
      (ε / 16) ^ 2 ≤ (m : ℝ) := by
  intro s r ℓ q m L
  obtain ⟨_, hL_pos, hlogL_gt1, _, hratio_gt1, _, _⟩ := core_L_props hF hδ0 hδ1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_ge4 : 4 ≤ L / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr
    (by calc (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; norm_num
          _ ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hF))
  have hsqrt_ge2 : 2 ≤ Real.sqrt (L / Real.log 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hs_ge2 : 2 ≤ s := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num; linarith))
  have hs_lt : (s : ℝ) < Real.sqrt (L / Real.log 2) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsqrt_ratio_le : Real.sqrt (L / Real.log 2) ≤ (5 / 4 : ℝ) * Real.sqrt L := by
    rw [Real.sqrt_div hL_pos.le, div_eq_mul_inv, mul_comm (Real.sqrt L)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr hlog2_pos) (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by linarith [Real.log_two_gt_d9])
  have hs_le : (s : ℝ) ≤ 2 * Real.sqrt L := by
    have : (s : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (L / Real.log 2) := by linarith
    linarith [mul_le_mul_of_nonneg_left hsqrt_ratio_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hs1_le : (s + 1 : ℝ) ≤ 3 * Real.sqrt L := by
    have : (s + 1 : ℝ) ≤ 2 * Real.sqrt (L / Real.log 2) := by linarith
    linarith [mul_le_mul_of_nonneg_left hsqrt_ratio_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hF_lt_pow : (F.card : ℝ) < (2 : ℝ) ^ ((s + 1) * s) := by
    have hceil : Real.sqrt (L / Real.log 2) ≤ s := by
      dsimp only [s, twoSidedCoreRounds]; exact Nat.le_ceil _
    have hs_sq : L / Real.log 2 ≤ (s : ℝ) ^ 2 := by
      simpa [Real.sq_sqrt (by positivity : 0 ≤ L / Real.log 2)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hceil 2
    have hpos_s : (0 : ℝ) < s := by positivity
    have hexp_lt : L < (((s + 1) * s : ℕ) : ℝ) * Real.log 2 := by
      push_cast; exact (div_lt_iff₀ hlog2_pos).mp (by nlinarith only [hs_sq, hpos_s])
    calc (F.card : ℝ) = Real.exp L := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
      _ < Real.exp ((((s + 1) * s : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hexp_lt
      _ = (2 : ℝ) ^ ((s + 1) * s) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
  have hr_ge2 : 2 ≤ r := le_max_left 2 _
  have hr_eq : r = Nat.ceil (L / Real.log L) :=
    max_eq_right (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num; exact hratio_gt1)))
  have hr_le : (r : ℝ) ≤ 2 * L := by
    rw [hr_eq]; have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / Real.log L)
    have := div_le_self hL_pos.le hlogL_gt1.le; linarith [Real.exp_one_gt_two]
  have hF_le_Lr : (F.card : ℝ) ≤ L ^ r := by
    have hmul : L ≤ (r : ℝ) * Real.log L :=
      (div_le_iff₀ (zero_lt_one.trans hlogL_gt1)).mp (by rw [hr_eq]; exact Nat.le_ceil _)
    calc (F.card : ℝ) = Real.exp L := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
      _ ≤ Real.exp ((r : ℝ) * Real.log L) := Real.exp_le_exp.mpr hmul
      _ = L ^ r := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos, mul_comm]
  have hs1_ge1 : (1 : ℝ) ≤ s + 1 := by exact_mod_cast (by omega : 1 ≤ s + 1)
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hℓ_bound : ∀ {x c : ℝ}, 1 ≤ c → c ≤ 48 → 1 ≤ x → x ≤ max (r : ℝ) L →
      41 * Real.log (2 / (δ / (4 * (s + 1 : ℝ) * x))) / (ε / c) ^ 2 ≤ (ℓ : ℝ) := by
    intro x c hc1 hc48 hx1 hxmax
    have h4 : 4 ≤ 4 * (s + 1 : ℝ) * x := by nlinarith only [hs1_ge1, hx1]
    have hlog_nn : 0 ≤ Real.log (2 / (δ / (4 * (s + 1 : ℝ) * x))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr ((div_le_iff₀ (by positivity)).mpr
        (by linarith)))
    have hlog_le : Real.log (2 / (δ / (4 * (s + 1 : ℝ) * x))) ≤
        Real.log (8 * (s + 1 : ℝ) * max (r : ℝ) L / δ) := by
      rw [show 2 / (δ / (4 * (s + 1 : ℝ) * x)) = 8 * (s + 1 : ℝ) * x / δ by field_simp; ring]
      gcongr
    have hε_le : (ε / 48) ^ 2 ≤ (ε / c) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hε0.le (by positivity) hc48) 2
    have hcomb : 41 * Real.log (2 / (δ / (4 * (s + 1 : ℝ) * x))) / (ε / c) ^ 2 ≤
        41 * Real.log (8 * (s + 1 : ℝ) * max (r : ℝ) L / δ) / (ε / 48) ^ 2 :=
      div_le_div₀ (mul_nonneg (by norm_num) (hlog_nn.trans hlog_le)) (by gcongr)
        (by positivity) hε_le
    dsimp only [ℓ, twoSidedCoreRightCols]
    exact hcomb.trans (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _))
  have hq_ge : (2 : ℝ) ^ s * Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ) ≤ (q : ℝ) := by
    dsimp only [q, twoSidedCoreSampleSize]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have hm_ge : 41 * Real.log (2 / (δ / (4 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ)))) /
      (ε / 16) ^ 2 ≤ (m : ℝ) := by
    rw [show 2 / (δ / (4 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ))) =
      8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) / δ by field_simp; ring]
    dsimp only [m, twoSidedCoreLeftCols]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  exact ⟨⟨hs_ge2, hs_le, hs1_le, hF_lt_pow⟩, ⟨hr_ge2, hr_le, hF_le_Lr⟩,
    ⟨hℓ_bound (by norm_num) (by norm_num) hr_ge1 (le_max_left _ _),
      hℓ_bound (by norm_num) le_rfl (by linarith [Real.exp_one_gt_two]) (le_max_right _ _)⟩,
    hq_ge, hm_ge⟩

private lemma twoSidedCoreQueries_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF16 : 16 ≤ F.card) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (twoSidedCoreQueries F ε δ : ℝ) ≤ 2000000 * Real.sqrt (Real.log (F.card : ℝ)) *
      Real.log (Real.log (F.card : ℝ) / δ) / ε ^ 2 := by
  let L := Real.log (F.card : ℝ); let s := twoSidedCoreRounds F
  let r := twoSidedCoreRightSketches F; let ℓ := twoSidedCoreRightCols F ε δ
  let q := twoSidedCoreSampleSize F δ; let m := twoSidedCoreLeftCols F ε δ
  obtain ⟨hL_gt_exp, hL_pos, _, _, _, hlogLδ_gt1, hpow4⟩ := core_L_props hF16 hδ0 hδ1
  obtain ⟨⟨hs_ge2, hs_le, hs1_le, _⟩, ⟨hr_ge2, hr_le, _⟩, _, _, _⟩ :=
    core_param_bounds hF16 hε0 hε1 hδ0 hδ1
  have hlogLδ_nn : 0 ≤ Real.log (L / δ) := zero_le_one.trans hlogLδ_gt1.le
  have hL_le_Lδ : L ≤ L / δ := le_div_self hL_pos.le hδ0 hδ1.le
  have hL_gt2 : 2 < L := lt_trans Real.exp_one_gt_two hL_gt_exp
  have hsqrt_le_L : Real.sqrt L ≤ L :=
    (Real.sqrt_le_sqrt (by nlinarith only [hL_gt2])).trans_eq (Real.sqrt_sq hL_pos.le)
  have hs1 : (3 : ℝ) ≤ s + 1 := by exact_mod_cast (by omega : 3 ≤ s + 1)
  have hr1 : (2 : ℝ) ≤ r := by exact_mod_cast hr_ge2
  have hr_pos : (0 : ℝ) < r := by linarith only [hr1]
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
  have h8_le : 8 * (s + 1 : ℝ) * max (r : ℝ) L / δ ≤ (L / δ) ^ 6 := by
    have hmax : max (r : ℝ) L ≤ 2 * L := max_le hr_le (by linarith only [hL_pos])
    calc 8 * (s + 1 : ℝ) * max (r : ℝ) L / δ ≤ 8 * (3 * Real.sqrt L) * (2 * L) / δ := by gcongr
      _ = 48 * (Real.sqrt L * (L / δ)) := by ring
      _ ≤ (L / δ) ^ 4 * ((L / δ) * (L / δ)) := by
          have : Real.sqrt L ≤ L / δ := hsqrt_le_L.trans hL_le_Lδ; gcongr
      _ = (L / δ) ^ 6 := by ring
  have hlog8_le : Real.log (8 * (s + 1 : ℝ) * max (r : ℝ) L / δ) ≤ 6 * Real.log (L / δ) :=
    (Real.log_le_log (by positivity) h8_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hceil_add : ∀ {x C T : ℝ}, 0 ≤ x → x ≤ C * T → 0 ≤ C → 1 ≤ T →
      ((max 1 (Nat.ceil x) : ℕ) : ℝ) ≤ (C + 1) * T := by
    intro x C T hx0 hx hC hT; rw [Nat.cast_max, Nat.cast_one, add_mul, one_mul]
    exact max_le (by nlinarith only [hC, hT])
      ((Nat.ceil_lt_add_one hx0).le.trans (by nlinarith only [hx, hC, hT]))
  have hℓ_le : (ℓ : ℝ) ≤ 566785 * Real.log (L / δ) / ε ^ 2 := by
    have hmx : (2 : ℝ) ≤ max (r : ℝ) L := le_trans (by linarith only [hL_gt2]) (le_max_right _ _)
    have hpos : 0 ≤ 41 * Real.log (8 * (s + 1 : ℝ) * max (r : ℝ) L / δ) / (ε / 48) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hδ0).mpr
        (by nlinarith only [hs1, hmx, hδ1])))) (sq_nonneg _)
    have hbound : 41 * Real.log (8 * (s + 1 : ℝ) * max (r : ℝ) L / δ) / (ε / 48) ^ 2 ≤
        566784 * (Real.log (L / δ) / ε ^ 2) :=
      (by calc _ ≤ 41 * (6 * Real.log (L / δ)) / (ε / 48) ^ 2 := by gcongr
        _ = 566784 * (Real.log (L / δ) / ε ^ 2) := by ring)
    exact (hceil_add hpos hbound (by norm_num)
      ((one_le_div (sq_pos_of_pos hε0)).mpr (by nlinarith only [hlogLδ_gt1, hε2_le1]))).trans_eq
        (by ring)
  have hq_le : (q : ℝ) ≤ 7 * (2 : ℝ) ^ s * Real.log (L / δ) := by
    have hlogq : Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ) ≤ 6 * Real.log (L / δ) :=
      (Real.log_le_log (by positivity)
        (by have : (r : ℝ) ≤ max (r : ℝ) L := le_max_left _ _; gcongr)).trans hlog8_le
    have hpos : 0 ≤ (2 : ℝ) ^ s * Real.log (8 * (s + 1 : ℝ) * (r : ℝ) / δ) :=
      mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hδ0).mpr
        (by nlinarith only [hs1, hr1, hδ1])))
    have h1q : 1 ≤ (2 : ℝ) ^ s * Real.log (L / δ) := by
      have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num); nlinarith only [this, hlogLδ_gt1]
    refine (hceil_add hpos (C := (6 : ℝ)) (T := (2 : ℝ) ^ s * Real.log (L / δ))
      ((mul_le_mul_of_nonneg_left hlogq (by positivity)).trans_eq (by ring))
      (by norm_num) h1q).trans_eq (by ring)
  have hq_ge1 : (1 : ℝ) ≤ q := by dsimp [q, twoSidedCoreSampleSize]; exact_mod_cast le_max_left 1 _
  have hq_pos : (0 : ℝ) < q := by linarith only [hq_ge1]
  have hm_log : Real.log (8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) / δ) ≤
      20 * Real.sqrt L * Real.log (L / δ) := by
    have h1 : 8 * (s + 1 : ℝ) / δ ≤ (L / δ) ^ 6 := by
      have hsL : Real.sqrt L / δ ≤ L / δ := div_le_div_of_nonneg_right hsqrt_le_L hδ0.le
      calc 8 * (s + 1 : ℝ) / δ ≤ 24 * (Real.sqrt L / δ) := by
            rw [show 24 * (Real.sqrt L / δ) = 8 * (3 * Real.sqrt L) / δ by ring]; gcongr
        _ ≤ 24 * ((L / δ) * (L / δ)) := by nlinarith only [hL_le_Lδ, hL_gt2, hsL]
        _ ≤ (L / δ) ^ 4 * ((L / δ) * (L / δ)) := by gcongr; linarith only [hpow4]
        _ = (L / δ) ^ 6 := by ring
    have hr_sq : (r : ℝ) ≤ (L / δ) ^ 2 := by
      calc (r : ℝ) ≤ 2 * L := hr_le
        _ ≤ L * L := mul_le_mul_of_nonneg_right hL_gt2.le hL_pos.le
        _ ≤ (L / δ) ^ 2 := by rw [sq]; gcongr
    have hq_pow : (q : ℝ) ≤ (L / δ) ^ (s + 5) := by
      have h2s : (2 : ℝ) ^ s ≤ (L / δ) ^ s :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hL_gt2, hL_le_Lδ]) s
      have hlog_id : Real.log (L / δ) ≤ L / δ :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
      calc (q : ℝ) ≤ 7 * (2 : ℝ) ^ s * Real.log (L / δ) := hq_le
        _ ≤ (L / δ) ^ 4 * (L / δ) ^ s * (L / δ) := by gcongr; linarith only [hpow4]
        _ = (L / δ) ^ (s + 5) := by rw [← pow_add, ← pow_succ]; ring_nf
    have harg : 8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) / δ ≤ (L / δ) ^ (3 * s + 13) := by
      have h2 : (r : ℝ) ^ (s + 1) ≤ (L / δ) ^ (2 * (s + 1)) :=
        (pow_le_pow_left₀ (by positivity) hr_sq _).trans_eq (pow_mul _ _ _).symm
      calc _ = (8 * (s + 1 : ℝ) / δ) * (r : ℝ) ^ (s + 1) * (q : ℝ) := by ring
        _ ≤ (L / δ) ^ 6 * (L / δ) ^ (2 * (s + 1)) * (L / δ) ^ (s + 5) := by gcongr
        _ = (L / δ) ^ (3 * s + 13) := by rw [← pow_add, ← pow_add]; ring_nf
    have hsr : ((3 * s + 13 : ℕ) : ℝ) ≤ 10 * (s : ℝ) := by
      exact_mod_cast (by omega : 3 * s + 13 ≤ 10 * s)
    exact ((Real.log_le_log (by positivity) harg).trans_eq (Real.log_pow _ _)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hsr, hs_le]) hlogLδ_nn)
  have hm_le : (m : ℝ) ≤ 209921 * Real.sqrt L * Real.log (L / δ) / ε ^ 2 := by
    have hrpow : (2 : ℝ) ≤ (r : ℝ) ^ (s + 1) :=
      hr1.trans (le_self_pow₀ (by linarith only [hr1]) (by omega))
    have h48 : (48 : ℝ) ≤ 8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) := by
      calc (48 : ℝ) = 8 * 3 * 2 * 1 := by norm_num
        _ ≤ 8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) := by gcongr
    have hpos :
        0 ≤ 41 * Real.log (8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) / δ) / (ε / 16) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hδ0).mpr
        (by nlinarith only [h48, hδ1])))) (sq_nonneg _)
    have hbound : 41 * Real.log (8 * (s + 1 : ℝ) * (r : ℝ) ^ (s + 1) * (q : ℝ) / δ) /
        (ε / 16) ^ 2 ≤ 209920 * (Real.sqrt L * Real.log (L / δ) / ε ^ 2) :=
      (by calc _ ≤ 41 * (20 * Real.sqrt L * Real.log (L / δ)) / (ε / 16) ^ 2 := by gcongr
        _ = 209920 * (Real.sqrt L * Real.log (L / δ) / ε ^ 2) := by ring)
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt L * Real.log (L / δ) / ε ^ 2 := by
      have : 1 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith only [hL_gt2])
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith only [this, hlogLδ_gt1, hε2_le1]
    exact (hceil_add hpos hbound (by norm_num) h1_sqrt).trans_eq (by ring)
  have hprod_le :
      ((s + 1 : ℕ) : ℝ) * (ℓ : ℝ) ≤ 1700355 * Real.sqrt L * Real.log (L / δ) / ε ^ 2 :=
    (mul_le_mul (by push_cast; exact hs1_le) hℓ_le (by positivity)
      (by positivity)).trans_eq (by ring)
  rw [twoSidedCoreQueries_def, Nat.cast_add, Nat.cast_mul]
  have hpos : 0 ≤ Real.sqrt L * Real.log (L / δ) / ε ^ 2 := by positivity
  calc (m : ℝ) + ((s + 1 : ℕ) : ℝ) * (ℓ : ℝ)
      ≤ 209921 * Real.sqrt L * Real.log (L / δ) / ε ^ 2 +
          1700355 * Real.sqrt L * Real.log (L / δ) / ε ^ 2 := add_le_add hm_le hprod_le
    _ = 1910276 * (Real.sqrt L * Real.log (L / δ) / ε ^ 2) := by ring
    _ ≤ 2000000 * (Real.sqrt L * Real.log (L / δ) / ε ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ = 2000000 * Real.sqrt L * Real.log (L / δ) / ε ^ 2 := by ring

/-- Explicit `O(√(log |F|) * log (log |F| / δ) / ε ^ 2)` query-complexity upper bound for
`twoSidedSimAlg`, covering small families (`|F| = 1`, `2 ≤ |F| < 16`) as well as `16 ≤ |F|`. -/
theorem twoSidedSimQueries_le {n : ℕ} {F : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hF : F.Nonempty) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (twoSidedSimQueries F ε δ : ℝ) ≤
        2000000 * Real.sqrt (Real.log (F.card : ℝ)) *
          Real.log (max 2 (Real.log (F.card : ℝ)) / δ) / ε ^ 2 ∧
      (16 ≤ F.card ∨ δ ≤ 1 / 2 →
        (twoSidedSimQueries F ε δ : ℝ) ≤
          2000000 * Real.sqrt (Real.log (F.card : ℝ)) *
            Real.log (Real.log (F.card : ℝ) / δ) / ε ^ 2) := by
  rw [twoSidedSimQueries_def]
  by_cases hF1 : F.card ≤ 1
  · have hFc : F.card = 1 := Nat.le_antisymm hF1 hF.card_pos; simp [hFc]
  · have hF2r : (2 : ℝ) ≤ F.card := by exact_mod_cast (by omega : 2 ≤ F.card)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogF_pos : 0 < Real.log (F.card : ℝ) := hlog2_pos.trans_le (Real.log_le_log two_pos hF2r)
    have hsqrt_ge : (0.8 : ℝ) ≤ Real.sqrt (Real.log (F.card : ℝ)) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.log_two_gt_d9, Real.log_le_log two_pos hF2r])
    by_cases hF16 : F.card < 16
    · simp only [hF1, ↓reduceIte, hF16]
      have hF16r : (F.card : ℝ) ≤ 16 := by exact_mod_cast hF16.le
      have h1_le := (oneSidedHutchQueries_le hF hε0 hε1 hδ0 hδ1).1
      have hsmall (k : ℕ) (hk6 : k ≤ 6) {X : ℝ} (hX : 0 < X)
          (hX2 : (2 : ℝ) * F.card ≤ 2 ^ k * X) (hc : (1 : ℝ) / 4 ≤ Real.log (X / δ)) :
          (oneSidedHutchQueries F ε δ : ℝ) ≤
            2000000 * Real.sqrt (Real.log (F.card : ℝ)) * Real.log (X / δ) / ε ^ 2 := by
        have h1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
        have hlog_le : Real.log (2 * (F.card : ℝ) / δ) ≤ 25 * Real.log (X / δ) := by
          have hk_r : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
          calc Real.log (2 * (F.card : ℝ) / δ) ≤ Real.log (2 ^ k * (X / δ)) :=
                Real.log_le_log (by positivity) (by rw [mul_div_assoc']; gcongr)
            _ = (k : ℝ) * Real.log 2 + Real.log (X / δ) := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            _ ≤ 25 * Real.log (X / δ) := by nlinarith
        have hmul : 9275 * Real.log (X / δ) ≤
            2000000 * Real.sqrt (Real.log (F.card : ℝ)) * Real.log (X / δ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
        calc (oneSidedHutchQueries F ε δ : ℝ)
            ≤ 371 * Real.log (2 * (F.card : ℝ) / δ) / ε ^ 2 := h1_le
          _ ≤ 9275 * Real.log (X / δ) / ε ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
          _ ≤ _ := div_le_div_of_nonneg_right hmul (sq_nonneg _)
      have hlog2_le : (1 : ℝ) / 4 ≤ Real.log (max 2 (Real.log (F.card : ℝ)) / δ) :=
        le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos ((le_div_iff₀ hδ0).mpr
          (by have : (2 : ℝ) ≤ max 2 (Real.log (F.card : ℝ)) := le_max_left _ _; nlinarith)))
      refine ⟨hsmall 4 (by norm_num) (by positivity)
        (by have := le_max_left 2 (Real.log (F.card : ℝ)); norm_num; linarith) hlog2_le,
        fun hcond ↦ ?_⟩
      have hδh : δ ≤ 1 / 2 := hcond.resolve_left (by omega)
      have hFδ_gt : (4 / 3 : ℝ) < Real.log (F.card : ℝ) / δ := by
        rw [lt_div_iff₀ hδ0]; nlinarith [Real.log_two_gt_d9, Real.log_le_log two_pos hF2r]
      have hlog_ge_quarter : (1 / 4 : ℝ) ≤ Real.log (Real.log (F.card : ℝ) / δ) := by
        have h := Real.log_le_sub_one_of_pos
          (inv_pos.mpr (by linarith : 0 < Real.log (F.card : ℝ) / δ))
        rw [Real.log_inv] at h
        have : (Real.log (F.card : ℝ) / δ)⁻¹ ≤ 3 / 4 :=
          (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
        linarith
      exact hsmall 6 le_rfl hlogF_pos
        (by norm_num; linarith [Real.log_two_gt_d9, Real.log_le_log two_pos hF2r]) hlog_ge_quarter
    · have hF16_ge : 16 ≤ F.card := Nat.le_of_not_lt hF16
      simp only [hF1, ↓reduceIte, hF16]
      have hcore := twoSidedCoreQueries_le hF16_ge hε0 hε1 hδ0 hδ1
      have hmax_log : Real.log (Real.log (F.card : ℝ) / δ) ≤
          Real.log (max 2 (Real.log (F.card : ℝ)) / δ) :=
        Real.log_le_log (div_pos hlogF_pos hδ0)
          (div_le_div_of_nonneg_right (le_max_right _ _) hδ0.le)
      exact ⟨hcore.trans (by gcongr), fun _ ↦ hcore⟩

end Parameters

end Papers.arxiv_2507_19290
