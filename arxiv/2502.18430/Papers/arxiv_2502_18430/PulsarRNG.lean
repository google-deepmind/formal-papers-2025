module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayder Tirmazi, "Random Number Generation
   from Pulsars", arXiv:2502.18430 (v2), https://arxiv.org/abs/2502.18430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.LeftoverHash
public import Papers.arxiv_2502_18430.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Leftover Hash Lemma and Pulsar RNG Strong-Extractor Guarantees (`arXiv:2502.18430v2`)

Formalization of the Pulsar RNG hash-evaluation construction, the Leftover Hash Lemma, the
main strong-extractor theorem for pulsar timing-variation entropy sources, and a concrete
non-degenerate $8$-bit $\mathrm{GF}(2^8)$ joint witness under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `pulsarRNGFinset`, `pulsarRNGSeeded`, `pulsarRNGBitstring`: Pulsar RNG evaluation maps over
  dyadic `Finset` hash collections and seed-indexed universal hash families.
- `leftover_hash_lemma`, `leftover_hash_lemma_of_equiv`, `leftover_hash_lemma_seeded`,
  `leftover_hash_lemma_bitstring`, `leftover_hash_lemma_bitstring_exists`,
  `leftover_hash_lemma_rv`: Leftover Hash Lemma in general-universe, seed-bit, bitstring
  random-variable, and single-source measure-space forms.
- `pulsarRNG_isStrongSeededExtractor`, `pulsarRNG_isStrongSeededExtractor_eps`,
  `pulsarRNG_isRandomnessExtractor`, `pulsarRNG_isRandomnessExtractor_exists`,
  `pulsarRNG_timing_source_epsClose`, `pulsarRNG_timing_source_epsClose_full`,
  `pulsarRNG_achievable_of_pulsarTimingSource`: main strong-extractor theorems for Pulsar RNG
  and end-to-end statistical closeness guarantees from `IsPulsarTimingSource`.
- `exists_nondegenerate_pulsarRNG_8bit_witness`: concrete $8$-bit $\mathrm{GF}(2^8)$ witness
  satisfying `IsPulsarTimingSource`, non-uniformity, per-bit min-entropy `3 / 4 ∈ (0, 1)`,
  `IsBitstringUniversalHash 8 8 2`, and statistical distance `≤ 1 / 8` from uniform.

## Source correspondence

In `sn-article.tex`:
- Lines 412-415, 421-422 (Pulsar RNG construction $\mathcal{E}_p(p_x, h) = h_p(p_x)$):
  `pulsarRNGFinset`, `pulsarRNGSeeded`, `pulsarRNGBitstring`.
- Lines 419-425 (Leftover hash lemma): `leftover_hash_lemma`, `leftover_hash_lemma_of_equiv`,
  `leftover_hash_lemma_seeded`, `leftover_hash_lemma_bitstring`,
  `leftover_hash_lemma_bitstring_exists`, `leftover_hash_lemma_rv`.
- Lines 429-435 (Main Theorem & Proof from `\label{as:pulsar}` and Leftover Hash Lemma):
  `pulsarRNG_isStrongSeededExtractor`, `pulsarRNG_isStrongSeededExtractor_eps`,
  `pulsarRNG_isRandomnessExtractor`, `pulsarRNG_isRandomnessExtractor_exists`,
  `pulsarRNG_timing_source_epsClose`, `pulsarRNG_timing_source_epsClose_full`,
  `pulsarRNG_achievable_of_pulsarTimingSource`.
- Lines 203, 240, 367, 393-435 (concrete $8$-bit $\mathrm{GF}(2^8)$ joint instantiation):
  `exists_nondegenerate_pulsarRNG_8bit_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_18430

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory PaperLib

universe u

/-! ### Pulsar RNG hash-evaluation construction -/

section Construction

/-- Pulsar RNG evaluation map `(p_x, h) ↦ h(p_x)` for an input `p_x : U` from the pulsar
universe `U` and a hash function `h : ↥ℋ` drawn from a finite hash collection
`ℋ : Finset (U → BitString m)`. -/
def pulsarRNGFinset {U : Type*} {m : ℕ} (ℋ : Finset (U → BitString m))
    (p_x : U) (h : ↥ℋ) : BitString m :=
  h.1 p_x

/-- Unapplied definitional unfolding of `pulsarRNGFinset`. -/
lemma pulsarRNGFinset_def {U : Type*} {m : ℕ} (ℋ : Finset (U → BitString m)) :
    pulsarRNGFinset ℋ = fun p_x (h : ↥ℋ) ↦ h.1 p_x := by rfl

/-- Pointwise evaluation of `pulsarRNGFinset`. -/
@[simp, grind =]
lemma pulsarRNGFinset_apply {U : Type*} {m : ℕ} (ℋ : Finset (U → BitString m))
    (p_x : U) (h : ↥ℋ) :
    pulsarRNGFinset ℋ p_x h = h.1 p_x := by rfl

/-- Seed-indexed Pulsar RNG evaluation map `(p_x, s) ↦ H s p_x` for a `d`-bit seed `s`
indexing a hash family `H : BitString d → U → BitString m`. -/
def pulsarRNGSeeded {U : Type*} {d m : ℕ} (H : BitString d → U → BitString m) :
    U → BitString d → BitString m :=
  InformationTheory.hashExtractor H

/-- Unapplied definitional unfolding of `pulsarRNGSeeded`. -/
lemma pulsarRNGSeeded_def {U : Type*} {d m : ℕ} (H : BitString d → U → BitString m) :
    pulsarRNGSeeded H = InformationTheory.hashExtractor H := by rfl

/-- Pointwise evaluation of `pulsarRNGSeeded`. -/
@[simp, grind =]
lemma pulsarRNGSeeded_apply {U : Type*} {d m : ℕ} (H : BitString d → U → BitString m)
    (p_x : U) (s : BitString d) :
    pulsarRNGSeeded H p_x s = H s p_x := by
  rw [pulsarRNGSeeded_def, InformationTheory.hashExtractor_apply]

/-- Uncurried bitstring Pulsar RNG map `(x, s) ↦ H s x` on `BitString n × BitString d`. -/
def pulsarRNGBitstring {n d m : ℕ} (H : BitString d → BitString n → BitString m)
    (xs : BitString n × BitString d) : BitString m :=
  H xs.2 xs.1

/-- Unapplied definitional unfolding of `pulsarRNGBitstring`. -/
lemma pulsarRNGBitstring_def {n d m : ℕ} (H : BitString d → BitString n → BitString m) :
    pulsarRNGBitstring H = fun xs ↦ H xs.2 xs.1 := by rfl

/-- Pointwise evaluation of `pulsarRNGBitstring`. -/
@[simp, grind =]
lemma pulsarRNGBitstring_apply {n d m : ℕ} (H : BitString d → BitString n → BitString m)
    (xs : BitString n × BitString d) :
    pulsarRNGBitstring H xs = H xs.2 xs.1 := by rfl

end Construction

/-! ### Leftover Hash Lemma -/

section LeftoverHashLemma

private lemma toMeasure_prod_pmf_aux {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) :
    p.toMeasure.prod q.toMeasure = (p.prod q).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  conv_lhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b)), PMF.prod_apply]

private lemma rvPMF_prod_uniform_aux {Ω U S : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {m : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → U} {h_p : Ω → S} {U_m : Ω → BitString m}
    {hhp : AEMeasurable h_p P} {hUm : AEMeasurable U_m P}
    (hUm_indep : ProbabilityTheory.IndepFun U_m (fun ω ↦ (X ω, h_p ω)) P)
    (hhp_unif : InformationTheory.rvPMF P h_p hhp = PMF.uniformFintype S)
    (hUm_unif : InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m)) :
    InformationTheory.rvPMF P (fun ω ↦ (U_m ω, h_p ω)) (hUm.prodMk hhp) =
      (PMF.uniformFintype (BitString m)).prod (PMF.uniformFintype S) := by
  have hUm_hp : ProbabilityTheory.IndepFun U_m h_p P :=
    hUm_indep.comp measurable_id measurable_snd
  refine PMF.toMeasure_inj.mp ?_
  rw [InformationTheory.rvPMF_def, Measure.toPMF_toMeasure,
    hUm_hp.map_prod_eq_prod_map_map hUm hhp,
    ← (P.map U_m).toPMF_toMeasure, ← (P.map h_p).toPMF_toMeasure,
    ← InformationTheory.rvPMF_def P U_m hUm, ← InformationTheory.rvPMF_def P h_p hhp,
    hUm_unif, hhp_unif, toMeasure_prod_pmf_aux]

/-- **Leftover Hash Lemma** (general finite nonempty universe `U` and dyadic hash collection `ℋ`):
if `ε > 0` and `ℋ : Finset (U → BitString m)` is a universal hash family of size `2 ^ d` with
output length `m = k - 2 * log₂(1 / ε)`, then `pulsarRNGFinset ℋ` (`(x, h) ↦ h(x)`) is a strong
`(k, ε / 2)`-seeded extractor with seed space `↥ℋ` (`|↥ℋ| = 2 ^ d`) and output length `m`. -/
theorem leftover_hash_lemma {U : Type*} [Fintype U] [Nonempty U] {d m : ℕ} {k ε : ℝ}
    (hε : 0 < ε) {ℋ : Finset (U → BitString m)}
    (hℋ : InformationTheory.IsUniversalHashFinset d ℋ)
    (hm : (m : ℝ) = k - 2 * Real.logb 2 (1 / ε)) :
    @InformationTheory.IsStrongSeededExtractor U ↥ℋ (BitString m) _ _ _ hℋ.nonempty_coe _ _
      k (ε / 2) (pulsarRNGFinset ℋ) := by
  rw [pulsarRNGFinset_def]
  exact hℋ.isStrongSeededExtractor_half_of_two_pow (card_bitString m) hε hm.le

/-- **Leftover Hash Lemma** parameterized by `d`-bit seeds along `e : BitString d ≃ ↥ℋ`. -/
theorem leftover_hash_lemma_of_equiv {U : Type*} [Fintype U] [Nonempty U] {d m : ℕ} {k ε : ℝ}
    (hε : 0 < ε) {ℋ : Finset (U → BitString m)}
    (hℋ : InformationTheory.IsUniversalHashFinset d ℋ) (e : BitString d ≃ ↥ℋ)
    (hm : (m : ℝ) = k - 2 * Real.logb 2 (1 / ε)) :
    InformationTheory.IsStrongSeededExtractor k (ε / 2)
      (fun x s ↦ pulsarRNGFinset ℋ x (e s)) := by
  simpa [pulsarRNGFinset_apply] using
    hℋ.isStrongSeededExtractor_half_of_equiv e (card_bitString m) hε hm.le

/-- **Leftover Hash Lemma** for `d`-bit-seeded universal hash families
`H : BitString d → U → BitString m`. -/
theorem leftover_hash_lemma_seeded {U : Type*} [Fintype U] [Nonempty U] {d m : ℕ} {k ε : ℝ}
    (hε : 0 < ε) {H : BitString d → U → BitString m}
    (hH : InformationTheory.IsUniversalHashFamily H)
    (hm : (m : ℝ) = k - 2 * Real.logb 2 (1 / ε)) :
    InformationTheory.IsStrongSeededExtractor k (ε / 2) (pulsarRNGSeeded H) := by
  rw [pulsarRNGSeeded_def]
  exact hH.isStrongSeededExtractor_half_of_two_pow (card_bitString m) hε hm.le

/-- **Leftover Hash Lemma** on bitstrings `U = BitString n` in terms of `IsRandomnessExtractor`
and `IsBitstringUniversalHash` along any seed-bit indexing `e : BitString d ≃ ↥ℋ`. -/
theorem leftover_hash_lemma_bitstring {n d m : ℕ} {k ε : ℝ} (hε : 0 < ε)
    {ℋ : Finset (BitString n → BitString m)} (hℋ : IsBitstringUniversalHash n d m ℋ)
    (e : BitString d ≃ ↥ℋ) (hm : (m : ℝ) = k - 2 * Real.logb 2 (1 / ε)) :
    IsRandomnessExtractor.{u} n d m k (ε / 2)
      (fun xs ↦ pulsarRNGFinset ℋ xs.1 (e xs.2)) := by
  rw [isRandomnessExtractor_iff_isStrongSeededExtractor]
  exact leftover_hash_lemma_of_equiv hε ((isBitstringUniversalHash_iff n d m ℋ).mp hℋ) e hm

/-- Every universal hash collection `ℋ` of size `2 ^ d` on `BitString n → BitString m` with
`m = k - 2 * log₂(1 / ε)` (`ε > 0`) admits a `d`-bit seed indexing `e : BitString d ≃ ↥ℋ`
yielding a strong `(k, ε / 2)`-randomness extractor. -/
theorem leftover_hash_lemma_bitstring_exists {n d m : ℕ} {k ε : ℝ} (hε : 0 < ε)
    {ℋ : Finset (BitString n → BitString m)} (hℋ : IsBitstringUniversalHash n d m ℋ)
    (hm : (m : ℝ) = k - 2 * Real.logb 2 (1 / ε)) :
    ∃ e : BitString d ≃ ↥ℋ,
      IsRandomnessExtractor.{u} n d m k (ε / 2)
        (fun xs ↦ pulsarRNGFinset ℋ xs.1 (e xs.2)) := by
  obtain ⟨e, _⟩ := ((isBitstringUniversalHash_iff n d m ℋ).mp hℋ).exists_equiv_isUniversalHashFamily
  exact ⟨e, leftover_hash_lemma_bitstring hε hℋ e hm⟩

/-- **Leftover Hash Lemma** evaluated directly on a `k`-source random variable `X : Ω → U`, an
independent uniform hash choice `h_p : Ω → ↥ℋ`, and an independent uniform `U_m : Ω → BitString m`:
the pair `(h_p(X), h_p)` is `(ε / 2)`-close to `(U_m, h_p)`. -/
theorem leftover_hash_lemma_rv {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} {k ε : ℝ} (hε : 0 < ε)
    {ℋ : Finset (U → BitString m)} (hℋ : InformationTheory.IsUniversalHashFinset d ℋ)
    (hm : (m : ℝ) = k - 2 * Real.logb 2 (1 / ε))
    {X : Ω → U} {h_p : Ω → ↥ℋ} {U_m : Ω → BitString m}
    (hX : AEMeasurable X P) (hhp : AEMeasurable h_p P) (hUm : AEMeasurable U_m P)
    (hXk : IsKSourceRV k P X hX)
    (hXhp : ProbabilityTheory.IndepFun X h_p P)
    (hhp_unif : InformationTheory.rvPMF P h_p hhp =
      @PMF.uniformFintype ↥ℋ _ hℋ.nonempty_coe)
    (hUm_indep : ProbabilityTheory.IndepFun U_m (fun ω ↦ (X ω, h_p ω)) P)
    (hUm_unif : InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m)) :
    IsEpsClose (ε / 2) P
      (fun ω ↦ (pulsarRNGFinset ℋ (X ω) (h_p ω), h_p ω))
      (fun ω ↦ (U_m ω, h_p ω))
      ((measurable_of_finite fun xs : U × ↥ℋ ↦
        (pulsarRNGFinset ℋ xs.1 xs.2, xs.2)).comp_aemeasurable (hX.prodMk hhp))
      (hUm.prodMk hhp) := by
  let _ : Nonempty ↥ℋ := hℋ.nonempty_coe
  have hExt := leftover_hash_lemma hε hℋ hm
  have hunif := rvPMF_prod_uniform_aux hUm_indep hhp_unif hUm_unif
  rw [isEpsClose_iff, rvStatisticalDistance_def, hunif]
  exact hExt.indepFun_statisticalDistance_le hX hhp hXhp
    (by rwa [← isKSourceRV_def]) hhp_unif

end LeftoverHashLemma

/-! ### Main Theorem: Pulsar RNG Strong-Extractor Guarantees -/

section MainTheorem

/-- **Main Theorem (strong seeded extractor form)**: for any finite nonempty pulsar universe `U`,
`ε > 0`, and universal hash family `ℋ : Finset (U → BitString m)` of size `2 ^ d`, the Pulsar RNG
`pulsarRNGFinset ℋ` is a strong `(m + 2 * log₂(1 / ε), ε / 2)`-seeded extractor with seed length
`d` (`|↥ℋ| = 2 ^ d`) and output length `m`. -/
theorem pulsarRNG_isStrongSeededExtractor {U : Type*} [Fintype U] [Nonempty U]
    {d m : ℕ} {ε : ℝ} (hε : 0 < ε) {ℋ : Finset (U → BitString m)}
    (hℋ : InformationTheory.IsUniversalHashFinset d ℋ) :
    @InformationTheory.IsStrongSeededExtractor U ↥ℋ (BitString m) _ _ _ hℋ.nonempty_coe _ _
      ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) (ε / 2) (pulsarRNGFinset ℋ) :=
  leftover_hash_lemma hε hℋ (by ring)

/-- Corollary of `pulsarRNG_isStrongSeededExtractor` with statistical distance threshold `ε`
(since `ε / 2 ≤ ε` for `ε > 0`). -/
theorem pulsarRNG_isStrongSeededExtractor_eps {U : Type*} [Fintype U] [Nonempty U]
    {d m : ℕ} {ε : ℝ} (hε : 0 < ε) {ℋ : Finset (U → BitString m)}
    (hℋ : InformationTheory.IsUniversalHashFinset d ℋ) :
    @InformationTheory.IsStrongSeededExtractor U ↥ℋ (BitString m) _ _ _ hℋ.nonempty_coe _ _
      ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) ε (pulsarRNGFinset ℋ) := by
  let _ : Nonempty ↥ℋ := hℋ.nonempty_coe
  exact (pulsarRNG_isStrongSeededExtractor hε hℋ).mono le_rfl (by linarith)

/-- **Main Theorem (bitstring `IsRandomnessExtractor` form)**: for any universal hash collection
`ℋ` of size `2 ^ d` from `BitString n` to `BitString m`, any `d`-bit seed indexing
`e : BitString d ≃ ↥ℋ`, and any `ε > 0`, the Pulsar RNG map `(x, s) ↦ (e s)(x)` is a strong
`(m + 2 * log₂(1 / ε), ε / 2)`-randomness extractor with seed length `d` and output length `m`. -/
theorem pulsarRNG_isRandomnessExtractor {n d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ℋ : Finset (BitString n → BitString m)} (hℋ : IsBitstringUniversalHash n d m ℋ)
    (e : BitString d ≃ ↥ℋ) :
    IsRandomnessExtractor.{u} n d m ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) (ε / 2)
      (fun xs ↦ pulsarRNGFinset ℋ xs.1 (e xs.2)) :=
  leftover_hash_lemma_bitstring hε hℋ e (by ring)

/-- Existential `d`-bit seed indexing version of `pulsarRNG_isRandomnessExtractor`. -/
theorem pulsarRNG_isRandomnessExtractor_exists {n d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ℋ : Finset (BitString n → BitString m)} (hℋ : IsBitstringUniversalHash n d m ℋ) :
    ∃ e : BitString d ≃ ↥ℋ,
      IsRandomnessExtractor.{u} n d m ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) (ε / 2)
        (fun xs ↦ pulsarRNGFinset ℋ xs.1 (e xs.2)) :=
  leftover_hash_lemma_bitstring_exists hε hℋ (by ring)

/-- **Main Theorem (end-to-end Pulsar timing-variation closeness)**: combining the pulsar timing
entropy assumption `IsPulsarTimingSource k P P_X hPX` with `leftover_hash_lemma_rv`, whenever
`m + 2 * log₂(1 / ε) ≤ k` (`ε > 0`) and `ℋ` is a universal hash family of size `2 ^ d` with
output length `m`, the Pulsar RNG output paired with an independent uniform seed `h_p` is
`(ε / 2)`-close in statistical distance to `(U_m, h_p)`. -/
theorem pulsarRNG_timing_source_epsClose {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} {k ε : ℝ} (hε : 0 < ε)
    {ℋ : Finset (U → BitString m)} (hℋ : InformationTheory.IsUniversalHashFinset d ℋ)
    {P_X : Ω → U} {h_p : Ω → ↥ℋ} {U_m : Ω → BitString m}
    (hPX : AEMeasurable P_X P) (hhp : AEMeasurable h_p P) (hUm : AEMeasurable U_m P)
    (hPulsar : IsPulsarTimingSource k P P_X hPX)
    (hk : (m : ℝ) + 2 * Real.logb 2 (1 / ε) ≤ k)
    (hPX_hp : ProbabilityTheory.IndepFun P_X h_p P)
    (hhp_unif : InformationTheory.rvPMF P h_p hhp =
      @PMF.uniformFintype ↥ℋ _ hℋ.nonempty_coe)
    (hUm_indep : ProbabilityTheory.IndepFun U_m (fun ω ↦ (P_X ω, h_p ω)) P)
    (hUm_unif : InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m)) :
    IsEpsClose (ε / 2) P
      (fun ω ↦ (pulsarRNGFinset ℋ (P_X ω) (h_p ω), h_p ω))
      (fun ω ↦ (U_m ω, h_p ω))
      ((measurable_of_finite fun xs : U × ↥ℋ ↦
        (pulsarRNGFinset ℋ xs.1 xs.2, xs.2)).comp_aemeasurable (hPX.prodMk hhp))
      (hUm.prodMk hhp) := by
  have hPX_k' : IsKSourceRV ((m : ℝ) + 2 * Real.logb 2 (1 / ε)) P P_X hPX :=
    hPulsar.isKSourceRV.mono hk
  exact leftover_hash_lemma_rv hε hℋ (by ring) hPX hhp hUm hPX_k' hPX_hp hhp_unif hUm_indep
    hUm_unif

/-- Full-`ε` corollary of `pulsarRNG_timing_source_epsClose`: under the same hypotheses,
`(pulsarRNGFinset ℋ (P_X ω) (h_p ω), h_p ω)` is `ε`-close to `(U_m ω, h_p ω)`. -/
theorem pulsarRNG_timing_source_epsClose_full {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} {k ε : ℝ} (hε : 0 < ε)
    {ℋ : Finset (U → BitString m)} (hℋ : InformationTheory.IsUniversalHashFinset d ℋ)
    {P_X : Ω → U} {h_p : Ω → ↥ℋ} {U_m : Ω → BitString m}
    (hPX : AEMeasurable P_X P) (hhp : AEMeasurable h_p P) (hUm : AEMeasurable U_m P)
    (hPulsar : IsPulsarTimingSource k P P_X hPX)
    (hk : (m : ℝ) + 2 * Real.logb 2 (1 / ε) ≤ k)
    (hPX_hp : ProbabilityTheory.IndepFun P_X h_p P)
    (hhp_unif : InformationTheory.rvPMF P h_p hhp =
      @PMF.uniformFintype ↥ℋ _ hℋ.nonempty_coe)
    (hUm_indep : ProbabilityTheory.IndepFun U_m (fun ω ↦ (P_X ω, h_p ω)) P)
    (hUm_unif : InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m)) :
    IsEpsClose ε P
      (fun ω ↦ (pulsarRNGFinset ℋ (P_X ω) (h_p ω), h_p ω))
      (fun ω ↦ (U_m ω, h_p ω))
      ((measurable_of_finite fun xs : U × ↥ℋ ↦
        (pulsarRNGFinset ℋ xs.1 xs.2, xs.2)).comp_aemeasurable (hPX.prodMk hhp))
      (hUm.prodMk hhp) :=
  (pulsarRNG_timing_source_epsClose hε hℋ hPX hhp hUm hPulsar hk hPX_hp hhp_unif hUm_indep
    hUm_unif).mono (by linarith)

/-- Achievable extraction from any pulsar source with non-trivial min-entropy `k > 0`: for every
output length `m` satisfying `(m : ℝ) < k`, setting `ε = 2 ^ (-(k - m) / 2)` yields `0 < ε`,
`ε / 2 < 1 / 2`, `m + 2 * log₂(1 / ε) = k`, and `(ε / 2)`-closeness of Pulsar RNG to uniform. -/
theorem pulsarRNG_achievable_of_pulsarTimingSource {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} {k : ℝ}
    {ℋ : Finset (U → BitString m)} (hℋ : InformationTheory.IsUniversalHashFinset d ℋ)
    {P_X : Ω → U} {h_p : Ω → ↥ℋ} {U_m : Ω → BitString m}
    (hPX : AEMeasurable P_X P) (hhp : AEMeasurable h_p P) (hUm : AEMeasurable U_m P)
    (hPulsar : IsPulsarTimingSource k P P_X hPX) (hm : (m : ℝ) < k)
    (hPX_hp : ProbabilityTheory.IndepFun P_X h_p P)
    (hhp_unif : InformationTheory.rvPMF P h_p hhp =
      @PMF.uniformFintype ↥ℋ _ hℋ.nonempty_coe)
    (hUm_indep : ProbabilityTheory.IndepFun U_m (fun ω ↦ (P_X ω, h_p ω)) P)
    (hUm_unif : InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m)) :
    let ε := (2 : ℝ) ^ (-((k - (m : ℝ)) / 2))
    0 < ε ∧ ε / 2 < 1 / 2 ∧ (m : ℝ) + 2 * Real.logb 2 (1 / ε) = k ∧
      IsEpsClose (ε / 2) P
        (fun ω ↦ (pulsarRNGFinset ℋ (P_X ω) (h_p ω), h_p ω))
        (fun ω ↦ (U_m ω, h_p ω))
        ((measurable_of_finite fun xs : U × ↥ℋ ↦
          (pulsarRNGFinset ℋ xs.1 xs.2, xs.2)).comp_aemeasurable (hPX.prodMk hhp))
        (hUm.prodMk hhp) := by
  intro ε
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos zero_lt_two _
  have hε_lt_one : ε < 1 := by
    dsimp [ε]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlog : (m : ℝ) + 2 * Real.logb 2 (1 / ε) = k := by
    have hinv : 1 / ε = (2 : ℝ) ^ ((k - (m : ℝ)) / 2) := by
      dsimp [ε]
      rw [one_div, ← Real.rpow_neg zero_le_two, neg_neg]
    rw [hinv, Real.logb_rpow zero_lt_two (by norm_num)]
    ring
  refine ⟨hε_pos, by linarith, hlog, ?_⟩
  exact pulsarRNG_timing_source_epsClose hε_pos hℋ hPX hhp hUm hPulsar hlog.le hPX_hp
    hhp_unif hUm_indep hUm_unif

end MainTheorem

/-! ### Concrete $8$-Bit $\mathrm{GF}(2^8)$ Joint Non-Vacuity Witness -/

section ConcreteWitness

private def padTwoZeros (y : BitString 6) : BitString 8 :=
  fun i ↦ if h : 2 ≤ i.1 then y ⟨i.1 - 2, by omega⟩ else false

private lemma injective_padTwoZeros : Function.Injective padTwoZeros := by
  intro y₁ y₂ hEq
  ext j
  have hj := congrArg (fun f ↦ f ⟨j.1 + 2, by omega⟩) hEq
  simpa [padTwoZeros] using hj

private lemma pmfMinEntropyBits_padTwoZeros :
    InformationTheory.pmfMinEntropyBits
      ((PMF.uniformFintype (BitString 6)).map padTwoZeros) = 6 := by
  classical
  let p := (PMF.uniformFintype (BitString 6)).map padTwoZeros
  have hmass : ∀ x : BitString 8,
      (p x).toReal = if ∃ y : BitString 6, padTwoZeros y = x then (64 : ℝ)⁻¹ else 0 := by
    intro x
    by_cases hx : ∃ y : BitString 6, padTwoZeros y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨y, rfl⟩ h]
      have hval : p (padTwoZeros y) = (64 : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single y]
        · simp only [↓reduceIte, PMF.uniformFintype_apply, card_bitString]
          norm_num
        · intro y' hy'
          have hne : padTwoZeros y ≠ padTwoZeros y' := fun hEq ↦
            hy' (injective_padTwoZeros hEq).symm
          simp [hne]
      rw [hval, ENNReal.toReal_inv]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      have hval : p x = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun y ↦ ?_
        have hne : x ≠ padTwoZeros y := fun hEq ↦ hx ⟨y, hEq.symm⟩
        simp [hne]
      rw [hval, ENNReal.toReal_zero]
  have hmax : InformationTheory.pmfMaxProb p = (64 : ℝ)⁻¹ := by
    refine le_antisymm ?_ ?_
    · rw [InformationTheory.pmfMaxProb_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
      rw [hmass x]
      split_ifs <;> norm_num
    · have hy0 := InformationTheory.le_pmfMaxProb p (padTwoZeros fun _ ↦ false)
      rw [hmass] at hy0
      simpa using hy0
  rw [InformationTheory.pmfMinEntropyBits_def, hmax]
  have h64 : (64 : ℝ)⁻¹ = (2 : ℝ) ^ (-6 : ℝ) := by norm_num
  rw [h64, Real.logb_rpow zero_lt_two (by norm_num)]
  ring

private lemma padTwoZeros_pmf_ne_uniform :
    (PMF.uniformFintype (BitString 6)).map padTwoZeros ≠ PMF.uniformFintype (BitString 8) := by
  intro hEq
  let ones : BitString 8 := fun _ ↦ true
  have h0 : ((PMF.uniformFintype (BitString 6)).map padTwoZeros) ones = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    have hne : ones ≠ padTwoZeros y := by
      intro h
      have hbit := congrArg (fun f ↦ f ⟨0, by decide⟩) h
      simp [ones, padTwoZeros] at hbit
    simp [hne]
  have hpos : PMF.uniformFintype (BitString 8) ones ≠ 0 := by
    rw [PMF.uniformFintype_apply, card_bitString]
    norm_num
  exact hpos (hEq ▸ h0)

private lemma pmf_prod_map_fst_aux {α β : Type*} (r : PMF α) (s : PMF β) :
    (r.prod s).map Prod.fst = r := by
  ext a
  rw [PMF.map_fst_apply]
  simp_rw [PMF.prod_apply, ENNReal.tsum_mul_left, s.tsum_coe, mul_one]

private lemma pmf_prod_map_snd_aux {α β : Type*} (r : PMF α) (s : PMF β) :
    (r.prod s).map Prod.snd = s := by
  ext b
  rw [PMF.map_snd_apply]
  simp_rw [PMF.prod_apply, ENNReal.tsum_mul_right, r.tsum_coe, one_mul]

private lemma rvPMF_toMeasure_map_aux {α β : Type*} [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF α) (f : α → β) (hf : Measurable f) :
    InformationTheory.rvPMF μ.toMeasure f hf.aemeasurable = μ.map f := by
  refine PMF.toMeasure_inj.mp ?_
  rw [InformationTheory.rvPMF_def, Measure.toPMF_toMeasure, PMF.toMeasure_map f μ hf]

/-- Concrete non-degenerate $8$-bit witness on `GF(2^8)`: there exist a probability space
`(Ω, P)`, a biased $8$-bit pulsar timing source `P_X` (supported on `64 < 256` states, with
min-entropy `6` bits and per-bit min-entropy `3 / 4 ∈ (0, 1)`), an explicit `256`-element
`GF(2^8)` universal hash family `ℋ` into `2`-bit strings, and independent uniform `h_p` and
`U_2` jointly satisfying `IsPulsarTimingSource`, `IsBitstringUniversalHash 8 8 2`,
`2 + 2 * log₂(1 / (1 / 4)) = 6`, and `(1 / 8)`-closeness of Pulsar RNG to uniform. -/
theorem exists_nondegenerate_pulsarRNG_8bit_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℋ : Finset (BitString 8 → BitString 2)) (hℋ : IsBitstringUniversalHash 8 8 2 ℋ)
      (P_X : Ω → BitString 8) (h_p : Ω → ↥ℋ) (U_2 : Ω → BitString 2)
      (hPX : AEMeasurable P_X P) (hhp : AEMeasurable h_p P) (hU2 : AEMeasurable U_2 P),
      ℋ.card = 256 ∧
      IsPulsarTimingSource 6 P P_X hPX ∧
      rvMinEntropyPerBit P P_X hPX = 3 / 4 ∧
      InformationTheory.rvPMF P P_X hPX ≠ PMF.uniformFintype (BitString 8) ∧
      ProbabilityTheory.IndepFun P_X h_p P ∧
      InformationTheory.rvPMF P h_p hhp =
        @PMF.uniformFintype ↥ℋ _
          ((isBitstringUniversalHash_iff 8 8 2 ℋ).mp hℋ).nonempty_coe ∧
      ProbabilityTheory.IndepFun U_2 (fun ω ↦ (P_X ω, h_p ω)) P ∧
      InformationTheory.rvPMF P U_2 hU2 = PMF.uniformFintype (BitString 2) ∧
      (2 : ℝ) + 2 * Real.logb 2 (1 / (1 / 4 : ℝ)) = 6 ∧
      IsEpsClose (1 / 8) P
        (fun ω ↦ (pulsarRNGFinset ℋ (P_X ω) (h_p ω), h_p ω))
        (fun ω ↦ (U_2 ω, h_p ω))
        ((measurable_of_finite fun xs : BitString 8 × ↥ℋ ↦
          (pulsarRNGFinset ℋ xs.1 xs.2, xs.2)).comp_aemeasurable (hPX.prodMk hhp))
        (hU2.prodMk hhp) := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  let ℋ : Finset (BitString 8 → BitString 2) :=
    InformationTheory.gfBitstringHashFinset 8 2 (by decide) (by decide)
  have hℋ_fin : InformationTheory.IsUniversalHashFinset 8 ℋ :=
    InformationTheory.isUniversalHashFinset_gfBitstringHashFinset
      8 2 (by decide) (by decide) (by decide)
  have hℋ : IsBitstringUniversalHash 8 8 2 ℋ :=
    (isBitstringUniversalHash_iff 8 8 2 ℋ).mpr hℋ_fin
  let _ : Nonempty ↥ℋ := hℋ_fin.nonempty_coe
  let p₈ : PMF (BitString 8) := (PMF.uniformFintype (BitString 6)).map padTwoZeros
  let q : PMF (BitString 8 × ↥ℋ) := p₈.prod (PMF.uniformFintype ↥ℋ)
  let μ : PMF ((BitString 8 × ↥ℋ) × BitString 2) :=
    q.prod (PMF.uniformFintype (BitString 2))
  let Ω := (BitString 8 × ↥ℋ) × BitString 2
  let P : Measure Ω := μ.toMeasure
  let P_X : Ω → BitString 8 := fun ω ↦ ω.1.1
  let h_p : Ω → ↥ℋ := fun ω ↦ ω.1.2
  let U_2 : Ω → BitString 2 := fun ω ↦ ω.2
  have hPX_m : Measurable P_X := measurable_fst.comp measurable_fst
  have hhp_m : Measurable h_p := measurable_snd.comp measurable_fst
  have hU2_m : Measurable U_2 := measurable_snd
  have hμ_fst : μ.map Prod.fst = q := pmf_prod_map_fst_aux q _
  have hPX_pmf : μ.map P_X = p₈ := by
    change μ.map (Prod.fst ∘ Prod.fst) = p₈
    rw [← PMF.map_comp, hμ_fst, pmf_prod_map_fst_aux]
  have hhp_pmf : μ.map h_p = PMF.uniformFintype ↥ℋ := by
    change μ.map (Prod.snd ∘ Prod.fst) = PMF.uniformFintype ↥ℋ
    rw [← PMF.map_comp, hμ_fst, pmf_prod_map_snd_aux]
  have hU2_pmf : μ.map U_2 = PMF.uniformFintype (BitString 2) := pmf_prod_map_snd_aux q _
  have hPX_law : InformationTheory.rvPMF P P_X hPX_m.aemeasurable = p₈ :=
    (rvPMF_toMeasure_map_aux μ P_X hPX_m).trans hPX_pmf
  have hhp_law : InformationTheory.rvPMF P h_p hhp_m.aemeasurable = PMF.uniformFintype ↥ℋ :=
    (rvPMF_toMeasure_map_aux μ h_p hhp_m).trans hhp_pmf
  have hU2_law : InformationTheory.rvPMF P U_2 hU2_m.aemeasurable =
      PMF.uniformFintype (BitString 2) := (rvPMF_toMeasure_map_aux μ U_2 hU2_m).trans hU2_pmf
  have hmin6 : rvMinEntropy P P_X hPX_m.aemeasurable = 6 := by
    rw [rvMinEntropy_def, InformationTheory.minEntropyBits_def, hPX_law]
    exact pmfMinEntropyBits_padTwoZeros
  have hPulsar : IsPulsarTimingSource 6 P P_X hPX_m.aemeasurable := by
    rw [isPulsarTimingSource_iff, isKSourceRV_iff, hmin6]
    exact ⟨by norm_num, le_rfl⟩
  have hPerBit : rvMinEntropyPerBit P P_X hPX_m.aemeasurable = 3 / 4 := by
    rw [rvMinEntropyPerBit_def, hmin6]
    norm_num
  have hPX_hp : ProbabilityTheory.IndepFun P_X h_p P := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hPX_m.aemeasurable hhp_m.aemeasurable]
    change P.map Prod.fst = (P.map P_X).prod (P.map h_p)
    rw [PMF.toMeasure_map Prod.fst μ measurable_fst, hμ_fst, ← toMeasure_prod_pmf_aux,
      PMF.toMeasure_map P_X μ hPX_m, hPX_pmf, PMF.toMeasure_map h_p μ hhp_m, hhp_pmf]
  have hU2_indep : ProbabilityTheory.IndepFun U_2 (fun ω ↦ (P_X ω, h_p ω)) P := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hU2_m.aemeasurable measurable_fst.aemeasurable]
    change P.map Prod.swap = (P.map U_2).prod (P.map Prod.fst)
    have hP : P = q.toMeasure.prod (PMF.uniformFintype (BitString 2)).toMeasure :=
      (toMeasure_prod_pmf_aux q _).symm
    rw [PMF.toMeasure_map U_2 μ hU2_m, hU2_pmf,
      PMF.toMeasure_map Prod.fst μ measurable_fst, hμ_fst, hP, Measure.prod_swap]
  have hparam : (2 : ℝ) + 2 * Real.logb 2 (1 / (1 / 4 : ℝ)) = 6 := by
    have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow zero_lt_two (by norm_num)]
    norm_num
  have hclose := pulsarRNG_timing_source_epsClose (ε := 1 / 4) (by norm_num) hℋ_fin
    hPX_m.aemeasurable hhp_m.aemeasurable hU2_m.aemeasurable hPulsar hparam.le hPX_hp
    hhp_law hU2_indep hU2_law
  have h18 : ((1 / 4 : ℝ) / 2) = 1 / 8 := by norm_num
  rw [h18] at hclose
  have hcard256 : ℋ.card = 256 := by
    have hc := (InformationTheory.isUniversalHashFinset_iff.mp hℋ_fin).1
    norm_num at hc
    exact hc
  refine ⟨Ω, inferInstance, P, inferInstance, ℋ, hℋ, P_X, h_p, U_2,
    hPX_m.aemeasurable, hhp_m.aemeasurable, hU2_m.aemeasurable,
    hcard256, hPulsar, hPerBit, hPX_law ▸ padTwoZeros_pmf_ne_uniform,
    hPX_hp, hhp_law, hU2_indep, hU2_law, hparam, hclose⟩

end ConcreteWitness

end Papers.arxiv_2502_18430

end
