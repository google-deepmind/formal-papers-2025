module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2507_05719.MultisetVandermonde

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.IntervalCases

/-!
# Frequentist Learning Pushforwards, Trinomial Urn Example, and Boltzmann-on-Multiple-Multisets

This module proves preservation of multivariate hypergeometric, Pólya, and nomial draw
distributions under frequentist learning `Papers.arxiv_2507_05719.flrn`, verifies the binary
specialization to `hypergeometricPMF` and the concrete trinomial urn example, and constructs the
Boltzmann-on-multiple-multisets distribution `Papers.arxiv_2507_05719.boltzmannMultiMlt` from
Subsection 8.3 of Bart Jacobs (`arXiv:2507.05719`).

## Main declarations

* `Papers.arxiv_2507_05719.flrn_bind_hypergeometric`,
  `Papers.arxiv_2507_05719.flrn_bind_polya`,
  `Papers.arxiv_2507_05719.flrn_bind_nomial`: Pushforward of each draw distribution along
  `Papers.arxiv_2507_05719.flrn` recovers `Papers.arxiv_2507_05719.flrn` of the urn multiset.
* `Papers.arxiv_2507_05719.nomialPMF_two_eq_hypergeometric`,
  `Papers.arxiv_2507_05719.nomialCardPMF_eq_hypergeometric_of_card_two`: Binary specialization
  of `nomialPMF` and `nomialCardPMF` to `hypergeometricPMF`.
* `Papers.arxiv_2507_05719.finThreeSym`, `Papers.arxiv_2507_05719.nomialExampleUrn`,
  `Papers.arxiv_2507_05719.support_nomialPMF_example`,
  `Papers.arxiv_2507_05719.nomialPMF_example`: Concrete `N = 3, L = 9, i = 15` trinomial urn
  example with all nine support probabilities.
* `Papers.arxiv_2507_05719.boltzmannMultiMlt`,
  `Papers.arxiv_2507_05719.boltzmannMultiMlt_apply`,
  `Papers.arxiv_2507_05719.support_boltzmannMultiMlt`: Boltzmann-on-multiple-multisets
  distribution on `(x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X))`.

## Source correspondence

Formalizes the frequentist-learning identities, binary specialization, trinomial urn example, and
Boltzmann-on-multiple-multisets distribution of Subsection 8.3 of
Bart Jacobs, *"Discrete Boltzmann distributions via multisets and their coefficients"*,
`arXiv:2507.05719` (`boltzmann-coefficients.tex`):

* Frequentist learning on hypergeometric, Pólya, and nomial distributions (`\label{FlrnDrawEqn}`
  and the display following `\label{NomialDstEqn}`):
  `Papers.arxiv_2507_05719.flrn_bind_hypergeometric`,
  `Papers.arxiv_2507_05719.flrn_bind_polya`,
  `Papers.arxiv_2507_05719.flrn_bind_nomial`.
* Binary specialization and trinomial urn example:
  `Papers.arxiv_2507_05719.nomialPMF_two_eq_hypergeometric`,
  `Papers.arxiv_2507_05719.nomialCardPMF_eq_hypergeometric_of_card_two`,
  `Papers.arxiv_2507_05719.support_nomialPMF_example`,
  `Papers.arxiv_2507_05719.nomialPMF_example`.
* Boltzmann-on-multiple-multisets distribution: `Papers.arxiv_2507_05719.boltzmannMultiMlt`,
  `Papers.arxiv_2507_05719.boltzmannMultiMlt_apply`,
  `Papers.arxiv_2507_05719.support_boltzmannMultiMlt`.

## Formalization Notes

* Subsection `\label{NomialDstSubsec}` assumes `\one \le \psi` for `\polya[K](\psi)`, whereas
  `flrn_bind_polya` only requires `1 ≤ L`.
* In the definition of `\boltzmannmltmlt[N, \psi](i)`, the energy constraint subscript prints
  `E` instead of `i` (where `i` is the total energy parameter and appears in `C_N(K, i)`).
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

/-! ### Frequentist learning pushforward identities -/

private lemma sum_sym_prod_mul_count {X : Type*} [Fintype X] [DecidableEq X] (f : ℕ → ℕ → ℕ)
    (hf0 : ∀ k, f 0 k = if k = 0 then 1 else 0)
    (hfadd : ∀ a b k, f (a + b) k = ∑ p ∈ Finset.antidiagonal k, f a p.1 * f b p.2)
    {L : ℕ} (ψ : Sym X L) (k : ℕ) (x : X) :
    ∑ φ : Sym X k, (∏ y : X, f (ψ.val.count y) (φ.val.count y)) * φ.val.count x =
      ∑ p ∈ Finset.antidiagonal k,
        (f (ψ.val.count x) p.1 * p.1) * f (L - ψ.val.count x) p.2 := by
  rw [sum_sym_eq_sum_piAntidiag k (fun χ ↦ (∏ y : X, f (ψ.val.count y) (χ y)) * χ x)]
  have huniv : (Finset.univ : Finset X) = Finset.cons x (Finset.univ.erase x)
      (Finset.notMem_erase x Finset.univ) := by
    ext y
    simp
  rw [huniv, Finset.piAntidiag_cons (Finset.notMem_erase x Finset.univ) k, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_map]
  have hterm :
      ∀ χ ∈ (Finset.univ.erase x).piAntidiag p.2,
        (∏ y ∈ Finset.cons x (Finset.univ.erase x) (Finset.notMem_erase x Finset.univ),
            f (ψ.val.count y)
              (addRightEmbedding (fun t ↦ if t = x then p.1 else 0) χ y)) *
            addRightEmbedding (fun t ↦ if t = x then p.1 else 0) χ x =
          (f (ψ.val.count x) p.1 * p.1) *
            ∏ y ∈ Finset.univ.erase x, f (ψ.val.count y) (χ y) := by
    intro χ hχ
    rw [Finset.mem_piAntidiag] at hχ
    have hχx : χ x = 0 := by
      by_contra hne
      exact Finset.notMem_erase x Finset.univ (hχ.2 x hne)
    rw [Finset.prod_cons, addRightEmbedding_apply, Pi.add_apply, ite_eq_left rfl,
      hχx, Nat.zero_add]
    have hprod :
        ∏ y ∈ Finset.univ.erase x,
            f (ψ.val.count y) ((χ + fun t ↦ if t = x then p.1 else 0) y) =
          ∏ y ∈ Finset.univ.erase x, f (ψ.val.count y) (χ y) := by
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hne : y ≠ x := Finset.ne_of_mem_erase hy
      rw [Pi.add_apply, ite_eq_right hne, Nat.add_zero]
    rw [hprod]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_piAntidiag_prod_eq f hf0 hfadd (Finset.univ.erase x)]
  have hsub : ∑ y ∈ Finset.univ.erase x, ψ.val.count y = L - ψ.val.count x := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset X) (fun y ↦ ψ.val.count y)
      (Finset.mem_univ x)
    rw [sum_count_eq_size] at hadd
    omega
  rw [hsub]

private lemma flrn_bind_of_weighted_count {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) {D : ℕ} (hD : 0 < D) (w : Sym X K → ℕ) (ψ : Sym X L)
    (P : PMF (Sym X K)) (hP : ∀ φ, P φ = (w φ : ℝ≥0∞) / (D : ℝ≥0∞))
    (hcount : ∀ x : X, L * ∑ φ : Sym X K, w φ * φ.val.count x = ψ.val.count x * (D * K)) :
    P.bind (flrn hK) = flrn hL ψ := by
  refine PMF.ext fun x ↦ ?_
  rw [PMF.bind_apply, tsum_fintype, flrn_apply]
  have hterm :
      ∀ φ : Sym X K, P φ * flrn hK φ x =
        ((w φ * φ.val.count x : ℕ) : ℝ≥0∞) * ((D * K : ℕ) : ℝ≥0∞)⁻¹ := by
    intro φ
    rw [hP φ, flrn_apply, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hD.ne'))
        (Or.inr (Nat.cast_ne_zero.mpr (by omega)))]
    ring
  rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ, ← Finset.sum_mul, ← Nat.cast_sum,
    ← div_eq_mul_inv]
  have hL_ne : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDK_ne : ((D * K : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hD.ne' (by omega))
  calc
    ((∑ φ : Sym X K, w φ * φ.val.count x : ℕ) : ℝ≥0∞) / ((D * K : ℕ) : ℝ≥0∞)
      = ((L : ℝ≥0∞) * ((∑ φ : Sym X K, w φ * φ.val.count x : ℕ) : ℝ≥0∞)) /
          ((L : ℝ≥0∞) * ((D * K : ℕ) : ℝ≥0∞)) :=
        (ENNReal.mul_div_mul_left _ _ hL_ne (ENNReal.natCast_ne_top L)).symm
    _ = ((L * ∑ φ : Sym X K, w φ * φ.val.count x : ℕ) : ℝ≥0∞) /
          ((L * (D * K) : ℕ) : ℝ≥0∞) := by
        simp only [Nat.cast_mul]
    _ = ((ψ.val.count x * (D * K) : ℕ) : ℝ≥0∞) / ((L * (D * K) : ℕ) : ℝ≥0∞) := by
        rw [hcount x]
    _ = ((ψ.val.count x : ℝ≥0∞) * ((D * K : ℕ) : ℝ≥0∞)) /
          ((L : ℝ≥0∞) * ((D * K : ℕ) : ℝ≥0∞)) := by
        simp only [Nat.cast_mul]
    _ = (ψ.val.count x : ℝ≥0∞) / (L : ℝ≥0∞) :=
        ENNReal.mul_div_mul_right _ _ hDK_ne (ENNReal.natCast_ne_top _)

/-- Frequentist learning pushforward of `hypergeometricPMF hKL ψ` recovers `flrn` of `ψ`. -/
theorem flrn_bind_hypergeometric {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hK : 1 ≤ K) (hKL : K ≤ L) (ψ : Sym X L) :
    (hypergeometricPMF hKL ψ).bind (flrn hK) = flrn (hK.trans hKL) ψ := by
  refine flrn_bind_of_weighted_count (hK.trans hKL) hK (Nat.choose_pos hKL)
    (multisetChoose ψ) ψ (hypergeometricPMF hKL ψ) (hypergeometricPMF_apply hKL ψ) fun x ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp_rw [multisetChoose_def]
  rw [sum_sym_prod_mul_count Nat.choose (fun n ↦ by cases n <;> simp) Nat.add_choose_eq ψ
    (k + 1) x, Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  have hmul :
      ∀ a : ℕ, (ψ.val.count x).choose (a + 1) * (a + 1) =
        ψ.val.count x * (ψ.val.count x - 1).choose a := by
    intro a
    cases hcx : ψ.val.count x with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      exact (Nat.add_one_mul_choose_eq m a).symm
  have hsum :
      ∑ p ∈ Finset.antidiagonal k,
          ((ψ.val.count x).choose (p.1 + 1) * (p.1 + 1)) * (L - ψ.val.count x).choose p.2 =
        ψ.val.count x * (L - 1).choose k := by
    calc
      ∑ p ∈ Finset.antidiagonal k,
          ((ψ.val.count x).choose (p.1 + 1) * (p.1 + 1)) * (L - ψ.val.count x).choose p.2
        = ∑ p ∈ Finset.antidiagonal k,
            ψ.val.count x * ((ψ.val.count x - 1).choose p.1 * (L - ψ.val.count x).choose p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hmul p.1, Nat.mul_assoc]
      _ = ψ.val.count x *
            ∑ p ∈ Finset.antidiagonal k,
              (ψ.val.count x - 1).choose p.1 * (L - ψ.val.count x).choose p.2 :=
          (Finset.mul_sum ..).symm
      _ = ψ.val.count x * ((ψ.val.count x - 1) + (L - ψ.val.count x)).choose k := by
          rw [← Nat.add_choose_eq]
      _ = ψ.val.count x * (L - 1).choose k := by
          cases hcx : ψ.val.count x with
          | zero => simp
          | succ m =>
            have hcx_le : m + 1 ≤ L := by
              rw [← hcx]
              exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ x)).trans_eq (sum_count_eq_size ψ)
            have hadd : m + 1 - 1 + (L - (m + 1)) = L - 1 := by omega
            rw [hadd]
  rw [hsum]
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' (hK.trans hKL)
  have hL : (L' + 1) * L'.choose k = (L' + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq L' k
  calc
    (L' + 1) * (ψ.val.count x * ((L' + 1 - 1).choose k))
      = ψ.val.count x * ((L' + 1) * L'.choose k) := by
        rw [Nat.add_sub_cancel]
        ring
    _ = ψ.val.count x * ((L' + 1).choose (k + 1) * (k + 1)) := by rw [hL]

/-- Frequentist learning pushforward of `polyaPMF hL ψ K` recovers `flrn` of `ψ`. -/
theorem flrn_bind_polya {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (ψ : Sym X L) :
    (polyaPMF hL ψ K).bind (flrn hK) = flrn hL ψ := by
  refine flrn_bind_of_weighted_count hL hK (multichoose_pos hL K)
    (multisetMultichoose ψ) ψ (polyaPMF hL ψ K) (polyaPMF_apply hL ψ K) fun x ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp_rw [multisetMultichoose_def]
  rw [sum_sym_prod_mul_count Nat.multichoose (fun n ↦ by cases n <;> simp)
      multichoose_add_eq_sum_antidiagonal ψ (k + 1) x,
    Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  have hcx_le : ψ.val.count x ≤ L :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_eq
      (sum_count_eq_size ψ)
  have hsum :
      ∑ p ∈ Finset.antidiagonal k,
          (Nat.multichoose (ψ.val.count x) (p.1 + 1) * (p.1 + 1)) *
            Nat.multichoose (L - ψ.val.count x) p.2 =
        ψ.val.count x * Nat.multichoose (L + 1) k := by
    calc
      ∑ p ∈ Finset.antidiagonal k,
          (Nat.multichoose (ψ.val.count x) (p.1 + 1) * (p.1 + 1)) *
            Nat.multichoose (L - ψ.val.count x) p.2
        = ∑ p ∈ Finset.antidiagonal k,
            ψ.val.count x * (Nat.multichoose (ψ.val.count x + 1) p.1 *
              Nat.multichoose (L - ψ.val.count x) p.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [multichoose_succ_mul, Nat.mul_assoc]
      _ = ψ.val.count x *
            ∑ p ∈ Finset.antidiagonal k,
              Nat.multichoose (ψ.val.count x + 1) p.1 *
                Nat.multichoose (L - ψ.val.count x) p.2 :=
          (Finset.mul_sum ..).symm
      _ = ψ.val.count x * Nat.multichoose (ψ.val.count x + 1 + (L - ψ.val.count x)) k := by
          rw [← multichoose_add_eq_sum_antidiagonal]
      _ = ψ.val.count x * Nat.multichoose (L + 1) k := by
          have hadd : ψ.val.count x + 1 + (L - ψ.val.count x) = L + 1 := by omega
          rw [hadd]
  rw [hsum]
  calc
    L * (ψ.val.count x * Nat.multichoose (L + 1) k)
      = ψ.val.count x * (L * Nat.multichoose (L + 1) k) := by ring
    _ = ψ.val.count x * (Nat.multichoose L (k + 1) * (k + 1)) := by
        rw [multichoose_succ_mul]

private lemma sum_seqsWithSum_proj_const {N L i : ℕ} (k : Fin L) :
    ∑ v ∈ seqsWithSum N L i, (v k).val =
      ∑ j : Fin N,
        (if j.val ≤ i then nnomial N (L - 1) (i - j.val) else 0) * j.val := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin L → Fin N ↦ v k)
    (t := (Finset.univ : Finset (Fin N))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ v ∈ (seqsWithSum N L i).filter (fun v ↦ v k = j), (v k).val =
        ∑ _v ∈ (seqsWithSum N L i).filter (fun v ↦ v k = j), j.val := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_filter] at hv
    rw [hv.2]
  have hfilter :
      (seqsWithSum N L i).filter (fun v ↦ v k = j) =
        Finset.univ.filter (fun v : Fin L → Fin N ↦ seqSum v = i ∧ v k = j) := by
    ext v
    simp [mem_seqsWithSum_iff]
  rw [hconst, Finset.sum_const, smul_eq_mul, hfilter, card_seqsWithSum_proj_eq]

private lemma mul_sum_seqsWithSum_proj {N L i : ℕ} (k : Fin L) :
    L * ∑ v ∈ seqsWithSum N L i, (v k).val = i * nnomial N L i := by
  have hcoord : ∀ k' : Fin L,
      ∑ v ∈ seqsWithSum N L i, (v k').val = ∑ v ∈ seqsWithSum N L i, (v k).val := by
    intro k'
    rw [sum_seqsWithSum_proj_const, sum_seqsWithSum_proj_const]
  calc
    L * ∑ v ∈ seqsWithSum N L i, (v k).val
      = ∑ _k' : Fin L, ∑ v ∈ seqsWithSum N L i, (v k).val := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ k' : Fin L, ∑ v ∈ seqsWithSum N L i, (v k').val :=
        Finset.sum_congr rfl fun k' _ ↦ (hcoord k').symm
    _ = ∑ v ∈ seqsWithSum N L i, ∑ k' : Fin L, (v k').val := Finset.sum_comm
    _ = ∑ v ∈ seqsWithSum N L i, i := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [mem_seqsWithSum_iff, seqSum_def] at hv
        exact hv
    _ = i * nnomial N L i := by
        rw [Finset.sum_const, smul_eq_mul, nnomial_eq_card_seqsWithSum, Nat.mul_comm]

private lemma sum_antidiagonal_nnomial_mul_fst (N m r i : ℕ) :
    ∑ p ∈ Finset.antidiagonal i, (nnomial N m p.1 * p.1) * nnomial N r p.2 =
      ∑ k : Fin m, ∑ v ∈ seqsWithSum N (m + r) i, (v (Fin.castAdd r k)).val := by
  have hpart :
      ∀ p ∈ Finset.antidiagonal i,
        (nnomial N m p.1 * p.1) * nnomial N r p.2 =
          ∑ vw ∈ seqsWithSum N m p.1 ×ˢ seqsWithSum N r p.2, seqSum vw.1 := by
    intro p _
    rw [Finset.sum_product]
    have hinner :
        ∀ u ∈ seqsWithSum N m p.1,
          ∑ _w ∈ seqsWithSum N r p.2, seqSum u = nnomial N r p.2 * p.1 := by
      intro u hu
      rw [mem_seqsWithSum_iff] at hu
      rw [Finset.sum_const, smul_eq_mul, nnomial_eq_card_seqsWithSum, hu]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, nnomial_eq_card_seqsWithSum]
    ring
  rw [Finset.sum_congr rfl hpart]
  have hbi :
      ∑ p ∈ Finset.antidiagonal i,
          ∑ vw ∈ seqsWithSum N m p.1 ×ˢ seqsWithSum N r p.2, seqSum vw.1 =
        ∑ vw ∈ (Finset.antidiagonal i).biUnion (fun p ↦ seqsWithSum N m p.1 ×ˢ seqsWithSum N r p.2),
          seqSum vw.1 := by
    symm
    refine Finset.sum_biUnion fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun vw h1 h2 ↦ ?_
    rw [Finset.mem_product, mem_seqsWithSum_iff, mem_seqsWithSum_iff] at h1 h2
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  rw [hbi]
  have hsum_seq :
      ∑ vw ∈ (Finset.antidiagonal i).biUnion (fun p ↦ seqsWithSum N m p.1 ×ˢ seqsWithSum N r p.2),
          seqSum vw.1 =
        ∑ v ∈ seqsWithSum N (m + r) i, ∑ k : Fin m, (v (Fin.castAdd r k)).val := by
    refine Finset.sum_bij
      (fun vw _ ↦ Fin.append vw.1 vw.2)
      ?_ ?_ ?_ ?_
    · intro vw hvw
      rw [Finset.mem_biUnion] at hvw
      obtain ⟨p, hp, hmem⟩ := hvw
      rw [Finset.mem_antidiagonal] at hp
      rw [Finset.mem_product, mem_seqsWithSum_iff, mem_seqsWithSum_iff] at hmem
      rw [mem_seqsWithSum_iff, seqSum_def, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [← seqSum_def, ← seqSum_def, hmem.1, hmem.2, hp]
    · intro vw₁ _ vw₂ _ h
      exact Prod.ext
        (funext fun k ↦ by simpa [Fin.append_left] using congrFun h (Fin.castAdd r k))
        (funext fun k ↦ by simpa [Fin.append_right] using congrFun h (Fin.natAdd m k))
    · intro v hv
      rw [mem_seqsWithSum_iff, seqSum_def] at hv
      let u : Fin m → Fin N := fun k ↦ v (Fin.castAdd r k)
      let w : Fin r → Fin N := fun k ↦ v (Fin.natAdd m k)
      refine ⟨(u, w), ?_, ?_⟩
      · rw [Finset.mem_biUnion]
        refine ⟨(seqSum u, seqSum w), ?_, ?_⟩
        · rw [Finset.mem_antidiagonal, seqSum_def, seqSum_def]
          exact (Fin.sum_univ_add fun k : Fin (m + r) ↦ (v k).val).symm.trans hv
        · simp [mem_seqsWithSum_iff, u, w]
      · funext k
        refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) k
        · simp [Fin.append_left, u]
        · simp [Fin.append_right, w]
    · intro vw _
      simp [seqSum_def, Fin.append_left]
  rw [hsum_seq, Finset.sum_comm]

/-- Frequentist learning pushforward of `nomialPMF hN hi ψ` recovers `flrn` of `ψ`. -/
theorem flrn_bind_nomial {X : Type*} [Fintype X] [DecidableEq X] {N L i : ℕ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hi_pos : 1 ≤ i) (hi : i ≤ (N - 1) * L) (ψ : Sym X L) :
    (nomialPMF hN hi ψ).bind (flrn hi_pos) = flrn hL ψ := by
  refine flrn_bind_of_weighted_count hL hi_pos (nnomial_pos hN hi)
    (multisetNomial N ψ) ψ (nomialPMF hN hi ψ) (nomialPMF_apply hN hi ψ) fun x ↦ ?_
  simp_rw [multisetNomial_def]
  rw [sum_sym_prod_mul_count (nnomial N) (nnomial_zero_mid N)
    (nnomial_add_eq_sum_antidiagonal N) ψ i x, sum_antidiagonal_nnomial_mul_fst]
  have hcx_le : ψ.val.count x ≤ L :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans_eq
      (sum_count_eq_size ψ)
  set m := ψ.val.count x
  set r := L - ψ.val.count x
  have hmr : m + r = L := by omega
  have hterm :
      ∀ k : Fin m,
        L * ∑ v ∈ seqsWithSum N (m + r) i, (v (Fin.castAdd r k)).val = i * nnomial N L i := by
    intro k
    let k' : Fin L := Fin.cast hmr (Fin.castAdd r k)
    have heq :
        ∑ v ∈ seqsWithSum N (m + r) i, (v (Fin.castAdd r k)).val =
          ∑ v ∈ seqsWithSum N L i, (v k').val := by
      refine Finset.sum_bij (fun v _ ↦ v ∘ Fin.cast hmr.symm)
        ?_ ?_ ?_ ?_
      · intro v hv
        rw [mem_seqsWithSum_iff] at hv ⊢
        rw [seqSum_def, ← hv, seqSum_def]
        exact Fintype.sum_equiv (Fin.castOrderIso hmr.symm).toEquiv _ _ fun _ ↦ rfl
      · intro v₁ _ v₂ _ h
        funext a
        simpa using congrFun h (Fin.cast hmr a)
      · intro w hw
        rw [mem_seqsWithSum_iff] at hw
        refine ⟨w ∘ Fin.cast hmr, ?_, by ext a; simp⟩
        rw [mem_seqsWithSum_iff, seqSum_def, ← hw, seqSum_def]
        exact Fintype.sum_equiv (Fin.castOrderIso hmr).toEquiv _ _ fun _ ↦ rfl
      · intro v _
        rfl
    rw [heq]
    exact mul_sum_seqsWithSum_proj k'
  calc
    L * ∑ k : Fin m, ∑ v ∈ seqsWithSum N (m + r) i, (v (Fin.castAdd r k)).val
      = ∑ k : Fin m, L * ∑ v ∈ seqsWithSum N (m + r) i, (v (Fin.castAdd r k)).val :=
        Finset.mul_sum ..
    _ = ∑ _k : Fin m, i * nnomial N L i := Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = m * (i * nnomial N L i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = m * (nnomial N L i * i) := by rw [Nat.mul_comm i]

/-- Binary specialization: when `N = 2`, `nomialPMF` coincides with `hypergeometricPMF`. -/
theorem nomialPMF_two_eq_hypergeometric {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hKL : K ≤ L) (ψ : Sym X L) :
    nomialPMF (N := 2) (by omega) (by simpa using hKL) ψ = hypergeometricPMF hKL ψ := by
  refine PMF.ext fun φ ↦ ?_
  rw [nomialPMF_apply, hypergeometricPMF_apply, multisetNomial_two, nnomial_two_left]

/-- Binary specialization of `nomialCardPMF`: when `Fintype.card X = 2`, `nomialCardPMF` coincides
with `hypergeometricPMF`. -/
theorem nomialCardPMF_eq_hypergeometric_of_card_two {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] (hX : Fintype.card X = 2) {L K : ℕ} (hKL : K ≤ L) (ψ : Sym X L) :
    nomialCardPMF (by rw [hX]; simpa using hKL) ψ = hypergeometricPMF hKL ψ := by
  refine PMF.ext fun φ ↦ ?_
  rw [nomialCardPMF_apply, hX, hypergeometricPMF_apply, multisetNomial_two, nnomial_two_left]

/-! ### Concrete trinomial urn example -/

/-- Multiset in `Sym (Fin 3) K` with multiplicities `c₀`, `c₁`, `c₂` summing to `K`. -/
def finThreeSym {K : ℕ} (c₀ c₁ c₂ : ℕ) (h : c₀ + c₁ + c₂ = K) : Sym (Fin 3) K :=
  ⟨Multiset.replicate c₀ 0 + Multiset.replicate c₁ 1 + Multiset.replicate c₂ 2, by simp [h]⟩

private lemma finThreeSym_counts {K : ℕ} {c₀ c₁ c₂ : ℕ} (h : c₀ + c₁ + c₂ = K) :
    (finThreeSym c₀ c₁ c₂ h).val.count 0 = c₀ ∧
      (finThreeSym c₀ c₁ c₂ h).val.count 1 = c₁ ∧
      (finThreeSym c₀ c₁ c₂ h).val.count 2 = c₂ := by
  simp only [finThreeSym, Multiset.count_add, Multiset.count_replicate, Fin.ext_iff]
  simp

private lemma sym_fin_three_eq_of_counts {K : ℕ} {φ ψ : Sym (Fin 3) K}
    (h0 : φ.val.count 0 = ψ.val.count 0) (h1 : φ.val.count 1 = ψ.val.count 1)
    (h2 : φ.val.count 2 = ψ.val.count 2) :
    φ = ψ := by
  refine Sym.ext (Multiset.ext.mpr fun j ↦ ?_)
  fin_cases j <;> assumption

private lemma eq_finThreeSym_of_counts {K : ℕ} {φ : Sym (Fin 3) K} (c₀ c₁ c₂ : ℕ)
    (h : c₀ + c₁ + c₂ = K) (h0 : φ.val.count 0 = c₀) (h1 : φ.val.count 1 = c₁)
    (h2 : φ.val.count 2 = c₂) :
    φ = finThreeSym c₀ c₁ c₂ h := by
  obtain ⟨hc0, hc1, hc2⟩ := finThreeSym_counts h
  exact sym_fin_three_eq_of_counts (h0.trans hc0.symm) (h1.trans hc1.symm) (h2.trans hc2.symm)

/-- Concrete trinomial urn `1|0⟩ + 5|1⟩ + 3|2⟩` in `Sym (Fin 3) 9`. -/
def nomialExampleUrn : Sym (Fin 3) 9 :=
  finThreeSym 1 5 3 (by decide)

/-- The support of `nomialPMF` on `nomialExampleUrn` at `N = 3, i = 15` consists of exactly
the nine multisets with counts `(2,10,3), (2,9,4), (1,10,4), (2,8,5), (1,9,5), (0,10,5),
(2,7,6), (1,8,6), (0,9,6)`. -/
theorem support_nomialPMF_example :
    (nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn).support =
      ({finThreeSym 2 10 3 (by decide), finThreeSym 2 9 4 (by decide),
        finThreeSym 1 10 4 (by decide), finThreeSym 2 8 5 (by decide),
        finThreeSym 1 9 5 (by decide), finThreeSym 0 10 5 (by decide),
        finThreeSym 2 7 6 (by decide), finThreeSym 1 8 6 (by decide),
        finThreeSym 0 9 6 (by decide)} : Set (Sym (Fin 3) 15)) := by
  rw [support_nomialPMF]
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨hu0, hu1, hu2⟩ := finThreeSym_counts (K := 9) (c₀ := 1) (c₁ := 5) (c₂ := 3) (by decide)
  change nomialExampleUrn.val.count 0 = 1 at hu0
  change nomialExampleUrn.val.count 1 = 5 at hu1
  change nomialExampleUrn.val.count 2 = 3 at hu2
  constructor
  · intro hle
    rw [Multiset.le_iff_count] at hle
    have h0 : φ.val.count 0 ≤ 2 := by
      have := hle 0
      rw [Multiset.count_nsmul] at this
      omega
    have h1 : φ.val.count 1 ≤ 10 := by
      have := hle 1
      rw [Multiset.count_nsmul] at this
      omega
    have h2 : φ.val.count 2 ≤ 6 := by
      have := hle 2
      rw [Multiset.count_nsmul] at this
      omega
    have hcard : φ.val.count 0 + φ.val.count 1 + φ.val.count 2 = 15 := by
      have h := sum_count_eq_size φ
      rw [Fin.sum_univ_three] at h
      omega
    have h2_ge : 3 ≤ φ.val.count 2 := by omega
    interval_cases hc2 : φ.val.count 2
    · left
      exact eq_finThreeSym_of_counts 2 10 3 _ (by omega) (by omega) (by omega)
    · have h0_ge : 1 ≤ φ.val.count 0 := by omega
      interval_cases hc0 : φ.val.count 0
      · right; right; left
        exact eq_finThreeSym_of_counts 1 10 4 _ (by omega) (by omega) (by omega)
      · right; left
        exact eq_finThreeSym_of_counts 2 9 4 _ (by omega) (by omega) (by omega)
    · interval_cases hc0 : φ.val.count 0
      · (iterate 5 right); left
        exact eq_finThreeSym_of_counts 0 10 5 _ (by omega) (by omega) (by omega)
      · (iterate 4 right); left
        exact eq_finThreeSym_of_counts 1 9 5 _ (by omega) (by omega) (by omega)
      · (iterate 3 right); left
        exact eq_finThreeSym_of_counts 2 8 5 _ (by omega) (by omega) (by omega)
    · interval_cases hc0 : φ.val.count 0
      · iterate 8 right
        exact eq_finThreeSym_of_counts 0 9 6 _ (by omega) (by omega) (by omega)
      · (iterate 7 right); left
        exact eq_finThreeSym_of_counts 1 8 6 _ (by omega) (by omega) (by omega)
      · (iterate 6 right); left
        exact eq_finThreeSym_of_counts 2 7 6 _ (by omega) (by omega) (by omega)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    · rw [Multiset.le_iff_count]
      intro j
      rw [Multiset.count_nsmul]
      fin_cases j <;> simp [finThreeSym, nomialExampleUrn]

private lemma ennreal_div_cancel_nat {c a b : ℕ} (hc : c ≠ 0) :
    ((c * a : ℕ) : ℝ≥0∞) / ((c * b : ℕ) : ℝ≥0∞) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  rw [Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hc) (ENNReal.natCast_ne_top c)

private lemma nnomial_three_five_values :
    nnomial 3 5 10 = 1 ∧ nnomial 3 5 9 = 5 ∧ nnomial 3 5 8 = 15 ∧ nnomial 3 5 7 = 30 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := nnomial_three_four_examples
  have hs0 : nnomial 3 5 0 = 1 := by
    rw [nnomial_succ, show min 3 (0 + 1) = 1 by decide, Finset.sum_range_one]
    simp [h0]
  have hs1 : nnomial 3 5 1 = 5 := by
    rw [nnomial_succ, show min 3 (1 + 1) = 2 by decide, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [h0, h1]
  have hs2 : nnomial 3 5 2 = 15 := by
    rw [nnomial_succ, show min 3 (2 + 1) = 3 by decide, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1, h2]
  have hs3 : nnomial 3 5 3 = 30 := by
    rw [nnomial_succ, show min 3 (3 + 1) = 3 by decide, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (nnomial_rev (N := 3) (K := 5) (i := 10) (by omega) (by omega)).trans hs0
  · simpa using (nnomial_rev (N := 3) (K := 5) (i := 9) (by omega) (by omega)).trans hs1
  · simpa using (nnomial_rev (N := 3) (K := 5) (i := 8) (by omega) (by omega)).trans hs2
  · simpa using (nnomial_rev (N := 3) (K := 5) (i := 7) (by omega) (by omega)).trans hs3

private lemma nnomial_three_three_values :
    nnomial 3 3 3 = 7 ∧ nnomial 3 3 4 = 6 ∧ nnomial 3 3 5 = 3 ∧ nnomial 3 3 6 = 1 := by
  have h33 : nnomial 3 3 3 = 7 := by
    rw [← nnomialRec_eq_nnomial]
    decide
  have h32 : nnomial 3 3 2 = 6 := by
    rw [← nnomialRec_eq_nnomial]
    decide
  have h31 : nnomial 3 3 1 = 3 := by
    rw [← nnomialRec_eq_nnomial]
    decide
  have h30 : nnomial 3 3 0 = 1 := by
    rw [← nnomialRec_eq_nnomial]
    decide
  refine ⟨h33, ?_, ?_, ?_⟩
  · simpa using (nnomial_rev (N := 3) (K := 3) (i := 4) (by omega) (by omega)).trans h32
  · simpa using (nnomial_rev (N := 3) (K := 3) (i := 5) (by omega) (by omega)).trans h31
  · simpa using (nnomial_rev (N := 3) (K := 3) (i := 6) (by omega) (by omega)).trans h30

/-- Concrete trinomial urn example (`N = 3`, `L = 9`, `i = 15`, `ψ = 1|0⟩ + 5|1⟩ + 3|2⟩`):
`nnomial 3 9 15 = 156` and `nomialPMF` evaluates on the nine support multisets to `7/156`,
`5/26`, `1/26`, `15/52`, `5/52`, `1/52`, `5/26`, `5/52`, and `5/156`. -/
theorem nomialPMF_example :
    nnomial 3 9 15 = 156 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 2 10 3 (by decide)) = 7 / 156 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 2 9 4 (by decide)) = 5 / 26 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 1 10 4 (by decide)) = 1 / 26 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 2 8 5 (by decide)) = 15 / 52 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 1 9 5 (by decide)) = 5 / 52 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 0 10 5 (by decide)) = 1 / 52 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 2 7 6 (by decide)) = 5 / 26 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 1 8 6 (by decide)) = 5 / 52 ∧
      nomialPMF (N := 3) (i := 15) (by omega) (by omega) nomialExampleUrn
        (finThreeSym 0 9 6 (by decide)) = 5 / 156 := by
  have hnn : nnomial 3 9 15 = 156 := by
    have hrev : nnomial 3 9 15 = nnomial 3 9 3 := by
      simpa using nnomial_rev (N := 3) (K := 9) (i := 15) (by omega) (by omega)
    rw [hrev, show (9 : ℕ) = 4 + 5 by rfl, nnomial_add_eq_sum_antidiagonal,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    obtain ⟨h40, h41, h42, h43, _⟩ := nnomial_three_four_examples
    obtain ⟨h5a, h5b, h5c, h5d⟩ := nnomial_three_five_values
    have h50 : nnomial 3 5 0 = 1 := by
      simpa using (nnomial_rev (N := 3) (K := 5) (i := 0) (by omega) (by omega)).trans h5a
    have h51 : nnomial 3 5 1 = 5 := by
      simpa using (nnomial_rev (N := 3) (K := 5) (i := 1) (by omega) (by omega)).trans h5b
    have h52 : nnomial 3 5 2 = 15 := by
      simpa using (nnomial_rev (N := 3) (K := 5) (i := 2) (by omega) (by omega)).trans h5c
    have h53 : nnomial 3 5 3 = 30 := by
      simpa using (nnomial_rev (N := 3) (K := 5) (i := 3) (by omega) (by omega)).trans h5d
    simp only [Nat.sub_zero, show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl,
      Nat.sub_self, h40, h41, h42, h43, h50, h51, h52, h53]
  obtain ⟨h5a, h5b, h5c, h5d⟩ := nnomial_three_five_values
  obtain ⟨h3a, h3b, h3c, h3d⟩ := nnomial_three_three_values
  have h10 : nnomial 3 1 0 = 1 := by simp [nnomial_one_mid]
  have h11 : nnomial 3 1 1 = 1 := by simp [nnomial_one_mid]
  have h12 : nnomial 3 1 2 = 1 := by simp [nnomial_one_mid]
  have hcoef :
      ∀ {c₀ c₁ c₂ : ℕ} (h : c₀ + c₁ + c₂ = 15),
        multisetNomial 3 nomialExampleUrn (finThreeSym c₀ c₁ c₂ h) =
          nnomial 3 1 c₀ * nnomial 3 5 c₁ * nnomial 3 3 c₂ := by
    intro c₀ c₁ c₂ h
    rw [multisetNomial_def, Fin.prod_univ_three]
    obtain ⟨hc0, hc1, hc2⟩ := finThreeSym_counts h
    obtain ⟨hu0, hu1, hu2⟩ := finThreeSym_counts (K := 9) (c₀ := 1) (c₁ := 5) (c₂ := 3) (by decide)
    change nomialExampleUrn.val.count 0 = 1 at hu0
    change nomialExampleUrn.val.count 1 = 5 at hu1
    change nomialExampleUrn.val.count 2 = 3 at hu2
    rw [hc0, hc1, hc2, hu0, hu1, hu2]
  refine ⟨hnn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nomialPMF_apply, hcoef, h12, h5a, h3a, hnn]
    norm_num
  · rw [nomialPMF_apply, hcoef, h12, h5b, h3b, hnn]
    simpa using ennreal_div_cancel_nat (c := 6) (a := 5) (b := 26) (by decide)
  · rw [nomialPMF_apply, hcoef, h11, h5a, h3b, hnn]
    simpa using ennreal_div_cancel_nat (c := 6) (a := 1) (b := 26) (by decide)
  · rw [nomialPMF_apply, hcoef, h12, h5c, h3c, hnn]
    simpa using ennreal_div_cancel_nat (c := 3) (a := 15) (b := 52) (by decide)
  · rw [nomialPMF_apply, hcoef, h11, h5b, h3c, hnn]
    simpa using ennreal_div_cancel_nat (c := 3) (a := 5) (b := 52) (by decide)
  · rw [nomialPMF_apply, hcoef, h10, h5a, h3c, hnn]
    simpa using ennreal_div_cancel_nat (c := 3) (a := 1) (b := 52) (by decide)
  · rw [nomialPMF_apply, hcoef, h12, h5d, h3d, hnn]
    simpa using ennreal_div_cancel_nat (c := 6) (a := 5) (b := 26) (by decide)
  · rw [nomialPMF_apply, hcoef, h11, h5c, h3d, hnn]
    simpa using ennreal_div_cancel_nat (c := 3) (a := 5) (b := 52) (by decide)
  · rw [nomialPMF_apply, hcoef, h10, h5b, h3d, hnn]
    norm_num

/-! ### Boltzmann-on-multiple-multisets distribution -/

/-- Boltzmann-on-multiple-multisets distribution on
`(x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X))` for `1 ≤ N`, `i ≤ (N - 1) * K`,
and multiplicity profile `ψ : Sym X K`. -/
noncomputable def boltzmannMultiMlt {X : Type*} [Fintype X] [DecidableEq X] {N K i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) (ψ : Sym X K) :
    PMF ((x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X))) :=
  PMF.ofFintype
    (fun Φ ↦
      if (∑ x : X, multisetSum (Φ x)) = i then
        ((∏ x : X, multisetCoef (Φ x) : ℕ) : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞)
      else 0)
    (by
      let slice := Finset.univ.filter
        fun Φ : (x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X)) ↦
          (∑ x : X, multisetSum (Φ x)) = i
      have hcongr :
          ∑ Φ : (x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X)),
              (if (∑ x : X, multisetSum (Φ x)) = i then
                ((∏ x : X, multisetCoef (Φ x) : ℕ) : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞)
              else 0) =
            ∑ Φ ∈ slice,
              ((∏ x : X, multisetCoef (Φ x) : ℕ) : ℝ≥0∞) * (nnomial N K i : ℝ≥0∞)⁻¹ := by
        rw [← Finset.sum_filter]
        simp_rw [div_eq_mul_inv]
        rfl
      have hnat :
          ∑ Φ ∈ slice, (∏ x : X, multisetCoef (Φ x)) = nnomial N K i := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun Φ : (x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X)) ↦
            fun x ↦ multisetSum (Φ x))
          (t := Finset.piAntidiag Finset.univ i) fun Φ hΦ ↦ by
            rw [Finset.mem_filter] at hΦ
            rw [Finset.mem_piAntidiag]
            exact ⟨hΦ.2, fun _ _ ↦ Finset.mem_univ _⟩]
        have hfiber :
            ∀ χ ∈ Finset.piAntidiag (Finset.univ : Finset X) i,
              ∑ Φ ∈ slice.filter (fun Φ ↦ (fun x ↦ multisetSum (Φ x)) = χ),
                  (∏ x : X, multisetCoef (Φ x)) =
                ∏ x : X, nnomial N (Multiset.count x (ψ : Multiset X)) (χ x) := by
          intro χ hχ
          rw [Finset.mem_piAntidiag] at hχ
          have hset :
              slice.filter (fun Φ ↦ (fun x ↦ multisetSum (Φ x)) = χ) =
                Fintype.piFinset fun x ↦
                  multisetsWithSum N (Multiset.count x (ψ : Multiset X)) (χ x) := by
            ext Φ
            simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
              mem_multisetsWithSum_iff, funext_iff]
            constructor
            · intro hΦ x
              exact hΦ.2 x
            · intro hΦ
              refine ⟨?_, hΦ⟩
              rw [← hχ.1]
              exact Finset.sum_congr rfl fun x _ ↦ hΦ x
          have hprod := Finset.prod_univ_sum
            (fun x : X ↦ multisetsWithSum N (Multiset.count x (ψ : Multiset X)) (χ x))
            (fun _ φ ↦ multisetCoef φ)
          rw [hset, ← hprod]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          exact (nnomial_eq_sum_multisetCoef N (Multiset.count x (ψ : Multiset X)) (χ x)).symm
        rw [Finset.sum_congr rfl hfiber,
          sum_piAntidiag_prod_eq (nnomial N) (nnomial_zero_mid N)
            (nnomial_add_eq_sum_antidiagonal N)]
        have hsum_sz : ∑ x : X, Multiset.count x (ψ : Multiset X) = K := by
          simpa only [Sym.val_eq_coe] using sum_count_eq_size ψ
        rw [hsum_sz]
      rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, hnat, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (nnomial_pos hN hi).ne')
        (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `boltzmannMultiMlt`. -/
@[simp]
theorem boltzmannMultiMlt_apply {X : Type*} [Fintype X] [DecidableEq X] {N K i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) (ψ : Sym X K)
    (Φ : (x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X))) :
    boltzmannMultiMlt hN hi ψ Φ =
      if (∑ x : X, multisetSum (Φ x)) = i then
        ((∏ x : X, multisetCoef (Φ x) : ℕ) : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞)
      else 0 := by
  rfl

/-- Evaluation of `boltzmannMultiMlt` when total energy equals `i`. -/
theorem boltzmannMultiMlt_apply_of_sum_eq {X : Type*} [Fintype X] [DecidableEq X] {N K i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) (ψ : Sym X K)
    {Φ : (x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X))}
    (hΦ : (∑ x : X, multisetSum (Φ x)) = i) :
    boltzmannMultiMlt hN hi ψ Φ =
      ((∏ x : X, multisetCoef (Φ x) : ℕ) : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞) := by
  rw [boltzmannMultiMlt_apply, ite_eq_left hΦ]

/-- Evaluation of `boltzmannMultiMlt` when total energy differs from `i`. -/
theorem boltzmannMultiMlt_apply_of_sum_ne {X : Type*} [Fintype X] [DecidableEq X] {N K i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) (ψ : Sym X K)
    {Φ : (x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X))}
    (hΦ : (∑ x : X, multisetSum (Φ x)) ≠ i) :
    boltzmannMultiMlt hN hi ψ Φ = 0 := by
  rw [boltzmannMultiMlt_apply, ite_eq_right hΦ]

/-- The support of `boltzmannMultiMlt hN hi ψ` is the set of families `Φ` whose coordinate
sums equal `i`. -/
theorem support_boltzmannMultiMlt {X : Type*} [Fintype X] [DecidableEq X] {N K i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * K) (ψ : Sym X K) :
    (boltzmannMultiMlt hN hi ψ).support =
      {Φ : (x : X) → Sym (Fin N) (Multiset.count x (ψ : Multiset X)) |
        (∑ x : X, multisetSum (Φ x)) = i} := by
  ext Φ
  rw [PMF.mem_support_iff, Set.mem_ofPred_eq]
  by_cases hsum : (∑ x : X, multisetSum (Φ x)) = i
  · simp only [hsum, iff_true]
    rw [boltzmannMultiMlt_apply_of_sum_eq hN hi ψ hsum, ne_eq, ENNReal.div_eq_zero_iff]
    push Not
    have hprod_pos : 0 < ∏ x : X, multisetCoef (Φ x) :=
      Finset.prod_pos fun x _ ↦ multisetCoef_pos (Φ x)
    exact ⟨Nat.cast_ne_zero.mpr hprod_pos.ne', ENNReal.natCast_ne_top _⟩
  · rw [boltzmannMultiMlt_apply_of_sum_ne hN hi ψ hsum]
    simpa using hsum

end Papers.arxiv_2507_05719
