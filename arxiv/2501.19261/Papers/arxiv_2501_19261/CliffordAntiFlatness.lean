module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v4), https://arxiv.org/abs/2501.19261v4, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19261.NonStabilizingPower
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Data.Finset.Card
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Bipartite Clifford Haar Anti-Flatness and Entanglement Reachability

This module proves the Tirrito et al. Clifford Haar anti-flatness identity
(Section 6, Eq. 45) and exhibits a bipartite Clifford circuit reaching
maximal entanglement entropy $1 - 2^{-n_A}$ for all $n_A \le n_B$.

## Main declarations

- `Papers.arxiv_2501_19261.splitBipartite`:
  bipartite matrix reshaping via `qubitSplitEquiv`.
- `Papers.arxiv_2501_19261.haarIntegral_cliffordGroup_antiFlatness`:
  Clifford Haar average of reduced-state anti-flatness (Eq. 45).
- `Papers.arxiv_2501_19261.cliffordGroup_reaches_maxEntanglement`:
  Clifford reachability to maximal entanglement $1 - 2^{-n_A}$ for $n_A \le n_B$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 6, Eq. (45) (lines 718–720) and line 748.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2501_19261

/-- Reshape an $(n_A + n_B)$-qubit matrix into bipartite $A \times B$ form via
`qubitSplitEquiv`. -/
@[nolint defsWithUnderscore]
def splitBipartite {nA nB : ℕ}
    (ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ :=
  Matrix.reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB) ρ

/-- Definitional unfolding of `splitBipartite`. -/
lemma splitBipartite_def {nA nB : ℕ}
    (ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    splitBipartite ρ =
      Matrix.reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB) ρ := by rfl

/-- Entrywise evaluation of `splitBipartite`. -/
@[simp, grind =]
lemma splitBipartite_apply {nA nB : ℕ}
    (ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ)
    (p q : QubitIdx nA × QubitIdx nB) :
    splitBipartite ρ p q =
      ρ ((qubitSplitEquiv nA nB).symm p) ((qubitSplitEquiv nA nB).symm q) := by rfl

/-- Splitting a bipartite tensor product recovers the Kronecker product $A \otimes B$. -/
@[simp]
lemma splitBipartite_bipartiteTensor {nA nB : ℕ}
    (A : Matrix (QubitIdx nA) (QubitIdx nA) ℂ) (B : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) :
    splitBipartite (bipartiteTensor A B) = A ⊗ₖ B := by
  ext ⟨xA, xB⟩ ⟨yA, yB⟩; simp [splitBipartite_apply, bipartiteTensor_apply]

private lemma splitBipartite_mul {nA nB : ℕ}
    (X Y : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    splitBipartite (X * Y) = splitBipartite X * splitBipartite Y := by
  simp only [splitBipartite_def, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ (qubitSplitEquiv nA nB).symm]

private lemma splitBipartite_trace {nA nB : ℕ}
    (X : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    (splitBipartite X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, splitBipartite_apply]
  exact (qubitSplitEquiv nA nB).symm.sum_comp (fun x ↦ X x x)

private lemma splitBipartite_isHermitian {nA nB : ℕ}
    {X : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hX : X.IsHermitian) :
    (splitBipartite X).IsHermitian := by
  ext p q; simp [splitBipartite_apply, hX.apply]

private lemma pureState_rank_one_mul {ι : Type*} [Fintype ι]
    {τ : Matrix ι ι ℂ} (hτ : IsPureStateMatrix τ) (M : Matrix ι ι ℂ) :
    τ * M * τ = (M * τ).trace • τ := by
  rcases hτ with ⟨hH, hIdem, hTr⟩
  classical
  have heig_sq (k : ι) : hH.eigenvalues k * hH.eigenvalues k = hH.eigenvalues k := by
    let μ := hH.eigenvalues k; let u := hH.eigenvectorBasis k
    have hu : τ *ᵥ u.ofLp = (μ : ℂ) • u.ofLp := hH.mulVec_eigenvectorBasis k
    have hu2 : (τ * τ) *ᵥ u.ofLp = ((μ * μ : ℝ) : ℂ) • u.ofLp := by
      rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, hu, smul_smul, ← Complex.ofReal_mul]
    rw [hIdem, hu] at hu2
    have hne : (u.ofLp : ι → ℂ) ≠ 0 := fun h0 ↦ by
      have hn := hH.eigenvectorBasis.orthonormal.1 k
      have hu0 : hH.eigenvectorBasis k = 0 := PiLp.ext fun j ↦ congrFun h0 j
      rw [hu0, norm_zero] at hn; norm_num at hn
    exact Complex.ofReal_injective (smul_left_injective ℂ hne hu2.symm)
  have hev01 (k : ι) : hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
    by_cases h0 : hH.eigenvalues k = 0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (by simpa using heig_sq k))
  have hev_nonneg (j : ι) : 0 ≤ hH.eigenvalues j := by
    rcases hev01 j with h | h <;> simp [h]
  have hsum_ev : ∑ k : ι, hH.eigenvalues k = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hTr, Complex.one_re, Complex.re_sum] at h
    simpa [Complex.ofReal_re] using h.symm
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ι, hH.eigenvalues k₀ ≠ 0 := by
    by_contra! hall; rw [Finset.sum_eq_zero fun k _ ↦ hall k] at hsum_ev; norm_num at hsum_ev
  have hk₀1 : hH.eigenvalues k₀ = 1 := (hev01 k₀).resolve_left hk₀
  have hother (k : ι) (hk : k ≠ k₀) : hH.eigenvalues k = 0 := by
    by_contra hnz
    have hle := Finset.sum_le_univ_sum_of_nonneg (f := hH.eigenvalues) hev_nonneg (s := {k₀, k})
    rw [Finset.sum_pair hk.symm, hk₀1, (hev01 k).resolve_left hnz, hsum_ev] at hle; norm_num at hle
  let v : ι → ℂ := fun i ↦ (hH.eigenvectorUnitary : Matrix ι ι ℂ) i k₀
  have hτ_eq (i j : ι) : τ i j = v i * star (v j) := by
    rw [hH.apply_eq_sum_eigenvalues i j, Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [hother k hk]) (by simp), hk₀1]
    simp [v]
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    hτ_eq]
  calc ∑ a, (∑ b, (v i * star (v b)) * M b a) * (v a * star (v j))
      = ∑ a, ∑ b, (v i * star (v b)) * M b a * (v a * star (v j)) := by simp_rw [Finset.sum_mul]
    _ = ∑ b, ∑ a, M b a * (v a * star (v b)) * (v i * star (v j)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (∑ a, ∑ b, M a b * (v b * star (v a))) * (v i * star (v j)) := by
          rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]

private noncomputable def pauliExp {n : ℕ} (γ : PauliLabel n)
    (τ : Matrix (QubitIdx n) (QubitIdx n) ℂ) : ℝ :=
  (pauliString γ * τ).trace.re

private def embA {nA nB : ℕ} (α : PauliLabel nA) : PauliLabel (nA + nB) :=
  (pauliLabelSplitEquiv nA nB).symm (α, 0)

private lemma embA_inj {nA nB : ℕ} : Function.Injective (embA (nA := nA) (nB := nB)) :=
  fun _ _ h ↦ (Prod.ext_iff.mp ((pauliLabelSplitEquiv nA nB).symm.injective h)).1

private lemma embA_zero {nA nB : ℕ} : embA (0 : PauliLabel nA) = (0 : PauliLabel (nA + nB)) := by
  apply (pauliLabelSplitEquiv nA nB).injective
  ext i <;> simp [embA, pauliLabelSplitEquiv_def]

private lemma pauliString_embA {nA nB : ℕ} (α : PauliLabel nA) :
    pauliString (embA (nB := nB) α) = bipartiteTensor (pauliString α) 1 := by
  rw [pauliString_eq_bipartiteTensor, embA, Equiv.apply_symm_apply]; simp

private lemma bipartiteTensor_pauli_mul {nA nB : ℕ} (u v : PauliLabel nA) :
    pauliString (embA (nB := nB) u) * pauliString (embA (nB := nB) v) =
      bipartiteTensor (pauliString u * pauliString v) 1 := by
  rw [pauliString_embA, pauliString_embA]
  apply (Matrix.reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB)).injective
  change splitBipartite _ = splitBipartite _
  rw [splitBipartite_mul, splitBipartite_bipartiteTensor, splitBipartite_bipartiteTensor,
    splitBipartite_bipartiteTensor, ← Matrix.mul_kronecker_mul, mul_one]

private lemma commute_embA {nA nB : ℕ} (α β : PauliLabel nA) :
    Commute (pauliString (embA (nB := nB) α)) (pauliString (embA (nB := nB) β)) ↔
      Commute (pauliString α) (pauliString β) := by
  constructor <;> intro h
  · have h1 := congrArg splitBipartite ((bipartiteTensor_pauli_mul α β).symm.trans
      (h.eq.trans (bipartiteTensor_pauli_mul β α)))
    rw [splitBipartite_bipartiteTensor, splitBipartite_bipartiteTensor] at h1
    ext x y
    simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun h1 (x, 0)) (y, 0)
  · change pauliString (embA α) * pauliString (embA β) =
      pauliString (embA β) * pauliString (embA α)
    rw [bipartiteTensor_pauli_mul α β, bipartiteTensor_pauli_mul β α, h.eq]

private lemma pauliTrace_partialTraceRight {nA nB : ℕ}
    (A : Matrix (QubitIdx nA) (QubitIdx nA) ℂ)
    (τ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    (A * (splitBipartite τ).partialTraceRight).trace = (bipartiteTensor A 1 * τ).trace := by
  rw [← Matrix.partialTraceRight_kronecker_one_mul, Matrix.trace_partialTraceRight,
    ← splitBipartite_bipartiteTensor A 1, ← splitBipartite_mul, splitBipartite_trace]

private noncomputable def nzPauli (m : ℕ) : Finset (PauliLabel m) := by
  classical
  exact Finset.univ.filter (· ≠ 0)

private lemma mem_nzPauli {m : ℕ} {α : PauliLabel m} : α ∈ nzPauli m ↔ α ≠ 0 := by
  classical
  simp [nzPauli]

private lemma nzPauli_eq_erase (m : ℕ) : nzPauli m = Finset.univ.erase (0 : PauliLabel m) := by
  ext α; simp [mem_nzPauli]

private lemma card_nzPauli (m : ℕ) : (nzPauli m).card = 4 ^ m - 1 := by
  rw [nzPauli_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_pauliLabel]

private noncomputable def commPairs (m : ℕ) : Finset (PauliLabel m × PauliLabel m) := by
  classical
  exact Finset.univ.filter fun p ↦
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ Commute (pauliString p.1) (pauliString p.2)

private lemma mem_commPairs {m : ℕ} {p : PauliLabel m × PauliLabel m} :
    p ∈ commPairs m ↔
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ Commute (pauliString p.1) (pauliString p.2) := by
  classical
  simp [commPairs]

private noncomputable def antiPairs (m : ℕ) : Finset (PauliLabel m × PauliLabel m) := by
  classical
  exact Finset.univ.filter fun p ↦ ¬ Commute (pauliString p.1) (pauliString p.2)

private lemma mem_antiPairs {m : ℕ} {p : PauliLabel m × PauliLabel m} :
    p ∈ antiPairs m ↔ ¬ Commute (pauliString p.1) (pauliString p.2) := by
  classical
  simp [antiPairs]

private lemma card_antiPairs (m : ℕ) : (antiPairs m).card = (4 ^ m - 1) * (4 ^ m / 2) := by
  classical
  have hbij : (antiPairs m).card = ((nzPauli m).sigma fun α ↦ (commutingPauliFinset α)ᶜ).card :=
    Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        rw [mem_antiPairs] at hp
        have h1 : p.1 ≠ 0 := fun h0 ↦ hp (by rw [h0, pauliString_zero]; exact Commute.one_left _)
        exact Finset.mem_sigma.mpr ⟨mem_nzPauli.mpr h1, by simp [hp]⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun q hq ↦ ⟨(q.1, q.2), mem_antiPairs.mpr (by simpa using (Finset.mem_sigma.mp hq).2), rfl⟩)
  rw [hbij, Finset.card_sigma,
    Finset.sum_congr rfl fun α hα ↦ card_not_commute_pauliString (mem_nzPauli.mp hα),
    Finset.sum_const, smul_eq_mul, card_nzPauli]

private lemma card_commPairs (m : ℕ) : (commPairs m).card = (4 ^ m - 1) * (4 ^ m / 2 - 2) := by
  classical
  have hbij : (commPairs m).card =
      ((nzPauli m).sigma fun α ↦ ((commutingPauliFinset α).erase 0).erase α).card :=
    Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        obtain ⟨h1, h2, h12, hc⟩ := mem_commPairs.mp hp
        exact Finset.mem_sigma.mpr ⟨mem_nzPauli.mpr h1,
          Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h2, by simp [hc]⟩⟩⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun q hq ↦ by
        obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
        have hne := (Finset.mem_erase.mp hq2).1
        have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).1
        have hc := (mem_commutingPauliFinset _ _).mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).2
        exact ⟨(q.1, q.2), mem_commPairs.mpr ⟨mem_nzPauli.mp hq1, h0, hne.symm, hc⟩, rfl⟩)
  rw [hbij, Finset.card_sigma]
  have hterm (α : PauliLabel m) (hα : α ∈ nzPauli m) :
      (((commutingPauliFinset α).erase 0).erase α).card = 4 ^ m / 2 - 2 := by
    have hα0 := mem_nzPauli.mp hα
    have hmemα : α ∈ (commutingPauliFinset α).erase 0 :=
      Finset.mem_erase.mpr ⟨hα0, (mem_commutingPauliFinset α α).mpr (Commute.refl _)⟩
    have hmem0 : (0 : PauliLabel m) ∈ commutingPauliFinset α :=
      (mem_commutingPauliFinset α 0).mpr (by rw [pauliString_zero]; exact Commute.one_right _)
    rw [Finset.card_erase_of_mem hmemα, Finset.card_erase_of_mem hmem0,
      card_commute_pauliString hα0]; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_nzPauli]

private lemma sum_pauliExp_sq_ne_zero {n : ℕ} {τ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hτ : IsPureStateMatrix τ) :
    ∑ γ ∈ nzPauli n, pauliExp γ τ ^ 2 = (2 : ℝ) ^ n - 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have htot := hτ.sum_pauliTomography_eq_one
  simp only [pauliTomography_def, ← Finset.sum_div] at htot
  have hsum : ∑ γ : PauliLabel n, pauliExp γ τ ^ 2 = (2 : ℝ) ^ n :=
    (div_eq_iff h2pos.ne').mp htot |>.trans (one_mul _)
  rw [← Finset.add_sum_erase Finset.univ (fun γ ↦ pauliExp γ τ ^ 2) (Finset.mem_univ 0),
    ← nzPauli_eq_erase, show pauliExp (0 : PauliLabel n) τ ^ 2 = 1 by simp [pauliExp, hτ.2.2]]
    at hsum
  linarith

private lemma sum_pauliExp_pow_four_ne_zero {n : ℕ} {τ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hτ : IsPureStateMatrix τ) :
    ∑ γ ∈ nzPauli n, pauliExp γ τ ^ 4 =
      (2 : ℝ) ^ n - 1 - (2 : ℝ) ^ n * linearStabilizerEntropy τ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hsp := stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hτ.1
  have hsum : ∑ γ : PauliLabel n, pauliExp γ τ ^ 4 = (2 : ℝ) ^ n * stabilizerPurity τ := by
    simpa [pauliExp, mul_comm] using (div_eq_iff h2pos.ne').mp hsp.symm
  rw [← Finset.add_sum_erase Finset.univ (fun γ ↦ pauliExp γ τ ^ 4) (Finset.mem_univ 0),
    ← nzPauli_eq_erase, show pauliExp (0 : PauliLabel n) τ ^ 4 = 1 by simp [pauliExp, hτ.2.2]]
    at hsum
  rw [linearStabilizerEntropy_def]; linarith

private lemma trace_cube_eq_pauli_sum {m : ℕ} {σ : Matrix (QubitIdx m) (QubitIdx m) ℂ}
    (hσH : σ.IsHermitian) (hσTr : σ.trace = 1) :
    (σ ^ 3).trace.re = ((2 : ℝ) ^ m)⁻¹ ^ 2 *
      (1 + 3 * ∑ α ∈ nzPauli m, pauliExp α σ ^ 2 +
        ∑ p ∈ commPairs m, pauliExp p.1 σ * pauliExp p.2 σ *
          (pauliString p.1 * pauliString p.2 * σ).trace.re) := by
  classical
  have hexp : σ = ((2 : ℂ) ^ m)⁻¹ • ∑ α : PauliLabel m, (pauliExp α σ : ℂ) • pauliString α := by
    conv_lhs => rw [eq_inv_two_pow_smul_sum_trace_pauliString_mul σ]
    exact congrArg (((2 : ℂ) ^ m)⁻¹ • ·) (Finset.sum_congr rfl fun α _ ↦ by
      rw [trace_pauliString_mul_eq_re_of_isHermitian hσH α]; rfl)
  have hσ2 : σ * σ =
      (((2 : ℂ) ^ m)⁻¹ • ∑ α, (pauliExp α σ : ℂ) • pauliString α) *
      (((2 : ℂ) ^ m)⁻¹ • ∑ β, (pauliExp β σ : ℂ) • pauliString β) := by rw [← hexp]
  have hcube : (σ ^ 3).trace = ((2 : ℂ) ^ m)⁻¹ ^ 2 *
      ∑ α : PauliLabel m, ∑ β : PauliLabel m,
        ((pauliExp α σ * pauliExp β σ : ℝ) : ℂ) * (pauliString α * pauliString β * σ).trace := by
    rw [pow_succ, pow_succ, pow_one, hσ2, smul_mul_smul_comm, ← sq, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.sum_mul, Matrix.trace_sum, smul_mul_smul_comm,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
  let f (α β : PauliLabel m) : ℝ :=
    pauliExp α σ * pauliExp β σ * (pauliString α * pauliString β * σ).trace.re
  have hre : (σ ^ 3).trace.re =
      ((2 : ℝ) ^ m)⁻¹ ^ 2 * ∑ α : PauliLabel m, ∑ β : PauliLabel m, f α β := by
    rw [hcube, show ((2 : ℂ) ^ m)⁻¹ ^ 2 = ((((2 : ℝ) ^ m)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun β _ ↦ Complex.re_ofReal_mul _ _
  have hσTr_re : σ.trace.re = 1 := by rw [hσTr, Complex.one_re]
  have hsum0 : ∑ β : PauliLabel m, f 0 β = 1 + ∑ β ∈ nzPauli m, pauliExp β σ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), ← nzPauli_eq_erase]
    simp [f, hσTr_re, pauliExp, sq]
  have hanti {α β : PauliLabel m} (hnc : ¬ Commute (pauliString α) (pauliString β)) :
      f α β = 0 := by
    rcases pauliString_mul_eq_imag_sign_of_not_commute hnc with ⟨s, hs, hmul⟩
    have htr : (pauliString α * pauliString β * σ).trace.re = 0 := by
      rw [hmul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        trace_pauliString_mul_eq_re_of_isHermitian hσH]
      rcases hs with rfl | rfl <;> simp
    simp [f, htr]
  have hsplit (α : PauliLabel m) (hα : α ∈ nzPauli m) :
      ∑ β : PauliLabel m, f α β = 2 * pauliExp α σ ^ 2 +
        ∑ β ∈ ((nzPauli m).erase α).filter (fun β ↦ Commute (pauliString α) (pauliString β)),
          f α β := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), ← nzPauli_eq_erase,
      ← Finset.add_sum_erase (nzPauli m) _ hα,
      ← Finset.sum_filter_add_sum_filter_not ((nzPauli m).erase α)
        (fun β ↦ Commute (pauliString α) (pauliString β))]
    rw [Finset.sum_eq_zero (fun β hβ ↦ hanti (Finset.mem_filter.mp hβ).2), add_zero]
    simp [f, pauliString_mul_self, hσTr_re, pauliExp]; ring
  have hcomm_sum :
      ∑ α ∈ nzPauli m, ∑ β ∈ ((nzPauli m).erase α).filter
          (fun β ↦ Commute (pauliString α) (pauliString β)), f α β =
        ∑ p ∈ commPairs m, f p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ ↦ (q.1, q.2))
      (fun q hq ↦ by
        obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
        obtain ⟨hqe, hqc⟩ := Finset.mem_filter.mp hq2
        exact mem_commPairs.mpr ⟨mem_nzPauli.mp hq1,
          mem_nzPauli.mp (Finset.mem_erase.mp hqe).2, (Finset.mem_erase.mp hqe).1.symm, hqc⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun p hp ↦ by
        obtain ⟨h1, h2, h12, hc⟩ := mem_commPairs.mp hp
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨mem_nzPauli.mpr h1,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h12.symm, mem_nzPauli.mpr h2⟩, hc⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hre, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), ← nzPauli_eq_erase, hsum0,
    Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hcomm_sum]
  congr 1; ring

private lemma sum_sq_sq_eq_pauli_sum {m : ℕ} (c : PauliLabel m → ℝ) (hc0 : c 0 = 1) :
    (∑ α : PauliLabel m, c α ^ 2) ^ 2 =
      1 + 2 * ∑ α ∈ nzPauli m, c α ^ 2 + ∑ α ∈ nzPauli m, c α ^ 4 +
        ∑ p ∈ commPairs m, c p.1 ^ 2 * c p.2 ^ 2 +
        ∑ p ∈ antiPairs m, c p.1 ^ 2 * c p.2 ^ 2 := by
  classical
  have h1 : ∑ α : PauliLabel m, c α ^ 2 = 1 + ∑ α ∈ nzPauli m, c α ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), ← nzPauli_eq_erase, hc0, one_pow]
  have hsq : (∑ α ∈ nzPauli m, c α ^ 2) ^ 2 =
      ∑ α ∈ nzPauli m, c α ^ 4 +
        ∑ p ∈ (nzPauli m ×ˢ nzPauli m).filter (fun p ↦ p.1 ≠ p.2), c p.1 ^ 2 * c p.2 ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hsplit (α : PauliLabel m) (hα : α ∈ nzPauli m) :
        ∑ β ∈ nzPauli m, c α ^ 2 * c β ^ 2 =
          c α ^ 4 + ∑ β ∈ (nzPauli m).erase α, c α ^ 2 * c β ^ 2 := by
      rw [← Finset.add_sum_erase (nzPauli m) _ hα]; congr 1; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_sigma']
    exact Finset.sum_bij (fun q _ ↦ (q.1, q.2))
      (fun q hq ↦ by
        obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hq1, (Finset.mem_erase.mp hq2).2⟩, (Finset.mem_erase.mp hq2).1.symm⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun p hp ↦ by
        obtain ⟨hp12, hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hp1, Finset.mem_erase.mpr ⟨hne.symm, hp2⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hpart : (nzPauli m ×ˢ nzPauli m).filter (fun p ↦ p.1 ≠ p.2) =
      commPairs m ∪ antiPairs m := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, mem_nzPauli, Finset.mem_union,
      mem_commPairs, mem_antiPairs]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩; by_cases hc : Commute (pauliString p.1) (pauliString p.2)
      · exact Or.inl ⟨h1, h2, hne, hc⟩
      · exact Or.inr hc
    · rintro (⟨h1, h2, hne, _⟩ | hnc)
      · exact ⟨⟨h1, h2⟩, hne⟩
      · refine ⟨⟨fun h0 ↦ hnc (by rw [h0, pauliString_zero]; exact Commute.one_left _),
          fun h0 ↦ hnc (by rw [h0, pauliString_zero]; exact Commute.one_right _)⟩,
          fun heq ↦ hnc (by rw [heq])⟩
  have hdisj : Disjoint (commPairs m) (antiPairs m) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      (mem_antiPairs.mp h2) (mem_commPairs.mp h1).2.2.2
  rw [h1, add_sq, one_pow, mul_one, hsq, hpart, Finset.sum_union hdisj]; ring

private lemma antiFlatness_eq_pauli_sum {nA nB : ℕ}
    {τ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hτ : IsPureStateMatrix τ) :
    antiFlatness (splitBipartite τ) = ((2 : ℝ) ^ nA)⁻¹ ^ 2 * (
      ∑ α ∈ nzPauli nA, pauliExp (embA α) τ ^ 2 -
      ∑ α ∈ nzPauli nA, pauliExp (embA α) τ ^ 4 +
      ∑ p ∈ commPairs nA, pauliExp (embA p.1) τ * pauliExp (embA p.2) τ *
        (pauliString (embA p.1) * pauliString (embA p.2) * τ).trace.re -
      ∑ p ∈ commPairs nA, pauliExp (embA p.1) τ ^ 2 * pauliExp (embA p.2) τ ^ 2 -
      ∑ p ∈ antiPairs nA, pauliExp (embA p.1) τ ^ 2 * pauliExp (embA p.2) τ ^ 2) := by
  let σ := (splitBipartite τ).partialTraceRight
  have hσH : σ.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.partialTraceRight_conjTranspose,
      (splitBipartite_isHermitian hτ.1).eq]
  have hσTr : σ.trace = 1 :=
    (Matrix.trace_partialTraceRight _).trans ((splitBipartite_trace τ).trans hτ.2.2)
  have hexp_eq (α : PauliLabel nA) : pauliExp α σ = pauliExp (embA α) τ := by
    simp only [pauliExp, σ, pauliTrace_partialTraceRight, pauliString_embA]
  have h2_eq : ((σ ^ 2).trace.re) ^ 2 =
      ((2 : ℝ) ^ nA)⁻¹ ^ 2 * (∑ α : PauliLabel nA, pauliExp α σ ^ 2) ^ 2 := by
    have hpur : (∑ α : PauliLabel nA, pauliExp α σ ^ 2) / (2 : ℝ) ^ nA = (σ ^ 2).trace.re := by
      simpa [pauliTomography_def, ← Finset.sum_div, Matrix.purity_def, ← sq, pauliExp] using
        sum_pauliTomography_eq_purity_of_isHermitian hσH
    rw [← hpur, div_eq_inv_mul, mul_pow]
  rw [antiFlatness_def]
  change (σ ^ 3).trace.re - ((σ ^ 2).trace.re) ^ 2 = _
  rw [trace_cube_eq_pauli_sum hσH hσTr, h2_eq,
    sum_sq_sq_eq_pauli_sum (fun α ↦ pauliExp α σ) (by simp [pauliExp, hσTr])]
  have htr_pair (p : PauliLabel nA × PauliLabel nA) :
      (pauliString p.1 * pauliString p.2 * σ).trace.re =
        (pauliString (embA p.1) * pauliString (embA p.2) * τ).trace.re := by
    simp only [σ, pauliTrace_partialTraceRight, bipartiteTensor_pauli_mul]
  simp only [hexp_eq, htr_pair]; ring

private lemma sum_comm_sub_anti_pauliExp_sq {n : ℕ}
    {τ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hτ : IsPureStateMatrix τ) (γ₁ : PauliLabel n) :
    ∑ γ₂ ∈ commutingPauliFinset γ₁, pauliExp γ₂ τ ^ 2 -
      ∑ γ₂ ∈ (commutingPauliFinset γ₁)ᶜ, pauliExp γ₂ τ ^ 2 = (2 : ℝ) ^ n * pauliExp γ₁ τ ^ 2 := by
  classical
  have hparse := congrArg Complex.re
    (sum_trace_pauliString_mul_mul τ (pauliString γ₁ * τ * pauliString γ₁))
  have hR : ((2 : ℂ) ^ n * (τ * (pauliString γ₁ * τ * pauliString γ₁)).trace).re =
      (2 : ℝ) ^ n * pauliExp γ₁ τ ^ 2 := by
    have hrk : τ * (pauliString γ₁ * τ * pauliString γ₁) =
        (pauliString γ₁ * τ).trace • (τ * pauliString γ₁) := by
      calc _ = (τ * pauliString γ₁ * τ) * pauliString γ₁ := by simp only [mul_assoc]
        _ = ((pauliString γ₁ * τ).trace • τ) * pauliString γ₁ := by
              rw [pureState_rank_one_mul hτ (pauliString γ₁)]
        _ = _ := by rw [Matrix.smul_mul]
    rw [hrk, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm τ (pauliString γ₁), ← sq,
      trace_pauliString_mul_eq_re_of_isHermitian hτ.1 γ₁]
    change ((2 : ℂ) ^ n * ((pauliExp γ₁ τ : ℂ) ^ 2)).re = _
    rw [show (2 : ℂ) ^ n * ((pauliExp γ₁ τ : ℂ) ^ 2) =
      (((2 : ℝ) ^ n * pauliExp γ₁ τ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hL (γ₂ : PauliLabel n) :
      ((pauliString γ₂ * τ).trace *
        (pauliString γ₂ * (pauliString γ₁ * τ * pauliString γ₁)).trace).re =
      if γ₂ ∈ commutingPauliFinset γ₁ then pauliExp γ₂ τ ^ 2 else -(pauliExp γ₂ τ ^ 2) := by
    have hcyc : (pauliString γ₂ * (pauliString γ₁ * τ * pauliString γ₁)).trace =
        ((pauliString γ₁ * pauliString γ₂ * pauliString γ₁) * τ).trace := by
      calc (pauliString γ₂ * (pauliString γ₁ * τ * pauliString γ₁)).trace
          = ((pauliString γ₂ * (pauliString γ₁ * τ)) * pauliString γ₁).trace := by
              simp only [mul_assoc]
        _ = (pauliString γ₁ * (pauliString γ₂ * (pauliString γ₁ * τ))).trace :=
              Matrix.trace_mul_comm (pauliString γ₂ * (pauliString γ₁ * τ)) (pauliString γ₁)
        _ = _ := by simp only [mul_assoc]
    rw [hcyc]
    by_cases hc : Commute (pauliString γ₁) (pauliString γ₂)
    · have hconj : pauliString γ₁ * pauliString γ₂ * pauliString γ₁ = pauliString γ₂ := by
        rw [hc.eq, mul_assoc, pauliString_mul_self, mul_one]
      rw [hconj, ite_eq_left_iff.mpr fun h ↦ absurd ((mem_commutingPauliFinset γ₁ γ₂).mpr hc) h,
        trace_pauliString_mul_eq_re_of_isHermitian hτ.1 γ₂]
      simp [pauliExp, sq]
    · have hconj : pauliString γ₁ * pauliString γ₂ * pauliString γ₁ = -(pauliString γ₂) := by
        rw [(not_commute_pauliString_iff γ₁ γ₂).mp hc, neg_mul, mul_assoc,
          pauliString_mul_self, mul_one]
      rw [hconj, ite_eq_right_iff.mpr fun h ↦ absurd ((mem_commutingPauliFinset γ₁ γ₂).mp h) hc,
        Matrix.neg_mul, Matrix.trace_neg, trace_pauliString_mul_eq_re_of_isHermitian hτ.1 γ₂]
      simp [pauliExp, sq]
  rw [Complex.re_sum, Finset.sum_congr rfl (fun γ₂ _ ↦ hL γ₂),
    ← Finset.sum_add_sum_compl (commutingPauliFinset γ₁), hR] at hparse
  rw [Finset.sum_congr rfl (fun γ₂ hγ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hγ h),
    Finset.sum_congr rfl (fun γ₂ hγ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hγ)),
    Finset.sum_neg_distrib, ← sub_eq_add_neg] at hparse
  exact hparse

private lemma sum_antiPairs_sq_mul_sq {n : ℕ} {τ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hτ : IsPureStateMatrix τ) :
    ∑ p ∈ antiPairs n, pauliExp p.1 τ ^ 2 * pauliExp p.2 τ ^ 2 =
      ((2 : ℝ) ^ n) ^ 2 / 2 * linearStabilizerEntropy τ := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have htot (γ₁ : PauliLabel n) :
      ∑ γ₂ ∈ commutingPauliFinset γ₁, pauliExp γ₂ τ ^ 2 +
        ∑ γ₂ ∈ (commutingPauliFinset γ₁)ᶜ, pauliExp γ₂ τ ^ 2 = (2 : ℝ) ^ n := by
    rw [Finset.sum_add_sum_compl]
    have ht := hτ.sum_pauliTomography_eq_one
    simp only [pauliTomography_def, ← Finset.sum_div] at ht
    exact (div_eq_iff h2pos.ne').mp ht |>.trans (one_mul _)
  have hanti (γ₁ : PauliLabel n) :
      ∑ γ₂ ∈ (commutingPauliFinset γ₁)ᶜ, pauliExp γ₂ τ ^ 2 =
        (2 : ℝ) ^ n / 2 * (1 - pauliExp γ₁ τ ^ 2) := by
    linarith [htot γ₁, sum_comm_sub_anti_pauliExp_sq hτ γ₁]
  have hbij : ∑ p ∈ antiPairs n, pauliExp p.1 τ ^ 2 * pauliExp p.2 τ ^ 2 =
      ∑ γ₁ ∈ nzPauli n, pauliExp γ₁ τ ^ 2 *
        ∑ γ₂ ∈ (commutingPauliFinset γ₁)ᶜ, pauliExp γ₂ τ ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        rw [mem_antiPairs] at hp
        exact Finset.mem_sigma.mpr ⟨mem_nzPauli.mpr fun h0 ↦
          hp (by rw [show p.1 = 0 from h0, pauliString_zero]; exact Commute.one_left _),
          by simp [hp]⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun q hq ↦ ⟨(q.1, q.2), mem_antiPairs.mpr (by simpa using (Finset.mem_sigma.mp hq).2), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_congr rfl fun γ₁ _ ↦ by rw [hanti γ₁]]
  have halg : ∑ γ₁ ∈ nzPauli n, pauliExp γ₁ τ ^ 2 * ((2 : ℝ) ^ n / 2 * (1 - pauliExp γ₁ τ ^ 2)) =
      (2 : ℝ) ^ n / 2 * (∑ γ₁ ∈ nzPauli n, pauliExp γ₁ τ ^ 2 -
        ∑ γ₁ ∈ nzPauli n, pauliExp γ₁ τ ^ 4) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ by ring
  rw [halg, sum_pauliExp_sq_ne_zero hτ, sum_pauliExp_pow_four_ne_zero hτ]; ring

private lemma sum_commPairs_sq_mul_sq {n : ℕ} {τ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hτ : IsPureStateMatrix τ) :
    ∑ p ∈ commPairs n, pauliExp p.1 τ ^ 2 * pauliExp p.2 τ ^ 2 =
      ((2 : ℝ) ^ n - 2) / 2 *
        (2 * ((2 : ℝ) ^ n - 1) - (2 : ℝ) ^ n * linearStabilizerEntropy τ) := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have htot (γ₁ : PauliLabel n) :
      ∑ γ₂ ∈ commutingPauliFinset γ₁, pauliExp γ₂ τ ^ 2 +
        ∑ γ₂ ∈ (commutingPauliFinset γ₁)ᶜ, pauliExp γ₂ τ ^ 2 = (2 : ℝ) ^ n := by
    rw [Finset.sum_add_sum_compl]
    have ht := hτ.sum_pauliTomography_eq_one
    simp only [pauliTomography_def, ← Finset.sum_div] at ht
    exact (div_eq_iff h2pos.ne').mp ht |>.trans (one_mul _)
  have hcomm (γ₁ : PauliLabel n) :
      ∑ γ₂ ∈ commutingPauliFinset γ₁, pauliExp γ₂ τ ^ 2 =
        (2 : ℝ) ^ n / 2 * (1 + pauliExp γ₁ τ ^ 2) := by
    linarith [htot γ₁, sum_comm_sub_anti_pauliExp_sq hτ γ₁]
  have hbij : ∑ p ∈ commPairs n, pauliExp p.1 τ ^ 2 * pauliExp p.2 τ ^ 2 =
      ∑ γ₁ ∈ nzPauli n, pauliExp γ₁ τ ^ 2 *
        ∑ γ₂ ∈ ((commutingPauliFinset γ₁).erase 0).erase γ₁, pauliExp γ₂ τ ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        obtain ⟨h1, h2, h12, hc⟩ := mem_commPairs.mp hp
        exact Finset.mem_sigma.mpr ⟨mem_nzPauli.mpr h1,
          Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h2, by simp [hc]⟩⟩⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun q hq ↦ by
        obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
        have hne := (Finset.mem_erase.mp hq2).1
        have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).1
        have hc := (mem_commutingPauliFinset _ _).mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).2
        exact ⟨(q.1, q.2), mem_commPairs.mpr ⟨mem_nzPauli.mp hq1, h0, hne.symm, hc⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsub (γ₁ : PauliLabel n) (hγ : γ₁ ∈ nzPauli n) :
      ∑ γ₂ ∈ ((commutingPauliFinset γ₁).erase 0).erase γ₁, pauliExp γ₂ τ ^ 2 =
        ((2 : ℝ) ^ n / 2 - 1) * (1 + pauliExp γ₁ τ ^ 2) := by
    have hγ0 := mem_nzPauli.mp hγ
    have hmem0 : (0 : PauliLabel n) ∈ commutingPauliFinset γ₁ :=
      (mem_commutingPauliFinset γ₁ 0).mpr (by rw [pauliString_zero]; exact Commute.one_right _)
    have hmem1 : γ₁ ∈ (commutingPauliFinset γ₁).erase 0 :=
      Finset.mem_erase.mpr ⟨hγ0, (mem_commutingPauliFinset γ₁ γ₁).mpr (Commute.refl _)⟩
    have hadd1 := Finset.add_sum_erase _ (fun γ₂ ↦ pauliExp γ₂ τ ^ 2) hmem1
    have hadd0 := Finset.add_sum_erase _ (fun γ₂ ↦ pauliExp γ₂ τ ^ 2) hmem0
    have h0 : pauliExp (0 : PauliLabel n) τ ^ 2 = 1 := by simp [pauliExp, hτ.2.2]
    linarith [hcomm γ₁]
  rw [hbij, Finset.sum_congr rfl fun γ₁ hγ ↦ by rw [hsub γ₁ hγ]]
  have halg : ∑ γ₁ ∈ nzPauli n,
      pauliExp γ₁ τ ^ 2 * (((2 : ℝ) ^ n / 2 - 1) * (1 + pauliExp γ₁ τ ^ 2)) =
      ((2 : ℝ) ^ n - 2) / 2 *
        (∑ γ₁ ∈ nzPauli n, pauliExp γ₁ τ ^ 2 + ∑ γ₁ ∈ nzPauli n, pauliExp γ₁ τ ^ 4) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ by ring
  rw [halg, sum_pauliExp_sq_ne_zero hτ, sum_pauliExp_pow_four_ne_zero hτ]; ring

private lemma sum_commPairs_triple {n : ℕ} {τ : Matrix (QubitIdx n) (QubitIdx n) ℂ}
    (hτ : IsPureStateMatrix τ) :
    ∑ p ∈ commPairs n, pauliExp p.1 τ * pauliExp p.2 τ *
        (pauliString p.1 * pauliString p.2 * τ).trace.re =
      ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have h3 := trace_cube_eq_pauli_sum hτ.1 hτ.2.2
  have hτ3 : (τ ^ 3).trace.re = 1 := by
    rw [pow_succ, pow_succ, pow_one, hτ.2.1, hτ.2.1, hτ.2.2, Complex.one_re]
  rw [hτ3, sum_pauliExp_sq_ne_zero hτ] at h3
  have hm := congrArg (((2 : ℝ) ^ n) ^ 2 * ·) h3
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2pos.ne', one_pow, one_mul] at hm
  linarith

private lemma continuous_unitaryConj_clifford {n : ℕ}
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Continuous fun C : cliffordGroup n ↦ unitaryConj C.1 ρ := by
  have hC : Continuous fun C : cliffordGroup n ↦ (C.1 : Matrix (QubitIdx n) (QubitIdx n) ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  simpa [unitaryConj_def] using (hC.matrix_mul continuous_const).matrix_mul hC.matrix_conjTranspose

private lemma continuous_pauliExp {n : ℕ} (γ : PauliLabel n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Continuous fun C : cliffordGroup n ↦ pauliExp γ (unitaryConj C.1 ρ) :=
  Complex.continuous_re.comp (continuous_const.matrix_mul
    (continuous_unitaryConj_clifford ρ)).matrix_trace

private lemma continuous_pauliPairTrace {n : ℕ} (α β : PauliLabel n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Continuous fun C : cliffordGroup n ↦
      (pauliString α * pauliString β * unitaryConj C.1 ρ).trace.re :=
  Complex.continuous_re.comp (continuous_const.matrix_mul
    (continuous_unitaryConj_clifford ρ)).matrix_trace

private lemma pauliExp_unitaryConj_left {n : ℕ} {G : Matrix.unitaryGroup (QubitIdx n) ℂ}
    {α α' : PauliLabel n}
    (hG : (G : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α' *
      (G : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ = pauliString α)
    (τ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    pauliExp α (unitaryConj G τ) = pauliExp α' τ := by
  have hG1 : G.1ᴴ * G.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp G.2
  have hconj' : G.1ᴴ * pauliString α * G.1 = pauliString α' := by
    calc G.1ᴴ * pauliString α * G.1
        = G.1ᴴ * (G.1 * pauliString α' * G.1ᴴ) * G.1 := by rw [hG]
      _ = (G.1ᴴ * G.1) * pauliString α' * (G.1ᴴ * G.1) := by simp only [mul_assoc]
      _ = pauliString α' := by rw [hG1, one_mul, mul_one]
  have htr : (pauliString α * unitaryConj G τ).trace = (pauliString α' * τ).trace := by
    calc (pauliString α * (G.1 * τ * G.1ᴴ)).trace
        = (G.1ᴴ * pauliString α * G.1 * τ).trace := by
            rw [← mul_assoc (pauliString α), Matrix.trace_mul_cycle]; simp only [mul_assoc]
      _ = (pauliString α' * τ).trace := by rw [hconj']
  simp only [pauliExp, htr]

private lemma cliffordHaar_orbit_single {n : ℕ} (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {α β : PauliLabel n} (hα : α ≠ 0) (hβ : β ≠ 0) (k : ℕ) :
    ∫ C : cliffordGroup n, pauliExp α (unitaryConj C.1 ρ) ^ k ∂TauCeti.haarProb (cliffordGroup n) =
      ∫ C : cliffordGroup n, pauliExp β (unitaryConj C.1 ρ) ^ k
        ∂TauCeti.haarProb (cliffordGroup n) := by
  obtain ⟨G, hG, hGα⟩ := cliffordGroup_transitive_nonidentity hβ hα
  calc ∫ C : cliffordGroup n, pauliExp α (unitaryConj C.1 ρ) ^ k
        ∂TauCeti.haarProb (cliffordGroup n)
      = ∫ C : cliffordGroup n, pauliExp α (unitaryConj (⟨G, hG⟩ * C).1 ρ) ^ k
          ∂TauCeti.haarProb (cliffordGroup n) :=
          (integral_mul_left_eq_self (fun C : cliffordGroup n ↦
            pauliExp α (unitaryConj C.1 ρ) ^ k) ⟨G, hG⟩).symm
    _ = ∫ C : cliffordGroup n, pauliExp β (unitaryConj C.1 ρ) ^ k
          ∂TauCeti.haarProb (cliffordGroup n) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun C ↦ ?_)
          change pauliExp α (unitaryConj (G * C.1) ρ) ^ k = _
          rw [unitaryConj_mul_eq G C.1 ρ, pauliExp_unitaryConj_left hGα]

private lemma cliffordHaar_orbit_pair_sq {n : ℕ} (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {α β α' β' : PauliLabel n} {G : Matrix.unitaryGroup (QubitIdx n) ℂ} (hG : G ∈ cliffordGroup n)
    (hGα : G.1 * pauliString α' * G.1ᴴ = pauliString α)
    (hGβ : G.1 * pauliString β' * G.1ᴴ = pauliString β) :
    ∫ C : cliffordGroup n,
        pauliExp α (unitaryConj C.1 ρ) ^ 2 * pauliExp β (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup n) =
      ∫ C : cliffordGroup n,
        pauliExp α' (unitaryConj C.1 ρ) ^ 2 * pauliExp β' (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup n) := by
  calc _ = ∫ C : cliffordGroup n,
          pauliExp α (unitaryConj (⟨G, hG⟩ * C).1 ρ) ^ 2 *
          pauliExp β (unitaryConj (⟨G, hG⟩ * C).1 ρ) ^ 2
          ∂TauCeti.haarProb (cliffordGroup n) :=
        (integral_mul_left_eq_self (fun C : cliffordGroup n ↦
          pauliExp α (unitaryConj C.1 ρ) ^ 2 * pauliExp β (unitaryConj C.1 ρ) ^ 2)
          ⟨G, hG⟩).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun C ↦ by
          change pauliExp α (unitaryConj (G * C.1) ρ) ^ 2 *
            pauliExp β (unitaryConj (G * C.1) ρ) ^ 2 = _
          rw [unitaryConj_mul_eq G C.1 ρ, pauliExp_unitaryConj_left hGα,
            pauliExp_unitaryConj_left hGβ])

private lemma cliffordHaar_orbit_comm_triple {n : ℕ} (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ)
    {α β α' β' : PauliLabel n} {G : Matrix.unitaryGroup (QubitIdx n) ℂ} (hG : G ∈ cliffordGroup n)
    (hGα : G.1 * pauliString α' * G.1ᴴ = pauliString α)
    (hGβ : G.1 * pauliString β' * G.1ᴴ = pauliString β) :
    ∫ C : cliffordGroup n,
        pauliExp α (unitaryConj C.1 ρ) * pauliExp β (unitaryConj C.1 ρ) *
          (pauliString α * pauliString β * unitaryConj C.1 ρ).trace.re
        ∂TauCeti.haarProb (cliffordGroup n) =
      ∫ C : cliffordGroup n,
        pauliExp α' (unitaryConj C.1 ρ) * pauliExp β' (unitaryConj C.1 ρ) *
          (pauliString α' * pauliString β' * unitaryConj C.1 ρ).trace.re
        ∂TauCeti.haarProb (cliffordGroup n) := by
  have hG1 : G.1ᴴ * G.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp G.2
  have hG2 : G.1 * G.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp G.2
  have h1 : G.1ᴴ * pauliString α * G.1 = pauliString α' := by
    calc G.1ᴴ * pauliString α * G.1
        = G.1ᴴ * (G.1 * pauliString α' * G.1ᴴ) * G.1 := by rw [hGα]
      _ = (G.1ᴴ * G.1) * pauliString α' * (G.1ᴴ * G.1) := by simp only [mul_assoc]
      _ = pauliString α' := by rw [hG1, one_mul, mul_one]
  have h2 : G.1ᴴ * pauliString β * G.1 = pauliString β' := by
    calc G.1ᴴ * pauliString β * G.1
        = G.1ᴴ * (G.1 * pauliString β' * G.1ᴴ) * G.1 := by rw [hGβ]
      _ = (G.1ᴴ * G.1) * pauliString β' * (G.1ᴴ * G.1) := by simp only [mul_assoc]
      _ = pauliString β' := by rw [hG1, one_mul, mul_one]
  have hconj_ab : G.1ᴴ * (pauliString α * pauliString β) * G.1 =
      pauliString α' * pauliString β' := by
    calc G.1ᴴ * (pauliString α * pauliString β) * G.1
        = G.1ᴴ * (pauliString α * 1 * pauliString β) * G.1 := by rw [mul_one]
      _ = G.1ᴴ * (pauliString α * (G.1 * G.1ᴴ) * pauliString β) * G.1 := by rw [hG2]
      _ = (G.1ᴴ * pauliString α * G.1) * (G.1ᴴ * pauliString β * G.1) := by simp only [mul_assoc]
      _ = pauliString α' * pauliString β' := by rw [h1, h2]
  calc _ = ∫ C : cliffordGroup n,
          pauliExp α (unitaryConj (⟨G, hG⟩ * C).1 ρ) *
            pauliExp β (unitaryConj (⟨G, hG⟩ * C).1 ρ) *
            (pauliString α * pauliString β * unitaryConj (⟨G, hG⟩ * C).1 ρ).trace.re
          ∂TauCeti.haarProb (cliffordGroup n) :=
        (integral_mul_left_eq_self (fun C : cliffordGroup n ↦
          pauliExp α (unitaryConj C.1 ρ) * pauliExp β (unitaryConj C.1 ρ) *
            (pauliString α * pauliString β * unitaryConj C.1 ρ).trace.re) ⟨G, hG⟩).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun C ↦ by
          change pauliExp α (unitaryConj (G * C.1) ρ) *
            pauliExp β (unitaryConj (G * C.1) ρ) *
            (pauliString α * pauliString β * unitaryConj (G * C.1) ρ).trace.re = _
          rw [unitaryConj_mul_eq G C.1 ρ, pauliExp_unitaryConj_left hGα,
            pauliExp_unitaryConj_left hGβ]
          congr 2
          rw [unitaryConj_def G]
          rw [show (pauliString α * pauliString β * (G.1 * unitaryConj C.1 ρ * G.1ᴴ)).trace =
            (G.1ᴴ * (pauliString α * pauliString β) * G.1 * unitaryConj C.1 ρ).trace by
              rw [← mul_assoc (pauliString α * pauliString β),
                Matrix.trace_mul_comm ((pauliString α * pauliString β) * (G.1 * unitaryConj C.1 ρ))
                  G.1ᴴ]
              simp only [mul_assoc], hconj_ab])

private lemma haar_avg_of_orbit_const {n : ℕ} {α : Type*} (S : Finset α)
    (f : α → cliffordGroup n → ℝ)
    (hf_int : ∀ x ∈ S, Integrable (f x) (TauCeti.haarProb (cliffordGroup n)))
    (hf_eq : ∀ x ∈ S, ∀ y ∈ S, ∫ C, f x C ∂TauCeti.haarProb (cliffordGroup n) =
      ∫ C, f y C ∂TauCeti.haarProb (cliffordGroup n))
    (c : ℝ) (hsum : ∀ C : cliffordGroup n, ∑ x ∈ S, f x C = c)
    {x₀ : α} (hx₀ : x₀ ∈ S) :
    ∫ C, f x₀ C ∂TauCeti.haarProb (cliffordGroup n) = c / (S.card : ℝ) := by
  have hSpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x₀, hx₀⟩)
  have h1 : (S.card : ℝ) * ∫ C, f x₀ C ∂TauCeti.haarProb (cliffordGroup n) = c := by
    calc (S.card : ℝ) * ∫ C, f x₀ C ∂TauCeti.haarProb (cliffordGroup n)
        = ∑ _x ∈ S, ∫ C, f x₀ C ∂TauCeti.haarProb (cliffordGroup n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ S, ∫ C, f x C ∂TauCeti.haarProb (cliffordGroup n) :=
            Finset.sum_congr rfl fun x hx ↦ hf_eq x₀ hx₀ x hx
      _ = ∫ C, (∑ x ∈ S, f x C) ∂TauCeti.haarProb (cliffordGroup n) :=
            (MeasureTheory.integral_finsetSum S hf_int).symm
      _ = ∫ _ : cliffordGroup n, c ∂TauCeti.haarProb (cliffordGroup n) :=
            integral_congr_ae (Filter.Eventually.of_forall hsum)
      _ = c := by simp
  exact (eq_div_iff hSpos).mpr (by linarith)

private lemma cast_four_pow_eq (m : ℕ) : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma card_nzPauli_real (m : ℕ) :
    ((nzPauli m).card : ℝ) = ((2 : ℝ) ^ m) ^ 2 - 1 := by
  rw [card_nzPauli, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  push_cast; rw [cast_four_pow_eq]

private lemma card_antiPairs_real {m : ℕ} (hm : 1 ≤ m) :
    ((antiPairs m).card : ℝ) = (((2 : ℝ) ^ m) ^ 2 - 1) * (((2 : ℝ) ^ m) ^ 2 / 2) := by
  have h2dvd : 2 ∣ 4 ^ m := by
    rw [show m = (m - 1) + 1 by omega, pow_succ]; exact ⟨4 ^ (m - 1) * 2, by ring⟩
  rw [card_antiPairs, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)),
    Nat.cast_div h2dvd (by norm_num)]
  push_cast; rw [cast_four_pow_eq]

private lemma card_commPairs_real {m : ℕ} (hm : 1 ≤ m) :
    ((commPairs m).card : ℝ) = (((2 : ℝ) ^ m) ^ 2 - 1) * (((2 : ℝ) ^ m) ^ 2 / 2 - 2) := by
  have h2dvd : 2 ∣ 4 ^ m := by
    rw [show m = (m - 1) + 1 by omega, pow_succ]; exact ⟨4 ^ (m - 1) * 2, by ring⟩
  have hsub : 2 ≤ 4 ^ m / 2 := by
    have : 4 ≤ 4 ^ m := by calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  rw [card_commPairs, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)),
    Nat.cast_sub hsub, Nat.cast_div h2dvd (by norm_num)]
  push_cast; rw [cast_four_pow_eq]

private lemma haarIntegral_pauliExp_sq {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {γ : PauliLabel n} (hγ : γ ∈ nzPauli n) :
    ∫ C : cliffordGroup n, pauliExp γ (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup n) =
      ((2 : ℝ) ^ n - 1) / (((2 : ℝ) ^ n) ^ 2 - 1) := by
  have h := haar_avg_of_orbit_const (nzPauli n)
    (fun x C ↦ pauliExp x (unitaryConj C.1 ρ) ^ 2)
    (fun x _ ↦ TauCeti.integrable_continuousMap _ ⟨_, (continuous_pauliExp x ρ).pow 2⟩)
    (fun x hx y hy ↦ cliffordHaar_orbit_single ρ (mem_nzPauli.mp hx) (mem_nzPauli.mp hy) 2)
    ((2 : ℝ) ^ n - 1) (fun C ↦ sum_pauliExp_sq_ne_zero (hρ.unitaryConj C.1)) hγ
  rwa [card_nzPauli_real] at h

private lemma haarIntegral_pauliExp_pow_four {n : ℕ}
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {γ : PauliLabel n} (hγ : γ ∈ nzPauli n) :
    ∫ C : cliffordGroup n, pauliExp γ (unitaryConj C.1 ρ) ^ 4
        ∂TauCeti.haarProb (cliffordGroup n) =
      ((2 : ℝ) ^ n - 1 - (2 : ℝ) ^ n * linearStabilizerEntropy ρ) /
        (((2 : ℝ) ^ n) ^ 2 - 1) := by
  have h := haar_avg_of_orbit_const (nzPauli n)
    (fun x C ↦ pauliExp x (unitaryConj C.1 ρ) ^ 4)
    (fun x _ ↦ TauCeti.integrable_continuousMap _ ⟨_, (continuous_pauliExp x ρ).pow 4⟩)
    (fun x hx y hy ↦ cliffordHaar_orbit_single ρ (mem_nzPauli.mp hx) (mem_nzPauli.mp hy) 4)
    ((2 : ℝ) ^ n - 1 - (2 : ℝ) ^ n * linearStabilizerEntropy ρ)
    (fun C ↦ by
      rw [sum_pauliExp_pow_four_ne_zero (hρ.unitaryConj C.1),
        linearStabilizerEntropy_cliffordConj C.2]) hγ
  rwa [card_nzPauli_real] at h

private lemma haarIntegral_antiPairs_sq {n : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {p : PauliLabel n × PauliLabel n} (hp : p ∈ antiPairs n) :
    ∫ C : cliffordGroup n,
        pauliExp p.1 (unitaryConj C.1 ρ) ^ 2 * pauliExp p.2 (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup n) =
      (((2 : ℝ) ^ n) ^ 2 / 2 * linearStabilizerEntropy ρ) /
        ((((2 : ℝ) ^ n) ^ 2 - 1) * (((2 : ℝ) ^ n) ^ 2 / 2)) := by
  have h := haar_avg_of_orbit_const (antiPairs n)
    (fun q C ↦ pauliExp q.1 (unitaryConj C.1 ρ) ^ 2 * pauliExp q.2 (unitaryConj C.1 ρ) ^ 2)
    (fun q _ ↦ TauCeti.integrable_continuousMap _
      ⟨_, ((continuous_pauliExp q.1 ρ).pow 2).mul ((continuous_pauliExp q.2 ρ).pow 2)⟩)
    (fun q hq r hr ↦ by
      obtain ⟨G, hG, hGq1, hGq2⟩ := cliffordGroup_transitive_anticommuting
        (mem_antiPairs.mp hr) (mem_antiPairs.mp hq)
      exact cliffordHaar_orbit_pair_sq ρ hG hGq1 hGq2)
    (((2 : ℝ) ^ n) ^ 2 / 2 * linearStabilizerEntropy ρ)
    (fun C ↦ by
      rw [sum_antiPairs_sq_mul_sq (hρ.unitaryConj C.1), linearStabilizerEntropy_cliffordConj C.2])
    hp
  rwa [card_antiPairs_real hn] at h

private lemma haarIntegral_commPairs_sq {n : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {p : PauliLabel n × PauliLabel n} (hp : p ∈ commPairs n) :
    ∫ C : cliffordGroup n,
        pauliExp p.1 (unitaryConj C.1 ρ) ^ 2 * pauliExp p.2 (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup n) =
      (((2 : ℝ) ^ n - 2) / 2 * (2 * ((2 : ℝ) ^ n - 1) - (2 : ℝ) ^ n * linearStabilizerEntropy ρ)) /
        ((((2 : ℝ) ^ n) ^ 2 - 1) * (((2 : ℝ) ^ n) ^ 2 / 2 - 2)) := by
  have h := haar_avg_of_orbit_const (commPairs n)
    (fun q C ↦ pauliExp q.1 (unitaryConj C.1 ρ) ^ 2 * pauliExp q.2 (unitaryConj C.1 ρ) ^ 2)
    (fun q _ ↦ TauCeti.integrable_continuousMap _
      ⟨_, ((continuous_pauliExp q.1 ρ).pow 2).mul ((continuous_pauliExp q.2 ρ).pow 2)⟩)
    (fun q hq r hr ↦ by
      obtain ⟨hq1, hq2, hq12, hqc⟩ := mem_commPairs.mp hq
      obtain ⟨hr1, hr2, hr12, hrc⟩ := mem_commPairs.mp hr
      obtain ⟨G, hG, hGq1, hGq2⟩ :=
        cliffordGroup_transitive_commuting hr1 hr2 hr12 hrc hq1 hq2 hq12 hqc
      exact cliffordHaar_orbit_pair_sq ρ hG hGq1 hGq2)
    (((2 : ℝ) ^ n - 2) / 2 * (2 * ((2 : ℝ) ^ n - 1) - (2 : ℝ) ^ n * linearStabilizerEntropy ρ))
    (fun C ↦ by
      rw [sum_commPairs_sq_mul_sq (hρ.unitaryConj C.1), linearStabilizerEntropy_cliffordConj C.2])
    hp
  rwa [card_commPairs_real hn] at h

private lemma haarIntegral_commPairs_triple {n : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ)
    {p : PauliLabel n × PauliLabel n} (hp : p ∈ commPairs n) :
    ∫ C : cliffordGroup n,
        pauliExp p.1 (unitaryConj C.1 ρ) * pauliExp p.2 (unitaryConj C.1 ρ) *
          (pauliString p.1 * pauliString p.2 * unitaryConj C.1 ρ).trace.re
        ∂TauCeti.haarProb (cliffordGroup n) =
      (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2)) /
        ((((2 : ℝ) ^ n) ^ 2 - 1) * (((2 : ℝ) ^ n) ^ 2 / 2 - 2)) := by
  have h := haar_avg_of_orbit_const (commPairs n)
    (fun q C ↦ pauliExp q.1 (unitaryConj C.1 ρ) * pauliExp q.2 (unitaryConj C.1 ρ) *
      (pauliString q.1 * pauliString q.2 * unitaryConj C.1 ρ).trace.re)
    (fun q _ ↦ TauCeti.integrable_continuousMap _
      ⟨_, ((continuous_pauliExp q.1 ρ).mul (continuous_pauliExp q.2 ρ)).mul
        (continuous_pauliPairTrace q.1 q.2 ρ)⟩)
    (fun q hq r hr ↦ by
      obtain ⟨hq1, hq2, hq12, hqc⟩ := mem_commPairs.mp hq
      obtain ⟨hr1, hr2, hr12, hrc⟩ := mem_commPairs.mp hr
      obtain ⟨G, hG, hGq1, hGq2⟩ :=
        cliffordGroup_transitive_commuting hr1 hr2 hr12 hrc hq1 hq2 hq12 hqc
      exact cliffordHaar_orbit_comm_triple ρ hG hGq1 hGq2)
    (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2))
    (fun C ↦ sum_commPairs_triple (hρ.unitaryConj C.1)) hp
  rwa [card_commPairs_real hn] at h

private lemma antiFlatness_clifford_algebra {d dA M : ℝ} (hd : 4 ≤ d) (hdA : 2 ≤ dA) :
    (dA ^ 2)⁻¹ * ((dA ^ 2 - 1) * ((d - 1) / (d ^ 2 - 1)) -
      (dA ^ 2 - 1) * ((d - 1 - d * M) / (d ^ 2 - 1)) +
      (dA ^ 2 - 1) * (dA ^ 2 / 2 - 2) * (((d - 1) * (d - 2)) / ((d ^ 2 - 1) * (d ^ 2 / 2 - 2))) -
      (dA ^ 2 - 1) * (dA ^ 2 / 2 - 2) *
        (((d - 2) / 2 * (2 * (d - 1) - d * M)) / ((d ^ 2 - 1) * (d ^ 2 / 2 - 2))) -
      (dA ^ 2 - 1) * (dA ^ 2 / 2) * ((d ^ 2 / 2 * M) / ((d ^ 2 - 1) * (d ^ 2 / 2)))) =
      (d ^ 2 - dA ^ 2) * (dA ^ 2 - 1) / ((d ^ 2 - 1) * (d + 2) * dA ^ 2) * M := by
  have hne1 : d ^ 2 - 1 ≠ 0 := by nlinarith
  have hne3 : d + 2 ≠ 0 := by linarith
  have hne4 : dA ≠ 0 := by linarith
  have hne5 : d ^ 2 / 2 ≠ 0 := by nlinarith
  have hne6 : d ^ 2 - 4 ≠ 0 := by nlinarith
  rw [show d ^ 2 / 2 - 2 = (d ^ 2 - 4) / 2 by ring]
  field_simp [hne1, hne3, hne4, hne5, hne6]
  ring

private lemma antiFlatness_clifford_eval {d dA M I1 I2 I3 I4 I5 : ℝ}
    (h1 : I1 = (dA ^ 2 - 1) * ((d - 1) / (d ^ 2 - 1)))
    (h2 : I2 = (dA ^ 2 - 1) * ((d - 1 - d * M) / (d ^ 2 - 1)))
    (h3 : I3 = (dA ^ 2 - 1) * (dA ^ 2 / 2 - 2) *
      (((d - 1) * (d - 2)) / ((d ^ 2 - 1) * (d ^ 2 / 2 - 2))))
    (h4 : I4 = (dA ^ 2 - 1) * (dA ^ 2 / 2 - 2) *
      (((d - 2) / 2 * (2 * (d - 1) - d * M)) / ((d ^ 2 - 1) * (d ^ 2 / 2 - 2))))
    (h5 : I5 = (dA ^ 2 - 1) * (dA ^ 2 / 2) *
      ((d ^ 2 / 2 * M) / ((d ^ 2 - 1) * (d ^ 2 / 2))))
    (hd : 4 ≤ d) (hdA : 2 ≤ dA) :
    (dA ^ 2)⁻¹ * (I1 - I2 + I3 - I4 - I5) =
      (d ^ 2 - dA ^ 2) * (dA ^ 2 - 1) / ((d ^ 2 - 1) * (d + 2) * dA ^ 2) * M := by
  rw [h1, h2, h3, h4, h5]
  exact antiFlatness_clifford_algebra hd hdA

private lemma haarIntegral_cliffordGroup_antiFlatness_zeroLeft {nB : ℕ}
    {ρ : Matrix (QubitIdx (0 + nB)) (QubitIdx (0 + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    ∫ C : cliffordGroup (0 + nB),
        antiFlatness (splitBipartite (unitaryConj C.1 ρ))
        ∂TauCeti.haarProb (cliffordGroup (0 + nB)) = 0 := by
  have hzero (C : cliffordGroup (0 + nB)) :
      antiFlatness (splitBipartite (unitaryConj C.1 ρ)) = 0 := by
    let σ := (splitBipartite (unitaryConj C.1 ρ)).partialTraceRight
    have hTr : σ.trace = 1 :=
      (Matrix.trace_partialTraceRight _).trans
        ((splitBipartite_trace _).trans (hρ.unitaryConj C.1).2.2)
    have hσ1 : σ = 1 := by
      ext i j
      rw [Subsingleton.elim j i, Matrix.one_apply_eq]
      simp only [Matrix.trace, Matrix.diag_apply] at hTr
      rw [Finset.sum_eq_single i
        (fun k _ hk ↦ absurd (Subsingleton.elim k i) hk)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hTr
      exact hTr
    rw [antiFlatness_def]; change (σ ^ 3).trace.re - ((σ ^ 2).trace.re) ^ 2 = 0
    rw [hσ1, one_pow, one_pow]; simp
  simp [hzero]

private lemma haarIntegral_cliffordGroup_antiFlatness_zeroRight {nA : ℕ}
    {ρ : Matrix (QubitIdx (nA + 0)) (QubitIdx (nA + 0)) ℂ} (hρ : IsPureStateMatrix ρ) :
    ∫ C : cliffordGroup (nA + 0),
        antiFlatness (splitBipartite (unitaryConj C.1 ρ))
        ∂TauCeti.haarProb (cliffordGroup (nA + 0)) = 0 := by
  have hzero (C : cliffordGroup (nA + 0)) :
      antiFlatness (splitBipartite (unitaryConj C.1 ρ)) = 0 := by
    let τ := unitaryConj C.1 ρ
    have hτ : IsPureStateMatrix τ := hρ.unitaryConj C.1
    let σ := (splitBipartite τ).partialTraceRight
    let e : QubitIdx nA ≃ QubitIdx (nA + 0) :=
      (Equiv.prodUnique (QubitIdx nA) (QubitIdx 0)).symm.trans (qubitSplitEquiv nA 0).symm
    have hσ_eq : σ = τ.submatrix e e := by
      ext x y; simp only [σ, Matrix.partialTraceRight_apply, splitBipartite_apply,
        Matrix.submatrix_apply, Fintype.sum_unique, default]
      rfl
    have hσ2 : σ * σ = σ := by
      rw [hσ_eq, Matrix.submatrix_mul_equiv _ _ _ e, hτ.2.1]
    have hσTr : σ.trace = 1 :=
      (Matrix.trace_partialTraceRight _).trans ((splitBipartite_trace τ).trans hτ.2.2)
    rw [antiFlatness_def]; change (σ ^ 3).trace.re - ((σ ^ 2).trace.re) ^ 2 = 0
    rw [pow_succ, pow_succ, pow_one, hσ2, hσ2, hσTr]; norm_num
  simp [hzero]

private lemma integral_five_terms {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) :
    ∫ x, (f₁ x - f₂ x + f₃ x - f₄ x - f₅ x) ∂μ =
      (∫ x, f₁ x ∂μ) - (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) -
        (∫ x, f₄ x ∂μ) - (∫ x, f₅ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x - f₂ x) μ := h₁.sub h₂
  have h123 : Integrable (fun x ↦ f₁ x - f₂ x + f₃ x) μ := h12.add h₃
  have h1234 : Integrable (fun x ↦ f₁ x - f₂ x + f₃ x - f₄ x) μ := h123.sub h₄
  rw [integral_sub h1234 h₅, integral_sub h123 h₄, integral_add h12 h₃, integral_sub h₁ h₂]

private lemma af_h2_int {nA nB : ℕ}
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (γ : PauliLabel (nA + nB)) :
    Integrable (fun C : cliffordGroup (nA + nB) ↦ pauliExp γ (unitaryConj C.1 ρ) ^ 2)
      (TauCeti.haarProb (cliffordGroup (nA + nB))) :=
  TauCeti.integrable_continuousMap _ ⟨_, (continuous_pauliExp γ ρ).pow 2⟩

private lemma af_h4_int {nA nB : ℕ}
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (γ : PauliLabel (nA + nB)) :
    Integrable (fun C : cliffordGroup (nA + nB) ↦ pauliExp γ (unitaryConj C.1 ρ) ^ 4)
      (TauCeti.haarProb (cliffordGroup (nA + nB))) :=
  TauCeti.integrable_continuousMap _ ⟨_, (continuous_pauliExp γ ρ).pow 4⟩

private lemma af_hp2_int {nA nB : ℕ}
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ}
    (p : PauliLabel (nA + nB) × PauliLabel (nA + nB)) :
    Integrable (fun C : cliffordGroup (nA + nB) ↦
      pauliExp p.1 (unitaryConj C.1 ρ) ^ 2 * pauliExp p.2 (unitaryConj C.1 ρ) ^ 2)
      (TauCeti.haarProb (cliffordGroup (nA + nB))) :=
  TauCeti.integrable_continuousMap _ ⟨_,
    ((continuous_pauliExp p.1 ρ).pow 2).mul ((continuous_pauliExp p.2 ρ).pow 2)⟩

private lemma af_htr_int {nA nB : ℕ}
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ}
    (p : PauliLabel (nA + nB) × PauliLabel (nA + nB)) :
    Integrable (fun C : cliffordGroup (nA + nB) ↦
      pauliExp p.1 (unitaryConj C.1 ρ) * pauliExp p.2 (unitaryConj C.1 ρ) *
        (pauliString p.1 * pauliString p.2 * unitaryConj C.1 ρ).trace.re)
      (TauCeti.haarProb (cliffordGroup (nA + nB))) :=
  TauCeti.integrable_continuousMap _ ⟨_,
    ((continuous_pauliExp p.1 ρ).mul (continuous_pauliExp p.2 ρ)).mul
      (continuous_pauliPairTrace p.1 p.2 ρ)⟩

private lemma af_sum_integral_rw {nA nB : ℕ}
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ}
    {f₁ f₂ f₃ f₄ f₅ : cliffordGroup (nA + nB) → ℝ}
    (h₁ : Integrable f₁ (TauCeti.haarProb (cliffordGroup (nA + nB))))
    (h₂ : Integrable f₂ (TauCeti.haarProb (cliffordGroup (nA + nB))))
    (h₃ : Integrable f₃ (TauCeti.haarProb (cliffordGroup (nA + nB))))
    (h₄ : Integrable f₄ (TauCeti.haarProb (cliffordGroup (nA + nB))))
    (h₅ : Integrable f₅ (TauCeti.haarProb (cliffordGroup (nA + nB))))
    (hf : ∀ C : cliffordGroup (nA + nB),
      antiFlatness (splitBipartite (unitaryConj C.1 ρ)) =
        ((2 : ℝ) ^ nA)⁻¹ ^ 2 * (f₁ C - f₂ C + f₃ C - f₄ C - f₅ C))
    {I₁ I₂ I₃ I₄ I₅ : ℝ}
    (e₁ : (∫ C, f₁ C ∂TauCeti.haarProb (cliffordGroup (nA + nB))) = I₁)
    (e₂ : (∫ C, f₂ C ∂TauCeti.haarProb (cliffordGroup (nA + nB))) = I₂)
    (e₃ : (∫ C, f₃ C ∂TauCeti.haarProb (cliffordGroup (nA + nB))) = I₃)
    (e₄ : (∫ C, f₄ C ∂TauCeti.haarProb (cliffordGroup (nA + nB))) = I₄)
    (e₅ : (∫ C, f₅ C ∂TauCeti.haarProb (cliffordGroup (nA + nB))) = I₅) :
    ∫ C : cliffordGroup (nA + nB), antiFlatness (splitBipartite (unitaryConj C.1 ρ))
        ∂TauCeti.haarProb (cliffordGroup (nA + nB)) =
      (((2 : ℝ) ^ nA) ^ 2)⁻¹ * (I₁ - I₂ + I₃ - I₄ - I₅) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall hf), integral_const_mul, inv_pow,
    integral_five_terms (TauCeti.haarProb (cliffordGroup (nA + nB))) h₁ h₂ h₃ h₄ h₅,
    e₁, e₂, e₃, e₄, e₅]

private lemma antiFlatness_pos_integral_split {nA nB : ℕ}
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    ∫ C : cliffordGroup (nA + nB), antiFlatness (splitBipartite (unitaryConj C.1 ρ))
        ∂TauCeti.haarProb (cliffordGroup (nA + nB)) =
      (((2 : ℝ) ^ nA) ^ 2)⁻¹ * (
        (∑ α ∈ nzPauli nA, ∫ C : cliffordGroup (nA + nB),
          pauliExp (embA (nB := nB) α) (unitaryConj C.1 ρ) ^ 2
          ∂TauCeti.haarProb (cliffordGroup (nA + nB))) -
        (∑ α ∈ nzPauli nA, ∫ C : cliffordGroup (nA + nB),
          pauliExp (embA (nB := nB) α) (unitaryConj C.1 ρ) ^ 4
          ∂TauCeti.haarProb (cliffordGroup (nA + nB))) +
        (∑ p ∈ commPairs nA, ∫ C : cliffordGroup (nA + nB),
          pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) *
          pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) *
          (pauliString (embA (nB := nB) p.1) * pauliString (embA (nB := nB) p.2) *
            unitaryConj C.1 ρ).trace.re ∂TauCeti.haarProb (cliffordGroup (nA + nB))) -
        (∑ p ∈ commPairs nA, ∫ C : cliffordGroup (nA + nB),
          pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) ^ 2 *
          pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) ^ 2
          ∂TauCeti.haarProb (cliffordGroup (nA + nB))) -
        (∑ p ∈ antiPairs nA, ∫ C : cliffordGroup (nA + nB),
          pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) ^ 2 *
          pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) ^ 2
          ∂TauCeti.haarProb (cliffordGroup (nA + nB)))) :=
  af_sum_integral_rw
    (f₁ := fun C ↦ ∑ α ∈ nzPauli nA, pauliExp (embA (nB := nB) α) (unitaryConj C.1 ρ) ^ 2)
    (f₂ := fun C ↦ ∑ α ∈ nzPauli nA, pauliExp (embA (nB := nB) α) (unitaryConj C.1 ρ) ^ 4)
    (f₃ := fun C ↦ ∑ p ∈ commPairs nA,
      pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) *
      pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) *
      (pauliString (embA (nB := nB) p.1) * pauliString (embA (nB := nB) p.2) *
        unitaryConj C.1 ρ).trace.re)
    (f₄ := fun C ↦ ∑ p ∈ commPairs nA,
      pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) ^ 2 *
      pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) ^ 2)
    (f₅ := fun C ↦ ∑ p ∈ antiPairs nA,
      pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) ^ 2 *
      pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) ^ 2)
    (MeasureTheory.integrable_finsetSum (nzPauli nA) fun α _ ↦ af_h2_int (embA (nB := nB) α))
    (MeasureTheory.integrable_finsetSum (nzPauli nA) fun α _ ↦ af_h4_int (embA (nB := nB) α))
    (MeasureTheory.integrable_finsetSum (commPairs nA) fun p _ ↦
      af_htr_int (embA (nB := nB) p.1, embA (nB := nB) p.2))
    (MeasureTheory.integrable_finsetSum (commPairs nA) fun p _ ↦
      af_hp2_int (embA (nB := nB) p.1, embA (nB := nB) p.2))
    (MeasureTheory.integrable_finsetSum (antiPairs nA) fun p _ ↦
      af_hp2_int (embA (nB := nB) p.1, embA (nB := nB) p.2))
    (fun C ↦ antiFlatness_eq_pauli_sum (hρ.unitaryConj C.1))
    (MeasureTheory.integral_finsetSum (nzPauli nA) fun α _ ↦ af_h2_int (embA (nB := nB) α))
    (MeasureTheory.integral_finsetSum (nzPauli nA) fun α _ ↦ af_h4_int (embA (nB := nB) α))
    (MeasureTheory.integral_finsetSum (commPairs nA) fun p _ ↦
      af_htr_int (embA (nB := nB) p.1, embA (nB := nB) p.2))
    (MeasureTheory.integral_finsetSum (commPairs nA) fun p _ ↦
      af_hp2_int (embA (nB := nB) p.1, embA (nB := nB) p.2))
    (MeasureTheory.integral_finsetSum (antiPairs nA) fun p _ ↦
      af_hp2_int (embA (nB := nB) p.1, embA (nB := nB) p.2))

private lemma haarIntegral_cliffordGroup_antiFlatness_pos {nA nB : ℕ}
    (hnA_pos : 1 ≤ nA) (hnB_pos : 1 ≤ nB)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    ∫ C : cliffordGroup (nA + nB),
        antiFlatness (splitBipartite (unitaryConj C.1 ρ))
        ∂TauCeti.haarProb (cliffordGroup (nA + nB)) =
      (((2 : ℝ) ^ (nA + nB)) ^ 2 - ((2 : ℝ) ^ nA) ^ 2) * (((2 : ℝ) ^ nA) ^ 2 - 1) /
        ((((2 : ℝ) ^ (nA + nB)) ^ 2 - 1) * ((2 : ℝ) ^ (nA + nB) + 2) *
          ((2 : ℝ) ^ nA) ^ 2) * linearStabilizerEntropy ρ := by
  have hnab_pos : 1 ≤ nA + nB := by omega
  have hemb_nz (α : PauliLabel nA) (hα : α ∈ nzPauli nA) :
      embA (nB := nB) α ∈ nzPauli (nA + nB) :=
    mem_nzPauli.mpr fun h0 ↦ mem_nzPauli.mp hα (embA_inj (h0.trans embA_zero.symm))
  have hemb_comm (p : PauliLabel nA × PauliLabel nA) (hp : p ∈ commPairs nA) :
      (embA (nB := nB) p.1, embA (nB := nB) p.2) ∈ commPairs (nA + nB) := by
    obtain ⟨h1, h2, h12, hc⟩ := mem_commPairs.mp hp
    exact mem_commPairs.mpr ⟨mem_nzPauli.mp (hemb_nz p.1 (mem_nzPauli.mpr h1)),
      mem_nzPauli.mp (hemb_nz p.2 (mem_nzPauli.mpr h2)),
      fun heq ↦ h12 (embA_inj heq), (commute_embA p.1 p.2).mpr hc⟩
  have hemb_anti (p : PauliLabel nA × PauliLabel nA) (hp : p ∈ antiPairs nA) :
      (embA (nB := nB) p.1, embA (nB := nB) p.2) ∈ antiPairs (nA + nB) :=
    mem_antiPairs.mpr (mt (commute_embA p.1 p.2).mp (mem_antiPairs.mp hp))
  have hs1 :
      (∑ α ∈ nzPauli nA, ∫ C : cliffordGroup (nA + nB),
        pauliExp (embA (nB := nB) α) (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup (nA + nB))) =
        (((2 : ℝ) ^ nA) ^ 2 - 1) * (((2 : ℝ) ^ (nA + nB) - 1) /
          (((2 : ℝ) ^ (nA + nB)) ^ 2 - 1)) := by
    rw [Finset.sum_congr rfl fun α hα ↦ haarIntegral_pauliExp_sq hρ (hemb_nz α hα),
      Finset.sum_const, nsmul_eq_mul, card_nzPauli_real nA]
  have hs2 :
      (∑ α ∈ nzPauli nA, ∫ C : cliffordGroup (nA + nB),
        pauliExp (embA (nB := nB) α) (unitaryConj C.1 ρ) ^ 4
        ∂TauCeti.haarProb (cliffordGroup (nA + nB))) =
        (((2 : ℝ) ^ nA) ^ 2 - 1) * (((2 : ℝ) ^ (nA + nB) - 1 -
          (2 : ℝ) ^ (nA + nB) * linearStabilizerEntropy ρ) /
          (((2 : ℝ) ^ (nA + nB)) ^ 2 - 1)) := by
    rw [Finset.sum_congr rfl fun α hα ↦ haarIntegral_pauliExp_pow_four hρ (hemb_nz α hα),
      Finset.sum_const, nsmul_eq_mul, card_nzPauli_real nA]
  have hs3 :
      (∑ p ∈ commPairs nA, ∫ C : cliffordGroup (nA + nB),
        pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) *
        pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) *
        (pauliString (embA (nB := nB) p.1) * pauliString (embA (nB := nB) p.2) *
          unitaryConj C.1 ρ).trace.re ∂TauCeti.haarProb (cliffordGroup (nA + nB))) =
        (((2 : ℝ) ^ nA) ^ 2 - 1) * (((2 : ℝ) ^ nA) ^ 2 / 2 - 2) *
          ((((2 : ℝ) ^ (nA + nB) - 1) * ((2 : ℝ) ^ (nA + nB) - 2)) /
            ((((2 : ℝ) ^ (nA + nB)) ^ 2 - 1) * (((2 : ℝ) ^ (nA + nB)) ^ 2 / 2 - 2))) := by
    rw [Finset.sum_congr rfl fun p hp ↦ haarIntegral_commPairs_triple hnab_pos hρ (hemb_comm p hp),
      Finset.sum_const, nsmul_eq_mul, card_commPairs_real hnA_pos]
  have hs4 :
      (∑ p ∈ commPairs nA, ∫ C : cliffordGroup (nA + nB),
        pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) ^ 2 *
        pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup (nA + nB))) =
        (((2 : ℝ) ^ nA) ^ 2 - 1) * (((2 : ℝ) ^ nA) ^ 2 / 2 - 2) *
          ((((2 : ℝ) ^ (nA + nB) - 2) / 2 * (2 * ((2 : ℝ) ^ (nA + nB) - 1) -
            (2 : ℝ) ^ (nA + nB) * linearStabilizerEntropy ρ)) /
            ((((2 : ℝ) ^ (nA + nB)) ^ 2 - 1) * (((2 : ℝ) ^ (nA + nB)) ^ 2 / 2 - 2))) := by
    rw [Finset.sum_congr rfl fun p hp ↦ haarIntegral_commPairs_sq hnab_pos hρ (hemb_comm p hp),
      Finset.sum_const, nsmul_eq_mul, card_commPairs_real hnA_pos]
  have hs5 :
      (∑ p ∈ antiPairs nA, ∫ C : cliffordGroup (nA + nB),
        pauliExp (embA (nB := nB) p.1) (unitaryConj C.1 ρ) ^ 2 *
        pauliExp (embA (nB := nB) p.2) (unitaryConj C.1 ρ) ^ 2
        ∂TauCeti.haarProb (cliffordGroup (nA + nB))) =
        (((2 : ℝ) ^ nA) ^ 2 - 1) * (((2 : ℝ) ^ nA) ^ 2 / 2) *
          ((((2 : ℝ) ^ (nA + nB)) ^ 2 / 2 * linearStabilizerEntropy ρ) /
            ((((2 : ℝ) ^ (nA + nB)) ^ 2 - 1) * (((2 : ℝ) ^ (nA + nB)) ^ 2 / 2))) := by
    rw [Finset.sum_congr rfl fun p hp ↦ haarIntegral_antiPairs_sq hnab_pos hρ (hemb_anti p hp),
      Finset.sum_const, nsmul_eq_mul, card_antiPairs_real hnA_pos]
  have hd_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (nA + nB) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (nA + nB) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdA_ge : (2 : ℝ) ≤ (2 : ℝ) ^ nA := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ nA := pow_le_pow_right₀ (by norm_num) hnA_pos
  rw [antiFlatness_pos_integral_split hρ]
  exact antiFlatness_clifford_eval hs1 hs2 hs3 hs4 hs5 hd_ge hdA_ge

/-- **Tirrito et al. Clifford anti-flatness identity** (Section 6, Eq. 45):
for any bipartition $n = n_A + n_B$ ($d = 2^{n_A + n_B}$, $d_A = 2^{n_A}$) and any pure state
$\rho$, the Haar average over the Clifford group $\mathcal{C}(2^n)$ of the reduced-state
anti-flatness equals $\frac{(d^2 - d_A^2)(d_A^2 - 1)}{(d^2 - 1)(d + 2) d_A^2}
M_{\mathrm{lin}}(\rho)$. -/
theorem haarIntegral_cliffordGroup_antiFlatness {nA nB : ℕ}
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    ∫ C : cliffordGroup (nA + nB),
        antiFlatness (splitBipartite (unitaryConj C.1 ρ))
        ∂TauCeti.haarProb (cliffordGroup (nA + nB)) =
      (((2 : ℝ) ^ (nA + nB)) ^ 2 - ((2 : ℝ) ^ nA) ^ 2) * (((2 : ℝ) ^ nA) ^ 2 - 1) /
        ((((2 : ℝ) ^ (nA + nB)) ^ 2 - 1) * ((2 : ℝ) ^ (nA + nB) + 2) *
          ((2 : ℝ) ^ nA) ^ 2) * linearStabilizerEntropy ρ := by
  classical
  by_cases hnA : nA = 0
  · subst hnA; rw [haarIntegral_cliffordGroup_antiFlatness_zeroLeft hρ]; simp
  · by_cases hnB : nB = 0
    · subst hnB; rw [haarIntegral_cliffordGroup_antiFlatness_zeroRight hρ]; simp
    · exact haarIntegral_cliffordGroup_antiFlatness_pos
        (Nat.one_le_iff_ne_zero.mpr hnA) (Nat.one_le_iff_ne_zero.mpr hnB) hρ

private def cnotPairOut : Fin 4 → Fin 4 → Fin 4 × Fin 4
  | 0, 0 => (0, 0) | 0, 1 => (0, 1) | 0, 2 => (3, 2) | 0, 3 => (3, 3)
  | 1, 0 => (1, 1) | 1, 1 => (1, 0) | 1, 2 => (2, 3) | 1, 3 => (2, 2)
  | 2, 0 => (2, 1) | 2, 1 => (2, 0) | 2, 2 => (1, 3) | 2, 3 => (1, 2)
  | 3, 0 => (3, 0) | 3, 1 => (3, 1) | 3, 2 => (0, 2) | 3, 3 => (0, 3)

private def cnotPairNeg : Fin 4 → Fin 4 → Bool
  | 1, 3 => true | 2, 2 => true | _, _ => false

private lemma singlePauli_cnot2 (a b : Fin 4) (u₀ u₁ v₀ v₁ : Fin 2) :
    singlePauli a u₀ v₀ * singlePauli b (u₁ + u₀) (v₁ + v₀) =
      (if cnotPairNeg a b then (-1 : ℂ) else 1) *
        singlePauli (cnotPairOut a b).1 u₀ v₀ *
        singlePauli (cnotPairOut a b).2 u₁ v₁ := by
  fin_cases a <;> fin_cases b <;> fin_cases u₀ <;> fin_cases u₁ <;>
    fin_cases v₀ <;> fin_cases v₁ <;>
    simp [cnotPairOut, cnotPairNeg]

private def cnotLayerInv (nA nB : ℕ) (x : QubitIdx (nA + nB)) : QubitIdx (nA + nB) :=
  (qubitSplitEquiv nA nB).symm
    ((qubitSplitEquiv nA nB x).1,
      fun j : Fin nB ↦
        if h : j.1 < nA then
          (qubitSplitEquiv nA nB x).2 j + (qubitSplitEquiv nA nB x).1 ⟨j.1, h⟩
        else (qubitSplitEquiv nA nB x).2 j)

private lemma cnotLayerInv_invol (nA nB : ℕ) (x : QubitIdx (nA + nB)) :
    cnotLayerInv nA nB (cnotLayerInv nA nB x) = x := by
  apply (qubitSplitEquiv nA nB).injective
  simp only [cnotLayerInv, Equiv.apply_symm_apply]
  ext1; · rfl
  · funext j; dsimp only; split_ifs with hj
    · have h2 : ∀ a b : Fin 2, (a + b) + b = a := by decide
      rw [h2]
    · rfl

private def cnotLayerUnitary (nA nB : ℕ) :
    Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ :=
  ⟨Matrix.of (fun x y ↦ if x = cnotLayerInv nA nB y then (1 : ℂ) else 0), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext x y; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    by_cases h : x = y
    · subst h; rw [Finset.sum_eq_single (cnotLayerInv nA nB x)
        (fun z _ hz ↦ by simp [show x ≠ cnotLayerInv nA nB z from
          fun hx ↦ hz (by rw [hx, cnotLayerInv_invol])]) (by simp)]
      simp [cnotLayerInv_invol nA nB x]
    · rw [Finset.sum_eq_zero fun z _ ↦ by
        by_cases h1 : x = cnotLayerInv nA nB z
        · have hz : z = cnotLayerInv nA nB x := by rw [h1, cnotLayerInv_invol nA nB z]
          have h2 : y ≠ cnotLayerInv nA nB z := fun hy ↦ h (h1.trans hy.symm)
          simp [h2]
        · simp [h1], ite_eq_right_iff.mpr fun heq ↦ absurd heq h]⟩

private lemma cnotLayerUnitary_mem_cliffordGroup {nA nB : ℕ} (hAB : nA ≤ nB) :
    cnotLayerUnitary nA nB ∈ cliffordGroup (nA + nB) := by
  classical
  refine cliffordGroup_of_conj_pauliString fun γ ↦ ?_
  let α := (pauliLabelSplitEquiv nA nB γ).1
  let β := (pauliLabelSplitEquiv nA nB γ).2
  let α' : PauliLabel nA := fun i ↦ (cnotPairOut (α i) (β ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)).1
  let β' : PauliLabel nB := fun j ↦
    if hj : j.1 < nA then (cnotPairOut (α ⟨j.1, hj⟩) (β j)).2 else β j
  let sgn : ℂ := ∏ i : Fin nA,
    if cnotPairNeg (α i) (β ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩) then (-1 : ℂ) else 1
  refine ⟨sgn, (pauliLabelSplitEquiv nA nB).symm (α', β'), ?_, ?_⟩
  · rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> norm_num
  · ext x y
    have hconj_entry (M : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
        unitaryConj (cnotLayerUnitary nA nB) M x y =
          M (cnotLayerInv nA nB x) (cnotLayerInv nA nB y) := by
      simp only [unitaryConj_def, cnotLayerUnitary, Matrix.mul_apply, Matrix.of_apply,
        Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (cnotLayerInv nA nB y)
        (fun b _ hb ↦ by
          have hb' : ¬(y = cnotLayerInv nA nB b) := fun hy ↦ hb (by rw [hy, cnotLayerInv_invol])
          simp [hb']) (by simp),
        Finset.sum_eq_single (cnotLayerInv nA nB x)
          (fun a _ ha ↦ by
            have ha' : ¬(x = cnotLayerInv nA nB a) :=
              fun hx ↦ ha (by rw [hx, cnotLayerInv_invol])
            simp [ha']) (by simp)]
      have hx : x = cnotLayerInv nA nB (cnotLayerInv nA nB x) := (cnotLayerInv_invol nA nB x).symm
      have hy : y = cnotLayerInv nA nB (cnotLayerInv nA nB y) := (cnotLayerInv_invol nA nB y).symm
      simp [← hx, ← hy]
    rw [hconj_entry, pauliString_eq_bipartiteTensor γ,
      pauliString_eq_bipartiteTensor ((pauliLabelSplitEquiv nA nB).symm (α', β'))]
    simp only [Matrix.smul_apply, smul_eq_mul, bipartiteTensor_apply,
      Equiv.apply_symm_apply, pauliString_apply]
    let xA := (qubitSplitEquiv nA nB x).1; let xB := (qubitSplitEquiv nA nB x).2
    let yA := (qubitSplitEquiv nA nB y).1; let yB := (qubitSplitEquiv nA nB y).2
    have hBx : (qubitSplitEquiv nA nB (cnotLayerInv nA nB x)).1 = xA ∧
        (qubitSplitEquiv nA nB (cnotLayerInv nA nB x)).2 =
          fun j : Fin nB ↦ if hj : j.1 < nA then xB j + xA ⟨j.1, hj⟩ else xB j := by
      simp [cnotLayerInv, xA, xB]
    have hBy : (qubitSplitEquiv nA nB (cnotLayerInv nA nB y)).1 = yA ∧
        (qubitSplitEquiv nA nB (cnotLayerInv nA nB y)).2 =
          fun j : Fin nB ↦ if hj : j.1 < nA then yB j + yA ⟨j.1, hj⟩ else yB j := by
      simp [cnotLayerInv, yA, yB]
    rw [hBx.1, hBx.2, hBy.1, hBy.2]
    let eB : Fin nB ≃ Fin nA ⊕ Fin (nB - nA) :=
      (finCongr (Nat.add_sub_cancel' hAB).symm).trans finSumFinEquiv.symm
    have heB_l (i : Fin nA) : (eB.symm (Sum.inl i)).1 = i.1 := by simp [eB]
    have heB_r (k : Fin (nB - nA)) : ¬ (eB.symm (Sum.inr k)).1 < nA := by simp [eB]
    have hprodB (g : Fin nB → ℂ) :
        ∏ j : Fin nB, g j =
          (∏ i : Fin nA, g ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩) *
            (∏ k : Fin (nB - nA), g (eB.symm (Sum.inr k))) := by
      rw [← Fintype.prod_equiv eB.symm _ g (fun _ ↦ rfl), Fintype.prod_sum_type]
      refine congrArg (· * ∏ k : Fin (nB - nA), g (eB.symm (Sum.inr k))) ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact congrArg g (Fin.ext (heB_l i))
    rw [hprodB (fun j ↦ singlePauli (β j) _ _), hprodB (fun j ↦ singlePauli (β' j) _ _)]
    have hL : (∏ i : Fin nA, singlePauli (α i) (xA i) (yA i)) *
        ((∏ i : Fin nA, singlePauli (β ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)
          (if hj : i.1 < nA then xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ + xA ⟨i.1, hj⟩ else
            xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)
          (if hj : i.1 < nA then yB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ + yA ⟨i.1, hj⟩ else
            yB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)) *
          (∏ k : Fin (nB - nA), singlePauli (β (eB.symm (Sum.inr k)))
            (if hj : (eB.symm (Sum.inr k)).1 < nA then
              xB (eB.symm (Sum.inr k)) + xA ⟨(eB.symm (Sum.inr k)).1, hj⟩
              else xB (eB.symm (Sum.inr k)))
            (if hj : (eB.symm (Sum.inr k)).1 < nA then
              yB (eB.symm (Sum.inr k)) + yA ⟨(eB.symm (Sum.inr k)).1, hj⟩
              else yB (eB.symm (Sum.inr k))))) =
        (∏ i : Fin nA, singlePauli (α i) (xA i) (yA i) *
          singlePauli (β ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)
            (xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ + xA i)
            (yB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ + yA i)) *
          (∏ k : Fin (nB - nA), singlePauli (β (eB.symm (Sum.inr k)))
            (xB (eB.symm (Sum.inr k))) (yB (eB.symm (Sum.inr k)))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [i.2]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_; simp [heB_r k]
    have hR : sgn * ((∏ i : Fin nA, singlePauli (α' i) (xA i) (yA i)) *
        ((∏ i : Fin nA, singlePauli (β' ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)
          (xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩) (yB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)) *
          (∏ k : Fin (nB - nA), singlePauli (β' (eB.symm (Sum.inr k)))
            (xB (eB.symm (Sum.inr k))) (yB (eB.symm (Sum.inr k)))))) =
        (∏ i : Fin nA, (if cnotPairNeg (α i) (β ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)
            then (-1 : ℂ) else 1) *
          singlePauli (α' i) (xA i) (yA i) *
          singlePauli (β' ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)
            (xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩) (yB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)) *
          (∏ k : Fin (nB - nA), singlePauli (β (eB.symm (Sum.inr k)))
            (xB (eB.symm (Sum.inr k))) (yB (eB.symm (Sum.inr k)))) := by
      rw [← mul_assoc, ← mul_assoc]; congr 1
      · dsimp [sgn]; simp_rw [← Finset.prod_mul_distrib]
      · refine Finset.prod_congr rfl fun k _ ↦ ?_; simp [β', heB_r k]
    change _ = sgn * _; rw [hL, hR]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa [α', β', i.2] using singlePauli_cnot2 (α i) (β ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)
      (xA i) (xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩) (yA i) (yB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩)

/-- **Clifford reachability to maximal entanglement** (Section 6, line 748):
for $n_A \le n_B$, there exists a Clifford unitary $C \in \mathcal{C}(2^{n_A + n_B})$ mapping
$|0\rangle^{\otimes (n_A + n_B)}$ to a maximally entangled state with
$E_{\mathrm{lin}}(C |0\rangle\langle 0| C^{\dagger}) = 1 - 2^{-n_A}$. -/
theorem cliffordGroup_reaches_maxEntanglement {nA nB : ℕ} (hAB : nA ≤ nB) :
    ∃ C ∈ cliffordGroup (nA + nB),
      linearEntanglementEntropy
        (splitBipartite (unitaryConj C (compBasisState 0))) = 1 - (2 : ℝ)⁻¹ ^ nA := by
  let P : Fin (nA + nB) → Bool := fun m ↦ decide (m.1 < nA)
  let C := cnotLayerUnitary nA nB * hadamardOn P
  refine ⟨C, (cliffordGroup _).mul_mem (cnotLayerUnitary_mem_cliffordGroup hAB)
    (hadamardOn_mem_cliffordGroup P), ?_⟩
  have hC0 (x : QubitIdx (nA + nB)) :
      C.1 x 0 = (hadamardOn P).1 (cnotLayerInv nA nB x) 0 := by
    change ((cnotLayerUnitary nA nB).1 * (hadamardOn P).1) x 0 = _
    simp only [cnotLayerUnitary, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (cnotLayerInv nA nB x)
      (fun y _ hy ↦ by simp [show x ≠ cnotLayerInv nA nB y from
        fun h ↦ hy (by rw [h, cnotLayerInv_invol])]) (by simp)]
    simp [cnotLayerInv_invol]
  have hC0_eval (xA : QubitIdx nA) (xB : QubitIdx nB) :
      C.1 ((qubitSplitEquiv nA nB).symm (xA, xB)) 0 =
        if (∀ i : Fin nA, xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ = xA i) ∧
            (∀ j : Fin nB, nA ≤ j.1 → xB j = 0) then
          ((Real.sqrt 2 : ℂ))⁻¹ ^ nA else 0 := by
    rw [hC0, hadamardOn_apply_zero]
    let z := cnotLayerInv nA nB ((qubitSplitEquiv nA nB).symm (xA, xB))
    have hz : qubitSplitEquiv nA nB z = (xA, fun j : Fin nB ↦
        if hj : j.1 < nA then xB j + xA ⟨j.1, hj⟩ else xB j) := by
      simp [z, cnotLayerInv]
    let eS : Fin (nA + nB) ≃ Fin nA ⊕ Fin nB := finSumFinEquiv.symm
    have hprod := (Fintype.prod_equiv eS.symm _ (fun m : Fin (nA + nB) ↦
      if P m then ((Real.sqrt 2 : ℂ))⁻¹ else if z m = 0 then 1 else 0) (fun _ ↦ rfl)).symm
    rw [hprod, Fintype.prod_sum_type]
    have hP1 (i : Fin nA) : P (eS.symm (Sum.inl i)) = true := by simp [eS, P]
    have hP2 (j : Fin nB) : P (eS.symm (Sum.inr j)) = false := by simp [eS, P]
    have hz2 (j : Fin nB) : z (eS.symm (Sum.inr j)) =
        if hj : j.1 < nA then xB j + xA ⟨j.1, hj⟩ else xB j := by
      have := congrFun (congrArg Prod.snd hz) j
      simpa [qubitSplitEquiv_def, eS] using this
    simp only [hP1, hP2, hz2, ↓reduceIte, Bool.false_eq_true]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hadd2 : ∀ a b : Fin 2, a + b = 0 ↔ a = b := by decide
    by_cases hcond : (∀ i : Fin nA, xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ = xA i) ∧
        (∀ j : Fin nB, nA ≤ j.1 → xB j = 0)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have h1 : ∀ j : Fin nB, (if hj : j.1 < nA then xB j + xA ⟨j.1, hj⟩ else xB j) = 0 := by
        intro j; split_ifs with hj
        · exact (hadd2 _ _).mpr (by convert hcond.1 ⟨j.1, hj⟩)
        · exact hcond.2 j (by omega)
      simp [h1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin nB,
          (if hj : j₀.1 < nA then xB j₀ + xA ⟨j₀.1, hj⟩ else xB j₀) ≠ 0 := by
        by_contra! hall; apply hcond; constructor
        · intro i; have := hall ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩
          simp only [i.2, ↓reduceDIte] at this; exact (hadd2 _ _).mp this
        · intro j hj; have := hall j; simp only [show ¬j.1 < nA by omega, ↓reduceDIte] at this
          exact this
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
  have hσ : (splitBipartite (unitaryConj C (compBasisState 0))).partialTraceRight =
      ((2 : ℝ)⁻¹ ^ nA) • (1 : Matrix (QubitIdx nA) (QubitIdx nA) ℂ) := by
    ext xA yA
    simp only [Matrix.partialTraceRight_apply, splitBipartite_apply,
      unitaryConj_compBasisState_entry, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul,
      hC0_eval]
    let target : QubitIdx nB := fun j ↦ if hj : j.1 < nA then xA ⟨j.1, hj⟩ else 0
    have hterm_nz {xB : QubitIdx nB}
        (h : (∀ i : Fin nA, xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ = xA i) ∧
          (∀ j : Fin nB, nA ≤ j.1 → xB j = 0)) : xB = target := funext fun j ↦ by
      by_cases hj : j.1 < nA
      · simp only [target, hj, ↓reduceDIte]; convert h.1 ⟨j.1, hj⟩
      · simp only [target, hj, ↓reduceDIte]; exact h.2 j (by omega)
    by_cases hxy : xA = yA
    · subst hxy; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      rw [Finset.sum_eq_single target
        (fun xB _ hxB ↦ by
          by_cases hc : (∀ i : Fin nA, xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ = xA i) ∧
              (∀ j : Fin nB, nA ≤ j.1 → xB j = 0)
          · exact absurd (hterm_nz hc) hxB
          · simp [hc]) (by simp)]
      have ht : (∀ i : Fin nA, target ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ = xA i) ∧
          (∀ j : Fin nB, nA ≤ j.1 → target j = 0) :=
        ⟨fun i ↦ by simp [target, i.2], fun j hj ↦ by simp [target, show ¬j.1 < nA by omega]⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      have inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
      simp only [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_pow,
        inv_sqrt_two_sq, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy, mul_zero]
      refine Finset.sum_eq_zero fun xB _ ↦ ?_
      by_cases hc : (∀ i : Fin nA, xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ = xA i) ∧
          (∀ j : Fin nB, nA ≤ j.1 → xB j = 0)
      · have hnot : ¬((∀ i : Fin nA, xB ⟨i.1, Nat.lt_of_lt_of_le i.2 hAB⟩ = yA i) ∧
            (∀ j : Fin nB, nA ≤ j.1 → xB j = 0)) := fun hc' ↦
          hxy (funext fun i ↦ (hc.1 i).symm.trans (hc'.1 i))
        simp [hnot]
      · simp [hc]
  rw [linearEntanglementEntropy_def, hσ]
  have hlin := Matrix.linearEntropy_inv_card_smul_one (𝕜 := ℂ) (m := QubitIdx nA)
  simp only [Matrix.linearEntropy_def, card_qubitIdx, Nat.cast_pow, Nat.cast_ofNat] at hlin
  rwa [inv_pow]

end Papers.arxiv_2501_19261

