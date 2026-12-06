module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.PhasePolynomials
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dominant Resonance Projections and Regularity-Adaptive Word Splittings

This module formalizes the dominant and lower resonance projections $\mathcal{P}_{\mathrm{dom}}$
and $\mathrm{id} - \mathcal{P}_{\mathrm{dom}}$, multinomial pure-power decompositions,
non-adaptive and regularity-adaptive word splittings $\mathscr{F}_{\mathrm{dom}}$,
$\mathscr{F}_{\mathrm{low}}$, $\mathscr{F}_{\mathrm{dom}}^{n,r}$, and
$\mathscr{F}_{\mathrm{low}}^{n,r}$, and the cubic nonlinear Schrödinger corolla splitting
examples.

## Main declarations

- `projDom`, `projLow`, `projDom_of_purePow_add_lower`, `projDom_eq_zero_of_all_monom_total_gt`:
  dominant resonance projection $\mathcal{P}_{\mathrm{dom}}$, lower remainder
  $\mathrm{id} - \mathcal{P}_{\mathrm{dom}}$, characterization on pure powers plus lower-degree
  terms, and vanishing on homogeneous mixed-variable remainders.
- `freqDeg_symFreqPow_sum_sub_purePow_lt`, `symFreqPow_sum_eq_purePow_add_lower`,
  `nls_phase_identity`: multinomial pure-power decomposition and the cubic NLS phase identity.
- `wordPrefix`, `weightEntry`, `wordDom`, `wordLow`, `adaptSplitCond`, `adaptWordDom`,
  `adaptWordLow`: non-adaptive and regularity-adaptive word splittings.
- `nlsCorollaPhase`, `freqDeg_nlsCorollaPhase`, `adaptWordDom_nlsCorollaPhase_two`,
  `adaptWordLow_nlsCorollaPhase_two`, `adaptWordDom_nlsCorollaPhase_six`,
  `adaptWordLow_nlsCorollaPhase_six`: cubic NLS corolla splitting examples.

## Source correspondence

- Cubic NLS phase splitting (`arXiv:2511.07838`, Section 4): `nls_phase_identity`.
- Dominant projection `\label{proj_dom}` (`arXiv:2511.07838`, Section 5):
  `projDom`, `projLow`, `projDom_of_purePow_add_lower`.
- Word splitting `\label{def_dom}` (`arXiv:2511.07838`, Section 5): `wordDom`, `wordLow`.
- Regularity-adaptive splitting `\label{adaptative_splitting}`, `\eqref{cond_split}`
  (`arXiv:2511.07838`, Section 5): `adaptSplitCond`, `adaptWordDom`, `adaptWordLow`.
- Cubic NLS adaptive splitting example `\label{ex_f}` (`arXiv:2511.07838`, Section 5):
  `nlsCorollaPhase`, `freqDeg_nlsCorollaPhase`, `adaptWordDom_nlsCorollaPhase_two`,
  `adaptWordLow_nlsCorollaPhase_two`, `adaptWordDom_nlsCorollaPhase_six`,
  `adaptWordLow_nlsCorollaPhase_six`.
- Pure-power multinomial decomposition in `\label{proof_dis}` (`arXiv:2511.07838`, Section 5):
  `symFreqPow_sum_eq_purePow_add_lower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-- Dominant resonance projection $\mathcal{P}_{\mathrm{dom}}(P)$: if `1 ≤ freqDeg P` and
`topFreqSlice P` equals $a \sum_{i \in S} k_i^{\deg(P)}$ for some integer $a \in \mathbb{Z}$
and finite subset $S \subseteq \iota$, returns $a (\sum_{i \in S} k_i)^{\deg(P)}$; otherwise
returns `0`. -/
noncomputable def projDom {ι : Type*} {d : ℕ} (P : FreqPoly ι d) : FreqPoly ι d := by
  classical
  exact
    if h : 1 ≤ freqDeg P ∧
        ∃ (a : ℤ) (S : Finset ι),
          topFreqSlice P =
            MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d (freqDeg P) (symVar i) then
      let a := h.2.choose
      let S := h.2.choose_spec.choose
      MvPolynomial.C (a : ℝ) * symFreqPow d (freqDeg P) (∑ i ∈ S, symVar i)
    else 0

/-- Lower-order resonance complement $(\mathrm{id} - \mathcal{P}_{\mathrm{dom}})(P) =
P - \mathcal{P}_{\mathrm{dom}}(P)$. -/
noncomputable def projLow {ι : Type*} {d : ℕ} (P : FreqPoly ι d) : FreqPoly ι d :=
  P - projDom P

theorem projLow_def {ι : Type*} {d : ℕ} (P : FreqPoly ι d) : projLow P = P - projDom P := by rfl

@[simp, grind =]
theorem projDom_add_projLow {ι : Type*} {d : ℕ} (P : FreqPoly ι d) :
    projDom P + projLow P = P := add_sub_cancel _ _

/-- If `freqDeg P = 0`, the dominant projection vanishes. -/
theorem projDom_eq_zero_of_freqDeg_eq_zero {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    (h : freqDeg P = 0) : projDom P = 0 := by
  classical unfold projDom; rw [dite_eq_right]; omega

/-- If `topFreqSlice P` is not an integer multiple of a sum of pure powers `∑ i ∈ S, k_i^p`,
then `projDom P = 0`. -/
theorem projDom_eq_zero_of_not_purePow {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    (h : ¬ ∃ (a : ℤ) (S : Finset ι),
      topFreqSlice P =
        MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d (freqDeg P) (symVar i)) :
    projDom P = 0 := by
  classical unfold projDom; rw [dite_eq_right]; intro h'; exact absurd h'.2 h

@[simp]
theorem projDom_zero {ι : Type*} {d : ℕ} : projDom (0 : FreqPoly ι d) = 0 :=
  projDom_eq_zero_of_freqDeg_eq_zero freqDeg_zero

@[simp]
theorem projLow_zero {ι : Type*} {d : ℕ} : projLow (0 : FreqPoly ι d) = 0 := by simp [projLow_def]

@[simp]
theorem projDom_C {ι : Type*} {d : ℕ} (a : ℝ) :
    projDom (MvPolynomial.C a : FreqPoly ι d) = 0 :=
  projDom_eq_zero_of_freqDeg_eq_zero (freqDeg_C a)

/-- The dominant projection never increases `freqDeg`. -/
theorem freqDeg_projDom_le {ι : Type*} {d : ℕ} (P : FreqPoly ι d) :
    freqDeg (projDom P) ≤ freqDeg P := by
  classical
  unfold projDom; split_ifs
  · exact (freqDeg_C_mul_le _ _).trans (freqDeg_symFreqPow_le d (freqDeg P) _)
  · simp

private lemma coeff_single_purePow_sum_of_mem {ι : Type*} {d p : ℕ} (hp : 1 ≤ p)
    (a : ℤ) {S : Finset ι} {j : ι} (hj : j ∈ S) (r₀ : Fin d) :
    (MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d p (symVar i)).coeff
        (Finsupp.single (j, r₀) p) = (a : ℝ) := by
  classical
  have hp0 : p ≠ 0 := by omega
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_symFreqPow_symVar_single hp0 j j r₀]
  · intro i _ hij; simp [coeff_symFreqPow_symVar_single hp0 i j r₀, hij]
  · exact fun hj' ↦ absurd hj hj'

private lemma coeff_single_purePow_sum_of_notMem {ι : Type*} {d p : ℕ} (hp : 1 ≤ p)
    (a : ℤ) {S : Finset ι} {j : ι} (hj : j ∉ S) (r₀ : Fin d) :
    (MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d p (symVar i)).coeff
        (Finsupp.single (j, r₀) p) = 0 := by
  classical
  have hp0 : p ≠ 0 := by omega
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, Finset.sum_eq_zero, mul_zero]
  intro i hi
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  simp [coeff_symFreqPow_symVar_single hp0 i j r₀, hij]

private lemma purePow_sum_unique {ι : Type*} {d p : ℕ} (hp : 1 ≤ p) (hd : 0 < d)
    {a₁ a₂ : ℤ} {S₁ S₂ : Finset ι}
    (hne : MvPolynomial.C (a₁ : ℝ) * ∑ i ∈ S₁, symFreqPow d p (symVar i) ≠ 0)
    (heq :
      MvPolynomial.C (a₁ : ℝ) * ∑ i ∈ S₁, symFreqPow d p (symVar i) =
        MvPolynomial.C (a₂ : ℝ) * ∑ i ∈ S₂, symFreqPow d p (symVar i)) :
    a₁ = a₂ ∧ S₁ = S₂ := by
  have ha₁ : (a₁ : ℝ) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have ha₂ : (a₂ : ℝ) ≠ 0 := fun h0 ↦ by rw [heq] at hne; exact hne (by simp [h0])
  have hS₁ : S₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hne (by simp [hempty])
  let r₀ : Fin d := ⟨0, hd⟩
  have hS : S₁ = S₂ := by
    ext j
    have hc := congrArg (fun Q : FreqPoly ι d ↦ Q.coeff (Finsupp.single (j, r₀) p)) heq
    constructor <;> intro hj
    · by_contra hj₂
      rw [coeff_single_purePow_sum_of_mem hp a₁ hj r₀,
        coeff_single_purePow_sum_of_notMem hp a₂ hj₂ r₀] at hc
      exact ha₁ hc
    · by_contra hj₁
      rw [coeff_single_purePow_sum_of_notMem hp a₁ hj₁ r₀,
        coeff_single_purePow_sum_of_mem hp a₂ hj r₀] at hc
      exact ha₂ hc.symm
  obtain ⟨j₀, hj₀⟩ := hS₁
  have hc₀ := congrArg (fun Q : FreqPoly ι d ↦ Q.coeff (Finsupp.single (j₀, r₀) p)) heq
  rw [coeff_single_purePow_sum_of_mem hp a₁ hj₀ r₀,
    coeff_single_purePow_sum_of_mem hp a₂ (hS ▸ hj₀) r₀] at hc₀
  exact ⟨Int.cast_injective hc₀, hS⟩

/-- Explicit evaluation of `projDom P` whenever `1 ≤ freqDeg P` and `topFreqSlice P` is a
non-degenerate integer multiple of a sum of pure powers. -/
theorem projDom_eq_of_topFreqSlice {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    (hdeg : 1 ≤ freqDeg P) (a : ℤ) (S : Finset ι)
    (htop :
      topFreqSlice P =
        MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d (freqDeg P) (symVar i)) :
    projDom P = MvPolynomial.C (a : ℝ) * symFreqPow d (freqDeg P) (∑ i ∈ S, symVar i) := by
  classical
  have hd : 0 < d := by
    by_contra hd0
    obtain rfl : d = 0 := by omega
    have h0 : freqDeg P = 0 := by
      rw [← Nat.le_zero, freqDeg_le_iff]
      intro μ _; rw [monomFreqDeg_le_iff]; intro i; simp [monomDegAt_def]
    omega
  have hex : ∃ (a' : ℤ) (S' : Finset ι),
      topFreqSlice P =
        MvPolynomial.C (a' : ℝ) * ∑ i ∈ S', symFreqPow d (freqDeg P) (symVar i) :=
    ⟨a, S, htop⟩
  unfold projDom
  rw [dite_eq_left ⟨hdeg, hex⟩]
  have hspec := hex.choose_spec.choose_spec
  have hne : MvPolynomial.C (hex.choose : ℝ) *
      ∑ i ∈ hex.choose_spec.choose, symFreqPow d (freqDeg P) (symVar i) ≠ 0 :=
    hspec ▸ topFreqSlice_ne_zero_of_one_le_freqDeg hdeg
  obtain ⟨rfl, rfl⟩ := purePow_sum_unique hdeg hd hne (hspec.symm.trans htop)
  rfl

/-- Renaming frequency indices by an equivalence `e : ι₁ ≃ ι₂` preserves `monomFreqDeg`. -/
private lemma monomFreqDeg_mapDomain_equiv {ι₁ ι₂ : Type*} {d : ℕ} (e : ι₁ ≃ ι₂)
    (μ : (ι₁ × Fin d) →₀ ℕ) :
    monomFreqDeg (Finsupp.mapDomain (Equiv.prodCongr e (Equiv.refl (Fin d))) μ) =
      monomFreqDeg μ := by
  let e' : ι₁ × Fin d ≃ ι₂ × Fin d := Equiv.prodCongr e (Equiv.refl (Fin d))
  have hdegAt : ∀ j : ι₂,
      monomDegAt (Finsupp.mapDomain e' μ) j = monomDegAt μ (e.symm j) := fun j ↦ by
    simp only [monomDegAt_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (j, r) = e' (e.symm j, r) by simp [e'],
      Finsupp.mapDomain_apply_of_injective e'.injective]
  refine le_antisymm ?_ ?_
  · rw [monomFreqDeg_le_iff]; intro j; rw [hdegAt j]; exact le_monomFreqDeg μ (e.symm j)
  · rw [monomFreqDeg_le_iff]; intro i
    have h1 := le_monomFreqDeg (Finsupp.mapDomain e' μ) (e i)
    rwa [hdegAt (e i), Equiv.symm_apply_apply] at h1

/-- Renaming frequency indices by an equivalence `e : ι₁ ≃ ι₂` preserves `freqDeg`. -/
theorem freqDeg_rename_equiv {ι₁ ι₂ : Type*} {d : ℕ} (e : ι₁ ≃ ι₂) (P : FreqPoly ι₁ d) :
    freqDeg (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) P) = freqDeg P := by
  classical
  let e' : ι₁ × Fin d ≃ ι₂ × Fin d := Equiv.prodCongr e (Equiv.refl (Fin d))
  have hinv : ∀ ν : (ι₂ × Fin d) →₀ ℕ,
      Finsupp.mapDomain e' (Finsupp.mapDomain e'.symm ν) = ν := fun ν ↦ by
    ext x
    conv_lhs => rw [show x = e' (e'.symm x) by simp]
    rw [Finsupp.mapDomain_apply_of_injective e'.injective,
      Finsupp.mapDomain_apply_of_injective e'.symm.injective]
  refine le_antisymm ?_ ?_
  · rw [freqDeg_le_iff]; intro ν hν
    rw [← hinv ν, monomFreqDeg_mapDomain_equiv e]
    refine le_freqDeg_of_mem_support (MvPolynomial.mem_support_iff.mpr ?_)
    rw [MvPolynomial.mem_support_iff, ← hinv ν, MvPolynomial.coeff_rename_mapDomain _ e'.injective]
      at hν
    exact hν
  · rw [freqDeg_le_iff]; intro μ hμ
    rw [← monomFreqDeg_mapDomain_equiv e μ]
    refine le_freqDeg_of_mem_support (MvPolynomial.mem_support_iff.mpr ?_)
    rw [MvPolynomial.coeff_rename_mapDomain _ e'.injective]
    exact MvPolynomial.mem_support_iff.mp hμ

/-- Renaming frequency indices by an equivalence `e : ι₁ ≃ ι₂` commutes with `topFreqSlice`. -/
theorem topFreqSlice_rename_equiv {ι₁ ι₂ : Type*} {d : ℕ} (e : ι₁ ≃ ι₂) (P : FreqPoly ι₁ d) :
    topFreqSlice (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) P) =
      MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) (topFreqSlice P) := by
  classical
  let e' : ι₁ × Fin d ≃ ι₂ × Fin d := Equiv.prodCongr e (Equiv.refl (Fin d))
  ext ν
  have hinv : Finsupp.mapDomain e' (Finsupp.mapDomain e'.symm ν) = ν := by
    ext x
    conv_lhs => rw [show x = e' (e'.symm x) by simp]
    rw [Finsupp.mapDomain_apply_of_injective e'.injective,
      Finsupp.mapDomain_apply_of_injective e'.symm.injective]
  have hmon : monomFreqDeg ν = monomFreqDeg (Finsupp.mapDomain e'.symm ν) := by
    conv_lhs => rw [← hinv]
    exact monomFreqDeg_mapDomain_equiv e _
  rw [coeff_topFreqSlice, freqDeg_rename_equiv, ← hinv,
    MvPolynomial.coeff_rename_mapDomain _ e'.injective,
    MvPolynomial.coeff_rename_mapDomain _ e'.injective, coeff_topFreqSlice, hinv, hmon]

/-- Renaming frequency indices by an equivalence `e : ι₁ ≃ ι₂` commutes with `symFreqPow`. -/
theorem rename_equiv_symFreqPow {ι₁ ι₂ : Type*} {d σ : ℕ} (e : ι₁ ≃ ι₂) (ℓ : SymFreq ι₁) :
    MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) (symFreqPow d σ ℓ) =
      symFreqPow d σ (Finsupp.mapDomain e ℓ) := by
  classical
  simp only [symFreqPow_def, map_sum, map_pow, symFreqCoord_def]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (· ^ σ) ?_
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul, map_add]),
    Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [MvPolynomial.rename_X]

/-- Renaming frequency indices by an equivalence `e : ι₁ ≃ ι₂` commutes with `projDom`. -/
theorem projDom_rename_equiv {ι₁ ι₂ : Type*} {d : ℕ} (e : ι₁ ≃ ι₂) (P : FreqPoly ι₁ d) :
    projDom (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) P) =
      MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) (projDom P) := by
  classical
  let φ : FreqPoly ι₁ d →ₐ[ℝ] FreqPoly ι₂ d :=
    MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d)))
  let φInv : FreqPoly ι₂ d →ₐ[ℝ] FreqPoly ι₁ d :=
    MvPolynomial.rename (Equiv.prodCongr e.symm (Equiv.refl (Fin d)))
  have hφInv : ∀ Q, φInv (φ Q) = Q := fun Q ↦ by
    simp only [φ, φInv, MvPolynomial.rename_rename]
    have hcomp :
        (⇑(e.symm.prodCongr (Equiv.refl (Fin d))) ∘ ⇑(e.prodCongr (Equiv.refl (Fin d)))) = id := by
      ext ⟨i, r⟩ <;> simp
    rw [hcomp, MvPolynomial.rename_id]; rfl
  have hφ_symVar : ∀ (p : ℕ) (S : Finset ι₁),
      φ (∑ i ∈ S, symFreqPow d p (symVar i)) =
        ∑ j ∈ S.map e.toEmbedding, symFreqPow d p (symVar j) := fun p S ↦ by
    rw [map_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [φ, symVar_def, Finsupp.mapDomain_single] using
      rename_equiv_symFreqPow (d := d) (σ := p) e (symVar i)
  have hφ_sumVar : ∀ (p : ℕ) (S : Finset ι₁),
      φ (symFreqPow d p (∑ i ∈ S, symVar i)) =
        symFreqPow d p (∑ j ∈ S.map e.toEmbedding, symVar j) := fun p S ↦ by
    rw [rename_equiv_symFreqPow (d := d) (σ := p) e,
      show Finsupp.mapDomain e (∑ i ∈ S, symVar i) = ∑ i ∈ S, Finsupp.mapDomain e (symVar i) from
        map_sum (Finsupp.mapDomain.addMonoidHom e) _ S,
      Finset.sum_map]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [symVar_def, Finsupp.mapDomain_single]
  have hiff :
      (1 ≤ freqDeg (φ P) ∧
        ∃ (a : ℤ) (S : Finset ι₂),
          topFreqSlice (φ P) =
            MvPolynomial.C (a : ℝ) * ∑ j ∈ S, symFreqPow d (freqDeg (φ P)) (symVar j)) ↔
      (1 ≤ freqDeg P ∧
        ∃ (a : ℤ) (S : Finset ι₁),
          topFreqSlice P =
            MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d (freqDeg P) (symVar i)) := by
    rw [freqDeg_rename_equiv, topFreqSlice_rename_equiv]
    constructor
    · rintro ⟨h1, a, S, hS⟩
      refine ⟨h1, a, S.map e.symm.toEmbedding, ?_⟩
      have h' := congrArg φInv hS
      rw [hφInv, map_mul, MvPolynomial.rename_C, map_sum] at h'
      rw [h', Finset.sum_map]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [φInv, symVar_def, Finsupp.mapDomain_single] using
        rename_equiv_symFreqPow (d := d) (σ := freqDeg P) e.symm (symVar j)
    · rintro ⟨h1, a, S, hS⟩
      refine ⟨h1, a, S.map e.toEmbedding, ?_⟩
      rw [hS, map_mul, MvPolynomial.rename_C, hφ_symVar]
  by_cases h : 1 ≤ freqDeg P ∧
      ∃ (a : ℤ) (S : Finset ι₁),
        topFreqSlice P = MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d (freqDeg P) (symVar i)
  · have h2 : 1 ≤ freqDeg (φ P) ∧
        ∃ (a : ℤ) (S : Finset ι₂),
          topFreqSlice (φ P) =
            MvPolynomial.C (a : ℝ) * ∑ j ∈ S, symFreqPow d (freqDeg (φ P)) (symVar j) :=
      hiff.mpr h
    obtain ⟨h1, a₁, S₁, htop₁⟩ := h
    have htop₂ : topFreqSlice (φ P) =
        MvPolynomial.C (a₁ : ℝ) *
          ∑ j ∈ S₁.map e.toEmbedding, symFreqPow d (freqDeg (φ P)) (symVar j) := by
      rw [topFreqSlice_rename_equiv, freqDeg_rename_equiv, htop₁, map_mul, MvPolynomial.rename_C,
        hφ_symVar]
    rw [projDom_eq_of_topFreqSlice h2.1 a₁ (S₁.map e.toEmbedding) htop₂,
      projDom_eq_of_topFreqSlice h1 a₁ S₁ htop₁,
      freqDeg_rename_equiv, map_mul, MvPolynomial.rename_C, hφ_sumVar]
  · have h2 : ¬ (1 ≤ freqDeg (φ P) ∧
        ∃ (a : ℤ) (S : Finset ι₂),
          topFreqSlice (φ P) =
            MvPolynomial.C (a : ℝ) * ∑ j ∈ S, symFreqPow d (freqDeg (φ P)) (symVar j)) :=
      fun hc ↦ h (hiff.mp hc)
    change projDom (φ P) = φ (projDom P)
    unfold projDom
    rw [dite_eq_right h2, dite_eq_right h, map_zero]

/-- Renaming frequency indices by an equivalence `e : ι₁ ≃ ι₂` commutes with `projLow`. -/
theorem projLow_rename_equiv {ι₁ ι₂ : Type*} {d : ℕ} (e : ι₁ ≃ ι₂) (P : FreqPoly ι₁ d) :
    projLow (MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) P) =
      MvPolynomial.rename (Equiv.prodCongr e (Equiv.refl (Fin d))) (projLow P) := by
  rw [projLow_def, projLow_def, map_sub, projDom_rename_equiv]

/-- Characterization of `projDom` on a nonzero integer multiple of a nonempty sum of pure
`p`-th powers plus any remainder `R` of strictly smaller individual-frequency degree. -/
theorem projDom_of_purePow_add_lower {ι : Type*} {d p : ℕ} (hp : 1 ≤ p) (hd : 0 < d)
    {a : ℤ} (ha : a ≠ 0) {S : Finset ι} (hS : S.Nonempty)
    {R : FreqPoly ι d} (hR : freqDeg R < p) :
    projDom (MvPolynomial.C (a : ℝ) * (∑ i ∈ S, symFreqPow d p (symVar i)) + R) =
      MvPolynomial.C (a : ℝ) * symFreqPow d p (∑ i ∈ S, symVar i) := by
  classical
  set Q : FreqPoly ι d := MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d p (symVar i)
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hQhom : ∀ μ ∈ Q.support, monomFreqDeg μ = p := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at hμ
    have hex : ∃ i ∈ S, (symFreqPow d p (symVar i)).coeff μ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hμ (mul_eq_zero_of_right _ (Finset.sum_eq_zero hall))
    obtain ⟨i, _, hi⟩ := hex
    rw [symFreqPow_symVar, MvPolynomial.coeff_sum] at hi
    have hexr : ∃ r : Fin d, ((MvPolynomial.X (i, r) : FreqPoly ι d) ^ p).coeff μ ≠ 0 := by
      by_contra hallr; push Not at hallr
      exact hi (Finset.sum_eq_zero fun r _ ↦ hallr r)
    obtain ⟨r, hr⟩ := hexr
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hr
    split_ifs at hr with hμeq
    · subst hμeq; simp
    · exact absurd rfl hr
  obtain ⟨j₀, hj₀⟩ := hS
  let r₀ : Fin d := ⟨0, hd⟩
  have hQmem : Finsupp.single (j₀, r₀) p ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff, coeff_single_purePow_sum_of_mem hp a hj₀ r₀]
    exact haR
  have hQdeg : freqDeg Q = p :=
    le_antisymm (freqDeg_le_iff.mpr fun μ hμ ↦ (hQhom μ hμ).le)
      (by simpa using le_freqDeg_of_mem_support hQmem)
  have hQtop : topFreqSlice Q = Q := by
    ext ν
    rw [coeff_topFreqSlice, hQdeg]
    by_cases hν : ν ∈ Q.support
    · rw [ite_eq_left (hQhom ν hν)]
    · simp [MvPolynomial.notMem_support_iff.mp hν]
  have hPRdeg : freqDeg (Q + R) = p := by
    rw [← hQdeg]; exact freqDeg_add_eq_left_of_lt (hQdeg.symm ▸ hR)
  have hPRtop :
      topFreqSlice (Q + R) =
        MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow d (freqDeg (Q + R)) (symVar i) := by
    rw [topFreqSlice_add_of_freqDeg_lt (hQdeg.symm ▸ hR), hQtop, hPRdeg]
  have hres := projDom_eq_of_topFreqSlice (hPRdeg.symm ▸ hp) a S hPRtop
  rwa [hPRdeg] at hres

/-- Uniform pure-power projection formula covering degenerate cases (`a = 0`, `S = ∅`, or
`d = 0`) whenever `projDom R = 0`. -/
theorem projDom_of_purePow_add_lower_of_projDom_eq_zero {ι : Type*} {d p : ℕ} (hp : 1 ≤ p)
    (a : ℤ) (S : Finset ι) {R : FreqPoly ι d} (hR : freqDeg R < p) (hR0 : projDom R = 0) :
    projDom (MvPolynomial.C (a : ℝ) * (∑ i ∈ S, symFreqPow d p (symVar i)) + R) =
      MvPolynomial.C (a : ℝ) * symFreqPow d p (∑ i ∈ S, symVar i) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using hR0
  · rcases eq_or_ne a 0 with rfl | ha
    · simpa using hR0
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · have hp0 : p ≠ 0 := by omega
        simpa [symFreqPow_zero_of_ne_zero hp0] using hR0
      · exact projDom_of_purePow_add_lower hp (Nat.pos_of_ne_zero hd) ha hS hR

/-- If every monomial in `P.support` has total degree strictly exceeding its individual-frequency
degree (i.e., `P` contains no single-variable pure-coordinate powers), then `projDom P = 0`. -/
theorem projDom_eq_zero_of_all_monom_total_gt {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    (h : ∀ μ ∈ P.support, monomFreqDeg μ < μ.sum fun _ e ↦ e) : projDom P = 0 := by
  classical
  unfold projDom
  rw [dite_eq_right]
  rintro ⟨hdeg, a, S, htop⟩
  have hne : (topFreqSlice P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact topFreqSlice_ne_zero_of_one_le_freqDeg hdeg (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨μ, hμ⟩ := hne
  have hμP : μ ∈ P.support ∧ monomFreqDeg μ = freqDeg P := by
    rw [MvPolynomial.mem_support_iff, coeff_topFreqSlice] at hμ
    split_ifs at hμ with hmd
    · exact ⟨MvPolynomial.mem_support_iff.mpr hμ, hmd⟩
    · exact absurd rfl hμ
  have hgt : freqDeg P < μ.sum fun _ e ↦ e := hμP.2 ▸ h μ hμP.1
  rw [htop, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum] at hμ
  have hex : ∃ i ∈ S, (symFreqPow d (freqDeg P) (symVar i)).coeff μ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hμ (mul_eq_zero_of_right _ (Finset.sum_eq_zero hall))
  obtain ⟨i, _, hi⟩ := hex
  rw [symFreqPow_symVar, MvPolynomial.coeff_sum] at hi
  have hexr : ∃ r : Fin d, ((MvPolynomial.X (i, r) : FreqPoly ι d) ^ freqDeg P).coeff μ ≠ 0 := by
    by_contra hallr; push Not at hallr
    exact hi (Finset.sum_eq_zero fun r _ ↦ hallr r)
  obtain ⟨r, hr⟩ := hexr
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hr
  split_ifs at hr with hμeq
  · subst hμeq; simp at hgt
  · exact absurd rfl hr

private def SupportedOnVars {ι : Type*} {d : ℕ} (T : Set ι) (P : FreqPoly ι d) : Prop :=
  ∀ μ ∈ P.support, ∀ j ∉ T, monomDegAt μ j = 0

private lemma supportedOnVars_C {ι : Type*} {d : ℕ} (T : Set ι) (a : ℝ) :
    SupportedOnVars T (MvPolynomial.C a : FreqPoly ι d) := by
  classical
  intro μ hμ _ _
  rw [MvPolynomial.C_apply] at hμ
  obtain rfl : μ = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  simp

private lemma supportedOnVars_add {ι : Type*} {d : ℕ} {T : Set ι} {P Q : FreqPoly ι d}
    (hP : SupportedOnVars T P) (hQ : SupportedOnVars T Q) :
    SupportedOnVars T (P + Q) := by
  classical
  intro μ hμ j hj
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hm | hm
  · exact hP μ hm j hj
  · exact hQ μ hm j hj

private lemma supportedOnVars_mul {ι : Type*} {d : ℕ} {T : Set ι} {P Q : FreqPoly ι d}
    (hP : SupportedOnVars T P) (hQ : SupportedOnVars T Q) :
    SupportedOnVars T (P * Q) := by
  classical
  intro μ hμ j hj
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ) with ⟨μ₁, h₁, μ₂, h₂, rfl⟩
  rw [monomDegAt_add, hP μ₁ h₁ j hj, hQ μ₂ h₂ j hj, add_zero]

private lemma supportedOnVars_pow {ι : Type*} {d : ℕ} {T : Set ι} {P : FreqPoly ι d}
    (hP : SupportedOnVars T P) (k : ℕ) :
    SupportedOnVars T (P ^ k) := by
  induction k with
  | zero => exact supportedOnVars_C T 1
  | succ k ih => rw [pow_succ']; exact supportedOnVars_mul hP ih

private lemma supportedOnVars_symFreqCoord_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (c : ι → ℤ) (r : Fin d) :
    SupportedOnVars (s : Set ι) (symFreqCoord d (∑ i ∈ s, c i • symVar i) r) := by
  classical
  rw [symFreqCoord_sum]
  induction s using Finset.induction with
  | empty => exact fun _ hμ ↦ by simp at hμ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine supportedOnVars_add ?_ (fun μ hμ j hj ↦ ih μ hμ j fun hjs ↦ hj (by simp [hjs]))
    rw [symFreqCoord_zsmul, symFreqCoord_symVar]
    refine supportedOnVars_mul (supportedOnVars_C _ _) fun μ hμ j hj ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
      Finset.mem_singleton] at hμ
    subst hμ
    exact monomDegAt_single_of_ne (fun h ↦ hj (by simp [h])) r 1

private lemma freqDeg_mul_le_max_of_disjoint {ι : Type*} {d : ℕ} {T₁ T₂ : Set ι}
    (hdisj : Disjoint T₁ T₂) {P Q : FreqPoly ι d}
    (hP : SupportedOnVars T₁ P) (hQ : SupportedOnVars T₂ Q) :
    freqDeg (P * Q) ≤ max (freqDeg P) (freqDeg Q) := by
  classical
  rw [freqDeg_le_iff]
  intro μ hμ
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ) with ⟨μ₁, h₁, μ₂, h₂, rfl⟩
  rw [monomFreqDeg_le_iff]
  intro j; rw [monomDegAt_add]
  by_cases hj₁ : j ∈ T₁
  · rw [hQ μ₂ h₂ j (Set.disjoint_left.mp hdisj hj₁), add_zero]
    exact (le_monomFreqDeg μ₁ j).trans ((le_freqDeg_of_mem_support h₁).trans (le_max_left _ _))
  · rw [hP μ₁ h₁ j hj₁, zero_add]
    exact (le_monomFreqDeg μ₂ j).trans ((le_freqDeg_of_mem_support h₂).trans (le_max_right _ _))

/-- Subtracting the sum of individual pure `σ`-th powers from the `σ`-th power of a linear
combination $\sum_{i \in S} c_i k_i$ leaves only cross terms of individual-frequency degree
strictly below `σ` whenever `2 ≤ σ`. -/
theorem freqDeg_symFreqPow_sum_sub_purePow_lt {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ)
    (S : Finset ι) (c : ι → ℤ) :
    freqDeg
        (symFreqPow d σ (∑ i ∈ S, c i • symVar i) -
          ∑ i ∈ S, MvPolynomial.C ((c i : ℝ) ^ σ) * symFreqPow d σ (symVar i)) < σ := by
  classical
  have hσ0 : σ ≠ 0 := by omega
  have hσpos : 0 < σ := by omega
  induction S using Finset.induction with
  | empty => simp [symFreqPow_zero_of_ne_zero hσ0, hσpos]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set ℓs : SymFreq ι := ∑ i ∈ s, c i • symVar i
    let cross (r : Fin d) : FreqPoly ι d :=
      ∑ k ∈ Finset.Ico 1 σ,
        MvPolynomial.C (σ.choose k : ℝ) *
          (symFreqCoord d (c a • symVar a) r ^ k * symFreqCoord d ℓs r ^ (σ - k))
    have hbin : ∀ r : Fin d,
        symFreqCoord d (c a • symVar a + ℓs) r ^ σ =
          symFreqCoord d (c a • symVar a) r ^ σ + symFreqCoord d ℓs r ^ σ + cross r := by
      intro r
      rw [symFreqCoord_add, add_pow]
      have hrange : Finset.range (σ + 1) = insert 0 (insert σ (Finset.Ico 1 σ)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : 0 ∉ insert σ (Finset.Ico 1 σ) := by simp [hσ0.symm]
      have hσnot : σ ∉ Finset.Ico 1 σ := by simp
      rw [hrange, Finset.sum_insert h0not, Finset.sum_insert hσnot]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_self, mul_one, Nat.choose_self]
      have hcross :
          ∑ k ∈ Finset.Ico 1 σ,
              symFreqCoord d (c a • symVar a) r ^ k * symFreqCoord d ℓs r ^ (σ - k) *
                (σ.choose k : FreqPoly ι d) = cross r :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← MvPolynomial.C_eq_natCast, mul_comm]
      rw [hcross]; ring
    have hsplit :
        symFreqPow d σ (c a • symVar a + ℓs) -
            (MvPolynomial.C ((c a : ℝ) ^ σ) * symFreqPow d σ (symVar a) +
              ∑ i ∈ s, MvPolynomial.C ((c i : ℝ) ^ σ) * symFreqPow d σ (symVar i)) =
          (symFreqPow d σ ℓs -
              ∑ i ∈ s, MvPolynomial.C ((c i : ℝ) ^ σ) * symFreqPow d σ (symVar i)) +
            ∑ r : Fin d, cross r := by
      have hpure : ∑ r : Fin d, symFreqCoord d (c a • symVar a) r ^ σ =
          MvPolynomial.C ((c a : ℝ) ^ σ) * symFreqPow d σ (symVar a) := by
        rw [← symFreqPow_def, symFreqPow_zsmul]
      have hsum : symFreqPow d σ (c a • symVar a + ℓs) =
          (∑ r : Fin d, symFreqCoord d (c a • symVar a) r ^ σ) + symFreqPow d σ ℓs +
            ∑ r : Fin d, cross r := by
        rw [symFreqPow_def, Finset.sum_congr rfl fun r _ ↦ hbin r]
        simp only [Finset.sum_add_distrib, symFreqPow_def]
      rw [hsum, hpure]; ring
    rw [hsplit]
    refine (freqDeg_add_le _ _).trans_lt (max_lt ih ?_)
    refine (freqDeg_sum_le _ _).trans_lt ((Finset.sup_lt_iff hσpos).mpr fun r _ ↦ ?_)
    refine (freqDeg_sum_le _ _).trans_lt ((Finset.sup_lt_iff hσpos).mpr fun k hk ↦ ?_)
    rw [Finset.mem_Ico] at hk
    refine (freqDeg_C_mul_le _ _).trans_lt ?_
    have h1 := supportedOnVars_symFreqCoord_sum ({a} : Finset ι) c r
    simp only [Finset.coe_singleton, Finset.sum_singleton] at h1
    have hsuppA := supportedOnVars_pow h1 k
    have hsuppB := supportedOnVars_pow (supportedOnVars_symFreqCoord_sum s c r) (σ - k)
    have hdisj : Disjoint ({a} : Set ι) (s : Set ι) := by simpa using ha
    refine (freqDeg_mul_le_max_of_disjoint hdisj hsuppA hsuppB).trans_lt (max_lt ?_ ?_)
    · exact (freqDeg_pow_le _ k).trans_lt
        ((Nat.mul_le_mul_left k (freqDeg_symFreqCoord_le d (c a • symVar a) r)).trans_lt (by omega))
    · exact (freqDeg_pow_le _ (σ - k)).trans_lt
        ((Nat.mul_le_mul_left (σ - k) (freqDeg_symFreqCoord_le d ℓs r)).trans_lt (by omega))

/-- Multinomial pure-power decomposition: for `2 ≤ σ`, the `σ`-th power of a symbolic linear
combination $\sum_{i \in S} c_i k_i$ splits as $\sum_{i \in S} c_i^\sigma k_i^\sigma + R$ with
`freqDeg R < σ`. -/
theorem symFreqPow_sum_eq_purePow_add_lower {ι : Type*} {d σ : ℕ} (hσ : 2 ≤ σ)
    (S : Finset ι) (c : ι → ℤ) :
    ∃ R : FreqPoly ι d,
      freqDeg R < σ ∧
        symFreqPow d σ (∑ i ∈ S, c i • symVar i) =
          (∑ i ∈ S, MvPolynomial.C ((c i : ℝ) ^ σ) * symFreqPow d σ (symVar i)) + R :=
  ⟨_, freqDeg_symFreqPow_sum_sub_purePow_lt hσ S c, by ring⟩

/-- Quadratic cubic-NLS phase identity
$(-k_{i_1} + k_{i_2} + k_{i_3})^2 + (-k_{i_1})^2 - k_{i_2}^2 - k_{i_3}^2 =
2 k_{i_1}^2 - 2 k_{i_1} \cdot (k_{i_2} + k_{i_3}) + 2 k_{i_2} \cdot k_{i_3}$. -/
theorem nls_phase_identity {ι : Type*} (d : ℕ) (i₁ i₂ i₃ : ι) :
    symFreqPow d 2 (-symVar i₁ + symVar i₂ + symVar i₃) + symFreqPow d 2 (-symVar i₁) -
        symFreqPow d 2 (symVar i₂) - symFreqPow d 2 (symVar i₃) =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar i₁) -
        MvPolynomial.C 2 * symFreqDot d (symVar i₁) (symVar i₂ + symVar i₃) +
        MvPolynomial.C 2 * symFreqDot d (symVar i₂) (symVar i₃) := by
  simp only [symFreqPow_def, symFreqDot_def, symFreqCoord_add, symFreqCoord_neg,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, map_ofNat]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-! ### 3. Word and regularity-adaptive splittings -/

/-- Right-anchored prefix $w_{[j]} = T_j \dots T_1$ of a word $w = T_\ell \dots T_1$
represented as `[T_ℓ, ..., T_1]`. -/
def wordPrefix {α : Type*} (j : ℕ) (w : List α) : List α := w.drop (w.length - j)

theorem wordPrefix_def {α : Type*} (j : ℕ) (w : List α) :
    wordPrefix j w = w.drop (w.length - j) := by rfl

@[simp] theorem wordPrefix_nil {α : Type*} (j : ℕ) : wordPrefix j ([] : List α) = [] := by
  simp [wordPrefix_def]

@[simp] theorem wordPrefix_zero {α : Type*} (w : List α) : wordPrefix 0 w = [] := by
  simp [wordPrefix_def]

@[simp] theorem wordPrefix_length {α : Type*} (w : List α) : wordPrefix w.length w = w := by
  simp [wordPrefix_def]

/-- When `w.length ≤ j`, `wordPrefix j w` returns the entire word `w`. -/
theorem wordPrefix_of_length_le {α : Type*} {j : ℕ} {w : List α} (h : w.length ≤ j) :
    wordPrefix j w = w := by simp [wordPrefix_def, Nat.sub_eq_zero_of_le h]

@[simp] theorem wordPrefix_cons_of_le {α : Type*} {j : ℕ} (T : α) {w : List α} (hj : j ≤ w.length) :
    wordPrefix j (T :: w) = wordPrefix j w := by
  have hsub : (T :: w).length - j = (w.length - j) + 1 := by simp only [List.length_cons]; omega
  rw [wordPrefix_def, hsub, List.drop_succ_cons, ← wordPrefix_def]

@[simp] theorem length_wordPrefix {α : Type*} (j : ℕ) (w : List α) :
    (wordPrefix j w).length = min j w.length := by rw [wordPrefix_def, List.length_drop]; omega

/-- Right-indexed entry $m_j$ (`1 ≤ j ≤ m.length`) of a weight tuple
$m = [m_\ell, \dots, m_1]$, defaulting to `0` out of range. -/
def weightEntry (j : ℕ) (m : List ℕ) : ℕ := (wordPrefix j m).headD 0

theorem weightEntry_def (j : ℕ) (m : List ℕ) : weightEntry j m = (wordPrefix j m).headD 0 := by rfl

@[simp] theorem weightEntry_zero (m : List ℕ) : weightEntry 0 m = 0 := by simp [weightEntry_def]

@[simp] theorem weightEntry_nil (j : ℕ) : weightEntry j [] = 0 := by simp [weightEntry_def]

@[simp] theorem weightEntry_cons_length (m₀ : ℕ) (ms : List ℕ) :
    weightEntry (ms.length + 1) (m₀ :: ms) = m₀ := by
  simpa [weightEntry_def] using congrArg (·.headD 0) (wordPrefix_length (m₀ :: ms))

@[simp] theorem weightEntry_cons_of_le {j : ℕ} (m₀ : ℕ) {ms : List ℕ} (hj : j ≤ ms.length) :
    weightEntry j (m₀ :: ms) = weightEntry j ms := by simp [weightEntry_def, hj]

/-- Non-adaptive dominant phase $\mathscr{F}_{\mathrm{dom}}(w)$ of a word $w = T_\ell \dots T_1$
with letter phase map `φ`. -/
noncomputable def wordDom {α ι : Type*} {d : ℕ} (φ : α → FreqPoly ι d) : List α → FreqPoly ι d
  | [] => 0
  | T :: w => projDom (φ T + wordDom φ w)

/-- Non-adaptive lower phase $\mathscr{F}_{\mathrm{low}}(w)$ of a word $w = T_\ell \dots T_1$
with letter phase map `φ`. -/
noncomputable def wordLow {α ι : Type*} {d : ℕ} (φ : α → FreqPoly ι d) : List α → FreqPoly ι d
  | [] => 0
  | T :: w => projLow (φ T + wordDom φ w)

@[simp]
theorem wordDom_nil {α ι : Type*} {d : ℕ} (φ : α → FreqPoly ι d) : wordDom φ [] = 0 := by rfl

/-- Recursive unfolding of `wordDom` on a non-empty word `T :: w`. -/
theorem wordDom_cons {α ι : Type*} {d : ℕ} (φ : α → FreqPoly ι d) (T : α) (w : List α) :
    wordDom φ (T :: w) = projDom (φ T + wordDom φ w) := by rfl

@[simp]
theorem wordLow_nil {α ι : Type*} {d : ℕ} (φ : α → FreqPoly ι d) : wordLow φ [] = 0 := by rfl

/-- Recursive unfolding of `wordLow` on a non-empty word `T :: w`. -/
theorem wordLow_cons {α ι : Type*} {d : ℕ} (φ : α → FreqPoly ι d) (T : α) (w : List α) :
    wordLow φ (T :: w) = projLow (φ T + wordDom φ w) := by rfl

@[simp, grind =]
theorem wordDom_add_wordLow_cons {α ι : Type*} {d : ℕ} (φ : α → FreqPoly ι d)
    (T : α) (w : List α) :
    wordDom φ (T :: w) + wordLow φ (T :: w) = φ T + wordDom φ w :=
  projDom_add_projLow (φ T + wordDom φ w)

/-- Regularity-adaptive dominant phase $\mathscr{F}_{\mathrm{dom}}^{n,r}(w, m)$ of a word
$w = T_\ell \dots T_1$ and weight list $m = m_\ell \dots m_1$, parameterized by target
regularity `n : ℕ`, scheme order `r : ℤ`, nonlinearity derivative order `αOrd : ℝ`, and
letter phase map `φ`. -/
noncomputable def adaptWordDom {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d) : List α → List ℕ → FreqPoly ι d
  | [], _ => 0
  | T :: w', m => by
    classical
    let cand := φ T + adaptWordDom n r αOrd φ w' m.tail
    let ℓ := w'.length + 1
    let prevSum : ℝ :=
      ∑ j ∈ (Finset.Icc 1 w'.length).attach,
        ((r + (j.1 : ℤ) + 1 - (weightEntry j.1 m : ℤ) : ℤ) : ℝ) *
          (freqDeg (adaptWordDom n r αOrd φ
            (wordPrefix (j.1 - 1) (T :: w')) (wordPrefix (j.1 - 1) m)) : ℝ)
    exact
      if ((r + (ℓ : ℤ) + 1 - (m.headD 0 : ℤ) : ℤ) : ℝ) * (freqDeg cand : ℝ) +
          (ℓ : ℝ) * αOrd + prevSum ≤ (n : ℝ) then 0
      else projDom cand
termination_by w _ => w.length
decreasing_by
  · simp
  · have hj : j.1 ≤ w'.length := (Finset.mem_Icc.mp j.2).2
    rw [length_wordPrefix]; simp only [List.length_cons]; omega

/-- Regularity threshold condition deciding whether full Taylor expansion is admissible at the
top letter of `(w, m)` without resonance projection:
$(r + \ell + 1 - m_\ell)\deg(\mathscr{F}(T_\ell) +
\mathscr{F}_{\mathrm{dom}}^{n,r}(w_{[\ell-1]}, m_{[\ell-1]})) + \ell \alpha +
\sum_{j=1}^{\ell-1} (r + j + 1 - m_j)
\deg(\mathscr{F}_{\mathrm{dom}}^{n,r}(w_{[j-1]}, m_{[j-1]})) \le n$. -/
def adaptSplitCond {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d) (w : List α) (m : List ℕ) : Prop :=
  match w with
  | [] => True
  | T :: w' =>
    let ℓ := w.length
    ((r + (ℓ : ℤ) + 1 - (m.headD 0 : ℤ) : ℤ) : ℝ) *
        (freqDeg (φ T + adaptWordDom n r αOrd φ w' m.tail) : ℝ) +
      (ℓ : ℝ) * αOrd +
      ∑ j ∈ Finset.Icc 1 (ℓ - 1),
        ((r + (j : ℤ) + 1 - (weightEntry j m : ℤ) : ℤ) : ℝ) *
          (freqDeg (adaptWordDom n r αOrd φ
            (wordPrefix (j - 1) w) (wordPrefix (j - 1) m)) : ℝ) ≤ (n : ℝ)

/-- Regularity-adaptive lower phase $\mathscr{F}_{\mathrm{low}}^{n,r}(w, m)$ associated with
`adaptWordDom`. -/
noncomputable def adaptWordLow {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d) : List α → List ℕ → FreqPoly ι d
  | [], _ => 0
  | T :: w', m => by
    classical
    exact
      if adaptSplitCond n r αOrd φ (T :: w') m then φ T + adaptWordDom n r αOrd φ w' m.tail
      else projLow (φ T + adaptWordDom n r αOrd φ w' m.tail)

@[simp] theorem adaptSplitCond_nil {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d) (m : List ℕ) :
    adaptSplitCond n r αOrd φ [] m := trivial

/-- Explicit unfolding of `adaptSplitCond` on a non-empty word `T :: w'` and weight list `m`. -/
theorem adaptSplitCond_cons {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d)
    (T : α) (w' : List α) (m : List ℕ) :
    adaptSplitCond n r αOrd φ (T :: w') m ↔
      ((r + ((w'.length + 1 : ℕ) : ℤ) + 1 - (m.headD 0 : ℤ) : ℤ) : ℝ) *
          (freqDeg (φ T + adaptWordDom n r αOrd φ w' m.tail) : ℝ) +
        ((w'.length + 1 : ℕ) : ℝ) * αOrd +
        ∑ j ∈ Finset.Icc 1 w'.length,
          ((r + (j : ℤ) + 1 - (weightEntry j m : ℤ) : ℤ) : ℝ) *
            (freqDeg (adaptWordDom n r αOrd φ
              (wordPrefix (j - 1) (T :: w')) (wordPrefix (j - 1) m)) : ℝ) ≤ (n : ℝ) :=
  Iff.rfl

@[simp]
theorem adaptWordDom_nil {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d) (m : List ℕ) :
    adaptWordDom n r αOrd φ [] m = 0 := by unfold adaptWordDom; rfl

@[simp]
theorem adaptWordLow_nil {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d) (m : List ℕ) :
    adaptWordLow n r αOrd φ [] m = 0 := by rfl

/-- Recursive characterization of `adaptWordDom` on `T :: w'` in terms of `adaptSplitCond`. -/
theorem adaptWordDom_cons {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d)
    (T : α) (w' : List α) (m : List ℕ) :
    adaptWordDom n r αOrd φ (T :: w') m = by
      classical
      exact
        if adaptSplitCond n r αOrd φ (T :: w') m then 0
        else projDom (φ T + adaptWordDom n r αOrd φ w' m.tail) := by
  classical
  conv_lhs => unfold adaptWordDom
  let f : ℕ → ℝ := fun j ↦
    ((r + (j : ℤ) + 1 - (weightEntry j m : ℤ) : ℤ) : ℝ) *
      (freqDeg (adaptWordDom n r αOrd φ
        (wordPrefix (j - 1) (T :: w')) (wordPrefix (j - 1) m)) : ℝ)
  have hsum : ∑ j ∈ (Finset.Icc 1 w'.length).attach, f j.1 = ∑ j ∈ Finset.Icc 1 w'.length, f j :=
    Finset.sum_attach (Finset.Icc 1 w'.length) f
  dsimp only
  change (if _ + (∑ j ∈ (Finset.Icc 1 w'.length).attach, f j.1) ≤ (n : ℝ) then _ else _) = _
  rw [hsum]
  exact if_congr (by simp [adaptSplitCond_cons, f]) rfl rfl

/-- Recursive characterization of `adaptWordLow` on `T :: w'` in terms of `adaptSplitCond`. -/
theorem adaptWordLow_cons {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d)
    (T : α) (w' : List α) (m : List ℕ) :
    adaptWordLow n r αOrd φ (T :: w') m = by
      classical
      exact
        if adaptSplitCond n r αOrd φ (T :: w') m then
          φ T + adaptWordDom n r αOrd φ w' m.tail
        else
          projLow (φ T + adaptWordDom n r αOrd φ w' m.tail) := by rfl

@[simp, grind =]
theorem adaptWordDom_add_adaptWordLow_cons {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d)
    (T : α) (w : List α) (m₀ : ℕ) (ms : List ℕ) :
    adaptWordDom n r αOrd φ (T :: w) (m₀ :: ms) +
        adaptWordLow n r αOrd φ (T :: w) (m₀ :: ms) =
      φ T + adaptWordDom n r αOrd φ w ms := by
  classical
  rw [adaptWordDom_cons, adaptWordLow_cons]
  dsimp only [List.tail_cons]
  split_ifs
  · exact zero_add _
  · exact projDom_add_projLow _

/-- Threshold condition for a single-letter word `[T]` with weight `[m₀]`. -/
theorem adaptSplitCond_singleton_iff {α ι : Type*} {d : ℕ}
    (n : ℕ) (r : ℤ) (αOrd : ℝ) (φ : α → FreqPoly ι d) (T : α) (m₀ : ℕ) :
    adaptSplitCond n r αOrd φ [T] [m₀] ↔
      ((r + 2 - (m₀ : ℤ) : ℤ) : ℝ) * (freqDeg (φ T) : ℝ) + αOrd ≤ (n : ℝ) := by
  rw [adaptSplitCond_cons]
  simp only [List.length_nil, zero_add, List.headD_cons, List.tail_cons, adaptWordDom_nil,
    add_zero, Nat.cast_one, one_mul, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
  exact Iff.of_eq (by ring_nf)

/-! ### 4. Cubic nonlinear Schrödinger corolla phase example -/

/-- Phase polynomial $\mathscr{F}(T) = (-k_1 + k_2 + k_3)^2 + k_1^2 - k_2^2 - k_3^2$ of the
three-leaf cubic nonlinear Schrödinger corolla on variables `0, 1, 2 : Fin 3`. -/
noncomputable def nlsCorollaPhase (d : ℕ) : FreqPoly (Fin 3) d :=
  symFreqPow d 2 (-symVar 0 + symVar 1 + symVar 2) + symFreqPow d 2 (symVar 0) -
    symFreqPow d 2 (symVar 1) - symFreqPow d 2 (symVar 2)

theorem nlsCorollaPhase_def (d : ℕ) :
    nlsCorollaPhase d =
      symFreqPow d 2 (-symVar 0 + symVar 1 + symVar 2) + symFreqPow d 2 (symVar 0) -
        symFreqPow d 2 (symVar 1) - symFreqPow d 2 (symVar 2) := by rfl

/-- Decomposition of `nlsCorollaPhase d` into its dominant quadratic part $2 k_1^2$ and
mixed bilinear lower part $-2 k_1 \cdot (k_2 + k_3) + 2 k_2 \cdot k_3$. -/
theorem nlsCorollaPhase_eq (d : ℕ) :
    nlsCorollaPhase d =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) +
        (-MvPolynomial.C 2 * symFreqDot d (symVar 0) (symVar 1 + symVar 2) +
          MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2)) := by
  have h := nls_phase_identity d (0 : Fin 3) 1 2
  rw [symFreqPow_neg_two] at h; rw [nlsCorollaPhase_def, h]; ring

private lemma freqDeg_nlsCorollaLower_le (d : ℕ) :
    freqDeg
        (-MvPolynomial.C 2 * symFreqDot d (symVar (0 : Fin 3)) (symVar 1 + symVar 2) +
          MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2)) ≤ 1 := by
  refine (freqDeg_add_le _ _).trans (max_le ?_ ?_)
  · rw [neg_mul, freqDeg_neg, symFreqDot_add_right]
    refine (freqDeg_C_mul_le _ _).trans ((freqDeg_add_le _ _).trans (max_le ?_ ?_))
    · exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
    · exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
  · exact (freqDeg_C_mul_le _ _).trans (freqDeg_symFreqDot_symVar_le_of_ne d (by decide))

/-- In positive spatial dimension `d > 0`, the cubic nonlinear Schrödinger corolla phase has
individual-frequency degree `2`. -/
theorem freqDeg_nlsCorollaPhase {d : ℕ} (hd : 0 < d) :
    freqDeg (nlsCorollaPhase d) = 2 := by
  rw [nlsCorollaPhase_eq]
  have hdom : freqDeg (MvPolynomial.C 2 * symFreqPow d 2 (symVar (0 : Fin 3))) = 2 := by
    rw [freqDeg_C_mul (by norm_num), freqDeg_symFreqPow_symVar hd 2 0]
  have hlow := (freqDeg_nlsCorollaLower_le d).trans_lt (by norm_num : 1 < 2)
  rw [freqDeg_add_eq_left_of_lt (hdom.symm ▸ hlow), hdom]

/-- Dominant projection $\mathcal{P}_{\mathrm{dom}}(\mathscr{F}(T)) = 2 k_1^2$ of the cubic
nonlinear Schrödinger corolla phase for `d > 0`. -/
theorem projDom_nlsCorollaPhase {d : ℕ} (hd : 0 < d) :
    projDom (nlsCorollaPhase d) = MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by
  have h :=
    projDom_of_purePow_add_lower (ι := Fin 3) (d := d) (p := 2) (by omega) hd
      (a := 2) (by decide) (S := {0}) (Finset.singleton_nonempty 0)
      ((freqDeg_nlsCorollaLower_le d).trans_lt (by norm_num))
  rw [Finset.sum_singleton, Finset.sum_singleton, Int.cast_ofNat] at h
  rwa [nlsCorollaPhase_eq]

/-- At low target regularity `n = 2` with `r = 1`, `α = 0`, and `m = [0]`, the adaptive
splitting extracts the resonant dominant part $2 k_1^2$ since $3 \deg(\mathscr{F}(T)) = 6 > 2$. -/
theorem adaptWordDom_nlsCorollaPhase_two {d : ℕ} (hd : 0 < d) :
    adaptWordDom 2 1 0 id [nlsCorollaPhase d] [0] =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by
  classical
  rw [adaptWordDom_cons]
  have hnot : ¬ adaptSplitCond 2 1 0 id [nlsCorollaPhase d] [0] := by
    rw [adaptSplitCond_singleton_iff, id_eq, freqDeg_nlsCorollaPhase hd]; norm_num
  simp [hnot, projDom_nlsCorollaPhase hd]

/-- At low target regularity `n = 2` with `r = 1`, `α = 0`, and `m = [0]`, the adaptive
lower part equals $-2 k_1 \cdot (k_2 + k_3) + 2 k_2 \cdot k_3$. -/
theorem adaptWordLow_nlsCorollaPhase_two {d : ℕ} (hd : 0 < d) :
    adaptWordLow 2 1 0 id [nlsCorollaPhase d] [0] =
      -MvPolynomial.C 2 * symFreqDot d (symVar 0) (symVar 1 + symVar 2) +
        MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2) := by
  have hsum := adaptWordDom_add_adaptWordLow_cons 2 1 0 id (nlsCorollaPhase d) [] 0 []
  simp only [id_eq, adaptWordDom_nil, add_zero] at hsum
  rw [adaptWordDom_nlsCorollaPhase_two hd] at hsum
  calc
    adaptWordLow 2 1 0 id [nlsCorollaPhase d] [0]
      = (MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) +
          adaptWordLow 2 1 0 id [nlsCorollaPhase d] [0]) -
          MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by ring
    _ = nlsCorollaPhase d - MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by rw [hsum]
    _ = -MvPolynomial.C 2 * symFreqDot d (symVar 0) (symVar 1 + symVar 2) +
          MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2) := by
          rw [nlsCorollaPhase_eq]; ring

/-- At high target regularity `n = 6` with `r = 1`, `α = 0`, and `m = [0]`, full Taylor
expansion is admissible ($3 \deg(\mathscr{F}(T)) \le 6$), so `adaptWordDom` vanishes. -/
theorem adaptWordDom_nlsCorollaPhase_six (d : ℕ) :
    adaptWordDom 6 1 0 id [nlsCorollaPhase d] [0] = 0 := by
  classical
  rw [adaptWordDom_cons]
  have hdeg : freqDeg (nlsCorollaPhase d) ≤ 2 := by
    rw [nlsCorollaPhase_eq]
    refine (freqDeg_add_le _ _).trans (max_le ?_ ?_)
    · exact (freqDeg_C_mul_le _ _).trans (freqDeg_symFreqPow_le d 2 _)
    · exact (freqDeg_nlsCorollaLower_le d).trans (by omega)
  have hcond : adaptSplitCond 6 1 0 id [nlsCorollaPhase d] [0] := by
    rw [adaptSplitCond_singleton_iff, id_eq]
    have hdegR : (freqDeg (nlsCorollaPhase d) : ℝ) ≤ 2 := by exact_mod_cast hdeg
    norm_num; linarith
  simp [hcond]

/-- At high target regularity `n = 6` with `r = 1`, `α = 0`, and `m = [0]`, the entire phase
$\mathscr{F}(T)$ is placed into `adaptWordLow`. -/
theorem adaptWordLow_nlsCorollaPhase_six (d : ℕ) :
    adaptWordLow 6 1 0 id [nlsCorollaPhase d] [0] = nlsCorollaPhase d := by
  have hsum := adaptWordDom_add_adaptWordLow_cons 6 1 0 id (nlsCorollaPhase d) [] 0 []
  simpa [adaptWordDom_nlsCorollaPhase_six d] using hsum

end Papers.arxiv_2511_07838
