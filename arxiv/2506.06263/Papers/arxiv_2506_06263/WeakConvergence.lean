module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2506_06263.AsymptoticRoots
public import Papers.arxiv_2506_06263.RadialWeakConvergence

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric


/-!
# Weak Convergence of Rotationally Invariant Derivative Root Sets (Theorem 4.1 Part 1)

Formalization under standard Lean axioms of Theorem 4.1 Part 1 from
`Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`, lines 436–457 and
proof lines 850–986): for a compactly supported radial probability measure $\nu_0$ on
$\mathbb{R}_+$, positive ordered root tuples $(r_j^{(n)})_{1 \le j \le n}$ whose empirical
measures converge weakly to $\nu_0$, an angular multiplicity sequence $(m_n)$ with
$m_n / (n \log n) \to \infty$, and $t \in (0, 1)$, the complex root empirical measure of
$P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ converges weakly in `ProbabilityMeasure ℂ` to
$\mu_t = \nu_t \otimes \mathrm{unif}$, where $\nu_t$ is the law of
$(1 - t / V_t) q_{\nu_0}(V_t)$ for $V_t \sim \mathrm{Unif}([t, 1])$.

## Main declarations

- `Papers.arxiv_2506_06263.tendsto_radialPoly_derivative_empiricalMeasure`,
  `Papers.arxiv_2506_06263.tendsto_radialPoly_derivative_complexRootEmpiricalMeasure`,
  `Papers.arxiv_2506_06263.tendsto_radialPoly_derivative_empiricalMeasure_of_isCompact_support`:
  Theorem 4.1 Part 1.

## Source correspondence

- `Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`, Theorem
  4.1 Part 1, lines 436–457, proof lines 850–898).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_06263

section MainTheoremPart1

private lemma etaSeq_nonneg {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop)
    {j : ℕ} (hj : 4 ≤ j) : 0 ≤ etaSeq m j := by
  rw [etaSeq_def]
  have hlog1 : 0 ≤ Real.log (((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ)) :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : j - 3 ≤ j - 1)))
  have hlog2 : 0 ≤ Real.log (((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : j - 1 ≤ j + 2)))
  let term : ℕ → ℝ := fun p ↦
    3 * ((m (p + j) : ℝ))⁻¹ * ((p + j : ℕ) : ℝ) * Real.log ((p + j : ℕ) : ℝ)
  have hterm_nn : ∀ p : ℕ, 0 ≤ term p := fun p ↦ by
    dsimp [term]
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ p + j)); positivity
  have hbdd : BddAbove (Set.range term) := by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hm_growth 3
    refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ term), ?_⟩
    rintro _ ⟨p, rfl⟩; by_cases hp : p < N + 1
    · exact le_max_of_le_right (Finset.le_sup' term (Finset.mem_range.mpr hp))
    · refine le_max_of_le_left ?_
      have hn_ge2 : (2 : ℝ) ≤ ((p + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p + j)
      have hlog_pos : 0 < Real.log ((p + j : ℕ) : ℝ) := Real.log_pos (by linarith)
      have hden_pos : (0 : ℝ) < ((p + j : ℕ) : ℝ) * Real.log ((p + j : ℕ) : ℝ) := by positivity
      have hm_pos' : (0 : ℝ) < (m (p + j) : ℝ) := Nat.cast_pos.mpr (hm_pos _)
      have hmul := (le_div_iff₀ hden_pos).mp (hN (p + j) (by omega))
      dsimp [term]; rw [mul_assoc, mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, div_le_one hm_pos']
      linarith
  have hsup : 0 ≤ sSup (Set.range term) := (hterm_nn 0).trans (le_csSup hbdd ⟨0, rfl⟩)
  linarith

private lemma card_sHat_gt_div_le
    {n l j₀ : ℕ} {r : PosOrderedTuple n} {t A ε : ℝ} (ht0 : 0 < t)
    (hnl_pos : 0 < n - l) (hj₀_le_nl : j₀ ≤ n - l)
    (hj₀_prop : (j₀ : ℝ) ≤ ((n - l : ℕ) : ℝ) * ε)
    (hr_cap : r.1 ⟨n - 1 - j₀, by omega⟩ ≤ A + 1) :
    ((Finset.univ.filter (fun j : Fin (n - l) ↦
      A + 1 < ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩)).card : ℝ) /
      ((n - l : ℕ) : ℝ) ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnl_real_pos : (0 : ℝ) < ((n - l : ℕ) : ℝ) := Nat.cast_pos.mpr hnl_pos
  let badR := Finset.univ.filter (fun j : Fin (n - l) ↦
    A + 1 < ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩)
  have hbadR_le : badR.card ≤ j₀ := by
    have hsubR : badR ⊆ (Finset.range j₀).attach.image
        (fun i ↦ (⟨n - l - 1 - i.1, by omega⟩ : Fin (n - l))) := by
      intro j hj
      have hgt := (Finset.mem_filter.mp hj).2; have hj_lt := j.isLt
      have hden_pos : (0 : ℝ) < (j.val : ℝ) + (n : ℝ) * t := by positivity
      have hfrac_le1 : (j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t) ≤ 1 :=
        (div_le_one hden_pos).mpr (le_add_of_nonneg_right (by positivity))
      have hr_gt : A + 1 < r.1 ⟨j.val + l, by omega⟩ := by
        nlinarith [div_nonneg (Nat.cast_nonneg j.val) hden_pos.le,
          (r.2.2 ⟨j.val + l, by omega⟩).le]
      have hidx_gt : n - 1 - j₀ < j.val + l := by
        by_contra! hle
        have hlt_n : j.val + l < n := by omega
        have hle_fin : (⟨j.val + l, hlt_n⟩ : Fin n) ≤ ⟨n - 1 - j₀, by omega⟩ :=
          Fin.mk_le_mk.mpr hle
        linarith [r.2.1 hle_fin, hr_cap]
      have hi_lt : n - l - 1 - j.val < j₀ := by
        have h_unused_fix : j₀ ≤ n - l := hj₀_le_nl
        omega
      exact Finset.mem_image.mpr ⟨⟨n - l - 1 - j.val, Finset.mem_range.mpr hi_lt⟩,
        Finset.mem_attach _ _, Fin.ext (by dsimp; omega)⟩
    exact (Finset.card_le_card hsubR).trans
      (Finset.card_image_le.trans_eq (by rw [Finset.card_attach, Finset.card_range]))
  rw [div_le_iff₀ hnl_real_pos, mul_comm ε _]
  exact (Nat.cast_le (α := ℝ).mpr hbadR_le).trans hj₀_prop

private lemma actual_approx_levyProkhorov_le
    {n l q j₀ : ℕ} {m : ℕ → ℕ} (hm_pos : ∀ k, 1 ≤ m k)
    (hm_growth :
      Tendsto (fun k : ℕ ↦ (m k : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) atTop atTop)
    {r : PosOrderedTuple n} {t A ε : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hA_nonneg : 0 ≤ A) (hε_pos : 0 < ε)
    (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : q ≤ m n - 1)
    (hj₀_ge3 : 3 ≤ j₀) (hj₀_le_nl : j₀ + 1 ≤ n - l)
    (hj₀_le_floor : (j₀ : ℝ) ≤ (n : ℝ) * (1 - t) * ε / 2)
    (heta : etaSeq m (j₀ + 1) ≤ Real.log (1 + ε))
    (hr_cap : r.1 ⟨n - 1 - j₀, by omega⟩ ≤ A + 1)
    (hfloor_eq : Nat.floor ((n : ℝ) * (m n : ℝ) * t) = l * m n - q)
    (hs_bounds :
      let s := fractionalStepRadii (hm_pos n) r l q hl1 hln hqm
      ∀ j : Fin (n - l), 3 ≤ j.val →
        Real.exp (-etaSeq m (j.val + 1)) *
          ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩ ≤ s.1 j ∧
        s.1 j ≤ Real.exp (etaSeq m (j.val + 1)) *
          ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩) :
    let hmn1 := hm_pos n
    let s := fractionalStepRadii hmn1 r l q hl1 hln hqm
    let actual : Fin q ⊕ (Fin (n - l) × Fin (m n)) → ℂ :=
      Sum.elim (fun _ : Fin q ↦ (0 : ℂ)) (fun p : Fin (n - l) × Fin (m n) ↦
        (s.1 p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m n : ℂ)))
    let approx : Fin q ⊕ (Fin (n - l) × Fin (m n)) → ℂ :=
      Sum.elim (fun _ : Fin q ↦ (0 : ℂ)) (fun p : Fin (n - l) × Fin (m n) ↦
        ((((p.1.val : ℝ) / ((p.1.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨p.1.val + l, by omega⟩ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m n : ℂ)))
    let _ : Nonempty (Fin (n - l)) := ⟨⟨0, by omega⟩⟩
    let _ : Nonempty (Fin (m n)) := ⟨⟨0, by omega⟩⟩
    levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype actual : Measure ℂ)
      (TauCeti.Probability.empiricalMeasureOfFintype approx : Measure ℂ) ≤
      max ((A + 1) * ε) ε := by
  intro hmn1 s actual approx _ _
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hj₀_ge3' : 4 ≤ j₀ + 1 := Nat.add_le_add_right hj₀_ge3 1
  refine levyProkhorovDist_empiricalMeasureOfFintype_le actual approx (by positivity) ?_
  let badSet := Finset.univ.filter
    (fun w : Fin q ⊕ (Fin (n - l) × Fin (m n)) ↦ (A + 1) * ε < dist (actual w) (approx w))
  have hbad_sub : badSet ⊆ (Finset.univ.filter (fun p : Fin (n - l) × Fin (m n) ↦
      p.1.val < j₀ ∨ n - 1 - j₀ < p.1.val + l)).image Sum.inr := by
    intro w hw; have hdist := (Finset.mem_filter.mp hw).2
    rcases w with i | ⟨j, k⟩
    · simp [actual, approx] at hdist; linarith [show 0 ≤ (A + 1) * ε by positivity]
    · refine Finset.mem_image.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_contra! hgood; dsimp only at hgood; obtain ⟨hj_ge, hj_le⟩ := hgood
      obtain ⟨hs_lo, hs_hi⟩ := hs_bounds j (by omega)
      let sHat_j : ℝ := ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩
      have hsHat_nonneg : 0 ≤ sHat_j := by
        dsimp [sHat_j]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
          (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ht0))) (r.2.2 _).le
      have hsHat_le : sHat_j ≤ A + 1 := by
        have hden_pos : (0 : ℝ) < (j.val : ℝ) + (n : ℝ) * t :=
          add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (by omega))
            (mul_nonneg (Nat.cast_nonneg _) ht0)
        have hfrac_le1 : (j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t) ≤ 1 :=
          (div_le_one hden_pos).mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht0))
        have hr_le : r.1 ⟨j.val + l, by omega⟩ ≤ r.1 ⟨n - 1 - j₀, by omega⟩ :=
          r.2.1 (Fin.mk_le_mk.mpr hj_le)
        dsimp [sHat_j]
        nlinarith [div_nonneg (Nat.cast_nonneg j.val) hden_pos.le, (r.2.2 ⟨j.val + l, by omega⟩).le]
      have heta_anti : etaSeq m (j.val + 1) ≤ etaSeq m (j₀ + 1) :=
        antitoneOn_etaSeq hm_pos hm_growth hj₀_ge3' (show (4 : ℕ) ≤ j.val + 1 by omega)
          (by omega)
      have hexp_hi : Real.exp (etaSeq m (j.val + 1)) - 1 ≤ ε := by
        have h1 := (Real.exp_le_exp.mpr (heta_anti.trans heta)).trans_eq
          (Real.exp_log (by linarith))
        linarith
      have hexp_lo : 1 - Real.exp (-(etaSeq m (j.val + 1))) ≤ ε := by
        have h1 : (1 + ε)⁻¹ ≤ Real.exp (-(etaSeq m (j.val + 1))) := by
          rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (by linarith)
        have h2 : 1 - (1 + ε)⁻¹ ≤ ε := by
          rw [sub_le_iff_le_add, ← mul_le_mul_iff_of_pos_left (by linarith : 0 < 1 + ε),
            mul_add, mul_inv_cancel₀ (by linarith : (1 + ε) ≠ 0)]; nlinarith
        linarith
      have hs_diff : |s.1 j - sHat_j| ≤ (A + 1) * ε := by rw [abs_le]; constructor <;> nlinarith
      have hdist_eq : dist (actual (Sum.inr (j, k))) (approx (Sum.inr (j, k))) =
          |s.1 j - sHat_j| := by
        dsimp [actual, approx, sHat_j]
        rw [dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m n : ℂ))‖ = 1 := by
          have heq : 2 * Real.pi * Complex.I * (k : ℂ) / (m n : ℂ) =
              ((2 * Real.pi * (k.val : ℝ) / (m n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp1, mul_one]
      linarith
  have hbad_card : badSet.card ≤ (j₀ + j₀) * m n := by
    refine (Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans ?_)
    have hprod_eq : Finset.univ.filter (fun p : Fin (n - l) × Fin (m n) ↦
        p.1.val < j₀ ∨ n - 1 - j₀ < p.1.val + l) =
        (Finset.univ.filter (fun j : Fin (n - l) ↦ j.val < j₀ ∨ n - 1 - j₀ < j.val + l)) ×ˢ
          Finset.univ := by ext ⟨j, k⟩; simp
    rw [hprod_eq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    refine Nat.mul_le_mul_right (m n) ?_
    have hsub_u : Finset.univ.filter (fun j : Fin (n - l) ↦ j.val < j₀ ∨ n - 1 - j₀ < j.val + l) ⊆
        (Finset.range j₀).attach.image
          (fun i ↦ (⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) (by omega)⟩ : Fin (n - l))) ∪
        (Finset.range j₀).attach.image
          (fun i ↦ (⟨n - l - 1 - i.1, by omega⟩ : Fin (n - l))) := by
      intro j hj; have hj_lt := j.isLt
      rcases (Finset.mem_filter.mp hj).2 with h1 | h2
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨j.val, Finset.mem_range.mpr h1⟩,
            Finset.mem_attach _ _, Fin.ext rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨n - l - 1 - j.val, Finset.mem_range.mpr (by omega)⟩,
            Finset.mem_attach _ _, Fin.ext (by dsimp; omega)⟩)
    exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add
        (Finset.card_image_le.trans_eq (by rw [Finset.card_attach, Finset.card_range]))
        (Finset.card_image_le.trans_eq (by rw [Finset.card_attach, Finset.card_range]))))
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have htot_ge : (n : ℝ) * (m n : ℝ) * (1 - t) ≤ ((q + (n - l) * m n : ℕ) : ℝ) := by
    have hfl_le : ((Nat.floor ((n : ℝ) * (m n : ℝ) * t) : ℕ) : ℝ) ≤ (n : ℝ) * (m n : ℝ) * t :=
      Nat.floor_le (by positivity)
    have hsub_mul : (n - l) * m n = n * m n - l * m n := Nat.sub_mul n l (m n)
    have hq_le_lm : q ≤ l * m n := (by omega : q ≤ m n).trans (Nat.le_mul_of_pos_left (m n) hl1)
    have hlm_le_nm : l * m n ≤ n * m n := Nat.mul_le_mul_right (m n) (by omega)
    set M_lm : ℕ := l * m n; set M_nm : ℕ := n * m n
    have hnat : q + (n - l) * m n = M_nm - Nat.floor ((n : ℝ) * (m n : ℝ) * t) := by omega
    rw [hnat, Nat.cast_sub (by omega : Nat.floor ((n : ℝ) * (m n : ℝ) * t) ≤ M_nm)]
    dsimp only [M_nm]; rw [Nat.cast_mul]; linarith
  have hden_pos : (0 : ℝ) < ((q + (n - l) * m n : ℕ) : ℝ) := by
    have hq_nm : 0 < (n - l) * m n := Nat.mul_pos (by omega) hmn1
    exact Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hden_pos]
  have hcard_real : (badSet.card : ℝ) ≤ ((j₀ + j₀) * m n : ℕ) := Nat.cast_le.mpr hbad_card
  push_cast at hcard_real
  nlinarith [show 0 ≤ (m n : ℝ) * ε by positivity, show (m n : ℝ) ≥ 1 from Nat.one_le_cast.mpr hmn1]

/-- Fixed-`n` Lévy–Prokhorov approximation bound combining root-radius perturbation,
dropping the `q` zero roots, and angular discretization. -/
private lemma levyProkhorovDist_derivativeRoot_le
    {n l q j₀ : ℕ} {m : ℕ → ℕ} (hm_pos : ∀ k, 1 ≤ m k)
    (hm_growth :
      Tendsto (fun k : ℕ ↦ (m k : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) atTop atTop)
    {r : PosOrderedTuple n} {t A η ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hA_nonneg : 0 ≤ A) (hε_pos : 0 < ε)
    (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : q ≤ m n - 1)
    (hj₀_ge3 : 3 ≤ j₀) (hj₀_le_nl : j₀ + 1 ≤ n - l)
    (hj₀_le_floor : (j₀ : ℝ) ≤ (n : ℝ) * (1 - t) * ε / 2)
    (hj₀_le_nl_eps : (j₀ : ℝ) ≤ ((n - l : ℕ) : ℝ) * ε)
    (hdrop_lt : (1 : ℝ) / (((n - l : ℕ) : ℝ)) < η / 4)
    (hmax1 : max ((A + 1) * ε) ε ≤ η / 4)
    (hmax2 : max (2 * Real.pi * (A + 1) / (m n : ℝ)) ε ≤ η / 4)
    (heta : etaSeq m (j₀ + 1) ≤ Real.log (1 + ε))
    (hr_cap : r.1 ⟨n - 1 - j₀, by omega⟩ ≤ A + 1)
    (hfloor_eq : Nat.floor ((n : ℝ) * (m n : ℝ) * t) = l * m n - q)
    (hroots_eq :
      let s := fractionalStepRadii (hm_pos n) r l q hl1 hln hqm
      ((derivative^[Nat.floor ((n : ℝ) * (m n : ℝ) * t)]) (radialPoly n (m n) r.1)).roots =
        Multiset.replicate q 0 +
          Multiset.map (fun p : Fin (n - l) × Fin (m n) ↦
            (s.1 p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m n : ℂ)))
            Finset.univ.val)
    (hs_bounds :
      let s := fractionalStepRadii (hm_pos n) r l q hl1 hln hqm
      ∀ j : Fin (n - l), 3 ≤ j.val →
        Real.exp (-etaSeq m (j.val + 1)) *
          ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩ ≤ s.1 j ∧
        s.1 j ≤ Real.exp (etaSeq m (j.val + 1)) *
          ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩) :
    levyProkhorovDist (derivativeRootEmpiricalMeasure n r (m n) t : Measure ℂ)
      (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ) < 3 * (η / 4) := by
  have hmn1 : 1 ≤ m n := hm_pos n
  have hmn_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  let s := fractionalStepRadii hmn1 r l q hl1 hln hqm
  have hnl_pos : 0 < n - l := by omega
  have hnl_real_pos : (0 : ℝ) < ((n - l : ℕ) : ℝ) := Nat.cast_pos.mpr hnl_pos
  let _ : Nonempty (Fin (n - l)) := ⟨⟨0, hnl_pos⟩⟩
  let _ : Nonempty (Fin (m n)) := ⟨⟨0, by omega⟩⟩
  let p_n := (derivative^[Nat.floor ((n : ℝ) * (m n : ℝ) * t)]) (radialPoly n (m n) r.1)
  have hdeg_p : p_n.natDegree = q + (n - l) * m n := by
    dsimp only [p_n]; rw [(IsAlgClosed.splits _).natDegree_eq_card_roots, hroots_eq]
    simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hdeg_pos : 0 < p_n.natDegree := by
    rw [hdeg_p]; exact Nat.add_pos_right q (Nat.mul_pos hnl_pos (by omega))
  dsimp only [p_n] at hdeg_pos hdeg_p
  have hdeg_rhs_pos : 0 < q + (n - l) * m n := hdeg_p ▸ hdeg_pos
  rw [derivativeRootEmpiricalMeasure_eq_of_pos hdeg_rhs_pos hdeg_p]
  let disc : Fin (n - l) × Fin (m n) → ℂ := fun p ↦
    ((((p.1.val : ℝ) / ((p.1.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨p.1.val + l, by omega⟩ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m n : ℂ))
  let actual : Fin q ⊕ (Fin (n - l) × Fin (m n)) → ℂ :=
    Sum.elim (fun _ : Fin q ↦ (0 : ℂ)) (fun p : Fin (n - l) × Fin (m n) ↦
      (s.1 p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m n : ℂ)))
  let approx : Fin q ⊕ (Fin (n - l) × Fin (m n)) → ℂ := Sum.elim (fun _ : Fin q ↦ (0 : ℂ)) disc
  have hcomp_eq :
      (complexRootEmpiricalMeasure p_n (q + (n - l) * m n) hdeg_rhs_pos hdeg_p : Measure ℂ) =
        (TauCeti.Probability.empiricalMeasureOfFintype actual : Measure ℂ) := by
    congr 1; apply complexRootEmpiricalMeasure_eq_empiricalMeasureOfFintype; rw [hroots_eq]
    refine Multiset.ext.mpr fun z ↦ ?_
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_map, ← Finset.filter_val,
      Finset.card_val, Finset.card_filter, Multiset.count_map, ← Finset.filter_val,
      Finset.card_val, Finset.card_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, actual]; congr 1
    by_cases hz : z = 0 <;> simp [hz, Ne.symm]
  have hd1 := actual_approx_levyProkhorov_le hm_pos hm_growth ht0.le ht1 hA_nonneg hε_pos hl1 hln
    hqm hj₀_ge3 hj₀_le_nl hj₀_le_floor heta hr_cap hfloor_eq hs_bounds
  have hd2_lt : levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype approx : Measure ℂ)
      (TauCeti.Probability.empiricalMeasureOfFintype disc : Measure ℂ) < η / 4 := by
    have hd2 : levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype approx : Measure ℂ)
        (TauCeti.Probability.empiricalMeasureOfFintype disc : Measure ℂ) ≤
        (q : ℝ) / ((q + (n - l) * m n : ℕ) : ℝ) := by
      have h0 := levyProkhorovDist_drop_zero_roots_le q disc
      rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h0
    refine hd2.trans_lt ?_
    have hq_le : (q : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by omega : q ≤ m n)
    have hden_ge : ((n - l : ℕ) : ℝ) * (m n : ℝ) ≤ ((q + (n - l) * m n : ℕ) : ℝ) := by
      push_cast; nlinarith
    have h1 := div_le_div₀ hmn_pos.le hq_le
      (by positivity : (0 : ℝ) < ((n - l : ℕ) : ℝ) * (m n : ℝ)) hden_ge
    have h2 : (m n : ℝ) / (((n - l : ℕ) : ℝ) * (m n : ℝ)) = 1 / ((n - l : ℕ) : ℝ) := by
      field_simp [hmn_pos.ne', hnl_real_pos.ne']
    exact h1.trans_lt (h2 ▸ hdrop_lt)
  have hd3 : levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype disc : Measure ℂ)
      (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ) ≤
      max (2 * Real.pi * (A + 1) / (m n : ℝ)) ε := by
    let sHat : Fin (n - l) → ℝ := fun j ↦
      ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩
    have htail_le :
        (((Finset.univ.filter (fun j : Fin (n - l) ↦ A + 1 < sHat j)).card : ℝ) /
          ((n - l : ℕ) : ℝ)) ≤ ε :=
      card_sHat_gt_div_le ht0 hnl_pos (by omega) hj₀_le_nl_eps hr_cap
    have hsHat_nonneg : ∀ j : Fin (n - l), 0 ≤ sHat j := fun j ↦ by
      have hden : (0 : ℝ) < (j.val : ℝ) + (n : ℝ) * t :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (Nat.cast_pos.mpr (by omega)) ht0)
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le) (r.2.2 _).le
    have hrad_eq :
        (radialApproxMeasure r l (by omega) t : ProbabilityMeasure ℝ) =
          TauCeti.Probability.empiricalMeasureOfFintype sHat := by
      rw [radialApproxMeasure_def]
    rw [hrad_eq]
    exact levyProkhorovDist_polarDiscrete_polarProduct_le (N := n - l) (m := m n) hmn1
      hsHat_nonneg (B_rad := A + 1) (η_tail := ε) (by positivity) htail_le
  rw [hcomp_eq]
  have htri1 := levyProkhorovDist_triangle
    (TauCeti.Probability.empiricalMeasureOfFintype actual : Measure ℂ)
    (TauCeti.Probability.empiricalMeasureOfFintype approx : Measure ℂ)
    (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ)
  have htri2 := levyProkhorovDist_triangle
    (TauCeti.Probability.empiricalMeasureOfFintype approx : Measure ℂ)
    (TauCeti.Probability.empiricalMeasureOfFintype disc : Measure ℂ)
    (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ)
  calc levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype actual : Measure ℂ)
        (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ)
      ≤ levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype actual : Measure ℂ)
          (TauCeti.Probability.empiricalMeasureOfFintype approx : Measure ℂ) +
        (levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype approx : Measure ℂ)
          (TauCeti.Probability.empiricalMeasureOfFintype disc : Measure ℂ) +
         levyProkhorovDist (TauCeti.Probability.empiricalMeasureOfFintype disc : Measure ℂ)
          (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ)) :=
        htri1.trans (add_le_add le_rfl htri2)
    _ < η / 4 + (η / 4 + η / 4) :=
        add_lt_add_of_le_of_lt (hd1.trans hmax1)
          (add_lt_add_of_lt_of_le hd2_lt (hd3.trans hmax2))
    _ = 3 * (η / 4) := by ring

private lemma r_index_cap_of_levyDist_lt
    {n j₀ : ℕ} [Nonempty (Fin n)] (hn_pos : 0 < n) (hj₀_lt : j₀ < n)
    (r : PosOrderedTuple n) {ν₀ : ProbabilityMeasure ℝ} {A t ε : ℝ}
    (hcdf_A1 : cdf (ν₀ : Measure ℝ) A = 1) (ht1 : t < 1) (hε_pos : 0 < ε)
    (hlev : levyDist (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ)
      (ν₀ : Measure ℝ) < min 1 ((1 - t) * ε / 4))
    (hj₀_gt : (n : ℝ) * (1 - t) * ε / 2 < (j₀ : ℝ) + 1) :
    r.1 ⟨n - 1 - j₀, by omega⟩ ≤ A + 1 := by
  by_contra! hgt
  set δ : ℝ := min 1 ((1 - t) * ε / 4)
  set F1 : ℝ := cdf (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ) (A + δ)
  set F2 : ℝ := cdf (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ) (A + 1)
  have hcdf_emp : F2 ≤ (((n - 1 - j₀ : ℕ) : ℝ) / (n : ℝ)) :=
    cdf_empiricalMeasureOfFintype_le_of_lt r ⟨n - 1 - j₀, by omega⟩ hgt
  have hcdf_step : cdf (ν₀ : Measure ℝ) A ≤ F1 + δ :=
    (forall_cdf_of_levyDist_lt hlev A).2
  have hF1_le_F2 : F1 ≤ F2 := monotone_cdf _ (by linarith [min_le_left (1 : ℝ) ((1 - t) * ε / 4)])
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hcast_idx : (((n - 1 - j₀ : ℕ) : ℝ) / (n : ℝ)) = 1 - ((j₀ : ℝ) + 1) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hn_real_pos.ne']; ring
  have hdiv_gt : (1 - t) * ε / 2 < ((j₀ : ℝ) + 1) / (n : ℝ) :=
    (lt_div_iff₀ hn_real_pos).mpr (by linarith)
  have hδ_le : δ ≤ (1 - t) * ε / 4 := min_le_right _ _
  have h1tε : 0 < (1 - t) * ε := mul_pos (sub_pos.mpr ht1) hε_pos
  linarith

private lemma radialApproxMeasure_dite_eq
    {n l lFn : ℕ} (hl_eq : lFn = l) (h2 : l < n)
    (r : PosOrderedTuple n) (t : ℝ) (ν₀ : ProbabilityMeasure ℝ) :
    (if h : lFn < n then radialApproxMeasure r lFn h t else ν₀) =
      radialApproxMeasure r l h2 t := by
  subst hl_eq; split_ifs; rfl

private lemma tendsto_radialPoly_fixed_n_bound
    {n l j₀ : ℕ} [Nonempty (Fin n)] {m : ℕ → ℕ} (hm_pos : ∀ k, 1 ≤ m k)
    (hm_growth :
      Tendsto (fun k : ℕ ↦ (m k : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) atTop atTop)
    {ν₀ : ProbabilityMeasure ℝ} (r : PosOrderedTuple n) {t A η ε C : ℝ}
    (hA0 : 0 < A) (ht0 : 0 < t) (ht1 : t < 1)
    (hAC : A + 1 ≤ C) (h1C : 1 ≤ C)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1 / 20) (hCε : C * ε ≤ η / 4)
    (hcdf_A1 : cdf (ν₀ : Measure ℝ) A = 1)
    (h6t : (6 : ℝ) / (1 - t) < (n : ℝ))
    (h8ε : (8 : ℝ) / ((1 - t) * ε) < (n : ℝ))
    (hlev : levyDist (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ)
      (ν₀ : Measure ℝ) < min 1 ((1 - t) * ε / 4))
    (hj₀_def : j₀ = Nat.floor ((n : ℝ) * (1 - t) * ε / 2))
    (heta : etaSeq m (j₀ + 1) ≤ Real.log (1 + ε))
    (hang : 2 * Real.pi * (A + 1) / (m n : ℝ) ≤ ε)
    (hdrop_l : (1 : ℝ) / (((n - l : ℕ) : ℝ)) < η / 4)
    (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hl_hi : (l : ℝ) ≤ (n : ℝ) * t + 1)
    {q : ℕ} (hqm : q ≤ m n - 1)
    (hfloor_eq : Nat.floor ((n : ℝ) * (m n : ℝ) * t) = l * m n - q)
    (hroots_eq :
      let s := fractionalStepRadii (hm_pos n) r l q hl1 hln hqm
      ((derivative^[Nat.floor ((n : ℝ) * (m n : ℝ) * t)]) (radialPoly n (m n) r.1)).roots =
        Multiset.replicate q 0 +
          Multiset.map (fun p : Fin (n - l) × Fin (m n) ↦
            (s.1 p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m n : ℂ)))
            Finset.univ.val)
    (hs_bounds :
      let s := fractionalStepRadii (hm_pos n) r l q hl1 hln hqm
      ∀ j : Fin (n - l), 3 ≤ j.val →
        Real.exp (-etaSeq m (j.val + 1)) *
          ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩ ≤ s.1 j ∧
        s.1 j ≤ Real.exp (etaSeq m (j.val + 1)) *
          ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩)
    (hlp_lt : levyProkhorovDist
      (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ)
      (limitingPolarLaw ν₀ ht1 : Measure ℂ) < η / 4) :
    dist (levyProkhorovDist (derivativeRootEmpiricalMeasure n r (m n) t : Measure ℂ)
      (limitingPolarLaw ν₀ ht1 : Measure ℂ)) 0 < η := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h6 : 6 < (n : ℝ) * (1 - t) := (div_lt_iff₀ h1t).mp h6t
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) h6t
  have hn_nat_pos : 0 < n := Nat.cast_pos.mp hn_pos
  have hj₀_ge3 : 3 ≤ j₀ := by
    have h1 : 8 < (n : ℝ) * ((1 - t) * ε) := (div_lt_iff₀ (by positivity)).mp h8ε
    have hfl := Nat.lt_floor_add_one ((n : ℝ) * (1 - t) * ε / 2)
    rw [← hj₀_def] at hfl
    exact_mod_cast (show (3 : ℝ) ≤ (j₀ : ℝ) by linarith)
  have hj₀_le_floor : (j₀ : ℝ) ≤ (n : ℝ) * (1 - t) * ε / 2 := by
    rw [hj₀_def]; exact Nat.floor_le (by positivity)
  have hj₀_le_nl : j₀ + 1 ≤ n - l := by
    have hj₀_lt : (j₀ : ℝ) ≤ (n : ℝ) * (1 - t) * (1 / 40) := by
      have hmul := mul_le_mul_of_nonneg_left hε_le1 (by positivity : 0 ≤ (n : ℝ) * (1 - t))
      linarith
    have hcast : ((j₀ + 1 + l : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
    have hnat : j₀ + 1 + l ≤ n := Nat.cast_le.mp hcast; omega
  have hj₀_le_nl_eps : (j₀ : ℝ) ≤ ((n - l : ℕ) : ℝ) * ε := by
    rw [Nat.cast_sub (by omega)]
    have hsub_ge : (n : ℝ) * (1 - t) / 2 ≤ (n : ℝ) - (l : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsub_ge hε_pos.le
    linarith [show (n : ℝ) * (1 - t) / 2 * ε = (n : ℝ) * (1 - t) * ε / 2 by ring]
  have hj₀_gt : (n : ℝ) * (1 - t) * ε / 2 < (j₀ : ℝ) + 1 := by
    rw [hj₀_def]; exact Nat.lt_floor_add_one _
  have hr_cap : r.1 ⟨n - 1 - j₀, by omega⟩ ≤ A + 1 :=
    r_index_cap_of_levyDist_lt hn_nat_pos (by omega) r hcdf_A1 ht1 hε_pos hlev hj₀_gt
  have hmax1 : max ((A + 1) * ε) ε ≤ η / 4 := max_le
    (le_trans (mul_le_mul_of_nonneg_right hAC hε_pos.le) hCε)
    (le_trans (le_mul_of_one_le_left hε_pos.le h1C) hCε)
  have hmax2 : max (2 * Real.pi * (A + 1) / (m n : ℝ)) ε ≤ η / 4 := max_le
    (by have h1 : (A + 1) * ε ≤ C * ε := mul_le_mul_of_nonneg_right hAC hε_pos.le
        have h2 : ε ≤ C * ε := le_mul_of_one_le_left hε_pos.le h1C
        linarith)
    (le_trans (le_mul_of_one_le_left hε_pos.le h1C) hCε)
  have hmain_lt : levyProkhorovDist (derivativeRootEmpiricalMeasure n r (m n) t : Measure ℂ)
      (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ) < 3 * (η / 4) :=
    levyProkhorovDist_derivativeRoot_le hm_pos hm_growth ht0 ht1 hA0.le hε_pos
      hl1 hln hqm hj₀_ge3 hj₀_le_nl hj₀_le_floor hj₀_le_nl_eps hdrop_l hmax1 hmax2 heta hr_cap
      hfloor_eq hroots_eq hs_bounds
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (show 0 ≤ levyProkhorovDist _ _ from ENNReal.toReal_nonneg)]
  calc levyProkhorovDist (derivativeRootEmpiricalMeasure n r (m n) t : Measure ℂ)
        (limitingPolarLaw ν₀ ht1 : Measure ℂ)
      ≤ levyProkhorovDist (derivativeRootEmpiricalMeasure n r (m n) t : Measure ℂ)
          (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ) +
        levyProkhorovDist
          (polarProductMeasure (radialApproxMeasure r l (by omega) t) : Measure ℂ)
          (limitingPolarLaw ν₀ ht1 : Measure ℂ) := levyProkhorovDist_triangle _ _ _
    _ < 3 * (η / 4) + η / 4 := add_lt_add hmain_lt hlp_lt
    _ = η := by ring

/-- **Theorem 4.1 Part 1** (`\label{main}`, lines 436–457 of `Dynamicsofrootsets.tex`):
if $\nu_0$ is a probability measure on $\mathbb{R}_+$ with compact support,
$(r_j^{(n)})_{1 \le j \le n}$ is an increasing sequence of positive radii whose empirical
measure converges weakly to $\nu_0$, $(m_n)$ satisfies $m_n / (n \log n) \to \infty$, and
$t \in (0, 1)$, then the empirical measure of the complex roots of
$P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ converges weakly in `ProbabilityMeasure ℂ` to
$\mu_t = \nu_t \otimes \mathrm{unif}$. -/
theorem tendsto_radialPoly_derivative_empiricalMeasure
    {ν₀ : ProbabilityMeasure ℝ} (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0)
    {A : ℝ} (hA0 : 0 < A) (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    {r : ∀ n, PosOrderedTuple n}
    (hr : Tendsto (fun n : ℕ ↦ TauCeti.Probability.empiricalMeasureOfFintype (r (n + 1)).1)
      atTop (𝓝 ν₀))
    {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun n : ℕ ↦ derivativeRootEmpiricalMeasure n (r n) (m n) t)
      atTop (𝓝 (limitingPolarLaw ν₀ ht1)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let empR : ℕ → ProbabilityMeasure ℝ := fun n ↦
    if h : 0 < n then
      let _ : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
      TauCeti.Probability.empiricalMeasureOfFintype (r n).1
    else ν₀
  have hempR_tendsto : Tendsto empR atTop (𝓝 ν₀) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hr.congr fun n ↦ by simp only [empR, Nat.succ_pos, ↓reduceDIte]
  have hlevy_r : Tendsto (fun n : ℕ ↦ levyDist (empR n : Measure ℝ) (ν₀ : Measure ℝ))
      atTop (𝓝 0) := (tendsto_probabilityMeasure_iff_tendsto_levyDist empR ν₀).mp hempR_tendsto
  have hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro B
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hm_growth (max 1 B)
    refine ⟨max 4 N₁, fun n hn ↦ ?_⟩
    have hn4 : 4 ≤ n := le_of_max_le_left hn
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at hhalf; simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
      have hexp1 : Real.exp 1 ≤ 4 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) :=
            Real.log_le_log (Real.exp_pos 1) (hexp1.trans (by exact_mod_cast hn4))
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hden_ge1 : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have hB := (le_max_right 1 B).trans (hN₁ n (le_of_max_le_right hn))
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * Real.log (n : ℝ))).mp hB
    nlinarith [show (0 : ℝ) ≤ (m n : ℝ) from Nat.cast_nonneg _]
  obtain ⟨N₀, hN₀⟩ := exists_asymptotic_derivative_roots hm_pos hm_growth r ht0 ht1
  let lSeq : ℕ → ℕ := fun n ↦ if h : N₀ ≤ n then (hN₀ n h).choose else Nat.floor ((n : ℝ) * t)
  have hl_props : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * t - 1 ≤ (lSeq n : ℝ) ∧ (lSeq n : ℝ) ≤ (n : ℝ) * t + 1 ∧ lSeq n + 1 ≤ n := by
    filter_upwards [eventually_ge_atTop N₀] with n hn; simp only [lSeq, hn, ↓reduceDIte]
    obtain ⟨_, _, hln, _, hlo, hhi, _⟩ := (hN₀ n hn).choose_spec; exact ⟨hlo, hhi, hln⟩
  have hrad_conv : Tendsto (fun n : ℕ ↦
      if h : lSeq n < n then radialApproxMeasure (r n) (lSeq n) h t else ν₀)
      atTop (𝓝 (limitingRadialLaw ν₀ ht1)) :=
    tendsto_radialApproxMeasure_limitingRadialLaw hr ht0 ht1
      (hl_props.mono fun _ h ↦ h.1) (hl_props.mono fun _ h ↦ h.2.1) (hl_props.mono fun _ h ↦ h.2.2)
  have hpolar_conv : Tendsto (fun n : ℕ ↦
      polarProductMeasure (if h : lSeq n < n then radialApproxMeasure (r n) (lSeq n) h t else ν₀))
      atTop (𝓝 (limitingPolarLaw ν₀ ht1)) := by
    rw [limitingPolarLaw_def]; exact tendsto_polarProductMeasure hrad_conv
  have hLP_lim : Tendsto (fun n : ℕ ↦ levyProkhorovDist
      (polarProductMeasure
        (if h : lSeq n < n then radialApproxMeasure (r n) (lSeq n) h t else ν₀) : Measure ℂ)
      (limitingPolarLaw ν₀ ht1 : Measure ℂ)) atTop (𝓝 0) := by
    have hhomeo := (LevyProkhorov.probabilityMeasureHomeomorph.continuous.tendsto
      (limitingPolarLaw ν₀ ht1)).comp hpolar_conv
    rwa [tendsto_iff_dist_tendsto_zero] at hhomeo
  suffices hdist_zero : Tendsto (fun n : ℕ ↦
      levyProkhorovDist (derivativeRootEmpiricalMeasure n (r n) (m n) t : Measure ℂ)
        (limitingPolarLaw ν₀ ht1 : Measure ℂ)) atTop (𝓝 0) by
    have hback := (LevyProkhorov.probabilityMeasureHomeomorph.symm.continuous.tendsto
      (LevyProkhorov.probabilityMeasureHomeomorph (limitingPolarLaw ν₀ ht1))).comp
      (tendsto_iff_dist_tendsto_zero.mpr hdist_zero)
    exact hback.congr fun _ ↦ Homeomorph.symm_apply_apply _ _
  rw [Metric.tendsto_atTop]; intro η hη
  set C : ℝ := max (A + 1) 4
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hAC : A + 1 ≤ C := le_max_left _ _
  have h1C : 1 ≤ C := le_trans (by norm_num) (le_max_right _ _)
  set ε : ℝ := min (1 / 20) (η / (4 * C))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε_le1 : ε ≤ 1 / 20 := min_le_left _ _
  have hCε : C * ε ≤ η / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (show ε ≤ η / (4 * C) from min_le_right _ _) hC_pos.le
    have h2 : C * (η / (4 * C)) = η / 4 := by field_simp [hC_pos.ne']
    linarith
  have hcdf_A1 : cdf (ν₀ : Measure ℝ) A = 1 := by
    have hIcc_sub : (ν₀ : Measure ℝ) (Set.Icc 0 A) = 1 := by
      have hcompl : (Set.Icc 0 A)ᶜ = Set.Iio 0 ∪ Set.Ioi A := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
          Set.mem_Iio, Set.mem_Ioi]
        refine ⟨fun h ↦ ?_, by rintro (hx | hx) h0 <;> linarith⟩
        rcases lt_or_ge x 0 with hx0 | hx0
        · exact Or.inl hx0
        · exact Or.inr (h hx0)
      have hzero : (ν₀ : Measure ℝ) (Set.Icc 0 A)ᶜ = 0 := by
        rw [hcompl]; exact measure_union_null hsupp0 hsuppA
      have htot :=
        measure_add_measure_compl (μ := (ν₀ : Measure ℝ)) (s := Set.Icc 0 A) measurableSet_Icc
      rw [hzero, add_zero, measure_univ] at htot; exact htot
    have hIic_sub : (ν₀ : Measure ℝ) (Set.Iic A) = 1 :=
      le_antisymm (prob_le_one) (hIcc_sub ▸ measure_mono Set.Icc_subset_Iic_self)
    rw [cdf_eq_real, Measure.real_def, hIic_sub, ENNReal.toReal_one]
  have hgt_real : ∀ C₀ : ℝ, ∀ᶠ n : ℕ in atTop, C₀ < (n : ℝ) := fun C₀ ↦
    (eventually_gt_atTop (Nat.ceil C₀ + 1)).mono fun n hn ↦
      lt_of_le_of_lt (Nat.le_ceil C₀) (by exact_mod_cast (by omega : Nat.ceil C₀ < n))
  have heta_ev : ∀ᶠ n : ℕ in atTop,
      etaSeq m (Nat.floor ((n : ℝ) * (1 - t) * ε / 2) + 1) ≤ Real.log (1 + ε) := by
    obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp (tendsto_etaSeq_zero hm_pos hm_growth)
      (Real.log (1 + ε)) (Real.log_pos (by linarith))
    filter_upwards [hgt_real ((2 * (J₀ : ℝ)) / ((1 - t) * ε))] with n hceil
    have hj0_ge : J₀ ≤ Nat.floor ((n : ℝ) * (1 - t) * ε / 2) + 1 := by
      have hmul := ((div_lt_iff₀ (by positivity)).mp hceil).le
      have hfl := Nat.lt_floor_add_one ((n : ℝ) * (1 - t) * ε / 2)
      have hlt : (J₀ : ℝ) ≤ ((Nat.floor ((n : ℝ) * (1 - t) * ε / 2) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hlt
    have hdist := hJ₀ (Nat.floor ((n : ℝ) * (1 - t) * ε / 2) + 1) hj0_ge
    rw [Real.dist_eq, sub_zero] at hdist; exact (le_abs_self _).trans hdist.le
  have hang_ev : ∀ᶠ n : ℕ in atTop, 2 * Real.pi * (A + 1) / (m n : ℝ) ≤ ε :=
    (Filter.tendsto_atTop.mp hm_tendsto (2 * Real.pi * (A + 1) / ε)).mono fun n hn ↦ by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (hm_pos n))]
      have hmul := (div_le_iff₀ hε_pos).mp hn; linarith
  have hlevy_ev : ∀ᶠ n : ℕ in atTop,
      levyDist (empR n : Measure ℝ) (ν₀ : Measure ℝ) < min 1 ((1 - t) * ε / 4) := by
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hlevy_r (min 1 ((1 - t) * ε / 4))
      (lt_min zero_lt_one (by positivity))
    exact eventually_atTop.mpr ⟨N₃, fun n hn ↦ by
      have hd := hN₃ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (levyDist_nonneg _ _)] at hd⟩
  have hLP_ev : ∀ᶠ n : ℕ in atTop, levyProkhorovDist
      (polarProductMeasure
        (if h : lSeq n < n then radialApproxMeasure (r n) (lSeq n) h t else ν₀) : Measure ℂ)
      (limitingPolarLaw ν₀ ht1 : Measure ℂ) < η / 4 := by
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hLP_lim (η / 4) (by positivity)
    exact eventually_atTop.mpr ⟨N₂, fun n hn ↦ by
      have hd := hN₂ n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (show 0 ≤ levyProkhorovDist _ _ from ENNReal.toReal_nonneg)] at hd⟩
  have hev_all : ∀ᶠ n : ℕ in atTop,
      N₀ ≤ n ∧ (6 : ℝ) / (1 - t) < (n : ℝ) ∧ (8 : ℝ) / ((1 - t) * ε) < (n : ℝ) ∧
      (8 : ℝ) / (η * (1 - t)) < (n : ℝ) ∧ lSeq n + 1 ≤ n ∧
      etaSeq m (Nat.floor ((n : ℝ) * (1 - t) * ε / 2) + 1) ≤ Real.log (1 + ε) ∧
      2 * Real.pi * (A + 1) / (m n : ℝ) ≤ ε ∧
      levyDist (empR n : Measure ℝ) (ν₀ : Measure ℝ) < min 1 ((1 - t) * ε / 4) ∧
      levyProkhorovDist
        (polarProductMeasure
          (if h : lSeq n < n then radialApproxMeasure (r n) (lSeq n) h t else ν₀) : Measure ℂ)
        (limitingPolarLaw ν₀ ht1 : Measure ℂ) < η / 4 := by
    filter_upwards [eventually_ge_atTop N₀, hgt_real (6 / (1 - t)),
      hgt_real (8 / ((1 - t) * ε)), hgt_real (8 / (η * (1 - t))), hl_props, heta_ev, hang_ev,
      hlevy_ev, hLP_ev] with n hN0 h6t h8ε h8η ⟨_, _, hl_ln⟩ heta hang hlev hlp
    exact ⟨hN0, h6t, h8ε, h8η, hl_ln, heta, hang, hlev, hlp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hN0, h6t, h8ε, h8η, _, heta, hang, hlev, hlp_lt⟩ := hN n hn
  have h6 : 6 < (n : ℝ) * (1 - t) := (div_lt_iff₀ h1t).mp h6t
  have hn_nat_pos : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) h6t)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_nat_pos⟩⟩
  have hempR_eq : (empR n : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (r n).1 : Measure ℝ) := by
    simp only [empR, hn_nat_pos, ↓reduceDIte]
  rw [hempR_eq] at hlev
  set l : ℕ := (hN₀ n hN0).choose
  have hlSeq_eq : lSeq n = l := by dsimp only [lSeq]; split_ifs; rfl
  obtain ⟨q, hl1, hln, hqm, _, hl_hi, hfloor_eq, hroots_eq, hs_bounds⟩ :=
    (hN₀ n hN0).choose_spec
  have hdrop_l : (1 : ℝ) / (((n - l : ℕ) : ℝ)) < η / 4 := by
    have hnl_pos : (0 : ℝ) < ((n - l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hnl_pos, Nat.cast_sub (by omega)]
    have h8 : 8 < (n : ℝ) * (η * (1 - t)) := (div_lt_iff₀ (by positivity)).mp h8η
    have hsub_ge : (n : ℝ) * (1 - t) / 2 < (n : ℝ) - (l : ℝ) := by linarith
    have hmul_lt := mul_lt_mul_of_pos_left hsub_ge hη
    rw [show η * ((n : ℝ) * (1 - t) / 2) = (n : ℝ) * (η * (1 - t)) / 2 by ring] at hmul_lt
    linarith
  have hrad_eq := radialApproxMeasure_dite_eq hlSeq_eq (by omega : l < n) (r n) t ν₀
  rw [hrad_eq] at hlp_lt
  exact tendsto_radialPoly_fixed_n_bound hm_pos hm_growth (r n) hA0 ht0 ht1 hAC h1C
    hε_pos hε_le1 hCε hcdf_A1 h6t h8ε hlev rfl heta hang hdrop_l hl1 hln hl_hi hqm
    hfloor_eq hroots_eq hs_bounds hlp_lt

/-- Direct `complexRootEmpiricalMeasure` form of **Theorem 4.1 Part 1** indexed by `n + 1`
(so `1 ≤ n + 1` holds unconditionally for all `n : ℕ`). -/
theorem tendsto_radialPoly_derivative_complexRootEmpiricalMeasure
    {ν₀ : ProbabilityMeasure ℝ} (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0)
    {A : ℝ} (hA0 : 0 < A) (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    {r : ∀ n, PosOrderedTuple n}
    (hr : Tendsto (fun n : ℕ ↦ TauCeti.Probability.empiricalMeasureOfFintype (r (n + 1)).1)
      atTop (𝓝 ν₀))
    {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun n : ℕ ↦ complexRootEmpiricalMeasure
      ((derivative^[Nat.floor (((n + 1 : ℕ) : ℝ) * (m (n + 1) : ℝ) * t)])
        (radialPoly (n + 1) (m (n + 1)) (r (n + 1)).1))
      ((derivative^[Nat.floor (((n + 1 : ℕ) : ℝ) * (m (n + 1) : ℝ) * t)])
        (radialPoly (n + 1) (m (n + 1)) (r (n + 1)).1)).natDegree
      (natDegree_iterate_derivative_radialPoly_pos (Nat.succ_pos n) (hm_pos (n + 1))
        ht0.le ht1 (r (n + 1))) rfl)
      atTop (𝓝 (limitingPolarLaw ν₀ ht1)) := by
  have hmain :=
    tendsto_radialPoly_derivative_empiricalMeasure hsupp0 hA0 hsuppA hr hm_pos hm_growth ht0 ht1
  rw [← tendsto_add_atTop_iff_nat 1] at hmain
  exact hmain.congr fun n ↦ derivativeRootEmpiricalMeasure_eq_complexRootEmpiricalMeasure
    (Nat.succ_pos n) (hm_pos (n + 1)) ht0.le ht1 (r (n + 1))

/-- **Theorem 4.1 Part 1** (`\label{main}`) stated directly with topological compact support
`IsCompact (MeasureTheory.Measure.support (ν₀ : Measure ℝ))`. -/
theorem tendsto_radialPoly_derivative_empiricalMeasure_of_isCompact_support
    {ν₀ : ProbabilityMeasure ℝ} (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0)
    (hcompact : IsCompact (MeasureTheory.Measure.support (ν₀ : Measure ℝ)))
    {r : ∀ n, PosOrderedTuple n}
    (hr : Tendsto (fun n : ℕ ↦ TauCeti.Probability.empiricalMeasureOfFintype (r (n + 1)).1)
      atTop (𝓝 ν₀))
    {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun n : ℕ ↦ derivativeRootEmpiricalMeasure n (r n) (m n) t)
      atTop (𝓝 (limitingPolarLaw ν₀ ht1)) := by
  obtain ⟨M, hM⟩ := hcompact.bddAbove; let A : ℝ := max 1 M
  have hsub : Set.Ioi A ⊆ ((ν₀ : Measure ℝ).support)ᶜ := fun x hx hmem ↦ by
    have := hM hmem; have := le_max_right 1 M; have : A < x := hx; linarith
  exact tendsto_radialPoly_derivative_empiricalMeasure hsupp0
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 M)) (measure_mono_null hsub
      (Measure.measure_compl_support : (ν₀ : Measure ℝ) (Measure.support (ν₀ : Measure ℝ))ᶜ = 0))
    hr hm_pos hm_growth ht0 ht1

end MainTheoremPart1
end Papers.arxiv_2506_06263
