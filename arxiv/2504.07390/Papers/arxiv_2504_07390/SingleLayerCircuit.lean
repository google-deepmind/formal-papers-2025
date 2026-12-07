module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07390.SubsystemEmbedding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Single-Layer-Connected Random Circuits (Theorem 1 and Appendix A)

This file formalizes the single-layer-connected random circuit results of Yada, Suzuki, Mitsuhashi,
and Yoshioka (`arXiv:2504.07390`, `main.tex` lines 195–229 and
Appendix A `app:1D_local`, lines 338–382):

* `weighted_sum_mul_conjTranspose_le`: operator Cauchy–Schwarz inequality for convex combinations
  of matrices (`main.tex` line 366).
* `singleLayerMixture`, `singleLayerHaarMixture`, `singleLayerMinLocalGap`: general single-layer
  random circuits formed by sampling a pairwise-disjoint parallel gate layer according to a finite
  probability distribution (covering 1D local, 1D parallel, all-to-all, and general-connectivity
  circuits).
* `singleLayer_spectralGap_ge`: Eq. (4) (`eq:spectral_gap_single_layer`, `main.tex` L209–212),
  `\Delta_\nu^{(t)} \ge (\Delta_{\mathrm{loc},\nu}^{(t)} / 2) \Delta_{\nu^{\mathrm{H}}}^{(t)}`.
* `singleLayerHaarDepth` and `single_layer_connected_depth`: Eq. (3)
  (`eq:depth_single_layer_connected_Haar`, L202–205) and **Theorem 1**
  (`thm:single_layer_connected_depth`, L220–226).
* `timeVaryingSingleLayerAvgGap`, `timeVarying_single_layer_connected_depth`, and
  `timeVarying_local1D_depth`: time-varying-layer generalizations of Theorem 1 in terms of the
  time-averaged local spectral gap.
* `local1DEnsemble`, `local1DHaarEnsemble`, `local1D_momentOp_mul_conjTranspose_le` (Eq. 11,
  `eq:1d_local_mom_op_bound`), `local1D_one_sub_spectralGap_sq_le` (Eq. 12,
  `eq:1d_local_spectral_gap_prf`), and **Proposition 1** (`local1D_spectralGap_ge`,
  `prop:local_gap`, Eq. 10, L348–382).
-/

public section

open Matrix MeasureTheory
open scoped MeasureTheory

namespace Papers.arxiv_2504_07390

section OperatorCauchySchwarz

/-- Operator Cauchy–Schwarz inequality for finite convex combinations of matrices (`main.tex`
line 366): if `w_a \ge 0` and `\sum_{a \in s} w_a = 1`, then
`(\sum w_a A_a)(\sum w_a A_a)^\dagger \le \sum w_a A_a A_a^\dagger`. -/
lemma weighted_sum_mul_conjTranspose_le {α n : Type*} [Fintype n]
    (s : Finset α) (w : α → ℝ) (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1)
    (A : α → Matrix n n ℂ) :
    open scoped MatrixOrder in
    (∑ a ∈ s, (w a : ℂ) • A a) * (∑ a ∈ s, (w a : ℂ) • A a)ᴴ ≤
      ∑ a ∈ s, (w a : ℂ) • (A a * (A a)ᴴ) := by
  open scoped MatrixOrder ComplexOrder in
  set M := ∑ a ∈ s, (w a : ℂ) • A a
  rw [Matrix.le_iff]
  have hM_star : Mᴴ = ∑ a ∈ s, (w a : ℂ) • (A a)ᴴ := by
    simp [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  have hsum_w : (∑ a ∈ s, (w a : ℂ)) = 1 := by exact_mod_cast hw1
  have hdiff : ∑ a ∈ s, (w a : ℂ) • (A a * (A a)ᴴ) - M * Mᴴ =
      ∑ a ∈ s, (w a : ℂ) • ((A a - M) * (A a - M)ᴴ) := by
    have hexp : ∀ a, (w a : ℂ) • ((A a - M) * (A a - M)ᴴ) =
        (w a : ℂ) • (A a * (A a)ᴴ) - (w a : ℂ) • (A a * Mᴴ) -
          (w a : ℂ) • (M * (A a)ᴴ) + (w a : ℂ) • (M * Mᴴ) := fun a ↦ by
      rw [Matrix.conjTranspose_sub, sub_mul, mul_sub, mul_sub, smul_sub, smul_sub, smul_sub]
      abel
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ a ∈ s, (w a : ℂ) • (A a * Mᴴ) = M * Mᴴ := by
      simp_rw [← smul_mul_assoc, ← Finset.sum_mul]
      rfl
    have h2 : ∑ a ∈ s, (w a : ℂ) • (M * (A a)ᴴ) = M * Mᴴ := by
      simp_rw [← mul_smul_comm, ← Finset.mul_sum, ← hM_star]
    have h3 : ∑ a ∈ s, (w a : ℂ) • (M * Mᴴ) = M * Mᴴ := by
      rw [← Finset.sum_smul, hsum_w, one_smul]
    rw [h1, h2, h3]
    abel
  rw [hdiff]
  classical
  refine Finset.induction_on s ?_ ?_ hw0
  · intro _
    simp only [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  · intro a s' ha ih hw0'
    rw [Finset.sum_insert ha]
    have hterm : ((w a : ℂ) • ((A a - M) * (A a - M)ᴴ)).PosSemidef :=
      (Matrix.posSemidef_self_mul_conjTranspose (A a - M)).smul
        (by exact_mod_cast hw0' a (Finset.mem_insert_self a s'))
    exact hterm.add (ih fun b hb ↦ hw0' b (Finset.mem_insert_of_mem hb))

end OperatorCauchySchwarz

section SingleLayerConnected

/-- Minimum local spectral gap across all gates in a single parallel layer (defaulting to `1` on
an empty layer, which acts as the identity and has zero residual). -/
noncomputable def layerMinLocalGap {S : Type*} {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) (t : ℕ) : ℝ :=
  layer.foldr (fun g acc ↦ min (spectralGap g.dist t) acc) 1

lemma layerMinLocalGap_nil {S : Type*} {d k : ℕ} (t : ℕ) :
    layerMinLocalGap ([] : List (PlacedEnsemble S d k)) t = 1 := by
  rfl

lemma layerMinLocalGap_cons {S : Type*} {d k : ℕ}
    (g : PlacedEnsemble S d k) (rest : List (PlacedEnsemble S d k)) (t : ℕ) :
    layerMinLocalGap (g :: rest) t = min (spectralGap g.dist t) (layerMinLocalGap rest t) := by rfl

lemma layerMinLocalGap_nonneg {S : Type*} {d k : ℕ}
    {layer : List (PlacedEnsemble S d k)} (hprob : IsProbLayer layer) (t : ℕ) :
    0 ≤ layerMinLocalGap layer t := by
  induction layer with
  | nil => simp [layerMinLocalGap_nil]
  | cons g rest ih =>
    rw [layerMinLocalGap_cons]
    have hprob' := (isProbLayer_iff _).mp hprob
    have : IsProbabilityMeasure g.dist := hprob' g List.mem_cons_self
    exact le_min (spectralGap_nonneg g.dist t)
      (ih ((isProbLayer_iff _).mpr fun x hx ↦ hprob' x (List.mem_cons_of_mem _ hx)))

lemma layerMinLocalGap_le_one {S : Type*} {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) (t : ℕ) :
    layerMinLocalGap layer t ≤ 1 := by
  induction layer with
  | nil => simp [layerMinLocalGap_nil]
  | cons g rest ih =>
    rw [layerMinLocalGap_cons]
    exact min_le_of_right_le ih

lemma layerMinLocalGap_le_of_mem {S : Type*} {d k : ℕ}
    {layer : List (PlacedEnsemble S d k)} {g : PlacedEnsemble S d k}
    (hg : g ∈ layer) (t : ℕ) :
    layerMinLocalGap layer t ≤ spectralGap g.dist t := by
  induction layer with
  | nil => cases hg
  | cons g₀ rest ih =>
    rw [layerMinLocalGap_cons]
    rcases List.mem_cons.mp hg with rfl | htail
    · exact min_le_left _ _
    · exact min_le_of_right_le (ih htail)

lemma layerMinLocalGap_singleton {S : Type*} {d k : ℕ}
    (g : PlacedEnsemble S d k) (t : ℕ) :
    layerMinLocalGap [g] t = spectralGap g.dist t := by
  rw [layerMinLocalGap_cons, layerMinLocalGap_nil]
  exact min_eq_left (spectralGap_le_one g.dist t)

/-- Minimum local spectral gap `\Delta_{\mathrm{loc},\nu}^{(t)}` over a finite family of parallel
layers `a ∈ s`. -/
noncomputable def singleLayerMinLocalGap {α S : Type*} {d k : ℕ}
    (s : Finset α) (layers : α → List (PlacedEnsemble S d k)) (t : ℕ) : ℝ :=
  if h : s.Nonempty then s.inf' h (fun a ↦ layerMinLocalGap (layers a) t) else 1

lemma singleLayerMinLocalGap_eq_inf' {α S : Type*} {d k : ℕ}
    {s : Finset α} (hs : s.Nonempty) (layers : α → List (PlacedEnsemble S d k)) (t : ℕ) :
    singleLayerMinLocalGap s layers t = s.inf' hs (fun a ↦ layerMinLocalGap (layers a) t) := by
  simp [singleLayerMinLocalGap, hs]

lemma singleLayerMinLocalGap_nonneg {α S : Type*} {d k : ℕ}
    (s : Finset α) (layers : α → List (PlacedEnsemble S d k))
    (hprob : ∀ a ∈ s, IsProbLayer (layers a)) (t : ℕ) :
    0 ≤ singleLayerMinLocalGap s layers t := by
  unfold singleLayerMinLocalGap
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr fun a ha ↦ layerMinLocalGap_nonneg (hprob a ha) t
  · norm_num

lemma singleLayerMinLocalGap_le_one {α S : Type*} {d k : ℕ}
    (s : Finset α) (layers : α → List (PlacedEnsemble S d k)) (t : ℕ) :
    singleLayerMinLocalGap s layers t ≤ 1 := by
  unfold singleLayerMinLocalGap
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact le_trans (Finset.inf'_le _ ha) (layerMinLocalGap_le_one (layers a) t)
  · rfl

lemma singleLayerMinLocalGap_le_of_mem {α S : Type*} {d k : ℕ}
    (s : Finset α) (layers : α → List (PlacedEnsemble S d k)) (t : ℕ)
    {a : α} (ha : a ∈ s) {g : PlacedEnsemble S d k} (hg : g ∈ layers a) :
    singleLayerMinLocalGap s layers t ≤ spectralGap g.dist t := by
  have hs : s.Nonempty := ⟨a, ha⟩
  simp only [singleLayerMinLocalGap, hs, ↓reduceDIte]
  exact le_trans (Finset.inf'_le _ ha) (layerMinLocalGap_le_of_mem hg t)

/-- Unitary ensemble of a single layer in a single-layer-connected random circuit: pick a parallel
layer `layers a` with probability `w a` and apply its disjoint local gates. -/
noncomputable def singleLayerMixture {α S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k)) :
    Measure (Matrix.unitaryGroup (S → Fin d) ℂ) :=
  ∑ a ∈ s, ENNReal.ofReal (w a) • layerMeasure (layers a)

/-- Corresponding Haar single-layer-connected ensemble `\nu^{\mathrm{H}}`, obtained by replacing
every local gate ensemble with the local Haar probability measure. -/
noncomputable def singleLayerHaarMixture {α S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k)) :
    Measure (Matrix.unitaryGroup (S → Fin d) ℂ) :=
  ∑ a ∈ s, ENNReal.ofReal (w a) • layerHaarMeasure (layers a)

private lemma finset_sum_measure_univ {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (μ : α → Measure β) :
    (∑ a ∈ s, μ a) Set.univ = ∑ a ∈ s, μ a Set.univ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s' ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

lemma isProbabilityMeasure_singleLayerMixture {α S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1)
    (hprob : ∀ a ∈ s, IsProbLayer (layers a)) :
    IsProbabilityMeasure (singleLayerMixture s w layers) := by
  refine ⟨?_⟩
  rw [singleLayerMixture, finset_sum_measure_univ]
  have h1 : ∀ a ∈ s, (ENNReal.ofReal (w a) • layerMeasure (layers a)) Set.univ =
      ENNReal.ofReal (w a) := by
    intro a ha
    have : IsProbabilityMeasure (layerMeasure (layers a)) :=
      isProbabilityMeasure_layerMeasure (hprob a ha)
    simp
  rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]

lemma isProbabilityMeasure_singleLayerHaarMixture {α S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1) :
    IsProbabilityMeasure (singleLayerHaarMixture s w layers) := by
  refine ⟨?_⟩
  rw [singleLayerHaarMixture, finset_sum_measure_univ]
  have h1 : ∀ a ∈ s, (ENNReal.ofReal (w a) • layerHaarMeasure (layers a)) Set.univ =
      ENNReal.ofReal (w a) := by
    intro a _
    have : IsProbabilityMeasure (layerHaarMeasure (layers a)) :=
      isProbabilityMeasure_layerHaarMeasure (layers a)
    simp
  rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]

lemma momentOp_singleLayerMixture {α S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hprob : ∀ a ∈ s, IsProbLayer (layers a)) (t : ℕ) :
    momentOp (singleLayerMixture s w layers) t =
      ∑ a ∈ s, (w a : ℂ) • momentOp (layerMeasure (layers a)) t := by
  rw [singleLayerMixture, momentOp_finset_sum]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [momentOp_smul, ENNReal.toReal_ofReal (hw0 a ha)]
  · intro a ha
    have : IsProbabilityMeasure (layerMeasure (layers a)) :=
      isProbabilityMeasure_layerMeasure (hprob a ha)
    exact ⟨by simp [smul_apply]⟩

lemma momentOp_singleLayerHaarMixture {α S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (t : ℕ) :
    momentOp (singleLayerHaarMixture s w layers) t =
      ∑ a ∈ s, (w a : ℂ) • momentOp (layerHaarMeasure (layers a)) t := by
  rw [singleLayerHaarMixture, momentOp_finset_sum]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [momentOp_smul, ENNReal.toReal_ofReal (hw0 a ha)]
  · intro a _
    have : IsProbabilityMeasure (layerHaarMeasure (layers a)) :=
      isProbabilityMeasure_layerHaarMeasure (layers a)
    exact ⟨by simp [smul_apply]⟩

/-- General single-layer Loewner upper bound (generalizing Appendix A Eq. (11),
`eq:1d_local_mom_op_bound`, `main.tex` L361):
`M_\nu M_\nu^\dagger \le g^2 \mathbb{1} + (1 - g^2) M_{\nu^{\mathrm{H}}}`
where `g = 1 - \Delta_{\mathrm{loc},\nu}^{(t)}`. -/
theorem singleLayer_momentOp_mul_conjTranspose_le {α S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1)
    (hpw : ∀ a ∈ s, PairwiseDisjointLayer (layers a))
    (hprob : ∀ a ∈ s, IsProbLayer (layers a)) (t : ℕ) :
    open scoped MatrixOrder in
    let g := 1 - singleLayerMinLocalGap s layers t
    momentOp (singleLayerMixture s w layers) t * (momentOp (singleLayerMixture s w layers) t)ᴴ ≤
      ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
        ((1 - g ^ 2 : ℝ) : ℂ) • momentOp (singleLayerHaarMixture s w layers) t := by
  open scoped MatrixOrder ComplexOrder in
  intro g
  have hg0 : 0 ≤ g := sub_nonneg.mpr (singleLayerMinLocalGap_le_one s layers t)
  have hg1 : g ≤ 1 := sub_le_self 1 (singleLayerMinLocalGap_nonneg s layers hprob t)
  rw [momentOp_singleLayerMixture s w layers hw0 hprob t,
    momentOp_singleLayerHaarMixture s w layers hw0 t]
  have hcs := weighted_sum_mul_conjTranspose_le s w hw0 hw1
    (fun a ↦ momentOp (layerMeasure (layers a)) t)
  refine le_trans hcs ?_
  have hrhs_eq :
      ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
        ((1 - g ^ 2 : ℝ) : ℂ) • (∑ a ∈ s, (w a : ℂ) • momentOp (layerHaarMeasure (layers a)) t) =
      ∑ a ∈ s, (w a : ℂ) • (momentOp (layerHaarMeasure (layers a)) t +
        ((g ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure (layers a)) t)) := by
    have hsum_w : (∑ a ∈ s, (w a : ℂ)) = 1 := by exact_mod_cast hw1
    calc
      ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
          ((1 - g ^ 2 : ℝ) : ℂ) • (∑ a ∈ s, (w a : ℂ) • momentOp (layerHaarMeasure (layers a)) t)
        = (∑ a ∈ s, (w a : ℂ)) • (((g ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) +
            ∑ a ∈ s, (w a : ℂ) • (((1 - g ^ 2 : ℝ) : ℂ) •
              momentOp (layerHaarMeasure (layers a)) t) := by
          rw [hsum_w, one_smul, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_comm]
      _ = ∑ a ∈ s, (w a : ℂ) • (((g ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
            ((1 - g ^ 2 : ℝ) : ℂ) • momentOp (layerHaarMeasure (layers a)) t) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [smul_add]
      _ = ∑ a ∈ s, (w a : ℂ) • (momentOp (layerHaarMeasure (layers a)) t +
            ((g ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure (layers a)) t)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 1
          ext p q
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast
          ring
  rw [hrhs_eq, Matrix.le_iff, ← Finset.sum_sub_distrib]
  classical
  have hterm : ∀ a ∈ s,
      ((w a : ℂ) • (momentOp (layerHaarMeasure (layers a)) t +
          ((g ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure (layers a)) t)) -
        (w a : ℂ) • (momentOp (layerMeasure (layers a)) t *
          (momentOp (layerMeasure (layers a)) t)ᴴ)).PosSemidef := by
    intro a ha
    rw [← smul_sub]
    have hlayer := momentOp_layerMeasure_mul_conjTranspose_le (layers a) (hpw a ha)
      (hprob a ha) t hg0 hg1 (fun gate hgate ↦ by
        have hmin := singleLayerMinLocalGap_le_of_mem s layers t ha hgate
        dsimp only [g]
        linarith)
    rw [Matrix.le_iff] at hlayer
    exact hlayer.smul (by exact_mod_cast hw0 a ha)
  refine Finset.induction_on s ?_ ?_ hterm
  · intro _
    simp only [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  · intro a s' ha ih hterm'
    rw [Finset.sum_insert ha]
    exact (hterm' a (Finset.mem_insert_self a s')).add
      (ih fun b hb ↦ hterm' b (Finset.mem_insert_of_mem hb))

/-- Quadratic residual bound for general single-layer-connected circuits (generalizing Appendix A
Eq. (12), `eq:1d_local_spectral_gap_prf`, `main.tex` L379):
`(1 - \Delta_\nu^{(t)})^2 \le g^2 + (1 - g^2)(1 - \Delta_{\nu^{\mathrm{H}}}^{(t)})`. -/
theorem singleLayer_one_sub_spectralGap_sq_le {α S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1)
    (hpw : ∀ a ∈ s, PairwiseDisjointLayer (layers a))
    (hprob : ∀ a ∈ s, IsProbLayer (layers a)) (t : ℕ) :
    let g := 1 - singleLayerMinLocalGap s layers t
    (1 - spectralGap (singleLayerMixture s w layers) t) ^ 2 ≤
      g ^ 2 + (1 - g ^ 2) * (1 - spectralGap (singleLayerHaarMixture s w layers) t) := by
  open scoped MatrixOrder ComplexOrder in
  intro g
  set ν := singleLayerMixture s w layers
  set νH := singleLayerHaarMixture s w layers
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_singleLayerMixture s w layers hw0 hw1 hprob
  have hνH_prob : IsProbabilityMeasure νH :=
    isProbabilityMeasure_singleLayerHaarMixture s w layers hw0 hw1
  have hg0 : 0 ≤ g := sub_nonneg.mpr (singleLayerMinLocalGap_le_one s layers t)
  have hg1 : g ≤ 1 := sub_le_self 1 (singleLayerMinLocalGap_nonneg s layers hprob t)
  have h1mg2 : 0 ≤ 1 - g ^ 2 := by nlinarith
  have hRR : residualOp ν t * (residualOp ν t)ᴴ =
      momentOp ν t * (momentOp ν t)ᴴ - haarMomentOp (S → Fin d) t :=
    residualOp_mul_conjTranspose_eq ν t
  have hloewner : residualOp ν t * (residualOp ν t)ᴴ ≤
      ((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp (S → Fin d) t) +
        ((1 - g ^ 2 : ℝ) : ℂ) • residualOp νH t := by
    have hbase := singleLayer_momentOp_mul_conjTranspose_le s w layers hw0 hw1 hpw hprob t
    rw [hRR]
    have hrhs :
        ((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp (S → Fin d) t) +
          ((1 - g ^ 2 : ℝ) : ℂ) • residualOp νH t =
        (((g ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) + ((1 - g ^ 2 : ℝ) : ℂ) • momentOp νH t) -
          haarMomentOp (S → Fin d) t := by
      ext p q
      simp only [residualOp_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hrhs]
    exact sub_le_sub_right hbase _
  have hnorm_le : opNormMat (residualOp ν t * (residualOp ν t)ᴴ) ≤
      opNormMat (((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp (S → Fin d) t) +
        ((1 - g ^ 2 : ℝ) : ℂ) • residualOp νH t) :=
    opNormMat_le_of_nonneg_of_le
      (Matrix.posSemidef_self_mul_conjTranspose (residualOp ν t)).nonneg hloewner
  rw [opNormMat_mul_conjTranspose_self, ← one_sub_spectralGap ν t] at hnorm_le
  calc
    (1 - spectralGap ν t) ^ 2
      ≤ opNormMat (((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp (S → Fin d) t) +
          ((1 - g ^ 2 : ℝ) : ℂ) • residualOp νH t) := hnorm_le
    _ ≤ opNormMat (((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp (S → Fin d) t)) +
          opNormMat (((1 - g ^ 2 : ℝ) : ℂ) • residualOp νH t) := opNormMat_add_le _ _
    _ = |g ^ 2| * opNormMat (1 - haarMomentOp (S → Fin d) t) +
          |1 - g ^ 2| * opNormMat (residualOp νH t) := by
        rw [opNormMat_real_smul, opNormMat_real_smul]
    _ = g ^ 2 * opNormMat (1 - haarMomentOp (S → Fin d) t) +
          (1 - g ^ 2) * (1 - spectralGap νH t) := by
        rw [abs_of_nonneg (sq_nonneg g), abs_of_nonneg h1mg2, ← one_sub_spectralGap νH t]
    _ ≤ g ^ 2 * 1 + (1 - g ^ 2) * (1 - spectralGap νH t) := by
        gcongr
        exact opNormMat_one_sub_haarMomentOp_le_one t
    _ = g ^ 2 + (1 - g ^ 2) * (1 - spectralGap νH t) := by ring

/-- **Eq. (4)** (`eq:spectral_gap_single_layer`, `main.tex` L209–212):
For any single-layer-connected random circuit `\nu` with corresponding Haar circuit
`\nu^{\mathrm{H}}` and minimum local spectral gap `\Delta_{\mathrm{loc},\nu}^{(t)}`,
`\Delta_\nu^{(t)} \ge (\Delta_{\mathrm{loc},\nu}^{(t)} / 2) \cdot \Delta_{\nu^{\mathrm{H}}}^{(t)}`.
-/
theorem singleLayer_spectralGap_ge {α S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble S d k))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1)
    (hpw : ∀ a ∈ s, PairwiseDisjointLayer (layers a))
    (hprob : ∀ a ∈ s, IsProbLayer (layers a)) (t : ℕ) :
    (singleLayerMinLocalGap s layers t / 2) *
        spectralGap (singleLayerHaarMixture s w layers) t ≤
      spectralGap (singleLayerMixture s w layers) t := by
  have hsq := singleLayer_one_sub_spectralGap_sq_le s w layers hw0 hw1 hpw hprob t
  have hνH_prob : IsProbabilityMeasure (singleLayerHaarMixture s w layers) :=
    isProbabilityMeasure_singleLayerHaarMixture s w layers hw0 hw1
  have hΔloc0 : 0 ≤ singleLayerMinLocalGap s layers t :=
    singleLayerMinLocalGap_nonneg s layers hprob t
  have hΔloc1 : singleLayerMinLocalGap s layers t ≤ 1 :=
    singleLayerMinLocalGap_le_one s layers t
  have hΔH0 : 0 ≤ spectralGap (singleLayerHaarMixture s w layers) t :=
    spectralGap_nonneg _ t
  set Δν := spectralGap (singleLayerMixture s w layers) t
  set ΔH := spectralGap (singleLayerHaarMixture s w layers) t
  set Δloc := singleLayerMinLocalGap s layers t
  have h1mg2 : Δloc ≤ 1 - (1 - Δloc) ^ 2 := by nlinarith
  have hquad : 1 - 2 * Δν ≤ (1 - Δν) ^ 2 := by nlinarith [sq_nonneg Δν]
  have hstep : (1 - Δloc) ^ 2 + (1 - (1 - Δloc) ^ 2) * (1 - ΔH) =
      1 - (1 - (1 - Δloc) ^ 2) * ΔH := by ring
  have hprod : Δloc * ΔH ≤ (1 - (1 - Δloc) ^ 2) * ΔH :=
    mul_le_mul_of_nonneg_right h1mg2 hΔH0
  linarith

/-- **Eq. (3)** (`eq:depth_single_layer_connected_Haar`, `main.tex` L202–205):
Circuit depth `L^{\mathrm{H}} = (\Delta_{\nu^{\mathrm{H}}}^{(t)})^{-1} (2 N t \log d - \log ε)`
for an `N`-qudit Haar single-layer-connected random circuit. -/
noncomputable def singleLayerHaarDepth (N d t : ℕ) (Δ_H ε : ℝ) : ℝ :=
  Δ_H⁻¹ * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε)

lemma singleLayerHaarDepth_eq_div (N d t : ℕ) (Δ_H ε : ℝ) :
    singleLayerHaarDepth N d t Δ_H ε =
      (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) / Δ_H := by
  rw [singleLayerHaarDepth, div_eq_inv_mul]

/-- **Theorem 1** (`thm:single_layer_connected_depth`, `main.tex` L220–226):
A single-layer-connected random circuit of two-qudit gates on an `N`-qudit system (local dimension
`d \ge 1`) forms an `\varepsilon`-approximate unitary `t`-design at circuit depth
`L \ge 2 (\Delta_{\mathrm{loc},\nu}^{(t)})^{-1} L^{\mathrm{H}}`. -/
theorem single_layer_connected_depth {α : Type*} {N d : ℕ} (hd : 1 ≤ d)
    (s : Finset α) (w : α → ℝ) (layers : α → List (PlacedEnsemble (Fin N) d 2))
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1)
    (hpw : ∀ a ∈ s, PairwiseDisjointLayer (layers a))
    (hprob : ∀ a ∈ s, IsProbLayer (layers a))
    (L t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hΔloc : 0 < singleLayerMinLocalGap s layers t)
    (hΔH : 0 < spectralGap (singleLayerHaarMixture s w layers) t)
    (hL : 2 * (singleLayerMinLocalGap s layers t)⁻¹ *
        singleLayerHaarDepth N d t (spectralGap (singleLayerHaarMixture s w layers) t) ε ≤
      (L : ℝ)) :
    IsApproxUnitaryDesign (powMconv (singleLayerMixture s w layers) L) t ε := by
  have : IsProbabilityMeasure (singleLayerMixture s w layers) :=
    isProbabilityMeasure_singleLayerMixture s w layers hw0 hw1 hprob
  have : Nonempty (Fin N → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  set Δloc := singleLayerMinLocalGap s layers t
  set ΔH := spectralGap (singleLayerHaarMixture s w layers) t
  set γ := (Δloc / 2) * ΔH
  have hγ : 0 < γ := mul_pos (half_pos hΔloc) hΔH
  have hgap : γ ≤ spectralGap (singleLayerMixture s w layers) t :=
    singleLayer_spectralGap_ge s w layers hw0 hw1 hpw hprob t
  have hcard : (Fintype.card (Fin N → Fin d) : ℝ) = (d : ℝ) ^ N := by
    simp [Fintype.card_fin]
  have hlog : 2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) =
      2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) := by
    rw [hcard, Real.log_pow]
    ring
  have hγ_inv : γ⁻¹ = 2 * Δloc⁻¹ * ΔH⁻¹ := by
    dsimp only [γ]
    field_simp [hΔloc.ne', hΔH.ne']
  have hL' : γ⁻¹ * (2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) - Real.log ε) ≤
      (L : ℝ) := by
    rw [hlog, hγ_inv, mul_assoc]
    exact hL
  exact isApproxUnitaryDesign_powMconv_of_gap_le (singleLayerMixture s w layers) L t hε hγ hgap hL'

/-- Time-averaged local spectral gap
`\overline{\Delta}_{\mathrm{loc}}^{(t)} = \frac{1}{L} \sum_{r=1}^L \Delta_{\mathrm{loc}, r}^{(t)}`
for a depth-`L` sequence of time-varying single-layer mixtures. -/
noncomputable def timeVaryingSingleLayerAvgGap {α S : Type*} {d k L : ℕ}
    (s : Fin L → Finset α) (layers : Fin L → α → List (PlacedEnsemble S d k)) (t : ℕ) : ℝ :=
  (∑ r : Fin L, singleLayerMinLocalGap (s r) (layers r) t) / (L : ℝ)

lemma timeVaryingSingleLayerAvgGap_nonneg {α S : Type*} {d k L : ℕ}
    (s : Fin L → Finset α) (layers : Fin L → α → List (PlacedEnsemble S d k))
    (hprob : ∀ r, ∀ a ∈ s r, IsProbLayer (layers r a)) (t : ℕ) :
    0 ≤ timeVaryingSingleLayerAvgGap s layers t :=
  div_nonneg (Finset.sum_nonneg fun r _ ↦ singleLayerMinLocalGap_nonneg (s r) (layers r)
    (hprob r) t) (Nat.cast_nonneg L)

/-- Layerwise spectral-gap sum lower bound for a depth-`L` time-varying single-layer circuit. -/
theorem timeVarying_singleLayer_spectralGap_sum_ge {α S : Type*} [Fintype S] [DecidableEq S]
    {d k L : ℕ} (s : Fin L → Finset α) (w : Fin L → α → ℝ)
    (layers : Fin L → α → List (PlacedEnsemble S d k))
    (hw0 : ∀ r, ∀ a ∈ s r, 0 ≤ w r a) (hw1 : ∀ r, ∑ a ∈ s r, w r a = 1)
    (hpw : ∀ r, ∀ a ∈ s r, PairwiseDisjointLayer (layers r a))
    (hprob : ∀ r, ∀ a ∈ s r, IsProbLayer (layers r a)) (t : ℕ) :
    ∑ r : Fin L, (singleLayerMinLocalGap (s r) (layers r) t / 2) *
        spectralGap (singleLayerHaarMixture (s r) (w r) (layers r)) t ≤
      ∑ r : Fin L, spectralGap (singleLayerMixture (s r) (w r) (layers r)) t :=
  Finset.sum_le_sum fun r _ ↦
    singleLayer_spectralGap_ge (s r) (w r) (layers r) (hw0 r) (hw1 r) (hpw r) (hprob r) t

/-- **Time-varying generalization of Theorem 1** (averaged local spectral gap):
a depth-`L` sequence `\nu_L * \cdots * \nu_1` of time-varying single-layer-connected random circuits
of two-qudit gates on `N` qudits (`d \ge 1`), whose layerwise Haar spectral gaps satisfy
`\Delta_H \le \Delta_{\nu_r^{\mathrm{H}}}^{(t)}` (`\Delta_H > 0`) and whose time-averaged local
spectral gap `\overline{\Delta}_{\mathrm{loc}}^{(t)} > 0`, forms an `\varepsilon`-approximate
unitary `t`-design whenever `L \ge 2 (\overline{\Delta}_{\mathrm{loc}}^{(t)})^{-1} L^{\mathrm{H}}`.
-/
theorem timeVarying_single_layer_connected_depth {α : Type*} {N d L : ℕ} (hd : 1 ≤ d)
    (s : Fin L → Finset α) (w : Fin L → α → ℝ)
    (layers : Fin L → α → List (PlacedEnsemble (Fin N) d 2))
    (hw0 : ∀ r, ∀ a ∈ s r, 0 ≤ w r a) (hw1 : ∀ r, ∑ a ∈ s r, w r a = 1)
    (hpw : ∀ r, ∀ a ∈ s r, PairwiseDisjointLayer (layers r a))
    (hprob : ∀ r, ∀ a ∈ s r, IsProbLayer (layers r a))
    (t : ℕ) {ΔH ε : ℝ} (hε : 0 < ε) (hΔH_pos : 0 < ΔH)
    (hΔH : ∀ r, ΔH ≤ spectralGap (singleLayerHaarMixture (s r) (w r) (layers r)) t)
    (hΔavg : 0 < timeVaryingSingleLayerAvgGap s layers t)
    (hL : 2 * (timeVaryingSingleLayerAvgGap s layers t)⁻¹ *
        singleLayerHaarDepth N d t ΔH ε ≤ (L : ℝ)) :
    IsApproxUnitaryDesign
      (listMconv (List.ofFn fun r : Fin L ↦ singleLayerMixture (s r) (w r) (layers r))) t ε := by
  have hprob_mix : ∀ r : Fin L, IsProbabilityMeasure (singleLayerMixture (s r) (w r) (layers r)) :=
    fun r ↦ isProbabilityMeasure_singleLayerMixture (s r) (w r) (layers r)
      (hw0 r) (hw1 r) (hprob r)
  have : Nonempty (Fin N → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hL_ne : (L : ℝ) ≠ 0 := by
    intro h0
    simp [timeVaryingSingleLayerAvgGap, h0] at hΔavg
  set Δavg := timeVaryingSingleLayerAvgGap s layers t
  have hsum_avg : ∑ r : Fin L, singleLayerMinLocalGap (s r) (layers r) t = (L : ℝ) * Δavg := by
    dsimp [Δavg, timeVaryingSingleLayerAvgGap]
    field_simp [hL_ne]
  have hgap_sum :
      (L : ℝ) * (Δavg / 2) * ΔH ≤
        ∑ r : Fin L, spectralGap (singleLayerMixture (s r) (w r) (layers r)) t := by
    calc
      (L : ℝ) * (Δavg / 2) * ΔH
        = ((∑ r : Fin L, singleLayerMinLocalGap (s r) (layers r) t) / 2) * ΔH := by
            rw [hsum_avg]; ring
      _ = ∑ r : Fin L, (singleLayerMinLocalGap (s r) (layers r) t / 2) * ΔH := by
            rw [Finset.sum_div, Finset.sum_mul]
      _ ≤ ∑ r : Fin L, (singleLayerMinLocalGap (s r) (layers r) t / 2) *
            spectralGap (singleLayerHaarMixture (s r) (w r) (layers r)) t := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hΔH r) ?_
            exact div_nonneg (singleLayerMinLocalGap_nonneg (s r) (layers r) (hprob r) t)
              (by norm_num)
      _ ≤ ∑ r : Fin L, spectralGap (singleLayerMixture (s r) (w r) (layers r)) t :=
            timeVarying_singleLayer_spectralGap_sum_ge s w layers hw0 hw1 hpw hprob t
  have hcard : (Fintype.card (Fin N → Fin d) : ℝ) = (d : ℝ) ^ N := by
    simp [Fintype.card_fin]
  have hlog : 2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) =
      2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) := by
    rw [hcard, Real.log_pow]
    ring
  have htarget :
      2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) - Real.log ε ≤
        ∑ r : Fin L, spectralGap (singleLayerMixture (s r) (w r) (layers r)) t := by
    have hmul := mul_le_mul_of_nonneg_right hL
      (mul_nonneg (half_pos hΔavg).le hΔH_pos.le)
    have hlhs : (2 * Δavg⁻¹ * singleLayerHaarDepth N d t ΔH ε) * ((Δavg / 2) * ΔH) =
        2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε := by
      dsimp [singleLayerHaarDepth]
      field_simp [hΔavg.ne', hΔH_pos.ne']
    rw [hlhs, ← hlog] at hmul
    exact le_trans hmul (by simpa [mul_assoc] using hgap_sum)
  rw [isApproxUnitaryDesign_iff, residualOp_eq]
  refine ⟨hε.le, ?_⟩
  have hnorm := momentOp_listMconv_sub_haar_norm_le
    (fun r : Fin L ↦ singleLayerMixture (s r) (w r) (layers r)) hprob_mix t
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Fin d) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin N → Fin d)
  calc
    opNormMat (momentOp (listMconv
        (List.ofFn fun r : Fin L ↦ singleLayerMixture (s r) (w r) (layers r))) t -
        haarMomentOp (Fin N → Fin d) t)
      ≤ Real.exp (-∑ r : Fin L,
          spectralGap (singleLayerMixture (s r) (w r) (layers r)) t) := hnorm
    _ ≤ Real.exp (Real.log ε -
          2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = ε / (Fintype.card (Fin N → Fin d) : ℝ) ^ (2 * t) := by
        rw [Real.exp_sub, Real.exp_log hε]
        have hpow : Real.exp (2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ)) =
            (Fintype.card (Fin N → Fin d) : ℝ) ^ (2 * t) := by
          have h1 : 2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) =
              ((2 * t : ℕ) : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) := by
            push_cast; ring
          rw [h1, mul_comm, Real.exp_mul, Real.exp_log hcard_pos, Real.rpow_natCast]
        rw [hpow]

end SingleLayerConnected

section Local1DCircuit

/-- Nearest-neighbor two-site embedding `{0, 1} ↪ Fin N` sending `0 ↦ i` and `1 ↦ i + 1`
for `i : Fin (N - 1)`. -/
def twoSiteEmb {N : ℕ} (i : Fin (N - 1)) : Fin 2 ↪ Fin N where
  toFun j := if j.1 = 0 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]

lemma twoSiteEmb_zero {N : ℕ} (i : Fin (N - 1)) :
    (twoSiteEmb i 0 : Fin N) = ⟨i.1, by omega⟩ := by
  rfl

lemma twoSiteEmb_one {N : ℕ} (i : Fin (N - 1)) :
    (twoSiteEmb i 1 : Fin N) = ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Single-gate layer applying the local ensemble `ν_loc i` on nearest-neighbor pair `(i, i+1)`. -/
def local1DLayer {N d : ℕ}
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (i : Fin (N - 1)) : List (PlacedEnsemble (Fin N) d 2) :=
  [⟨twoSiteEmb i, ν_loc i⟩]

lemma local1DLayer_pairwiseDisjoint {N d : ℕ}
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (i : Fin (N - 1)) :
    PairwiseDisjointLayer (local1DLayer ν_loc i) :=
  (pairwiseDisjointLayer_iff _).mpr (List.pairwise_singleton _ _)

lemma local1DLayer_isProb {N d : ℕ}
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) (i : Fin (N - 1)) :
    IsProbLayer (local1DLayer ν_loc i) := by
  rw [isProbLayer_iff]
  intro g hg
  simp only [local1DLayer, List.mem_singleton] at hg
  rw [hg]
  exact hprob i

/-- Uniform weight `1 / (N - 1)` on nearest-neighbor pairs `i : Fin (N - 1)` in a 1D local
random circuit. -/
noncomputable def local1DWeight (N : ℕ) (_ : Fin (N - 1)) : ℝ :=
  ((N - 1 : ℕ) : ℝ)⁻¹

lemma local1DWeight_nonneg (N : ℕ) (i : Fin (N - 1)) :
    0 ≤ local1DWeight N i :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

lemma local1DWeight_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ i : Fin (N - 1), local1DWeight N i = 1 := by
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N - 1 by omega)
  simp only [local1DWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Single-layer ensemble `\nu_{\mathrm{lr}}` of a 1D local non-Haar random circuit on `N` qudits
(Appendix A `app:1D_local`, `main.tex` L342–343). -/
noncomputable def local1DEnsemble {N d : ℕ}
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    Measure (Matrix.unitaryGroup (Fin N → Fin d) ℂ) :=
  singleLayerMixture Finset.univ (local1DWeight N) (local1DLayer ν_loc)

/-- Single-layer ensemble `\nu_{\mathrm{lr}}^{\mathrm{H}}` of the corresponding 1D local Haar
random circuit on `N` qudits (Appendix A `app:1D_local`, `main.tex` L346). -/
noncomputable def local1DHaarEnsemble (N d : ℕ) :
    Measure (Matrix.unitaryGroup (Fin N → Fin d) ℂ) :=
  singleLayerHaarMixture Finset.univ (local1DWeight N)
    (local1DLayer (fun _ : Fin (N - 1) ↦ haarProbUnitary (Fin 2 → Fin d)))

lemma local1DHaarEnsemble_eq {N d : ℕ}
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    singleLayerHaarMixture Finset.univ (local1DWeight N) (local1DLayer ν_loc) =
      local1DHaarEnsemble N d := by
  simp only [singleLayerHaarMixture, local1DHaarEnsemble]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact layerHaarMeasure_congr_emb (by simp [local1DLayer])

lemma momentOp_local1DHaarEnsemble {N d : ℕ} (t : ℕ) :
    momentOp (local1DHaarEnsemble N d) t =
      ∑ i : Fin (N - 1), (((N - 1 : ℕ) : ℝ)⁻¹ : ℂ) •
        momentOp (embedMeasure (twoSiteEmb i) (haarProbUnitary (Fin 2 → Fin d))) t := by
  rw [local1DHaarEnsemble,
    momentOp_singleLayerHaarMixture _ _ _ (fun i _ ↦ local1DWeight_nonneg N i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let _ : IsProbabilityMeasure (haarProbUnitary (Fin 2 → Fin d)) :=
    haarProbUnitary_isProbabilityMeasure
  let _ : IsProbabilityMeasure
      (embedMeasure (twoSiteEmb i) (haarProbUnitary (Fin 2 → Fin d))) :=
    isProbabilityMeasure_embedMeasure (twoSiteEmb i) (haarProbUnitary (Fin 2 → Fin d))
  simp only [local1DWeight, local1DLayer, layerHaarMeasure_eq, List.map_cons, List.map_nil,
    listMconv_cons, listMconv_nil, momentOp_mconv, momentOp_dirac_one, mul_one,
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Minimum local spectral gap `\Delta_{\mathrm{loc},\nu_{\mathrm{lr}}}^{(t)}`
(`= \min_{1 \le i < N} \Delta_{i, i+1}^{(t)}`) for a 1D local random circuit. -/
noncomputable def local1DMinLocalGap {N d : ℕ}
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) (t : ℕ) : ℝ :=
  singleLayerMinLocalGap Finset.univ (local1DLayer ν_loc) t

lemma local1DMinLocalGap_eq {N d : ℕ}
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) (t : ℕ) :
    local1DMinLocalGap ν_loc t = singleLayerMinLocalGap Finset.univ (local1DLayer ν_loc) t := by
  rw [local1DMinLocalGap]

lemma local1DMinLocalGap_eq_inf' {N d : ℕ} (hN : 2 ≤ N)
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) (t : ℕ) :
    local1DMinLocalGap ν_loc t =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i ↦ spectralGap (ν_loc i) t) := by
  have hne : (Finset.univ : Finset (Fin (N - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  simp only [local1DMinLocalGap, singleLayerMinLocalGap, hne, ↓reduceDIte]
  congr 1
  funext i
  exact layerMinLocalGap_singleton ⟨twoSiteEmb i, ν_loc i⟩ t

/-- **Eq. (11)** (`eq:1d_local_mom_op_bound`, `main.tex` L361):
`M_{\nu_{\mathrm{lr}}} M_{\nu_{\mathrm{lr}}}^\dagger \le`
`g^2 \mathbb{1} + (1 - g^2) M_{\nu_{\mathrm{lr}}^{\mathrm{H}}}`. -/
theorem local1D_momentOp_mul_conjTranspose_le {N d : ℕ} (hN : 2 ≤ N)
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) (t : ℕ) :
    open scoped MatrixOrder in
    let g := 1 - local1DMinLocalGap ν_loc t
    momentOp (local1DEnsemble ν_loc) t * (momentOp (local1DEnsemble ν_loc) t)ᴴ ≤
      ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
        ((1 - g ^ 2 : ℝ) : ℂ) • momentOp (local1DHaarEnsemble N d) t := by
  rw [← local1DHaarEnsemble_eq ν_loc]
  exact singleLayer_momentOp_mul_conjTranspose_le Finset.univ (local1DWeight N)
    (local1DLayer ν_loc) (fun i _ ↦ local1DWeight_nonneg N i) (local1DWeight_sum hN)
    (fun i _ ↦ local1DLayer_pairwiseDisjoint ν_loc i)
    (fun i _ ↦ local1DLayer_isProb ν_loc hprob i) t

/-- **Eq. (12)** (`eq:1d_local_spectral_gap_prf`, `main.tex` L379):
`(1 - \Delta_{\nu_{\mathrm{lr}}})^2 \le`
`g^2 + (1 - g^2)(1 - \Delta_{\nu_{\mathrm{lr}}^{\mathrm{H}}})`. -/
theorem local1D_one_sub_spectralGap_sq_le {N d : ℕ} (hN : 2 ≤ N)
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) (t : ℕ) :
    let g := 1 - local1DMinLocalGap ν_loc t
    (1 - spectralGap (local1DEnsemble ν_loc) t) ^ 2 ≤
      g ^ 2 + (1 - g ^ 2) * (1 - spectralGap (local1DHaarEnsemble N d) t) := by
  rw [← local1DHaarEnsemble_eq ν_loc]
  exact singleLayer_one_sub_spectralGap_sq_le Finset.univ (local1DWeight N)
    (local1DLayer ν_loc) (fun i _ ↦ local1DWeight_nonneg N i) (local1DWeight_sum hN)
    (fun i _ ↦ local1DLayer_pairwiseDisjoint ν_loc i)
    (fun i _ ↦ local1DLayer_isProb ν_loc hprob i) t

/-- **Proposition 1** (`prop:local_gap`, Eq. (10) `eq:1d_loca_spectral_gap`, `main.tex` L348–382):
For a 1D local random circuit on `N \ge 2` qudits,
`\Delta_{\nu_{\mathrm{lr}}}^{(t)} \ge`
`(\Delta_{\mathrm{loc},\nu_{\mathrm{lr}}}^{(t)} / 2)`
`\cdot \Delta_{\nu_{\mathrm{lr}}^{\mathrm{H}}}^{(t)}`. -/
theorem local1D_spectralGap_ge {N d : ℕ} (hN : 2 ≤ N)
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) (t : ℕ) :
    (local1DMinLocalGap ν_loc t / 2) * spectralGap (local1DHaarEnsemble N d) t ≤
      spectralGap (local1DEnsemble ν_loc) t := by
  rw [← local1DHaarEnsemble_eq ν_loc]
  exact singleLayer_spectralGap_ge Finset.univ (local1DWeight N) (local1DLayer ν_loc)
    (fun i _ ↦ local1DWeight_nonneg N i) (local1DWeight_sum hN)
    (fun i _ ↦ local1DLayer_pairwiseDisjoint ν_loc i)
    (fun i _ ↦ local1DLayer_isProb ν_loc hprob i) t

/-- Theorem 1 specialized to the 1D local random circuit on `N \ge 2` qudits. -/
theorem local1D_depth {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    (ν_loc : Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i))
    (L t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hΔloc : 0 < local1DMinLocalGap ν_loc t)
    (hΔH : 0 < spectralGap (local1DHaarEnsemble N d) t)
    (hL : 2 * (local1DMinLocalGap ν_loc t)⁻¹ *
        singleLayerHaarDepth N d t (spectralGap (local1DHaarEnsemble N d) t) ε ≤
      (L : ℝ)) :
    IsApproxUnitaryDesign (powMconv (local1DEnsemble ν_loc) L) t ε := by
  rw [← local1DHaarEnsemble_eq ν_loc] at hΔH hL
  exact single_layer_connected_depth hd Finset.univ (local1DWeight N) (local1DLayer ν_loc)
    (fun i _ ↦ local1DWeight_nonneg N i) (local1DWeight_sum hN)
    (fun i _ ↦ local1DLayer_pairwiseDisjoint ν_loc i)
    (fun i _ ↦ local1DLayer_isProb ν_loc hprob i) L t hε hΔloc hΔH hL

/-- Time-averaged local spectral gap across a depth-`L` time-varying 1D local random circuit. -/
noncomputable def timeVaryingLocal1DAvgGap {N d L : ℕ}
    (ν_loc : Fin L → Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (t : ℕ) : ℝ :=
  timeVaryingSingleLayerAvgGap (fun _ : Fin L ↦ Finset.univ) (fun r ↦ local1DLayer (ν_loc r)) t

lemma timeVaryingLocal1DAvgGap_eq_div {N d L : ℕ}
    (ν_loc : Fin L → Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (t : ℕ) :
    timeVaryingLocal1DAvgGap ν_loc t =
      (∑ r : Fin L, local1DMinLocalGap (ν_loc r) t) / (L : ℝ) := by
  rw [timeVaryingLocal1DAvgGap, timeVaryingSingleLayerAvgGap]
  simp_rw [local1DMinLocalGap_eq]

/-- Time-varying generalization of Theorem 1 specialized to a depth-`L` 1D local random circuit
with time-dependent local gate distributions `ν_loc r`. -/
theorem timeVarying_local1D_depth {N d L : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d)
    (ν_loc : Fin L → Fin (N - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ r i, IsProbabilityMeasure (ν_loc r i))
    (t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hΔavg : 0 < timeVaryingLocal1DAvgGap ν_loc t)
    (hΔH : 0 < spectralGap (local1DHaarEnsemble N d) t)
    (hL : 2 * (timeVaryingLocal1DAvgGap ν_loc t)⁻¹ *
        singleLayerHaarDepth N d t (spectralGap (local1DHaarEnsemble N d) t) ε ≤
      (L : ℝ)) :
    IsApproxUnitaryDesign
      (listMconv (List.ofFn fun r : Fin L ↦ local1DEnsemble (ν_loc r))) t ε := by
  have hΔH_layer : ∀ r : Fin L, spectralGap (local1DHaarEnsemble N d) t ≤
      spectralGap (singleLayerHaarMixture Finset.univ (local1DWeight N)
        (local1DLayer (ν_loc r))) t := fun r ↦ by
    rw [local1DHaarEnsemble_eq (ν_loc r)]
  exact timeVarying_single_layer_connected_depth hd (fun _ ↦ Finset.univ)
    (fun _ ↦ local1DWeight N) (fun r ↦ local1DLayer (ν_loc r))
    (fun _ i _ ↦ local1DWeight_nonneg N i) (fun _ ↦ local1DWeight_sum hN)
    (fun r i _ ↦ local1DLayer_pairwiseDisjoint (ν_loc r) i)
    (fun r i _ ↦ local1DLayer_isProb (ν_loc r) (hprob r) i)
    t hε hΔH hΔH_layer hΔavg hL

end Local1DCircuit

end Papers.arxiv_2504_07390
