module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke He, Le He, Lisheng Fan, Xianfu Lei,
   Thang X. Vu, George K. Karagiannidis, Symeon Chatzinotas, "SCA-LLM: Spectral-Attentive
   LLM-Based Wireless World Modeling for Agentic Communications", arXiv:2509.08139 (v2),
   https://arxiv.org/abs/2509.08139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two-Dimensional Discrete Cosine Transform and Multi-Spectral Channel Attention

This module formalizes the spectral-analysis foundations and the Multi-Spectral Channel Attention
(MSCA) architecture of SCA-LLM (`arXiv:2509.08139v2`) under standard Lean axioms.

We establish from first principles the orthogonality, completeness, exact inversion, and Parseval
energy identity of the two-dimensional Type-II Discrete Cosine Transform (2-D DCT-II) basis on
real feature maps equipped with the Frobenius inner product. Building on this basis theory, we
prove that Global Average Pooling (GAP) retains solely the lowest-frequency `(0, 0)` DC mode and
annihilates every oscillatory DCT basis mode, whereas multi-spectral 2-D DCT projection preserves
and strictly separates non-DC spectral components without adding trainable parameters. Finally, we
formalize two-dimensional adaptive average pooling, channel-group splitting and spectral
concatenation, and the complete `MSCALayer` and multi-layer `MSCALayer.evalStack` operators,
proving strict `(0, 1)` attention bounds, support and sign preservation, strict Frobenius energy
contraction, continuity, parameter-count invariance, GAP specialization, and a concrete separation
witness at the architecture dimensions `(H_dct, W_dct, n, chPerGroup) = (7, 7, 32, 4)`.

## Main declarations

- `Papers.arxiv_2509_08139.dct1DBasis`, `Papers.arxiv_2509_08139.dct2DBasis`,
  `Papers.arxiv_2509_08139.dct2DProj`: 1-D and 2-D Type-II DCT basis functions and spectral
  projection functional, linked to the Frobenius inner product via `dct2DProj_eq_inner_right` and
  `dct2DProj_eq_inner_left`.
- `Papers.arxiv_2509_08139.sum_cos_dct_grid_eq_zero`,
  `Papers.arxiv_2509_08139.sum_dct1DBasis_mul_ite`,
  `Papers.arxiv_2509_08139.sum_dct1DBasis_mul`,
  `Papers.arxiv_2509_08139.sum_dct2DBasis_mul`: first-principles trigonometric telescoping sum
  and exact 1-D and 2-D DCT-II orthogonality relations.
- `Papers.arxiv_2509_08139.dctScale`, `Papers.arxiv_2509_08139.normDCT2DBasis`,
  `Papers.arxiv_2509_08139.orthonormal_normDCT2DBasis`,
  `Papers.arxiv_2509_08139.normDCT2DOrthonormalBasis`,
  `Papers.arxiv_2509_08139.linearIndependent_dct2DBasis`,
  `Papers.arxiv_2509_08139.span_dct2DBasis_eq_top`,
  `Papers.arxiv_2509_08139.eq_sum_dct2DProj_smul_dct2DBasis`,
  `Papers.arxiv_2509_08139.norm_sq_eq_sum_dct2DProj_sq`,
  `Papers.arxiv_2509_08139.dct2DFullEquiv`: orthonormal 2-D DCT-II Hilbert basis, completeness,
  exact reconstruction, Parseval identity, and spectral linear isomorphism.
- `Papers.arxiv_2509_08139.globalAvgPool2D`,
  `Papers.arxiv_2509_08139.globalAvgPool2D_eq_dct2DProj_dc`,
  `Papers.arxiv_2509_08139.globalAvgPool2D_dct2DBasis_eq_zero_of_ne_dc`,
  `Papers.arxiv_2509_08139.gap_discards_nonDC_while_dct2DProj_preserves`: equivalence of GAP to
  normalized DC projection and proof that GAP annihilates all non-DC DCT modes while multi-spectral
  projection strictly separates them.
- `Papers.arxiv_2509_08139.poolStart`, `Papers.arxiv_2509_08139.poolEnd`,
  `Papers.arxiv_2509_08139.poolBin`, `Papers.arxiv_2509_08139.adaptiveAvgPool2D`: exact integer
  window adaptive 2-D average pooling with identity at matching spatial sizes, linearity, constant
  preservation, reduction to GAP at `(1, 1)`, and continuity.
- `Papers.arxiv_2509_08139.splitChannelGroups`,
  `Papers.arxiv_2509_08139.concatSpectralGroups`, `Papers.arxiv_2509_08139.groupDCTFreq`,
  `Papers.arxiv_2509_08139.multiSpectralDescriptor`, `Papers.arxiv_2509_08139.reluScalar`,
  `Papers.arxiv_2509_08139.MSCALayer`: multi-spectral channel attention layer, stacked
  composition `MSCALayer.evalStack`, trainable parameter counts, strict `(0, 1)` weight bounds,
  support/sign preservation, strict energy contraction, continuity, GAP specialization, and
  concrete `(7, 7, 32, 4)` non-DC separation witness.

## Source correspondence

From `manuscript.tex`:

- Section I-A (line 121), Section IV-B-2 (lines 295, 315–320), Appendix A (lines 663–690):
  GAP preservation of only the DC frequency component, discard of higher-frequency components, and
  parameter-free multi-spectral extension.
- Appendix A Eq. (A.1) (lines 670–675): `dct1DBasis`, `dct2DBasis`, completeness and
  orthogonality of $\mathcal{B}_{\mathrm{DCT}}$.
- Appendix A Eq. (A.2) (lines 677–681): `dct2DProj`.
- Appendix A-A (lines 684–686): `poolStart`, `poolEnd`, `poolBin`, `adaptiveAvgPool2D`.
- Appendix A-B Eq. (A.3) (lines 687–695):
  `splitChannelGroups`, `groupDCTFreq`, `MSCALayer.trainableParamCount_eq_of_fc_eq`.
- Appendix A-C Eq. (A.4) (lines 697–704): `concatSpectralGroups`, `multiSpectralDescriptor`.
- Appendix A-D Eq. (A.5) (lines 707–711): `reluScalar`, `MSCALayer`, `MSCALayer.attentionWeights`.
- Appendix A-E Eq. (A.6) (lines 713–719) and Section IV-B-2
  (lines 316–319): `MSCALayer.eval`, `MSCALayer.evalStack`.

## Formalization Notes

- Appendix A-4 introduces the MSCA bottleneck reduction factor $R$ (`L_red = L_c / R`) without
  specifying a numerical value in Section V-B. The separation witness
  `exists_msca_32_4_7_7_separates_gap_blind_mode` instantiates `L_red = 16` ($R = 8$ at
  `L_c = 128`), whereas the full-architecture parameter-budget witnesses in `AdapterAndLLM` and
  `FrameworkAndEvaluation` instantiate `L_red = 8` ($R = 16$).
-/

public section

namespace Papers.arxiv_2509_08139

open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1-D and 2-D Type-II Discrete Cosine Transform Basis and Projection -/

/-- One-dimensional Type-II Discrete Cosine Transform basis value
$\cos\bigl(\frac{\pi u}{M}(h + \frac{1}{2})\bigr)$ at frequency `u` and spatial index `h`. -/
noncomputable def dct1DBasis (M : ℕ) (u h : Fin M) : ℝ :=
  Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2))

lemma dct1DBasis_def (M : ℕ) (u h : Fin M) :
    dct1DBasis M u h = Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) := by rfl

lemma dct1DBasis_of_val_eq_zero {M : ℕ} {u : Fin M} (hu : u.val = 0) (h : Fin M) :
    dct1DBasis M u h = 1 := by simp [dct1DBasis, hu]

@[simp, grind =]
lemma dct1DBasis_zero_left {M : ℕ} (hM : 0 < M) (h : Fin M) :
    dct1DBasis M ⟨0, hM⟩ h = 1 :=
  dct1DBasis_of_val_eq_zero rfl h

/-- Squared $\ell^2$-norm of the `u`-th 1-D DCT-II basis vector of length `M`, equal to `M` at
`u = 0` and `M / 2` for `u ≠ 0`. -/
noncomputable def dct1DNormSq (M : ℕ) (u : Fin M) : ℝ :=
  if u.val = 0 then (M : ℝ) else (M : ℝ) / 2

lemma dct1DNormSq_def (M : ℕ) (u : Fin M) :
    dct1DNormSq M u = if u.val = 0 then (M : ℝ) else (M : ℝ) / 2 := by rfl

@[simp, grind =]
lemma dct1DNormSq_zero {M : ℕ} (hM : 0 < M) : dct1DNormSq M ⟨0, hM⟩ = (M : ℝ) := by
  simp [dct1DNormSq]

lemma dct1DNormSq_of_ne_zero {M : ℕ} {u : Fin M} (hu : u.val ≠ 0) :
    dct1DNormSq M u = (M : ℝ) / 2 := by simp [dct1DNormSq, hu]

lemma dct1DNormSq_pos {M : ℕ} (u : Fin M) : 0 < dct1DNormSq M u := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr u.pos
  unfold dct1DNormSq; split_ifs <;> positivity

lemma dct1DNormSq_ne_zero {M : ℕ} (u : Fin M) : dct1DNormSq M u ≠ 0 :=
  (dct1DNormSq_pos u).ne'

/-- Two-dimensional Type-II Discrete Cosine Transform basis matrix $\mathbf{F}_{u,v} \in
\mathbb{R}^{H' \times W'}$ with entries
$\mathbf{F}_{u,v}[h, w] = \cos\bigl(\frac{\pi u}{H'}(h + \frac{1}{2})\bigr)
\cos\bigl(\frac{\pi v}{W'}(w + \frac{1}{2})\bigr)$. -/
noncomputable def dct2DBasis (H' W' : ℕ) (u : Fin H') (v : Fin W') :
    Matrix (Fin H') (Fin W') ℝ :=
  fun h w ↦ dct1DBasis H' u h * dct1DBasis W' v w

lemma dct2DBasis_def (H' W' : ℕ) (u : Fin H') (v : Fin W') :
    dct2DBasis H' W' u v = fun h w ↦ dct1DBasis H' u h * dct1DBasis W' v w := by rfl

@[simp, grind =]
lemma dct2DBasis_apply (H' W' : ℕ) (u : Fin H') (v : Fin W') (h : Fin H') (w : Fin W') :
    dct2DBasis H' W' u v h w = dct1DBasis H' u h * dct1DBasis W' v w := by rfl

lemma dct2DBasis_apply_cos (H' W' : ℕ) (u : Fin H') (v : Fin W') (h : Fin H') (w : Fin W') :
    dct2DBasis H' W' u v h w =
      Real.cos (Real.pi * (u : ℝ) / (H' : ℝ) * ((h : ℝ) + 1 / 2)) *
        Real.cos (Real.pi * (v : ℝ) / (W' : ℝ) * ((w : ℝ) + 1 / 2)) := by rfl

/-- The DC `(0, 0)` 2-D DCT basis matrix is identically `1` at every spatial entry. -/
@[simp, grind =]
theorem dct2DBasis_zero_zero {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W') :
    dct2DBasis H' W' ⟨0, hH⟩ ⟨0, hW⟩ = fun _ _ ↦ 1 := by
  ext h w; simp

/-- Two-dimensional DCT spectral projection
$\mathrm{2DDCT}^{u,v}(\mathbf{Q}) = \sum_{h=0}^{H'-1} \sum_{w=0}^{W'-1}
\mathbf{Q}[h, w] \cdot \mathbf{F}_{u,v}[h, w]$ of a feature map `Q` onto frequency `(u, v)`. -/
noncomputable def dct2DProj {H' W' : ℕ} (u : Fin H') (v : Fin W')
    (Q : Matrix (Fin H') (Fin W') ℝ) : ℝ :=
  ∑ h : Fin H', ∑ w : Fin W', Q h w * dct2DBasis H' W' u v h w

lemma dct2DProj_def {H' W' : ℕ} (u : Fin H') (v : Fin W') (Q : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProj u v Q = ∑ h : Fin H', ∑ w : Fin W', Q h w * dct2DBasis H' W' u v h w := by rfl

/-- Spectral projection `dct2DProj u v Q` equals `⟪Q, dct2DBasis H' W' u v⟫_ℝ`. -/
theorem dct2DProj_eq_inner_right {H' W' : ℕ} (u : Fin H') (v : Fin W')
    (Q : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProj u v Q = ⟪Q, dct2DBasis H' W' u v⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, dct2DProj_def]

/-- Spectral projection `dct2DProj u v Q` equals `⟪dct2DBasis H' W' u v, Q⟫_ℝ`. -/
theorem dct2DProj_eq_inner_left {H' W' : ℕ} (u : Fin H') (v : Fin W')
    (Q : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProj u v Q = ⟪dct2DBasis H' W' u v, Q⟫_ℝ := by
  rw [real_inner_comm, dct2DProj_eq_inner_right]

@[simp, grind =]
lemma dct2DProj_zero {H' W' : ℕ} (u : Fin H') (v : Fin W') :
    dct2DProj u v (0 : Matrix (Fin H') (Fin W') ℝ) = 0 := by simp [dct2DProj]

lemma dct2DProj_add {H' W' : ℕ} (u : Fin H') (v : Fin W')
    (Q₁ Q₂ : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProj u v (Q₁ + Q₂) = dct2DProj u v Q₁ + dct2DProj u v Q₂ := by
  simp only [dct2DProj_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma dct2DProj_smul {H' W' : ℕ} (u : Fin H') (v : Fin W') (c : ℝ)
    (Q : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProj u v (c • Q) = c * dct2DProj u v Q := by
  simp only [dct2DProj_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Bundled linear functional `Q ↦ dct2DProj u v Q` on `Matrix (Fin H') (Fin W') ℝ`. -/
noncomputable def dct2DProjLinear {H' W' : ℕ} (u : Fin H') (v : Fin W') :
    Matrix (Fin H') (Fin W') ℝ →ₗ[ℝ] ℝ where
  toFun := dct2DProj u v
  map_add' := dct2DProj_add u v
  map_smul' := dct2DProj_smul u v

@[simp, grind =]
lemma dct2DProjLinear_apply {H' W' : ℕ} (u : Fin H') (v : Fin W')
    (Q : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProjLinear u v Q = dct2DProj u v Q := by rfl

/-- Spectral projection `dct2DProj u v` is continuous on `Matrix (Fin H') (Fin W') ℝ`. -/
theorem continuous_dct2DProj {H' W' : ℕ} (u : Fin H') (v : Fin W') :
    Continuous (dct2DProj u v : Matrix (Fin H') (Fin W') ℝ → ℝ) := by
  unfold dct2DProj; fun_prop

/-! ### First-Principles DCT-II Orthogonality, Completeness, Inversion, and Parseval -/

/-- Telescoping cosine sum on the Type-II half-integer grid: for `0 < M` and every integer mode
`1 ≤ k ≤ 2 * M - 1`, $\sum_{h=0}^{M-1} \cos\bigl(\frac{\pi k}{M}(h + \frac{1}{2})\bigr) = 0$. -/
theorem sum_cos_dct_grid_eq_zero {M k : ℕ} (hM : 0 < M) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * M - 1) :
    ∑ h ∈ Finset.range M, Real.cos (Real.pi * (k : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) = 0 := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hklt : (k : ℝ) < 2 * (M : ℝ) := by exact_mod_cast (by omega : k < 2 * M)
  set θ : ℝ := Real.pi * (k : ℝ) / (2 * (M : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_ne : 2 * Real.sin θ ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hterm : ∀ h : ℕ,
      Real.cos (Real.pi * (k : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) * (2 * Real.sin θ) =
        Real.sin (2 * ((h + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (h : ℝ) * θ) := by
    intro h
    have h_add : 2 * ((h + 1 : ℕ) : ℝ) * θ = (2 * (h : ℝ) + 1) * θ + θ := by push_cast; ring
    have h_sub : 2 * (h : ℝ) * θ = (2 * (h : ℝ) + 1) * θ - θ := by ring
    have h_arg : Real.pi * (k : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2) = (2 * (h : ℝ) + 1) * θ := by
      dsimp [θ]; have hMne : (M : ℝ) ≠ 0 := hMR.ne'; field_simp
    rw [h_arg, h_add, h_sub, Real.sin_add, Real.sin_sub]; ring
  have hprod :
      (∑ h ∈ Finset.range M, Real.cos (Real.pi * (k : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2))) *
        (2 * Real.sin θ) = 0 := by
    rw [Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun h : ℕ ↦ Real.sin (2 * (h : ℝ) * θ)) M]
    have htop : 2 * (M : ℝ) * θ = (k : ℝ) * Real.pi := by
      dsimp [θ]; have hMne : (M : ℝ) ≠ 0 := hMR.ne'; field_simp
    rw [htop, Real.sin_nat_mul_pi]; simp
  exact (mul_eq_zero.mp hprod).resolve_right hsin_ne

private lemma cos_mul_cos_eq_half_add (a b : ℝ) :
    Real.cos a * Real.cos b = (Real.cos (a + b) + Real.cos (a - b)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- Exact 1-D DCT-II orthogonality: the inner product of `dct1DBasis M u` and `dct1DBasis M u'`
over `Fin M` vanishes for `u ≠ u'`, equals `M` at `u = u' = 0`, and equals `M / 2` for `u = u'`
with `u.val ≠ 0`. -/
theorem sum_dct1DBasis_mul_ite {M : ℕ} (u u' : Fin M) :
    ∑ h : Fin M, dct1DBasis M u h * dct1DBasis M u' h =
      if u = u' then (if u.val = 0 then (M : ℝ) else (M : ℝ) / 2) else 0 := by
  have hM : 0 < M := u.pos
  by_cases huu : u = u'
  · subst huu
    simp only [↓reduceIte]
    by_cases hu0 : u.val = 0
    · simp [dct1DBasis_of_val_eq_zero hu0, hu0]
    · simp only [hu0, ↓reduceIte, dct1DBasis_def]
      rw [Fin.sum_univ_eq_sum_range (fun h : ℕ ↦
        Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) *
          Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)))]
      have hrewrite : ∀ h : ℕ,
          Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) *
            Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) =
            (Real.cos (Real.pi * ((2 * u.val : ℕ) : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) + 1) /
              2 := by
        intro h
        rw [cos_mul_cos_eq_half_add, sub_self, Real.cos_zero]
        congr 3; push_cast; ring
      simp_rw [hrewrite, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [sum_cos_dct_grid_eq_zero hM (by omega) (by omega)]; simp
  · simp only [huu, ↓reduceIte, dct1DBasis_def]
    have hval_ne : u.val ≠ u'.val := fun hv ↦ huu (Fin.ext hv)
    rw [Fin.sum_univ_eq_sum_range (fun h : ℕ ↦
      Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) *
        Real.cos (Real.pi * (u' : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)))]
    set kdiff : ℕ := if u'.val ≤ u.val then u.val - u'.val else u'.val - u.val
    have hrewrite : ∀ h : ℕ,
        Real.cos (Real.pi * (u : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) *
          Real.cos (Real.pi * (u' : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) =
          (Real.cos (Real.pi * ((u.val + u'.val : ℕ) : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) +
            Real.cos (Real.pi * (kdiff : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2))) / 2 := by
      intro h
      rw [cos_mul_cos_eq_half_add]
      congr 2
      · congr 1; push_cast; ring
      · dsimp [kdiff]
        split_ifs with hle
        · congr 1; rw [Nat.cast_sub hle]; ring
        · rw [← Real.cos_neg]; congr 1; rw [Nat.cast_sub (by omega : u.val ≤ u'.val)]; ring
    simp_rw [hrewrite, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    have hsum_zero := sum_cos_dct_grid_eq_zero (k := u.val + u'.val) hM (by omega) (by omega)
    have hdiff_zero :
        ∑ h ∈ Finset.range M,
          Real.cos (Real.pi * (kdiff : ℝ) / (M : ℝ) * ((h : ℝ) + 1 / 2)) = 0 :=
      sum_cos_dct_grid_eq_zero hM (by dsimp [kdiff]; split_ifs <;> omega)
        (by dsimp [kdiff]; split_ifs <;> omega)
    rw [hsum_zero, hdiff_zero]; simp

/-- 1-D DCT-II orthogonality written in terms of `dct1DNormSq`. -/
theorem sum_dct1DBasis_mul {M : ℕ} (u u' : Fin M) :
    ∑ h : Fin M, dct1DBasis M u h * dct1DBasis M u' h =
      if u = u' then dct1DNormSq M u else 0 := by
  rw [sum_dct1DBasis_mul_ite, dct1DNormSq_def]

/-- Exact 2-D DCT-II orthogonality over `Fin H' × Fin W'`: distinct frequency pairs are
orthogonal under the Frobenius inner product, while `(u, v)` has squared norm
`dct1DNormSq H' u * dct1DNormSq W' v`. -/
theorem sum_dct2DBasis_mul {H' W' : ℕ} (u u' : Fin H') (v v' : Fin W') :
    ∑ h : Fin H', ∑ w : Fin W',
      dct2DBasis H' W' u v h w * dct2DBasis H' W' u' v' h w =
      if (u, v) = (u', v') then dct1DNormSq H' u * dct1DNormSq W' v else 0 := by
  have hfactor :
      (∑ h : Fin H', ∑ w : Fin W',
        dct2DBasis H' W' u v h w * dct2DBasis H' W' u' v' h w) =
        (∑ h : Fin H', dct1DBasis H' u h * dct1DBasis H' u' h) *
          (∑ w : Fin W', dct1DBasis W' v w * dct1DBasis W' v' w) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [dct2DBasis_apply]; ring
  rw [hfactor, sum_dct1DBasis_mul, sum_dct1DBasis_mul]
  by_cases hu : u = u' <;> by_cases hv : v = v' <;> simp [hu, hv]

/-- Strict positivity of the squared Frobenius norm `dct1DNormSq H' u * dct1DNormSq W' v` of every
2-D DCT-II basis element. -/
theorem dct2DBasis_normSq_pos {H' W' : ℕ} (u : Fin H') (v : Fin W') :
    0 < dct1DNormSq H' u * dct1DNormSq W' v :=
  mul_pos (dct1DNormSq_pos u) (dct1DNormSq_pos v)

/-- Frobenius inner product between two unnormalized 2-D DCT-II basis matrices. -/
theorem inner_dct2DBasis {H' W' : ℕ} (u u' : Fin H') (v v' : Fin W') :
    ⟪dct2DBasis H' W' u v, dct2DBasis H' W' u' v'⟫_ℝ =
      if (u, v) = (u', v') then dct1DNormSq H' u * dct1DNormSq W' v else 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, sum_dct2DBasis_mul]

/-- Spectral projection of `dct2DBasis H' W' u' v'` onto frequency `(u, v)`. -/
theorem dct2DProj_dct2DBasis {H' W' : ℕ} (u u' : Fin H') (v v' : Fin W') :
    dct2DProj u v (dct2DBasis H' W' u' v') =
      if (u, v) = (u', v') then dct1DNormSq H' u * dct1DNormSq W' v else 0 := by
  rw [dct2DProj_eq_inner_left, inner_dct2DBasis]

/-- Orthonormal 1-D DCT-II scaling factor $\sqrt{1 / M}$ for `u = 0` and $\sqrt{2 / M}$ for
`u ≠ 0`. -/
noncomputable def dctScale (M : ℕ) (u : Fin M) : ℝ :=
  if u.val = 0 then Real.sqrt (1 / (M : ℝ)) else Real.sqrt (2 / (M : ℝ))

lemma dctScale_def (M : ℕ) (u : Fin M) :
    dctScale M u = if u.val = 0 then Real.sqrt (1 / (M : ℝ)) else Real.sqrt (2 / (M : ℝ)) := by rfl

lemma dctScale_pos {M : ℕ} (u : Fin M) : 0 < dctScale M u := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr u.pos
  unfold dctScale; split_ifs <;> exact Real.sqrt_pos.mpr (by positivity)

lemma dctScale_ne_zero {M : ℕ} (u : Fin M) : dctScale M u ≠ 0 := (dctScale_pos u).ne'

lemma dctScale_sq {M : ℕ} (u : Fin M) : (dctScale M u) ^ 2 = (dct1DNormSq M u)⁻¹ := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr u.pos
  unfold dctScale dct1DNormSq
  split_ifs
  · rw [Real.sq_sqrt (by positivity), one_div]
  · rw [Real.sq_sqrt (by positivity), inv_div]

lemma dctScale_sq_mul_dct1DNormSq {M : ℕ} (u : Fin M) :
    (dctScale M u) ^ 2 * dct1DNormSq M u = 1 := by
  rw [dctScale_sq, inv_mul_cancel₀ (dct1DNormSq_ne_zero u)]

/-- Orthonormalized 2-D Type-II DCT basis family indexed by `p : Fin H' × Fin W'`. -/
noncomputable def normDCT2DBasis (H' W' : ℕ) (p : Fin H' × Fin W') :
    Matrix (Fin H') (Fin W') ℝ :=
  (dctScale H' p.1 * dctScale W' p.2) • dct2DBasis H' W' p.1 p.2

lemma normDCT2DBasis_def (H' W' : ℕ) (p : Fin H' × Fin W') :
    normDCT2DBasis H' W' p =
      (dctScale H' p.1 * dctScale W' p.2) • dct2DBasis H' W' p.1 p.2 := by rfl

@[simp, grind =]
lemma normDCT2DBasis_apply (H' W' : ℕ) (p : Fin H' × Fin W') (h : Fin H') (w : Fin W') :
    normDCT2DBasis H' W' p h w =
      (dctScale H' p.1 * dctScale W' p.2) * dct2DBasis H' W' p.1 p.2 h w := by rfl

private lemma frobenius_inner_smul_left_real {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r A B

private lemma frobenius_inner_smul_right_real {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_real, real_inner_comm]

lemma inner_normDCT2DBasis {H' W' : ℕ} (p q : Fin H' × Fin W') :
    ⟪normDCT2DBasis H' W' p, normDCT2DBasis H' W' q⟫_ℝ = if p = q then 1 else 0 := by
  rcases p with ⟨u, v⟩
  rcases q with ⟨u', v'⟩
  rw [normDCT2DBasis_def, normDCT2DBasis_def, frobenius_inner_smul_left_real,
    frobenius_inner_smul_right_real, inner_dct2DBasis]
  split_ifs with h
  · cases h
    calc
      (dctScale H' u * dctScale W' v) *
          ((dctScale H' u * dctScale W' v) * (dct1DNormSq H' u * dct1DNormSq W' v)) =
          ((dctScale H' u) ^ 2 * dct1DNormSq H' u) *
            ((dctScale W' v) ^ 2 * dct1DNormSq W' v) := by ring
      _ = 1 * 1 := by rw [dctScale_sq_mul_dct1DNormSq, dctScale_sq_mul_dct1DNormSq]
      _ = 1 := mul_one 1
  · ring

/-- The normalized 2-D Type-II DCT family `normDCT2DBasis H' W'` is orthonormal with respect to the
Frobenius inner product on `Matrix (Fin H') (Fin W') ℝ`. -/
theorem orthonormal_normDCT2DBasis (H' W' : ℕ) : Orthonormal ℝ (normDCT2DBasis H' W') := by
  rw [orthonormal_iff_ite]; exact inner_normDCT2DBasis

/-- Linear independence of the unnormalized 2-D DCT-II basis set
$\mathcal{B}_{\mathrm{DCT}} = \{\mathbf{F}_{u,v} \mid 0 \le u < H', 0 \le v < W'\}$. -/
theorem linearIndependent_dct2DBasis (H' W' : ℕ) :
    LinearIndependent ℝ (fun p : Fin H' × Fin W' ↦ dct2DBasis H' W' p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hp := congrArg (dct2DProjLinear p.1 p.2) hg
  simp only [map_sum, map_smul, dct2DProjLinear_apply, dct2DProj_dct2DBasis, smul_eq_mul,
    map_zero] at hp
  rw [Finset.sum_eq_single p] at hp
  · simp only [↓reduceIte] at hp
    exact (mul_eq_zero.mp hp).resolve_right (dct2DBasis_normSq_pos p.1 p.2).ne'
  · intro q _ hqp
    have hne : (p.1, p.2) ≠ (q.1, q.2) := fun h ↦ hqp (by cases p; cases q; exact h.symm)
    simp [hne]
  · intro habs; exact absurd (Finset.mem_univ p) habs

/-- Completeness of $\mathcal{B}_{\mathrm{DCT}}$: the unnormalized 2-D DCT-II basis spans the full
matrix space `Matrix (Fin H') (Fin W') ℝ`. -/
theorem span_dct2DBasis_eq_top (H' W' : ℕ) :
    Submodule.span ℝ (Set.range (fun p : Fin H' × Fin W' ↦ dct2DBasis H' W' p.1 p.2)) = ⊤ :=
  (linearIndependent_dct2DBasis H' W').span_eq_top_of_card_eq_finrank'
    (by simp [Module.finrank_matrix])

/-- Exact 2-D DCT-II inversion / reconstruction theorem: every feature map
`Q : Matrix (Fin H') (Fin W') ℝ` equals the weighted sum of its spectral projections
`dct2DProj p.1 p.2 Q` against `dct2DBasis H' W' p.1 p.2`. -/
theorem eq_sum_dct2DProj_smul_dct2DBasis {H' W' : ℕ} (Q : Matrix (Fin H') (Fin W') ℝ) :
    Q = ∑ p : Fin H' × Fin W',
      ((dctScale H' p.1 * dctScale W' p.2) ^ 2 * dct2DProj p.1 p.2 Q) •
        dct2DBasis H' W' p.1 p.2 := by
  let b : Module.Basis (Fin H' × Fin W') ℝ (Matrix (Fin H') (Fin W') ℝ) :=
    Module.Basis.mk (linearIndependent_dct2DBasis H' W') (span_dct2DBasis_eq_top H' W').ge
  have hb_apply : ∀ p : Fin H' × Fin W', b p = dct2DBasis H' W' p.1 p.2 := fun p ↦ by
    simp [b]
  have hQ : Q = ∑ q : Fin H' × Fin W', b.repr Q q • dct2DBasis H' W' q.1 q.2 := by
    conv_lhs => rw [← b.sum_repr Q]
    refine Finset.sum_congr rfl fun q _ ↦ by rw [hb_apply]
  have hcoeff : ∀ p : Fin H' × Fin W',
      b.repr Q p = (dctScale H' p.1 * dctScale W' p.2) ^ 2 * dct2DProj p.1 p.2 Q := by
    intro p
    have hproj := congrArg (dct2DProjLinear p.1 p.2) hQ
    simp only [map_sum, map_smul, dct2DProjLinear_apply, dct2DProj_dct2DBasis,
      smul_eq_mul] at hproj
    rw [Finset.sum_eq_single p] at hproj
    · simp only [↓reduceIte] at hproj
      calc
        b.repr Q p = b.repr Q p * ((dctScale H' p.1) ^ 2 * dct1DNormSq H' p.1) *
            ((dctScale W' p.2) ^ 2 * dct1DNormSq W' p.2) := by
          rw [dctScale_sq_mul_dct1DNormSq, dctScale_sq_mul_dct1DNormSq]; ring
        _ = (dctScale H' p.1 * dctScale W' p.2) ^ 2 *
            (b.repr Q p * (dct1DNormSq H' p.1 * dct1DNormSq W' p.2)) := by ring
        _ = (dctScale H' p.1 * dctScale W' p.2) ^ 2 * dct2DProj p.1 p.2 Q := by rw [← hproj]
    · intro q _ hqp
      have hne : (p.1, p.2) ≠ (q.1, q.2) := fun h ↦ hqp (by cases p; cases q; exact h.symm)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ p) habs
  conv_lhs => rw [hQ]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hcoeff p]

/-- Two-dimensional DCT-II Parseval energy identity: the squared Frobenius norm of `Q` equals the
weighted sum of squared spectral projections `dct2DProj p.1 p.2 Q`. -/
theorem norm_sq_eq_sum_dct2DProj_sq {H' W' : ℕ} (Q : Matrix (Fin H') (Fin W') ℝ) :
    ‖Q‖ ^ 2 = ∑ p : Fin H' × Fin W',
      (dctScale H' p.1 * dctScale W' p.2) ^ 2 * (dct2DProj p.1 p.2 Q) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 1 [eq_sum_dct2DProj_smul_dct2DBasis Q]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [frobenius_inner_smul_left_real, ← dct2DProj_eq_inner_left]
  ring

/-- Bundled `OrthonormalBasis` of `Matrix (Fin H') (Fin W') ℝ` formed by the normalized 2-D DCT-II
basis matrices under the Frobenius inner product. -/
noncomputable def normDCT2DOrthonormalBasis (H' W' : ℕ) :
    OrthonormalBasis (Fin H' × Fin W') ℝ (Matrix (Fin H') (Fin W') ℝ) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_normDCT2DBasis H' W') (by
    rw [eq_bot_iff]
    intro Q hQ
    change Q = 0
    have hnorm0 : ‖Q‖ ^ 2 = 0 := by
      rw [norm_sq_eq_sum_dct2DProj_sq Q]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hp : ⟪normDCT2DBasis H' W' p, Q⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ Q).mp hQ (normDCT2DBasis H' W' p)
          (@Submodule.subset_span ℝ (Matrix (Fin H') (Fin W') ℝ) _ _
            Matrix.frobeniusInnerProductSpace.toModule
            (Set.range (normDCT2DBasis H' W')) (normDCT2DBasis H' W' p) ⟨p, rfl⟩)
      rw [normDCT2DBasis_def, frobenius_inner_smul_left_real, ← dct2DProj_eq_inner_left] at hp
      calc
        (dctScale H' p.1 * dctScale W' p.2) ^ 2 * (dct2DProj p.1 p.2 Q) ^ 2 =
            ((dctScale H' p.1 * dctScale W' p.2) * dct2DProj p.1 p.2 Q) ^ 2 := by ring
        _ = 0 := by rw [hp]; ring
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

@[simp, grind =]
lemma normDCT2DOrthonormalBasis_apply (H' W' : ℕ) (p : Fin H' × Fin W') :
    normDCT2DOrthonormalBasis H' W' p = normDCT2DBasis H' W' p := by
  simp [normDCT2DOrthonormalBasis]

@[simp, grind =]
lemma normDCT2DOrthonormalBasis_repr_apply {H' W' : ℕ}
    (Q : Matrix (Fin H') (Fin W') ℝ) (p : Fin H' × Fin W') :
    (normDCT2DOrthonormalBasis H' W').repr Q p =
      (dctScale H' p.1 * dctScale W' p.2) * dct2DProj p.1 p.2 Q := by
  rw [OrthonormalBasis.repr_apply_apply, normDCT2DOrthonormalBasis_apply, normDCT2DBasis_def,
    frobenius_inner_smul_left_real, ← dct2DProj_eq_inner_left]

/-- Full 2-D DCT-II linear isomorphism mapping each `H' × W'` feature map `Q` to its complete
spectral coefficient table `fun p : Fin H' × Fin W' ↦ dct2DProj p.1 p.2 Q`. -/
noncomputable def dct2DFullEquiv (H' W' : ℕ) :
    Matrix (Fin H') (Fin W') ℝ ≃ₗ[ℝ] (Fin H' × Fin W' → ℝ) where
  toFun Q p := dct2DProj p.1 p.2 Q
  map_add' Q₁ Q₂ := by ext p; exact dct2DProj_add p.1 p.2 Q₁ Q₂
  map_smul' c Q := by ext p; simp [dct2DProj_smul]
  invFun coeff := ∑ p : Fin H' × Fin W',
    ((dctScale H' p.1 * dctScale W' p.2) ^ 2 * coeff p) • dct2DBasis H' W' p.1 p.2
  left_inv Q := (eq_sum_dct2DProj_smul_dct2DBasis Q).symm
  right_inv coeff := by
    ext ⟨u, v⟩
    change dct2DProjLinear u v _ = coeff (u, v)
    simp only [map_sum, map_smul, dct2DProjLinear_apply, dct2DProj_dct2DBasis, smul_eq_mul]
    rw [Finset.sum_eq_single (u, v)]
    · simp only [↓reduceIte]
      calc
        ((dctScale H' u * dctScale W' v) ^ 2 * coeff (u, v)) *
            (dct1DNormSq H' u * dct1DNormSq W' v) =
            ((dctScale H' u) ^ 2 * dct1DNormSq H' u) *
              ((dctScale W' v) ^ 2 * dct1DNormSq W' v) * coeff (u, v) := by ring
        _ = 1 * 1 * coeff (u, v) := by
          rw [dctScale_sq_mul_dct1DNormSq, dctScale_sq_mul_dct1DNormSq]
        _ = coeff (u, v) := by ring
    · intro q _ hq
      have hne : (u, v) ≠ (q.1, q.2) := fun h ↦ hq (by cases q; exact h.symm)
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ (u, v)) habs

@[simp, grind =]
lemma dct2DFullEquiv_apply {H' W' : ℕ} (Q : Matrix (Fin H') (Fin W') ℝ) (p : Fin H' × Fin W') :
    dct2DFullEquiv H' W' Q p = dct2DProj p.1 p.2 Q := by rfl

@[simp, grind =]
lemma dct2DFullEquiv_symm_apply {H' W' : ℕ} (coeff : Fin H' × Fin W' → ℝ) :
    (dct2DFullEquiv H' W').symm coeff =
      ∑ p : Fin H' × Fin W',
        ((dctScale H' p.1 * dctScale W' p.2) ^ 2 * coeff p) • dct2DBasis H' W' p.1 p.2 := by rfl

/-! ### Global Average Pooling vs Multi-Spectral 2-D DCT -/

/-- Two-dimensional Global Average Pooling (GAP) $\frac{1}{H' W'} \sum_{h,w} \mathbf{Q}[h, w]$ of a
feature map `Q : Matrix (Fin H') (Fin W') ℝ`. -/
noncomputable def globalAvgPool2D {H' W' : ℕ} (Q : Matrix (Fin H') (Fin W') ℝ) : ℝ :=
  (∑ h : Fin H', ∑ w : Fin W', Q h w) / ((H' : ℝ) * (W' : ℝ))

lemma globalAvgPool2D_def {H' W' : ℕ} (Q : Matrix (Fin H') (Fin W') ℝ) :
    globalAvgPool2D Q = (∑ h : Fin H', ∑ w : Fin W', Q h w) / ((H' : ℝ) * (W' : ℝ)) := by rfl

@[simp, grind =]
lemma globalAvgPool2D_zero {H' W' : ℕ} :
    globalAvgPool2D (0 : Matrix (Fin H') (Fin W') ℝ) = 0 := by simp [globalAvgPool2D]

lemma globalAvgPool2D_add {H' W' : ℕ} (Q₁ Q₂ : Matrix (Fin H') (Fin W') ℝ) :
    globalAvgPool2D (Q₁ + Q₂) = globalAvgPool2D Q₁ + globalAvgPool2D Q₂ := by
  simp only [globalAvgPool2D, Matrix.add_apply, Finset.sum_add_distrib, add_div]

lemma globalAvgPool2D_smul {H' W' : ℕ} (c : ℝ) (Q : Matrix (Fin H') (Fin W') ℝ) :
    globalAvgPool2D (c • Q) = c * globalAvgPool2D Q := by
  simp only [globalAvgPool2D, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

lemma globalAvgPool2D_const {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W') (c : ℝ) :
    globalAvgPool2D (fun (_ : Fin H') (_ : Fin W') ↦ c) = c := by
  have hHR : (H' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hWR : (W' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  unfold globalAvgPool2D
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The `(0, 0)` DC spectral projection equals the sum of all spatial entries of `Q`. -/
@[simp, grind =]
theorem dct2DProj_zero_zero {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W')
    (Q : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProj ⟨0, hH⟩ ⟨0, hW⟩ Q = ∑ h : Fin H', ∑ w : Fin W', Q h w := by
  simp [dct2DProj]

/-- Global Average Pooling equals the `(0, 0)` DC 2-D DCT projection divided by `H' * W'`. -/
theorem globalAvgPool2D_eq_dct2DProj_dc {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W')
    (Q : Matrix (Fin H') (Fin W') ℝ) :
    globalAvgPool2D Q = dct2DProj ⟨0, hH⟩ ⟨0, hW⟩ Q / ((H' : ℝ) * (W' : ℝ)) := by
  rw [dct2DProj_zero_zero, globalAvgPool2D_def]

/-- Conversely, the `(0, 0)` DC 2-D DCT projection equals `(H' * W') * globalAvgPool2D Q`. -/
theorem dct2DProj_dc_eq_mul_globalAvgPool2D {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W')
    (Q : Matrix (Fin H') (Fin W') ℝ) :
    dct2DProj ⟨0, hH⟩ ⟨0, hW⟩ Q = ((H' : ℝ) * (W' : ℝ)) * globalAvgPool2D Q := by
  have hHR : (H' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hWR : (W' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  rw [globalAvgPool2D_eq_dct2DProj_dc hH hW Q]; field_simp

/-- Global Average Pooling annihilates every non-DC 2-D DCT basis mode `(u, v) ≠ (0, 0)`. -/
theorem globalAvgPool2D_dct2DBasis_eq_zero_of_ne_dc {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W')
    {u : Fin H'} {v : Fin W'} (huv : (u, v) ≠ (⟨0, hH⟩, ⟨0, hW⟩)) :
    globalAvgPool2D (dct2DBasis H' W' u v) = 0 := by
  rw [globalAvgPool2D_eq_dct2DProj_dc hH hW, dct2DProj_dct2DBasis]
  simp [huv.symm]

/-- Every 2-D DCT basis mode has strictly positive self-projection `0 < dct2DProj u v F_{u,v}`. -/
theorem dct2DProj_self_dct2DBasis_pos {H' W' : ℕ} (u : Fin H') (v : Fin W') :
    0 < dct2DProj u v (dct2DBasis H' W' u v) := by
  rw [dct2DProj_dct2DBasis]; simp [dct2DBasis_normSq_pos u v]

/-- Spectral-discarding vs multi-spectral preservation theorem: for every non-DC frequency
`(u, v) ≠ (0, 0)`, Global Average Pooling discards `dct2DBasis H' W' u v` to `0`, whereas
`dct2DProj u v` strictly separates it from `0`. -/
theorem gap_discards_nonDC_while_dct2DProj_preserves {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W')
    {u : Fin H'} {v : Fin W'} (huv : (u, v) ≠ (⟨0, hH⟩, ⟨0, hW⟩)) :
    globalAvgPool2D (dct2DBasis H' W' u v) = 0 ∧
      0 < dct2DProj u v (dct2DBasis H' W' u v) :=
  ⟨globalAvgPool2D_dct2DBasis_eq_zero_of_ne_dc hH hW huv, dct2DProj_self_dct2DBasis_pos u v⟩

/-- Perturbing any feature map `Q` by any linear combination of non-DC DCT modes leaves
`globalAvgPool2D` unchanged while shifting each non-DC spectral projection `dct2DProj u v` by
`c (u, v) * (dct1DNormSq H' u * dct1DNormSq W' v)`. -/
theorem globalAvgPool2D_add_nonDC_perturbation {H' W' : ℕ} (hH : 0 < H') (hW : 0 < W')
    (Q : Matrix (Fin H') (Fin W') ℝ) (c : Fin H' × Fin W' → ℝ) :
    let dc : Fin H' × Fin W' := (⟨0, hH⟩, ⟨0, hW⟩)
    let Δ : Matrix (Fin H') (Fin W') ℝ :=
      ∑ p ∈ Finset.univ.erase dc, c p • dct2DBasis H' W' p.1 p.2
    globalAvgPool2D (Q + Δ) = globalAvgPool2D Q ∧
      ∀ (u : Fin H') (v : Fin W'), (u, v) ≠ dc →
        dct2DProj u v (Q + Δ) =
          dct2DProj u v Q + c (u, v) * (dct1DNormSq H' u * dct1DNormSq W' v) := by
  intro dc Δ
  constructor
  · rw [globalAvgPool2D_add]
    suffices hΔ : globalAvgPool2D Δ = 0 by rw [hΔ, add_zero]
    rw [globalAvgPool2D_eq_dct2DProj_dc hH hW]
    change (dct2DProjLinear ⟨0, hH⟩ ⟨0, hW⟩ Δ) / ((H' : ℝ) * (W' : ℝ)) = 0
    rw [map_sum]
    have hsum : ∑ p ∈ Finset.univ.erase dc,
        dct2DProjLinear ⟨0, hH⟩ ⟨0, hW⟩ (c p • dct2DBasis H' W' p.1 p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_ne' : (⟨0, hH⟩, ⟨0, hW⟩) ≠ (p.1, p.2) := fun h ↦
        (Finset.mem_erase.mp hp).1 (by cases p; exact h.symm)
      rw [map_smul, dct2DProjLinear_apply, dct2DProj_dct2DBasis]
      simp [hp_ne']
    rw [hsum, zero_div]
  · intro u v huv
    rw [dct2DProj_add]; congr 1
    change dct2DProjLinear u v Δ = c (u, v) * (dct1DNormSq H' u * dct1DNormSq W' v)
    rw [map_sum, Finset.sum_eq_single (u, v)]
    · rw [map_smul, dct2DProjLinear_apply, dct2DProj_dct2DBasis]; simp
    · intro p _ hp
      have hp' : (u, v) ≠ (p.1, p.2) := fun h ↦ hp (by cases p; exact h.symm)
      rw [map_smul, dct2DProjLinear_apply, dct2DProj_dct2DBasis]; simp [hp']
    · intro habs; exact absurd (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩) habs

/-! ### Adaptive 2-D Average Pooling -/

/-- Start index $\lfloor \mathrm{idx} \cdot M / D \rfloor$ of adaptive pooling bin `idx`. -/
def poolStart (M D idx : ℕ) : ℕ := (idx * M) / D

lemma poolStart_def (M D idx : ℕ) : poolStart M D idx = (idx * M) / D := by rfl

/-- Exclusive end index $\lceil (\mathrm{idx} + 1) \cdot M / D \rceil =
((\mathrm{idx} + 1) \cdot M + D - 1) / D$ of adaptive pooling bin `idx`. -/
def poolEnd (M D idx : ℕ) : ℕ := ((idx + 1) * M + D - 1) / D

lemma poolEnd_def (M D idx : ℕ) : poolEnd M D idx = ((idx + 1) * M + D - 1) / D := by rfl

/-- Spatial index window $\{h \in \mathrm{Fin}\, M \mid \mathrm{poolStart}\, M\, D\, i \le h <
\mathrm{poolEnd}\, M\, D\, i\}$ of the `i`-th 1-D adaptive pooling bin. -/
def poolBin (M D : ℕ) (i : Fin D) : Finset (Fin M) :=
  Finset.univ.filter fun h : Fin M ↦ poolStart M D i.val ≤ h.val ∧ h.val < poolEnd M D i.val

lemma poolBin_def (M D : ℕ) (i : Fin D) :
    poolBin M D i =
      Finset.univ.filter fun h : Fin M ↦
        poolStart M D i.val ≤ h.val ∧ h.val < poolEnd M D i.val := by rfl

@[simp, grind =]
lemma mem_poolBin {M D : ℕ} (i : Fin D) (h : Fin M) :
    h ∈ poolBin M D i ↔ poolStart M D i.val ≤ h.val ∧ h.val < poolEnd M D i.val := by
  simp [poolBin]

@[simp, grind =]
lemma poolStart_self {M : ℕ} (i : Fin M) : poolStart M M i.val = i.val :=
  Nat.mul_div_cancel i.val i.pos

@[simp, grind =]
lemma poolEnd_self {M : ℕ} (i : Fin M) : poolEnd M M i.val = i.val + 1 := by
  have hM : 0 < M := i.pos
  unfold poolEnd
  have hrew : (i.val + 1) * M + M - 1 = (M - 1) + (i.val + 1) * M := by omega
  rw [hrew, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (by omega), zero_add]

@[simp, grind =]
lemma poolBin_self {M : ℕ} (i : Fin M) : poolBin M M i = {i} := by
  ext h
  simp only [mem_poolBin, poolStart_self, poolEnd_self, Finset.mem_singleton]
  exact ⟨fun ⟨_, _⟩ ↦ Fin.ext (by omega), fun h' ↦ by subst h'; omega⟩

lemma poolStart_lt_of_pos {M D : ℕ} (hM : 0 < M) (i : Fin D) : poolStart M D i.val < M :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right i.isLt hM)

lemma poolStart_lt_poolEnd {M D : ℕ} (hM : 0 < M) (i : Fin D) :
    poolStart M D i.val < poolEnd M D i.val := by
  have hD : 0 < D := i.pos
  unfold poolStart poolEnd
  have hineq : i.val * M + D ≤ (i.val + 1) * M + D - 1 := by
    have := Nat.add_one_mul i.val M; omega
  have hdiv := Nat.div_le_div_right (c := D) hineq
  rw [Nat.add_div_right _ hD] at hdiv; omega

/-- Every adaptive pooling bin `poolBin M D i` is nonempty whenever `0 < M`. -/
theorem poolBin_nonempty {M D : ℕ} (hM : 0 < M) (i : Fin D) : (poolBin M D i).Nonempty :=
  ⟨⟨poolStart M D i.val, poolStart_lt_of_pos hM i⟩,
    (mem_poolBin i _).mpr ⟨le_rfl, poolStart_lt_poolEnd hM i⟩⟩

@[simp, grind =]
lemma poolBin_one (M : ℕ) : poolBin M 1 0 = Finset.univ := by
  ext h
  simp only [mem_poolBin, poolStart, poolEnd, Fin.val_zero, zero_mul, zero_add, one_mul,
    Nat.div_one, Finset.mem_univ, iff_true]
  have := h.isLt; omega

/-- Two-dimensional adaptive average pooling mapping `Q : Matrix (Fin N) (Fin E_c) ℝ` to
`Matrix (Fin H_dct) (Fin W_dct) ℝ` by averaging over `poolBin N H_dct i ×ˢ poolBin E_c W_dct j`. -/
noncomputable def adaptiveAvgPool2D (H_dct W_dct : ℕ) {N E_c : ℕ}
    (Q : Matrix (Fin N) (Fin E_c) ℝ) : Matrix (Fin H_dct) (Fin W_dct) ℝ :=
  fun i j ↦
    (∑ h ∈ poolBin N H_dct i, ∑ w ∈ poolBin E_c W_dct j, Q h w) /
      (((poolBin N H_dct i).card : ℝ) * ((poolBin E_c W_dct j).card : ℝ))

lemma adaptiveAvgPool2D_def (H_dct W_dct : ℕ) {N E_c : ℕ} (Q : Matrix (Fin N) (Fin E_c) ℝ) :
    adaptiveAvgPool2D H_dct W_dct Q = fun i j ↦
      (∑ h ∈ poolBin N H_dct i, ∑ w ∈ poolBin E_c W_dct j, Q h w) /
        (((poolBin N H_dct i).card : ℝ) * ((poolBin E_c W_dct j).card : ℝ)) := by rfl

@[simp, grind =]
lemma adaptiveAvgPool2D_apply (H_dct W_dct : ℕ) {N E_c : ℕ}
    (Q : Matrix (Fin N) (Fin E_c) ℝ) (i : Fin H_dct) (j : Fin W_dct) :
    adaptiveAvgPool2D H_dct W_dct Q i j =
      (∑ h ∈ poolBin N H_dct i, ∑ w ∈ poolBin E_c W_dct j, Q h w) /
        (((poolBin N H_dct i).card : ℝ) * ((poolBin E_c W_dct j).card : ℝ)) := by rfl

/-- Product-finset formulation of `adaptiveAvgPool2D` over
`poolBin N H_dct i ×ˢ poolBin E_c W_dct j`. -/
lemma adaptiveAvgPool2D_apply_product (H_dct W_dct : ℕ) {N E_c : ℕ}
    (Q : Matrix (Fin N) (Fin E_c) ℝ) (i : Fin H_dct) (j : Fin W_dct) :
    adaptiveAvgPool2D H_dct W_dct Q i j =
      (∑ p ∈ poolBin N H_dct i ×ˢ poolBin E_c W_dct j, Q p.1 p.2) /
        ((poolBin N H_dct i ×ˢ poolBin E_c W_dct j).card : ℝ) := by
  rw [adaptiveAvgPool2D_apply, Finset.sum_product, Finset.card_product, Nat.cast_mul]

/-- When `(H_dct, W_dct) = (N, E_c)`, `adaptiveAvgPool2D N E_c` is the exact identity operator. -/
@[simp, grind =]
theorem adaptiveAvgPool2D_self {N E_c : ℕ} (Q : Matrix (Fin N) (Fin E_c) ℝ) :
    adaptiveAvgPool2D N E_c Q = Q := by
  ext i j; simp [adaptiveAvgPool2D]

/-- Adaptive 2-D average pooling to `(1, 1)` coincides with `globalAvgPool2D Q`. -/
@[grind =]
theorem adaptiveAvgPool2D_one_one {N E_c : ℕ} (Q : Matrix (Fin N) (Fin E_c) ℝ) :
    adaptiveAvgPool2D 1 1 Q 0 0 = globalAvgPool2D Q := by
  simp [adaptiveAvgPool2D, globalAvgPool2D]

@[simp, grind =]
theorem adaptiveAvgPool2D_zero (H_dct W_dct : ℕ) {N E_c : ℕ} :
    adaptiveAvgPool2D H_dct W_dct (0 : Matrix (Fin N) (Fin E_c) ℝ) = 0 := by
  ext i j; simp [adaptiveAvgPool2D]

theorem adaptiveAvgPool2D_add (H_dct W_dct : ℕ) {N E_c : ℕ}
    (Q₁ Q₂ : Matrix (Fin N) (Fin E_c) ℝ) :
    adaptiveAvgPool2D H_dct W_dct (Q₁ + Q₂) =
      adaptiveAvgPool2D H_dct W_dct Q₁ + adaptiveAvgPool2D H_dct W_dct Q₂ := by
  ext i j; simp only [adaptiveAvgPool2D_apply, Matrix.add_apply, Finset.sum_add_distrib, add_div]

theorem adaptiveAvgPool2D_smul (H_dct W_dct : ℕ) {N E_c : ℕ}
    (c : ℝ) (Q : Matrix (Fin N) (Fin E_c) ℝ) :
    adaptiveAvgPool2D H_dct W_dct (c • Q) = c • adaptiveAvgPool2D H_dct W_dct Q := by
  ext i j
  simp only [adaptiveAvgPool2D_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_div_assoc]

/-- Constant spatial feature maps are preserved by `adaptiveAvgPool2D` whenever `0 < N` and
`0 < E_c`. -/
theorem adaptiveAvgPool2D_const (H_dct W_dct : ℕ) {N E_c : ℕ}
    (hN : 0 < N) (hEc : 0 < E_c) (c : ℝ) :
    adaptiveAvgPool2D H_dct W_dct (Matrix.of fun (_ : Fin N) (_ : Fin E_c) ↦ c) =
      Matrix.of fun _ _ ↦ c := by
  ext i j
  have h1 : ((poolBin N H_dct i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (poolBin_nonempty hN i))
  have h2 : ((poolBin E_c W_dct j).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (poolBin_nonempty hEc j))
  rw [adaptiveAvgPool2D_apply]
  simp only [Matrix.of_apply, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- `adaptiveAvgPool2D H_dct W_dct` is continuous on `Matrix (Fin N) (Fin E_c) ℝ`. -/
theorem continuous_adaptiveAvgPool2D (H_dct W_dct : ℕ) {N E_c : ℕ} :
    Continuous (adaptiveAvgPool2D H_dct W_dct :
      Matrix (Fin N) (Fin E_c) ℝ → Matrix (Fin H_dct) (Fin W_dct) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  unfold adaptiveAvgPool2D; fun_prop

/-! ### Channel Splitting, Multi-Spectral Concatenation, and MSCA Layer -/

/-- Split a batch-channel-spatial tensor with `n * chPerGroup` channels into `n` contiguous
channel groups of width `chPerGroup` via `finProdFinEquiv`. -/
def splitChannelGroups {B n chPerGroup H' W' : ℕ}
    (X : Fin B → Fin (n * chPerGroup) → Matrix (Fin H') (Fin W') ℝ)
    (k : Fin n) : Fin B → Fin chPerGroup → Matrix (Fin H') (Fin W') ℝ :=
  fun b j ↦ X b (finProdFinEquiv (k, j))

lemma splitChannelGroups_def {B n chPerGroup H' W' : ℕ}
    (X : Fin B → Fin (n * chPerGroup) → Matrix (Fin H') (Fin W') ℝ) (k : Fin n) :
    splitChannelGroups X k = fun b j ↦ X b (finProdFinEquiv (k, j)) := by rfl

@[simp, grind =]
lemma splitChannelGroups_apply {B n chPerGroup H' W' : ℕ}
    (X : Fin B → Fin (n * chPerGroup) → Matrix (Fin H') (Fin W') ℝ)
    (k : Fin n) (b : Fin B) (j : Fin chPerGroup) :
    splitChannelGroups X k b j = X b (finProdFinEquiv (k, j)) := by rfl

/-- Concatenate `n` groupwise spectral descriptors `Fin B → Fin chPerGroup → ℝ` along the channel
axis into `Fin B → Fin (n * chPerGroup) → ℝ`. -/
def concatSpectralGroups {B n chPerGroup : ℕ}
    (F : Fin n → Fin B → Fin chPerGroup → ℝ) : Fin B → Fin (n * chPerGroup) → ℝ :=
  fun b c ↦ F (finProdFinEquiv.symm c).1 b (finProdFinEquiv.symm c).2

lemma concatSpectralGroups_def {B n chPerGroup : ℕ} (F : Fin n → Fin B → Fin chPerGroup → ℝ) :
    concatSpectralGroups F =
      fun b c ↦ F (finProdFinEquiv.symm c).1 b (finProdFinEquiv.symm c).2 := by rfl

@[simp, grind =]
lemma concatSpectralGroups_apply {B n chPerGroup : ℕ}
    (F : Fin n → Fin B → Fin chPerGroup → ℝ) (b : Fin B) (c : Fin (n * chPerGroup)) :
    concatSpectralGroups F b c =
      F (finProdFinEquiv.symm c).1 b (finProdFinEquiv.symm c).2 := by rfl

@[grind =]
lemma concatSpectralGroups_finProdFinEquiv {B n chPerGroup : ℕ}
    (F : Fin n → Fin B → Fin chPerGroup → ℝ) (b : Fin B) (k : Fin n) (j : Fin chPerGroup) :
    concatSpectralGroups F b (finProdFinEquiv (k, j)) = F k b j := by
  simp [concatSpectralGroups]

/-- Groupwise spectral projection $\mathbf{Freq}^k = \mathrm{2DDCT}^{u_k, v_k}(\mathbf{H}_{c,k})$
computed after pooling each channel map in group `k` to `(H_dct, W_dct)`. -/
noncomputable def groupDCTFreq {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (k : Fin n) : Fin B → Fin chPerGroup → ℝ :=
  fun b j ↦
    dct2DProj (freqs k).1 (freqs k).2
      (splitChannelGroups (fun b' c' ↦ adaptiveAvgPool2D H_dct W_dct (H_in b' c')) k b j)

lemma groupDCTFreq_def {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) (k : Fin n) :
    groupDCTFreq freqs H_in k = fun b j ↦
      dct2DProj (freqs k).1 (freqs k).2
        (splitChannelGroups (fun b' c' ↦ adaptiveAvgPool2D H_dct W_dct (H_in b' c')) k b j) :=
  by rfl

@[simp, grind =]
lemma groupDCTFreq_apply {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (k : Fin n) (b : Fin B) (j : Fin chPerGroup) :
    groupDCTFreq freqs H_in k b j =
      dct2DProj (freqs k).1 (freqs k).2
        (adaptiveAvgPool2D H_dct W_dct (H_in b (finProdFinEquiv (k, j)))) := by rfl

/-- Concatenated multi-spectral descriptor
$\mathbf{Y}_{\mathrm{dct}} = \mathrm{Concat}([\mathbf{Freq}^0, \dots, \mathbf{Freq}^{n-1}])$. -/
noncomputable def multiSpectralDescriptor {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    Fin B → Fin (n * chPerGroup) → ℝ :=
  concatSpectralGroups (groupDCTFreq freqs H_in)

lemma multiSpectralDescriptor_def {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    multiSpectralDescriptor freqs H_in = concatSpectralGroups (groupDCTFreq freqs H_in) := by rfl

@[simp, grind =]
lemma multiSpectralDescriptor_apply {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    multiSpectralDescriptor freqs H_in b c =
      dct2DProj (freqs (finProdFinEquiv.symm c).1).1 (freqs (finProdFinEquiv.symm c).1).2
        (adaptiveAvgPool2D H_dct W_dct (H_in b c)) := by
  simp only [multiSpectralDescriptor_def, concatSpectralGroups_apply, groupDCTFreq_apply,
    Prod.mk.eta, Equiv.apply_symm_apply]

@[simp, grind =]
lemma multiSpectralDescriptor_zero {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct) :
    multiSpectralDescriptor freqs
      (0 : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) = 0 := by
  ext b c; simp

theorem continuous_multiSpectralDescriptor {B n chPerGroup H_dct W_dct N E_c : ℕ}
    (freqs : Fin n → Fin H_dct × Fin W_dct) :
    Continuous (multiSpectralDescriptor freqs :
      (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) →
        (Fin B → Fin (n * chPerGroup) → ℝ)) := by
  refine continuous_pi fun b ↦ continuous_pi fun c ↦ ?_
  simp only [multiSpectralDescriptor_apply]
  exact (continuous_dct2DProj _ _).comp
    ((continuous_adaptiveAvgPool2D H_dct W_dct).comp
      ((continuous_apply c).comp (continuous_apply b)))

/-- Scalar Rectified Linear Unit (ReLU) activation $\mathrm{ReLU}(x) = \max(x, 0)$. -/
def reluScalar (x : ℝ) : ℝ := max x 0

lemma reluScalar_def (x : ℝ) : reluScalar x = max x 0 := by rfl

@[simp, grind =]
lemma reluScalar_zero : reluScalar 0 = 0 := max_self 0

lemma reluScalar_nonneg (x : ℝ) : 0 ≤ reluScalar x := le_max_right x 0

lemma reluScalar_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluScalar x = x := max_eq_left hx

lemma reluScalar_of_nonpos {x : ℝ} (hx : x ≤ 0) : reluScalar x = 0 := max_eq_right hx

theorem continuous_reluScalar : Continuous reluScalar := continuous_id.max continuous_const

/-- Multi-Spectral Channel Attention (`MSCALayer`) parameterized by `n` channel groups of width
`chPerGroup` (`L_c = n * chPerGroup`), DCT analysis grid `(H_dct, W_dct)`, bottleneck hidden width
`L_red`, pre-selected non-trainable 2-D DCT frequencies `freqs`, and bottleneck affine layers
`fc1` and `fc2`. -/
@[ext]
structure MSCALayer (n chPerGroup H_dct W_dct L_red : ℕ) where
  /-- Pre-selected non-trainable 2-D DCT frequency indices `(u_k, v_k)` for each channel group. -/
  freqs : Fin n → Fin H_dct × Fin W_dct
  /-- First bottleneck fully connected layer mapping `n * chPerGroup → L_red`. -/
  fc1 : NeuralNetwork.AffineLayer (n * chPerGroup) L_red
  /-- Second bottleneck fully connected layer mapping `L_red → n * chPerGroup`. -/
  fc2 : NeuralNetwork.AffineLayer L_red (n * chPerGroup)

namespace MSCALayer

/-- Channel attention weights
$\mathbf{W}_{\mathrm{att}} =
\sigma(\mathrm{FC}_2(\mathrm{ReLU}(\mathrm{FC}_1(\mathbf{Y}_{\mathrm{dct}}))))$
produced by an `MSCALayer`. -/
noncomputable def attentionWeights {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    Fin B → Fin (n * chPerGroup) → ℝ :=
  let Y_dct := multiSpectralDescriptor L.freqs H_in
  fun b c ↦ Real.sigmoid
    (L.fc2.eval (NeuralNetwork.multidimAct reluScalar (L.fc1.eval (Y_dct b))) c)

lemma attentionWeights_def {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    L.attentionWeights H_in = fun b c ↦ Real.sigmoid
      (L.fc2.eval (NeuralNetwork.multidimAct reluScalar
        (L.fc1.eval (multiSpectralDescriptor L.freqs H_in b))) c) := by rfl

@[simp, grind =]
lemma attentionWeights_apply {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    L.attentionWeights H_in b c = Real.sigmoid
      (L.fc2.eval (NeuralNetwork.multidimAct reluScalar
        (L.fc1.eval (multiSpectralDescriptor L.freqs H_in b))) c) := by rfl

/-- Feature rescaling operator $\mathbf{H}_{\mathrm{out}}[b, c, h, w] =
\mathbf{H}_{\mathrm{in}}[b, c, h, w] \cdot \mathbf{W}_{\mathrm{att}}[b, c]$ on the unpooled input
tensor `H_in`. -/
noncomputable def eval {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ :=
  fun b c h w ↦ H_in b c h w * L.attentionWeights H_in b c

lemma eval_def {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    L.eval H_in = fun b c h w ↦ H_in b c h w * L.attentionWeights H_in b c := by rfl

@[simp, grind =]
lemma eval_apply {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) (h : Fin N) (w : Fin E_c) :
    L.eval H_in b c h w = H_in b c h w * L.attentionWeights H_in b c := by rfl

lemma eval_apply_matrix {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    L.eval H_in b c = L.attentionWeights H_in b c • H_in b c := by
  ext h w; rw [L.eval_apply]; simp [mul_comm]

/-- Sequential composition $\mathbf{H}^{(i+1)} = \mathrm{MSCA}_i(\mathbf{H}^{(i)})$ of a stack of
`MSCALayer` modules. -/
noncomputable def evalStack {B n chPerGroup H_dct W_dct L_red N E_c : ℕ} :
    List (MSCALayer n chPerGroup H_dct W_dct L_red) →
    (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) →
    (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
  | [], H_in => H_in
  | L :: rest, H_in => evalStack rest (L.eval H_in)

@[simp, grind =]
lemma evalStack_nil {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    evalStack ([] : List (MSCALayer n chPerGroup H_dct W_dct L_red)) H_in = H_in := by rfl

@[simp, grind =]
lemma evalStack_cons {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (rest : List (MSCALayer n chPerGroup H_dct W_dct L_red))
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    evalStack (L :: rest) H_in = evalStack rest (L.eval H_in) := by rfl

@[simp, grind =]
lemma evalStack_append {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (l₁ l₂ : List (MSCALayer n chPerGroup H_dct W_dct L_red))
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    evalStack (l₁ ++ l₂) H_in = evalStack l₂ (evalStack l₁ H_in) := by
  induction l₁ generalizing H_in with
  | nil => rfl
  | cons L rest ih => exact ih (L.eval H_in)

/-- Total trainable scalar parameters in an `MSCALayer`, residing in `fc1` and `fc2`. -/
def trainableParamCount {n chPerGroup H_dct W_dct L_red : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red) : ℕ :=
  L.fc1.paramCount + L.fc2.paramCount

lemma trainableParamCount_def {n chPerGroup H_dct W_dct L_red : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red) :
    L.trainableParamCount = L.fc1.paramCount + L.fc2.paramCount := by rfl

@[simp, grind =]
theorem trainableParamCount_eq {n chPerGroup H_dct W_dct L_red : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red) :
    L.trainableParamCount =
      L_red * (n * chPerGroup + 1) + n * chPerGroup * (L_red + 1) := by rfl

/-- Total trainable scalar parameters across a stack of `MSCALayer` modules. -/
def stackTrainableParamCount {n chPerGroup H_dct W_dct L_red : ℕ}
    (layers : List (MSCALayer n chPerGroup H_dct W_dct L_red)) : ℕ :=
  (layers.map trainableParamCount).sum

@[simp, grind =]
lemma stackTrainableParamCount_nil {n chPerGroup H_dct W_dct L_red : ℕ} :
    stackTrainableParamCount ([] : List (MSCALayer n chPerGroup H_dct W_dct L_red)) = 0 := by rfl

@[simp, grind =]
lemma stackTrainableParamCount_cons {n chPerGroup H_dct W_dct L_red : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (rest : List (MSCALayer n chPerGroup H_dct W_dct L_red)) :
    stackTrainableParamCount (L :: rest) =
      L.trainableParamCount + stackTrainableParamCount rest := by rfl

/-! #### Structural Properties of `MSCALayer` and `evalStack` -/

/-- Every MSCA attention weight is strictly positive (`0 < W_att[b, c]`). -/
theorem attentionWeights_pos {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    0 < L.attentionWeights H_in b c := by
  rw [L.attentionWeights_apply]; exact Real.sigmoid_pos _

/-- Every MSCA attention weight is strictly bounded above by `1` (`W_att[b, c] < 1`). -/
theorem attentionWeights_lt_one {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    L.attentionWeights H_in b c < 1 := by
  rw [L.attentionWeights_apply]; exact Real.sigmoid_lt_one _

/-- Every MSCA attention weight lies in the open unit interval `Set.Ioo 0 1`. -/
theorem attentionWeights_mem_Ioo {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    L.attentionWeights H_in b c ∈ Set.Ioo 0 1 :=
  ⟨L.attentionWeights_pos H_in b c, L.attentionWeights_lt_one H_in b c⟩

/-- Support preservation: `L.eval H_in b c h w = 0 ↔ H_in b c h w = 0`. -/
@[grind =]
theorem eval_eq_zero_iff {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) (h : Fin N) (w : Fin E_c) :
    L.eval H_in b c h w = 0 ↔ H_in b c h w = 0 := by
  rw [eval_apply, mul_eq_zero]
  exact or_iff_left (L.attentionWeights_pos H_in b c).ne'

/-- Strict positivity preservation: `0 < L.eval H_in b c h w ↔ 0 < H_in b c h w`. -/
@[grind =]
theorem eval_pos_iff {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) (h : Fin N) (w : Fin E_c) :
    0 < L.eval H_in b c h w ↔ 0 < H_in b c h w :=
  mul_pos_iff_of_pos_right (L.attentionWeights_pos H_in b c)

/-- Strict negativity preservation: `L.eval H_in b c h w < 0 ↔ H_in b c h w < 0`. -/
@[grind =]
theorem eval_neg_iff {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) (h : Fin N) (w : Fin E_c) :
    L.eval H_in b c h w < 0 ↔ H_in b c h w < 0 := by
  rw [eval_apply]
  have hw := L.attentionWeights_pos H_in b c
  exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ mul_neg_of_neg_of_pos hlt hw⟩

@[simp, grind =]
theorem eval_tensor_eq_zero_iff {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    L.eval H_in = 0 ↔ H_in = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; ext; simp⟩
  ext b c h w
  exact (L.eval_eq_zero_iff H_in b c h w).mp (by simpa using congr($h0 b c h w))

@[simp, grind =]
theorem evalStack_eq_zero_iff {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (layers : List (MSCALayer n chPerGroup H_dct W_dct L_red))
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    evalStack layers H_in = 0 ↔ H_in = 0 := by
  induction layers generalizing H_in with
  | nil => rfl
  | cons L rest ih => rw [evalStack_cons, ih, eval_tensor_eq_zero_iff]

@[simp, grind =]
theorem evalStack_apply_pos_iff {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (layers : List (MSCALayer n chPerGroup H_dct W_dct L_red))
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) (h : Fin N) (w : Fin E_c) :
    0 < evalStack layers H_in b c h w ↔ 0 < H_in b c h w := by
  induction layers generalizing H_in with
  | nil => rfl
  | cons L rest ih => rw [evalStack_cons, ih, eval_pos_iff]

/-- Channelwise squared Frobenius norm identity for `L.eval H_in b c`. -/
theorem norm_eval_sq {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    ‖L.eval H_in b c‖ ^ 2 = (L.attentionWeights H_in b c) ^ 2 * ‖H_in b c‖ ^ 2 := by
  rw [eval_apply_matrix, norm_smul, Real.norm_of_nonneg (L.attentionWeights_pos H_in b c).le,
    mul_pow]

theorem norm_eval_sq_le {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    ‖L.eval H_in b c‖ ^ 2 ≤ ‖H_in b c‖ ^ 2 := by
  rw [norm_eval_sq]
  have hw0 := (L.attentionWeights_pos H_in b c).le
  have hw1 := (L.attentionWeights_lt_one H_in b c).le
  have hsq : (L.attentionWeights H_in b c) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ‖H_in b c‖]

theorem norm_eval_sq_lt_of_ne_zero {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    {b : Fin B} {c : Fin (n * chPerGroup)} (hbc : H_in b c ≠ 0) :
    ‖L.eval H_in b c‖ ^ 2 < ‖H_in b c‖ ^ 2 := by
  rw [norm_eval_sq]
  have hnorm_pos : 0 < ‖H_in b c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hbc) 2
  have hw0 := L.attentionWeights_pos H_in b c
  have hw1 := L.attentionWeights_lt_one H_in b c
  have hsq : (L.attentionWeights H_in b c) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Total squared Frobenius energy contraction of a single `MSCALayer`. -/
theorem sum_norm_eval_sq_le {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖L.eval H_in b c‖ ^ 2 ≤
      ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖H_in b c‖ ^ 2 :=
  Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦ L.norm_eval_sq_le H_in b c

/-- Strict total squared Frobenius energy contraction: whenever `H_in ≠ 0`, `L.eval H_in` has
strictly smaller total squared Frobenius energy than `H_in`. -/
theorem sum_norm_eval_sq_lt {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red)
    {H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ} (hH : H_in ≠ 0) :
    ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖L.eval H_in b c‖ ^ 2 <
      ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖H_in b c‖ ^ 2 := by
  have hex : ∃ b : Fin B, ∃ c : Fin (n * chPerGroup), H_in b c ≠ 0 := by
    by_contra! hall
    exact hH (funext fun b ↦ funext fun c ↦ hall b c)
  obtain ⟨b₀, c₀, hbc₀⟩ := hex
  refine Finset.sum_lt_sum (fun b _ ↦ Finset.sum_le_sum fun c _ ↦ L.norm_eval_sq_le H_in b c)
    ⟨b₀, Finset.mem_univ b₀, ?_⟩
  exact Finset.sum_lt_sum (fun c _ ↦ L.norm_eval_sq_le H_in b₀ c)
    ⟨c₀, Finset.mem_univ c₀, L.norm_eval_sq_lt_of_ne_zero H_in hbc₀⟩

/-- Total squared Frobenius energy contraction across any stack of `MSCALayer` modules. -/
theorem sum_norm_evalStack_sq_le {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (layers : List (MSCALayer n chPerGroup H_dct W_dct L_red))
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) :
    ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖evalStack layers H_in b c‖ ^ 2 ≤
      ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖H_in b c‖ ^ 2 := by
  induction layers generalizing H_in with
  | nil => exact le_rfl
  | cons L rest ih => exact (ih (L.eval H_in)).trans (L.sum_norm_eval_sq_le H_in)

/-- Strict total squared Frobenius energy contraction across any nonempty stack of `MSCALayer`
modules on any nonzero input tensor `H_in ≠ 0`. -/
theorem sum_norm_evalStack_sq_lt {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    {layers : List (MSCALayer n chPerGroup H_dct W_dct L_red)} (hlayers : layers ≠ [])
    {H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ} (hH : H_in ≠ 0) :
    ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖evalStack layers H_in b c‖ ^ 2 <
      ∑ b : Fin B, ∑ c : Fin (n * chPerGroup), ‖H_in b c‖ ^ 2 := by
  cases layers with
  | nil => exact absurd rfl hlayers
  | cons L rest =>
    exact (sum_norm_evalStack_sq_le rest (L.eval H_in)).trans_lt (L.sum_norm_eval_sq_lt hH)

/-- Continuity of `L.attentionWeights` as a map on batch-channel-spatial tensors. -/
theorem continuous_attentionWeights {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red) :
    Continuous (L.attentionWeights :
      (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) →
        (Fin B → Fin (n * chPerGroup) → ℝ)) := by
  refine continuous_pi fun b ↦ continuous_pi fun c ↦ ?_
  simp only [attentionWeights_apply]
  have hY : Continuous fun H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ ↦
      multiSpectralDescriptor L.freqs H_in b :=
    (continuous_apply b).comp (continuous_multiSpectralDescriptor L.freqs)
  have hmlp : Continuous fun y : Fin (n * chPerGroup) → ℝ ↦
      L.fc2.eval (NeuralNetwork.multidimAct reluScalar (L.fc1.eval y)) c :=
    (continuous_apply c).comp (L.fc2.continuous_eval.comp
      ((NeuralNetwork.continuous_multidimAct continuous_reluScalar).comp L.fc1.continuous_eval))
  exact continuous_sigmoid.comp (hmlp.comp hY)

/-- Continuity of `L.eval` as an operator on batch-channel-spatial tensors. -/
theorem continuous_eval {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (L : MSCALayer n chPerGroup H_dct W_dct L_red) :
    Continuous (L.eval :
      (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) →
        (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)) := by
  refine continuous_pi fun b ↦ continuous_pi fun c ↦ continuous_pi fun h ↦ continuous_pi fun w ↦ ?_
  simp only [eval_apply]
  have hin : Continuous fun H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ ↦
      H_in b c h w := by fun_prop
  have hw : Continuous fun H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ ↦
      L.attentionWeights H_in b c :=
    (continuous_apply c).comp ((continuous_apply b).comp L.continuous_attentionWeights)
  exact hin.mul hw

/-- Continuity of the multi-layer composition `evalStack layers`. -/
theorem continuous_evalStack {B n chPerGroup H_dct W_dct L_red N E_c : ℕ}
    (layers : List (MSCALayer n chPerGroup H_dct W_dct L_red)) :
    Continuous (evalStack layers :
      (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ) →
        (Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)) := by
  induction layers with
  | nil => exact continuous_id
  | cons L rest ih => exact ih.comp L.continuous_eval

/-- Parameter-freeness of multi-spectral DCT selection: two `MSCALayer` modules sharing `fc1` and
`fc2` have identical trainable parameter counts, independent of their DCT grid dimensions or
frequency assignments `freqs`. -/
theorem trainableParamCount_eq_of_fc_eq {n chPerGroup H_dct₁ W_dct₁ H_dct₂ W_dct₂ L_red : ℕ}
    {L₁ : MSCALayer n chPerGroup H_dct₁ W_dct₁ L_red}
    {L₂ : MSCALayer n chPerGroup H_dct₂ W_dct₂ L_red}
    (hfc1 : L₁.fc1 = L₂.fc1) (hfc2 : L₁.fc2 = L₂.fc2) :
    L₁.trainableParamCount = L₂.trainableParamCount := by
  rw [trainableParamCount_def, trainableParamCount_def, hfc1, hfc2]

/-! #### GAP Specialization and Concrete `(7, 7, 32, 4)` Non-DC Separation Witness -/

/-- GAP specialization theorem at matching spatial dimensions: when `(H_dct, W_dct) = (N, E_c)`
with `0 < N`, `0 < E_c`, and every group selects `(0, 0)`, every entry of
`multiSpectralDescriptor L.freqs H_in` equals `(N * E_c : ℝ) * globalAvgPool2D (H_in b c)`. -/
theorem multiSpectralDescriptor_eq_mul_globalAvgPool2D_of_all_dc
    {B n chPerGroup N E_c L_red : ℕ} (hN : 0 < N) (hEc : 0 < E_c)
    (L : MSCALayer n chPerGroup N E_c L_red)
    (hfreqs : ∀ k : Fin n, L.freqs k = (⟨0, hN⟩, ⟨0, hEc⟩))
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    multiSpectralDescriptor L.freqs H_in b c =
      ((N : ℝ) * (E_c : ℝ)) * globalAvgPool2D (H_in b c) := by
  rw [multiSpectralDescriptor_apply, adaptiveAvgPool2D_self, hfreqs,
    dct2DProj_dc_eq_mul_globalAvgPool2D hN hEc]

/-- GAP specialization theorem under `(1, 1)` adaptive pooling: an `MSCALayer` with
`H_dct = W_dct = 1` produces a `multiSpectralDescriptor` equal entrywise to
`globalAvgPool2D (H_in b c)`. -/
theorem multiSpectralDescriptor_one_one_eq_globalAvgPool2D {B n chPerGroup N E_c L_red : ℕ}
    (L : MSCALayer n chPerGroup 1 1 L_red)
    (H_in : Fin B → Fin (n * chPerGroup) → Matrix (Fin N) (Fin E_c) ℝ)
    (b : Fin B) (c : Fin (n * chPerGroup)) :
    multiSpectralDescriptor L.freqs H_in b c = globalAvgPool2D (H_in b c) := by
  have hf1 : (L.freqs (finProdFinEquiv.symm c).1).1 = ⟨0, zero_lt_one⟩ := Subsingleton.elim _ _
  have hf2 : (L.freqs (finProdFinEquiv.symm c).1).2 = ⟨0, zero_lt_one⟩ := Subsingleton.elim _ _
  rw [multiSpectralDescriptor_apply, hf1, hf2, dct2DProj_zero_zero]
  simpa using adaptiveAvgPool2D_one_one (H_in b c)

end MSCALayer

/-- Pre-selected injective 32-frequency 2-D DCT assignment `Fin 32 → Fin 7 × Fin 7` at the
concrete SCA module hyperparameters `(H_dct, W_dct, n, chPerGroup) = (7, 7, 32, 4)` (`L_c = 128`),
mapping group `k` to `(k / 7, k % 7)`. -/
def scaDefaultFreqs32x7x7 (k : Fin 32) : Fin 7 × Fin 7 :=
  (⟨k.val / 7, by omega⟩, ⟨k.val % 7, by omega⟩)

lemma scaDefaultFreqs32x7x7_def (k : Fin 32) :
    scaDefaultFreqs32x7x7 k = (⟨k.val / 7, by omega⟩, ⟨k.val % 7, by omega⟩) := by rfl

/-- All 32 channel groups in `scaDefaultFreqs32x7x7` receive pairwise distinct 2-D DCT frequencies
in `Fin 7 × Fin 7`. -/
theorem injective_scaDefaultFreqs32x7x7 : Function.Injective scaDefaultFreqs32x7x7 := by
  intro k₁ k₂ h
  simp only [scaDefaultFreqs32x7x7, Prod.mk.injEq, Fin.mk.injEq] at h
  apply Fin.ext
  have := Nat.div_add_mod k₁.val 7
  have := Nat.div_add_mod k₂.val 7
  omega

/-- Concrete non-vacuity and spectral-separation witness at the experimental dimensions
`H_dct = 7`, `W_dct = 7`, `n = 32`, `chPerGroup = 4` (`32 * 4 = 128` channels): there exist a
multi-spectral `MSCALayer 32 4 7 7 16` (`L_msca`), a DC-only GAP `MSCALayer 32 4 7 7 16` (`L_gap`)
sharing identical `fc1` and `fc2` layers (trainable parameter count `4240`), and a nonzero
oscillatory feature tensor `H_osc` on which GAP vanishes identically (so `L_gap` cannot distinguish
`H_osc` from `0`), while `L_msca` strictly separates `H_osc` from `0` in both its multi-spectral
descriptor and its channel attention weights. -/
theorem exists_msca_32_4_7_7_separates_gap_blind_mode :
    ∃ (L_msca L_gap : MSCALayer 32 4 7 7 16)
      (H_osc : Fin 1 → Fin (32 * 4) → Matrix (Fin 7) (Fin 7) ℝ),
      L_msca.fc1 = L_gap.fc1 ∧
      L_msca.fc2 = L_gap.fc2 ∧
      L_msca.trainableParamCount = L_gap.trainableParamCount ∧
      L_msca.trainableParamCount = 4240 ∧
      H_osc ≠ 0 ∧
      (∀ b c, globalAvgPool2D (H_osc b c) = 0) ∧
      multiSpectralDescriptor L_gap.freqs H_osc = 0 ∧
      L_gap.attentionWeights H_osc =
        L_gap.attentionWeights (0 : Fin 1 → Fin (32 * 4) → Matrix (Fin 7) (Fin 7) ℝ) ∧
      (∃ b c, 0 < multiSpectralDescriptor L_msca.freqs H_osc b c) ∧
      L_msca.attentionWeights H_osc ≠
        L_msca.attentionWeights (0 : Fin 1 → Fin (32 * 4) → Matrix (Fin 7) (Fin 7) ℝ) := by
  let Z : Fin 1 → Fin (32 * 4) → Matrix (Fin 7) (Fin 7) ℝ := 0
  let c₁ : Fin (32 * 4) := finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)
  let fc1 : NeuralNetwork.AffineLayer (32 * 4) 16 :=
    { weight := fun i c ↦ if i.val = 0 ∧ c = c₁ then 1 else 0, bias := 0 }
  let fc2 : NeuralNetwork.AffineLayer 16 (32 * 4) :=
    { weight := fun _ i ↦ if i.val = 0 then 1 else 0, bias := 0 }
  let L_msca : MSCALayer 32 4 7 7 16 := { freqs := scaDefaultFreqs32x7x7, fc1 := fc1, fc2 := fc2 }
  let L_gap : MSCALayer 32 4 7 7 16 :=
    { freqs := fun _ ↦ (⟨0, by decide⟩, ⟨0, by decide⟩), fc1 := fc1, fc2 := fc2 }
  let mode01 : Matrix (Fin 7) (Fin 7) ℝ := dct2DBasis 7 7 ⟨0, by decide⟩ ⟨1, by decide⟩
  let H_osc : Fin 1 → Fin (32 * 4) → Matrix (Fin 7) (Fin 7) ℝ := fun _ _ ↦ mode01
  have hne_dc : ((⟨0, by decide⟩ : Fin 7), (⟨1, by decide⟩ : Fin 7)) ≠
      (⟨0, by decide⟩, ⟨0, by decide⟩) := by decide
  have hmode_gap : globalAvgPool2D mode01 = 0 :=
    globalAvgPool2D_dct2DBasis_eq_zero_of_ne_dc (by decide) (by decide) hne_dc
  have hmode_proj_pos : 0 < dct2DProj ⟨0, by decide⟩ ⟨1, by decide⟩ mode01 :=
    dct2DProj_self_dct2DBasis_pos ⟨0, by decide⟩ ⟨1, by decide⟩
  have hH_ne_zero : H_osc ≠ 0 := by
    intro h0
    have h0m : mode01 = 0 := congr($h0 ⟨0, by decide⟩ c₁)
    have := hmode_proj_pos; rw [h0m, dct2DProj_zero] at this; exact lt_irrefl 0 this
  have hgap_desc : multiSpectralDescriptor L_gap.freqs H_osc = 0 := by
    ext b c
    rw [L_gap.multiSpectralDescriptor_eq_mul_globalAvgPool2D_of_all_dc (by decide) (by decide)
      (fun _ ↦ rfl), hmode_gap, mul_zero]; rfl
  have hgap_att : L_gap.attentionWeights H_osc = L_gap.attentionWeights Z := by
    ext b c; simp [Z, MSCALayer.attentionWeights, hgap_desc]
  have hc₁_msca_pos : 0 < multiSpectralDescriptor L_msca.freqs H_osc ⟨0, by decide⟩ c₁ := by
    have hk : (finProdFinEquiv.symm c₁).1 = ⟨1, by decide⟩ := by simp [c₁]
    have hfreq1 : L_msca.freqs ⟨1, by decide⟩ = (⟨0, by decide⟩, ⟨1, by decide⟩) := by decide
    rw [multiSpectralDescriptor_apply, hk, hfreq1, adaptiveAvgPool2D_self]
    exact hmode_proj_pos
  have hmsca_att_ne : L_msca.attentionWeights H_osc ≠ L_msca.attentionWeights Z := by
    intro heq
    have hval := congr($heq ⟨0, by decide⟩ c₁)
    simp only [Z, MSCALayer.attentionWeights_apply, multiSpectralDescriptor_zero, Pi.zero_apply,
      Real.sigmoid_inj] at hval
    change fc2.eval
        (NeuralNetwork.multidimAct reluScalar
          (fc1.eval (multiSpectralDescriptor scaDefaultFreqs32x7x7 H_osc ⟨0, by decide⟩))) c₁ =
      fc2.eval (NeuralNetwork.multidimAct reluScalar (fc1.eval 0)) c₁ at hval
    have hrhs : fc2.eval (NeuralNetwork.multidimAct reluScalar (fc1.eval 0)) c₁ = 0 := by
      simp [fc1, fc2, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
    rw [hrhs] at hval
    have hfc1_eval : ∀ i : Fin 16,
        fc1.eval (multiSpectralDescriptor scaDefaultFreqs32x7x7 H_osc ⟨0, by decide⟩) i =
          if i.val = 0 then multiSpectralDescriptor scaDefaultFreqs32x7x7 H_osc ⟨0, by decide⟩ c₁
          else 0 := by
      intro i
      simp only [fc1, NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
        dotProduct]
      by_cases hi : i.val = 0 <;> simp [hi]
    have hrelu_eval : ∀ i : Fin 16,
        NeuralNetwork.multidimAct reluScalar
          (fc1.eval (multiSpectralDescriptor scaDefaultFreqs32x7x7 H_osc ⟨0, by decide⟩)) i =
          if i.val = 0 then multiSpectralDescriptor scaDefaultFreqs32x7x7 H_osc ⟨0, by decide⟩ c₁
          else 0 := by
      intro i; rw [NeuralNetwork.multidimAct_apply, hfc1_eval i]
      split_ifs
      · exact reluScalar_of_nonneg hc₁_msca_pos.le
      · exact reluScalar_zero
    have hlhs : fc2.eval
        (NeuralNetwork.multidimAct reluScalar
          (fc1.eval (multiSpectralDescriptor scaDefaultFreqs32x7x7 H_osc ⟨0, by decide⟩))) c₁ =
        multiSpectralDescriptor scaDefaultFreqs32x7x7 H_osc ⟨0, by decide⟩ c₁ := by
      simp only [fc2, NeuralNetwork.AffineLayer.eval_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
        dotProduct, hrelu_eval]
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · simp
      · intro i _ hi
        have hival : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
        simp [hival]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hlhs] at hval
    exact hc₁_msca_pos.ne' hval
  exact ⟨L_msca, L_gap, H_osc, rfl, rfl, rfl, by decide, hH_ne_zero, fun _ _ ↦ hmode_gap,
    hgap_desc, hgap_att, ⟨⟨0, by decide⟩, c₁, hc₁_msca_pos⟩, hmsca_att_ne⟩

end Papers.arxiv_2509_08139
