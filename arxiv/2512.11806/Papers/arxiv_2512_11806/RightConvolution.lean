module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.PlancherelOps
public import PaperLib.Analysis.HomogeneousGroup.MeasureConvolution

/-!
# Right-Invariant Vector Fields and Right Convolution Bounds

This module defines the right-invariant horizontal vector fields `rightXC`, `rightYC` and the
anti-homomorphic right-invariant differential action `rightEval` of `PDOExpr n`, proving the
intertwining identity `(D φ) * g = φ * (D^R g)` and the `L^2` convolution bound
`‖(D φ) * \tilde ν‖_{L^2} ≤ C ‖φ‖_{L^2}` (`Invariant_DOP_Hn.tex`, `L271`).

## Main declarations

- `rightXC`, `rightYC`, `rightEval`: right-invariant vector fields and differential expressions.
- `isSmoothHn_rightXC`, `isSmoothHn_rightYC`, `isSmoothHn_rightEval`: smoothness preservation.
- `hasCompactSupport_rightXC`, `hasCompactSupport_rightYC`, `hasCompactSupport_vertTC`,
  `hasCompactSupport_rightEval`: compact-support preservation.
- `exists_haarConv_apply_pdo_flipHn`: `(D φ) * \tilde ν = φ * h` and `L^2` norm estimate
  for `D : LeftInvariantPDO n` and `ν ∈ C_c^\infty(\mathbb{H}_n)`.

## Source correspondence

- `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, L266–L274).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology ContDiff Distributions

public section

namespace Papers.arxiv_2512_11806

section RightConvolution

/-- Right-invariant horizontal vector field $X_j^R f(p) = \left.\frac{d}{ds}\right|_{s=0}
f(\exp(s X_j) p)$. -/
def rightXC {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (CRHeisenberg.horizBasisRe j s * p)) 0

/-- Right-invariant horizontal vector field $Y_j^R f(p) = \left.\frac{d}{ds}\right|_{s=0}
f(\exp(s Y_j) p)$. -/
def rightYC {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (CRHeisenberg.horizBasisIm j s * p)) 0

private lemma rightXC_def_aux {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ)
    (p : CRHeisenberg n) :
    rightXC j f p = deriv (fun s : ℝ ↦ f (CRHeisenberg.horizBasisRe j s * p)) 0 := rfl

private lemma rightYC_def_aux {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ)
    (p : CRHeisenberg n) :
    rightYC j f p = deriv (fun s : ℝ ↦ f (CRHeisenberg.horizBasisIm j s * p)) 0 := rfl

theorem rightXC_def {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    rightXC j f p = deriv (fun s : ℝ ↦ f (CRHeisenberg.horizBasisRe j s * p)) 0 :=
  rightXC_def_aux j f p

theorem rightYC_def {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    rightYC j f p = deriv (fun s : ℝ ↦ f (CRHeisenberg.horizBasisIm j s * p)) 0 :=
  rightYC_def_aux j f p

private lemma euclidCoords_horizBasisRe_mul {n : ℕ} (j : Fin n) (p : CRHeisenberg n) (s : ℝ) :
    CRHeisenberg.euclidCoords n (CRHeisenberg.horizBasisRe j s * p) =
      CRHeisenberg.euclidCoords n p +
        s • (exVec j - (2 * (p.horiz j).im) • etVec n) := by
  have hx_idx : ∀ k : Fin n, xIdx k = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl k)) :=
    fun _ ↦ rfl
  have hy_idx : ∀ k : Fin n, yIdx k = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr k)) :=
    fun _ ↦ rfl
  have ht_idx : tIdx n = CRHeisenberg.coordIdxEquiv n (Sum.inr ()) := rfl
  ext i
  rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, CRHeisenberg.euclidCoords_apply]
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (k | k) | ⟨⟩
  · change CRHeisenberg.coords n (CRHeisenberg.horizBasisRe j s * p) (xIdx k) =
      CRHeisenberg.coords n p (xIdx k) + s * ((exVec j) (xIdx k) - _ * (etVec n) (xIdx k))
    rw [exVec_xIdx, etVec_xIdx, hx_idx, CRHeisenberg.coords_re, CRHeisenberg.coords_re,
      CRHeisenberg.horizBasisRe_mul]
    simp only [PiLp.add_apply, Complex.add_re, PiLp.smul_apply, Complex.real_smul,
      PiLp.single_apply, mul_zero, sub_zero]
    by_cases hjk : j = k
    · subst hjk; simp [add_comm]
    · simp [hjk, Ne.symm hjk]
  · change CRHeisenberg.coords n (CRHeisenberg.horizBasisRe j s * p) (yIdx k) =
      CRHeisenberg.coords n p (yIdx k) + s * ((exVec j) (yIdx k) - _ * (etVec n) (yIdx k))
    rw [exVec_yIdx, etVec_yIdx, hy_idx, CRHeisenberg.coords_im, CRHeisenberg.coords_im,
      CRHeisenberg.horizBasisRe_mul]
    simp only [PiLp.add_apply, Complex.add_im, PiLp.smul_apply, Complex.real_smul,
      PiLp.single_apply, sub_zero, mul_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Ne.symm hjk]
  · change CRHeisenberg.coords n (CRHeisenberg.horizBasisRe j s * p) (tIdx n) =
      CRHeisenberg.coords n p (tIdx n) + s * ((exVec j) (tIdx n) - _ * (etVec n) (tIdx n))
    rw [exVec_tIdx, etVec_tIdx, ht_idx, CRHeisenberg.coords_vert, CRHeisenberg.coords_vert,
      CRHeisenberg.horizBasisRe_mul]
    ring

private lemma euclidCoords_horizBasisIm_mul {n : ℕ} (j : Fin n) (p : CRHeisenberg n) (s : ℝ) :
    CRHeisenberg.euclidCoords n (CRHeisenberg.horizBasisIm j s * p) =
      CRHeisenberg.euclidCoords n p +
        s • (eyVec j + (2 * (p.horiz j).re) • etVec n) := by
  have hx_idx : ∀ k : Fin n, xIdx k = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl k)) :=
    fun _ ↦ rfl
  have hy_idx : ∀ k : Fin n, yIdx k = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr k)) :=
    fun _ ↦ rfl
  have ht_idx : tIdx n = CRHeisenberg.coordIdxEquiv n (Sum.inr ()) := rfl
  ext i
  rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, CRHeisenberg.euclidCoords_apply]
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (k | k) | ⟨⟩
  · change CRHeisenberg.coords n (CRHeisenberg.horizBasisIm j s * p) (xIdx k) =
      CRHeisenberg.coords n p (xIdx k) + s * ((eyVec j) (xIdx k) + _ * (etVec n) (xIdx k))
    rw [eyVec_xIdx, etVec_xIdx, hx_idx, CRHeisenberg.coords_re, CRHeisenberg.coords_re,
      CRHeisenberg.horizBasisIm_mul]
    simp only [PiLp.add_apply, Complex.add_re, PiLp.smul_apply, Complex.real_smul,
      PiLp.single_apply, mul_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Ne.symm hjk]
  · change CRHeisenberg.coords n (CRHeisenberg.horizBasisIm j s * p) (yIdx k) =
      CRHeisenberg.coords n p (yIdx k) + s * ((eyVec j) (yIdx k) + _ * (etVec n) (yIdx k))
    rw [eyVec_yIdx, etVec_yIdx, hy_idx, CRHeisenberg.coords_im, CRHeisenberg.coords_im,
      CRHeisenberg.horizBasisIm_mul]
    simp only [PiLp.add_apply, Complex.add_im, PiLp.smul_apply, Complex.real_smul,
      PiLp.single_apply, mul_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk; simp [add_comm]
    · simp [hjk, Ne.symm hjk]
  · change CRHeisenberg.coords n (CRHeisenberg.horizBasisIm j s * p) (tIdx n) =
      CRHeisenberg.coords n p (tIdx n) + s * ((eyVec j) (tIdx n) + _ * (etVec n) (tIdx n))
    rw [eyVec_tIdx, etVec_tIdx, ht_idx, CRHeisenberg.coords_vert, CRHeisenberg.coords_vert,
      CRHeisenberg.horizBasisIm_mul]
    ring

private lemma euclidCoords_mul_vertBasis_local {n : ℕ} (p : CRHeisenberg n) (s : ℝ) :
    CRHeisenberg.euclidCoords n (p * CRHeisenberg.vertBasis s) =
      CRHeisenberg.euclidCoords n p + s • etVec n := by
  have hx_idx : ∀ k : Fin n, xIdx k = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl k)) :=
    fun _ ↦ rfl
  have hy_idx : ∀ k : Fin n, yIdx k = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr k)) :=
    fun _ ↦ rfl
  have ht_idx : tIdx n = CRHeisenberg.coordIdxEquiv n (Sum.inr ()) := rfl
  ext i
  rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    CRHeisenberg.euclidCoords_apply]
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (k | k) | ⟨⟩
  · change CRHeisenberg.coords n (p * CRHeisenberg.vertBasis s) (xIdx k) =
      CRHeisenberg.coords n p (xIdx k) + s * (etVec n) (xIdx k)
    rw [etVec_xIdx, mul_zero, add_zero, hx_idx, CRHeisenberg.coords_re, CRHeisenberg.coords_re,
      CRHeisenberg.mul_vertBasis]
  · change CRHeisenberg.coords n (p * CRHeisenberg.vertBasis s) (yIdx k) =
      CRHeisenberg.coords n p (yIdx k) + s * (etVec n) (yIdx k)
    rw [etVec_yIdx, mul_zero, add_zero, hy_idx, CRHeisenberg.coords_im, CRHeisenberg.coords_im,
      CRHeisenberg.mul_vertBasis]
  · change CRHeisenberg.coords n (p * CRHeisenberg.vertBasis s) (tIdx n) =
      CRHeisenberg.coords n p (tIdx n) + s * (etVec n) (tIdx n)
    rw [etVec_tIdx, mul_one, ht_idx, CRHeisenberg.coords_vert, CRHeisenberg.coords_vert,
      CRHeisenberg.mul_vertBasis]

private lemma coordPull_rightXC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    coordPull (rightXC j f) =
      fun w ↦ fderiv ℝ (coordPull f) w (exVec j) -
        ((2 * w (yIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) := by
  ext w
  set p := (CRHeisenberg.euclidCoords n).symm w
  have hw : w = CRHeisenberg.euclidCoords n p :=
    ((CRHeisenberg.euclidCoords n).apply_symm_apply w).symm
  have hd : DifferentiableAt ℝ (coordPull f) w := hf.differentiable (by simp) w
  have hfun : (fun s : ℝ ↦ f (CRHeisenberg.horizBasisRe j s * p)) =
      coordPull f ∘ (fun s : ℝ ↦ w + s • (exVec j - (2 * (p.horiz j).im) • etVec n)) := by
    ext s
    rw [Function.comp_apply, hw, ← euclidCoords_horizBasisRe_mul, coordPull_euclidCoords]
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • (exVec j - (2 * (p.horiz j).im) • etVec n))
      (exVec j - (2 * (p.horiz j).im) • etVec n) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (exVec j - (2 * (p.horiz j).im) • etVec n)).const_add w
  have hbase : HasFDerivAt (coordPull f) (fderiv ℝ (coordPull f) w)
      (w + (0 : ℝ) • (exVec j - (2 * (p.horiz j).im) • etVec n)) := by
    simpa using hd.hasFDerivAt
  rw [coordPull_apply, rightXC_def, hfun, (hbase.comp_hasDerivAt 0 hline).deriv, map_sub,
    map_smul, Complex.real_smul]
  have hpim : (p.horiz j).im = w (yIdx j) := by
    have h1 := yCoord_euclidCoords j p
    have hy_eq : yCoord j w = w (yIdx j) := rfl
    rw [← hw, hy_eq] at h1
    exact h1.symm
  rw [hpim]

private lemma coordPull_rightYC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    coordPull (rightYC j f) =
      fun w ↦ fderiv ℝ (coordPull f) w (eyVec j) +
        ((2 * w (xIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) := by
  ext w
  set p := (CRHeisenberg.euclidCoords n).symm w
  have hw : w = CRHeisenberg.euclidCoords n p :=
    ((CRHeisenberg.euclidCoords n).apply_symm_apply w).symm
  have hd : DifferentiableAt ℝ (coordPull f) w := hf.differentiable (by simp) w
  have hfun : (fun s : ℝ ↦ f (CRHeisenberg.horizBasisIm j s * p)) =
      coordPull f ∘ (fun s : ℝ ↦ w + s • (eyVec j + (2 * (p.horiz j).re) • etVec n)) := by
    ext s
    rw [Function.comp_apply, hw, ← euclidCoords_horizBasisIm_mul, coordPull_euclidCoords]
  have hline : HasDerivAt (fun s : ℝ ↦ w + s • (eyVec j + (2 * (p.horiz j).re) • etVec n))
      (eyVec j + (2 * (p.horiz j).re) • etVec n) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (eyVec j + (2 * (p.horiz j).re) • etVec n)).const_add w
  have hbase : HasFDerivAt (coordPull f) (fderiv ℝ (coordPull f) w)
      (w + (0 : ℝ) • (eyVec j + (2 * (p.horiz j).re) • etVec n)) := by
    simpa using hd.hasFDerivAt
  rw [coordPull_apply, rightYC_def, hfun, (hbase.comp_hasDerivAt 0 hline).deriv, map_add,
    map_smul, Complex.real_smul]
  have hpre : (p.horiz j).re = w (xIdx j) := by
    have h1 := xCoord_euclidCoords j p
    have hx_eq : xCoord j w = w (xIdx j) := rfl
    rw [← hw, hx_eq] at h1
    exact h1.symm
  rw [hpre]

theorem isSmoothHn_rightXC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (rightXC j f) := by
  rw [isSmoothHn_iff, ← coordPull_def, coordPull_rightXC j hf]
  refine (contDiff_fderiv_apply hf (exVec j)).sub ?_
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      ((2 * w (yIdx j) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (yIdx j)).contDiff.of_le
        (by exact_mod_cast le_top)))
  exact hmul.mul (contDiff_fderiv_apply hf (etVec n))

theorem isSmoothHn_rightYC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (rightYC j f) := by
  rw [isSmoothHn_iff, ← coordPull_def, coordPull_rightYC j hf]
  refine (contDiff_fderiv_apply hf (eyVec j)).add ?_
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      ((2 * w (xIdx j) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (xIdx j)).contDiff.of_le
        (by exact_mod_cast le_top)))
  exact hmul.mul (contDiff_fderiv_apply hf (etVec n))

theorem hasCompactSupport_rightXC {n : ℕ} (j : Fin n) {g : CRHeisenberg n → ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (rightXC j g) := by
  refine HasCompactSupport.intro hg fun p hp ↦ ?_
  have hcont : Continuous (fun s : ℝ ↦ CRHeisenberg.horizBasisRe j s * p) :=
    ((CRHeisenberg.homeomorphProd n).symm.continuous.comp
      ((continuous_id.smul continuous_const).prodMk continuous_const)).mul continuous_const
  have h0 : CRHeisenberg.horizBasisRe j 0 * p ∈ (tsupport g)ᶜ := by simpa using hp
  have hnhds : (fun s : ℝ ↦ g (CRHeisenberg.horizBasisRe j s * p)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport g).isOpen_compl.mem_nhds h0)] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  rw [rightXC_def, hnhds.deriv_eq]; simp

theorem hasCompactSupport_rightYC {n : ℕ} (j : Fin n) {g : CRHeisenberg n → ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (rightYC j g) := by
  refine HasCompactSupport.intro hg fun p hp ↦ ?_
  have hcont : Continuous (fun s : ℝ ↦ CRHeisenberg.horizBasisIm j s * p) :=
    ((CRHeisenberg.homeomorphProd n).symm.continuous.comp
      ((continuous_id.smul continuous_const).prodMk continuous_const)).mul continuous_const
  have h0 : CRHeisenberg.horizBasisIm j 0 * p ∈ (tsupport g)ᶜ := by simpa using hp
  have hnhds : (fun s : ℝ ↦ g (CRHeisenberg.horizBasisIm j s * p)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport g).isOpen_compl.mem_nhds h0)] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  rw [rightYC_def, hnhds.deriv_eq]; simp

theorem hasCompactSupport_vertTC {n : ℕ} {g : CRHeisenberg n → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (vertTC g) := by
  refine HasCompactSupport.intro hg fun p hp ↦ ?_
  have hcont : Continuous (fun s : ℝ ↦ p * CRHeisenberg.vertBasis s) :=
    continuous_const.mul ((CRHeisenberg.homeomorphProd n).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have h0 : p * CRHeisenberg.vertBasis 0 ∈ (tsupport g)ᶜ := by simpa using hp
  have hnhds : (fun s : ℝ ↦ g (p * CRHeisenberg.vertBasis s)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport g).isOpen_compl.mem_nhds h0)] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  rw [vertTC_def, hnhds.deriv_eq]; simp

/-- Anti-homomorphic right-invariant differential action of `PDOExpr n` used to push
left-invariant operators across Haar convolution `(D φ) * g = φ * (D^R g)`. -/
def rightEval {n : ℕ} : PDOExpr n → (CRHeisenberg n → ℂ) → CRHeisenberg n → ℂ
  | .zero, _ => 0
  | .const c, f => fun p ↦ c * f p
  | .genX j, f => rightXC j f
  | .genY j, f => rightYC j f
  | .genT, f => vertTC f
  | .add a b, f => rightEval a f + rightEval b f
  | .smul c a, f => fun p ↦ c * rightEval a f p
  | .mul a b, f => rightEval b (rightEval a f)

private lemma rightEval_zero_aux {n : ℕ} (f : CRHeisenberg n → ℂ) :
    rightEval .zero f = 0 := rfl
private lemma rightEval_const_aux {n : ℕ} (c : ℂ) (f : CRHeisenberg n → ℂ) :
    rightEval (.const c) f = fun p ↦ c * f p := rfl
private lemma rightEval_genX_aux {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) :
    rightEval (.genX j) f = rightXC j f := rfl
private lemma rightEval_genY_aux {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) :
    rightEval (.genY j) f = rightYC j f := rfl
private lemma rightEval_genT_aux {n : ℕ} (f : CRHeisenberg n → ℂ) :
    rightEval (.genT : PDOExpr n) f = vertTC f := rfl
private lemma rightEval_add_aux {n : ℕ} (a b : PDOExpr n) (f : CRHeisenberg n → ℂ) :
    rightEval (.add a b) f = rightEval a f + rightEval b f := rfl
private lemma rightEval_smul_aux {n : ℕ} (c : ℂ) (a : PDOExpr n) (f : CRHeisenberg n → ℂ) :
    rightEval (.smul c a) f = fun p ↦ c * rightEval a f p := rfl
private lemma rightEval_mul_aux {n : ℕ} (a b : PDOExpr n) (f : CRHeisenberg n → ℂ) :
    rightEval (.mul a b) f = rightEval b (rightEval a f) := rfl

@[simp] theorem rightEval_zero {n : ℕ} (f : CRHeisenberg n → ℂ) :
    rightEval .zero f = 0 := rightEval_zero_aux f
@[simp] theorem rightEval_const {n : ℕ} (c : ℂ) (f : CRHeisenberg n → ℂ) :
    rightEval (.const c) f = fun p ↦ c * f p := rightEval_const_aux c f
@[simp] theorem rightEval_genX {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) :
    rightEval (.genX j) f = rightXC j f := rightEval_genX_aux j f
@[simp] theorem rightEval_genY {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) :
    rightEval (.genY j) f = rightYC j f := rightEval_genY_aux j f
@[simp] theorem rightEval_genT {n : ℕ} (f : CRHeisenberg n → ℂ) :
    rightEval (.genT : PDOExpr n) f = vertTC f := rightEval_genT_aux f
@[simp] theorem rightEval_add {n : ℕ} (a b : PDOExpr n) (f : CRHeisenberg n → ℂ) :
    rightEval (.add a b) f = rightEval a f + rightEval b f := rightEval_add_aux a b f
@[simp] theorem rightEval_smul {n : ℕ} (c : ℂ) (a : PDOExpr n) (f : CRHeisenberg n → ℂ) :
    rightEval (.smul c a) f = fun p ↦ c * rightEval a f p := rightEval_smul_aux c a f
@[simp] theorem rightEval_mul {n : ℕ} (a b : PDOExpr n) (f : CRHeisenberg n → ℂ) :
    rightEval (.mul a b) f = rightEval b (rightEval a f) := rightEval_mul_aux a b f

theorem isSmoothHn_rightEval {n : ℕ} (e : PDOExpr n) {g : CRHeisenberg n → ℂ}
    (hg : IsSmoothHn n g) : IsSmoothHn n (rightEval e g) := by
  induction e generalizing g with
  | zero => rw [rightEval_zero]; exact IsSmoothHn.const 0
  | const c => rw [rightEval_const]; exact hg.smul c
  | genX j => rw [rightEval_genX]; exact isSmoothHn_rightXC j hg
  | genY j => rw [rightEval_genY]; exact isSmoothHn_rightYC j hg
  | genT => rw [rightEval_genT]; exact hg.vertTC
  | add a b iha ihb => rw [rightEval_add]; exact (iha hg).add (ihb hg)
  | smul c a iha => rw [rightEval_smul]; exact (iha hg).smul c
  | mul a b iha ihb => rw [rightEval_mul]; exact ihb (iha hg)

theorem hasCompactSupport_rightEval {n : ℕ} (e : PDOExpr n) {g : CRHeisenberg n → ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (rightEval e g) := by
  induction e generalizing g with
  | zero => rw [rightEval_zero]; exact HasCompactSupport.zero
  | const c => rw [rightEval_const]; exact hg.mul_left
  | genX j => rw [rightEval_genX]; exact hasCompactSupport_rightXC j hg
  | genY j => rw [rightEval_genY]; exact hasCompactSupport_rightYC j hg
  | genT => rw [rightEval_genT]; exact hasCompactSupport_vertTC hg
  | add a b iha ihb => rw [rightEval_add]; exact (iha hg).add (ihb hg)
  | smul c a iha => rw [rightEval_smul]; exact (iha hg).mul_left
  | mul a b iha ihb => rw [rightEval_mul]; exact ihb (iha hg)

private lemma isSmoothHn_comp_inv_mul {n : ℕ} {g : CRHeisenberg n → ℂ} (hg : IsSmoothHn n g)
    (x : CRHeisenberg n) : IsSmoothHn n (fun q : CRHeisenberg n ↦ g (q⁻¹ * x)) := by
  have heq : (fun q : CRHeisenberg n ↦ g (q⁻¹ * x)) = fun p ↦ flipHn g (x⁻¹ * p) :=
    funext fun p ↦ by simp [flipHn_apply, mul_inv_rev]
  rw [heq]
  exact (isSmoothHn_flipHn hg).comp_mul_left x⁻¹

private lemma deriv_comp_neg_zero {F : ℝ → ℂ} (hF : DifferentiableAt ℝ F 0) :
    deriv (fun s : ℝ ↦ F (-s)) 0 = -deriv F 0 := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := hasDerivAt_neg (0 : ℝ)
  have h0 : HasDerivAt F (deriv F 0) (-(0 : ℝ)) := by simpa using hF.hasDerivAt
  have hd := (h0.scomp (0 : ℝ) hneg).deriv
  simpa [Function.comp_def] using hd

private lemma differentiableAt_rightXC_curve {n : ℕ} (j : Fin n) {g : CRHeisenberg n → ℂ}
    (hg : IsSmoothHn n g) (p : CRHeisenberg n) :
    DifferentiableAt ℝ (fun s : ℝ ↦ g (CRHeisenberg.horizBasisRe j s * p)) 0 := by
  have hfun : (fun s : ℝ ↦ g (CRHeisenberg.horizBasisRe j s * p)) =
      coordPull g ∘ (fun s : ℝ ↦ CRHeisenberg.euclidCoords n p +
        s • (exVec j - (2 * (p.horiz j).im) • etVec n)) := by
    ext s; rw [Function.comp_apply, ← euclidCoords_horizBasisRe_mul, coordPull_euclidCoords]
  rw [hfun]
  exact (hg.differentiable (by simp) _).comp 0 (((differentiableAt_id).smul_const _).const_add _)

private lemma differentiableAt_rightYC_curve {n : ℕ} (j : Fin n) {g : CRHeisenberg n → ℂ}
    (hg : IsSmoothHn n g) (p : CRHeisenberg n) :
    DifferentiableAt ℝ (fun s : ℝ ↦ g (CRHeisenberg.horizBasisIm j s * p)) 0 := by
  have hfun : (fun s : ℝ ↦ g (CRHeisenberg.horizBasisIm j s * p)) =
      coordPull g ∘ (fun s : ℝ ↦ CRHeisenberg.euclidCoords n p +
        s • (eyVec j + (2 * (p.horiz j).re) • etVec n)) := by
    ext s; rw [Function.comp_apply, ← euclidCoords_horizBasisIm_mul, coordPull_euclidCoords]
  rw [hfun]
  exact (hg.differentiable (by simp) _).comp 0 (((differentiableAt_id).smul_const _).const_add _)

private lemma differentiableAt_vertTC_curve {n : ℕ} {g : CRHeisenberg n → ℂ}
    (hg : IsSmoothHn n g) (p : CRHeisenberg n) :
    DifferentiableAt ℝ (fun s : ℝ ↦ g (p * CRHeisenberg.vertBasis s)) 0 := by
  have hfun : (fun s : ℝ ↦ g (p * CRHeisenberg.vertBasis s)) =
      coordPull g ∘ (fun s : ℝ ↦ CRHeisenberg.euclidCoords n p + s • etVec n) := by
    ext s; rw [Function.comp_apply, ← euclidCoords_mul_vertBasis_local, coordPull_euclidCoords]
  rw [hfun]
  exact (hg.differentiable (by simp) _).comp 0 (((differentiableAt_id).smul_const _).const_add _)

private def toTopTestFunLocal {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))), ℂ) :=
  ⟨coordPull f, hf, hasCompactSupport_coordPull hsupp, fun _ _ ↦ trivial⟩

private lemma haarConv_apply_eval {n : ℕ} (e : PDOExpr n) {φ g : CRHeisenberg n → ℂ}
    (hφ : IsSmoothHn n φ) (hφ_supp : HasCompactSupport φ)
    (hg : IsSmoothHn n g) (hg_supp : HasCompactSupport g) :
    HomogeneousGroup.haarConv (e.eval φ) g = HomogeneousGroup.haarConv φ (rightEval e g) := by
  ext x
  induction e generalizing φ g with
  | zero => simp [HomogeneousGroup.haarConv_def]
  | const c =>
    simp only [PDOExpr.eval_const, rightEval_const, HomogeneousGroup.haarConv_def, smul_eq_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  | add a b iha ihb =>
    have ha_eq : a.eval φ = (toPDO a).apply φ := (LeftInvariantPDO.apply_toPDO a hφ).symm
    have hb_eq : b.eval φ = (toPDO b).apply φ := (LeftInvariantPDO.apply_toPDO b hφ).symm
    have ha_supp : HasCompactSupport (a.eval φ) := by
      rw [ha_eq]; exact hasCompactSupport_apply_pdo (toPDO a) hφ hφ_supp
    have hb_supp : HasCompactSupport (b.eval φ) := by
      rw [hb_eq]; exact hasCompactSupport_apply_pdo (toPDO b) hφ hφ_supp
    have ha_int : Integrable (fun y ↦ a.eval φ y • g (y⁻¹ * x))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      ((a.isSmoothHn_eval hφ).continuous.mul (hg.continuous.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport ha_supp.mul_right
    have hb_int : Integrable (fun y ↦ b.eval φ y • g (y⁻¹ * x))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      ((b.isSmoothHn_eval hφ).continuous.mul (hg.continuous.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport hb_supp.mul_right
    have ha_int' : Integrable (fun y ↦ φ y • rightEval a g (y⁻¹ * x))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      (hφ.continuous.mul ((isSmoothHn_rightEval a hg).continuous.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        hφ_supp.mul_right
    have hb_int' : Integrable (fun y ↦ φ y • rightEval b g (y⁻¹ * x))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      (hφ.continuous.mul ((isSmoothHn_rightEval b hg).continuous.comp
        (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        hφ_supp.mul_right
    have ih1 := iha hφ hφ_supp hg hg_supp
    have ih2 := ihb hφ hφ_supp hg hg_supp
    simp only [PDOExpr.eval_add, rightEval_add, HomogeneousGroup.haarConv_def, Pi.add_apply,
      add_smul, smul_add] at ih1 ih2 ⊢
    rw [integral_add ha_int hb_int, integral_add ha_int' hb_int', ih1, ih2]
  | smul c a iha =>
    simp only [PDOExpr.eval_smul, rightEval_smul, HomogeneousGroup.haarConv_def, smul_eq_mul]
    rw [show (fun y ↦ (c * a.eval φ y) * g (y⁻¹ * x)) = fun y ↦ c * (a.eval φ y * g (y⁻¹ * x))
        from funext fun _ ↦ by ring,
      show (fun y ↦ φ y * (c * rightEval a g (y⁻¹ * x))) =
        fun y ↦ c * (φ y * rightEval a g (y⁻¹ * x)) from funext fun _ ↦ by ring,
      integral_const_mul, integral_const_mul]
    congr 1
    simpa [HomogeneousGroup.haarConv_def] using iha hφ hφ_supp hg hg_supp
  | mul a b iha ihb =>
    have hb_eq : b.eval φ = (toPDO b).apply φ := (LeftInvariantPDO.apply_toPDO b hφ).symm
    have hb_supp : HasCompactSupport (b.eval φ) := by
      rw [hb_eq]; exact hasCompactSupport_apply_pdo (toPDO b) hφ hφ_supp
    simp only [PDOExpr.eval_mul, rightEval_mul]
    rw [iha (b.isSmoothHn_eval hφ) hb_supp hg hg_supp,
      ihb hφ hφ_supp (isSmoothHn_rightEval a hg) (hasCompactSupport_rightEval a hg_supp)]
  | genX j =>
    simp only [PDOExpr.eval_genX, rightEval_genX, HomogeneousGroup.haarConv_def, smul_eq_mul]
    let hx : CRHeisenberg n → ℂ := fun q ↦ g (q⁻¹ * x)
    have hx_sm : IsSmoothHn n hx := isSmoothHn_comp_inv_mul hg x
    have htr : ∀ q, (PDOExpr.genX j).transpose.eval hx q = rightXC j g (q⁻¹ * x) := fun q ↦ by
      simp only [PDOExpr.transpose_genX, PDOExpr.eval_smul, PDOExpr.eval_genX, leftXC_def]
      have hinv : ∀ s : ℝ, (q * CRHeisenberg.horizBasisRe j s)⁻¹ * x =
          CRHeisenberg.horizBasisRe j (-s) * (q⁻¹ * x) := fun s ↦ by
        have hhr_h : ∀ t : ℝ, (CRHeisenberg.horizBasisRe (n := n) j t).horiz =
            t • EuclideanSpace.single j (1 : ℂ) := fun _ ↦ rfl
        have hhr_v : ∀ t : ℝ, (CRHeisenberg.horizBasisRe (n := n) j t).vert = 0 := fun _ ↦ rfl
        have hs : (CRHeisenberg.horizBasisRe j s)⁻¹ =
            CRHeisenberg.horizBasisRe (n := n) j (-s) := by
          ext k <;> simp [hhr_h, hhr_v, Complex.real_smul]
        rw [mul_inv_rev, mul_assoc, hs]
      have hfun : (fun s : ℝ ↦ hx (q * CRHeisenberg.horizBasisRe j s)) =
          fun s : ℝ ↦ g (CRHeisenberg.horizBasisRe j (-s) * (q⁻¹ * x)) :=
        funext fun s ↦ by dsimp only [hx]; rw [hinv s]
      rw [hfun, deriv_comp_neg_zero (differentiableAt_rightXC_curve j hg (q⁻¹ * x)), rightXC_def]
      ring
    let e_m : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
      (CRHeisenberg.euclidCoords n).symm.toMeasurableEquiv
    have hmp : MeasurePreserving e_m
        (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1))))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      ⟨(CRHeisenberg.euclidCoords n).symm.continuous.measurable,
        CRHeisenberg.map_euclidCoords_symm_volume n⟩
    have hibp := integral_mul_eval_transpose (.genX j) (toTopTestFunLocal hφ hφ_supp) hx_sm
    have he_m : ∀ w, e_m w = (CRHeisenberg.euclidCoords n).symm w := fun _ ↦ rfl
    have hL : (∫ y : CRHeisenberg n, leftXC j φ y * g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ w, testPDOExpr ⊤ (.genX j) (toTopTestFunLocal hφ hφ_supp) w * coordPull hx w := by
      rw [← hmp.integral_comp' (fun y ↦ leftXC j φ y * g (y⁻¹ * x))]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      have hto : (fun p ↦ (toTopTestFunLocal hφ hφ_supp) (CRHeisenberg.euclidCoords n p)) =
          fun p ↦ coordPull φ (CRHeisenberg.euclidCoords n p) := rfl
      rw [he_m, testPDOExpr_apply_eq_eval, hto]
      have hev := congrFun
        (pdoExpr_eval_congr (.genX j) fun p ↦ (coordPull_euclidCoords φ p).symm)
        ((CRHeisenberg.euclidCoords n).symm w)
      rw [← hev, PDOExpr.eval_genX]
      rfl
    have hR : (∫ y : CRHeisenberg n, φ y * rightXC j g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ w, (toTopTestFunLocal hφ hφ_supp) w *
          coordPull ((PDOExpr.genX j).transpose.eval hx) w := by
      rw [← hmp.integral_comp' (fun y ↦ φ y * rightXC j g (y⁻¹ * x))]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [he_m, coordPull_apply, htr]
      change φ ((CRHeisenberg.euclidCoords n).symm w) * _ = coordPull φ w * _
      rw [coordPull_apply]
    rw [hL, hR, hibp]
  | genY j =>
    simp only [PDOExpr.eval_genY, rightEval_genY, HomogeneousGroup.haarConv_def, smul_eq_mul]
    let hx : CRHeisenberg n → ℂ := fun q ↦ g (q⁻¹ * x)
    have hx_sm : IsSmoothHn n hx := isSmoothHn_comp_inv_mul hg x
    have htr : ∀ q, (PDOExpr.genY j).transpose.eval hx q = rightYC j g (q⁻¹ * x) := fun q ↦ by
      simp only [PDOExpr.transpose_genY, PDOExpr.eval_smul, PDOExpr.eval_genY, leftYC_def]
      have hinv : ∀ s : ℝ, (q * CRHeisenberg.horizBasisIm j s)⁻¹ * x =
          CRHeisenberg.horizBasisIm j (-s) * (q⁻¹ * x) := fun s ↦ by
        have hhi_h : ∀ t : ℝ, (CRHeisenberg.horizBasisIm (n := n) j t).horiz =
            t • EuclideanSpace.single j Complex.I := fun _ ↦ rfl
        have hhi_v : ∀ t : ℝ, (CRHeisenberg.horizBasisIm (n := n) j t).vert = 0 := fun _ ↦ rfl
        have hs : (CRHeisenberg.horizBasisIm j s)⁻¹ =
            CRHeisenberg.horizBasisIm (n := n) j (-s) := by
          ext k <;> simp [hhi_h, hhi_v, Complex.real_smul]
        rw [mul_inv_rev, mul_assoc, hs]
      have hfun : (fun s : ℝ ↦ hx (q * CRHeisenberg.horizBasisIm j s)) =
          fun s : ℝ ↦ g (CRHeisenberg.horizBasisIm j (-s) * (q⁻¹ * x)) :=
        funext fun s ↦ by dsimp only [hx]; rw [hinv s]
      rw [hfun, deriv_comp_neg_zero (differentiableAt_rightYC_curve j hg (q⁻¹ * x)), rightYC_def]
      ring
    let e_m : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
      (CRHeisenberg.euclidCoords n).symm.toMeasurableEquiv
    have hmp : MeasurePreserving e_m
        (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1))))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      ⟨(CRHeisenberg.euclidCoords n).symm.continuous.measurable,
        CRHeisenberg.map_euclidCoords_symm_volume n⟩
    have hibp := integral_mul_eval_transpose (.genY j) (toTopTestFunLocal hφ hφ_supp) hx_sm
    have he_m : ∀ w, e_m w = (CRHeisenberg.euclidCoords n).symm w := fun _ ↦ rfl
    have hL : (∫ y : CRHeisenberg n, leftYC j φ y * g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ w, testPDOExpr ⊤ (.genY j) (toTopTestFunLocal hφ hφ_supp) w * coordPull hx w := by
      rw [← hmp.integral_comp' (fun y ↦ leftYC j φ y * g (y⁻¹ * x))]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      have hto : (fun p ↦ (toTopTestFunLocal hφ hφ_supp) (CRHeisenberg.euclidCoords n p)) =
          fun p ↦ coordPull φ (CRHeisenberg.euclidCoords n p) := rfl
      rw [he_m, testPDOExpr_apply_eq_eval, hto]
      have hev := congrFun
        (pdoExpr_eval_congr (.genY j) fun p ↦ (coordPull_euclidCoords φ p).symm)
        ((CRHeisenberg.euclidCoords n).symm w)
      rw [← hev, PDOExpr.eval_genY]
      rfl
    have hR : (∫ y : CRHeisenberg n, φ y * rightYC j g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ w, (toTopTestFunLocal hφ hφ_supp) w *
          coordPull ((PDOExpr.genY j).transpose.eval hx) w := by
      rw [← hmp.integral_comp' (fun y ↦ φ y * rightYC j g (y⁻¹ * x))]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [he_m, coordPull_apply, htr]
      change φ ((CRHeisenberg.euclidCoords n).symm w) * _ = coordPull φ w * _
      rw [coordPull_apply]
    rw [hL, hR, hibp]
  | genT =>
    simp only [PDOExpr.eval_genT, rightEval_genT, HomogeneousGroup.haarConv_def, smul_eq_mul]
    let hx : CRHeisenberg n → ℂ := fun q ↦ g (q⁻¹ * x)
    have hx_sm : IsSmoothHn n hx := isSmoothHn_comp_inv_mul hg x
    have htr : ∀ q, PDOExpr.genT.transpose.eval hx q = vertTC g (q⁻¹ * x) := fun q ↦ by
      simp only [PDOExpr.transpose_genT, PDOExpr.eval_smul, PDOExpr.eval_genT, vertTC_def]
      have hvb_h : ∀ t : ℝ, (CRHeisenberg.vertBasis (n := n) t).horiz = 0 := fun _ ↦ rfl
      have hvb_v : ∀ t : ℝ, (CRHeisenberg.vertBasis (n := n) t).vert = t := fun _ ↦ rfl
      have hinv : ∀ s : ℝ, (q * CRHeisenberg.vertBasis s)⁻¹ * x =
          (q⁻¹ * x) * CRHeisenberg.vertBasis (-s) := fun s ↦ by
        have hs : (CRHeisenberg.vertBasis s)⁻¹ = CRHeisenberg.vertBasis (n := n) (-s) := by
          ext <;> simp [hvb_h, hvb_v]
        rw [mul_inv_rev, mul_assoc, hs]
        ext k
        · simp [hvb_h]
        · simp [hvb_h, hvb_v, add_comm]
      have hfun : (fun s : ℝ ↦ hx (q * CRHeisenberg.vertBasis s)) =
          fun s : ℝ ↦ g ((q⁻¹ * x) * CRHeisenberg.vertBasis (-s)) :=
        funext fun s ↦ by dsimp only [hx]; rw [hinv s]
      rw [hfun, deriv_comp_neg_zero (differentiableAt_vertTC_curve hg (q⁻¹ * x))]
      ring
    let e_m : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
      (CRHeisenberg.euclidCoords n).symm.toMeasurableEquiv
    have hmp : MeasurePreserving e_m
        (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1))))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      ⟨(CRHeisenberg.euclidCoords n).symm.continuous.measurable,
        CRHeisenberg.map_euclidCoords_symm_volume n⟩
    have hibp := integral_mul_eval_transpose .genT (toTopTestFunLocal hφ hφ_supp) hx_sm
    have he_m : ∀ w, e_m w = (CRHeisenberg.euclidCoords n).symm w := fun _ ↦ rfl
    have hL : (∫ y : CRHeisenberg n, vertTC φ y * g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ w, testPDOExpr ⊤ .genT (toTopTestFunLocal hφ hφ_supp) w * coordPull hx w := by
      rw [← hmp.integral_comp' (fun y ↦ vertTC φ y * g (y⁻¹ * x))]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      have hto : (fun p ↦ (toTopTestFunLocal hφ hφ_supp) (CRHeisenberg.euclidCoords n p)) =
          fun p ↦ coordPull φ (CRHeisenberg.euclidCoords n p) := rfl
      rw [he_m, testPDOExpr_apply_eq_eval, hto]
      have hev := congrFun
        (pdoExpr_eval_congr .genT fun p ↦ (coordPull_euclidCoords φ p).symm)
        ((CRHeisenberg.euclidCoords n).symm w)
      rw [← hev, PDOExpr.eval_genT]
      rfl
    have hR : (∫ y : CRHeisenberg n, φ y * vertTC g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
        ∫ w, (toTopTestFunLocal hφ hφ_supp) w *
          coordPull (PDOExpr.genT.transpose.eval hx) w := by
      rw [← hmp.integral_comp' (fun y ↦ φ y * vertTC g (y⁻¹ * x))]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [he_m, coordPull_apply, htr]
      change φ ((CRHeisenberg.euclidCoords n).symm w) * _ = coordPull φ w * _
      rw [coordPull_apply]
    rw [hL, hR, hibp]

/-- Right-convolution identity and `L^2` bound (`Invariant_DOP_Hn.tex`, `L271`): for any
`D : LeftInvariantPDO n` and `ν ∈ C_c^\infty(\mathbb{H}_n)`, there exists
`h ∈ C_c^\infty(\mathbb{H}_n)` and `C ≥ 0` such that `(D φ) * \tilde ν = φ * h` and
`‖(D φ) * \tilde ν‖_{L^2} ≤ C ‖φ‖_{L^2}` for all `φ ∈ C_c^\infty(\mathbb{H}_n)`. -/
theorem exists_haarConv_apply_pdo_flipHn {n : ℕ} (D : LeftInvariantPDO n)
    {ν : CRHeisenberg n → ℂ} (hν : IsSmoothHn n ν) (hν_supp : HasCompactSupport ν) :
    ∃ (h : CRHeisenberg n → ℂ) (C : ℝ),
      IsSmoothHn n h ∧ HasCompactSupport h ∧ 0 ≤ C ∧
      (∀ {φ : CRHeisenberg n → ℂ}, IsSmoothHn n φ → HasCompactSupport φ →
        HomogeneousGroup.haarConv (D.apply φ) (flipHn ν) = HomogeneousGroup.haarConv φ h ∧
        eLpNorm (HomogeneousGroup.haarConv (D.apply φ) (flipHn ν)) 2
            (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
          ENNReal.ofReal C *
            eLpNorm φ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) := by
  let e : PDOExpr n := Quotient.out D
  let h : CRHeisenberg n → ℂ := rightEval e (flipHn ν)
  have hh_sm : IsSmoothHn n h := isSmoothHn_rightEval e (isSmoothHn_flipHn hν)
  have hh_supp : HasCompactSupport h :=
    hasCompactSupport_rightEval e (hasCompactSupport_flipHn hν_supp)
  have hh_int : Integrable h (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    integrable_of_isSmoothHn_hasCompactSupport hh_sm hh_supp
  let C : ℝ := ∫ p : CRHeisenberg n, ‖h p‖ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨h, C, hh_sm, hh_supp, hC, fun {φ} hφ hφ_supp ↦ ?_⟩
  have hD : D = toPDO e := (Quotient.out_eq D).symm
  have hconv : HomogeneousGroup.haarConv (D.apply φ) (flipHn ν) =
      HomogeneousGroup.haarConv φ h := by
    rw [hD, LeftInvariantPDO.apply_toPDO e hφ]
    exact haarConv_apply_eval e hφ hφ_supp (isSmoothHn_flipHn hν) (hasCompactSupport_flipHn hν_supp)
  refine ⟨hconv, ?_⟩
  rw [hconv]
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let e_inv : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (Homeomorph.inv (CRHeisenberg n)).toMeasurableEquiv
  have he_inv : ∀ p, e_inv p = p⁻¹ := fun _ ↦ rfl
  have hmp_inv : MeasurePreserving e_inv μ μ := measurePreserving_inv_haarMeasure n
  have hφ_mem : MemLp φ 2 μ := by
    have hsq : Integrable (fun p : CRHeisenberg n ↦ ‖φ p‖ ^ 2) μ :=
      ((hφ.continuous.norm.mul hφ.continuous.norm).integrable_of_hasCompactSupport
        hφ_supp.norm.mul_right).congr (.of_forall fun p ↦ by simp [sq])
    exact (memLp_two_iff_integrable_sq_norm hφ.continuous.aestronglyMeasurable).mpr hsq
  have hflipφ_mem : MemLp (flipHn φ) 2 μ := by
    have heq : flipHn φ = φ ∘ e_inv :=
      funext fun p ↦ by rw [Function.comp_apply, he_inv, flipHn_apply]
    rw [heq]
    exact hφ_mem.comp_measurePreserving hmp_inv
  have hconv_mem : MemLp (HomogeneousGroup.haarConv (flipHn h) (flipHn φ)) 2 μ :=
    HomogeneousGroup.memLp_haarConv (integrable_flipHn hh_int) (by norm_num) hflipφ_mem
  have hfl_eq : HomogeneousGroup.haarConv φ h =
      HomogeneousGroup.haarConv (flipHn h) (flipHn φ) ∘ e_inv := by
    ext x
    have h1 := congrFun (flipHn_haarConv φ h) (e_inv x)
    rw [flipHn_apply, he_inv, inv_inv] at h1
    exact h1
  have heLp_eq : eLpNorm (HomogeneousGroup.haarConv φ h) 2 μ =
      eLpNorm (HomogeneousGroup.haarConv (flipHn h) (flipHn φ)) 2 μ := by
    rw [hfl_eq]
    exact eLpNorm_comp_measurePreserving hconv_mem.aestronglyMeasurable hmp_inv
  have heLp_φ : eLpNorm (flipHn φ) 2 μ = eLpNorm φ 2 μ := by
    have heq : flipHn φ = φ ∘ e_inv :=
      funext fun p ↦ by rw [Function.comp_apply, he_inv, flipHn_apply]
    rw [heq]
    exact eLpNorm_comp_measurePreserving hφ.continuous.aestronglyMeasurable hmp_inv
  have hlint : ∫⁻ p : CRHeisenberg n, ‖flipHn h p‖ₑ ∂μ = ∫⁻ p : CRHeisenberg n, ‖h p‖ₑ ∂μ := by
    have heq : (fun p ↦ ‖flipHn h p‖ₑ) = (fun p ↦ ‖h p‖ₑ) ∘ e_inv :=
      funext fun p ↦ by rw [Function.comp_apply, he_inv, flipHn_apply]
    rw [heq]
    exact hmp_inv.lintegral_comp_emb e_inv.measurableEmbedding (fun p ↦ ‖h p‖ₑ)
  have hbound := HomogeneousGroup.eLpNorm_haarConv_le
    (integrable_flipHn hh_int) (p := 2) (by norm_num)
    (isSmoothHn_flipHn hφ).continuous.aestronglyMeasurable
  have hC_eq : ∫⁻ p : CRHeisenberg n, ‖h p‖ₑ ∂μ = ENNReal.ofReal C :=
    (ofReal_integral_norm_eq_lintegral_eNorm hh_int).symm
  rw [heLp_eq]
  refine hbound.trans_eq ?_
  rw [hlint, hC_eq, heLp_φ]

end RightConvolution

end Papers.arxiv_2512_11806

end
