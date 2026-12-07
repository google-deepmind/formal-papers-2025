module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, "MultiResolution Low-Rank
   Regularization of Dynamic Imaging Problems", arXiv:2502.20977 (v1),
   https://arxiv.org/abs/2502.20977, DOI: https://doi.org/10.1007/978-3-031-92366-1_6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20977.LocalLowRank

/-!
# Multiresolution Low-Rank (MRLR) Decomposition, Operator `\mathcal{L}_{\mathcal{W}, \bm{p}}`,
and Wavelet-Domain Regularization

This module formalizes Section 3 (`Multiresolution low-rank method`) of Tommi Heikkilä,
*MultiResolution Low-Rank Regularization of Dynamic Imaging Problems* (`arXiv:2502.20977v1`).

## Main declarations

* `Papers.arxiv_2502_20977.DetailSubband`,
  `Papers.arxiv_2502_20977.SubbandDir`,
  `Papers.arxiv_2502_20977.Orthogonal2DDWT`,
  `Papers.arxiv_2502_20977.identity2DDWT`,
  `Papers.arxiv_2502_20977.haar2DDWT`: 2D orthogonal discrete wavelet transform `\mathcal{W}`
  with scaling scale `j = 0` (`LL`) and directional detail scales `j = 1, \dots, J` (`HL, LH, HH`),
  modeled as a Hilbert-space linear isometric equivalence (`\mathcal{W}^{-1} = \mathcal{W}^*`),
  together with the trivial `J = 0` identity transform and a concrete `2 × 2` 2D Haar DWT (`J = 1`).
* `Papers.arxiv_2502_20977.waveletSeqOp`, `Papers.arxiv_2502_20977.waveletSeqInv`,
  `Papers.arxiv_2502_20977.sum_inner_waveletSeqOp`: framewise 2D DWT on dynamic image
  sequences and isometric inner-product preservation.
* `Papers.arxiv_2502_20977.mrlrNuclearFunctional`: the Multiresolution Low-Rank (MRLR)
  regularization functional in nuclear-norm form.
* `Papers.arxiv_2502_20977.mrlrLowRankOp`, `Papers.arxiv_2502_20977.mrlrLowRankAdj`,
  `Papers.arxiv_2502_20977.mrlrLowRankOp_adjoint_inner`,
  `Papers.arxiv_2502_20977.mrlrLowRankOp_mrlrLowRankAdj`,
  `Papers.arxiv_2502_20977.mrlrLowRankAdj_norm_eq`: the multiresolution low-rank operator
  `\mathcal{L}_{\mathcal{W}, \bm{p}}`, its exact Hilbert-space adjoint
  `\mathcal{L}_{\mathcal{W}, \bm{p}}^*`, and co-isometry / Parseval tight frame property.
* `Papers.arxiv_2502_20977.mrlrOpFunctional`,
  `Papers.arxiv_2502_20977.mrlrNuclearFunctional_eq_mrlrOpFunctional`: equivalence between
  the nuclear-norm MRLR objective and the `\ell^1` operator form.
* `Papers.arxiv_2502_20977.mrlrNuclearFunctional_eq_glrFunctional_of_identity`,
  `Papers.arxiv_2502_20977.haar2DDWT_mrlr_nonvacuity`: specialization to GLR and concrete
  intended-domain instantiation on `2 × 2` dynamic image sequences with `J = 1` Haar DWT.

## Source correspondence

Corresponds to `main.tex`, Section 3 (MRLR objective and Figure 2, lines 286–397).

## Formalization Notes

Line 304 labels the diagonal wavelet `\psi(x_1)\psi(x_2)` as `\psi^{HL}` (repeating the label
of the horizontal wavelet on line 302) instead of `\psi^{HH}`, and line 328 states that
`\mathcal{L}_{\mathcal{W}, \bm{p}}` is unitary rather than a co-isometry
(`\mathcal{L}_{\mathcal{W}, \bm{p}} \mathcal{L}_{\mathcal{W}, \bm{p}}^* = \mathrm{id}`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_20977

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Orthogonal 2D Discrete Wavelet Transform `\mathcal{W}` -/

section WaveletTransform

/-- The three directional 2D wavelet detail subbands at scales `j ≥ 1`:
horizontal (`\psi^{HL}(x_1, x_2) = \psi(x_1)\phi(x_2)`),
vertical (`\psi^{LH}(x_1, x_2) = \phi(x_1)\psi(x_2)`), and
diagonal (`\psi^{HH}(x_1, x_2) = \psi(x_1)\psi(x_2)`). -/
inductive DetailSubband : Type
  | hl
  | lh
  | hh
  deriving DecidableEq, Repr

/-- Equivalence between `DetailSubband` and `Fin 3`. -/
def detailSubbandEquivFin3 : DetailSubband ≃ Fin 3 where
  toFun
    | .hl => 0
    | .lh => 1
    | .hh => 2
  invFun
    | ⟨0, _⟩ => .hl
    | ⟨1, _⟩ => .lh
    | ⟨2, _⟩ => .hh
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype DetailSubband :=
  Fintype.ofEquiv (Fin 3) detailSubbandEquivFin3.symm

private theorem sum_detailSubband (f : DetailSubband → ℝ) :
    ∑ d : DetailSubband, f d = f .hl + f .lh + f .hh := by
  rw [← detailSubbandEquivFin3.symm.sum_comp, Fin.sum_univ_three]
  simp [detailSubbandEquivFin3, add_assoc]

/-- Subband orientation index at decomposition scale `j`:
at `j = 0`, the single scaling subband `LL` (`Unit`);
at `j ≥ 1`, the three directional detail subbands `HL`, `LH`, `HH` (`DetailSubband`). -/
@[expose] def SubbandDir : ℕ → Type
  | 0 => Unit
  | _ + 1 => DetailSubband

instance (j : ℕ) : DecidableEq (SubbandDir j) :=
  match j with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | _ + 1 => inferInstanceAs (DecidableEq DetailSubband)

instance (j : ℕ) : Fintype (SubbandDir j) :=
  match j with
  | 0 => inferInstanceAs (Fintype Unit)
  | _ + 1 => inferInstanceAs (Fintype DetailSubband)

/-- Subband coefficient Hilbert space
`\mathbb{R}^{N_{r,0} \times N_{c,0}} \oplus \bigoplus_{j=1}^J \bigoplus_{d \in \{HL, LH, HH\}}
\mathbb{R}^{N_{r,j} \times N_{c,j}}`
for a `(J + 1)`-scale 2D directional wavelet decomposition (`LL` at `j = 0`, and `HL, LH, HH`
at `j = 1, \dots, J`). -/
abbrev WaveletCoeffs {J : ℕ} (subbandRows subbandCols : Fin (J + 1) → ℕ) : Type :=
  EuclideanSpace ℝ (Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
    Fin (subbandRows j) × Fin (subbandCols j))

/-- Orthogonal 2D Discrete Wavelet Transform `\mathcal{W}` with scaling subband `j = 0` (`LL`)
and `J` detail scales `j = 1, ..., J` (`HL, LH, HH`), modeled as a Hilbert-space linear isometric
equivalence (`\mathcal{W}^{-1} = \mathcal{W}^*`). -/
@[ext]
structure Orthogonal2DDWT (Nr Nc J : ℕ) where
  /-- Number of rows in each subband array at scale `j` (`j = 0` scaling `LL`, `j ≥ 1`
  directional detail `HL, LH, HH`). -/
  subbandRows : Fin (J + 1) → ℕ
  /-- Number of columns in each subband array at scale `j` (`j = 0` scaling `LL`, `j ≥ 1`
  directional detail `HL, LH, HH`). -/
  subbandCols : Fin (J + 1) → ℕ
  /-- Unitary/orthogonal wavelet analysis transform `f ↦ (c_j)_{j=0}^J`. -/
  transform : ImageFrame Nr Nc ≃ₗᵢ[ℝ] WaveletCoeffs subbandRows subbandCols

/-- Extract scale-`j`, direction-`d` wavelet coefficients as an `ImageFrame`. -/
def waveletSubbandFrame {J : ℕ} {subbandRows subbandCols : Fin (J + 1) → ℕ}
    (c : WaveletCoeffs subbandRows subbandCols) (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) :
    ImageFrame (subbandRows j) (subbandCols j) :=
  WithLp.toLp 2 fun px : Fin (subbandRows j) × Fin (subbandCols j) ↦ WithLp.ofLp c ⟨j, d, px⟩

@[simp, grind =]
theorem waveletSubbandFrame_apply {J : ℕ} {subbandRows subbandCols : Fin (J + 1) → ℕ}
    (c : WaveletCoeffs subbandRows subbandCols) (j : Fin (J + 1)) (d : SubbandDir (j : ℕ))
    (px : Fin (subbandRows j) × Fin (subbandCols j)) :
    WithLp.ofLp (waveletSubbandFrame c j d) px = WithLp.ofLp c ⟨j, d, px⟩ := by rfl

/-- Identity 0-scale transform (`J = 0`), used to recover spatial LLR and GLR as special cases. -/
@[expose] def identity2DDWT (Nr Nc : ℕ) : Orthogonal2DDWT Nr Nc 0 where
  subbandRows := fun _ ↦ Nr
  subbandCols := fun _ ↦ Nc
  transform :=
    { toLinearMap :=
        { toFun := fun f ↦ WithLp.toLp 2
            fun q : Σ (j : Fin 1) (_ : SubbandDir (j : ℕ)), Fin Nr × Fin Nc ↦
              WithLp.ofLp f q.2.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      invFun := fun c ↦ WithLp.toLp 2 fun px : Fin Nr × Fin Nc ↦ WithLp.ofLp c ⟨0, (), px⟩
      left_inv := fun f ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun c ↦ by ext ⟨j, d, i, k⟩; fin_cases j; cases d; rfl
      norm_map' := fun f ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fintype.sum_sigma,
          Fin.sum_univ_one]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod]
        rw [Fintype.sum_sigma]
        change (∑ _ : Unit, ∑ x : Fin Nr × Fin Nc, WithLp.ofLp f x * star (WithLp.ofLp f x)) =
          ∑ x : Fin Nr × Fin Nc, WithLp.ofLp f x * star (WithLp.ofLp f x)
        simp }

/-- Pointwise coefficient map of the 1-level (`J = 1`) 2D orthogonal Haar DWT on `2 × 2` images,
assigning scaling (`LL`) coefficients at `j = 0` and directional detail (`HL, LH, HH`)
coefficients at `j = 1`. -/
noncomputable def haarForwardFun (f : ImageFrame 2 2) :
    ∀ (j : Fin 2), SubbandDir (j : ℕ) → Fin 1 × Fin 1 → ℝ
  | ⟨0, _⟩, (), _ =>
    (WithLp.ofLp f (0, 0) + WithLp.ofLp f (1, 0) +
      WithLp.ofLp f (0, 1) + WithLp.ofLp f (1, 1)) / 2
  | ⟨1, _⟩, .hl, _ =>
    (WithLp.ofLp f (0, 0) - WithLp.ofLp f (1, 0) +
      WithLp.ofLp f (0, 1) - WithLp.ofLp f (1, 1)) / 2
  | ⟨1, _⟩, .lh, _ =>
    (WithLp.ofLp f (0, 0) + WithLp.ofLp f (1, 0) -
      WithLp.ofLp f (0, 1) - WithLp.ofLp f (1, 1)) / 2
  | ⟨1, _⟩, .hh, _ =>
    (WithLp.ofLp f (0, 0) - WithLp.ofLp f (1, 0) -
      WithLp.ofLp f (0, 1) + WithLp.ofLp f (1, 1)) / 2

/-- Concrete 1-level (`J = 1`) 2D orthogonal Haar discrete wavelet transform on `2 × 2` images,
mapping `f` to `j = 0` scaling (`LL`, size `1 × 1`) and `j = 1` directional details (`HL, LH, HH`,
each of size `1 × 1`). -/
noncomputable def haar2DDWT : Orthogonal2DDWT 2 2 1 where
  subbandRows := fun _ ↦ 1
  subbandCols := fun _ ↦ 1
  transform :=
    { toLinearMap :=
        { toFun := fun f ↦ WithLp.toLp 2
            fun q : Σ (j : Fin 2) (_ : SubbandDir (j : ℕ)), Fin 1 × Fin 1 ↦
              haarForwardFun f q.1 q.2.1 q.2.2
          map_add' := fun f g ↦ by
            ext ⟨j, dir, r, c⟩
            fin_cases j <;> cases dir <;> fin_cases r <;> fin_cases c <;>
              dsimp [haarForwardFun] <;> ring
          map_smul' := fun s f ↦ by
            ext ⟨j, dir, r, c⟩
            fin_cases j <;> cases dir <;> fin_cases r <;> fin_cases c <;>
              dsimp [haarForwardFun] <;> ring }
      invFun := fun w ↦ WithLp.toLp 2 fun px : Fin 2 × Fin 2 ↦
        let p0 : Fin 1 × Fin 1 := (0, 0)
        let sLL := WithLp.ofLp w ⟨0, (), p0⟩
        let dHL := WithLp.ofLp w ⟨1, DetailSubband.hl, p0⟩
        let dLH := WithLp.ofLp w ⟨1, DetailSubband.lh, p0⟩
        let dHH := WithLp.ofLp w ⟨1, DetailSubband.hh, p0⟩
        match px with
        | (0, 0) => (sLL + dHL + dLH + dHH) / 2
        | (1, 0) => (sLL - dHL + dLH - dHH) / 2
        | (0, 1) => (sLL + dHL - dLH - dHH) / 2
        | (1, 1) => (sLL - dHL - dLH + dHH) / 2
      left_inv := fun f ↦ by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> dsimp [haarForwardFun] <;> ring
      right_inv := fun w ↦ by
        ext ⟨j, dir, r, c⟩
        fin_cases j <;> cases dir <;> fin_cases r <;> fin_cases c <;>
          dsimp [haarForwardFun] <;> ring
      norm_map' := fun f ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        rw [Fin.sum_univ_two]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.sum_univ_one, Fin.sum_univ_two,
          star_trivial]
        have h0 : (∑ x : SubbandDir 0,
            haarForwardFun f 0 x (0, 0) * haarForwardFun f 0 x (0, 0)) =
            ((WithLp.ofLp f (0, 0) + WithLp.ofLp f (1, 0) +
              WithLp.ofLp f (0, 1) + WithLp.ofLp f (1, 1)) / 2) ^ 2 := by
          change ∑ _ : Unit, _ = _
          simp [haarForwardFun, sq]
        have h1 : (∑ x : SubbandDir ((1 : Fin 2) : ℕ),
            haarForwardFun f 1 x (0, 0) * haarForwardFun f 1 x (0, 0)) =
            ((WithLp.ofLp f (0, 0) - WithLp.ofLp f (1, 0) +
              WithLp.ofLp f (0, 1) - WithLp.ofLp f (1, 1)) / 2) ^ 2 +
            ((WithLp.ofLp f (0, 0) + WithLp.ofLp f (1, 0) -
              WithLp.ofLp f (0, 1) - WithLp.ofLp f (1, 1)) / 2) ^ 2 +
            ((WithLp.ofLp f (0, 0) - WithLp.ofLp f (1, 0) -
              WithLp.ofLp f (0, 1) + WithLp.ofLp f (1, 1)) / 2) ^ 2 := by
          change ∑ x : DetailSubband, _ = _
          rw [sum_detailSubband]
          simp [haarForwardFun, sq]
        change (∑ x : SubbandDir 0,
            haarForwardFun f 0 x (0, 0) * haarForwardFun f 0 x (0, 0)) +
          (∑ x : SubbandDir ((1 : Fin 2) : ℕ),
            haarForwardFun f 1 x (0, 0) * haarForwardFun f 1 x (0, 0)) = _
        rw [h0, h1]
        ring }

end WaveletTransform

/-! ### 2. Framewise Wavelet Sequence Operator and MRLR Objective (`main.tex:309–311`) -/

section MRLRObjective

/-- Framewise 2D orthogonal wavelet transform `\mathcal{W} : (f_t)_{t=1}^T \mapsto
(\mathcal{W} f_t)_{t=1}^T`, producing a dynamic coefficient sequence at each scale
`j \in \{0, \dots, J\}` and directional subband `d`. -/
def waveletSeqOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) :
    ImageSeq T Nr Nc →ₗ[ℝ]
      (∀ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
        ImageSeq T (W.subbandRows j) (W.subbandCols j)) where
  toFun f j d := ofFrames fun t ↦ waveletSubbandFrame (W.transform (seqFrame f t)) j d
  map_add' f g := by
    ext j d ⟨t, r, c⟩
    have hf : seqFrame (f + g) t = seqFrame f t + seqFrame g t := by
      ext ⟨i, k⟩; simp [seqFrame_def, seqEntry_def]
    simp [ofFrames_def, hf, map_add]
  map_smul' s f := by
    ext j d ⟨t, r, c⟩
    have hf : seqFrame (s • f) t = s • seqFrame f t := by
      ext ⟨i, k⟩; simp [seqFrame_def, seqEntry_def]
    simp [ofFrames_def, hf, map_smul]

/-- Inverse framewise 2D orthogonal wavelet transform `\mathcal{W}^{-1} = \mathcal{W}^*`. -/
noncomputable def waveletSeqInv {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) :
    (∀ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
      ImageSeq T (W.subbandRows j) (W.subbandCols j)) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun := fun coeff ↦ ofFrames fun t ↦
    W.transform.symm (WithLp.toLp 2
      fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
        Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
        seqEntry (coeff q.1 q.2.1) t q.2.2.1 q.2.2.2)
  map_add' := fun a b ↦ by
    ext ⟨t, i, k⟩
    have hc : (WithLp.toLp 2
        fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
          Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
          seqEntry ((a + b) q.1 q.2.1) t q.2.2.1 q.2.2.2) =
        (WithLp.toLp 2
          fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
            Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
            seqEntry (a q.1 q.2.1) t q.2.2.1 q.2.2.2) +
          (WithLp.toLp 2
            fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
              Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
              seqEntry (b q.1 q.2.1) t q.2.2.1 q.2.2.2) := by
      ext ⟨j, d, r, c⟩; simp [seqEntry_def]
    simp only [ofFrames_def]
    rw [hc, map_add]
    rfl
  map_smul' := fun s a ↦ by
    ext ⟨t, i, k⟩
    have hc : (WithLp.toLp 2
        fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
          Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
          seqEntry ((s • a) q.1 q.2.1) t q.2.2.1 q.2.2.2) =
        s • (WithLp.toLp 2
          fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
            Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
            seqEntry (a q.1 q.2.1) t q.2.2.1 q.2.2.2) := by
      ext ⟨j, d, r, c⟩; simp [seqEntry_def]
    simp only [ofFrames_def]
    rw [hc, map_smul]
    rfl

@[simp, grind =]
theorem waveletSeqInv_waveletSeqOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    (f : ImageSeq T Nr Nc) :
    waveletSeqInv W (waveletSeqOp W f) = f := by
  ext ⟨t, i, k⟩
  have hc : (WithLp.toLp 2
      fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
        Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
        seqEntry (waveletSeqOp W f q.1 q.2.1) t q.2.2.1 q.2.2.2) =
      W.transform (seqFrame f t) := by
    ext ⟨j, d, r, c⟩
    simp [waveletSeqOp, seqEntry_def, ofFrames_def]
  simp only [waveletSeqInv, LinearMap.coe_mk, AddHom.coe_mk, ofFrames_def, hc,
    W.transform.symm_apply_apply]
  simp [seqFrame_def, seqEntry_def]

@[simp, grind =]
theorem waveletSeqOp_waveletSeqInv {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    (coeff : ∀ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
      ImageSeq T (W.subbandRows j) (W.subbandCols j)) :
    waveletSeqOp W (waveletSeqInv W coeff) = coeff := by
  ext j d ⟨t, r, c⟩
  have hf : seqFrame (waveletSeqInv W coeff) t =
      W.transform.symm (WithLp.toLp 2
        fun q : Σ (j : Fin (J + 1)) (_ : SubbandDir (j : ℕ)),
          Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
          seqEntry (coeff q.1 q.2.1) t q.2.2.1 q.2.2.2) := by
    ext ⟨j', r', c'⟩
    simp [seqFrame_def, seqEntry_def, waveletSeqInv, ofFrames_def]
  simp only [waveletSeqOp, LinearMap.coe_mk, AddHom.coe_mk, ofFrames_def, hf,
    W.transform.apply_symm_apply, waveletSubbandFrame_apply]
  simp [seqEntry_def]

/-- Scale- and subband-wise inner product preservation for `waveletSeqOp`:
`\sum_{j=0}^J \sum_d \langle (\mathcal{W}\bm{f})_{j,d}, (\mathcal{W}\bm{g})_{j,d} \rangle =
\langle \bm{f}, \bm{g} \rangle`. -/
theorem sum_inner_waveletSeqOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    (f g : ImageSeq T Nr Nc) :
    ∑ j : Fin (J + 1), ∑ d : SubbandDir (j : ℕ),
      inner ℝ (waveletSeqOp W f j d) (waveletSeqOp W g j d) = inner ℝ f g := by
  simp_rw [inner_imageSeq_eq_sum_frames]
  conv_lhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← W.transform.inner_map_map (seqFrame f t) (seqFrame g t)]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun px _ ↦ ?_
  simp [waveletSeqOp, seqFrame_def, seqEntry_def, ofFrames_def]

/-- Multiresolution Low-Rank (MRLR) regularization functional in nuclear-norm form
(`main.tex:309–311`), keeping each directional subband `(j, d)` in separate Casorati
matrix patches:
`\mathrm{MRLR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda \sum_{j=0}^J \sum_d \sum_{k=1}^{K_{j,d}} \|(\mathcal{M}_{\bm{p}(j,d,k)}
(\mathcal{W}\bm{f})_{j,d})_k\|_*`. -/
noncomputable def mrlrNuclearFunctional {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A f - m‖ ^ 2 +
    lam * ∑ j : Fin (J + 1), ∑ d : SubbandDir (j : ℕ), ∑ k : Fin (K j d),
      Matrix.nuclearNorm (patchedCasoratiOp (P j d) (waveletSeqOp W f j d) k)

/-- Definitional expansion of `mrlrNuclearFunctional`. -/
theorem mrlrNuclearFunctional_def {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) :
    mrlrNuclearFunctional W P A m lam f =
      ‖blockDiagForward A f - m‖ ^ 2 +
        lam * ∑ j : Fin (J + 1), ∑ d : SubbandDir (j : ℕ), ∑ k : Fin (K j d),
          Matrix.nuclearNorm (patchedCasoratiOp (P j d) (waveletSeqOp W f j d) k) :=
  by rfl

/-- Non-negativity of `mrlrNuclearFunctional` for `0 ≤ lam`. -/
theorem mrlrNuclearFunctional_nonneg {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) {lam : ℝ} (hlam : 0 ≤ lam) (f : ImageSeq T Nr Nc) :
    0 ≤ mrlrNuclearFunctional W P A m lam f := by
  rw [mrlrNuclearFunctional_def W P A m lam f]
  refine add_nonneg (sq_nonneg _) (mul_nonneg hlam ?_)
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun d _ ↦
    Finset.sum_nonneg fun k _ ↦ Matrix.nuclearNorm_nonneg _

end MRLRObjective

/-! ### 3. Operator `\mathcal{L}_{\mathcal{W}, \bm{p}}`, Adjoint, and `\ell^1` Equivalence
(`main.tex:315–326`) -/

section MRLROperator

/-- Index type `\Sigma (j : Fin (J + 1)) (d : SubbandDir j) (k : Fin (K j d)), Fin (r j d k)`
of multiresolution singular value coefficients across scales and directional subbands. -/
abbrev MRLRIndex {J : ℕ} (K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ)
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ) : Type :=
  Σ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)), Fin (r j d k)

/-- Multiresolution low-rank analysis operator `\mathcal{L}_{\mathcal{W}, \bm{p}}`
(lines 319–328), stacking `\mathcal{L}_{\bm{p}(j, d)}(\mathcal{W}\bm{f})_{j, d}` across scales
`j = 0, \dots, J` and directional subbands `d`. -/
def mrlrLowRankOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin ((P j d).patchSize k)) (Fin (r j d k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin T) (Fin (r j d k)) ℝ) :
    ImageSeq T Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (MRLRIndex K r) where
  toFun x := WithLp.toLp 2 fun q : MRLRIndex K r ↦
    WithLp.ofLp
      (patchedLowRankOp (P q.1 q.2.1) (r q.1 q.2.1) (U q.1 q.2.1) (V q.1 q.2.1)
        (waveletSeqOp W x q.1 q.2.1))
      ⟨q.2.2.1, q.2.2.2⟩
  map_add' x y := by
    ext ⟨j, d, k, i⟩
    simp [map_add]
  map_smul' c x := by
    ext ⟨j, d, k, i⟩
    simp [map_smul]

/-- Adjoint synthesis operator `\mathcal{L}_{\mathcal{W}, \bm{p}}^*`, applying
`\mathcal{L}_{\bm{p}(j, d)}^*` at each scale `j` and subband `d` followed by
`\mathcal{W}^{-1} = \mathcal{W}^*`. -/
noncomputable def mrlrLowRankAdj {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin ((P j d).patchSize k)) (Fin (r j d k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin T) (Fin (r j d k)) ℝ) :
    EuclideanSpace ℝ (MRLRIndex K r) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun := fun y ↦ waveletSeqInv W fun (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) ↦
    patchedLowRankAdj (P j d) (r j d) (U j d) (V j d)
      (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
        WithLp.ofLp y ⟨j, d, q.1, q.2⟩)
  map_add' := fun y z ↦ by
    have hsub : (fun (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) ↦
        patchedLowRankAdj (P j d) (r j d) (U j d) (V j d)
          (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
            WithLp.ofLp (y + z) ⟨j, d, q.1, q.2⟩)) =
        (fun (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) ↦
          patchedLowRankAdj (P j d) (r j d) (U j d) (V j d)
            (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
              WithLp.ofLp y ⟨j, d, q.1, q.2⟩)) +
        (fun (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) ↦
          patchedLowRankAdj (P j d) (r j d) (U j d) (V j d)
            (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
              WithLp.ofLp z ⟨j, d, q.1, q.2⟩)) := by
      funext j d
      have hyz : (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
          WithLp.ofLp (y + z) ⟨j, d, q.1, q.2⟩) =
          (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
            WithLp.ofLp y ⟨j, d, q.1, q.2⟩) +
            (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
              WithLp.ofLp z ⟨j, d, q.1, q.2⟩) := by
        ext ⟨k, i⟩; rfl
      simp only [Pi.add_apply, hyz, map_add]
    rw [hsub, map_add]
  map_smul' := fun c y ↦ by
    have hsub : (fun (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) ↦
        patchedLowRankAdj (P j d) (r j d) (U j d) (V j d)
          (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
            WithLp.ofLp (c • y) ⟨j, d, q.1, q.2⟩)) =
        c • (fun (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) ↦
          patchedLowRankAdj (P j d) (r j d) (U j d) (V j d)
            (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
              WithLp.ofLp y ⟨j, d, q.1, q.2⟩)) := by
      funext j d
      have hcy : (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
          WithLp.ofLp (c • y) ⟨j, d, q.1, q.2⟩) =
          c • (WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦
            WithLp.ofLp y ⟨j, d, q.1, q.2⟩) := by
        ext ⟨k, i⟩; rfl
      simp only [Pi.smul_apply, hcy, map_smul]
    rw [hsub, map_smul]
    simp

/-- Exact Hilbert-space adjointness
`\langle \mathcal{L}_{\mathcal{W}, \bm{p}}\bm{x}, y \rangle =
\langle \bm{x}, \mathcal{L}_{\mathcal{W}, \bm{p}}^* y \rangle`. -/
theorem mrlrLowRankOp_adjoint_inner {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin ((P j d).patchSize k)) (Fin (r j d k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin T) (Fin (r j d k)) ℝ)
    (x : ImageSeq T Nr Nc) (y : EuclideanSpace ℝ (MRLRIndex K r)) :
    inner ℝ (mrlrLowRankOp W P r U V x) y = inner ℝ x (mrlrLowRankAdj W P r U V y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  rw [← sum_inner_waveletSeqOp W]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let yjd : EuclideanSpace ℝ (Σ k : Fin (K j d), Fin (r j d k)) :=
    WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦ WithLp.ofLp y ⟨j, d, q.1, q.2⟩
  calc
    (∑ q : Σ k : Fin (K j d), Fin (r j d k),
        WithLp.ofLp y ⟨j, d, q.1, q.2⟩ *
          star (WithLp.ofLp (mrlrLowRankOp W P r U V x) ⟨j, d, q.1, q.2⟩))
        = inner ℝ (patchedLowRankOp (P j d) (r j d) (U j d) (V j d)
            (waveletSeqOp W x j d)) yjd := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun ⟨k, i⟩ _ ↦ rfl
    _ = inner ℝ (waveletSeqOp W x j d)
          (patchedLowRankAdj (P j d) (r j d) (U j d) (V j d) yjd) :=
          patchedLowRankOp_adjoint_inner (P j d) (r j d) (U j d) (V j d)
            (waveletSeqOp W x j d) yjd
    _ = inner ℝ (waveletSeqOp W x j d)
          (waveletSeqOp W (mrlrLowRankAdj W P r U V y) j d) := by
          dsimp only [mrlrLowRankAdj, LinearMap.coe_mk, AddHom.coe_mk, yjd]
          rw [waveletSeqOp_waveletSeqInv]

/-- Co-isometry identity
`\mathcal{L}_{\mathcal{W}, \bm{p}}(\mathcal{L}_{\mathcal{W}, \bm{p}}^* y) = y` when `\mathcal{W}`
is orthogonal and every scale-subband-patch factor pair `(U j d k, V j d k)` has orthonormal
columns. -/
theorem mrlrLowRankOp_mrlrLowRankAdj {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ)
    {U : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin ((P j d).patchSize k)) (Fin (r j d k)) ℝ}
    {V : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin T) (Fin (r j d k)) ℝ}
    (hU : ∀ j d k, (U j d k).IsOrthonormalCols)
    (hV : ∀ j d k, (V j d k).IsOrthonormalCols)
    (y : EuclideanSpace ℝ (MRLRIndex K r)) :
    mrlrLowRankOp W P r U V (mrlrLowRankAdj W P r U V y) = y := by
  ext ⟨j, d, k, i⟩
  let yjd : EuclideanSpace ℝ (Σ k : Fin (K j d), Fin (r j d k)) :=
    WithLp.toLp 2 fun q : Σ k : Fin (K j d), Fin (r j d k) ↦ WithLp.ofLp y ⟨j, d, q.1, q.2⟩
  have hstep := patchedLowRankOp_patchedLowRankAdj (P j d) (r j d) (hU j d) (hV j d) yjd
  have hcoord : WithLp.ofLp (patchedLowRankOp (P j d) (r j d) (U j d) (V j d)
      (patchedLowRankAdj (P j d) (r j d) (U j d) (V j d) yjd)) ⟨k, i⟩ =
      WithLp.ofLp y ⟨j, d, k, i⟩ :=
    congrFun (congrArg WithLp.ofLp hstep) ⟨k, i⟩
  dsimp only [mrlrLowRankOp, mrlrLowRankAdj, LinearMap.coe_mk, AddHom.coe_mk, yjd]
  rw [waveletSeqOp_waveletSeqInv]
  exact hcoord

/-- Isometric embedding property `‖\mathcal{L}_{\mathcal{W}, \bm{p}}^* y‖ = ‖y‖` when every
scale-subband-patch factor pair has orthonormal columns. -/
theorem mrlrLowRankAdj_norm_eq {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ)
    {U : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin ((P j d).patchSize k)) (Fin (r j d k)) ℝ}
    {V : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin T) (Fin (r j d k)) ℝ}
    (hU : ∀ j d k, (U j d k).IsOrthonormalCols)
    (hV : ∀ j d k, (V j d k).IsOrthonormalCols)
    (y : EuclideanSpace ℝ (MRLRIndex K r)) :
    ‖mrlrLowRankAdj W P r U V y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← mrlrLowRankOp_adjoint_inner,
    mrlrLowRankOp_mrlrLowRankAdj W P r hU hV]

/-- Multiresolution Low-Rank (MRLR) regularization functional in `\ell^1` operator form
(`main.tex:315–317`):
`\mathrm{MRLR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda \|\mathcal{L}_{\mathcal{W}, \bm{p}}\bm{f}\|_1`. -/
noncomputable def mrlrOpFunctional {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J)
    {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin ((P j d).patchSize k)) (Fin (r j d k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix (Fin T) (Fin (r j d k)) ℝ)
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A f - m‖ ^ 2 +
    lam * ∑ q : MRLRIndex K r, |WithLp.ofLp (mrlrLowRankOp W P r U V f) q|

/-- Exact equivalence between the nuclear-norm MRLR objective (`main.tex:309–311`) and the
`\ell^1` operator MRLR objective (`main.tex:315–317`) when `(U j d k, V j d k)` are compact SVD
factors of `(\mathcal{M}_{\bm{p}(j, d, k)} (\mathcal{W}\bm{f})_{j, d})_k`. -/
theorem mrlrNuclearFunctional_eq_mrlrOpFunctional {T Nr Nc J : ℕ} {M : Fin T → ℕ}
    (W : Orthogonal2DDWT Nr Nc J) {K : ∀ j : Fin (J + 1), SubbandDir (j : ℕ) → ℕ}
    (P : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)),
      PatchPartition (W.subbandRows j) (W.subbandCols j) (K j d))
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ)
    (r : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)), Fin (K j d) → ℕ)
    (D : ∀ (j : Fin (J + 1)) (d : SubbandDir (j : ℕ)) (k : Fin (K j d)),
      Matrix.CompactSVD ((P j d).patchSize k) T (r j d k))
    {f : ImageSeq T Nr Nc}
    (hD : ∀ j d k, (D j d k).IsCompactSVD (patchedCasoratiOp (P j d) (waveletSeqOp W f j d) k)) :
    mrlrNuclearFunctional W P A m lam f =
      mrlrOpFunctional W P r (fun j d k ↦ (D j d k).U) (fun j d k ↦ (D j d k).V) A m lam f := by
  rw [mrlrNuclearFunctional_def, mrlrOpFunctional]
  congr 2
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.CompactSVD.IsCompactSVD.nuclearNorm_eq (hD j d k)]
  rcases (Matrix.CompactSVD.isCompactSVD_iff (D j d k)
    (patchedCasoratiOp (P j d) (waveletSeqOp W f j d) k)).mp (hD j d k) with
    ⟨hUjdk, hVjdk, hsjdk, hEval⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmat : (D j d k).Uᵀ * patchedCasoratiOp (P j d) (waveletSeqOp W f j d) k * (D j d k).V =
      Matrix.diagonal (D j d k).s := by
    rw [hEval, Matrix.CompactSVD.eval_def]
    calc
      (D j d k).Uᵀ * ((D j d k).U * Matrix.diagonal (D j d k).s * (D j d k).Vᵀ) *
          (D j d k).V
          = ((D j d k).Uᵀ * (D j d k).U) * Matrix.diagonal (D j d k).s *
              ((D j d k).Vᵀ * (D j d k).V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (D j d k).s := by
            rw [hUjdk, hVjdk, Matrix.one_mul, Matrix.mul_one]
  simp only [mrlrLowRankOp, LinearMap.coe_mk, AddHom.coe_mk, patchedLowRankOp_apply, hmat,
    Matrix.diagonal_apply_eq]
  exact (abs_of_nonneg (hsjdk i)).symm

/-- With `J = 0`, `identity2DDWT`, and a single global patch, `mrlrNuclearFunctional` reduces
to the Global Low-Rank functional `glrFunctional`. -/
theorem mrlrNuclearFunctional_eq_glrFunctional_of_identity {T Nr Nc : ℕ} {M : Fin T → ℕ}
    (A : ∀ t : Fin T, ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin (M t)))
    (m : MeasurementSeq M) (lam : ℝ) (f : ImageSeq T Nr Nc) :
    mrlrNuclearFunctional (identity2DDWT Nr Nc) (fun _ _ ↦ globalPatchPartition Nr Nc)
        A m lam f =
      glrFunctional A m lam f := by
  unfold mrlrNuclearFunctional
  rw [glrFunctional_def, Fin.sum_univ_one]
  congr 2
  have hsum : (∑ d : SubbandDir ((0 : Fin 1) : ℕ), ∑ k : Fin 1,
      Matrix.nuclearNorm
        (patchedCasoratiOp (globalPatchPartition Nr Nc)
          (waveletSeqOp (identity2DDWT Nr Nc) f 0 d) k)) =
      Matrix.nuclearNorm
        (patchedCasoratiOp (globalPatchPartition Nr Nc)
          (waveletSeqOp (identity2DDWT Nr Nc) f 0 ()) 0) := by
    change ∑ d : Unit, ∑ k : Fin 1, _ = _
    simp
  have hmat :
      patchedCasoratiOp (globalPatchPartition Nr Nc)
          (waveletSeqOp (identity2DDWT Nr Nc) f 0 ()) 0 =
        casoratiOp T Nr Nc f := by
    rw [patchedCasoratiOp_def, casoratiOp_def]
    ext r t
    simp [globalPatchPartition_pixelEquiv_apply, waveletSeqOp, identity2DDWT, seqEntry_def,
      ofFrames_def, seqFrame_def]
    rfl
  exact hsum.trans (congrArg Matrix.nuclearNorm hmat)

/-- Intended-domain non-vacuity witness: on `T = 2` frames of `2 × 2` images with the 2D Haar DWT
(`J = 1`) and directional subband patches (`K_{0, LL} = 1` patch of size `1 × 1`, and
`K_{1, HL} = K_{1, LH} = K_{1, HH} = 1` directional patches each of size `1 × 1`),
`mrlrNuclearFunctional_eq_mrlrOpFunctional` and the co-isometry identity
`mrlrLowRankOp_mrlrLowRankAdj` hold simultaneously on a non-zero dynamic image sequence. -/
theorem haar2DDWT_mrlr_nonvacuity :
    ∃ (f : ImageSeq 2 2 2)
      (A : ∀ _ : Fin 2, ImageFrame 2 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (P : ∀ (j : Fin 2) (_ : SubbandDir (j : ℕ)),
        PatchPartition (haar2DDWT.subbandRows j) (haar2DDWT.subbandCols j) 1)
      (r : ∀ (j : Fin 2) (_ : SubbandDir (j : ℕ)), Fin 1 → ℕ)
      (D : ∀ (j : Fin 2) (d : SubbandDir (j : ℕ)) (k : Fin 1),
        Matrix.CompactSVD ((P j d).patchSize k) 2 (r j d k)),
      f ≠ 0 ∧
      (∀ j d k, ((D j d k).U).IsOrthonormalCols) ∧
      (∀ j d k, ((D j d k).V).IsOrthonormalCols) ∧
      (∀ j d k,
        (D j d k).IsCompactSVD (patchedCasoratiOp (P j d) (waveletSeqOp haar2DDWT f j d) k)) ∧
      mrlrNuclearFunctional haar2DDWT P A (0 : MeasurementSeq (fun _ ↦ 4)) 1 f =
        mrlrOpFunctional haar2DDWT P r (fun j d k ↦ (D j d k).U) (fun j d k ↦ (D j d k).V)
          A (0 : MeasurementSeq (fun _ ↦ 4)) 1 f := by
  let f : ImageSeq 2 2 2 := WithLp.toLp 2 fun q : Fin 2 × Fin 2 × Fin 2 ↦
    if q = (0, 0, 0) then 2 else 0
  let A : ∀ _ : Fin 2, ImageFrame 2 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := fun _ ↦
    { toFun := fun img ↦ WithLp.toLp 2 fun idx : Fin 4 ↦
        WithLp.ofLp img ((colMajorEquiv 2 2).symm idx)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let P : ∀ (j : Fin 2) (_ : SubbandDir (j : ℕ)),
      PatchPartition (haar2DDWT.subbandRows j) (haar2DDWT.subbandCols j) 1 :=
    fun _ _ ↦ globalPatchPartition 1 1
  let r : ∀ (j : Fin 2) (_ : SubbandDir (j : ℕ)), Fin 1 → ℕ :=
    fun j d k ↦ min ((P j d).patchSize k) 2
  let D : ∀ (j : Fin 2) (d : SubbandDir (j : ℕ)) (k : Fin 1),
      Matrix.CompactSVD ((P j d).patchSize k) 2 (r j d k) :=
    fun j d k ↦ Matrix.canonicalThinSVD (patchedCasoratiOp (P j d) (waveletSeqOp haar2DDWT f j d) k)
  have hD : ∀ j d k,
      (D j d k).IsCompactSVD (patchedCasoratiOp (P j d) (waveletSeqOp haar2DDWT f j d) k) :=
    fun j d k ↦ (Matrix.isOrderedThinSVD_canonicalThinSVD _).1
  refine ⟨f, A, P, r, D, ?_, ?_, ?_, hD, ?_⟩
  · intro hf0
    have h000 : WithLp.ofLp f (0, 0, 0) = 0 := by rw [hf0]; rfl
    simp [f] at h000
  · intro j d k; exact (hD j d k).1
  · intro j d k; exact (hD j d k).2.1
  · exact mrlrNuclearFunctional_eq_mrlrOpFunctional haar2DDWT P A
      (0 : MeasurementSeq (fun _ ↦ 4)) 1 r D hD

end MRLROperator

end Papers.arxiv_2502_20977
