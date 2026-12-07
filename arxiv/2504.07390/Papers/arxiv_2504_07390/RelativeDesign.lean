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
public import PaperLib.InformationTheory.UnitaryDesign.SecondMoment
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNorm
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Twirling Channels, Choi Matrices, and Approximate Unitary Designs

This file formalizes the twirling-channel, relative-error, and additive-error (diamond-norm)
unitary `t`-design framework referenced in Yada, Suzuki, Mitsuhashi, and Yoshioka
(`arXiv:2504.07390`, `main.tex` lines 161 and 288–289), reusing `Matrix.measureTensorTwirl`,
`Matrix.traceNorm`, `PaperLib.QuantumChannel.tensorId`, and `PaperLib.QuantumChannel.diamondNorm`:

* `Matrix.measureTensorTwirl`, `twirlChannelAncilla`, and `choiMatrix`: the `t`-fold twirling
  channel `\Phi_\nu^{(t)}`, its ancilla extension `\Phi_\nu^{(t)} \otimes \mathrm{id}_\kappa`, and
  its Choi matrix `J(\Phi_\nu^{(t)})`.
* `choiMatrix_le_iff_cp`: Choi–Jamiołkowski equivalence between Loewner order on Choi matrices and
  complete-positivity order on arbitrary finite ancilla systems.
* `IsRelativeApproxUnitaryDesign` and `IsAdditiveApproxUnitaryDesign`: relative-error and
  diamond-norm additive-error `\varepsilon`-approximate unitary `t`-designs.
* `choiMatrix_embedMeasure_le_of_le` and `choiMatrix_mconv_le_of_le`: CP-order monotonicity under
  subsystem embedding and ensemble convolution, used in `PatchworkCircuit.lean`.
-/

public section

open Matrix MeasureTheory
open scoped Kronecker MeasureTheory InnerProductSpace

namespace Papers.arxiv_2504_07390

section TwirlingAndChoi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_finset_sum_aux {α β E : Type*} [MeasurableSpace β] {μ : Measure β}
    [NormedAddCommGroup E] (s : Finset α) (f : α → β → E)
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, f a x) μ := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _
    simp only [Finset.sum_empty]
    exact integrable_zero β E μ
  · intro a s' ha ih hf'
    have hfun : (fun x ↦ ∑ b ∈ insert a s', f b x) =
        fun x ↦ f a x + ∑ b ∈ s', f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf' a (Finset.mem_insert_self a s')).add
      (ih fun b hb ↦ hf' b (Finset.mem_insert_of_mem hb))

/-- The Choi matrix `J(\Phi_\nu^{(t)})` of the `t`-fold twirling channel, indexed by
`(Fin t → ι) × (Fin t → ι)`: `J(\Phi_\nu^{(t)})_{(a,c),(b,d)} = M_\nu^{(t)}_{(a,b),(c,d)}`. -/
noncomputable def choiMatrix (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    Matrix ((Fin t → ι) × (Fin t → ι)) ((Fin t → ι) × (Fin t → ι)) ℂ :=
  Matrix.of fun p q ↦ momentOp ν t (p.1, q.1) (p.2, q.2)

lemma choiMatrix_apply (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (p q : (Fin t → ι) × (Fin t → ι)) :
    choiMatrix ν t p q = momentOp ν t (p.1, q.1) (p.2, q.2) := by
  rfl

lemma choiMatrix_apply_integral (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (a c b d : Fin t → ι) :
    choiMatrix ν t (a, c) (b, d) =
      ∫ U : Matrix.unitaryGroup ι ℂ,
        Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) a c *
          star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) b d) ∂ν := by
  rw [choiMatrix_apply, momentOp_apply]
  simp only [momentKernel_apply, Matrix.piKronecker_apply]

/-- Ancilla-extended `t`-fold twirling channel `(\Phi_\nu^{(t)} \otimes \mathrm{id}_\kappa)(\rho)`
acting on bipartite matrices `Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ`. -/
noncomputable def twirlChannelAncilla {κ : Type*}
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ) :
    Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ :=
  Matrix.of fun ar bs ↦
    ∑ c : Fin t → ι, ∑ d : Fin t → ι, choiMatrix ν t (ar.1, c) (bs.1, d) * ρ (c, ar.2) (d, bs.2)

lemma twirlChannelAncilla_apply {κ : Type*}
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ) (a b : Fin t → ι) (r s : κ) :
    twirlChannelAncilla ν t ρ (a, r) (b, s) =
      ∑ c : Fin t → ι, ∑ d : Fin t → ι, choiMatrix ν t (a, c) (b, d) * ρ (c, r) (d, s) := by
  rfl

open scoped Matrix.Norms.L2Operator in
lemma measureTensorTwirl_eq_sum_choi (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν]
    (t : ℕ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) (a b : Fin t → ι) :
    Matrix.measureTensorTwirl ν t X a b =
      ∑ c : Fin t → ι, ∑ d : Fin t → ι, choiMatrix ν t (a, c) (b, d) * X c d := by
  rw [Matrix.measureTensorTwirl_def]
  have hint_mat := Matrix.integrable_unitaryGroup_piKronecker_conj_measure ν t X
  let evalAB : Matrix (Fin t → ι) (Fin t → ι) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply b).comp (continuous_apply a) }
  have heval :
      (∫ U : Matrix.unitaryGroup ι ℂ,
          Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) * X *
            (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)))ᴴ ∂ν) a b =
        ∫ U : Matrix.unitaryGroup ι ℂ,
          (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) * X *
            (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)))ᴴ) a b ∂ν :=
    (evalAB.integral_comp_comm hint_mat).symm
  rw [heval]
  have hmul : ∀ U : Matrix.unitaryGroup ι ℂ,
      (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) * X *
          (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)))ᴴ) a b =
        ∑ c : Fin t → ι, ∑ d : Fin t → ι,
          momentKernel (U : Matrix ι ι ℂ) t (a, b) (c, d) * X c d := by
    intro U
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, momentKernel_apply,
      Matrix.piKronecker_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  simp_rw [hmul]
  have hint : ∀ c d : Fin t → ι, Integrable
      (fun U : Matrix.unitaryGroup ι ℂ ↦
        momentKernel (U : Matrix ι ι ℂ) t (a, b) (c, d) * X c d) ν := by
    intro c d
    have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
        momentKernel (U : Matrix ι ι ℂ) t (a, b) (c, d) * X c d) :=
      (((continuous_apply (c, d)).comp (continuous_apply (a, b))).comp
        (continuous_momentKernel_unitary t)).mul continuous_const
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum _ fun c _ ↦
      integrable_finset_sum_aux Finset.univ _ fun d _ ↦ hint c d]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun d _ ↦ hint c d]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_mul_const, choiMatrix_apply, momentOp_apply]

lemma choiMatrix_quadForm (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν] (t : ℕ)
    (x : (Fin t → ι) × (Fin t → ι) → ℂ) :
    star x ⬝ᵥ (choiMatrix ν t *ᵥ x) =
      ∫ U : Matrix.unitaryGroup ι ℂ,
        (((‖∑ p : (Fin t → ι) × (Fin t → ι),
          star (x p) *
            Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2‖ : ℝ) ^ 2 : ℝ) :
          ℂ) ∂ν := by
  have hint : ∀ p q : (Fin t → ι) × (Fin t → ι), Integrable
      (fun U : Matrix.unitaryGroup ι ℂ ↦
        star (x p) * momentKernel (U : Matrix ι ι ℂ) t (p.1, q.1) (p.2, q.2) * x q) ν := by
    intro p q
    have h1 : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
        momentKernel (U : Matrix ι ι ℂ) t (p.1, q.1) (p.2, q.2)) :=
      ((continuous_apply (p.2, q.2)).comp (continuous_apply (p.1, q.1))).comp
        (continuous_momentKernel_unitary t)
    exact ((continuous_const.mul h1).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
      (((‖∑ p : (Fin t → ι) × (Fin t → ι),
        star (x p) *
          Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2‖ : ℝ) ^ 2 : ℝ) : ℂ) =
      ∑ p : (Fin t → ι) × (Fin t → ι), ∑ q : (Fin t → ι) × (Fin t → ι),
        star (x p) * momentKernel (U : Matrix ι ι ℂ) t (p.1, q.1) (p.2, q.2) * x q := by
    intro U
    set z := ∑ p : (Fin t → ι) × (Fin t → ι),
      star (x p) * Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2
    have hns : (((‖z‖ : ℝ) ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [Complex.star_def, Complex.mul_conj']
      push_cast
      rfl
    rw [hns]
    dsimp only [z]
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum, momentKernel_apply,
      Matrix.piKronecker_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum _ fun p _ ↦
      integrable_finset_sum_aux Finset.univ _ fun q _ ↦ hint p q]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ hint p q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, choiMatrix_apply, momentOp_apply]
  ring

lemma choiMatrix_posSemidef (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν] (t : ℕ) :
    open scoped ComplexOrder in (choiMatrix ν t).PosSemidef := by
  open scoped ComplexOrder in
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply]
    rw [choiMatrix_apply_integral, choiMatrix_apply_integral, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  · intro x
    rw [choiMatrix_quadForm]
    let f : Matrix.unitaryGroup ι ℂ → ℝ := fun U ↦
      ‖∑ p : (Fin t → ι) × (Fin t → ι),
        star (x p) *
          Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) p.1 p.2‖ ^ 2
    have hnonneg : 0 ≤ ∫ U, f U ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hcast : (∫ U, (f U : ℂ) ∂ν) = ((∫ U, f U ∂ν : ℝ) : ℂ) := integral_ofReal
    change (0 : ℂ) ≤ ∫ U, (f U : ℂ) ∂ν
    rw [hcast]
    exact_mod_cast hnonneg

lemma twirlChannelAncilla_add {κ : Type*}
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (ρ₁ ρ₂ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ) :
    twirlChannelAncilla ν t (ρ₁ + ρ₂) =
      twirlChannelAncilla ν t ρ₁ + twirlChannelAncilla ν t ρ₂ := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [twirlChannelAncilla_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma twirlChannelAncilla_smul {κ : Type*}
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (c : ℂ)
    (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ) :
    twirlChannelAncilla ν t (c • ρ) = c • twirlChannelAncilla ν t ρ := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [twirlChannelAncilla_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
  ring

/-- Core Choi–Jamiołkowski positivity lemma: applying a linear map with PSD Choi matrix `D`
(extended by the identity on an arbitrary finite ancilla `κ`) to any PSD bipartite matrix `ρ`
yields a PSD matrix. -/
private lemma choiApply_posSemidef {α κ : Type*} [Fintype α] [Finite κ]
    {D : Matrix (α × α) (α × α) ℂ} (hD : open scoped ComplexOrder in D.PosSemidef)
    {ρ : Matrix (α × κ) (α × κ) ℂ} (hρ : open scoped ComplexOrder in ρ.PosSemidef) :
    open scoped ComplexOrder in
    (Matrix.of fun (ar bs : α × κ) ↦
      ∑ c : α, ∑ d : α, D (ar.1, c) (bs.1, d) * ρ (c, ar.2) (d, bs.2)).PosSemidef := by
  open scoped ComplexOrder in
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hD
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hρ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext ⟨a, r⟩ ⟨b, s⟩
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hCh : star ((Cᴴ * C) (b, d) (a, c)) = (Cᴴ * C) (a, c) (b, d) := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (Matrix.isHermitian_conjTranspose_mul_self C).eq (a, c)) (b, d)
    have hBh : star ((Bᴴ * B) (d, s) (c, r)) = (Bᴴ * B) (c, r) (d, s) := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (Matrix.isHermitian_conjTranspose_mul_self B).eq (c, r)) (d, s)
    rw [hCh, hBh, mul_comm]
  · intro v
    have hterm : ∀ (p : α × α) (q : α × κ),
        (((‖∑ x : α × κ, ∑ c : α, C p (x.1, c) * B q (c, x.2) * v x‖ : ℝ) ^ 2 : ℝ) : ℂ) =
        ∑ x : α × κ, ∑ y : α × κ, ∑ c : α, ∑ d : α,
          star (v x) * (star (C p (x.1, c)) * C p (y.1, d)) *
            (star (B q (c, x.2)) * B q (d, y.2)) * v y := by
      intro p q
      set z := ∑ x : α × κ, ∑ c : α, C p (x.1, c) * B q (c, x.2) * v x
      have hns : (((‖z‖ : ℝ) ^ 2 : ℝ) : ℂ) = star z * z := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      rw [hns]
      dsimp only [z]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [star_mul']
      ring
    have hsum :
        star v ⬝ᵥ ((Matrix.of fun (ar bs : α × κ) ↦
            ∑ c : α, ∑ d : α, (Cᴴ * C) (ar.1, c) (bs.1, d) * (Bᴴ * B) (c, ar.2) (d, bs.2)) *ᵥ v) =
          ∑ p : α × α, ∑ q : α × κ,
            (((‖∑ x : α × κ, ∑ c : α, C p (x.1, c) * B q (c, x.2) * v x‖ : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp_rw [hterm]
      symm
      calc
        ∑ p : α × α, ∑ q : α × κ, ∑ x : α × κ, ∑ y : α × κ, ∑ c : α, ∑ d : α,
            star (v x) * (star (C p (x.1, c)) * C p (y.1, d)) *
              (star (B q (c, x.2)) * B q (d, y.2)) * v y
          = ∑ x : α × κ, ∑ y : α × κ, ∑ c : α, ∑ d : α, ∑ p : α × α, ∑ q : α × κ,
              star (v x) * (star (C p (x.1, c)) * C p (y.1, d)) *
                (star (B q (c, x.2)) * B q (d, y.2)) * v y := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = star v ⬝ᵥ ((Matrix.of fun (ar bs : α × κ) ↦
              ∑ c : α, ∑ d : α, (Cᴴ * C) (ar.1, c) (bs.1, d) *
                (Bᴴ * B) (c, ar.2) (d, bs.2)) *ᵥ v) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
              Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum]
    have hnn : ∀ (p : α × α) (q : α × κ),
        (0 : ℂ) ≤ (((‖∑ x : α × κ, ∑ c : α,
          C p (x.1, c) * B q (c, x.2) * v x‖ : ℝ) ^ 2 : ℝ) : ℂ) := fun p q ↦ by
      have h0 : (0 : ℝ) ≤ ‖∑ x : α × κ, ∑ c : α, C p (x.1, c) * B q (c, x.2) * v x‖ ^ 2 :=
        sq_nonneg _
      exact_mod_cast h0
    exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hnn p q

/-- **Choi–Jamiołkowski CP-order equivalence**: `c • J(\Phi_\mu^{(t)}) \le J(\Phi_\nu^{(t)})`
holds in the matrix Loewner order if and only if for every finite ancilla system `\kappa` and
every PSD bipartite state `\rho`,
`c • (\Phi_\mu^{(t)} \otimes \mathrm{id}_\kappa)(\rho) \le`
`(\Phi_\nu^{(t)} \otimes \mathrm{id}_\kappa)(\rho)`. -/
theorem choiMatrix_smul_le_iff_cp (μ ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (c : ℝ) :
    open scoped MatrixOrder in
    ((c : ℂ) • choiMatrix μ t ≤ choiMatrix ν t) ↔
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ),
        (open scoped ComplexOrder in ρ.PosSemidef) →
        (c : ℂ) • twirlChannelAncilla μ t ρ ≤ twirlChannelAncilla ν t ρ := by
  open scoped MatrixOrder ComplexOrder in
  constructor
  · intro hle κ _ _ ρ hρ
    rw [Matrix.le_iff] at hle ⊢
    have hdiff : twirlChannelAncilla ν t ρ - (c : ℂ) • twirlChannelAncilla μ t ρ =
        Matrix.of fun (ar bs : (Fin t → ι) × κ) ↦
          ∑ x : Fin t → ι, ∑ y : Fin t → ι,
            (choiMatrix ν t - (c : ℂ) • choiMatrix μ t) (ar.1, x) (bs.1, y) *
              ρ (x, ar.2) (y, bs.2) := by
      ext ⟨a, r⟩ ⟨b, s⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, twirlChannelAncilla_apply,
        Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hdiff]
    exact choiApply_posSemidef hle hρ
  · intro hcp
    let e : (Fin t → ι) ≃ Fin (Fintype.card (Fin t → ι)) := Fintype.equivFin (Fin t → ι)
    let v : (Fin t → ι) × Fin (Fintype.card (Fin t → ι)) → ℂ :=
      fun p ↦ if e p.1 = p.2 then 1 else 0
    let ρ : Matrix ((Fin t → ι) × Fin (Fintype.card (Fin t → ι)))
        ((Fin t → ι) × Fin (Fintype.card (Fin t → ι))) ℂ :=
      Matrix.of fun p q ↦ v p * star (v q)
    have hρ : ρ.PosSemidef := by
      have hvec : ρ = Matrix.vecMulVec v (star v) := rfl
      rw [hvec]
      exact Matrix.posSemidef_vecMulVec_self_star v
    have hspec := hcp (Fin (Fintype.card (Fin t → ι))) ρ hρ
    have htwirl : ∀ (η : Measure (Matrix.unitaryGroup ι ℂ)),
        Matrix.reindex (Equiv.prodCongr (Equiv.refl _) e.symm)
          (Equiv.prodCongr (Equiv.refl _) e.symm) (twirlChannelAncilla η t ρ) =
          choiMatrix η t := by
      intro η
      ext ⟨a, c'⟩ ⟨b, d'⟩
      change twirlChannelAncilla η t ρ (a, e c') (b, e d') = choiMatrix η t (a, c') (b, d')
      rw [twirlChannelAncilla_apply]
      rw [Finset.sum_eq_single c']
      · rw [Finset.sum_eq_single d']
        · simp [ρ, v]
        · intro y _ hy
          have : e y ≠ e d' := fun h ↦ hy (e.injective h)
          simp [ρ, v, this]
        · intro h; exact absurd (Finset.mem_univ d') h
      · intro x _ hx
        have : e x ≠ e c' := fun h ↦ hx (e.injective h)
        simp [ρ, v, this]
      · intro h; exact absurd (Finset.mem_univ c') h
    have hre := reindex_le_reindex (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm) hspec
    have hsmul : Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm)
        (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm) ((c : ℂ) • twirlChannelAncilla μ t ρ) =
        (c : ℂ) • Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm)
          (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm) (twirlChannelAncilla μ t ρ) := by
      ext p q; simp [Matrix.reindex_apply]
    rw [hsmul, htwirl μ, htwirl ν] at hre
    exact hre

/-- Relative-error `\varepsilon`-approximate unitary `t`-design (`main.tex` L288–289):
`\varepsilon \ge 0` and `(1 - \varepsilon) J(\Phi_{\mathrm{Haar}}^{(t)}) \le J(\Phi_\nu^{(t)})`
and `J(\Phi_\nu^{(t)}) \le (1 + \varepsilon) J(\Phi_{\mathrm{Haar}}^{(t)})`. -/
def IsRelativeApproxUnitaryDesign (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (ε : ℝ) :
    Prop :=
  open scoped MatrixOrder in
  0 ≤ ε ∧
    ((1 - ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t ≤ choiMatrix ν t ∧
    choiMatrix ν t ≤ ((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t

lemma isRelativeApproxUnitaryDesign_iff (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (ε : ℝ) :
    IsRelativeApproxUnitaryDesign ν t ε ↔
      0 ≤ ε ∧
        open scoped MatrixOrder in
        ((1 - ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t ≤ choiMatrix ν t ∧
        choiMatrix ν t ≤ ((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t := by
  rfl

lemma isRelativeApproxUnitaryDesign_iff_cp (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (ε : ℝ) :
    IsRelativeApproxUnitaryDesign ν t ε ↔
      0 ≤ ε ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ),
        (open scoped ComplexOrder in ρ.PosSemidef) →
        open scoped MatrixOrder in
        ((1 - ε : ℝ) : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ ≤
            twirlChannelAncilla ν t ρ ∧
          twirlChannelAncilla ν t ρ ≤
            ((1 + ε : ℝ) : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ := by
  open scoped MatrixOrder ComplexOrder in
  constructor
  · rintro ⟨hε, hlo, hhi⟩
    refine ⟨hε, fun κ _ _ ρ hρ ↦ ⟨?_, ?_⟩⟩
    · exact (choiMatrix_smul_le_iff_cp (haarProbUnitary ι) ν t (1 - ε)).mp hlo κ ρ hρ
    · have hhi' : ((-(1 + ε) : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t ≤
          (-1 : ℂ) • choiMatrix ν t := by
        rw [Matrix.le_iff] at hhi ⊢
        have : (-1 : ℂ) • choiMatrix ν t - ((-(1 + ε) : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t =
            ((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t - choiMatrix ν t := by
          ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        rwa [this]
      rw [Matrix.le_iff] at hhi ⊢
      have hdiff : ((1 + ε : ℝ) : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ -
          twirlChannelAncilla ν t ρ =
          Matrix.of fun (ar bs : (Fin t → ι) × κ) ↦
            ∑ x : Fin t → ι, ∑ y : Fin t → ι,
              (((1 + ε : ℝ) : ℂ) • choiMatrix (haarProbUnitary ι) t - choiMatrix ν t)
                (ar.1, x) (bs.1, y) * ρ (x, ar.2) (y, bs.2) := by
        ext ⟨a, r⟩ ⟨b, s⟩
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, twirlChannelAncilla_apply,
          Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      rw [hdiff]
      exact choiApply_posSemidef hhi hρ
  · rintro ⟨hε, hcp⟩
    refine ⟨hε, ?_, ?_⟩
    · exact (choiMatrix_smul_le_iff_cp (haarProbUnitary ι) ν t (1 - ε)).mpr
        fun κ _ _ ρ hρ ↦ (hcp κ ρ hρ).1
    · have hhi : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
          (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ),
          ρ.PosSemidef →
          twirlChannelAncilla ν t ρ ≤
            ((1 + ε : ℝ) : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ :=
        fun κ _ _ ρ hρ ↦ (hcp κ ρ hρ).2
      let e : (Fin t → ι) ≃ Fin (Fintype.card (Fin t → ι)) := Fintype.equivFin (Fin t → ι)
      let v : (Fin t → ι) × Fin (Fintype.card (Fin t → ι)) → ℂ :=
        fun p ↦ if e p.1 = p.2 then 1 else 0
      let ρ : Matrix ((Fin t → ι) × Fin (Fintype.card (Fin t → ι)))
          ((Fin t → ι) × Fin (Fintype.card (Fin t → ι))) ℂ :=
        Matrix.of fun p q ↦ v p * star (v q)
      have hρ : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
      have hspec := hhi (Fin (Fintype.card (Fin t → ι))) ρ hρ
      have htwirl : ∀ (η : Measure (Matrix.unitaryGroup ι ℂ)),
          Matrix.reindex (Equiv.prodCongr (Equiv.refl _) e.symm)
            (Equiv.prodCongr (Equiv.refl _) e.symm) (twirlChannelAncilla η t ρ) =
            choiMatrix η t := by
        intro η
        ext ⟨a, c'⟩ ⟨b, d'⟩
        change twirlChannelAncilla η t ρ (a, e c') (b, e d') = choiMatrix η t (a, c') (b, d')
        rw [twirlChannelAncilla_apply]
        rw [Finset.sum_eq_single c']
        · rw [Finset.sum_eq_single d']
          · simp [ρ, v]
          · intro y _ hy
            have : e y ≠ e d' := fun h ↦ hy (e.injective h)
            simp [ρ, v, this]
          · intro h; exact absurd (Finset.mem_univ d') h
        · intro x _ hx
          have : e x ≠ e c' := fun h ↦ hx (e.injective h)
          simp [ρ, v, this]
        · intro h; exact absurd (Finset.mem_univ c') h
      have hre := reindex_le_reindex (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm) hspec
      have hsmul : Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm)
          (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm)
          (((1 + ε : ℝ) : ℂ) • twirlChannelAncilla (haarProbUnitary ι) t ρ) =
          ((1 + ε : ℝ) : ℂ) • Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm)
            (Equiv.prodCongr (Equiv.refl (Fin t → ι)) e.symm)
            (twirlChannelAncilla (haarProbUnitary ι) t ρ) := by
        ext p q; simp [Matrix.reindex_apply]
      rw [hsmul, htwirl ν, htwirl (haarProbUnitary ι)] at hre
      exact hre

lemma twirlChannelAncilla_mconv {κ : Type*}
    (ν₂ ν₁ : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₁] (t : ℕ)
    (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ) :
    twirlChannelAncilla (ν₂ ∗ₘ ν₁) t ρ =
      twirlChannelAncilla ν₂ t (twirlChannelAncilla ν₁ t ρ) := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [twirlChannelAncilla_apply, choiMatrix_apply, momentOp_mconv, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  trans (∑ c : Fin t → ι, ∑ d : Fin t → ι, ∑ x : Fin t → ι, ∑ y : Fin t → ι,
      momentOp ν₂ t (a, b) (x, y) * (momentOp ν₁ t (x, y) (c, d) * ρ (c, r) (d, s)))
  · refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  · rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext d
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext c
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]

lemma twirlChannelAncilla_mono_of_choi_le {κ : Type*} [Finite κ]
    {μ ν : Measure (Matrix.unitaryGroup ι ℂ)} {t : ℕ} {c : ℝ}
    (hle : open scoped MatrixOrder in (c : ℂ) • choiMatrix μ t ≤ choiMatrix ν t)
    {ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ}
    (hρ : open scoped ComplexOrder in ρ.PosSemidef) :
    open scoped MatrixOrder in
    (c : ℂ) • twirlChannelAncilla μ t ρ ≤ twirlChannelAncilla ν t ρ := by
  open scoped MatrixOrder ComplexOrder in
  rw [Matrix.le_iff] at hle ⊢
  have hdiff : twirlChannelAncilla ν t ρ - (c : ℂ) • twirlChannelAncilla μ t ρ =
      Matrix.of fun (ar bs : (Fin t → ι) × κ) ↦
        ∑ x : Fin t → ι, ∑ y : Fin t → ι,
          (choiMatrix ν t - (c : ℂ) • choiMatrix μ t) (ar.1, x) (bs.1, y) *
            ρ (x, ar.2) (y, bs.2) := by
    ext ⟨a, r⟩ ⟨b, s⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, twirlChannelAncilla_apply,
      Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hdiff]
  exact choiApply_posSemidef hle hρ

lemma twirlChannelAncilla_posSemidef {κ : Type*} [Finite κ]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν] (t : ℕ)
    {ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ}
    (hρ : open scoped ComplexOrder in ρ.PosSemidef) :
    open scoped ComplexOrder in (twirlChannelAncilla ν t ρ).PosSemidef := by
  exact choiApply_posSemidef (choiMatrix_posSemidef ν t) hρ

lemma twirlChannelAncilla_le_twirlChannelAncilla {κ : Type*} [Finite κ]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν] (t : ℕ)
    {ρ₁ ρ₂ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ}
    (hle : open scoped MatrixOrder in ρ₁ ≤ ρ₂) :
    open scoped MatrixOrder in
    twirlChannelAncilla ν t ρ₁ ≤ twirlChannelAncilla ν t ρ₂ := by
  open scoped MatrixOrder ComplexOrder in
  rw [Matrix.le_iff] at hle ⊢
  have hsub : twirlChannelAncilla ν t ρ₂ - twirlChannelAncilla ν t ρ₁ =
      twirlChannelAncilla ν t (ρ₂ - ρ₁) := by
    ext ⟨a, r⟩ ⟨b, s⟩
    simp only [Matrix.sub_apply, twirlChannelAncilla_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  exact twirlChannelAncilla_posSemidef ν t hle

/-- CP-order monotonicity under convolution of unitary ensembles: if
`c₁ J(\Phi_{\mu_1}) \le J(\Phi_{\nu_1})` and `c₂ J(\Phi_{\mu_2}) \le J(\Phi_{\nu_2})` with
`0 \le c₁`, then `(c₁ c₂) J(\Phi_{\mu_2 * \mu_1}) \le J(\Phi_{\nu_2 * \nu_1})`. -/
theorem choiMatrix_mconv_le_of_le
    {μ₁ ν₁ μ₂ ν₂ : Measure (Matrix.unitaryGroup ι ℂ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (t : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (h₁ : open scoped MatrixOrder in (c₁ : ℂ) • choiMatrix μ₁ t ≤ choiMatrix ν₁ t)
    (h₂ : open scoped MatrixOrder in (c₂ : ℂ) • choiMatrix μ₂ t ≤ choiMatrix ν₂ t) :
    open scoped MatrixOrder in
    ((c₁ * c₂ : ℝ) : ℂ) • choiMatrix (μ₂ ∗ₘ μ₁) t ≤ choiMatrix (ν₂ ∗ₘ ν₁) t := by
  open scoped MatrixOrder ComplexOrder in
  rw [choiMatrix_smul_le_iff_cp]
  intro κ _ _ ρ hρ
  rw [twirlChannelAncilla_mconv, twirlChannelAncilla_mconv]
  have hstep1 : (c₁ : ℂ) • twirlChannelAncilla μ₁ t ρ ≤ twirlChannelAncilla ν₁ t ρ :=
    twirlChannelAncilla_mono_of_choi_le h₁ hρ
  have hstep2 : twirlChannelAncilla ν₂ t ((c₁ : ℂ) • twirlChannelAncilla μ₁ t ρ) ≤
      twirlChannelAncilla ν₂ t (twirlChannelAncilla ν₁ t ρ) :=
    twirlChannelAncilla_le_twirlChannelAncilla ν₂ t hstep1
  rw [twirlChannelAncilla_smul] at hstep2
  have hstep3 : (c₂ : ℂ) • twirlChannelAncilla μ₂ t (twirlChannelAncilla μ₁ t ρ) ≤
      twirlChannelAncilla ν₂ t (twirlChannelAncilla μ₁ t ρ) :=
    twirlChannelAncilla_mono_of_choi_le h₂ (twirlChannelAncilla_posSemidef μ₁ t hρ)
  have hstep3' : ((c₁ * c₂ : ℝ) : ℂ) • twirlChannelAncilla μ₂ t (twirlChannelAncilla μ₁ t ρ) ≤
      (c₁ : ℂ) • twirlChannelAncilla ν₂ t (twirlChannelAncilla μ₁ t ρ) := by
    rw [Matrix.le_iff] at hstep3 ⊢
    have : (c₁ : ℂ) • twirlChannelAncilla ν₂ t (twirlChannelAncilla μ₁ t ρ) -
        ((c₁ * c₂ : ℝ) : ℂ) • twirlChannelAncilla μ₂ t (twirlChannelAncilla μ₁ t ρ) =
        (c₁ : ℂ) • (twirlChannelAncilla ν₂ t (twirlChannelAncilla μ₁ t ρ) -
          (c₂ : ℂ) • twirlChannelAncilla μ₂ t (twirlChannelAncilla μ₁ t ρ)) := by
      rw [smul_sub, smul_smul]; push_cast; rfl
    rw [this]
    exact hstep3.smul (by exact_mod_cast hc₁)
  exact le_trans hstep3' hstep2

/-- Upper-bound CP-order monotonicity under convolution: if `J(\Phi_{\nu_1}) \le d₁ J(\Phi_{\mu_1})`
and `J(\Phi_{\nu_2}) \le d₂ J(\Phi_{\mu_2})` with `0 < d₁, d₂`, then
`J(\Phi_{\nu_2 * \nu_1}) \le (d₁ d₂) J(\Phi_{\mu_2 * \mu_1})`. -/
theorem choiMatrix_mconv_le_smul_of_le
    {μ₁ ν₁ μ₂ ν₂ : Measure (Matrix.unitaryGroup ι ℂ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (t : ℕ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h₁ : open scoped MatrixOrder in choiMatrix ν₁ t ≤ (d₁ : ℂ) • choiMatrix μ₁ t)
    (h₂ : open scoped MatrixOrder in choiMatrix ν₂ t ≤ (d₂ : ℂ) • choiMatrix μ₂ t) :
    open scoped MatrixOrder in
    choiMatrix (ν₂ ∗ₘ ν₁) t ≤ ((d₁ * d₂ : ℝ) : ℂ) • choiMatrix (μ₂ ∗ₘ μ₁) t := by
  open scoped MatrixOrder ComplexOrder in
  have h₁' : ((d₁⁻¹ : ℝ) : ℂ) • choiMatrix ν₁ t ≤ choiMatrix μ₁ t := by
    rw [Matrix.le_iff] at h₁ ⊢
    have hsm := h₁.smul (by exact_mod_cast (inv_nonneg.mpr hd₁.le) : (0 : ℂ) ≤ (d₁⁻¹ : ℝ))
    have heq : ((d₁⁻¹ : ℝ) : ℂ) • ((d₁ : ℂ) • choiMatrix μ₁ t - choiMatrix ν₁ t) =
        choiMatrix μ₁ t - ((d₁⁻¹ : ℝ) : ℂ) • choiMatrix ν₁ t := by
      rw [smul_sub, smul_smul]
      have : ((d₁⁻¹ : ℝ) : ℂ) * (d₁ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hd₁.ne'
      rw [this, one_smul]
    rwa [heq] at hsm
  have h₂' : ((d₂⁻¹ : ℝ) : ℂ) • choiMatrix ν₂ t ≤ choiMatrix μ₂ t := by
    rw [Matrix.le_iff] at h₂ ⊢
    have hsm := h₂.smul (by exact_mod_cast (inv_nonneg.mpr hd₂.le) : (0 : ℂ) ≤ (d₂⁻¹ : ℝ))
    have heq : ((d₂⁻¹ : ℝ) : ℂ) • ((d₂ : ℂ) • choiMatrix μ₂ t - choiMatrix ν₂ t) =
        choiMatrix μ₂ t - ((d₂⁻¹ : ℝ) : ℂ) • choiMatrix ν₂ t := by
      rw [smul_sub, smul_smul]
      have : ((d₂⁻¹ : ℝ) : ℂ) * (d₂ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hd₂.ne'
      rw [this, one_smul]
    rwa [heq] at hsm
  have hcomb := choiMatrix_mconv_le_of_le t (inv_nonneg.mpr hd₁.le) h₁' h₂'
  rw [Matrix.le_iff] at hcomb ⊢
  have hsm := hcomb.smul (by exact_mod_cast (mul_nonneg hd₁.le hd₂.le) : (0 : ℂ) ≤ (d₁ * d₂ : ℝ))
  have heq : ((d₁ * d₂ : ℝ) : ℂ) •
      (choiMatrix (μ₂ ∗ₘ μ₁) t - ((d₁⁻¹ * d₂⁻¹ : ℝ) : ℂ) • choiMatrix (ν₂ ∗ₘ ν₁) t) =
      ((d₁ * d₂ : ℝ) : ℂ) • choiMatrix (μ₂ ∗ₘ μ₁) t - choiMatrix (ν₂ ∗ₘ ν₁) t := by
    rw [smul_sub, smul_smul]
    have hmul : (d₁ * d₂) * (d₁⁻¹ * d₂⁻¹) = 1 := by field_simp [hd₁.ne', hd₂.ne']
    have hmulC : ((d₁ * d₂ : ℝ) : ℂ) * ((d₁⁻¹ * d₂⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast hmul
    rw [hmulC, one_smul]
  rwa [heq] at hsm

end TwirlingAndChoi

section SubsystemChoiMonotonicity

/-- Basis equivalence splitting `((Fin t → S → Fin d) × (Fin t → S → Fin d))` into the local Choi
index on `κ` and the complementary Choi index on `compSites e`. -/
noncomputable def splitChoiEquiv {S κ : Type*} [DecidableEq S] [Fintype κ]
    (e : κ ↪ S) (d t : ℕ) :
    ((Fin t → S → Fin d) × (Fin t → S → Fin d)) ≃
      (((Fin t → κ → Fin d) × (Fin t → κ → Fin d)) ×
        ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d))) :=
  splitMomentEquiv e d t

/-- The Choi matrix of an embedded local ensemble `embedMeasure e ν` factors under `splitChoiEquiv`
as `choiMatrix ν t ⊗ₖ E_comp`, where `E_comp` is the rank-1 PSD Choi matrix of the identity channel
on the complementary subsystem `compSites e`. -/
lemma choiMatrix_embedMeasure_reindex {S κ : Type*} [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    (ν : Measure (Matrix.unitaryGroup (κ → Fin d) ℂ)) (t : ℕ) :
    Matrix.reindex (splitChoiEquiv e d t) (splitChoiEquiv e d t)
        (choiMatrix (embedMeasure e ν) t) =
      choiMatrix ν t ⊗ₖ
        Matrix.of (fun (p q : (Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d)) ↦
          (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p.1 p.2 *
            star ((1 : Matrix (Fin t → compSites e → Fin d)
              (Fin t → compSites e → Fin d) ℂ) q.1 q.2)) := by
  ext ⟨⟨a1, c1⟩, ⟨a2, c2⟩⟩ ⟨⟨b1, d1⟩, ⟨b2, d2⟩⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, choiMatrix_apply,
    Matrix.kronecker_apply, Matrix.of_apply, splitChoiEquiv]
  have hmom := congrFun (congrFun (momentOp_embedMeasure_reindex e ν t)
    ((a1, b1), (a2, b2))) ((c1, d1), (c2, d2))
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply] at hmom
  have hsymm1 : ((splitMomentEquiv e d t).symm ((a1, c1), (a2, c2))).1 =
      ((splitMomentEquiv e d t).symm ((a1, b1), (a2, b2))).1 := by
    funext j
    apply (splitSiteEquiv e d).injective
    refine Prod.ext (funext fun k ↦ ?_) (funext fun y ↦ ?_)
    · rw [splitSiteEquiv_apply_fst, splitSiteEquiv_apply_fst,
        ← splitMomentEquiv_apply_fst_fst e d t, ← splitMomentEquiv_apply_fst_fst e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [splitSiteEquiv_apply_snd, splitSiteEquiv_apply_snd,
        ← splitMomentEquiv_apply_snd_fst e d t, ← splitMomentEquiv_apply_snd_fst e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsymm2 : ((splitMomentEquiv e d t).symm ((b1, d1), (b2, d2))).1 =
      ((splitMomentEquiv e d t).symm ((a1, b1), (a2, b2))).2 := by
    funext j
    apply (splitSiteEquiv e d).injective
    refine Prod.ext (funext fun k ↦ ?_) (funext fun y ↦ ?_)
    · rw [splitSiteEquiv_apply_fst, splitSiteEquiv_apply_fst,
        ← splitMomentEquiv_apply_fst_fst e d t, ← splitMomentEquiv_apply_fst_snd e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [splitSiteEquiv_apply_snd, splitSiteEquiv_apply_snd,
        ← splitMomentEquiv_apply_snd_fst e d t, ← splitMomentEquiv_apply_snd_snd e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsymm3 : ((splitMomentEquiv e d t).symm ((a1, c1), (a2, c2))).2 =
      ((splitMomentEquiv e d t).symm ((c1, d1), (c2, d2))).1 := by
    funext j
    apply (splitSiteEquiv e d).injective
    refine Prod.ext (funext fun k ↦ ?_) (funext fun y ↦ ?_)
    · rw [splitSiteEquiv_apply_fst, splitSiteEquiv_apply_fst,
        ← splitMomentEquiv_apply_fst_snd e d t, ← splitMomentEquiv_apply_fst_fst e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [splitSiteEquiv_apply_snd, splitSiteEquiv_apply_snd,
        ← splitMomentEquiv_apply_snd_snd e d t, ← splitMomentEquiv_apply_snd_fst e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsymm4 : ((splitMomentEquiv e d t).symm ((b1, d1), (b2, d2))).2 =
      ((splitMomentEquiv e d t).symm ((c1, d1), (c2, d2))).2 := by
    funext j
    apply (splitSiteEquiv e d).injective
    refine Prod.ext (funext fun k ↦ ?_) (funext fun y ↦ ?_)
    · rw [splitSiteEquiv_apply_fst, splitSiteEquiv_apply_fst,
        ← splitMomentEquiv_apply_fst_snd e d t, ← splitMomentEquiv_apply_fst_snd e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [splitSiteEquiv_apply_snd, splitSiteEquiv_apply_snd,
        ← splitMomentEquiv_apply_snd_snd e d t, ← splitMomentEquiv_apply_snd_snd e d t,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hsymm1, hsymm2, hsymm3, hsymm4, hmom]
  congr 1
  by_cases h1 : a2 = c2
  · subst h1
    by_cases h2 : b2 = d2
    · subst h2; simp
    · have hne : (a2, b2) ≠ (a2, d2) := fun h ↦ h2 (congrArg Prod.snd h)
      simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne h2]
  · have hne : (a2, b2) ≠ (c2, d2) := fun h ↦ h1 (congrArg Prod.fst h)
    simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne h1]

/-- CP-order monotonicity under subsystem embedding: if `c J(\Phi_\mu) \le J(\Phi_\nu)` on the
local subsystem `κ`, then `c J(\Phi_{\mathrm{embed}(\mu)}) \le J(\Phi_{\mathrm{embed}(\nu)})` on
the global system `S`. -/
theorem choiMatrix_embedMeasure_le_of_le {S κ : Type*} [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    {μ ν : Measure (Matrix.unitaryGroup (κ → Fin d) ℂ)} (t : ℕ) {c : ℝ}
    (hle : open scoped MatrixOrder in (c : ℂ) • choiMatrix μ t ≤ choiMatrix ν t) :
    open scoped MatrixOrder in
    (c : ℂ) • choiMatrix (embedMeasure e μ) t ≤ choiMatrix (embedMeasure e ν) t := by
  open scoped MatrixOrder ComplexOrder in
  refine le_of_reindex_le (splitChoiEquiv e d t) ?_
  have hsmul : Matrix.reindex (splitChoiEquiv e d t) (splitChoiEquiv e d t)
      ((c : ℂ) • choiMatrix (embedMeasure e μ) t) =
      (c : ℂ) • Matrix.reindex (splitChoiEquiv e d t) (splitChoiEquiv e d t)
        (choiMatrix (embedMeasure e μ) t) := by
    ext p q; simp [Matrix.reindex_apply]
  rw [hsmul, choiMatrix_embedMeasure_reindex, choiMatrix_embedMeasure_reindex, Matrix.le_iff]
  set E : Matrix ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d))
      ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d)) ℂ :=
    Matrix.of fun p q ↦
      (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p.1 p.2 *
        star ((1 : Matrix (Fin t → compSites e → Fin d)
          (Fin t → compSites e → Fin d) ℂ) q.1 q.2)
  have hE : E.PosSemidef := by
    let v : (Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d) → ℂ :=
      fun p ↦ (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p.1 p.2
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hdiff : choiMatrix ν t ⊗ₖ E - (c : ℂ) • (choiMatrix μ t ⊗ₖ E) =
      (choiMatrix ν t - (c : ℂ) • choiMatrix μ t) ⊗ₖ E := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring
  rw [hdiff]
  rw [Matrix.le_iff] at hle
  exact hle.kronecker hE

/-- Upper-bound CP-order monotonicity under subsystem embedding: if
`J(\Phi_\nu) \le d_{\mathrm{err}} J(\Phi_\mu)` on `κ`, then
`J(\Phi_{\mathrm{embed}(\nu)}) \le d_{\mathrm{err}} J(\Phi_{\mathrm{embed}(\mu)})` on `S`. -/
theorem choiMatrix_embedMeasure_le_smul_of_le {S κ : Type*} [Fintype S] [DecidableEq S]
    [Fintype κ] [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    {μ ν : Measure (Matrix.unitaryGroup (κ → Fin d) ℂ)} (t : ℕ) {c : ℝ}
    (hle : open scoped MatrixOrder in choiMatrix ν t ≤ (c : ℂ) • choiMatrix μ t) :
    open scoped MatrixOrder in
    choiMatrix (embedMeasure e ν) t ≤ (c : ℂ) • choiMatrix (embedMeasure e μ) t := by
  open scoped MatrixOrder ComplexOrder in
  refine le_of_reindex_le (splitChoiEquiv e d t) ?_
  have hsmul : Matrix.reindex (splitChoiEquiv e d t) (splitChoiEquiv e d t)
      ((c : ℂ) • choiMatrix (embedMeasure e μ) t) =
      (c : ℂ) • Matrix.reindex (splitChoiEquiv e d t) (splitChoiEquiv e d t)
        (choiMatrix (embedMeasure e μ) t) := by
    ext p q; simp [Matrix.reindex_apply]
  rw [hsmul, choiMatrix_embedMeasure_reindex, choiMatrix_embedMeasure_reindex, Matrix.le_iff]
  set E : Matrix ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d))
      ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d)) ℂ :=
    Matrix.of fun p q ↦
      (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p.1 p.2 *
        star ((1 : Matrix (Fin t → compSites e → Fin d)
          (Fin t → compSites e → Fin d) ℂ) q.1 q.2)
  have hE : E.PosSemidef := by
    let v : (Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d) → ℂ :=
      fun p ↦ (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p.1 p.2
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hdiff : (c : ℂ) • (choiMatrix μ t ⊗ₖ E) - choiMatrix ν t ⊗ₖ E =
      ((c : ℂ) • choiMatrix μ t - choiMatrix ν t) ⊗ₖ E := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring
  rw [hdiff]
  rw [Matrix.le_iff] at hle
  exact hle.kronecker hE

end SubsystemChoiMonotonicity

section AdditiveDesign

private lemma opNormMat_sq_le_frobenius_rel {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    opNormMat A ^ 2 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  have hle : opNormMat A ≤ Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) := by
    rw [opNormMat_eq_norm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤
        (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      calc
        ∑ i : n, ‖∑ j : n, A i j * x.ofLp j‖ ^ 2
          ≤ ∑ i : n, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htri : ‖∑ j : n, A i j * x.ofLp j‖ ≤ ∑ j : n, ‖A i j‖ * ‖x.ofLp j‖ :=
              le_trans (norm_sum_le _ _) (by simp_rw [norm_mul]; rfl)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
              (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)
            have hsq1 : ‖∑ j : n, A i j * x.ofLp j‖ ^ 2 ≤
                (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            exact le_trans hsq1 hcs
        _ = (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
            rw [← Finset.sum_mul]
    have hsqrt_sq : (Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖) ^ 2 =
        (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A x),
      mul_nonneg (Real.sqrt_nonneg (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2)) (norm_nonneg x)]
  have hnn : 0 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have := pow_le_pow_left₀ (opNormMat_nonneg A) hle 2
  rwa [Real.sq_sqrt hnn] at this

private lemma frobenius_le_card_mul_opNormMat_sq_rel {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 ≤ (Fintype.card n : ℝ) * opNormMat A ^ 2 := by
  have hcol : ∀ j : n, ∑ i : n, ‖A i j‖ ^ 2 ≤ opNormMat A ^ 2 := by
    intro j
    let ej : EuclideanSpace ℂ n := EuclideanSpace.single j 1
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) A ej =
        WithLp.toLp 2 (fun i ↦ A i j) := by
      ext i
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ej, EuclideanSpace.single,
        PiLp.single_apply]
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ ≤ opNormMat A * ‖ej‖ := by
      rw [opNormMat_eq_norm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ ej
    rw [hej, mul_one, hmul] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [EuclideanSpace.norm_sq_eq] at hsq
  calc
    ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2
      = ∑ j : n, ∑ i : n, ‖A i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : n, opNormMat A ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (Fintype.card n : ℝ) * opNormMat A ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- The Hilbert–Schmidt (Frobenius) norm `\|A\|_2 = (\sum_{i,j} |A_{i,j}|^2)^{1/2}` of a complex
square matrix. -/
noncomputable def hsNormMat {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2)

lemma hsNormMat_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) : 0 ≤ hsNormMat A :=
  Real.sqrt_nonneg _

lemma hsNormMat_sq_eq_sum {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    hsNormMat A ^ 2 = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma norm_trace_conjTranspose_mul_le {n : Type*} [Fintype n] (B A : Matrix n n ℂ) :
    ‖(Bᴴ * A).trace‖ ≤ hsNormMat B * hsNormMat A := by
  have htr : (Bᴴ * A).trace = ∑ i : n, ∑ j : n, star (B j i) * A j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htr]
  have htri : ‖∑ i : n, ∑ j : n, star (B j i) * A j i‖ ≤
      ∑ i : n, ∑ j : n, ‖B j i‖ * ‖A j i‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_star]
  have htri' : ∑ i : n, ∑ j : n, ‖B j i‖ * ‖A j i‖ =
      ∑ p : n × n, ‖B p.2 p.1‖ * ‖A p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
    (fun p ↦ ‖B p.2 p.1‖) (fun p ↦ ‖A p.2 p.1‖)
  have hsumB : (∑ p : n × n, ‖B p.2 p.1‖ ^ 2) = hsNormMat B ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, hsNormMat_sq_eq_sum]
  have hsumA : (∑ p : n × n, ‖A p.2 p.1‖ ^ 2) = hsNormMat A ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, hsNormMat_sq_eq_sum]
  rw [hsumB, hsumA] at hcs
  have hsq : ‖∑ i : n, ∑ j : n, star (B j i) * A j i‖ ^ 2 ≤ (hsNormMat B * hsNormMat A) ^ 2 := by
    have h1 := le_trans htri (le_of_eq htri')
    have h2 : (∑ p : n × n, ‖B p.2 p.1‖ * ‖A p.2 p.1‖) ^ 2 ≤ (hsNormMat B * hsNormMat A) ^ 2 := by
      simpa [mul_pow] using hcs
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  nlinarith [norm_nonneg (∑ i : n, ∑ j : n, star (B j i) * A j i),
    mul_nonneg (hsNormMat_nonneg B) (hsNormMat_nonneg A)]

private lemma sum_sq_le_sq_sum_of_nonneg {n : Type*} {f : n → ℝ} (s : Finset n)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [ih hfs, mul_nonneg hfa hsum_nn]

private lemma hsNormMat_and_traceNorm_spectral {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    ∃ eigs : n → ℝ, (∀ i, 0 ≤ eigs i) ∧
      A.traceNorm = ∑ i : n, eigs i ∧
      hsNormMat A ^ 2 = ∑ i : n, eigs i ^ 2 := by
  classical
  open scoped ComplexOrder in
  obtain ⟨P, hP_mem, hPA⟩ := Matrix.exists_unitary_mul_posSemidef A
  let S : Matrix n n ℂ := P * A
  have hS_psd : S.PosSemidef := hPA
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  let U : Matrix n n ℂ := (hS_herm.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := hS_herm.eigenvectorUnitary.prop
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_mem
  have hspec : S = U * Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hS_herm.spectral_theorem
  have htr_norm : A.traceNorm = ∑ i : n, hS_herm.eigenvalues i := by
    have h1 : A.traceNorm = S.traceNorm := by
      simpa [S] using (Matrix.traceNorm_unitary_mul ⟨P, hP_mem⟩ A).symm
    rw [h1, hS_psd.traceNorm_eq_re_trace]
    calc
      S.trace.re = (U * Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) * Uᴴ).trace.re := by
          conv_lhs => rw [hspec]
      _ = (Uᴴ * U * Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues)).trace.re := by
          rw [Matrix.trace_mul_cycle]
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) : Matrix n n ℂ).trace.re := by
          rw [hU_mul, Matrix.one_mul]
      _ = ∑ i : n, hS_herm.eigenvalues i := by
          simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  have hP_mul : Pᴴ * P = 1 := (Matrix.mem_unitaryGroup_iff').mp hP_mem
  have hSS : S * S = U * Matrix.diagonal (fun i : n ↦ ((hS_herm.eigenvalues i ^ 2 : ℝ) : ℂ)) *
      Uᴴ := by
    calc
      S * S = (U * Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) * Uᴴ) *
          (U * Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) * Uᴴ) := by
          conv_lhs => rw [hspec]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) * (Uᴴ * U) *
          Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal ∘ hS_herm.eigenvalues)) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i : n ↦ ((hS_herm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i
          simp [sq, Complex.ofReal_mul]
  have hhs_sq : hsNormMat A ^ 2 = ∑ i : n, hS_herm.eigenvalues i ^ 2 := by
    have htrA : (Aᴴ * A).trace.re = hsNormMat A ^ 2 := by
      rw [hsNormMat_sq_eq_sum]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hSA : Sᴴ * S = Aᴴ * A := by
      calc
        Sᴴ * S = Aᴴ * Pᴴ * (P * A) := by simp [S, Matrix.conjTranspose_mul]
        _ = Aᴴ * (Pᴴ * P) * A := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * A := by rw [hP_mul, Matrix.mul_one]
    rw [← htrA, ← hSA, hS_herm.eq, hSS]
    calc
      (U * Matrix.diagonal (fun i : n ↦ ((hS_herm.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ).trace.re
        = (Uᴴ * U * Matrix.diagonal (fun i : n ↦ ((hS_herm.eigenvalues i ^ 2 : ℝ) : ℂ))).trace.re
          := by rw [Matrix.trace_mul_cycle]
      _ = (Matrix.diagonal (fun i : n ↦ ((hS_herm.eigenvalues i ^ 2 : ℝ) : ℂ))).trace.re := by
          rw [hU_mul, Matrix.one_mul]
      _ = ∑ i : n, hS_herm.eigenvalues i ^ 2 := by
          simp [Matrix.trace, Matrix.diag, Complex.re_sum, sq]
  exact ⟨hS_herm.eigenvalues, hS_psd.eigenvalues_nonneg, htr_norm, hhs_sq⟩

lemma traceNorm_le_sqrt_card_mul_hsNormMat {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    A.traceNorm ≤ Real.sqrt (Fintype.card n : ℝ) * hsNormMat A := by
  obtain ⟨eigs, _, htr, hhs⟩ := hsNormMat_and_traceNorm_spectral A
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun _ ↦ (1 : ℝ)) eigs
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [← htr, ← hhs] at hcs
  have hsq : A.traceNorm ^ 2 ≤ (Real.sqrt (Fintype.card n : ℝ) * hsNormMat A) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hcs
  nlinarith [Matrix.traceNorm_nonneg A,
    mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ)) (hsNormMat_nonneg A)]

lemma hsNormMat_le_traceNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    hsNormMat A ≤ A.traceNorm := by
  obtain ⟨eigs, hnn, htr, hhs⟩ := hsNormMat_and_traceNorm_spectral A
  have hle := sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ hnn i
  rw [← htr, ← hhs] at hle
  nlinarith [hsNormMat_nonneg A, Matrix.traceNorm_nonneg A]

/-- If `-P \le W \le P` in the Loewner order, then `\|W\|_1 \le \mathrm{Re}\,\mathrm{tr}(P)`. -/
lemma traceNorm_le_re_trace_of_posSemidef_sandwiched {n : Type*} [Fintype n]
    {P W : Matrix n n ℂ}
    (hlo : open scoped MatrixOrder in -P ≤ W)
    (hhi : open scoped MatrixOrder in W ≤ P) :
    W.traceNorm ≤ P.trace.re := by
  open scoped MatrixOrder ComplexOrder in
  have hlo' : (P + W).PosSemidef := by
    rw [Matrix.le_iff] at hlo
    simpa [sub_neg_eq_add, add_comm] using hlo
  have hhi' : (P - W).PosSemidef := by
    rw [Matrix.le_iff] at hhi
    exact hhi
  have hdecomp : W = (1 / 2 : ℂ) • (P + W) + (-(1 / 2 : ℂ)) • (P - W) := by
    ext i j; simp; ring
  have htri : W.traceNorm ≤
      ((1 / 2 : ℂ) • (P + W)).traceNorm + ((-(1 / 2 : ℂ)) • (P - W)).traceNorm := by
    conv_lhs => rw [hdecomp]
    exact Matrix.traceNorm_add_le _ _
  rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, norm_neg] at htri
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hhalf, hlo'.traceNorm_eq_re_trace, hhi'.traceNorm_eq_re_trace] at htri
  simp only [RCLike.re_to_complex] at htri
  have htr_sum : (P + W).trace.re + (P - W).trace.re = 2 * P.trace.re := by
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    ring
  linarith

lemma twirlChannelAncilla_isHermitian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν] (t : ℕ)
    {ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ} (hρ : ρ.IsHermitian) :
    (twirlChannelAncilla ν t ρ).IsHermitian := by
  open scoped ComplexOrder in
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [Matrix.conjTranspose_apply, twirlChannelAncilla_apply, star_sum, star_mul']
  have hH := (choiMatrix_posSemidef ν t).isHermitian
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hchoi : star (choiMatrix ν t (b, x) (a, y)) = choiMatrix ν t (a, y) (b, x) := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M (a, y) (b, x)) hH.eq
  have hρ' : star (ρ (x, s) (y, r)) = ρ (y, r) (x, s) := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M (y, r) (x, s)) hρ.eq
  rw [hchoi, hρ', mul_comm]

lemma trace_twirlChannelAncilla_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ)
    (ρ : Matrix ((Fin t → ι) × κ) ((Fin t → ι) × κ) ℂ) :
    (twirlChannelAncilla ν t ρ).trace = ρ.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ c d : Fin t → ι,
      (∑ a : Fin t → ι, choiMatrix ν t (a, c) (a, d)) = if d = c then (1 : ℂ) else 0 := by
    intro c d
    simp_rw [choiMatrix_apply_integral]
    have hint : ∀ a : Fin t → ι, Integrable (fun U : Matrix.unitaryGroup ι ℂ ↦
        Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) a c *
          star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) a d)) ν := by
      intro a
      have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
          Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) a c *
            star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) a d)) :=
        (((continuous_apply c).comp (continuous_apply a)).comp
          ((continuous_piKronecker_const t).comp continuous_subtype_val)).mul
          ((((continuous_apply d).comp (continuous_apply a)).comp
            ((continuous_piKronecker_const t).comp continuous_subtype_val)).star)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint a]
    have hunit : ∀ U : Matrix.unitaryGroup ι ℂ,
        (∑ a : Fin t → ι,
          Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) a c *
            star (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) a d)) =
          if d = c then (1 : ℂ) else 0 := by
      intro U
      have hU_mem := piKronecker_const_mem_unitaryGroup U.prop t
      have hU_mul := (Matrix.mem_unitaryGroup_iff').mp hU_mem
      have hdc := congrArg (fun M ↦ M d c) hU_mul
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using hdc
    simp_rw [hunit]
    rw [integral_const, probReal_univ, one_smul]
  calc
    ∑ a : Fin t → ι, ∑ r : κ, ∑ c : Fin t → ι, ∑ d : Fin t → ι,
        choiMatrix ν t (a, c) (a, d) * ρ (c, r) (d, r)
      = ∑ r : κ, ∑ c : Fin t → ι, ∑ d : Fin t → ι,
          (∑ a : Fin t → ι, choiMatrix ν t (a, c) (a, d)) * ρ (c, r) (d, r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ r : κ, ∑ c : Fin t → ι, ∑ d : Fin t → ι,
          (if d = c then (1 : ℂ) else 0) * ρ (c, r) (d, r) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
          Finset.sum_congr rfl fun d _ ↦ by rw [hcol c d]
    _ = ∑ r : κ, ∑ c : Fin t → ι, ρ (c, r) (c, r) := by
        simp
    _ = ∑ p : (Fin t → ι) × κ, ρ p p := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The `t`-fold twirling channel `\Phi_\nu^{(t)}` packaged as a `ℂ`-linear superoperator
`Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ`. -/
noncomputable def twirlChannelLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ where
  toFun X := Matrix.of fun a b ↦
    ∑ c : Fin t → ι, ∑ d : Fin t → ι, choiMatrix ν t (a, c) (b, d) * X c d
  map_add' X Y := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r X := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring

lemma twirlChannelLM_eq_measureTensorTwirl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsFiniteMeasure ν] (t : ℕ)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    twirlChannelLM ν t X = Matrix.measureTensorTwirl ν t X := by
  ext a b
  exact (measureTensorTwirl_eq_sum_choi ν t X a b).symm

lemma hsNormMat_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix n n ℂ) :
    hsNormMat (A.submatrix e e) = hsNormMat A := by
  simp only [hsNormMat, Matrix.submatrix_apply]
  congr 1
  rw [← Equiv.sum_comp e (fun i ↦ ∑ j : n, ‖A i j‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Equiv.sum_comp e (fun j ↦ ‖A (e i) j‖ ^ 2)

lemma tensorId_twirlChannelLM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (X : Matrix (κ × (Fin t → ι)) (κ × (Fin t → ι)) ℂ) :
    PaperLib.QuantumChannel.tensorId κ (twirlChannelLM ν t) X =
      (twirlChannelAncilla ν t
        (X.submatrix (Equiv.prodComm (Fin t → ι) κ) (Equiv.prodComm (Fin t → ι) κ))).submatrix
          (Equiv.prodComm κ (Fin t → ι)) (Equiv.prodComm κ (Fin t → ι)) := by
  ext ⟨r, a⟩ ⟨s, b⟩
  simp [PaperLib.QuantumChannel.tensorId_apply, twirlChannelLM, twirlChannelAncilla_apply]

lemma tensorId_sub {A κ : Type*} (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ)
    (X : Matrix (κ × A) (κ × A) ℂ) :
    PaperLib.QuantumChannel.tensorId κ (Φ - Ψ) X =
      PaperLib.QuantumChannel.tensorId κ Φ X - PaperLib.QuantumChannel.tensorId κ Ψ X := by
  ext ⟨r, a⟩ ⟨s, b⟩
  simp [PaperLib.QuantumChannel.tensorId_apply]

lemma diamondNorm_le_bound {A : Type*} [Fintype A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) {c : ℝ}
    (hbound : ∀ X : Matrix (A × A) (A × A) ℂ,
      X.traceNorm ≤ 1 → (PaperLib.QuantumChannel.tensorId A Φ X).traceNorm ≤ c) :
    PaperLib.QuantumChannel.diamondNorm Φ ≤ c := by
  obtain ⟨X, hX, hEq⟩ := PaperLib.QuantumChannel.exists_traceNorm_le_one_diamondNorm_eq Φ
  exact hEq ▸ hbound X hX

/-- **Additive-error (diamond-norm) `\varepsilon`-approximate unitary `t`-design**
(`main.tex` L161): `\nu` on `U(q)` is an additive-error `\varepsilon`-approximate unitary
`t`-design if `\varepsilon \ge 0` and
`\|\Phi_\nu^{(t)} - \Phi_{\mathrm{Haar}}^{(t)}\|_\diamond \le \varepsilon`. -/
def IsAdditiveApproxUnitaryDesign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
    PaperLib.QuantumChannel.diamondNorm
      (twirlChannelLM ν t - twirlChannelLM (haarProbUnitary ι) t) ≤ ε

lemma isAdditiveApproxUnitaryDesign_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (ε : ℝ) :
    IsAdditiveApproxUnitaryDesign ν t ε ↔
      0 ≤ ε ∧
        PaperLib.QuantumChannel.diamondNorm
          (twirlChannelLM ν t - twirlChannelLM (haarProbUnitary ι) t) ≤ ε := by
  rfl

end AdditiveDesign

end Papers.arxiv_2504_07390

