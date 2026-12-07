module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysis Kalogerias, "Data-Driven Two-Stage IRS-Aided Sumrate Maximization with Inexact
   Precoding", arXiv:2509.16776 (v1), https://arxiv.org/abs/2509.16776v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16776.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 5 IRS Effective Channel, Varactor EM Model, and Łojasiewicz Setup

Formalization of the intelligent reflecting surface (IRS) phase-shift vector, effective cascaded
MISO downlink channel, and physical varactor-diode electromagnetic (EM) IRS model from Section 5
of `arXiv:2509.16776v1`, together with $C^\infty$ smoothness, uniform channel regularity
(`HasChannelRegularity`), an explicit Łojasiewicz inequality (`xi = 1 / 2`, `C = 16 > 0`) for
orthogonal two-user MISO channels, and a non-degenerate stochastic Rician IRS witness satisfying
`SatisfiesAssumptionA` and `IsInexactOracle`.

## Main declarations

- `irsPhaseShiftVec`, `irsPhaseShiftVec_apply`, `norm_irsPhaseShiftVec_apply`: IRS complex
  reflection vector $\mathbf{A} \circ e^{j\boldsymbol{\theta}}$.
- `irsEffectiveChannel`, `irsEffectiveChannel_apply`: effective cascaded MISO downlink channel
  $\mathbf{h}_k(\boldsymbol{\theta}, \omega) = \mathbf{G}(\omega)^{\mathsf{H}}
  \mathrm{Diag}(\mathbf{A} \circ e^{j\boldsymbol{\theta}}) \mathbf{h}_{r,k}(\omega) +
  \mathbf{h}_{d,k}(\omega)$.
- `varactorElementResponse`, `varactorPhaseShiftVec`, `varactorEffectiveChannel`,
  `contDiff_varactorEffectiveChannel`: physical EM varactor-diode IRS reflection model coupled
  by tunable capacitance and its $C^\infty$ smoothness.
- `contDiff_irsEffectiveChannel`, `hasChannelRegularity_irsEffectiveChannel`: $C^\infty$
  smoothness and uniform `HasChannelRegularity` with arbitrary bounded Łojasiewicz factor
  $C(\mathbf{H}) \le C_H$.
- `diag2OptPrecoder`, `secondStageVal_diag2_eq`, `diag2_lojasiewicz_inequality`,
  `hasLojasiewiczPropertyOn_of_diag_bounds`: explicit waterfilling solution and Łojasiewicz
  error bound ($\xi = 1/2$, $C = 16$) for decoupled two-user channels.
- `stochasticDiagG`, `stochasticDiagHr`, `stochasticDiagHd`, `stochasticDiagAmp`,
  `stochasticDiagChannel`, `stochasticDiagChannel_bounds`,
  `satisfiesAssumptionA_stochasticDiagChannel`, `exists_nonvacuous_irs_setup`: concrete
  stochastic diagonal IRS witness satisfying full `SatisfiesAssumptionA` with $C = 16 > 0$,
  nontrivial dependence on both $\boldsymbol{\theta}$ and $\omega$, and a suboptimal inexact
  precoding oracle.

## Source correspondence

- `izosga_icassp.tex` (`sec:simulations`, lines 341–353): IRS phase-shift parameterization and
  effective cascaded channel $\mathbf{h}_k(\boldsymbol{\theta}, \omega)$.
- `izosga_icassp.tex` (`sec:simulations`, line 362): physical EM varactor-diode IRS model
  parameterized by tunable coupling capacitance.
- `izosga_icassp.tex` (`assumption: two-stage problem`, `definition: oracle assumption`):
  full Assumption A verification (`SatisfiesAssumptionA`) and inexact oracle witness in
  `hasLojasiewiczPropertyOn_of_diag_bounds` and `exists_nonvacuous_irs_setup`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_16776

/-! ### IRS Phase-Shift Vector and Effective Cascaded Channel -/

/-- Intelligent reflecting surface (IRS) complex response vector
$\mathbf{A} \circ e^{j\boldsymbol{\theta}} \in \mathbb{C}^S$ with elementwise amplitudes
$\mathbf{A} \in \mathbb{R}^S$ and phases $\boldsymbol{\theta} \in \mathbb{R}^S$. -/
@[expose]
noncomputable def irsPhaseShiftVec {S : ℕ} (amp phase : EuclideanSpace ℝ (Fin S)) :
    EuclideanSpace ℂ (Fin S) :=
  WithLp.toLp 2 (fun s : Fin S ↦ (amp s : ℂ) * Complex.exp (Complex.I * (phase s : ℂ)))

/-- Defining coordinate formula for `irsPhaseShiftVec`. -/
@[simp, grind =]
theorem irsPhaseShiftVec_apply {S : ℕ} (amp phase : EuclideanSpace ℝ (Fin S)) (s : Fin S) :
    irsPhaseShiftVec amp phase s =
      (amp s : ℂ) * Complex.exp (Complex.I * (phase s : ℂ)) :=
  rfl

/-- Coordinate modulus of `irsPhaseShiftVec` equals the absolute element amplitude. -/
theorem norm_irsPhaseShiftVec_apply {S : ℕ} (amp phase : EuclideanSpace ℝ (Fin S)) (s : Fin S) :
    ‖irsPhaseShiftVec amp phase s‖ = |amp s| := by
  simp [irsPhaseShiftVec_apply, Complex.norm_exp_I_mul_ofReal]

/-- Effective MISO downlink channel
$\mathbf{H}(\boldsymbol{\theta}, \omega) \in \mathbb{C}^{K \times M}$ combining the
IRS-reflected link $\mathbf{G}(\omega)^{\mathsf{H}}
\mathrm{Diag}(\mathbf{A} \circ e^{j\boldsymbol{\theta}}) \mathbf{h}_{r,k}(\omega)$ and the
direct link $\mathbf{h}_{d,k}(\omega)$ for each receiver $k$. -/
@[expose]
noncomputable def irsEffectiveChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (amp : EuclideanSpace ℝ (Fin S))
    (theta : EuclideanSpace ℝ (Fin S)) (omega : Ω) : PrecoderSpace M K :=
  WithLp.toLp 2 (fun p : Fin K × Fin M ↦
    (∑ s : Fin S, star (G omega s p.2) *
      ((amp s : ℂ) * Complex.exp (Complex.I * (theta s : ℂ))) * hr omega p.1 s) +
      hd omega p.1 p.2)

/-- Defining coordinate formula for `irsEffectiveChannel`. -/
@[simp, grind =]
theorem irsEffectiveChannel_apply {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (amp theta : EuclideanSpace ℝ (Fin S)) (omega : Ω) (k : Fin K) (m : Fin M) :
    irsEffectiveChannel G hr hd amp theta omega (k, m) =
      (∑ s : Fin S, star (G omega s m) *
        ((amp s : ℂ) * Complex.exp (Complex.I * (theta s : ℂ))) * hr omega k s) +
        hd omega k m :=
  rfl

/-! ### Physical EM Varactor-Diode IRS Model -/

/-- Complex reflection coefficient $A(C_{\mathrm{var}}) e^{j\phi(C_{\mathrm{var}})}$ of a
varactor-diode IRS element as a function of its tunable coupling capacitance $C_{\mathrm{var}}$,
coupling the amplitude response `ampFn` and phase shift `phaseFn`. -/
@[expose]
noncomputable def varactorElementResponse (ampFn phaseFn : ℝ → ℝ) (cap : ℝ) : ℂ :=
  (ampFn cap : ℂ) * Complex.exp (Complex.I * (phaseFn cap : ℂ))

/-- Defining formula for `varactorElementResponse`. -/
@[simp, grind =]
theorem varactorElementResponse_apply (ampFn phaseFn : ℝ → ℝ) (cap : ℝ) :
    varactorElementResponse ampFn phaseFn cap =
      (ampFn cap : ℂ) * Complex.exp (Complex.I * (phaseFn cap : ℂ)) :=
  rfl

/-- Varactor-diode IRS reflection vector parameterized by elementwise coupling capacitances
$\mathbf{C}_{\mathrm{var}} \in \mathbb{R}^S$. -/
@[expose]
noncomputable def varactorPhaseShiftVec {S : ℕ} (ampFn phaseFn : ℝ → ℝ)
    (cap : EuclideanSpace ℝ (Fin S)) : EuclideanSpace ℂ (Fin S) :=
  WithLp.toLp 2 (fun s : Fin S ↦ varactorElementResponse ampFn phaseFn (cap s))

/-- Defining coordinate formula for `varactorPhaseShiftVec`. -/
@[simp, grind =]
theorem varactorPhaseShiftVec_apply {S : ℕ} (ampFn phaseFn : ℝ → ℝ)
    (cap : EuclideanSpace ℝ (Fin S)) (s : Fin S) :
    varactorPhaseShiftVec ampFn phaseFn cap s =
      varactorElementResponse ampFn phaseFn (cap s) :=
  rfl

/-- Coordinate modulus of `varactorPhaseShiftVec` equals the coupled element amplitude
$|A(C_{\mathrm{var},s})|$. -/
theorem norm_varactorPhaseShiftVec_apply {S : ℕ} (ampFn phaseFn : ℝ → ℝ)
    (cap : EuclideanSpace ℝ (Fin S)) (s : Fin S) :
    ‖varactorPhaseShiftVec ampFn phaseFn cap s‖ = |ampFn (cap s)| := by
  simp [varactorPhaseShiftVec_apply, Complex.norm_exp_I_mul_ofReal]

/-- Effective MISO downlink channel under the physical EM varactor-diode IRS model, where each
IRS element's reflection coefficient is coupled through its tunable capacitance
$C_{\mathrm{var},s}$.
-/
@[expose]
noncomputable def varactorEffectiveChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (ampFn phaseFn : ℝ → ℝ)
    (cap : EuclideanSpace ℝ (Fin S)) (omega : Ω) : PrecoderSpace M K :=
  WithLp.toLp 2 (fun p : Fin K × Fin M ↦
    (∑ s : Fin S, star (G omega s p.2) *
      varactorElementResponse ampFn phaseFn (cap s) * hr omega p.1 s) +
      hd omega p.1 p.2)

/-- Defining coordinate formula for `varactorEffectiveChannel`. -/
@[simp, grind =]
theorem varactorEffectiveChannel_apply {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (ampFn phaseFn : ℝ → ℝ)
    (cap : EuclideanSpace ℝ (Fin S)) (omega : Ω) (k : Fin K) (m : Fin M) :
    varactorEffectiveChannel G hr hd ampFn phaseFn cap omega (k, m) =
      (∑ s : Fin S, star (G omega s m) *
        varactorElementResponse ampFn phaseFn (cap s) * hr omega k s) +
        hd omega k m :=
  rfl

/-- Expressing `varactorEffectiveChannel` as an `irsEffectiveChannel` with capacitance-dependent
amplitudes and phases. -/
theorem varactorEffectiveChannel_eq_irsEffectiveChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (ampFn phaseFn : ℝ → ℝ)
    (cap : EuclideanSpace ℝ (Fin S)) (omega : Ω) :
    varactorEffectiveChannel G hr hd ampFn phaseFn cap omega =
      irsEffectiveChannel G hr hd
        (WithLp.toLp 2 (fun s ↦ ampFn (cap s)))
        (WithLp.toLp 2 (fun s ↦ phaseFn (cap s))) omega := by
  ext ⟨k, m⟩
  simp

private noncomputable def irsDirectChannel {M K : ℕ} {Ω : Type*}
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M)) (omega : Ω) : PrecoderSpace M K :=
  WithLp.toLp 2 (fun p : Fin K × Fin M ↦ hd omega p.1 p.2)

private noncomputable def irsUnitElementChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (omega : Ω) (s : Fin S) : PrecoderSpace M K :=
  WithLp.toLp 2 (fun p : Fin K × Fin M ↦ star (G omega s p.2) * hr omega p.1 s)

private lemma varactorEffectiveChannel_eq_sum {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (ampFn phaseFn : ℝ → ℝ)
    (cap : EuclideanSpace ℝ (Fin S)) (omega : Ω) :
    varactorEffectiveChannel G hr hd ampFn phaseFn cap omega =
      irsDirectChannel hd omega +
        ∑ s : Fin S,
          varactorElementResponse ampFn phaseFn (cap s) •
            irsUnitElementChannel G hr omega s := by
  ext ⟨k, m⟩
  simp only [varactorEffectiveChannel_apply, irsDirectChannel, irsUnitElementChannel,
    PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Smoothness ($C^\infty$) of the physical EM varactor-diode IRS effective channel with respect
to the tunable coupling capacitances whenever the element amplitude and phase curves are
$C^\infty$. -/
theorem contDiff_varactorEffectiveChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    {ampFn phaseFn : ℝ → ℝ}
    (hamp : ContDiff ℝ ⊤ ampFn) (hphase : ContDiff ℝ ⊤ phaseFn) (omega : Ω) :
    ContDiff ℝ ⊤ (fun cap ↦ varactorEffectiveChannel G hr hd ampFn phaseFn cap omega) := by
  rw [show (fun cap ↦ varactorEffectiveChannel G hr hd ampFn phaseFn cap omega) =
      (fun cap ↦ irsDirectChannel hd omega +
        ∑ s : Fin S,
          varactorElementResponse ampFn phaseFn (cap s) •
            irsUnitElementChannel G hr omega s) from
    funext fun cap ↦ varactorEffectiveChannel_eq_sum G hr hd ampFn phaseFn cap omega]
  refine contDiff_const.add (ContDiff.sum fun s _ ↦ ?_)
  have hproj : ContDiff ℝ ⊤ (fun cap : EuclideanSpace ℝ (Fin S) ↦ cap s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) s).contDiff
  have hamp_c : ContDiff ℝ ⊤ (fun cap : EuclideanSpace ℝ (Fin S) ↦ (ampFn (cap s) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hamp.comp hproj)
  have hphase_c : ContDiff ℝ ⊤ (fun cap : EuclideanSpace ℝ (Fin S) ↦
      Complex.exp (Complex.I * (phaseFn (cap s) : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hphase.comp hproj)))
  have hresp : ContDiff ℝ ⊤ (fun cap : EuclideanSpace ℝ (Fin S) ↦
      varactorElementResponse ampFn phaseFn (cap s)) := by
    simpa [varactorElementResponse] using hamp_c.mul hphase_c
  exact hresp.smul contDiff_const

/-! ### Smoothness and Uniform Channel Regularity -/

private noncomputable def irsElementChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (amp : EuclideanSpace ℝ (Fin S)) (omega : Ω) (s : Fin S) : PrecoderSpace M K :=
  WithLp.toLp 2 (fun p : Fin K × Fin M ↦ star (G omega s p.2) * (amp s : ℂ) * hr omega p.1 s)

private noncomputable def irsPhaseLin {S : ℕ} (s : Fin S) :
    EuclideanSpace ℝ (Fin S) →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) s)

private lemma irsPhaseLin_apply {S : ℕ} (s : Fin S) (theta : EuclideanSpace ℝ (Fin S)) :
    irsPhaseLin s theta = Complex.I * (theta s : ℂ) :=
  rfl

private lemma norm_irsPhaseLin_le_one {S : ℕ} (s : Fin S) : ‖irsPhaseLin s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [irsPhaseLin_apply, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact PiLp.norm_apply_le v s

private lemma irsEffectiveChannel_eq_sum {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (amp theta : EuclideanSpace ℝ (Fin S)) (omega : Ω) :
    irsEffectiveChannel G hr hd amp theta omega =
      irsDirectChannel hd omega +
        ∑ s : Fin S,
          Complex.exp (irsPhaseLin s theta) • irsElementChannel G hr amp omega s := by
  ext ⟨k, m⟩
  simp only [irsEffectiveChannel_apply, irsDirectChannel, irsElementChannel, irsPhaseLin_apply,
    PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma hasFDerivAt_irsEffectiveChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (amp theta : EuclideanSpace ℝ (Fin S)) (omega : Ω) :
    HasFDerivAt (fun θ ↦ irsEffectiveChannel G hr hd amp θ omega)
      (∑ s : Fin S,
        ((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
          (Complex.exp (irsPhaseLin s theta) • irsPhaseLin s)) theta := by
  rw [show (fun θ ↦ irsEffectiveChannel G hr hd amp θ omega) =
      (fun θ ↦ irsDirectChannel hd omega +
        ∑ s : Fin S, Complex.exp (irsPhaseLin s θ) • irsElementChannel G hr amp omega s) from
    funext fun θ ↦ irsEffectiveChannel_eq_sum G hr hd amp θ omega]
  have h_term : ∀ s : Fin S, HasFDerivAt
      (fun θ ↦ Complex.exp (irsPhaseLin s θ) • irsElementChannel G hr amp omega s)
      (((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
        (Complex.exp (irsPhaseLin s theta) • irsPhaseLin s)) theta := fun s ↦
    (((ContinuousLinearMap.id ℝ ℂ).smulRight
      (irsElementChannel G hr amp omega s)).hasFDerivAt).comp theta
        (irsPhaseLin s).hasFDerivAt.cexp
  have h_sum : HasFDerivAt
      (fun θ ↦ ∑ s ∈ (Finset.univ : Finset (Fin S)),
        Complex.exp (irsPhaseLin s θ) • irsElementChannel G hr amp omega s)
      (∑ s ∈ (Finset.univ : Finset (Fin S)),
        ((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
          (Complex.exp (irsPhaseLin s theta) • irsPhaseLin s)) theta := by
    induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (0 : PrecoderSpace M K) theta
    | @insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h_term a).add ih
  exact h_sum.const_add (irsDirectChannel hd omega)

/-- Smoothness ($C^\infty$) of the IRS effective channel map
$\boldsymbol{\theta} \mapsto \mathbf{H}(\boldsymbol{\theta}, \omega)$ for every realization
$\omega$. -/
theorem contDiff_irsEffectiveChannel {M K S : ℕ} {Ω : Type*}
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (amp : EuclideanSpace ℝ (Fin S)) (omega : Ω) :
    ContDiff ℝ ⊤ (fun theta ↦ irsEffectiveChannel G hr hd amp theta omega) := by
  rw [show (fun theta ↦ irsEffectiveChannel G hr hd amp theta omega) =
      (fun theta ↦ irsDirectChannel hd omega +
        ∑ s : Fin S, Complex.exp (irsPhaseLin s theta) • irsElementChannel G hr amp omega s) from
    funext fun theta ↦ irsEffectiveChannel_eq_sum G hr hd amp theta omega]
  refine contDiff_const.add (ContDiff.sum fun s _ ↦ ?_)
  exact (((ContinuousLinearMap.id ℝ ℂ).smulRight
    (irsElementChannel G hr amp omega s)).contDiff).comp
      (Complex.contDiff_exp.comp (irsPhaseLin s).contDiff)

private lemma norm_piLp_le_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : ι, ‖x i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs_nn : 0 ≤ ∑ i ∈ s, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (x a)]
  nlinarith [norm_nonneg x, Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (x i))]

private lemma norm_exp_I_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hg : ∀ t : ℝ, HasDerivAt g (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t ↦ by
    simpa [g, mul_comm] using ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).cexp
  have hLip : LipschitzWith 1 g := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hg t).differentiableAt) fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hg t).deriv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_exp_I_mul_ofReal]
    rfl
  simpa [g, dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul x y

private lemma norm_smulRight_comp_le {M K S : ℕ} (c : PrecoderSpace M K)
    (L : EuclideanSpace ℝ (Fin S) →L[ℝ] ℂ) :
    ‖((ContinuousLinearMap.id ℝ ℂ).smulRight c).comp L‖ ≤ ‖c‖ * ‖L‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg L))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ ?_
  simp [norm_smul, mul_comm]

private lemma measurable_irsEffectiveChannel {M K S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (amp theta : EuclideanSpace ℝ (Fin S))
    (hG : Measurable G) (hhr : Measurable hr) (hhd : Measurable hd) :
    Measurable (irsEffectiveChannel G hr hd amp theta) := by
  refine ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin K × Fin M)).symm.continuous.measurable).comp ?_
  rw [measurable_pi_iff]
  intro ⟨k, m⟩
  refine (Finset.measurable_sum Finset.univ fun s _ ↦ ?_).add
    ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.measurable.comp
      ((measurable_pi_apply k).comp hhd))
  have hG_km : Measurable (fun omega ↦ star (G omega s m)) :=
    continuous_star.measurable.comp ((EuclideanSpace.proj (𝕜 := ℂ) m).continuous.measurable.comp
      ((measurable_pi_apply s).comp hG))
  have hhr_ks : Measurable (fun omega ↦ hr omega k s) :=
    (EuclideanSpace.proj (𝕜 := ℂ) s).continuous.measurable.comp
      ((measurable_pi_apply k).comp hhr)
  exact (hG_km.mul measurable_const).mul hhr_ks

/-- Under measurable and uniformly a.e.-bounded intermediate channels `(G, hr, hd)` and any
Łojasiewicz factor `C` bounded a.e. by `CH > 0` on `Theta`, the IRS effective channel map
satisfies `HasChannelRegularity` with explicit positive constants `(CH, BH, LH, LgradH)`. -/
theorem hasChannelRegularity_irsEffectiveChannel {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (G : Ω → Fin S → EuclideanSpace ℂ (Fin M))
    (hr : Ω → Fin K → EuclideanSpace ℂ (Fin S))
    (hd : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (amp : EuclideanSpace ℝ (Fin S))
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (C : PrecoderSpace M K → ℝ)
    (BG Bhr Bhd : ℝ)
    {CH : ℝ} (hCH : 0 < CH)
    (hC_bd : ∀ theta ∈ Theta, ∀ᵐ omega,
      C (irsEffectiveChannel G hr hd amp theta omega) ≤ CH)
    (hG_meas : Measurable G) (hhr_meas : Measurable hr) (hhd_meas : Measurable hd)
    (h_bdd : ∀ᵐ omega,
      (∀ s, ‖G omega s‖ ≤ BG) ∧ (∀ k, ‖hr omega k‖ ≤ Bhr) ∧ (∀ k, ‖hd omega k‖ ≤ Bhd)) :
    ∃ BH LH LgradH : ℝ,
      HasChannelRegularity (irsEffectiveChannel G hr hd amp) Theta C CH BH LH LgradH := by
  let BG' := max BG 0
  let Bhr' := max Bhr 0
  let Bhd' := max Bhd 0
  let cElem := (K * M : ℝ) * (BG' * ‖amp‖ * Bhr')
  let BH := (K * M : ℝ) * ((S : ℝ) * BG' * ‖amp‖ * Bhr' + Bhd') + 1
  let LH := (S : ℝ) * cElem + 1
  refine ⟨BH, LH, LH, hCH, by positivity, by positivity, by positivity, hC_bd,
    fun theta ↦ measurable_irsEffectiveChannel G hr hd amp theta hG_meas hhr_meas hhd_meas, ?_⟩
  filter_upwards [h_bdd] with omega ⟨hG_b, hhr_b, hhd_b⟩
  have h_prod_bd : ∀ (s : Fin S) (k : Fin K) (m : Fin M),
      ‖G omega s m‖ * |amp s| * ‖hr omega k s‖ ≤ BG' * ‖amp‖ * Bhr' := fun s k m ↦
    mul_le_mul
      (mul_le_mul
        ((PiLp.norm_apply_le (G omega s) m).trans ((hG_b s).trans (le_max_left BG 0)))
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le amp s)
        (abs_nonneg _) (le_max_right BG 0))
      ((PiLp.norm_apply_le (hr omega k) s).trans ((hhr_b k).trans (le_max_left Bhr 0)))
      (norm_nonneg _) (mul_nonneg (le_max_right BG 0) (norm_nonneg amp))
  have h_elem_norm : ∀ s : Fin S, ‖irsElementChannel G hr amp omega s‖ ≤ cElem := fun s ↦ by
    refine (norm_piLp_le_sum _).trans ?_
    calc ∑ p : Fin K × Fin M, ‖irsElementChannel G hr amp omega s p‖
        ≤ ∑ _p : Fin K × Fin M, BG' * ‖amp‖ * Bhr' := Finset.sum_le_sum fun ⟨k, m⟩ _ ↦ by
          simpa [irsElementChannel, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
            using h_prod_bd s k m
      _ = cElem := by simp [cElem, mul_assoc]
  have h_c2 : ContDiff ℝ 2 (fun theta ↦ irsEffectiveChannel G hr hd amp theta omega) :=
    (contDiff_irsEffectiveChannel G hr hd amp omega).of_le le_top
  have h_norm : ∀ theta, ‖irsEffectiveChannel G hr hd amp theta omega‖ ≤ BH := fun theta ↦ by
    refine (norm_piLp_le_sum _).trans ?_
    have h_coord : ∀ p ∈ (Finset.univ : Finset (Fin K × Fin M)),
        ‖irsEffectiveChannel G hr hd amp theta omega p‖ ≤
          (S : ℝ) * BG' * ‖amp‖ * Bhr' + Bhd' := fun ⟨k, m⟩ _ ↦ by
      rw [irsEffectiveChannel_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_
        ((PiLp.norm_apply_le (hd omega k) m).trans ((hhd_b k).trans (le_max_left Bhd 0))))
      calc ‖∑ s : Fin S, star (G omega s m) *
              ((amp s : ℂ) * Complex.exp (Complex.I * (theta s : ℂ))) * hr omega k s‖
          ≤ ∑ s : Fin S, ‖star (G omega s m) *
              ((amp s : ℂ) * Complex.exp (Complex.I * (theta s : ℂ))) * hr omega k s‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _s : Fin S, BG' * ‖amp‖ * Bhr' := Finset.sum_le_sum fun s _ ↦ by
            rw [norm_mul, norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_exp_I_mul_ofReal, mul_one]
            exact h_prod_bd s k m
        _ = (S : ℝ) * BG' * ‖amp‖ * Bhr' := by simp [mul_assoc]
    calc ∑ p : Fin K × Fin M, ‖irsEffectiveChannel G hr hd amp theta omega p‖
        ≤ ∑ _p : Fin K × Fin M, ((S : ℝ) * BG' * ‖amp‖ * Bhr' + Bhd') :=
          Finset.sum_le_sum h_coord
      _ ≤ BH := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Nat.cast_mul, nsmul_eq_mul, BH]
          linarith
  have h_fderiv_bd : ∀ theta,
      ‖fderiv ℝ (fun θ ↦ irsEffectiveChannel G hr hd amp θ omega) theta‖ ≤ LH := fun theta ↦ by
    rw [(hasFDerivAt_irsEffectiveChannel G hr hd amp theta omega).fderiv]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s : Fin S,
            ‖((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
              (Complex.exp (irsPhaseLin s theta) • irsPhaseLin s)‖
        ≤ ∑ _s : Fin S, cElem := Finset.sum_le_sum fun s _ ↦ by
          refine (norm_smulRight_comp_le _ _).trans ?_
          have h_lin : ‖Complex.exp (irsPhaseLin s theta) • irsPhaseLin s‖ ≤ 1 := by
            rw [norm_smul, irsPhaseLin_apply, Complex.norm_exp_I_mul_ofReal, one_mul]
            exact norm_irsPhaseLin_le_one s
          calc ‖irsElementChannel G hr amp omega s‖ *
                ‖Complex.exp (irsPhaseLin s theta) • irsPhaseLin s‖
              ≤ cElem * 1 := mul_le_mul (h_elem_norm s) h_lin (norm_nonneg _)
                (le_trans (norm_nonneg _) (h_elem_norm s))
            _ = cElem := mul_one _
      _ ≤ LH := by simp [LH]
  have h_lip : LipschitzWith (Real.toNNReal LH)
      (fun theta ↦ irsEffectiveChannel G hr hd amp theta omega) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (h_c2.differentiable (by decide)) fun theta ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal LH (by positivity)]
    exact h_fderiv_bd theta
  have h_grad_lip : ∀ theta₁ theta₂,
      ‖fderiv ℝ (fun θ ↦ irsEffectiveChannel G hr hd amp θ omega) theta₁ -
        fderiv ℝ (fun θ ↦ irsEffectiveChannel G hr hd amp θ omega) theta₂‖ ≤
        LH * ‖theta₁ - theta₂‖ := fun theta₁ theta₂ ↦ by
    rw [(hasFDerivAt_irsEffectiveChannel G hr hd amp theta₁ omega).fderiv,
      (hasFDerivAt_irsEffectiveChannel G hr hd amp theta₂ omega).fderiv, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h_s : ∀ s ∈ (Finset.univ : Finset (Fin S)),
        ‖((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
            (Complex.exp (irsPhaseLin s theta₁) • irsPhaseLin s) -
          ((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
            (Complex.exp (irsPhaseLin s theta₂) • irsPhaseLin s)‖ ≤
          cElem * ‖theta₁ - theta₂‖ := fun s _ ↦ by
      rw [← ContinuousLinearMap.comp_sub, ← sub_smul]
      refine (norm_smulRight_comp_le _ _).trans ?_
      have h_diff : ‖(Complex.exp (irsPhaseLin s theta₁) -
          Complex.exp (irsPhaseLin s theta₂)) • irsPhaseLin s‖ ≤ ‖theta₁ - theta₂‖ := by
        rw [norm_smul, irsPhaseLin_apply, irsPhaseLin_apply]
        have h1 := norm_exp_I_sub_le (theta₁ s) (theta₂ s)
        have h2 : |theta₁ s - theta₂ s| ≤ ‖theta₁ - theta₂‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (theta₁ - theta₂) s
        calc ‖Complex.exp (Complex.I * (theta₁ s : ℂ)) -
                Complex.exp (Complex.I * (theta₂ s : ℂ))‖ * ‖irsPhaseLin s‖
            ≤ ‖theta₁ - theta₂‖ * 1 :=
              mul_le_mul (h1.trans h2) (norm_irsPhaseLin_le_one s) (norm_nonneg _) (norm_nonneg _)
          _ = ‖theta₁ - theta₂‖ := mul_one _
      exact mul_le_mul (h_elem_norm s) h_diff (norm_nonneg _)
        (le_trans (norm_nonneg _) (h_elem_norm s))
    calc ∑ s : Fin S,
            ‖((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
                (Complex.exp (irsPhaseLin s theta₁) • irsPhaseLin s) -
              ((ContinuousLinearMap.id ℝ ℂ).smulRight (irsElementChannel G hr amp omega s)).comp
                (Complex.exp (irsPhaseLin s theta₂) • irsPhaseLin s)‖
        ≤ ∑ _s : Fin S, cElem * ‖theta₁ - theta₂‖ := Finset.sum_le_sum h_s
      _ ≤ LH * ‖theta₁ - theta₂‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, LH]
          nlinarith [norm_nonneg (theta₁ - theta₂)]
  exact ⟨h_c2, h_norm, h_lip, h_grad_lip⟩

/-! ### Łojasiewicz Inequality for Orthogonal Two-User MISO Channels -/

private lemma norm_sq_inner_complex (a b : ℂ) :
    ‖inner ℂ a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [RCLike.inner_apply, norm_mul, Complex.norm_conj, mul_comm ‖b‖ ‖a‖, mul_pow]

private lemma diag2_norm_sq_precoder (W : PrecoderSpace 2 2) :
    ‖W‖ ^ 2 = ‖W (0, 0)‖ ^ 2 + ‖W (1, 0)‖ ^ 2 + ‖W (0, 1)‖ ^ 2 + ‖W (1, 1)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

private lemma diag2_sinr_zero {H : PrecoderSpace 2 2} (h01 : H (0, 1) = 0)
    (W : PrecoderSpace 2 2) :
    1 + sinr (fun _ ↦ 1) 0 W H =
      (1 + ‖H (0, 0)‖ ^ 2 * (‖W (0, 0)‖ ^ 2 + ‖W (1, 0)‖ ^ 2)) /
        (1 + ‖H (0, 0)‖ ^ 2 * ‖W (1, 0)‖ ^ 2) := by
  rw [sinr_def]
  have h_er : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have h_in : ∀ j : Fin 2,
      ‖inner ℂ (receiverVec H 0) (receiverVec W j)‖ ^ 2 =
        ‖H (0, 0)‖ ^ 2 * ‖W (j, 0)‖ ^ 2 := fun j ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, receiverVec_apply, h01, inner_zero_left,
      add_zero, norm_sq_inner_complex]
  rw [h_er, Finset.sum_singleton, h_in 0, h_in 1]
  have h_den : 1 + ‖H (0, 0)‖ ^ 2 * ‖W (1, 0)‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma diag2_sinr_one {H : PrecoderSpace 2 2} (h10 : H (1, 0) = 0)
    (W : PrecoderSpace 2 2) :
    1 + sinr (fun _ ↦ 1) 1 W H =
      (1 + ‖H (1, 1)‖ ^ 2 * (‖W (1, 1)‖ ^ 2 + ‖W (0, 1)‖ ^ 2)) /
        (1 + ‖H (1, 1)‖ ^ 2 * ‖W (0, 1)‖ ^ 2) := by
  rw [sinr_def]
  have h_er : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  have h_in : ∀ j : Fin 2,
      ‖inner ℂ (receiverVec H 1) (receiverVec W j)‖ ^ 2 =
        ‖H (1, 1)‖ ^ 2 * ‖W (j, 1)‖ ^ 2 := fun j ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, receiverVec_apply, h10, inner_zero_left,
      zero_add, norm_sq_inner_complex]
  rw [h_er, Finset.sum_singleton, h_in 1, h_in 0]
  have h_den : 1 + ‖H (1, 1)‖ ^ 2 * ‖W (0, 1)‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma diag2_weightedSumrate_eq {H : PrecoderSpace 2 2}
    (h01 : H (0, 1) = 0) (h10 : H (1, 0) = 0) (W : PrecoderSpace 2 2) :
    Real.log 2 * weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) W H =
      Real.log ((1 + ‖H (0, 0)‖ ^ 2 * (‖W (0, 0)‖ ^ 2 + ‖W (1, 0)‖ ^ 2)) *
          (1 + ‖H (1, 1)‖ ^ 2 * (‖W (1, 1)‖ ^ 2 + ‖W (0, 1)‖ ^ 2))) -
        Real.log ((1 + ‖H (0, 0)‖ ^ 2 * ‖W (1, 0)‖ ^ 2) *
          (1 + ‖H (1, 1)‖ ^ 2 * ‖W (0, 1)‖ ^ 2)) := by
  rw [weightedSumrate_def, Fin.sum_univ_two]
  simp only [one_mul]
  rw [← add_div, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
    diag2_sinr_zero h01 W, diag2_sinr_one h10 W]
  set N₀ := 1 + ‖H (0, 0)‖ ^ 2 * (‖W (0, 0)‖ ^ 2 + ‖W (1, 0)‖ ^ 2)
  set D₀ := 1 + ‖H (0, 0)‖ ^ 2 * ‖W (1, 0)‖ ^ 2
  set N₁ := 1 + ‖H (1, 1)‖ ^ 2 * (‖W (1, 1)‖ ^ 2 + ‖W (0, 1)‖ ^ 2)
  set D₁ := 1 + ‖H (1, 1)‖ ^ 2 * ‖W (0, 1)‖ ^ 2
  have hN₀ : 0 < N₀ := by positivity
  have hD₀ : 0 < D₀ := by positivity
  have hN₁ : 0 < N₁ := by positivity
  have hD₁ : 0 < D₁ := by positivity
  rw [← Real.log_mul (div_pos hN₀ hD₀).ne' (div_pos hN₁ hD₁).ne', div_mul_div_comm,
    Real.log_div (mul_pos hN₀ hN₁).ne' (mul_pos hD₀ hD₁).ne']

private lemma diag2_waterfilling_powers_bounds {g₀ g₁ : ℝ}
    (h0_lo : 5 ≤ g₀) (h0_hi : g₀ ≤ 13) (h1_lo : 5 ≤ g₁) (h1_hi : g₁ ≤ 13) :
    let p₀ := (1 + 1 / g₁ - 1 / g₀) / 2
    let p₁ := (1 + 1 / g₀ - 1 / g₁) / 2
    (1 : ℝ) / 4 ≤ p₀ ∧ (1 : ℝ) / 4 ≤ p₁ ∧ p₀ + p₁ = 1 ∧
      (1 + g₀ * p₀) * (1 + g₁ * p₁) = (g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁) ∧
      (g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁) ≤ 400 := by
  intro p₀ p₁
  have hg₀ : 0 < g₀ := by linarith
  have hg₁ : 0 < g₁ := by linarith
  have h_inv0_lo : (1 : ℝ) / 13 ≤ 1 / g₀ := one_div_le_one_div_of_le hg₀ h0_hi
  have h_inv0_hi : 1 / g₀ ≤ (1 : ℝ) / 5 := one_div_le_one_div_of_le (by norm_num) h0_lo
  have h_inv1_lo : (1 : ℝ) / 13 ≤ 1 / g₁ := one_div_le_one_div_of_le hg₁ h1_hi
  have h_inv1_hi : 1 / g₁ ≤ (1 : ℝ) / 5 := one_div_le_one_div_of_le (by norm_num) h1_lo
  have hp₀ : (1 : ℝ) / 4 ≤ p₀ := by dsimp [p₀]; linarith
  have hp₁ : (1 : ℝ) / 4 ≤ p₁ := by dsimp [p₁]; linarith
  have h_sum : p₀ + p₁ = 1 := by dsimp [p₀, p₁]; ring
  have h_prod : (1 + g₀ * p₀) * (1 + g₁ * p₁) = (g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁) := by
    dsimp [p₀, p₁]
    field_simp
    ring
  have h_ub : (g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁) ≤ 400 := by
    have h_nn : 0 ≤ g₀ * g₁ + g₀ + g₁ := by positivity
    have h_num : g₀ * g₁ + g₀ + g₁ ≤ 195 := by nlinarith
    have h_sq : (g₀ * g₁ + g₀ + g₁) ^ 2 ≤ 195 ^ 2 := by nlinarith
    have h_den : (100 : ℝ) ≤ 4 * g₀ * g₁ := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨hp₀, hp₁, h_sum, h_prod, h_ub⟩

private lemma diag2_waterfilling_identity {g₀ g₁ P₀ P₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    let p₀ := (1 + 1 / g₁ - 1 / g₀) / 2
    let p₁ := (1 + 1 / g₀ - 1 / g₁) / 2
    (1 + g₀ * p₀) * (1 + g₁ * p₁) - (1 + g₀ * P₀) * (1 + g₁ * P₁) =
      (1 / 2) * (g₀ * g₁ * ((P₀ - p₀) ^ 2 + (P₁ - p₁) ^ 2) +
        g₀ * g₁ * (1 - (P₀ + P₁)) * (P₀ + P₁) + (g₀ + g₁) * (1 - (P₀ + P₁))) := by
  intro p₀ p₁
  dsimp [p₀, p₁]
  field_simp
  ring

private lemma log_sub_log_ge_of_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (B - A) / B ≤ Real.log B - Real.log A := by
  have hB : 0 < B := hA.trans_le hAB
  rw [← Real.log_div hB.ne' hA.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hB hA)
  rw [inv_div] at h1
  have h_eq : 1 - A / B = (B - A) / B := by field_simp
  linarith

private lemma exists_complex_norm_sq_eq_and_dist_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ∃ u : ℂ, ‖u‖ ^ 2 = r ∧ ‖z - u‖ ^ 2 = (‖z‖ - Real.sqrt r) ^ 2 := by
  by_cases hz : z = 0
  · refine ⟨(Real.sqrt r : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr]
    · rw [hz, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg r), norm_zero, zero_sub, neg_sq, Real.sq_sqrt hr]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨(Real.sqrt r / ‖z‖) • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg r) hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne', Real.sq_sqrt hr]
    · have h_sub : z - (Real.sqrt r / ‖z‖) • z = (1 - Real.sqrt r / ‖z‖) • z := by
        rw [sub_smul, one_smul]
      have h_abs : |1 - Real.sqrt r / ‖z‖| * ‖z‖ = |‖z‖ - Real.sqrt r| := by
        calc |1 - Real.sqrt r / ‖z‖| * ‖z‖
            = |1 - Real.sqrt r / ‖z‖| * |‖z‖| := by rw [abs_of_pos hz_pos]
          _ = |(1 - Real.sqrt r / ‖z‖) * ‖z‖| := (abs_mul _ _).symm
          _ = |‖z‖ - Real.sqrt r| := by rw [sub_mul, div_mul_cancel₀ _ hz_pos.ne', one_mul]
      rw [h_sub, norm_smul, Real.norm_eq_abs, h_abs, sq_abs]

/-- Explicit waterfilling optimal precoder $\mathbf{W}^*(\mathbf{H}) \in \mathbb{C}^{2 \times 2}$
for a decoupled two-user diagonal MISO channel $\mathbf{H}$ under unit power budget $P = 1$
and unit weights and noise variances. -/
@[expose]
noncomputable def diag2OptPrecoder (H : PrecoderSpace 2 2) : PrecoderSpace 2 2 :=
  let g₀ := ‖H (0, 0)‖ ^ 2
  let g₁ := ‖H (1, 1)‖ ^ 2
  let p₀ := (1 + 1 / g₁ - 1 / g₀) / 2
  let p₁ := (1 + 1 / g₀ - 1 / g₁) / 2
  WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦
    if p = (0, 0) then (Real.sqrt p₀ : ℂ)
    else if p = (1, 1) then (Real.sqrt p₁ : ℂ)
    else 0)

private lemma diag2OptPrecoder_zero_zero (H : PrecoderSpace 2 2) :
    diag2OptPrecoder H (0, 0) =
      (Real.sqrt ((1 + 1 / ‖H (1, 1)‖ ^ 2 - 1 / ‖H (0, 0)‖ ^ 2) / 2) : ℂ) := by
  simp [diag2OptPrecoder]

private lemma diag2OptPrecoder_one_one (H : PrecoderSpace 2 2) :
    diag2OptPrecoder H (1, 1) =
      (Real.sqrt ((1 + 1 / ‖H (0, 0)‖ ^ 2 - 1 / ‖H (1, 1)‖ ^ 2) / 2) : ℂ) := by
  simp [diag2OptPrecoder]

private lemma diag2OptPrecoder_zero_one (H : PrecoderSpace 2 2) :
    diag2OptPrecoder H (0, 1) = 0 := by
  simp [diag2OptPrecoder]

private lemma diag2OptPrecoder_one_zero (H : PrecoderSpace 2 2) :
    diag2OptPrecoder H (1, 0) = 0 := by
  simp [diag2OptPrecoder]

/-- Measurability of the waterfilling precoder map `diag2OptPrecoder`. -/
theorem measurable_diag2OptPrecoder : Measurable diag2OptPrecoder := by
  refine ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin 2 × Fin 2)).symm.continuous.measurable).comp ?_
  rw [measurable_pi_iff]
  intro p
  have hg₀ : Measurable (fun H : PrecoderSpace 2 2 ↦ ‖H (0, 0)‖ ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) ((0, 0) : Fin 2 × Fin 2)).continuous.norm.pow 2).measurable
  have hg₁ : Measurable (fun H : PrecoderSpace 2 2 ↦ ‖H (1, 1)‖ ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) ((1, 1) : Fin 2 × Fin 2)).continuous.norm.pow 2).measurable
  have hp₀ : Measurable (fun H : PrecoderSpace 2 2 ↦
      (1 + 1 / ‖H (1, 1)‖ ^ 2 - 1 / ‖H (0, 0)‖ ^ 2) / 2) :=
    ((measurable_const.add (measurable_const.div hg₁)).sub
      (measurable_const.div hg₀)).div_const 2
  have hp₁ : Measurable (fun H : PrecoderSpace 2 2 ↦
      (1 + 1 / ‖H (0, 0)‖ ^ 2 - 1 / ‖H (1, 1)‖ ^ 2) / 2) :=
    ((measurable_const.add (measurable_const.div hg₀)).sub
      (measurable_const.div hg₁)).div_const 2
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hp₀)
  · exact measurable_const
  · exact measurable_const
  · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hp₁)

private lemma diag2OptPrecoder_norm_sq {H : PrecoderSpace 2 2}
    (h0_lo : 5 ≤ ‖H (0, 0)‖ ^ 2) (h0_hi : ‖H (0, 0)‖ ^ 2 ≤ 13)
    (h1_lo : 5 ≤ ‖H (1, 1)‖ ^ 2) (h1_hi : ‖H (1, 1)‖ ^ 2 ≤ 13) :
    ‖diag2OptPrecoder H (0, 0)‖ ^ 2 =
        (1 + 1 / ‖H (1, 1)‖ ^ 2 - 1 / ‖H (0, 0)‖ ^ 2) / 2 ∧
      ‖diag2OptPrecoder H (1, 1)‖ ^ 2 =
        (1 + 1 / ‖H (0, 0)‖ ^ 2 - 1 / ‖H (1, 1)‖ ^ 2) / 2 := by
  obtain ⟨hp₀, hp₁, _, _, _⟩ := diag2_waterfilling_powers_bounds h0_lo h0_hi h1_lo h1_hi
  refine ⟨?_, ?_⟩
  · rw [diag2OptPrecoder_zero_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  · rw [diag2OptPrecoder_one_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]

/-- Unit-power feasibility of `diag2OptPrecoder` on well-conditioned diagonal channels. -/
theorem diag2OptPrecoder_mem_feasiblePrecoders {H : PrecoderSpace 2 2}
    (h0_lo : 5 ≤ ‖H (0, 0)‖ ^ 2) (h0_hi : ‖H (0, 0)‖ ^ 2 ≤ 13)
    (h1_lo : 5 ≤ ‖H (1, 1)‖ ^ 2) (h1_hi : ‖H (1, 1)‖ ^ 2 ≤ 13) :
    diag2OptPrecoder H ∈ feasiblePrecoders 2 2 1 := by
  obtain ⟨_, _, hsum, _, _⟩ := diag2_waterfilling_powers_bounds h0_lo h0_hi h1_lo h1_hi
  obtain ⟨hn0, hn1⟩ := diag2OptPrecoder_norm_sq h0_lo h0_hi h1_lo h1_hi
  rw [mem_feasiblePrecoders_iff, diag2_norm_sq_precoder, hn0, hn1, diag2OptPrecoder_one_zero,
    diag2OptPrecoder_zero_one, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, add_zero, hsum]

private lemma log_one_add_mul_ge {g q : ℝ}
    (hg_lo : 5 ≤ g) (hg_hi : g ≤ 13) (hq_nn : 0 ≤ q) (hq_le : q ≤ 1) :
    (5 / 14 : ℝ) * q ≤ Real.log (1 + g * q) := by
  have h_gq_nn : 0 ≤ g * q := by positivity
  have h1 := log_sub_log_ge_of_le (A := 1) (B := 1 + g * q) zero_lt_one (by linarith only [h_gq_nn])
  rw [Real.log_one, sub_zero, add_sub_cancel_left] at h1
  have h2 : (5 / 14 : ℝ) * q ≤ g * q / (1 + g * q) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_5q : 5 * q ≤ g * q := by nlinarith only [hg_lo, hq_nn]
    have h_14 : 1 + g * q ≤ 14 := by nlinarith only [hg_hi, hq_nn, hq_le]
    nlinarith only [h_5q, h_14, hq_nn]
  exact h2.trans h1

private lemma diag2_real_log_bound {g₀ g₁ p₀ q₀ q₁ p₁ : ℝ}
    (h0_lo : 5 ≤ g₀) (h0_hi : g₀ ≤ 13) (h1_lo : 5 ≤ g₁) (h1_hi : g₁ ≤ 13)
    (hp0 : 0 ≤ p₀) (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hp1 : 0 ≤ p₁)
    (h_sum : p₀ + q₀ + q₁ + p₁ ≤ 1) :
    let P₀ := p₀ + q₀
    let P₁ := p₁ + q₁
    let p₀Star := (1 + 1 / g₁ - 1 / g₀) / 2
    let p₁Star := (1 + 1 / g₀ - 1 / g₁) / 2
    let optLog := Real.log ((g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁))
    let curLog := Real.log ((1 + g₀ * P₀) * (1 + g₁ * P₁)) -
      Real.log ((1 + g₀ * q₀) * (1 + g₁ * q₁))
    curLog ≤ optLog ∧
      (1 / 32 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) +
        (5 / 14 : ℝ) * (q₀ + q₁) ≤ optLog - curLog := by
  intro P₀ P₁ p₀Star p₁Star optLog curLog
  have hg₀ : 0 < g₀ := by linarith only [h0_lo]
  have hg₁ : 0 < g₁ := by linarith only [h1_lo]
  obtain ⟨_, _, _, hprod_eq, hprod_ub⟩ :=
    diag2_waterfilling_powers_bounds h0_lo h0_hi h1_lo h1_hi
  have hP₀_nn : 0 ≤ P₀ := by dsimp [P₀]; linarith only [hp0, hq0]
  have hP₁_nn : 0 ≤ P₁ := by dsimp [P₁]; linarith only [hp1, hq1]
  have hP_sum : P₀ + P₁ ≤ 1 := by dsimp [P₀, P₁]; linarith only [h_sum]
  set A := (1 + g₀ * P₀) * (1 + g₁ * P₁)
  set B := (1 + g₀ * p₀Star) * (1 + g₁ * p₁Star)
  have hA_pos : 0 < A := by positivity
  have h_diff_lb : (25 / 2 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) ≤ B - A := by
    have hid := diag2_waterfilling_identity (P₀ := P₀) (P₁ := P₁) hg₀ hg₁
    have h_g01 : (25 : ℝ) ≤ g₀ * g₁ := by nlinarith only [h0_lo, h1_lo]
    dsimp [p₀Star, p₁Star] at *
    have h_quad : (25 / 2 : ℝ) * ((P₀ - (1 + 1 / g₁ - 1 / g₀) / 2) ^ 2 +
        (P₁ - (1 + 1 / g₀ - 1 / g₁) / 2) ^ 2) ≤
        (1 / 2) * (g₀ * g₁ * ((P₀ - (1 + 1 / g₁ - 1 / g₀) / 2) ^ 2 +
          (P₁ - (1 + 1 / g₀ - 1 / g₁) / 2) ^ 2)) := by
      nlinarith only [h_g01, sq_nonneg (P₀ - (1 + 1 / g₁ - 1 / g₀) / 2),
        sq_nonneg (P₁ - (1 + 1 / g₀ - 1 / g₁) / 2)]
    have h_1mP : 0 ≤ 1 - (P₀ + P₁) := by linarith only [hP_sum]
    have h_PP : 0 ≤ P₀ + P₁ := by linarith only [hP₀_nn, hP₁_nn]
    have h_rem1 : 0 ≤ g₀ * g₁ * (1 - (P₀ + P₁)) * (P₀ + P₁) := by positivity
    have h_rem2 : 0 ≤ (g₀ + g₁) * (1 - (P₀ + P₁)) := by positivity
    dsimp [A, B]
    rw [hid]
    linarith only [h_quad, h_rem1, h_rem2]
  have h_quad_nn : 0 ≤ (25 / 2 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) := by positivity
  have hAB : A ≤ B := by linarith only [h_diff_lb, h_quad_nn]
  have hB_ub : B ≤ 400 := by rw [hprod_eq]; exact hprod_ub
  have h_log_main : (1 / 32 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) ≤
      Real.log B - Real.log A := by
    have h1 := log_sub_log_ge_of_le hA_pos hAB
    have hB_pos : 0 < B := hA_pos.trans_le hAB
    have h2 : (25 / 2 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) / 400 ≤ (B - A) / B := by
      rw [div_le_div_iff₀ (by norm_num) hB_pos]
      nlinarith only [h_diff_lb, hB_ub, h_quad_nn]
    linarith only [h1, h2]
  have hq0_le : q₀ ≤ 1 := by linarith only [hp0, hq1, hp1, h_sum]
  have hq1_le : q₁ ≤ 1 := by linarith only [hp0, hq0, hp1, h_sum]
  have h_log_q0 : (5 / 14 : ℝ) * q₀ ≤ Real.log (1 + g₀ * q₀) :=
    log_one_add_mul_ge h0_lo h0_hi hq0 hq0_le
  have h_log_q1 : (5 / 14 : ℝ) * q₁ ≤ Real.log (1 + g₁ * q₁) :=
    log_one_add_mul_ge h1_lo h1_hi hq1 hq1_le
  have h_split : optLog - curLog =
      (Real.log B - Real.log A) + Real.log (1 + g₀ * q₀) + Real.log (1 + g₁ * q₁) := by
    dsimp [optLog, curLog]
    rw [hprod_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  have h_nonneg : 0 ≤ (1 / 32 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) +
      (5 / 14 : ℝ) * (q₀ + q₁) := by positivity
  have h_gap : (1 / 32 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) +
      (5 / 14 : ℝ) * (q₀ + q₁) ≤ optLog - curLog := by
    linarith only [h_split, h_log_main, h_log_q0, h_log_q1]
  exact ⟨by linarith only [h_gap, h_nonneg], h_gap⟩

private lemma diag2_precoder_optimality {H : PrecoderSpace 2 2}
    (h01 : H (0, 1) = 0) (h10 : H (1, 0) = 0)
    (h0_lo : 5 ≤ ‖H (0, 0)‖ ^ 2) (h0_hi : ‖H (0, 0)‖ ^ 2 ≤ 13)
    (h1_lo : 5 ≤ ‖H (1, 1)‖ ^ 2) (h1_hi : ‖H (1, 1)‖ ^ 2 ≤ 13)
    {Wstar : PrecoderSpace 2 2}
    (h00 : ‖Wstar (0, 0)‖ ^ 2 = (1 + 1 / ‖H (1, 1)‖ ^ 2 - 1 / ‖H (0, 0)‖ ^ 2) / 2)
    (h11 : ‖Wstar (1, 1)‖ ^ 2 = (1 + 1 / ‖H (0, 0)‖ ^ 2 - 1 / ‖H (1, 1)‖ ^ 2) / 2)
    (h01_w : Wstar (0, 1) = 0) (h10_w : Wstar (1, 0) = 0) :
    Wstar ∈ secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H ∧
      Real.log 2 * weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) Wstar H =
        Real.log ((‖H (0, 0)‖ ^ 2 * ‖H (1, 1)‖ ^ 2 + ‖H (0, 0)‖ ^ 2 + ‖H (1, 1)‖ ^ 2) ^ 2 /
          (4 * ‖H (0, 0)‖ ^ 2 * ‖H (1, 1)‖ ^ 2)) := by
  set g₀ := ‖H (0, 0)‖ ^ 2
  set g₁ := ‖H (1, 1)‖ ^ 2
  obtain ⟨_, _, hsum, hprod_eq, _⟩ :=
    diag2_waterfilling_powers_bounds h0_lo h0_hi h1_lo h1_hi
  have hWstar_mem : Wstar ∈ feasiblePrecoders 2 2 1 := by
    rw [mem_feasiblePrecoders_iff, diag2_norm_sq_precoder, h00, h11, h01_w, h10_w, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, add_zero, hsum]
  have hWstar_val : Real.log 2 * weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) Wstar H =
      Real.log ((g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁)) := by
    rw [diag2_weightedSumrate_eq h01 h10 Wstar, h00, h11, h01_w, h10_w]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, mul_one, Real.log_one,
      sub_zero]
    rw [hprod_eq]
  refine ⟨mem_secondStageArgmax_iff.mpr ⟨hWstar_mem, fun W hW ↦ ?_⟩, hWstar_val⟩
  have hW_sq : ‖W (0, 0)‖ ^ 2 + ‖W (1, 0)‖ ^ 2 + ‖W (0, 1)‖ ^ 2 + ‖W (1, 1)‖ ^ 2 ≤ 1 := by
    simpa [diag2_norm_sq_precoder] using mem_feasiblePrecoders_iff.mp hW
  have h_le := (diag2_real_log_bound h0_lo h0_hi h1_lo h1_hi (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) hW_sq).1
  rw [← diag2_weightedSumrate_eq h01 h10 W, ← hWstar_val] at h_le
  exact le_of_mul_le_mul_left h_le (Real.log_pos (by norm_num))

/-- Optimality of `diag2OptPrecoder H` for the second-stage problem on decoupled two-user
channels. -/
theorem diag2OptPrecoder_mem_secondStageArgmax {H : PrecoderSpace 2 2}
    (h01 : H (0, 1) = 0) (h10 : H (1, 0) = 0)
    (h0_lo : 5 ≤ ‖H (0, 0)‖ ^ 2) (h0_hi : ‖H (0, 0)‖ ^ 2 ≤ 13)
    (h1_lo : 5 ≤ ‖H (1, 1)‖ ^ 2) (h1_hi : ‖H (1, 1)‖ ^ 2 ≤ 13) :
    diag2OptPrecoder H ∈ secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H := by
  obtain ⟨hn0, hn1⟩ := diag2OptPrecoder_norm_sq h0_lo h0_hi h1_lo h1_hi
  exact (diag2_precoder_optimality h01 h10 h0_lo h0_hi h1_lo h1_hi hn0 hn1
    (diag2OptPrecoder_zero_one H) (diag2OptPrecoder_one_zero H)).1

/-- Exact closed-form second-stage optimal sumrate on decoupled two-user channels. -/
theorem secondStageVal_diag2_eq {H : PrecoderSpace 2 2}
    (h01 : H (0, 1) = 0) (h10 : H (1, 0) = 0)
    (h0_lo : 5 ≤ ‖H (0, 0)‖ ^ 2) (h0_hi : ‖H (0, 0)‖ ^ 2 ≤ 13)
    (h1_lo : 5 ≤ ‖H (1, 1)‖ ^ 2) (h1_hi : ‖H (1, 1)‖ ^ 2 ≤ 13) :
    let g₀ := ‖H (0, 0)‖ ^ 2
    let g₁ := ‖H (1, 1)‖ ^ 2
    secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H =
      Real.log ((g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁)) / Real.log 2 := by
  dsimp only
  obtain ⟨hn0, hn1⟩ := diag2OptPrecoder_norm_sq h0_lo h0_hi h1_lo h1_hi
  have hopt := diag2_precoder_optimality (Wstar := diag2OptPrecoder H)
    h01 h10 h0_lo h0_hi h1_lo h1_hi hn0 hn1
    (diag2OptPrecoder_zero_one H) (diag2OptPrecoder_one_zero H)
  obtain ⟨hmem, hmax⟩ := mem_secondStageArgmax_iff.mp hopt.1
  have hval : secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H =
      weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) (diag2OptPrecoder H) H := by
    rw [secondStageVal_def]
    refine le_antisymm (csSup_le ⟨_, ⟨_, hmem, rfl⟩⟩ ?_) (le_csSup ?_ ⟨_, hmem, rfl⟩)
    · rintro _ ⟨W, hW, rfl⟩
      exact hmax hW
    · exact ⟨weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) (diag2OptPrecoder H) H,
        by rintro _ ⟨W, hW, rfl⟩; exact hmax hW⟩
  rw [hval, ← hopt.2, mul_div_cancel_left₀ _ (Real.log_pos (by norm_num)).ne']

/-- Strict positivity of the second-stage optimal sumrate on decoupled two-user channels. -/
theorem secondStageVal_diag2_pos {H : PrecoderSpace 2 2}
    (h01 : H (0, 1) = 0) (h10 : H (1, 0) = 0)
    (h0_lo : 5 ≤ ‖H (0, 0)‖ ^ 2) (h0_hi : ‖H (0, 0)‖ ^ 2 ≤ 13)
    (h1_lo : 5 ≤ ‖H (1, 1)‖ ^ 2) (h1_hi : ‖H (1, 1)‖ ^ 2 ≤ 13) :
    0 < secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H := by
  rw [secondStageVal_diag2_eq h01 h10 h0_lo h0_hi h1_lo h1_hi]
  set g₀ := ‖H (0, 0)‖ ^ 2
  set g₁ := ‖H (1, 1)‖ ^ 2
  have hg₀_nn : 0 ≤ g₀ := by linarith only [h0_lo]
  have hg₁_nn : 0 ≤ g₁ := by linarith only [h1_lo]
  have h_gt : 1 < (g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁) := by
    rw [one_lt_div (by positivity)]
    have h1 : 35 ≤ g₀ * g₁ + g₀ + g₁ := by nlinarith only [h0_lo, h1_lo]
    have h2 : (g₀ * g₁ + g₀ + g₁) ^ 2 ≥ 1225 := by nlinarith only [h1]
    have h3 : 4 * g₀ * g₁ ≤ 676 := by nlinarith only [h0_hi, h1_hi, hg₀_nn, hg₁_nn]
    linarith only [h2, h3]
  exact div_pos (Real.log_pos h_gt) (Real.log_pos (by norm_num))

/-- Strict monotonicity of the decoupled two-user optimal sumrate in the first channel gain. -/
theorem secondStageVal_diag2_strictMono_left {H₁ H₂ : PrecoderSpace 2 2}
    (h1_01 : H₁ (0, 1) = 0) (h1_10 : H₁ (1, 0) = 0)
    (h1_0_lo : 5 ≤ ‖H₁ (0, 0)‖ ^ 2) (h1_0_hi : ‖H₁ (0, 0)‖ ^ 2 ≤ 13)
    (h1_1_lo : 5 ≤ ‖H₁ (1, 1)‖ ^ 2) (h1_1_hi : ‖H₁ (1, 1)‖ ^ 2 ≤ 13)
    (h2_01 : H₂ (0, 1) = 0) (h2_10 : H₂ (1, 0) = 0)
    (h2_0_lo : 5 ≤ ‖H₂ (0, 0)‖ ^ 2) (h2_0_hi : ‖H₂ (0, 0)‖ ^ 2 ≤ 13)
    (h2_1_lo : 5 ≤ ‖H₂ (1, 1)‖ ^ 2) (h2_1_hi : ‖H₂ (1, 1)‖ ^ 2 ≤ 13)
    (hlt : ‖H₁ (0, 0)‖ ^ 2 < ‖H₂ (0, 0)‖ ^ 2)
    (heq : ‖H₁ (1, 1)‖ ^ 2 = ‖H₂ (1, 1)‖ ^ 2) :
    secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H₁ <
      secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H₂ := by
  rw [secondStageVal_diag2_eq h1_01 h1_10 h1_0_lo h1_0_hi h1_1_lo h1_1_hi,
    secondStageVal_diag2_eq h2_01 h2_10 h2_0_lo h2_0_hi h2_1_lo h2_1_hi, ← heq]
  set a := ‖H₁ (0, 0)‖ ^ 2
  set b := ‖H₂ (0, 0)‖ ^ 2
  set c := ‖H₁ (1, 1)‖ ^ 2
  have ha : 0 < a := by linarith only [h1_0_lo]
  have hb : 0 < b := by linarith only [h2_0_lo]
  have hc : 0 < c := by linarith only [h1_1_lo]
  have h_pos1 : 0 < (a * c + a + c) ^ 2 / (4 * a * c) := by positivity
  have h_lt_rat : (a * c + a + c) ^ 2 / (4 * a * c) < (b * c + b + c) ^ 2 / (4 * b * c) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h_fac : (b * c + b + c) ^ 2 * (4 * a * c) - (a * c + a + c) ^ 2 * (4 * b * c) =
        4 * c * (b - a) * (a * b * (c + 1) ^ 2 - c ^ 2) := by ring
    have h_ba : 0 < b - a := by linarith only [hlt]
    have h_ab : 25 ≤ a * b := by nlinarith only [h1_0_lo, h2_0_lo]
    have h_mul : 25 * (c + 1) ^ 2 ≤ a * b * (c + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right h_ab (sq_nonneg (c + 1))
    have h_poly : 0 < a * b * (c + 1) ^ 2 - c ^ 2 := by
      nlinarith only [h_mul, hc]
    have h_prod : 0 < 4 * c * (b - a) * (a * b * (c + 1) ^ 2 - c ^ 2) := by positivity
    linarith only [h_fac, h_prod]
  exact div_lt_div_of_pos_right (Real.log_lt_log h_pos1 h_lt_rat) (Real.log_pos (by norm_num))

private lemma diag2_coord_diff_sq_le {x q p : ℝ}
    (hx : 0 ≤ x) (hp : (1 : ℝ) / 4 ≤ p) (hq_nn : 0 ≤ q) (hq_le : q ≤ 1) :
    (x - Real.sqrt p) ^ 2 ≤ 8 * ((x ^ 2 + q - p) ^ 2) + 8 * q := by
  have hp_nn : 0 ≤ p := by linarith only [hp]
  have h_sqrt : (1 : ℝ) / 2 ≤ Real.sqrt p := by
    have h_le : Real.sqrt ((1 : ℝ) / 4) ≤ Real.sqrt p := Real.sqrt_le_sqrt hp
    have h14 : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [h_le, h14]
  have h_ab : (1 : ℝ) / 2 ≤ x + Real.sqrt p := by linarith only [hx, h_sqrt]
  have h_fac : (x - Real.sqrt p) * (x + Real.sqrt p) = x ^ 2 - p := by
    have hsq := Real.sq_sqrt hp_nn
    nlinarith only [hsq]
  have h_4 : (x - Real.sqrt p) ^ 2 ≤ 4 * (x ^ 2 - p) ^ 2 := by
    have h_sq_fac : (x - Real.sqrt p) ^ 2 * (x + Real.sqrt p) ^ 2 = (x ^ 2 - p) ^ 2 := by
      rw [← mul_pow, h_fac]
    have h_den_sq : (1 : ℝ) / 4 ≤ (x + Real.sqrt p) ^ 2 := by nlinarith only [h_ab]
    nlinarith only [h_sq_fac, h_den_sq, sq_nonneg (x - Real.sqrt p)]
  have h_8 : 4 * (x ^ 2 - p) ^ 2 ≤ 8 * ((x ^ 2 + q - p) ^ 2) + 8 * q ^ 2 := by
    nlinarith only [sq_nonneg ((x ^ 2 + q - p) + q)]
  have hq_sq : q ^ 2 ≤ q := by nlinarith only [hq_nn, hq_le]
  linarith only [h_4, h_8, hq_sq]

/-- Explicit Łojasiewicz error bound ($\xi = 1/2$, $C = 16$) for the second-stage weighted
sumrate problem on decoupled two-user channels. -/
theorem diag2_lojasiewicz_inequality {H : PrecoderSpace 2 2}
    (h01 : H (0, 1) = 0) (h10 : H (1, 0) = 0)
    (h0_lo : 5 ≤ ‖H (0, 0)‖ ^ 2) (h0_hi : ‖H (0, 0)‖ ^ 2 ≤ 13)
    (h1_lo : 5 ≤ ‖H (1, 1)‖ ^ 2) (h1_hi : ‖H (1, 1)‖ ^ 2 ≤ 13)
    {W : PrecoderSpace 2 2} (hW : W ∈ feasiblePrecoders 2 2 1) :
    Metric.infDist W (secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H) ≤
      16 * (secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H -
        weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) W H) ^ ((1 : ℝ) / 2) := by
  set g₀ := ‖H (0, 0)‖ ^ 2
  set g₁ := ‖H (1, 1)‖ ^ 2
  set p₀Star := (1 + 1 / g₁ - 1 / g₀) / 2
  set p₁Star := (1 + 1 / g₀ - 1 / g₁) / 2
  obtain ⟨hp₀, hp₁, _, _, _⟩ :=
    diag2_waterfilling_powers_bounds h0_lo h0_hi h1_lo h1_hi
  have hp₀_nn : 0 ≤ p₀Star := by dsimp [p₀Star]; linarith only [hp₀]
  have hp₁_nn : 0 ≤ p₁Star := by dsimp [p₁Star]; linarith only [hp₁]
  obtain ⟨u₀, hu₀_sq, hu₀_dist⟩ := exists_complex_norm_sq_eq_and_dist_sq (z := W (0, 0)) hp₀_nn
  obtain ⟨u₁, hu₁_sq, hu₁_dist⟩ := exists_complex_norm_sq_eq_and_dist_sq (z := W (1, 1)) hp₁_nn
  let Wopt : PrecoderSpace 2 2 := WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦
    if p = (0, 0) then u₀ else if p = (1, 1) then u₁ else 0)
  have hWopt_arg : Wopt ∈ secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H :=
    (diag2_precoder_optimality h01 h10 h0_lo h0_hi h1_lo h1_hi hu₀_sq hu₁_sq rfl rfl).1
  have hW_sq : ‖W (0, 0)‖ ^ 2 + ‖W (1, 0)‖ ^ 2 + ‖W (0, 1)‖ ^ 2 + ‖W (1, 1)‖ ^ 2 ≤ 1 := by
    simpa [diag2_norm_sq_precoder] using mem_feasiblePrecoders_iff.mp hW
  set p₀ := ‖W (0, 0)‖ ^ 2
  set q₀ := ‖W (1, 0)‖ ^ 2
  set q₁ := ‖W (0, 1)‖ ^ 2
  set p₁ := ‖W (1, 1)‖ ^ 2
  set P₀ := p₀ + q₀
  set P₁ := p₁ + q₁
  have hp0_nn : 0 ≤ p₀ := sq_nonneg _
  have hq0_nn : 0 ≤ q₀ := sq_nonneg _
  have hq1_nn : 0 ≤ q₁ := sq_nonneg _
  have hp1_nn : 0 ≤ p₁ := sq_nonneg _
  have hq0_le : q₀ ≤ 1 := by linarith only [hp0_nn, hq1_nn, hp1_nn, hW_sq]
  have hq1_le : q₁ ≤ 1 := by linarith only [hp0_nn, hq0_nn, hp1_nn, hW_sq]
  have h_dist_sq : ‖W - Wopt‖ ^ 2 ≤
      8 * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) + 9 * (q₀ + q₁) := by
    have h_term0 := diag2_coord_diff_sq_le (norm_nonneg (W (0, 0))) hp₀ hq0_nn hq0_le
    have h_term1 := diag2_coord_diff_sq_le (norm_nonneg (W (1, 1))) hp₁ hq1_nn hq1_le
    have hW0 : (W - Wopt) (0, 0) = W (0, 0) - u₀ := by simp [Wopt]
    have hW1 : (W - Wopt) (1, 0) = W (1, 0) := by simp [Wopt]
    have hW2 : (W - Wopt) (0, 1) = W (0, 1) := by simp [Wopt]
    have hW3 : (W - Wopt) (1, 1) = W (1, 1) - u₁ := by simp [Wopt]
    rw [diag2_norm_sq_precoder, hW0, hW1, hW2, hW3, hu₀_dist, hu₁_dist]
    dsimp only [P₀, P₁, p₀, p₁, p₀Star, p₁Star]
    linarith only [h_term0, h_term1, hq0_nn, hq1_nn]
  have h_real := diag2_real_log_bound h0_lo h0_hi h1_lo h1_hi
    hp0_nn hq0_nn hq1_nn hp1_nn hW_sq
  set Δ := secondStageVal (fun _ ↦ 1) (fun _ ↦ 1) 1 H -
    weightedSumrate (fun _ ↦ 1) (fun _ ↦ 1) W H
  have h_log_eq : Real.log 2 * Δ =
      Real.log ((g₀ * g₁ + g₀ + g₁) ^ 2 / (4 * g₀ * g₁)) -
        (Real.log ((1 + g₀ * P₀) * (1 + g₁ * P₁)) -
          Real.log ((1 + g₀ * q₀) * (1 + g₁ * q₁))) := by
    dsimp [Δ, P₀, P₁, p₀, q₀, q₁, p₁, g₀, g₁]
    rw [mul_sub, secondStageVal_diag2_eq h01 h10 h0_lo h0_hi h1_lo h1_hi,
      mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
      diag2_weightedSumrate_eq h01 h10 W]
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [this]
  have hΔ_nn : 0 ≤ Δ := by
    have h_mul_nn : 0 ≤ Real.log 2 * Δ := by linarith only [h_log_eq, h_real.1]
    exact nonneg_of_mul_nonneg_right h_mul_nn h_log2_pos
  have h_mul_le : Real.log 2 * Δ ≤ Δ := by nlinarith only [h_log2_le, hΔ_nn]
  have h_gap_lb : (1 / 32 : ℝ) * ((P₀ - p₀Star) ^ 2 + (P₁ - p₁Star) ^ 2) +
      (5 / 14 : ℝ) * (q₀ + q₁) ≤ Δ := by
    dsimp only [P₀, P₁, p₀, q₀, q₁, p₁, p₀Star, p₁Star] at *
    linarith only [h_real.2, h_log_eq, h_mul_le]
  have h_inf_le : Metric.infDist W (secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H) ≤
      ‖W - Wopt‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hWopt_arg
  have h_inf_nn : 0 ≤ Metric.infDist W (secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H) :=
    Metric.infDist_nonneg
  have h_inf_sq : Metric.infDist W (secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H) ^ 2 ≤
      256 * Δ := by
    have h2 : Metric.infDist W (secondStageArgmax (fun _ ↦ 1) (fun _ ↦ 1) 1 H) ^ 2 ≤
        ‖W - Wopt‖ ^ 2 := by nlinarith only [h_inf_le, h_inf_nn]
    linarith only [h2, h_dist_sq, h_gap_lb, hq0_nn, hq1_nn]
  rw [← Real.sqrt_eq_rpow]
  have h_sq_rhs : (16 * Real.sqrt Δ) ^ 2 = 256 * Δ := by
    rw [mul_pow, Real.sq_sqrt hΔ_nn]
    norm_num
  have h_rhs_nn : 0 ≤ 16 * Real.sqrt Δ := by positivity
  nlinarith only [h_inf_sq, h_sq_rhs, h_inf_nn, h_rhs_nn]

/-- Verification of `HasLojasiewiczPropertyOn` with exponent $\xi = 1/2$ and constant factor
$C(\mathbf{H}) = 16 > 0$ for any stochastic channel family whose realizations on $\Theta$ are
decoupled two-user channels with diagonal gains in $[5, 13]$. -/
theorem hasLojasiewiczPropertyOn_of_diag_bounds {S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace 2 2)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (h_diag : ∀ theta ∈ Theta, ∀ᵐ omega,
      H theta omega (0, 1) = 0 ∧ H theta omega (1, 0) = 0 ∧
      5 ≤ ‖H theta omega (0, 0)‖ ^ 2 ∧ ‖H theta omega (0, 0)‖ ^ 2 ≤ 13 ∧
      5 ≤ ‖H theta omega (1, 1)‖ ^ 2 ∧ ‖H theta omega (1, 1)‖ ^ 2 ≤ 13) :
    HasLojasiewiczPropertyOn (fun _ ↦ 1) (fun _ ↦ 1) 1 H Theta (fun _ ↦ 16)
      ((1 : ℝ) / 2) := by
  refine ⟨by norm_num, fun theta htheta ↦ ?_⟩
  filter_upwards [h_diag theta htheta] with omega ⟨h01, h10, h0_lo, h0_hi, h1_lo, h1_hi⟩
  exact ⟨by norm_num, fun W hW ↦ diag2_lojasiewicz_inequality h01 h10 h0_lo h0_hi h1_lo h1_hi hW⟩

/-! ### Stochastic Diagonal IRS Channel and Non-Vacuous Setup -/

/-- Stochastic IRS-to-transmitter channel matrix $\mathbf{G}(\omega) \in \mathbb{C}^{2 \times 2}$
over $\Omega = \mathbb{R}^2$ for the non-degenerate diagonal IRS witness. -/
@[expose]
noncomputable def stochasticDiagG (omega : EuclideanSpace ℝ (Fin 2))
    (s : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun m : Fin 2 ↦
    if s = 0 then
      (if m = 0 then ((2 + (1 / 2 : ℝ) * Real.cos (omega 0) : ℝ) : ℂ) else 0)
    else
      (if m = 1 then ((2 + (1 / 2 : ℝ) * Real.sin (omega 1) : ℝ) : ℂ) else 0))

/-- Defining coordinate formula for `stochasticDiagG`. -/
@[simp, grind =]
theorem stochasticDiagG_apply (omega : EuclideanSpace ℝ (Fin 2)) (s m : Fin 2) :
    stochasticDiagG omega s m =
      if s = 0 then
        (if m = 0 then ((2 + (1 / 2 : ℝ) * Real.cos (omega 0) : ℝ) : ℂ) else 0)
      else
        (if m = 1 then ((2 + (1 / 2 : ℝ) * Real.sin (omega 1) : ℝ) : ℂ) else 0) :=
  rfl

/-- IRS-to-receiver unit orthogonal channel vectors $\mathbf{h}_{r,k}(\omega) = \mathbf{e}_k$
for the stochastic diagonal IRS witness. -/
@[expose]
noncomputable def stochasticDiagHr (_omega : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single k 1

/-- Defining coordinate formula for `stochasticDiagHr`. -/
@[simp, grind =]
theorem stochasticDiagHr_apply (omega : EuclideanSpace ℝ (Fin 2)) (k s : Fin 2) :
    stochasticDiagHr omega k s = if k = s then (1 : ℂ) else 0 := by
  simp [stochasticDiagHr, PiLp.single_apply, eq_comm]

/-- Direct transmitter-to-receiver LoS channel vectors $\mathbf{h}_{d,k}(\omega) = \mathbf{e}_k$
for the stochastic diagonal IRS witness. -/
@[expose]
noncomputable def stochasticDiagHd (_omega : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single k 1

/-- Defining coordinate formula for `stochasticDiagHd`. -/
@[simp, grind =]
theorem stochasticDiagHd_apply (omega : EuclideanSpace ℝ (Fin 2)) (k m : Fin 2) :
    stochasticDiagHd omega k m = if k = m then (1 : ℂ) else 0 := by
  simp [stochasticDiagHd, PiLp.single_apply, eq_comm]

/-- Unit IRS reflection amplitude vector $\mathbf{A} = (1, 1) \in \mathbb{R}^2$ for the
stochastic diagonal IRS witness. -/
@[expose]
noncomputable def stochasticDiagAmp : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Defining coordinate formula for `stochasticDiagAmp`. -/
@[simp, grind =]
theorem stochasticDiagAmp_apply (s : Fin 2) :
    stochasticDiagAmp s = 1 :=
  rfl

/-- Effective stochastic diagonal IRS channel
$\mathbf{H}(\boldsymbol{\theta}, \omega) \in \mathbb{C}^{2 \times 2}$ over
$\Omega = \mathbb{R}^2$. -/
@[expose]
noncomputable def stochasticDiagChannel :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → PrecoderSpace 2 2 :=
  irsEffectiveChannel stochasticDiagG stochasticDiagHr stochasticDiagHd stochasticDiagAmp

/-- Defining formula for `stochasticDiagChannel`. -/
theorem stochasticDiagChannel_def (theta omega : EuclideanSpace ℝ (Fin 2)) :
    stochasticDiagChannel theta omega =
      irsEffectiveChannel stochasticDiagG stochasticDiagHr stochasticDiagHd stochasticDiagAmp
        theta omega :=
  rfl

/-- Coordinate formula for entry `(0, 0)` of `stochasticDiagChannel`. -/
@[simp]
theorem stochasticDiagChannel_zero_zero (theta omega : EuclideanSpace ℝ (Fin 2)) :
    stochasticDiagChannel theta omega (0, 0) =
      ((2 + (1 / 2 : ℝ) * Real.cos (omega 0) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (theta 0 : ℂ)) + 1 := by
  rw [stochasticDiagChannel_def, irsEffectiveChannel_apply, Fin.sum_univ_two]
  simp [-Complex.ofReal_cos, Complex.conj_ofReal]

/-- Coordinate formula for entry `(0, 1)` of `stochasticDiagChannel`. -/
@[simp]
theorem stochasticDiagChannel_zero_one (theta omega : EuclideanSpace ℝ (Fin 2)) :
    stochasticDiagChannel theta omega (0, 1) = 0 := by
  rw [stochasticDiagChannel_def, irsEffectiveChannel_apply, Fin.sum_univ_two]
  simp

/-- Coordinate formula for entry `(1, 0)` of `stochasticDiagChannel`. -/
@[simp]
theorem stochasticDiagChannel_one_zero (theta omega : EuclideanSpace ℝ (Fin 2)) :
    stochasticDiagChannel theta omega (1, 0) = 0 := by
  rw [stochasticDiagChannel_def, irsEffectiveChannel_apply, Fin.sum_univ_two]
  simp

/-- Coordinate formula for entry `(1, 1)` of `stochasticDiagChannel`. -/
@[simp]
theorem stochasticDiagChannel_one_one (theta omega : EuclideanSpace ℝ (Fin 2)) :
    stochasticDiagChannel theta omega (1, 1) =
      ((2 + (1 / 2 : ℝ) * Real.sin (omega 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (theta 1 : ℂ)) + 1 := by
  rw [stochasticDiagChannel_def, irsEffectiveChannel_apply, Fin.sum_univ_two]
  simp [-Complex.ofReal_sin, Complex.conj_ofReal]

private lemma norm_sq_real_mul_exp_I_add_one (r θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 =
      r ^ 2 + 2 * r * Real.cos θ + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow, mul_one, Complex.normSq_one]
  have h_re : (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * starRingEnd ℂ 1).re =
      r * Real.cos θ := by
    simp only [map_one, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [h_re]
  ring

private lemma diag_gain_bounds_of_trig {r θ : ℝ}
    (hr_lo : (3 : ℝ) / 2 ≤ r) (hr_hi : r ≤ (5 : ℝ) / 2) (hθ : |θ| ≤ (1 : ℝ) / 2) :
    5 ≤ r ^ 2 + 2 * r * Real.cos θ + 1 ∧ r ^ 2 + 2 * r * Real.cos θ + 1 ≤ 13 := by
  have h_cos_hi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h_cos_lo : (7 : ℝ) / 8 ≤ Real.cos θ := by
    have h1 : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have h2 : θ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have := abs_le.mp hθ
      nlinarith only [this.1, this.2]
    linarith only [h1, h2]
  have hr_pos : 0 < r := by linarith only [hr_lo]
  refine ⟨?_, ?_⟩
  · have h_mul : (3 : ℝ) / 2 * ((7 : ℝ) / 8) ≤ r * Real.cos θ :=
      mul_le_mul hr_lo h_cos_lo (by norm_num) hr_pos.le
    nlinarith only [hr_lo, h_mul]
  · have h_mul : r * Real.cos θ ≤ (5 : ℝ) / 2 * 1 :=
      mul_le_mul hr_hi h_cos_hi (by linarith only [h_cos_lo]) (by norm_num)
    nlinarith only [hr_pos, hr_hi, h_mul]

/-- Uniform diagonal structure and squared-gain bounds $5 \le |H_{kk}(\boldsymbol{\theta},
\omega)|^2 \le 13$ for `stochasticDiagChannel` on $\Theta = \overline{B}(0, 1/2)$. -/
theorem stochasticDiagChannel_bounds
    {theta : EuclideanSpace ℝ (Fin 2)}
    (htheta : theta ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2))
    (omega : EuclideanSpace ℝ (Fin 2)) :
    stochasticDiagChannel theta omega (0, 1) = 0 ∧
    stochasticDiagChannel theta omega (1, 0) = 0 ∧
    5 ≤ ‖stochasticDiagChannel theta omega (0, 0)‖ ^ 2 ∧
    ‖stochasticDiagChannel theta omega (0, 0)‖ ^ 2 ≤ 13 ∧
    5 ≤ ‖stochasticDiagChannel theta omega (1, 1)‖ ^ 2 ∧
    ‖stochasticDiagChannel theta omega (1, 1)‖ ^ 2 ≤ 13 := by
  have h_norm : ‖theta‖ ≤ (1 : ℝ) / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using htheta
  have hθ0 : |theta 0| ≤ (1 : ℝ) / 2 := (PiLp.norm_apply_le theta 0).trans h_norm
  have hθ1 : |theta 1| ≤ (1 : ℝ) / 2 := (PiLp.norm_apply_le theta 1).trans h_norm
  have hr0_lo : (3 : ℝ) / 2 ≤ 2 + (1 / 2 : ℝ) * Real.cos (omega 0) := by
    linarith only [Real.neg_one_le_cos (omega 0)]
  have hr0_hi : 2 + (1 / 2 : ℝ) * Real.cos (omega 0) ≤ (5 : ℝ) / 2 := by
    linarith only [Real.cos_le_one (omega 0)]
  have hr1_lo : (3 : ℝ) / 2 ≤ 2 + (1 / 2 : ℝ) * Real.sin (omega 1) := by
    linarith only [Real.neg_one_le_sin (omega 1)]
  have hr1_hi : 2 + (1 / 2 : ℝ) * Real.sin (omega 1) ≤ (5 : ℝ) / 2 := by
    linarith only [Real.sin_le_one (omega 1)]
  have hb0 := diag_gain_bounds_of_trig hr0_lo hr0_hi hθ0
  have hb1 := diag_gain_bounds_of_trig hr1_lo hr1_hi hθ1
  rw [stochasticDiagChannel_zero_zero, norm_sq_real_mul_exp_I_add_one]
  rw [stochasticDiagChannel_one_one, norm_sq_real_mul_exp_I_add_one]
  exact ⟨stochasticDiagChannel_zero_one theta omega,
    stochasticDiagChannel_one_zero theta omega, hb0.1, hb0.2, hb1.1, hb1.2⟩

/-- Measurability and uniform norm bounds for the intermediate channels
`(stochasticDiagG, stochasticDiagHr, stochasticDiagHd)`. -/
theorem stochasticDiagLink_bounds :
    Measurable stochasticDiagG ∧
    Measurable stochasticDiagHr ∧
    Measurable stochasticDiagHd ∧
    (∀ omega s, ‖stochasticDiagG omega s‖ ≤ (5 : ℝ) / 2) ∧
    (∀ omega k, ‖stochasticDiagHr omega k‖ ≤ 1) ∧
    (∀ omega k, ‖stochasticDiagHd omega k‖ ≤ 1) := by
  have hG_meas : Measurable stochasticDiagG := by
    rw [measurable_pi_iff]
    intro s
    refine ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin 2)).symm.continuous.measurable).comp ?_
    rw [measurable_pi_iff]
    intro m
    fin_cases s <;> fin_cases m
    · exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)))).measurable
    · exact measurable_const
    · exact measurable_const
    · exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)))).measurable
  have hG_bd : ∀ omega s, ‖stochasticDiagG omega s‖ ≤ (5 : ℝ) / 2 := fun omega s ↦ by
    have hsq : ‖stochasticDiagG omega s‖ ^ 2 ≤ ((5 : ℝ) / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rcases s with ⟨s, hs⟩
      interval_cases s
      · simp only [stochasticDiagG_apply, Fin.zero_eta, ↓reduceIte, Fin.isValue, Fin.reduceEq,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Complex.norm_real, Real.norm_eq_abs]
        have h_lo : (0 : ℝ) ≤ 2 + (1 / 2 : ℝ) * Real.cos (omega 0) := by
          linarith only [Real.neg_one_le_cos (omega 0)]
        have h_hi : 2 + (1 / 2 : ℝ) * Real.cos (omega 0) ≤ (5 : ℝ) / 2 := by
          linarith only [Real.cos_le_one (omega 0)]
        rw [abs_of_nonneg h_lo]
        nlinarith only [h_lo, h_hi]
      · simp only [stochasticDiagG_apply, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          Complex.norm_real, Real.norm_eq_abs]
        have h_lo : (0 : ℝ) ≤ 2 + (1 / 2 : ℝ) * Real.sin (omega 1) := by
          linarith only [Real.neg_one_le_sin (omega 1)]
        have h_hi : 2 + (1 / 2 : ℝ) * Real.sin (omega 1) ≤ (5 : ℝ) / 2 := by
          linarith only [Real.sin_le_one (omega 1)]
        rw [abs_of_nonneg h_lo]
        nlinarith only [h_lo, h_hi]
    nlinarith only [hsq, norm_nonneg (stochasticDiagG omega s)]
  have h_unit_bd : ∀ k : Fin 2, ‖EuclideanSpace.single k (1 : ℂ)‖ ≤ 1 := fun k ↦ by
    have hsq : ‖EuclideanSpace.single k (1 : ℂ)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases k <;> simp
    nlinarith only [hsq, norm_nonneg (EuclideanSpace.single k (1 : ℂ))]
  exact ⟨hG_meas, measurable_const, measurable_const, hG_bd,
    fun _ k ↦ h_unit_bd k, fun _ k ↦ h_unit_bd k⟩

/-- Verification of full Assumption A (`SatisfiesAssumptionA`) with non-zero Łojasiewicz factor
$C(\mathbf{H}) = 16 > 0$ and exponent $\xi = 1/2$ for `stochasticDiagChannel` over any measure on
$\Omega = \mathbb{R}^2$. -/
theorem satisfiesAssumptionA_stochasticDiagChannel
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    let instMS : MeasureSpace (EuclideanSpace ℝ (Fin 2)) := ⟨μ⟩
    ∃ BH LH LgradH : ℝ,
      @SatisfiesAssumptionA 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
        (fun _ ↦ 1) (fun _ ↦ 1) 1
        stochasticDiagChannel
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2))
        (fun _ ↦ 16) ((1 : ℝ) / 2) 16 BH LH LgradH := by
  intro instMS
  obtain ⟨hG_m, hhr_m, hhd_m, hG_bd, hhr_bd, hhd_bd⟩ := stochasticDiagLink_bounds
  have h_loj : @HasLojasiewiczPropertyOn 2 2 2 (EuclideanSpace ℝ (Fin 2)) instMS
      (fun _ ↦ 1) (fun _ ↦ 1) 1 stochasticDiagChannel
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2))
      (fun _ ↦ 16) ((1 : ℝ) / 2) :=
    @hasLojasiewiczPropertyOn_of_diag_bounds 2 (EuclideanSpace ℝ (Fin 2)) instMS
      stochasticDiagChannel (Metric.closedBall 0 (1 / 2))
      fun theta htheta ↦ Filter.Eventually.of_forall fun omega ↦
        stochasticDiagChannel_bounds htheta omega
  obtain ⟨BH, LH, LgradH, h_reg⟩ := @hasChannelRegularity_irsEffectiveChannel 2 2 2
    (EuclideanSpace ℝ (Fin 2)) instMS stochasticDiagG stochasticDiagHr stochasticDiagHd
    stochasticDiagAmp (Metric.closedBall 0 (1 / 2)) (fun _ ↦ 16)
    ((5 : ℝ) / 2) 1 1 16 (by norm_num)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl)
    hG_m hhr_m hhd_m (Filter.Eventually.of_forall fun omega ↦ ⟨hG_bd omega, hhr_bd omega,
      hhd_bd omega⟩)
  exact ⟨BH, LH, LgradH, h_loj, h_reg⟩

/-- Non-vacuous intended-domain witness with $M = 2$ transmit antennas, $K = 2$ receivers,
$S = 2$ IRS elements, unit power budget $P = 1$, unit weights $\alpha_k = 1$ and noise variances
$\sigma_k^2 = 1$, and phase-shift ball $\Theta = \overline{B}(0, 1/2) \subset \mathbb{R}^2$ over
$\Omega = \mathbb{R}^2$ equipped with the standard Gaussian probability measure, exhibiting:
1. compact convex nonempty $\Theta$,
2. full `SatisfiesAssumptionA` with non-zero Łojasiewicz factor $C(\mathbf{H}) = 16 > 0$ and
   exponent $\xi = 1/2$,
3. nontrivial dependence of $\mathbf{H}(\boldsymbol{\theta}, \omega)$ on both
   $\boldsymbol{\theta}$ and $\omega$,
4. strictly positive second-stage optimal sumrate across $\Theta \times \Omega$, and
5. a suboptimal inexact precoding oracle $\widetilde{\mathbf{W}} = 0$ with $\varepsilon = 1 > 0$. -/
theorem exists_nonvacuous_irs_setup :
    ∃ (Ω : Type) (instMS : MeasureSpace Ω)
      (G : Ω → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (hr : Ω → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (hd : Ω → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (amp : EuclideanSpace ℝ (Fin 2))
      (Theta : Set (EuclideanSpace ℝ (Fin 2)))
      (alpha sigmaSq : Fin 2 → ℝ) (P : ℝ)
      (C : PrecoderSpace 2 2 → ℝ) (xi CH BH LH LgradH : ℝ)
      (Wtilde : EuclideanSpace ℝ (Fin 2) → Ω → PrecoderSpace 2 2)
      (eps : EuclideanSpace ℝ (Fin 2) → Ω → ℝ),
      @IsProbabilityMeasure Ω (@MeasureSpace.toMeasurableSpace Ω instMS) (@volume Ω instMS) ∧
      P = 1 ∧
      (∀ k, alpha k = 1) ∧
      (∀ k, sigmaSq k = 1) ∧
      Theta = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2) ∧
      Theta.Nonempty ∧
      IsCompact Theta ∧
      Convex ℝ Theta ∧
      C = (fun _ ↦ (16 : ℝ)) ∧
      xi = (1 : ℝ) / 2 ∧
      @SatisfiesAssumptionA 2 2 2 Ω instMS alpha sigmaSq P
        (irsEffectiveChannel G hr hd amp) Theta C xi CH BH LH LgradH ∧
      (∃ theta₁ ∈ Theta, ∃ theta₂ ∈ Theta, ∃ omega : Ω,
        irsEffectiveChannel G hr hd amp theta₁ omega ≠
          irsEffectiveChannel G hr hd amp theta₂ omega) ∧
      (∃ theta ∈ Theta, ∃ omega₁ omega₂ : Ω,
        irsEffectiveChannel G hr hd amp theta omega₁ ≠
          irsEffectiveChannel G hr hd amp theta omega₂) ∧
      (∀ theta ∈ Theta, ∀ omega : Ω,
        0 < secondStageVal alpha sigmaSq P (irsEffectiveChannel G hr hd amp theta omega)) ∧
      (∀ theta ∈ Theta, ∀ omega : Ω,
        weightedSumrate alpha sigmaSq (Wtilde theta omega)
          (irsEffectiveChannel G hr hd amp theta omega) <
        secondStageVal alpha sigmaSq P (irsEffectiveChannel G hr hd amp theta omega)) ∧
      (∀ theta ∈ Theta, ∀ omega : Ω, 0 < eps theta omega) ∧
      @IsInexactOracle 2 2 2 Ω (@MeasureSpace.toMeasurableSpace Ω instMS) (@volume Ω instMS)
        alpha sigmaSq P (irsEffectiveChannel G hr hd amp) Theta Wtilde eps := by
  let Ω := EuclideanSpace ℝ (Fin 2)
  let instMS : MeasureSpace Ω := ⟨ProbabilityTheory.stdGaussian Ω⟩
  let Theta : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2)
  let alpha : Fin 2 → ℝ := fun _ ↦ 1
  let sigmaSq : Fin 2 → ℝ := fun _ ↦ 1
  have h_prob : @IsProbabilityMeasure Ω (@MeasureSpace.toMeasurableSpace Ω instMS)
      (@volume Ω instMS) :=
    ProbabilityTheory.isProbabilityMeasure_stdGaussian
  obtain ⟨BH, LH, LgradH, h_assump⟩ :=
    satisfiesAssumptionA_stochasticDiagChannel (ProbabilityTheory.stdGaussian Ω)
  have h_theta_dep : ∃ theta₁ ∈ Theta, ∃ theta₂ ∈ Theta, ∃ omega : Ω,
      stochasticDiagChannel theta₁ omega ≠ stochasticDiagChannel theta₂ omega := by
    refine ⟨0, Metric.mem_closedBall_self (by norm_num),
      EuclideanSpace.single 0 ((1 : ℝ) / 2), ?_, 0, ?_⟩
    · simp [Theta, Metric.mem_closedBall, dist_zero_right]
    · intro heq
      have h00 := congr_arg (fun Z : PrecoderSpace 2 2 ↦ (Z (0, 0)).im) heq
      simp only [stochasticDiagChannel_zero_zero, WithLp.ofLp_zero, Pi.zero_apply, Real.cos_zero,
        mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.add_im, Complex.ofReal_im,
        Complex.one_im, add_zero, PiLp.single_apply, ↓reduceIte] at h00
      have him : (((2 + (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ))).im =
          (5 / 2 : ℝ) * Real.sin ((1 : ℝ) / 2) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
        norm_num
      rw [him] at h00
      have h_pi : (1 : ℝ) / 2 < Real.pi := by linarith [Real.two_le_pi]
      have h_sin : 0 < Real.sin ((1 : ℝ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) h_pi
      linarith
  have h_omega_dep : ∃ theta ∈ Theta, ∃ omega₁ omega₂ : Ω,
      stochasticDiagChannel theta omega₁ ≠ stochasticDiagChannel theta omega₂ := by
    refine ⟨0, Metric.mem_closedBall_self (by norm_num),
      0, EuclideanSpace.single 0 Real.pi, ?_⟩
    intro heq
    have h00 := congr_arg (fun Z : PrecoderSpace 2 2 ↦ (Z (0, 0)).re) heq
    simp only [stochasticDiagChannel_zero_zero, WithLp.ofLp_zero, Pi.zero_apply, Real.cos_zero,
      mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.add_re, Complex.ofReal_re,
      Complex.one_re, PiLp.single_apply, ↓reduceIte, Real.cos_pi] at h00
    norm_num at h00
  have h_pos_val : ∀ theta ∈ Theta, ∀ omega : Ω,
      0 < secondStageVal alpha sigmaSq 1 (stochasticDiagChannel theta omega) := by
    intro theta htheta omega
    obtain ⟨h01, h10, h0_lo, h0_hi, h1_lo, h1_hi⟩ := stochasticDiagChannel_bounds htheta omega
    exact secondStageVal_diag2_pos h01 h10 h0_lo h0_hi h1_lo h1_hi
  refine ⟨Ω, instMS, stochasticDiagG, stochasticDiagHr, stochasticDiagHd, stochasticDiagAmp,
    Theta, alpha, sigmaSq, 1, (fun _ ↦ 16), ((1 : ℝ) / 2), 16, BH, LH, LgradH,
    fun _ _ ↦ 0, fun _ _ ↦ 1, h_prob,
    rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl,
    Metric.nonempty_closedBall.mpr (by norm_num), isCompact_closedBall 0 ((1 : ℝ) / 2),
    convex_closedBall 0 ((1 : ℝ) / 2), rfl, rfl, h_assump,
    h_theta_dep, h_omega_dep, h_pos_val, ?_, fun _ _ _ ↦ zero_lt_one, ?_⟩
  · intro theta htheta omega
    have h_zero : weightedSumrate alpha sigmaSq 0 (stochasticDiagChannel theta omega) = 0 := by
      simp [weightedSumrate_def, sinr_def, PiLp.inner_apply]
    rw [← stochasticDiagChannel_def, h_zero]
    exact h_pos_val theta htheta omega
  · refine ⟨measurable_const, fun theta htheta ↦ Filter.Eventually.of_forall fun omega ↦ ?_⟩
    refine ⟨by simp, zero_le_one, ?_⟩
    obtain ⟨h01, h10, h0_lo, h0_hi, h1_lo, h1_hi⟩ := stochasticDiagChannel_bounds htheta omega
    let H := stochasticDiagChannel theta omega
    let Wstar := diag2OptPrecoder H
    have hWstar_mem : Wstar ∈ feasiblePrecoders 2 2 1 :=
      diag2OptPrecoder_mem_feasiblePrecoders h0_lo h0_hi h1_lo h1_hi
    have hWstar_arg : Wstar ∈ secondStageArgmax alpha sigmaSq 1 H :=
      diag2OptPrecoder_mem_secondStageArgmax h01 h10 h0_lo h0_hi h1_lo h1_hi
    refine (Metric.infDist_le_dist_of_mem hWstar_arg).trans ?_
    dsimp only
    rw [dist_zero_left]
    have h_sq : ‖Wstar‖ ^ 2 ≤ 1 := mem_feasiblePrecoders_iff.mp hWstar_mem
    nlinarith [norm_nonneg Wstar]

end Papers.arxiv_2509_16776
