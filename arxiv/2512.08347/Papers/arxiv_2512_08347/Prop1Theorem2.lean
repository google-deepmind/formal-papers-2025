module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MeasurableSelection
public import Papers.arxiv_2512_08347.Theorem1

import PaperLib.Topology.Cardinal.Tightness
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Separation.Basic

/-!
# Sequential Lower Hemicontinuity and Solution Multifunctions on $L^p(T, E)$

This module formalizes Proposition 1 and Theorem 2 from Biagio Ricceri's *A constrained
approximation theorem for integral functionals on $L^p$* (`arXiv:2512.08347`,
`arXiv:2512.08347v2`), together with a cocountable-topology counterexample showing the necessity
of a first-countability hypothesis in Proposition 1(b) and nonemptiness of the solution
multifunction $\Phi(f)$.

## Main declarations

- `Papers.«arxiv-2512.08347».lowerHemicontinuous_of_seqLowerHemicontinuous`: sequential lower
  hemicontinuity implies topological lower hemicontinuity on a first-countable domain.
- `Papers.«arxiv-2512.08347».seqLowerHemicontinuous_of_lowerHemicontinuous`: topological lower
  hemicontinuity implies sequential lower hemicontinuity when the codomain is first-countable.
- `Papers.«arxiv-2512.08347».seqLowerHemicontinuous_biUnion`: composition of sequentially lower
  hemicontinuous correspondences is sequentially lower hemicontinuous.
- `Papers.«arxiv-2512.08347».prop1bCounterexampleF`,
  `Papers.«arxiv-2512.08347».not_forall_seqLowerHemicontinuous_of_lowerHemicontinuous`:
  $T_1$ cocountable-topology counterexample on $\mathbb{R}$
  (`TopologicalSpace.cocountableTopology ℝ`) to the un-repaired converse in Proposition 1(b).
- `Papers.«arxiv-2512.08347».nonempty_solutionMultifunction_of_bound`,
  `Papers.«arxiv-2512.08347».nonempty_solutionMultifunction_of_mem_lambdaClass`: nonemptiness of
  $\Phi(f) = \{u \in L^p(T, E) : \Psi(u) = J_f(u) + J_g(u)\}$ for $L^1$-dominated Carathéodory
  integrands $f$.
- `Papers.«arxiv-2512.08347».seqLowerHemicontinuousAt_solutionMultifunction`,
  `Papers.«arxiv-2512.08347».seqLowerHemicontinuous_solutionMultifunction_on_lambdaClass`:
  pointwise sequential lower hemicontinuity of $\Phi : \Gamma \to 2^{L^p(T, E)}$ at every
  $f \in \Lambda$ and of its restriction to $\Lambda$.

## Source correspondence

- `approx.tex` (lines 111–158, 221):
  - Proposition 1(a) (line 123):
    `Papers.«arxiv-2512.08347».lowerHemicontinuous_of_seqLowerHemicontinuous`
  - Proposition 1(b) (line 125, repaired with `[FirstCountableTopology Y]`):
    `Papers.«arxiv-2512.08347».seqLowerHemicontinuous_of_lowerHemicontinuous`
  - Counterexample to un-repaired Proposition 1(b) (line 125):
    `Papers.«arxiv-2512.08347».prop1bCounterexampleF`,
    `Papers.«arxiv-2512.08347».not_forall_seqLowerHemicontinuous_of_lowerHemicontinuous`
  - Proposition 1(c) (lines 127–128):
    `Papers.«arxiv-2512.08347».seqLowerHemicontinuous_biUnion`
  - Nonemptiness of $\Phi(f)$ (lines 138, 221–223):
    `Papers.«arxiv-2512.08347».nonempty_solutionMultifunction_of_bound`,
    `Papers.«arxiv-2512.08347».nonempty_solutionMultifunction_of_mem_lambdaClass`
  - Theorem 2 (lines 132–157) and restriction to $\Lambda$ (line 221):
    `Papers.«arxiv-2512.08347».seqLowerHemicontinuousAt_solutionMultifunction`,
    `Papers.«arxiv-2512.08347».seqLowerHemicontinuous_solutionMultifunction_on_lambdaClass`

## Formalization notes

In `approx.tex` (line 125), Proposition 1(b) states that every
lower semicontinuous multifunction $F : X \to 2^Y$ with nonempty values between arbitrary
topological spaces $X, Y$ is sequentially lower semicontinuous. Without a countability assumption
on neighborhoods in $Y$, this implication does not hold: taking $X = \mathbb{R}$ with its standard
metric topology and $Y = \mathbb{R}$ equipped with `TopologicalSpace.cocountableTopology ℝ`, the
multifunction $F(0) = \mathbb{R}$ and $F(x) = \mathbb{R} \setminus \{0\}$ for $x \neq 0$
(`prop1bCounterexampleF`) has nonempty values and is lower hemicontinuous, yet is not sequentially
lower hemicontinuous at $0$ (`not_forall_seqLowerHemicontinuous_of_lowerHemicontinuous`). Adding
`[FirstCountableTopology Y]` repairs Proposition 1(b)
(`seqLowerHemicontinuous_of_lowerHemicontinuous`) and holds in all metric and Banach codomains
used in the paper; see `Papers/arxiv-2512.08347/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2512_08347

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Proposition 1: Topological and Sequential Lower Hemicontinuity -/

section Proposition1

/-- On a first-countable domain `X`, every sequentially lower hemicontinuous correspondence
`F : X → Set Y` is lower hemicontinuous. -/
theorem lowerHemicontinuous_of_seqLowerHemicontinuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology X] {F : X → Set Y}
    (hF : SetValued.SeqLowerHemicontinuous F) :
    LowerHemicontinuous F :=
  hF.lowerHemicontinuous

/-- When the codomain `Y` is first-countable, every lower hemicontinuous correspondence
`F : X → Set Y` is sequentially lower hemicontinuous. -/
theorem seqLowerHemicontinuous_of_lowerHemicontinuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology Y] {F : X → Set Y}
    (hF : LowerHemicontinuous F) :
    SetValued.SeqLowerHemicontinuous F :=
  hF.seqLowerHemicontinuous

/-- If `F : X → Set Y` and `G : Y → Set S` are sequentially lower hemicontinuous correspondences,
then their relational composition `x ↦ ⋃ y ∈ F x, G y` is sequentially lower hemicontinuous. -/
theorem seqLowerHemicontinuous_biUnion {X Y S : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    {F : X → Set Y} {G : Y → Set S}
    (hF : SetValued.SeqLowerHemicontinuous F) (hG : SetValued.SeqLowerHemicontinuous G) :
    SetValued.SeqLowerHemicontinuous (fun x ↦ ⋃ y ∈ F x, G y) :=
  hF.biUnion hG

end Proposition1

/-! ### Cocountable-Topology Counterexample to Un-repaired Proposition 1(b) -/

section Prop1bCounterexample

/-- Multifunction `ℝ → Set ℝ` sending `0` to `Set.univ` and every nonzero `x : ℝ` to `{0}ᶜ`, used
with `TopologicalSpace.cocountableTopology ℝ` on the codomain to witness the necessity of
first-countability in Proposition 1(b). -/
def prop1bCounterexampleF (x : ℝ) : Set ℝ :=
  {y | x = 0 ∨ y ≠ 0}

/-- Unapplied definitional equation for `prop1bCounterexampleF`. -/
theorem prop1bCounterexampleF_def :
    prop1bCounterexampleF = fun x : ℝ ↦ {y : ℝ | x = 0 ∨ y ≠ 0} := by
  rfl

/-- Membership characterization for `prop1bCounterexampleF`. -/
@[simp, grind =]
theorem mem_prop1bCounterexampleF_iff {x y : ℝ} :
    y ∈ prop1bCounterexampleF x ↔ x = 0 ∨ y ≠ 0 := by
  rfl

/-- At `0`, `prop1bCounterexampleF 0` is the whole space `Set.univ`. -/
@[simp]
theorem prop1bCounterexampleF_zero :
    prop1bCounterexampleF 0 = Set.univ := by
  ext y
  simp

/-- At any nonzero real `x`, `prop1bCounterexampleF x` equals `{0}ᶜ`. -/
theorem prop1bCounterexampleF_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    prop1bCounterexampleF x = {(0 : ℝ)}ᶜ := by
  ext y
  simp [hx]

/-- Every fiber of `prop1bCounterexampleF` is nonempty. -/
theorem nonempty_prop1bCounterexampleF (x : ℝ) :
    (prop1bCounterexampleF x).Nonempty :=
  ⟨1, mem_prop1bCounterexampleF_iff.mpr (Or.inr one_ne_zero)⟩

private lemma t1Space_cocountableTopology_real :
    @T1Space ℝ (TopologicalSpace.cocountableTopology ℝ) :=
  @T1Space.mk ℝ (TopologicalSpace.cocountableTopology ℝ) fun y ↦
    TopologicalSpace.isClosed_cocountableTopology_iff.mpr (Or.inr (Set.countable_singleton y))

private lemma lowerHemicontinuous_prop1bCounterexampleF :
    @LowerHemicontinuous ℝ ℝ inferInstance (TopologicalSpace.cocountableTopology ℝ)
      prop1bCounterexampleF := by
  rw [@lowerHemicontinuous_iff ℝ ℝ inferInstance (TopologicalSpace.cocountableTopology ℝ)]
  intro x₀
  rw [@lowerHemicontinuousAt_iff ℝ ℝ inferInstance (TopologicalSpace.cocountableTopology ℝ)]
  intro Ω hΩ ⟨y₀, _, hy₀Ω⟩
  have hΩ_ne : Ω ≠ ∅ := nonempty_iff_ne_empty.mp ⟨y₀, hy₀Ω⟩
  have hΩc : Ωᶜ.Countable :=
    (TopologicalSpace.isOpen_cocountableTopology_iff.mp hΩ).resolve_left hΩ_ne
  have h_union_count : (Ωᶜ ∪ {(0 : ℝ)}).Countable :=
    hΩc.union (Set.countable_singleton 0)
  have h_compl_ne : (Ωᶜ ∪ {(0 : ℝ)})ᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have huniv : Ωᶜ ∪ {(0 : ℝ)} = Set.univ := compl_empty_iff.mp hemp
    rw [huniv] at h_union_count
    exact Cardinal.not_countable_real h_union_count
  obtain ⟨z, hz⟩ := h_compl_ne
  rw [compl_union, compl_compl] at hz
  exact Filter.Eventually.of_forall fun x ↦ ⟨z, mem_prop1bCounterexampleF_iff.mpr (Or.inr hz.2),
    hz.1⟩

private lemma not_seqLowerHemicontinuous_prop1bCounterexampleF :
    ¬ @SetValued.SeqLowerHemicontinuous ℝ ℝ inferInstance
        (TopologicalSpace.cocountableTopology ℝ) prop1bCounterexampleF := by
  intro hseq
  let x_seq : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1)
  have hx_lim : Tendsto x_seq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_ne : ∀ n : ℕ, x_seq n ≠ 0 := fun n ↦ by
    dsimp only [x_seq]
    positivity
  have h0_mem : (0 : ℝ) ∈ prop1bCounterexampleF 0 := by
    simp
  obtain ⟨y_seq, hy_lim, hy_mem⟩ :=
    (@SetValued.seqLowerHemicontinuous_iff ℝ ℝ inferInstance
      (TopologicalSpace.cocountableTopology ℝ) prop1bCounterexampleF).mp hseq 0 0 h0_mem x_seq
      hx_lim
  let S : Set ℝ := Set.range y_seq \ {0}
  have hS_count : S.Countable :=
    (Set.countable_range y_seq).mono Set.sdiff_subset
  have hSc_open : @IsOpen ℝ (TopologicalSpace.cocountableTopology ℝ) Sᶜ :=
    TopologicalSpace.isOpen_cocountableTopology_iff.mpr (Or.inr (by simp [hS_count]))
  have h0_Sc : (0 : ℝ) ∈ Sᶜ := fun h0S ↦ h0S.2 rfl
  have hev_Sc : ∀ᶠ n in atTop, y_seq n ∈ Sᶜ :=
    hy_lim.eventually
      (@IsOpen.mem_nhds ℝ (TopologicalSpace.cocountableTopology ℝ) 0 Sᶜ hSc_open h0_Sc)
  obtain ⟨n, hyn_Sc, hyn_F⟩ := (hev_Sc.and hy_mem).exists
  rw [prop1bCounterexampleF_of_ne_zero (hx_ne n)] at hyn_F
  exact hyn_Sc ⟨⟨n, rfl⟩, hyn_F⟩

/-- Without first-countability of the codomain `Y`, a lower hemicontinuous correspondence
`F : X → Set Y` with nonempty values from a metric space `X` into a $T_1$ topological space `Y`
need not be sequentially lower hemicontinuous. -/
theorem not_forall_seqLowerHemicontinuous_of_lowerHemicontinuous :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : TopologicalSpace Y) (F : X → Set Y),
      FirstCountableTopology X ∧ T1Space Y ∧ (∀ x, (F x).Nonempty) ∧
      LowerHemicontinuous F ∧ ¬ SetValued.SeqLowerHemicontinuous F :=
  ⟨ℝ, ℝ, inferInstance, TopologicalSpace.cocountableTopology ℝ, prop1bCounterexampleF,
    inferInstance, t1Space_cocountableTopology_real, nonempty_prop1bCounterexampleF,
    lowerHemicontinuous_prop1bCounterexampleF,
    not_seqLowerHemicontinuous_prop1bCounterexampleF⟩

end Prop1bCounterexample

/-! ### Nonemptiness of $\Phi(f)$ and Theorem 2 -/

section Theorem2

/-- Whenever $J_g$ is Lipschitz with constant $L < \lVert \Psi \rVert$ and $f : T \times E \to
\mathbb{R}$ is a Carathéodory integrand dominated $\mu$-a.e. by $M \in L^1(T)$, the solution set
$\Phi(f) = \{u \in L^p(T, E) : \Psi(u) = J_f(u) + J_g(u)\}$ is nonempty. -/
theorem nonempty_solutionMultifunction_of_bound {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    {M : T → ℝ} (hM : Integrable M μ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ {Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)} {g : T → E → ℝ} {L : ℝ≥0},
      (L : ℝ) < ‖Ψ‖ → LipschitzWith L (integralFunctional μ p g) →
      ∀ {f : T → E → ℝ}, IsCaratheodoryIntegrand f →
        (∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t) →
        (solutionMultifunction μ p Ψ g f).Nonempty := by
  intro _ Ψ g L hL hLip f hf hbound
  let θ : ℝ := ((L : ℝ) + ‖Ψ‖) / 2
  have hL_lt_θ : (L : ℝ) < θ := by dsimp only [θ]; linarith
  have hθ_lt_Ψ : θ < ‖Ψ‖ := by dsimp only [θ]; linarith
  have hθ_nn : 0 ≤ θ := (NNReal.coe_nonneg L).trans hL_lt_θ.le
  obtain ⟨x₀, hx₀⟩ := Ψ.exists_mul_lt_of_lt_opNorm hθ_nn hθ_lt_Ψ
  have hΨx₀_pos : 0 < ‖Ψ x₀‖ :=
    lt_of_le_of_lt (mul_nonneg hθ_nn (norm_nonneg x₀)) hx₀
  have hΨx₀_ne : Ψ x₀ ≠ 0 := norm_pos_iff.mp hΨx₀_pos
  let e₀ : Lp E (ENNReal.ofReal p) μ := (Ψ x₀)⁻¹ • x₀
  have hΨe₀ : Ψ e₀ = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hΨx₀_ne]
  have hLe₀_lt_one : (L : ℝ) * ‖e₀‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, ← Real.norm_eq_abs]
    have h1 : (L : ℝ) * (‖Ψ x₀‖⁻¹ * ‖x₀‖) = ((L : ℝ) * ‖x₀‖) / ‖Ψ x₀‖ := by ring
    rw [h1, div_lt_one hΨx₀_pos]
    exact (mul_le_mul_of_nonneg_right hL_lt_θ.le (norm_nonneg x₀)).trans_lt hx₀
  let δ : ℝ := 1 - (L : ℝ) * ‖e₀‖
  have hδ_pos : 0 < δ := sub_pos.mpr hLe₀_lt_one
  have hbound₀ : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t + (0 : ℝ) * ‖x‖ ^ p := by
    filter_upwards [hbound] with t ht x
    simpa using ht x
  have hf_cont : Continuous (integralFunctional μ p f) :=
    continuous_integralFunctional_of_bound hp hf hM hbound₀
  have hf_mem : f ∈ caratheodoryIntegrableClass μ p E :=
    caratheodory_mem_caratheodoryIntegrableClass_of_bound hp hf hM hbound₀
  let B_f : ℝ := ∫ t, |M t| ∂μ
  have hBf_nn : 0 ≤ B_f := integral_nonneg fun _ ↦ abs_nonneg _
  have hJf_bound : ∀ v : Lp E (ENNReal.ofReal p) μ, |integralFunctional μ p f v| ≤ B_f := by
    intro v
    rw [integralFunctional_apply]
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono_ae ((mem_caratheodoryIntegrableClass_iff.mp hf_mem).2 v).abs hM.abs ?_
    filter_upwards [hbound] with t ht
    exact (ht (v t)).trans (le_abs_self (M t))
  let g₀ : ℝ := integralFunctional μ p g 0
  have hJg_lip : ∀ s : ℝ,
      |integralFunctional μ p g (s • e₀) - g₀| ≤ |s| * ((L : ℝ) * ‖e₀‖) := by
    intro s
    have hd := hLip.dist_le_mul (s • e₀) 0
    rw [Real.dist_eq, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs] at hd
    linarith
  let φ : ℝ → ℝ := fun s ↦
    Ψ (s • e₀) - integralFunctional μ p f (s • e₀) - integralFunctional μ p g (s • e₀)
  have hφ_cont : Continuous φ :=
    ((Ψ.continuous.comp (continuous_id.smul continuous_const)).sub
      (hf_cont.comp (continuous_id.smul continuous_const))).sub
      (hLip.continuous.comp (continuous_id.smul continuous_const))
  let S : ℝ := (|g₀| + B_f + 1) / δ
  have hS_pos : 0 < S := by positivity
  have hS_eq : S * δ = |g₀| + B_f + 1 := div_mul_cancel₀ _ hδ_pos.ne'
  have hφ_neg : φ (-S) ≤ 0 := by
    have hΨ_s : Ψ ((-S) • e₀) = -S := by rw [map_smul, smul_eq_mul, hΨe₀, mul_one]
    have hf_s := (abs_le.mp (hJf_bound ((-S) • e₀))).1
    have hg_s := (abs_le.mp (hJg_lip (-S))).1
    rw [abs_neg, abs_of_pos hS_pos] at hg_s
    have hg₀_le : -|g₀| ≤ g₀ := neg_abs_le g₀
    dsimp only [φ, δ] at hS_eq ⊢
    linarith
  have hφ_pos : 0 ≤ φ S := by
    have hΨ_s : Ψ (S • e₀) = S := by rw [map_smul, smul_eq_mul, hΨe₀, mul_one]
    have hf_s := (abs_le.mp (hJf_bound (S • e₀))).2
    have hg_s := (abs_le.mp (hJg_lip S)).2
    rw [abs_of_pos hS_pos] at hg_s
    have hg₀_le : g₀ ≤ |g₀| := le_abs_self g₀
    dsimp only [φ, δ] at hS_eq ⊢
    linarith
  obtain ⟨s₀, _, hs₀⟩ :=
    intermediate_value_Icc (by linarith : -S ≤ S) hφ_cont.continuousOn ⟨hφ_neg, hφ_pos⟩
  refine ⟨s₀ • e₀, mem_solutionMultifunction_iff.mpr ?_⟩
  dsimp only [φ] at hs₀
  linarith

/-- For every $f \in \Lambda$, the solution set $\Phi(f)$ is nonempty whenever $M \in L^1(T)$ and
$J_g$ is Lipschitz with constant $L < \lVert \Psi \rVert$. -/
theorem nonempty_solutionMultifunction_of_mem_lambdaClass {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    {M : T → ℝ} (hM : Integrable M μ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ {Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)} {g : T → E → ℝ} {L : ℝ≥0},
      (L : ℝ) < ‖Ψ‖ → LipschitzWith L (integralFunctional μ p g) →
      ∀ {f : T → E → ℝ}, f ∈ lambdaClass μ p M →
        (solutionMultifunction μ p Ψ g f).Nonempty := by
  intro _ Ψ g L hL hLip f hf
  obtain ⟨hfA, hfM, _⟩ := mem_lambdaClass_iff.mp hf
  exact nonempty_solutionMultifunction_of_bound hp hM hL hLip
    (mem_caratheodoryIntegrableClass_iff.mp hfA).1 (Filter.Eventually.of_forall hfM)

/-- On a $\sigma$-finite atomless measure space $(T, \mu)$ and separable real Banach space $E$,
for $M \in L^1(T)$, $c \ge 0$, $\Psi \in (L^p(T, E))^*$, and $g \in \mathcal{A}(T \times E)$ with
$J_g$ Lipschitz of constant $L < \lVert \Psi \rVert$, the solution multifunction
$\Phi : \Gamma \to 2^{L^p(T, E)}$ is sequentially lower hemicontinuous with respect to pointwise
convergence on $T \times E$ at every $f \in \Lambda$. -/
theorem seqLowerHemicontinuousAt_solutionMultifunction {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p : ℝ} (hp : 1 ≤ p)
    {M : T → ℝ} (hM : Integrable M μ) {c : ℝ} (hc : 0 ≤ c) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ {Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)} {g : T → E → ℝ},
      g ∈ caratheodoryIntegrableClass μ p E →
      ∀ {L : ℝ≥0}, (L : ℝ) < ‖Ψ‖ → LipschitzWith L (integralFunctional μ p g) →
      ∀ {f : T → E → ℝ} (hf : f ∈ lambdaClass μ p M),
        SetValued.SeqLowerHemicontinuousAt
          (fun φ : gammaClass μ p M c ↦ solutionMultifunction μ p Ψ g φ.1)
          ⟨f, lambdaClass_subset_gammaClass hc hf⟩ := by
  intro _ Ψ g hg L hL hLip f hf
  rw [SetValued.seqLowerHemicontinuousAt_iff]
  intro u hu φ_seq hφ_lim
  rw [mem_solutionMultifunction_iff] at hu
  obtain ⟨hfA, hfM, hD⟩ := mem_lambdaClass_iff.mp hf
  have hf_cara : IsCaratheodoryIntegrand f := (mem_caratheodoryIntegrableClass_iff.mp hfA).1
  have hlim_pi : Tendsto (fun n ↦ (φ_seq n).1) atTop (𝓝 f) :=
    tendsto_subtype_rng.mp hφ_lim
  have hlim : ∀ t : T, ∀ x : E, Tendsto (fun n ↦ (φ_seq n).1 t x) atTop (𝓝 (f t x)) :=
    fun t x ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim_pi t) x
  have hf_seq_cara : ∀ n : ℕ, IsCaratheodoryIntegrand (φ_seq n).1 :=
    fun n ↦ (mem_caratheodoryIntegrableClass_iff.mp (mem_gammaClass_iff.mp (φ_seq n).2).1).1
  have hbound_seq : ∀ n : ℕ, ∀ t x, |(φ_seq n).1 t x| ≤ M t + c * ‖x‖ ^ p :=
    fun n ↦ (mem_gammaClass_iff.mp (φ_seq n).2).2
  have hex_span : ∃ m : ℕ, 0 < μ (spanningSets μ m) := by
    by_contra hno
    push Not at hno
    have hzero : ∀ m : ℕ, μ (spanningSets μ m) = 0 :=
      fun m ↦ nonpos_iff_eq_zero.mp (hno m)
    have huniv_zero : μ Set.univ = 0 := by
      rw [← iUnion_spanningSets μ]
      exact measure_iUnion_null hzero
    have hD_zero : μ (noGlobalExtremaSet f) = 0 :=
      measure_mono_null (subset_univ _) huniv_zero
    exact hD.ne' hD_zero
  obtain ⟨m, hm_pos⟩ := hex_span
  let C : Set T := spanningSets μ m
  have hCm : MeasurableSet C := measurableSet_spanningSets μ m
  have hCtop : μ C ≠ ⊤ := (measure_spanningSets_lt_top μ m).ne
  let shift_val : ℝ := Ψ u - integralFunctional μ p g u
  let h : T → ℝ := C.indicator (fun _ ↦ shift_val / μ.real C)
  have hhm : Measurable h := measurable_const.indicator hCm
  have hhi : Integrable h μ := (integrableOn_const hCtop).integrable_indicator hCm
  have h_int_h : ∫ t, h t ∂μ = shift_val := by
    rw [integral_indicator hCm, setIntegral_const, smul_eq_mul]
    have hμreal : μ.real C ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hm_pos.ne', hCtop⟩
    exact mul_div_cancel₀ shift_val hμreal
  let g_tilde : T → E → ℝ := fun t x ↦ g t x + h t
  have hg_tilde_mem : g_tilde ∈ caratheodoryIntegrableClass μ p E :=
    add_fst_mem_caratheodoryIntegrableClass hg hhm hhi
  have hJ_tilde : ∀ v : Lp E (ENNReal.ofReal p) μ,
      integralFunctional μ p g_tilde v = integralFunctional μ p g v + shift_val := by
    intro v
    rw [integralFunctional_add_fst hg hhi v, h_int_h]
  have hLip_tilde : LipschitzWith L (integralFunctional μ p g_tilde) := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    have hdist : dist (integralFunctional μ p g_tilde v₁) (integralFunctional μ p g_tilde v₂) =
        dist (integralFunctional μ p g v₁) (integralFunctional μ p g v₂) := by
      rw [hJ_tilde v₁, hJ_tilde v₂, Real.dist_eq, Real.dist_eq]
      congr 1
      ring
    rw [hdist]
    exact hLip.dist_le_mul v₁ v₂
  let V : Set (Lp E (ENNReal.ofReal p) μ) := {v | Ψ v = integralFunctional μ p g_tilde v}
  have hV : V ∈ subLipschitzLevelFamily μ p hp E :=
    (mem_subLipschitzLevelFamily_iff hp).mpr ⟨Ψ, g_tilde, L, hg_tilde_mem, hL, hLip_tilde, rfl⟩
  have huV : u ∈ V := by
    change Ψ u = integralFunctional μ p g_tilde u
    rw [hJ_tilde u]
    dsimp only [shift_val]
    ring
  obtain ⟨u_seq, N, hu_seq_V, hu_seq_lim, hu_seq_J⟩ :=
    constrained_approximation_lp hp hf_seq_cara hM hc
      (fun n ↦ Filter.Eventually.of_forall (hbound_seq n))
      hf_cara hlim (Filter.Eventually.of_forall hfM) hD hV huV
      (tendsto_const_nhds (x := integralFunctional μ p f u))
  refine ⟨u_seq, hu_seq_lim, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  rw [mem_solutionMultifunction_iff]
  have hnV : Ψ (u_seq n) = integralFunctional μ p g_tilde (u_seq n) := hu_seq_V n
  rw [hJ_tilde (u_seq n)] at hnV
  have hnJ : integralFunctional μ p (φ_seq n).1 (u_seq n) = integralFunctional μ p f u :=
    hu_seq_J n hn
  dsimp only [shift_val] at hnV
  linarith

/-- Restricted to $\Lambda$, the solution multifunction $\Phi : \Lambda \to 2^{L^p(T, E)}$ is
sequentially lower hemicontinuous with respect to the topology of pointwise convergence on
$T \times E$. -/
theorem seqLowerHemicontinuous_solutionMultifunction_on_lambdaClass {T E : Type*}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {p : ℝ} (hp : 1 ≤ p)
    {M : T → ℝ} (hM : Integrable M μ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∀ {Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal p) μ)} {g : T → E → ℝ},
      g ∈ caratheodoryIntegrableClass μ p E →
      ∀ {L : ℝ≥0}, (L : ℝ) < ‖Ψ‖ → LipschitzWith L (integralFunctional μ p g) →
        SetValued.SeqLowerHemicontinuous
          (fun φ : lambdaClass μ p M ↦ solutionMultifunction μ p Ψ g φ.1) := by
  intro _ Ψ g hg L hL hLip
  rw [SetValued.seqLowerHemicontinuous_iff]
  intro φ₀ u hu φ_seq hφ_lim
  let ι : lambdaClass μ p M → gammaClass μ p M 1 :=
    fun φ ↦ ⟨φ.1, lambdaClass_subset_gammaClass (E := E) zero_le_one φ.2⟩
  have hι_cont : Continuous ι :=
    continuous_subtype_val.subtype_mk fun φ ↦
      lambdaClass_subset_gammaClass (E := E) zero_le_one φ.2
  have hι_lim : Tendsto (fun n ↦ ι (φ_seq n)) atTop (𝓝 (ι φ₀)) :=
    hι_cont.continuousAt.tendsto.comp hφ_lim
  exact (SetValued.seqLowerHemicontinuousAt_iff.mp
    (seqLowerHemicontinuousAt_solutionMultifunction (E := E) hp hM zero_le_one hg hL hLip φ₀.2))
    u hu (fun n ↦ ι (φ_seq n)) hι_lim

end Theorem2

end Papers.arxiv_2512_08347
