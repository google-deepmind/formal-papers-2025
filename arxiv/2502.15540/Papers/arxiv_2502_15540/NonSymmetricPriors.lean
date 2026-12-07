module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Generalization Guarantees for Representation Learning via Data-Dependent
   Gaussian Mixture Priors", arXiv:2502.15540 (v2), https://arxiv.org/abs/2502.15540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.MaxInformation
public import Papers.arxiv_2502_15540.EntropyBounds
public import TauCeti.Probability.Kernel.ProbabilityMeasure
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.GaussianMixtureBounds
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Generalization Bounds via Differentially Private and Partially Symmetric Priors

This module formalizes generalization bounds for multi-class representation learning under
data-dependent latent priors whose permutation symmetry holds approximately via differential
privacy or partial symmetry under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.StronglySymmetricPriorSpace`,
  `StronglySymmetricPriorSpace.toKernel`, `StronglySymmetricPriorSpace.ofKernel`,
  `StronglySymmetricPriorSpace.ofPerLabel`, `evalStronglySymmetricPriorKernel`: measurable space
  of strongly symmetric label-conditioned latent priors and its Markov evaluation kernels.
* `Papers.arxiv_2502_15540.eV`, `seedAlgKernel`, `seedPriorJointLaw`,
  `IsDifferentiallyPrivatePrior`, `HasSeedMaxInfo`, `seedMaxInfo`: seeded learning algorithms,
  pure $\varepsilon_p$-differentially private prior selection, and seed-uniform
  $\beta$-approximate max-information.
* `Papers.arxiv_2502_15540.dp_prior_tail_bound_ennreal`, `dp_prior_tail_bound`,
  `dp_prior_tail_bound_ge_ten`, `dp_prior_tail_bound_sharp_ennreal`, `dp_prior_tail_bound_sharp`:
  high-probability tail generalization bounds for $\varepsilon_p$-differentially private priors.

## Source correspondence

* `arXiv:2502.15540v2`, Appendix D.1: strongly symmetric priors,
  Definition 3, and Proposition 1.
* `arXiv:2502.15540v2`, Appendix G.3:
  Definition 5 and max-information proof of Proposition 1.

## Formalization Notes

* Base-$2$ vs. natural-logarithm scaling in Proposition 1:
  $h_D$ is defined in bits via $h_b(x) = \mathrm{binEntropy}(x) / \ln 2$ (range $[0, 2]$), whereas
  `InformationTheory.klDiv`, `Real.log`, and the Donsker-Varadhan variational inequality operate
  in nats. Applying the Bernoulli MGF bound $\mathbb{E}[\exp(\frac{n \ln 2}{2} f)] \le n$
  introduces the conversion factor $2 / \ln 2$ multiplying the KL, confidence/MGF, and
  differential-privacy max-information terms. (See `PartiallySymmetricPriors.lean` for an explicit
  continuous-feature counterexample at $n = 10$ refuting the unscaled inequality without
  $2 / \ln 2$.)
-/

public section

namespace Papers.arxiv_2502_15540

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private theorem measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (S : Set Ω) : ν.real S ≤ 1 :=
  (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ

private theorem measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A B : Set Ω} (h : ∀ᵐ x ∂ν, x ∈ A → x ∈ B) : ν.real A ≤ ν.real B := by
  let N := {x | ¬ (x ∈ A → x ∈ B)}
  have hN0 : ν N = 0 := by simpa [N, ae_iff] using h
  have hsub : A ⊆ B ∪ N := fun x hxA ↦ by
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr fun hImp ↦ hxB (hImp hxA)
  have hNR : ν.real N = 0 := by simp [measureReal_def, hN0]
  exact (measureReal_mono hsub).trans ((measureReal_union_le B N).trans_eq (by rw [hNR, add_zero]))

private theorem countablyGenerated_finPi {U : Type*} [MeasurableSpace U]
    [MeasurableSpace.CountablyGenerated U] :
    ∀ m : ℕ, MeasurableSpace.CountablyGenerated (Fin m → U)
  | 0 => inferInstance
  | m + 1 => by
      have : MeasurableSpace.CountablyGenerated (Fin m → U) := countablyGenerated_finPi m
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ U) 0
      have hcomap := MeasurableSpace.CountablyGenerated.comap (α := Fin (m + 1) → U) e
      rwa [e.measurableEmbedding.comap_eq] at hcomap

/-! ### 1. Strongly Symmetric Prior Space and Seeded Differentially Private Mechanisms -/

/-- Space of strongly symmetric label-conditioned probability priors on $U^{2n}$ indexed by pairs
of $n$-sample label vectors $(\mathbf{y}, \mathbf{y}') \in (\mathrm{Fin}\,C)^n \times
(\mathrm{Fin}\,C)^n$. -/
abbrev StronglySymmetricPriorSpace (C n : ℕ) (U : Type*) [MeasurableSpace U] : Type _ :=
  {q : (Fin n → Fin C) × (Fin n → Fin C) → ProbabilityMeasure (Fin (2 * n) → U) //
    ∀ y y' (π : Equiv.Perm (Fin (2 * n))), PreservesLabels y y' π →
      ((q (y, y') : Measure (Fin (2 * n) → U)).map (permVec π)) =
        (q (y, y') : Measure (Fin (2 * n) → U))}

section StronglySymmetricSpace

variable {X U We : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace We] {C n : ℕ}

/-- Probability measure assigned by `q : StronglySymmetricPriorSpace C n U` to label pair `p`. -/
def StronglySymmetricPriorSpace.probMeasure (q : StronglySymmetricPriorSpace C n U)
    (p : (Fin n → Fin C) × (Fin n → Fin C)) : ProbabilityMeasure (Fin (2 * n) → U) := q.1 p

/-- Unfolding formula for `StronglySymmetricPriorSpace.probMeasure`. -/
theorem StronglySymmetricPriorSpace.probMeasure_def (q : StronglySymmetricPriorSpace C n U)
    (p : (Fin n → Fin C) × (Fin n → Fin C)) : q.probMeasure p = q.1 p := by rfl

/-- Extensionality for `StronglySymmetricPriorSpace` via fiberwise probability measures. -/
theorem StronglySymmetricPriorSpace.ext_measure {q₁ q₂ : StronglySymmetricPriorSpace C n U}
    (h : ∀ p, (q₁.probMeasure p : Measure (Fin (2 * n) → U)) =
      (q₂.probMeasure p : Measure (Fin (2 * n) → U))) : q₁ = q₂ :=
  Subtype.ext (funext fun p ↦ ProbabilityMeasure.toMeasure_injective (h p))

/-- Coordinate evaluation of `StronglySymmetricPriorSpace.probMeasure` is measurable. -/
@[fun_prop]
theorem StronglySymmetricPriorSpace.measurable_probMeasure
    (p : (Fin n → Fin C) × (Fin n → Fin C)) :
    Measurable (fun q : StronglySymmetricPriorSpace C n U ↦ q.probMeasure p) :=
  (measurable_pi_apply p).comp measurable_subtype_coe

/-- Markov kernel on `(Fin n → Fin C) × (Fin n → Fin C)` induced by `q`. -/
noncomputable def StronglySymmetricPriorSpace.toKernel (q : StronglySymmetricPriorSpace C n U) :
    Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U) where
  toFun p := (q.probMeasure p : Measure (Fin (2 * n) → U))
  measurable' := Measurable.of_discrete

/-- Pointwise evaluation formula for `StronglySymmetricPriorSpace.toKernel`. -/
@[simp, grind =]
theorem StronglySymmetricPriorSpace.toKernel_apply (q : StronglySymmetricPriorSpace C n U)
    (p : (Fin n → Fin C) × (Fin n → Fin C)) :
    q.toKernel p = (q.probMeasure p : Measure (Fin (2 * n) → U)) := by rfl

/-- Every element of `StronglySymmetricPriorSpace` induces a Markov kernel. -/
instance instIsMarkovKernelStronglySymmetricPriorSpaceToKernel
    (q : StronglySymmetricPriorSpace C n U) : IsMarkovKernel q.toKernel :=
  ⟨fun p ↦ by rw [StronglySymmetricPriorSpace.toKernel_apply]; infer_instance⟩

/-- The kernel `q.toKernel` satisfies `IsStronglySymmetricPrior`. -/
theorem StronglySymmetricPriorSpace.isStronglySymmetricPrior_toKernel
    (q : StronglySymmetricPriorSpace C n U) : IsStronglySymmetricPrior q.toKernel :=
  (isStronglySymmetricPrior_iff _).mpr q.2

/-- Pulling back `q.toKernel` along dataset labels yields a symmetric conditional prior. -/
theorem StronglySymmetricPriorSpace.isSymmetricPrior_lift_toKernel
    (q : StronglySymmetricPriorSpace C n U) :
    IsSymmetricPrior (liftStronglySymmetricPrior (X := X) (We := We) q.toKernel) :=
  q.isStronglySymmetricPrior_toKernel.isSymmetricPrior_lift

/-- Package any strongly symmetric Markov kernel `Q₀` into `StronglySymmetricPriorSpace`. -/
noncomputable def StronglySymmetricPriorSpace.ofKernel
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) [IsMarkovKernel Q₀]
    (hQ₀ : IsStronglySymmetricPrior Q₀) : StronglySymmetricPriorSpace C n U :=
  ⟨Kernel.probabilityMeasure Q₀, fun y y' π hπ ↦ by
    rw [Kernel.probabilityMeasure_toMeasure]
    exact (isStronglySymmetricPrior_iff _).mp hQ₀ y y' π hπ⟩

/-- Underlying measure of `StronglySymmetricPriorSpace.ofKernel`. -/
@[simp, grind =]
theorem StronglySymmetricPriorSpace.probMeasure_ofKernel_toMeasure
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) [IsMarkovKernel Q₀]
    (hQ₀ : IsStronglySymmetricPrior Q₀) (p : (Fin n → Fin C) × (Fin n → Fin C)) :
    ((ofKernel Q₀ hQ₀).probMeasure p : Measure (Fin (2 * n) → U)) = Q₀ p :=
  Kernel.probabilityMeasure_toMeasure Q₀ p

/-- Round-trip identity `(ofKernel Q₀ hQ₀).toKernel = Q₀`. -/
@[simp, grind =]
theorem StronglySymmetricPriorSpace.toKernel_ofKernel
    (Q₀ : Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → U)) [IsMarkovKernel Q₀]
    (hQ₀ : IsStronglySymmetricPrior Q₀) : (ofKernel Q₀ hQ₀).toKernel = Q₀ := by ext p A _; simp

/-- Strongly symmetric prior element constructed from per-label marginal distributions `Qc`. -/
noncomputable def StronglySymmetricPriorSpace.ofPerLabel (n : ℕ) (Qc : Fin C → Measure U)
    [∀ c, IsProbabilityMeasure (Qc c)] : StronglySymmetricPriorSpace C n U :=
  ofKernel (perLabelPriorKernel n Qc) (isStronglySymmetricPrior_perLabelPriorKernel n Qc)

/-- Evaluation kernel of `StronglySymmetricPriorSpace.ofPerLabel`. -/
@[simp, grind =]
theorem StronglySymmetricPriorSpace.toKernel_ofPerLabel (n : ℕ) (Qc : Fin C → Measure U)
    [∀ c, IsProbabilityMeasure (Qc c)] :
    (ofPerLabel n Qc).toKernel = perLabelPriorKernel n Qc := toKernel_ofKernel _ _

private theorem measurable_uncurry_probMeasure :
    Measurable (fun qp : StronglySymmetricPriorSpace C n U ×
        ((Fin n → Fin C) × (Fin n → Fin C)) ↦ qp.1.probMeasure qp.2) := by
  intro S hS
  have heq : (fun qp : StronglySymmetricPriorSpace C n U ×
        ((Fin n → Fin C) × (Fin n → Fin C)) ↦ qp.1.probMeasure qp.2) ⁻¹' S =
      ⋃ p : (Fin n → Fin C) × (Fin n → Fin C),
        ((fun q : StronglySymmetricPriorSpace C n U ↦ q.probMeasure p) ⁻¹' S) ×ˢ {p} := by
    ext ⟨q, p⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun p ↦
    ((StronglySymmetricPriorSpace.measurable_probMeasure p) hS).prod (MeasurableSet.singleton p)

end StronglySymmetricSpace

/-- Joint Markov evaluation kernel mapping `(q, (y, y'))` to `q.toKernel (y, y')`. -/
noncomputable def evalStronglySymmetricPriorKernel (C n : ℕ) (U : Type*) [MeasurableSpace U] :
    Kernel (StronglySymmetricPriorSpace C n U × ((Fin n → Fin C) × (Fin n → Fin C)))
      (Fin (2 * n) → U) :=
  (TauCeti.Probability.samplingKernel (Fin (2 * n) → U)).comap
    (fun qp ↦ qp.1.probMeasure qp.2) measurable_uncurry_probMeasure

/-- `evalStronglySymmetricPriorKernel` is a Markov kernel. -/
instance instIsMarkovKernelEvalStronglySymmetricPriorKernel {C n : ℕ} {U : Type*}
    [MeasurableSpace U] : IsMarkovKernel (evalStronglySymmetricPriorKernel C n U) := by
  unfold evalStronglySymmetricPriorKernel; infer_instance

/-- Pointwise evaluation formula for `evalStronglySymmetricPriorKernel`. -/
@[simp, grind =]
theorem evalStronglySymmetricPriorKernel_apply {C n : ℕ} {U : Type*} [MeasurableSpace U]
    (q : StronglySymmetricPriorSpace C n U) (p : (Fin n → Fin C) × (Fin n → Fin C)) :
    evalStronglySymmetricPriorKernel C n U (q, p) = q.toKernel p := by
  simp [evalStronglySymmetricPriorKernel, TauCeti.Probability.samplingKernel_apply]

/-- Seeded dataset-hypothesis graph map $e_v(s) = (s, g(s, v))$ at fixed auxiliary seed $v$. -/
def eV {X We Wd V : Type*} {C n : ℕ} (g : (Fin n → X × Fin C) × V → We × Wd) (v : V)
    (s : Fin n → X × Fin C) : (Fin n → X × Fin C) × (We × Wd) := (s, g (s, v))

/-- Unfolding formula for `eV`. -/
theorem eV_def {X We Wd V : Type*} {C n : ℕ} (g : (Fin n → X × Fin C) × V → We × Wd) (v : V)
    (s : Fin n → X × Fin C) : eV g v s = (s, g (s, v)) := by rfl

/-- Evaluation formula for `eV`. -/
@[simp, grind =]
theorem eV_apply {X We Wd V : Type*} {C n : ℕ} (g : (Fin n → X × Fin C) × V → We × Wd) (v : V)
    (s : Fin n → X × Fin C) : eV g v s = (s, g (s, v)) := by rfl

section SeededDP

variable {X U We Wd V : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] [MeasurableSpace V] {C n : ℕ}

/-- Measurability of `eV g v` for measurable `g`. -/
@[fun_prop]
theorem measurable_eV {g : (Fin n → X × Fin C) × V → We × Wd} (hg : Measurable g) (v : V) :
    Measurable (eV g v) :=
  measurable_id.prodMk (hg.comp (measurable_id.prodMk measurable_const))

/-- Learning algorithm Markov kernel induced by pushing auxiliary randomness `μV` through `g`. -/
noncomputable def seedAlgKernel (μV : Measure V) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g) : Kernel (Fin n → X × Fin C) (We × Wd) :=
  Kernel.deterministic g hg ∘ₖ (Kernel.id ×ₖ Kernel.const (Fin n → X × Fin C) μV)

/-- Unfolding formula for `seedAlgKernel`. -/
theorem seedAlgKernel_def (μV : Measure V) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g) : seedAlgKernel μV g hg =
      Kernel.deterministic g hg ∘ₖ (Kernel.id ×ₖ Kernel.const (Fin n → X × Fin C) μV) := by rfl

/-- `seedAlgKernel μV g hg` is a Markov kernel when `μV` is a probability measure. -/
instance instIsMarkovKernelSeedAlgKernel (μV : Measure V) [IsProbabilityMeasure μV]
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g) :
    IsMarkovKernel (seedAlgKernel μV g hg) := by rw [seedAlgKernel_def]; infer_instance

/-- Pointwise pushforward representation of `seedAlgKernel`. -/
@[simp, grind =]
theorem seedAlgKernel_apply (μV : Measure V) [SFinite μV]
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g) (s : Fin n → X × Fin C) :
    seedAlgKernel μV g hg s = μV.map (fun v ↦ g (s, v)) := by
  ext A hA
  have hgv : Measurable (fun v : V ↦ g (s, v)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [seedAlgKernel_def, Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.map_apply hgv hA]
  simp only [Kernel.deterministic_apply]
  have hm : Measurable (fun p : (Fin n → X × Fin C) × V ↦ Measure.dirac (g p) A) :=
    Kernel.measurable_coe (Kernel.deterministic g hg) hA
  rw [MeasureTheory.lintegral_prod (f := fun p ↦ Measure.dirac (g p) A) hm.aemeasurable,
    lintegral_dirac' _ hm.lintegral_prod_right', ← lintegral_indicator_one (hgv hA)]
  exact lintegral_congr fun v ↦ by rw [Measure.dirac_apply' _ hA]; rfl

/-- Joint law of $((S, S', V), \mathbf{Q})$ with $S, S' \stackrel{\mathrm{i.i.d.}}{\sim}
\mu^{\otimes n}$, $V \sim \mu_V$, and $\mathbf{Q} \sim \mathcal{T}(S, g(S, V))$. -/
noncomputable def seedPriorJointLaw (μ : Measure (X × Fin C)) (μV : Measure V)
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)) :
    Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × V) ×
      StronglySymmetricPriorSpace C n U) :=
  ((sampleLaw μ n).prod ((sampleLaw μ n).prod μV)) ⊗ₘ
    T.comap (fun p ↦ eV g p.2.2 p.1) (by unfold eV; fun_prop)

/-- Unfolding formula for `seedPriorJointLaw`. -/
theorem seedPriorJointLaw_def (μ : Measure (X × Fin C)) (μV : Measure V)
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)) :
    seedPriorJointLaw μ μV g hg T =
      ((sampleLaw μ n).prod ((sampleLaw μ n).prod μV)) ⊗ₘ
        T.comap (fun p ↦ eV g p.2.2 p.1) (by unfold eV; fun_prop) := by rfl

/-- `seedPriorJointLaw` is a probability measure for probability inputs and Markov `T`. -/
instance instIsProbabilityMeasureSeedPriorJointLaw (μ : Measure (X × Fin C)) (μV : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV]
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsMarkovKernel T] : IsProbabilityMeasure (seedPriorJointLaw μ μV g hg T) := by
  rw [seedPriorJointLaw_def]; infer_instance

/-- Pushing `seedPriorJointLaw` along $W = g(S, V)$ recovers `baseSS'WLaw` composed with `T`. -/
theorem map_seedPriorJointLaw_eq_compProd_baseSS'WLaw (μ : Measure (X × Fin C)) (μV : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV]
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsMarkovKernel T] :
    (seedPriorJointLaw μ μV g hg T).map (fun r ↦ ((r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)), r.2)) =
      baseSS'WLaw μ n (seedAlgKernel μV g hg) ⊗ₘ T.comap (fun p ↦ (p.1, p.2.2)) (by fun_prop) := by
  let Φ : (((Fin n → X × Fin C) × (Fin n → X × Fin C) × V) × StronglySymmetricPriorSpace C n U) →
      (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
        StronglySymmetricPriorSpace C n U) := fun r ↦ ((r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)), r.2)
  have hΦ : Measurable Φ := by unfold Φ; fun_prop
  let κT := T.comap (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd) ↦
    (p.1, p.2.2)) (by fun_prop)
  ext E hE
  rw [Measure.map_apply hΦ hE, seedPriorJointLaw_def, Measure.compProd_apply (hΦ hE)]
  change _ = (baseSS'WLaw μ n (seedAlgKernel μV g hg) ⊗ₘ κT) E
  rw [Measure.compProd_apply hE, baseSS'WLaw_def]
  let fBase := fun p ↦ κT p (Prod.mk p ⁻¹' E)
  have hfBase : Measurable fBase := Kernel.measurable_kernel_prodMk_left hE
  change _ = ∫⁻ p, fBase p
    ∂(sampleLaw μ n ⊗ₘ (Kernel.const _ (sampleLaw μ n) ×ₖ seedAlgKernel μV g hg))
  rw [Measure.lintegral_compProd hfBase]
  have hProd : Measurable (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × V ↦
      fBase (p.1, p.2.1, g (p.1, p.2.2))) := by fun_prop
  change ∫⁻ p, fBase (p.1, p.2.1, g (p.1, p.2.2))
      ∂((sampleLaw μ n).prod ((sampleLaw μ n).prod μV)) = _
  rw [MeasureTheory.lintegral_prod _ hProd.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [Kernel.prod_apply, Kernel.const_apply, seedAlgKernel_apply]
  have hSlice : Measurable (fun sv : (Fin n → X × Fin C) × V ↦ fBase (s, sv.1, g (s, sv.2))) :=
    by fun_prop
  have hSliceW : Measurable (fun sw : (Fin n → X × Fin C) × (We × Wd) ↦ fBase (s, sw)) :=
    by fun_prop
  have hgv : Measurable (fun v : V ↦ g (s, v)) := by fun_prop
  rw [MeasureTheory.lintegral_prod _ hSlice.aemeasurable,
    MeasureTheory.lintegral_prod _ hSliceW.aemeasurable]
  exact lintegral_congr fun s' ↦ by
    dsimp only
    exact (lintegral_map (f := fun w ↦ fBase (s, s', w)) (by fun_prop) hgv).symm

omit [MeasurableSpace V] in
/-- Pure $\varepsilon_p$-differential privacy of a prior mechanism $\mathcal{T}$ for every fixed
algorithmic randomness seed $v \in V$. -/
def IsDifferentiallyPrivatePrior (g : (Fin n → X × Fin C) × V → We × Wd)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    (εp : ℝ) : Prop :=
  ∀ v : V, InformationTheory.IsDifferentiallyPrivate (fun s ↦ T (eV g v s)) εp 0

omit [MeasurableSpace V] in
/-- Unfolding formula for `IsDifferentiallyPrivatePrior`. -/
theorem isDifferentiallyPrivatePrior_def (g : (Fin n → X × Fin C) × V → We × Wd)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)) (εp : ℝ) :
    IsDifferentiallyPrivatePrior g T εp =
      ∀ v : V, InformationTheory.IsDifferentiallyPrivate (fun s ↦ T (eV g v s)) εp 0 := by rfl

omit [MeasurableSpace V] in
/-- Characterization of `IsDifferentiallyPrivatePrior`. -/
@[simp, grind =]
theorem isDifferentiallyPrivatePrior_iff {g : (Fin n → X × Fin C) × V → We × Wd}
    {T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)} {εp : ℝ} :
    IsDifferentiallyPrivatePrior g T εp ↔
      ∀ v : V, InformationTheory.IsDifferentiallyPrivate (fun s ↦ T (eV g v s)) εp 0 := by rfl

/-- Seed-uniform $\beta$-approximate max-information at level $k$ between $S \sim \mu^{\otimes n}$
and $\mathbf{Q}^{e_v(S)} \sim \mathcal{T}(s, g(s, v))$. -/
def HasSeedMaxInfo (μ : Measure (X × Fin C)) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    (β k : ℝ) : Prop :=
  ∀ v : V, InformationTheory.HasApproxMaxInfo (sampleLaw μ n)
    (T.comap (eV g v) (measurable_eV hg v)) β k

/-- Unfolding formula for `HasSeedMaxInfo`. -/
theorem hasSeedMaxInfo_def (μ : Measure (X × Fin C)) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)) (β k : ℝ) :
    HasSeedMaxInfo μ g hg T β k = ∀ v : V, InformationTheory.HasApproxMaxInfo (sampleLaw μ n)
      (T.comap (eV g v) (measurable_eV hg v)) β k := by rfl

/-- Characterization of `HasSeedMaxInfo`. -/
@[simp, grind =]
theorem hasSeedMaxInfo_iff {μ : Measure (X × Fin C)} {g : (Fin n → X × Fin C) × V → We × Wd}
    {hg : Measurable g}
    {T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)} {β k : ℝ} :
    HasSeedMaxInfo μ g hg T β k ↔ ∀ v : V, InformationTheory.HasApproxMaxInfo (sampleLaw μ n)
      (T.comap (eV g v) (measurable_eV hg v)) β k := by rfl

/-- Infimal seed-uniform $\beta$-approximate max-information $I_\infty^\beta$. -/
noncomputable def seedMaxInfo (μ : Measure (X × Fin C)) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)) (β : ℝ) :
    ℝ := sInf {k : ℝ | 0 ≤ k ∧ HasSeedMaxInfo μ g hg T β k}

/-- Unfolding formula for `seedMaxInfo`. -/
theorem seedMaxInfo_def (μ : Measure (X × Fin C)) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)) (β : ℝ) :
    seedMaxInfo μ g hg T β = sInf {k : ℝ | 0 ≤ k ∧ HasSeedMaxInfo μ g hg T β k} := by rfl

/-- `seedMaxInfo` is nonnegative. -/
theorem seedMaxInfo_nonneg (μ : Measure (X × Fin C)) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)) (β : ℝ) :
    0 ≤ seedMaxInfo μ g hg T β := Real.sInf_nonneg fun _ hk ↦ hk.1

/-- Any nonnegative admissible threshold $k \ge 0$ upper-bounds `seedMaxInfo`. -/
theorem seedMaxInfo_le_of_hasSeedMaxInfo {μ : Measure (X × Fin C)}
    {g : (Fin n → X × Fin C) × V → We × Wd} {hg : Measurable g}
    {T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)}
    {β k : ℝ} (hk : 0 ≤ k) (h : HasSeedMaxInfo μ g hg T β k) : seedMaxInfo μ g hg T β ≤ k :=
  csInf_le ⟨0, fun _ hk' ↦ hk'.1⟩ ⟨hk, h⟩

/-- Classical seed-uniform $\beta$-approximate max-information bound for an
$\varepsilon_p$-differentially private prior mechanism ($0 < \beta \le 2$). -/
theorem IsDifferentiallyPrivatePrior.hasSeedMaxInfo (μ : Measure (X × Fin C))
    [IsProbabilityMeasure μ] {g : (Fin n → X × Fin C) × V → We × Wd} (hg : Measurable g)
    {T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)}
    [IsMarkovKernel T] {εp β : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    HasSeedMaxInfo μ g hg T β
      ((n : ℝ) / 2 * εp ^ 2 + εp * Real.sqrt ((n : ℝ) * Real.log (2 / β) / 2)) := by
  refine hasSeedMaxInfo_iff.mpr fun v ↦ ?_
  rw [sampleLaw_def]
  have hDPv : InformationTheory.IsDifferentiallyPrivate
      (fun s ↦ (T.comap (eV g v) (measurable_eV hg v)) s) εp 0 :=
    isDifferentiallyPrivatePrior_iff.mp hDP v
  exact hDPv.hasApproxMaxInfo_pi_const μ hεp hβ0 hβ2

/-- Sharp Hoeffding seed-uniform $\beta$-approximate max-information bound for an
$\varepsilon_p$-differentially private prior mechanism ($0 < \beta \le 1$). -/
theorem IsDifferentiallyPrivatePrior.hasSeedMaxInfo_sharp (μ : Measure (X × Fin C))
    [IsProbabilityMeasure μ] {g : (Fin n → X × Fin C) × V → We × Wd} (hg : Measurable g)
    {T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)}
    [IsMarkovKernel T] {εp β : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSeedMaxInfo μ g hg T β
      ((n : ℝ) / 8 * εp ^ 2 + εp * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2)) := by
  refine hasSeedMaxInfo_iff.mpr fun v ↦ ?_
  rw [sampleLaw_def]
  have hDPv : InformationTheory.IsDifferentiallyPrivate
      (fun s ↦ (T.comap (eV g v) (measurable_eV hg v)) s) εp 0 :=
    isDifferentiallyPrivatePrior_iff.mp hDP v
  exact hDPv.hasApproxMaxInfo_pi_const_sharp μ hεp hβ0 hβ1

/-- Upper bound on `seedMaxInfo` under pure $\varepsilon_p$-differential privacy ($0 < \beta \le
2$). -/
theorem IsDifferentiallyPrivatePrior.seedMaxInfo_le (μ : Measure (X × Fin C))
    [IsProbabilityMeasure μ] {g : (Fin n → X × Fin C) × V → We × Wd} (hg : Measurable g)
    {T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)}
    [IsMarkovKernel T] {εp β : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    seedMaxInfo μ g hg T β ≤
      (n : ℝ) / 2 * εp ^ 2 + εp * Real.sqrt ((n : ℝ) * Real.log (2 / β) / 2) := by
  have hlog : 0 ≤ Real.log (2 / β) := Real.log_nonneg ((one_le_div hβ0).mpr hβ2)
  exact seedMaxInfo_le_of_hasSeedMaxInfo (by positivity) (hDP.hasSeedMaxInfo μ hg hεp hβ0 hβ2)

/-- Sharp Hoeffding upper bound on `seedMaxInfo` under pure $\varepsilon_p$-differential privacy
($0 < \beta \le 1$). -/
theorem IsDifferentiallyPrivatePrior.seedMaxInfo_le_sharp (μ : Measure (X × Fin C))
    [IsProbabilityMeasure μ] {g : (Fin n → X × Fin C) × V → We × Wd} (hg : Measurable g)
    {T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U)}
    [IsMarkovKernel T] {εp β : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    seedMaxInfo μ g hg T β ≤
      (n : ℝ) / 8 * εp ^ 2 + εp * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2) := by
  have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ0).mpr hβ1)
  exact seedMaxInfo_le_of_hasSeedMaxInfo (by positivity)
    (hDP.hasSeedMaxInfo_sharp μ hg hεp hβ0 hβ1)

end SeededDP

/-! ### 2. Tail Generalization Bounds for Differentially Private Priors -/

section DPTailBounds

variable {X U We Wd V : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] [MeasurableSpace V] {C n : ℕ}

private noncomputable def condShiftAux (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (s s' : Fin n → X × Fin C) (w : We × Wd) : ℝ :=
  ∫ yHat2n, hLabelShift (datasetLabels s) (datasetLabels s')
      (firstHalf2n yHat2n) (secondHalf2n yHat2n)
      ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels s) (datasetLabels s'))
    ∂(postPred2nKernel n enc dec (s, s', w))

private theorem condShiftAux_nonneg (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (s s' : Fin n → X × Fin C) (w : We × Wd) :
    0 ≤ condShiftAux n enc dec s s' w :=
  integral_nonneg fun _ ↦ by
    rw [hLabelShift_def]
    exact hC_nonneg _ _ (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))

private theorem measurable_condShiftAux (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec] :
    Measurable (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd) ↦
      condShiftAux n enc dec p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd) ↦
        condShiftAux n enc dec p.1 p.2.1 p.2.2) =
      fun p ↦ ∑ yHat2n : Fin (2 * n) → Fin C,
        (postPred2nKernel n enc dec p {yHat2n}).toReal *
          hLabelShift (datasetLabels p.1) (datasetLabels p.2.1) (firstHalf2n yHat2n)
            (secondHalf2n yHat2n) ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels p.1)
              (datasetLabels p.2.1)) := by
    ext p; rw [condShiftAux, integral_fintype Integrable.of_finite]; rfl
  rw [heq]; refine Finset.measurable_fun_sum Finset.univ fun yHat2n _ ↦ ?_
  let fDisc : (Fin n → Fin C) × (Fin n → Fin C) → ℝ := fun yy' ↦
    hLabelShift yy'.1 yy'.2 (firstHalf2n yHat2n) (secondHalf2n yHat2n)
      ((1 / 2 : ℝ) * empLabelL1Dist yy'.1 yy'.2)
  exact ((Kernel.measurable_coe (postPred2nKernel n enc dec)
    (MeasurableSet.singleton yHat2n)).ennreal_toReal).mul
    ((Measurable.of_discrete (f := fDisc)).comp
      ((measurable_datasetLabels.comp measurable_fst).prodMk
        (measurable_datasetLabels.comp (measurable_fst.comp measurable_snd))))

private theorem hD_empRisk_le_integral_postPred2nKernel (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    hD (empRisk enc dec s' w) (empRisk enc dec s w) ≤
      ∫ yHat2n, hD (empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n))
          (empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n))
        ∂(postPred2nKernel n enc dec (s, s', w)) := by
  let μP := postPred2nKernel n enc dec (s, s', w)
  have hprob : IsProbabilityMeasure μP := by dsimp [μP]; infer_instance
  have hCoord : ∀ (j : Fin (2 * n)) (c₀ : Fin C),
      ∫ yHat2n, (if yHat2n j ≠ c₀ then (1 : ℝ) else 0) ∂μP =
        sampleLoss enc dec (concat2n (datasetFeatures s) (datasetFeatures s') j, c₀) w := by
    intro j c₀; dsimp [μP]; rw [postPred2nKernel_apply]
    have hmp := MeasureTheory.measurePreserving_eval
      (fun k : Fin (2 * n) ↦ predKernel enc dec
        (concat2n (datasetFeatures s) (datasetFeatures s') k, w)) j
    have hf : Measurable (fun c : Fin C ↦ if c ≠ c₀ then (1 : ℝ) else 0) := Measurable.of_discrete
    have hmap := integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable
      (μ := Measure.pi (fun k : Fin (2 * n) ↦ predKernel enc dec
        (concat2n (datasetFeatures s) (datasetFeatures s') k, w)))
    rw [hmp.map_eq] at hmap; simpa [sampleLoss_def, ne_comm] using hmap.symm
  have hFirst : ∫ yHat2n, empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n) ∂μP =
      empRisk enc dec s w := by
    simp only [empZeroOneLoss_def, empRisk_def, integral_div,
      integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [firstHalf2n_apply, datasetLabels_apply, i.2] using hCoord ⟨i.1, by omega⟩ (s i).2
  have hSecond : ∫ yHat2n, empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n) ∂μP =
      empRisk enc dec s' w := by
    simp only [empZeroOneLoss_def, empRisk_def, integral_div,
      integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := hCoord ⟨n + i.1, by omega⟩ (s' i).2
    rw [concat2n_apply_ge _ _ (Nat.le_add_right n i.1)] at h; simpa using h
  change hD _ _ ≤ ∫ yHat2n, _ ∂μP
  rw [← hSecond, ← hFirst, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  have hcvx := convexOn_hD.map_sum_le (t := (Finset.univ : Finset (Fin (2 * n) → Fin C)))
    (w := fun z ↦ μP.real {z}) (p := fun z ↦ (empZeroOneLoss (datasetLabels s') (secondHalf2n z),
      empZeroOneLoss (datasetLabels s) (firstHalf2n z)))
    (fun _ _ ↦ measureReal_nonneg) (by simp)
    (fun _ _ ↦ ⟨empZeroOneLoss_mem_Icc _ _, empZeroOneLoss_mem_Icc _ _⟩)
  simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hcvx

private def badTailEvent (n : ℕ) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (δ' : ℝ) : Set (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
      StronglySymmetricPriorSpace C n U) :=
  {pq | ¬ (ENNReal.ofReal (hD (empRisk enc dec pq.1.2.1 pq.1.2.2)
          (empRisk enc dec pq.1.1 pq.1.2.2)) ≤
        ENNReal.ofReal (2 / Real.log 2) *
          ((klDiv (latent2nKernel n enc
              (datasetFeatures pq.1.1, datasetFeatures pq.1.2.1, pq.1.2.2.1))
              (pq.2.toKernel (datasetLabels pq.1.1, datasetLabels pq.1.2.1)) +
            ENNReal.ofReal (Real.log ((n : ℝ) / δ'))) / n) +
        ENNReal.ofReal (condShiftAux n enc dec pq.1.1 pq.1.2.1 pq.1.2.2))}

private theorem measurableSet_badTailEvent [MeasurableSpace.CountablyGenerated U]
    (n : ℕ) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (δ' : ℝ) :
    MeasurableSet (badTailEvent (X := X) (We := We) (Wd := Wd) (C := C) n enc dec δ') := by
  have : MeasurableSpace.CountablyGenerated (Fin (2 * n) → U) :=
    countablyGenerated_finPi (U := U) (2 * n)
  let κ₁ : Kernel (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
      StronglySymmetricPriorSpace C n U) (Fin (2 * n) → U) :=
    (latent2nKernel n enc).comap
      (fun pq ↦ (datasetFeatures pq.1.1, datasetFeatures pq.1.2.1, pq.1.2.2.1)) (by fun_prop)
  let κ₂ : Kernel (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
      StronglySymmetricPriorSpace C n U) (Fin (2 * n) → U) :=
    (evalStronglySymmetricPriorKernel C n U).comap
      (fun pq ↦ (pq.2, (datasetLabels pq.1.1, datasetLabels pq.1.2.1))) (by fun_prop)
  have hmKL : Measurable (fun pq : ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
        StronglySymmetricPriorSpace C n U ↦
      klDiv (latent2nKernel n enc (datasetFeatures pq.1.1, datasetFeatures pq.1.2.1, pq.1.2.2.1))
        (pq.2.toKernel (datasetLabels pq.1.1, datasetLabels pq.1.2.1))) := by
    simpa [κ₁, κ₂] using ProbabilityTheory.Kernel.measurable_klDiv κ₁ κ₂
  have hmPair : Measurable (fun pq : ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
        StronglySymmetricPriorSpace C n U ↦
      (empRisk enc dec pq.1.2.1 pq.1.2.2, empRisk enc dec pq.1.1 pq.1.2.2)) :=
    ((measurable_empRisk enc dec).comp
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
      ((measurable_empRisk enc dec).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hmLHS := ENNReal.measurable_ofReal.comp (measurable_hD.comp hmPair)
  have hmRHS : Measurable (fun pq : ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
        StronglySymmetricPriorSpace C n U ↦
      ENNReal.ofReal (2 / Real.log 2) *
        ((klDiv (latent2nKernel n enc
            (datasetFeatures pq.1.1, datasetFeatures pq.1.2.1, pq.1.2.2.1))
            (pq.2.toKernel (datasetLabels pq.1.1, datasetLabels pq.1.2.1)) +
          ENNReal.ofReal (Real.log ((n : ℝ) / δ'))) / n) +
      ENNReal.ofReal (condShiftAux n enc dec pq.1.1 pq.1.2.1 pq.1.2.2)) :=
    ((measurable_const.mul ((hmKL.add measurable_const).div_const _))).add
      (ENNReal.measurable_ofReal.comp ((measurable_condShiftAux n enc dec).comp measurable_fst))
  exact (measurableSet_le hmLHS hmRHS).compl

private theorem measureReal_badTailEvent_fixed_le (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec]
    (q : StronglySymmetricPriorSpace C n U) {δ' : ℝ} (hδ' : 0 < δ') :
    (baseSS'WLaw μ n alg).real {p | (p, q) ∈ badTailEvent n enc dec δ'} ≤ δ' := by
  by_cases hδ'1 : 1 ≤ δ'
  · exact (measureReal_le_one_of_prob _ _).trans hδ'1
  push Not at hδ'1
  let Q := liftStronglySymmetricPrior (X := X) (We := We) q.toKernel
  have hQsym : IsSymmetricPrior Q := q.isSymmetricPrior_lift_toKernel
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (n : ℝ) * Real.log 2 / 2
  have hc_pos : 0 < c := div_pos (mul_pos hn_pos log_two_pos) zero_lt_two
  let f : ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) →
      (Fin (2 * n) → Fin C) → ℝ :=
    fun p yHat2n ↦ hD (empZeroOneLoss (datasetLabels p.2.1) (secondHalf2n yHat2n))
        (empZeroOneLoss (datasetLabels p.1) (firstHalf2n yHat2n)) -
      hLabelShift (datasetLabels p.1) (datasetLabels p.2.1) (firstHalf2n yHat2n)
        (secondHalf2n yHat2n) ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels p.1)
          (datasetLabels p.2.1))
  let M := fun p ↦ ∫ yHat2n, Real.exp (c * f p yHat2n) ∂(priorPred2nKernel n dec Q p)
  have hM_meas : Measurable M := by
    have heq : M = fun p ↦ ∑ yHat2n : Fin (2 * n) → Fin C,
        (priorPred2nKernel n dec Q p {yHat2n}).toReal * Real.exp (c * f p yHat2n) := by
      ext p; dsimp [M]; rw [integral_fintype Integrable.of_finite]; rfl
    rw [heq]; refine Finset.measurable_fun_sum Finset.univ fun yHat2n _ ↦ ?_
    exact ((Kernel.measurable_coe (priorPred2nKernel n dec Q)
      (MeasurableSet.singleton yHat2n)).ennreal_toReal).mul
      (measurable_priorMgfIntegrand.comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk measurable_const))
  have hM_int : Integrable M (baseSS'WLaw μ n alg) :=
    Integrable.of_mem_Icc 0 n hM_meas.aemeasurable (Filter.Eventually.of_forall fun p ↦
      ⟨integral_nonneg fun _ ↦ (Real.exp_pos _).le, prior_mgf_le_n hn dec Q hQsym p.1 p.2.1 p.2.2⟩)
  have hM_exp_le : ∫ p, M p ∂(baseSS'WLaw μ n alg) ≤ n :=
    (integral_mono hM_int (integrable_const _)
      (fun p ↦ prior_mgf_le_n hn dec Q hQsym p.1 p.2.1 p.2.2)).trans_eq (by simp)
  have hsub : {p | (p, q) ∈ badTailEvent n enc dec δ'} ⊆ {p | (n : ℝ) / δ' ≤ M p} := by
    intro p hp; dsimp only [badTailEvent] at hp
    set K := klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
      (q.toKernel (datasetLabels p.1, datasetLabels p.2.1))
    have h2log_pos : 0 < 2 / Real.log 2 := div_pos zero_lt_two log_two_pos
    have hK_ne_top : K ≠ ⊤ := fun hKtop ↦ hp <| by
      have hdiv_top : (K + ENNReal.ofReal (Real.log ((n : ℝ) / δ'))) / (n : ℝ≥0∞) = ⊤ := by
        rw [hKtop, top_add, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
      rw [hdiv_top, ENNReal.mul_top ((ENNReal.ofReal_pos.mpr h2log_pos).ne'), top_add]; exact le_top
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (μ := postPred2nKernel n enc dec p) (ν := priorPred2nKernel n dec Q p)
      (f := fun yHat2n ↦ c * f p yHat2n) Integrable.of_finite Integrable.of_finite
    have hkl_le : klDiv (postPred2nKernel n enc dec p) (priorPred2nKernel n dec Q p) ≤ K := by
      simpa [Q, K] using klDiv_postPred2nKernel_priorPred2nKernel_le n enc dec Q p.1 p.2.1 p.2.2
    have hdv_real := (ENNReal.ofReal_le_iff_le_toReal hK_ne_top).mp (hdv.trans hkl_le)
    have hint_f : ∫ yHat2n, c * f p yHat2n ∂(postPred2nKernel n enc dec p) =
        c * ((∫ yHat2n, hD (empZeroOneLoss (datasetLabels p.2.1) (secondHalf2n yHat2n))
            (empZeroOneLoss (datasetLabels p.1) (firstHalf2n yHat2n))
          ∂(postPred2nKernel n enc dec p)) - condShiftAux n enc dec p.1 p.2.1 p.2.2) := by
      rw [integral_const_mul]; congr 1; simp only [f, condShiftAux]
      exact integral_sub Integrable.of_finite Integrable.of_finite
    have hhD_le := hD_empRisk_le_integral_postPred2nKernel n enc dec p.1 p.2.1 p.2.2
    have hbound_M : hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2) ≤
        (2 / Real.log 2) * ((K.toReal + Real.log (M p)) / n) +
          condShiftAux n enc dec p.1 p.2.1 p.2.2 := by
      rw [hint_f] at hdv_real
      have h1 : c * (hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2) -
          condShiftAux n enc dec p.1 p.2.1 p.2.2) ≤ K.toReal + Real.log (M p) := by
        nlinarith [hc_pos]
      have h2 := (le_div_iff₀' hc_pos).mpr h1
      have halg : (K.toReal + Real.log (M p)) / c =
          (2 / Real.log 2) * ((K.toReal + Real.log (M p)) / n) := by
        dsimp [c]; have := hn_pos.ne'; have := log_two_pos.ne'; field_simp
      linarith
    have hlog_nd_pos : 0 < Real.log ((n : ℝ) / δ') :=
      Real.log_pos ((one_lt_div hδ').mpr (hδ'1.trans_le (by exact_mod_cast (by omega : 1 ≤ n))))
    have hrhs_eq : ENNReal.ofReal (2 / Real.log 2) *
          ((K + ENNReal.ofReal (Real.log ((n : ℝ) / δ'))) / n) +
          ENNReal.ofReal (condShiftAux n enc dec p.1 p.2.1 p.2.2) =
        ENNReal.ofReal ((2 / Real.log 2) * ((K.toReal + Real.log ((n : ℝ) / δ')) / n) +
          condShiftAux n enc dec p.1 p.2.1 p.2.2) := by
      rw [ENNReal.ofReal_add (by positivity) (condShiftAux_nonneg n enc dec p.1 p.2.1 p.2.2),
        ENNReal.ofReal_mul h2log_pos.le, ENNReal.ofReal_div_of_pos hn_pos,
        ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nd_pos.le,
        ENNReal.ofReal_toReal hK_ne_top, ENNReal.ofReal_natCast]
    change ¬ _ ≤ _ at hp; rw [hrhs_eq] at hp
    have hgt : (2 / Real.log 2) * ((K.toReal + Real.log ((n : ℝ) / δ')) / n) +
          condShiftAux n enc dec p.1 p.2.1 p.2.2 <
        hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2) := by
      by_contra hle; push Not at hle; exact hp (ENNReal.ofReal_le_ofReal hle)
    have hlog_lt : Real.log ((n : ℝ) / δ') < Real.log (M p) := by
      have hmul_lt : (2 / Real.log 2) * ((K.toReal + Real.log ((n : ℝ) / δ')) / n) <
          (2 / Real.log 2) * ((K.toReal + Real.log (M p)) / n) := by linarith
      have hsum_lt := (div_lt_div_iff_of_pos_right hn_pos).mp
        (lt_of_mul_lt_mul_left hmul_lt h2log_pos.le)
      linarith
    have hM_pos : 0 < M p := (integral_pos_iff_support_of_nonneg
      (fun _ ↦ (Real.exp_pos _).le) Integrable.of_finite).mpr
      (by rw [show (Function.support fun yHat2n ↦ Real.exp (c * f p yHat2n)) = Set.univ by
            ext; simp [(Real.exp_pos _).ne']]; simp)
    exact ((Real.log_lt_log_iff (div_pos hn_pos hδ') hM_pos).mp hlog_lt).le
  have hnd_pos : 0 < (n : ℝ) / δ' := div_pos hn_pos hδ'
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    hM_int ((n : ℝ) / δ')
  have hchain := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hnd_pos.le).trans
    (hmarkov.trans hM_exp_le)
  exact le_of_mul_le_mul_left (hchain.trans_eq (by field_simp [hδ'.ne'])) hnd_pos

private lemma measurable_compProd_slice
    (μS : Measure (Fin n → X × Fin C)) [IsProbabilityMeasure μS]
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsMarkovKernel T]
    {R : Set (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
      StronglySymmetricPriorSpace C n U)} (hR : MeasurableSet R) :
    Measurable (fun sv : (Fin n → X × Fin C) × V ↦
      (μS ⊗ₘ T.comap (eV g sv.2) (measurable_eV hg sv.2))
        {sq | ((sq.1, sv.1, g (sq.1, sv.2)), sq.2) ∈ R}) := by
  let κBig : Kernel ((Fin n → X × Fin C) × V)
      ((Fin n → X × Fin C) × StronglySymmetricPriorSpace C n U) :=
    Kernel.const _ μS ⊗ₖ T.comap (fun p : ((Fin n → X × Fin C) × V) × (Fin n → X × Fin C) ↦
      eV g p.1.2 p.2) (by unfold eV; fun_prop)
  have hBig : MeasurableSet {p : ((Fin n → X × Fin C) × V) ×
      ((Fin n → X × Fin C) × StronglySymmetricPriorSpace C n U) |
      ((p.2.1, p.1.1, g (p.2.1, p.1.2)), p.2.2) ∈ R} :=
    hR.preimage (((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (hg.comp
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))))).prodMk (measurable_snd.comp measurable_snd))
  have heq : (fun sv : (Fin n → X × Fin C) × V ↦
        (μS ⊗ₘ T.comap (eV g sv.2) (measurable_eV hg sv.2))
          {sq | ((sq.1, sv.1, g (sq.1, sv.2)), sq.2) ∈ R}) =
      fun sv ↦ κBig sv (Prod.mk sv ⁻¹' {p |
        ((p.2.1, p.1.1, g (p.2.1, p.1.2)), p.2.2) ∈ R}) := by
    ext sv; dsimp [κBig]; rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]; rfl
  rw [heq]; exact Kernel.measurable_kernel_prodMk_left hBig

private lemma integral_prod_slice_le [MeasurableSpace.CountablyGenerated U]
    (hn : 3 ≤ n) (μ : Measure (X × Fin C)) [IsProbabilityMeasure μ]
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel T]
    {δ' : ℝ} (hδ' : 0 < δ') (v : V) :
    let μS := sampleLaw μ n
    let κv := T.comap (eV g v) (measurable_eV hg v)
    let R := badTailEvent (X := X) (We := We) (Wd := Wd) (C := C) n enc dec δ'
    let E : (Fin n → X × Fin C) →
        Set ((Fin n → X × Fin C) × StronglySymmetricPriorSpace C n U) :=
      fun s' ↦ {sq | ((sq.1, s', g (sq.1, v)), sq.2) ∈ R}
    Measurable (fun s' ↦ (μS.prod (κv ∘ₘ μS)) (E s')) ∧
      ∫ s', (μS.prod (κv ∘ₘ μS)).real (E s') ∂μS ≤ δ' := by
  intro μS κv R E
  have hR_meas : MeasurableSet R :=
    measurableSet_badTailEvent (X := X) (We := We) (Wd := Wd) (C := C) n enc dec δ'
  have hm_prod_slice : Measurable (fun s' : Fin n → X × Fin C ↦
      (μS.prod (κv ∘ₘ μS)) (E s')) :=
    measurable_measure_prodMk_left (hR_meas.preimage (((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (hg.comp ((measurable_fst.comp measurable_snd).prodMk
        measurable_const)))).prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨hm_prod_slice, ?_⟩
  let νv := κv ∘ₘ μS
  have hprob_νv : IsProbabilityMeasure νv := by dsimp [νv]; infer_instance
  let algv : Kernel (Fin n → X × Fin C) (We × Wd) :=
    Kernel.deterministic (fun s ↦ g (s, v)) (hg.comp (measurable_id.prodMk measurable_const))
  have hE_meas : ∀ s', MeasurableSet (E s') := fun s' ↦ hR_meas.preimage
    ((measurable_fst.prodMk ((measurable_const (a := s')).prodMk
      (hg.comp (measurable_fst.prodMk (measurable_const (a := v)))))).prodMk measurable_snd)
  have hFub : ∫⁻ s', (μS.prod νv) (E s') ∂μS =
      ∫⁻ q, (baseSS'WLaw μ n algv) {p | (p, q) ∈ R} ∂νv := by
    have h1 : ∀ s', (μS.prod νv) (E s') =
        ∫⁻ q, μS {s | ((s, s', g (s, v)), q) ∈ R} ∂νv := fun s' ↦ by
      have hInd : Measurable ((E s').indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator (hE_meas s')
      rw [← lintegral_indicator_one (hE_meas s')]
      change ∫⁻ sq, (E s').indicator (fun _ ↦ (1 : ℝ≥0∞)) sq ∂(μS.prod νv) = _
      rw [MeasureTheory.lintegral_prod_symm _ hInd.aemeasurable]
      refine lintegral_congr fun q ↦ ?_
      have hm_set : MeasurableSet {s : Fin n → X × Fin C | ((s, s', g (s, v)), q) ∈ R} :=
        hR_meas.preimage ((measurable_id.prodMk ((measurable_const (a := s')).prodMk
          (hg.comp (measurable_id.prodMk (measurable_const (a := v)))))).prodMk
            (measurable_const (a := q)))
      rw [← lintegral_indicator_one hm_set]
      exact lintegral_congr fun s ↦ by
        by_cases hm : ((s, s', g (s, v)), q) ∈ R <;> simp [Set.indicator, E, hm]
    simp_rw [h1]
    have hm_joint_sq : Measurable (fun sq : (Fin n → X × Fin C) ×
        StronglySymmetricPriorSpace C n U ↦ μS {s | ((s, sq.1, g (s, v)), sq.2) ∈ R}) :=
      measurable_measure_prodMk_right (hR_meas.preimage
        ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (hg.comp (measurable_fst.prodMk (measurable_const (a := v)))))).prodMk
            (measurable_snd.comp measurable_snd)))
    rw [MeasureTheory.lintegral_lintegral_swap hm_joint_sq.aemeasurable]
    refine lintegral_congr fun q ↦ ?_
    have hRq : MeasurableSet {p | (p, q) ∈ R} :=
      hR_meas.preimage (measurable_id.prodMk measurable_const)
    rw [baseSS'WLaw_def, Measure.compProd_apply hRq]
    have hm_s'_s : Measurable (Function.uncurry fun s' s : Fin n → X × Fin C ↦
        ({p | (p, q) ∈ R}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, s', g (s, v)))) :=
      (measurable_const.indicator hRq).comp (measurable_snd.prodMk
        (measurable_fst.prodMk (hg.comp (measurable_snd.prodMk (measurable_const (a := v))))))
    calc ∫⁻ s', μS {s | ((s, s', g (s, v)), q) ∈ R} ∂μS
        = ∫⁻ s', ∫⁻ s, {p | (p, q) ∈ R}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, s', g (s, v))
            ∂μS ∂μS := lintegral_congr fun s' ↦ by
            have hRq_s' : MeasurableSet
                {s : Fin n → X × Fin C | (s, s', g (s, v)) ∈ {p | (p, q) ∈ R}} :=
              hRq.preimage (measurable_id.prodMk ((measurable_const (a := s')).prodMk
                (hg.comp (measurable_id.prodMk (measurable_const (a := v))))))
            change μS {s | (s, s', g (s, v)) ∈ {p | (p, q) ∈ R}} = _
            rw [← lintegral_indicator_one hRq_s']; rfl
      _ = ∫⁻ s, ∫⁻ s', {p | (p, q) ∈ R}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, s', g (s, v))
            ∂μS ∂μS := MeasureTheory.lintegral_lintegral_swap hm_s'_s.aemeasurable
      _ = ∫⁻ s, (Kernel.const (Fin n → X × Fin C) μS ×ₖ algv) s
            (Prod.mk s ⁻¹' {p | (p, q) ∈ R}) ∂μS := lintegral_congr fun s ↦ by
            rw [Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply,
              Measure.prod_apply (measurable_prodMk_left hRq)]
            exact lintegral_congr fun s' ↦ by
              rw [Measure.dirac_apply' _ (measurable_prodMk_left (measurable_prodMk_left hRq))]
              by_cases hmem : ((s, s', g (s, v)), q) ∈ R <;> simp [Set.indicator, hmem]
  have hm_rhs : Measurable (fun q ↦ (baseSS'WLaw μ n algv) {p | (p, q) ∈ R}) :=
    measurable_measure_prodMk_right hR_meas
  have hInt_eq : ∫ s', (μS.prod νv).real (E s') ∂μS =
      ∫ q, (baseSS'WLaw μ n algv).real {p | (p, q) ∈ R} ∂νv := by
    simp only [measureReal_def]
    rw [integral_toReal hm_prod_slice.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _), hFub,
      ← integral_toReal hm_rhs.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  rw [hInt_eq]
  have hint_q : Integrable (fun q ↦ (baseSS'WLaw μ n algv).real {p | (p, q) ∈ R}) νv :=
    Integrable.of_mem_Icc 0 1 hm_rhs.ennreal_toReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one_of_prob _ _⟩)
  exact (integral_mono hint_q (integrable_const δ')
    (fun q ↦ measureReal_badTailEvent_fixed_le hn μ algv enc dec q hδ')).trans_eq (by simp)

/-- General seed-uniform $\beta$-approximate max-information tail generalization bound: if
$\mathcal{T}$ has $(\delta / 2, k)$-seed max-information, then the $h_D$ empirical contrast bound
holds with probability at least $1 - \delta$. -/
theorem hasSeedMaxInfo_prior_tail_bound_ennreal [MeasurableSpace.CountablyGenerated U]
    (hn : 3 ≤ n) (μ : Measure (X × Fin C)) (μV : Measure V)
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV]
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel T]
    {δ k : ℝ} (hδ : 0 < δ) (hMax : HasSeedMaxInfo μ g hg T (δ / 2) k) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | ENNReal.ofReal (hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2)))) ≤
          ENNReal.ofReal (2 / Real.log 2) *
            ((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) +
              ENNReal.ofReal (Real.log (2 * (n : ℝ) / δ) + k)) / n) +
          ENNReal.ofReal
            (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
              ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2))))} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  push Not at hδ1
  let δ' : ℝ := δ * Real.exp (-k) / 2
  have hδ'_pos : 0 < δ' := by positivity
  have hlog_eq : Real.log ((n : ℝ) / δ') = Real.log (2 * (n : ℝ) / δ) + k := by
    have hdiv : (n : ℝ) / δ' = (2 * (n : ℝ) / δ) * Real.exp k := by
      dsimp [δ']; rw [Real.exp_neg]; field_simp [hδ.ne', (Real.exp_pos k).ne']
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hdiv, Real.log_mul (by positivity) (Real.exp_pos k).ne', Real.log_exp]
  let R := badTailEvent (X := X) (U := U) (We := We) (Wd := Wd) (C := C) n enc dec δ'
  have hR_meas : MeasurableSet R := measurableSet_badTailEvent n enc dec δ'
  let mapR : (((Fin n → X × Fin C) × (Fin n → X × Fin C) × V) ×
      StronglySymmetricPriorSpace C n U) →
      (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) ×
      StronglySymmetricPriorSpace C n U) := fun r ↦ ((r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)), r.2)
  have hmapR : Measurable mapR := by unfold mapR; fun_prop
  let Bad := mapR ⁻¹' R
  have hBad_meas : MeasurableSet Bad := hmapR hR_meas
  refine le_trans ?_ (measureReal_mono (s₁ := Badᶜ) fun r hr ↦ by
    simpa [Bad, mapR, R, badTailEvent, condShiftAux, hlog_eq] using hr)
  rw [probReal_compl_eq_one_sub hBad_meas]
  suffices (seedPriorJointLaw μ μV g hg T).real Bad ≤ δ by linarith
  let μS := sampleLaw μ n
  let κ : V → Kernel (Fin n → X × Fin C) (StronglySymmetricPriorSpace C n U) :=
    fun v ↦ T.comap (eV g v) (measurable_eV hg v)
  let E : (Fin n → X × Fin C) × V →
      Set ((Fin n → X × Fin C) × StronglySymmetricPriorSpace C n U) :=
    fun sv ↦ {sq | ((sq.1, sv.1, g (sq.1, sv.2)), sq.2) ∈ R}
  have hE_meas : ∀ sv, MeasurableSet (E sv) := fun sv ↦ hR_meas.preimage
    ((measurable_fst.prodMk ((measurable_const (a := sv.1)).prodMk
      (hg.comp (measurable_fst.prodMk (measurable_const (a := sv.2)))))).prodMk measurable_snd)
  have hJoint_eq : (seedPriorJointLaw μ μV g hg T) Bad =
      ∫⁻ sv, (μS ⊗ₘ κ sv.2) (E sv) ∂(μS.prod μV) := by
    rw [seedPriorJointLaw_def, Measure.compProd_apply hBad_meas]
    have hm1 : Measurable (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × V ↦
        (T.comap (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × V ↦ eV g p.2.2 p.1)
          (by unfold eV; fun_prop)) p (Prod.mk p ⁻¹' Bad)) :=
      Kernel.measurable_kernel_prodMk_left hBad_meas
    rw [MeasureTheory.lintegral_prod_symm _ hm1.aemeasurable]
    exact lintegral_congr fun sv ↦ by rw [Measure.compProd_apply (hE_meas sv)]; rfl
  have hm_joint_slice : Measurable (fun sv : (Fin n → X × Fin C) × V ↦
      (μS ⊗ₘ κ sv.2) (E sv)) :=
    measurable_compProd_slice μS g hg T hR_meas
  have hJoint_real : (seedPriorJointLaw μ μV g hg T).real Bad =
      ∫ sv, (μS ⊗ₘ κ sv.2).real (E sv) ∂(μS.prod μV) := by
    rw [measureReal_def, hJoint_eq, ← integral_toReal hm_joint_slice.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]; rfl
  have hint_joint : Integrable (fun sv ↦ (μS ⊗ₘ κ sv.2).real (E sv)) (μS.prod μV) :=
    Integrable.of_mem_Icc 0 1 hm_joint_slice.ennreal_toReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one_of_prob _ _⟩)
  rw [hJoint_real, MeasureTheory.integral_prod_symm _ hint_joint]
  have hv_le : ∀ v : V, ∫ s', (μS ⊗ₘ κ v).real (E (s', v)) ∂μS ≤ δ := fun v ↦ by
    obtain ⟨hm_prod_slice_v, hProd_v_le⟩ :=
      integral_prod_slice_le hn μ g hg enc dec T hδ'_pos v
    have hint_prod : Integrable (fun s' ↦ (μS.prod (κ v ∘ₘ μS)).real (E (s', v))) μS :=
      Integrable.of_mem_Icc 0 1 hm_prod_slice_v.ennreal_toReal.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one_of_prob _ _⟩)
    have hm1_v : Measurable (fun s' : Fin n → X × Fin C ↦ (μS ⊗ₘ κ v) (E (s', v))) :=
      hm_joint_slice.comp (measurable_id.prodMk measurable_const)
    have hint1 : Integrable (fun s' ↦ (μS ⊗ₘ κ v).real (E (s', v))) μS :=
      Integrable.of_mem_Icc 0 1 hm1_v.ennreal_toReal.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one_of_prob _ _⟩)
    have hstep1 := integral_mono (g := fun s' ↦
        Real.exp k * (μS.prod (κ v ∘ₘ μS)).real (E (s', v)) + δ / 2) hint1
      ((hint_prod.const_mul (Real.exp k)).add (integrable_const (δ / 2))) fun s' ↦
        InformationTheory.hasApproxMaxInfo_iff.mp (hasSeedMaxInfo_iff.mp hMax v) (hE_meas (s', v))
    rw [integral_add (hint_prod.const_mul _) (integrable_const _), integral_const_mul] at hstep1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hstep1
    have hδ_calc : Real.exp k * δ' + δ / 2 = δ := by
      dsimp [δ']; rw [Real.exp_neg]; field_simp [(Real.exp_pos k).ne']; ring
    linarith [hProd_v_le, mul_le_mul_of_nonneg_left hProd_v_le (Real.exp_pos k).le]
  exact (integral_mono hint_joint.integral_prod_right (integrable_const δ) hv_le).trans_eq (by simp)

private theorem dp_tail_from_maxInfo_ennreal [MeasurableSpace.CountablyGenerated U]
    (hn : 3 ≤ n) (μ : Measure (X × Fin C)) (μV : Measure V)
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV]
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel T]
    {δ pen : ℝ} (hδ : 0 < δ) (hpen : δ < 1 → 0 ≤ pen)
    (hMax : δ < 1 → HasSeedMaxInfo μ g hg T (δ / 2) ((n : ℝ) * pen)) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | ENNReal.ofReal (hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2)))) ≤
          ENNReal.ofReal (2 / Real.log 2) *
            ((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) +
              ENNReal.ofReal (Real.log (2 * (n : ℝ) / δ))) / n) +
          ENNReal.ofReal
            (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
              ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          ENNReal.ofReal ((2 / Real.log 2) * pen)} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  push Not at hδ1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : 0 ≤ (n : ℝ) * pen := mul_nonneg hn_pos.le (hpen hδ1)
  have hgen := hasSeedMaxInfo_prior_tail_bound_ennreal hn μ μV g hg enc dec T hδ (hMax hδ1)
  refine hgen.trans (measureReal_mono fun r hr ↦ ?_)
  have hlog2n : 0 < Real.log (2 * (n : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ).mpr (hδ1.trans_le (by exact_mod_cast (by omega : 1 ≤ 2 * n))))
  have h2log_nn : 0 ≤ 2 / Real.log 2 := (div_pos zero_lt_two log_two_pos).le
  have hsplit : ENNReal.ofReal (2 / Real.log 2) *
        ((klDiv (latent2nKernel n enc
            (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
            (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) +
          ENNReal.ofReal (Real.log (2 * (n : ℝ) / δ) + (n : ℝ) * pen)) / n) =
      ENNReal.ofReal (2 / Real.log 2) *
        ((klDiv (latent2nKernel n enc
            (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
            (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) +
          ENNReal.ofReal (Real.log (2 * (n : ℝ) / δ))) / n) +
      ENNReal.ofReal ((2 / Real.log 2) * pen) := by
    rw [ENNReal.ofReal_add hlog2n.le hk0, ← add_assoc, ENNReal.add_div, mul_add]
    congr 1
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm,
      ← ENNReal.ofReal_div_of_pos hn_pos, mul_div_cancel_left₀ pen hn_pos.ne',
      ← ENNReal.ofReal_mul h2log_nn]
  rw [Set.mem_ofPred] at hr ⊢
  refine le_trans hr ?_
  rw [hsplit]; exact le_of_eq (by ac_rfl)

private theorem dp_tail_ennreal_to_real (hn : 3 ≤ n) (μ : Measure (X × Fin C)) (μV : Measure V)
    (g : (Fin n → X × Fin C) × V → We × Wd) (hg : Measurable g)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV] [IsMarkovKernel T]
    {δ pen : ℝ} (hδ : 0 < δ) (hpen : δ < 1 → 0 ≤ pen)
    (henn : 1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | ENNReal.ofReal (hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2)))) ≤
          ENNReal.ofReal (2 / Real.log 2) *
            ((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) +
              ENNReal.ofReal (Real.log (2 * (n : ℝ) / δ))) / n) +
          ENNReal.ofReal
            (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
              ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          ENNReal.ofReal ((2 / Real.log 2) * pen)})
    (hKL : ∀ᵐ r ∂(seedPriorJointLaw μ μV g hg T),
      klDiv (latent2nKernel n enc
          (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
        (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≠ ⊤) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2))) ≤
          (2 / Real.log 2) *
            (((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))).toReal +
              Real.log (2 * (n : ℝ) / δ)) / n) +
          (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
              (firstHalf2n yHat2n) (secondHalf2n yHat2n)
              ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
            ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          (2 / Real.log 2) * pen} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  push Not at hδ1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2n : 0 < Real.log (2 * (n : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ).mpr (hδ1.trans_le (by exact_mod_cast (by omega : 1 ≤ 2 * n))))
  have h2log_nn : 0 ≤ 2 / Real.log 2 := (div_pos zero_lt_two log_two_pos).le
  have hpen_nn : 0 ≤ pen := hpen hδ1
  refine henn.trans (measureReal_le_of_ae_imp (hKL.mono fun r hfin hr ↦ ?_))
  have hcs_nn := condShiftAux_nonneg n enc dec r.1.1 r.1.2.1 (g (r.1.1, r.1.2.2))
  dsimp only [condShiftAux] at hcs_nn
  set K := klDiv (latent2nKernel n enc
    (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
    (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))
  have hr' : ENNReal.ofReal (hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
        (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2)))) ≤
      ENNReal.ofReal ((2 / Real.log 2) * ((K.toReal + Real.log (2 * (n : ℝ) / δ)) / n) +
        (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
            (firstHalf2n yHat2n) (secondHalf2n yHat2n)
            ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
          ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
        (2 / Real.log 2) * pen) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) hcs_nn, ENNReal.ofReal_mul h2log_nn,
      ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_add ENNReal.toReal_nonneg hlog2n.le,
      ENNReal.ofReal_toReal hfin, ENNReal.ofReal_natCast]
    exact hr
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hr'

/-- Extended-nonnegative tail generalization bound for an $\varepsilon_p$-differentially private
prior mechanism ($n \ge 3$) with the classical differential-privacy max-information penalty. -/
theorem dp_prior_tail_bound_ennreal [MeasurableSpace.CountablyGenerated U] (hn : 3 ≤ n)
    (μ : Measure (X × Fin C)) (μV : Measure V) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV] [IsMarkovKernel enc] [IsMarkovKernel dec]
    [IsMarkovKernel T] {εp δ : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hδ : 0 < δ) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | ENNReal.ofReal (hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2)))) ≤
          ENNReal.ofReal (2 / Real.log 2) *
            ((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) +
              ENNReal.ofReal (Real.log (2 * (n : ℝ) / δ))) / n) +
          ENNReal.ofReal
            (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
              ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          ENNReal.ofReal ((2 / Real.log 2) *
            ((1 / 2 : ℝ) * εp ^ 2 + εp * Real.sqrt (Real.log (4 / δ) / (2 * n))))} := by
  refine dp_tail_from_maxInfo_ennreal hn μ μV g hg enc dec T hδ (fun _ ↦ by positivity) fun hδ1 ↦ ?_
  have hMax := hDP.hasSeedMaxInfo μ hg hεp (by positivity : 0 < δ / 2) (by linarith)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog4 : 0 < Real.log (4 / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  have hk_eq : (n : ℝ) / 2 * εp ^ 2 + εp * Real.sqrt ((n : ℝ) * Real.log (2 / (δ / 2)) / 2) =
      (n : ℝ) * ((1 / 2 : ℝ) * εp ^ 2 + εp * Real.sqrt (Real.log (4 / δ) / (2 * n))) := by
    rw [show 2 / (δ / 2) = 4 / δ by ring, mul_add, ← mul_assoc,
      show (n : ℝ) * (1 / 2) = (n : ℝ) / 2 by ring]
    congr 1; rw [mul_left_comm (n : ℝ) εp]; congr 1
    have hsq : Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (Real.log (4 / δ) / (2 * n)) =
        Real.sqrt ((n : ℝ) * Real.log (4 / δ) / 2) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hn_pos.ne']
    rw [Real.sqrt_sq hn_pos.le] at hsq; exact hsq.symm
  rwa [hk_eq] at hMax

/-- Real-valued tail generalization bound for an $\varepsilon_p$-differentially private prior
mechanism ($n \ge 3$) under almost-everywhere finite KL divergence. -/
theorem dp_prior_tail_bound [MeasurableSpace.CountablyGenerated U] (hn : 3 ≤ n)
    (μ : Measure (X × Fin C)) (μV : Measure V) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV] [IsMarkovKernel enc] [IsMarkovKernel dec]
    [IsMarkovKernel T] {εp δ : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hδ : 0 < δ) (hKL : ∀ᵐ r ∂(seedPriorJointLaw μ μV g hg T),
      klDiv (latent2nKernel n enc
          (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
        (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≠ ⊤) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2))) ≤
          (2 / Real.log 2) *
            (((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))).toReal +
              Real.log (2 * (n : ℝ) / δ)) / n) +
          (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
              (firstHalf2n yHat2n) (secondHalf2n yHat2n)
              ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
            ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          (2 / Real.log 2) *
            ((1 / 2 : ℝ) * εp ^ 2 + εp * Real.sqrt (Real.log (4 / δ) / (2 * n)))} :=
  dp_tail_ennreal_to_real hn μ μV g hg enc dec T hδ (fun _ ↦ by positivity)
    (dp_prior_tail_bound_ennreal hn μ μV g hg enc dec T hεp hDP hδ) hKL

/-- Specialization of `dp_prior_tail_bound` to $n \ge 10$. -/
theorem dp_prior_tail_bound_ge_ten [MeasurableSpace.CountablyGenerated U] (hn : 10 ≤ n)
    (μ : Measure (X × Fin C)) (μV : Measure V) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV] [IsMarkovKernel enc] [IsMarkovKernel dec]
    [IsMarkovKernel T] {εp δ : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hδ : 0 < δ) (hKL : ∀ᵐ r ∂(seedPriorJointLaw μ μV g hg T),
      klDiv (latent2nKernel n enc
          (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
        (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≠ ⊤) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2))) ≤
          (2 / Real.log 2) *
            (((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))).toReal +
              Real.log (2 * (n : ℝ) / δ)) / n) +
          (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
              (firstHalf2n yHat2n) (secondHalf2n yHat2n)
              ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
            ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          (2 / Real.log 2) *
            ((1 / 2 : ℝ) * εp ^ 2 + εp * Real.sqrt (Real.log (4 / δ) / (2 * n)))} :=
  dp_prior_tail_bound (by omega) μ μV g hg enc dec T hεp hDP hδ hKL

/-- Extended-nonnegative tail generalization bound for an $\varepsilon_p$-differentially private
prior mechanism ($n \ge 3$) with the sharp Hoeffding privacy-loss penalty. -/
theorem dp_prior_tail_bound_sharp_ennreal [MeasurableSpace.CountablyGenerated U] (hn : 3 ≤ n)
    (μ : Measure (X × Fin C)) (μV : Measure V) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV] [IsMarkovKernel enc] [IsMarkovKernel dec]
    [IsMarkovKernel T] {εp δ : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hδ : 0 < δ) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | ENNReal.ofReal (hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2)))) ≤
          ENNReal.ofReal (2 / Real.log 2) *
            ((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) +
              ENNReal.ofReal (Real.log (2 * (n : ℝ) / δ))) / n) +
          ENNReal.ofReal
            (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
              ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          ENNReal.ofReal ((2 / Real.log 2) *
            ((1 / 8 : ℝ) * εp ^ 2 + εp * Real.sqrt (Real.log (2 / δ) / (2 * n))))} := by
  refine dp_tail_from_maxInfo_ennreal hn μ μV g hg enc dec T hδ (fun _ ↦ by positivity) fun hδ1 ↦ ?_
  have hMax := hDP.hasSeedMaxInfo_sharp μ hg hεp (by positivity : 0 < δ / 2) (by linarith)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  have hk_eq : (n : ℝ) / 8 * εp ^ 2 + εp * Real.sqrt ((n : ℝ) * Real.log (1 / (δ / 2)) / 2) =
      (n : ℝ) * ((1 / 8 : ℝ) * εp ^ 2 + εp * Real.sqrt (Real.log (2 / δ) / (2 * n))) := by
    rw [show 1 / (δ / 2) = 2 / δ by ring, mul_add, ← mul_assoc,
      show (n : ℝ) * (1 / 8) = (n : ℝ) / 8 by ring]
    congr 1; rw [mul_left_comm (n : ℝ) εp]; congr 1
    have hsq : Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (Real.log (2 / δ) / (2 * n)) =
        Real.sqrt ((n : ℝ) * Real.log (2 / δ) / 2) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hn_pos.ne']
    rw [Real.sqrt_sq hn_pos.le] at hsq; exact hsq.symm
  rwa [hk_eq] at hMax

/-- Real-valued sharp Hoeffding tail generalization bound for an $\varepsilon_p$-differentially
private prior mechanism ($n \ge 3$) under almost-everywhere finite KL divergence. -/
theorem dp_prior_tail_bound_sharp [MeasurableSpace.CountablyGenerated U] (hn : 3 ≤ n)
    (μ : Measure (X × Fin C)) (μV : Measure V) (g : (Fin n → X × Fin C) × V → We × Wd)
    (hg : Measurable g) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (T : Kernel ((Fin n → X × Fin C) × (We × Wd)) (StronglySymmetricPriorSpace C n U))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μV] [IsMarkovKernel enc] [IsMarkovKernel dec]
    [IsMarkovKernel T] {εp δ : ℝ} (hεp : 0 ≤ εp) (hDP : IsDifferentiallyPrivatePrior g T εp)
    (hδ : 0 < δ) (hKL : ∀ᵐ r ∂(seedPriorJointLaw μ μV g hg T),
      klDiv (latent2nKernel n enc
          (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
        (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1)) ≠ ⊤) :
    1 - δ ≤ (seedPriorJointLaw μ μV g hg T).real
      {r | hD (empRisk enc dec r.1.2.1 (g (r.1.1, r.1.2.2)))
            (empRisk enc dec r.1.1 (g (r.1.1, r.1.2.2))) ≤
          (2 / Real.log 2) *
            (((klDiv (latent2nKernel n enc
                (datasetFeatures r.1.1, datasetFeatures r.1.2.1, (g (r.1.1, r.1.2.2)).1))
                (r.2.toKernel (datasetLabels r.1.1, datasetLabels r.1.2.1))).toReal +
              Real.log (2 * (n : ℝ) / δ)) / n) +
          (∫ yHat2n, hLabelShift (datasetLabels r.1.1) (datasetLabels r.1.2.1)
              (firstHalf2n yHat2n) (secondHalf2n yHat2n)
              ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels r.1.1) (datasetLabels r.1.2.1))
            ∂(postPred2nKernel n enc dec (r.1.1, r.1.2.1, g (r.1.1, r.1.2.2)))) +
          (2 / Real.log 2) *
            ((1 / 8 : ℝ) * εp ^ 2 + εp * Real.sqrt (Real.log (2 / δ) / (2 * n)))} :=
  dp_tail_ennreal_to_real hn μ μV g hg enc dec T hδ (fun _ ↦ by positivity)
    (dp_prior_tail_bound_sharp_ennreal hn μ μV g hg enc dec T hεp hDP hδ) hKL

end DPTailBounds

end Papers.arxiv_2502_15540
