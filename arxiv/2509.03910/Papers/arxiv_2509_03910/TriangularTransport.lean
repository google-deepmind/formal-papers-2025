module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Brune, Marcello Carioni, Tristan
   van Leeuwen, Lasse Veenstra, "An invertible generative model for forward and inverse
   problems", arXiv:2509.03910 (v2), https://arxiv.org/abs/2509.03910. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Triangular Transport Maps and Conditional Sampling

This module formalizes Section 2 of Brune, Carioni, van Leeuwen, and
Veenstra (`arXiv:2509.03910v2`), establishing the disintegration framework, invertible lower- and
upper-triangular measurable equivalences, and conditional sampling via Knothe–Rosenblatt-type
triangular transport maps.

## Main definitions

* `Papers.arxiv_2509_03910.posteriorKernel`: the posterior Markov kernel $\mu_{U \mid F}$
  obtained by disintegrating the swapped joint measure $\mu_{U,F}$.
* `Papers.arxiv_2509_03910.pushforwardKernel`: the Markov kernel $u \mapsto (T(u, \cdot))_\# \nu$
  induced by a jointly measurable family of maps.
* `Papers.arxiv_2509_03910.LowerTriangularEquiv`: invertible lower-triangular measurable
  equivalence $F(x, y) = (F_1(x), F_2(x, y))$ with lower-triangular inverse
  $G(u, f) = (G_1(u), G_2(u, f))$.
* `Papers.arxiv_2509_03910.UpperTriangularEquiv`: invertible upper-triangular measurable
  equivalence $F(x, y) = (F_1(x, y), F_2(y))$ with upper-triangular inverse
  $G(u, f) = (G_1(u, f), G_2(f))$.
* `Papers.arxiv_2509_03910.LowerTriangularEquiv.likelihoodEquiv` and
  `Papers.arxiv_2509_03910.UpperTriangularEquiv.posteriorEquiv`: conditional sampling maps
  $F_{\mathrm{like}}(\cdot; u) = \widecheck{F}_2(\widecheck{F}_1^{-1}(u), \cdot)$ and
  $F_{\mathrm{post}}(\cdot; f) = \widehat{F}_1(\cdot, \widehat{F}_2^{-1}(f))$.

## Main statements

* `Papers.arxiv_2509_03910.LowerTriangularEquiv.likelihood_pushforward_condKernel`: conditional
  likelihood sampling from a lower-triangular transport map pushing forward $\mu_X \otimes \mu_Y$
  to $\mu_{U,F}$.
* `Papers.arxiv_2509_03910.UpperTriangularEquiv.posterior_pushforward_condKernel`: conditional
  posterior sampling from an upper-triangular transport map pushing forward $\mu_X \otimes \mu_Y$
  to $\mu_{U,F}$.

## Source correspondence

* Definition 2.1: `LowerTriangularEquiv`.
* Definition 2.2: `UpperTriangularEquiv`.
* Lemma 2.3: `LowerTriangularEquiv.likelihood_pushforward_condKernel`.
* Lemma 2.4: `UpperTriangularEquiv.posterior_pushforward_condKernel`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_03910

section Disintegration

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The posterior disintegration kernel $\mu_{U \mid F}$ of a joint measure $\mu$ on
$\alpha \times \beta$, defined as the conditional kernel of the swapped measure
`μ.map Prod.swap`. -/
noncomputable def posteriorKernel (μ : Measure (α × β)) [IsFiniteMeasure μ]
    [StandardBorelSpace α] [Nonempty α] : Kernel β α :=
  (μ.map Prod.swap).condKernel

/-- Definitional equation for `posteriorKernel`. -/
theorem posteriorKernel_def (μ : Measure (α × β)) [IsFiniteMeasure μ]
    [StandardBorelSpace α] [Nonempty α] :
    posteriorKernel μ = (μ.map Prod.swap).condKernel := by
  rfl

/-- Disintegration identity for `posteriorKernel` on standard Borel spaces: composing the second
marginal `μ.snd` with `posteriorKernel μ` recovers the swapped joint measure `μ.map Prod.swap`. -/
theorem compProd_snd_posteriorKernel (μ : Measure (α × β)) [IsFiniteMeasure μ]
    [StandardBorelSpace α] [Nonempty α] :
    μ.snd ⊗ₘ posteriorKernel μ = μ.map Prod.swap := by
  have hfst : (μ.map Prod.swap).fst = μ.snd := Measure.fst_map_swap
  rw [posteriorKernel_def, ← hfst]
  exact (μ.map Prod.swap).disintegrate (μ.map Prod.swap).condKernel

/-- `posteriorKernel μ` is a Markov kernel on standard Borel spaces. -/
instance instIsMarkovKernel_posteriorKernel (μ : Measure (α × β)) [IsFiniteMeasure μ]
    [StandardBorelSpace α] [Nonempty α] :
    IsMarkovKernel (posteriorKernel μ) := by
  rw [posteriorKernel_def]
  infer_instance

/-- The kernel sending $u \in \alpha$ to the pushforward measure $(T(u, \cdot))_\# \nu$,
constructed from a jointly measurable map $T : \alpha \to \gamma \to \beta$ and measure $\nu$. -/
noncomputable def pushforwardKernel (T : α → γ → β) (hT : Measurable (Function.uncurry T))
    (ν : Measure γ) : Kernel α β :=
  ((Kernel.id : Kernel α α) ×ₖ Kernel.const α ν).mapOfMeasurable (Function.uncurry T) hT

/-- Evaluating `pushforwardKernel T hT ν` at $u \in \alpha$ yields `ν.map (T u)`. -/
@[simp]
theorem pushforwardKernel_apply (T : α → γ → β) (hT : Measurable (Function.uncurry T))
    (ν : Measure γ) [SFinite ν] (u : α) :
    pushforwardKernel T hT ν u = ν.map (T u) := by
  rw [pushforwardKernel, Kernel.mapOfMeasurable_eq_map, Kernel.map_apply _ hT, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hT measurable_prodMk_left]
  rfl

/-- `pushforwardKernel` is a Markov kernel whenever $\nu$ is a probability measure. -/
instance instIsMarkovKernel_pushforwardKernel (T : α → γ → β)
    (hT : Measurable (Function.uncurry T)) (ν : Measure γ) [IsProbabilityMeasure ν] :
    IsMarkovKernel (pushforwardKernel T hT ν) := by
  rw [pushforwardKernel, Kernel.mapOfMeasurable_eq_map]
  exact Kernel.IsMarkovKernel.map _ hT

/-- Composing a finite measure $\mu$ on $\alpha$ with `pushforwardKernel T hT ν` equals pushing
$\mu \otimes \nu$ forward along $(u, y) \mapsto (u, T(u, y))$. -/
theorem compProd_pushforwardKernel (μ : Measure α) [IsFiniteMeasure μ]
    (T : α → γ → β) (hT : Measurable (Function.uncurry T))
    (ν : Measure γ) [IsProbabilityMeasure ν] :
    μ ⊗ₘ pushforwardKernel T hT ν = (μ.prod ν).map (fun p ↦ (p.1, T p.1 p.2)) := by
  have hmap : Measurable (fun p : α × γ ↦ (p.1, T p.1 p.2)) :=
    measurable_fst.prodMk (hT.comp (measurable_fst.prodMk measurable_snd))
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hmap hs, Measure.prod_apply (hmap hs)]
  refine lintegral_congr fun u ↦ ?_
  have hTu : Measurable (T u) := hT.comp measurable_prodMk_left
  rw [pushforwardKernel_apply, Measure.map_apply hTu (measurable_prodMk_left hs)]
  rfl

/-- If pushing $\mu.\mathrm{fst} \otimes \nu$ forward by $(u, y) \mapsto (u, T(u, y))$ equals
$\mu$, then $(T(u, \cdot))_\# \nu = \mu.\mathrm{condKernel}(u)$ for $\mu.\mathrm{fst}$-a.e. $u$. -/
theorem ae_eq_condKernel_of_map_prod_eq {μ : Measure (α × β)} [IsFiniteMeasure μ]
    [StandardBorelSpace β] [Nonempty β]
    {ν : Measure γ} [IsProbabilityMeasure ν]
    {T : α → γ → β} (hT : Measurable (Function.uncurry T))
    (hmap : (μ.fst.prod ν).map (fun p ↦ (p.1, T p.1 p.2)) = μ) :
    ∀ᵐ u ∂μ.fst, ν.map (T u) = μ.condKernel u := by
  have hcp : μ = μ.fst ⊗ₘ pushforwardKernel T hT ν := by
    rw [compProd_pushforwardKernel μ.fst T hT ν, hmap]
  filter_upwards [eq_condKernel_of_measure_eq_compProd (pushforwardKernel T hT ν) hcp] with u hu
  simpa using hu

/-- Conversely, if $(T(u, \cdot))_\# \nu = \mu.\mathrm{condKernel}(u)$ holds
$\mu.\mathrm{fst}$-a.e., then pushing $\mu.\mathrm{fst} \otimes \nu$ forward by
$(u, y) \mapsto (u, T(u, y))$ recovers $\mu$. -/
theorem map_prod_eq_of_ae_eq_condKernel {μ : Measure (α × β)} [IsFiniteMeasure μ]
    [StandardBorelSpace β] [Nonempty β]
    {ν : Measure γ} [IsProbabilityMeasure ν]
    {T : α → γ → β} (hT : Measurable (Function.uncurry T))
    (hae : ∀ᵐ u ∂μ.fst, ν.map (T u) = μ.condKernel u) :
    (μ.fst.prod ν).map (fun p ↦ (p.1, T p.1 p.2)) = μ := by
  rw [← compProd_pushforwardKernel μ.fst T hT ν]
  have hcongr : pushforwardKernel T hT ν =ᵐ[μ.fst] μ.condKernel := by
    filter_upwards [hae] with u hu
    simpa using hu
  rw [Measure.compProd_congr hcongr]
  exact μ.disintegrate μ.condKernel

/-- Right-coordinate disintegration characterization for `posteriorKernel μ`: pushing
$\nu \otimes \mu.\mathrm{snd}$ forward by $(x, f) \mapsto (T(f, x), f)$ equals $\mu$ implies
$(T(f, \cdot))_\# \nu = \mathrm{posteriorKernel}\ \mu\ f$ for $\mu.\mathrm{snd}$-a.e. $f$. -/
theorem ae_eq_posteriorKernel_of_map_prod_eq {μ : Measure (α × β)} [IsFiniteMeasure μ]
    [StandardBorelSpace α] [Nonempty α]
    {ν : Measure γ} [IsProbabilityMeasure ν]
    {T : β → γ → α} (hT : Measurable (Function.uncurry T))
    (hmap : (ν.prod μ.snd).map (fun p ↦ (T p.2 p.1, p.2)) = μ) :
    ∀ᵐ f ∂μ.snd, ν.map (T f) = posteriorKernel μ f := by
  have h1 : (μ.map Prod.swap).fst = μ.snd := Measure.fst_map_swap
  have hg1 : Measurable (fun p : β × γ ↦ (p.1, T p.1 p.2)) :=
    measurable_fst.prodMk hT
  have hg2 : Measurable (fun p : γ × β ↦ (T p.2 p.1, p.2)) :=
    (hT.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_snd
  have hswap : ((μ.map Prod.swap).fst.prod ν).map (fun p ↦ (p.1, T p.1 p.2)) =
      μ.map Prod.swap := by
    calc ((μ.map Prod.swap).fst.prod ν).map (fun p ↦ (p.1, T p.1 p.2))
        = (μ.snd.prod ν).map (fun p ↦ (p.1, T p.1 p.2)) := by rw [h1]
      _ = ((ν.prod μ.snd).map Prod.swap).map (fun p ↦ (p.1, T p.1 p.2)) := by
            rw [Measure.prod_swap]
      _ = ((ν.prod μ.snd).map (fun p ↦ (T p.2 p.1, p.2))).map Prod.swap := by
            rw [Measure.map_map hg1 measurable_swap, Measure.map_map measurable_swap hg2]
            rfl
      _ = μ.map Prod.swap := by rw [hmap]
  have hae := ae_eq_condKernel_of_map_prod_eq hT hswap
  rwa [h1, ← posteriorKernel_def] at hae

/-- Converse of `ae_eq_posteriorKernel_of_map_prod_eq`. -/
theorem map_prod_eq_of_ae_eq_posteriorKernel {μ : Measure (α × β)} [IsFiniteMeasure μ]
    [StandardBorelSpace α] [Nonempty α]
    {ν : Measure γ} [IsProbabilityMeasure ν]
    {T : β → γ → α} (hT : Measurable (Function.uncurry T))
    (hae : ∀ᵐ f ∂μ.snd, ν.map (T f) = posteriorKernel μ f) :
    (ν.prod μ.snd).map (fun p ↦ (T p.2 p.1, p.2)) = μ := by
  have h1 : (μ.map Prod.swap).fst = μ.snd := Measure.fst_map_swap
  have hg1 : Measurable (fun p : β × γ ↦ (p.1, T p.1 p.2)) :=
    measurable_fst.prodMk hT
  have hg2 : Measurable (fun p : γ × β ↦ (T p.2 p.1, p.2)) :=
    (hT.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_snd
  have hswap : ((μ.map Prod.swap).fst.prod ν).map (fun p ↦ (p.1, T p.1 p.2)) =
      μ.map Prod.swap :=
    map_prod_eq_of_ae_eq_condKernel hT (by rwa [h1, ← posteriorKernel_def])
  have hcomp : (μ.map Prod.swap).map Prod.swap = μ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    simp
  calc (ν.prod μ.snd).map (fun p ↦ (T p.2 p.1, p.2))
      = ((μ.snd.prod ν).map Prod.swap).map (fun p ↦ (T p.2 p.1, p.2)) := by
          rw [Measure.prod_swap]
    _ = ((μ.snd.prod ν).map (fun p ↦ (p.1, T p.1 p.2))).map Prod.swap := by
          rw [Measure.map_map hg2 measurable_swap, Measure.map_map measurable_swap hg1]
          rfl
    _ = (μ.map Prod.swap).map Prod.swap := by
          rw [← h1, hswap]
    _ = μ := hcomp

end Disintegration

section TriangularMaps

/-- An invertible lower-triangular measurable equivalence
$F : E_X \times E_Y \simeq^m E_U \times E_F$, decomposed as
$F(x, y) = (F_1(x), F_2(x, y))$ with lower-triangular inverse
$G(u, f) = (G_1(u), G_2(u, f))$. -/
@[ext]
structure LowerTriangularEquiv (E_X E_Y E_U E_F : Type*)
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F] where
  /-- Underlying measurable equivalence $F : E_X \times E_Y \simeq^m E_U \times E_F$. -/
  toEquiv : E_X × E_Y ≃ᵐ E_U × E_F
  /-- First component $F_1 : E_X \to E_U$. -/
  fst : E_X → E_U
  /-- Second component $F_2 : E_X \to E_Y \to E_F$. -/
  snd : E_X → E_Y → E_F
  /-- First component of the inverse $G_1 : E_U \to E_X$. -/
  invFst : E_U → E_X
  /-- Second component of the inverse $G_2 : E_U \to E_F \to E_Y$. -/
  invSnd : E_U → E_F → E_Y
  /-- Measurability of $F_1$. -/
  measurable_fst : Measurable fst
  /-- Joint measurability of $F_2$. -/
  measurable_snd : Measurable (Function.uncurry snd)
  /-- Measurability of $G_1$. -/
  measurable_invFst : Measurable invFst
  /-- Joint measurability of $G_2$. -/
  measurable_invSnd : Measurable (Function.uncurry invSnd)
  /-- Lower-triangular factorization of $F$. -/
  toEquiv_apply : ∀ p, toEquiv p = (fst p.1, snd p.1 p.2)
  /-- Lower-triangular factorization of $F^{-1}$. -/
  symm_apply : ∀ q, toEquiv.symm q = (invFst q.1, invSnd q.1 q.2)
  /-- Left inverse identity $G_1(F_1(x)) = x$. -/
  invFst_fst : ∀ x, invFst (fst x) = x
  /-- Right inverse identity $F_1(G_1(u)) = u$. -/
  fst_invFst : ∀ u, fst (invFst u) = u

namespace LowerTriangularEquiv

variable {E_X E_Y E_U E_F : Type*}
  [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]

/-- Constructs a `LowerTriangularEquiv` from measurable component maps satisfying the triangular
inverse identities. -/
def mkOfComponents
    (fst : E_X → E_U) (snd : E_X → E_Y → E_F)
    (invFst : E_U → E_X) (invSnd : E_U → E_F → E_Y)
    (hfst : Measurable fst) (hsnd : Measurable (Function.uncurry snd))
    (hinvFst : Measurable invFst) (hinvSnd : Measurable (Function.uncurry invSnd))
    (h1 : ∀ x, invFst (fst x) = x) (h2 : ∀ u, fst (invFst u) = u)
    (h3 : ∀ u y, invSnd u (snd (invFst u) y) = y)
    (h4 : ∀ x f, snd x (invSnd (fst x) f) = f) :
    LowerTriangularEquiv E_X E_Y E_U E_F where
  toEquiv :=
    { toFun := fun p ↦ (fst p.1, snd p.1 p.2)
      invFun := fun q ↦ (invFst q.1, invSnd q.1 q.2)
      left_inv := fun ⟨x, y⟩ ↦ by
        simp only [Prod.mk.injEq]
        refine ⟨h1 x, ?_⟩
        calc invSnd (fst x) (snd x y)
            = invSnd (fst x) (snd (invFst (fst x)) y) := by rw [h1 x]
          _ = y := h3 (fst x) y
      right_inv := fun ⟨u, f⟩ ↦ by
        simp only [Prod.mk.injEq]
        refine ⟨h2 u, ?_⟩
        calc snd (invFst u) (invSnd u f)
            = snd (invFst u) (invSnd (fst (invFst u)) f) := by rw [h2 u]
          _ = f := h4 (invFst u) f
      measurable_toFun := (hfst.comp _root_.measurable_fst).prodMk
        (hsnd.comp (_root_.measurable_fst.prodMk _root_.measurable_snd))
      measurable_invFun := (hinvFst.comp _root_.measurable_fst).prodMk
        (hinvSnd.comp (_root_.measurable_fst.prodMk _root_.measurable_snd)) }
  fst := fst
  snd := snd
  invFst := invFst
  invSnd := invSnd
  measurable_fst := hfst
  measurable_snd := hsnd
  measurable_invFst := hinvFst
  measurable_invSnd := hinvSnd
  toEquiv_apply := fun _ ↦ rfl
  symm_apply := fun _ ↦ rfl
  invFst_fst := h1
  fst_invFst := h2

@[simp]
theorem mkOfComponents_fst
    (fst : E_X → E_U) (snd : E_X → E_Y → E_F)
    (invFst : E_U → E_X) (invSnd : E_U → E_F → E_Y)
    (hfst : Measurable fst) (hsnd : Measurable (Function.uncurry snd))
    (hinvFst : Measurable invFst) (hinvSnd : Measurable (Function.uncurry invSnd))
    (h1 : ∀ x, invFst (fst x) = x) (h2 : ∀ u, fst (invFst u) = u)
    (h3 : ∀ u y, invSnd u (snd (invFst u) y) = y)
    (h4 : ∀ x f, snd x (invSnd (fst x) f) = f) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).fst = fst := by
  rfl

@[simp]
theorem mkOfComponents_snd
    (fst : E_X → E_U) (snd : E_X → E_Y → E_F)
    (invFst : E_U → E_X) (invSnd : E_U → E_F → E_Y)
    (hfst : Measurable fst) (hsnd : Measurable (Function.uncurry snd))
    (hinvFst : Measurable invFst) (hinvSnd : Measurable (Function.uncurry invSnd))
    (h1 : ∀ x, invFst (fst x) = x) (h2 : ∀ u, fst (invFst u) = u)
    (h3 : ∀ u y, invSnd u (snd (invFst u) y) = y)
    (h4 : ∀ x f, snd x (invSnd (fst x) f) = f) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).snd = snd := by
  rfl

@[simp]
theorem mkOfComponents_invFst
    (fst : E_X → E_U) (snd : E_X → E_Y → E_F)
    (invFst : E_U → E_X) (invSnd : E_U → E_F → E_Y)
    (hfst : Measurable fst) (hsnd : Measurable (Function.uncurry snd))
    (hinvFst : Measurable invFst) (hinvSnd : Measurable (Function.uncurry invSnd))
    (h1 : ∀ x, invFst (fst x) = x) (h2 : ∀ u, fst (invFst u) = u)
    (h3 : ∀ u y, invSnd u (snd (invFst u) y) = y)
    (h4 : ∀ x f, snd x (invSnd (fst x) f) = f) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).invFst =
      invFst := by
  rfl

@[simp]
theorem mkOfComponents_invSnd
    (fst : E_X → E_U) (snd : E_X → E_Y → E_F)
    (invFst : E_U → E_X) (invSnd : E_U → E_F → E_Y)
    (hfst : Measurable fst) (hsnd : Measurable (Function.uncurry snd))
    (hinvFst : Measurable invFst) (hinvSnd : Measurable (Function.uncurry invSnd))
    (h1 : ∀ x, invFst (fst x) = x) (h2 : ∀ u, fst (invFst u) = u)
    (h3 : ∀ u y, invSnd u (snd (invFst u) y) = y)
    (h4 : ∀ x f, snd x (invSnd (fst x) f) = f) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).invSnd =
      invSnd := by
  rfl

/-- First-coordinate measurable equivalence $F_1 : E_X \simeq^m E_U$. -/
def fstEquiv (F : LowerTriangularEquiv E_X E_Y E_U E_F) : E_X ≃ᵐ E_U where
  toFun := F.fst
  invFun := F.invFst
  left_inv := F.invFst_fst
  right_inv := F.fst_invFst
  measurable_toFun := F.measurable_fst
  measurable_invFun := F.measurable_invFst

@[simp]
theorem fstEquiv_apply (F : LowerTriangularEquiv E_X E_Y E_U E_F) (x : E_X) :
    F.fstEquiv x = F.fst x := by rfl

@[simp]
theorem fstEquiv_symm_apply (F : LowerTriangularEquiv E_X E_Y E_U E_F) (u : E_U) :
    F.fstEquiv.symm u = F.invFst u := by rfl

/-- Fiberwise left-inverse identity $G_2(u, F_2(G_1(u), y)) = y$. -/
@[simp]
theorem invSnd_snd (F : LowerTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (y : E_Y) :
    F.invSnd u (F.snd (F.invFst u) y) = y := by
  have h := congrArg Prod.snd (F.toEquiv.symm_apply_apply (F.invFst u, y))
  rwa [F.toEquiv_apply, F.symm_apply, F.fst_invFst] at h

/-- Fiberwise right-inverse identity $F_2(x, G_2(F_1(x), f)) = f$. -/
@[simp]
theorem snd_invSnd (F : LowerTriangularEquiv E_X E_Y E_U E_F) (x : E_X) (f : E_F) :
    F.snd x (F.invSnd (F.fst x) f) = f := by
  have h := congrArg Prod.snd (F.toEquiv.apply_symm_apply (F.fst x, f))
  rwa [F.symm_apply, F.toEquiv_apply, F.invFst_fst] at h

/-- Conditional likelihood measurable equivalence
$F_{\mathrm{like}}(\cdot; u) := F_2(F_1^{-1}(u), \cdot) : E_Y \simeq^m E_F$ with inverse
$F_{\mathrm{like}}^{-1}(\cdot; u) = G_2(u, \cdot)$. -/
def likelihoodEquiv (F : LowerTriangularEquiv E_X E_Y E_U E_F) (u : E_U) : E_Y ≃ᵐ E_F where
  toFun := fun y ↦ F.snd (F.invFst u) y
  invFun := fun f ↦ F.invSnd u f
  left_inv := fun y ↦ F.invSnd_snd u y
  right_inv := fun f ↦ by
    have h := F.snd_invSnd (F.invFst u) f
    rwa [F.fst_invFst u] at h
  measurable_toFun := F.measurable_snd.comp measurable_prodMk_left
  measurable_invFun := F.measurable_invSnd.comp measurable_prodMk_left

/-- Evaluation formula for `likelihoodEquiv`. -/
@[simp]
theorem likelihoodEquiv_apply (F : LowerTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (y : E_Y) :
    F.likelihoodEquiv u y = F.snd (F.invFst u) y := by rfl

/-- Inverse evaluation formula for `likelihoodEquiv`. -/
@[simp]
theorem likelihoodEquiv_symm_apply (F : LowerTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (f : E_F) :
    (F.likelihoodEquiv u).symm f = F.invSnd u f := by rfl

/-- Joint measurability of $(u, y) \mapsto F_{\mathrm{like}}(y; u)$. -/
theorem measurable_likelihoodEquiv (F : LowerTriangularEquiv E_X E_Y E_U E_F) :
    Measurable (Function.uncurry fun u y ↦ F.likelihoodEquiv u y) := by
  have h : (Function.uncurry fun u y ↦ F.likelihoodEquiv u y) =
      Function.uncurry F.snd ∘ fun p : E_U × E_Y ↦ (F.invFst p.1, p.2) := by
    ext ⟨u, y⟩
    simp
  rw [h]
  exact F.measurable_snd.comp
    ((F.measurable_invFst.comp _root_.measurable_fst).prodMk _root_.measurable_snd)

/-- Joint measurability of $(u, f) \mapsto F_{\mathrm{like}}^{-1}(f; u)$. -/
theorem measurable_likelihoodEquiv_symm (F : LowerTriangularEquiv E_X E_Y E_U E_F) :
    Measurable (Function.uncurry fun u f ↦ (F.likelihoodEquiv u).symm f) := by
  have h : (Function.uncurry fun u f ↦ (F.likelihoodEquiv u).symm f) =
      Function.uncurry F.invSnd := by
    ext ⟨u, f⟩
    simp
  rw [h]
  exact F.measurable_invSnd

/-- First marginal pushforward identity $(F_1)_\# \mu_X = \mu_{U,F}.\mathrm{fst}$ whenever
$F_\# (\mu_X \otimes \mu_Y) = \mu_{U,F}$ and $\mu_Y$ is a probability measure. -/
theorem fst_map_eq (F : LowerTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    μ_X.map F.fst = μ_UF.fst := by
  rw [← hpush, Measure.fst, Measure.map_map _root_.measurable_fst F.toEquiv.measurable]
  have hcomp : Prod.fst ∘ F.toEquiv = F.fst ∘ Prod.fst := by
    ext p
    simp [F.toEquiv_apply]
  rw [hcomp, ← Measure.map_map F.measurable_fst _root_.measurable_fst, ← Measure.fst,
    Measure.fst_prod]

/-- Inverse first marginal pushforward identity $(F_1^{-1})_\# \mu_{U,F}.\mathrm{fst} = \mu_X$. -/
theorem invFst_map_eq (F : LowerTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    μ_UF.fst.map F.invFst = μ_X := by
  rw [← F.fst_map_eq hpush, Measure.map_map F.measurable_invFst F.measurable_fst]
  have hcomp : F.invFst ∘ F.fst = id := funext F.invFst_fst
  rw [hcomp, Measure.map_id]

/-- Pushing $\mu_{U,F}.\mathrm{fst} \otimes \mu_Y$ forward along
$(u, y) \mapsto (u, F_{\mathrm{like}}(y; u))$ recovers the joint measure $\mu_{U,F}$. -/
theorem likelihood_map_prod_eq (F : LowerTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    (μ_UF.fst.prod μ_Y).map (fun p ↦ (p.1, F.likelihoodEquiv p.1 p.2)) = μ_UF := by
  have hprod : (μ_X.prod μ_Y).map (Prod.map F.fst id) = μ_UF.fst.prod μ_Y := by
    rw [← Measure.map_prod_map _ _ F.measurable_fst measurable_id, Measure.map_id,
      F.fst_map_eq hpush]
  have hcomp : (fun p : E_U × E_Y ↦ (p.1, F.likelihoodEquiv p.1 p.2)) ∘ Prod.map F.fst id =
      F.toEquiv := by
    ext ⟨x, y⟩ <;> simp [F.toEquiv_apply, F.invFst_fst]
  have hg : Measurable (fun p : E_U × E_Y ↦ (p.1, F.likelihoodEquiv p.1 p.2)) :=
    _root_.measurable_fst.prodMk F.measurable_likelihoodEquiv
  rw [← hprod, Measure.map_map hg (F.measurable_fst.prodMap measurable_id), hcomp, hpush]

/-- **Conditional likelihood sampling**: if $\widecheck{F}$ is an
invertible lower-triangular map pushing $\mu_X \otimes \mu_Y$ forward to $\mu_{U,F}$, then
$F_{\mathrm{like}}(\cdot; u)_\# \mu_Y = \mu_{U,F}.\mathrm{condKernel}(u)$ for
$\mu_{U,F}.\mathrm{fst}$-almost every $u$. -/
theorem likelihood_pushforward_condKernel (F : LowerTriangularEquiv E_X E_Y E_U E_F)
    [StandardBorelSpace E_F] [Nonempty E_F]
    {μ_X : Measure E_X}
    {μ_Y : Measure E_Y} [IsProbabilityMeasure μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    ∀ᵐ u ∂μ_UF.fst, μ_Y.map (F.likelihoodEquiv u) = μ_UF.condKernel u :=
  ae_eq_condKernel_of_map_prod_eq F.measurable_likelihoodEquiv
    (F.likelihood_map_prod_eq hpush)

end LowerTriangularEquiv

/-- An invertible upper-triangular measurable equivalence
$F : E_X \times E_Y \simeq^m E_U \times E_F$, decomposed as
$F(x, y) = (F_1(x, y), F_2(y))$ with upper-triangular inverse
$G(u, f) = (G_1(u, f), G_2(f))$. -/
@[ext]
structure UpperTriangularEquiv (E_X E_Y E_U E_F : Type*)
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F] where
  /-- Underlying measurable equivalence $F : E_X \times E_Y \simeq^m E_U \times E_F$. -/
  toEquiv : E_X × E_Y ≃ᵐ E_U × E_F
  /-- First component $F_1 : E_X \to E_Y \to E_U$. -/
  fst : E_X → E_Y → E_U
  /-- Second component $F_2 : E_Y \to E_F$. -/
  snd : E_Y → E_F
  /-- First component of the inverse $G_1 : E_U \to E_F \to E_X$. -/
  invFst : E_U → E_F → E_X
  /-- Second component of the inverse $G_2 : E_F \to E_Y$. -/
  invSnd : E_F → E_Y
  /-- Joint measurability of $F_1$. -/
  measurable_fst : Measurable (Function.uncurry fst)
  /-- Measurability of $F_2$. -/
  measurable_snd : Measurable snd
  /-- Joint measurability of $G_1$. -/
  measurable_invFst : Measurable (Function.uncurry invFst)
  /-- Measurability of $G_2$. -/
  measurable_invSnd : Measurable invSnd
  /-- Upper-triangular factorization of $F$. -/
  toEquiv_apply : ∀ p, toEquiv p = (fst p.1 p.2, snd p.2)
  /-- Upper-triangular factorization of $F^{-1}$. -/
  symm_apply : ∀ q, toEquiv.symm q = (invFst q.1 q.2, invSnd q.2)
  /-- Left inverse identity $G_2(F_2(y)) = y$. -/
  invSnd_snd : ∀ y, invSnd (snd y) = y
  /-- Right inverse identity $F_2(G_2(f)) = f$. -/
  snd_invSnd : ∀ f, snd (invSnd f) = f

namespace UpperTriangularEquiv

variable {E_X E_Y E_U E_F : Type*}
  [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_U] [MeasurableSpace E_F]

/-- Constructs an `UpperTriangularEquiv` from measurable component maps satisfying the triangular
inverse identities. -/
def mkOfComponents
    (fst : E_X → E_Y → E_U) (snd : E_Y → E_F)
    (invFst : E_U → E_F → E_X) (invSnd : E_F → E_Y)
    (hfst : Measurable (Function.uncurry fst)) (hsnd : Measurable snd)
    (hinvFst : Measurable (Function.uncurry invFst)) (hinvSnd : Measurable invSnd)
    (h1 : ∀ y, invSnd (snd y) = y) (h2 : ∀ f, snd (invSnd f) = f)
    (h3 : ∀ x f, invFst (fst x (invSnd f)) f = x)
    (h4 : ∀ u y, fst (invFst u (snd y)) y = u) :
    UpperTriangularEquiv E_X E_Y E_U E_F where
  toEquiv :=
    { toFun := fun p ↦ (fst p.1 p.2, snd p.2)
      invFun := fun q ↦ (invFst q.1 q.2, invSnd q.2)
      left_inv := fun ⟨x, y⟩ ↦ by
        simp only [Prod.mk.injEq]
        refine ⟨?_, h1 y⟩
        calc invFst (fst x y) (snd y)
            = invFst (fst x (invSnd (snd y))) (snd y) := by rw [h1 y]
          _ = x := h3 x (snd y)
      right_inv := fun ⟨u, f⟩ ↦ by
        simp only [Prod.mk.injEq]
        refine ⟨?_, h2 f⟩
        calc fst (invFst u f) (invSnd f)
            = fst (invFst u (snd (invSnd f))) (invSnd f) := by rw [h2 f]
          _ = u := h4 u (invSnd f)
      measurable_toFun := (hfst.comp (_root_.measurable_fst.prodMk _root_.measurable_snd)).prodMk
        (hsnd.comp _root_.measurable_snd)
      measurable_invFun :=
        (hinvFst.comp (_root_.measurable_fst.prodMk _root_.measurable_snd)).prodMk
          (hinvSnd.comp _root_.measurable_snd) }
  fst := fst
  snd := snd
  invFst := invFst
  invSnd := invSnd
  measurable_fst := hfst
  measurable_snd := hsnd
  measurable_invFst := hinvFst
  measurable_invSnd := hinvSnd
  toEquiv_apply := fun _ ↦ rfl
  symm_apply := fun _ ↦ rfl
  invSnd_snd := h1
  snd_invSnd := h2

@[simp]
theorem mkOfComponents_fst
    (fst : E_X → E_Y → E_U) (snd : E_Y → E_F)
    (invFst : E_U → E_F → E_X) (invSnd : E_F → E_Y)
    (hfst : Measurable (Function.uncurry fst)) (hsnd : Measurable snd)
    (hinvFst : Measurable (Function.uncurry invFst)) (hinvSnd : Measurable invSnd)
    (h1 : ∀ y, invSnd (snd y) = y) (h2 : ∀ f, snd (invSnd f) = f)
    (h3 : ∀ x f, invFst (fst x (invSnd f)) f = x)
    (h4 : ∀ u y, fst (invFst u (snd y)) y = u) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).fst = fst := by
  rfl

@[simp]
theorem mkOfComponents_snd
    (fst : E_X → E_Y → E_U) (snd : E_Y → E_F)
    (invFst : E_U → E_F → E_X) (invSnd : E_F → E_Y)
    (hfst : Measurable (Function.uncurry fst)) (hsnd : Measurable snd)
    (hinvFst : Measurable (Function.uncurry invFst)) (hinvSnd : Measurable invSnd)
    (h1 : ∀ y, invSnd (snd y) = y) (h2 : ∀ f, snd (invSnd f) = f)
    (h3 : ∀ x f, invFst (fst x (invSnd f)) f = x)
    (h4 : ∀ u y, fst (invFst u (snd y)) y = u) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).snd = snd := by
  rfl

@[simp]
theorem mkOfComponents_invFst
    (fst : E_X → E_Y → E_U) (snd : E_Y → E_F)
    (invFst : E_U → E_F → E_X) (invSnd : E_F → E_Y)
    (hfst : Measurable (Function.uncurry fst)) (hsnd : Measurable snd)
    (hinvFst : Measurable (Function.uncurry invFst)) (hinvSnd : Measurable invSnd)
    (h1 : ∀ y, invSnd (snd y) = y) (h2 : ∀ f, snd (invSnd f) = f)
    (h3 : ∀ x f, invFst (fst x (invSnd f)) f = x)
    (h4 : ∀ u y, fst (invFst u (snd y)) y = u) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).invFst =
      invFst := by
  rfl

@[simp]
theorem mkOfComponents_invSnd
    (fst : E_X → E_Y → E_U) (snd : E_Y → E_F)
    (invFst : E_U → E_F → E_X) (invSnd : E_F → E_Y)
    (hfst : Measurable (Function.uncurry fst)) (hsnd : Measurable snd)
    (hinvFst : Measurable (Function.uncurry invFst)) (hinvSnd : Measurable invSnd)
    (h1 : ∀ y, invSnd (snd y) = y) (h2 : ∀ f, snd (invSnd f) = f)
    (h3 : ∀ x f, invFst (fst x (invSnd f)) f = x)
    (h4 : ∀ u y, fst (invFst u (snd y)) y = u) :
    (mkOfComponents fst snd invFst invSnd hfst hsnd hinvFst hinvSnd h1 h2 h3 h4).invSnd =
      invSnd := by
  rfl

/-- Second-coordinate measurable equivalence $F_2 : E_Y \simeq^m E_F$. -/
def sndEquiv (F : UpperTriangularEquiv E_X E_Y E_U E_F) : E_Y ≃ᵐ E_F where
  toFun := F.snd
  invFun := F.invSnd
  left_inv := F.invSnd_snd
  right_inv := F.snd_invSnd
  measurable_toFun := F.measurable_snd
  measurable_invFun := F.measurable_invSnd

@[simp]
theorem sndEquiv_apply (F : UpperTriangularEquiv E_X E_Y E_U E_F) (y : E_Y) :
    F.sndEquiv y = F.snd y := by rfl

@[simp]
theorem sndEquiv_symm_apply (F : UpperTriangularEquiv E_X E_Y E_U E_F) (f : E_F) :
    F.sndEquiv.symm f = F.invSnd f := by rfl

/-- Fiberwise left-inverse identity $G_1(F_1(x, G_2(f)), f) = x$. -/
@[simp]
theorem invFst_fst (F : UpperTriangularEquiv E_X E_Y E_U E_F) (x : E_X) (f : E_F) :
    F.invFst (F.fst x (F.invSnd f)) f = x := by
  have h := congrArg Prod.fst (F.toEquiv.symm_apply_apply (x, F.invSnd f))
  rwa [F.toEquiv_apply, F.symm_apply, F.snd_invSnd] at h

/-- Fiberwise right-inverse identity $F_1(G_1(u, F_2(y)), y) = u$. -/
@[simp]
theorem fst_invFst (F : UpperTriangularEquiv E_X E_Y E_U E_F) (u : E_U) (y : E_Y) :
    F.fst (F.invFst u (F.snd y)) y = u := by
  have h := congrArg Prod.fst (F.toEquiv.apply_symm_apply (u, F.snd y))
  rwa [F.symm_apply, F.toEquiv_apply, F.invSnd_snd] at h

/-- Conditional posterior measurable equivalence
$F_{\mathrm{post}}(\cdot; f) := F_1(\cdot, F_2^{-1}(f)) : E_X \simeq^m E_U$ with inverse
$F_{\mathrm{post}}^{-1}(\cdot; f) = G_1(\cdot, f)$. -/
def posteriorEquiv (F : UpperTriangularEquiv E_X E_Y E_U E_F) (f : E_F) : E_X ≃ᵐ E_U where
  toFun := fun x ↦ F.fst x (F.invSnd f)
  invFun := fun u ↦ F.invFst u f
  left_inv := fun x ↦ F.invFst_fst x f
  right_inv := fun u ↦ by
    have h := F.fst_invFst u (F.invSnd f)
    rwa [F.snd_invSnd f] at h
  measurable_toFun := F.measurable_fst.comp (measurable_id.prodMk measurable_const)
  measurable_invFun := F.measurable_invFst.comp (measurable_id.prodMk measurable_const)

/-- Evaluation formula for `posteriorEquiv`. -/
@[simp]
theorem posteriorEquiv_apply (F : UpperTriangularEquiv E_X E_Y E_U E_F) (f : E_F) (x : E_X) :
    F.posteriorEquiv f x = F.fst x (F.invSnd f) := by rfl

/-- Inverse evaluation formula for `posteriorEquiv`. -/
@[simp]
theorem posteriorEquiv_symm_apply (F : UpperTriangularEquiv E_X E_Y E_U E_F) (f : E_F) (u : E_U) :
    (F.posteriorEquiv f).symm u = F.invFst u f := by rfl

/-- Joint measurability of $(f, x) \mapsto F_{\mathrm{post}}(x; f)$. -/
theorem measurable_posteriorEquiv (F : UpperTriangularEquiv E_X E_Y E_U E_F) :
    Measurable (Function.uncurry fun f x ↦ F.posteriorEquiv f x) := by
  have h : (Function.uncurry fun f x ↦ F.posteriorEquiv f x) =
      Function.uncurry F.fst ∘ fun p : E_F × E_X ↦ (p.2, F.invSnd p.1) := by
    ext ⟨f, x⟩
    simp
  rw [h]
  exact F.measurable_fst.comp
    (_root_.measurable_snd.prodMk (F.measurable_invSnd.comp _root_.measurable_fst))

/-- Joint measurability of $(f, u) \mapsto F_{\mathrm{post}}^{-1}(u; f)$. -/
theorem measurable_posteriorEquiv_symm (F : UpperTriangularEquiv E_X E_Y E_U E_F) :
    Measurable (Function.uncurry fun f u ↦ (F.posteriorEquiv f).symm u) := by
  have h : (Function.uncurry fun f u ↦ (F.posteriorEquiv f).symm u) =
      Function.uncurry F.invFst ∘ Prod.swap := by
    ext ⟨f, u⟩
    simp
  rw [h]
  exact F.measurable_invFst.comp measurable_swap

/-- Second marginal pushforward identity $(F_2)_\# \mu_Y = \mu_{U,F}.\mathrm{snd}$ whenever
$F_\# (\mu_X \otimes \mu_Y) = \mu_{U,F}$ and $\mu_X$ is a probability measure. -/
theorem snd_map_eq (F : UpperTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X] {μ_Y : Measure E_Y} [SFinite μ_Y]
    {μ_UF : Measure (E_U × E_F)} (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    μ_Y.map F.snd = μ_UF.snd := by
  rw [← hpush, Measure.snd, Measure.map_map _root_.measurable_snd F.toEquiv.measurable]
  have hcomp : Prod.snd ∘ F.toEquiv = F.snd ∘ Prod.snd := by
    ext p
    simp [F.toEquiv_apply]
  rw [hcomp, ← Measure.map_map F.measurable_snd _root_.measurable_snd, ← Measure.snd,
    Measure.snd_prod]

/-- Inverse second marginal pushforward identity $(F_2^{-1})_\# \mu_{U,F}.\mathrm{snd} = \mu_Y$. -/
theorem invSnd_map_eq (F : UpperTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X] {μ_Y : Measure E_Y} [SFinite μ_Y]
    {μ_UF : Measure (E_U × E_F)} (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    μ_UF.snd.map F.invSnd = μ_Y := by
  rw [← F.snd_map_eq hpush, Measure.map_map F.measurable_invSnd F.measurable_snd]
  have hcomp : F.invSnd ∘ F.snd = id := funext F.invSnd_snd
  rw [hcomp, Measure.map_id]

/-- Pushing $\mu_X \otimes \mu_{U,F}.\mathrm{snd}$ forward along
$(x, f) \mapsto (F_{\mathrm{post}}(x; f), f)$ recovers the joint measure $\mu_{U,F}$. -/
theorem posterior_map_prod_eq (F : UpperTriangularEquiv E_X E_Y E_U E_F)
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X] {μ_Y : Measure E_Y} [SFinite μ_Y]
    {μ_UF : Measure (E_U × E_F)} (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    (μ_X.prod μ_UF.snd).map (fun p ↦ (F.posteriorEquiv p.2 p.1, p.2)) = μ_UF := by
  have hprod : (μ_X.prod μ_Y).map (Prod.map id F.snd) = μ_X.prod μ_UF.snd := by
    rw [← Measure.map_prod_map _ _ measurable_id F.measurable_snd, Measure.map_id,
      F.snd_map_eq hpush]
  have hcomp : (fun p : E_X × E_F ↦ (F.posteriorEquiv p.2 p.1, p.2)) ∘ Prod.map id F.snd =
      F.toEquiv := by
    ext ⟨x, y⟩ <;> simp [F.toEquiv_apply, F.invSnd_snd]
  have hg : Measurable (fun p : E_X × E_F ↦ (F.posteriorEquiv p.2 p.1, p.2)) :=
    (F.measurable_posteriorEquiv.comp measurable_swap).prodMk _root_.measurable_snd
  rw [← hprod, Measure.map_map hg (measurable_id.prodMap F.measurable_snd), hcomp, hpush]

/-- **Conditional posterior sampling**: if $\widehat{F}$ is an
invertible upper-triangular map pushing $\mu_X \otimes \mu_Y$ forward to $\mu_{U,F}$, then
$F_{\mathrm{post}}(\cdot; f)_\# \mu_X = \mathrm{posteriorKernel}\ \mu_{U,F}\ f$ for
$\mu_{U,F}.\mathrm{snd}$-almost every $f$. -/
theorem posterior_pushforward_condKernel (F : UpperTriangularEquiv E_X E_Y E_U E_F)
    [StandardBorelSpace E_U] [Nonempty E_U]
    {μ_X : Measure E_X} [IsProbabilityMeasure μ_X]
    {μ_Y : Measure E_Y} [SFinite μ_Y]
    {μ_UF : Measure (E_U × E_F)} [IsFiniteMeasure μ_UF]
    (hpush : (μ_X.prod μ_Y).map F.toEquiv = μ_UF) :
    ∀ᵐ f ∂μ_UF.snd, μ_X.map (F.posteriorEquiv f) = posteriorKernel μ_UF f :=
  ae_eq_posteriorKernel_of_map_prod_eq F.measurable_posteriorEquiv
    (F.posterior_map_prod_eq hpush)

end UpperTriangularEquiv

end TriangularMaps

end Papers.arxiv_2509_03910
