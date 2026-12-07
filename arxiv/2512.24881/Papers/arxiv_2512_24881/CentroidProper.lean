module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Khrypchenko, "Totally compatible
   structures on the radical of an incidence algebra", arXiv:2512.24881 (v4),
   https://arxiv.org/abs/2512.24881, DOI: https://doi.org/10.46298/jonas.17219. Original paper
   copyright (c) 2025 the author(s), licensed CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Compatible
public import Papers.arxiv_2512_24881.IncidenceRadical

/-!
# Centroid and Proper Totally Compatible Structures on the Incidence Radical

Explicit description of the centroid $\Gamma(J(I(X, K)))$ and of all proper totally compatible
bilinear structures on the Jacobson radical $(J(I(X, K)), \cdot)$ of the incidence algebra of a
finite poset $X$ over a field $K$ (formalized under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound` inside `namespace Papers.arxiv_2512_24881`):

1. **Centroid of $J(I(X, K))$**:
   chain-scaling endomorphisms $\varphi_\sigma(e_{xy}) = \sigma(x, y) e_{xy}$
   (`chainCentroidMap`), interval-length localization of centroid values on the natural basis
   $e_{xy}$ (`centroidMap_radBasis_mem_span_of_one_lt`,
   `centroidMap_radBasis_mem_span_sup_annihilator_of_eq_one`), chain constancy of the diagonal
   coefficient $\sigma(x, y) = \varphi(e_{xy})(x, y)$ (`centroidDiagCoeff`,
   `isConstantOnChains_centroidDiagCoeff`), and the full decomposition
   $\Gamma(J(I(X, K))) = \{\varphi_\sigma + \eta\}$ into chain-constant scalings plus
   annihilator-valued linear maps (`isCentroidMap_jacobsonRadical_iff`,
   `mem_centroidSubmodule_jacobsonRadical_iff`).
2. **Proper totally compatible structures on $(J(I(X, K)), \cdot)$**:
   centroid-determined chain-scaled products `chainScaledMul` and $\sim$-class basis products
   $*_{\mathcal{C}}$ (`pairClassMul`), the explicit basis formula
   $e_{xy} * e_{uv} = \sigma(x, v) \delta_{yu} e_{xv} + e_{xy} \blacktriangleleft e_{uv}$
   (`isProperTotallyCompatibleStructure_jacobsonRadical_iff`,
   `isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add`), and both the submodule-span
   and `finsum` decompositions into an annihilator-valued structure plus a linear combination of
   $\{*_{\mathcal{C}} : \mathcal{C} \in X^2_< / {\sim}\}$
   (`isProperTotallyCompatibleStructure_iff_annihilatorValued_add_span_pairClassMul`,
   `isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul`).

## Main declarations

- `chainCentroidMap`, `chainCentroidMap_val_apply`, `isCentroidMap_chainCentroidMap`,
  `chainCentroidMap_mem_centroidSubmodule`, `centroidMap_radBasis_eq_smul_of_one_lt`,
  `centroidMap_radBasis_mem_span_of_one_lt`,
  `centroidMap_radBasis_mem_span_sup_annihilator_of_eq_one`, `centroidDiagCoeff`,
  `isConstantOnChains_centroidDiagCoeff`, `isCentroidMap_jacobsonRadical_iff`,
  `mem_centroidSubmodule_jacobsonRadical_iff`.
- `chainScaledMul`, `chainScaledMul_radBasis`,
  `isProperTotallyCompatibleStructure_chainScaledMul`,
  `isTotallyCompatibleStructure_chainScaledMul`,
  `isProperTotallyCompatibleStructure_jacobsonRadical_iff`,
  `isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add`, `pairClassMul`,
  `pairClassMul_radBasis`, `isProperTotallyCompatibleStructure_pairClassMul`,
  `isTotallyCompatibleStructure_pairClassMul`,
  `isProperTotallyCompatibleStructure_iff_annihilatorValued_add_span_pairClassMul`,
  `isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul`.

## Source correspondence

Adapted from Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence
algebra*, `arXiv:2512.24881` (`Matching-R_I_X_K__-05.tex`):
- Subsection 4.1:
  - `\label{vf_sg-in-G(J)}` — `chainCentroidMap`, `isCentroidMap_chainCentroidMap`.
  - `\label{vf(e_xy)-in-spn-e_xy+Ann(J)}` — `centroidMap_radBasis_mem_span_of_one_lt`,
    `centroidMap_radBasis_mem_span_sup_annihilator_of_eq_one`.
  - `\label{from-vf-to-sg}` — `centroidDiagCoeff`, `isConstantOnChains_centroidDiagCoeff`.
  - `\label{descr-centroid-J}` — `isCentroidMap_jacobsonRadical_iff`,
    `mem_centroidSubmodule_jacobsonRadical_iff`.
- Subsection 4.2:
  - `\label{proper-tot-comp-explicit}` — `chainScaledMul`,
    `isProperTotallyCompatibleStructure_jacobsonRadical_iff`,
    `isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add`.
  - `\label{proper-str-as-bl+lin-comb}` — `pairClassMul`,
    `isProperTotallyCompatibleStructure_iff_annihilatorValued_add_span_pairClassMul`,
    `isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul`.

## Formalization notes

- Statement discrepancy in `\label{proper-str-as-bl+lin-comb}`: the concluding sentence omits the
  qualifier *proper* before "totally compatible structures on $(J(I(X, K)), \cdot)$". Sums of an
  annihilator-valued structure $\blacktriangleleft$ and a linear combination of the $\sim$-class
  structures $*_{\mathcal{C}}$ ($\mathcal{C} \in X^2_< / {\sim}$) characterize the *proper* totally
  compatible structures on $(J(I(X, K)), \cdot)$
  (`isProperTotallyCompatibleStructure_iff_annihilatorValued_add_span_pairClassMul`,
  `isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul`).
-/

public section

namespace Papers.arxiv_2512_24881

open Finset IncidenceAlgebra

/-! ### 1. Centroid of $J(I(X, K))$ -/

section CentroidGeneral
variable {K X : Type*} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Entrywise scaling endomorphism $\varphi_\sigma : J(I(X, K)) \to_K J(I(X, K))$ associated to a
strict-pair weight $\sigma : X^2_< \to K$, sending $e_{xy}$ to $\sigma(x, y) e_{xy}$ for every
$x < y$. -/
noncomputable def chainCentroidMap (σ : StrictPair X → K) :
    jacobsonRadical K X →ₗ[K] jacobsonRadical K X := by
  classical exact
    { toFun := fun f ↦
        ⟨⟨fun a b ↦ if h : a < b then σ ⟨(a, b), h⟩ * f.1 a b else 0,
            fun _ _ hab ↦ dite_eq_right_iff.mpr fun hlt ↦ (hab hlt.le).elim⟩,
          mem_jacobsonRadical_iff.mpr fun _ ↦ by simp⟩
      map_add' := fun f g ↦ jacobsonRadical_ext fun a b hab ↦ by
        simp [hab, mul_add]
      map_smul' := fun c f ↦ jacobsonRadical_ext fun a b hab ↦ by
        simp [hab, mul_left_comm] }

theorem chainCentroidMap_def (σ : StrictPair X → K) (f : jacobsonRadical K X) :
    ⇑(chainCentroidMap σ f).1 =
      fun a b ↦ (by classical exact if h : a < b then σ ⟨(a, b), h⟩ * f.1 a b else 0) := by rfl

@[simp, grind =] theorem chainCentroidMap_val_apply (σ : StrictPair X → K)
    (f : jacobsonRadical K X) (a b : X) :
    (chainCentroidMap σ f).1 a b =
      (by classical exact if h : a < b then σ ⟨(a, b), h⟩ * f.1 a b else 0) := by rfl

/-- On any strict pair $a < b$, `chainCentroidMap σ f` evaluates to $\sigma(a, b) f(a, b)$. -/
theorem chainCentroidMap_val_apply_of_lt (σ : StrictPair X → K)
    (f : jacobsonRadical K X) {a b : X} (hab : a < b) :
    (chainCentroidMap σ f).1 a b = σ ⟨(a, b), hab⟩ * f.1 a b := by
  rw [chainCentroidMap_val_apply]
  simp [hab]

/-- `chainCentroidMap` preserves addition in its weight argument $\sigma$. -/
theorem chainCentroidMap_add (σ₁ σ₂ : StrictPair X → K) :
    chainCentroidMap (σ₁ + σ₂) = chainCentroidMap σ₁ + chainCentroidMap σ₂ := by
  refine LinearMap.ext fun f ↦ jacobsonRadical_ext fun a b hab ↦ ?_
  simp [chainCentroidMap_val_apply_of_lt _ _ hab, add_mul]

/-- `chainCentroidMap` maps the zero weight to the zero endomorphism. -/
@[simp] theorem chainCentroidMap_zero :
    chainCentroidMap (0 : StrictPair X → K) = 0 := by
  refine LinearMap.ext fun f ↦ jacobsonRadical_ext fun a b hab ↦ ?_
  simp [chainCentroidMap_val_apply_of_lt _ _ hab]

/-- `chainCentroidMap` is $K$-homogeneous in its weight argument $\sigma$. -/
theorem chainCentroidMap_smul (c : K) (σ : StrictPair X → K) :
    chainCentroidMap (c • σ) = c • chainCentroidMap σ := by
  refine LinearMap.ext fun f ↦ jacobsonRadical_ext fun a b hab ↦ ?_
  simp [chainCentroidMap_val_apply_of_lt _ _ hab, mul_assoc]

/-- Action of `chainCentroidMap σ` on a natural basis element: $\varphi_\sigma(e_{xy}) =
\sigma(x, y) e_{xy}$. -/
@[simp, grind =] theorem chainCentroidMap_radBasis (σ : StrictPair X → K) {x y : X}
    (hxy : x < y) :
    chainCentroidMap σ (radBasis K hxy) = σ ⟨(x, y), hxy⟩ • radBasis K hxy := by
  refine jacobsonRadical_ext fun a b hab ↦ ?_
  rw [chainCentroidMap_val_apply_of_lt _ _ hab, jacobsonRadical_smul_val_apply, radBasis_val_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp

/-- Whenever $\sigma : X^2_< \to K$ is constant on chains, $\varphi_\sigma$ belongs to the centroid
of $J(I(X, K))$. -/
theorem isCentroidMap_chainCentroidMap {σ : StrictPair X → K}
    (hσ : IsConstantOnChains σ) :
    NonAssocRing.IsCentroidMap (chainCentroidMap σ) := by
  rw [isConstantOnChains_def] at hσ
  rw [NonAssocRing.isCentroidMap_iff]
  intro f g
  refine ⟨jacobsonRadical_ext fun a b hab ↦ ?_, jacobsonRadical_ext fun a b hab ↦ ?_⟩
  · rw [chainCentroidMap_val_apply_of_lt _ _ hab]
    change σ ⟨(a, b), hab⟩ * (f.1 * g.1) a b = ((chainCentroidMap σ f).1 * g.1) a b
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, mul_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with rfl | haz
    · simp
    · rcases eq_or_lt_of_le (mem_Icc.mp hz).2 with rfl | hzb
      · simp
      · rw [chainCentroidMap_val_apply_of_lt _ _ haz]
        have hchain : StrictPair.SameChain ⟨(a, z), haz⟩ ⟨(a, b), hab⟩ :=
          StrictPair.sameChain_mk'_left haz hzb
        rw [hσ _ _ hchain, mul_assoc]
  · rw [chainCentroidMap_val_apply_of_lt _ _ hab]
    change σ ⟨(a, b), hab⟩ * (f.1 * g.1) a b = (f.1 * (chainCentroidMap σ g).1) a b
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, mul_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with rfl | haz
    · simp
    · rcases eq_or_lt_of_le (mem_Icc.mp hz).2 with rfl | hzb
      · simp
      · rw [chainCentroidMap_val_apply_of_lt _ _ hzb]
        have hchain : StrictPair.SameChain ⟨(z, b), hzb⟩ ⟨(a, b), hab⟩ :=
          StrictPair.sameChain_mk'_right haz hzb
        rw [hσ _ _ hchain, mul_left_comm]

/-- Whenever $\sigma : X^2_< \to K$ is constant on chains, `chainCentroidMap σ` lies in
`NonAssocRing.centroidSubmodule K (jacobsonRadical K X)`. -/
theorem chainCentroidMap_mem_centroidSubmodule {σ : StrictPair X → K}
    (hσ : IsConstantOnChains σ) :
    chainCentroidMap σ ∈ NonAssocRing.centroidSubmodule K (jacobsonRadical K X) :=
  NonAssocRing.mem_centroidSubmodule_iff.mpr (isCentroidMap_chainCentroidMap hσ)

/-- For any centroid map $\varphi$ on $J(I(X, K))$ and any strict pair $x < y$ of interval length
$l(x, y) > 1$, $\varphi(e_{xy}) = \varphi(e_{xy})(x, y) e_{xy}$. -/
theorem centroidMap_radBasis_eq_smul_of_one_lt
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ)
    {x y : X} (hxy : x < y) (hl : 1 < intervalLength x y) :
    φ (radBasis K hxy) = (φ (radBasis K hxy)).1 x y • radBasis K hxy := by
  obtain ⟨z, hxz, hzy⟩ := (one_lt_intervalLength_iff_exists_oo hxy).mp hl
  have hmul : radBasis K hxz * radBasis K hzy = radBasis K hxy := by simp
  have hleft : ∀ a b : X, a ≠ x → (φ (radBasis K hxy)).1 a b = 0 := fun a b hax ↦ by
    have h1 := congr_arg (fun g : jacobsonRadical K X ↦ g.1 a b)
      (hmul ▸ hφ.map_mul_left (radBasis K hxz) (radBasis K hzy))
    rw [radBasis_mul_val_apply, ite_eq_right hax] at h1
    exact h1
  have hright : ∀ a b : X, b ≠ y → (φ (radBasis K hxy)).1 a b = 0 := fun a b hby ↦ by
    have h1 := congr_arg (fun g : jacobsonRadical K X ↦ g.1 a b)
      (hmul ▸ hφ.map_mul_right (radBasis K hxz) (radBasis K hzy))
    rw [mul_radBasis_val_apply, ite_eq_right hby] at h1
    exact h1
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [jacobsonRadical_smul_val_apply, radBasis_val_apply]
  by_cases hax : a = x
  · subst hax
    by_cases hby : b = y
    · subst hby; simp
    · simp [hby, hright a b hby]
  · simp [hax, hleft a b hax]

/-- For any centroid map $\varphi$ on $J(I(X, K))$ and any strict pair $x < y$ with
$l(x, y) > 1$, $\varphi(e_{xy})$ lies in the $K$-line spanned by $e_{xy}$. -/
theorem centroidMap_radBasis_mem_span_of_one_lt
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ)
    {x y : X} (hxy : x < y) (hl : 1 < intervalLength x y) :
    φ (radBasis K hxy) ∈ K ∙ radBasis K hxy :=
  Submodule.mem_span_singleton.mpr
    ⟨(φ (radBasis K hxy)).1 x y, (centroidMap_radBasis_eq_smul_of_one_lt hφ hxy hl).symm⟩

private lemma centroidMap_radBasis_sub_smul_mem_annihilator_of_eq_one
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ)
    {x y : X} (hxy : x < y) (hl : intervalLength x y = 1) :
    φ (radBasis K hxy) - (φ (radBasis K hxy)).1 x y • radBasis K hxy ∈
      NonAssocAlgebra.annihilator K (jacobsonRadical K X) := by
  rw [mem_annihilator_jacobsonRadical_iff]
  intro u v huv hne
  have huv_ne : ¬ (u = x ∧ v = y) := by
    rintro ⟨rfl, rfl⟩
    exact hne (by simp)
  have hval : (φ (radBasis K hxy)).1 u v ≠ 0 := by
    simpa [radBasis_val_apply, huv_ne] using hne
  refine ⟨not_not.mp fun humin ↦ hval ?_, not_not.mp fun hvmax ↦ hval ?_⟩
  · obtain ⟨a, hau⟩ := not_isMin_iff.mp humin
    have heq : (φ (radBasis K hxy)).1 u v = (φ (radBasis K hau * radBasis K hxy)).1 a v := by
      have h1 := congr_arg (fun g : jacobsonRadical K X ↦ g.1 a v)
        (hφ.map_mul_left (radBasis K hau) (radBasis K hxy))
      rw [radBasis_mul_val_apply, ite_eq_left rfl] at h1
      exact h1.symm
    rw [heq, radBasis_mul_radBasis]
    split_ifs with hux
    · subst hux
      have hvy : v ≠ y := fun hvy ↦ huv_ne ⟨rfl, hvy⟩
      have hlay : 1 < intervalLength a y :=
        hl ▸ lt_intervalLength_of_lt_left hau hxy.le
      rw [centroidMap_radBasis_eq_smul_of_one_lt hφ (hau.trans hxy) hlay]
      simp [radBasis_val_apply, hvy]
    · simp
  · obtain ⟨b, hvb⟩ := not_isMax_iff.mp hvmax
    have heq : (φ (radBasis K hxy)).1 u v = (φ (radBasis K hxy * radBasis K hvb)).1 u b := by
      have h1 := congr_arg (fun g : jacobsonRadical K X ↦ g.1 u b)
        (hφ.map_mul_right (radBasis K hxy) (radBasis K hvb))
      rw [mul_radBasis_val_apply, ite_eq_left rfl] at h1
      exact h1.symm
    rw [heq, radBasis_mul_radBasis]
    split_ifs with hyv
    · subst hyv
      have hux : u ≠ x := fun hux ↦ huv_ne ⟨hux, rfl⟩
      have hlxb : 1 < intervalLength x b :=
        hl ▸ lt_intervalLength_of_lt_right hxy.le hvb
      rw [centroidMap_radBasis_eq_smul_of_one_lt hφ (hxy.trans hvb) hlxb]
      simp [radBasis_val_apply, hux]
    · simp

/-- For any centroid map $\varphi$ on $J(I(X, K))$ and any covering pair $x < y$ with
$l(x, y) = 1$, $\varphi(e_{xy})$ belongs to $K \cdot e_{xy} + \mathrm{Ann}(J(I(X, K)))$. -/
theorem centroidMap_radBasis_mem_span_sup_annihilator_of_eq_one
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ)
    {x y : X} (hxy : x < y) (hl : intervalLength x y = 1) :
    φ (radBasis K hxy) ∈
      (K ∙ radBasis K hxy) ⊔ NonAssocAlgebra.annihilator K (jacobsonRadical K X) := by
  have hdecomp :
      φ (radBasis K hxy) =
        (φ (radBasis K hxy)).1 x y • radBasis K hxy +
          (φ (radBasis K hxy) - (φ (radBasis K hxy)).1 x y • radBasis K hxy) :=
    (add_sub_cancel _ _).symm
  rw [hdecomp]
  exact Submodule.add_mem_sup
    (Submodule.mem_span_singleton.mpr ⟨(φ (radBasis K hxy)).1 x y, rfl⟩)
    (centroidMap_radBasis_sub_smul_mem_annihilator_of_eq_one hφ hxy hl)

/-- Diagonal coefficient $\sigma_\varphi : X^2_< \to K$ of an endomorphism
$\varphi : J(I(X, K)) \to_K J(I(X, K))$, given by $\sigma_\varphi(x, y) = \varphi(e_{xy})(x, y)$. -/
def centroidDiagCoeff (φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
    (p : StrictPair X) : K :=
  (φ (radBasis K p.2)).1 p.1.1 p.1.2

theorem centroidDiagCoeff_def (φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
    (p : StrictPair X) :
    centroidDiagCoeff φ p = (φ (radBasis K p.2)).1 p.1.1 p.1.2 := by rfl

@[simp, grind =] theorem centroidDiagCoeff_apply
    (φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X) (p : StrictPair X) :
    centroidDiagCoeff φ p = (φ (radBasis K p.2)).1 p.1.1 p.1.2 := by rfl

private lemma centroidDiagCoeff_step_left
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ)
    {u v w : X} (huv : u < v) (hvw : v < w) :
    centroidDiagCoeff φ ⟨(v, w), hvw⟩ = centroidDiagCoeff φ ⟨(u, w), huv.trans hvw⟩ := by
  simp only [centroidDiagCoeff_apply]
  have h1 := congr_arg (fun g : jacobsonRadical K X ↦ g.1 u w)
    (hφ.map_mul_left (radBasis K huv) (radBasis K hvw))
  rw [radBasis_mul_val_apply, ite_eq_left rfl, radBasis_mul_radBasis, dite_eq_left rfl] at h1
  exact h1.symm

private lemma centroidDiagCoeff_step_right
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ)
    {u v w : X} (huv : u < v) (hvw : v < w) :
    centroidDiagCoeff φ ⟨(u, v), huv⟩ = centroidDiagCoeff φ ⟨(u, w), huv.trans hvw⟩ := by
  simp only [centroidDiagCoeff_apply]
  have h1 := congr_arg (fun g : jacobsonRadical K X ↦ g.1 u w)
    (hφ.map_mul_right (radBasis K huv) (radBasis K hvw))
  rw [mul_radBasis_val_apply, ite_eq_left rfl, radBasis_mul_radBasis, dite_eq_left rfl] at h1
  exact h1.symm

private lemma centroidDiagCoeff_eq_of_le_of_le
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ)
    {r : StrictPair X} {a b : X} (ha : a ≤ r.1.1) (hb : r.1.2 ≤ b) :
    centroidDiagCoeff φ r =
      centroidDiagCoeff φ ⟨(a, b), (lt_of_le_of_lt ha r.2).trans_le hb⟩ := by
  rcases r with ⟨⟨x, y⟩, hxy⟩
  have hay : a < y := lt_of_le_of_lt ha hxy
  have h1 : centroidDiagCoeff φ ⟨(x, y), hxy⟩ = centroidDiagCoeff φ ⟨(a, y), hay⟩ := by
    rcases eq_or_lt_of_le ha with rfl | hax
    · rfl
    · exact centroidDiagCoeff_step_left hφ hax hxy
  have h2 : centroidDiagCoeff φ ⟨(a, y), hay⟩ =
      centroidDiagCoeff φ ⟨(a, b), hay.trans_le hb⟩ := by
    rcases eq_or_lt_of_le hb with rfl | hyb
    · rfl
    · exact centroidDiagCoeff_step_right hφ hay hyb
  exact h1.trans h2

/-- For every centroid map $\varphi \in \Gamma(J(I(X, K)))$, its diagonal coefficient
$\sigma_\varphi(x, y) = \varphi(e_{xy})(x, y)$ is constant on chains in $X$. -/
theorem isConstantOnChains_centroidDiagCoeff
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} (hφ : NonAssocRing.IsCentroidMap φ) :
    IsConstantOnChains (centroidDiagCoeff φ) := by
  rw [isConstantOnChains_def]
  intro p q hpq
  have hC := (StrictPair.sameChain_iff_isChain_pair p q).mp hpq
  have hmin : ∃ a : X, a ≤ p.1.1 ∧ a ≤ q.1.1 :=
    (hC.total (by simp) (by simp)).elim (fun h ↦ ⟨p.1.1, le_rfl, h⟩) (fun h ↦ ⟨q.1.1, h, le_rfl⟩)
  have hmax : ∃ b : X, p.1.2 ≤ b ∧ q.1.2 ≤ b :=
    (hC.total (by simp) (by simp)).elim (fun h ↦ ⟨q.1.2, h, le_rfl⟩) (fun h ↦ ⟨p.1.2, le_rfl, h⟩)
  obtain ⟨a, hap, haq⟩ := hmin
  obtain ⟨b, hbp, hbq⟩ := hmax
  exact (centroidDiagCoeff_eq_of_le_of_le hφ hap hbp).trans
    (centroidDiagCoeff_eq_of_le_of_le hφ haq hbq).symm

end CentroidGeneral

section CentroidFinite
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X] [DecidableEq X]

/-- On a finite poset $X$, a $K$-linear endomorphism $\varphi$ of $J(I(X, K))$ belongs to the
centroid if and only if $\varphi = \varphi_\sigma + \eta$ for a chain-constant map
$\sigma : X^2_< \to K$ and an annihilator-valued linear map $\eta$. -/
theorem isCentroidMap_jacobsonRadical_iff
    {φ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X} :
    NonAssocRing.IsCentroidMap φ ↔
      ∃ (σ : StrictPair X → K) (η : jacobsonRadical K X →ₗ[K] jacobsonRadical K X),
        IsConstantOnChains σ ∧ NonAssocAlgebra.IsAnnihilatorValuedMap K η ∧
          φ = chainCentroidMap σ + η := by
  constructor
  · intro hφ
    let σ := centroidDiagCoeff φ
    let η := φ - chainCentroidMap σ
    have hη_basis_ann : ∀ ⦃x y : X⦄ (hxy : x < y),
        η (radBasis K hxy) ∈ NonAssocAlgebra.annihilator K (jacobsonRadical K X) := by
      intro x y hxy
      have h1 : 1 ≤ intervalLength x y := one_le_intervalLength_of_lt hxy
      rcases eq_or_lt_of_le h1 with hl1 | hgt1
      · simpa [η, σ] using centroidMap_radBasis_sub_smul_mem_annihilator_of_eq_one hφ hxy hl1.symm
      · have heq := centroidMap_radBasis_eq_smul_of_one_lt hφ hxy hgt1
        have hzero : η (radBasis K hxy) = 0 := by simp [η, σ, ← heq]
        rw [hzero]
        exact Submodule.zero_mem _
    refine ⟨σ, η, isConstantOnChains_centroidDiagCoeff hφ, ?_, (add_sub_cancel _ _).symm⟩
    rw [NonAssocAlgebra.isAnnihilatorValuedMap_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, rfl⟩
      classical
      cases nonempty_fintype X
      rw [eq_sum_radBasis f, map_sum]
      exact Submodule.sum_mem _ fun p _ ↦ by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (hη_basis_ann p.2)
    · rw [squareSubmodule_jacobsonRadical_eq_span, Submodule.span_le]
      rintro _ ⟨x, y, hxy, hgt1, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have heq := centroidMap_radBasis_eq_smul_of_one_lt hφ hxy hgt1
      simp [η, σ, ← heq]
  · rintro ⟨σ, η, hσ, hη, rfl⟩
    exact (isCentroidMap_chainCentroidMap hσ).add hη.isCentroidMap

/-- Submodule form of the centroid classification for $J(I(X, K))$ on a finite poset $X$. -/
theorem mem_centroidSubmodule_jacobsonRadical_iff
    {φ : Module.End K (jacobsonRadical K X)} :
    φ ∈ NonAssocRing.centroidSubmodule K (jacobsonRadical K X) ↔
      ∃ (σ : StrictPair X → K) (η : jacobsonRadical K X →ₗ[K] jacobsonRadical K X),
        IsConstantOnChains σ ∧ NonAssocAlgebra.IsAnnihilatorValuedMap K η ∧
          φ = chainCentroidMap σ + η :=
  NonAssocRing.mem_centroidSubmodule_iff.trans isCentroidMap_jacobsonRadical_iff

end CentroidFinite

/-! ### 2. Proper totally compatible structures on $(J(I(X, K)), \cdot)$ -/

section ChainScaledMul
variable {K X : Type*} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Centroid-type bilinear product $*_{\varphi_\sigma}$ on $J(I(X, K))$ determined by
`chainCentroidMap σ`, sending $(f, g)$ to $\varphi_\sigma(f \cdot g)$. -/
noncomputable def chainScaledMul (σ : StrictPair X → K) :
    jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X :=
  NonAssocAlgebra.centroidMul K (chainCentroidMap σ)

theorem chainScaledMul_def (σ : StrictPair X → K) :
    chainScaledMul σ = NonAssocAlgebra.centroidMul K (chainCentroidMap σ) := by rfl

/-- Pointwise evaluation of `chainScaledMul σ` on elements of `jacobsonRadical K X`. -/
@[grind =] theorem chainScaledMul_apply (σ : StrictPair X → K) (f g : jacobsonRadical K X) :
    chainScaledMul σ f g = chainCentroidMap σ (f * g) := by rfl

/-- `chainScaledMul` maps the zero weight to the zero bilinear product. -/
@[simp] theorem chainScaledMul_zero :
    chainScaledMul (0 : StrictPair X → K) = 0 := by
  rw [chainScaledMul_def, chainCentroidMap_zero, NonAssocAlgebra.centroidMul_zero]

/-- `chainScaledMul` is additive in its weight argument $\sigma$. -/
theorem chainScaledMul_add (σ₁ σ₂ : StrictPair X → K) :
    chainScaledMul (σ₁ + σ₂) = chainScaledMul σ₁ + chainScaledMul σ₂ := by
  ext f g
  simp [chainScaledMul_def, chainCentroidMap_add]

/-- `chainScaledMul` is $K$-homogeneous in its weight argument $\sigma$. -/
theorem chainScaledMul_smul (c : K) (σ : StrictPair X → K) :
    chainScaledMul (c • σ) = c • chainScaledMul σ := by
  ext f g
  simp [chainScaledMul_def, chainCentroidMap_smul]

/-- Finite-sum linearity of `chainScaledMul` in its weight argument. -/
theorem chainScaledMul_sum {ι : Type*} (s : Finset ι) (g : ι → StrictPair X → K) :
    chainScaledMul (∑ i ∈ s, g i) = ∑ i ∈ s, chainScaledMul (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih => rw [sum_insert hit, chainScaledMul_add, ih, sum_insert hit]

/-- Multiplication table of `chainScaledMul σ` on natural basis elements:
$e_{xy} *_{\varphi_\sigma} e_{uv} = \sigma(x, v) \delta_{yu} e_{xv}$. -/
@[simp, grind =] theorem chainScaledMul_radBasis (σ : StrictPair X → K)
    {x y u v : X} (hxy : x < y) (huv : u < v) :
    chainScaledMul σ (radBasis K hxy) (radBasis K huv) =
      if h : y = u then σ ⟨(x, v), hxy.trans (h ▸ huv)⟩ • radBasis K (hxy.trans (h ▸ huv))
      else 0 := by
  rw [chainScaledMul_def, NonAssocAlgebra.centroidMul_apply, radBasis_mul_radBasis]
  split_ifs with h
  · exact chainCentroidMap_radBasis σ _
  · exact map_zero _

/-- Whenever $\sigma$ is constant on chains, `chainScaledMul σ` is a proper totally compatible
structure on $(J(I(X, K)), \cdot)$. -/
theorem isProperTotallyCompatibleStructure_chainScaledMul {σ : StrictPair X → K}
    (hσ : IsConstantOnChains σ) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K (A := jacobsonRadical K X)
      (chainScaledMul σ) := by
  rw [chainScaledMul_def]
  exact NonAssocAlgebra.isProperTotallyCompatibleStructure_centroidMul
    (isCentroidMap_chainCentroidMap hσ)

/-- Whenever $\sigma$ is constant on chains, `chainScaledMul σ` is a totally compatible structure
on $(J(I(X, K)), \cdot)$. -/
theorem isTotallyCompatibleStructure_chainScaledMul {σ : StrictPair X → K}
    (hσ : IsConstantOnChains σ) :
    NonAssocAlgebra.IsTotallyCompatibleStructure K (A := jacobsonRadical K X)
      (chainScaledMul σ) :=
  (isProperTotallyCompatibleStructure_chainScaledMul hσ).isTotallyCompatibleStructure

end ChainScaledMul

section PairClassMul

/-- Basis proper totally compatible structure $*_{\mathcal{C}}$ on $(J(I(X, K)), \cdot)$ associated
to a $\sim$-equivalence class $\mathcal{C} \in X^2_< / {\sim}$, defined as
`chainScaledMul (StrictPair.classIndicator K C)`. -/
noncomputable def pairClassMul (K : Type*) [Field K] {X : Type*} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] (C : StrictPairQuot X) :
    jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X :=
  chainScaledMul (StrictPair.classIndicator K C)

theorem pairClassMul_def (K : Type*) [Field K] {X : Type*} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] (C : StrictPairQuot X) :
    pairClassMul K C = chainScaledMul (StrictPair.classIndicator K C) := by rfl

/-- Evaluation of $*_{\mathcal{C}}$ on natural basis elements $e_{xy}$ and $e_{uv}$. -/
@[simp, grind =] theorem pairClassMul_radBasis (K : Type*) [Field K] {X : Type*} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] (C : StrictPairQuot X)
    {x y u v : X} (hxy : x < y) (huv : u < v) :
    pairClassMul K C (radBasis K hxy) (radBasis K huv) =
      if h : y = u then
        StrictPair.classIndicator K C ⟨(x, v), hxy.trans (h ▸ huv)⟩ •
          radBasis K (hxy.trans (h ▸ huv))
      else 0 := by
  rw [pairClassMul_def, chainScaledMul_radBasis]

/-- When $y = u$ and $(x, v) \in \mathcal{C}$, $e_{xy} *_{\mathcal{C}} e_{uv} = e_{xv}$. -/
theorem pairClassMul_radBasis_of_mk_eq (K : Type*) [Field K] {X : Type*} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] {C : StrictPairQuot X}
    {x y u v : X} (hxy : x < y) (huv : u < v) (hyu : y = u)
    (hC : Quotient.mk (StrictPair.chainSetoid X) ⟨(x, v), hxy.trans (hyu ▸ huv)⟩ = C) :
    pairClassMul K C (radBasis K hxy) (radBasis K huv) =
      radBasis K (hxy.trans (hyu ▸ huv)) := by
  subst hyu
  simp [StrictPair.classIndicator_of_mk_eq K hC]

/-- When $y = u$ and $(x, v) \notin \mathcal{C}$, $e_{xy} *_{\mathcal{C}} e_{uv} = 0$. -/
theorem pairClassMul_radBasis_of_mk_ne (K : Type*) [Field K] {X : Type*} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] {C : StrictPairQuot X}
    {x y u v : X} (hxy : x < y) (huv : u < v) (hyu : y = u)
    (hC : Quotient.mk (StrictPair.chainSetoid X) ⟨(x, v), hxy.trans (hyu ▸ huv)⟩ ≠ C) :
    pairClassMul K C (radBasis K hxy) (radBasis K huv) = 0 := by
  subst hyu
  simp [StrictPair.classIndicator_of_mk_ne K hC]

/-- When $y \ne u$, $e_{xy} *_{\mathcal{C}} e_{uv} = 0$. -/
theorem pairClassMul_radBasis_of_ne (K : Type*) [Field K] {X : Type*} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] (C : StrictPairQuot X)
    {x y u v : X} (hxy : x < y) (huv : u < v) (hyu : y ≠ u) :
    pairClassMul K C (radBasis K hxy) (radBasis K huv) = 0 := by
  simp [hyu]

/-- For every $\sim$-class $\mathcal{C} \in X^2_< / {\sim}$, `pairClassMul K C` is a proper totally
compatible structure on $(J(I(X, K)), \cdot)$. -/
theorem isProperTotallyCompatibleStructure_pairClassMul (K : Type*) [Field K] {X : Type*}
    [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X] (C : StrictPairQuot X) :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K (A := jacobsonRadical K X)
      (pairClassMul K C) := by
  rw [pairClassMul_def]
  exact isProperTotallyCompatibleStructure_chainScaledMul
    (StrictPair.isConstantOnChains_classIndicator K C)

/-- For every $\sim$-class $\mathcal{C} \in X^2_< / {\sim}$, `pairClassMul K C` is a totally
compatible structure on $(J(I(X, K)), \cdot)$. -/
theorem isTotallyCompatibleStructure_pairClassMul (K : Type*) [Field K] {X : Type*}
    [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X] (C : StrictPairQuot X) :
    NonAssocAlgebra.IsTotallyCompatibleStructure K (A := jacobsonRadical K X)
      (pairClassMul K C) :=
  (isProperTotallyCompatibleStructure_pairClassMul K C).isTotallyCompatibleStructure

private lemma exists_isConstantOnChains_of_mem_span_pairClassMul {K X : Type*} [Field K]
    [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
    {lin : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hlin : lin ∈ Submodule.span K (Set.range (pairClassMul K (X := X)))) :
    ∃ σ : StrictPair X → K, IsConstantOnChains σ ∧ lin = chainScaledMul σ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hlin
  · rintro _ ⟨C, rfl⟩
    exact ⟨StrictPair.classIndicator K C,
      StrictPair.isConstantOnChains_classIndicator K C, rfl⟩
  · exact ⟨0, isConstantOnChains_const 0, chainScaledMul_zero.symm⟩
  · rintro _ _ _ _ ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, rfl⟩
    refine ⟨σ₁ + σ₂, ?_, (chainScaledMul_add σ₁ σ₂).symm⟩
    rw [isConstantOnChains_def] at hσ₁ hσ₂ ⊢
    exact fun p q hpq ↦ congr_arg₂ (· + ·) (hσ₁ p q hpq) (hσ₂ p q hpq)
  · rintro c _ _ ⟨σ, hσ, rfl⟩
    refine ⟨c • σ, ?_, (chainScaledMul_smul c σ).symm⟩
    rw [isConstantOnChains_def] at hσ ⊢
    exact fun p q hpq ↦ congr_arg (c • ·) (hσ p q hpq)

end PairClassMul

section ProperClassificationFinite
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X] [DecidableEq X]

private lemma bilin_ext_radBasis
    {μ₁ μ₂ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (h : ∀ ⦃x y u v : X⦄ (hxy : x < y) (huv : u < v),
      μ₁ (radBasis K hxy) (radBasis K huv) = μ₂ (radBasis K hxy) (radBasis K huv)) :
    μ₁ = μ₂ := by
  refine (jacobsonRadicalBasis K X).ext fun p ↦ (jacobsonRadicalBasis K X).ext fun q ↦ ?_
  simpa only [jacobsonRadicalBasis_apply] using h p.2 q.2

/-- Operator form of the classification of proper totally compatible structures on
$(J(I(X, K)), \cdot)$ for a finite poset $X$: a bilinear product $*$ is a proper totally compatible
structure if and only if $* = *_{\varphi_\sigma} + \blacktriangleleft$ for a chain-constant map
$\sigma : X^2_< \to K$ and an annihilator-valued structure $\blacktriangleleft$. -/
theorem isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X} :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star ↔
      ∃ (σ : StrictPair X → K)
        (bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X),
        IsConstantOnChains σ ∧
          NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
          star = chainScaledMul σ + bl := by
  rw [NonAssocAlgebra.isProperTotallyCompatibleStructure_iff]
  constructor
  · rintro ⟨φ, bl, hφ, hbl, rfl⟩
    obtain ⟨σ, η, hσ, hη, rfl⟩ := isCentroidMap_jacobsonRadical_iff.mp hφ
    refine ⟨σ, bl, hσ, hbl, ?_⟩
    have hadd : NonAssocAlgebra.centroidMul K (chainCentroidMap σ + η) =
        chainScaledMul σ + NonAssocAlgebra.centroidMul K η := by
      ext a b
      simp [chainScaledMul_def]
    rw [hadd, NonAssocAlgebra.centroidMul_eq_zero_of_isAnnihilatorValuedMap hη, add_zero]
  · rintro ⟨σ, bl, hσ, hbl, rfl⟩
    exact ⟨chainCentroidMap σ, bl, isCentroidMap_chainCentroidMap hσ, hbl, rfl⟩

/-- Explicit basis classification of proper totally compatible structures on $(J(I(X, K)), \cdot)$
for a finite poset $X$: a bilinear product $*$ is a proper totally compatible structure if and only
if there exist a chain-constant map $\sigma : X^2_< \to K$ and an annihilator-valued structure
$\blacktriangleleft$ on $(J(I(X, K)), \cdot)$ such that
$e_{xy} * e_{uv} = \sigma(x, v) \delta_{yu} e_{xv} + e_{xy} \blacktriangleleft e_{uv}$ for all
$x < y$ and $u < v$. -/
theorem isProperTotallyCompatibleStructure_jacobsonRadical_iff
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X} :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star ↔
      ∃ (σ : StrictPair X → K)
        (bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X),
        IsConstantOnChains σ ∧
          NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
          ∀ ⦃x y u v : X⦄ (hxy : x < y) (huv : u < v),
            star (radBasis K hxy) (radBasis K huv) =
              (if h : y = u then
                σ ⟨(x, v), hxy.trans (h ▸ huv)⟩ • radBasis K (hxy.trans (h ▸ huv))
              else 0) + bl (radBasis K hxy) (radBasis K huv) := by
  rw [isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add]
  refine ⟨fun ⟨σ, bl, hσ, hbl, hstar⟩ ↦ ⟨σ, bl, hσ, hbl, fun x y u v hxy huv ↦ ?_⟩,
    fun ⟨σ, bl, hσ, hbl, hbasis⟩ ↦ ⟨σ, bl, hσ, hbl, bilin_ext_radBasis fun x y u v hxy huv ↦ ?_⟩⟩
  · simp [hstar, chainScaledMul_radBasis]
  · simp [hbasis hxy huv, chainScaledMul_radBasis]

private lemma exists_finsum_pairClassMul_of_isConstantOnChains
    {σ : StrictPair X → K} (hσ : IsConstantOnChains σ) :
    ∃ α : StrictPairQuot X → K,
      chainScaledMul σ = ∑ᶠ C : StrictPairQuot X, α C • pairClassMul K C := by
  classical
  cases nonempty_fintype (StrictPairQuot X)
  let α : StrictPairQuot X → K :=
    Quotient.lift σ (isConstantOnChains_iff_eq_of_equiv.mp hσ)
  refine ⟨α, ?_⟩
  have hσ_eq : σ = ∑ C : StrictPairQuot X, α C • StrictPair.classIndicator K C := by
    ext p
    rw [Finset.sum_apply, Finset.sum_eq_single (Quotient.mk (StrictPair.chainSetoid X) p)]
    · simp [α, StrictPair.classIndicator_of_mk_eq K rfl]
    · intro C _ hC
      simp [StrictPair.classIndicator_of_mk_ne K hC.symm]
    · intro hmem
      exact (hmem (mem_univ _)).elim
  rw [finsum_eq_sum_of_fintype, hσ_eq, chainScaledMul_sum]
  exact sum_congr rfl fun C _ ↦ by rw [chainScaledMul_smul, ← pairClassMul_def]

private lemma finsum_pairClassMul_mem_span (α : StrictPairQuot X → K) :
    (∑ᶠ C : StrictPairQuot X, α C • pairClassMul K C) ∈
      Submodule.span K (Set.range (pairClassMul K (X := X))) := by
  classical
  cases nonempty_fintype (StrictPairQuot X)
  rw [finsum_eq_sum_of_fintype]
  exact Submodule.sum_mem _ fun C _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self C))

/-- Submodule-span characterization of proper totally compatible structures on
$(J(I(X, K)), \cdot)$ for a finite poset $X$: a bilinear product $*$ is a proper totally compatible
structure if and only if $*$ is the sum of an annihilator-valued structure $\blacktriangleleft$ and
an element of the $K$-span of $\{*_{\mathcal{C}} : \mathcal{C} \in X^2_< / {\sim}\}$. -/
theorem isProperTotallyCompatibleStructure_iff_annihilatorValued_add_span_pairClassMul
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X} :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star ↔
      ∃ bl lin : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X,
        NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
          lin ∈ Submodule.span K (Set.range (pairClassMul K (X := X))) ∧
          star = bl + lin := by
  rw [isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add]
  constructor
  · rintro ⟨σ, bl, hσ, hbl, rfl⟩
    obtain ⟨α, hα⟩ := exists_finsum_pairClassMul_of_isConstantOnChains hσ
    exact ⟨bl, chainScaledMul σ, hbl, hα ▸ finsum_pairClassMul_mem_span α, add_comm _ _⟩
  · rintro ⟨bl, lin, hbl, hlin, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := exists_isConstantOnChains_of_mem_span_pairClassMul hlin
    exact ⟨σ, bl, hσ, hbl, add_comm _ _⟩

/-- Finite-sum (`finsum`) characterization of proper totally compatible structures on
$(J(I(X, K)), \cdot)$ for a finite poset $X$: a bilinear product $*$ is a proper totally compatible
structure if and only if $* = \blacktriangleleft + \sum_{\mathcal{C} \in X^2_< / {\sim}}
\alpha_{\mathcal{C}} *_{\mathcal{C}}$ for an annihilator-valued structure $\blacktriangleleft$ and
scalars $\alpha : X^2_< / {\sim} \to K$. -/
theorem isProperTotallyCompatibleStructure_iff_annihilatorValued_add_finsum_pairClassMul
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X} :
    NonAssocAlgebra.IsProperTotallyCompatibleStructure K star ↔
      ∃ (bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
        (α : StrictPairQuot X → K),
        NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
          star = bl + ∑ᶠ C : StrictPairQuot X, α C • pairClassMul K C := by
  rw [isProperTotallyCompatibleStructure_jacobsonRadical_iff_eq_add]
  constructor
  · rintro ⟨σ, bl, hσ, hbl, rfl⟩
    obtain ⟨α, hα⟩ := exists_finsum_pairClassMul_of_isConstantOnChains hσ
    exact ⟨bl, α, hbl, by rw [hα, add_comm]⟩
  · rintro ⟨bl, α, hbl, rfl⟩
    obtain ⟨σ, hσ, hlin⟩ :=
      exists_isConstantOnChains_of_mem_span_pairClassMul (finsum_pairClassMul_mem_span α)
    exact ⟨σ, bl, hσ, hbl, by rw [hlin, add_comm]⟩

end ProperClassificationFinite

end Papers.arxiv_2512_24881
