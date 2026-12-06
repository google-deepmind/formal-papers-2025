module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Banecki, "Homotopy properties of
   regular mappings into real retract rational varieties", arXiv:2505.11203 (arXiv:2505.11203v1),
   https://arxiv.org/abs/2505.11203, DOI: https://doi.org/10.1112/blms.70335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RetractRational.LojasiewiczTube
public import PaperLib.Geometry.RetractRational.PreprintHypotheses
public import Papers.arxiv_2505_11203.SphereSplits

import PaperLib.Geometry.RetractRational.NonsingularProps

/-!
# Preliminaries, Relative Approximation, and Rational H-Spaces

Formalization of Section 1 summary theorems (Definition 1.1, Theorems 1.2–1.3) and Section 2
(Lemma 2.1, Corollary 2.2 with its sharp repair and erratum counterexample, Observation 2.3,
Definition 2.4, and Theorem 2.5) of Juliusz Banecki, *Homotopy properties of regular mappings into
real retract rational varieties* (`arXiv:2505.11203v1`), proved under standard Lean axioms (with
explicit `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty` and
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty` binders where those external
preprint results are invoked, paired with unconditional theorems for uniformly retract rational
varieties).

## Main declarations

- `Papers.arxiv_2505_11203.retractRational_iff`,
  `Papers.arxiv_2505_11203.uniformlyRetractRational_of_retractRational`,
  `Papers.arxiv_2505_11203.relative_regular_approximation_of_uniformlyRetractRational`,
  `Papers.arxiv_2505_11203.relative_regular_approximation`,
  `Papers.arxiv_2505_11203.zeroSection_function_gluing`,
  `Papers.arxiv_2505_11203.zeroSection_map_gluing`,
  `Papers.arxiv_2505_11203.not_zeroSection_map_gluing_without_extension`,
  `Papers.arxiv_2505_11203.exists_ambient_zariskiOpen_retraction_of_uniformlyRetractRational`,
  `Papers.arxiv_2505_11203.exists_ambient_zariskiOpen_retraction`
- `Papers.arxiv_2505_11203.IsRationalHSpace`, `Papers.arxiv_2505_11203.isRationalHSpace_def`,
  `Papers.arxiv_2505_11203.isRationalHSpace_iff`,
  `Papers.arxiv_2505_11203.IsRationalHSpace.isAlgebraicSet`,
  `Papers.arxiv_2505_11203.IsRationalHSpace.isZariskiIrreducible`,
  `Papers.arxiv_2505_11203.IsRationalHSpace.exists_product_open_mul`,
  `Papers.arxiv_2505_11203.isRationalHSpace_of_uniformlyRetractRational`,
  `Papers.arxiv_2505_11203.isRationalHSpace_of_retractRational`,
  `Papers.arxiv_2505_11203.isRationalHSpace_unitSphereLocus`,
  `Papers.arxiv_2505_11203.isRationalHSpace_unitSphereNorthPole`,
  `Papers.arxiv_2505_11203.not_isRationalHSpace_unitSphereLocus_zero`

## Source correspondence

Structured against Banecki, `arXiv:2505.11203v1` (`v1.1.tex`):
- Def 1.1 (`v1.1.tex:93-99`): `Papers.arxiv_2505_11203.retractRational_iff`.
- Thm 1.2 (`\label{rr=>urr}`, `v1.1.tex:104-110`):
  `Papers.arxiv_2505_11203.uniformlyRetractRational_of_retractRational`.
- Thm 1.3 (`\label{approx_thm}`, `v1.1.tex:113-120`):
  `Papers.arxiv_2505_11203.relative_regular_approximation`,
  `Papers.arxiv_2505_11203.relative_regular_approximation_of_uniformlyRetractRational`.
- Lem 2.1 (`\label{gluing_lem}`, `v1.1.tex:167-177`):
  `Papers.arxiv_2505_11203.zeroSection_function_gluing`.
- Cor 2.2 (`\label{gluing_cor}`, `v1.1.tex:181-195`):
  `Papers.arxiv_2505_11203.zeroSection_map_gluing` (sharp repair) and
  `Papers.arxiv_2505_11203.not_zeroSection_map_gluing_without_extension` (counterexample).
- Obs 2.3 (`\label{embedding_lem}`, `v1.1.tex:199-204`):
  `Papers.arxiv_2505_11203.exists_ambient_zariskiOpen_retraction`,
  `Papers.arxiv_2505_11203.exists_ambient_zariskiOpen_retraction_of_uniformlyRetractRational`.
- Def 2.4 (`v1.1.tex:210-216`): `Papers.arxiv_2505_11203.IsRationalHSpace`,
  `Papers.arxiv_2505_11203.IsRationalHSpace.exists_product_open_mul`.
- Thm 2.5 (`\label{rep_of_mu}`, `v1.1.tex:218-265`):
  `Papers.arxiv_2505_11203.isRationalHSpace_of_retractRational`,
  `Papers.arxiv_2505_11203.isRationalHSpace_of_uniformlyRetractRational`.

## Formalization notes

- **Corollary 2.2 (`\label{gluing_cor}`, `v1.1.tex:181-195` in `arXiv:2505.11203v1`)**:
  Corollary 2.2 omits the hypothesis from Lemma 2.1 (`v1.1.tex:172`) requiring the restriction of
  `F : Y × ℝ^n ⇢ Z` along `(dom F) ∩ (Y × {0})` to extend regularly to all of `Y × {0}` (and prints
  codomain `Y` rather than `Z` in `v1.1.tex:184`). Without that extension hypothesis, on `Y = ℝ¹`,
  `y₀ = 0`, `n = 1`, `Z = ℝ¹`, and `U = {(y, v) ∈ ℝ¹ × ℝ¹ | 1 - y + v ≠ 0}`, the regular map
  `F(y, v) = (1 - y + v)⁻¹` satisfies `F(y, q(y) · 0) = (1 - y)⁻¹` along `v = 0` independently of
  `q`, which has a pole at `(1, 0) ∈ Y × {0}` and admits no continuous or regular extension across
  `Y × {0}` (`Papers.arxiv_2505_11203.not_zeroSection_map_gluing_without_extension`). Restoring
  the regular extension `H : Y → Z` along `Y × {0}` yields the sharp repair
  `Papers.arxiv_2505_11203.zeroSection_map_gluing`; in Theorem 2.5 (`v1.1.tex:224-234`), this
  hypothesis holds automatically via `H = id_Y` (`Z = Y`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_11203

open MvPolynomial Metric Set Topology Topology.Homotopy PaperLib.Geometry.RetractRational

/-! ### 1. Summary results on retract rational varieties and relative regular approximation -/

section SummaryResults

/-- Characterization of retract rationality of a real affine variety `Y ⊆ σ → ℝ` via regular maps
`i : U → V` and `r : V → U` with `r ∘ i = id` on a Zariski-open dense `U ⊆ Y`. -/
theorem retractRational_iff {σ : Type*} {Y : Set (σ → ℝ)} :
    IsRetractRational Y ↔ IsAlgebraicSet ℝ Y ∧
      ∃ (n : ℕ) (U : Set (σ → ℝ)) (V : Set (Fin n → ℝ)) (i : U → V) (r : V → U),
        IsZariskiOpenIn U Y ∧ IsZariskiDenseIn U Y ∧ IsZariskiOpenIn V univ ∧
          IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id :=
  isRetractRational_iff

/-- Every nonsingular retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`) is uniformly
retract rational under `PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`. -/
theorem uniformlyRetractRational_of_retractRational {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hURR : UniformRetractRationalProperty)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) : IsUniformlyRetractRational Y :=
  isUniformlyRetractRational_of_property hURR hY hYns

/-- Relative compact-open regular approximation into a nonsingular uniformly retract rational real
affine variety `Y ⊆ τ → ℝ` relative to a compact Zariski-closed `Z ⊆ X` under
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`. -/
theorem relative_regular_approximation_of_uniformlyRetractRational
    {σ τ : Type*} [Finite σ] [Finite τ] {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hRSW : RelativeRegularApproxProperty)
    (hX : IsAlgebraicSet ℝ X) (hZ : IsZariskiClosedIn Z X) (hZcomp : IsCompact Z)
    (hY : IsUniformlyRetractRational Y) (hYns : IsNonsingular ℝ Y) (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z))) :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f' ∧
      ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)} :=
  relativeRegularApprox_of_property hRSW hX hZ hZcomp hY hYns f hhom hfZ

/-- Relative compact-open regular approximation into a nonsingular retract rational real affine
variety `Y ⊆ τ → ℝ` relative to a compact Zariski-closed `Z ⊆ X` under
`PaperLib.Geometry.RetractRational.UniformRetractRationalProperty` and
`PaperLib.Geometry.RetractRational.RelativeRegularApproxProperty`. -/
theorem relative_regular_approximation
    {σ τ : Type*} [Finite σ] [Finite τ] {X Z : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hURR : UniformRetractRationalProperty)
    (hRSW : RelativeRegularApproxProperty)
    (hX : IsAlgebraicSet ℝ X) (hZ : IsZariskiClosedIn Z X) (hZcomp : IsCompact Z)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) (f : C(X, Y))
    (hhom : ∃ (g : X → Y) (hg : IsRegularMap g), f.Homotopic ⟨g, hg.continuous⟩)
    (hfZ : IsRegularMap (fun z : Z ↦ f (Set.inclusion hZ.subset z))) :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f' ∧
      ∀ z : Z, f' (Set.inclusion hZ.subset z) = f (Set.inclusion hZ.subset z)} :=
  relativeRegularApprox_retractRational_of_properties
    hURR hRSW hX hZ hZcomp hY hYns f hhom hfZ

end SummaryResults

/-! ### 2. Zero-section scaling, erratum counterexample, and ambient Zariski-open retractions -/

section Preliminaries

/-- **Scalar zero-section polynomial scaling and gluing**: if `Y` is Zariski-irreducible,
`Q * f = P` near `U ∩ (Y × {0})`, and `f` along `U ∩ (Y × {0})` extends to a regular `h : Y → ℝ`,
then `(y, v) ↦ f(y, Q(y, 0) • v)` extends regularly to a Zariski-open neighborhood of `Y × {0}`. -/
theorem zeroSection_function_gluing {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsZariskiIrreducible Y) {n : ℕ} {U W V₀ : Set (σ ⊕ Fin n → ℝ)}
    (hU : IsZariskiOpenIn U (zariskiProd Y univ)) (hU0 : (U ∩ zeroSection Y n).Nonempty)
    (hW : IsZariskiOpenIn W (zariskiProd Y univ)) (hW0 : zeroSection Y n ⊆ W)
    (hV₀ : IsZariskiOpenIn V₀ (U ∩ W)) (hUV₀ : U ∩ zeroSection Y n ⊆ V₀) {f : U → ℝ}
    (hf : IsRegularFunction f) {P Q : W → ℝ} (hP : IsRegularFunction P) (hQ : IsRegularFunction Q)
    (hQfP : ∀ z : V₀, Q ⟨z.1, (hV₀.subset z.2).2⟩ * f ⟨z.1, (hV₀.subset z.2).1⟩ =
      P ⟨z.1, (hV₀.subset z.2).2⟩) {h : Y → ℝ} (hh : IsRegularFunction h)
    (hf_zero : ∀ (y : Y) (hyU : Sum.elim y.1 0 ∈ U), f ⟨Sum.elim y.1 0, hyU⟩ = h y) :
    ∃ (U_ext : Set (σ ⊕ Fin n → ℝ)) (g_ext : U_ext → ℝ),
      IsZariskiOpenIn U_ext (zariskiProd Y univ) ∧ zeroSection Y n ⊆ U_ext ∧
      IsRegularFunction g_ext ∧
      (∀ (y : Y) (hy0 : Sum.elim y.1 0 ∈ U_ext), g_ext ⟨Sum.elim y.1 0, hy0⟩ = h y) ∧
      IsZariskiOpenIn (U_ext ∩ {z : σ ⊕ Fin n → ℝ | ∃ hy : (z ∘ Sum.inl) ∈ Y, Sum.elim (z ∘ Sum.inl)
        (Q ⟨Sum.elim (z ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
          (z ∘ Sum.inr)) ∈ U}) (zariskiProd Y univ) ∧
      U ∩ zeroSection Y n ⊆ U_ext ∩ {z : σ ⊕ Fin n → ℝ | ∃ hy : (z ∘ Sum.inl) ∈ Y,
        Sum.elim (z ∘ Sum.inl) (Q ⟨Sum.elim (z ∘ Sum.inl) 0,
          hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ • (z ∘ Sum.inr)) ∈ U} ∧
      ∀ (z : U_ext) (hy : (z.1 ∘ Sum.inl) ∈ Y) (hzU : Sum.elim (z.1 ∘ Sum.inl)
        (Q ⟨Sum.elim (z.1 ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
          (z.1 ∘ Sum.inr)) ∈ U), g_ext z = f ⟨_, hzU⟩ :=
  exists_regular_extension_zeroSection_scaled_function
    hY hU hU0 hW hW0 hV₀ hUV₀ hf hP hQ hQfP hh hf_zero

/-- **Vector-valued zero-section polynomial scaling and gluing (repaired form)**: if `Y` is
Zariski-irreducible, `Z` is an algebraic set, and `F : U → Z` near `(y₀, 0)` extends along
`U ∩ (Y × {0})` to a regular map `H : Y → Z`, then there exist a regular `q : Y → ℝ` with
`q y₀ = 1` and a regular extension `G : U_ext → Z` of `(y, v) ↦ F(y, q(y) • v)` across `Y × {0}`. -/
theorem zeroSection_map_gluing {σ τ : Type*} [Finite σ] [Finite τ] {Y : Set (σ → ℝ)}
    (hY : IsZariskiIrreducible Y) (y₀ : Y) (n : ℕ) {Z : Set (τ → ℝ)} (hZ : IsAlgebraicSet ℝ Z)
    {U : Set (σ ⊕ Fin n → ℝ)} (hU : IsZariskiOpenIn U (zariskiProd Y univ))
    (hy₀U : Sum.elim y₀.1 0 ∈ U) {F : U → Z} (hF : IsRegularMap F) {H : Y → Z} (hH : IsRegularMap H)
    (hF_zero : ∀ (y : Y) (hyU : Sum.elim y.1 0 ∈ U), F ⟨Sum.elim y.1 0, hyU⟩ = H y) :
    ∃ (q : Y → ℝ) (U_ext U_agree : Set (σ ⊕ Fin n → ℝ)) (G : U_ext → Z),
      IsZariskiOpenIn U_ext (zariskiProd Y univ) ∧ zeroSection Y n ⊆ U_ext ∧
      IsRegularFunction q ∧ q y₀ = 1 ∧ IsRegularMap G ∧
      (∀ (y : Y) (hy0 : Sum.elim y.1 0 ∈ U_ext), G ⟨Sum.elim y.1 0, hy0⟩ = H y) ∧
      IsZariskiOpenIn U_agree (zariskiProd Y univ) ∧ U_agree ⊆ U_ext ∧
      Sum.elim y₀.1 0 ∈ U_agree ∧ (∀ z ∈ U_agree, ∃ hy : (z ∘ Sum.inl) ∈ Y,
        Sum.elim (z ∘ Sum.inl) (q ⟨z ∘ Sum.inl, hy⟩ • (z ∘ Sum.inr)) ∈ U) ∧
      ∀ (z : U_ext) (hy : (z.1 ∘ Sum.inl) ∈ Y)
        (hzU : Sum.elim (z.1 ∘ Sum.inl) (q ⟨z.1 ∘ Sum.inl, hy⟩ • (z.1 ∘ Sum.inr)) ∈ U),
        G z = F ⟨_, hzU⟩ :=
  exists_regular_extension_zeroSection_scaled_map hY y₀ n hZ hU hy₀U hF hH hF_zero

/-- **Genuine-carrier counterexample to unamended zero-section map gluing without zero-section
extension**: on `Y = ℝ¹`, `y₀ = 0`, `n = 1`, `Z = ℝ¹`, and `F(y, v) = (1 - y + v)⁻¹`, all standing
hypotheses hold simultaneously, yet no continuous or regular extension across `Y × {0}` exists for
any scaling function `q : Y → ℝ`. -/
theorem not_zeroSection_map_gluing_without_extension :
    ∃ (Y : Set (Fin 1 → ℝ)) (y₀ : Y) (Z : Set (Fin 1 → ℝ))
      (U : Set (Fin 1 ⊕ Fin 1 → ℝ)) (F : U → Z),
      IsAlgebraicSet ℝ Y ∧ IsZariskiIrreducible Y ∧ IsAlgebraicSet ℝ Z ∧
      IsZariskiOpenIn U (zariskiProd Y univ) ∧ Sum.elim y₀.1 (0 : Fin 1 → ℝ) ∈ U ∧ IsRegularMap F ∧
      (∀ (q : Y → ℝ) (U_ext : Set (Fin 1 ⊕ Fin 1 → ℝ)) (G : U_ext → Z),
        zeroSection Y 1 ⊆ U_ext → Continuous G → ¬ ∀ (z : U_ext) (hy : (z.1 ∘ Sum.inl) ∈ Y)
          (hzU : Sum.elim (z.1 ∘ Sum.inl) (q ⟨z.1 ∘ Sum.inl, hy⟩ • (z.1 ∘ Sum.inr)) ∈ U),
          G z = F ⟨_, hzU⟩) ∧
      ¬ ∃ (q : Y → ℝ) (U_ext U_agree : Set (Fin 1 ⊕ Fin 1 → ℝ)) (G : U_ext → Z),
        IsRegularFunction q ∧ q y₀ = 1 ∧ IsZariskiOpenIn U_ext (zariskiProd Y univ) ∧
        zeroSection Y 1 ⊆ U_ext ∧ IsRegularMap G ∧ IsZariskiOpenIn U_agree (zariskiProd Y univ) ∧
        Sum.elim y₀.1 (0 : Fin 1 → ℝ) ∈ U_agree ∧ ∃ hsub : U_agree ⊆ U_ext, ∀ z : U_agree,
          ∃ (hy : (z.1 ∘ Sum.inl) ∈ Y)
            (hzU : Sum.elim (z.1 ∘ Sum.inl) (q ⟨z.1 ∘ Sum.inl, hy⟩ • (z.1 ∘ Sum.inr)) ∈ U),
            G ⟨z.1, hsub z.2⟩ = F ⟨_, hzU⟩ := by
  obtain ⟨hU_open, h00_mem, hF_reg, hno_cont, hno_reg⟩ :=
    not_exists_zeroSection_scaled_extension_inv_one_sub_add
  refine ⟨univ, ⟨0, mem_univ 0⟩, univ, {z | 1 - z (Sum.inl 0) + z (Sum.inr 0) ≠ 0},
    fun z ↦ ⟨fun _ ↦ (1 - z.1 (Sum.inl 0) + z.1 (Sum.inr 0))⁻¹, mem_univ _⟩,
    isAlgebraicSet_univ, isZariskiIrreducible_univ, isAlgebraicSet_univ, hU_open, h00_mem, hF_reg,
    fun q U_ext G hzero hG_cont hagree ↦ hno_cont q U_ext G hzero hG_cont fun z hzU ↦
      hagree z (mem_univ _) hzU, ?_⟩
  rintro ⟨q, U_ext, U_agree, G, hq_reg, _, hU_ext, hzero, hG_reg, hU_agree, hy₀_agree, hsub, hagr⟩
  exact hno_reg q hq_reg U_ext U_agree G hU_ext hzero hG_reg hU_agree ⟨_, hy₀_agree⟩ hsub
    fun z ↦ let ⟨_, hzU, heq⟩ := hagr z; ⟨hzU, heq⟩

/-- **Ambient Zariski-open regular retraction (unconditional)**: every point `y₀` of a uniformly
retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`) admits a Zariski-open `W ⊆ univ`
and a regular retraction `R : W → Y` fixing `Y ∩ W`. -/
theorem exists_ambient_zariskiOpen_retraction_of_uniformlyRetractRational
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)} (hY : IsUniformlyRetractRational Y) (y₀ : Y) :
    ∃ (W : Set (σ → ℝ)) (R : W → Y), IsZariskiOpenIn W Set.univ ∧ y₀.1 ∈ W ∧ IsRegularMap R ∧
      ∀ (y : σ → ℝ) (hyY : y ∈ Y) (hyW : y ∈ W), R ⟨y, hyW⟩ = ⟨y, hyY⟩ :=
  hY.exists_ambient_zariskiOpen_retraction y₀

/-- **Ambient Zariski-open regular retraction**: under
`PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`, every point `y₀` of a
nonsingular retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`) admits a Zariski-open
`W ⊆ univ` and a regular retraction `R : W → Y` fixing `Y ∩ W`. -/
theorem exists_ambient_zariskiOpen_retraction {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hURR : UniformRetractRationalProperty)
    (hY : IsRetractRational Y) (hYns : IsNonsingular ℝ Y) (y₀ : Y) :
    ∃ (W : Set (σ → ℝ)) (R : W → Y), IsZariskiOpenIn W Set.univ ∧ y₀.1 ∈ W ∧ IsRegularMap R ∧
      ∀ (y : σ → ℝ) (hyY : y ∈ Y) (hyW : y ∈ W), R ⟨y, hyW⟩ = ⟨y, hyY⟩ :=
  exists_ambient_zariskiOpen_retraction_of_property hURR hY hYns y₀

end Preliminaries

/-! ### 3. Rational H-spaces, pointed biregular invariance, and Łojasiewicz gluing -/

section RationalHSpaces

/-- A pointed real affine variety `(Y, y₀)` (`Y ⊆ σ → ℝ`) is a *rational H-space* if `Y` is a
Zariski-irreducible real algebraic set and there exist a Zariski-open subset `A ⊆ zariskiProd Y Y`
containing `(Y × {y₀}) ∪ ({y₀} × Y)` and a regular map `μ : A → Y` whose left and right slices
`y ↦ μ(y, y₀)` and `y ↦ μ(y₀, y)` are homotopic to `ContinuousMap.id Y` relative to `{y₀}`. -/
def IsRationalHSpace {σ : Type*} (Y : Set (σ → ℝ)) (y₀ : Y) : Prop :=
  IsAlgebraicSet ℝ Y ∧ IsZariskiIrreducible Y ∧
    ∃ (A : Set (σ ⊕ σ → ℝ)) (_ : IsZariskiOpenIn A (zariskiProd Y Y))
      (hA_axes : zariskiProd Y {y₀.1} ∪ zariskiProd {y₀.1} Y ⊆ A) (μ : A → Y) (hμ : IsRegularMap μ),
      ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y.1 y₀.1,
          hA_axes (Or.inl (sumElim_mem_zariskiProd_iff.mpr ⟨y.2, rfl⟩))⟩,
        (hμ.comp (((IsRegularMap.id Y).sumElim_zariskiProd
          (IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _)))).comp_inclusion
          (subset_union_left.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀} ∧
      ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y₀.1 y.1,
          hA_axes (Or.inr (sumElim_mem_zariskiProd_iff.mpr ⟨rfl, y.2⟩))⟩,
        (hμ.comp (((IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _))).sumElim_zariskiProd
          (IsRegularMap.id Y)).comp_inclusion
          (subset_union_right.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀}

/-- Definitional equality for `IsRationalHSpace`. -/
theorem isRationalHSpace_def {σ : Type*} (Y : Set (σ → ℝ)) (y₀ : Y) :
    IsRationalHSpace Y y₀ = (IsAlgebraicSet ℝ Y ∧ IsZariskiIrreducible Y ∧
      ∃ (A : Set (σ ⊕ σ → ℝ)) (_ : IsZariskiOpenIn A (zariskiProd Y Y))
        (hA_axes : zariskiProd Y {y₀.1} ∪ zariskiProd {y₀.1} Y ⊆ A)
        (μ : A → Y) (hμ : IsRegularMap μ),
        ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y.1 y₀.1,
            hA_axes (Or.inl (sumElim_mem_zariskiProd_iff.mpr ⟨y.2, rfl⟩))⟩,
          (hμ.comp (((IsRegularMap.id Y).sumElim_zariskiProd
            (IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _)))).comp_inclusion
            (subset_union_left.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀} ∧
        ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y₀.1 y.1,
            hA_axes (Or.inr (sumElim_mem_zariskiProd_iff.mpr ⟨rfl, y.2⟩))⟩,
          (hμ.comp (((IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _))).sumElim_zariskiProd
            (IsRegularMap.id Y)).comp_inclusion
            (subset_union_right.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀}) := by rfl

/-- Equivalence characterization for `IsRationalHSpace`. -/
@[simp, grind =] theorem isRationalHSpace_iff {σ : Type*} {Y : Set (σ → ℝ)} {y₀ : Y} :
    IsRationalHSpace Y y₀ ↔ IsAlgebraicSet ℝ Y ∧ IsZariskiIrreducible Y ∧
      ∃ (A : Set (σ ⊕ σ → ℝ)) (_ : IsZariskiOpenIn A (zariskiProd Y Y))
        (hA_axes : zariskiProd Y {y₀.1} ∪ zariskiProd {y₀.1} Y ⊆ A)
        (μ : A → Y) (hμ : IsRegularMap μ),
        ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y.1 y₀.1,
            hA_axes (Or.inl (sumElim_mem_zariskiProd_iff.mpr ⟨y.2, rfl⟩))⟩,
          (hμ.comp (((IsRegularMap.id Y).sumElim_zariskiProd
            (IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _)))).comp_inclusion
            (subset_union_left.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀} ∧
        ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y₀.1 y.1,
            hA_axes (Or.inr (sumElim_mem_zariskiProd_iff.mpr ⟨rfl, y.2⟩))⟩,
          (hμ.comp (((IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _))).sumElim_zariskiProd
            (IsRegularMap.id Y)).comp_inclusion
            (subset_union_right.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀} := by rfl

/-- Every rational H-space is a real algebraic set. -/
theorem IsRationalHSpace.isAlgebraicSet {σ : Type*} {Y : Set (σ → ℝ)} {y₀ : Y}
    (hH : IsRationalHSpace Y y₀) : IsAlgebraicSet ℝ Y := hH.1

/-- Every rational H-space is Zariski-irreducible. -/
theorem IsRationalHSpace.isZariskiIrreducible {σ : Type*} {Y : Set (σ → ℝ)} {y₀ : Y}
    (hH : IsRationalHSpace Y y₀) : IsZariskiIrreducible Y := hH.2.1

/-- Product-open bridge for a rational H-space `(Y, y₀)`: extracts a Euclidean-open neighborhood
`A_prod ⊆ Y × Y` of `(univ ×ˢ {y₀}) ∪ ({y₀} ×ˢ univ)` and `μ_cont : C(A_prod, Y)` whose left and
right slices are homotopic to `id` relative to `{y₀}` and whose composition with regular maps is
regular. -/
theorem IsRationalHSpace.exists_product_open_mul {σ : Type*} {Y : Set (σ → ℝ)} {y₀ : Y}
    (hH : IsRationalHSpace Y y₀) :
    ∃ (A_prod : Set (Y × Y)) (_ : IsOpen A_prod)
      (hA_axes : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A_prod) (μ_cont : C(A_prod, Y)),
      (partialMulLeft hA_axes μ_cont).HomotopicRel (ContinuousMap.id Y) {y₀} ∧
      (partialMulRight hA_axes μ_cont).HomotopicRel (ContinuousMap.id Y) {y₀} ∧
      ∀ {τ : Type*} {S : Set (τ → ℝ)} {f₁ f₂ : S → Y}, IsRegularMap f₁ → IsRegularMap f₂ →
        ∀ hmem : ∀ x : S, (f₁ x, f₂ x) ∈ A_prod,
          IsRegularMap (fun x : S ↦ μ_cont ⟨(f₁ x, f₂ x), hmem x⟩) := by
  obtain ⟨_, _, A, hA_zar, hA_axes_zar, μ, hμ, hL, hR⟩ := hH
  let A_prod : Set (Y × Y) := {p : Y × Y | Sum.elim p.1.1 p.2.1 ∈ A}
  have hA_open : IsOpen A_prod :=
    hA_zar.isOpen_preimage_val.preimage (zariskiProdHomeomorph Y Y).symm.continuous
  have hA_axes : univ ×ˢ ({y₀} : Set Y) ∪ {y₀} ×ˢ univ ⊆ A_prod := by
    rintro ⟨y₁, y₂⟩ (⟨_, hy₂⟩ | ⟨hy₁, _⟩)
    · obtain rfl := mem_singleton_iff.mp hy₂
      exact hA_axes_zar (Or.inl (sumElim_mem_zariskiProd_iff.mpr ⟨y₁.2, rfl⟩))
    · obtain rfl := mem_singleton_iff.mp hy₁
      exact hA_axes_zar (Or.inr (sumElim_mem_zariskiProd_iff.mpr ⟨rfl, y₂.2⟩))
  let toA : A_prod → A := fun q ↦ ⟨Sum.elim q.1.1.1 q.1.2.1, q.2⟩
  let μ_cont : C(A_prod, Y) := ⟨μ ∘ toA, hμ.continuous.comp ((continuous_subtype_val.comp
    ((zariskiProdHomeomorph Y Y).symm.continuous.comp continuous_subtype_val)).subtype_mk _)⟩
  refine ⟨A_prod, hA_open, hA_axes, μ_cont, ?_, ?_,
    fun hf₁ hf₂ hmem ↦ hμ.comp ((hf₁.sumElim_zariskiProd hf₂).codRestrict hmem)⟩
  · convert hL using 1; ext1 y; simp [μ_cont, toA]
  · convert hR using 1; ext1 y; simp [μ_cont, toA]

private lemma isZariskiOpenIn_setOf_mem {σ τ : Type*} {U : Set (σ → ℝ)} {V V' : Set (τ → ℝ)}
    {F : U → V} (hF : IsRegularMap F) (hV' : IsZariskiOpenIn V' V) :
    IsZariskiOpenIn {x : σ → ℝ | ∃ hx : x ∈ U, (F ⟨x, hx⟩).1 ∈ V'} U := by
  convert hF.preimage_isZariskiOpenIn hV' using 1; ext x
  exact ⟨fun ⟨hx, hFV⟩ ↦ ⟨⟨x, hx⟩, hFV, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨w.2, hw⟩⟩

private lemma isZariskiOpenIn_setOf_ne_zero_real {σ : Type*} {U : Set (σ → ℝ)}
    {f : U → ℝ} (hf : IsRegularFunction f) :
    IsZariskiOpenIn {x : σ → ℝ | ∃ hx : x ∈ U, f ⟨x, hx⟩ ≠ 0} U := by
  convert isZariskiOpenIn_setOf_mem (F := fun x : U ↦ (⟨fun _ : Fin 1 ↦ f x, mem_univ _⟩ :
    ↥(univ : Set (Fin 1 → ℝ)))) (isRegularMap_iff.mpr fun _ ↦ hf)
    (isZariskiOpenIn_iff.mpr ⟨{0}, isAlgebraicSet_singleton 0, rfl⟩) using 1
  ext x; simp [funext_iff]

private lemma isRegularFunction_one_add_sum_sq {n : ℕ} (Y : Set (Fin n → ℝ)) :
    IsRegularFunction (fun x : Y ↦ 1 + ∑ i : Fin n, x.1 i ^ 2) := by
  refine (IsRegularFunction.const 1).add (Finset.induction_on Finset.univ
    (by simpa using IsRegularFunction.const (0 : ℝ)) fun a s ha ih ↦ ?_)
  rw [show (fun x : Y ↦ ∑ i ∈ insert a s, x.1 i ^ 2) = (fun x : Y ↦ x.1 a ^ 2) +
    fun x : Y ↦ ∑ i ∈ s, x.1 i ^ 2 from funext fun x ↦ Finset.sum_insert ha]
  exact ((IsRegularFunction.coord a).pow 2).add ih

private lemma homotopicRel_id_conj {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    {y₀ : Y} {y₀' : Y'} {φ : Y → Y'} {ψ : Y' → Y} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hψφ : ∀ y : Y, ψ (φ y) = y) (hφ₀ : φ y₀ = y₀') {f : C(Y, Y)} {f' : C(Y', Y')}
    (hf : ∀ y : Y, f y = ψ (f' (φ y))) (hH' : f'.HomotopicRel (ContinuousMap.id Y') {y₀'}) :
    f.HomotopicRel (ContinuousMap.id Y) {y₀} :=
  let ⟨H'⟩ := hH'
  ⟨⟨⟨⟨fun p : unitInterval × Y ↦ ψ (H' (p.1, φ p.2)),
      hψ.comp (H'.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd)))⟩,
    fun y ↦ by change ψ (H' (0, φ y)) = f y; rw [H'.apply_zero, hf],
    fun y ↦ by change ψ (H' (1, φ y)) = y; rw [H'.apply_one]; exact hψφ y⟩, fun t y hy ↦ by
    rw [mem_singleton_iff.mp hy]; change ψ (H' (t, φ y₀)) = f y₀
    rw [hf y₀, hφ₀, H'.eq_fst t (mem_singleton y₀')]⟩⟩

private lemma isRationalHSpace_of_pointedBiregular {σ τ : Type*}
    {Y : Set (σ → ℝ)} {y₀ : Y} {Y' : Set (τ → ℝ)} {y₀' : Y'} (hH' : IsRationalHSpace Y' y₀')
    (hY : IsAlgebraicSet ℝ Y) {φ : Y → Y'} {ψ : Y' → Y} (hφ : IsRegularMap φ)
    (hψ : IsRegularMap ψ) (hψφ : ∀ y : Y, ψ (φ y) = y) (hφψ : ∀ y' : Y', φ (ψ y') = y')
    (hφ₀ : φ y₀ = y₀') : IsRationalHSpace Y y₀ := by
  obtain ⟨_, hY'irr, A', hA'_open, hA'_axes, μ', hμ', hL', hR'⟩ := hH'
  have hiso : AreBiregularlyIsomorphic Y Y' := ⟨φ, ψ, hφ, hψ, funext hψφ, funext hφψ⟩
  let Φ : zariskiProd Y Y → zariskiProd Y' Y' := fun z ↦
    ⟨Sum.elim (φ ⟨z.1 ∘ Sum.inl, (mem_zariskiProd_iff.mp z.2).1⟩).1
      (φ ⟨z.1 ∘ Sum.inr, (mem_zariskiProd_iff.mp z.2).2⟩).1,
      sumElim_mem_zariskiProd_iff.mpr ⟨(φ _).2, (φ _).2⟩⟩
  have hΦ : IsRegularMap Φ := (hφ.comp (IsRegularMap.fst_zariskiProd Y Y)).sumElim_zariskiProd
    (hφ.comp (IsRegularMap.snd_zariskiProd Y Y))
  let A : Set (σ ⊕ σ → ℝ) := {z | ∃ hz : z ∈ zariskiProd Y Y, (Φ ⟨z, hz⟩).1 ∈ A'}
  have hA_open : IsZariskiOpenIn A (zariskiProd Y Y) := isZariskiOpenIn_setOf_mem hΦ hA'_open
  have hA_axes : zariskiProd Y {y₀.1} ∪ zariskiProd {y₀.1} Y ⊆ A := by
    rintro z (hzL | hzR)
    · obtain ⟨hzY, hz0⟩ := mem_zariskiProd_iff.mp hzL
      refine ⟨mem_zariskiProd_iff.mpr ⟨hzY, hz0.symm ▸ y₀.2⟩,
        hA'_axes (Or.inl (sumElim_mem_zariskiProd_iff.mpr ⟨(φ _).2, ?_⟩))⟩
      rw [show (⟨z ∘ Sum.inr, hz0.symm ▸ y₀.2⟩ : Y) = y₀ from Subtype.ext hz0, hφ₀]; rfl
    · obtain ⟨hz0, hzY⟩ := mem_zariskiProd_iff.mp hzR
      refine ⟨mem_zariskiProd_iff.mpr ⟨hz0.symm ▸ y₀.2, hzY⟩,
        hA'_axes (Or.inr (sumElim_mem_zariskiProd_iff.mpr ⟨?_, (φ _).2⟩))⟩
      rw [show (⟨z ∘ Sum.inl, hz0.symm ▸ y₀.2⟩ : Y) = y₀ from Subtype.ext hz0, hφ₀]; rfl
  let Φ_A : A → A' := fun z ↦ ⟨(Φ ⟨z.1, z.2.1⟩).1, z.2.2⟩
  have hμ : IsRegularMap (ψ ∘ μ' ∘ Φ_A) :=
    hψ.comp (hμ'.comp ((hΦ.restrict hA_open.subset).codRestrict fun z ↦ z.2.2))
  refine ⟨hY, hiso.isZariskiIrreducible_iff.mpr hY'irr, A, hA_open, hA_axes, ψ ∘ μ' ∘ Φ_A, hμ,
    homotopicRel_id_conj hφ.continuous hψ.continuous hψφ hφ₀ (fun y ↦ ?_) hL',
    homotopicRel_id_conj hφ.continuous hψ.continuous hψφ hφ₀ (fun y ↦ ?_) hR'⟩
  · change ψ (μ' (Φ_A ⟨Sum.elim y.1 y₀.1, _⟩)) = ψ (μ' ⟨Sum.elim (φ y).1 y₀'.1, _⟩)
    exact congrArg (ψ ∘ μ') (Subtype.ext (funext fun idx ↦
      idx.casesOn (fun _ ↦ rfl) fun j ↦ congrArg (fun w : Y' ↦ w.1 j) hφ₀))
  · change ψ (μ' (Φ_A ⟨Sum.elim y₀.1 y.1, _⟩)) = ψ (μ' ⟨Sum.elim y₀'.1 (φ y).1, _⟩)
    exact congrArg (ψ ∘ μ') (Subtype.ext (funext fun idx ↦
      idx.casesOn (fun i ↦ congrArg (fun w : Y' ↦ w.1 i) hφ₀) fun _ ↦ rfl))

private lemma scaled_axis_mem_tube {n : ℕ} {Y : Set (Fin n → ℝ)}
    {U_ext : Set (Fin n ⊕ Fin n → ℝ)} (hzero_ext : zeroSection Y n ⊆ U_ext) {q : Y → ℝ} {N : ℕ}
    (htube : ∀ (x : Y) (v : Fin n → ℝ),
      ‖WithLp.toLp 2 v‖ < ‖WithLp.toLp 2 x.1‖ * ((1 + ‖WithLp.toLp 2 x.1‖ ^ 2) ^ N)⁻¹ * |q x| →
        Sum.elim x.1 v ∈ U_ext) (x : Y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let invP : ℝ := ((1 + ∑ i : Fin n, x.1 i ^ 2) ^ N)⁻¹
    Sum.elim x.1 (t • (((q x ^ 2 * invP + 1)⁻¹ * q x * invP) • (-x.1))) ∈ U_ext := by
  intro invP
  have hinvP_eq : invP = ((1 + ‖WithLp.toLp 2 x.1‖ ^ 2) ^ N)⁻¹ := by
    dsimp only [invP]; rw [EuclideanSpace.real_norm_sq_eq]
  have hinvP_pos : 0 < invP := by rw [hinvP_eq]; positivity
  by_cases ht_zero : t = 0
  · subst ht_zero; simpa using hzero_ext (sumElim_zero_mem_zeroSection_iff.mpr x.2)
  · by_cases hx_zero : x.1 = 0
    · rw [hx_zero, neg_zero, smul_zero, smul_zero]
      exact hzero_ext (sumElim_zero_mem_zeroSection_iff.mpr (hx_zero ▸ x.2))
    · by_cases hq_zero : q x = 0
      · simp only [hq_zero, mul_zero, zero_mul, zero_smul, smul_zero]
        exact hzero_ext (sumElim_zero_mem_zeroSection_iff.mpr x.2)
      · refine htube x _ ?_
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have hsx_pos : 0 < q x ^ 2 * invP := mul_pos (sq_pos_of_ne_zero hq_zero) hinvP_pos
        have hx_norm_pos : 0 < ‖WithLp.toLp 2 x.1‖ := norm_pos_iff.mpr fun h ↦
          hx_zero (WithLp.toLp_injective 2 (h.trans (WithLp.toLp_zero 2).symm))
        have hcoef_lt : t * (q x ^ 2 * invP + 1)⁻¹ < 1 :=
          (mul_le_mul_of_nonneg_right ht1 (by positivity)).trans_lt
            (by rw [one_mul]; exact inv_lt_one_of_one_lt₀ (by linarith))
        let c : ℝ := -(t * ((q x ^ 2 * invP + 1)⁻¹ * q x * invP))
        have hvec_eq : t • (((q x ^ 2 * invP + 1)⁻¹ * q x * invP) • (-x.1)) = c • x.1 := by
          ext k; simp [c]; ring
        have habs_c : |c| = (t * (q x ^ 2 * invP + 1)⁻¹) * (invP * |q x|) := by
          dsimp only [c]; rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos ht_pos,
            abs_of_pos (inv_pos.mpr (by linarith)), abs_of_pos hinvP_pos]; ring
        rw [hvec_eq, show WithLp.toLp 2 (c • x.1) = c • WithLp.toLp 2 x.1 from rfl, norm_smul,
          Real.norm_eq_abs, habs_c, ← hinvP_eq,
          show (t * (q x ^ 2 * invP + 1)⁻¹) * (invP * |q x|) * ‖WithLp.toLp 2 x.1‖ =
            (t * (q x ^ 2 * invP + 1)⁻¹) * (‖WithLp.toLp 2 x.1‖ * invP * |q x|) by ring]
        simpa using mul_lt_mul_of_pos_right hcoef_lt
          (mul_pos (mul_pos hx_norm_pos hinvP_pos) (abs_pos.mpr hq_zero))

private lemma isRationalHSpace_fin_origin {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y)
    (h0Y : (0 : Fin n → ℝ) ∈ Y) : IsRationalHSpace Y ⟨0, h0Y⟩ := by
  let y₀ : Y := ⟨0, h0Y⟩
  obtain ⟨W, R, hW_open, h0W, hR_reg, hR_id⟩ := hY.exists_ambient_zariskiOpen_retraction y₀
  let P_univ : Set (Fin n ⊕ Fin n → ℝ) := zariskiProd Y (univ : Set (Fin n → ℝ))
  let addMap : P_univ → (univ : Set (Fin n → ℝ)) :=
    fun z ↦ ⟨(z.1 ∘ Sum.inl) + (z.1 ∘ Sum.inr), mem_univ _⟩
  have hadd_reg : IsRegularMap addMap := isRegularMap_iff.mpr fun k ↦
    (IsRegularFunction.coord (Sum.inl k)).add (IsRegularFunction.coord (Sum.inr k))
  let U₀ : Set (Fin n ⊕ Fin n → ℝ) := {z | ∃ hz : z ∈ P_univ, (addMap ⟨z, hz⟩).1 ∈ W}
  have hU₀_open : IsZariskiOpenIn U₀ P_univ := isZariskiOpenIn_setOf_mem hadd_reg hW_open
  have h00_U₀ : Sum.elim y₀.1 (0 : Fin n → ℝ) ∈ U₀ :=
    ⟨sumElim_mem_zariskiProd_iff.mpr ⟨h0Y, mem_univ 0⟩, by simpa [addMap, y₀] using h0W⟩
  let F : U₀ → Y := fun z ↦ R ⟨(z.1 ∘ Sum.inl) + (z.1 ∘ Sum.inr), z.2.2⟩
  have hF_reg : IsRegularMap F :=
    hR_reg.comp ((hadd_reg.restrict hU₀_open.subset).codRestrict fun z ↦ z.2.2)
  have hF_zero : ∀ (y : Y) (hyU : Sum.elim y.1 0 ∈ U₀), F ⟨Sum.elim y.1 0, hyU⟩ = id y := by
    intro y hyU; have hsum : (Sum.elim y.1 (0 : Fin n → ℝ) ∘ Sum.inl) +
      (Sum.elim y.1 (0 : Fin n → ℝ) ∘ Sum.inr) = y.1 := by ext k; simp
    change R ⟨_, hyU.2⟩ = y; rw [show (⟨_, hyU.2⟩ : W) = ⟨y.1, hsum ▸ hyU.2⟩ from Subtype.ext hsum]
    exact hR_id y.1 y.2 (hsum ▸ hyU.2)
  obtain ⟨q, U_ext, _, G, hU_ext_open, hzero_ext, hq_reg, hq_zero, hG_reg, hG_zero, _, _, _, _,
      hG_eq_F⟩ := exists_regular_extension_zeroSection_scaled_map hYirr y₀ n hY.isAlgebraicSet
      hU₀_open h00_U₀ hF_reg (IsRegularMap.id Y) hF_zero
  obtain ⟨N, _, htube⟩ :=
    exists_lojasiewicz_origin_pinned_tube hY.isAlgebraicSet n hU_ext_open hzero_ext hq_reg
  let normSqY : Y → ℝ := fun x ↦ 1 + ∑ i : Fin n, x.1 i ^ 2
  have hnormSqY_pos : ∀ x : Y, 0 < normSqY x := fun x ↦
    lt_of_lt_of_le one_pos (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x.1 i)))
  let invPowY : Y → ℝ := fun x ↦ (normSqY x ^ N)⁻¹
  have hinvPowY_reg : IsRegularFunction invPowY :=
    ((isRegularFunction_one_add_sum_sq Y).pow N).inv fun x ↦ (pow_pos (hnormSqY_pos x) N).ne'
  let s : Y → ℝ := fun x ↦ q x ^ 2 * invPowY x
  have hs_reg : IsRegularFunction s := (hq_reg.pow 2).mul hinvPowY_reg
  have hs_nonneg : ∀ x : Y, 0 ≤ s x := fun x ↦
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_pos (hnormSqY_pos x) N).le)
  have hs_zero : s y₀ = 1 := by simp [s, invPowY, normSqY, hq_zero, y₀]
  let YY : Set (Fin n ⊕ Fin n → ℝ) := zariskiProd Y Y
  let sSum : YY → ℝ := fun z ↦ s ⟨z.1 ∘ Sum.inl, (mem_zariskiProd_iff.mp z.2).1⟩ +
    s ⟨z.1 ∘ Sum.inr, (mem_zariskiProd_iff.mp z.2).2⟩
  have hsSum_reg : IsRegularFunction sSum :=
    (hs_reg.comp_isRegularMap (IsRegularMap.fst_zariskiProd Y Y)).add
      (hs_reg.comp_isRegularMap (IsRegularMap.snd_zariskiProd Y Y))
  let D : Set (Fin n ⊕ Fin n → ℝ) := {z | ∃ hz : z ∈ YY, sSum ⟨z, hz⟩ ≠ 0}
  have hD_open : IsZariskiOpenIn D YY := isZariskiOpenIn_setOf_ne_zero_real hsSum_reg
  let fstD : D → Y := fun z ↦ ⟨z.1 ∘ Sum.inl, (mem_zariskiProd_iff.mp z.2.1).1⟩
  let sndD : D → Y := fun z ↦ ⟨z.1 ∘ Sum.inr, (mem_zariskiProd_iff.mp z.2.1).2⟩
  have hfstD_reg : IsRegularMap fstD := (IsRegularMap.fst_zariskiProd Y Y).restrict hD_open.subset
  have hsndD_reg : IsRegularMap sndD := (IsRegularMap.snd_zariskiProd Y Y).restrict hD_open.subset
  let c₁ : D → ℝ := fun z ↦ (s (fstD z) + s (sndD z))⁻¹ * q (fstD z) * invPowY (fstD z)
  have hc₁_reg : IsRegularFunction c₁ :=
    (((hsSum_reg.restrict hD_open.subset).inv fun z ↦ z.2.2).mul
      (hq_reg.comp_isRegularMap hfstD_reg)).mul (hinvPowY_reg.comp_isRegularMap hfstD_reg)
  let v₁ : D → (univ : Set (Fin n → ℝ)) := fun z ↦ ⟨c₁ z • ((sndD z).1 - (fstD z).1), mem_univ _⟩
  have hv₁_reg : IsRegularMap v₁ := isRegularMap_iff.mpr fun k ↦
    hc₁_reg.mul ((IsRegularFunction.coord (Sum.inr k)).sub (IsRegularFunction.coord (Sum.inl k)))
  let pair₁ : D → P_univ := fun z ↦
    ⟨Sum.elim (fstD z).1 (v₁ z).1, sumElim_mem_zariskiProd_iff.mpr ⟨(fstD z).2, mem_univ _⟩⟩
  have hpair₁_reg : IsRegularMap pair₁ := hfstD_reg.sumElim_zariskiProd hv₁_reg
  let A₁ : Set (Fin n ⊕ Fin n → ℝ) := {z | ∃ hz : z ∈ D, (pair₁ ⟨z, hz⟩).1 ∈ U_ext}
  have hA₁_in_D : IsZariskiOpenIn A₁ D := isZariskiOpenIn_setOf_mem hpair₁_reg hU_ext_open
  have hA₁_open : IsZariskiOpenIn A₁ YY := hA₁_in_D.trans hD_open
  have haxis₁ : zariskiProd Y {y₀.1} ⊆ A₁ := by
    intro z hz; obtain ⟨hzY, hz0⟩ := mem_zariskiProd_iff.mp hz; let x : Y := ⟨z ∘ Sum.inl, hzY⟩
    have hzr : (⟨z ∘ Sum.inr, hz0.symm ▸ h0Y⟩ : Y) = y₀ := Subtype.ext hz0
    have hzD : z ∈ D := ⟨mem_zariskiProd_iff.mpr ⟨hzY, hz0.symm ▸ h0Y⟩, by
      change s x + s ⟨z ∘ Sum.inr, _⟩ ≠ 0; rw [hzr, hs_zero]; linarith [hs_nonneg x]⟩
    refine ⟨hzD, ?_⟩
    have hv_eq : (v₁ ⟨z, hzD⟩).1 = (1 : ℝ) • (((s x + 1)⁻¹ * q x * invPowY x) • (-x.1)) := by
      change c₁ ⟨z, hzD⟩ • ((sndD ⟨z, hzD⟩).1 - (fstD ⟨z, hzD⟩).1) = _
      simp [c₁, show sndD ⟨z, hzD⟩ = y₀ from hzr, show fstD ⟨z, hzD⟩ = x from rfl, hs_zero, y₀]
    change Sum.elim x.1 (v₁ ⟨z, hzD⟩).1 ∈ U_ext; rw [hv_eq]
    exact scaled_axis_mem_tube hzero_ext htube x zero_le_one le_rfl
  let μ₁ : A₁ → Y := fun z ↦ G ⟨(pair₁ ⟨z.1, z.2.1⟩).1, z.2.2⟩
  have hμ₁_reg : IsRegularMap μ₁ :=
    hG_reg.comp ((hpair₁_reg.restrict hA₁_in_D.subset).codRestrict fun z ↦ z.2.2)
  let swapYY : YY → YY := fun z ↦ ⟨z.1 ∘ Sum.swap,
    mem_zariskiProd_iff.mpr ⟨(mem_zariskiProd_iff.mp z.2).2, (mem_zariskiProd_iff.mp z.2).1⟩⟩
  have hswap_reg : IsRegularMap swapYY :=
    isRegularMap_iff.mpr fun idx ↦ IsRegularFunction.coord idx.swap
  let A₂ : Set (Fin n ⊕ Fin n → ℝ) := {z | ∃ hz : z ∈ YY, (swapYY ⟨z, hz⟩).1 ∈ A₁}
  have hA₂_open : IsZariskiOpenIn A₂ YY := isZariskiOpenIn_setOf_mem hswap_reg hA₁_open
  have haxis₂ : zariskiProd {y₀.1} Y ⊆ A₂ := fun z hz ↦
    let ⟨hz0, hzY⟩ := mem_zariskiProd_iff.mp hz
    ⟨mem_zariskiProd_iff.mpr ⟨hz0.symm ▸ h0Y, hzY⟩, haxis₁ (mem_zariskiProd_iff.mpr ⟨hzY, hz0⟩)⟩
  let swapA : A₂ → A₁ := fun z ↦ ⟨z.1 ∘ Sum.swap, z.2.2⟩
  have hμ₂_reg : IsRegularMap (μ₁ ∘ swapA) :=
    hμ₁_reg.comp ((hswap_reg.restrict hA₂_open.subset).codRestrict fun z ↦ z.2.2)
  let convComb : D → (univ : Set (Fin n → ℝ)) := fun z ↦
    ⟨((s (fstD z) + s (sndD z))⁻¹ * s (sndD z)) • (fstD z).1 +
      ((s (fstD z) + s (sndD z))⁻¹ * s (fstD z)) • (sndD z).1, mem_univ _⟩
  have hconv_reg : IsRegularMap convComb := isRegularMap_iff.mpr fun k ↦
    let hinv := (hsSum_reg.restrict hD_open.subset).inv fun z ↦ z.2.2
    ((hinv.mul (hs_reg.comp_isRegularMap hsndD_reg)).mul
      (IsRegularFunction.coord (Sum.inl k))).add
      ((hinv.mul (hs_reg.comp_isRegularMap hfstD_reg)).mul (IsRegularFunction.coord (Sum.inr k)))
  have hμ₁_eq_R : ∀ (z : A₁) (hW_z : (convComb ⟨z.1, z.2.1⟩).1 ∈ W),
      μ₁ z = R ⟨(convComb ⟨z.1, z.2.1⟩).1, hW_z⟩ := by
    intro z hW_z; let zD : D := ⟨z.1, z.2.1⟩
    have hlin : (fstD zD).1 + q (fstD zD) • (v₁ zD).1 = (convComb zD).1 := by
      ext k; have hden : s (fstD zD) + s (sndD zD) ≠ 0 := zD.2.2
      dsimp only [v₁, c₁, convComb, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc (fstD zD).1 k + q (fstD zD) * ((s (fstD zD) + s (sndD zD))⁻¹ * q (fstD zD) *
            invPowY (fstD zD) * ((sndD zD).1 k - (fstD zD).1 k))
          = (s (fstD zD) + s (sndD zD))⁻¹ * (s (fstD zD) + s (sndD zD)) * (fstD zD).1 k +
              (s (fstD zD) + s (sndD zD))⁻¹ * s (fstD zD) * ((sndD zD).1 k - (fstD zD).1 k) := by
            rw [inv_mul_cancel₀ hden, one_mul]; dsimp only [s]; ring
        _ = (s (fstD zD) + s (sndD zD))⁻¹ * s (sndD zD) * (fstD zD).1 k +
              (s (fstD zD) + s (sndD zD))⁻¹ * s (fstD zD) * (sndD zD).1 k := by ring
    have hzU₀ : Sum.elim (fstD zD).1 (q (fstD zD) • (v₁ zD).1) ∈ U₀ :=
      ⟨sumElim_mem_zariskiProd_iff.mpr ⟨(fstD zD).2, mem_univ _⟩, by
        change (fstD zD).1 + q (fstD zD) • (v₁ zD).1 ∈ W; rwa [hlin]⟩
    change G ⟨(pair₁ zD).1, z.2.2⟩ = R ⟨(convComb zD).1, hW_z⟩
    rw [hG_eq_F ⟨(pair₁ zD).1, z.2.2⟩ (fstD zD).2 hzU₀]; exact congrArg R (Subtype.ext hlin)
  let A₁₂ : Set (Fin n ⊕ Fin n → ℝ) := A₁ ∩ A₂
  have h00_A₁₂ : Sum.elim y₀.1 y₀.1 ∈ A₁₂ :=
    ⟨haxis₁ (sumElim_mem_zariskiProd_iff.mpr ⟨h0Y, rfl⟩),
      haxis₂ (sumElim_mem_zariskiProd_iff.mpr ⟨rfl, h0Y⟩)⟩
  have hA₁₂_irr : IsZariskiIrreducible A₁₂ :=
    (hYirr.zariskiProd hYirr).isZariskiIrreducible_of_isZariskiOpenIn
      (hA₁_open.inter hA₂_open) ⟨_, h00_A₁₂⟩
  have hA₁₂_sub_D : A₁₂ ⊆ D := inter_subset_left.trans hA₁_in_D.subset
  let Ω₀ : Set (Fin n ⊕ Fin n → ℝ) := {z | ∃ hz : z ∈ A₁₂, (convComb ⟨z, hA₁₂_sub_D hz⟩).1 ∈ W}
  have hΩ₀_open : IsZariskiOpenIn Ω₀ A₁₂ :=
    isZariskiOpenIn_setOf_mem (hconv_reg.restrict hA₁₂_sub_D) hW_open
  have h00_Ω₀ : Sum.elim y₀.1 y₀.1 ∈ Ω₀ := ⟨h00_A₁₂, by
    rw [show (convComb ⟨Sum.elim y₀.1 y₀.1, hA₁₂_sub_D h00_A₁₂⟩).1 = 0 by
      ext k; simp [convComb, fstD, sndD, y₀]]; exact h0W⟩
  have hμ₁₂_eq : (μ₁ ∘ Set.inclusion inter_subset_left : A₁₂ → Y) =
      ((μ₁ ∘ swapA) ∘ Set.inclusion inter_subset_right : A₁₂ → Y) := by
    refine (hμ₁_reg.restrict inter_subset_left).eq_of_eqOn_isZariskiDenseIn
      (hμ₂_reg.restrict inter_subset_right)
      (hA₁₂_irr.isZariskiDenseIn_of_isZariskiOpenIn hΩ₀_open ⟨_, h00_Ω₀⟩) fun z ⟨_, hzW⟩ ↦ ?_
    have hswap_conv : (convComb ⟨z.1 ∘ Sum.swap, (swapA ⟨z.1, z.2.2⟩).2.1⟩).1 =
        (convComb ⟨z.1, z.2.1.1⟩).1 := by
      ext k; dsimp only [convComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show fstD ⟨z.1 ∘ Sum.swap, (swapA ⟨z.1, z.2.2⟩).2.1⟩ = sndD ⟨z.1, z.2.1.1⟩ from
          Subtype.ext rfl,
        show sndD ⟨z.1 ∘ Sum.swap, (swapA ⟨z.1, z.2.2⟩).2.1⟩ = fstD ⟨z.1, z.2.1.1⟩ from
          Subtype.ext rfl, add_comm (s (sndD _)) (s (fstD _))]; ring
    change μ₁ ⟨z.1, z.2.1⟩ = μ₁ (swapA ⟨z.1, z.2.2⟩)
    rw [hμ₁_eq_R ⟨z.1, z.2.1⟩ hzW, hμ₁_eq_R (swapA ⟨z.1, z.2.2⟩) (hswap_conv.symm ▸ hzW)]
    exact congrArg R (Subtype.ext hswap_conv.symm)
  let A : Set (Fin n ⊕ Fin n → ℝ) := A₁ ∪ A₂
  have hA_open : IsZariskiOpenIn A YY := hA₁_open.union hA₂_open
  have hA₁_in_A : IsZariskiOpenIn A₁ A := by
    rw [show A₁ = A ∩ A₁ from (inter_eq_right.mpr subset_union_left).symm]
    exact hA₁_open.mono_inter hA_open.subset
  have hA₂_in_A : IsZariskiOpenIn A₂ A := by
    rw [show A₂ = A ∩ A₂ from (inter_eq_right.mpr subset_union_right).symm]
    exact hA₂_open.mono_inter hA_open.subset
  have hA_axes : zariskiProd Y {y₀.1} ∪ zariskiProd {y₀.1} Y ⊆ A :=
    union_subset (haxis₁.trans subset_union_left) (haxis₂.trans subset_union_right)
  obtain ⟨μ, hμ_reg, hμ_res₁, hμ_res₂⟩ :=
    IsRegularMap.glue_zariskiOpenIn hμ₁_reg hμ₂_reg hA₁_in_A hA₂_in_A Subset.rfl fun x₁ x₂ hx ↦ by
      simpa [show (⟨x₁.1, hx ▸ x₂.2⟩ : A₂) = x₂ from Subtype.ext hx] using
        congrFun hμ₁₂_eq ⟨x₁.1, x₁.2, hx ▸ x₂.2⟩
  let vAxis : Y → Fin n → ℝ := fun x ↦ ((s x + 1)⁻¹ * q x * invPowY x) • (-x.1)
  have hvAxis_cont : Continuous vAxis := ((((hs_reg.continuous.add continuous_const).inv₀
    fun x ↦ by change s x + 1 ≠ 0; linarith [hs_nonneg x]).mul
    hq_reg.continuous).mul hinvPowY_reg.continuous).smul continuous_subtype_val.neg
  have hH_mem : ∀ p : unitInterval × Y, Sum.elim p.2.1 ((1 - (p.1 : ℝ)) • vAxis p.2) ∈ U_ext :=
    fun p ↦ scaled_axis_mem_tube hzero_ext htube p.2
      (sub_nonneg.mpr p.1.2.2) (sub_le_self 1 p.1.2.1)
  let HMap : unitInterval × Y → U_ext :=
    fun p ↦ ⟨Sum.elim p.2.1 ((1 - (p.1 : ℝ)) • vAxis p.2), hH_mem p⟩
  have hHMap_cont : Continuous HMap := (continuous_pi fun idx ↦ idx.casesOn
    (fun i ↦ (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    (fun k ↦ (continuous_apply k).comp (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).smul
        (hvAxis_cont.comp continuous_snd))))).subtype_mk _
  have hμL_eq : ∀ y : Y,
      μ ⟨Sum.elim y.1 y₀.1, hA_axes (Or.inl (sumElim_mem_zariskiProd_iff.mpr ⟨y.2, rfl⟩))⟩ =
      G (HMap (0, y)) := fun y ↦ by
    have hyA₁ : Sum.elim y.1 y₀.1 ∈ A₁ := haxis₁ (sumElim_mem_zariskiProd_iff.mpr ⟨y.2, rfl⟩)
    change μ (Set.inclusion hA₁_in_A.subset ⟨Sum.elim y.1 y₀.1, hyA₁⟩) = G (HMap (0, y))
    rw [hμ_res₁]; change G ⟨(pair₁ ⟨Sum.elim y.1 y₀.1, _⟩).1, _⟩ = G (HMap (0, y))
    congr 1; apply Subtype.ext; ext (i | k); · rfl
    simp [pair₁, HMap, v₁, vAxis, c₁, show sndD ⟨Sum.elim y.1 y₀.1, hyA₁.1⟩ = y₀ from
      Subtype.ext rfl, show fstD ⟨Sum.elim y.1 y₀.1, hyA₁.1⟩ = y from Subtype.ext rfl, hs_zero, y₀]
  have hL_hom : ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y.1 y₀.1,
        hA_axes (Or.inl (sumElim_mem_zariskiProd_iff.mpr ⟨y.2, rfl⟩))⟩,
      (hμ_reg.comp (((IsRegularMap.id Y).sumElim_zariskiProd
        (IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _)))).comp_inclusion
        (subset_union_left.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀} :=
    ⟨⟨⟨⟨G ∘ HMap, hG_reg.continuous.comp hHMap_cont⟩, fun y ↦ (hμL_eq y).symm, fun y ↦ by
      change G ⟨Sum.elim y.1 ((1 - (1 : ℝ)) • vAxis y), _⟩ = y
      rw [show (⟨Sum.elim y.1 ((1 - (1 : ℝ)) • vAxis y), hH_mem (1, y)⟩ : U_ext) =
        ⟨Sum.elim y.1 0, hzero_ext (sumElim_zero_mem_zeroSection_iff.mpr y.2)⟩ by
          apply Subtype.ext; simp]
      exact hG_zero y _⟩, fun t y hy ↦ by
      rw [mem_singleton_iff.mp hy]; change G (HMap (t, y₀)) = μ ⟨Sum.elim y₀.1 y₀.1, _⟩
      rw [hμL_eq y₀]; congr 1; apply Subtype.ext; simp [HMap, vAxis, y₀]⟩⟩
  have hR_hom : ContinuousMap.HomotopicRel ⟨fun y : Y ↦ μ ⟨Sum.elim y₀.1 y.1,
        hA_axes (Or.inr (sumElim_mem_zariskiProd_iff.mpr ⟨rfl, y.2⟩))⟩,
      (hμ_reg.comp (((IsRegularMap.const (⟨y₀.1, rfl⟩ : ({y₀.1} : Set _))).sumElim_zariskiProd
        (IsRegularMap.id Y)).comp_inclusion
        (subset_union_right.trans hA_axes))).continuous⟩ (ContinuousMap.id Y) {y₀} := by
    convert hL_hom using 2; ext1 y
    have hyA₁ : Sum.elim y.1 y₀.1 ∈ A₁ := haxis₁ (sumElim_mem_zariskiProd_iff.mpr ⟨y.2, rfl⟩)
    have hyA₂ : Sum.elim y₀.1 y.1 ∈ A₂ := haxis₂ (sumElim_mem_zariskiProd_iff.mpr ⟨rfl, y.2⟩)
    change μ (Set.inclusion hA₂_in_A.subset ⟨Sum.elim y₀.1 y.1, hyA₂⟩) =
      μ (Set.inclusion hA₁_in_A.subset ⟨Sum.elim y.1 y₀.1, hyA₁⟩)
    rw [hμ_res₂, hμ_res₁]; exact congrArg μ₁ (Subtype.ext (funext fun | .inl _ | .inr _ => rfl))
  exact ⟨hY.isAlgebraicSet, hYirr, A, hA_open, hA_axes, μ, hμ_reg, hL_hom, hR_hom⟩

/-- **Rational H-space theorem for uniformly retract rational varieties (unconditional)**: every
Zariski-irreducible uniformly retract rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`) with
basepoint `y₀ : Y` is a rational H-space under standard Lean axioms. -/
theorem isRationalHSpace_of_uniformlyRetractRational {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y) (y₀ : Y) :
    IsRationalHSpace Y y₀ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let fwdAmb : (σ → ℝ) → (Fin n → ℝ) := fun x j ↦ x (e.symm j) - y₀.1 (e.symm j)
  let bwdAmb : (Fin n → ℝ) → (σ → ℝ) := fun w i ↦ w (e i) + y₀.1 i
  have hbwd_fwd : ∀ x, bwdAmb (fwdAmb x) = x := fun x ↦ funext fun i ↦ by simp [bwdAmb, fwdAmb]
  have hfwd_bwd : ∀ w, fwdAmb (bwdAmb w) = w := fun w ↦ funext fun j ↦ by simp [bwdAmb, fwdAmb]
  let Y' : Set (Fin n → ℝ) := bwdAmb ⁻¹' Y
  have hY'alg : IsAlgebraicSet ℝ Y' := by
    change IsAlgebraicSet ℝ (bwdAmb ⁻¹' Y)
    rw [show bwdAmb = fun (w : Fin n → ℝ) (i : σ) ↦ eval w (X (e i) + C (y₀.1 i)) by
      ext w i; simp [bwdAmb]]
    exact hY.isAlgebraicSet.preimage_eval fun i ↦ X (e i) + C (y₀.1 i)
  have h0Y' : (0 : Fin n → ℝ) ∈ Y' := by
    change bwdAmb 0 ∈ Y; rw [show bwdAmb 0 = y₀.1 from funext fun i ↦ by simp [bwdAmb]]; exact y₀.2
  let φ : Y → Y' := fun y ↦ ⟨fwdAmb y.1, by change bwdAmb _ ∈ Y; rw [hbwd_fwd]; exact y.2⟩
  let ψ : Y' → Y := fun y' ↦ ⟨bwdAmb y'.1, y'.2⟩
  have hφ : IsRegularMap φ := isRegularMap_iff.mpr fun j ↦
    (IsRegularFunction.coord (e.symm j)).sub (IsRegularFunction.const (y₀.1 (e.symm j)))
  have hψ : IsRegularMap ψ := isRegularMap_iff.mpr fun i ↦
    (IsRegularFunction.coord (e i)).add (IsRegularFunction.const (y₀.1 i))
  have hψφ : ∀ y : Y, ψ (φ y) = y := fun y ↦ Subtype.ext (hbwd_fwd y.1)
  have hφψ : ∀ y' : Y', φ (ψ y') = y' := fun y' ↦ Subtype.ext (hfwd_bwd y'.1)
  have hiso : AreBiregularlyIsomorphic Y Y' := ⟨φ, ψ, hφ, hψ, funext hψφ, funext hφψ⟩
  exact isRationalHSpace_of_pointedBiregular
    (isRationalHSpace_fin_origin (hY.of_areBiregularlyIsomorphic hY'alg hiso)
      (hiso.isZariskiIrreducible_iff.mp hYirr) h0Y')
    hY.isAlgebraicSet hφ hψ hψφ hφψ (Subtype.ext (funext fun j ↦ by simp [φ, fwdAmb]))

/-- **Rational H-space theorem for nonsingular retract rational varieties**: assuming
`PaperLib.Geometry.RetractRational.UniformRetractRationalProperty`, every nonsingular retract
rational real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`) with basepoint `y₀ : Y` is a rational
H-space. -/
theorem isRationalHSpace_of_retractRational {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hURR : UniformRetractRationalProperty) (hY : IsRetractRational Y)
    (hYns : IsNonsingular ℝ Y) (y₀ : Y) : IsRationalHSpace Y y₀ :=
  isRationalHSpace_of_uniformlyRetractRational
    (isUniformlyRetractRational_of_property hURR hY hYns)
    (hY.isZariskiIrreducible ⟨y₀.1, y₀.2⟩) y₀

/-! ### 4. Unconditional rational H-space witnesses and separation -/

/-- Every real algebraic unit sphere `TauCeti.unitSphereLocus k` of dimension `k ≥ 1` is
unconditionally a rational H-space at any basepoint `y₀` under standard Lean axioms. -/
theorem isRationalHSpace_unitSphereLocus {k : ℕ} (hk : 1 ≤ k) (y₀ : TauCeti.unitSphereLocus k) :
    IsRationalHSpace (TauCeti.unitSphereLocus k) y₀ :=
  isRationalHSpace_of_uniformlyRetractRational
    (isUniformlyRetractRational_unitSphereLocus k) (isZariskiIrreducible_unitSphereLocus hk) y₀

/-- Every pointed unit sphere `(TauCeti.unitSphereLocus k, unitSphereNorthPole k)` (`k ≥ 1`) is
unconditionally a rational H-space under standard Lean axioms. -/
theorem isRationalHSpace_unitSphereNorthPole {k : ℕ} (hk : 1 ≤ k) :
    IsRationalHSpace (TauCeti.unitSphereLocus k) (unitSphereNorthPole k) :=
  isRationalHSpace_unitSphereLocus hk (unitSphereNorthPole k)

/-- Separation witness: the disconnected zero-sphere `TauCeti.unitSphereLocus 0` is not a rational
H-space at `unitSphereNorthPole 0` because it is not Zariski-irreducible. -/
theorem not_isRationalHSpace_unitSphereLocus_zero :
    ¬ IsRationalHSpace (TauCeti.unitSphereLocus 0) (unitSphereNorthPole 0) :=
  fun h ↦ not_isZariskiIrreducible_unitSphereLocus_zero h.isZariskiIrreducible

end RationalHSpaces

end Papers.arxiv_2505_11203
