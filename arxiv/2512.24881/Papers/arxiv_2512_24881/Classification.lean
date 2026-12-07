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

public import Papers.arxiv_2512_24881.TripleClassMul

/-!
# Classification of Totally Compatible Structures on the Radical of an Incidence Algebra

Explicit classification of all totally compatible bilinear structures on the Jacobson radical
$J(I(X, K))$ of the incidence algebra of a finite poset $X$ over a field $K$, together with the
poset-length characterization of when every totally compatible structure is annihilator-valued
(formalized under standard Lean axioms inside `namespace Papers.arxiv_2512_24881`, building on the
equivalence-class structures `tripleClassMul` constructed in `TripleClassMul.lean`):

1. **Structural lemmas on basis products** (Section 5.2, Lemmas 5.8–5.10):
   vanishing of $e_{xy} * e_{uv}$ for $(12)$-matching products when $y \ne u$ and
   $\max(l(x, y), l(u, v)) > 1$ (`apply_radBasis_eq_zero_of_isSigmaMatching_swap`), concentration of
   $e_{xy} * e_{yz}$ in $K \cdot e_{xz}$ when $\max(l(x, y), l(y, z)) > 1$
   (`apply_radBasis_eq_smul_of_one_lt`, `apply_radBasis_mem_span_of_one_lt`) and in
   $K \cdot e_{xz} + \mathrm{Ann}(J(I(X, K)))$ for all $x < y < z$
   (`apply_radBasis_sub_smul_mem_annihilator`, `apply_radBasis_mem_span_sup_annihilator`), and
   invariance of the $(x, z)$-coefficient $(e_{xy} * e_{yz})(x, z)$ on $\approx$-classes
   `StrictTriple.chainedSetoid` (`tripleProdCoeff_eq_of_chainedSetoid`).
2. **Classification of totally compatible structures** (Section 5.2, Proposition 5.11 and
   Theorem 5.12):
   exact decomposition of totally compatible structures on `jacobsonRadical K X` as sums
   $\bullet + \sum_{\mathcal{C} \in X^3_< / {\approx}} \alpha_{\mathcal{C}} *_{\mathcal{C}}$ of an
   annihilator-valued structure $\bullet$ and a $K$-linear combination of the class structures
   `tripleClassMul K C` (`exists_annihilatorValued_add_finsum_tripleClassMul`,
   `isTotallyCompatibleStructure_jacobsonRadical_iff`,
   `isTotallyCompatibleStructure_jacobsonRadical_iff_finsum`).
3. **Annihilator-valued characterization via poset length** (Section 5.2, Proposition 5.19):
   every totally compatible structure on `jacobsonRadical K X` is annihilator-valued if and only if
   `posetLength X ≤ 2` (`forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff`),
   equivalently `Order.krullDim X ≤ 2`
   (`forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff_krullDim`).

## Main declarations

- `apply_radBasis_eq_zero_of_isSigmaMatching_swap`, `apply_radBasis_eq_smul_of_one_lt`,
  `apply_radBasis_mem_span_of_one_lt`, `apply_radBasis_sub_smul_mem_annihilator`,
  `apply_radBasis_mem_span_sup_annihilator`, `tripleProdCoeff_eq_of_chainedSetoid`.
- `exists_annihilatorValued_add_finsum_tripleClassMul`,
  `isTotallyCompatibleStructure_jacobsonRadical_iff`,
  `isTotallyCompatibleStructure_jacobsonRadical_iff_finsum`.
- `forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff`,
  `forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff_krullDim`.

## Source correspondence

Adapted from Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence
algebra*, `arXiv:2512.24881` (`Matching-R_I_X_K__-05.tex`), Section 5.2:
- `\label{e_xy*e_uv=0-for-y-ne-u-and-l(x_y)>1-or-l(u_v)>1}`:
  `apply_radBasis_eq_zero_of_isSigmaMatching_swap`.
- `\label{e_xy*e_yz-in-span-e_xz+Ann}`: `apply_radBasis_eq_smul_of_one_lt`,
  `apply_radBasis_mem_span_of_one_lt`, `apply_radBasis_sub_smul_mem_annihilator`,
  `apply_radBasis_mem_span_sup_annihilator`.
- `\label{(e_xy*e_yz)(x_z)=(e_uv*e_vw)(u_w)}`: `tripleProdCoeff_eq_of_chainedSetoid`.
- `\label{tot-comp-bl+lin-comb-*_C}`: `exists_annihilatorValued_add_finsum_tripleClassMul`.
- `\label{tot-comp-exactly-bl+lin-comb-*_C}`:
  `isTotallyCompatibleStructure_jacobsonRadical_iff`,
  `isTotallyCompatibleStructure_jacobsonRadical_iff_finsum`.
- `\label{all-tot-comp-ann-val<=>l(X)<=2}`:
  `forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff`,
  `forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff_krullDim`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_24881

open Finset IncidenceAlgebra

/-! ### 1. Structural lemmas on basis products -/

section StructuralLemmas
variable {K X : Type*} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- If $*$ and $\cdot$ are $(12)$-matching on $J(I(X, K))$, then for any $x < y$ and $u < v$ with
$y \ne u$ and $1 < l(x, y)$ or $1 < l(u, v)$, one has $e_{xy} * e_{uv} = 0$. -/
theorem apply_radBasis_eq_zero_of_isSigmaMatching_swap
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hm : LinearMap.IsSigmaMatching (Equiv.swap (0 : Fin 2) 1)
      (LinearMap.mul K (jacobsonRadical K X)) star)
    {x y u v : X} (hxy : x < y) (huv : u < v) (hyu : y ≠ u)
    (hlen : 1 < intervalLength x y ∨ 1 < intervalLength u v) :
    star (radBasis K hxy) (radBasis K huv) = 0 := by
  have hswap := LinearMap.isSigmaMatching_swap_iff.mp hm
  rcases hlen with hlx | hlu
  · obtain ⟨z, hxz, hzy⟩ := (one_lt_intervalLength_iff_exists_oo hxy).mp hlx
    have hfac : radBasis K hxz * radBasis K hzy = radBasis K hxy := by simp
    have hzero : radBasis K hzy * radBasis K huv = 0 := by simp [hyu]
    have hstep := (hswap (radBasis K hxz) (radBasis K hzy) (radBasis K huv)).1
    simp only [LinearMap.mul_apply'] at hstep
    rw [← hfac, hstep, hzero, map_zero]
  · obtain ⟨z, huz, hzv⟩ := (one_lt_intervalLength_iff_exists_oo huv).mp hlu
    have hfac : radBasis K huz * radBasis K hzv = radBasis K huv := by simp
    have hzero : radBasis K hxy * radBasis K huz = 0 := by simp [hyu]
    have hstep := (hswap (radBasis K hxy) (radBasis K huz) (radBasis K hzv)).1
    simp only [LinearMap.mul_apply'] at hstep
    rw [← hfac, ← hstep, hzero, map_zero, LinearMap.zero_apply]

/-- If $*$ and $\cdot$ are totally compatible on $J(I(X, K))$, then for any $x < y < z$ with
$1 < l(x, y)$ or $1 < l(y, z)$, one has $e_{xy} * e_{yz} = (e_{xy} * e_{yz})(x, z) e_{xz}$. -/
theorem apply_radBasis_eq_smul_of_one_lt
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {x y z : X} (hxy : x < y) (hyz : y < z)
    (hlen : 1 < intervalLength x y ∨ 1 < intervalLength y z) :
    star (radBasis K hxy) (radBasis K hyz) =
      (star (radBasis K hxy) (radBasis K hyz)).1 x z • radBasis K (hxy.trans hyz) := by
  have hvanish : ∀ a b : X, (a ≠ x ∨ b ≠ z) →
      (star (radBasis K hxy) (radBasis K hyz)).1 a b = 0 := by
    rcases hlen with hlx | hly
    · obtain ⟨u, hxu, huy⟩ := (one_lt_intervalLength_iff_exists_oo hxy).mp hlx
      have hfac : radBasis K hxu * radBasis K huy = radBasis K hxy := by simp
      obtain ⟨h1, h2, -⟩ := hc (radBasis K hxu) (radBasis K huy) (radBasis K hyz)
      simp only [LinearMap.mul_apply'] at h1 h2
      intro a b hab
      rcases hab with hax | hbz
      · rw [← hfac, h1.trans h2, radBasis_mul_val_apply, ite_eq_right hax]
      · rw [← hfac, h1, mul_radBasis_val_apply, ite_eq_right hbz]
    · obtain ⟨u, hyu, huz⟩ := (one_lt_intervalLength_iff_exists_oo hyz).mp hly
      have hfac : radBasis K hyu * radBasis K huz = radBasis K hyz := by simp
      obtain ⟨-, h2, h3⟩ := hc (radBasis K hxy) (radBasis K hyu) (radBasis K huz)
      simp only [LinearMap.mul_apply'] at h2 h3
      intro a b hab
      rcases hab with hax | hbz
      · rw [← hfac, ← h3, radBasis_mul_val_apply, ite_eq_right hax]
      · rw [← hfac, ← h3, ← h2, mul_radBasis_val_apply, ite_eq_right hbz]
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [jacobsonRadical_smul_val_apply, radBasis_val_apply]
  by_cases hab : a = x ∧ b = z
  · rcases hab with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right hab, mul_zero]
    exact hvanish a b (by tauto)

/-- If $*$ and $\cdot$ are totally compatible on $J(I(X, K))$, then for any $x < y < z$ with
$1 < l(x, y)$ or $1 < l(y, z)$, one has $e_{xy} * e_{yz} \in K \cdot e_{xz}$. -/
theorem apply_radBasis_mem_span_of_one_lt
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {x y z : X} (hxy : x < y) (hyz : y < z)
    (hlen : 1 < intervalLength x y ∨ 1 < intervalLength y z) :
    star (radBasis K hxy) (radBasis K hyz) ∈ K ∙ radBasis K (hxy.trans hyz) :=
  Submodule.mem_span_singleton.mpr
    ⟨(star (radBasis K hxy) (radBasis K hyz)).1 x z,
      (apply_radBasis_eq_smul_of_one_lt hc hxy hyz hlen).symm⟩

/-- If $*$ and $\cdot$ are totally compatible on $J(I(X, K))$, then for all $x < y < z$, the
remainder $e_{xy} * e_{yz} - (e_{xy} * e_{yz})(x, z) e_{xz}$ lies in $\mathrm{Ann}(J(I(X, K)))$. -/
theorem apply_radBasis_sub_smul_mem_annihilator
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {x y z : X} (hxy : x < y) (hyz : y < z) :
    star (radBasis K hxy) (radBasis K hyz) -
        (star (radBasis K hxy) (radBasis K hyz)).1 x z • radBasis K (hxy.trans hyz) ∈
      NonAssocAlgebra.annihilator K (jacobsonRadical K X) := by
  rw [mem_annihilator_jacobsonRadical_iff]
  intro u v _ hne
  rw [jacobsonRadical_sub_val_apply, jacobsonRadical_smul_val_apply, radBasis_val_apply] at hne
  have huv_ne : ¬ (u = x ∧ v = z) := fun ⟨hux, hvz⟩ ↦ by subst hux; subst hvz; simp at hne
  rw [ite_eq_right huv_ne, mul_zero, sub_zero] at hne
  have hxz_len : 1 < intervalLength x z :=
    (one_lt_intervalLength_iff_exists_oo (hxy.trans hyz)).mpr ⟨y, hxy, hyz⟩
  refine ⟨not_not.mp fun humin ↦ hne ?_, not_not.mp fun hvmax ↦ hne ?_⟩
  · obtain ⟨a, hau⟩ := not_isMin_iff.mp humin
    have hentry : (star (radBasis K hxy) (radBasis K hyz)).1 u v =
        (radBasis K hau * star (radBasis K hxy) (radBasis K hyz)).1 a v := by
      rw [radBasis_mul_val_apply, ite_eq_left rfl]
    rw [hentry]
    by_cases hux : u = x
    · subst hux
      have hvz : v ≠ z := fun hvz ↦ huv_ne ⟨rfl, hvz⟩
      obtain ⟨-, -, h3⟩ := hc (radBasis K hau) (radBasis K hxy) (radBasis K hyz)
      simp only [LinearMap.mul_apply'] at h3
      have hfac : radBasis K hxy * radBasis K hyz = radBasis K (hxy.trans hyz) := by simp
      rw [h3, hfac, apply_radBasis_eq_smul_of_one_lt hc hau (hxy.trans hyz) (Or.inr hxz_len),
        jacobsonRadical_smul_val_apply, radBasis_val_apply, ite_eq_right (by tauto), mul_zero]
    · obtain ⟨h1, h2, -⟩ := hc (radBasis K hau) (radBasis K hxy) (radBasis K hyz)
      simp only [LinearMap.mul_apply'] at h1 h2
      have hzero : radBasis K hau * radBasis K hxy = 0 := by simp [hux]
      rw [← h2, ← h1, hzero, map_zero, LinearMap.zero_apply, jacobsonRadical_zero_val_apply]
  · obtain ⟨b, hvb⟩ := not_isMax_iff.mp hvmax
    have hentry : (star (radBasis K hxy) (radBasis K hyz)).1 u v =
        (star (radBasis K hxy) (radBasis K hyz) * radBasis K hvb).1 u b := by
      rw [mul_radBasis_val_apply, ite_eq_left rfl]
    rw [hentry]
    by_cases hvz : v = z
    · subst hvz
      have hux : u ≠ x := fun hux ↦ huv_ne ⟨hux, rfl⟩
      obtain ⟨h1, -, -⟩ := hc (radBasis K hxy) (radBasis K hyz) (radBasis K hvb)
      simp only [LinearMap.mul_apply'] at h1
      have hfac : radBasis K hxy * radBasis K hyz = radBasis K (hxy.trans hyz) := by simp
      rw [← h1, hfac, apply_radBasis_eq_smul_of_one_lt hc (hxy.trans hyz) hvb (Or.inl hxz_len),
        jacobsonRadical_smul_val_apply, radBasis_val_apply, ite_eq_right (by tauto), mul_zero]
    · obtain ⟨-, h2, h3⟩ := hc (radBasis K hxy) (radBasis K hyz) (radBasis K hvb)
      simp only [LinearMap.mul_apply'] at h2 h3
      have hzero : radBasis K hyz * radBasis K hvb = 0 := by simp [Ne.symm hvz]
      rw [h2, h3, hzero, map_zero, jacobsonRadical_zero_val_apply]

/-- If $*$ and $\cdot$ are totally compatible on $J(I(X, K))$, then for all $x < y < z$, one has
$e_{xy} * e_{yz} \in (K \cdot e_{xz}) \sqcup \mathrm{Ann}(J(I(X, K)))$. -/
theorem apply_radBasis_mem_span_sup_annihilator
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {x y z : X} (hxy : x < y) (hyz : y < z) :
    star (radBasis K hxy) (radBasis K hyz) ∈
      (K ∙ radBasis K (hxy.trans hyz)) ⊔
        NonAssocAlgebra.annihilator K (jacobsonRadical K X) := by
  refine Submodule.mem_sup.mpr ⟨(star (radBasis K hxy) (radBasis K hyz)).1 x z •
      radBasis K (hxy.trans hyz), Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
    star (radBasis K hxy) (radBasis K hyz) -
      (star (radBasis K hxy) (radBasis K hyz)).1 x z • radBasis K (hxy.trans hyz),
    apply_radBasis_sub_smul_mem_annihilator hc hxy hyz, add_sub_cancel _ _⟩

private lemma tripleProdCoeff_eq_left
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {a x y z : X} (hax : a ≤ x) (hxy : x < y) (hyz : y < z) :
    (star (radBasis K hxy) (radBasis K hyz)).1 x z =
      (star (radBasis K (lt_of_le_of_lt hax hxy)) (radBasis K hyz)).1 a z := by
  rcases eq_or_lt_of_le hax with rfl | hax'
  · rfl
  · obtain ⟨h1, h2, -⟩ := hc (radBasis K hax') (radBasis K hxy) (radBasis K hyz)
    simp only [LinearMap.mul_apply'] at h1 h2
    have hfac : radBasis K hax' * radBasis K hxy = radBasis K (hax'.trans hxy) := by simp
    calc (star (radBasis K hxy) (radBasis K hyz)).1 x z
        = (radBasis K hax' * star (radBasis K hxy) (radBasis K hyz)).1 a z := by
            rw [radBasis_mul_val_apply, ite_eq_left rfl]
      _ = (star (radBasis K (hax'.trans hxy)) (radBasis K hyz)).1 a z := by rw [← h2, ← h1, hfac]

private lemma tripleProdCoeff_eq_right
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {x y z b : X} (hxy : x < y) (hyz : y < z) (hzb : z ≤ b) :
    (star (radBasis K hxy) (radBasis K hyz)).1 x z =
      (star (radBasis K hxy) (radBasis K (lt_of_lt_of_le hyz hzb))).1 x b := by
  rcases eq_or_lt_of_le hzb with rfl | hzb'
  · rfl
  · obtain ⟨-, h2, h3⟩ := hc (radBasis K hxy) (radBasis K hyz) (radBasis K hzb')
    simp only [LinearMap.mul_apply'] at h2 h3
    have hfac : radBasis K hyz * radBasis K hzb' = radBasis K (hyz.trans hzb') := by simp
    calc (star (radBasis K hxy) (radBasis K hyz)).1 x z
        = (star (radBasis K hxy) (radBasis K hyz) * radBasis K hzb').1 x b := by
            rw [mul_radBasis_val_apply, ite_eq_left rfl]
      _ = (star (radBasis K hxy) (radBasis K (hyz.trans hzb'))).1 x b := by rw [h2, h3, hfac]

private lemma tripleProdCoeff_eq_mid
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {a y v b : X} (hay : a < y) (hyv : y ≤ v) (hvb : v < b) :
    (star (radBasis K hay) (radBasis K (lt_of_le_of_lt hyv hvb))).1 a b =
      (star (radBasis K (lt_of_lt_of_le hay hyv)) (radBasis K hvb)).1 a b := by
  rcases eq_or_lt_of_le hyv with rfl | hyv'
  · rfl
  · obtain ⟨h1, h2, h3⟩ := hc (radBasis K hay) (radBasis K hyv') (radBasis K hvb)
    simp only [LinearMap.mul_apply'] at h1 h2 h3
    have hfac₁ : radBasis K hay * radBasis K hyv' = radBasis K (hay.trans hyv') := by simp
    have hfac₂ : radBasis K hyv' * radBasis K hvb = radBasis K (hyv'.trans hvb) := by simp
    rw [← hfac₂, ← h3, ← h2, ← h1, hfac₁]

private lemma tripleProdCoeff_eq_of_areChained
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {t₁ t₂ : StrictTriple X} (h : StrictTriple.AreChained t₁ t₂) :
    (star (radBasis K t₁.2.1) (radBasis K t₁.2.2)).1 t₁.1.1 t₁.1.2.2 =
      (star (radBasis K t₂.2.1) (radBasis K t₂.2.2)).1 t₂.1.1 t₂.1.2.2 := by
  have hC := (StrictTriple.areChained_iff_isChain t₁ t₂).mp h
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a : X, a ≤ t₁.1.1 ∧ a ≤ t₂.1.1 := by
    rcases hC.total (show t₁.1.1 ∈ _ by simp) (show t₂.1.1 ∈ _ by simp) with hle | hle
    · exact ⟨t₁.1.1, le_rfl, hle⟩
    · exact ⟨t₂.1.1, hle, le_rfl⟩
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b : X, t₁.1.2.2 ≤ b ∧ t₂.1.2.2 ≤ b := by
    rcases hC.total (show t₁.1.2.2 ∈ _ by simp) (show t₂.1.2.2 ∈ _ by simp) with hle | hle
    · exact ⟨t₂.1.2.2, hle, le_rfl⟩
    · exact ⟨t₁.1.2.2, le_rfl, hle⟩
  have hay₁ : a < t₁.1.2.1 := lt_of_le_of_lt ha₁ t₁.2.1
  have hyb₁ : t₁.1.2.1 < b := lt_of_lt_of_le t₁.2.2 hb₁
  have hay₂ : a < t₂.1.2.1 := lt_of_le_of_lt ha₂ t₂.2.1
  have hyb₂ : t₂.1.2.1 < b := lt_of_lt_of_le t₂.2.2 hb₂
  rw [tripleProdCoeff_eq_left hc ha₁ t₁.2.1 t₁.2.2,
    tripleProdCoeff_eq_right hc hay₁ t₁.2.2 hb₁,
    tripleProdCoeff_eq_left hc ha₂ t₂.2.1 t₂.2.2,
    tripleProdCoeff_eq_right hc hay₂ t₂.2.2 hb₂]
  rcases hC.total (show t₁.1.2.1 ∈ _ by simp) (show t₂.1.2.1 ∈ _ by simp) with hmid | hmid
  · exact tripleProdCoeff_eq_mid hc hay₁ hmid hyb₂
  · exact (tripleProdCoeff_eq_mid hc hay₂ hmid hyb₁).symm

/-- If $*$ and $\cdot$ are totally compatible on $J(I(X, K))$, then the triple-product coefficient
$(e_{xy} * e_{yz})(x, z)$ is constant on $\approx$-equivalence classes of $X^3_<$. -/
theorem tripleProdCoeff_eq_of_chainedSetoid
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hc : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X)) star)
    {t₁ t₂ : StrictTriple X} (h : (StrictTriple.chainedSetoid X).r t₁ t₂) :
    (star (radBasis K t₁.2.1) (radBasis K t₁.2.2)).1 t₁.1.1 t₁.1.2.2 =
      (star (radBasis K t₂.2.1) (radBasis K t₂.2.2)).1 t₂.1.1 t₂.1.2.2 := by
  rw [StrictTriple.chainedSetoid_def] at h
  induction h with
  | rel _ _ hab => exact tripleProdCoeff_eq_of_areChained hc hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end StructuralLemmas

/-! ### 2. Classification of totally compatible structures on finite posets -/

section ClassificationFinite
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X]
  [DecidableEq X]

private lemma bilin_eq_zero_of_radBasis
    (μ : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
    {x y : X} (hxy : x < y)
    (hL : ∀ {u v : X} (huv : u < v), μ (radBasis K hxy) (radBasis K huv) = 0)
    (hR : ∀ {u v : X} (huv : u < v), μ (radBasis K huv) (radBasis K hxy) = 0) :
    radBasis K hxy ∈ LinearMap.bilinAnnihilator μ := by
  classical
  cases nonempty_fintype X
  rw [LinearMap.mem_bilinAnnihilator_iff]
  intro g
  rw [eq_sum_radBasis g]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact ⟨Finset.sum_eq_zero fun p _ ↦ by rw [hL p.2, smul_zero],
    Finset.sum_eq_zero fun p _ ↦ by rw [hR p.2, smul_zero]⟩

/-- Every totally compatible structure $*$ on $(J(I(X, K)), \cdot)$ over a finite poset $X$
decomposes as $\bullet + \sum_{\mathcal{C} \in X^3_< / {\approx}} \alpha_{\mathcal{C}}
*_{\mathcal{C}}$ for an annihilator-valued structure $\bullet$ on $(J(I(X, K)), \cdot)$ and
coefficients $\alpha : X^3_< / {\approx} \to K$. -/
theorem exists_annihilatorValued_add_finsum_tripleClassMul
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hstar : NonAssocAlgebra.IsTotallyCompatibleStructure K star) :
    ∃ (bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
      (α : StrictTripleQuot X → K),
      NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
        (∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C) ∈
          Submodule.span K (Set.range (tripleClassMul K (X := X))) ∧
        star = bl + ∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C := by
  classical
  cases nonempty_fintype X
  let α : StrictTripleQuot X → K := Quotient.lift
    (fun t : StrictTriple X ↦ (star (radBasis K t.2.1) (radBasis K t.2.2)).1 t.1.1 t.1.2.2)
    (fun _ _ h ↦ tripleProdCoeff_eq_of_chainedSetoid hstar.2 h)
  let lin := ∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C
  let bl := star - lin
  have hlin_mem : lin ∈ Submodule.span K (Set.range (tripleClassMul K (X := X))) :=
    finsum_smul_tripleClassMul_mem_span α
  have hstar_eq : star = bl + lin := (sub_add_cancel star lin).symm
  have hbl_radBasis_mem : ∀ {x y u v : X} (hxy : x < y) (huv : u < v),
      bl (radBasis K hxy) (radBasis K huv) ∈
        NonAssocAlgebra.annihilator K (jacobsonRadical K X) := fun hxy huv ↦ by
    change star (radBasis K hxy) (radBasis K huv) - lin (radBasis K hxy) (radBasis K huv) ∈ _
    rw [finsum_tripleClassMul_radBasis α hxy huv]; split_ifs with hyu
    · subst hyu; exact apply_radBasis_sub_smul_mem_annihilator hstar.2 hxy huv
    · rw [sub_zero]; exact NonAssocAlgebra.mem_annihilator_of_isInterchangeable_of_mul_eq_zero
        hstar.2.isInterchangeable (by simp [hyu])
  have hbl_radBasis_zero : ∀ {x y u v : X} (hxy : x < y) (huv : u < v),
      1 < intervalLength x y ∨ 1 < intervalLength u v →
      bl (radBasis K hxy) (radBasis K huv) = 0 := fun hxy huv hlen ↦ by
    change star (radBasis K hxy) (radBasis K huv) - lin (radBasis K hxy) (radBasis K huv) = 0
    rw [finsum_tripleClassMul_radBasis α hxy huv]; split_ifs with hyu
    · subst hyu; exact sub_eq_zero.mpr (apply_radBasis_eq_smul_of_one_lt hstar.2 hxy huv hlen)
    · rw [sub_zero]; exact apply_radBasis_eq_zero_of_isSigmaMatching_swap
        (hstar.2.isSigmaMatching (Equiv.swap 0 1)) hxy huv hyu hlen
  have hbl_bilin : NonAssocAlgebra.IsAnnihilatorValuedBilin K bl := by
    rw [NonAssocAlgebra.isAnnihilatorValuedBilin_iff_submodules]
    refine ⟨(LinearMap.mulSpan_le_iff bl).mpr fun f g ↦ ?_, ?_⟩
    · rw [eq_sum_radBasis f]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
      rw [eq_sum_radBasis g]; simp only [map_sum, map_smul]
      exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hbl_radBasis_mem p.2 q.2)
    · rw [squareSubmodule_jacobsonRadical_eq_span, Submodule.span_le]
      rintro _ ⟨x, y, hxy, hlen, rfl⟩
      exact bilin_eq_zero_of_radBasis bl hxy (fun huv ↦ hbl_radBasis_zero hxy huv (Or.inl hlen))
        (fun huv ↦ hbl_radBasis_zero huv hxy (Or.inr hlen))
  have hbl_assoc : LinearMap.IsAssociative bl :=
    (isTotallyCompatibleStructure_add_iff_of_mem_span_tripleClassMul hbl_bilin hlin_mem).mp
      (hstar_eq ▸ hstar)
  exact ⟨bl, α, ⟨hbl_assoc, hbl_bilin⟩, hlin_mem, hstar_eq⟩

/-- Classification of totally compatible structures on $(J(I(X, K)), \cdot)$ over a finite poset
$X$ in submodule-span form: $*$ is a totally compatible structure if and only if $* = \bullet +
\mathrm{lin}$ for an annihilator-valued structure $\bullet$ and an element $\mathrm{lin}$ in the
$K$-linear span of $\{*_{\mathcal{C}} : \mathcal{C} \in X^3_< / {\approx}\}$. -/
theorem isTotallyCompatibleStructure_jacobsonRadical_iff
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X} :
    NonAssocAlgebra.IsTotallyCompatibleStructure K star ↔
      ∃ bl lin : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X,
        NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
          lin ∈ Submodule.span K (Set.range (tripleClassMul K (X := X))) ∧
          star = bl + lin :=
  ⟨fun hstar ↦ by
      obtain ⟨bl, α, hbl, hmem, hstar_eq⟩ :=
        exists_annihilatorValued_add_finsum_tripleClassMul hstar
      exact ⟨bl, ∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C, hbl, hmem, hstar_eq⟩,
    fun ⟨_, _, hbl, hlin, hstar_eq⟩ ↦
      hstar_eq ▸ isTotallyCompatibleStructure_add_of_mem_span_tripleClassMul hbl hlin⟩

/-- Classification of totally compatible structures on $(J(I(X, K)), \cdot)$ over a finite poset
$X$ in explicit `∑ᶠ` form: $*$ is a totally compatible structure if and only if
$* = \bullet + \sum_{\mathcal{C} \in X^3_< / {\approx}} \alpha_{\mathcal{C}} *_{\mathcal{C}}$ for
an annihilator-valued structure $\bullet$ and scalars $\alpha_{\mathcal{C}} \in K$. -/
theorem isTotallyCompatibleStructure_jacobsonRadical_iff_finsum
    {star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X} :
    NonAssocAlgebra.IsTotallyCompatibleStructure K star ↔
      ∃ (bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X)
        (α : StrictTripleQuot X → K),
        NonAssocAlgebra.IsAnnihilatorValuedStructure K bl ∧
          star = bl + ∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C :=
  ⟨fun hstar ↦ by
      obtain ⟨bl, α, hbl, -, hstar_eq⟩ :=
        exists_annihilatorValued_add_finsum_tripleClassMul hstar
      exact ⟨bl, α, hbl, hstar_eq⟩,
    fun ⟨_, α, hbl, hstar_eq⟩ ↦
      hstar_eq ▸ isTotallyCompatibleStructure_add_finsum_tripleClassMul hbl α⟩

end ClassificationFinite

/-! ### 3. Poset-length characterization of annihilator-valued totally compatible structures -/

section AnnihilatorValuedSubmodule
variable {K X : Type*} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

private def annihilatorValuedBilinSubmodule :
    Submodule K (jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X) where
  carrier := {μ | NonAssocAlgebra.IsAnnihilatorValuedBilin K μ}
  zero_mem' := NonAssocAlgebra.isAnnihilatorValuedBilin_zero K (jacobsonRadical K X)
  add_mem' {μ₁ μ₂} h₁ h₂ a b c := by
    obtain ⟨h11, h12, h13, h14⟩ := h₁ a b c; obtain ⟨h21, h22, h23, h24⟩ := h₂ a b c
    simp only [LinearMap.add_apply, map_add, h11, h12, h13, h14, h21, h22, h23, h24, add_zero,
      and_self]
  smul_mem' r {μ} h a b c := by
    obtain ⟨h1, h2, h3, h4⟩ := h a b c
    simp only [LinearMap.smul_apply, map_smul, h1, h2, h3, h4, smul_zero, and_self]
end AnnihilatorValuedSubmodule

section PosetLengthCharacterization
variable {K X : Type*} [Field K] [PartialOrder X] [Fintype X] [LocallyFiniteOrder X] [DecidableEq X]

private lemma isAnnihilatorValuedBilin_tripleClassMul_of_posetLength_le_two
    (hlen : posetLength X ≤ 2) (C : StrictTripleQuot X) :
    NonAssocAlgebra.IsAnnihilatorValuedBilin K (tripleClassMul K C) := by
  have htriple := posetLength_le_two_iff.mp hlen
  have hann : ∀ f g : jacobsonRadical K X,
      tripleClassMul K C f g ∈ NonAssocAlgebra.annihilator K (jacobsonRadical K X) := fun f g ↦ by
    rw [mem_annihilator_jacobsonRadical_iff]; intro a b _ hne
    rw [tripleClassMul_val_apply] at hne
    obtain ⟨y, -, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact htriple a y.1 b (Finset.mem_Ioo.mp y.2).1 (Finset.mem_Ioo.mp y.2).2
  have hcomp := (isTotallyCompatibleStructure_tripleClassMul (K := K) C).2
  intro f g h; obtain ⟨hc1, hc2, hc3⟩ := hcomp f g h
  have hzero : LinearMap.mul K (jacobsonRadical K X) (tripleClassMul K C f g) h = 0 :=
    (NonAssocAlgebra.mem_annihilator_iff.mp (hann f g) h).1
  exact ⟨hc1.trans hzero, hzero, hc2.symm.trans hzero, hc3.symm.trans (hc2.symm.trans hzero)⟩

/-- Over a finite poset $X$ and field $K$, every totally compatible structure on
$(J(I(X, K)), \cdot)$ is annihilator-valued if and only if $l(X) \le 2$. -/
theorem forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff :
    (∀ star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X,
      NonAssocAlgebra.IsTotallyCompatibleStructure K star →
        NonAssocAlgebra.IsAnnihilatorValuedStructure K star) ↔ posetLength X ≤ 2 := by
  refine ⟨fun hall ↦ posetLength_le_two_iff.mpr fun x y z hxy hyz ↦ ?_,
    fun hlen star hstar ↦ ?_⟩
  · have hmul := hall (LinearMap.mul K (jacobsonRadical K X))
      (NonAssocAlgebra.isTotallyCompatibleStructure_mul K (jacobsonRadical K X))
    have hmem : radBasis K hxy * radBasis K hyz ∈
        NonAssocAlgebra.annihilator K (jacobsonRadical K X) :=
      (NonAssocAlgebra.isAnnihilatorValuedBilin_iff_submodules.mp hmul.2).1
        (LinearMap.mul_mem_mulSpan (LinearMap.mul K _) (radBasis K hxy) (radBasis K hyz))
    have hfac : radBasis K hxy * radBasis K hyz = radBasis K (hxy.trans hyz) := by simp
    rwa [hfac, radBasis_mem_annihilator_iff] at hmem
  · obtain ⟨bl, lin, hbl, hlin, rfl⟩ := isTotallyCompatibleStructure_jacobsonRadical_iff.mp hstar
    have hlin_ann : NonAssocAlgebra.IsAnnihilatorValuedBilin K lin :=
      (Submodule.span_le (p := annihilatorValuedBilinSubmodule (K := K) (X := X))).mpr
        (by rintro _ ⟨C, rfl⟩
            exact isAnnihilatorValuedBilin_tripleClassMul_of_posetLength_le_two hlen C) hlin
    exact ⟨hstar.1, (annihilatorValuedBilinSubmodule (K := K) (X := X)).add_mem hbl.2 hlin_ann⟩
end PosetLengthCharacterization

section KrullDimCharacterization
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Krull-dimension formulation: over a finite poset $X$ and field $K$, every totally compatible
structure on $(J(I(X, K)), \cdot)$ is annihilator-valued if and only if
$\dim_{\mathrm{Krull}}(X) \le 2$. -/
theorem forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff_krullDim :
    (∀ star : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X,
      NonAssocAlgebra.IsTotallyCompatibleStructure K star →
        NonAssocAlgebra.IsAnnihilatorValuedStructure K star) ↔ Order.krullDim X ≤ 2 := by
  cases nonempty_fintype X
  exact forall_isTotallyCompatibleStructure_isAnnihilatorValued_iff.trans
    (posetLength_le_iff_krullDim_le 2)
end KrullDimCharacterization

end Papers.arxiv_2512_24881
