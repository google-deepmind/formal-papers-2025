module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Graded.JordanDegreeType
public import Mathlib.Algebra.Lie.OfAssociative
public import Papers.arxiv_2510_21477.OspOneTwo
public import TauCeti.Algebra.Lie.Sl2.Spectrum
public import TauCeti.Algebra.Lie.Sl2.WeightString

/-!
# Odd Jordan Blocks of Odd Elements in $\mathfrak{osp}(1|2)$-Subalgebras

Representation-theoretic necessity direction for Theorem 1 of Junseo Ko (`arXiv:2510.21477v2`):
every odd element contained in a Lie subsuperalgebra $\mathfrak{s} \subseteq \mathfrak{gl}(m|n)$
isomorphic to $\mathfrak{osp}(1|2)$ acts nilpotently and has only odd-sized Jordan blocks.

## Main declarations

- `Papers.arxiv_2510_21477.ospOneTwo_exists_standard_generators_of_odd`: $\mathrm{SL}_2$-action
  transitivity on nonzero odd elements of `ospOneTwoSubalgebra K`, completing any nonzero odd
  element to a standard 5-generator presentation of $\mathfrak{osp}(1|2)$.
- `Papers.arxiv_2510_21477.ospOneTwo_module_exists_odd_jordanChainBasis`,
  `Papers.arxiv_2510_21477.ospOneTwo_module_isNilpotent`,
  `Papers.arxiv_2510_21477.ospOneTwo_module_odd_jordanDegreeType`: in any finite-dimensional
  $\mathfrak{osp}(1|2)$-representation over a field of characteristic zero, the odd raising
  generator $e$ is nilpotent and admits a Jordan chain basis with all odd chain lengths, so all
  parts of its graded `jordanDegreeType` are odd.
- `Papers.arxiv_2510_21477.mem_ospOneTwo_subalgebra_isNilpotent`,
  `Papers.arxiv_2510_21477.mem_ospOneTwo_subalgebra_odd_jordanDegreeType`: corollary for any
  odd element in any $\mathfrak{osp}(1|2)$-subalgebra of $\mathfrak{gl}(m|n)$.

## Source correspondence

- `main.tex` (Section 4, necessity direction of Theorem 1).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra

/-! ### Step 1: `SL_2(K)` transitivity on nonzero odd elements of `osp(1|2)` -/

private abbrev ospEndGrad (K : Type*) [CommRing K] :
    ZMod 2 → Submodule K (_root_.Module.End K (OspOneTwoVec K)) :=
  TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
    (ospOneTwoVecGrading K) (ospOneTwoVecGrading K)

section OddTransitivity

variable {K : Type*} [CommRing K] [Invertible (2 : K)]

private lemma ospOneTwo_odd_eq_linear_comb {u : _root_.Module.End K (OspOneTwoVec K)}
    (hu_mem : u ∈ ospOneTwoSubalgebra K) (hu_odd : u ∈ ospEndGrad K 1) :
    ∃ a b : K, u = a • ospOneTwoOddE K + b • ospOneTwoOddF K := by
  have hm := ospOneTwo_generators_mem K
  have hspan : u ∈ Submodule.span K {ospOneTwoH K, ospOneTwoE K, ospOneTwoF K,
      ospOneTwoOddE K, ospOneTwoOddF K} := by
    rw [ospOneTwoGenerators_span_eq_ospOneTwo K]; exact hu_mem
  rw [Submodule.mem_span_insert] at hspan
  obtain ⟨c₀, x₁, hx₁, rfl⟩ := hspan
  rw [Submodule.mem_span_insert] at hx₁
  obtain ⟨c₁, x₂, hx₂, rfl⟩ := hx₁
  rw [Submodule.mem_span_insert] at hx₂
  obtain ⟨c₂, x₃, hx₃, rfl⟩ := hx₂
  rw [Submodule.mem_span_insert] at hx₃
  obtain ⟨a, x₄, hx₄, rfl⟩ := hx₃
  rw [Submodule.mem_span_singleton] at hx₄
  obtain ⟨b, rfl⟩ := hx₄
  have heven : c₀ • ospOneTwoH K + c₁ • ospOneTwoE K + c₂ • ospOneTwoF K ∈ ospEndGrad K 0 :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hm.1)
      (Submodule.smul_mem _ _ hm.2.1)) (Submodule.smul_mem _ _ hm.2.2.1)
  have hodd : a • ospOneTwoOddE K + b • ospOneTwoOddF K ∈ ospEndGrad K 1 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hm.2.2.2.1)
      (Submodule.smul_mem _ _ hm.2.2.2.2.1)
  have hsub : c₀ • ospOneTwoH K + c₁ • ospOneTwoE K + c₂ • ospOneTwoF K ∈ ospEndGrad K 1 := by
    have hdiff := Submodule.sub_mem (ospEndGrad K 1) hu_odd hodd
    convert hdiff using 1; abel
  have hzero : c₀ • ospOneTwoH K + c₁ • ospOneTwoE K + c₂ • ospOneTwoF K = 0 :=
    Superalgebra.eq_zero_of_mem_of_mem_add_one (ℳ := ospEndGrad K) (i := 0) heven
      (by simpa using hsub)
  refine ⟨a, b, ?_⟩
  calc c₀ • ospOneTwoH K + (c₁ • ospOneTwoE K + (c₂ • ospOneTwoF K +
        (a • ospOneTwoOddE K + b • ospOneTwoOddF K)))
      = (c₀ • ospOneTwoH K + c₁ • ospOneTwoE K + c₂ • ospOneTwoF K) +
          (a • ospOneTwoOddE K + b • ospOneTwoOddF K) := by abel
    _ = a • ospOneTwoOddE K + b • ospOneTwoOddF K := by rw [hzero, zero_add]

private lemma sl2_complete_odd_generators {L : Type*}
    [AddCommGroup L] [_root_.Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) (T S₀ S₁ : Submodule K L)
    {H₀ E₀ F₀ e₀ f₀ u : L} {a b c d : K}
    (hu_eq : u = a • e₀ + b • f₀) (hu_ne : u ≠ 0) (hu_1 : u ∈ S₁) (hdet : a * d - b * c = 1)
    (hH₀_0 : H₀ ∈ S₀) (hE₀_0 : E₀ ∈ S₀) (hF₀_0 : F₀ ∈ S₀)
    (he₀_1 : e₀ ∈ S₁) (hf₀_1 : f₀ ∈ S₁)
    (hH₀_T : H₀ ∈ T) (hE₀_T : E₀ ∈ T) (hF₀_T : F₀ ∈ T) (he₀_T : e₀ ∈ T) (hf₀_T : f₀ ∈ T)
    (rHe : br H₀ e₀ = e₀) (rHf : br H₀ f₀ = -f₀)
    (rEf : br E₀ f₀ = e₀) (rEe : br E₀ e₀ = 0)
    (rFe : br F₀ e₀ = f₀) (rFf : br F₀ f₀ = 0)
    (ree : br e₀ e₀ = (2 : K) • E₀) (rff : br f₀ f₀ = -((2 : K) • F₀))
    (ref : br e₀ f₀ = -H₀)
    (hsw11 : ∀ {X Y : L}, X ∈ S₁ → Y ∈ S₁ → br Y X = br X Y)
    (hder01 : ∀ {X Y Z : L}, X ∈ S₀ → Y ∈ S₁ → br X (br Y Z) = br (br X Y) Z + br Y (br X Z)) :
    ∃ H E F v : L,
      H ∈ T ∧ E ∈ T ∧ F ∈ T ∧ v ∈ T ∧
      H ∈ S₀ ∧ E ∈ S₀ ∧ F ∈ S₀ ∧ v ∈ S₁ ∧ E ≠ 0 ∧
      br H E = (2 : K) • E ∧ br H F = -((2 : K) • F) ∧ br E F = H ∧
      br H u = u ∧ br H v = -v ∧ br E v = u ∧ br E u = 0 ∧
      br F u = v ∧ br F v = 0 ∧
      br u u = (2 : K) • E ∧ br v v = -((2 : K) • F) ∧ br u v = -H := by
  have rfe : br f₀ e₀ = -H₀ := by rw [hsw11 he₀_1 hf₀_1, ref]
  let v := c • e₀ + d • f₀
  let E := (a ^ 2) • E₀ - (b ^ 2) • F₀ - (a * b) • H₀
  let F := -(c ^ 2) • E₀ + (d ^ 2) • F₀ + (c * d) • H₀
  let H := (a * d + b * c) • H₀ - (2 * a * c) • E₀ + (2 * b * d) • F₀
  have hH_T : H ∈ T :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hH₀_T)
      (Submodule.smul_mem _ _ hE₀_T)) (Submodule.smul_mem _ _ hF₀_T)
  have hE_T : E ∈ T :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hE₀_T)
      (Submodule.smul_mem _ _ hF₀_T)) (Submodule.smul_mem _ _ hH₀_T)
  have hF_T : F ∈ T :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hE₀_T)
      (Submodule.smul_mem _ _ hF₀_T)) (Submodule.smul_mem _ _ hH₀_T)
  have hv_T : v ∈ T :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ he₀_T) (Submodule.smul_mem _ _ hf₀_T)
  have hH_0 : H ∈ S₀ :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hH₀_0)
      (Submodule.smul_mem _ _ hE₀_0)) (Submodule.smul_mem _ _ hF₀_0)
  have hE_0 : E ∈ S₀ :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hE₀_0)
      (Submodule.smul_mem _ _ hF₀_0)) (Submodule.smul_mem _ _ hH₀_0)
  have hF_0 : F ∈ S₀ :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hE₀_0)
      (Submodule.smul_mem _ _ hF₀_0)) (Submodule.smul_mem _ _ hH₀_0)
  have hv_1 : v ∈ S₁ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ he₀_1) (Submodule.smul_mem _ _ hf₀_1)
  have hbr_odd : ∀ (p q r s : K),
      br (p • e₀ + q • f₀) (r • e₀ + s • f₀) =
        (2 * p * r) • E₀ - (2 * q * s) • F₀ - (p * s + q * r) • H₀ := fun p q r s ↦ by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ree, rff, ref, rfe]
    module
  have hbr_uu : br u u = (2 : K) • E := by
    rw [hu_eq, hbr_odd]; dsimp only [E]; module
  have hbr_vv : br v v = -((2 : K) • F) := by
    dsimp only [v, F]; rw [hbr_odd]; module
  have hbr_uv : br u v = -H := by
    rw [hu_eq]; dsimp only [v, H]; rw [hbr_odd]; module
  have hbr_ev_odd : ∀ (α β γ p q : K),
      br (α • H₀ + β • E₀ + γ • F₀) (p • e₀ + q • f₀) =
        (α * p + β * q) • e₀ + (γ * p - α * q) • f₀ := fun α β γ p q ↦ by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      rHe, rHf, rEf, rEe, rFe, rFf]
    module
  have hbr_Hu : br H u = u := by
    rw [hu_eq]
    have hH' : H = (a * d + b * c) • H₀ + (-(2 * a * c)) • E₀ + (2 * b * d) • F₀ := by
      dsimp only [H]; module
    rw [hH', hbr_ev_odd]
    have h1 : (a * d + b * c) * a + -(2 * a * c) * b = a := by linear_combination a * hdet
    have h2 : 2 * b * d * a - (a * d + b * c) * b = b := by linear_combination b * hdet
    rw [h1, h2]
  have hbr_Hv : br H v = -v := by
    have hH' : H = (a * d + b * c) • H₀ + (-(2 * a * c)) • E₀ + (2 * b * d) • F₀ := by
      dsimp only [H]; module
    rw [hH']; dsimp only [v]; rw [hbr_ev_odd]
    have h1 : (a * d + b * c) * c + -(2 * a * c) * d = -c := by linear_combination -c * hdet
    have h2 : 2 * b * d * c - (a * d + b * c) * d = -d := by linear_combination -d * hdet
    rw [h1, h2]; module
  have hbr_Ev : br E v = u := by
    have hE' : E = (-(a * b)) • H₀ + (a ^ 2) • E₀ + (-(b ^ 2)) • F₀ := by dsimp only [E]; module
    rw [hE', hu_eq]; dsimp only [v]; rw [hbr_ev_odd]
    have h1 : -(a * b) * c + a ^ 2 * d = a := by linear_combination a * hdet
    have h2 : -(b ^ 2) * c - -(a * b) * d = b := by linear_combination b * hdet
    rw [h1, h2]
  have hbr_Eu : br E u = 0 := by
    have hE' : E = (-(a * b)) • H₀ + (a ^ 2) • E₀ + (-(b ^ 2)) • F₀ := by dsimp only [E]; module
    rw [hE', hu_eq, hbr_ev_odd]
    have h1 : -(a * b) * a + a ^ 2 * b = 0 := by ring
    have h2 : -(b ^ 2) * a - -(a * b) * b = 0 := by ring
    rw [h1, h2, zero_smul, zero_smul, add_zero]
  have hbr_Fu : br F u = v := by
    have hF' : F = (c * d) • H₀ + (-(c ^ 2)) • E₀ + (d ^ 2) • F₀ := by dsimp only [F]; module
    rw [hF', hu_eq]; dsimp only [v]; rw [hbr_ev_odd]
    have h1 : c * d * a + -(c ^ 2) * b = c := by linear_combination c * hdet
    have h2 : d ^ 2 * a - c * d * b = d := by linear_combination d * hdet
    rw [h1, h2]
  have hbr_Fv : br F v = 0 := by
    have hF' : F = (c * d) • H₀ + (-(c ^ 2)) • E₀ + (d ^ 2) • F₀ := by dsimp only [F]; module
    rw [hF']; dsimp only [v]; rw [hbr_ev_odd]
    have h1 : c * d * c + -(c ^ 2) * d = 0 := by ring
    have h2 : d ^ 2 * c - c * d * d = 0 := by ring
    rw [h1, h2, zero_smul, zero_smul, add_zero]
  have hE_ne : E ≠ 0 := by
    intro h0; apply hu_ne; rw [← hbr_Ev, h0, map_zero, LinearMap.zero_apply]
  have cancel2 : ∀ {x y : L}, (2 : K) • x = (2 : K) • y → x = y := fun {x y} h ↦ by
    simpa only [invOf_smul_smul] using congrArg (fun z : L ↦ (⅟(2 : K) : K) • z) h
  have hbr_HE : br H E = (2 : K) • E := cancel2 <| by
    rw [← map_smul, ← hbr_uu, hder01 hH_0 hu_1, hbr_Hu, hbr_uu, ← two_smul K]
  have hbr_HF : br H F = -((2 : K) • F) := cancel2 <| by
    have hneg : -((2 : K) • br H F) = (2 : K) • ((2 : K) • F) := by
      calc -((2 : K) • br H F) = br H (-((2 : K) • F)) := by rw [map_neg, map_smul]
        _ = br H (br v v) := by rw [hbr_vv]
        _ = br (br H v) v + br v (br H v) := hder01 hH_0 hv_1
        _ = (2 : K) • ((2 : K) • F) := by
              rw [hbr_Hv, map_neg, LinearMap.neg_apply, map_neg, hbr_vv, neg_neg, ← two_smul K]
    calc (2 : K) • br H F = -(-((2 : K) • br H F)) := (neg_neg _).symm
      _ = -((2 : K) • ((2 : K) • F)) := by rw [hneg]
      _ = (2 : K) • (-((2 : K) • F)) := (smul_neg _ _).symm
  have hbr_EF : br E F = H := cancel2 <| by
    have hbr_vu : br v u = -H := by rw [hsw11 hu_1 hv_1, hbr_uv]
    have hneg : -((2 : K) • br E F) = -((2 : K) • H) := by
      calc -((2 : K) • br E F) = br E (-((2 : K) • F)) := by rw [map_neg, map_smul]
        _ = br E (br v v) := by rw [hbr_vv]
        _ = br (br E v) v + br v (br E v) := hder01 hE_0 hv_1
        _ = -((2 : K) • H) := by rw [hbr_Ev, hbr_uv, hbr_vu, ← neg_add, ← two_smul K]
    exact neg_inj.mp hneg
  exact ⟨H, E, F, v, hH_T, hE_T, hF_T, hv_T, hH_0, hE_0, hF_0, hv_1, hE_ne,
    hbr_HE, hbr_HF, hbr_EF, hbr_Hu, hbr_Hv, hbr_Ev, hbr_Eu, hbr_Fu, hbr_Fv,
    hbr_uu, hbr_vv, hbr_uv⟩

/-- Every nonzero odd element `u` of `ospOneTwoSubalgebra K` over a commutative ring `K` with
`Invertible (2 : K)` and multiplicative inverses for nonzero scalars can be completed to a standard
5-generator presentation `{H, E, F, u, v}` of $\mathfrak{osp}(1|2)_K$. -/
theorem ospOneTwo_exists_standard_generators_of_odd
    (hinv : ∀ x : K, x ≠ 0 → ∃ y : K, x * y = 1)
    {u : _root_.Module.End K (OspOneTwoVec K)}
    (hu_mem : u ∈ ospOneTwoSubalgebra K)
    (hu_odd : u ∈ TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K) 1)
    (hu_ne : u ≠ 0) :
    let ℒ := TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K)
    let br := LieSuperalgebra.bracket ℒ
    ∃ H E F v : _root_.Module.End K (OspOneTwoVec K),
      H ∈ ospOneTwoSubalgebra K ∧ E ∈ ospOneTwoSubalgebra K ∧
      F ∈ ospOneTwoSubalgebra K ∧ v ∈ ospOneTwoSubalgebra K ∧
      H ∈ ℒ 0 ∧ E ∈ ℒ 0 ∧ F ∈ ℒ 0 ∧ v ∈ ℒ 1 ∧ E ≠ 0 ∧
      br H E = (2 : K) • E ∧ br H F = -((2 : K) • F) ∧ br E F = H ∧
      br H u = u ∧ br H v = -v ∧ br E v = u ∧ br E u = 0 ∧
      br F u = v ∧ br F v = 0 ∧
      br u u = (2 : K) • E ∧ br v v = -((2 : K) • F) ∧ br u v = -H := by
  obtain ⟨a, b, hu_eq⟩ := ospOneTwo_odd_eq_linear_comb hu_mem hu_odd
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h
    exact hu_ne (by simp [hu_eq, h.1, h.2])
  obtain ⟨c, d, hdet⟩ : ∃ c d : K, a * d - b * c = 1 := by
    rcases hab with ha | hb
    · obtain ⟨y, hy⟩ := hinv a ha
      exact ⟨0, y, by linear_combination hy⟩
    · obtain ⟨y, hy⟩ := hinv b hb
      exact ⟨-y, 0, by linear_combination hy⟩
  have hm := ospOneTwo_generators_mem K
  rcases ospOneTwo_relations K with
    ⟨_, _, _, rHe, rHf, rEf, rEe, rFe, rFf, ree, rff, ref⟩
  exact sl2_complete_odd_generators (LieSuperalgebra.bracket (ospEndGrad K))
    (ospOneTwoSubalgebra K).toSubmodule (ospEndGrad K 0) (ospEndGrad K 1)
    hu_eq hu_ne hu_odd hdet hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
    hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.2
    rHe rHf rEf rEe rFe rFf ree rff ref
    (fun {X Y} hX hY ↦ by
      have hsw := LieSuperalgebra.bracket_swap (ℒ := ospEndGrad K) hX hY
      have hks : koszulSign (1 : ZMod 2) 1 = -1 := by decide
      simpa only [hks, Units.neg_smul, one_smul, neg_inj] using hsw)
    (fun {X Y Z} hX hY ↦ by
      have h := LieSuperalgebra.bracket_bracket_left (ℒ := ospEndGrad K) Z hX hY
      have hks : koszulSign (0 : ZMod 2) 1 = 1 := by decide
      simp only [hks, one_smul] at h
      exact eq_add_of_sub_eq h.symm)

end OddTransitivity

/-! ### Step 2: Finite-dimensional `osp(1|2)`-modules have only odd `e`-Jordan blocks -/

section OspOneTwoModule

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

private lemma e_eq_zero_of_E_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    {E e f : _root_.Module.End K V} (hEf : E * f - f * E = e) (hE : E = 0) : e = 0 := by
  rw [hE, zero_mul, mul_zero, sub_self] at hEf; exact hEf.symm

private lemma linearMap_eq_of_eigenspace {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {H : _root_.Module.End K V}
    (hTop : ⨆ z : ℤ, H.eigenspace (z : K) = ⊤) {φ ψ : V →ₗ[K] W}
    (h : ∀ (z : ℤ) (x : V), x ∈ H.eigenspace (z : K) → φ x = ψ x) (x : V) :
    φ x = ψ x := by
  have hker : ⊤ ≤ LinearMap.ker (φ - ψ) := by
    rw [← hTop]
    exact iSup_le fun z y hy ↦ by simp [h z y hy]
  simpa [sub_eq_zero] using hker (Submodule.mem_top : x ∈ (⊤ : Submodule K V))

private lemma pow_e_mul_H {V : Type*} [AddCommGroup V] [Module K V]
    {H e : _root_.Module.End K V} (hHe : H * e - e * H = e) (j : ℕ) :
    e ^ j * H = (H - (j : K) • 1) * e ^ j := by
  have h1 : e * H = H * e - e := by
    calc e * H
        = H * e - (H * e - e * H) := (sub_sub_cancel _ _).symm
      _ = H * e - e := by rw [hHe]
  induction j with
  | zero => simp
  | succ j ih =>
    calc e ^ (j + 1) * H
        = e ^ j * (e * H) := by rw [pow_succ, mul_assoc]
      _ = e ^ j * (H * e - e) := by rw [h1]
      _ = (e ^ j * H) * e - e ^ (j + 1) := by
            rw [mul_sub, mul_assoc, ← pow_succ]
      _ = ((H - (j : K) • 1) * e ^ j) * e - e ^ (j + 1) := by rw [ih]
      _ = (H - ((j + 1 : ℕ) : K) • 1) * e ^ (j + 1) := by
            rw [mul_assoc, ← pow_succ, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
              one_mul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            abel

private lemma pow_e_mul_f_comm {V : Type*} [AddCommGroup V] [Module K V]
    {H e f : _root_.Module.End K V}
    (hef : e * f + f * e = -H) (hHe : H * e - e * H = e) (r : ℕ) :
    (e ^ (2 * r + 1) * f =
      -(f * e ^ (2 * r + 1)) - H * e ^ (2 * r) + (r : K) • e ^ (2 * r)) ∧
    (e ^ (2 * (r + 1)) * f =
      f * e ^ (2 * (r + 1)) + ((r + 1 : ℕ) : K) • e ^ (2 * r + 1)) := by
  have hef' : e * f = -(f * e) - H := by
    calc e * f
        = (e * f + f * e) - f * e := (add_sub_cancel_right _ _).symm
      _ = -H - f * e := by rw [hef]
      _ = -(f * e) - H := by abel
  have heH : e * H = H * e - e := by
    calc e * H
        = H * e - (H * e - e * H) := (sub_sub_cancel _ _).symm
      _ = H * e - e := by rw [hHe]
  induction r with
  | zero =>
    refine ⟨by simp [hef'], ?_⟩
    simp only [Nat.zero_add, mul_one, mul_zero, Nat.cast_one]
    calc e ^ 2 * f
        = e * (e * f) := by rw [sq, mul_assoc]
      _ = e * (-(f * e) - H) := by rw [hef']
      _ = -(e * f) * e - e * H := by simp [mul_sub, mul_assoc]
      _ = -(-(f * e) - H) * e - (H * e - e) := by rw [hef', heH]
      _ = f * e ^ 2 + (1 : K) • e ^ 1 := by
            simp only [neg_sub, sub_mul, neg_mul, sq, mul_assoc, pow_one, one_smul]
            abel
  | succ r ih =>
    have hodd : e ^ (2 * (r + 1) + 1) * f =
        -(f * e ^ (2 * (r + 1) + 1)) - H * e ^ (2 * (r + 1)) +
          ((r + 1 : ℕ) : K) • e ^ (2 * (r + 1)) := by
      calc e ^ (2 * (r + 1) + 1) * f
          = e * (e ^ (2 * (r + 1)) * f) := by rw [pow_succ', mul_assoc]
        _ = e * (f * e ^ (2 * (r + 1)) +
              ((r + 1 : ℕ) : K) • e ^ (2 * r + 1)) := by rw [ih.2]
        _ = (e * f) * e ^ (2 * (r + 1)) +
              ((r + 1 : ℕ) : K) • (e * e ^ (2 * r + 1)) := by
              rw [mul_add, mul_assoc, mul_smul_comm]
        _ = (-(f * e) - H) * e ^ (2 * (r + 1)) +
              ((r + 1 : ℕ) : K) • e ^ (2 * (r + 1)) := by
              rw [hef', ← pow_succ', show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
        _ = -(f * e ^ (2 * (r + 1) + 1)) - H * e ^ (2 * (r + 1)) +
              ((r + 1 : ℕ) : K) • e ^ (2 * (r + 1)) := by
              rw [sub_mul, neg_mul, mul_assoc, ← pow_succ']
    refine ⟨hodd, ?_⟩
    calc e ^ (2 * (r + 2)) * f
        = e * (e ^ (2 * (r + 1) + 1) * f) := by
            rw [show 2 * (r + 2) = (2 * (r + 1) + 1) + 1 by omega, pow_succ', mul_assoc]
      _ = e * (-(f * e ^ (2 * (r + 1) + 1)) - H * e ^ (2 * (r + 1)) +
            ((r + 1 : ℕ) : K) • e ^ (2 * (r + 1))) := by rw [hodd]
      _ = -(e * f) * e ^ (2 * (r + 1) + 1) -
            (e * H) * e ^ (2 * (r + 1)) +
            ((r + 1 : ℕ) : K) • (e * e ^ (2 * (r + 1))) := by
            simp only [mul_add, mul_sub, mul_neg, neg_mul, mul_assoc, mul_smul_comm]
      _ = -(-(f * e) - H) * e ^ (2 * (r + 1) + 1) -
            (H * e - e) * e ^ (2 * (r + 1)) +
            ((r + 1 : ℕ) : K) • e ^ (2 * (r + 1) + 1) := by
            rw [hef', heH, ← pow_succ']
      _ = f * e ^ (2 * (r + 2)) +
            ((r + 2 : ℕ) : K) • e ^ (2 * (r + 1) + 1) := by
            have hstep : e * e ^ (2 * (r + 1) + 1) = e ^ (2 * (r + 2)) := by
              rw [← pow_succ', show 2 * (r + 1) + 1 + 1 = 2 * (r + 2) by omega]
            have hstep2 : e * e ^ (2 * (r + 1)) = e ^ (2 * (r + 1) + 1) := by
              rw [← pow_succ']
            have hr2 : ((r + 2 : ℕ) : K) • e ^ (2 * (r + 1) + 1) =
                ((r + 1 : ℕ) : K) • e ^ (2 * (r + 1) + 1) + e ^ (2 * (r + 1) + 1) := by
              rw [show (r + 2 : ℕ) = (r + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one,
                add_smul, one_smul]
            simp only [neg_sub, sub_mul, neg_mul, mul_assoc, hstep, hstep2]
            rw [hr2]
            abel

private lemma H_apply_pow_f {V : Type*} [AddCommGroup V] [Module K V]
    {H f : _root_.Module.End K V} (hHf : H * f - f * H = -f)
    {v : V} {μ : K} (hv : H v = μ • v) (j : ℕ) :
    H ((f ^ j) v) = (μ - (j : K)) • (f ^ j) v := by
  have hHf' : H * f = f * H - f := by
    calc H * f
        = (H * f - f * H) + f * H := (sub_add_cancel _ _).symm
      _ = -f + f * H := by rw [hHf]
      _ = f * H - f := by abel
  induction j with
  | zero => simp [hv]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hstep : H (f ((f ^ j) v)) = (H * f) ((f ^ j) v) := rfl
    rw [hstep, hHf', LinearMap.sub_apply, mul_apply_eq_comp, ih, map_smul, Nat.cast_add,
      Nat.cast_one]
    module

variable (K) in
private def ospChainCoeff (k : ℕ) : ℕ → K
  | 0 => 0
  | n + 1 => if n % 2 = 0 then -((k : K) - ((n / 2 : ℕ) : K)) else (((n / 2 + 1 : ℕ) : K))

private lemma e_apply_pow_f {V : Type*} [AddCommGroup V] [Module K V]
    {H e f : _root_.Module.End K V}
    (hef : e * f + f * e = -H) (hHf : H * f - f * H = -f)
    {v : V} {k : ℕ} (hvH : H v = (k : K) • v) (hve : e v = 0) (m : ℕ) :
    e ((f ^ (m + 1)) v) = ospChainCoeff K k (m + 1) • (f ^ m) v := by
  have hef' : e * f = -(f * e) - H := by
    calc e * f
        = (e * f + f * e) - f * e := (add_sub_cancel_right _ _).symm
      _ = -H - f * e := by rw [hef]
      _ = -(f * e) - H := by abel
  induction m with
  | zero =>
    have hstep : e ((f ^ 1) v) = (e * f) v := by simp
    rw [hstep, hef', LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, hve,
      map_zero, neg_zero, zero_sub, hvH]
    simp [ospChainCoeff]
  | succ m ih =>
    have hstep : e ((f ^ (m + 2)) v) = (e * f) ((f ^ (m + 1)) v) := by
      rw [pow_succ', mul_apply_eq_comp]; rfl
    rw [hstep, hef', LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, ih,
      map_smul, H_apply_pow_f hHf hvH (m + 1)]
    have hpow : f ((f ^ m) v) = (f ^ (m + 1)) v := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    simp only [ospChainCoeff]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      have h2m : (m : K) = 2 * ((m / 2 : ℕ) : K) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) (by omega : m = 2 * (m / 2))
      simp only [hm, hm1, ↓reduceIte, hdiv]
      rw [← neg_smul, ← sub_smul]
      congr 1; push_cast; linear_combination h2m
    · have hm1 : (m + 1) % 2 = 0 := by omega
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      have h2m : (m : K) = 2 * ((m / 2 : ℕ) : K) + 1 := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
          congrArg (Nat.cast (R := K)) (by omega : m = 2 * (m / 2) + 1)
      simp only [hm, hm1, ↓reduceIte, hdiv]
      rw [← neg_smul, ← sub_smul]
      congr 1; push_cast; linear_combination h2m

private lemma pow_e_apply_pow_f {V : Type*} [AddCommGroup V] [Module K V]
    {H e f : _root_.Module.End K V}
    (hef : e * f + f * e = -H) (hHf : H * f - f * H = -f)
    {v : V} {k : ℕ} (hvH : H v = (k : K) • v) (hve : e v = 0) (j m : ℕ) (hjm : j ≤ m) :
    (e ^ j) ((f ^ m) v) =
      (∏ i ∈ Finset.range j, ospChainCoeff K k (m - i)) • (f ^ (m - j)) v := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm' : j ≤ m := by omega
    rw [pow_succ', mul_apply_eq_comp, ih hjm', map_smul]
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    rw [hsub, e_apply_pow_f hef hHf hvH hve, smul_smul, Finset.prod_range_succ, ← hsub, mul_comm]

private lemma coe_pow_restrict {V : Type*} [AddCommGroup V] [Module K V]
    {A : _root_.Module.End K V} {U : Submodule K V} (hU : ∀ x ∈ U, A x ∈ U)
    (m : ℕ) (x : U) : (((A.restrict hU) ^ m) x : V) = (A ^ m) (x : V) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    exact congrArg A ih

variable [CharZero K]

private lemma isSl2Triple_of_osp {V : Type*} [AddCommGroup V] [Module K V]
    {H E F : _root_.Module.End K V}
    (hHE : H * E - E * H = (2 : K) • E) (hHF : H * F - F * H = -((2 : K) • F))
    (hEF : E * F - F * E = H) (hE : E ≠ 0) :
    IsSl2Triple H E F where
  h_ne_zero := by
    intro h0; apply hE
    rw [h0, zero_mul, mul_zero, sub_self] at hHE
    exact (smul_eq_zero.mp hHE.symm).resolve_left two_ne_zero
  lie_e_f := hEF
  lie_h_e_nsmul := by
    change H * E - E * H = (2 : ℕ) • E
    rw [hHE, two_smul, two_smul]
  lie_h_f_nsmul := by
    change H * F - F * H = -((2 : ℕ) • F)
    rw [hHF, two_smul, two_smul]

private lemma ospChainCoeff_ne_zero (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * k) :
    ospChainCoeff K k m ≠ 0 := by
  rcases m with _ | n
  · omega
  · simp only [ospChainCoeff]
    split_ifs with h
    · intro h0
      have hcast : ((n / 2 : ℕ) : K) = (k : K) := by linear_combination h0
      have : n / 2 = k := Nat.cast_injective hcast
      omega
    · exact Nat.cast_ne_zero.mpr (by omega)

private lemma exists_max_weight_of_sl2 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {H E F : _root_.Module.End K V}
    (t : IsSl2Triple H E F) (hpos : 0 < _root_.Module.finrank K V) :
    ∃ k : ℕ, H.eigenspace (k : K) ≠ ⊥ ∧
      (∀ z : ℤ, (k : ℤ) < z → H.eigenspace (z : K) = ⊥) ∧
      (∀ z : ℤ, z < -(k : ℤ) → H.eigenspace (z : K) = ⊥) := by
  have hInt : DirectSum.IsInternal fun z : ℤ ↦ H.eigenspace (z : K) := by
    simpa using TauCeti.isInternal_eigenspace_toEnd_intCast (K := K) (L := _root_.Module.End K V)
      (M := V) t
  have hTop : ⨆ z : ℤ, H.eigenspace (z : K) = ⊤ := by
    simpa using TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (K := K) (L := _root_.Module.End K V)
      (M := V) t
  let S : Set ℤ := {z : ℤ | H.eigenspace (z : K) ≠ ⊥}
  have hz_ne : ∀ z : S, H.eigenspace ((z : ℤ) : K) ≠ ⊥ := fun z ↦ z.2
  have hS_fin : S.Finite := by
    let v : S → V := fun z ↦
      Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot (hz_ne z))
    have hv_mem : ∀ z : S, v z ∈ (fun z : S ↦ H.eigenspace ((z : ℤ) : K)) z := fun z ↦
      (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot (hz_ne z))).1
    have hv_ne : ∀ z : S, v z ≠ 0 := fun z ↦
      (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot (hz_ne z))).2
    have hind : iSupIndep (fun z : S ↦ H.eigenspace ((z : ℤ) : K)) :=
      hInt.submodule_iSupIndep.comp Subtype.val_injective
    have hli : LinearIndependent K v := iSupIndep.linearIndependent _ hind hv_mem hv_ne
    have : Finite S := hli.finite
    exact Set.toFinite S
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hbot : ⨆ z : ℤ, H.eigenspace (z : K) = ⊥ := by
      rw [iSup_eq_bot]; intro z
      by_contra hne
      have : z ∈ S := hne
      rw [h] at this; exact this
    rw [hTop] at hbot
    have : Subsingleton V := (Submodule.subsingleton_iff K).mp
      (subsingleton_of_bot_eq_top hbot.symm)
    have := _root_.Module.finrank_zero_of_subsingleton (R := K) (M := V)
    omega
  let k_int : ℤ := hS_fin.toFinset.max' (by simpa [Set.Finite.toFinset_nonempty] using hS_ne)
  have hk_mem : H.eigenspace (k_int : K) ≠ ⊥ := (hS_fin.mem_toFinset).mp (Finset.max'_mem _ _)
  have hk_max : ∀ z : ℤ, H.eigenspace (z : K) ≠ ⊥ → z ≤ k_int := fun z hz ↦
    Finset.le_max' _ z ((hS_fin.mem_toFinset).mpr hz)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_mem
  have hvH : H v = (k_int : K) • v := _root_.Module.End.mem_eigenspace_iff.mp hv_mem
  have hvE : E v = 0 := by
    have hEv : E v ∈ H.eigenspace (((k_int + 2 : ℤ) : K)) := by
      rw [_root_.Module.End.mem_eigenspace_iff]
      have hHE : H * E = E * H + (2 : ℕ) • E := eq_add_of_sub_eq' t.lie_h_e_nsmul
      have h1 : H (E v) = (H * E) v := rfl
      rw [h1, hHE, LinearMap.add_apply, mul_apply_eq_comp, hvH, map_smul, LinearMap.smul_apply,
        two_smul, Int.cast_add, Int.cast_two]
      module
    have hbot : H.eigenspace (((k_int + 2 : ℤ) : K)) = ⊥ := by
      by_contra hne; have := hk_max (k_int + 2) hne; omega
    rw [hbot] at hEv; exact hEv
  have hP : t.HasPrimitiveVectorWith (M := V) v (k_int : K) :=
    { ne_zero := hv_ne, lie_h := hvH, lie_e := hvE }
  obtain ⟨k, hk_eq⟩ := hP.exists_nat
  have hk_int : k_int = (k : ℤ) := Int.cast_injective (α := K) (by push_cast; exact hk_eq)
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [hk_int, Int.cast_natCast] at hk_mem; exact hk_mem
  · intro z hz; by_contra hne; have := hk_max z hne; omega
  · intro z hz; by_contra hne
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxH : H x = (z : K) • x := _root_.Module.End.mem_eigenspace_iff.mp hx_mem
    have hx_neg : ⁅-H, x⁆ = ((-z : ℤ) : K) • x := by
      change (-H) x = ((-z : ℤ) : K) • x
      simp [hxH, Int.cast_neg]
    obtain ⟨s, Ps⟩ := TauCeti.exists_hasPrimitiveVectorWith_pow_toEnd_e (K := K)
      (L := _root_.Module.End K V) (M := V) t.symm hx_neg hx_ne
    obtain ⟨n, hn⟩ := Ps.exists_nat
    have hn_int : (n : ℤ) = -z + 2 * (s : ℤ) :=
      Int.cast_injective (α := K) (by
        simpa [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast] using hn.symm)
    have Ps' : t.symm.HasPrimitiveVectorWith (M := V)
        ((LieModule.toEnd K (_root_.Module.End K V) V F ^ s) x) (n : K) := by
      rwa [hn] at Ps
    let w := (LieModule.toEnd K (_root_.Module.End K V) V E ^ n)
      ((LieModule.toEnd K (_root_.Module.End K V) V F ^ s) x)
    have hw_ne : w ≠ 0 := Ps'.pow_toEnd_f_ne_zero_of_eq_nat rfl (le_refl n)
    have hw_negH : (-H) w = ((n : K) - 2 * (n : K)) • w := Ps'.lie_h_pow_toEnd_f n
    have hwH : H w = ((n : ℤ) : K) • w := by
      have h1 : -(H w) = -((n : K) • w) := by
        simpa [sub_eq_add_neg, two_mul, neg_smul] using hw_negH
      have h2 := neg_inj.mp h1
      simpa using h2
    have hn_S : H.eigenspace ((n : ℤ) : K) ≠ ⊥ := by
      intro hbot
      have hmem : w ∈ H.eigenspace ((n : ℤ) : K) := _root_.Module.End.mem_eigenspace_iff.mpr hwH
      rw [hbot] at hmem; exact hw_ne hmem
    have hle := hk_max (n : ℤ) hn_S
    omega

private lemma exists_odd_jordanChainBasis_aux :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_ : _root_.Module.finrank K V ≤ n) {H E F e f : _root_.Module.End K V}
      (_ : e * e = E) (_ : f * f = -F) (_ : e * f + f * e = -H)
      (_ : H * E - E * H = (2 : K) • E) (_ : H * F - F * H = -((2 : K) • F))
      (_ : E * F - F * E = H) (_ : H * e - e * H = e) (_ : H * f - f * H = -f)
      (_ : E * f - f * E = e) (_ : F * e - e * F = f),
      ∃ (ι : Type) (_ : Fintype ι) (c : e.JordanChainBasis ι),
        ∀ i : ι, Odd (c.len i) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have h0 : _root_.Module.finrank K V = 0 := by omega
    have : Subsingleton V := _root_.Module.finrank_zero_iff.mp h0
    refine ⟨Empty, inferInstance, ?_, fun i ↦ i.elim⟩
    exact
      { len := Empty.elim
        head := Empty.elim
        len_pos := fun i ↦ i.elim
        pow_len_apply_head := fun i ↦ i.elim
        linearIndependent := linearIndependent_empty_type
        span_eq_top := Subsingleton.elim _ _ }
  | succ n ih =>
    intro V _ _ _ hfin H E F e f hee hff hef hHE hHF hEF hHe hHf hEf hFe
    by_cases h0 : _root_.Module.finrank K V = 0
    · exact ih (by omega) hee hff hef hHE hHF hEF hHe hHf hEf hFe
    by_cases hE0 : E = 0
    · have he0 : e = 0 := e_eq_zero_of_E_eq_zero hEf hE0
      let b := _root_.Module.finBasis K V
      let c0 : _root_.Module.End.JordanChainBasis e (Fin (_root_.Module.finrank K V)) :=
        { len := fun _ ↦ 1
          head := fun i ↦ b i
          len_pos := fun _ ↦ by omega
          pow_len_apply_head := fun i ↦ by simp [he0]
          linearIndependent := by
            let eqv : (Σ _ : Fin (_root_.Module.finrank K V), Fin 1) ≃
                Fin (_root_.Module.finrank K V) :=
              { toFun := fun p ↦ p.1
                invFun := fun i ↦ ⟨i, 0⟩
                left_inv := fun ⟨i, j⟩ ↦ by fin_cases j; rfl
                right_inv := fun _ ↦ rfl }
            have hcomp : (fun p : Σ _ : Fin (_root_.Module.finrank K V), Fin 1 ↦
                (e ^ (p.2 : ℕ)) (b p.1)) = b ∘ eqv := by
              ext ⟨i, j⟩; fin_cases j; simp [eqv]
            rw [hcomp]
            exact b.linearIndependent.comp eqv eqv.injective
          span_eq_top := by
            rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact Submodule.subset_span ⟨⟨i, 0⟩, by simp⟩ }
      exact ⟨Fin (_root_.Module.finrank K V), inferInstance, c0, fun _ ↦ odd_one⟩
    · have hpos : 0 < _root_.Module.finrank K V := by omega
      have t : IsSl2Triple H E F := isSl2Triple_of_osp hHE hHF hEF hE0
      have hInt : DirectSum.IsInternal fun z : ℤ ↦ H.eigenspace (z : K) := by
        simpa using TauCeti.isInternal_eigenspace_toEnd_intCast (K := K)
          (L := _root_.Module.End K V) (M := V) t
      have hTop : ⨆ z : ℤ, H.eigenspace (z : K) = ⊤ := by
        simpa using TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (K := K)
          (L := _root_.Module.End K V) (M := V) t
      obtain ⟨k, hk_ne, hk_hi, hk_lo⟩ := exists_max_weight_of_sl2 t hpos
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_ne
      have hvH : H v = (k : K) • v := _root_.Module.End.mem_eigenspace_iff.mp hv_mem
      have hve : e v = 0 := by
        have hHev : H (e v) = (((k : ℤ) + 1 : ℤ) : K) • e v := by
          have h1 : H (e v) = (H * e) v := rfl
          have h2 : H * e = e * H + e := eq_add_of_sub_eq' hHe
          rw [h1, h2, LinearMap.add_apply, mul_apply_eq_comp, hvH, map_smul]
          push_cast; module
        have hmem : e v ∈ H.eigenspace (((k : ℤ) + 1 : ℤ) : K) :=
          _root_.Module.End.mem_eigenspace_iff.mpr hHev
        rw [hk_hi ((k : ℤ) + 1) (by omega)] at hmem
        exact hmem
      let w₀ : V := (f ^ (2 * k)) v
      let α : K := ∏ i ∈ Finset.range (2 * k), ospChainCoeff K k (2 * k - i)
      have hα_ne : α ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact ospChainCoeff_ne_zero k (by omega) (by omega)
      have he_2k_w₀ : (e ^ (2 * k)) w₀ = α • v := by
        simpa [w₀, α] using pow_e_apply_pow_f hef hHf hvH hve (2 * k) (2 * k) (le_refl _)
      have he_2k1_w₀ : (e ^ (2 * k + 1)) w₀ = 0 := by
        rw [pow_succ', mul_apply_eq_comp, he_2k_w₀, map_smul, hve, smul_zero]
      have hW_li : LinearIndependent K fun j : Fin (2 * k + 1) ↦ (e ^ (j : ℕ)) w₀ := by
        refine H.eigenvectors_linearIndependent'
          (fun j : Fin (2 * k + 1) ↦ (k : K) - ((2 * k - (j : ℕ) : ℕ) : K))
          (fun i j hij ↦ ?_) _ (fun j ↦ ⟨?_, ?_⟩)
        · have hcast : ((2 * k - (i : ℕ) : ℕ) : K) = ((2 * k - (j : ℕ) : ℕ) : K) := by
            linear_combination -hij
          have hnat : 2 * k - (i : ℕ) = 2 * k - (j : ℕ) := Nat.cast_injective hcast
          exact Fin.ext (by omega)
        · rw [_root_.Module.End.mem_eigenspace_iff,
            pow_e_apply_pow_f hef hHf hvH hve j (2 * k) (by omega), map_smul,
            H_apply_pow_f hHf hvH (2 * k - (j : ℕ)), smul_comm]
        · intro hzero
          have h2k : (e ^ (2 * k)) w₀ = 0 := by
            have hadd : (2 * k - (j : ℕ)) + (j : ℕ) = 2 * k := by omega
            rw [← hadd, pow_add, mul_apply_eq_comp, hzero, map_zero]
          rw [he_2k_w₀, smul_eq_zero] at h2k
          exact h2k.elim hα_ne hv_ne
      let W : Submodule K V :=
        Submodule.span K (Set.range fun j : Fin (2 * k + 1) ↦ (e ^ (j : ℕ)) w₀)
      -- Construct linear functional `lam : V →ₗ[K] K` with `lam v = 1` and vanishing off weight `k`
      let N : Submodule K V := ⨆ (z : ℤ) (_ : z ≠ (k : ℤ)), H.eigenspace (z : K)
      have hdisj_N : Disjoint (H.eigenspace (k : K)) N := by
        simpa [N] using hInt.submodule_iSupIndep (k : ℤ)
      have hv_not_N : v ∉ N := fun hvN ↦
        hv_ne (Submodule.disjoint_def.mp hdisj_N v hv_mem hvN)
      have hq_ne : N.mkQ v ≠ 0 := by
        intro hq; exact hv_not_N ((Submodule.Quotient.mk_eq_zero N).mp hq)
      let g : K →ₗ[K] (V ⧸ N) := LinearMap.toSpanSingleton K (V ⧸ N) (N.mkQ v)
      have hg_ker : LinearMap.ker g = ⊥ := by
        rw [LinearMap.ker_eq_bot]; intro c₁ c₂ h
        have h' : (c₁ - c₂) • N.mkQ v = 0 := by
          simpa [g, sub_smul, sub_eq_zero] using h
        rw [smul_eq_zero] at h'
        exact sub_eq_zero.mp (h'.resolve_right hq_ne)
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective g hg_ker
      let lam : V →ₗ[K] K := ψ.comp N.mkQ
      have hlam_v : lam v = 1 := by
        have := LinearMap.congr_fun hψ 1
        simpa [lam, g] using this
      have hlam_off : ∀ (z : ℤ), z ≠ (k : ℤ) → ∀ x ∈ H.eigenspace (z : K), lam x = 0 := by
        intro z hz x hx
        have hxN : x ∈ N := Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hx)
        simp [lam, (Submodule.Quotient.mk_eq_zero N).mpr hxN]
      have hlam_H : ∀ x : V, lam (H x) = (k : K) * lam x := by
        intro x
        have := linearMap_eq_of_eigenspace hTop
          (φ := lam.comp H) (ψ := (k : K) • lam) (fun z y hy ↦ ?_) x
        · simpa using this
        · have hyH : H y = (z : K) • y := _root_.Module.End.mem_eigenspace_iff.mp hy
          by_cases hzk : z = (k : ℤ)
          · subst hzk; simp [hyH]
          · simp [hyH, hlam_off z hzk y hy]
      have hlam_f : ∀ x : V, lam (f x) = 0 := by
        intro x
        have := linearMap_eq_of_eigenspace hTop (φ := lam.comp f) (ψ := 0) (fun z y hy ↦ ?_) x
        · simpa using this
        · have hyH : H y = (z : K) • y := _root_.Module.End.mem_eigenspace_iff.mp hy
          have hfy : f y ∈ H.eigenspace (((z - 1 : ℤ) : K)) := by
            rw [_root_.Module.End.mem_eigenspace_iff]
            have h1 := H_apply_pow_f hHf hyH 1
            simpa [Int.cast_sub] using h1
          by_cases hzk : z - 1 = (k : ℤ)
          · have hbot : H.eigenspace (z : K) = ⊥ := hk_hi z (by omega)
            rw [hbot] at hy; rw [hy]; simp
          · exact hlam_off (z - 1) hzk (f y) hfy
      have hlam_pow_e_high : ∀ (j : ℕ), 2 * k + 1 ≤ j → ∀ x : V, lam ((e ^ j) x) = 0 := by
        intro j hj x
        have := linearMap_eq_of_eigenspace hTop
          (φ := lam.comp (e ^ j)) (ψ := 0) (fun z y hy ↦ ?_) x
        · simpa using this
        · by_cases hbot : H.eigenspace (z : K) = ⊥
          · rw [hbot] at hy; rw [hy]; simp
          · have hz_ge : -(k : ℤ) ≤ z := by
              by_contra hlt; exact hbot (hk_lo z (by omega))
            have hyH : H y = (z : K) • y := _root_.Module.End.mem_eigenspace_iff.mp hy
            have hejy : (e ^ j) y ∈ H.eigenspace (((z + (j : ℤ) : ℤ) : K)) := by
              rw [_root_.Module.End.mem_eigenspace_iff]
              have hcomm := LinearMap.congr_fun (pow_e_mul_H hHe j) y
              simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
                one_apply_eq_self, hyH, map_smul] at hcomm
              have h2 : H ((e ^ j) y) = (z : K) • (e ^ j) y + (j : K) • (e ^ j) y :=
                eq_add_of_sub_eq hcomm.symm
              rw [h2]; push_cast; module
            exact hlam_off (z + j) (by omega) ((e ^ j) y) hejy
      -- Define the invariant complement `U`
      let U : Submodule K V := ⨅ j : ℕ, LinearMap.ker (lam.comp (e ^ j))
      have mem_U : ∀ {x : V}, x ∈ U ↔ ∀ j : ℕ, lam ((e ^ j) x) = 0 := by
        intro x; simp [U, Submodule.mem_iInf]
      have hU_e : ∀ x ∈ U, e x ∈ U := by
        intro x hx; rw [mem_U] at hx ⊢; intro j
        simpa [← mul_apply_eq_comp, ← pow_succ] using hx (j + 1)
      have hU_E : ∀ x ∈ U, E x ∈ U := by
        intro x hx; rw [← hee, mul_apply_eq_comp]; exact hU_e _ (hU_e _ hx)
      have hU_H : ∀ x ∈ U, H x ∈ U := by
        intro x hx; rw [mem_U] at hx ⊢; intro j
        have hcomm := LinearMap.congr_fun (pow_e_mul_H hHe j) x
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self] at hcomm
        rw [hcomm, map_sub, map_smul, hlam_H, hx j]; simp
      have hU_f : ∀ x ∈ U, f x ∈ U := by
        intro x hx; rw [mem_U] at hx ⊢; intro j
        rcases j with _ | j
        · simpa using hlam_f x
        · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
          · have hj : j + 1 = 2 * r + 1 := by omega
            rw [hj]
            have hcomm := LinearMap.congr_fun (pow_e_mul_f_comm hef hHe r).1 x
            simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
              LinearMap.neg_apply, LinearMap.smul_apply] at hcomm
            rw [hcomm, map_add, map_sub, map_neg, map_smul, hlam_f, hlam_H, hx (2 * r)]; simp
          · have hj : j + 1 = 2 * (r + 1) := by omega
            rw [hj]
            have hcomm := LinearMap.congr_fun (pow_e_mul_f_comm hef hHe r).2 x
            simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at hcomm
            rw [hcomm, map_add, map_smul, hlam_f, hx (2 * r + 1)]; simp
      have hU_F : ∀ x ∈ U, F x ∈ U := by
        intro x hx
        have hF : F = -(f * f) := neg_eq_iff_eq_neg.mp hff.symm
        rw [hF, LinearMap.neg_apply, mul_apply_eq_comp]
        exact U.neg_mem (hU_f _ (hU_f _ hx))
      -- Show `Disjoint W U`
      have hdisj_WU : Disjoint W U := by
        rw [Submodule.disjoint_def]
        intro x hxW hxU
        rw [mem_U] at hxU
        let bW : _root_.Module.Basis (Fin (2 * k + 1)) K W :=
          _root_.Module.Basis.mk (hW_li.codRestrict W (fun j ↦ Submodule.subset_span ⟨j, rfl⟩))
            (by
              intro ⟨y, hy⟩ _
              have hmap : Submodule.map W.subtype
                  (Submodule.span K (Set.range fun j : Fin (2 * k + 1) ↦
                    (⟨(e ^ (j : ℕ)) w₀, Submodule.subset_span ⟨j, rfl⟩⟩ : W))) = W := by
                rw [Submodule.map_span, ← Set.range_comp]; rfl
              have hmem : y ∈ Submodule.map W.subtype
                  (Submodule.span K (Set.range fun j : Fin (2 * k + 1) ↦
                    (⟨(e ^ (j : ℕ)) w₀, Submodule.subset_span ⟨j, rfl⟩⟩ : W))) := by
                rwa [hmap]
              obtain ⟨⟨z, hz⟩, hzspan, hzy⟩ := hmem
              cases hzy; exact hzspan)
        let a : Fin (2 * k + 1) → K := bW.repr ⟨x, hxW⟩
        have hx_sum : x = ∑ i : Fin (2 * k + 1), a i • (e ^ (i : ℕ)) w₀ := by
          have hrepr := bW.sum_repr ⟨x, hxW⟩
          have hcoe := congrArg Subtype.val hrepr
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bW,
            _root_.Module.Basis.mk_apply] at hcoe
          exact hcoe.symm
        have ha_zero : ∀ m : ℕ, (hm : m < 2 * k + 1) → a ⟨m, hm⟩ = 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro hm
            have h0 := hxU (2 * k - m)
            rw [hx_sum, map_sum, map_sum] at h0
            have hterm : ∀ i : Fin (2 * k + 1),
                lam ((e ^ (2 * k - m)) (a i • (e ^ (i : ℕ)) w₀)) =
                  if i = ⟨m, hm⟩ then a i * α else 0 := fun i ↦ by
              rw [map_smul, map_smul, smul_eq_mul, ← mul_apply_eq_comp, ← pow_add]
              split_ifs with him
              · have hsum : 2 * k - m + (i : ℕ) = 2 * k := by rw [him]; simp; omega
                rw [hsum, he_2k_w₀, map_smul, hlam_v, smul_eq_mul, mul_one]
              · by_cases hlt : (i : ℕ) < m
                · rw [ihm i hlt i.isLt, zero_mul]
                · have hne : (i : ℕ) ≠ m := fun h ↦ him (Fin.ext h)
                  have hge : 2 * k + 1 ≤ 2 * k - m + (i : ℕ) := by omega
                  have hpow0 : (e ^ (2 * k - m + (i : ℕ))) w₀ = 0 :=
                    _root_.Module.End.pow_map_zero_of_le hge he_2k1_w₀
                  rw [hpow0, map_zero, mul_zero]
            simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
            exact (mul_eq_zero.mp h0).resolve_right hα_ne
        rw [hx_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [ha_zero i i.isLt, zero_smul]
      -- Show `W ⊔ U = ⊤` via rank-nullity
      let Φ : V →ₗ[K] (Fin (2 * k + 1) → K) :=
        LinearMap.pi fun j : Fin (2 * k + 1) ↦ lam.comp (e ^ (j : ℕ))
      have hU_ker : U = LinearMap.ker Φ := by
        ext x; rw [mem_U, LinearMap.mem_ker, funext_iff]
        constructor
        · intro hx j; exact hx j
        · intro hx j
          by_cases hj : j < 2 * k + 1
          · exact hx ⟨j, hj⟩
          · exact hlam_pow_e_high j (by omega) x
      have hW_finrank : _root_.Module.finrank K W = 2 * k + 1 := by
        simpa [W] using finrank_span_eq_card hW_li
      have hΦ_rn := LinearMap.finrank_range_add_finrank_ker Φ
      have hΦ_le : _root_.Module.finrank K (LinearMap.range Φ) ≤ 2 * k + 1 := by
        calc _root_.Module.finrank K (LinearMap.range Φ)
            ≤ _root_.Module.finrank K (Fin (2 * k + 1) → K) := Submodule.finrank_le _
          _ = 2 * k + 1 := by simp
      have hWU_finrank : _root_.Module.finrank K ↥(W ⊔ U) =
          _root_.Module.finrank K W + _root_.Module.finrank K U := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W U
        rw [hdisj_WU.eq_bot, finrank_bot, add_zero] at h; exact h
      have hU_ker_fin : _root_.Module.finrank K U = _root_.Module.finrank K (LinearMap.ker Φ) := by
        rw [hU_ker]
      have hWU_top : W ⊔ U = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hle : _root_.Module.finrank K ↥(W ⊔ U) ≤ _root_.Module.finrank K V :=
          Submodule.finrank_le _
        omega
      have hU_finrank : _root_.Module.finrank K U ≤ n := by
        have hle : _root_.Module.finrank K ↥(W ⊔ U) ≤ _root_.Module.finrank K V :=
          Submodule.finrank_le _
        omega
      -- Apply induction hypothesis to `U`
      let eU : _root_.Module.End K U := e.restrict hU_e
      obtain ⟨ιU, hFinU, cU, hcU_odd⟩ := ih (H := H.restrict hU_H) (E := E.restrict hU_E)
        (F := F.restrict hU_F) (e := eU) (f := f.restrict hU_f) hU_finrank
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hee)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hff)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hef)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hHE)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hHF)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hEF)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hHe)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hHf)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hEf)
        (by ext x; exact congrArg (fun T : _root_.Module.End K V ↦ T x) hFe)
      refine ⟨Unit ⊕ ιU, inferInstance, ?_, ?_⟩
      · let lenV : Unit ⊕ ιU → ℕ := Sum.elim (fun _ ↦ 2 * k + 1) cU.len
        let headV : Unit ⊕ ιU → V := Sum.elim (fun _ ↦ w₀) (fun i ↦ (cU.head i : V))
        refine
          { len := lenV
            head := headV
            len_pos := fun x ↦ by
              rcases x with ⟨⟩ | i
              · simp [lenV]
              · exact cU.len_pos i
            pow_len_apply_head := fun x ↦ by
              rcases x with ⟨⟩ | i
              · exact he_2k1_w₀
              · change (e ^ cU.len i) (cU.head i : V) = 0
                rw [← coe_pow_restrict hU_e]
                exact congrArg Subtype.val (cU.pow_len_apply_head i)
            linearIndependent := by
              rw [Fintype.linearIndependent_iff]
              intro a ha
              rw [Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_unique] at ha
              let xW : V := ∑ j : Fin (2 * k + 1), a ⟨Sum.inl (), j⟩ • (e ^ (j : ℕ)) w₀
              let xU : U := ∑ i : ιU, ∑ j : Fin (cU.len i),
                a ⟨Sum.inr i, j⟩ • ((eU ^ (j : ℕ)) (cU.head i))
              have hxW_mem : xW ∈ W :=
                Submodule.sum_mem _ fun j _ ↦
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
              have hsum_eq : xW + (xU : V) = 0 := by
                have hcoeU : (xU : V) = ∑ i : ιU, ∑ j : Fin (cU.len i),
                    a ⟨Sum.inr i, j⟩ • (e ^ (j : ℕ)) (cU.head i : V) := by
                  simp only [xU, Submodule.coe_sum, Submodule.coe_smul_of_tower, eU,
                    coe_pow_restrict]
                rw [hcoeU]
                exact ha
              have hxW_zero : xW = 0 := by
                have hxW_U : xW ∈ U := by
                  rw [eq_neg_of_add_eq_zero_left hsum_eq]; exact U.neg_mem xU.2
                exact Submodule.disjoint_def.mp hdisj_WU xW hxW_mem hxW_U
              have hxU_zero : xU = 0 := by
                apply Subtype.ext
                rw [hxW_zero, zero_add] at hsum_eq
                exact hsum_eq
              have haW := Fintype.linearIndependent_iff.mp hW_li
                (fun j ↦ a ⟨Sum.inl (), j⟩) hxW_zero
              have haU := Fintype.linearIndependent_iff.mp cU.linearIndependent
                (fun p ↦ a ⟨Sum.inr p.1, p.2⟩) (by simpa [xU, Fintype.sum_sigma] using hxU_zero)
              rintro ⟨⟨⟩ | i, j⟩
              · exact haW j
              · exact haU ⟨i, j⟩
            span_eq_top := by
              rw [eq_top_iff, ← hWU_top, sup_le_iff]
              constructor
              · rw [Submodule.span_le]
                rintro _ ⟨j, rfl⟩
                exact Submodule.subset_span ⟨⟨Sum.inl (), j⟩, rfl⟩
              · intro x hx
                have hx_top : (⟨x, hx⟩ : U) ∈ (⊤ : Submodule K U) := Submodule.mem_top
                rw [← cU.span_eq_top] at hx_top
                have hmap : x ∈ Submodule.map U.subtype
                    (Submodule.span K (Set.range fun p : Σ i, Fin (cU.len i) ↦
                      (eU ^ (p.2 : ℕ)) (cU.head p.1))) := ⟨⟨x, hx⟩, hx_top, rfl⟩
                rw [Submodule.map_span] at hmap
                refine (Submodule.span_le.mpr ?_) hmap
                rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
                refine Submodule.subset_span ⟨⟨Sum.inr i, j⟩, ?_⟩
                change (e ^ (j : ℕ)) (cU.head i : V) = (((eU ^ (j : ℕ)) (cU.head i) : U) : V)
                exact (coe_pow_restrict hU_e (j : ℕ) (cU.head i)).symm }
      · rintro (⟨⟩ | i)
        · exact ⟨k, rfl⟩
        · exact hcU_odd i

/-- In any finite-dimensional $\mathfrak{osp}(1|2)$-representation over a field of characteristic
zero, the odd raising generator `e` admits a finite Jordan chain basis whose chains all have odd
length. -/
theorem ospOneTwo_module_exists_odd_jordanChainBasis
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {H E F e f : _root_.Module.End K V}
    (hee : e * e = E) (hff : f * f = -F) (hef : e * f + f * e = -H)
    (hHE : H * E - E * H = (2 : K) • E) (hHF : H * F - F * H = -((2 : K) • F))
    (hEF : E * F - F * E = H) (hHe : H * e - e * H = e) (hHf : H * f - f * H = -f)
    (hEf : E * f - f * E = e) (hFe : F * e - e * F = f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : e.JordanChainBasis ι), ∀ i : ι, Odd (c.len i) :=
  exists_odd_jordanChainBasis_aux (_root_.Module.finrank K V) (le_refl _)
    hee hff hef hHE hHF hEF hHe hHf hEf hFe

/-- In any finite-dimensional $\mathfrak{osp}(1|2)$-representation over a field of characteristic
zero, the odd raising generator `e` is nilpotent. -/
theorem ospOneTwo_module_isNilpotent
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {H E F e f : _root_.Module.End K V}
    (hee : e * e = E) (hff : f * f = -F) (hef : e * f + f * e = -H)
    (hHE : H * E - E * H = (2 : K) • E) (hHF : H * F - F * H = -((2 : K) • F))
    (hEF : E * F - F * E = H) (hHe : H * e - e * H = e) (hHf : H * f - f * H = -f)
    (hEf : E * f - f * E = e) (hFe : F * e - e * F = f) :
    IsNilpotent e := by
  obtain ⟨ι, _, c, _⟩ :=
    ospOneTwo_module_exists_odd_jordanChainBasis hee hff hef hHE hHF hEF hHe hHf hEf hFe
  exact c.toPreJordanChainBasis.isNilpotent

/-- In any finite-dimensional `ZMod 2`-graded $\mathfrak{osp}(1|2)$-representation over a field of
characteristic zero, every block size in the graded Jordan degree type of `e` is odd. -/
theorem ospOneTwo_module_odd_jordanDegreeType
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ℳ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℳ]
    {H E F e f : _root_.Module.End K V}
    (hee : e * e = E) (hff : f * f = -F) (hef : e * f + f * e = -H)
    (hHE : H * E - E * H = (2 : K) • E) (hHF : H * F - F * H = -((2 : K) • F))
    (hEF : E * F - F * E = H) (hHe : H * e - e * H = e) (hHf : H * f - f * H = -f)
    (hEf : E * f - f * E = e) (hFe : F * e - e * F = f)
    (he_hom : TauCeti.LinearMap.IsHomogeneous e ℳ ℳ 1)
    (he_nil : IsNilpotent e) :
    ∀ p ∈ _root_.Module.End.jordanDegreeType ℳ e he_hom he_nil, Odd p.1 := by
  obtain ⟨ι, _, c, hc_odd⟩ :=
    ospOneTwo_module_exists_odd_jordanChainBasis hee hff hef hHE hHF hEF hHe hHf hEf hFe
  intro p hp
  have hp1 : p.1 ∈ (_root_.Module.End.jordanDegreeType ℳ e he_hom he_nil).map Prod.fst :=
    Multiset.mem_map_of_mem Prod.fst hp
  rw [_root_.Module.End.map_fst_jordanDegreeType_eq_jordanPartition_parts,
    c.jordanPartition_eq he_nil, c.partition_parts, Multiset.mem_map] at hp1
  obtain ⟨i, _, hi⟩ := hp1
  rw [← hi]
  exact hc_odd i

end OspOneTwoModule

/-! ### Step 3: Corollary for `gl(m|n)` -/

section GlOddBlocksBridge

private lemma glMatrixEquivEnd_mul_apply {R : Type*} [CommRing R] {m n : ℕ}
    (A B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :
    glMatrixEquivEnd R (Fin m) (Fin n) (A * B) =
      glMatrixEquivEnd R (Fin m) (Fin n) A * glMatrixEquivEnd R (Fin m) (Fin n) B :=
  LinearMap.ext fun v ↦ by
    simp [glMatrixEquivEnd_apply, _root_.Module.End.mul_eq_comp, Matrix.toLin'_mul]

private lemma ospOneTwo_end_ops_of_subalgebra_commRing {R : Type*} [CommRing R]
    [Invertible (2 : R)] (hinv : ∀ x : R, x ≠ 0 → ∃ y : R, x * y = 1) {m n : ℕ}
    (S : LieSuperalgebra.Subalgebra R (blockMatrixGrading R (Fin m) (Fin n)))
    (φ :
      let _ := (ospOneTwoSubalgebra R).instDecomposition
      let _ := (ospOneTwoSubalgebra R).toLieSuperalgebra
      let _ := S.instDecomposition
      let _ := S.toLieSuperalgebra
      subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
          (ospOneTwoVecGrading R) (ospOneTwoVecGrading R))
        (ospOneTwoSubalgebra R).toSubmodule ≃ₗₛ[R]
      subGrading (blockMatrixGrading R (Fin m) (Fin n)) S.toSubmodule)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R}
    (heS : e ∈ S)
    (he1 : e ∈ blockMatrixGrading R (Fin m) (Fin n) 1) :
    ∃ H E F f : _root_.Module.End R ((Fin m → R) × (Fin n → R)),
      let e' := glMatrixEquivEnd R (Fin m) (Fin n) e
      e' * e' = E ∧ f * f = -F ∧ e' * f + f * e' = -H ∧
      H * E - E * H = (2 : R) • E ∧ H * F - F * H = -((2 : R) • F) ∧
      E * F - F * E = H ∧ H * e' - e' * H = e' ∧ H * f - f * H = -f ∧
      E * f - f * E = e' ∧ F * e' - e' * F = f := by
  have cancel2M : ∀ {X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R},
      (2 : R) • X = (2 : R) • Y → X = Y := fun h ↦ by
    simpa only [invOf_smul_smul] using congrArg (fun Z ↦ (⅟(2 : R) : R) • Z) h
  by_cases he0 : e = 0
  · subst he0
    refine ⟨0, 0, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp⟩
  · let _ := (ospOneTwoSubalgebra R).instDecomposition
    let _ := (ospOneTwoSubalgebra R).toLieSuperalgebra
    let _ := S.instDecomposition
    let _ := S.toLieSuperalgebra
    let φlin := φ.toLinearEquiv
    let eSub : S.toSubmodule := ⟨e, heS⟩
    let uSub : (ospOneTwoSubalgebra R).toSubmodule := φlin.symm eSub
    let toMat : (ospOneTwoSubalgebra R).toSubmodule →ₗ[R]
        Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
      S.toSubmodule.subtype.comp φlin.toLinearMap
    have hφ_mem : ∀ {p : ZMod 2} (x : (ospOneTwoSubalgebra R).toSubmodule),
        (x : _root_.Module.End R (OspOneTwoVec R)) ∈ ospEndGrad R p →
        toMat x ∈ blockMatrixGrading R (Fin m) (Fin n) p := fun x hx ↦
      (Superalgebra.mem_subGrading_iff).mp (φ.map_mem' ((Superalgebra.mem_subGrading_iff).mpr hx))
    have hu_odd : (uSub : _root_.Module.End R (OspOneTwoVec R)) ∈ ospEndGrad R 1 := by
      let u0 : (ospOneTwoSubalgebra R).toSubmodule :=
        ⟨proj (ospEndGrad R) 0 uSub.1, (ospOneTwoSubalgebra R).proj_mem 0 uSub.2⟩
      let u1 : (ospOneTwoSubalgebra R).toSubmodule :=
        ⟨proj (ospEndGrad R) 1 uSub.1, (ospOneTwoSubalgebra R).proj_mem 1 uSub.2⟩
      have hu_decomp : uSub = u0 + u1 := Subtype.ext (proj_zero_add_proj_one (ospEndGrad R) _).symm
      have hφ0 : toMat u0 ∈ blockMatrixGrading R (Fin m) (Fin n) 0 :=
        hφ_mem u0 (proj_mem (ospEndGrad R) 0 uSub.1)
      have hφ1 : toMat u1 ∈ blockMatrixGrading R (Fin m) (Fin n) 1 :=
        hφ_mem u1 (proj_mem (ospEndGrad R) 1 uSub.1)
      have hφ_sum : φlin u0 + φlin u1 = eSub := by
        rw [← map_add, ← hu_decomp, LinearEquiv.apply_symm_apply]
      have hφ0_odd : toMat u0 ∈ blockMatrixGrading R (Fin m) (Fin n) 1 := by
        have hval : toMat u0 = e - toMat u1 := eq_sub_of_add_eq (congrArg Subtype.val hφ_sum)
        rw [hval]
        exact Submodule.sub_mem _ he1 hφ1
      have hφ0_zero : φlin u0 = 0 := Subtype.ext <|
        Superalgebra.eq_zero_of_mem_of_mem_add_one (blockMatrixGrading R (Fin m) (Fin n)) hφ0
          (by rwa [zero_add])
      have hu0_zero : u0 = 0 := φlin.injective (by simp [hφ0_zero])
      rw [hu_decomp, hu0_zero, zero_add]
      exact proj_mem (ospEndGrad R) 1 uSub.1
    have hu_ne : (uSub : _root_.Module.End R (OspOneTwoVec R)) ≠ 0 := by
      intro h0
      have hSub0 : uSub = 0 := Subtype.ext h0
      have heSub0 : eSub = 0 := by
        have := congrArg φlin hSub0
        simpa [uSub] using this
      exact he0 (congrArg Subtype.val heSub0)
    obtain ⟨H₀, E₀, F₀, v₀, hH₀_S, hE₀_S, hF₀_S, hv₀_S, hH₀_0, hE₀_0, hF₀_0, hv₀_1, _,
      hHE₀, hHF₀, hEF₀, hHu₀, hHv₀, hEv₀, _, hFu₀, _, huu₀, hvv₀, huv₀⟩ :=
      ospOneTwo_exists_standard_generators_of_odd hinv uSub.2 hu_odd hu_ne
    have htoMat_br : ∀ {p q : ZMod 2} (x y : (ospOneTwoSubalgebra R).toSubmodule),
        (x : _root_.Module.End R (OspOneTwoVec R)) ∈ ospEndGrad R p →
        (y : _root_.Module.End R (OspOneTwoVec R)) ∈ ospEndGrad R q →
        toMat ⟨LieSuperalgebra.bracket (ospEndGrad R) x.1 y.1,
          (ospOneTwoSubalgebra R).bracket_mem x.2 y.2⟩ =
          supercommutator p q (toMat x) (toMat y) := fun {p q} x y hx hy ↦ by
      have hbr_mat : toMat ⟨LieSuperalgebra.bracket (ospEndGrad R) x.1 y.1,
            (ospOneTwoSubalgebra R).bracket_mem x.2 y.2⟩ =
          (ofGradedAlgebra (blockMatrixGrading R (Fin m) (Fin n))).bracket (toMat x) (toMat y) :=
        congrArg Subtype.val (φ.map_bracket' x y)
      rw [hbr_mat, ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading R (Fin m) (Fin n))
        (hφ_mem x hx) (hφ_mem y hy)]
    have hbr_eq : ∀ {p q : ZMod 2} {x y z : _root_.Module.End R (OspOneTwoVec R)}
        (hxS : x ∈ ospOneTwoSubalgebra R) (hyS : y ∈ ospOneTwoSubalgebra R)
        (hzS : z ∈ ospOneTwoSubalgebra R)
        (hx : x ∈ ospEndGrad R p) (hy : y ∈ ospEndGrad R q)
        (hxy : LieSuperalgebra.bracket (ospEndGrad R) x y = z),
        supercommutator p q (toMat ⟨x, hxS⟩) (toMat ⟨y, hyS⟩) = toMat ⟨z, hzS⟩ :=
      fun hxS hyS hzS hx hy hxy ↦ by
        rw [← htoMat_br ⟨_, hxS⟩ ⟨_, hyS⟩ hx hy]
        exact congrArg toMat (Subtype.ext hxy)
    let HM := toMat ⟨H₀, hH₀_S⟩
    let EM := toMat ⟨E₀, hE₀_S⟩
    let FM := toMat ⟨F₀, hF₀_S⟩
    let eM := toMat uSub
    let fM := toMat ⟨v₀, hv₀_S⟩
    have heM_eq : eM = e := by
      have h1 : φlin uSub = eSub := LinearEquiv.apply_symm_apply φlin eSub
      exact congrArg Subtype.val h1
    have hHEM : HM * EM - EM * HM = (2 : R) • EM := by
      rw [← supercommutator_zero_left 0 HM EM,
        hbr_eq hH₀_S hE₀_S (Submodule.smul_mem _ (2 : R) hE₀_S) hH₀_0 hE₀_0 hHE₀]
      exact map_smul toMat (2 : R) ⟨E₀, hE₀_S⟩
    have hHFM : HM * FM - FM * HM = -((2 : R) • FM) := by
      rw [← supercommutator_zero_left 0 HM FM,
        hbr_eq hH₀_S hF₀_S (Submodule.neg_mem _ (Submodule.smul_mem _ (2 : R) hF₀_S))
          hH₀_0 hF₀_0 hHF₀]
      exact (map_neg toMat ⟨(2 : R) • F₀, Submodule.smul_mem _ (2 : R) hF₀_S⟩).trans
        (congrArg Neg.neg (map_smul toMat (2 : R) ⟨F₀, hF₀_S⟩))
    have hEFM : EM * FM - FM * EM = HM := by
      rw [← supercommutator_zero_left 0 EM FM]
      exact hbr_eq hE₀_S hF₀_S hH₀_S hE₀_0 hF₀_0 hEF₀
    have hHeM : HM * eM - eM * HM = eM := by
      rw [← supercommutator_zero_left 1 HM eM]
      exact hbr_eq hH₀_S uSub.2 uSub.2 hH₀_0 hu_odd hHu₀
    have hHfM : HM * fM - fM * HM = -fM := by
      rw [← supercommutator_zero_left 1 HM fM,
        hbr_eq hH₀_S hv₀_S (Submodule.neg_mem _ hv₀_S) hH₀_0 hv₀_1 hHv₀]
      exact map_neg toMat ⟨v₀, hv₀_S⟩
    have hEfM : EM * fM - fM * EM = eM := by
      rw [← supercommutator_zero_left 1 EM fM]
      exact hbr_eq hE₀_S hv₀_S uSub.2 hE₀_0 hv₀_1 hEv₀
    have hFeM : FM * eM - eM * FM = fM := by
      rw [← supercommutator_zero_left 1 FM eM]
      exact hbr_eq hF₀_S uSub.2 hv₀_S hF₀_0 hu_odd hFu₀
    have heeM : eM * eM = EM := by
      have h2 : (2 : R) • (eM * eM) = (2 : R) • EM := by
        rw [two_smul, ← supercommutator_one_one eM eM,
          hbr_eq uSub.2 uSub.2 (Submodule.smul_mem _ (2 : R) hE₀_S) hu_odd hu_odd huu₀]
        exact map_smul toMat (2 : R) ⟨E₀, hE₀_S⟩
      exact cancel2M h2
    have hffM : fM * fM = -FM := by
      have h2 : (2 : R) • (fM * fM) = (2 : R) • (-FM) := by
        rw [two_smul, ← supercommutator_one_one fM fM,
          hbr_eq hv₀_S hv₀_S (Submodule.neg_mem _ (Submodule.smul_mem _ (2 : R) hF₀_S))
            hv₀_1 hv₀_1 hvv₀, smul_neg]
        exact (map_neg toMat ⟨(2 : R) • F₀, Submodule.smul_mem _ (2 : R) hF₀_S⟩).trans
          (congrArg Neg.neg (map_smul toMat (2 : R) ⟨F₀, hF₀_S⟩))
      exact cancel2M h2
    have hefM : eM * fM + fM * eM = -HM := by
      rw [← supercommutator_one_one eM fM,
        hbr_eq uSub.2 hv₀_S (Submodule.neg_mem _ hH₀_S) hu_odd hv₀_1 huv₀]
      exact map_neg toMat ⟨H₀, hH₀_S⟩
    let Ψ := glMatrixEquivEnd R (Fin m) (Fin n)
    have hcomm_Ψ : ∀ {A B C : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R},
        A * B - B * A = C → Ψ A * Ψ B - Ψ B * Ψ A = Ψ C := fun h ↦ by
      rw [← glMatrixEquivEnd_mul_apply, ← glMatrixEquivEnd_mul_apply, ← map_sub, h]
    refine ⟨Ψ HM, Ψ EM, Ψ FM, Ψ fM,
      by rw [← heM_eq, ← glMatrixEquivEnd_mul_apply, heeM],
      by rw [← glMatrixEquivEnd_mul_apply, hffM, map_neg],
      by rw [← heM_eq, ← glMatrixEquivEnd_mul_apply, ← glMatrixEquivEnd_mul_apply, ← map_add,
        hefM, map_neg],
      by rw [hcomm_Ψ hHEM, map_smul],
      by rw [hcomm_Ψ hHFM, map_neg, map_smul],
      hcomm_Ψ hEFM,
      by rw [← heM_eq]; exact hcomm_Ψ hHeM,
      by rw [hcomm_Ψ hHfM, map_neg],
      by rw [← heM_eq]; exact hcomm_Ψ hEfM,
      by rw [← heM_eq]; exact hcomm_Ψ hFeM⟩

end GlOddBlocksBridge

section GlOddBlocks

variable {K : Type*} [Field K] [CharZero K]

/-- Every odd element `e` belonging to a Lie subsuperalgebra of $\mathfrak{gl}(m|n)$ isomorphic to
$\mathfrak{osp}(1|2)$ acts nilpotently on $K^{m|n}$. -/
theorem mem_ospOneTwo_subalgebra_isNilpotent {m n : ℕ}
    (S : LieSuperalgebra.Subalgebra K (blockMatrixGrading K (Fin m) (Fin n)))
    (φ :
      let _ := (ospOneTwoSubalgebra K).instDecomposition
      let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
      let _ := S.instDecomposition
      let _ := S.toLieSuperalgebra
      subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
          (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
        (ospOneTwoSubalgebra K).toSubmodule ≃ₗₛ[K]
      subGrading (blockMatrixGrading K (Fin m) (Fin n)) S.toSubmodule)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (heS : e ∈ S)
    (he1 : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1) :
    IsNilpotent (glMatrixEquivEnd K (Fin m) (Fin n) e) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨H, E, F, f, hee, hff, hef, hHE, hHF, hEF, hHe, hHf, hEf, hFe⟩ :=
    ospOneTwo_end_ops_of_subalgebra_commRing
      (fun x hx ↦ ⟨x⁻¹, mul_inv_cancel₀ hx⟩) S φ heS he1
  exact ospOneTwo_module_isNilpotent hee hff hef hHE hHF hEF hHe hHf hEf hFe

/-- Any odd nilpotent element `e` contained in a Lie subsuperalgebra of $\mathfrak{gl}(m|n)$
isomorphic to $\mathfrak{osp}(1|2)$ has only odd-sized Jordan blocks in its graded Jordan degree
type. -/
theorem mem_ospOneTwo_subalgebra_odd_jordanDegreeType {m n : ℕ}
    (S : LieSuperalgebra.Subalgebra K (blockMatrixGrading K (Fin m) (Fin n)))
    (φ :
      let _ := (ospOneTwoSubalgebra K).instDecomposition
      let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
      let _ := S.instDecomposition
      let _ := S.toLieSuperalgebra
      subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
          (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
        (ospOneTwoSubalgebra K).toSubmodule ≃ₗₛ[K]
      subGrading (blockMatrixGrading K (Fin m) (Fin n)) S.toSubmodule)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (heS : e ∈ S)
    (he1 : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (he_hom : TauCeti.LinearMap.IsHomogeneous
      (glMatrixEquivEnd K (Fin m) (Fin n) e)
      (prodGrading K (Fin m → K) (Fin n → K))
      (prodGrading K (Fin m → K) (Fin n → K)) 1)
    (he_nil : IsNilpotent (glMatrixEquivEnd K (Fin m) (Fin n) e)) :
    ∀ p ∈ _root_.Module.End.jordanDegreeType
      (prodGrading K (Fin m → K) (Fin n → K))
      (glMatrixEquivEnd K (Fin m) (Fin n) e) he_hom he_nil,
      Odd p.1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨H, E, F, f, hee, hff, hef, hHE, hHF, hEF, hHe, hHf, hEf, hFe⟩ :=
    ospOneTwo_end_ops_of_subalgebra_commRing
      (fun x hx ↦ ⟨x⁻¹, mul_inv_cancel₀ hx⟩) S φ heS he1
  exact ospOneTwo_module_odd_jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
    hee hff hef hHE hHF hEF hHe hHf hEf hFe he_hom he_nil

end GlOddBlocks

end Papers.arxiv_2510_21477
