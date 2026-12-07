module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2512_20826.Separation
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Mixed Supremum-Infimum Optimal Estimation (`arxiv-2512.20826`)

Formalization of Section 2.2 (the mixed sup-inf-affine optimality theorem Theorem 3,
the `\ell`-th largest value of linear functionals `\gamma^\downarrow_\ell`, and the difference of
suprema of linear functionals) and Section 2.3 (extension of optimal sup-inf-affine estimation to
inaccurate observations) of `arXiv:2512.20826v1`. (The finite-codimensional Hahn--Banach infimum
extension Lemma 2 and its counterexamples live in
`Papers.«arxiv-2512.20826».HahnBanachInfimum`.)

## Main declarations

* `Papers.«arxiv-2512.20826».exists_keyInfSup_bound`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_supInf_infSup_linear`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_supInf_infSup`: separation bound
  (Eq. (5)) and existence of genuinely optimal sup-inf-affine estimation functionals
  (Theorem 3).
* `Papers.«arxiv-2512.20826».kthLargest`, `Papers.«arxiv-2512.20826».kthLargest_def`,
  `Papers.«arxiv-2512.20826».kthLargest_antitone`,
  `Papers.«arxiv-2512.20826».kthLargest_eq_sup_inf`,
  `Papers.«arxiv-2512.20826».kthLargest_eq_inf_sup`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_for_kthLargest`: the `\ell`-th largest
  coordinate functional, its two variational characterizations, and its optimal sup-inf-affine
  estimator.
* `Papers.«arxiv-2512.20826».iSup_sub_iSup_eq_sup_inf`,
  `Papers.«arxiv-2512.20826».iSup_sub_iSup_eq_inf_sup`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_sub_supLinear`: dual sup-inf / inf-sup
  identities and optimal sup-inf-affine estimation for the difference of two sup-linear
  functionals.
* `Papers.«arxiv-2512.20826».inexact_optimal_supInfAffine`: Section 2.3 optimal sup-inf-affine
  estimation under deterministic additive observation errors `e ∈ E` via
  `Papers.«arxiv-2512.20826».inexactObs`.
* `Papers.«arxiv-2512.20826».mixedSupInf_kthLargest_nonvacuity_witness`: unconditional
  non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 3)` for the median (`d = 3`,
  `ℓ = 2`) of the three coordinate functionals.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 2.2 (Eq. (5), Theorem 3, lines 654--799):
  `Papers.«arxiv-2512.20826».exists_keyInfSup_bound`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_supInf_infSup_linear`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_supInf_infSup`.
* Section 2.2 (`\gamma^\downarrow_\ell` and difference of suprema, lines 562--578):
  `Papers.«arxiv-2512.20826».kthLargest`, `Papers.«arxiv-2512.20826».kthLargest_eq_sup_inf`,
  `Papers.«arxiv-2512.20826».kthLargest_eq_inf_sup`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_for_kthLargest`,
  `Papers.«arxiv-2512.20826».iSup_sub_iSup_eq_sup_inf`,
  `Papers.«arxiv-2512.20826».iSup_sub_iSup_eq_inf_sup`,
  `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_sub_supLinear`.
* Section 2.3 (inaccurate observations, lines 805--845):
  `Papers.«arxiv-2512.20826».inexact_optimal_supInfAffine`.

## Formalization Notes

The main mixed sup-inf-affine theorem (Theorem 3) is proved here directly on convex sets
`K` containing `0` (or merely nonempty) via finite-dimensional separation
(`Papers.«arxiv-2512.20826».exists_linear_sep_of_concave_convex`), without requiring `K` to be
absorbing or invoking the unbounded-below infinite-index version of Lemma 2.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2512_20826

/-! ### 1. Mixed sup-inf-affine optimal estimation (Section 2.2) -/

section MixedSupInfTheorem

private lemma concaveOn_iInf_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ι : Type*} {K : Set F} (hK : Convex ℝ K) (I : Set ι) (γᵢ : ι → F →ₗ[ℝ] ℝ)
    (hI_ne : I.Nonempty) (hI_bdd : ∀ f ∈ K, BddBelow ((fun i ↦ γᵢ i f) '' I)) :
    ConcaveOn ℝ K (fun f ↦ ⨅ i : I, γᵢ i.1 f) := by
  have : Nonempty I := hI_ne.to_subtype
  have hrange : ∀ f : F, (Set.range fun i : I ↦ γᵢ i.1 f) = (fun i ↦ γᵢ i f) '' I :=
    fun f ↦ by ext r; simp
  refine ⟨hK, fun x hx y hy a b ha hb _ ↦ le_ciInf fun i ↦ ?_⟩
  have hix := ciInf_le (hrange x ▸ hI_bdd x hx) i
  have hiy := ciInf_le (hrange y ▸ hI_bdd y hy) i
  simp only [smul_eq_mul, map_add, map_smul]; nlinarith

private lemma convexOn_iSup_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ι : Type*} {K : Set F} (hK : Convex ℝ K) (J : Set ι) (γᵢ : ι → F →ₗ[ℝ] ℝ)
    (hJ_ne : J.Nonempty) (hJ_bdd : ∀ f ∈ K, BddAbove ((fun j ↦ γᵢ j f) '' J)) :
    ConvexOn ℝ K (fun f ↦ ⨆ j : J, γᵢ j.1 f) := by
  have : Nonempty J := hJ_ne.to_subtype
  have hrange : ∀ f : F, (Set.range fun j : J ↦ γᵢ j.1 f) = (fun j ↦ γᵢ j f) '' J :=
    fun f ↦ by ext r; simp
  refine ⟨hK, fun x hx y hy a b ha hb _ ↦ ciSup_le fun j ↦ ?_⟩
  have hjx := le_ciSup (hrange x ▸ hJ_bdd x hx) j
  have hjy := le_ciSup (hrange y ▸ hJ_bdd y hy) j
  simp only [smul_eq_mul, map_add, map_smul]; nlinarith

private lemma sub_le_two_mul_intrinsicError {F α : Type*} {K : Set F} {Λ : F → α} {γ : F → ℝ}
    (hbdd : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ))
    {f' f'' : F} (hf' : f' ∈ K) (hf'' : f'' ∈ K) (hΛ : Λ f' = Λ f'') :
    γ f' - γ f'' ≤ 2 * intrinsicError K Λ γ := by
  have hmem : (f', f'') ∈ sameObsPairs K Λ := mem_sameObsPairs_iff.mpr ⟨hf', hf'', hΛ⟩
  have hle : (γ f' - γ f'') / 2 ≤
      sSup ((fun p : F × F ↦ (γ p.1 - γ p.2) / 2) '' sameObsPairs K Λ) :=
    le_csSup (bddAbove_intrinsicError_iff_sub.mp hbdd) ⟨(f', f''), hmem, rfl⟩
  rw [← intrinsicError_eq_sSup_sub K Λ γ hbdd] at hle; linarith

/-- Key separation inequality (Eq. (5)) for mixed sup-inf / inf-sup linear
functionals: for each `(aStar, bStar) : A × B`, there exists `c : Fin m → ℝ` separating
`(⨅ i : I_ aStar, γᵢ i.1 f') - ∑ k, c k * Λ f' k` from
`(⨆ j : J_ bStar, γᵢ j.1 f'') - ∑ k, c k * Λ f'' k` within `2 * intrinsicError K Λ γ`
for all `f', f'' ∈ K`. -/
theorem exists_keyInfSup_bound {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℕ}
    {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty) (Λ : F →ₗ[ℝ] (Fin m → ℝ))
    {ι A B : Type*} {γ : F → ℝ} {I_ : A → Set ι} {J_ : B → Set ι} {γᵢ : ι → F →ₗ[ℝ] ℝ}
    (aStar : A) (bStar : B)
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    (hI_ne : (I_ aStar).Nonempty)
    (hI_bdd : ∀ f ∈ K, BddBelow ((fun i ↦ γᵢ i f) '' I_ aStar))
    (hJ_ne : (J_ bStar).Nonempty)
    (hJ_bdd : ∀ f ∈ K, BddAbove ((fun j ↦ γᵢ j f) '' J_ bStar))
    (hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦ ⨅ i : I_ a, γᵢ i.1 f))
    (hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B ↦ ⨆ j : J_ b, γᵢ j.1 f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ c : Fin m → ℝ, ∀ f' ∈ K, ∀ f'' ∈ K,
      ((⨅ i : I_ aStar, γᵢ i.1 f') - ∑ k : Fin m, c k * Λ f' k) -
        ((⨆ j : J_ bStar, γᵢ j.1 f'') - ∑ k : Fin m, c k * Λ f'' k) ≤
          2 * intrinsicError K Λ γ := by
  let g₁ : F → ℝ := fun f ↦ ⨅ i : I_ aStar, γᵢ i.1 f
  let g₂ : F → ℝ := fun f ↦ ⨆ j : J_ bStar, γᵢ j.1 f
  have hM : ∀ f' ∈ K, ∀ f'' ∈ K, Λ f' = Λ f'' → g₁ f' - g₂ f'' ≤ 2 * intrinsicError K Λ γ := by
    intro f' hf' f'' hf'' hΛ
    have h1 : g₁ f' ≤ γ f' := (hsup f' hf') ▸ le_ciSup (hA_bdd f' hf') aStar
    have h2 : γ f'' ≤ g₂ f'' := (hinf f'' hf'') ▸ ciInf_le (hB_bdd f'' hf'') bStar
    exact (sub_le_sub h1 h2).trans (sub_le_two_mul_intrinsicError hbdd_eb hf' hf'' hΛ)
  obtain ⟨c, hc⟩ := exists_linear_sep_of_concave_convex hK hK_ne Λ
    (concaveOn_iInf_linear hK (I_ aStar) γᵢ hI_ne hI_bdd)
    (convexOn_iSup_linear hK (J_ bStar) γᵢ hJ_ne hJ_bdd) hM
  refine ⟨c, fun f' hf' f'' hf'' ↦ ?_⟩
  have hsep := hc f' hf' f'' hf''
  have hsum : ∑ k : Fin m, c k * (Λ f' k - Λ f'' k) =
      (∑ k : Fin m, c k * Λ f' k) - ∑ k : Fin m, c k * Λ f'' k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Linear-space version of the mixed sup-inf-affine optimality theorem (Theorem 3):
on any nonempty convex set `K` in a real vector space `F`, if `γ` admits both a sup-inf and an
inf-sup linear representation over `K` with nonempty bounded inner sets and bounded outer
representations, and `intrinsicError K Λ γ` is finite, then there exists a sup-inf-affine
functional `supInfAffineFun c₀ c` whose worst-case error on `K` is bounded above by
`intrinsicError K Λ γ`. -/
theorem optimal_supInfAffine_of_supInf_infSup_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    {m : ℕ} {K : Set F} (hK : Convex ℝ K) (hK_ne : K.Nonempty) (Λ : F →ₗ[ℝ] (Fin m → ℝ))
    {ι A B : Type*} [Nonempty A] [Nonempty B]
    {γ : F → ℝ} {I_ : A → Set ι} {J_ : B → Set ι} {γᵢ : ι → F →ₗ[ℝ] ℝ}
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    (hI_ne : ∀ a : A, (I_ a).Nonempty)
    (hI_bdd : ∀ a : A, ∀ f ∈ K, BddBelow ((fun i ↦ γᵢ i f) '' I_ a))
    (hJ_ne : ∀ b : B, (J_ b).Nonempty)
    (hJ_bdd : ∀ b : B, ∀ f ∈ K, BddAbove ((fun j ↦ γᵢ j f) '' J_ b))
    (hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦ ⨅ i : I_ a, γᵢ i.1 f))
    (hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B ↦ ⨆ j : J_ b, γᵢ j.1 f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : A → B → ℝ) (c : A → B → Fin m → ℝ),
      (∀ f ∈ K,
        (∀ a : A, BddBelow (Set.range fun b : B ↦ c₀ a b + ∑ k : Fin m, c a b k * Λ f k)) ∧
        BddAbove (Set.range fun a : A ↦
          ⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * Λ f k))) ∧
      BddAbove ((fun f ↦ dist (γ f) (supInfAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ γ (supInfAffineFun c₀ c) ≤ intrinsicError K Λ γ := by
  classical
  let eFlat : ℝ := intrinsicError K Λ γ
  have hsep : ∀ a : A, ∀ b : B, ∃ c : Fin m → ℝ, ∀ f' ∈ K, ∀ f'' ∈ K,
      ((⨅ i : I_ a, γᵢ i.1 f') - ∑ k : Fin m, c k * Λ f' k) -
        ((⨆ j : J_ b, γᵢ j.1 f'') - ∑ k : Fin m, c k * Λ f'' k) ≤ 2 * eFlat :=
    fun a b ↦ exists_keyInfSup_bound hK hK_ne Λ a b hsup hinf
      (hI_ne a) (hI_bdd a) (hJ_ne b) (hJ_bdd b) hA_bdd hB_bdd hbdd_eb
  choose c hc using hsep
  let c₀ : A → B → ℝ := fun a b ↦
    ⨅ f : K, ((⨆ j : J_ b, γᵢ j.1 f.1) - ∑ k : Fin m, c a b k * Λ f.1 k + eFlat)
  have : Nonempty K := hK_ne.to_subtype
  obtain ⟨f₀, hf₀⟩ := id hK_ne
  have hbdd_c₀ : ∀ a : A, ∀ b : B, BddBelow (Set.range fun f : K ↦
      (⨆ j : J_ b, γᵢ j.1 f.1) - ∑ k : Fin m, c a b k * Λ f.1 k + eFlat) := fun a b ↦
    ⟨((⨅ i : I_ a, γᵢ i.1 f₀) - ∑ k : Fin m, c a b k * Λ f₀ k) - eFlat,
      by rintro _ ⟨f, rfl⟩; linarith [hc a b f₀ hf₀ f.1 f.2]⟩
  have hc₀_le : ∀ a : A, ∀ b : B, ∀ f ∈ K,
      c₀ a b + ∑ k : Fin m, c a b k * Λ f k ≤ (⨆ j : J_ b, γᵢ j.1 f) + eFlat := fun a b f hf ↦ by
    have hle := ciInf_le (hbdd_c₀ a b) ⟨f, hf⟩; linarith
  have hle_c₀ : ∀ a : A, ∀ b : B, ∀ f ∈ K,
      (⨅ i : I_ a, γᵢ i.1 f) - eFlat ≤ c₀ a b + ∑ k : Fin m, c a b k * Λ f k := fun a b f hf ↦ by
    have hlow : (⨅ i : I_ a, γᵢ i.1 f) - ∑ k : Fin m, c a b k * Λ f k - eFlat ≤ c₀ a b :=
      le_ciInf fun f'' ↦ by linarith [hc a b f hf f''.1 f''.2]
    linarith
  have hbdd_B : ∀ a : A, ∀ f ∈ K,
      BddBelow (Set.range fun b : B ↦ c₀ a b + ∑ k : Fin m, c a b k * Λ f k) := fun a f hf ↦
    ⟨(⨅ i : I_ a, γᵢ i.1 f) - eFlat, by rintro _ ⟨b, rfl⟩; exact hle_c₀ a b f hf⟩
  have hinner_le : ∀ a : A, ∀ f ∈ K,
      (⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * Λ f k)) ≤ γ f + eFlat := fun a f hf ↦ by
    have h1 : (⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * Λ f k)) - eFlat ≤ γ f := by
      rw [hinf f hf]
      refine le_ciInf fun b ↦ ?_
      have hle_b := ciInf_le (hbdd_B a f hf) b; linarith [hc₀_le a b f hf]
    linarith
  have hbdd_A : ∀ f ∈ K,
      BddAbove (Set.range fun a : A ↦ ⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * Λ f k)) :=
    fun f hf ↦ ⟨γ f + eFlat, by rintro _ ⟨a, rfl⟩; exact hinner_le a f hf⟩
  have hpt : ∀ f ∈ K, dist (γ f) (supInfAffineFun c₀ c (Λ f)) ≤ eFlat := by
    intro f hf
    have hupper : supInfAffineFun c₀ c (Λ f) ≤ γ f + eFlat := by
      rw [supInfAffineFun_def]; exact ciSup_le fun a ↦ hinner_le a f hf
    have hlower : γ f ≤ eFlat + supInfAffineFun c₀ c (Λ f) := by
      rw [hsup f hf, supInfAffineFun_def]
      refine ciSup_le fun a ↦ ?_
      have hB_le : (⨅ i : I_ a, γᵢ i.1 f) - eFlat ≤
          ⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * Λ f k) :=
        le_ciInf fun b ↦ hle_c₀ a b f hf
      have hA_le := le_ciSup (hbdd_A f hf) a
      linarith
    rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
  exact ⟨c₀, c, fun f hf ↦ ⟨fun a ↦ hbdd_B a f hf, hbdd_A f hf⟩,
    (bddAbove_and_worstCaseError_le_iff hK_ne).mpr hpt⟩

/-- Mixed sup-inf-affine optimality theorem (Theorem 3): on any convex set `K`
containing `0` in a normed space `F`, if `γ` admits both a sup-inf and an inf-sup representation
in terms of bounded linear functionals `γᵢ : ι → StrongDual ℝ F` over `K` with nonempty bounded
inner sets and bounded outer representations, and `intrinsicError K Λ γ` is finite, then there
exists a sup-inf-affine functional `supInfAffineFun c₀ c` whose worst-case error on `K` is
bounded above by `intrinsicError K Λ γ`. -/
theorem optimal_supInfAffine_of_supInf_infSup {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {K : Set F} (hK : Convex ℝ K) (h0 : (0 : F) ∈ K) (Λ : F →ₗ[ℝ] (Fin m → ℝ))
    {ι A B : Type*} [Nonempty A] [Nonempty B]
    {γ : F → ℝ} {I_ : A → Set ι} {J_ : B → Set ι} {γᵢ : ι → StrongDual ℝ F}
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    (hI_ne : ∀ a : A, (I_ a).Nonempty)
    (hI_bdd : ∀ a : A, ∀ f ∈ K, BddBelow ((fun i ↦ γᵢ i f) '' I_ a))
    (hJ_ne : ∀ b : B, (J_ b).Nonempty)
    (hJ_bdd : ∀ b : B, ∀ f ∈ K, BddAbove ((fun j ↦ γᵢ j f) '' J_ b))
    (hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦ ⨅ i : I_ a, γᵢ i.1 f))
    (hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B ↦ ⨆ j : J_ b, γᵢ j.1 f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦ dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : A → B → ℝ) (c : A → B → Fin m → ℝ),
      (∀ f ∈ K,
        (∀ a : A, BddBelow (Set.range fun b : B ↦ c₀ a b + ∑ k : Fin m, c a b k * Λ f k)) ∧
        BddAbove (Set.range fun a : A ↦
          ⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * Λ f k))) ∧
      BddAbove ((fun f ↦ dist (γ f) (supInfAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ γ (supInfAffineFun c₀ c) ≤ intrinsicError K Λ γ :=
  optimal_supInfAffine_of_supInf_infSup_linear hK ⟨0, h0⟩ Λ
    (γᵢ := fun i ↦ (γᵢ i : F →ₗ[ℝ] ℝ)) hsup hinf hI_ne hI_bdd hJ_ne hJ_bdd hA_bdd hB_bdd hbdd_eb

end MixedSupInfTheorem

/-! ### 2. The `ℓ`-th largest functional and its variational forms (Section 2.2) -/

section KthLargest

/-- The `k`-th largest entry (0-indexed) of a finite real tuple `x : Fin d → ℝ`, defined by
sorting `x` in descending order via `Tuple.sortDesc`. -/
noncomputable def kthLargest {d : ℕ} (x : Fin d → ℝ) (k : Fin d) : ℝ :=
  x (Tuple.sortDesc x k)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».kthLargest`. -/
theorem kthLargest_def {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    kthLargest x k = x (Tuple.sortDesc x k) := by rfl

/-- `Papers.«arxiv-2512.20826».kthLargest x` is antitone (nonincreasing) in the rank index `k`. -/
theorem kthLargest_antitone {d : ℕ} (x : Fin d → ℝ) : Antitone (kthLargest x) :=
  Tuple.antitone_sortDesc x

/-- Sup-inf variational representation of the `ℓ`-th largest coordinate (1-indexed, `1 ≤ ℓ ≤ d`):
`x^\downarrow_ℓ = \sup_{|I| = ℓ} \inf_{i ∈ I} x_i`. -/
theorem kthLargest_eq_sup_inf {d ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) (x : Fin d → ℝ) :
    kthLargest x ⟨ℓ - 1, by omega⟩ =
      ⨆ I : {I : Finset (Fin d) // I.card = ℓ}, ⨅ i : I.1, x i.1 := by
  let k₀ : Fin d := ⟨ℓ - 1, by omega⟩
  let σ : Equiv.Perm (Fin d) := Tuple.sortDesc x
  let I₀ : Finset (Fin d) := (Finset.Iic k₀).map σ.toEmbedding
  have hI₀_card : I₀.card = ℓ := by simp only [I₀, Finset.card_map, Fin.card_Iic, k₀]; omega
  have : Nonempty {I : Finset (Fin d) // I.card = ℓ} := ⟨⟨I₀, hI₀_card⟩⟩
  have h_le : kthLargest x k₀ ≤ ⨆ I : {I : Finset (Fin d) // I.card = ℓ}, ⨅ i : I.1, x i.1 := by
    have : Nonempty I₀ :=
      Finset.Nonempty.to_subtype (Finset.card_pos.mp (by rw [hI₀_card]; exact hℓ₁))
    have hmin_I₀ : kthLargest x k₀ ≤ ⨅ i : I₀, x i.1 := by
      refine le_ciInf fun ⟨i, hi⟩ ↦ ?_
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      exact Tuple.antitone_sortDesc x (Finset.mem_Iic.mp hj)
    have hbdd_sup : BddAbove (Set.range fun I : {I : Finset (Fin d) // I.card = ℓ} ↦
        ⨅ i : I.1, x i.1) := Set.Finite.bddAbove (Set.finite_range _)
    exact hmin_I₀.trans (le_ciSup hbdd_sup ⟨I₀, hI₀_card⟩)
  have h_ge : (⨆ I : {I : Finset (Fin d) // I.card = ℓ}, ⨅ i : I.1, x i.1) ≤ kthLargest x k₀ := by
    refine ciSup_le fun ⟨I, hI_card⟩ ↦ ?_
    let T₀ : Finset (Fin d) := (Finset.Ici k₀).map σ.toEmbedding
    have hT₀_card : T₀.card = d + 1 - ℓ := by
      simp only [T₀, Finset.card_map, Fin.card_Ici, k₀]; omega
    have hcard_lt : (Finset.univ : Finset (Fin d)).card < I.card + T₀.card := by
      rw [Finset.card_univ, Fintype.card_fin, hI_card, hT₀_card]; omega
    obtain ⟨i, hi_inter⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ I) (Finset.subset_univ T₀) hcard_lt
    obtain ⟨hi_I, hi_T₀⟩ := Finset.mem_inter.mp hi_inter
    rcases Finset.mem_map.mp hi_T₀ with ⟨j, hj, rfl⟩
    have hbdd_I : BddBelow (Set.range fun r : I ↦ x r.1) := Set.Finite.bddBelow (Set.finite_range _)
    exact (ciInf_le hbdd_I ⟨σ j, hi_I⟩).trans
      (Tuple.antitone_sortDesc x (Finset.mem_Ici.mp hj))
  exact le_antisymm h_le h_ge

/-- Inf-sup variational representation of the `ℓ`-th largest coordinate (1-indexed, `1 ≤ ℓ ≤ d`):
`x^\downarrow_ℓ = \inf_{|J| = d + 1 - ℓ} \sup_{j ∈ J} x_j`. -/
theorem kthLargest_eq_inf_sup {d ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓd : ℓ ≤ d) (x : Fin d → ℝ) :
    kthLargest x ⟨ℓ - 1, by omega⟩ =
      ⨅ J : {J : Finset (Fin d) // J.card = d + 1 - ℓ}, ⨆ j : J.1, x j.1 := by
  let k₀ : Fin d := ⟨ℓ - 1, by omega⟩
  let σ : Equiv.Perm (Fin d) := Tuple.sortDesc x
  let J₀ : Finset (Fin d) := (Finset.Ici k₀).map σ.toEmbedding
  have hJ₀_card : J₀.card = d + 1 - ℓ := by
    simp only [J₀, Finset.card_map, Fin.card_Ici, k₀]; omega
  have : Nonempty {J : Finset (Fin d) // J.card = d + 1 - ℓ} := ⟨⟨J₀, hJ₀_card⟩⟩
  have h_ge : (⨅ J : {J : Finset (Fin d) // J.card = d + 1 - ℓ}, ⨆ j : J.1, x j.1) ≤
      kthLargest x k₀ := by
    have : Nonempty J₀ :=
      Finset.Nonempty.to_subtype (Finset.card_pos.mp (by rw [hJ₀_card]; omega))
    have hmax_J₀ : (⨆ j : J₀, x j.1) ≤ kthLargest x k₀ := by
      refine ciSup_le fun ⟨j, hj⟩ ↦ ?_
      rcases Finset.mem_map.mp hj with ⟨r, hr, rfl⟩
      exact Tuple.antitone_sortDesc x (Finset.mem_Ici.mp hr)
    have hbdd_inf : BddBelow (Set.range fun J : {J : Finset (Fin d) // J.card = d + 1 - ℓ} ↦
        ⨆ j : J.1, x j.1) := Set.Finite.bddBelow (Set.finite_range _)
    exact (ciInf_le hbdd_inf ⟨J₀, hJ₀_card⟩).trans hmax_J₀
  have h_le : kthLargest x k₀ ≤
      ⨅ J : {J : Finset (Fin d) // J.card = d + 1 - ℓ}, ⨆ j : J.1, x j.1 := by
    refine le_ciInf fun ⟨J, hJ_card⟩ ↦ ?_
    let S₀ : Finset (Fin d) := (Finset.Iic k₀).map σ.toEmbedding
    have hS₀_card : S₀.card = ℓ := by simp only [S₀, Finset.card_map, Fin.card_Iic, k₀]; omega
    have hcard_lt : (Finset.univ : Finset (Fin d)).card < S₀.card + J.card := by
      rw [Finset.card_univ, Fintype.card_fin, hS₀_card, hJ_card]; omega
    obtain ⟨j, hj_inter⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ S₀) (Finset.subset_univ J) hcard_lt
    obtain ⟨hj_S₀, hj_J⟩ := Finset.mem_inter.mp hj_inter
    rcases Finset.mem_map.mp hj_S₀ with ⟨r, hr, rfl⟩
    have hbdd_J : BddAbove (Set.range fun s : J ↦ x s.1) := Set.Finite.bddAbove (Set.finite_range _)
    exact (Tuple.antitone_sortDesc x (Finset.mem_Iic.mp hr)).trans
      (le_ciSup hbdd_J ⟨σ r, hj_J⟩)
  exact le_antisymm h_le h_ge

/-- Optimal sup-inf-affine estimation for the `ℓ`-th largest value (`1 ≤ ℓ ≤ d`) of a finite
family of bounded linear functionals `γᵢ : Fin d → StrongDual ℝ F` over a convex set `K`
containing `0`, deduced from `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_supInf_infSup`. -/
theorem optimal_supInfAffine_for_kthLargest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m d ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓd : ℓ ≤ d)
    {K : Set F} (hK : Convex ℝ K) (h0 : (0 : F) ∈ K)
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) (γᵢ : Fin d → StrongDual ℝ F)
    (hbdd_eb : BddAbove ((fun p : F × F ↦
      dist (kthLargest (fun i ↦ γᵢ i p.1) ⟨ℓ - 1, by omega⟩)
        (kthLargest (fun i ↦ γᵢ i p.2) ⟨ℓ - 1, by omega⟩) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : {I : Finset (Fin d) // I.card = ℓ} →
        {J : Finset (Fin d) // J.card = d + 1 - ℓ} → ℝ)
      (c : {I : Finset (Fin d) // I.card = ℓ} →
        {J : Finset (Fin d) // J.card = d + 1 - ℓ} → Fin m → ℝ),
      (∀ f ∈ K,
        (∀ a : {I : Finset (Fin d) // I.card = ℓ}, BddBelow (Set.range fun
            b : {J : Finset (Fin d) // J.card = d + 1 - ℓ} ↦
          c₀ a b + ∑ k : Fin m, c a b k * Λ f k)) ∧
        BddAbove (Set.range fun a : {I : Finset (Fin d) // I.card = ℓ} ↦
          ⨅ b : {J : Finset (Fin d) // J.card = d + 1 - ℓ},
            (c₀ a b + ∑ k : Fin m, c a b k * Λ f k))) ∧
      BddAbove ((fun f ↦ dist (kthLargest (fun i ↦ γᵢ i f) ⟨ℓ - 1, by omega⟩)
          (supInfAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ (fun f ↦ kthLargest (fun i ↦ γᵢ i f) ⟨ℓ - 1, by omega⟩)
        (supInfAffineFun c₀ c) ≤
          intrinsicError K Λ (fun f ↦ kthLargest (fun i ↦ γᵢ i f) ⟨ℓ - 1, by omega⟩) := by
  let k₀ : Fin d := ⟨ℓ - 1, by omega⟩
  let I₀ : Finset (Fin d) := (Finset.Iic k₀).map (Equiv.refl (Fin d)).toEmbedding
  let J₀ : Finset (Fin d) := (Finset.Ici k₀).map (Equiv.refl (Fin d)).toEmbedding
  have : Nonempty {I : Finset (Fin d) // I.card = ℓ} :=
    ⟨⟨I₀, by simp only [I₀, Finset.card_map, Fin.card_Iic, k₀]; omega⟩⟩
  have : Nonempty {J : Finset (Fin d) // J.card = d + 1 - ℓ} :=
    ⟨⟨J₀, by simp only [J₀, Finset.card_map, Fin.card_Ici, k₀]; omega⟩⟩
  let I_ : {I : Finset (Fin d) // I.card = ℓ} → Set (Fin d) := fun I ↦ (I.1 : Set (Fin d))
  let J_ : {J : Finset (Fin d) // J.card = d + 1 - ℓ} → Set (Fin d) := fun J ↦ (J.1 : Set (Fin d))
  exact optimal_supInfAffine_of_supInf_infSup hK h0 Λ (I_ := I_) (J_ := J_) (γᵢ := γᵢ)
    (fun f _ ↦ kthLargest_eq_sup_inf hℓ₁ hℓd fun i ↦ γᵢ i f)
    (fun f _ ↦ kthLargest_eq_inf_sup hℓ₁ hℓd fun i ↦ γᵢ i f)
    (fun a ↦ Finset.card_pos.mp (by rw [a.2]; exact hℓ₁))
    (fun a _ _ ↦ Set.Finite.bddBelow ((Finset.finite_toSet a.1).image _))
    (fun b ↦ Finset.card_pos.mp (by rw [b.2]; omega))
    (fun b _ _ ↦ Set.Finite.bddAbove ((Finset.finite_toSet b.1).image _))
    (fun _ _ ↦ Set.Finite.bddAbove (Set.finite_range _))
    (fun _ _ ↦ Set.Finite.bddBelow (Set.finite_range _))
    hbdd_eb

end KthLargest

/-! ### 3. Difference of suprema of linear functionals (Section 2.2) -/

section DifferenceOfSuprema

private lemma iInf_const_sub_eq {ι : Type*} [Nonempty ι] (c : ℝ) {b : ι → ℝ}
    (hb : BddAbove (Set.range b)) :
    (⨅ j : ι, (c - b j)) = c - ⨆ j : ι, b j := by
  have hbdd : BddBelow (Set.range fun j : ι ↦ c - b j) :=
    ⟨c - ⨆ j : ι, b j, by rintro _ ⟨j, rfl⟩; exact sub_le_sub_left (le_ciSup hb j) c⟩
  refine eq_of_forall_le_iff fun r ↦ ?_
  rw [le_ciInf_iff hbdd, forall_congr' fun _ ↦ le_sub_comm, ← ciSup_le_iff hb, le_sub_comm]

private lemma iSup_sub_const_eq {ι : Type*} [Nonempty ι] {a : ι → ℝ}
    (ha : BddAbove (Set.range a)) (c : ℝ) :
    (⨆ i : ι, (a i - c)) = (⨆ i : ι, a i) - c := by
  have hbdd : BddAbove (Set.range fun i : ι ↦ a i - c) :=
    ⟨(⨆ i : ι, a i) - c, by rintro _ ⟨i, rfl⟩; exact sub_le_sub_right (le_ciSup ha i) c⟩
  refine eq_of_forall_ge_iff fun r ↦ ?_
  rw [ciSup_le_iff hbdd, forall_congr' fun _ ↦ sub_le_iff_le_add,
    ← ciSup_le_iff ha, sub_le_iff_le_add]

/-- Sup-inf representation of the difference of two bounded real suprema over nonempty index
types: `(⨆ i, a i) - (⨆ j, b j) = ⨆ i, ⨅ j, (a i - b j)`. -/
theorem iSup_sub_iSup_eq_sup_inf {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    {a : ι₁ → ℝ} {b : ι₂ → ℝ} (ha : BddAbove (Set.range a)) (hb : BddAbove (Set.range b)) :
    (⨆ i : ι₁, a i) - (⨆ j : ι₂, b j) = ⨆ i : ι₁, ⨅ j : ι₂, (a i - b j) := by
  have hinner : (fun i : ι₁ ↦ ⨅ j : ι₂, (a i - b j)) = fun i : ι₁ ↦ a i - ⨆ j : ι₂, b j :=
    funext fun i ↦ iInf_const_sub_eq (a i) hb
  rw [hinner, iSup_sub_const_eq ha]

/-- Inf-sup representation of the difference of two bounded real suprema over nonempty index
types: `(⨆ i, a i) - (⨆ j, b j) = ⨅ j, ⨆ i, (a i - b j)`. -/
theorem iSup_sub_iSup_eq_inf_sup {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    {a : ι₁ → ℝ} {b : ι₂ → ℝ} (ha : BddAbove (Set.range a)) (hb : BddAbove (Set.range b)) :
    (⨆ i : ι₁, a i) - (⨆ j : ι₂, b j) = ⨅ j : ι₂, ⨆ i : ι₁, (a i - b j) := by
  have hinner : (fun j : ι₂ ↦ ⨆ i : ι₁, (a i - b j)) = fun j : ι₂ ↦ (⨆ i : ι₁, a i) - b j :=
    funext fun j ↦ iSup_sub_const_eq ha (b j)
  rw [hinner, iInf_const_sub_eq _ hb]

/-- Optimal sup-inf-affine estimation for the difference `(⨆ i, μᵢ i f) - ⨆ j, νⱼ j f` of two
sup-linear functionals over a convex set `K` containing `0`, deduced from
`Papers.«arxiv-2512.20826».optimal_supInfAffine_of_supInf_infSup`. -/
theorem optimal_supInfAffine_of_sub_supLinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {K : Set F} (hK : Convex ℝ K) (h0 : (0 : F) ∈ K) (Λ : F →ₗ[ℝ] (Fin m → ℝ))
    {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (μᵢ : ι₁ → StrongDual ℝ F) (νⱼ : ι₂ → StrongDual ℝ F)
    (hμ_bdd : ∀ f ∈ K, BddAbove (Set.range fun i : ι₁ ↦ μᵢ i f))
    (hν_bdd : ∀ f ∈ K, BddAbove (Set.range fun j : ι₂ ↦ νⱼ j f))
    (hbdd_eb : BddAbove ((fun p : F × F ↦
      dist ((⨆ i : ι₁, μᵢ i p.1) - ⨆ j : ι₂, νⱼ j p.1)
        ((⨆ i : ι₁, μᵢ i p.2) - ⨆ j : ι₂, νⱼ j p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : ι₁ → ι₂ → ℝ) (c : ι₁ → ι₂ → Fin m → ℝ),
      (∀ f ∈ K,
        (∀ a : ι₁, BddBelow (Set.range fun b : ι₂ ↦ c₀ a b + ∑ k : Fin m, c a b k * Λ f k)) ∧
        BddAbove (Set.range fun a : ι₁ ↦
          ⨅ b : ι₂, (c₀ a b + ∑ k : Fin m, c a b k * Λ f k))) ∧
      BddAbove ((fun f ↦ dist ((⨆ i : ι₁, μᵢ i f) - ⨆ j : ι₂, νⱼ j f)
          (supInfAffineFun c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ (fun f ↦ (⨆ i : ι₁, μᵢ i f) - ⨆ j : ι₂, νⱼ j f)
        (supInfAffineFun c₀ c) ≤
          intrinsicError K Λ (fun f ↦ (⨆ i : ι₁, μᵢ i f) - ⨆ j : ι₂, νⱼ j f) := by
  let I_ : ι₁ → Set (ι₁ × ι₂) := fun i ↦ {p | p.1 = i}
  let J_ : ι₂ → Set (ι₁ × ι₂) := fun j ↦ {p | p.2 = j}
  let γᵢ : (ι₁ × ι₂) → StrongDual ℝ F := fun p ↦ μᵢ p.1 - νⱼ p.2
  let eI : ∀ i : ι₁, ι₂ ≃ I_ i := fun i ↦
    { toFun := fun j ↦ ⟨(i, j), rfl⟩, invFun := fun p ↦ p.1.2,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl }
  let eJ : ∀ j : ι₂, ι₁ ≃ J_ j := fun j ↦
    { toFun := fun i ↦ ⟨(i, j), rfl⟩, invFun := fun p ↦ p.1.1,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl }
  have hI_eq : ∀ i : ι₁, ∀ f : F, (⨅ p : I_ i, γᵢ p.1 f) = ⨅ j : ι₂, (μᵢ i f - νⱼ j f) :=
    fun i f ↦ ((eI i).iInf_congr fun j ↦ by simp [γᵢ, eI]).symm
  have hJ_eq : ∀ j : ι₂, ∀ f : F, (⨆ p : J_ j, γᵢ p.1 f) = ⨆ i : ι₁, (μᵢ i f - νⱼ j f) :=
    fun j f ↦ ((eJ j).iSup_congr fun i ↦ by simp [γᵢ, eJ]).symm
  have hI_bdd : ∀ i : ι₁, ∀ f ∈ K, BddBelow ((fun p ↦ γᵢ p f) '' I_ i) := fun i f hf ↦
    ⟨μᵢ i f - ⨆ j : ι₂, νⱼ j f, by
      rintro _ ⟨⟨i', j⟩, hp, rfl⟩; obtain rfl := hp
      exact sub_le_sub_left (le_ciSup (hν_bdd f hf) j) _⟩
  have hJ_bdd : ∀ j : ι₂, ∀ f ∈ K, BddAbove ((fun p ↦ γᵢ p f) '' J_ j) := fun j f hf ↦
    ⟨(⨆ i : ι₁, μᵢ i f) - νⱼ j f, by
      rintro _ ⟨⟨i, j'⟩, hp, rfl⟩; obtain rfl := hp
      exact sub_le_sub_right (le_ciSup (hμ_bdd f hf) i) _⟩
  have hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun i : ι₁ ↦ ⨅ p : I_ i, γᵢ p.1 f) := fun f hf ↦
    ⟨(⨆ i : ι₁, μᵢ i f) - ⨆ j : ι₂, νⱼ j f, by
      rintro _ ⟨i, rfl⟩; dsimp only
      rw [hI_eq i f, iInf_const_sub_eq (μᵢ i f) (hν_bdd f hf)]
      exact sub_le_sub_right (le_ciSup (hμ_bdd f hf) i) _⟩
  have hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun j : ι₂ ↦ ⨆ p : J_ j, γᵢ p.1 f) := fun f hf ↦
    ⟨(⨆ i : ι₁, μᵢ i f) - ⨆ j : ι₂, νⱼ j f, by
      rintro _ ⟨j, rfl⟩; dsimp only
      rw [hJ_eq j f, iSup_sub_const_eq (hμ_bdd f hf) (νⱼ j f)]
      exact sub_le_sub_left (le_ciSup (hν_bdd f hf) j) _⟩
  exact optimal_supInfAffine_of_supInf_infSup hK h0 Λ
    (fun f hf ↦ (iSup_sub_iSup_eq_sup_inf (hμ_bdd f hf) (hν_bdd f hf)).trans
      (iSup_congr fun i ↦ (hI_eq i f).symm))
    (fun f hf ↦ (iSup_sub_iSup_eq_inf_sup (hμ_bdd f hf) (hν_bdd f hf)).trans
      (iInf_congr fun j ↦ (hJ_eq j f).symm))
    (fun i ↦ let ⟨j⟩ := ‹Nonempty ι₂›; ⟨(i, j), rfl⟩) hI_bdd
    (fun j ↦ let ⟨i⟩ := ‹Nonempty ι₁›; ⟨(i, j), rfl⟩) hJ_bdd hA_bdd hB_bdd hbdd_eb

end DifferenceOfSuprema

/-! ### 4. Optimal sup-inf-affine estimation with inaccurate observations (Section 2.3) -/

section InaccurateMixedSupInf

/-- Section 2.3 extension of `Papers.«arxiv-2512.20826».optimal_supInfAffine_of_supInf_infSup` to
inaccurate linear observations `inexactObs Λ (f, e) = Λ f + e` over the product model
`K ×ˢ E`, where `E ⊆ ℝ^m` is a convex error set containing `0`. -/
theorem inexact_optimal_supInfAffine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {K : Set F} (hK : Convex ℝ K) (h0K : (0 : F) ∈ K)
    {E : Set (Fin m → ℝ)} (hE : Convex ℝ E) (h0E : (0 : Fin m → ℝ) ∈ E)
    (Λ : F →ₗ[ℝ] (Fin m → ℝ)) {ι A B : Type*} [Nonempty A] [Nonempty B]
    {γ : F → ℝ} {I_ : A → Set ι} {J_ : B → Set ι} {γᵢ : ι → StrongDual ℝ F}
    (hsup : ∀ f ∈ K, γ f = ⨆ a : A, ⨅ i : I_ a, γᵢ i.1 f)
    (hinf : ∀ f ∈ K, γ f = ⨅ b : B, ⨆ j : J_ b, γᵢ j.1 f)
    (hI_ne : ∀ a : A, (I_ a).Nonempty)
    (hI_bdd : ∀ a : A, ∀ f ∈ K, BddBelow ((fun i ↦ γᵢ i f) '' I_ a))
    (hJ_ne : ∀ b : B, (J_ b).Nonempty)
    (hJ_bdd : ∀ b : B, ∀ f ∈ K, BddAbove ((fun j ↦ γᵢ j f) '' J_ b))
    (hA_bdd : ∀ f ∈ K, BddAbove (Set.range fun a : A ↦ ⨅ i : I_ a, γᵢ i.1 f))
    (hB_bdd : ∀ f ∈ K, BddBelow (Set.range fun b : B ↦ ⨆ j : J_ b, γᵢ j.1 f))
    (hbdd_eb : BddAbove ((fun p : (F × (Fin m → ℝ)) × (F × (Fin m → ℝ)) ↦
      dist (γ p.1.1) (γ p.2.1) / 2) '' sameObsPairs (K ×ˢ E) (inexactObs Λ))) :
    ∃ (c₀ : A → B → ℝ) (c : A → B → Fin m → ℝ),
      (∀ r ∈ K ×ˢ E,
        (∀ a : A, BddBelow (Set.range fun b : B ↦
          c₀ a b + ∑ k : Fin m, c a b k * inexactObs Λ r k)) ∧
        BddAbove (Set.range fun a : A ↦
          ⨅ b : B, (c₀ a b + ∑ k : Fin m, c a b k * inexactObs Λ r k))) ∧
      BddAbove ((fun r : F × (Fin m → ℝ) ↦
          dist (γ r.1) (supInfAffineFun c₀ c (inexactObs Λ r))) '' (K ×ˢ E)) ∧
      worstCaseError (K ×ˢ E) (inexactObs Λ) (fun r ↦ γ r.1) (supInfAffineFun c₀ c) ≤
        intrinsicError (K ×ˢ E) (inexactObs Λ) (fun r ↦ γ r.1) := by
  let γ'ᵢ : ι → StrongDual ℝ (F × (Fin m → ℝ)) :=
    fun i ↦ (γᵢ i).comp (ContinuousLinearMap.fst ℝ F (Fin m → ℝ))
  exact optimal_supInfAffine_of_supInf_infSup (hK.prod hE) (Set.mk_mem_prod h0K h0E)
    (inexactObs Λ) (γᵢ := γ'ᵢ)
    (fun r hr ↦ hsup r.1 hr.1) (fun r hr ↦ hinf r.1 hr.1)
    hI_ne (fun a r hr ↦ hI_bdd a r.1 hr.1)
    hJ_ne (fun b r hr ↦ hJ_bdd b r.1 hr.1)
    (fun r hr ↦ hA_bdd r.1 hr.1) (fun r hr ↦ hB_bdd r.1 hr.1) hbdd_eb

end InaccurateMixedSupInf

/-! ### 5. Unconditional non-degenerate joint-hypothesis witness -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for `kthLargest` median estimation
(`d = 3`, `ℓ = 2`) on `K = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 3)` with observation
`Λ f = fun _ ↦ f 0`, proving `0 < intrinsicError K Λ γ` and instantiating
`Papers.«arxiv-2512.20826».optimal_supInfAffine_for_kthLargest`. -/
theorem mixedSupInf_kthLargest_nonvacuity_witness :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    let Λ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun f _ ↦ f 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let γᵢ : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    let γ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun f ↦ kthLargest (fun i ↦ γᵢ i f) ⟨2 - 1, by omega⟩
    Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ K ∧
      BddAbove ((fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) ∧
      0 < intrinsicError K Λ γ ∧
      ∃ (c₀ : {I : Finset (Fin 3) // I.card = 2} →
          {J : Finset (Fin 3) // J.card = 3 + 1 - 2} → ℝ)
        (c : {I : Finset (Fin 3) // I.card = 2} →
          {J : Finset (Fin 3) // J.card = 3 + 1 - 2} → Fin 1 → ℝ),
        (∀ f ∈ K,
          (∀ a : {I : Finset (Fin 3) // I.card = 2}, BddBelow (Set.range fun
              b : {J : Finset (Fin 3) // J.card = 3 + 1 - 2} ↦
            c₀ a b + ∑ k : Fin 1, c a b k * Λ f k)) ∧
          BddAbove (Set.range fun a : {I : Finset (Fin 3) // I.card = 2} ↦
            ⨅ b : {J : Finset (Fin 3) // J.card = 3 + 1 - 2},
              (c₀ a b + ∑ k : Fin 1, c a b k * Λ f k))) ∧
        BddAbove ((fun f ↦ dist (γ f) (supInfAffineFun c₀ c (Λ f))) '' K) ∧
        worstCaseError K Λ γ (supInfAffineFun c₀ c) ≤ intrinsicError K Λ γ := by
  intro K Λ γᵢ γ
  have hK : Convex ℝ K := convex_closedBall 0 1
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K := Metric.mem_closedBall_self zero_le_one
  have hnorm_triple : ∀ a b c : ℝ,
      ‖WithLp.toLp 2 ![a, b, c]‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
  have hcoord : ∀ f ∈ K, ∀ i : Fin 3, |f i| ≤ 1 := fun f hf i ↦
    (PiLp.norm_apply_le f i).trans (mem_closedBall_zero_iff.mp hf)
  have hγ_abs : ∀ f ∈ K, |γ f| ≤ 1 := fun f hf ↦ hcoord f hf _
  have hbdd_eb : BddAbove ((fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      dist (γ p.1) (γ p.2) / 2) '' sameObsPairs K Λ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
    obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
    dsimp only; rw [Real.dist_eq]
    linarith [abs_sub (γ f') (γ f''), hγ_abs f' hf', hγ_abs f'' hf'']
  let fPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2]
  let fNeg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(1 / 2)]
  have hfPos : fPos ∈ K :=
    mem_closedBall_zero_iff.mpr (by rw [hnorm_triple]; exact Real.sqrt_le_one.mpr (by norm_num))
  have hfNeg : fNeg ∈ K :=
    mem_closedBall_zero_iff.mpr (by rw [hnorm_triple]; exact Real.sqrt_le_one.mpr (by norm_num))
  let I₀ : {I : Finset (Fin 3) // I.card = 2} := ⟨{1, 2}, by decide⟩
  have : Nonempty I₀.1 :=
    Finset.Nonempty.to_subtype (Finset.card_pos.mp (by rw [I₀.2]; omega))
  have hγPos_ge : (1 / 2 : ℝ) ≤ γ fPos := by
    dsimp only [γ]
    rw [kthLargest_eq_sup_inf (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)]
    have hbdd_sup : BddAbove (Set.range fun I : {I : Finset (Fin 3) // I.card = 2} ↦
        ⨅ i : I.1, γᵢ i.1 fPos) := Set.Finite.bddAbove (Set.finite_range _)
    have hmin : (1 / 2 : ℝ) ≤ ⨅ i : I₀.1, γᵢ i.1 fPos := by
      refine le_ciInf fun ⟨i, hi⟩ ↦ ?_
      rcases (by simpa [I₀] using hi : i = 1 ∨ i = 2) with rfl | rfl <;> simp [γᵢ, fPos]
    exact hmin.trans (le_ciSup hbdd_sup I₀)
  have hγNeg_le : γ fNeg ≤ -(1 / 2 : ℝ) := by
    dsimp only [γ]
    rw [kthLargest_eq_inf_sup (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)]
    have hmax : (⨆ j : I₀.1, γᵢ j.1 fNeg) ≤ -(1 / 2 : ℝ) := by
      refine ciSup_le fun ⟨j, hj⟩ ↦ ?_
      rcases (by simpa [I₀] using hj : j = 1 ∨ j = 2) with rfl | rfl <;> simp [γᵢ, fNeg]
    exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) I₀).trans hmax
  have heb_pos : 0 < intrinsicError K Λ γ := by
    have hle := dist_div_two_le_intrinsicError hbdd_eb hfPos hfNeg rfl
    rw [Real.dist_eq] at hle
    have habs : (1 : ℝ) ≤ |γ fPos - γ fNeg| := le_trans (by linarith) (le_abs_self _)
    linarith
  exact ⟨hK, h0, hbdd_eb, heb_pos,
    optimal_supInfAffine_for_kthLargest (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) hK h0 Λ γᵢ hbdd_eb⟩

end NonVacuityWitness

end Papers.arxiv_2512_20826

end
