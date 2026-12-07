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

/-!
# Finite-Codimensional Hahn--Banach Infimum Extension (`arxiv-2512.20826`)

Formalization of Section 2.2 (Lemma 2) of `arXiv:2512.20826v1`: the finite-codimensional
dominated extension theorem for an infimum of linear functionals under pointwise boundedness
below (or finiteness of the index set), together with concrete counterexamples in `ℝ` and `EReal`
showing that boundedness below outside the kernel subspace is necessary for infinite index sets.

## Main declarations

* `Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear`: finite-codimensional dominated
  extension for an infimum of linear functionals (Lemma 2) assuming pointwise boundedness
  below on `V`.
* `Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear_finite`: finite-index
  specialization of `Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear`.
* `Papers.«arxiv-2512.20826».lemHB_counterexample`,
  `Papers.«arxiv-2512.20826».lemHB_counterexample_ereal`: explicit counterexamples in `ℝ` and
  `EReal` showing that Lemma 2 fails on infinite index sets without boundedness below
  outside the kernel subspace.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 2.2 (Lemma 2, lines 591--648):
  `Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear`,
  `Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear_finite`,
  `Papers.«arxiv-2512.20826».lemHB_counterexample`,
  `Papers.«arxiv-2512.20826».lemHB_counterexample_ereal`.

## Formalization Notes

In `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`, lines 591--648),
Lemma 2 states the finite-codimensional infimum extension over an arbitrary index set `I`
without assuming that `\inf_{i ∈ I} \mu_i(v)` is bounded below on `V` (or that `I` is finite).
On an infinite index set `I`, `\inf_{i ∈ I} \mu_i(v)` can be finite everywhere on
`U = \ker \eta_1 \cap \cdots \cap \ker \eta_m` while `\inf_{i ∈ I} (\mu_i(u') + \mu_i(w)) = -\infty`
off `U`, yielding an unbounded right-hand side `+\infty` in the `m = 1` separation step and
precluding the existence of finite scalars `c_1, \dots, c_m ∈ ℝ`. Taking `V = ℝ × ℝ`, `m = 1`,
`\eta_1(x, y) = y`, `I = ℕ`, `\mu_n(x, y) = x / (n + 1) - n y`, and `\rho = 0` gives
`\inf_n \mu_n(x, 0) = \min(x, 0) ≤ 0` on `U = ℝ × {0}`, yet
`\inf_n \mu_n(N(N + 1), -1) ≥ N` for every `N : ℕ`, refuting the conclusion in both `ℝ` and `EReal`
(`Papers.«arxiv-2512.20826».lemHB_counterexample` and
`Papers.«arxiv-2512.20826».lemHB_counterexample_ereal`). Adding pointwise `BddBelow` on `V` (or
`[Finite ι]`) repairs Lemma 2
(`Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear` and
`Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear_finite`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2512_20826

section HahnBanachInfimum

private lemma exists_coeff_iInf_add_le_sublinear_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Nonempty ι] (η : V →ₗ[ℝ] ℝ) (μ : ι → V →ₗ[ℝ] ℝ) (ρ : V → ℝ)
    (hρ_hom : ∀ t : ℝ, 0 < t → ∀ v : V, ρ (t • v) = t * ρ v)
    (hρ_add : ∀ v₁ v₂ : V, ρ (v₁ + v₂) ≤ ρ v₁ + ρ v₂)
    (hbdd : ∀ v : V, BddBelow (Set.range fun i : ι ↦ μ i v))
    (hU : ∀ u : V, η u = 0 → (⨅ i : ι, μ i u) ≤ ρ u) :
    ∃ c : ℝ, ∀ v : V, (⨅ i : ι, μ i v) + c * η v ≤ ρ v := by
  by_cases hη0 : ∀ v : V, η v = 0
  · refine ⟨0, fun v ↦ ?_⟩
    simpa [hη0 v] using hU v (hη0 v)
  · push Not at hη0
    obtain ⟨v₀, hv₀⟩ := hη0
    let w : V := (η v₀)⁻¹ • v₀
    have hw : η w = 1 := by
      simp only [w, map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hv₀
    let φ : V → ℝ := fun v ↦ ⨅ i : ι, μ i v
    have hφ_smul : ∀ t : ℝ, 0 ≤ t → ∀ v : V, φ (t • v) = t * φ v := fun t ht v ↦ by
      simp only [φ]
      have hlin : (fun i : ι ↦ μ i (t • v)) = fun i : ι ↦ t * μ i v := by
        ext i; simp [map_smul, smul_eq_mul]
      rw [hlin, ← Real.mul_iInf_of_nonneg ht]
    have hφ_super : ∀ v₁ v₂ : V, φ v₁ + φ v₂ ≤ φ (v₁ + v₂) := fun v₁ v₂ ↦ by
      refine le_ciInf fun i ↦ ?_
      have h1 : φ v₁ ≤ μ i v₁ := ciInf_le (hbdd v₁) i
      have h2 : φ v₂ ≤ μ i v₂ := ciInf_le (hbdd v₂) i
      rw [map_add]
      linarith
    have hsep : ∀ u' u'' : LinearMap.ker η,
        φ (u''.1 - w) - ρ (u''.1 - w) ≤ ρ (u'.1 + w) - φ (u'.1 + w) := by
      intro u' u''
      have hker : η (u''.1 + u'.1) = 0 := by
        rw [map_add, LinearMap.mem_ker.mp u''.2, LinearMap.mem_ker.mp u'.2, add_zero]
      have hsum_eq : (u''.1 - w) + (u'.1 + w) = u''.1 + u'.1 := by abel
      have hle1 : φ (u''.1 - w) + φ (u'.1 + w) ≤ φ (u''.1 + u'.1) :=
        hsum_eq ▸ hφ_super (u''.1 - w) (u'.1 + w)
      have hle2 : φ (u''.1 + u'.1) ≤ ρ (u''.1 + u'.1) := hU (u''.1 + u'.1) hker
      have hle3 : ρ (u''.1 + u'.1) ≤ ρ (u''.1 - w) + ρ (u'.1 + w) :=
        hsum_eq ▸ hρ_add (u''.1 - w) (u'.1 + w)
      linarith
    let A : Set ℝ := Set.range fun u'' : LinearMap.ker η ↦ φ (u''.1 - w) - ρ (u''.1 - w)
    have hA_ne : A.Nonempty := ⟨φ (0 - w) - ρ (0 - w), ⟨0, rfl⟩⟩
    have hA_bdd : BddAbove A := by
      refine ⟨ρ (0 + w) - φ (0 + w), ?_⟩
      rintro _ ⟨u'', rfl⟩
      exact hsep 0 u''
    let c : ℝ := sSup A
    have hc_lower : ∀ u'' : LinearMap.ker η, φ (u''.1 - w) - ρ (u''.1 - w) ≤ c :=
      fun u'' ↦ le_csSup hA_bdd ⟨u'', rfl⟩
    have hc_upper : ∀ u' : LinearMap.ker η, c ≤ ρ (u'.1 + w) - φ (u'.1 + w) := by
      intro u'
      refine csSup_le hA_ne ?_
      rintro _ ⟨u'', rfl⟩
      exact hsep u' u''
    refine ⟨c, fun v ↦ ?_⟩
    rcases lt_trichotomy (η v) 0 with hlt | heq | hgt
    · let t : ℝ := -η v
      have ht_pos : 0 < t := neg_pos.mpr hlt
      let u'' : V := t⁻¹ • v + w
      have hu'' : u'' ∈ LinearMap.ker η := by
        rw [LinearMap.mem_ker]
        simp only [u'', map_add, map_smul, smul_eq_mul, hw]
        have hne : t ≠ 0 := ht_pos.ne'
        calc t⁻¹ * η v + 1 = t⁻¹ * (-t) + 1 := by simp [t]
          _ = 0 := by field_simp; ring
      have hv_eq : v = t • (u'' - w) := by
        simp only [u'', add_sub_cancel_right, smul_smul]
        rw [mul_inv_cancel₀ ht_pos.ne', one_smul]
      have hbase := hc_lower ⟨u'', hu''⟩
      have hscaled : t * (φ (u'' - w) - c) ≤ t * ρ (u'' - w) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      have hηv : η v = -t := by simp [t]
      calc φ v + c * η v
          = φ (t • (u'' - w)) - c * t := by rw [hηv, hv_eq]; ring
        _ = t * (φ (u'' - w) - c) := by rw [hφ_smul t ht_pos.le (u'' - w)]; ring
        _ ≤ t * ρ (u'' - w) := hscaled
        _ = ρ (t • (u'' - w)) := (hρ_hom t ht_pos (u'' - w)).symm
        _ = ρ v := by rw [← hv_eq]
    · simpa [heq] using hU v heq
    · let t : ℝ := η v
      let u' : V := t⁻¹ • v - w
      have hu' : u' ∈ LinearMap.ker η := by
        rw [LinearMap.mem_ker]
        simp only [u', map_sub, map_smul, smul_eq_mul, hw]
        rw [inv_mul_cancel₀ hgt.ne', sub_self]
      have hv_eq : v = t • (u' + w) := by
        simp only [u', sub_add_cancel, smul_smul]
        rw [mul_inv_cancel₀ hgt.ne', one_smul]
      have hbase := hc_upper ⟨u', hu'⟩
      have hscaled : t * (φ (u' + w) + c) ≤ t * ρ (u' + w) :=
        mul_le_mul_of_nonneg_left (by linarith) hgt.le
      have hηv : η v = t := rfl
      calc φ v + c * η v
          = φ (t • (u' + w)) + c * t := by rw [hηv, hv_eq]
        _ = t * (φ (u' + w) + c) := by rw [hφ_smul t hgt.le (u' + w)]; ring
        _ ≤ t * ρ (u' + w) := hscaled
        _ = ρ (t • (u' + w)) := (hρ_hom t hgt (u' + w)).symm
        _ = ρ v := by rw [← hv_eq]

private lemma exists_coeff_iInf_add_le_sublinear_nonempty {V : Type*} [AddCommGroup V]
    [Module ℝ V] {ι : Type*} [Nonempty ι] (μ : ι → V →ₗ[ℝ] ℝ)
    (hbdd : ∀ v : V, BddBelow (Set.range fun i : ι ↦ μ i v)) :
    ∀ {m : ℕ} (η : Fin m → V →ₗ[ℝ] ℝ) (ρ : V → ℝ),
      (∀ t : ℝ, 0 < t → ∀ v : V, ρ (t • v) = t * ρ v) →
      (∀ v₁ v₂ : V, ρ (v₁ + v₂) ≤ ρ v₁ + ρ v₂) →
      (∀ u : V, (∀ k : Fin m, η k u = 0) → (⨅ i : ι, μ i u) ≤ ρ u) →
      ∃ c : Fin m → ℝ, ∀ v : V, (⨅ i : ι, μ i v) + ∑ k : Fin m, c k * η k v ≤ ρ v := by
  intro m
  induction m with
  | zero =>
    intro η ρ _ _ hU
    refine ⟨0, fun v ↦ ?_⟩
    simpa using hU v fun k ↦ Fin.elim0 k
  | succ m ih =>
    intro η ρ hρ_hom hρ_add hU
    let W : Submodule ℝ V := ⨅ k : Fin m, LinearMap.ker (η k.castSucc)
    have hmemW : ∀ w : V, w ∈ W ↔ ∀ k : Fin m, η k.castSucc w = 0 := fun w ↦ by
      simp [W, Submodule.mem_iInf, LinearMap.mem_ker]
    let ηLast : W →ₗ[ℝ] ℝ := (η (Fin.last m)).comp W.subtype
    let μW : ι → W →ₗ[ℝ] ℝ := fun i ↦ (μ i).comp W.subtype
    let ρW : W → ℝ := fun w ↦ ρ w.1
    have hρW_hom : ∀ t : ℝ, 0 < t → ∀ w : W, ρW (t • w) = t * ρW w :=
      fun t ht w ↦ hρ_hom t ht w.1
    have hρW_add : ∀ w₁ w₂ : W, ρW (w₁ + w₂) ≤ ρW w₁ + ρW w₂ :=
      fun w₁ w₂ ↦ hρ_add w₁.1 w₂.1
    have hbddW : ∀ w : W, BddBelow (Set.range fun i : ι ↦ μW i w) := fun w ↦ hbdd w.1
    have hUW : ∀ w : W, ηLast w = 0 → (⨅ i : ι, μW i w) ≤ ρW w := by
      intro w hw_last
      refine hU w.1 (Fin.lastCases hw_last ?_)
      exact (hmemW w.1).mp w.2
    obtain ⟨cLast, hcLast⟩ :=
      exists_coeff_iInf_add_le_sublinear_one ηLast μW ρW hρW_hom hρW_add hbddW hUW
    let ρ' : V → ℝ := fun v ↦ ρ v - cLast * η (Fin.last m) v
    have hρ'_hom : ∀ t : ℝ, 0 < t → ∀ v : V, ρ' (t • v) = t * ρ' v := fun t ht v ↦ by
      simp only [ρ', map_smul, smul_eq_mul, hρ_hom t ht v]
      ring
    have hρ'_add : ∀ v₁ v₂ : V, ρ' (v₁ + v₂) ≤ ρ' v₁ + ρ' v₂ := fun v₁ v₂ ↦ by
      simp only [ρ', map_add]
      linarith [hρ_add v₁ v₂]
    have hU' : ∀ u : V, (∀ k : Fin m, η k.castSucc u = 0) → (⨅ i : ι, μ i u) ≤ ρ' u := by
      intro u hu
      have huW : u ∈ W := (hmemW u).mpr hu
      have hle := hcLast ⟨u, huW⟩
      dsimp only [μW, ηLast, ρW, LinearMap.comp_apply, Submodule.coe_subtype] at hle
      linarith
    obtain ⟨cInit, hcInit⟩ := ih (fun k ↦ η k.castSucc) ρ' hρ'_hom hρ'_add hU'
    let c : Fin (m + 1) → ℝ := Fin.snoc cInit cLast
    refine ⟨c, fun v ↦ ?_⟩
    have hsum : ∑ k : Fin (m + 1), c k * η k v =
        (∑ k : Fin m, cInit k * η k.castSucc v) + cLast * η (Fin.last m) v := by
      rw [Fin.sum_univ_castSucc]
      simp [c, Fin.snoc_castSucc, Fin.snoc_last]
    have hle := hcInit v
    dsimp only [ρ'] at hle
    linarith

/-- Finite-codimensional Hahn--Banach dominated extension for an infimum of linear functionals:
if `U = ⋂ k, \ker (η k)`, `μ i` are linear functionals on `V` such that `{μ i v | i : ι}` is
bounded below for every `v : V`, and `ρ : V → ℝ` is sublinear with `⨅ i, μ i u ≤ ρ u` on `U`,
then there exist `c : Fin m → ℝ` such that `(⨅ i, μ i v) + ∑ k, c k * η k v ≤ ρ v` for all
`v : V`. -/
theorem exists_coeff_iInf_add_le_sublinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {ι : Type*} (η : Fin m → V →ₗ[ℝ] ℝ) (μ : ι → V →ₗ[ℝ] ℝ) (ρ : V → ℝ)
    (hρ_hom : ∀ t : ℝ, 0 < t → ∀ v : V, ρ (t • v) = t * ρ v)
    (hρ_add : ∀ v₁ v₂ : V, ρ (v₁ + v₂) ≤ ρ v₁ + ρ v₂)
    (hbdd : ∀ v : V, BddBelow (Set.range fun i : ι ↦ μ i v))
    (hU : ∀ u : V, (∀ k : Fin m, η k u = 0) → (⨅ i : ι, μ i u) ≤ ρ u) :
    ∃ c : Fin m → ℝ, ∀ v : V, (⨅ i : ι, μ i v) + ∑ k : Fin m, c k * η k v ≤ ρ v := by
  by_cases hne : Nonempty ι
  · exact exists_coeff_iInf_add_le_sublinear_nonempty μ hbdd η ρ hρ_hom hρ_add hU
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    let μ₀ : Unit → V →ₗ[ℝ] ℝ := fun _ ↦ 0
    have hiInf_eq : ∀ v : V, (⨅ i : ι, μ i v) = ⨅ u : Unit, μ₀ u v := fun v ↦ by
      have hrange : (Set.range fun i : ι ↦ μ i v) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ hemp.false i
      rw [iInf, hrange, Real.sInf_empty]
      simp [μ₀]
    have hbdd₀ : ∀ v : V, BddBelow (Set.range fun u : Unit ↦ μ₀ u v) := fun v ↦
      ⟨0, by rintro _ ⟨_, rfl⟩; simp [μ₀]⟩
    have hU₀ : ∀ u : V, (∀ k : Fin m, η k u = 0) → (⨅ j : Unit, μ₀ j u) ≤ ρ u := by
      intro u hu
      rw [← hiInf_eq u]
      exact hU u hu
    obtain ⟨c, hc⟩ :=
      exists_coeff_iInf_add_le_sublinear_nonempty μ₀ hbdd₀ η ρ hρ_hom hρ_add hU₀
    exact ⟨c, fun v ↦ by simpa only [hiInf_eq v] using hc v⟩

/-- Finite-index specialization of `Papers.«arxiv-2512.20826».exists_coeff_iInf_add_le_sublinear`:
when `ι` is finite, pointwise boundedness below holds automatically. -/
theorem exists_coeff_iInf_add_le_sublinear_finite {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {ι : Type*} [Finite ι] (η : Fin m → V →ₗ[ℝ] ℝ) (μ : ι → V →ₗ[ℝ] ℝ) (ρ : V → ℝ)
    (hρ_hom : ∀ t : ℝ, 0 < t → ∀ v : V, ρ (t • v) = t * ρ v)
    (hρ_add : ∀ v₁ v₂ : V, ρ (v₁ + v₂) ≤ ρ v₁ + ρ v₂)
    (hU : ∀ u : V, (∀ k : Fin m, η k u = 0) → (⨅ i : ι, μ i u) ≤ ρ u) :
    ∃ c : Fin m → ℝ, ∀ v : V, (⨅ i : ι, μ i v) + ∑ k : Fin m, c k * η k v ≤ ρ v :=
  exists_coeff_iInf_add_le_sublinear η μ ρ hρ_hom hρ_add
    (fun _ ↦ Set.Finite.bddBelow (Set.finite_range _)) hU

private lemma counterexample_eval (n : ℕ) (x y : ℝ) :
    ((1 / ((n : ℝ) + 1)) • LinearMap.fst ℝ ℝ ℝ -
      (n : ℝ) • LinearMap.snd ℝ ℝ ℝ) (x, y) = x / ((n : ℝ) + 1) - (n : ℝ) * y := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    smul_eq_mul, one_div]
  ring

private lemma counterexample_lower_on_ker (x : ℝ) (n : ℕ) :
    min x 0 ≤ x / ((n : ℝ) + 1) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  rcases le_total x 0 with hx | hx
  · rw [min_eq_left hx]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [min_eq_right hx]
    positivity

private lemma counterexample_lower_at_neg_one (N n : ℕ) :
    (N : ℝ) ≤ ((N : ℝ) * ((N : ℝ) + 1)) / ((n : ℝ) + 1) + (n : ℝ) := by
  rcases le_or_gt N n with hle | hlt
  · have hN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
    have hnonneg : 0 ≤ ((N : ℝ) * ((N : ℝ) + 1)) / ((n : ℝ) + 1) := by positivity
    linarith
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le n) hlt)
    have hn1_le : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : (N : ℝ) + 1 ≤ ((N : ℝ) * ((N : ℝ) + 1)) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

/-- Concrete real-valued counterexample showing that the finite-codimensional infimum extension
lemma fails without boundedness below on all of `V`: taking `V = ℝ × ℝ`, `η (x, y) = y`,
`μ n (x, y) = x / (n + 1) - n y`, and `ρ = 0`, `μ` is bounded below and satisfies `⨅ n, μ n u ≤ 0`
on `\ker η = ℝ × {0}`, yet no scalar `c : Fin 1 → ℝ` satisfies
`(⨅ n, μ n v) + c 0 * v.2 ≤ 0` for all `v : ℝ × ℝ`. -/
theorem lemHB_counterexample :
    let η : Fin 1 → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.snd ℝ ℝ ℝ
    let μ : ℕ → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun n ↦
      (1 / ((n : ℝ) + 1)) • LinearMap.fst ℝ ℝ ℝ - (n : ℝ) • LinearMap.snd ℝ ℝ ℝ
    let ρ : ℝ × ℝ → ℝ := 0
    (∀ t : ℝ, 0 ≤ t → ∀ v, ρ (t • v) = t * ρ v) ∧
    (∀ v₁ v₂, ρ (v₁ + v₂) ≤ ρ v₁ + ρ v₂) ∧
    (∀ u, (∀ k : Fin 1, η k u = 0) →
      BddBelow (Set.range fun n : ℕ ↦ μ n u) ∧ (⨅ n : ℕ, μ n u) ≤ ρ u) ∧
    ¬ ∃ c : Fin 1 → ℝ, ∀ v : ℝ × ℝ, (⨅ n : ℕ, μ n v) + ∑ k : Fin 1, c k * η k v ≤ ρ v := by
  intro η μ ρ
  refine ⟨fun t _ _ ↦ by simp [ρ], fun _ _ ↦ by simp [ρ], ?_, ?_⟩
  · intro u hu
    have hu2 : u.2 = 0 := hu 0
    have hμu : ∀ n : ℕ, μ n u = u.1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [counterexample_eval n u.1 u.2, hu2, mul_zero, sub_zero]
    have hbdd_u : BddBelow (Set.range fun n : ℕ ↦ μ n u) := by
      refine ⟨min u.1 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hμu n]
      exact counterexample_lower_on_ker u.1 n
    refine ⟨hbdd_u, ?_⟩
    rcases le_or_gt u.1 0 with hu1 | hu1
    · calc ⨅ n : ℕ, μ n u
          ≤ μ 0 u := ciInf_le hbdd_u 0
        _ = u.1 := by rw [hμu 0]; norm_num
        _ ≤ ρ u := hu1
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (u.1 / ε)
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hdiv_lt : u.1 / ((N : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hN_pos]
        have hlt : u.1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
        have hlt2 := (div_lt_iff₀ hε).mp hlt
        linarith
      calc ⨅ n : ℕ, μ n u
          ≤ μ N u := ciInf_le hbdd_u N
        _ = u.1 / ((N : ℝ) + 1) := hμu N
        _ ≤ ρ u + ε := by simp [ρ, hdiv_lt.le]
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (c 0)
    let v : ℝ × ℝ := ((N : ℝ) * ((N : ℝ) + 1), -1)
    have hinf_ge : (N : ℝ) ≤ ⨅ n : ℕ, μ n v := by
      refine le_ciInf fun n ↦ ?_
      dsimp only [μ, v]
      rw [counterexample_eval n _ (-1)]
      simpa using counterexample_lower_at_neg_one N n
    have hcv := hc v
    have hsum : ∑ k : Fin 1, c k * η k v = -c 0 := by
      simp [η, v]
    have hρv : ρ v = 0 := rfl
    linarith

/-- Extended-real counterexample showing that the finite-codimensional infimum extension lemma
also fails in `EReal` without boundedness below off `\ker η`: on `V = ℝ × ℝ`, `η (x, y) = y`,
`μ n (x, y) = x / (n + 1) - n y`, and `ρ = 0`, the infimum `⨅ n, (μ n u : EReal)` is finite and
`≤ 0` everywhere on `\ker η = ℝ × {0}`, yet no finite scalar `c : Fin 1 → ℝ` satisfies
`(⨅ n, (μ n v : EReal)) + c 0 * v.2 ≤ 0` for all `v : ℝ × ℝ`. -/
theorem lemHB_counterexample_ereal :
    let η : Fin 1 → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.snd ℝ ℝ ℝ
    let μ : ℕ → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun n ↦
      (1 / ((n : ℝ) + 1)) • LinearMap.fst ℝ ℝ ℝ - (n : ℝ) • LinearMap.snd ℝ ℝ ℝ
    let ρ : ℝ × ℝ → ℝ := 0
    (∀ t : ℝ, 0 ≤ t → ∀ v, ρ (t • v) = t * ρ v) ∧
    (∀ v₁ v₂, ρ (v₁ + v₂) ≤ ρ v₁ + ρ v₂) ∧
    (∀ u, (∀ k : Fin 1, η k u = 0) →
      (⨅ n : ℕ, (μ n u : EReal)) ≠ ⊥ ∧ (⨅ n : ℕ, (μ n u : EReal)) ≠ ⊤ ∧
      (⨅ n : ℕ, (μ n u : EReal)) ≤ (ρ u : EReal)) ∧
    ¬ ∃ c : Fin 1 → ℝ, ∀ v : ℝ × ℝ,
      (⨅ n : ℕ, (μ n v : EReal)) + ((∑ k : Fin 1, c k * η k v : ℝ) : EReal) ≤ (ρ v : EReal) := by
  intro η μ ρ
  refine ⟨fun t _ _ ↦ by simp [ρ], fun _ _ ↦ by simp [ρ], ?_, ?_⟩
  · intro u hu
    have hu2 : u.2 = 0 := hu 0
    have hμu : ∀ n : ℕ, μ n u = u.1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [counterexample_eval n u.1 u.2, hu2, mul_zero, sub_zero]
    have hbot_lt : ((min u.1 0 : ℝ) : EReal) ≤ ⨅ n : ℕ, (μ n u : EReal) :=
      le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr
        (by rw [hμu n]; exact counterexample_lower_on_ker u.1 n)
    have hne_bot : (⨅ n : ℕ, (μ n u : EReal)) ≠ ⊥ := by
      intro hbot
      rw [hbot] at hbot_lt
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hbot_lt)
    have hle_zero : (⨅ n : ℕ, (μ n u : EReal)) ≤ (ρ u : EReal) := by
      rcases le_or_gt u.1 0 with hu1 | hu1
      · calc ⨅ n : ℕ, (μ n u : EReal)
            ≤ (μ 0 u : EReal) := iInf_le _ 0
          _ = (u.1 : EReal) := by rw [hμu 0]; norm_num
          _ ≤ (ρ u : EReal) := EReal.coe_le_coe_iff.mpr hu1
      · refine le_of_not_gt fun hgt ↦ ?_
        have hgt0 : (0 : EReal) < ⨅ n : ℕ, (μ n u : EReal) := by simpa [ρ] using hgt
        obtain ⟨ε, hε_pos, hε_lt⟩ := EReal.exists_between_coe_real hgt0
        have hε : 0 < ε := EReal.coe_lt_coe_iff.mp hε_pos
        obtain ⟨N, hN⟩ := exists_nat_gt (u.1 / ε)
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hdiv_lt : u.1 / ((N : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hN_pos]
          have hlt : u.1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
          have hlt2 := (div_lt_iff₀ hε).mp hlt
          linarith
        have hle_N : (⨅ n : ℕ, (μ n u : EReal)) ≤ (ε : EReal) :=
          (iInf_le _ N).trans (EReal.coe_le_coe_iff.mpr (by rw [hμu N]; exact hdiv_lt.le))
        exact not_le_of_gt hε_lt hle_N
    have hne_top : (⨅ n : ℕ, (μ n u : EReal)) ≠ ⊤ := by
      intro htop
      rw [htop] at hle_zero
      exact EReal.coe_ne_top _ (top_le_iff.mp hle_zero)
    exact ⟨hne_bot, hne_top, hle_zero⟩
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (c 0)
    let v : ℝ × ℝ := ((N : ℝ) * ((N : ℝ) + 1), -1)
    have hinf_ge : ((N : ℝ) : EReal) ≤ ⨅ n : ℕ, (μ n v : EReal) := by
      refine le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr ?_
      dsimp only [μ, v]
      rw [counterexample_eval n _ (-1)]
      simpa using counterexample_lower_at_neg_one N n
    have hsum : ∑ k : Fin 1, c k * η k v = -c 0 := by simp [η, v]
    have hadd_le : (((N : ℝ) - c 0 : ℝ) : EReal) ≤
        (⨅ n : ℕ, (μ n v : EReal)) + ((∑ k : Fin 1, c k * η k v : ℝ) : EReal) := by
      rw [hsum, sub_eq_add_neg, EReal.coe_add]
      exact add_le_add_left hinf_ge _
    have hle0 := (hadd_le.trans (hc v))
    have hle_real : (N : ℝ) - c 0 ≤ 0 := EReal.coe_le_coe_iff.mp (by simpa [ρ] using hle0)
    linarith

end HahnBanachInfimum

end Papers.arxiv_2512_20826

end
