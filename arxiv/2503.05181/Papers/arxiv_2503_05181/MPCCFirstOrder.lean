module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.Defs

/-!
# First-Order Necessary Optimality Condition for MPCC under MPCC-LICQ

Formalization of Proposition 1 (`Theorem 11.1` in Biegler 2010) from Kangyu Lin and Toshiyuki
Ohtsuka, *"A Gap Penalty Reformulation for Mathematical Programming with Complementarity
Constraints: Convergence Analysis"* (`arXiv:2503.05181`), proved under standard Lean axioms:

- Every local minimizer `zbar` of `MPCCProblem` satisfying `HasMPCCLICQ` is strongly stationary
  (`mpcc_localMin_isStronglyStationary_of_mpccLICQ`), obtained by applying KKT necessity to the two
  tightened nonlinear programs where either `λ_i = 0, η_i ≥ 0` or `η_i = 0, λ_i ≥ 0` is enforced
  on the biactive index set `I_{λη}(zbar)` and equating multipliers via MPCC-LICQ uniqueness.

## Main declarations

- `Papers.arxiv_2503_05181.mpcc_localMin_isStronglyStationary_of_mpccLICQ`.

## Source correspondence

- `root.tex`, Proposition 1 (`Theorem 11.1` in Biegler 2010, `root.tex:171-173`):
  `mpcc_localMin_isStronglyStationary_of_mpccLICQ`.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2503_05181

section MPCCNecessity

private noncomputable def tightenedLamNLP {nx nLam nh : ℕ} (P : MPCCProblem nx nLam nh)
    (zbar : MPCCPoint nx nLam) :
    Optimization.NonlinearProgram (MPCCPoint nx nLam)
      (Fin nh ⊕
        ({i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar} ⊕
          {i : Fin nLam // i ∈ activeEta zbar}))
      {i : Fin nLam // i ∈ biactiveSet zbar} where
  obj := P.J
  eqCon := Sum.elim (fun j y ↦ P.h y j)
    (Sum.elim (fun i y ↦ y.2.1 i.1) (fun i y ↦ y.2.2 i.1))
  ineqCon := fun i y ↦ y.2.2 i.1

private noncomputable def tightenedEtaNLP {nx nLam nh : ℕ} (P : MPCCProblem nx nLam nh)
    (zbar : MPCCPoint nx nLam) :
    Optimization.NonlinearProgram (MPCCPoint nx nLam)
      (Fin nh ⊕
        ({i : Fin nLam // i ∈ activeLambda zbar} ⊕
          {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar}))
      {i : Fin nLam // i ∈ biactiveSet zbar} where
  obj := P.J
  eqCon := Sum.elim (fun j y ↦ P.h y j)
    (Sum.elim (fun i y ↦ y.2.1 i.1) (fun i y ↦ y.2.2 i.1))
  ineqCon := fun i y ↦ y.2.1 i.1

private lemma tightenedLamNLP_exists_multipliers {nx nLam nh : ℕ}
    {P : MPCCProblem nx nLam nh} {zbar : MPCCPoint nx nLam}
    (hfeas : P.IsFeasible zbar) (hmin : IsLocalMinOn P.J P.feasibleSet zbar)
    (hJ : DifferentiableAt ℝ P.J zbar)
    (hh : ∀ j : Fin nh, ContDiffAt ℝ 1 (fun y ↦ P.h y j) zbar)
    (hlicq : P.HasMPCCLICQ zbar) :
    ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
      fderiv ℝ P.J zbar + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda zbar, w i = 0) ∧
      (∀ i ∈ activeEta zbar, v i = 0) ∧
      (∀ i ∈ biactiveSet zbar, 0 ≤ w i) := by
  classical
  let Q := tightenedLamNLP P zbar
  have hQ_feas : Q.IsFeasible zbar := by
    refine ⟨?_, fun i ↦ by simp [Q, tightenedLamNLP, (mem_biactiveSet_iff zbar i.1).mp i.2]⟩
    rintro (j | i | i)
    · exact congr_fun (congrArg WithLp.ofLp hfeas.1) j
    · exact (hfeas.2.mem_activeLambda_union_biactive_iff i.1).mp i.2
    · exact ((mem_activeEta_iff zbar i.1).mp i.2).2
  have hQ_sub : ∀ᶠ y in 𝓝 zbar, y ∈ Q.feasibleSet → y ∈ P.feasibleSet := by
    have hev_lam : ∀ᶠ y in 𝓝 zbar, ∀ i : {i : Fin nLam // i ∈ activeLambda zbar},
        0 < y.2.2 i.1 :=
      Filter.eventually_all.mpr fun i ↦
        ((projEtaCoord i.1).continuous.continuousAt.tendsto.eventually
          (Ioi_mem_nhds ((mem_activeLambda_iff zbar i.1).mp i.2).2))
    have hev_eta : ∀ᶠ y in 𝓝 zbar, ∀ i : {i : Fin nLam // i ∈ activeEta zbar},
        0 < y.2.1 i.1 :=
      Filter.eventually_all.mpr fun i ↦
        ((projLamCoord i.1).continuous.continuousAt.tendsto.eventually
          (Ioi_mem_nhds ((mem_activeEta_iff zbar i.1).mp i.2).1))
    filter_upwards [hev_lam, hev_eta] with y hpos_eta hpos_lam hy
    refine ⟨?_, fun i ↦ ?_⟩
    · ext j
      exact hy.1 (Sum.inl j)
    · rcases hfeas.2.mem_active_or_biactive i with hi | hi | hi
      · have h0 : y.2.1 i = 0 := hy.1 (Sum.inr (Sum.inl ⟨i, Finset.mem_union_left _ hi⟩))
        have hpos : 0 < y.2.2 i := hpos_eta ⟨i, hi⟩
        exact ⟨by simp [h0], hpos.le, by simp [h0]⟩
      · have hpos : 0 < y.2.1 i := hpos_lam ⟨i, hi⟩
        have h0 : y.2.2 i = 0 := hy.1 (Sum.inr (Sum.inr ⟨i, hi⟩))
        exact ⟨hpos.le, by simp [h0], by simp [h0]⟩
      · have h0 : y.2.1 i = 0 := hy.1 (Sum.inr (Sum.inl ⟨i, Finset.mem_union_right _ hi⟩))
        have hge : 0 ≤ y.2.2 i := hy.2 ⟨i, hi⟩
        exact ⟨by simp [h0], hge, by simp [h0]⟩
  have hQ_min : IsLocalMinOn Q.obj Q.feasibleSet zbar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, hQ_sub] with y hy_min hy_sub hyQ
    exact hy_min (hy_sub hyQ)
  have hQ_eq : ∀ k, ContDiffAt ℝ 1 (Q.eqCon k) zbar := by
    rintro (j | i | i)
    · exact hh j
    · exact (projLamCoord i.1).contDiff.contDiffAt
    · exact (projEtaCoord i.1).contDiff.contDiffAt
  have hQ_ineq : ∀ i, ContDiffAt ℝ 1 (Q.ineqCon i) zbar := fun i ↦
    (projEtaCoord i.1).contDiff.contDiffAt
  have hQ_licq : Q.HasLICQ zbar := by
    let e : (Fin nh ⊕
        ({i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar} ⊕
          {i : Fin nLam // i ∈ activeEta zbar})) ⊕
        {i : {i : Fin nLam // i ∈ biactiveSet zbar} // Q.ineqCon i zbar = 0} →
        Fin nh ⊕
          ({i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar} ⊕
            {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar})
      | Sum.inl (Sum.inl j) => Sum.inl j
      | Sum.inl (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inl i)
      | Sum.inl (Sum.inr (Sum.inr i)) =>
          Sum.inr (Sum.inr ⟨i.1, Finset.mem_union_left _ i.2⟩)
      | Sum.inr i => Sum.inr (Sum.inr ⟨i.1.1, Finset.mem_union_right _ i.1.2⟩)
    have he_inj : Function.Injective e := by
      rintro ((j₁ | i₁ | i₁) | i₁) ((j₂ | i₂ | i₂) | i₂) h <;>
        simp only [e, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq] at h ⊢
      · exact h
      · exact h
      · exact Subtype.ext h
      · have h1 := ((mem_activeEta_iff zbar i₁.1).mp i₁.2).1
        have h2 := ((mem_biactiveSet_iff zbar i₂.1.1).mp i₂.1.2).1
        rw [h] at h1; linarith
      · have h1 := ((mem_biactiveSet_iff zbar i₁.1.1).mp i₁.1.2).1
        have h2 := ((mem_activeEta_iff zbar i₂.1).mp i₂.2).1
        rw [h] at h1; linarith
      · exact Subtype.ext (Subtype.ext h)
    have hcomp : Sum.elim (fun k ↦ fderiv ℝ (Q.eqCon k) zbar)
        (fun i : {i : {i : Fin nLam // i ∈ biactiveSet zbar} // Q.ineqCon i zbar = 0} ↦
          fderiv ℝ (Q.ineqCon i.1) zbar) =
        (Sum.elim (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) zbar)
          (Sum.elim
            (fun i : {i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar} ↦
              (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))
            (fun i : {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar} ↦
              (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))))) ∘ e := by
      funext k
      rcases k with (j | i | i) | i
      · rfl
      · exact (projLamCoord i.1).hasFDerivAt.fderiv
      · exact (projEtaCoord i.1).hasFDerivAt.fderiv
      · exact (projEtaCoord i.1.1).hasFDerivAt.fderiv
    rw [Optimization.NonlinearProgram.hasLICQ_iff, hcomp]
    exact hlicq.comp e he_inj
  obtain ⟨μ, lamIneq, hkkt⟩ :=
    Q.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hQ_feas hQ_min hJ hQ_eq hQ_ineq hQ_licq
  let u : EuclideanSpace ℝ (Fin nh) := WithLp.toLp 2 (fun j ↦ -μ (Sum.inl j))
  let v : EuclideanSpace ℝ (Fin nLam) := WithLp.toLp 2 fun i ↦
    if h : i ∈ activeLambda zbar ∪ biactiveSet zbar then μ (Sum.inr (Sum.inl ⟨i, h⟩)) else 0
  let w : EuclideanSpace ℝ (Fin nLam) := WithLp.toLp 2 fun i ↦
    if h : i ∈ activeEta zbar then μ (Sum.inr (Sum.inr ⟨i, h⟩))
    else if hb : i ∈ biactiveSet zbar then lamIneq ⟨i, hb⟩ else 0
  refine ⟨u, v, w, ?_, ?_, ?_, ?_⟩
  · have hstat := hkkt.stationarity
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hstat
    simp only [Q, tightenedLamNLP, Sum.elim_inl, Sum.elim_inr] at hstat
    have hv_sum : (∑ i : {i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar},
        μ (Sum.inr (Sum.inl i)) • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.1 i.1) zbar) =
        ∑ i : Fin nLam, v i • projLamCoord i := by
      have hfd : ∀ i : Fin nLam,
          fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.1 i) zbar = projLamCoord i := fun i ↦
        (projLamCoord i).hasFDerivAt.fderiv
      simp_rw [hfd]
      have h1 : (∑ i : {i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar},
          μ (Sum.inr (Sum.inl i)) • (projLamCoord (nx := nx) i.1)) =
          ∑ i ∈ activeLambda zbar ∪ biactiveSet zbar, v i • projLamCoord i := by
        rw [← Finset.sum_coe_sort (activeLambda zbar ∪ biactiveSet zbar)
          (fun i ↦ v i • projLamCoord i)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [v, i.2]
      rw [h1]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [v, hi]
    have hw_sum : (∑ i : {i : Fin nLam // i ∈ activeEta zbar},
        μ (Sum.inr (Sum.inr i)) • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.2 i.1) zbar) +
        (∑ i : {i : Fin nLam // i ∈ biactiveSet zbar},
          lamIneq i • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.2 i.1) zbar) =
        ∑ i : Fin nLam, w i • projEtaCoord i := by
      have hfd : ∀ i : Fin nLam,
          fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.2 i) zbar = projEtaCoord i := fun i ↦
        (projEtaCoord i).hasFDerivAt.fderiv
      simp_rw [hfd]
      have hdisj : Disjoint (activeEta zbar) (biactiveSet zbar) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := ((mem_activeEta_iff zbar i).mp hi1).1
        have h2 := ((mem_biactiveSet_iff zbar i).mp hi2).1
        linarith
      have h1 : (∑ i : {i : Fin nLam // i ∈ activeEta zbar},
          μ (Sum.inr (Sum.inr i)) • (projEtaCoord (nx := nx) i.1)) =
          ∑ i ∈ activeEta zbar, w i • projEtaCoord i := by
        rw [← Finset.sum_coe_sort (activeEta zbar) (fun i ↦ w i • projEtaCoord i)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [w, i.2]
      have h2 : (∑ i : {i : Fin nLam // i ∈ biactiveSet zbar},
          lamIneq i • (projEtaCoord (nx := nx) i.1)) =
          ∑ i ∈ biactiveSet zbar, w i • projEtaCoord i := by
        rw [← Finset.sum_coe_sort (biactiveSet zbar) (fun i ↦ w i • projEtaCoord i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnot : i.1 ∉ activeEta zbar := Finset.disjoint_right.mp hdisj i.2
        simp [w, hnot, i.2]
      rw [h1, h2, ← Finset.sum_union hdisj]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finset.mem_union, not_or] at hi
        simp [w, hi.1, hi.2]
    have hu_sum : (∑ j : Fin nh, μ (Sum.inl j) • fderiv ℝ (fun y ↦ P.h y j) zbar) =
        -(∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [u]
    rw [hv_sum, hu_sum] at hstat
    have hsub : fderiv ℝ P.J zbar + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) =
        fderiv ℝ P.J zbar - (-(∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) +
          (∑ i : Fin nLam, v i • projLamCoord i +
            ∑ i : {i : Fin nLam // i ∈ activeEta zbar},
              μ (Sum.inr (Sum.inr i)) • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.2 i.1) zbar)) -
          ∑ i : {i : Fin nLam // i ∈ biactiveSet zbar},
            lamIneq i • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.2 i.1) zbar := by
      rw [← hw_sum]
      abel
    rw [hsub]
    exact hstat
  · intro i hi
    have h1 : i ∉ activeEta zbar := by
      simp only [mem_activeLambda_iff, mem_activeEta_iff] at hi ⊢
      intro h; linarith [hi.1, h.1]
    have h2 : i ∉ biactiveSet zbar := by
      simp only [mem_activeLambda_iff, mem_biactiveSet_iff] at hi ⊢
      intro h; linarith [hi.2, h.2]
    simp [w, h1, h2]
  · intro i hi
    have hnot : i ∉ activeLambda zbar ∪ biactiveSet zbar := by
      simp only [Finset.mem_union, mem_activeLambda_iff, mem_activeEta_iff,
        mem_biactiveSet_iff] at hi ⊢
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith [hi.1]
    simp [v, hnot]
  · intro i hi
    have hnot : i ∉ activeEta zbar := by
      simp only [mem_activeEta_iff, mem_biactiveSet_iff] at hi ⊢
      intro h; linarith [hi.1, h.1]
    simp [w, hnot, hi, hkkt.2.1 ⟨i, hi⟩]

private lemma tightenedEtaNLP_exists_multipliers {nx nLam nh : ℕ}
    {P : MPCCProblem nx nLam nh} {zbar : MPCCPoint nx nLam}
    (hfeas : P.IsFeasible zbar) (hmin : IsLocalMinOn P.J P.feasibleSet zbar)
    (hJ : DifferentiableAt ℝ P.J zbar)
    (hh : ∀ j : Fin nh, ContDiffAt ℝ 1 (fun y ↦ P.h y j) zbar)
    (hlicq : P.HasMPCCLICQ zbar) :
    ∃ (u : EuclideanSpace ℝ (Fin nh)) (v w : EuclideanSpace ℝ (Fin nLam)),
      fderiv ℝ P.J zbar + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda zbar, w i = 0) ∧
      (∀ i ∈ activeEta zbar, v i = 0) ∧
      (∀ i ∈ biactiveSet zbar, 0 ≤ v i) := by
  classical
  let Q := tightenedEtaNLP P zbar
  have hQ_feas : Q.IsFeasible zbar := by
    refine ⟨?_, fun i ↦ by simp [Q, tightenedEtaNLP, (mem_biactiveSet_iff zbar i.1).mp i.2]⟩
    rintro (j | i | i)
    · exact congr_fun (congrArg WithLp.ofLp hfeas.1) j
    · exact ((mem_activeLambda_iff zbar i.1).mp i.2).1
    · exact (hfeas.2.mem_activeEta_union_biactive_iff i.1).mp i.2
  have hQ_sub : ∀ᶠ y in 𝓝 zbar, y ∈ Q.feasibleSet → y ∈ P.feasibleSet := by
    have hev_lam : ∀ᶠ y in 𝓝 zbar, ∀ i : {i : Fin nLam // i ∈ activeLambda zbar},
        0 < y.2.2 i.1 :=
      Filter.eventually_all.mpr fun i ↦
        ((projEtaCoord i.1).continuous.continuousAt.tendsto.eventually
          (Ioi_mem_nhds ((mem_activeLambda_iff zbar i.1).mp i.2).2))
    have hev_eta : ∀ᶠ y in 𝓝 zbar, ∀ i : {i : Fin nLam // i ∈ activeEta zbar},
        0 < y.2.1 i.1 :=
      Filter.eventually_all.mpr fun i ↦
        ((projLamCoord i.1).continuous.continuousAt.tendsto.eventually
          (Ioi_mem_nhds ((mem_activeEta_iff zbar i.1).mp i.2).1))
    filter_upwards [hev_lam, hev_eta] with y hpos_eta hpos_lam hy
    refine ⟨?_, fun i ↦ ?_⟩
    · ext j
      exact hy.1 (Sum.inl j)
    · rcases hfeas.2.mem_active_or_biactive i with hi | hi | hi
      · have h0 : y.2.1 i = 0 := hy.1 (Sum.inr (Sum.inl ⟨i, hi⟩))
        have hpos : 0 < y.2.2 i := hpos_eta ⟨i, hi⟩
        exact ⟨by simp [h0], hpos.le, by simp [h0]⟩
      · have hpos : 0 < y.2.1 i := hpos_lam ⟨i, hi⟩
        have h0 : y.2.2 i = 0 := hy.1 (Sum.inr (Sum.inr ⟨i, Finset.mem_union_left _ hi⟩))
        exact ⟨hpos.le, by simp [h0], by simp [h0]⟩
      · have hge : 0 ≤ y.2.1 i := hy.2 ⟨i, hi⟩
        have h0 : y.2.2 i = 0 := hy.1 (Sum.inr (Sum.inr ⟨i, Finset.mem_union_right _ hi⟩))
        exact ⟨hge, by simp [h0], by simp [h0]⟩
  have hQ_min : IsLocalMinOn Q.obj Q.feasibleSet zbar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, hQ_sub] with y hy_min hy_sub hyQ
    exact hy_min (hy_sub hyQ)
  have hQ_eq : ∀ k, ContDiffAt ℝ 1 (Q.eqCon k) zbar := by
    rintro (j | i | i)
    · exact hh j
    · exact (projLamCoord i.1).contDiff.contDiffAt
    · exact (projEtaCoord i.1).contDiff.contDiffAt
  have hQ_ineq : ∀ i, ContDiffAt ℝ 1 (Q.ineqCon i) zbar := fun i ↦
    (projLamCoord i.1).contDiff.contDiffAt
  have hQ_licq : Q.HasLICQ zbar := by
    let e : (Fin nh ⊕
        ({i : Fin nLam // i ∈ activeLambda zbar} ⊕
          {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar})) ⊕
        {i : {i : Fin nLam // i ∈ biactiveSet zbar} // Q.ineqCon i zbar = 0} →
        Fin nh ⊕
          ({i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar} ⊕
            {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar})
      | Sum.inl (Sum.inl j) => Sum.inl j
      | Sum.inl (Sum.inr (Sum.inl i)) =>
          Sum.inr (Sum.inl ⟨i.1, Finset.mem_union_left _ i.2⟩)
      | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr i)
      | Sum.inr i => Sum.inr (Sum.inl ⟨i.1.1, Finset.mem_union_right _ i.1.2⟩)
    have he_inj : Function.Injective e := by
      rintro ((j₁ | i₁ | i₁) | i₁) ((j₂ | i₂ | i₂) | i₂) h <;>
        simp only [e, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq] at h ⊢
      · exact h
      · exact Subtype.ext h
      · have h1 := ((mem_activeLambda_iff zbar i₁.1).mp i₁.2).2
        have h2 := ((mem_biactiveSet_iff zbar i₂.1.1).mp i₂.1.2).2
        rw [h] at h1; linarith
      · exact h
      · have h1 := ((mem_biactiveSet_iff zbar i₁.1.1).mp i₁.1.2).2
        have h2 := ((mem_activeLambda_iff zbar i₂.1).mp i₂.2).2
        rw [h] at h1; linarith
      · exact Subtype.ext (Subtype.ext h)
    have hcomp : Sum.elim (fun k ↦ fderiv ℝ (Q.eqCon k) zbar)
        (fun i : {i : {i : Fin nLam // i ∈ biactiveSet zbar} // Q.ineqCon i zbar = 0} ↦
          fderiv ℝ (Q.ineqCon i.1) zbar) =
        (Sum.elim (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) zbar)
          (Sum.elim
            (fun i : {i : Fin nLam // i ∈ activeLambda zbar ∪ biactiveSet zbar} ↦
              (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))
            (fun i : {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar} ↦
              (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))))) ∘ e := by
      funext k
      rcases k with (j | i | i) | i
      · rfl
      · exact (projLamCoord i.1).hasFDerivAt.fderiv
      · exact (projEtaCoord i.1).hasFDerivAt.fderiv
      · exact (projLamCoord i.1.1).hasFDerivAt.fderiv
    rw [Optimization.NonlinearProgram.hasLICQ_iff, hcomp]
    exact hlicq.comp e he_inj
  obtain ⟨μ, lamIneq, hkkt⟩ :=
    Q.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hQ_feas hQ_min hJ hQ_eq hQ_ineq hQ_licq
  let u : EuclideanSpace ℝ (Fin nh) := WithLp.toLp 2 (fun j ↦ -μ (Sum.inl j))
  let v : EuclideanSpace ℝ (Fin nLam) := WithLp.toLp 2 fun i ↦
    if h : i ∈ activeLambda zbar then μ (Sum.inr (Sum.inl ⟨i, h⟩))
    else if hb : i ∈ biactiveSet zbar then lamIneq ⟨i, hb⟩ else 0
  let w : EuclideanSpace ℝ (Fin nLam) := WithLp.toLp 2 fun i ↦
    if h : i ∈ activeEta zbar ∪ biactiveSet zbar then μ (Sum.inr (Sum.inr ⟨i, h⟩)) else 0
  refine ⟨u, v, w, ?_, ?_, ?_, ?_⟩
  · have hstat := hkkt.stationarity
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hstat
    simp only [Q, tightenedEtaNLP, Sum.elim_inl, Sum.elim_inr] at hstat
    have hv_sum : (∑ i : {i : Fin nLam // i ∈ activeLambda zbar},
        μ (Sum.inr (Sum.inl i)) • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.1 i.1) zbar) +
        (∑ i : {i : Fin nLam // i ∈ biactiveSet zbar},
          lamIneq i • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.1 i.1) zbar) =
        ∑ i : Fin nLam, v i • projLamCoord i := by
      have hfd : ∀ i : Fin nLam,
          fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.1 i) zbar = projLamCoord i := fun i ↦
        (projLamCoord i).hasFDerivAt.fderiv
      simp_rw [hfd]
      have hdisj : Disjoint (activeLambda zbar) (biactiveSet zbar) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := ((mem_activeLambda_iff zbar i).mp hi1).2
        have h2 := ((mem_biactiveSet_iff zbar i).mp hi2).2
        linarith
      have h1 : (∑ i : {i : Fin nLam // i ∈ activeLambda zbar},
          μ (Sum.inr (Sum.inl i)) • (projLamCoord (nx := nx) i.1)) =
          ∑ i ∈ activeLambda zbar, v i • projLamCoord i := by
        rw [← Finset.sum_coe_sort (activeLambda zbar) (fun i ↦ v i • projLamCoord i)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [v, i.2]
      have h2 : (∑ i : {i : Fin nLam // i ∈ biactiveSet zbar},
          lamIneq i • (projLamCoord (nx := nx) i.1)) =
          ∑ i ∈ biactiveSet zbar, v i • projLamCoord i := by
        rw [← Finset.sum_coe_sort (biactiveSet zbar) (fun i ↦ v i • projLamCoord i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnot : i.1 ∉ activeLambda zbar := Finset.disjoint_right.mp hdisj i.2
        simp [v, hnot, i.2]
      rw [h1, h2, ← Finset.sum_union hdisj]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [Finset.mem_union, not_or] at hi
        simp [v, hi.1, hi.2]
    have hw_sum : (∑ i : {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar},
        μ (Sum.inr (Sum.inr i)) • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.2 i.1) zbar) =
        ∑ i : Fin nLam, w i • projEtaCoord i := by
      have hfd : ∀ i : Fin nLam,
          fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.2 i) zbar = projEtaCoord i := fun i ↦
        (projEtaCoord i).hasFDerivAt.fderiv
      simp_rw [hfd]
      have h1 : (∑ i : {i : Fin nLam // i ∈ activeEta zbar ∪ biactiveSet zbar},
          μ (Sum.inr (Sum.inr i)) • (projEtaCoord (nx := nx) i.1)) =
          ∑ i ∈ activeEta zbar ∪ biactiveSet zbar, w i • projEtaCoord i := by
        rw [← Finset.sum_coe_sort (activeEta zbar ∪ biactiveSet zbar)
          (fun i ↦ w i • projEtaCoord i)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [w, i.2]
      rw [h1]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [w, hi]
    have hu_sum : (∑ j : Fin nh, μ (Sum.inl j) • fderiv ℝ (fun y ↦ P.h y j) zbar) =
        -(∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [u]
    rw [hw_sum, hu_sum] at hstat
    have hsub : fderiv ℝ P.J zbar + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) -
        (∑ i : Fin nLam, v i • projLamCoord i) - (∑ i : Fin nLam, w i • projEtaCoord i) =
        fderiv ℝ P.J zbar - (-(∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zbar) +
          ((∑ i : {i : Fin nLam // i ∈ activeLambda zbar},
              μ (Sum.inr (Sum.inl i)) • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.1 i.1) zbar) +
            ∑ i : Fin nLam, w i • projEtaCoord i)) -
          ∑ i : {i : Fin nLam // i ∈ biactiveSet zbar},
            lamIneq i • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ y.2.1 i.1) zbar := by
      rw [← hv_sum]
      abel
    rw [hsub]
    exact hstat
  · intro i hi
    have hnot : i ∉ activeEta zbar ∪ biactiveSet zbar := by
      simp only [Finset.mem_union, mem_activeLambda_iff, mem_activeEta_iff,
        mem_biactiveSet_iff] at hi ⊢
      rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> linarith [hi.2]
    simp [w, hnot]
  · intro i hi
    have h1 : i ∉ activeLambda zbar := by
      simp only [mem_activeLambda_iff, mem_activeEta_iff] at hi ⊢
      intro h; linarith [hi.1, h.1]
    have h2 : i ∉ biactiveSet zbar := by
      simp only [mem_activeEta_iff, mem_biactiveSet_iff] at hi ⊢
      intro h; linarith [hi.1, h.1]
    simp [v, h1, h2]
  · intro i hi
    have hnot : i ∉ activeLambda zbar := by
      simp only [mem_activeLambda_iff, mem_biactiveSet_iff] at hi ⊢
      intro h; linarith [hi.2, h.2]
    simp [v, hnot, hi, hkkt.2.1 ⟨i, hi⟩]

/-- **First-order necessary condition for MPCC under MPCC-LICQ** (Proposition 1; Theorem 11.1
in Biegler 2010): every local minimizer `zbar` of `P` satisfying `P.HasMPCCLICQ zbar` is a
strongly stationary point of `P`. -/
theorem mpcc_localMin_isStronglyStationary_of_mpccLICQ {nx nLam nh : ℕ}
    {P : MPCCProblem nx nLam nh} {zbar : MPCCPoint nx nLam}
    (hfeas : P.IsFeasible zbar) (hmin : IsLocalMinOn P.J P.feasibleSet zbar)
    (hJ : DifferentiableAt ℝ P.J zbar)
    (hh : ∀ j : Fin nh, ContDiffAt ℝ 1 (fun y ↦ P.h y j) zbar)
    (hlicq : P.HasMPCCLICQ zbar) : P.IsStronglyStationary zbar := by
  obtain ⟨u₁, v₁, w₁, hstat₁, hw₁, hv₁, hw_bi⟩ :=
    tightenedLamNLP_exists_multipliers hfeas hmin hJ hh hlicq
  obtain ⟨u₂, v₂, w₂, hstat₂, hw₂, hv₂, hv_bi⟩ :=
    tightenedEtaNLP_exists_multipliers hfeas hmin hJ hh hlicq
  obtain ⟨_, hv_eq, _⟩ :=
    hlicq.unique_multipliers hfeas hstat₁ hw₁ hv₁ hstat₂ hw₂ hv₂
  refine ⟨hfeas, hJ, fun j ↦ (hh j).differentiableAt one_ne_zero, u₁, v₁, w₁, hstat₁, hw₁, hv₁,
    fun i hi ↦ ?_⟩
  exact ⟨hv_eq ▸ hv_bi i hi, hw_bi i hi⟩

end MPCCNecessity

end Papers.arxiv_2503_05181
