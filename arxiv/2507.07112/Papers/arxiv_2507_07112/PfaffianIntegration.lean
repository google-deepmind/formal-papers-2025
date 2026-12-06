module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "A $\mathcal
   C^\infty$-structure-based approach to traveling wave solutions of the gKdV equation",
   arXiv:2507.07112, https://arxiv.org/abs/2507.07112. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07112.CInfStructure
public import Papers.arxiv_2507_07112.PfaffianLocal

/-!
# Stepwise Pfaffian Integration for $\mathcal{C}^\infty$-Structures

This file formalizes Steps 2–7 of the stepwise Pfaffian integration procedure in Section 2 of
Antonio J. Pan-Collantes, *A $\mathcal{C}^\infty$-structures approach to finding traveling wave
solutions of the gKdV equation* (`arXiv:2507.07112`), under standard Lean axioms.

Given a $\mathcal{C}^\infty$-structure $(X_1, \ldots, X_m)$ for an $m$-th order ODE
$y_m = \phi(z, y, y_1, \ldots, y_{m-1})$ on an open set $U \subseteq J^{m-1}(\mathbb{R},
\mathbb{R})$ with contracted Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$:

1. At any point where $\beta(p) \neq 0$, the wedge equation $\alpha \wedge \beta = 0$ holds iff
   $\ker \beta(p) \subseteq \ker \alpha(p)$; for $dI_m \wedge \omega_m = 0$, this yields the
   linear homogeneous first-order PDE system $Z(I_m) = 0, X_1(I_m) = 0, \ldots, X_{m-1}(I_m) = 0$.
2. Applying the Frobenius flat-chart theorem
   (`TauCeti.IsInvolutiveDistribution.exists_flatChart_extend`) to the smooth involutive rank-$m$
   distribution $\mathcal{S}(\{Z, X_1, \ldots, X_{m-1}\})$ on $U$ produces a local first integral
   $I_m$ with $dI_m \neq 0$ and $dI_m \wedge \omega_m = 0$, and pulling back along immersed level
   sets inductively produces local first integrals $I_k$ and parametrizations $\iota_k$ for every
   stage $k < m$.
3. Restricting along a level set $\Sigma_{(C)} = \{I = C\}$ where $dI \neq 0$ and $dI \wedge \omega
   = 0$ annihilates the pullback $\iota^* \omega = 0$.
4. Iterating across a nested reduction chain $\iota_m, \ldots, \iota_1$ annihilates all $m$
   Pfaffian $1$-forms under the composed parametrization $\iota_m \circ \cdots \circ \iota_1$.
5. Consequently, $\iota_m \circ \cdots \circ \iota_1$ parametrizes integral curves of $Z$ (and
   hence, upon local reparametrization by $z$, explicit ODE solutions), while an implicit equation
   $I_1(z, y; C_2, \ldots, C_m) = C_1$ with $\partial_y I_1 \neq 0$ defines an implicit general
   solution of the ODE.

## Main declarations

* `Papers.arxiv_2507_07112.IsCInfStructureOn.wedgeForm_dFunc_last_eq_zero_iff`: kernel-inclusion
  criterion and first-order PDE system for $dI_m \wedge \omega_m = 0$.
* `Papers.arxiv_2507_07112.IsCInfStructureOn.exists_firstIntegral_last`,
  `Papers.arxiv_2507_07112.IsCInfStructureOn.exists_firstIntegral_stage`, and
  `Papers.arxiv_2507_07112.IsCInfStructureOn.exists_pfaffianReductionChain`: local Frobenius
  existence of $I_m$, arbitrary reduction stages $I_k$ and $\iota_k$, and full inductive
  `PfaffianReductionChain`s.
* `Papers.arxiv_2507_07112.pfaffianComposeFrom`,
  `Papers.arxiv_2507_07112.PfaffianReductionChain`, and
  `Papers.arxiv_2507_07112.PfaffianReductionChain.pullbackForm_eq_zero`: stepwise Pfaffian
  reduction chains and annihilation of all $\omega_1, \ldots, \omega_m$ on $U_1$.
* `Papers.arxiv_2507_07112.IsCInfStructureOn.hasDerivWithinAt_of_pfaffianCurve`,
  `Papers.arxiv_2507_07112.IsCInfStructureOn.isODESolutionOn_of_pfaffianIntegralCurve`,
  `Papers.arxiv_2507_07112.IsCInfStructureOn.exists_isODESolutionOn_of_pfaffianCurve`,
  `Papers.arxiv_2507_07112.PfaffianReductionChain.exists_isODESolutionOn`,
  `Papers.arxiv_2507_07112.IsCInfStructureOn.exists_local_odeSolution_via_pfaffianChain`, and
  `Papers.arxiv_2507_07112.IsCInfStructureOn.isODESolutionOn_of_implicitFirstIntegrals`:
  general parametric curve reparametrization, end-to-end Steps 2–7 ODE solution existence, and
  implicit general solution theorems for $m$-th order ODEs.

## Source correspondence

* `main_arxiv.tex`, Section 2 (lines 253–288): Step 2 (line 253), Steps 3–4 (lines 255–262),
  Steps 5–6 (lines 263–281), and Step 7 (lines 282–287).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Function Module Bundle VectorField
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2507_07112

/-! ### 1. First-order linear homogeneous PDE system for $I_m$ (Step 2) -/

/-- **First-order PDE system from $dI_m \wedge \omega_m = 0$**: for a $\mathcal{C}^\infty$-structure
$(X_1, \ldots, X_m)$ on an open set $U \subseteq J^{m-1}(\mathbb{R}, \mathbb{R})$ ($m = m' + 1$)
and a function $I$ differentiable on $U$, at every $p \in U$, $dI(p) \wedge \omega_m(p) = 0$ iff
$Z(I)(p) = 0$ and $X_j(I)(p) = 0$ for all $1 \le j \le m - 1$. -/
theorem IsCInfStructureOn.wedgeForm_dFunc_last_eq_zero_iff {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U) (hU : IsOpen U)
    {I : JetSpace (m' + 1) → ℝ} (_hI : DifferentiableOn ℝ I U)
    {p : JetSpace (m' + 1)} (hp : p ∈ U) :
    wedgeForm (dFunc I U) (cinfPfaffianForm φ X (Fin.last m')) p = 0 ↔
      fderiv ℝ I p (odeVectorField φ p) = 0 ∧
        ∀ j : Fin m', fderiv ℝ I p (X ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ p) = 0 := by
  rw [wedgeForm_one_one_eq_zero_iff _ _ p (hC.cinfPfaffianForm_ne_zero (Fin.last m') hp)]
  refine ⟨fun hle ↦ ?_, fun hsys v hv ↦ ?_⟩
  · have hker_d : ∀ w : JetSpace (m' + 1),
        cinfPfaffianForm φ X (Fin.last m') p ![w] = 0 → fderiv ℝ I p w = 0 := by
      intro w hw
      have hw' : (w : TangentSpace 𝓘(ℝ, JetSpace (m' + 1)) p) ∈
          oneFormKer (cinfPfaffianForm φ X (Fin.last m')) p :=
        mem_oneFormKer_iff.mpr hw
      have hd' : dFunc I U p ![w] = 0 := mem_oneFormKer_iff.mp (hle hw')
      rwa [dFunc_apply_of_isOpen I hU hp] at hd'
    refine ⟨hker_d _ (cinfPfaffianForm_apply_odeVectorField φ X (Fin.last m') p), fun j ↦ ?_⟩
    refine hker_d _ (cinfPfaffianForm_apply_vecField_of_ne φ X (fun h ↦ ?_) p)
    have hval := congrArg Fin.val h
    simp at hval
    omega
  · let w : JetSpace (m' + 1) := v
    have hωm : cinfPfaffianForm φ X (Fin.last m') p ![w] = 0 := mem_oneFormKer_iff.mp hv
    have hli := hC.linearIndependent_fullFrame hp
    have hcard : Fintype.card (Fin (m' + 2)) = Module.finrank ℝ (JetSpace (m' + 1)) := by simp
    let B : Module.Basis (Fin (m' + 2)) ℝ (JetSpace (m' + 1)) :=
      basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hw_sum : w = ∑ r : Fin (m' + 2), B.repr w r • cinfFullFrame φ X r p := by
      simpa [B] using (B.sum_repr w).symm
    have hlast_zero : B.repr w (Fin.last (m' + 1)) = 0 := by
      have h1 : oneFormToCLM (cinfPfaffianForm φ X (Fin.last m')) p w = 0 := by
        rw [oneFormToCLM_apply]; exact hωm
      rw [hw_sum, map_sum] at h1
      have hsum_eq : (∑ r : Fin (m' + 2), B.repr w r *
          oneFormToCLM (cinfPfaffianForm φ X (Fin.last m')) p (cinfFullFrame φ X r p)) =
          B.repr w (Fin.last (m' + 1)) *
            cinfPfaffianForm φ X (Fin.last m') p ![X (Fin.last m') p] := by
        rw [Finset.sum_eq_single (Fin.last (m' + 1))]
        · rw [oneFormToCLM_apply]
          have hfl : cinfFullFrame φ X (Fin.last (m' + 1)) p = X (Fin.last m') p := by
            change cinfFullFrame φ X (Fin.last m').succ p = X (Fin.last m') p
            rw [cinfFullFrame_succ]
          rw [hfl]
        · intro r _ hne
          rw [oneFormToCLM_apply]
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · change (B.repr w) 0 *
              cinfPfaffianForm φ X (Fin.last m') p ![cinfPrefix φ X (Fin.last (m' + 1)) 0 p] = 0
            rw [cinfPrefix_zero, cinfPfaffianForm_apply_odeVectorField, mul_zero]
          · have hjne : j ≠ Fin.last m' := fun heq ↦ hne (congrArg Fin.succ heq)
            rw [cinfFullFrame_succ, cinfPfaffianForm_apply_vecField_of_ne φ X hjne p, mul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      simp only [map_smul, smul_eq_mul] at h1
      rw [hsum_eq] at h1
      exact (mul_eq_zero.mp h1).resolve_right
        (hC.cinfPfaffianForm_apply_vecField_self_ne_zero (Fin.last m') hp)
    refine mem_oneFormKer_iff.mpr ?_
    change dFunc I U p ![w] = 0
    rw [dFunc_apply_of_isOpen I hU hp, Matrix.cons_val_zero, hw_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
    · change (B.repr w) 0 * fderiv ℝ I p (cinfPrefix φ X (Fin.last (m' + 1)) 0 p) = 0
      rw [cinfPrefix_zero, hsys.1, mul_zero]
    · rcases eq_or_ne j (Fin.last m') with rfl | hjne
      · have hfl : (Fin.last m').succ = Fin.last (m' + 1) := rfl
        rw [hfl, hlast_zero, zero_mul]
      · have hjlt : j.val < m' := Nat.lt_of_le_of_ne (Fin.le_last j) (Fin.val_ne_of_ne hjne)
        have hjeq : j = ⟨j.val, Nat.lt_succ_of_lt hjlt⟩ := Fin.ext rfl
        rw [cinfFullFrame_succ, hjeq, hsys.2 ⟨j.val, hjlt⟩, mul_zero]

/-! ### 2. Frobenius local existence of the first integral $I_m$ (Step 2) -/

/-- The rank-$(m'+1)$ prefix frame $(Z, X_1, \ldots, X_{m'})$ of a $\mathcal{C}^\infty$-structure
on $U$ is a smooth constant-rank distribution frame on $U$ (including when $m' = 0$). -/
private theorem IsCInfStructureOn.smoothRank_prefix_pred {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U) :
    IsSmoothRankDistributionOn U (cinfPrefix φ X ⟨m', by omega⟩) := by
  cases m' with
  | zero =>
    rw [isSmoothRankDistributionOn_iff]
    refine ⟨fun i ↦ ?_, fun p _ ↦ ?_⟩
    · fin_cases i
      simpa [cinfPrefix_zero] using contDiffOn_odeVectorField hC.contDiffOn_rhs
    · have h0 : (fun i : Fin 1 ↦ cinfPrefix φ X (0 : Fin 2) i p) = fun _ ↦ odeVectorField φ p :=
        funext fun i ↦ by fin_cases i; exact congrFun (cinfPrefix_zero φ X (0 : Fin 2)) p
      change LinearIndependent ℝ (fun i : Fin 1 ↦ cinfPrefix φ X (0 : Fin 2) i p)
      rw [h0, linearIndependent_unique_iff]
      exact odeVectorField_ne_zero φ p
  | succ k' =>
    exact hC.smoothRank_prefix ⟨k', by omega⟩

/-- The rank-$(m'+1)$ prefix distribution $\mathcal{S}(\{Z, X_1, \ldots, X_{m'}\})$ of a
$\mathcal{C}^\infty$-structure on $U$ is involutive on $U$ (including when $m' = 0$). -/
private theorem IsCInfStructureOn.involutive_prefix_pred {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U) (hU : IsOpen U) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, JetSpace (m' + 1))
      (spanDist (cinfPrefix φ X ⟨m', by omega⟩)) U := by
  cases m' with
  | zero =>
    rw [isInvolutiveDistributionOn_iff_lieBracketWithin_mem hU hC.smoothRank_prefix_pred]
    intro a b p _
    fin_cases a; fin_cases b
    simp only [VectorField.lieBracketWithin_self, Pi.zero_apply]
    exact Submodule.zero_mem _
  | succ k' =>
    exact hC.involutive_prefix ⟨k', by omega⟩

/-- **Local Frobenius existence of $I_m$ (Step 2)**: around any point $p_0 \in U$ of a
$\mathcal{C}^\infty$-structure $(X_1, \ldots, X_m)$ on an open set $U$, there exist an open
neighborhood $V \subseteq U$ of $p_0$ and a smooth first integral $I : J^{m-1}(\mathbb{R},
\mathbb{R}) \to \mathbb{R}$ such that $dI(p) \neq 0$ and $dI(p) \wedge \omega_m(p) = 0$ for all
$p \in V$. -/
theorem IsCInfStructureOn.exists_firstIntegral_last {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hU : IsOpen U) (hC : IsCInfStructureOn φ X U)
    {p₀ : JetSpace (m' + 1)} (hp₀ : p₀ ∈ U) :
    ∃ (V : Set (JetSpace (m' + 1))) (I : JetSpace (m' + 1) → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ I V ∧
        (∀ p ∈ V, fderiv ℝ I p ≠ 0) ∧
        ∀ p ∈ V, wedgeForm (dFunc I V) (cinfPfaffianForm φ X (Fin.last m')) p = 0 := by
  obtain ⟨V, I, hV_open, hp₀V, hVU, hI_smooth, hdI_ne, hY_ker⟩ :=
    exists_firstIntegral_of_involutive_rank_lt hU hC.smoothRank_prefix_pred
      (hC.involutive_prefix_pred hU) (Nat.lt_succ_self (m' + 1)) hp₀
  refine ⟨V, I, hV_open, hp₀V, hVU, hI_smooth, hdI_ne, fun p hpV ↦ ?_⟩
  rw [(hC.mono hVU).wedgeForm_dFunc_last_eq_zero_iff hV_open
    (hI_smooth.differentiableOn (by simp)) hpV]
  refine ⟨?_, fun j ↦ ?_⟩
  · simpa [cinfPrefix_zero] using hY_ker p hpV 0
  · simpa [cinfPrefix_succ] using hY_ker p hpV j.succ

/-! ### 3. Inductive stepwise Pfaffian reduction chain (Steps 3–6) -/

/-- Auxiliary downward composition $\iota_m \circ \cdots \circ \iota_{r+1}$ for $r + d = m$. -/
def pfaffianComposeFromAux {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)) :
    ∀ (d r : ℕ), r + d = m → (Fin (r + 1) → ℝ) → JetSpace m
  | 0, _, hdr => hdr ▸ id
  | d + 1, r, hdr =>
    let k : Fin m := ⟨r, by omega⟩
    pfaffianComposeFromAux param d (r + 1) (by omega) ∘ param k

/-- Partial composition $\iota_m \circ \cdots \circ \iota_{j+1} : \mathbb{R}^{j+1} \to
J^{m-1}(\mathbb{R}, \mathbb{R})$ of the reduction parametrizations from stage $j$ up to the
ambient jet space. -/
def pfaffianComposeFrom {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ))
    (j : Fin (m + 1)) : (Fin (j.val + 1) → ℝ) → JetSpace m :=
  pfaffianComposeFromAux param (m - j.val) j.val
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

/-- Unfolding formula for `pfaffianComposeFrom`. -/
theorem pfaffianComposeFrom_def {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ))
    (j : Fin (m + 1)) :
    pfaffianComposeFrom param j =
      pfaffianComposeFromAux param (m - j.val) j.val
        (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) := by rfl

/-- At the top index `Fin.last m`, `pfaffianComposeFrom param (Fin.last m)` is the identity. -/
@[simp, grind =]
theorem pfaffianComposeFrom_last {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)) :
    pfaffianComposeFrom param (Fin.last m) = id := by
  rw [pfaffianComposeFrom_def]
  have hsub : m - (Fin.last m).val = 0 := Nat.sub_self m
  generalize_proofs h1
  revert h1
  rw [hsub]
  intro h1
  rfl

/-- Stepping down from `k.succ` to `k.castSucc` precomposes with `param k`. -/
theorem pfaffianComposeFrom_castSucc {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ))
    (k : Fin m) :
    pfaffianComposeFrom param k.castSucc = pfaffianComposeFrom param k.succ ∘ param k := by
  rw [pfaffianComposeFrom_def, pfaffianComposeFrom_def]
  have hsub : m - (k.castSucc).val = (m - (k.succ).val) + 1 := by simp; omega
  generalize_proofs h1 h2
  revert h1
  rw [hsub]
  intro h1
  rfl

/-- **Stepwise Pfaffian reduction chain (Steps 2–6)**: nested open domains $U_1, \ldots, U_{m+1} =
U$, local parametrizations $\iota_k : U_k \to U_{k+1}$, and first integrals $I_k$ on $U_{k+1}$
such that $\iota_k(U_k) \subseteq \{I_k = C_k\}$, $dI_k \neq 0$ on $U_{k+1}$, and
$dI_k \wedge (\iota_m \circ \cdots \circ \iota_{k+1})^* \omega_k = 0$ on $U_{k+1}$. -/
structure PfaffianReductionChain {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) (U : Set (JetSpace m)) where
  /-- Open domains $U_{j+1} \subseteq \mathbb{R}^{j+1}$ for $0 \le j \le m$. -/
  domain : ∀ j : Fin (m + 1), Set (Fin (j.val + 1) → ℝ)
  /-- Each domain $U_{j+1}$ is open. -/
  isOpen_domain : ∀ j : Fin (m + 1), IsOpen (domain j)
  /-- The top domain $U_{m+1}$ equals $U$. -/
  domain_last : domain (Fin.last m) = U
  /-- Local parametrizations $\iota_{k+1} : \mathbb{R}^{k+1} \to \mathbb{R}^{k+2}$ for
  $0 \le k < m$. -/
  param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)
  /-- Smoothness of each parametrization $\iota_{k+1}$ on $U_{k+1}$. -/
  contDiffOn_param : ∀ k : Fin m, ContDiffOn ℝ ∞ (param k) (domain k.castSucc)
  /-- Each parametrization $\iota_{k+1}$ maps $U_{k+1}$ into $U_{k+2}$. -/
  mapsTo_param : ∀ k : Fin m, Set.MapsTo (param k) (domain k.castSucc) (domain k.succ)
  /-- First integrals $I_{k+1} : \mathbb{R}^{k+2} \to \mathbb{R}$ at each reduction stage. -/
  firstIntegral : ∀ k : Fin m, (Fin (k.val + 2) → ℝ) → ℝ
  /-- Smoothness of $I_{k+1}$ on $U_{k+2}$. -/
  contDiffOn_firstIntegral : ∀ k : Fin m, ContDiffOn ℝ ∞ (firstIntegral k) (domain k.succ)
  /-- Non-degeneracy $dI_{k+1} \neq 0$ on $U_{k+2}$. -/
  fderiv_firstIntegral_ne_zero : ∀ k : Fin m, ∀ p ∈ domain k.succ,
    fderiv ℝ (firstIntegral k) p ≠ 0
  /-- Level-set constants $C_{k+1} \in \mathbb{R}$. -/
  levelConst : Fin m → ℝ
  /-- Each parametrization $\iota_{k+1}$ maps $U_{k+1}$ into the level set $\{I_{k+1} =
  C_{k+1}\}$. -/
  param_mem_levelSet : ∀ k : Fin m, ∀ q ∈ domain k.castSucc,
    param k q ∈ levelSet (firstIntegral k) (levelConst k)
  /-- Integrability equation $dI_{k+1} \wedge (\iota_m \circ \cdots \circ \iota_{k+2})^*
  \omega_{k+1} = 0$ on $U_{k+2}$. -/
  wedgeForm_firstIntegral_eq_zero : ∀ k : Fin m, ∀ p ∈ domain k.succ,
    wedgeForm (dFunc (firstIntegral k) Set.univ)
      (pullbackForm (pfaffianComposeFrom param k.succ) (cinfPfaffianForm φ X k)) p = 0

/-- Full composed parametrization $\iota_m \circ \cdots \circ \iota_1 : \mathbb{R}^1 \to
J^{m-1}(\mathbb{R}, \mathbb{R})$ of a `PfaffianReductionChain`. -/
def PfaffianReductionChain.fullParam {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) : (Fin 1 → ℝ) → JetSpace m :=
  pfaffianComposeFrom chain.param 0

/-- Unfolding formula for `PfaffianReductionChain.fullParam`. -/
theorem PfaffianReductionChain.fullParam_def {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) :
    chain.fullParam = pfaffianComposeFrom chain.param 0 := by rfl

/-- Each partial composition `pfaffianComposeFrom chain.param j` maps `chain.domain j` into `U`. -/
theorem PfaffianReductionChain.mapsTo_composeFrom {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (j : Fin (m + 1)) :
    Set.MapsTo (pfaffianComposeFrom chain.param j) (chain.domain j) U := by
  have hall : ∀ (d r : ℕ) (hr : r < m + 1), m - r = d →
      Set.MapsTo (pfaffianComposeFrom chain.param ⟨r, hr⟩) (chain.domain ⟨r, hr⟩) U := by
    intro d
    induction d with
    | zero =>
      intro r hr hd
      have hrm : r = m := by omega
      have hfin : (⟨r, hr⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hrm
      rw [hfin, pfaffianComposeFrom_last]
      intro p hp
      rwa [← chain.domain_last]
    | succ d ih =>
      intro r hr hd
      let k : Fin m := ⟨r, by omega⟩
      change Set.MapsTo (pfaffianComposeFrom chain.param k.castSucc)
        (chain.domain k.castSucc) U
      rw [pfaffianComposeFrom_castSucc]
      exact (ih (r + 1) (by omega) (by omega)).comp (chain.mapsTo_param k)
  exact hall (m - j.val) j.val j.isLt rfl

/-- Each partial composition `pfaffianComposeFrom chain.param j` is $\mathcal{C}^\infty$ on
`chain.domain j`. -/
theorem PfaffianReductionChain.contDiffOn_composeFrom {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (j : Fin (m + 1)) :
    ContDiffOn ℝ ∞ (pfaffianComposeFrom chain.param j) (chain.domain j) := by
  have hall : ∀ (d r : ℕ) (hr : r < m + 1), m - r = d →
      ContDiffOn ℝ ∞ (pfaffianComposeFrom chain.param ⟨r, hr⟩) (chain.domain ⟨r, hr⟩) := by
    intro d
    induction d with
    | zero =>
      intro r hr hd
      have hrm : r = m := by omega
      have hfin : (⟨r, hr⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hrm
      rw [hfin, pfaffianComposeFrom_last]
      exact contDiffOn_id
    | succ d ih =>
      intro r hr hd
      let k : Fin m := ⟨r, by omega⟩
      change ContDiffOn ℝ ∞ (pfaffianComposeFrom chain.param k.castSucc)
        (chain.domain k.castSucc)
      rw [pfaffianComposeFrom_castSucc]
      exact (ih (r + 1) (by omega) (by omega)).comp
        (chain.contDiffOn_param k) (chain.mapsTo_param k)
  exact hall (m - j.val) j.val j.isLt rfl

/-- At stage $j$, the partial composition $\iota_m \circ \cdots \circ \iota_{j+1}$ annihilates
every Pfaffian $1$-form $\omega_{i+1}$ with $j \le i < m$ on $U_{j+1}$. -/
theorem PfaffianReductionChain.pullbackForm_composeFrom_eq_zero {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (j : Fin (m + 1)) (i : Fin m)
    (hji : j.val ≤ i.val) {q : Fin (j.val + 1) → ℝ} (hq : q ∈ chain.domain j) :
    pullbackForm (pfaffianComposeFrom chain.param j) (cinfPfaffianForm φ X i) q = 0 := by
  have hall : ∀ (d r : ℕ) (hr : r < m + 1), m - r = d → r ≤ i.val →
      ∀ {q : Fin (r + 1) → ℝ}, q ∈ chain.domain ⟨r, hr⟩ →
        pullbackForm (pfaffianComposeFrom chain.param ⟨r, hr⟩) (cinfPfaffianForm φ X i) q = 0 := by
    intro d
    induction d with
    | zero =>
      intro r hr hd hri _ _
      omega
    | succ d ih =>
      intro r hr hd hri q hq
      let k : Fin m := ⟨r, by omega⟩
      change pullbackForm (pfaffianComposeFrom chain.param k.castSucc)
        (cinfPfaffianForm φ X i) q = 0
      rw [pfaffianComposeFrom_castSucc]
      have hparam_diff : DifferentiableAt ℝ (chain.param k) q :=
        ((chain.contDiffOn_param k).differentiableOn (by simp)).differentiableAt
          ((chain.isOpen_domain k.castSucc).mem_nhds hq)
      have hcomp_diff : DifferentiableAt ℝ (pfaffianComposeFrom chain.param k.succ)
          (chain.param k q) :=
        ((chain.contDiffOn_composeFrom k.succ).differentiableOn (by simp)).differentiableAt
          ((chain.isOpen_domain k.succ).mem_nhds (chain.mapsTo_param k hq))
      rw [pullbackForm_comp_at hparam_diff hcomp_diff]
      rcases Nat.eq_or_lt_of_le hri with heq | hlt
      · have hik : k = i := Fin.ext heq
        have hI_diff : DifferentiableAt ℝ (chain.firstIntegral k) (chain.param k q) :=
          ((chain.contDiffOn_firstIntegral k).differentiableOn (by simp)).differentiableAt
            ((chain.isOpen_domain k.succ).mem_nhds (chain.mapsTo_param k hq))
        have hconst : ∀ᶠ r' in 𝓝 q,
            chain.firstIntegral k (chain.param k r') = chain.levelConst k := by
          filter_upwards [(chain.isOpen_domain k.castSucc).mem_nhds hq] with r' hr'
          exact mem_levelSet_iff.mp (chain.param_mem_levelSet k r' hr')
        have hres := pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero hI_diff hparam_diff
          (fderiv_comp_eq_zero_of_eventuallyEq_const hconst)
          (chain.fderiv_firstIntegral_ne_zero k (chain.param k q) (chain.mapsTo_param k hq))
          (chain.wedgeForm_firstIntegral_eq_zero k (chain.param k q) (chain.mapsTo_param k hq))
        rwa [← hik]
      · have hih := ih (r + 1) (by omega) (by omega) (by omega) (chain.mapsTo_param k hq)
        change pullbackForm (pfaffianComposeFrom chain.param k.succ) (cinfPfaffianForm φ X i)
          (chain.param k q) = 0 at hih
        ext v
        change pullbackForm (chain.param k)
          (pullbackForm (pfaffianComposeFrom chain.param k.succ) (cinfPfaffianForm φ X i)) q v = 0
        rw [pullbackForm_apply, hih]
        rfl
  exact hall (m - j.val) j.val j.isLt rfl hji hq

/-- **Main reduction theorem (Step 6)**: the composed parametrization
$\iota_m \circ \cdots \circ \iota_1 : U_1 \to U$ annihilates every Pfaffian $1$-form
$\omega_1, \ldots, \omega_m$ on $U_1$. -/
theorem PfaffianReductionChain.pullbackForm_eq_zero {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (i : Fin m) {q : Fin 1 → ℝ} (hq : q ∈ chain.domain 0) :
    pullbackForm chain.fullParam (cinfPfaffianForm φ X i) q = 0 :=
  chain.pullbackForm_composeFrom_eq_zero 0 i (Nat.zero_le _) hq

private lemma cinfPrefix_congr_idx {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) {i₁ i₂ : Fin (m + 1)} (hi : i₁ = i₂)
    (hval : i₁.val + 1 = i₂.val + 1) (r : Fin (i₁.val + 1)) :
    cinfPrefix φ X i₁ r = cinfPrefix φ X i₂ (Fin.cast hval r) := by
  subst hi; rfl

private theorem IsCInfStructureOn.smoothRank_prefix_le {m : ℕ}
    {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) (k : Fin m) :
    IsSmoothRankDistributionOn U (cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hfin1 : ∀ i : Fin (k.val + 1), i = 0 := fun i ↦ by
      have hi : i.val = 0 := Nat.lt_one_iff.mp (by simpa [hk0] using i.isLt)
      exact Fin.ext (by simp [hi])
    rw [isSmoothRankDistributionOn_iff]
    refine ⟨fun i ↦ ?_, fun p _ ↦ ?_⟩
    · have hfun : cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ i = odeVectorField φ := by
        rw [hfin1 i, cinfPrefix_zero]
      rw [hfun]
      exact contDiffOn_odeVectorField hC.contDiffOn_rhs
    · have h0 : (fun i : Fin (k.val + 1) ↦
          cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ i p) =
          fun _ ↦ odeVectorField φ p := by
        ext i j
        rw [hfin1 i, cinfPrefix_zero]
      rw [h0]
      have : Unique (Fin (k.val + 1)) := ⟨⟨0⟩, hfin1⟩
      rw [linearIndependent_unique_iff]
      exact odeVectorField_ne_zero φ p
  · have hr : k.val - 1 < m := by omega
    let k' : Fin m := ⟨k.val - 1, hr⟩
    have hidx : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) = k'.succ :=
      Fin.ext (by simp [k']; omega)
    have hval : k.val + 1 = k'.succ.val + 1 := by simp [k']; omega
    have hframe := hC.smoothRank_prefix k'
    rw [isSmoothRankDistributionOn_iff] at hframe ⊢
    refine ⟨fun i ↦ ?_, fun p hp ↦ ?_⟩
    · have hfun : cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ i =
          cinfPrefix φ X k'.succ (Fin.cast hval i) :=
        cinfPrefix_congr_idx φ X hidx hval i
      rw [hfun]
      exact hframe.1 (Fin.cast hval i)
    · have hli := hframe.2 p hp
      have hcomp : (fun i : Fin (k.val + 1) ↦
          cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ i p) =
          (fun i : Fin (k'.succ.val + 1) ↦ cinfPrefix φ X k'.succ i p) ∘ Fin.cast hval := by
        ext i j; exact congrFun (congrFun (cinfPrefix_congr_idx φ X hidx hval i) p) j
      rw [hcomp]
      exact hli.comp (Fin.cast hval) (Fin.cast_injective hval)

private theorem IsCInfStructureOn.involutive_prefix_le {m : ℕ}
    {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (hC : IsCInfStructureOn φ X U) (hU : IsOpen U) (k : Fin m) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, JetSpace m)
      (spanDist (cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)) U := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [isInvolutiveDistributionOn_iff_lieBracketWithin_mem hU (hC.smoothRank_prefix_le k)]
    intro a b p _
    have ha : a.val = 0 := Nat.lt_one_iff.mp (by simpa [hk0] using a.isLt)
    have hb : b.val = 0 := Nat.lt_one_iff.mp (by simpa [hk0] using b.isLt)
    have hab : a = b := Fin.ext (ha.trans hb.symm)
    rw [hab, VectorField.lieBracketWithin_self, Pi.zero_apply]
    exact Submodule.zero_mem _
  · have hr : k.val - 1 < m := by omega
    let k' : Fin m := ⟨k.val - 1, hr⟩
    have hidx : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) = k'.succ :=
      Fin.ext (by simp [k']; omega)
    have hval : k.val + 1 = k'.succ.val + 1 := by simp [k']; omega
    have hspan : spanDist (cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
        spanDist (cinfPrefix φ X k'.succ) := by
      ext p v
      simp only [spanDist_def]
      have hrange : (Set.range fun i : Fin (k.val + 1) ↦
            cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ i p) =
          Set.range fun i : Fin (k'.succ.val + 1) ↦ cinfPrefix φ X k'.succ i p := by
        ext w; simp only [Set.mem_range]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨Fin.cast hval i, congrFun (cinfPrefix_congr_idx φ X hidx hval i).symm p⟩
        · rintro ⟨i, rfl⟩
          exact ⟨Fin.cast hval.symm i,
            congrFun (cinfPrefix_congr_idx φ X hidx.symm hval.symm i).symm p⟩
      rw [hrange]
    rw [hspan]
    exact hC.involutive_prefix k'

/-- **Local Frobenius existence at arbitrary reduction stage $k$ (Steps 2, 5–6)**: given a
$\mathcal{C}^\infty$-structure $(X_1, \ldots, X_m)$ on an open set $U \subseteq J^{m-1}(\mathbb{R},
\mathbb{R})$, a stage $k : \mathrm{Fin}\, m$ (for $\omega_{k+1}$), and a $\mathcal{C}^\infty$
immersion $\psi : W \to U$ from an open set $W \subseteq \mathbb{R}^{k+2}$ annihilating all higher
Pfaffian forms $\psi^* \omega_i = 0$ ($k < i < m$), around any $q_0 \in W$ there exist an open
neighborhood $V \subseteq W$ of $q_0$, a $\mathcal{C}^\infty$ first integral $I$ on $V$ with
$dI \neq 0$ and $dI \wedge \psi^* \omega_{k+1} = 0$ on $V$, and a $\mathcal{C}^\infty$ level-set
immersion $\iota : W_{\mathrm{next}} \to V$ on an open neighborhood $W_{\mathrm{next}} \subseteq
\mathbb{R}^{k+1}$ of $0$ with $\iota(0) = q_0$ and $I(\iota(r)) = I(q_0)$. -/
theorem IsCInfStructureOn.exists_firstIntegral_stage {m : ℕ}
    {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m}
    {U : Set (JetSpace m)} (hU : IsOpen U) (hC : IsCInfStructureOn φ X U)
    (k : Fin m) {W : Set (Fin (k.val + 2) → ℝ)} (hW : IsOpen W)
    {ψ : (Fin (k.val + 2) → ℝ) → JetSpace m} (hψ : ContDiffOn ℝ ∞ ψ W)
    (hψU : Set.MapsTo ψ W U) (hψ_inj : ∀ q ∈ W, Function.Injective (fderiv ℝ ψ q))
    (hψ_pull : ∀ i : Fin m, k.val < i.val → ∀ q ∈ W,
      pullbackForm ψ (cinfPfaffianForm φ X i) q = 0)
    {q₀ : Fin (k.val + 2) → ℝ} (hq₀ : q₀ ∈ W) :
    ∃ (V : Set (Fin (k.val + 2) → ℝ)) (I : (Fin (k.val + 2) → ℝ) → ℝ)
      (W_next : Set (Fin (k.val + 1) → ℝ))
      (ι : (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)),
      IsOpen V ∧ q₀ ∈ V ∧ V ⊆ W ∧ ContDiffOn ℝ ∞ I V ∧
        (∀ q ∈ V, fderiv ℝ I q ≠ 0) ∧
        (∀ q ∈ V, wedgeForm (dFunc I Set.univ)
          (pullbackForm ψ (cinfPfaffianForm φ X k)) q = 0) ∧
        IsOpen W_next ∧ (0 : Fin (k.val + 1) → ℝ) ∈ W_next ∧ ι 0 = q₀ ∧
        ContDiffOn ℝ ∞ ι W_next ∧ Set.MapsTo ι W_next V ∧
        (∀ r ∈ W_next, I (ι r) = I q₀) ∧
        ∀ r ∈ W_next, Function.Injective (fderiv ℝ ι r) := by
  classical
  have : NeZero m := ⟨Nat.ne_zero_of_lt k.isLt⟩
  have hψ_range : ∀ q ∈ W,
      LinearMap.range (fderiv ℝ ψ q).toLinearMap = spanDist (cinfPrefix φ X k.succ) (ψ q) := by
    intro q hq
    let S₁ : Submodule ℝ (JetSpace m) := LinearMap.range (fderiv ℝ ψ q).toLinearMap
    let S₂ : Submodule ℝ (JetSpace m) :=
      Submodule.span ℝ (Set.range fun i ↦ cinfPrefix φ X k.succ i (ψ q))
    have hS₂ : S₂ = spanDist (cinfPrefix φ X k.succ) (ψ q) := by
      ext v; rw [spanDist_def]
    have hle : S₁ ≤ S₂ := by
      rintro _ ⟨v, rfl⟩
      let w : TangentSpace 𝓘(ℝ, JetSpace m) (ψ q) := fderiv ℝ ψ q v
      have hw : w ∈ spanDist (cinfPrefix φ X k.succ) (ψ q) := by
        rw [hC.mem_spanDist_cinfPrefix_iff_forall_cinfPfaffianForm_eq_zero (hψU hq) k.succ]
        intro i hi
        have hki : k.val < i.val := hi
        have h0 := hψ_pull i hki q hq
        have hval := congrFun (congrArg DFunLike.coe h0) ![v]
        simpa [pullbackForm_apply, w] using hval
      rwa [hS₂]
    have hfin1 : Module.finrank ℝ S₁ = k.val + 2 := by
      rw [LinearMap.finrank_range_of_inj (hψ_inj q hq), Module.finrank_fin_fun]
    have hfin2 : Module.finrank ℝ S₂ = k.val + 2 := by
      have hli := (hC.smoothRank_prefix k).linearIndependent (hψU hq)
      rw [finrank_span_eq_card (R := ℝ) hli, Fintype.card_fin]
      simp
    have heq : S₁ = S₂ := Submodule.eq_of_le_of_finrank_le hle (by rw [hfin1, hfin2])
    exact heq.trans hS₂
  let Y : Fin (k.val + 1) → JetSpace m → JetSpace m :=
    cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have hY_mem : ∀ q ∈ W, ∀ j : Fin (k.val + 1),
      Y j (ψ q) ∈ LinearMap.range (fderiv ℝ ψ q).toLinearMap := fun q hq j ↦ by
    rw [hψ_range q hq]
    exact spanDist_cinfPrefix_mono φ X (Fin.le_iff_val_le_val.mpr (by simp)) (ψ q)
      (apply_mem_spanDist Y j (ψ q))
  obtain ⟨V, I, Y_tilde, hV_open, hq₀V, hVW, hI_smooth, hdI_ne,
      hYtilde_frame, hrel, hYtilde_ker⟩ :=
    exists_pullback_firstIntegral_of_involutive_rank_lt hW hU hψ hψU hψ_inj
      (hC.smoothRank_prefix_le k) (hC.involutive_prefix_le hU k) hY_mem (by simp) hq₀
  have hwedge : ∀ q ∈ V,
      wedgeForm (dFunc I Set.univ) (pullbackForm ψ (cinfPfaffianForm φ X k)) q = 0 := by
    intro q hqV
    let η := pullbackForm ψ (cinfPfaffianForm φ X k)
    have hqW : q ∈ W := hVW hqV
    have hqU : ψ q ∈ U := hψU hqW
    have hXk_mem : X k (ψ q) ∈ LinearMap.range (fderiv ℝ ψ q).toLinearMap := by
      rw [hψ_range q hqW]
      have heq : X k = cinfPrefix φ X k.succ (Fin.last (k.val + 1)) := by
        simpa using (cinfPrefix_succ φ X k.succ (Fin.last k.val)).symm
      rw [heq]
      exact apply_mem_spanDist (cinfPrefix φ X k.succ) _ (ψ q)
    obtain ⟨v₀, hv₀⟩ := hXk_mem
    have hv₀' : fderiv ℝ ψ q v₀ = X k (ψ q) := hv₀
    have hη_ne : η q ≠ 0 := by
      intro h0
      apply hC.cinfPfaffianForm_apply_vecField_self_ne_zero k hqU
      have hv : η q ![v₀] = 0 := by simp [h0]
      rw [pullbackForm_apply] at hv
      have hvec : (fun i : Fin 1 ↦ fderiv ℝ ψ q (![v₀] i)) = ![X k (ψ q)] := by
        ext r s; fin_cases r; exact congrFun hv₀' s
      rwa [hvec] at hv
    rw [wedgeForm_one_one_eq_zero_iff (dFunc I Set.univ) η q hη_ne]
    have hle : spanDist Y_tilde q ≤ oneFormKer η q := by
      rw [spanDist_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      let v : TangentSpace 𝓘(ℝ, Fin (k.val + 2) → ℝ) q := Y_tilde j q
      change v ∈ oneFormKer η q
      rw [mem_oneFormKer_iff]
      let w : TangentSpace 𝓘(ℝ, JetSpace m) (ψ q) := fderiv ℝ ψ q (Y_tilde j q)
      have hmemY : w ∈ spanDist (cinfPrefix φ X ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (ψ q) := by
        rw [show w = Y j (ψ q) from hrel q hqV j]
        exact apply_mem_spanDist Y j (ψ q)
      rw [hC.mem_spanDist_cinfPrefix_iff_forall_cinfPfaffianForm_eq_zero hqU] at hmemY
      have h0 := hmemY k (le_refl _)
      simpa [η, pullbackForm_apply, v, w] using h0
    have hfin_ker : Module.finrank ℝ (oneFormKer η q) ≤ k.val + 1 := by
      have hne_top : oneFormKer η q ≠ ⊤ := by
        intro htop
        apply hη_ne
        ext u
        have hu : (u 0 : TangentSpace 𝓘(ℝ, Fin (k.val + 2) → ℝ) q) ∈ oneFormKer η q := by
          rw [htop]; trivial
        have hu0 : η q ![u 0] = 0 := mem_oneFormKer_iff.mp hu
        have heq : u = ![u 0] := by ext r; fin_cases r; rfl
        rw [heq]; exact hu0
      have hlt := Submodule.finrank_lt hne_top
      have htriv : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin (k.val + 2) → ℝ) q) = k.val + 2 :=
        Module.finrank_fin_fun ℝ
      omega
    have heq_ker : spanDist Y_tilde q = oneFormKer η q :=
      Submodule.eq_of_le_of_finrank_le hle
        (by rw [finrank_spanDist_eq hYtilde_frame hqV]; exact hfin_ker)
    rw [← heq_ker, spanDist_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    let v : TangentSpace 𝓘(ℝ, Fin (k.val + 2) → ℝ) q := Y_tilde j q
    change v ∈ oneFormKer (dFunc I Set.univ) q
    rw [mem_oneFormKer_iff, dFunc_apply_univ]
    exact hYtilde_ker q hqV j
  obtain ⟨W_next, ι, hWnext_open, h0_mem, hι_zero, hι_smooth, hι_maps, hι_level, hι_inj⟩ :=
    exists_levelSet_param_of_fderiv_ne_zero hV_open hI_smooth hq₀V (hdI_ne q₀ hq₀V)
  exact ⟨V, I, W_next, ι, hV_open, hq₀V, hVW, hI_smooth, hdI_ne, hwedge,
    hWnext_open, h0_mem, hι_zero, hι_smooth, hι_maps, hι_level, hι_inj⟩

/-- Congruence of `pfaffianComposeFrom` when parameters agree for all stages `k ≥ j`. -/
theorem pfaffianComposeFrom_congr {m : ℕ}
    {param₁ param₂ : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)}
    (j : Fin (m + 1)) (h : ∀ k : Fin m, j.val ≤ k.val → param₁ k = param₂ k) :
    pfaffianComposeFrom param₁ j = pfaffianComposeFrom param₂ j := by
  have hall : ∀ (d r : ℕ) (hdr : r + d = m),
      (∀ k : Fin m, r ≤ k.val → param₁ k = param₂ k) →
      pfaffianComposeFromAux param₁ d r hdr = pfaffianComposeFromAux param₂ d r hdr := by
    intro d
    induction d with
    | zero => intro r hdr _; rfl
    | succ d ih =>
      intro r hdr hpar
      have hk : param₁ ⟨r, by omega⟩ = param₂ ⟨r, by omega⟩ := hpar ⟨r, by omega⟩ le_rfl
      have hih := ih (r + 1) (by omega) fun k hk' ↦ hpar k (by omega)
      funext q
      change pfaffianComposeFromAux param₁ d (r + 1) (by omega) (param₁ ⟨r, by omega⟩ q) =
        pfaffianComposeFromAux param₂ d (r + 1) (by omega) (param₂ ⟨r, by omega⟩ q)
      rw [hk, hih]
  rw [pfaffianComposeFrom_def, pfaffianComposeFrom_def]
  exact hall (m - j.val) j.val (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) h

private structure PartialPfaffianChain {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) (U : Set (JetSpace m)) (p₀ : JetSpace m)
    (r : ℕ) (hr : r ≤ m) where
  domain : ∀ j : Fin (m + 1), Set (Fin (j.val + 1) → ℝ)
  isOpen_domain : ∀ j : Fin (m + 1), IsOpen (domain j)
  domain_last_subset : domain (Fin.last m) ⊆ U
  param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)
  contDiffOn_param : ∀ k : Fin m, r ≤ k.val → ContDiffOn ℝ ∞ (param k) (domain k.castSucc)
  mapsTo_param : ∀ k : Fin m, r ≤ k.val →
    Set.MapsTo (param k) (domain k.castSucc) (domain k.succ)
  inj_param : ∀ k : Fin m, r ≤ k.val → ∀ q ∈ domain k.castSucc,
    Function.Injective (fderiv ℝ (param k) q)
  firstIntegral : ∀ k : Fin m, (Fin (k.val + 2) → ℝ) → ℝ
  contDiffOn_firstIntegral : ∀ k : Fin m, r ≤ k.val →
    ContDiffOn ℝ ∞ (firstIntegral k) (domain k.succ)
  fderiv_firstIntegral_ne_zero : ∀ k : Fin m, r ≤ k.val →
    ∀ p ∈ domain k.succ, fderiv ℝ (firstIntegral k) p ≠ 0
  levelConst : Fin m → ℝ
  param_mem_levelSet : ∀ k : Fin m, r ≤ k.val → ∀ q ∈ domain k.castSucc,
    param k q ∈ levelSet (firstIntegral k) (levelConst k)
  wedgeForm_firstIntegral_eq_zero : ∀ k : Fin m, r ≤ k.val → ∀ p ∈ domain k.succ,
    wedgeForm (dFunc (firstIntegral k) Set.univ)
      (pullbackForm (pfaffianComposeFrom param k.succ) (cinfPfaffianForm φ X k)) p = 0
  q_bot : Fin (r + 1) → ℝ
  q_bot_mem : q_bot ∈ domain ⟨r, Nat.lt_succ_of_le hr⟩
  composeFrom_q_bot : pfaffianComposeFrom param ⟨r, Nat.lt_succ_of_le hr⟩ q_bot = p₀

private theorem PartialPfaffianChain.mapsTo_composeFrom {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)} {p₀ : JetSpace m}
    {r : ℕ} {hr : r ≤ m} (P : PartialPfaffianChain φ X U p₀ r hr)
    (j : Fin (m + 1)) (hrj : r ≤ j.val) :
    Set.MapsTo (pfaffianComposeFrom P.param j) (P.domain j) (P.domain (Fin.last m)) := by
  have hall : ∀ (d r' : ℕ) (hr' : r' < m + 1), m - r' = d → r ≤ r' →
      Set.MapsTo (pfaffianComposeFrom P.param ⟨r', hr'⟩) (P.domain ⟨r', hr'⟩)
        (P.domain (Fin.last m)) := by
    intro d
    induction d with
    | zero =>
      intro r' hr' hd _
      have hrm : r' = m := by omega
      subst hrm
      have hfin : (⟨r', hr'⟩ : Fin (r' + 1)) = Fin.last r' := rfl
      rw [hfin, pfaffianComposeFrom_last]
      exact Set.mapsTo_id _
    | succ d ih =>
      intro r' hr' hd hrr'
      let k : Fin m := ⟨r', by omega⟩
      change Set.MapsTo (pfaffianComposeFrom P.param k.castSucc) (P.domain k.castSucc)
        (P.domain (Fin.last m))
      rw [pfaffianComposeFrom_castSucc]
      exact (ih (r' + 1) (by omega) (by omega) (by omega)).comp (P.mapsTo_param k hrr')
  exact hall (m - j.val) j.val j.isLt rfl hrj

private theorem PartialPfaffianChain.contDiffOn_composeFrom {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)} {p₀ : JetSpace m}
    {r : ℕ} {hr : r ≤ m} (P : PartialPfaffianChain φ X U p₀ r hr)
    (j : Fin (m + 1)) (hrj : r ≤ j.val) :
    ContDiffOn ℝ ∞ (pfaffianComposeFrom P.param j) (P.domain j) := by
  have hall : ∀ (d r' : ℕ) (hr' : r' < m + 1), m - r' = d → r ≤ r' →
      ContDiffOn ℝ ∞ (pfaffianComposeFrom P.param ⟨r', hr'⟩) (P.domain ⟨r', hr'⟩) := by
    intro d
    induction d with
    | zero =>
      intro r' hr' hd _
      have hrm : r' = m := by omega
      subst hrm
      have hfin : (⟨r', hr'⟩ : Fin (r' + 1)) = Fin.last r' := rfl
      rw [hfin, pfaffianComposeFrom_last]
      exact contDiffOn_id
    | succ d ih =>
      intro r' hr' hd hrr'
      let k : Fin m := ⟨r', by omega⟩
      change ContDiffOn ℝ ∞ (pfaffianComposeFrom P.param k.castSucc) (P.domain k.castSucc)
      rw [pfaffianComposeFrom_castSucc]
      exact (ih (r' + 1) (by omega) (by omega) (by omega)).comp
        (P.contDiffOn_param k hrr') (P.mapsTo_param k hrr')
  exact hall (m - j.val) j.val j.isLt rfl hrj

private theorem PartialPfaffianChain.inj_composeFrom {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)} {p₀ : JetSpace m}
    {r : ℕ} {hr : r ≤ m} (P : PartialPfaffianChain φ X U p₀ r hr)
    (j : Fin (m + 1)) (hrj : r ≤ j.val) :
    ∀ q ∈ P.domain j, Function.Injective (fderiv ℝ (pfaffianComposeFrom P.param j) q) := by
  have hall : ∀ (d r' : ℕ) (hr' : r' < m + 1), m - r' = d → r ≤ r' →
      ∀ q ∈ P.domain ⟨r', hr'⟩,
        Function.Injective (fderiv ℝ (pfaffianComposeFrom P.param ⟨r', hr'⟩) q) := by
    intro d
    induction d with
    | zero =>
      intro r' hr' hd _ q _
      have hrm : r' = m := by omega
      subst hrm
      change Function.Injective (fderiv ℝ (pfaffianComposeFrom P.param (Fin.last r')) q)
      rw [pfaffianComposeFrom_last, fderiv_id]
      exact Function.injective_id
    | succ d ih =>
      intro r' hr' hd hrr' q hq
      let k : Fin m := ⟨r', by omega⟩
      change Function.Injective (fderiv ℝ (pfaffianComposeFrom P.param k.castSucc) q)
      rw [pfaffianComposeFrom_castSucc]
      have hparam_at : DifferentiableAt ℝ (P.param k) q :=
        ((P.contDiffOn_param k hrr').differentiableOn (by simp)).differentiableAt
          ((P.isOpen_domain k.castSucc).mem_nhds hq)
      have hcomp_at : DifferentiableAt ℝ (pfaffianComposeFrom P.param k.succ) (P.param k q) :=
        ((P.contDiffOn_composeFrom k.succ (by simp [k]; omega)).differentiableOn
          (by simp)).differentiableAt ((P.isOpen_domain k.succ).mem_nhds (P.mapsTo_param k hrr' hq))
      rw [fderiv_comp q hcomp_at hparam_at]
      exact (ih (r' + 1) (by omega) (by omega) (by omega) (P.param k q)
        (P.mapsTo_param k hrr' hq)).comp (P.inj_param k hrr' q hq)
  exact hall (m - j.val) j.val j.isLt rfl hrj

private theorem PartialPfaffianChain.pullbackForm_composeFrom_eq_zero {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)} {p₀ : JetSpace m}
    {r : ℕ} {hr : r ≤ m} (P : PartialPfaffianChain φ X U p₀ r hr)
    (j : Fin (m + 1)) (hrj : r ≤ j.val) (i : Fin m) (hji : j.val ≤ i.val)
    {q : Fin (j.val + 1) → ℝ} (hq : q ∈ P.domain j) :
    pullbackForm (pfaffianComposeFrom P.param j) (cinfPfaffianForm φ X i) q = 0 := by
  have hall : ∀ (d r' : ℕ) (hr' : r' < m + 1), m - r' = d → r ≤ r' → r' ≤ i.val →
      ∀ {q : Fin (r' + 1) → ℝ}, q ∈ P.domain ⟨r', hr'⟩ →
        pullbackForm (pfaffianComposeFrom P.param ⟨r', hr'⟩) (cinfPfaffianForm φ X i) q = 0 := by
    intro d
    induction d with
    | zero => intro r' hr' hd _ hri _ _; omega
    | succ d ih =>
      intro r' hr' hd hrr' hri q hq
      let k : Fin m := ⟨r', by omega⟩
      change pullbackForm (pfaffianComposeFrom P.param k.castSucc)
        (cinfPfaffianForm φ X i) q = 0
      rw [pfaffianComposeFrom_castSucc]
      have hparam_diff : DifferentiableAt ℝ (P.param k) q :=
        ((P.contDiffOn_param k hrr').differentiableOn (by simp)).differentiableAt
          ((P.isOpen_domain k.castSucc).mem_nhds hq)
      have hcomp_diff : DifferentiableAt ℝ (pfaffianComposeFrom P.param k.succ) (P.param k q) :=
        ((P.contDiffOn_composeFrom k.succ (by simp [k]; omega)).differentiableOn
          (by simp)).differentiableAt ((P.isOpen_domain k.succ).mem_nhds (P.mapsTo_param k hrr' hq))
      rw [pullbackForm_comp_at hparam_diff hcomp_diff]
      rcases Nat.eq_or_lt_of_le hri with heq | hlt
      · have hik : k = i := Fin.ext heq
        have hI_diff : DifferentiableAt ℝ (P.firstIntegral k) (P.param k q) :=
          ((P.contDiffOn_firstIntegral k hrr').differentiableOn (by simp)).differentiableAt
            ((P.isOpen_domain k.succ).mem_nhds (P.mapsTo_param k hrr' hq))
        have hconst : ∀ᶠ r'' in 𝓝 q,
            P.firstIntegral k (P.param k r'') = P.levelConst k := by
          filter_upwards [(P.isOpen_domain k.castSucc).mem_nhds hq] with r'' hr''
          exact mem_levelSet_iff.mp (P.param_mem_levelSet k hrr' r'' hr'')
        have hres := pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero hI_diff hparam_diff
          (fderiv_comp_eq_zero_of_eventuallyEq_const hconst)
          (P.fderiv_firstIntegral_ne_zero k hrr' (P.param k q) (P.mapsTo_param k hrr' hq))
          (P.wedgeForm_firstIntegral_eq_zero k hrr' (P.param k q) (P.mapsTo_param k hrr' hq))
        rwa [← hik]
      · have hih := ih (r' + 1) (by omega) (by omega) (by omega) (by omega)
          (P.mapsTo_param k hrr' hq)
        change pullbackForm (pfaffianComposeFrom P.param k.succ) (cinfPfaffianForm φ X i)
          (P.param k q) = 0 at hih
        ext v
        change pullbackForm (P.param k)
          (pullbackForm (pfaffianComposeFrom P.param k.succ) (cinfPfaffianForm φ X i)) q v = 0
        rw [pullbackForm_apply, hih]
        rfl
  exact hall (m - j.val) j.val j.isLt rfl hrj hji hq

/-- **Local existence of a full Pfaffian reduction chain (Steps 2–6)**: for any
$\mathcal{C}^\infty$-structure $(X_1, \ldots, X_m)$ on an open set $U \subseteq J^{m-1}(\mathbb{R},
\mathbb{R})$ and any $p_0 \in U$, there exist an open neighborhood $V \subseteq U$ of $p_0$, a
`PfaffianReductionChain φ X V`, and a base parameter $q_0 \in U_1$ such that
$(\iota_m \circ \cdots \circ \iota_1)(q_0) = p_0$ and $\iota_m \circ \cdots \circ \iota_1$ is
an immersion on $U_1$. -/
theorem IsCInfStructureOn.exists_pfaffianReductionChain {m : ℕ}
    {φ : JetSpace m → ℝ} {X : Fin m → JetSpace m → JetSpace m}
    {U : Set (JetSpace m)} (hU : IsOpen U) (hC : IsCInfStructureOn φ X U)
    {p₀ : JetSpace m} (hp₀ : p₀ ∈ U) :
    ∃ (V : Set (JetSpace m)) (chain : PfaffianReductionChain φ X V) (q₀ : Fin 1 → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ q₀ ∈ chain.domain 0 ∧ chain.fullParam q₀ = p₀ ∧
        ∀ q ∈ chain.domain 0, Function.Injective (fderiv ℝ chain.fullParam q) := by
  have hbuild : ∀ (d r : ℕ) (hr : r ≤ m), d + r = m →
      Nonempty (PartialPfaffianChain φ X U p₀ r hr) := by
    intro d
    induction d with
    | zero =>
      intro r hr hdr
      have hrm : r = m := by omega
      subst hrm
      let baseDom : ∀ j : Fin (r + 1), Set (Fin (j.val + 1) → ℝ) := fun j ↦
        if hj : j = Fin.last r then
          cast (congrArg (fun x : Fin (r + 1) ↦ Set (Fin (x.val + 1) → ℝ)) hj.symm) U
        else Set.univ
      exact ⟨{
        domain := baseDom
        isOpen_domain := fun j ↦ by
          dsimp only [baseDom]
          by_cases hj : j = Fin.last r
          · subst hj; split_ifs <;> first | exact hU | exact isOpen_univ
          · split_ifs; exact isOpen_univ
        domain_last_subset := by
          dsimp only [baseDom]
          split_ifs with h
          · exact Subset.rfl
          · exact absurd rfl h
        param := fun _ _ ↦ 0
        contDiffOn_param := fun k hk ↦ by omega
        mapsTo_param := fun k hk ↦ by omega
        inj_param := fun k hk ↦ by omega
        firstIntegral := fun _ _ ↦ 0
        contDiffOn_firstIntegral := fun k hk ↦ by omega
        fderiv_firstIntegral_ne_zero := fun k hk ↦ by omega
        levelConst := fun _ ↦ 0
        param_mem_levelSet := fun k hk ↦ by omega
        wedgeForm_firstIntegral_eq_zero := fun k hk ↦ by omega
        q_bot := p₀
        q_bot_mem := by
          change p₀ ∈ baseDom (Fin.last r)
          dsimp only [baseDom]
          split_ifs with h
          · exact hp₀
          · exact absurd rfl h
        composeFrom_q_bot := by
          change pfaffianComposeFrom (fun _ _ ↦ 0) (Fin.last r) p₀ = p₀
          rw [pfaffianComposeFrom_last, id_eq] }⟩
    | succ d ih =>
      intro r hr hdr
      obtain ⟨P⟩ := ih (r + 1) (by omega) (by omega)
      have hr_lt : r < m := by omega
      let k : Fin m := ⟨r, hr_lt⟩
      have hq_bot_succ : P.q_bot ∈ P.domain k.succ := P.q_bot_mem
      have hr_le_succ : r + 1 ≤ k.succ.val := by simp [k]
      have hψU : Set.MapsTo (pfaffianComposeFrom P.param k.succ) (P.domain k.succ) U :=
        (P.mapsTo_composeFrom k.succ hr_le_succ).mono_right P.domain_last_subset
      obtain ⟨V, I, W_next, ι, hV_open, hq₀V, hVW, hI_smooth, hdI_ne, hwedge,
          hWnext_open, h0_mem, hι_zero, hι_smooth, hι_maps, hι_level, hι_inj⟩ :=
        hC.exists_firstIntegral_stage hU k (P.isOpen_domain k.succ)
          (P.contDiffOn_composeFrom k.succ hr_le_succ) hψU
          (P.inj_composeFrom k.succ hr_le_succ)
          (fun i hi q hq ↦ P.pullbackForm_composeFrom_eq_zero k.succ hr_le_succ i hi hq)
          hq_bot_succ
      let domain' : ∀ j : Fin (m + 1), Set (Fin (j.val + 1) → ℝ) := fun j ↦
        if hj0 : j = k.castSucc then hj0 ▸ W_next
        else if hj1 : j = k.succ then hj1 ▸ V
        else P.domain j
      have hdom_castSucc : domain' k.castSucc = W_next := by
        dsimp only [domain']; split_ifs <;> first | rfl | contradiction
      have hdom_succ : domain' k.succ = V := by
        dsimp only [domain']
        have hne : k.succ ≠ k.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
        split_ifs <;> first | rfl | exact absurd ‹_› hne | contradiction
      have hdom_gt : ∀ j : Fin (m + 1), r + 1 < j.val → domain' j = P.domain j := fun j hj ↦ by
        dsimp only [domain']
        have hne0 : j ≠ k.castSucc := Fin.ne_of_val_ne (by simp [k]; omega)
        have hne1 : j ≠ k.succ := Fin.ne_of_val_ne (by simp [k]; omega)
        simp [hne0, hne1]
      have hdom_cast_sub : ∀ k' : Fin m, r + 1 ≤ k'.val →
          domain' k'.castSucc ⊆ P.domain k'.castSucc := fun k' hk_prev ↦ by
        rcases Nat.eq_or_lt_of_le hk_prev with heq1 | hlt1
        · obtain ⟨hlt_r1, rfl⟩ : ∃ h : r + 1 < m, k' = ⟨r + 1, h⟩ :=
            ⟨by omega, Fin.ext heq1.symm⟩
          change domain' k.succ ⊆ P.domain k.succ
          rw [hdom_succ]; exact hVW
        · rw [hdom_gt k'.castSucc (by simp; omega)]
      let param' : ∀ k' : Fin m, (Fin (k'.val + 1) → ℝ) → (Fin (k'.val + 2) → ℝ) := fun k' ↦
        if hk : k' = k then hk ▸ ι else P.param k'
      have hparam_k : param' k = ι := by
        dsimp only [param']; split_ifs <;> first | rfl | contradiction
      have hparam_gt : ∀ k' : Fin m, r < k'.val → param' k' = P.param k' := fun k' hk' ↦ by
        dsimp only [param']
        have hne : k' ≠ k := Fin.ne_of_val_ne (by simp [k]; omega)
        split_ifs <;> first | exact absurd ‹_› hne | rfl
      let firstIntegral' : ∀ k' : Fin m, (Fin (k'.val + 2) → ℝ) → ℝ := fun k' ↦
        if hk : k' = k then hk ▸ I else P.firstIntegral k'
      have hI_k : firstIntegral' k = I := by
        dsimp only [firstIntegral']; split_ifs <;> first | rfl | contradiction
      have hI_gt : ∀ k' : Fin m, r < k'.val → firstIntegral' k' = P.firstIntegral k' :=
        fun k' hk' ↦ by
          dsimp only [firstIntegral']
          have hne : k' ≠ k := Fin.ne_of_val_ne (by simp [k]; omega)
          split_ifs <;> first | exact absurd ‹_› hne | rfl
      let levelConst' : Fin m → ℝ := fun k' ↦ if k' = k then I P.q_bot else P.levelConst k'
      have hC_k : levelConst' k = I P.q_bot := by
        dsimp only [levelConst']; split_ifs <;> first | rfl | contradiction
      have hC_gt : ∀ k' : Fin m, r < k'.val → levelConst' k' = P.levelConst k' :=
        fun k' hk' ↦ by
          dsimp only [levelConst']
          have hne : k' ≠ k := Fin.ne_of_val_ne (by simp [k]; omega)
          split_ifs <;> first | exact absurd ‹_› hne | rfl
      have hcomp_gt : ∀ j : Fin (m + 1), r + 1 ≤ j.val →
          pfaffianComposeFrom param' j = pfaffianComposeFrom P.param j := fun j hj ↦
        pfaffianComposeFrom_congr j fun k' hk' ↦ hparam_gt k' (by omega)
      refine ⟨{
        domain := domain'
        isOpen_domain := fun j ↦ by
          dsimp only [domain']
          split_ifs with hj0 hj1
          · subst hj0; exact hWnext_open
          · subst hj1; exact hV_open
          · exact P.isOpen_domain j
        domain_last_subset := by
          rcases Nat.eq_or_lt_of_le (show r + 1 ≤ m by omega) with heq | hlt
          · have hlast : Fin.last m = k.succ := Fin.ext (by simp [k, heq])
            intro p hp
            have hp_cast : cast (by rw [hlast]) p ∈ domain' k.succ := by
              cases hlast; exact hp
            rw [hdom_succ] at hp_cast
            have hp_P : cast (by rw [hlast]) p ∈ P.domain k.succ := hVW hp_cast
            have hp_last : p ∈ P.domain (Fin.last m) := by
              cases hlast; exact hp_P
            exact P.domain_last_subset hp_last
          · rw [hdom_gt (Fin.last m) (by simpa using hlt)]
            exact P.domain_last_subset
        param := param'
        contDiffOn_param := fun k' hk' ↦ by
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt
          · have hkk : k' = k := Fin.ext heq.symm
            subst hkk; rw [hparam_k, hdom_castSucc]; exact hι_smooth
          · have hk_gt : r < k'.val := by simpa [k] using hlt
            rw [hparam_gt k' hk_gt]
            exact (P.contDiffOn_param k' (by omega)).mono (hdom_cast_sub k' (by omega))
        mapsTo_param := fun k' hk' ↦ by
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt
          · have hkk : k' = k := Fin.ext heq.symm
            subst hkk; rw [hparam_k, hdom_castSucc, hdom_succ]; exact hι_maps
          · have hk_gt : r < k'.val := by simpa [k] using hlt
            rw [hparam_gt k' hk_gt, hdom_gt k'.succ (by simp; omega)]
            exact (P.mapsTo_param k' (by omega)).mono_left (hdom_cast_sub k' (by omega))
        inj_param := fun k' hk' q hq ↦ by
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt
          · have hkk : k' = k := Fin.ext heq.symm
            subst hkk; rw [hdom_castSucc] at hq; rw [hparam_k]; exact hι_inj q hq
          · have hk_gt : r < k'.val := by simpa [k] using hlt
            rw [hparam_gt k' hk_gt]
            exact P.inj_param k' (by omega) q (hdom_cast_sub k' (by omega) hq)
        firstIntegral := firstIntegral'
        contDiffOn_firstIntegral := fun k' hk' ↦ by
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt
          · have hkk : k' = k := Fin.ext heq.symm
            subst hkk; rw [hI_k, hdom_succ]; exact hI_smooth
          · have hk_gt : r < k'.val := by simpa [k] using hlt
            rw [hI_gt k' hk_gt, hdom_gt k'.succ (by simp; omega)]
            exact P.contDiffOn_firstIntegral k' (by omega)
        fderiv_firstIntegral_ne_zero := fun k' hk' p hp ↦ by
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt
          · have hkk : k' = k := Fin.ext heq.symm
            subst hkk; rw [hdom_succ] at hp; rw [hI_k]; exact hdI_ne p hp
          · have hk_gt : r < k'.val := by simpa [k] using hlt
            rw [hdom_gt k'.succ (by simp; omega)] at hp; rw [hI_gt k' hk_gt]
            exact P.fderiv_firstIntegral_ne_zero k' (by omega) p hp
        levelConst := levelConst'
        param_mem_levelSet := fun k' hk' q hq ↦ by
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt
          · have hkk : k' = k := Fin.ext heq.symm
            subst hkk; rw [hdom_castSucc] at hq
            rw [mem_levelSet_iff, hparam_k, hI_k, hC_k]; exact hι_level q hq
          · have hk_gt : r < k'.val := by simpa [k] using hlt
            rw [hparam_gt k' hk_gt, hI_gt k' hk_gt, hC_gt k' hk_gt]
            exact P.param_mem_levelSet k' (by omega) q (hdom_cast_sub k' (by omega) hq)
        wedgeForm_firstIntegral_eq_zero := fun k' hk' p hp ↦ by
          rcases Nat.eq_or_lt_of_le hk' with heq | hlt
          · have hkk : k' = k := Fin.ext heq.symm
            subst hkk; rw [hdom_succ] at hp; rw [hI_k, hcomp_gt k.succ (by simp [k])]
            exact hwedge p hp
          · have hk_gt : r < k'.val := by simpa [k] using hlt
            rw [hdom_gt k'.succ (by simp; omega)] at hp
            rw [hI_gt k' hk_gt, hcomp_gt k'.succ (by simp; omega)]
            exact P.wedgeForm_firstIntegral_eq_zero k' (by omega) p hp
        q_bot := (0 : Fin (r + 1) → ℝ)
        q_bot_mem := by
          change (0 : Fin (r + 1) → ℝ) ∈ domain' k.castSucc
          rw [hdom_castSucc]
          exact h0_mem
        composeFrom_q_bot := by
          change pfaffianComposeFrom param' k.castSucc 0 = p₀
          rw [pfaffianComposeFrom_castSucc, hparam_k, hcomp_gt k.succ (by simp [k])]
          dsimp only [Function.comp_def]
          rw [hι_zero]
          exact P.composeFrom_q_bot }⟩
  obtain ⟨P₀⟩ := hbuild m 0 (Nat.zero_le m) (add_zero m)
  let V : Set (JetSpace m) := P₀.domain (Fin.last m)
  let chain : PfaffianReductionChain φ X V :=
    { domain := P₀.domain
      isOpen_domain := P₀.isOpen_domain
      domain_last := rfl
      param := P₀.param
      contDiffOn_param := fun k ↦ P₀.contDiffOn_param k (Nat.zero_le _)
      mapsTo_param := fun k ↦ P₀.mapsTo_param k (Nat.zero_le _)
      firstIntegral := P₀.firstIntegral
      contDiffOn_firstIntegral := fun k ↦ P₀.contDiffOn_firstIntegral k (Nat.zero_le _)
      fderiv_firstIntegral_ne_zero := fun k ↦ P₀.fderiv_firstIntegral_ne_zero k (Nat.zero_le _)
      levelConst := P₀.levelConst
      param_mem_levelSet := fun k ↦ P₀.param_mem_levelSet k (Nat.zero_le _)
      wedgeForm_firstIntegral_eq_zero := fun k ↦
        P₀.wedgeForm_firstIntegral_eq_zero k (Nat.zero_le _) }
  have hq₀_mem : P₀.q_bot ∈ chain.domain 0 := P₀.q_bot_mem
  have hp₀V : p₀ ∈ V := by
    rw [← P₀.composeFrom_q_bot]
    exact P₀.mapsTo_composeFrom 0 (Nat.zero_le _) hq₀_mem
  exact ⟨V, chain, P₀.q_bot, P₀.isOpen_domain (Fin.last m), hp₀V, P₀.domain_last_subset,
    hq₀_mem, P₀.composeFrom_q_bot, fun q hq ↦ P₀.inj_composeFrom 0 (Nat.zero_le _) q hq⟩

/-! ### 4. Parametric and implicit general solution theorems (Step 7) -/

/-- **Parametric curve tangent identity (Step 7, general parametrization)**: if a differentiable
parametric curve $\gamma : S \to U$ on an open set $S \subseteq \mathbb{R}$ annihilates all $m$
Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$, then $\gamma'(s) = (\gamma_0)'(s) \cdot
Z(\gamma(s))$ for every $s \in S$. Moreover, if $d\gamma(s)$ is injective, then
$(\gamma_0)'(s) \neq 0$. -/
theorem IsCInfStructureOn.hasDerivWithinAt_of_pfaffianCurve {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U)
    {γ : ℝ → JetSpace (m' + 1)} {S : Set ℝ} (hS : IsOpen S)
    (hγ : DifferentiableOn ℝ γ S) (hγU : ∀ s ∈ S, γ s ∈ U)
    (hpull : ∀ (i : Fin (m' + 1)) {s : ℝ}, s ∈ S →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ (r 0)) (cinfPfaffianForm φ X i) ![s] = 0) :
    (∀ s ∈ S, HasDerivWithinAt γ ((deriv (fun t ↦ γ t 0) s) • odeVectorField φ (γ s)) S s) ∧
      (∀ s ∈ S, Function.Injective (fderiv ℝ (fun r : Fin 1 → ℝ ↦ γ (r 0)) ![s]) →
        deriv (fun t ↦ γ t 0) s ≠ 0) := by
  have hderiv_eq : ∀ s ∈ S, deriv γ s = deriv (fun t ↦ γ t 0) s • odeVectorField φ (γ s) := by
    intro s hs
    have hd_at : DifferentiableAt ℝ γ s := hγ.differentiableAt (hS.mem_nhds hs)
    let g : (Fin 1 → ℝ) → JetSpace (m' + 1) := fun r ↦ γ (r 0)
    let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hfg : fderiv ℝ g ![s] ![1] = deriv γ s := by
      have hcomp := (hd_at.hasFDerivAt.comp ![s] p₀.hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp ![1]
      rw [Function.comp_def] at hval
      simpa [g, p₀, ContinuousLinearMap.smulRight_apply] using hval
    have hmem_inf : (deriv γ s : TangentSpace 𝓘(ℝ, JetSpace (m' + 1)) (γ s)) ∈
        ⨅ i : Fin (m' + 1), oneFormKer (cinfPfaffianForm φ X i) (γ s) := by
      rw [Submodule.mem_iInf]
      intro i
      rw [mem_oneFormKer_iff]
      have h0 : pullbackForm g (cinfPfaffianForm φ X i) ![s] ![1] = 0 := by simp [g, hpull i hs]
      rw [pullbackForm_apply] at h0
      have hvec : (fun r : Fin 1 ↦ fderiv ℝ g ![s] (![1] r)) = ![deriv γ s] := by
        ext r k; fin_cases r
        have hr0 : (![1] (0 : Fin 1) : Fin 1 → ℝ) = ![1] := by
          ext j; fin_cases j; rfl
        change fderiv ℝ g ![s] (![1] (0 : Fin 1)) k = deriv γ s k
        rw [hr0]
        exact congrFun hfg k
      rw [hvec] at h0
      exact h0
    have hmem_span : deriv γ s ∈
        Submodule.span ℝ ({odeVectorField φ (γ s)} : Set (JetSpace (m' + 1))) := by
      rw [hC.iInf_ker_cinfPfaffianForm_eq_span_odeVectorField (hγU s hs)] at hmem_inf
      exact hmem_inf
    rw [Submodule.mem_span_singleton] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    have h0_eq : (deriv γ s) 0 = deriv (fun t ↦ γ t 0) s := by
      have hcomp0 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 2) ↦ ℝ) 0
        ).hasFDerivAt.comp s hd_at.hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp0 1
      rw [Function.comp_def] at hval
      simpa [ContinuousLinearMap.smulRight_apply] using hval.symm
    have hc_eq : c = deriv (fun t ↦ γ t 0) s := by
      have h := congrFun hc 0
      simp only [Pi.smul_apply, odeVectorField_zero, smul_eq_mul, mul_one, h0_eq] at h
      exact h
    rw [hc_eq] at hc
    exact hc.symm
  refine ⟨fun s hs ↦ ?_, fun s hs hinj h0 ↦ ?_⟩
  · rw [← hderiv_eq s hs]
    exact (hγ.differentiableAt (hS.mem_nhds hs)).hasDerivAt.hasDerivWithinAt
  · have hd_at : DifferentiableAt ℝ γ s := hγ.differentiableAt (hS.mem_nhds hs)
    let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hfg : fderiv ℝ (fun r : Fin 1 → ℝ ↦ γ (r 0)) ![s] ![1] = deriv γ s := by
      have hcomp := (hd_at.hasFDerivAt.comp ![s] p₀.hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp ![1]
      rw [Function.comp_def] at hval
      simpa [p₀, ContinuousLinearMap.smulRight_apply] using hval
    have hzero : fderiv ℝ (fun r : Fin 1 → ℝ ↦ γ (r 0)) ![s] ![1] = 0 := by
      rw [hfg, hderiv_eq s hs, h0, zero_smul]
    have h10 : (![1] : Fin 1 → ℝ) = 0 := hinj (hzero.trans (map_zero _).symm)
    exact one_ne_zero (congrFun h10 0)

/-- **Parametric general solution theorem (Step 7, part 1)**: if a differentiable curve
$\gamma : J \to U$ with $\gamma(z)_0 = z$ annihilates all $m$ Pfaffian $1$-forms
$\omega_1, \ldots, \omega_m$, then $\gamma$ is an integral curve of $Z$,
$\gamma = j^{m-1}(\gamma_1)$, and $y(z) = \gamma(z)_1$ solves the $m$-th order ODE
$y_m = \phi(z, y, \ldots, y_{m-1})$ on $J$. -/
theorem IsCInfStructureOn.isODESolutionOn_of_pfaffianIntegralCurve {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U)
    {γ : ℝ → JetSpace (m' + 1)} {J : Set ℝ} (hJ : IsOpen J)
    (hγ : DifferentiableOn ℝ γ J) (hγU : ∀ z ∈ J, γ z ∈ U) (hγ0 : ∀ z ∈ J, γ z 0 = z)
    (hpull : ∀ (i : Fin (m' + 1)) {z : ℝ}, z ∈ J →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ (r 0)) (cinfPfaffianForm φ X i) ![z] = 0) :
    (∀ z ∈ J, HasDerivWithinAt γ (odeVectorField φ (γ z)) J z) ∧
      (∀ z ∈ J, jetProlong (m' + 1) (fun t ↦ γ t 1) J z = γ z) ∧
      IsODESolutionOn φ U (fun t ↦ γ t 1) J := by
  have hcurve := (hC.hasDerivWithinAt_of_pfaffianCurve hJ hγ hγU hpull).1
  have hγ' : ∀ z ∈ J, HasDerivWithinAt γ (odeVectorField φ (γ z)) J z := fun z hz ↦ by
    have hev : (fun t ↦ γ t 0) =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem (hJ.mem_nhds hz) hγ0
    have hderiv0 : deriv (fun t ↦ γ t 0) z = 1 := by rw [hev.deriv_eq, deriv_id]
    simpa [hderiv0] using hcurve z hz
  obtain ⟨hprol, hsol⟩ := isODESolutionOn_of_integralCurve
    hC.contDiffOn_rhs.continuousOn hJ hγU hγ0 hγ'
  exact ⟨hγ', hprol, hsol⟩

/-- **General parametric integral-curve reparametrization (Step 7, part 1b)**: if a differentiable
parametric curve $\gamma : S \to U$ on an open set $S \subseteq \mathbb{R}$ annihilates all $m$
Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$ and has injective differential on $S$, then around
any $s_0 \in S$ there exist an open neighborhood $J$ of $z_0 = \gamma(s_0)_0$ and a
differentiable local reparametrization $\tau : J \to S$ with $\tau(z_0) = s_0$ and
$\gamma(\tau(z))_0 = z$ such that $z \mapsto \gamma(\tau(z))$ is an integral curve of $Z$,
equals $j^{m-1}(t \mapsto \gamma(\tau(t))_1)$, and $y(z) = \gamma(\tau(z))_1$ solves the ODE on
$J$. -/
theorem IsCInfStructureOn.exists_isODESolutionOn_of_pfaffianCurve {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U)
    {γ : ℝ → JetSpace (m' + 1)} {S : Set ℝ} (hS : IsOpen S)
    (hγ : DifferentiableOn ℝ γ S) (hγU : ∀ s ∈ S, γ s ∈ U)
    (hγ_inj : ∀ s ∈ S, Function.Injective (fderiv ℝ (fun r : Fin 1 → ℝ ↦ γ (r 0)) ![s]))
    (hpull : ∀ (i : Fin (m' + 1)) {s : ℝ}, s ∈ S →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ (r 0)) (cinfPfaffianForm φ X i) ![s] = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S) :
    ∃ (J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen J ∧ γ s₀ 0 ∈ J ∧ Set.MapsTo τ J S ∧ DifferentiableOn ℝ τ J ∧
        τ (γ s₀ 0) = s₀ ∧ (∀ z ∈ J, γ (τ z) 0 = z) ∧
        (∀ z ∈ J, HasDerivWithinAt (fun t ↦ γ (τ t)) (odeVectorField φ (γ (τ z))) J z) ∧
        (∀ z ∈ J, jetProlong (m' + 1) (fun t ↦ γ (τ t) 1) J z = γ (τ z)) ∧
        IsODESolutionOn φ U (fun t ↦ γ (τ t) 1) J := by
  have hcurve := (hC.hasDerivWithinAt_of_pfaffianCurve hS hγ hγU hpull).2
  have hdf : ∀ s ∈ S, deriv (fun t ↦ γ t 0) s ≠ 0 := fun s hs ↦ hcurve s hs (hγ_inj s hs)
  have hf_diff : DifferentiableOn ℝ (fun t ↦ γ t 0) S := fun s hs ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 2) ↦ ℝ) 0).differentiableAt.comp s
      (hγ.differentiableAt (hS.mem_nhds hs))).differentiableWithinAt
  obtain ⟨J, τ, hJ, hz₀J, hτ_maps, hτ_diff, hτ_s₀, hτ_right⟩ :=
    exists_local_inverse_of_deriv_ne_zero hS hf_diff hs₀ hdf
  let γ_tilde : ℝ → JetSpace (m' + 1) := fun z ↦ γ (τ z)
  have hγ_tilde : DifferentiableOn ℝ γ_tilde J := hγ.comp hτ_diff hτ_maps
  have hpull_tilde : ∀ (i : Fin (m' + 1)) {z : ℝ}, z ∈ J →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ_tilde (r 0)) (cinfPfaffianForm φ X i) ![z] = 0 := by
    intro i z hz
    let g : (Fin 1 → ℝ) → JetSpace (m' + 1) := fun r ↦ γ (r 0)
    let σ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun r _ ↦ τ (r 0)
    have hcomp : (fun r : Fin 1 → ℝ ↦ γ_tilde (r 0)) = g ∘ σ := by
      ext r j; simp [γ_tilde, g, σ]
    have hσ_at : DifferentiableAt ℝ σ ![z] :=
      differentiableAt_pi.mpr fun _ ↦ (hτ_diff.differentiableAt (hJ.mem_nhds hz)).comp ![z]
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
    have hg_at : DifferentiableAt ℝ g (σ ![z]) := by
      have hτz : σ ![z] = ![τ z] := by ext r; fin_cases r; rfl
      rw [hτz]
      exact (hγ.differentiableAt (hS.mem_nhds (hτ_maps hz))).comp ![τ z]
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
    rw [hcomp, pullbackForm_comp_at hσ_at hg_at]
    have hσ0 : σ ![z] = ![τ z] := by ext r; fin_cases r; rfl
    ext v
    rw [pullbackForm_apply]
    simp only [hσ0, g, hpull i (hτ_maps hz)]
    rfl
  obtain ⟨h1, h2, h3⟩ := hC.isODESolutionOn_of_pfaffianIntegralCurve
    hJ hγ_tilde (fun z hz ↦ hγU _ (hτ_maps hz)) hτ_right hpull_tilde
  exact ⟨J, τ, hJ, hz₀J, hτ_maps, hτ_diff, hτ_s₀, hτ_right, h1, h2, h3⟩

/-- **Step 7 ODE solution along a `PfaffianReductionChain`**: given a `PfaffianReductionChain` on
`U` and any base parameter $q_0 \in U_1$ where $d(\iota_m \circ \cdots \circ \iota_1)(q_0)$ is
injective, there exist an open neighborhood $J$ of $(\iota_m \circ \cdots \circ \iota_1)(q_0)_0$
and a differentiable local reparametrization $\tau : J \to \mathbb{R}$ with
$![\tau z] \in U_1$ and $\tau((\iota_m \circ \cdots \circ \iota_1)(q_0)_0) = q_0 0$ such that
$z \mapsto (\iota_m \circ \cdots \circ \iota_1)(![\tau z])$ parametrizes an integral curve of $Z$
and $y(z) = (\iota_m \circ \cdots \circ \iota_1)(![\tau z])_1$ solves the $m$-th order ODE on $J$.
-/
theorem PfaffianReductionChain.exists_isODESolutionOn {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (chain : PfaffianReductionChain φ X U)
    (hC : IsCInfStructureOn φ X U) {q₀ : Fin 1 → ℝ} (hq₀ : q₀ ∈ chain.domain 0)
    (hq₀_inj : Function.Injective (fderiv ℝ chain.fullParam q₀)) :
    ∃ (J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen J ∧ chain.fullParam q₀ 0 ∈ J ∧ (∀ z ∈ J, ![τ z] ∈ chain.domain 0) ∧
        DifferentiableOn ℝ τ J ∧ τ (chain.fullParam q₀ 0) = q₀ 0 ∧
        (∀ z ∈ J, chain.fullParam ![τ z] 0 = z) ∧
        (∀ z ∈ J, HasDerivWithinAt (fun t ↦ chain.fullParam ![τ t])
          (odeVectorField φ (chain.fullParam ![τ z])) J z) ∧
        (∀ z ∈ J, jetProlong (m' + 1) (fun t ↦ chain.fullParam ![τ t] 1) J z =
          chain.fullParam ![τ z]) ∧
        IsODESolutionOn φ U (fun t ↦ chain.fullParam ![τ t] 1) J := by
  have hcont_fd : ContinuousOn (fun q ↦ fderiv ℝ chain.fullParam q ![1]) (chain.domain 0) := by
    have hfd := (chain.contDiffOn_composeFrom 0).fderivWithin
      (chain.isOpen_domain 0).uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)
    have hfd' : ContinuousOn (fun q ↦ fderiv ℝ chain.fullParam q) (chain.domain 0) :=
      (hfd.continuousOn).congr fun q hq ↦ by
        rw [chain.fullParam_def]
        exact (fderivWithin_of_isOpen (chain.isOpen_domain 0) hq).symm
    let eval1 : ((Fin 1 → ℝ) →L[ℝ] JetSpace (m' + 1)) →L[ℝ] JetSpace (m' + 1) :=
      ContinuousLinearMap.apply ℝ (JetSpace (m' + 1)) (![1] : Fin 1 → ℝ)
    exact eval1.continuous.comp_continuousOn hfd'
  let W₀ : Set (Fin 1 → ℝ) :=
    chain.domain 0 ∩ (fun q ↦ fderiv ℝ chain.fullParam q ![1]) ⁻¹' {v | v ≠ 0}
  have hW₀_open : IsOpen W₀ := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hcont : ContinuousAt (fun x ↦ fderiv ℝ chain.fullParam x ![1]) q :=
      hcont_fd.continuousAt ((chain.isOpen_domain 0).mem_nhds hq.1)
    exact Filter.inter_mem ((chain.isOpen_domain 0).mem_nhds hq.1)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hq.2))
  have hq₀W₀ : q₀ ∈ W₀ := ⟨hq₀, fun h0 ↦ by
    have h10 : (![1] : Fin 1 → ℝ) = 0 := hq₀_inj (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrFun h10 0)⟩
  let toVec : ℝ → Fin 1 → ℝ := fun s ↦ ![s]
  have htoVec_cont : Continuous toVec := continuous_pi fun i ↦ by fin_cases i; exact continuous_id
  let S : Set ℝ := toVec ⁻¹' W₀
  have hS_open : IsOpen S := hW₀_open.preimage htoVec_cont
  have hs₀ : q₀ 0 ∈ S := by
    change ![q₀ 0] ∈ W₀
    have hq₀_eq : (![q₀ 0] : Fin 1 → ℝ) = q₀ := by ext i; fin_cases i; rfl
    rwa [hq₀_eq]
  let γ : ℝ → JetSpace (m' + 1) := fun s ↦ chain.fullParam ![s]
  have hγ_diff : DifferentiableOn ℝ γ S := fun s hs ↦ by
    have h1 : DifferentiableAt ℝ toVec s := differentiableAt_pi.mpr fun i ↦ by
      fin_cases i; exact differentiableAt_id
    have h2 : DifferentiableAt ℝ chain.fullParam ![s] :=
      ((chain.contDiffOn_composeFrom 0).differentiableOn (by simp)).differentiableAt
        ((chain.isOpen_domain 0).mem_nhds hs.1)
    exact (h2.comp s h1).differentiableWithinAt
  have hγ_inj : ∀ s ∈ S, Function.Injective (fderiv ℝ (fun r : Fin 1 → ℝ ↦ γ (r 0)) ![s]) := by
    intro s hs u v huv
    have hcomp : (fun r : Fin 1 → ℝ ↦ γ (r 0)) = chain.fullParam := by
      ext r j
      have hr : (![r 0] : Fin 1 → ℝ) = r := by ext i; fin_cases i; rfl
      simp [γ, hr]
    rw [hcomp] at huv
    have hne : fderiv ℝ chain.fullParam ![s] ![1] ≠ 0 := hs.2
    have hu : u = u 0 • ![1] := by ext i; fin_cases i; simp
    have hv : v = v 0 • ![1] := by ext i; fin_cases i; simp
    rw [hu, hv, map_smul, map_smul] at huv
    have hsub : (u 0 - v 0) • fderiv ℝ chain.fullParam ![s] ![1] = 0 := by
      rw [sub_smul, huv, sub_self]
    have hc0 : u 0 - v 0 = 0 := (smul_eq_zero.mp hsub).resolve_right hne
    ext i; fin_cases i; exact sub_eq_zero.mp hc0
  have hpull : ∀ (i : Fin (m' + 1)) {s : ℝ}, s ∈ S →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ (r 0)) (cinfPfaffianForm φ X i) ![s] = 0 := by
    intro i s hs
    have hcomp : (fun r : Fin 1 → ℝ ↦ γ (r 0)) = chain.fullParam := by
      ext r j
      have hr : (![r 0] : Fin 1 → ℝ) = r := by ext i; fin_cases i; rfl
      simp [γ, hr]
    rw [hcomp]
    exact chain.pullbackForm_eq_zero i hs.1
  obtain ⟨J, τ, hJ, hz₀J, hτ_maps, hτ_diff, hτ_s₀, hτ_right, h1, h2, h3⟩ :=
    hC.exists_isODESolutionOn_of_pfaffianCurve hS_open hγ_diff
      (fun s hs ↦ chain.mapsTo_composeFrom 0 hs.1) hγ_inj hpull hs₀
  have hq₀_eq : (![q₀ 0] : Fin 1 → ℝ) = q₀ := by ext i; fin_cases i; rfl
  have hz₀ : γ (q₀ 0) 0 = chain.fullParam q₀ 0 := by simp [γ, hq₀_eq]
  rw [hz₀] at hz₀J hτ_s₀
  exact ⟨J, τ, hJ, hz₀J, fun z hz ↦ (hτ_maps hz).1, hτ_diff, hτ_s₀, hτ_right, h1, h2, h3⟩

/-- **Full local Steps 2–7 existence theorem**: given a $\mathcal{C}^\infty$-structure
$(X_1, \ldots, X_m)$ on an open set $U \subseteq J^{m-1}(\mathbb{R}, \mathbb{R})$ and any
point $p_0 \in U$, there exist an open neighborhood $V \subseteq U$ of $p_0$, a stepwise
`PfaffianReductionChain φ X V`, a base parameter $q_0 \in U_1$ with
$(\iota_m \circ \cdots \circ \iota_1)(q_0) = p_0$, an open neighborhood $J$ of $(p_0)_0$, and a
differentiable local reparametrization $\tau : J \to \mathbb{R}$ such that
$y(z) = (\iota_m \circ \cdots \circ \iota_1)(![\tau z])_1$ solves the $m$-th order ODE on $J$
with $j^{m-1} y((p_0)_0) = p_0$. -/
theorem IsCInfStructureOn.exists_local_odeSolution_via_pfaffianChain {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hU : IsOpen U) (hC : IsCInfStructureOn φ X U)
    {p₀ : JetSpace (m' + 1)} (hp₀ : p₀ ∈ U) :
    ∃ (V : Set (JetSpace (m' + 1))) (chain : PfaffianReductionChain φ X V) (q₀ : Fin 1 → ℝ)
      (J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ q₀ ∈ chain.domain 0 ∧ chain.fullParam q₀ = p₀ ∧
        IsOpen J ∧ p₀ 0 ∈ J ∧ (∀ z ∈ J, ![τ z] ∈ chain.domain 0) ∧
        DifferentiableOn ℝ τ J ∧ τ (p₀ 0) = q₀ 0 ∧
        (∀ z ∈ J, chain.fullParam ![τ z] 0 = z) ∧
        (∀ z ∈ J, jetProlong (m' + 1) (fun t ↦ chain.fullParam ![τ t] 1) J z =
          chain.fullParam ![τ z]) ∧
        IsODESolutionOn φ U (fun t ↦ chain.fullParam ![τ t] 1) J := by
  obtain ⟨V, chain, q₀, hV, hp₀V, hVU, hq₀_mem, hq₀_eq, hfull_inj⟩ :=
    hC.exists_pfaffianReductionChain hU hp₀
  have hCV : IsCInfStructureOn φ X V := hC.mono hVU
  obtain ⟨J, τ, hJ, hz₀J, hτ_dom, hτ_diff, hτ_q₀, hτ_right, _, hprol, hsol⟩ :=
    chain.exists_isODESolutionOn hCV hq₀_mem (hfull_inj q₀ hq₀_mem)
  rw [hq₀_eq] at hz₀J hτ_q₀
  rw [isODESolutionOn_iff] at hsol
  exact ⟨V, chain, q₀, J, τ, hV, hp₀V, hVU, hq₀_mem, hq₀_eq, hJ, hz₀J, hτ_dom, hτ_diff,
    hτ_q₀, hτ_right, hprol, isODESolutionOn_iff.mpr ⟨hsol.1, fun z hz ↦ hVU (hsol.2.1 z hz),
      hsol.2.2⟩⟩

/-- **Implicit general solution theorem (Step 7, part 2)**: if $y : J \to \mathbb{R}$ is
$\mathcal{C}^{m'+1}$ on an open set $J$ with $j^{m'} y(J) \subseteq U$, annihilates the higher
Pfaffian forms $\omega_2, \ldots, \omega_m$ along $j^{m'} y$, and satisfies an implicit relation
$I_1(z, y(z)) = C_1$ with $\partial_y I_1(z, y(z)) \neq 0$ and $dI_1 \wedge \tilde{\omega}_1 = 0$
along $z \mapsto (z, y(z))$ for a $1$-form $\tilde{\omega}_1$ on $\mathbb{R}^2$ whose pullback
along $z \mapsto (z, y(z))$ agrees with $(j^{m'} y)^* \omega_1$, then $y$ solves the $m$-th order
ODE $y_m = \phi(z, y, \ldots, y_{m-1})$ on $J$. -/
theorem IsCInfStructureOn.isODESolutionOn_of_implicitFirstIntegrals {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U)
    {y : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hy : ContDiffOn ℝ (m' + 1 : ℕ) y J) (hyU : ∀ z ∈ J, jetProlong (m' + 1) y J z ∈ U)
    {I₁ : ℝ → ℝ → ℝ} {C₁ : ℝ} {ω₁_red : DiffForm 2 1}
    (hI₁_diff : ∀ z ∈ J, DifferentiableAt ℝ (Function.uncurry I₁) (z, y z))
    (hI₁_const : ∀ z ∈ J, I₁ z (y z) = C₁)
    (hI₁_deriv_y : ∀ z ∈ J, deriv (fun u ↦ I₁ z u) (y z) ≠ 0)
    (hω_higher : ∀ (i : Fin (m' + 1)), 1 ≤ i.val → ∀ z ∈ J,
      pullbackForm (fun r : Fin 1 → ℝ ↦ jetProlong (m' + 1) y J (r 0))
        (cinfPfaffianForm φ X i) ![z] = 0)
    (hI₁_wedge : ∀ z ∈ J,
      wedgeForm (dFunc (fun q : Fin 2 → ℝ ↦ I₁ (q 0) (q 1)) Set.univ) ω₁_red ![z, y z] = 0)
    (hω₁_compat : ∀ z ∈ J,
      pullbackForm (fun r : Fin 1 → ℝ ↦ ![r 0, y (r 0)]) ω₁_red ![z] =
        pullbackForm (fun r : Fin 1 → ℝ ↦ jetProlong (m' + 1) y J (r 0))
          (cinfPfaffianForm φ X 0) ![z]) :
    IsODESolutionOn φ U y J := by
  let γ : ℝ → JetSpace (m' + 1) := jetProlong (m' + 1) y J
  have hγ_diff : DifferentiableOn ℝ γ J := fun z hz ↦
    (hasDerivWithinAt_jetProlong hJ.uniqueDiffOn hy hz).differentiableWithinAt
  have hy_diff : DifferentiableOn ℝ y J := hy.differentiableOn (by simp)
  let I₁_vec : (Fin 2 → ℝ) → ℝ := fun q ↦ I₁ (q 0) (q 1)
  let ι : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun r ↦ ![r 0, y (r 0)]
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hpull_all : ∀ (i : Fin (m' + 1)) {z : ℝ}, z ∈ J →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ (r 0)) (cinfPfaffianForm φ X i) ![z] = 0 := by
    intro i z hz
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rw [← hω₁_compat z hz]
      have hιz : ι ![z] = ![z, y z] := by ext r; fin_cases r <;> rfl
      have hI_at : DifferentiableAt ℝ I₁_vec (ι ![z]) := by
        rw [hιz]
        have hp : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ (q 0, q 1)) ![z, y z] :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.prodMk
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
        exact (hI₁_diff z hz).comp ![z, y z] hp
      have hι_at : DifferentiableAt ℝ ι ![z] := by
        have hy_comp : DifferentiableAt ℝ (fun r : Fin 1 → ℝ ↦ y (r 0)) ![z] :=
          (hy_diff.differentiableAt (hJ.mem_nhds hz)).comp ![z] p₀.differentiableAt
        refine differentiableAt_pi.mpr fun r ↦ ?_
        fin_cases r
        · exact p₀.differentiableAt
        · exact hy_comp
      have hconst : ∀ᶠ r in 𝓝 (![z] : Fin 1 → ℝ), I₁_vec (ι r) = C₁ := by
        have hopen : IsOpen {r : Fin 1 → ℝ | r 0 ∈ J} :=
          hJ.preimage (continuous_apply 0)
        filter_upwards [hopen.mem_nhds (by simpa using hz)] with r hr
        exact hI₁_const (r 0) hr
      have hdI_ne : fderiv ℝ I₁_vec (ι ![z]) ≠ 0 := by
        intro h0
        apply hI₁_deriv_y z hz
        let line : ℝ → Fin 2 → ℝ := fun u ↦ ![z, u]
        have hline_at : line (y z) = ι ![z] := by rw [hιz]
        have hline_diff : DifferentiableAt ℝ line (y z) := by
          refine differentiableAt_pi.mpr fun r ↦ ?_
          fin_cases r
          · exact differentiableAt_const z
          · exact differentiableAt_id
        have hcomp := (hline_at ▸ hI_at).hasFDerivAt.comp (y z) hline_diff.hasFDerivAt
        have hderiv : deriv (fun u ↦ I₁ z u) (y z) =
            fderiv ℝ I₁_vec (ι ![z]) (fderiv ℝ line (y z) 1) := by
          have hd := DFunLike.congr_fun hcomp.fderiv 1
          rw [Function.comp_def, hline_at] at hd
          simpa [line, I₁_vec, ContinuousLinearMap.smulRight_apply] using hd
        rw [hderiv, h0, zero_apply]
      have hw : wedgeForm (dFunc I₁_vec Set.univ) ω₁_red (ι ![z]) = 0 := by
        rw [hιz]; exact hI₁_wedge z hz
      exact pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero hI_at hι_at
        (fderiv_comp_eq_zero_of_eventuallyEq_const hconst) hdI_ne hw
    · exact hω_higher k.succ (by simp) z hz
  obtain ⟨_, _, hsol⟩ := hC.isODESolutionOn_of_pfaffianIntegralCurve
    hJ hγ_diff hyU (fun z _ ↦ jetProlong_zero _ _ _ _) hpull_all
  exact hsol.congr hJ fun z _ ↦ jetProlong_one m' y J z

attribute [nolint defsWithUnderscore] pfaffianComposeFromAux pfaffianComposeFrom
  PfaffianReductionChain.domain PfaffianReductionChain.param PfaffianReductionChain.firstIntegral
  PfaffianReductionChain.levelConst PfaffianReductionChain.fullParam

end Papers.arxiv_2507_07112
