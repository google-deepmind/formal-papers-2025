module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03481.ChannelDefs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Channel Expurgated Duality and Concave Hull Characterization (`arXiv:2507.03481v3`)

Variational duality, regularity, CKM comparisons, and Fenchel–Moreau concave hull identities for
Moeini and Guillén i Fàbregas,
*Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Sections II–IV and VI.C):

* Discrete mutual information properties (`pmfMutualInfo_nonneg`, `pmfMutualInfo_le_entropy_left`,
  the golden formula `pmfMutualInfo_add_klDiv_snd`, and `pmfMutualInfo_convex_fixed_fst`).
* Variational characterization `exPrime_eq_iInf_admissible` of $E_{\mathrm{x}}'$ and strong
  primal–dual equality `exExPrime_eq_dual` for $E_{\mathrm{ex}}'(Q, R)$ (Eq. (9)) via Sion's
  minimax theorem, plus `exExPrime_antitone` and `exExPrime_le_exEx`.
* Concavity, monotonicity, Lipschitz bounds, and multiplicative stability of `exPrime`,
  `exPrimeFamily`, and `exPrimeGlobal`, CKM bounds (`exPrime_le_ex`, `exPrimeGlobal_le_exGlobal`,
  `coe_ex_sub_le_exEx`), and continuity `tendsto_exObj_of_support_subset`.
* One-dimensional Carathéodory two-point theorem `concaveHullIciOne_eq_iSup_two_point`, Fenchel
  biconjugation `concaveHullIciOne_eq_biconjugate`, **Theorem `theorem-dual-concave-hull`**
  (`exPrimeOverline_eq_concaveHullIciOne`), **Remark `eq-remark-dual`**
  (`dualPartitionExp_eq_of_concaveOn`, `dualPartitionExp_eq_of_const_maximizer`), and the
  two-class global concave-hull identity `concaveHullIciOne_exPrimeGlobal_eq_iSup_pair`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Discrete Mutual Information Properties -/

section MutualInfo

private lemma map_fst_eq_sum {α β : Type*} [Fintype β]
    (P : PMF (α × β)) (a : α) : P.map Prod.fst a = ∑ b : β, P (a, b) := by
  classical rw [PMF.map_apply, tsum_prod', tsum_eq_single a
    (fun x hx ↦ by simp [Ne.symm hx]), tsum_fintype]; simp

private lemma map_snd_eq_sum {α β : Type*} [Fintype α]
    (P : PMF (α × β)) (b : β) : P.map Prod.snd b = ∑ a : α, P (a, b) := by
  classical rw [PMF.map_apply, tsum_prod', tsum_fintype]; exact sum_congr rfl fun a _ ↦
    (tsum_eq_single b (fun y hy ↦ by simp [Ne.symm hy])).trans (by simp)

private lemma toReal_map_fst_eq_sum {α β : Type*} [Fintype β]
    (P : PMF (α × β)) (a : α) : (P.map Prod.fst a).toReal = ∑ b : β, (P (a, b)).toReal := by
  rw [map_fst_eq_sum, ENNReal.toReal_sum (fun b _ ↦ P.apply_ne_top (a, b))]

private lemma toReal_map_snd_eq_sum {α β : Type*} [Fintype α]
    (P : PMF (α × β)) (b : β) : (P.map Prod.snd b).toReal = ∑ a : α, (P (a, b)).toReal := by
  rw [map_snd_eq_sum, ENNReal.toReal_sum (fun a _ ↦ P.apply_ne_top (a, b))]

private lemma map_fst_ne_zero {α β : Type*}
    {P : PMF (α × β)} {a : α} {b : β} (h : P (a, b) ≠ 0) : P.map Prod.fst a ≠ 0 := by
  classical rw [PMF.map_apply]; exact ne_of_gt (lt_of_lt_of_le (by simp [pos_iff_ne_zero, h])
    (le_tsum (fun z : α × β ↦ if a = z.1 then P z else 0) (a, b)))

private lemma map_snd_ne_zero {α β : Type*}
    {P : PMF (α × β)} {a : α} {b : β} (h : P (a, b) ≠ 0) : P.map Prod.snd b ≠ 0 := by
  classical rw [PMF.map_apply]; exact ne_of_gt (lt_of_lt_of_le (by simp [pos_iff_ne_zero, h])
    (le_tsum (fun z : α × β ↦ if b = z.2 then P z else 0) (a, b)))

private lemma discreteKLDiv_convex {γ : Type*} [Fintype γ] {p₁ p₂ q₁ q₂ : γ → ℝ}
    (hp₁ : ∀ z, 0 ≤ p₁ z) (hp₂ : ∀ z, 0 ≤ p₂ z) (hq₁ : ∀ z, 0 ≤ q₁ z) (hq₂ : ∀ z, 0 ≤ q₂ z)
    (hs₁ : ∀ z, q₁ z = 0 → p₁ z = 0) (hs₂ : ∀ z, q₂ z = 0 → p₂ z = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    discreteKLDiv (fun z ↦ a * p₁ z + b * p₂ z) (fun z ↦ a * q₁ z + b * q₂ z) ≤
      a * discreteKLDiv p₁ q₁ + b * discreteKLDiv p₂ q₂ := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    mul_sum, mul_sum, ← sum_add_distrib]; refine sum_le_sum fun z _ ↦ ?_
  have h1 : ∀ {c p q : ℝ}, 0 ≤ c → (q = 0 → p = 0) →
      (c * p) * Real.log ((c * p) / (c * q)) = c * (p * Real.log (p / q)) := fun hc _ ↦ by
    rcases hc.eq_or_lt with rfl | hc'; · simp
    · rw [mul_div_mul_left _ _ hc'.ne', mul_assoc]
  rcases (mul_nonneg ha (hq₁ z)).eq_or_lt with h10 | h1p
  · rcases mul_eq_zero.1 h10.symm with rfl | hq0
    · simp [h1 hb (hs₂ z)]
    · simp [hq0, hs₁ z hq0, h1 hb (hs₂ z)]
  · rcases (mul_nonneg hb (hq₂ z)).eq_or_lt with h20 | h2p
    · rcases mul_eq_zero.1 h20.symm with rfl | hq0
      · simp [h1 ha (hs₁ z)]
      · simp [hq0, hs₂ z hq0, h1 ha (hs₁ z)]
    · simpa [Fintype.sum_bool, h1 ha (hs₁ z), h1 hb (hs₂ z)] using sum_mul_log_div_le
        (s := (Finset.univ : Finset Bool)) Finset.univ_nonempty
        (a := fun i ↦ if i then a * p₁ z else b * p₂ z)
        (b := fun i ↦ if i then a * q₁ z else b * q₂ z)
        (fun i _ ↦ by cases i <;> [exact mul_nonneg hb (hp₂ z); exact mul_nonneg ha (hp₁ z)])
        (fun i _ ↦ by cases i <;> [exact h2p; exact h1p])

private lemma pmf_prod_zero_imp {α β : Type*} (P : PMF (α × β)) (z : α × β)
    (h0 : (P.map Prod.fst z.1).toReal * (P.map Prod.snd z.2).toReal = 0) : (P z).toReal = 0 := by
  rcases z with ⟨a, b⟩; by_contra hpz; have hp0 : P (a, b) ≠ 0 := fun h ↦ hpz (by simp [h])
  exact (mul_pos (ENNReal.toReal_pos (map_fst_ne_zero hp0) ((P.map Prod.fst).apply_ne_top a))
    (ENNReal.toReal_pos (map_snd_ne_zero hp0) ((P.map Prod.snd).apply_ne_top b))).ne' h0

/-- Discrete mutual information `pmfMutualInfo P` is nonnegative. -/
theorem pmfMutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) :
    0 ≤ pmfMutualInfo P := by
  rw [pmfMutualInfo_def]; refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    P.sum_toReal_eq_one ?_ (pmf_prod_zero_imp P)
  rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, (P.map Prod.snd).sum_toReal_eq_one, mul_one]
  exact (P.map Prod.fst).sum_toReal_eq_one

/-- Entropy decomposition $I_P(X; Y) = H(P_X) + H(P_Y) - H(P_{XY})$. -/
theorem pmfMutualInfo_eq_entropy_sub {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) :
    pmfMutualInfo P = pmfShannonEntropyReal (P.map Prod.fst) +
      pmfShannonEntropyReal (P.map Prod.snd) - pmfShannonEntropyReal P := by
  rw [pmfMutualInfo_def, discreteKLDiv_eq_sum, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have h1s : (∑ a : α, Real.negMulLog (P.map Prod.fst a).toReal) =
      ∑ a : α, ∑ b : β, -(P (a, b)).toReal * Real.log (P.map Prod.fst a).toReal :=
    sum_congr rfl fun a _ ↦ by
      rw [Real.negMulLog, toReal_map_fst_eq_sum, ← sum_neg_distrib, sum_mul]
  have h2s : (∑ b : β, Real.negMulLog (P.map Prod.snd b).toReal) =
      ∑ a : α, ∑ b : β, -(P (a, b)).toReal * Real.log (P.map Prod.snd b).toReal := by
    rw [sum_comm]; exact sum_congr rfl fun b _ ↦ by
      rw [Real.negMulLog, toReal_map_snd_eq_sum, ← sum_neg_distrib, sum_mul]
  rw [h1s, h2s, ← sum_add_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun b _ ↦ ?_
  by_cases hp0 : P (a, b) = 0; · simp [hp0]
  have hp := ENNReal.toReal_pos hp0 (P.apply_ne_top (a, b))
  have h1 := ENNReal.toReal_pos (map_fst_ne_zero hp0) ((P.map Prod.fst).apply_ne_top a)
  have h2 := ENNReal.toReal_pos (map_snd_ne_zero hp0) ((P.map Prod.snd).apply_ne_top b)
  rw [Real.negMulLog, Real.log_div hp.ne' (mul_pos h1 h2).ne', Real.log_mul h1.ne' h2.ne']; ring

/-- Mutual information is bounded above by the marginal entropy: $I_P(X; Y) \le H(P_X)$. -/
theorem pmfMutualInfo_le_entropy_left {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) :
    pmfMutualInfo P ≤ pmfShannonEntropyReal (P.map Prod.fst) := by
  linarith [pmfMutualInfo_eq_entropy_sub P, pmfShannonEntropyReal_map_le P Prod.snd]

/-- Golden formula for discrete mutual information:
$I_P(X; Y) + D(P_Y \Vert Q') = D(P \Vert P_X \otimes Q')$ whenever
$\mathrm{supp}(P_Y) \subseteq \mathrm{supp}(Q')$. -/
theorem pmfMutualInfo_add_klDiv_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF (α × β)) (Q' : PMF β) (hsub : (P.map Prod.snd).support ⊆ Q'.support) :
    pmfMutualInfo P +
        discreteKLDiv (fun b ↦ (P.map Prod.snd b).toReal) (fun b ↦ (Q' b).toReal) =
      discreteKLDiv (fun z : α × β ↦ (P z).toReal)
        (fun z : α × β ↦ (P.map Prod.fst z.1).toReal * (Q' z.2).toReal) := by
  rw [pmfMutualInfo_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsnd : (∑ b : β, (P.map Prod.snd b).toReal *
        Real.log ((P.map Prod.snd b).toReal / (Q' b).toReal)) =
      ∑ a : α, ∑ b : β, (P (a, b)).toReal *
        Real.log ((P.map Prod.snd b).toReal / (Q' b).toReal) := by
    rw [sum_comm]; exact sum_congr rfl fun b _ ↦ by rw [toReal_map_snd_eq_sum, sum_mul]
  rw [hsnd, ← sum_add_distrib]; refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun b _ ↦ ?_
  by_cases hp0 : P (a, b) = 0; · simp [hp0]
  have hp := ENNReal.toReal_pos hp0 (P.apply_ne_top (a, b))
  have h1 := ENNReal.toReal_pos (map_fst_ne_zero hp0) ((P.map Prod.fst).apply_ne_top a)
  have h2 := ENNReal.toReal_pos (map_snd_ne_zero hp0) ((P.map Prod.snd).apply_ne_top b)
  have hq := ENNReal.toReal_pos (hsub (((P.map Prod.snd).mem_support_iff b).2
    (map_snd_ne_zero hp0))) (Q'.apply_ne_top b)
  rw [← mul_add, ← Real.log_mul (div_pos hp (mul_pos h1 h2)).ne' (div_pos h2 hq).ne']
  congr 2; field_simp

/-- Convexity of `pmfMutualInfo` for a fixed first marginal `P₁.map Prod.fst = Q` and
`P₂.map Prod.fst = Q`. -/
theorem pmfMutualInfo_convex_fixed_fst {α β : Type*} [Fintype α] [Fintype β]
    {P₁ P₂ : PMF (α × β)} {Q : PMF α} (h₁ : P₁.map Prod.fst = Q) (h₂ : P₂.map Prod.fst = Q)
    {a b : ℝ≥0} (hab : a + b = 1) :
    pmfMutualInfo (P₁.mix hab P₂) ≤ (a : ℝ) * pmfMutualInfo P₁ + (b : ℝ) * pmfMutualInfo P₂ := by
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hmix : ∀ z : α × β, ((P₁.mix hab P₂) z).toReal =
      (a : ℝ) * (P₁ z).toReal + (b : ℝ) * (P₂ z).toReal := fun z ↦ by
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (P₁.apply_ne_top z))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (P₂.apply_ne_top z)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hfst : ∀ x : α, ((P₁.mix hab P₂).map Prod.fst x).toReal = (Q x).toReal := fun x ↦ by
    rw [toReal_map_fst_eq_sum]
    simp_rw [hmix, sum_add_distrib, ← mul_sum, ← toReal_map_fst_eq_sum, h₁, h₂]
    linear_combination (Q x).toReal * hab_r
  have hsnd : ∀ y : β, ((P₁.mix hab P₂).map Prod.snd y).toReal =
      (a : ℝ) * (P₁.map Prod.snd y).toReal + (b : ℝ) * (P₂.map Prod.snd y).toReal := fun y ↦ by
    rw [toReal_map_snd_eq_sum]
    simp_rw [hmix, sum_add_distrib, ← mul_sum, ← toReal_map_snd_eq_sum]
  rw [pmfMutualInfo_def, pmfMutualInfo_def, pmfMutualInfo_def, funext hmix, show
    (fun z : α × β ↦ ((P₁.mix hab P₂).map Prod.fst z.1).toReal *
      ((P₁.mix hab P₂).map Prod.snd z.2).toReal) = fun z : α × β ↦
        (a : ℝ) * ((P₁.map Prod.fst z.1).toReal * (P₁.map Prod.snd z.2).toReal) +
          (b : ℝ) * ((P₂.map Prod.fst z.1).toReal * (P₂.map Prod.snd z.2).toReal) by
      ext ⟨x, y⟩; rw [hfst x, hsnd y, h₁, h₂]; ring]
  exact discreteKLDiv_convex (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (pmf_prod_zero_imp P₁) (pmf_prod_zero_imp P₂) a.2 b.2

end MutualInfo

/-! ### Variational Characterization of `exPrime` and Strong Primal–Dual Equality -/

section PrimalDualChannel

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] in
/-- Membership criterion for `admissibleJointSet W Q`. -/
theorem mem_admissibleJointSet_iff (W : DiscreteChannel X Y) (Q : PMF X) (P : PMF (X × X)) :
    P ∈ admissibleJointSet W Q ↔ P.map Prod.fst = Q ∧
      ∀ x x' : X, P (x, x') ≠ 0 → InformationTheory.bhattacharyyaCoeff W x x' ≠ 0 := Iff.rfl

private lemma tilted_log_sum_le_kl (W : DiscreteChannel X Y) {Q Q' : PMF X} {P : PMF (X × X)}
    (hP : P ∈ admissibleJointSet W Q) (hsupp : (P.map Prod.snd).support ⊆ Q'.support)
    (a : X → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ x ∈ Q.support, 0 < ∑ x' : X, (Q' x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ)) :
    -ρ * ∑ x : X, (Q x).toReal * Real.log (∑ x' : X, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ)) ≤
      (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') -
        (∑ x : X, ∑ x' : X, (P (x, x')).toReal * (a x' - a x)) +
        ρ * discreteKLDiv (fun z : X × X ↦ (P z).toReal)
          (fun z : X × X ↦ (Q z.1).toReal * (Q' z.2).toReal) := by
  obtain ⟨hfst, hadm⟩ := (mem_admissibleJointSet_iff W Q P).1 hP
  let S : X → ℝ := fun x ↦ ∑ x' : X, (Q' x').toReal *
    (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ)
  suffices hslice : ∀ x : X, -(ρ * ((Q x).toReal * Real.log (S x))) ≤
      (∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') -
        (∑ x' : X, (P (x, x')).toReal * (a x' - a x)) + ρ * ∑ x' : X, (P (x, x')).toReal *
          Real.log ((P (x, x')).toReal / ((Q x).toReal * (Q' x').toReal)) by
    have hsum := sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hslice x
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    exact (by rw [sum_neg_distrib, ← mul_sum]; ring : -ρ * ∑ x : X,
      (Q x).toReal * Real.log (S x) = ∑ x : X, -(ρ * ((Q x).toReal * Real.log (S x)))).trans_le
        hsum
  intro x; by_cases hqx : Q x = 0
  · simp [hqx, show ∀ x' : X, P (x, x') = 0 from fun x' ↦ by
      by_contra hne; exact map_fst_ne_zero hne ((congrArg (· x) hfst).trans hqx)]
  have hqx_pos := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
  have hSx_pos := hS x ((Q.mem_support_iff x).2 hqx)
  let px : X → ℝ := fun x' ↦ (P (x, x')).toReal / (Q x).toReal
  let rx : X → ℝ := fun x' ↦ (Q' x').toReal *
    (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ) / S x
  have hpos_aux : ∀ x' : X, P (x, x') ≠ 0 → 0 < (Q' x').toReal ∧
      0 < InformationTheory.bhattacharyyaCoeff W x x' := fun x' hp0 ↦
    ⟨ENNReal.toReal_pos (hsupp (((P.map Prod.snd).mem_support_iff x').2 (map_snd_ne_zero hp0)))
      (Q'.apply_ne_top x'), lt_of_le_of_ne
        (InformationTheory.bhattacharyyaCoeff_nonneg W x x') (Ne.symm (hadm x x' hp0))⟩
  have hkl : 0 ≤ discreteKLDiv px rx :=
    discreteKLDiv_nonneg (fun _ ↦ div_nonneg ENNReal.toReal_nonneg hqx_pos.le)
      (fun x' ↦ div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
        (Real.exp_pos _).le) hSx_pos.le)
      (by dsimp [px]; rw [← sum_div, ← toReal_map_fst_eq_sum, hfst, div_self hqx_pos.ne'])
      (by dsimp [rx]; rw [← sum_div, div_self hSx_pos.ne']) fun x' hrx0 ↦ by
        by_contra hpx0; obtain ⟨hq', hz⟩ := hpos_aux x' (fun h ↦ hpx0 (by simp [px, h]))
        exact (div_pos (mul_pos (mul_pos hq' (Real.rpow_pos_of_pos hz _))
          (Real.exp_pos _)) hSx_pos).ne' hrx0
  have hid : ρ * (Q x).toReal * discreteKLDiv px rx =
      (∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') -
        (∑ x' : X, (P (x, x')).toReal * (a x' - a x)) + ρ * (∑ x' : X, (P (x, x')).toReal *
          Real.log ((P (x, x')).toReal / ((Q x).toReal * (Q' x').toReal))) +
        ρ * ((Q x).toReal * Real.log (S x)) := by
    rw [discreteKLDiv_eq_sum, mul_sum, mul_sum, show ρ * ((Q x).toReal * Real.log (S x)) =
        ∑ x' : X, (P (x, x')).toReal * (ρ * Real.log (S x)) by
        rw [← sum_mul, ← toReal_map_fst_eq_sum, hfst]; ring,
      ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x' _ ↦ ?_; dsimp [px, rx]
    by_cases hp0 : P (x, x') = 0; · simp [hp0]
    have hp := ENNReal.toReal_pos hp0 (P.apply_ne_top (x, x'))
    obtain ⟨hq', hz⟩ := hpos_aux x' hp0
    have hnum := mul_pos (mul_pos hq' (Real.rpow_pos_of_pos hz (1 / ρ)))
      (Real.exp_pos ((a x' - a x) / ρ))
    rw [Real.log_div (div_pos hp hqx_pos).ne' (div_pos hnum hSx_pos).ne',
      Real.log_div hp.ne' hqx_pos.ne', Real.log_div hnum.ne' hSx_pos.ne',
      Real.log_mul (mul_pos hq' (Real.rpow_pos_of_pos hz _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hq'.ne' (Real.rpow_pos_of_pos hz _).ne', Real.log_rpow hz, Real.log_exp,
      Real.log_div hp.ne' (mul_pos hqx_pos hq').ne', Real.log_mul hqx_pos.ne' hq'.ne',
      bhattacharyyaDist_def]
    have := hρ.ne'; have := hqx_pos.ne'; field_simp; ring
  linarith [mul_nonneg (mul_nonneg hρ.le hqx_pos.le) hkl]

/-- Variational joint-distribution representation of Gallager's weak channel expurgated function:
for `ρ > 0`,
$E_{\mathrm{x}}'(Q, \rho) =
\inf_{P \in K_W(Q)} \bigl(\mathbb{E}_P[d_B] + \rho I_P(X; \bar{X})\bigr)$. -/
theorem exPrime_eq_iInf_admissible (W : DiscreteChannel X Y) (Q : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    ((exPrime W Q ρ : ℝ) : EReal) =
      ⨅ P : {P : PMF (X × X) // P ∈ admissibleJointSet W Q},
        (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
          ρ * pmfMutualInfo P.1 : ℝ) : EReal) := by
  classical
  refine le_antisymm (le_iInf fun ⟨P, hP⟩ ↦ ?_) ?_
  · obtain ⟨hfst, hadm⟩ := (mem_admissibleJointSet_iff W Q P).1 hP
    let Q' : PMF X := P.map Prod.snd
    have hpos : ∀ x ∈ Q.support, 0 < ∑ x' : X, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) := fun x hx ↦ by
      have hqx : P.map Prod.fst x ≠ 0 := hfst ▸ (Q.mem_support_iff x).1 hx
      obtain ⟨x₀, _, hx₀⟩ := exists_ne_zero_of_sum_ne_zero (map_fst_eq_sum P x ▸ hqx)
      have hz0 := lt_of_le_of_ne (InformationTheory.bhattacharyyaCoeff_nonneg W x x₀)
        (Ne.symm (hadm x x₀ hx₀))
      exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos (map_snd_ne_zero hx₀)
        (Q'.apply_ne_top x₀)) (Real.rpow_pos_of_pos hz0 (1 / ρ)))
        (single_le_sum (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
          (mem_univ x₀))
    refine (coe_exPrime_le_exPrimeAux W Q Q' hρ).trans ?_
    rw [exPrimeAux_of_pos W Q Q' ρ hpos, EReal.coe_le_coe_iff]
    simpa only [Pi.zero_apply, sub_self, zero_div, Real.exp_zero, mul_one, mul_zero,
      sum_const_zero, sub_zero, pmfMutualInfo_def, hfst, Q'] using
      tilted_log_sum_le_kl W hP Subset.rfl 0 hρ
        (by simpa only [Pi.zero_apply, sub_self, zero_div, Real.exp_zero, mul_one] using hpos)
  · rw [coe_exPrime_eq_iInf W Q hρ]; refine le_iInf fun Q' ↦ ?_
    rw [exPrimeAux_def]; split_ifs with hpos; swap; · exact le_top
    let S : X → ℝ := fun x ↦ ∑ x' : X, (Q' x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)
    let w : X × X → ℝ := fun z ↦ (Q z.1).toReal *
      ((Q' z.2).toReal * (InformationTheory.bhattacharyyaCoeff W z.1 z.2) ^ (1 / ρ) / S z.1)
    have hw_nn : ∀ z : X × X, 0 ≤ w z := fun ⟨x, x'⟩ ↦ by
      by_cases hqx : Q x = 0; · simp [w, hqx]
      exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
        (hpos x ((Q.mem_support_iff x).2 hqx)).le)
    have hw_fst : ∀ x : X, (∑ x' : X, w (x, x')) = (Q x).toReal := fun x ↦ by
      dsimp [w]; by_cases hqx : Q x = 0; · simp [hqx]
      rw [← mul_sum, ← sum_div, show ∑ x', (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) = S x from rfl,
        div_self (hpos x ((Q.mem_support_iff x).2 hqx)).ne', mul_one]
    let PStar : PMF (X × X) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hw_nn z), Fintype.sum_prod_type]
      simp_rw [hw_fst, Q.sum_toReal_eq_one, ENNReal.ofReal_one])
    have hPR : ∀ z : X × X, (PStar z).toReal = w z := fun z ↦ ENNReal.toReal_ofReal (hw_nn z)
    have hPfst : PStar.map Prod.fst = Q := by
      ext x; refine (ENNReal.toReal_eq_toReal_iff' ((PStar.map Prod.fst).apply_ne_top x)
        (Q.apply_ne_top x)).1 ?_; rw [toReal_map_fst_eq_sum]; simp_rw [hPR]; exact hw_fst x
    have hw_z : ∀ x x' : X, InformationTheory.bhattacharyyaCoeff W x x' = 0 → w (x, x') = 0 :=
      fun x x' hz0 ↦ by dsimp [w]; rw [hz0, Real.zero_rpow (one_div_ne_zero hρ.ne')]; ring
    have hPadm : PStar ∈ admissibleJointSet W Q := ⟨hPfst, fun x x' hp0 hz0 ↦ hp0 (by
      change ENNReal.ofReal (w (x, x')) = 0; rw [hw_z x x' hz0, ENNReal.ofReal_zero])⟩
    have hPsupp : (PStar.map Prod.snd).support ⊆ Q'.support := fun x' hx' ↦ by
      rw [PMF.mem_support_iff] at hx' ⊢; intro hq'0; apply hx'; rw [map_snd_eq_sum]
      exact sum_eq_zero fun x _ ↦ by change ENNReal.ofReal (w (x, x')) = 0; simp [w, hq'0]
    refine (iInf_le (fun P : {P : PMF (X × X) // P ∈ admissibleJointSet W Q} ↦
      (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
        ρ * pmfMutualInfo P.1 : ℝ) : EReal)) ⟨PStar, hPadm⟩).trans (EReal.coe_le_coe_iff.2 ?_)
    have hkl_nn := discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) (PStar.map Prod.snd).sum_toReal_eq_one Q'.sum_toReal_eq_one
      fun x' hq0 ↦ by
        by_contra hp2; have hq' :=
          hPsupp (((PStar.map Prod.snd).mem_support_iff x').2 fun h ↦ hp2 (by simp [h]))
        exact (ENNReal.toReal_pos hq' (Q'.apply_ne_top x')).ne' hq0
    have hmi_le : pmfMutualInfo PStar ≤ discreteKLDiv (fun z : X × X ↦ (PStar z).toReal)
        (fun z : X × X ↦ (Q z.1).toReal * (Q' z.2).toReal) := by
      have hgold := pmfMutualInfo_add_klDiv_snd PStar Q' hPsupp; rw [hPfst] at hgold; linarith
    suffices heq : (∑ x : X, ∑ x' : X, (PStar (x, x')).toReal * bhattacharyyaDist W x x') +
        ρ * discreteKLDiv (fun z : X × X ↦ (PStar z).toReal)
          (fun z : X × X ↦ (Q z.1).toReal * (Q' z.2).toReal) =
        -ρ * ∑ x : X, (Q x).toReal * Real.log (S x) by
      linarith [mul_le_mul_of_nonneg_left hmi_le hρ.le]
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, mul_sum, ← sum_add_distrib, show
      -ρ * ∑ x : X, (Q x).toReal * Real.log (S x) =
        ∑ x : X, -(ρ * ((Q x).toReal * Real.log (S x))) by rw [sum_neg_distrib, ← mul_sum]; ring]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib, show -(ρ * ((Q x).toReal * Real.log (S x))) =
      ∑ x' : X, w (x, x') * (-ρ * Real.log (S x)) by rw [← sum_mul, hw_fst x]; ring]
    refine sum_congr rfl fun x' _ ↦ ?_; rw [hPR]
    rcases (hw_nn (x, x')).eq_or_lt with hw0 | hw_pos; · simp [← hw0]
    have hqx_ne : Q x ≠ 0 := fun h ↦ hw_pos.ne' (by simp [w, h])
    have hqx_pos := ENNReal.toReal_pos hqx_ne (Q.apply_ne_top x)
    have hq'_pos := ENNReal.toReal_pos (fun h ↦ hw_pos.ne' (by simp [w, h])) (Q'.apply_ne_top x')
    have hz_pos := lt_of_le_of_ne (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
      (Ne.symm fun h ↦ hw_pos.ne' (hw_z x x' h))
    have hSx_pos := hpos x ((Q.mem_support_iff x).2 hqx_ne)
    rw [show w (x, x') / ((Q x).toReal * (Q' x').toReal) =
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) / S x by
      dsimp [w]; have := hqx_pos.ne'; have := hq'_pos.ne'; have := hSx_pos.ne'; field_simp,
      Real.log_div (Real.rpow_pos_of_pos hz_pos _).ne' hSx_pos.ne',
      Real.log_rpow hz_pos, bhattacharyyaDist_def]
    have := hρ.ne'; field_simp; ring

private lemma ereal_neg_iSup_coe {ι : Sort*} (φ : ι → ℝ) :
    -(⨆ i : ι, (φ i : EReal)) = ⨅ i : ι, ((-φ i : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun i ↦ ?_) ?_
  · rw [EReal.coe_neg, EReal.neg_le_neg_iff]; exact le_iSup (fun j ↦ (φ j : EReal)) i
  · rw [← EReal.neg_le_neg_iff, neg_neg]; exact iSup_le fun i ↦ by
      simpa [EReal.coe_neg] using
        EReal.neg_le_neg_iff.2 (iInf_le (fun j ↦ ((-φ j : ℝ) : EReal)) i)

private def admissibleSimplex (W : DiscreteChannel X Y) (Q : PMF X) : Set (X × X → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ (∀ x, ∑ x', p (x, x') = (Q x).toReal) ∧
    (∀ x x', InformationTheory.bhattacharyyaCoeff W x x' = 0 → p (x, x') = 0)}

private lemma admissibleSimplex_nonempty (W : DiscreteChannel X Y) (Q : PMF X) :
    (admissibleSimplex W Q).Nonempty := by
  classical refine ⟨fun z ↦ if z.1 = z.2 then (Q z.1).toReal else 0,
    fun _ ↦ by dsimp only; split_ifs <;> positivity, fun _ ↦ by simp [sum_ite_eq],
    fun x x' hz ↦ by by_cases h : x = x' <;> simp_all [InformationTheory.bhattacharyyaCoeff_self]⟩

private lemma admissibleSimplex_convex (W : DiscreteChannel X Y) (Q : PMF X) :
    Convex ℝ (admissibleSimplex W Q) := by
  rintro p₁ ⟨h1a, h1b, h1c⟩ p₂ ⟨h2a, h2b, h2c⟩ a b ha hb hab
  refine ⟨fun z ↦ add_nonneg (mul_nonneg ha (h1a z)) (mul_nonneg hb (h2a z)), fun x ↦ ?_,
    fun x x' hz ↦ by simp [h1c x x' hz, h2c x x' hz]⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h1b x, h2b x]
  linear_combination (Q x).toReal * hab

private lemma admissibleSimplex_compact (W : DiscreteChannel X Y) (Q : PMF X) :
    IsCompact (admissibleSimplex W Q) := by
  refine (isCompact_univ_pi fun _ : X × X ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_
    (fun p ⟨ha, hb, _⟩ ⟨x, x'⟩ _ ↦ ⟨ha (x, x'), ((single_le_sum (fun u _ ↦ ha (x, u))
      (mem_univ x')).trans_eq (hb x)).trans
      (ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one x))⟩)
  have h1 : IsClosed {p : X × X → ℝ | ∀ z, 0 ≤ p z} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)
  have h2 : IsClosed {p : X × X → ℝ | ∀ x, ∑ x', p (x, x') = (Q x).toReal} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {p : X × X → ℝ |
      ∀ x x', InformationTheory.bhattacharyyaCoeff W x x' = 0 → p (x, x') = 0} := by
    simp_rw [Set.ofPred_forall]; refine isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦ ?_
    by_cases hz : InformationTheory.bhattacharyyaCoeff W x x' = 0
    · simpa [hz] using isClosed_eq (continuous_apply (x, x')) continuous_const
    · simp [hz]
  convert (h1.inter h2).inter h3 using 1; ext p; simp [admissibleSimplex, and_assoc]

private def simplexToPMF (W : DiscreteChannel X Y) (Q : PMF X) (p : X × X → ℝ)
    (hp : p ∈ admissibleSimplex W Q) : PMF (X × X) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (p z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp.1 z), Fintype.sum_prod_type]
    simp_rw [hp.2.1, Q.sum_toReal_eq_one, ENNReal.ofReal_one])

private lemma simplexToPMF_toReal (W : DiscreteChannel X Y) (Q : PMF X) {p : X × X → ℝ}
    (hp : p ∈ admissibleSimplex W Q) (z : X × X) :
    (simplexToPMF W Q p hp z).toReal = p z := ENNReal.toReal_ofReal (hp.1 z)

private lemma simplexToPMF_mem (W : DiscreteChannel X Y) (Q : PMF X) {p : X × X → ℝ}
    (hp : p ∈ admissibleSimplex W Q) : simplexToPMF W Q p hp ∈ admissibleJointSet W Q :=
  ⟨by ext x; refine (ENNReal.toReal_eq_toReal_iff'
        (((simplexToPMF W Q p hp).map Prod.fst).apply_ne_top x) (Q.apply_ne_top x)).1 ?_
      rw [toReal_map_fst_eq_sum]; simp_rw [simplexToPMF_toReal]; exact hp.2.1 x,
   fun x x' hp0 hz0 ↦ hp0 (by simp [simplexToPMF, hp.2.2 x x' hz0])⟩

private lemma mem_admissibleSimplex_of_pmf (W : DiscreteChannel X Y) (Q : PMF X)
    {P : PMF (X × X)} (hP : P ∈ admissibleJointSet W Q) :
    (fun z ↦ (P z).toReal) ∈ admissibleSimplex W Q :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, fun x ↦ by rw [← toReal_map_fst_eq_sum, hP.1],
   fun x x' hz ↦ by by_contra hp0; exact hP.2 x x' (fun h ↦ hp0 (by simp [h])) hz⟩

private lemma simplexToPMF_of_pmf (W : DiscreteChannel X Y) (Q : PMF X)
    {P : PMF (X × X)} (hP : P ∈ admissibleJointSet W Q) :
    simplexToPMF W Q (fun z ↦ (P z).toReal) (mem_admissibleSimplex_of_pmf W Q hP) = P := by
  ext z; simp only [simplexToPMF, PMF.ofFintype_apply]
  exact ENNReal.ofReal_toReal (P.apply_ne_top z)

/-- Strong primal–dual equality for the weak channel expurgated exponent (Eq. (9) of the paper):
$E_{\mathrm{ex}}'(Q, R) = \sup_{\rho \ge 1} \bigl(E_{\mathrm{x}}'(Q, \rho) - \rho R\bigr)$
unconditionally in `EReal` for all `R : ℝ` and `Q : PMF X`. -/
theorem exExPrime_eq_dual (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ) :
    exExPrime W Q R =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((exPrime W Q ρ.1 - ρ.1 * R : ℝ) : EReal) := by
  classical
  let K := admissibleSimplex W Q
  let D_r : (X × X → ℝ) → ℝ := fun p ↦ ∑ x : X, ∑ x' : X, p (x, x') * bhattacharyyaDist W x x'
  let I_r : (X × X → ℝ) → ℝ := fun p ↦
    discreteKLDiv p (fun z ↦ (Q z.1).toReal * ∑ u : X, p (u, z.2))
  have hI_pmf : ∀ p (hp : p ∈ K), pmfMutualInfo (simplexToPMF W Q p hp) = I_r p := fun p hp ↦ by
    rw [pmfMutualInfo_def, (simplexToPMF_mem W Q hp).1]; congr 1
    · ext z; exact simplexToPMF_toReal W Q hp z
    · ext ⟨x, x'⟩; rw [toReal_map_snd_eq_sum]; simp_rw [simplexToPMF_toReal]
  let M : ℝ → (X × X → ℝ) → ℝ := fun θ p ↦ -(D_r p + I_r p - R) - θ * (I_r p - R)
  have hcont_y : ∀ θ ∈ Set.Ici (0 : ℝ), ContinuousOn (fun p ↦ M θ p) K := fun _ _ ↦ by
    have hI_c : ContinuousOn I_r K :=
      (Continuous.continuousOn (f := fun p : X × X → ℝ ↦
        (∑ x : X, Real.negMulLog (Q x).toReal) + (∑ x' : X, Real.negMulLog (∑ x : X, p (x, x'))) -
          ∑ z : X × X, Real.negMulLog (p z)) (by fun_prop)).congr fun p hp ↦ by
        rw [← hI_pmf p hp, pmfMutualInfo_eq_entropy_sub, (simplexToPMF_mem W Q hp).1]
        simp_rw [pmfShannonEntropyReal_def]; congr 1
        · congr 1; exact sum_congr rfl fun _ _ ↦ by
            rw [toReal_map_snd_eq_sum]; simp_rw [simplexToPMF_toReal]
        · exact sum_congr rfl fun _ _ ↦ by rw [simplexToPMF_toReal]
    have hD_c : ContinuousOn D_r K := Continuous.continuousOn (by dsimp [D_r]; fun_prop)
    exact (hD_c.add hI_c |>.sub continuousOn_const).neg.sub
      (continuousOn_const.mul (hI_c.sub continuousOn_const))
  have hconc_y : ∀ θ ∈ Set.Ici (0 : ℝ), ConcaveOn ℝ K (fun p ↦ M θ p) := fun θ hθ ↦ by
    refine ⟨admissibleSimplex_convex W Q, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
    have hzero_K : ∀ p ∈ K, ∀ z : X × X,
        (Q z.1).toReal * (∑ u : X, p (u, z.2)) = 0 → p z = 0 := fun p hp ⟨x, x'⟩ h0 ↦ by
      rcases mul_eq_zero.1 h0 with hqx0 | hsum0
      · exact le_antisymm ((single_le_sum (fun u _ ↦ hp.1 (x, u)) (mem_univ x')).trans_eq
          ((hp.2.1 x).trans hqx0)) (hp.1 (x, x'))
      · exact (sum_eq_zero_iff_of_nonneg fun u _ ↦ hp.1 (u, x')).1 hsum0 x (mem_univ x)
    have hI_conv : I_r (a • p₁ + b • p₂) ≤ a * I_r p₁ + b * I_r p₂ := by
      change discreteKLDiv (fun z ↦ a * p₁ z + b * p₂ z)
        (fun z ↦ (Q z.1).toReal * ∑ u : X, (a * p₁ (u, z.2) + b * p₂ (u, z.2))) ≤ _
      rw [show (fun z : X × X ↦ (Q z.1).toReal * ∑ u : X, (a * p₁ (u, z.2) + b * p₂ (u, z.2))) =
          fun z : X × X ↦ a * ((Q z.1).toReal * ∑ u : X, p₁ (u, z.2)) +
            b * ((Q z.1).toReal * ∑ u : X, p₂ (u, z.2)) by
        ext ⟨x, x'⟩; simp_rw [sum_add_distrib, ← mul_sum]; ring]
      exact discreteKLDiv_convex hp₁.1 hp₂.1
        (fun ⟨_, x'⟩ ↦ mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun u _ ↦ hp₁.1 (u, x')))
        (fun ⟨_, x'⟩ ↦ mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun u _ ↦ hp₂.1 (u, x')))
        (hzero_K p₁ hp₁) (hzero_K p₂ hp₂) ha hb
    have hmul := mul_le_mul_of_nonneg_left hI_conv (by linarith [Set.mem_Ici.1 hθ] : 0 ≤ 1 + θ)
    have hR_eq : (a + b) * ((1 + θ) * R) = (1 + θ) * R := by rw [hab, one_mul]
    change a * M θ p₁ + b * M θ p₂ ≤ M θ (a • p₁ + b • p₂); dsimp [M]
    rw [show D_r (a • p₁ + b • p₂) = a * D_r p₁ + b * D_r p₂ by
      simp only [D_r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum]]; linarith
  have hminimax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (admissibleSimplex_nonempty W Q) (admissibleSimplex_convex W Q)
    (admissibleSimplex_compact W Q) (fun _ _ ↦ by dsimp [M]; fun_prop)
    (fun p _ ↦ ⟨convex_Ici 0, fun θ₁ _ θ₂ _ a b _ _ hab ↦ le_of_eq (by
      change -(D_r p + I_r p - R) - (a * θ₁ + b * θ₂) * (I_r p - R) =
        a * (-(D_r p + I_r p - R) - θ₁ * (I_r p - R)) +
          b * (-(D_r p + I_r p - R) - θ₂ * (I_r p - R))
      linear_combination (D_r p + I_r p - R) * hab)⟩) hcont_y hconc_y
  have hlhs : (⨆ p ∈ K, ⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)) = -exExPrime W Q R := by
    rw [exExPrime_def]; refine le_antisymm (iSup₂_le fun p hp ↦ ?_) ?_
    · let P := simplexToPMF W Q p hp; by_cases hIR : pmfMutualInfo P ≤ R
      · refine (iInf₂_le (0 : ℝ) (Set.mem_Ici.2 le_rfl)).trans ?_
        have hneg := EReal.neg_le_neg_iff.2 (iInf_le (fun P' : {P' : PMF (X × X) //
            P' ∈ admissibleJointSet W Q ∧ pmfMutualInfo P' ≤ R} ↦
          (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
            pmfMutualInfo P'.1 - R : ℝ) : EReal)) ⟨P, simplexToPMF_mem W Q hp, hIR⟩)
        rw [← EReal.coe_neg] at hneg
        simpa [M, D_r, P, ← hI_pmf p hp, simplexToPMF_toReal] using hneg
      · push Not at hIR; rw [hI_pmf p hp] at hIR
        suffices hbot : (⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)) = ⊥ by rw [hbot]; exact bot_le
        rw [eq_bot_iff, le_bot_iff]; by_contra hne
        have htop : (⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)) ≠ ⊤ :=
          (lt_of_le_of_lt (iInf₂_le (0 : ℝ) (Set.mem_Ici.2 le_rfl)) (EReal.coe_lt_top _)).ne
        obtain ⟨N, hN⟩ := exists_nat_gt
          ((M 0 p - (⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)).toReal) / (I_r p - R))
        have hle_r : (⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)).toReal ≤ M (N : ℝ) p :=
          EReal.coe_le_coe_iff.1
            ((EReal.coe_toReal htop hne).trans_le (iInf₂_le (N : ℝ) (Nat.cast_nonneg N)))
        have hdiv := (div_lt_iff₀ (sub_pos.2 hIR)).1 hN; dsimp only [M] at hle_r hdiv; nlinarith
    · rw [← EReal.neg_le_neg_iff, neg_neg]; refine le_iInf fun ⟨P, hP_adm, hPR⟩ ↦ ?_
      let p : X × X → ℝ := fun z ↦ (P z).toReal
      have hpK := mem_admissibleSimplex_of_pmf W Q hP_adm
      have hP_eq := simplexToPMF_of_pmf W Q hP_adm
      have hIR : I_r p ≤ R := by rw [← hI_pmf p hpK, hP_eq]; exact hPR
      have hge_M0 : ((-(D_r p + I_r p - R) : ℝ) : EReal) ≤
          ⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal) :=
        le_iInf₂ fun θ hθ ↦ EReal.coe_le_coe_iff.2 (by dsimp [M]; nlinarith [Set.mem_Ici.1 hθ])
      have hcomb := hge_M0.trans
        (le_iSup₂ (f := fun p' (_ : p' ∈ K) ↦ ⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p' : EReal)) p hpK)
      rw [EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg] at hcomb
      dsimp only; rwa [← hP_eq, hI_pmf p hpK, hP_eq]
  have hrhs : (⨅ θ ∈ Set.Ici (0 : ℝ), ⨆ p ∈ K, (M θ p : EReal)) =
      -(⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((exPrime W Q ρ.1 - ρ.1 * R : ℝ) : EReal)) := by
    have hslice : ∀ θ ∈ Set.Ici (0 : ℝ), (⨆ p ∈ K, (M θ p : EReal)) =
        ((-(exPrime W Q (1 + θ) - (1 + θ) * R) : ℝ) : EReal) := fun θ hθ ↦ by
      have hadm_eq := exPrime_eq_iInf_admissible W Q (by linarith [Set.mem_Ici.1 hθ] : 0 < 1 + θ)
      have hub : (⨆ p ∈ K, (M θ p : EReal)) ≤
          ((-(exPrime W Q (1 + θ) - (1 + θ) * R) : ℝ) : EReal) := by
        refine iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.2 ?_
        have hle_P : ((exPrime W Q (1 + θ) : ℝ) : EReal) ≤
            (((D_r p + (1 + θ) * I_r p : ℝ)) : EReal) := by
          rw [hadm_eq, ← hI_pmf p hp]
          exact (iInf_le (fun P' : {P' : PMF (X × X) // P' ∈ admissibleJointSet W Q} ↦
            (((∑ x, ∑ x', (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
              (1 + θ) * pmfMutualInfo P'.1 : ℝ) : EReal))
            ⟨simplexToPMF W Q p hp, simplexToPMF_mem W Q hp⟩).trans_eq
              (by congr 2; dsimp [D_r]; simp_rw [simplexToPMF_toReal])
        dsimp [M]; linarith [EReal.coe_le_coe_iff.1 hle_P]
      refine le_antisymm hub ?_; obtain ⟨p₀, hp₀⟩ := admissibleSimplex_nonempty W Q
      have hs_coe : (((⨆ p ∈ K, (M θ p : EReal)).toReal : ℝ) : EReal) =
          ⨆ p ∈ K, (M θ p : EReal) :=
        EReal.coe_toReal (lt_of_le_of_lt hub (EReal.coe_lt_top _)).ne
          (lt_of_lt_of_le (EReal.bot_lt_coe (M θ p₀))
            (le_iSup₂ (f := fun p (_ : p ∈ K) ↦ (M θ p : EReal)) p₀ hp₀)).ne'
      rw [← hs_coe, EReal.coe_le_coe_iff]
      have hex_ge : (((1 + θ) * R - (⨆ p ∈ K, (M θ p : EReal)).toReal : ℝ) : EReal) ≤
          ((exPrime W Q (1 + θ) : ℝ) : EReal) := by
        rw [hadm_eq]; refine le_iInf fun ⟨P, hP_adm⟩ ↦ ?_
        let p : X × X → ℝ := fun z ↦ (P z).toReal
        have hpK := mem_admissibleSimplex_of_pmf W Q hP_adm
        have hle_s := EReal.coe_le_coe_iff.1 (hs_coe ▸
          le_iSup₂ (f := fun p' (_ : p' ∈ K) ↦ (M θ p' : EReal)) p hpK)
        dsimp only; rw [EReal.coe_le_coe_iff, ← simplexToPMF_of_pmf W Q hP_adm,
          hI_pmf p hpK, simplexToPMF_of_pmf W Q hP_adm]; dsimp [M, D_r, p] at hle_s ⊢; linarith
      linarith [EReal.coe_le_coe_iff.1 hex_ge]
    rw [ereal_neg_iSup_coe]
    refine le_antisymm (le_iInf fun ⟨ρ, hρ⟩ ↦ ?_) (le_iInf₂ fun θ hθ ↦ ?_)
    · have hθ : ρ - 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (sub_nonneg.2 hρ)
      refine (iInf₂_le (ρ - 1) hθ).trans ?_; rw [hslice (ρ - 1) hθ]; ring_nf; exact le_rfl
    · rw [hslice θ hθ]; exact iInf_le (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦
        ((-(exPrime W Q ρ.1 - ρ.1 * R) : ℝ) : EReal)) ⟨1 + θ, by linarith [Set.mem_Ici.1 hθ]⟩
  simpa using congrArg Neg.neg (hlhs.symm.trans (hminimax.trans hrhs))

/-- `R ↦ exExPrime W Q R` is antitone (nonincreasing in the rate `R`). -/
theorem exExPrime_antitone (W : DiscreteChannel X Y) (Q : PMF X) :
    Antitone (fun R : ℝ ↦ exExPrime W Q R) := fun _ R₂ hR ↦ by
  dsimp only; rw [exExPrime_def, exExPrime_def]; exact le_iInf fun ⟨P, hP_adm, hPR₁⟩ ↦
    (iInf_le (fun P' : {P' : PMF (X × X) // P' ∈ admissibleJointSet W Q ∧ pmfMutualInfo P' ≤ R₂} ↦
      (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
        pmfMutualInfo P'.1 - R₂ : ℝ) : EReal)) ⟨P, hP_adm, hPR₁.trans hR⟩).trans
      (EReal.coe_le_coe_iff.2 (by linarith))

/-- Weak channel expurgated exponent is bounded above by CKM's channel expurgated exponent:
$E_{\mathrm{ex}}'(Q, R) \le E_{\mathrm{ex}}(Q, R)$. -/
theorem exExPrime_le_exEx (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ) :
    exExPrime W Q R ≤ exEx W Q R := by
  rw [exExPrime_def, exEx_def]; exact le_iInf fun ⟨P, h1, _, h3⟩ ↦ iInf_le (fun P' : {P' :
    PMF (X × X) // P' ∈ admissibleJointSet W Q ∧ pmfMutualInfo P' ≤ R} ↦
      (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
        pmfMutualInfo P'.1 - R : ℝ) : EReal)) ⟨P, h1, h3⟩

end PrimalDualChannel

/-! ### Regularity, Lipschitz Continuity, Multiplicative Stability, and CKM Comparison -/

section RegularityAndCKM

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_card_nonneg (α : Type*) [Fintype α] : 0 ≤ Real.log (Fintype.card α : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos; · simp [h0]
  exact Real.log_nonneg (Nat.one_le_cast.2 hpos)

private lemma exPrime_le_admissible_obj (W : DiscreteChannel X Y) {Q : PMF X} {P : PMF (X × X)}
    (hP : P ∈ admissibleJointSet W Q) {ρ : ℝ} (hρ : 0 < ρ) :
    exPrime W Q ρ ≤ (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') +
      ρ * pmfMutualInfo P := by
  rw [← EReal.coe_le_coe_iff, exPrime_eq_iInf_admissible W Q hρ]
  exact iInf_le (fun P' : {P' : PMF (X × X) // P' ∈ admissibleJointSet W Q} ↦
    (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
      ρ * pmfMutualInfo P'.1 : ℝ) : EReal)) ⟨P, hP⟩

private lemma exPrimeFamily_le_of_forall (W : DiscreteChannel X Y) {m : ℕ} (hm : 0 < m)
    (Q : Fin m → PMF X) {ρ B : ℝ} (h : ∀ c : Fin m, exPrime W (Q c) ρ ≤ B) :
    exPrimeFamily W Q ρ ≤ B := by
  classical rw [exPrimeFamily_def, dite_eq_left hm]
  exact max'_le _ _ _ fun y hy ↦ by obtain ⟨c, _, rfl⟩ := mem_image.1 hy; exact h c

private lemma lipschitz_of_pointwise {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hf : ∀ i u v, 0 < u → 0 < v → |f i v - f i u| ≤ L * |v - u|)
    (hge : ∀ i ρ, f i ρ ≤ g ρ) (hub : ∀ {ρ B}, (∀ i, f i ρ ≤ B) → g ρ ≤ B)
    {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) : |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁| := by
  have hs : ∀ u v, 0 < u → 0 < v → g v - g u ≤ L * |v - u| := fun u v hu hv ↦
    sub_le_iff_le_add'.2 (hub fun i ↦ by
      linarith [(abs_sub_le_iff.1 (hf i u v hu hv)).1, hge i u])
  exact abs_sub_le_iff.2 ⟨hs ρ₁ ρ₂ h1 h2, by rw [abs_sub_comm ρ₂ ρ₁]; exact hs ρ₂ ρ₁ h2 h1⟩

/-- Concavity of `ρ ↦ exPrime W Q ρ` on `(0, ∞)`. -/
theorem concaveOn_exPrime (W : DiscreteChannel X Y) (Q : PMF X) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun ρ ↦ exPrime W Q ρ) := by
  refine ⟨convex_Ioi 0, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  change a * exPrime W Q ρ₁ + b * exPrime W Q ρ₂ ≤ exPrime W Q (a * ρ₁ + b * ρ₂)
  have h1 : 0 < ρ₁ := Set.mem_Ioi.1 hρ₁; have h2 : 0 < ρ₂ := Set.mem_Ioi.1 hρ₂
  have hρ : 0 < a * ρ₁ + b * ρ₂ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos h1) (mul_nonneg hb h2.le)
  rw [← EReal.coe_le_coe_iff, exPrime_eq_iInf_admissible W Q hρ]
  refine le_iInf fun ⟨P, hP⟩ ↦ EReal.coe_le_coe_iff.2 ?_; dsimp only
  have hm1 := mul_le_mul_of_nonneg_left (exPrime_le_admissible_obj W hP h1) ha
  have hm2 := mul_le_mul_of_nonneg_left (exPrime_le_admissible_obj W hP h2) hb
  have hd : (a + b) * (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') =
      ∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x' := by rw [hab, one_mul]
  linarith

/-- Monotonicity of `exPrime W Q ρ` for `0 ≤ ρ₁ ≤ ρ₂`. -/
theorem exPrime_mono_rho (W : DiscreteChannel X Y) (Q : PMF X) {ρ₁ ρ₂ : ℝ}
    (h1 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) : exPrime W Q ρ₁ ≤ exPrime W Q ρ₂ := by
  rcases h1.eq_or_lt with rfl | h1_pos
  · rw [exPrime_def, ite_eq_left le_rfl]; exact exPrime_nonneg W Q ρ₂
  rw [← EReal.coe_le_coe_iff, exPrime_eq_iInf_admissible W Q (h1_pos.trans_le h12)]
  exact le_iInf fun ⟨P, hP⟩ ↦ EReal.coe_le_coe_iff.2 (by
    dsimp only; linarith [exPrime_le_admissible_obj W hP h1_pos,
      mul_le_mul_of_nonneg_right h12 (pmfMutualInfo_nonneg P)])

/-- Increment bound `exPrime W Q ρ₂ - exPrime W Q ρ₁ ≤ (ρ₂ - ρ₁) * H(Q)` for `0 < ρ₁ ≤ ρ₂`. -/
theorem exPrime_sub_le_mul_entropy (W : DiscreteChannel X Y) (Q : PMF X) {ρ₁ ρ₂ : ℝ}
    (h1 : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    exPrime W Q ρ₂ - exPrime W Q ρ₁ ≤ (ρ₂ - ρ₁) * pmfShannonEntropyReal Q := by
  suffices exPrime W Q ρ₂ - (ρ₂ - ρ₁) * pmfShannonEntropyReal Q ≤ exPrime W Q ρ₁ by linarith
  rw [← EReal.coe_le_coe_iff, exPrime_eq_iInf_admissible W Q h1]
  refine le_iInf fun ⟨P, hP⟩ ↦ EReal.coe_le_coe_iff.2 ?_; dsimp only
  linarith [exPrime_le_admissible_obj W hP (h1.trans_le h12), mul_le_mul_of_nonneg_left
    (((mem_admissibleJointSet_iff W Q P).1 hP).1 ▸ pmfMutualInfo_le_entropy_left P)
    (sub_nonneg.2 h12)]

/-- Lipschitz continuity of `exPrime W Q` on `(0, ∞)` with constant `Real.log |X|`. -/
theorem exPrime_lipschitz_Ioi (W : DiscreteChannel X Y) (Q : PMF X) {ρ₁ ρ₂ : ℝ}
    (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) :
    |exPrime W Q ρ₂ - exPrime W Q ρ₁| ≤ Real.log (Fintype.card X : ℝ) * |ρ₂ - ρ₁| := by
  have hdir : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      |exPrime W Q v - exPrime W Q u| ≤ Real.log (Fintype.card X : ℝ) * |v - u| := fun hu huv ↦ by
    rw [abs_of_nonneg (sub_nonneg.2 (exPrime_mono_rho W Q hu.le huv)),
      abs_of_nonneg (sub_nonneg.2 huv), mul_comm]
    exact (exPrime_sub_le_mul_entropy W Q hu huv).trans
      (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card Q) (sub_nonneg.2 huv))
  rcases le_total ρ₁ ρ₂ with h12 | h21; · exact hdir h1 h12
  rw [abs_sub_comm, abs_sub_comm ρ₂ ρ₁]; exact hdir h2 h21

/-- Nonnegativity and logarithmic growth bound for `exPrimeFamily W Q ρ` (`0 ≤ ρ`). -/
theorem exPrimeFamily_bounds (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ exPrimeFamily W Q ρ ∧ exPrimeFamily W Q ρ ≤ ρ * Real.log (Fintype.card X : ℝ) := by
  by_cases hm : 0 < m
  · exact ⟨(exPrime_nonneg W (Q ⟨0, hm⟩) ρ).trans (exPrime_le_exPrimeFamily W Q ρ ⟨0, hm⟩),
      exPrimeFamily_le_of_forall W hm Q fun c ↦ (exPrime_le_mul_entropy W (Q c) hρ).trans
        (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card (Q c)) hρ)⟩
  rw [exPrimeFamily_def, dite_eq_right hm]; exact ⟨le_rfl, mul_nonneg hρ (log_card_nonneg X)⟩

/-- Monotonicity of `exPrimeFamily W Q` on `[0, ∞)`. -/
theorem exPrimeFamily_mono_rho (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X)
    {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) : exPrimeFamily W Q ρ₁ ≤ exPrimeFamily W Q ρ₂ := by
  by_cases hm : 0 < m
  · exact exPrimeFamily_le_of_forall W hm Q fun c ↦
      (exPrime_mono_rho W (Q c) h1 h12).trans (exPrime_le_exPrimeFamily W Q ρ₂ c)
  rw [exPrimeFamily_def, dite_eq_right hm, exPrimeFamily_def, dite_eq_right hm]

/-- Lipschitz continuity of `exPrimeFamily W Q` on `(0, ∞)` with constant `Real.log |X|`. -/
theorem exPrimeFamily_lipschitz_Ioi (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X)
    {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) :
    |exPrimeFamily W Q ρ₂ - exPrimeFamily W Q ρ₁| ≤
      Real.log (Fintype.card X : ℝ) * |ρ₂ - ρ₁| := by
  by_cases hm : 0 < m
  · exact lipschitz_of_pointwise (f := fun c ρ ↦ exPrime W (Q c) ρ)
      (fun c _ _ hu hv ↦ exPrime_lipschitz_Ioi W (Q c) hu hv)
      (fun c ρ ↦ exPrime_le_exPrimeFamily W Q ρ c) (exPrimeFamily_le_of_forall W hm Q) h1 h2
  rw [exPrimeFamily_def, dite_eq_right hm, exPrimeFamily_def, dite_eq_right hm, sub_self,
    abs_zero]; exact mul_nonneg (log_card_nonneg X) (abs_nonneg _)

/-- `Set.range (fun Q : PMF X ↦ exPrime W Q ρ)` is bounded above for every `ρ : ℝ`. -/
theorem bddAbove_range_exPrime (W : DiscreteChannel X Y) (ρ : ℝ) :
    BddAbove (Set.range fun Q : PMF X ↦ exPrime W Q ρ) := by
  by_cases hρ : ρ ≤ 0
  · exact ⟨0, by rintro _ ⟨Q, rfl⟩; dsimp only; rw [exPrime_def, ite_eq_left hρ]⟩
  push Not at hρ; exact ⟨ρ * Real.log (Fintype.card X : ℝ), fun _ ⟨Q, hQ⟩ ↦ hQ ▸
    (exPrime_le_mul_entropy W Q hρ.le).trans
      (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card Q) hρ.le)⟩

/-- `exPrime W Q ρ ≤ exPrimeGlobal W ρ` for every `Q : PMF X` and `ρ : ℝ`. -/
theorem exPrime_le_exPrimeGlobal (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) :
    exPrime W Q ρ ≤ exPrimeGlobal W ρ := by
  rw [exPrimeGlobal_def]; exact le_csSup (bddAbove_range_exPrime W ρ) ⟨Q, rfl⟩

private lemma exPrimeGlobal_le_of_forall [Nonempty X] (W : DiscreteChannel X Y) {ρ B : ℝ}
    (h : ∀ Q : PMF X, exPrime W Q ρ ≤ B) : exPrimeGlobal W ρ ≤ B := by
  rw [exPrimeGlobal_def]; exact csSup_le ⟨_, PMF.uniformFintype X, rfl⟩ fun _ ⟨Q, hQ⟩ ↦ hQ ▸ h Q

/-- Nonnegativity and logarithmic growth bound for `exPrimeGlobal W ρ` (`0 ≤ ρ`). -/
theorem exPrimeGlobal_bounds [Nonempty X] (W : DiscreteChannel X Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ exPrimeGlobal W ρ ∧ exPrimeGlobal W ρ ≤ ρ * Real.log (Fintype.card X : ℝ) :=
  ⟨(exPrime_nonneg W (PMF.uniformFintype X) ρ).trans
      (exPrime_le_exPrimeGlobal W (PMF.uniformFintype X) ρ),
   exPrimeGlobal_le_of_forall W fun Q ↦ (exPrime_le_mul_entropy W Q hρ).trans
      (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card Q) hρ)⟩

/-- Monotonicity of `exPrimeGlobal W` on `[0, ∞)`. -/
theorem exPrimeGlobal_mono_rho [Nonempty X] (W : DiscreteChannel X Y) {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁)
    (h12 : ρ₁ ≤ ρ₂) : exPrimeGlobal W ρ₁ ≤ exPrimeGlobal W ρ₂ :=
  exPrimeGlobal_le_of_forall W fun Q ↦
    (exPrime_mono_rho W Q h1 h12).trans (exPrime_le_exPrimeGlobal W Q ρ₂)

/-- Lipschitz continuity of `exPrimeGlobal W` on `(0, ∞)` with constant `Real.log |X|`. -/
theorem exPrimeGlobal_lipschitz_Ioi [Nonempty X] (W : DiscreteChannel X Y) {ρ₁ ρ₂ : ℝ}
    (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) : |exPrimeGlobal W ρ₂ - exPrimeGlobal W ρ₁| ≤
      Real.log (Fintype.card X : ℝ) * |ρ₂ - ρ₁| :=
  lipschitz_of_pointwise (f := fun Q ρ ↦ exPrime W Q ρ)
    (fun Q _ _ hu hv ↦ exPrime_lipschitz_Ioi W Q hu hv)
    (fun Q ρ ↦ exPrime_le_exPrimeGlobal W Q ρ) (exPrimeGlobal_le_of_forall W) h1 h2

/-- Multiplicative stability of `exPrime` with respect to the input distribution `Q`:
if `0 < c`, `∀ x, c * Q₁(x) ≤ Q₂(x)`, and `Q₂.support ⊆ Q₁.support`, then
`c * exPrime W Q₁ ρ ≤ exPrime W Q₂ ρ` for `ρ > 0`. -/
theorem exPrime_mul_le_of_le_mul (W : DiscreteChannel X Y) {Q₁ Q₂ : PMF X} {c : ℝ} (hc : 0 < c)
    (hle : ∀ x : X, c * (Q₁ x).toReal ≤ (Q₂ x).toReal) (hsupp : Q₂.support ⊆ Q₁.support)
    {ρ : ℝ} (hρ : 0 < ρ) : c * exPrime W Q₁ ρ ≤ exPrime W Q₂ ρ := by
  have hsupp_eq : Q₂.support = Q₁.support := Subset.antisymm hsupp fun x hx ↦ by
    rw [PMF.mem_support_iff] at hx ⊢; intro hq₂0
    have hpos := mul_pos hc (ENNReal.toReal_pos hx (Q₁.apply_ne_top x))
    have := hle x; simp [hq₂0] at this; linarith
  rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf W Q₂ hρ]; refine le_iInf fun Q' ↦ ?_
  rw [exPrimeAux_def]; split_ifs with hpos₂; swap; · exact le_top
  have hpos₁ := hsupp_eq ▸ hpos₂; have h1 := coe_exPrime_le_exPrimeAux W Q₁ Q' hρ
  rw [exPrimeAux_of_pos W Q₁ Q' ρ hpos₁, EReal.coe_le_coe_iff] at h1
  refine EReal.coe_le_coe_iff.2 ((mul_le_mul_of_nonneg_left h1 hc.le).trans ?_)
  let S : X → ℝ := fun x ↦ ∑ x' : X, (Q' x').toReal *
    (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)
  have hrew : ∀ (Q : PMF X) (d : ℝ), d * (-ρ * ∑ x : X, (Q x).toReal * Real.log (S x)) =
      ∑ x : X, (d * (Q x).toReal) * (-ρ * Real.log (S x)) := fun Q d ↦ by
    rw [← mul_assoc, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  change c * (-ρ * ∑ x : X, (Q₁ x).toReal * Real.log (S x)) ≤
    -ρ * ∑ x : X, (Q₂ x).toReal * Real.log (S x)
  rw [hrew Q₁ c, ← one_mul (-ρ * _), hrew Q₂ 1]; refine sum_le_sum fun x _ ↦ ?_
  by_cases hq₁0 : Q₁ x = 0
  · simp [hq₁0, show Q₂ x = 0 by
      by_contra hne; exact (Q₁.mem_support_iff x).1 (hsupp ((Q₂.mem_support_iff x).2 hne)) hq₁0]
  have hSx_le1 : S x ≤ 1 := (sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
        (InformationTheory.bhattacharyyaCoeff_le_one W x x') (by positivity))
      ENNReal.toReal_nonneg).trans_eq (by simp [Q'.sum_toReal_eq_one])
  rw [one_mul]; exact mul_le_mul_of_nonneg_right (hle x) (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.2 hρ.le) (Real.log_nonpos (hpos₁ x ((Q₁.mem_support_iff x).2 hq₁0)).le hSx_le1))

private lemma le_tilted_bhattacharyya_sum (W : DiscreteChannel X Y) (Q : PMF X) (a : X → ℝ)
    (ρ : ℝ) (x : X) : (Q x).toReal ≤ ∑ x' : X, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ) := by
  simpa [InformationTheory.bhattacharyyaCoeff_self] using
    single_le_sum (f := fun x' : X ↦ (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ))
      (fun x' _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
        (Real.exp_pos _).le) (mem_univ x)

/-- Upper bound `exObj W Q a ρ ≤ ρ * H(Q)` for `ρ > 0` and any tilt `a : X → ℝ`. -/
theorem exObj_le_mul_entropy (W : DiscreteChannel X Y) (Q : PMF X) (a : X → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : exObj W Q a ρ ≤ ρ * pmfShannonEntropyReal Q := by
  rw [exObj_def, pmfShannonEntropyReal_def, mul_sum, mul_sum]; refine sum_le_sum fun x _ ↦ ?_
  by_cases hqx0 : Q x = 0; · simp [hqx0]
  have hqx := ENNReal.toReal_pos hqx0 (Q.apply_ne_top x)
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hqx (le_tilted_bhattacharyya_sum W Q a
    ρ x)) (mul_nonneg hρ.le hqx.le)
  rw [Real.negMulLog]; linarith

/-- `Set.range (fun a : X → ℝ ↦ exObj W Q a ρ)` is bounded above for `ρ > 0`. -/
theorem bddAbove_range_exObj (W : DiscreteChannel X Y) (Q : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    BddAbove (Set.range fun a : X → ℝ ↦ exObj W Q a ρ) :=
  ⟨ρ * pmfShannonEntropyReal Q, by rintro _ ⟨a, rfl⟩; exact exObj_le_mul_entropy W Q a hρ⟩

/-- `exObj W Q a ρ ≤ ex W Q ρ` for `ρ > 0`. -/
theorem exObj_le_ex (W : DiscreteChannel X Y) (Q : PMF X) (a : X → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    exObj W Q a ρ ≤ ex W Q ρ := by
  rw [ex_def, ite_eq_right (not_le.2 hρ)]; exact le_csSup (bddAbove_range_exObj W Q hρ) ⟨a, rfl⟩

/-- Gallager's weak channel expurgated function is at most CKM's channel expurgated function:
`exPrime W Q ρ ≤ ex W Q ρ` for all `ρ : ℝ`. -/
theorem exPrime_le_ex (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) :
    exPrime W Q ρ ≤ ex W Q ρ := by
  by_cases hρ : ρ ≤ 0; · rw [exPrime_def, ite_eq_left hρ, ex_def, ite_eq_left hρ]
  push Not at hρ
  have hpos : ∀ x ∈ Q.support, 0 < ∑ x' : X, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) := fun x hx ↦
    lt_of_lt_of_le (ENNReal.toReal_pos ((Q.mem_support_iff x).1 hx) (Q.apply_ne_top x))
      (by simpa using le_tilted_bhattacharyya_sum W Q 0 ρ x)
  have h1 := coe_exPrime_le_exPrimeAux W Q Q hρ
  rw [exPrimeAux_of_pos W Q Q ρ hpos, EReal.coe_le_coe_iff] at h1
  exact (h1.trans_eq (by rw [exObj_def]; simp)).trans (exObj_le_ex W Q 0 hρ)

/-- `0 ≤ ex W Q ρ` for all `ρ : ℝ`. -/
theorem ex_nonneg (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) : 0 ≤ ex W Q ρ :=
  (exPrime_nonneg W Q ρ).trans (exPrime_le_ex W Q ρ)

/-- `ex W Q ρ ≤ ρ * H(Q)` for `0 ≤ ρ`. -/
theorem ex_le_mul_entropy (W : DiscreteChannel X Y) (Q : PMF X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ex W Q ρ ≤ ρ * pmfShannonEntropyReal Q := by
  rcases hρ.eq_or_lt with rfl | hρ_pos; · rw [ex_def, ite_eq_left le_rfl, zero_mul]
  rw [ex_def, ite_eq_right (not_le.2 hρ_pos)]
  exact csSup_le ⟨exObj W Q 0 ρ, 0, rfl⟩ fun _ ⟨a, ha⟩ ↦ ha ▸ exObj_le_mul_entropy W Q a hρ_pos

/-- `Set.range (fun Q : PMF X ↦ ex W Q ρ)` is bounded above for all `ρ : ℝ`. -/
theorem bddAbove_range_ex (W : DiscreteChannel X Y) (ρ : ℝ) :
    BddAbove (Set.range fun Q : PMF X ↦ ex W Q ρ) := by
  by_cases hρ : ρ ≤ 0; · exact ⟨0, by rintro _ ⟨Q, rfl⟩; dsimp only; rw [ex_def, ite_eq_left hρ]⟩
  push Not at hρ; exact ⟨ρ * Real.log (Fintype.card X : ℝ), fun _ ⟨Q, hQ⟩ ↦ hQ ▸
    (ex_le_mul_entropy W Q hρ.le).trans
      (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card Q) hρ.le)⟩

/-- `ex W Q ρ ≤ exGlobal W ρ` for all `Q : PMF X` and `ρ : ℝ`. -/
theorem ex_le_exGlobal (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) :
    ex W Q ρ ≤ exGlobal W ρ := exGlobal_def W ρ ▸ le_csSup (bddAbove_range_ex W ρ) ⟨Q, rfl⟩

/-- Global comparison `exPrimeGlobal W ρ ≤ exGlobal W ρ`. -/
theorem exPrimeGlobal_le_exGlobal [Nonempty X] (W : DiscreteChannel X Y) (ρ : ℝ) :
    exPrimeGlobal W ρ ≤ exGlobal W ρ :=
  exPrimeGlobal_le_of_forall W fun Q ↦ (exPrime_le_ex W Q ρ).trans (ex_le_exGlobal W Q ρ)

/-- Weak primal–dual inequality for CKM's channel expurgated exponent:
for `1 ≤ ρ`, `((ex W Q ρ - ρ * R : ℝ) : EReal) ≤ exEx W Q R`. -/
theorem coe_ex_sub_le_exEx (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) : ((ex W Q ρ - ρ * R : ℝ) : EReal) ≤ exEx W Q R := by
  have hρ_pos : 0 < ρ := by linarith
  rw [exEx_def]; refine le_iInf fun ⟨P, hP_adm, hsnd, hPR⟩ ↦ EReal.coe_le_coe_iff.2 ?_; dsimp only
  obtain ⟨hfst, _⟩ := (mem_admissibleJointSet_iff W Q P).1 hP_adm
  suffices hex_le : ex W Q ρ ≤ (∑ x : X, ∑ x' : X, (P (x, x')).toReal *
      bhattacharyyaDist W x x') + ρ * pmfMutualInfo P by
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hρ) (sub_nonpos.2 hPR)]
  rw [ex_def, ite_eq_right (not_le.2 hρ_pos)]
  refine csSup_le ⟨exObj W Q 0 ρ, 0, rfl⟩ ?_; rintro _ ⟨a, rfl⟩; dsimp only; rw [exObj_def]
  have hcancel_a : (∑ x : X, ∑ x' : X, (P (x, x')).toReal * (a x' - a x)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [show (∑ x, ∑ x', (P (x, x')).toReal * a x') = ∑ x', (Q x').toReal * a x' by
        rw [sum_comm]
        exact sum_congr rfl fun x' _ ↦ by rw [← sum_mul, ← toReal_map_snd_eq_sum, hsnd],
      show (∑ x, ∑ x', (P (x, x')).toReal * a x) = ∑ x, (Q x).toReal * a x from
        sum_congr rfl fun x _ ↦ by rw [← sum_mul, ← toReal_map_fst_eq_sum, hfst], sub_self]
  have hbound := tilted_log_sum_le_kl W hP_adm (hsnd ▸ Subset.rfl) a hρ_pos fun x hx ↦
    lt_of_lt_of_le (ENNReal.toReal_pos ((Q.mem_support_iff x).1 hx) (Q.apply_ne_top x))
      (le_tilted_bhattacharyya_sum W Q a ρ x)
  rw [hcancel_a, sub_zero] at hbound; simpa [pmfMutualInfo_def, hfst, hsnd] using hbound

private lemma tendsto_sum_fintype {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun r ↦ ∑ i : ι, f i r) atTop (nhds (∑ i : ι, g i)) := by
  classical
  have hs : ∀ s : Finset ι, Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (nhds (∑ i ∈ s, g i)) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      simp_rw [sum_insert ha]; exact (h a).add ih
  exact hs Finset.univ

/-- Continuity of `r ↦ exObj W (Q_n r) a ρ` along any sequence `Q_n` with
`(Q_n r).support ⊆ Q.support` and pointwise convergence `(Q_n r x).toReal → (Q x).toReal`. -/
theorem tendsto_exObj_of_support_subset (W : DiscreteChannel X Y) {Q : PMF X}
    {Q_n : ℕ → PMF X} (a : X → ℝ) {ρ : ℝ} (hsupp : ∀ r, (Q_n r).support ⊆ Q.support)
    (htend : ∀ x, Tendsto (fun r ↦ (Q_n r x).toReal) atTop (nhds (Q x).toReal)) :
    Tendsto (fun r ↦ exObj W (Q_n r) a ρ) atTop (nhds (exObj W Q a ρ)) := by
  simp_rw [exObj_def]; refine tendsto_const_nhds.mul (tendsto_sum_fintype fun x ↦ ?_)
  by_cases hqx0 : Q x = 0
  · simp [hqx0, show ∀ r, Q_n r x = 0 from fun r ↦ by
      by_contra hne
      exact (Q.mem_support_iff x).1 (hsupp r (((Q_n r).mem_support_iff x).2 hne)) hqx0]
  have hsum_pos := lt_of_lt_of_le (ENNReal.toReal_pos hqx0 (Q.apply_ne_top x))
    (le_tilted_bhattacharyya_sum W Q a ρ x)
  exact (htend x).mul ((tendsto_sum_fintype fun x' : X ↦
    ((htend x').mul_const ((InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))).mul_const
      (Real.exp ((a x' - a x) / ρ))).log hsum_pos.ne')

end RegularityAndCKM

/-! ### Concave Hull on `[1, ∞)`, Carathéodory Reduction, and `theorem-dual-concave-hull` -/

section ConcaveHullAndDualEnvelope

private lemma le_concaveHullIciOne {g : ℝ → ℝ} {lambda_ : ℝ} (r : ℕ) (w ρ : Fin r → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsw : ∑ k, w k = 1) (hρ : ∀ k, 1 ≤ ρ k)
    (hsρ : ∑ k, w k * ρ k = lambda_) :
    ((∑ k, w k * g (ρ k) : ℝ) : EReal) ≤ concaveHullIciOne g lambda_ := by
  rw [concaveHullIciOne_def]; exact le_iSup (fun c : {c : Σ r : ℕ, (Fin r → ℝ) × (Fin r → ℝ) //
      (∀ k, 0 ≤ c.2.1 k) ∧ (∑ k, c.2.1 k = 1) ∧
      (∀ k, 1 ≤ c.2.2 k) ∧ (∑ k, c.2.1 k * c.2.2 k = lambda_)} ↦
    ((∑ k, c.1.2.1 k * g (c.1.2.2 k) : ℝ) : EReal)) ⟨⟨r, (w, ρ)⟩, hw, hsw, hρ, hsρ⟩

private lemma concaveHullIciOne_le_coe {g : ℝ → ℝ} {lambda_ B : ℝ}
    (h : ∀ (r : ℕ) (w ρ : Fin r → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      (∀ k, 1 ≤ ρ k) → ∑ k, w k * ρ k = lambda_ → ∑ k, w k * g (ρ k) ≤ B) :
    concaveHullIciOne g lambda_ ≤ (B : EReal) := by
  rw [concaveHullIciOne_def]
  exact iSup_le fun ⟨⟨r, w, ρ⟩, hw, hsw, hρ, hsρ⟩ ↦ EReal.coe_le_coe_iff.2 (h r w ρ hw hsw hρ hsρ)

private lemma concaveHullIciOne_of_lt_one (g : ℝ → ℝ) {lambda_ : ℝ} (hl : lambda_ < 1) :
    concaveHullIciOne g lambda_ = ⊥ := by
  rw [concaveHullIciOne_def, eq_bot_iff]
  refine iSup_le fun ⟨⟨r, w, ρ⟩, hw, hsum_w, hρ, hsum_ρ⟩ ↦ False.elim ?_
  have hge1 : 1 ≤ ∑ k : Fin r, w k * ρ k := (by simp [hsum_w] : (1 : ℝ) = ∑ k, w k * 1).trans_le
    (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hρ k) (hw k))
  linarith

private lemma concaveHullIciOne_mono {g₁ g₂ : ℝ → ℝ} (h : ∀ ρ, 1 ≤ ρ → g₁ ρ ≤ g₂ ρ)
    (lambda_ : ℝ) : concaveHullIciOne g₁ lambda_ ≤ concaveHullIciOne g₂ lambda_ := by
  rw [concaveHullIciOne_def, concaveHullIciOne_def]
  exact iSup_mono fun ⟨⟨_, w, ρ⟩, hw, _, hρ, _⟩ ↦ EReal.coe_le_coe_iff.2
    (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h (ρ k) (hρ k)) (hw k))

/-- One-dimensional Carathéodory two-point theorem for `concaveHullIciOne`:
for any `g : ℝ → ℝ` and `1 ≤ lambda_`, `concaveHullIciOne g lambda_` equals the supremum over
two-point convex combinations `(1 - θ) * ρ₁ + θ * ρ₂ = lambda_` with `1 ≤ ρ₁ ≤ lambda_ ≤ ρ₂`
and `θ ∈ [0, 1]`. -/
theorem concaveHullIciOne_eq_iSup_two_point (g : ℝ → ℝ) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    concaveHullIciOne g lambda_ =
      ⨆ p : {p : (ℝ × ℝ) × ℝ // 1 ≤ p.1.1 ∧ p.1.1 ≤ lambda_ ∧ lambda_ ≤ p.1.2 ∧
          p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - p.2) * p.1.1 + p.2 * p.1.2 = lambda_},
        (((1 - p.1.2) * g p.1.1.1 + p.1.2 * g p.1.1.2 : ℝ) : EReal) := by
  classical
  let TwoPt := {p : (ℝ × ℝ) × ℝ // 1 ≤ p.1.1 ∧ p.1.1 ≤ lambda_ ∧ lambda_ ≤ p.1.2 ∧
    p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - p.2) * p.1.1 + p.2 * p.1.2 = lambda_}
  let twoObj : TwoPt → EReal :=
    fun p ↦ (((1 - p.1.2) * g p.1.1.1 + p.1.2 * g p.1.1.2 : ℝ) : EReal)
  change concaveHullIciOne g lambda_ = ⨆ p : TwoPt, twoObj p; refine le_antisymm ?_ ?_
  · have hself : ((g lambda_ : ℝ) : EReal) ≤ ⨆ p : TwoPt, twoObj p :=
      (le_iSup twoObj ⟨((lambda_, lambda_), 0), hl, le_rfl, le_rfl,
        ⟨le_rfl, zero_le_one⟩, by ring⟩).trans' (by dsimp [twoObj]; norm_num)
    by_cases htop : (⨆ p : TwoPt, twoObj p) = ⊤; · rw [htop]; exact le_top
    set S := (⨆ p : TwoPt, twoObj p).toReal; have hS_coe : (S : EReal) = ⨆ p : TwoPt, twoObj p :=
      EReal.coe_toReal htop (lt_of_lt_of_le (EReal.bot_lt_coe (g lambda_)) hself).ne'
    have hg_le_S : g lambda_ ≤ S := EReal.coe_le_coe_iff.1 (hself.trans_eq hS_coe.symm)
    rw [← hS_coe]; refine concaveHullIciOne_le_coe fun r w ρ hw hsum_w hρ hsum_ρ ↦ ?_
    let L := Finset.univ.filter (fun i : Fin r ↦ ρ i < lambda_)
    let M := Finset.univ.filter (fun i : Fin r ↦ ρ i = lambda_)
    let U := Finset.univ.filter (fun j : Fin r ↦ lambda_ < ρ j); have hsplit : ∀ f : Fin r → ℝ,
        (∑ k : Fin r, f k) = (∑ i ∈ L, f i) + (∑ k ∈ M, f k) + (∑ j ∈ U, f j) := fun f ↦ by
      simp_rw [L, M, U, sum_filter, ← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
      rcases lt_trichotomy (ρ k) lambda_ with hlt | heq | hgt
      · simp [hlt, hlt.ne, not_lt.2 hlt.le]
      · simp [heq]
      · simp [hgt, hgt.ne', not_lt.2 hgt.le]
    let D : ℝ := ∑ i ∈ L, w i * (lambda_ - ρ i)
    have hD_eq : D = ∑ j ∈ U, w j * (ρ j - lambda_) := by
      have h0 : (∑ k : Fin r, w k * (lambda_ - ρ k)) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum_w, hsum_ρ]; ring
      rw [hsplit (fun k ↦ w k * (lambda_ - ρ k)),
        sum_eq_zero (s := M) (fun k hk ↦ by simp [(mem_filter.1 hk).2]),
        show (∑ j ∈ U, w j * (lambda_ - ρ j)) = -(∑ j ∈ U, w j * (ρ j - lambda_)) by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring] at h0
      dsimp [D]; linarith
    have hD_nn : 0 ≤ D :=
      sum_nonneg fun i hi ↦ mul_nonneg (hw i) (sub_nonneg.2 (mem_filter.1 hi).2.le)
    have hM_sum : (∑ k ∈ M, w k * g (ρ k)) ≤ (∑ k ∈ M, w k) * S := by
      rw [show (∑ k ∈ M, w k * g (ρ k)) = (∑ k ∈ M, w k) * g lambda_ by
        rw [sum_mul]; exact sum_congr rfl fun k hk ↦ by rw [(mem_filter.1 hk).2]]
      exact mul_le_mul_of_nonneg_left hg_le_S (sum_nonneg fun k _ ↦ hw k)
    rcases hD_nn.eq_or_lt with hD0 | hD_pos
    · have hwL : ∀ i ∈ L, w i = 0 := fun i hi ↦ (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i'
          hi' ↦ mul_nonneg (hw i') (sub_nonneg.2 (mem_filter.1 hi').2.le)).1 hD0.symm i hi)
          ).resolve_right (sub_pos.2 (mem_filter.1 hi).2).ne'
      have hwU : ∀ j ∈ U, w j = 0 := fun j hj ↦ (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j'
          hj' ↦ mul_nonneg (hw j') (sub_nonneg.2 (mem_filter.1 hj').2.le)).1
          (hD_eq.symm.trans hD0.symm) j hj)).resolve_right (sub_pos.2 (mem_filter.1 hj).2).ne'
      have hw_sp := hsplit w; rw [hsum_w, sum_eq_zero hwL, sum_eq_zero hwU] at hw_sp
      rw [hsplit (fun k ↦ w k * g (ρ k)), sum_eq_zero (s := L) (fun i hi ↦ by simp [hwL i hi]),
        sum_eq_zero (s := U) (fun j hj ↦ by simp [hwU j hj])]
      have hwM1 : ∑ k ∈ M, w k = 1 := by linarith
      linarith [hwM1 ▸ hM_sum]
    · let θ : Fin r → Fin r → ℝ := fun i j ↦ (lambda_ - ρ i) / (ρ j - ρ i)
      let γ : Fin r → Fin r → ℝ := fun i j ↦ w i * w j * (ρ j - ρ i) / D
      have hpair_le : ∀ i ∈ L, ∀ j ∈ U, (1 - θ i j) * g (ρ i) + θ i j * g (ρ j) ≤ S :=
        fun i hi j hj ↦ by
          have hi_lt := (mem_filter.1 hi).2; have hj_gt := (mem_filter.1 hj).2
          have hji : 0 < ρ j - ρ i := by linarith
          exact EReal.coe_le_coe_iff.1 ((le_iSup twoObj ⟨((ρ i, ρ j), θ i j), hρ i, hi_lt.le,
            hj_gt.le, ⟨div_nonneg (by linarith) hji.le, (div_le_one hji).2 (by linarith)⟩,
            by dsimp [θ]; have := hji.ne'; field_simp; ring⟩).trans_eq hS_coe.symm)
      have hmarg_L : ∀ i ∈ L, (∑ j ∈ U, γ i j * (1 - θ i j)) = w i := fun i hi ↦ by
        have hi_lt := (mem_filter.1 hi).2
        rw [sum_congr rfl (fun j hj ↦ show γ i j * (1 - θ i j) =
            (w i / D) * (w j * (ρ j - lambda_)) by
          have := (by linarith [(mem_filter.1 hj).2] : 0 < ρ j - ρ i).ne'
          have := hD_pos.ne'; dsimp [γ, θ]; field_simp; ring),
          ← mul_sum, ← hD_eq, div_mul_cancel₀ _ hD_pos.ne']
      have hmarg_U : ∀ j ∈ U, (∑ i ∈ L, γ i j * θ i j) = w j := fun j hj ↦ by
        have hj_gt := (mem_filter.1 hj).2
        rw [sum_congr rfl (fun i hi ↦ show γ i j * θ i j =
            (w j / D) * (w i * (lambda_ - ρ i)) by
          have := (by linarith [(mem_filter.1 hi).2] : 0 < ρ j - ρ i).ne'
          have := hD_pos.ne'; dsimp [γ, θ]; field_simp), ← mul_sum, div_mul_cancel₀ _ hD_pos.ne']
      have hLU_eq : ∀ f : Fin r → ℝ, (∑ i ∈ L, w i * f i) + (∑ j ∈ U, w j * f j) =
          ∑ i ∈ L, ∑ j ∈ U, γ i j * ((1 - θ i j) * f i + θ i j * f j) := fun f ↦ by
        rw [show (∑ i ∈ L, w i * f i) = ∑ i ∈ L, ∑ j ∈ U, γ i j * (1 - θ i j) * f i from
            sum_congr rfl fun i hi ↦ by rw [← sum_mul, hmarg_L i hi],
          show (∑ j ∈ U, w j * f j) = ∑ i ∈ L, ∑ j ∈ U, γ i j * θ i j * f j by
            rw [sum_comm]; exact sum_congr rfl fun j hj ↦ by rw [← sum_mul, hmarg_U j hj],
          ← sum_add_distrib]
        refine sum_congr rfl fun _ _ ↦ ?_; rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      have hLU_le : (∑ i ∈ L, w i * g (ρ i)) + (∑ j ∈ U, w j * g (ρ j)) ≤
          ((∑ i ∈ L, w i) + (∑ j ∈ U, w j)) * S := by
        have hγ_sum : (∑ i ∈ L, w i) + (∑ j ∈ U, w j) = ∑ i ∈ L, ∑ j ∈ U, γ i j := by
          simpa using hLU_eq (fun _ ↦ 1)
        rw [hLU_eq (fun k ↦ g (ρ k)), hγ_sum, sum_mul]; refine sum_le_sum fun i hi ↦ ?_
        rw [sum_mul]
        refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpair_le i hi j hj) ?_
        have := (mem_filter.1 hi).2; have := (mem_filter.1 hj).2
        exact div_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j)) (by linarith)) hD_pos.le
      have htot_S : ((∑ i ∈ L, w i) + (∑ j ∈ U, w j)) * S + (∑ k ∈ M, w k) * S = S := by
        have hw_sp := (hsplit w).symm.trans hsum_w; linear_combination S * hw_sp
      rw [hsplit (fun k ↦ w k * g (ρ k))]; linarith
  · refine iSup_le fun ⟨⟨(ρ₁, ρ₂), θ⟩, h1, h1l, hl2, hθ, hcomb⟩ ↦ ?_
    let w : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 - θ else θ
    let ρ : Fin 2 → ℝ := fun k ↦ if k = 0 then ρ₁ else ρ₂; refine (le_concaveHullIciOne 2 w ρ
      (fun k ↦ by fin_cases k <;> dsimp [w] <;> linarith [hθ.1, hθ.2])
      (by rw [Fin.sum_univ_two]; dsimp [w]; ring)
      (fun k ↦ by fin_cases k <;> dsimp [ρ] <;> linarith)
      (by rw [Fin.sum_univ_two]; dsimp [w, ρ]; exact hcomb)).trans' ?_
    rw [Fin.sum_univ_two]; dsimp [twoObj, w, ρ]; exact le_rfl

/-- `concaveHullIciOne g lambda_` dominates `g lambda_` on `[1, ∞)`. -/
theorem concaveHullIciOne_ge_self (g : ℝ → ℝ) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    (g lambda_ : EReal) ≤ concaveHullIciOne g lambda_ := by
  simpa using le_concaveHullIciOne (g := g) 1 (fun _ ↦ 1) (fun _ ↦ lambda_)
    (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ hl) (by simp)

/-- `concaveHullIciOne g lambda_ ≠ ⊥` for `1 ≤ lambda_`. -/
theorem concaveHullIciOne_ne_bot (g : ℝ → ℝ) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    concaveHullIciOne g lambda_ ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe (g lambda_)) (concaveHullIciOne_ge_self g hl)).ne'

private lemma concaveHullIciOne_le_linear {g : ℝ → ℝ} {L : ℝ}
    (hL : ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|) (lambda_ : ℝ) :
    concaveHullIciOne g lambda_ ≤ ((g 1 + L * (lambda_ - 1) : ℝ) : EReal) := by
  refine concaveHullIciOne_le_coe fun r w ρ hw hsum_w hρ hsum_ρ ↦ ?_
  have hpt : ∀ k : Fin r, g (ρ k) ≤ g 1 + L * (ρ k - 1) := fun k ↦ by
    have hlip := (abs_le.1 (hL 1 le_rfl (ρ k) (hρ k))).2
    rw [abs_of_nonneg (sub_nonneg.2 (hρ k))] at hlip; linarith
  calc (∑ k : Fin r, w k * g (ρ k)) ≤ ∑ k : Fin r, w k * (g 1 + L * (ρ k - 1)) :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hpt k) (hw k)
    _ = g 1 + L * (lambda_ - 1) := by
        simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_assoc,
          mul_comm (w _) L, mul_assoc, ← mul_sum, hsum_w, hsum_ρ]; ring

/-- `concaveHullIciOne g lambda_ ≠ ⊤` when `g` is Lipschitz on `[1, ∞)`. -/
theorem concaveHullIciOne_ne_top (g : ℝ → ℝ)
    (hlip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|) (lambda_ : ℝ) :
    concaveHullIciOne g lambda_ ≠ ⊤ := by
  obtain ⟨L, _, hL⟩ := hlip
  exact (lt_of_le_of_lt (concaveHullIciOne_le_linear hL lambda_) (EReal.coe_lt_top _)).ne

private lemma coe_toReal_concaveHullIciOne (g : ℝ → ℝ)
    (hlip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|) {lambda_ : ℝ}
    (hl : 1 ≤ lambda_) :
    (((concaveHullIciOne g lambda_).toReal : ℝ) : EReal) = concaveHullIciOne g lambda_ :=
  EReal.coe_toReal (concaveHullIciOne_ne_top g hlip lambda_) (concaveHullIciOne_ne_bot g hl)

/-- Concavity of `lambda_ ↦ (concaveHullIciOne g lambda_).toReal` on `Set.Ici 1` when `g` is
Lipschitz on `[1, ∞)`. -/
theorem concaveOn_toReal_concaveHullIciOne (g : ℝ → ℝ)
    (hlip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|) :
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (fun lambda_ ↦ (concaveHullIciOne g lambda_).toReal) := by
  refine ⟨convex_Ici 1, fun l₁ hl₁ l₂ hl₂ a b ha hb hab ↦ ?_⟩
  change a * (concaveHullIciOne g l₁).toReal + b * (concaveHullIciOne g l₂).toReal ≤
    (concaveHullIciOne g (a * l₁ + b * l₂)).toReal
  have hl₁' : 1 ≤ l₁ := Set.mem_Ici.1 hl₁; have hl₂' : 1 ≤ l₂ := Set.mem_Ici.1 hl₂
  have hl₁₂ : 1 ≤ a * l₁ + b * l₂ := by nlinarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  set h₁ := (concaveHullIciOne g l₁).toReal; set h₂ := (concaveHullIciOne g l₂).toReal
  set h₁₂ := (concaveHullIciOne g (a * l₁ + b * l₂)).toReal
  suffices hpair : ∀ (r₁ : ℕ) (w₁ ρ₁ : Fin r₁ → ℝ), (∀ k, 0 ≤ w₁ k) → ∑ k, w₁ k = 1 →
      (∀ k, 1 ≤ ρ₁ k) → ∑ k, w₁ k * ρ₁ k = l₁ →
      ∀ (r₂ : ℕ) (w₂ ρ₂ : Fin r₂ → ℝ), (∀ k, 0 ≤ w₂ k) → ∑ k, w₂ k = 1 →
        (∀ k, 1 ≤ ρ₂ k) → ∑ k, w₂ k * ρ₂ k = l₂ →
        a * (∑ i, w₁ i * g (ρ₁ i)) + b * (∑ j, w₂ j * g (ρ₂ j)) ≤ h₁₂ by
    have step1 : ∀ (r₂ : ℕ) (w₂ ρ₂ : Fin r₂ → ℝ), (∀ k, 0 ≤ w₂ k) → ∑ k, w₂ k = 1 →
        (∀ k, 1 ≤ ρ₂ k) → ∑ k, w₂ k * ρ₂ k = l₂ →
        a * h₁ + b * (∑ j, w₂ j * g (ρ₂ j)) ≤ h₁₂ := fun r₂ w₂ ρ₂ hw₂ hsw₂ hρ₂ hsρ₂ ↦ by
      have hle : (h₁ : EReal) ≤ (((h₁₂ - b * (∑ j, w₂ j * g (ρ₂ j))) / a : ℝ) : EReal) := by
        rw [coe_toReal_concaveHullIciOne g hlip hl₁']
        exact concaveHullIciOne_le_coe fun r₁ w₁ ρ₁ hw₁ hsw₁ hρ₁ hsρ₁ ↦ (le_div_iff₀' ha_pos).2
          (by linarith [hpair r₁ w₁ ρ₁ hw₁ hsw₁ hρ₁ hsρ₁ r₂ w₂ ρ₂ hw₂ hsw₂ hρ₂ hsρ₂])
      linarith [(le_div_iff₀' ha_pos).1 (EReal.coe_le_coe_iff.1 hle)]
    have hle : (h₂ : EReal) ≤ (((h₁₂ - a * h₁) / b : ℝ) : EReal) := by
      rw [coe_toReal_concaveHullIciOne g hlip hl₂']
      exact concaveHullIciOne_le_coe fun r₂ w₂ ρ₂ hw₂ hsw₂ hρ₂ hsρ₂ ↦
        (le_div_iff₀' hb_pos).2 (by linarith [step1 r₂ w₂ ρ₂ hw₂ hsw₂ hρ₂ hsρ₂])
    linarith [(le_div_iff₀' hb_pos).1 (EReal.coe_le_coe_iff.1 hle)]
  intro r₁ w₁ ρ₁ hw₁ hsw₁ hρ₁ hsρ₁ r₂ w₂ ρ₂ hw₂ hsw₂ hρ₂ hsρ₂
  let w : Fin (r₁ + r₂) → ℝ := Fin.addCases (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
  let ρ : Fin (r₁ + r₂) → ℝ := Fin.addCases ρ₁ ρ₂
  rw [← EReal.coe_le_coe_iff, coe_toReal_concaveHullIciOne g hlip hl₁₂]
  refine (le_concaveHullIciOne (r₁ + r₂) w ρ
    (Fin.addCases (fun i ↦ by simp only [w, Fin.addCases_left]; exact mul_nonneg ha (hw₁ i))
      (fun j ↦ by simp only [w, Fin.addCases_right]; exact mul_nonneg hb (hw₂ j)))
    (by rw [Fin.sum_univ_add]; simp only [w, Fin.addCases_left, Fin.addCases_right, ← mul_sum,
      hsw₁, hsw₂, mul_one, hab])
    (Fin.addCases (fun i ↦ by simp only [ρ, Fin.addCases_left]; exact hρ₁ i)
      (fun j ↦ by simp only [ρ, Fin.addCases_right]; exact hρ₂ j))
    (by rw [Fin.sum_univ_add]; simp only [w, ρ, Fin.addCases_left, Fin.addCases_right, mul_assoc,
      ← mul_sum, hsρ₁, hsρ₂])).trans' ?_
  rw [EReal.coe_le_coe_iff, Fin.sum_univ_add]
  simp only [w, ρ, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← mul_sum, le_rfl]

/-- Continuity of `lambda_ ↦ (concaveHullIciOne g lambda_).toReal` on `Set.Ici 1` when `g` is
Lipschitz on `[1, ∞)`. -/
theorem continuousOn_toReal_concaveHullIciOne (g : ℝ → ℝ)
    (hlip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|) :
    ContinuousOn (fun lambda_ ↦ (concaveHullIciOne g lambda_).toReal) (Set.Ici (1 : ℝ)) := by
  let h : ℝ → ℝ := fun lambda_ ↦ (concaveHullIciOne g lambda_).toReal
  change ContinuousOn h (Set.Ici 1)
  have hopen_cont := ((concaveOn_toReal_concaveHullIciOne g hlip).subset Set.Ioi_subset_Ici_self
    (convex_Ioi 1)).continuousOn isOpen_Ioi
  intro l hl; rcases (Set.mem_Ici.1 hl).eq_or_lt with rfl | hl_gt
  · obtain ⟨L, hL0, hL⟩ := hlip
    have hh_ge : ∀ x ≥ 1, g x ≤ h x := fun x hx ↦ EReal.coe_le_coe_iff.1
      ((concaveHullIciOne_ge_self g hx).trans_eq
        (coe_toReal_concaveHullIciOne g ⟨L, hL0, hL⟩ hx).symm)
    have hh_le : ∀ x ≥ 1, h x ≤ g 1 + L * (x - 1) := fun x hx ↦ EReal.coe_le_coe_iff.1
      ((coe_toReal_concaveHullIciOne g ⟨L, hL0, hL⟩ hx).trans_le
        (concaveHullIciOne_le_linear hL x))
    have hh1 : h 1 = g 1 := by linarith [hh_ge 1 le_rfl, hh_le 1 le_rfl]
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun x hx hdist ↦ ?_⟩
    have hx1 : 1 ≤ x := Set.mem_Ici.1 hx; have hglip := (abs_le.1 (hL 1 le_rfl x hx1)).1
    have hnn := abs_of_nonneg (sub_nonneg.2 hx1); rw [hnn] at hglip
    rw [Real.dist_eq, hnn] at hdist
    have hlt : L * (x - 1) < ε := (by nlinarith : L * (x - 1) ≤ (L + 1) * (x - 1)).trans_lt
      ((mul_lt_mul_of_pos_left hdist (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith)))
    rw [Real.dist_eq, hh1, abs_lt]; exact ⟨by linarith [hh_ge x hx1], by linarith [hh_le x hx1]⟩
  · exact (hopen_cont.continuousAt (isOpen_Ioi.mem_nhds hl_gt)).continuousWithinAt

private lemma ereal_neg_sub_coe {G : EReal} (hG : G ≠ ⊥) (c : ℝ) :
    -(((-c : ℝ) : EReal) - G) = G + (c : EReal) := by
  induction G with
  | bot => exact False.elim (hG rfl)
  | top => simp [sub_eq_add_neg]
  | coe u => rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring

private lemma ereal_iSup_add_coe {ι : Sort*} [Nonempty ι] (φ : ι → ℝ) (c : ℝ) :
    (⨆ i : ι, (φ i : EReal)) + (c : EReal) = ⨆ i : ι, ((φ i + c : ℝ) : EReal) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_add (φ i) c ▸
    add_le_add_left (le_iSup (fun j ↦ (φ j : EReal)) i) _)
  set H : EReal := ⨆ i : ι, ((φ i + c : ℝ) : EReal)
  have hH_b := (lt_of_lt_of_le (EReal.bot_lt_coe (φ i₀ + c))
    (le_iSup (fun i ↦ ((φ i + c : ℝ) : EReal)) i₀)).ne'
  induction hH : H with
  | bot => exact False.elim (hH_b hH)
  | top => exact le_top
  | coe v =>
    refine (add_le_add_left (iSup_le fun i ↦ (EReal.coe_le_coe_iff.2 (by
      linarith [EReal.coe_le_coe_iff.1 ((le_iSup (fun j ↦ ((φ j + c : ℝ) : EReal)) i).trans_eq
        hH)]) : (φ i : EReal) ≤ ((v - c : ℝ) : EReal))) _).trans_eq ?_
    rw [← EReal.coe_add, sub_add_cancel]

/-- Fenchel–Moreau biconjugation identity on `[1, ∞)`: for any `g : ℝ → ℝ` that is Lipschitz on
`[1, ∞)` and any `1 ≤ lambda_`,
`concaveHullIciOne g lambda_ = ⨅ R : ℝ, ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, (g ρ + (lambda_ - ρ) * R)`. -/
theorem concaveHullIciOne_eq_biconjugate (g : ℝ → ℝ)
    (hlip : ∃ L ≥ 0, ∀ ρ₁ ≥ 1, ∀ ρ₂ ≥ 1, |g ρ₂ - g ρ₁| ≤ L * |ρ₂ - ρ₁|)
    {lambda_ : ℝ} (hl : 1 ≤ lambda_) : concaveHullIciOne g lambda_ =
      ⨅ R : ℝ, ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + (lambda_ - ρ.1) * R : ℝ) : EReal) := by
  let h : ℝ → ℝ := fun s ↦ (concaveHullIciOne g s).toReal
  let f : ℝ → EReal := fun s ↦ -concaveHullIciOne g s
  have hf_ge : ∀ s : ℝ, 1 ≤ s → f s = ((-h s : ℝ) : EReal) := fun s hs ↦ by
    dsimp only [f, h]; conv_lhs => rw [← coe_toReal_concaveHullIciOne g hlip hs]
    exact (EReal.coe_neg _).symm
  have hf_lt : ∀ s : ℝ, s < 1 → f s = ⊤ := fun s hs ↦ by
    dsimp [f]; rw [concaveHullIciOne_of_lt_one g hs, EReal.neg_bot]
  have hbot : ∀ s : ℝ, f s ≠ ⊥ := fun s ↦ by
    rcases lt_or_ge s 1 with hs | hs
    · rw [hf_lt s hs]; simp
    · rw [hf_ge s hs]; exact EReal.coe_ne_bot _
  have hsub_iff : ∀ s r : ℝ, f s ≤ (r : EReal) ↔ 1 ≤ s ∧ -h s ≤ r := fun s r ↦ by
    rcases lt_or_ge s 1 with hs | hs
    · rw [hf_lt s hs]; exact ⟨fun htop ↦ False.elim ((EReal.coe_lt_top r).not_ge htop),
        fun ⟨hge, _⟩ ↦ False.elim (hs.not_ge hge)⟩
    · rw [hf_ge s hs, EReal.coe_le_coe_iff]; exact ⟨fun hr ↦ ⟨hs, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    rw [show {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} =
      {p : ℝ × ℝ | p.1 ∈ Set.Ici (1 : ℝ) ∧ (-h) p.1 ≤ p.2} by ext ⟨s, r⟩; exact hsub_iff s r]
    exact (concaveOn_toReal_concaveHullIciOne g hlip).neg.convex_epigraph
  have hlsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
    | bot => convert isClosed_empty; ext s; simp [hbot s]
    | top => convert isClosed_univ; ext s; simp
    | coe r =>
      rw [show f ⁻¹' Set.Iic (r : EReal) = Set.Ici (1 : ℝ) ∩ (fun s ↦ -h s) ⁻¹' Set.Iic r by
        ext s; exact hsub_iff s r]
      exact (continuousOn_toReal_concaveHullIciOne g hlip).neg.preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_Iic
  let B := LinearMap.mul ℝ ℝ; have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, B x y = ℓ x :=
    fun ℓ ↦ ⟨ℓ 1, fun x ↦ by
      rw [LinearMap.mul_apply', ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]⟩
  have hfm := congr_fun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hf_conv hlsc hbot)
    lambda_
  have hconj : ∀ y : ℝ, TauCeti.fenchelConjugate B f y =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + ρ.1 * y : ℝ) : EReal) := fun y ↦ by
    rw [TauCeti.fenchelConjugate_apply, show (⨆ ρ : ℝ, ((B ρ y : EReal) - f ρ)) =
        ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((h ρ.1 + ρ.1 * y : ℝ) : EReal) from
      le_antisymm (iSup_le fun ρ ↦ by
          rcases lt_or_ge ρ 1 with hlt | hge; · rw [hf_lt ρ hlt]; simp [sub_eq_add_neg]
          rw [hf_ge ρ hge, LinearMap.mul_apply', ← EReal.coe_sub]
          exact (le_iSup (fun u : {u : ℝ // 1 ≤ u} ↦
            ((h u.1 + u.1 * y : ℝ) : EReal)) ⟨ρ, hge⟩).trans'
            (EReal.coe_le_coe_iff.2 (by linarith)))
        (iSup_le fun ⟨ρ, hge⟩ ↦ (le_iSup (fun s : ℝ ↦ ((B s y : EReal) - f s)) ρ).trans' (by
          rw [hf_ge ρ hge, LinearMap.mul_apply', ← EReal.coe_sub]
          exact EReal.coe_le_coe_iff.2 (by linarith)))]
    refine le_antisymm ?_ (iSup_mono fun ⟨ρ, hge⟩ ↦ EReal.coe_le_coe_iff.2 ?_)
    · by_cases htop : (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + ρ.1 * y : ℝ) : EReal)) = ⊤
      · rw [htop]; exact le_top
      set M := (⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + ρ.1 * y : ℝ) : EReal)).toReal
      have hM_coe : (M : EReal) = ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + ρ.1 * y : ℝ) : EReal) :=
        EReal.coe_toReal htop (lt_of_lt_of_le (EReal.bot_lt_coe (g 1 + 1 * y))
          (le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ ((g ρ.1 + ρ.1 * y : ℝ) : EReal)) ⟨1, le_rfl⟩)).ne'
      rw [← hM_coe]; refine iSup_le fun ⟨ρ₀, hge₀⟩ ↦ EReal.coe_le_coe_iff.2 ?_
      have hg_le : ∀ ρ ≥ 1, g ρ ≤ M - ρ * y := fun ρ hge ↦ by
        linarith [EReal.coe_le_coe_iff.1 ((le_iSup (fun u : {u : ℝ // 1 ≤ u} ↦
          ((g u.1 + u.1 * y : ℝ) : EReal)) ⟨ρ, hge⟩).trans_eq hM_coe.symm)]
      have hh_le : (h ρ₀ : EReal) ≤ ((M - ρ₀ * y : ℝ) : EReal) := by
        rw [coe_toReal_concaveHullIciOne g hlip hge₀]
        refine concaveHullIciOne_le_coe fun r w ρ hw hsum_w hρ hsum_ρ ↦ ?_
        calc (∑ k : Fin r, w k * g (ρ k)) ≤ ∑ k : Fin r, w k * (M - ρ k * y) :=
              sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hg_le (ρ k) (hρ k)) (hw k)
          _ = M - ρ₀ * y := by
              simp_rw [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, hsum_w, hsum_ρ, one_mul]
      linarith [EReal.coe_le_coe_iff.1 hh_le]
    · linarith [EReal.coe_le_coe_iff.1 ((concaveHullIciOne_ge_self g hge).trans_eq
        (coe_toReal_concaveHullIciOne g hlip hge).symm)]
  have hIci_ne : Nonempty {ρ : ℝ // 1 ≤ ρ} := ⟨⟨1, le_rfl⟩⟩
  have hslice_R : ∀ R : ℝ, -(((B.flip (-R) lambda_ : ℝ) : EReal) -
        TauCeti.fenchelConjugate B f (-R)) =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + (lambda_ - ρ.1) * R : ℝ) : EReal) := fun R ↦ by
    have hG_bot : TauCeti.fenchelConjugate B f (-R) ≠ ⊥ := by
      rw [hconj (-R)]; exact (lt_of_lt_of_le (EReal.bot_lt_coe (g 1 + 1 * (-R)))
        (le_iSup (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ ((g ρ.1 + ρ.1 * (-R) : ℝ) : EReal)) ⟨1, le_rfl⟩)).ne'
    rw [show B.flip (-R) lambda_ = -(lambda_ * R) by change lambda_ * (-R) = -(lambda_ * R); ring,
      ereal_neg_sub_coe hG_bot (lambda_ * R), hconj (-R),
      ereal_iSup_add_coe (fun ρ : {ρ : ℝ // 1 ≤ ρ} ↦ g ρ.1 + ρ.1 * (-R)) (lambda_ * R)]
    exact iSup_congr fun ρ ↦ by congr 1; ring
  rw [show concaveHullIciOne g lambda_ =
      -(TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B f) lambda_) by
    rw [← coe_toReal_concaveHullIciOne g hlip hl, hfm, hf_ge lambda_ hl, EReal.coe_neg, neg_neg],
    TauCeti.fenchelConjugate_apply]; refine le_antisymm (le_iInf fun R ↦ ?_) ?_
  · rw [← hslice_R R, EReal.neg_le_neg_iff]
    exact le_iSup (fun y : ℝ ↦ ((B.flip y lambda_ : EReal) - TauCeti.fenchelConjugate B f y)) (-R)
  · rw [← EReal.neg_le_neg_iff, neg_neg]; refine iSup_le fun y ↦ ?_
    have hle := iInf_le (fun R : ℝ ↦
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((g ρ.1 + (lambda_ - ρ.1) * R : ℝ) : EReal)) (-y)
    rw [← hslice_R (-y)] at hle; exact EReal.neg_le_neg_iff.1 (by simpa only [neg_neg] using hle)

/-- When `g` is already concave on `Set.Ici 1`, its concave hull equals `g` on `[1, ∞)`. -/
theorem concaveHullIciOne_eq_self_of_concaveOn {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Ici (1 : ℝ)) g) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    concaveHullIciOne g lambda_ = (g lambda_ : EReal) := by
  refine le_antisymm (concaveHullIciOne_le_coe fun r w ρ hw hsum_w hρ hsum_ρ ↦ ?_)
    (concaveHullIciOne_ge_self g hl)
  simpa [smul_eq_mul, hsum_ρ] using hg.le_map_sum (t := Finset.univ) (w := w) (p := ρ)
    (fun k _ ↦ hw k) hsum_w (fun k _ ↦ Set.mem_Ici.2 (hρ k))

/-- **Theorem `theorem-dual-concave-hull`**: for any tuple `Q : Fin m → PMF X` and `1 ≤ lambda_`,
the dual envelope `exPrimeOverline W Q lambda_` equals the concave hull on `[1, ∞)` of
`exPrimeFamily W Q`. -/
theorem exPrimeOverline_eq_concaveHullIciOne {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    exPrimeOverline W Q lambda_ = concaveHullIciOne (exPrimeFamily W Q) lambda_ :=
  exPrimeOverline_def W Q lambda_ ▸ (concaveHullIciOne_eq_biconjugate (exPrimeFamily W Q)
    ⟨Real.log (Fintype.card X : ℝ), log_card_nonneg X,
      fun ρ₁ h₁ ρ₂ h₂ ↦ exPrimeFamily_lipschitz_Ioi W Q (by linarith) (by linarith)⟩ hl).symm

/-- Global dual envelope identity: for `[Nonempty X]` and `1 ≤ lambda_`,
`concaveHullIciOne (exPrimeGlobal W) lambda_` equals the Fenchel biconjugate of
`exPrimeGlobal W` on `[1, ∞)`. -/
theorem exPrimeOverlineGlobal_eq_concaveHullIciOne {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] (W : DiscreteChannel X Y) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    concaveHullIciOne (exPrimeGlobal W) lambda_ = ⨅ R : ℝ, ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
      ((exPrimeGlobal W ρ.1 + (lambda_ - ρ.1) * R : ℝ) : EReal) :=
  concaveHullIciOne_eq_biconjugate (exPrimeGlobal W)
    ⟨Real.log (Fintype.card X : ℝ), log_card_nonneg X,
      fun ρ₁ h₁ ρ₂ h₂ ↦ exPrimeGlobal_lipschitz_Ioi W (by linarith) (by linarith)⟩ hl

private lemma coe_le_of_forall_pos_sub_le {A : ℝ} {Y : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((A - ε : ℝ) : EReal) ≤ Y) : (A : EReal) ≤ Y := by
  induction Y with
  | bot => exact False.elim ((EReal.bot_lt_coe (A - 1)).not_ge (h 1 zero_lt_one))
  | top => exact le_top
  | coe y => exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [EReal.coe_le_coe_iff.1 (h ε hε)])

/-- Two-class Carathéodory representation of the global concave hull: for `[Nonempty X]` and
`1 ≤ lambda_`, `concaveHullIciOne (exPrimeGlobal W) lambda_ = ⨆ Q : Fin 2 → PMF X,
exPrimeOverline W Q lambda_`. -/
theorem concaveHullIciOne_exPrimeGlobal_eq_iSup_pair {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] (W : DiscreteChannel X Y) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    concaveHullIciOne (exPrimeGlobal W) lambda_ =
      ⨆ Q : Fin 2 → PMF X, exPrimeOverline W Q lambda_ := by
  refine le_antisymm ?_ (iSup_le fun Q ↦ ?_)
  · rw [concaveHullIciOne_eq_iSup_two_point (exPrimeGlobal W) hl]
    refine iSup_le fun ⟨⟨(ρ₁, ρ₂), θ⟩, h1, h1l, hl2, hθ, hcomb⟩ ↦ ?_
    dsimp only at hθ ⊢; refine coe_le_of_forall_pos_sub_le fun ε hε ↦ ?_
    have hex : ∀ ρ : ℝ, ∃ Q : PMF X, exPrimeGlobal W ρ - ε < exPrime W Q ρ := fun ρ ↦ by
      have hs : (Set.range fun Q : PMF X ↦ exPrime W Q ρ).Nonempty :=
        ⟨_, PMF.uniformFintype X, rfl⟩
      have hb : exPrimeGlobal W ρ - ε < sSup (Set.range fun Q : PMF X ↦ exPrime W Q ρ) := by
        rw [← exPrimeGlobal_def]; linarith
      obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := exists_lt_of_lt_csSup hs hb; exact ⟨Q, hQ⟩
    obtain ⟨Q₁, hQ₁⟩ := hex ρ₁; obtain ⟨Q₂, hQ₂⟩ := hex ρ₂
    let Qpair : Fin 2 → PMF X := fun c ↦ if c = 0 then Q₁ else Q₂
    have hval_gt : (1 - θ) * exPrimeGlobal W ρ₁ + θ * exPrimeGlobal W ρ₂ - ε ≤
        (1 - θ) * exPrimeFamily W Qpair ρ₁ + θ * exPrimeFamily W Qpair ρ₂ := by
      have hm1 := mul_le_mul_of_nonneg_left
        (hQ₁.le.trans (exPrime_le_exPrimeFamily W Qpair ρ₁ 0)) (sub_nonneg.2 hθ.2)
      have hm2 := mul_le_mul_of_nonneg_left
        (hQ₂.le.trans (exPrime_le_exPrimeFamily W Qpair ρ₂ 1)) hθ.1
      linarith [show (1 - θ) * (exPrimeGlobal W ρ₁ - ε) + θ * (exPrimeGlobal W ρ₂ - ε) =
        (1 - θ) * exPrimeGlobal W ρ₁ + θ * exPrimeGlobal W ρ₂ - ε by ring]
    have htwo_le : (((1 - θ) * exPrimeFamily W Qpair ρ₁ +
          θ * exPrimeFamily W Qpair ρ₂ : ℝ) : EReal) ≤ exPrimeOverline W Qpair lambda_ := by
      rw [exPrimeOverline_eq_concaveHullIciOne W Qpair hl,
        concaveHullIciOne_eq_iSup_two_point (exPrimeFamily W Qpair) hl]
      exact le_iSup (fun p : {p : (ℝ × ℝ) × ℝ // 1 ≤ p.1.1 ∧ p.1.1 ≤ lambda_ ∧
          lambda_ ≤ p.1.2 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - p.2) * p.1.1 + p.2 * p.1.2 = lambda_} ↦
        (((1 - p.1.2) * exPrimeFamily W Qpair p.1.1.1 +
          p.1.2 * exPrimeFamily W Qpair p.1.1.2 : ℝ) : EReal))
        ⟨((ρ₁, ρ₂), θ), h1, h1l, hl2, hθ, hcomb⟩
    exact (EReal.coe_le_coe_iff.2 hval_gt).trans
      (htwo_le.trans (le_iSup (fun Q : Fin 2 → PMF X ↦ exPrimeOverline W Q lambda_) Qpair))
  · rw [exPrimeOverline_eq_concaveHullIciOne W Q hl]
    exact concaveHullIciOne_mono (fun ρ _ ↦ exPrimeFamily_le_of_forall W (by decide) Q
      fun c ↦ exPrime_le_exPrimeGlobal W (Q c) ρ) lambda_

/-- **Remark `eq-remark-dual` (part 1a)**: when `exPrimeFamily W Q` is concave on `[1, ∞)`,
`exPrimeOverline W Q lambda_ = (exPrimeFamily W Q lambda_ : EReal)` for every `lambda_ ≥ 1`. -/
theorem exPrimeOverline_eq_of_concaveOn {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X)
    (hconc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) (exPrimeFamily W Q)) {lambda_ : ℝ} (hl : 1 ≤ lambda_) :
    exPrimeOverline W Q lambda_ = (exPrimeFamily W Q lambda_ : EReal) :=
  (exPrimeOverline_eq_concaveHullIciOne W Q hl).trans
    (concaveHullIciOne_eq_self_of_concaveOn hconc hl)

/-- **Remark `eq-remark-dual` (part 1b)**: when `exPrimeFamily W Q` is concave on `[1, ∞)`,
`dualPartitionExp P_V W t Q = ⨆ ρ ≥ 1, (exPrimeFamily W Q ρ - t * sourceExpGallager ρ P_V)`. -/
theorem dualPartitionExp_eq_of_concaveOn {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) {m : ℕ} (Q : Fin m → PMF X)
    (hconc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) (exPrimeFamily W Q)) :
    dualPartitionExp P_V W t Q = ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
        ((exPrimeFamily W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) := by
  rw [dualPartitionExp_def]
  exact iSup_congr fun ρ ↦ by rw [exPrimeOverline_eq_of_concaveOn W Q hconc ρ.2, EReal.coe_sub]

/-- **Remark `eq-remark-dual` (part 2a)**: if a single index `cStar : Fin m` maximizes
`exPrime W (Q c) ρ` uniformly for all `ρ ≥ 1`, then `exPrimeFamily W Q` is concave on `[1, ∞)`. -/
theorem concaveOn_exPrimeFamily_of_const_maximizer {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X)
    (hmax : ∃ cStar : Fin m, ∀ ρ ≥ 1, ∀ c : Fin m, exPrime W (Q c) ρ ≤ exPrime W (Q cStar) ρ) :
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (exPrimeFamily W Q) := by
  obtain ⟨cStar, hcStar⟩ := hmax; refine ((concaveOn_exPrime W (Q cStar)).subset
    (fun ρ hρ ↦ Set.mem_Ioi.2 (by linarith [Set.mem_Ici.1 hρ])) (convex_Ici 1)).congr fun ρ hρ ↦
    le_antisymm (exPrime_le_exPrimeFamily W Q ρ cStar)
      (exPrimeFamily_le_of_forall W cStar.pos Q fun c ↦ hcStar ρ (Set.mem_Ici.1 hρ) c)

/-- **Remark `eq-remark-dual` (part 2b)**: if a single index `cStar : Fin m` maximizes
`exPrime W (Q c) ρ` uniformly for all `ρ ≥ 1`, then `dualPartitionExp` simplifies without a
concave hull. -/
theorem dualPartitionExp_eq_of_const_maximizer {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) {m : ℕ} (Q : Fin m → PMF X)
    (hmax : ∃ cStar : Fin m, ∀ ρ ≥ 1, ∀ c : Fin m, exPrime W (Q c) ρ ≤ exPrime W (Q cStar) ρ) :
    dualPartitionExp P_V W t Q = ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
        ((exPrimeFamily W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) :=
  dualPartitionExp_eq_of_concaveOn P_V W t Q (concaveOn_exPrimeFamily_of_const_maximizer W Q hmax)

end ConcaveHullAndDualEnvelope

end Papers.arxiv_2507_03481

end
