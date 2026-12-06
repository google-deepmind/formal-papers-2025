module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatDefs
public import Mathlib.Probability.Moments.Variance

import Mathlib.Data.Nat.Choose.Basic

/-!
# Generalized Hoeffding Decomposition and Delete-`d` Overlap Sums

Generalized Hoeffding projection kernels $h_s^{(i)}$ and $h_s^{(s)}$, variance terms
$\zeta_s^s$, $\zeta_{s,\omega}^c$, $V_{s,\omega}^j$, $V_s^s$, algebraic $H$-decomposition of
complete and delete-$d$ generalized $U$-statistics, and overlap-stratum representations of
delete-$d$ projection differences $\delta_{j,\ell}$.

## Main declarations

- `joinTuple`, `genKernelMean`, `hoeffdingCondProj`, `hoeffdingKernel`, `hoeffdingTopKernel`,
  `hoeffdingTopKernelZero`, `hoeffdingProjStat`, `hoeffdingTopStat`: kernel mean $\theta_s$,
  conditional projections $h_{s|i}$, Hoeffding kernels $h_s^{(i)}$, $h_s^{(s)}$, and $U$-statistics
  $H_s^i$, $H_s^s$.
- `zetaFullVar`, `zetaOverlapCov`, `hoeffdingProjVar`, `hoeffdingTopVar`: covariance and projection
  variance terms $\zeta_s^s$, $\zeta_{s,\omega}^c$, $V_{s,\omega}^j$, and $V_s^s$.
- `completeGenUStat_eq_sum_hoeffding`, `completeGenUStatDel_eq_sum_hoeffding`,
  `hoeffdingProjDelDiff_eq_grouped`, `hoeffdingTopDelDiff_eq_grouped`,
  `completeGenUStatDeleteDiff_eq_sum`: exact algebraic Hoeffding decompositions and delete-$d$
  overlap-stratum representations.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_GenUStat.tex`, `Parts/Supp_VarEst_Notation.tex`,
`Parts/Supp_VarEst_JKD.tex`):

- Definition 2: `genKernelMean`, `hoeffdingCondProj`, `hoeffdingKernel`,
  `hoeffdingTopKernel`, `hoeffdingProjStat`, `hoeffdingTopStat`,
  `completeGenUStat_eq_sum_hoeffding`.
- Eq. (2.8), Eq. (2.9), `Main_GenUStat.tex` (112--116):
  `zetaOverlapCov`, `zetaFullVar`, `hoeffdingProjVar`, `hoeffdingTopVar`.
- Remark 7, `Supp_VarEst_JKD.tex` (130--156): `hoeffdingProjStatDel`,
  `hoeffdingTopStatDel`, `hoeffdingProjDelDiff`, `hoeffdingTopDelDiff`, `groupedProjSum`,
  `groupedTopSum`, `hoeffdingProjDelDiff_eq_grouped`, `hoeffdingTopDelDiff_eq_grouped`,
  `completeGenUStatDeleteDiff_eq_sum`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2509_12356

/-! ### 1. Kernel Mean and Generalized Hoeffding Projections -/

section HoeffdingProjections

/-- Concatenate `x : Fin i → α` and `y : Fin (s - i) → α` into `Fin s → α` for `i ≤ s`. -/
def joinTuple {α : Type*} {s i : ℕ} (hi : i ≤ s) (x : Fin i → α)
    (y : Fin (s - i) → α) : Fin s → α :=
  Fin.append x y ∘ Fin.cast (Nat.add_sub_cancel' hi).symm

lemma joinTuple_def {α : Type*} {s i : ℕ} (hi : i ≤ s) (x : Fin i → α)
    (y : Fin (s - i) → α) :
    joinTuple hi x y = Fin.append x y ∘ Fin.cast (Nat.add_sub_cancel' hi).symm := (rfl)

lemma joinTuple_apply {α : Type*} {s i : ℕ} (hi : i ≤ s) (x : Fin i → α)
    (y : Fin (s - i) → α) (k : Fin s) :
    joinTuple hi x y k = Fin.append x y (Fin.cast (Nat.add_sub_cancel' hi).symm k) := (rfl)

lemma joinTuple_castAdd {α : Type*} {s i : ℕ} (hi : i ≤ s) (x : Fin i → α)
    (y : Fin (s - i) → α) (a : Fin i) : joinTuple hi x y (Fin.castLE hi a) = x a := by
  rw [joinTuple_apply, show Fin.cast (Nat.add_sub_cancel' hi).symm (Fin.castLE hi a) =
    Fin.castAdd (s - i) a from Fin.ext rfl, Fin.append_left]

lemma joinTuple_natAdd {α : Type*} {s i : ℕ} (hi : i ≤ s) (x : Fin i → α)
    (y : Fin (s - i) → α) (b : Fin (s - i)) :
    joinTuple hi x y (Fin.cast (Nat.add_sub_cancel' hi) (Fin.natAdd i b)) = y b := by
  simp [joinTuple_apply]

lemma joinTuple_zero {α : Type*} {s : ℕ} (x : Fin 0 → α) (y : Fin (s - 0) → α) :
    joinTuple (Nat.zero_le s) x y = y ∘ Fin.cast (Nat.sub_zero s).symm := by
  ext k
  rw [joinTuple_apply, show Fin.cast (Nat.add_sub_cancel' (Nat.zero_le s)).symm k =
    Fin.natAdd 0 (Fin.cast (Nat.sub_zero s).symm k) from Fin.ext (by simp), Fin.append_right]
  rfl

lemma joinTuple_self {α : Type*} {s : ℕ} (x : Fin s → α) (y : Fin (s - s) → α) :
    joinTuple (le_refl s) x y = x := by
  ext k; simpa using joinTuple_castAdd (le_refl s) x y k

lemma joinTuple_snoc {α : Type*} {s m : ℕ} (hm1 : m + 1 ≤ s) (y : Fin m → α) (a : α)
    (z : Fin (s - (m + 1)) → α) :
    joinTuple hm1 (Fin.snoc y a) z = joinTuple (Nat.le_of_succ_le hm1) y
      (Fin.cons a z ∘ Fin.cast (show s - m = (s - (m + 1)) + 1 by omega)) := by
  ext k
  by_cases hk : (k : ℕ) < m
  · conv_lhs => rw [show k = Fin.castLE hm1 ⟨k, by omega⟩ from rfl, joinTuple_castAdd]
    conv_rhs => rw [show k = Fin.castLE (Nat.le_of_succ_le hm1) ⟨k, hk⟩ from rfl, joinTuple_castAdd]
    rw [show (⟨k, by omega⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).castSucc from rfl, Fin.snoc_castSucc]
  · by_cases hkm : (k : ℕ) = m
    · conv_lhs => rw [show k = Fin.castLE hm1 (Fin.last m) from Fin.ext hkm,
        joinTuple_castAdd, Fin.snoc_last]
      conv_rhs => rw [show k = Fin.cast (Nat.add_sub_cancel' (Nat.le_of_succ_le hm1))
        (Fin.natAdd m ⟨0, by omega⟩) from Fin.ext (by simp [hkm]), joinTuple_natAdd]; simp
    · conv_lhs => rw [show k = Fin.cast (Nat.add_sub_cancel' hm1)
        (Fin.natAdd (m + 1) ⟨k - (m + 1), by omega⟩) from Fin.ext (by simp; omega),
        joinTuple_natAdd]
      conv_rhs => rw [show k = Fin.cast (Nat.add_sub_cancel' (Nat.le_of_succ_le hm1))
        (Fin.natAdd m ⟨k - m, by omega⟩) from Fin.ext (by simp; omega), joinTuple_natAdd]
      simp only [Function.comp_apply]
      rw [show Fin.cast (show s - m = (s - (m + 1)) + 1 by omega) ⟨k - m, by omega⟩ =
        (⟨k - (m + 1), by omega⟩ : Fin (s - (m + 1))).succ from Fin.ext (by simp; omega),
        Fin.cons_succ]

lemma measurable_joinTuple {α : Type*} [MeasurableSpace α] {s i : ℕ} (hi : i ≤ s) :
    Measurable (fun p : (Fin i → α) × (Fin (s - i) → α) ↦ joinTuple hi p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : (k : ℕ) < i
  · have : (fun p : (Fin i → α) × (Fin (s - i) → α) ↦ joinTuple hi p.1 p.2 k) =
        fun p ↦ p.1 ⟨k, hk⟩ := funext fun p ↦ by
      conv_lhs => rw [show k = Fin.castLE hi ⟨k, hk⟩ from Fin.ext rfl, joinTuple_castAdd]
    rw [this]; exact (measurable_pi_apply _).comp measurable_fst
  · have hk' : k - i < s - i := by omega
    have : (fun p : (Fin i → α) × (Fin (s - i) → α) ↦ joinTuple hi p.1 p.2 k) =
        fun p ↦ p.2 ⟨k - i, hk'⟩ := funext fun p ↦ by
      conv_lhs => rw [show k = Fin.cast (Nat.add_sub_cancel' hi) (Fin.natAdd i ⟨k - i, hk'⟩) from
        Fin.ext (by simp [Nat.add_sub_of_le (not_lt.mp hk)]), joinTuple_natAdd]
    rw [this]; exact (measurable_pi_apply _).comp measurable_snd

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Nominal kernel mean $\theta_s = \mathbb{E}[h_s(D_{[s]}; \omega)]$. -/
noncomputable def genKernelMean (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) : ℝ :=
  ∫ p : (Fin s → α) × β, h p.1 p.2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν)

/-- Unfolding lemma for `genKernelMean`. -/
lemma genKernelMean_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) :
    genKernelMean μ ν s h =
      ∫ p : (Fin s → α) × β, h p.1 p.2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) := (rfl)

/-- Centered conditional expectation projection
$h_{s|i}(d_{[i]}) = \mathbb{E}[h_s(d_{[i]}, D_{[s-i]}; \omega)] - \theta_s$ for $i \le s$ (and
$0$ for $s < i$). -/
noncomputable def hoeffdingCondProj (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (i : ℕ) (x : Fin i → α) : ℝ :=
  if hi : i ≤ s then
    (∫ p : (Fin (s - i) → α) × β, h (joinTuple hi x p.1) p.2
        ∂((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν)) - genKernelMean μ ν s h
  else 0

/-- Unfolding lemma for `hoeffdingCondProj`. -/
lemma hoeffdingCondProj_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (i : ℕ) (x : Fin i → α) :
    hoeffdingCondProj μ ν s h i x =
      if hi : i ≤ s then
        (∫ p : (Fin (s - i) → α) × β, h (joinTuple hi x p.1) p.2
            ∂((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν)) - genKernelMean μ ν s h
      else 0 := (rfl)

lemma hoeffdingCondProj_of_le (μ : Measure α) (ν : Measure β) {s i : ℕ} (hi : i ≤ s)
    (h : (Fin s → α) → β → ℝ) (x : Fin i → α) :
    hoeffdingCondProj μ ν s h i x =
      (∫ p : (Fin (s - i) → α) × β, h (joinTuple hi x p.1) p.2
          ∂((Measure.pi fun _ : Fin (s - i) ↦ μ).prod ν)) - genKernelMean μ ν s h := by
  rw [hoeffdingCondProj_def]; split_ifs; rfl

@[simp]
lemma hoeffdingCondProj_of_gt (μ : Measure α) (ν : Measure β) {s i : ℕ} (hi : s < i)
    (h : (Fin s → α) → β → ℝ) (x : Fin i → α) :
    hoeffdingCondProj μ ν s h i x = 0 := by
  rw [hoeffdingCondProj_def, dite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hi)]

@[simp]
lemma hoeffdingCondProj_zero (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (s : ℕ) (h : (Fin s → α) → β → ℝ) (x : Fin 0 → α) :
    hoeffdingCondProj μ ν s h 0 x = 0 := by
  rw [hoeffdingCondProj_of_le μ ν (Nat.zero_le s)]
  let eα : (Fin (s - 0) → α) ≃ᵐ (Fin s → α) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ α) (finCongr (Nat.sub_zero s))
  have hmp : MeasurePreserving (eα.prodCongr (MeasurableEquiv.refl β))
      ((Measure.pi fun _ : Fin (s - 0) ↦ μ).prod ν)
      ((Measure.pi fun _ : Fin s ↦ μ).prod ν) :=
    (measurePreserving_piCongrLeft (fun _ ↦ μ) (finCongr (Nat.sub_zero s))).prod
      (MeasurePreserving.id ν)
  have heq : (fun p : (Fin (s - 0) → α) × β ↦ h (joinTuple (Nat.zero_le s) x p.1) p.2) =
      fun p ↦ (fun q : (Fin s → α) × β ↦ h q.1 q.2)
        ((eα.prodCongr (MeasurableEquiv.refl β)) p) := by
    ext ⟨y, w⟩
    change h (joinTuple (Nat.zero_le s) x y) w = h (eα y) w
    rw [joinTuple_zero]; rfl
  rw [heq, hmp.integral_comp' (g := fun q : (Fin s → α) × β ↦ h q.1 q.2), genKernelMean_def,
    sub_self]

lemma hoeffdingCondProj_self (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν]
    (s : ℕ) (h : (Fin s → α) → β → ℝ) (x : Fin s → α) :
    hoeffdingCondProj μ ν s h s x = (∫ w, h x w ∂ν) - genKernelMean μ ν s h := by
  rw [hoeffdingCondProj_of_le μ ν (le_refl s)]
  simp_rw [joinTuple_self]
  rw [integral_fun_snd (fun w ↦ h x w), probReal_univ, one_smul]

/-- Canonical Hoeffding projection kernel $h_s^{(i)}$ of order $i$ ($1 \le i \le s - 1$), defined
by strong recursion on $i$ with $h_s^{(0)} = 0$. -/
noncomputable def hoeffdingKernel (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) : (i : ℕ) → (Fin i → α) → ℝ
  | 0, _ => 0
  | i + 1, x =>
      hoeffdingCondProj μ ν s h (i + 1) x -
        ∑ j ∈ (Finset.Ico 1 (i + 1)).attach, ∑ e : Fin j.1 ↪o Fin (i + 1),
          hoeffdingKernel μ ν s h j.1 (x ∘ e)
termination_by i _ => i
decreasing_by exact (Finset.mem_Ico.mp j.2).2

@[simp]
lemma hoeffdingKernel_zero (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (x : Fin 0 → α) :
    hoeffdingKernel μ ν s h 0 x = 0 := by rw [hoeffdingKernel]

lemma hoeffdingKernel_succ (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (i : ℕ) (x : Fin (i + 1) → α) :
    hoeffdingKernel μ ν s h (i + 1) x =
      hoeffdingCondProj μ ν s h (i + 1) x -
        ∑ j ∈ Finset.Ico 1 (i + 1), ∑ e : Fin j ↪o Fin (i + 1),
          hoeffdingKernel μ ν s h j (x ∘ e) := by
  rw [hoeffdingKernel]; congr 1
  exact Finset.sum_attach (Finset.Ico 1 (i + 1))
    (fun j ↦ ∑ e : Fin j ↪o Fin (i + 1), hoeffdingKernel μ ν s h j (x ∘ e))

/-- Unfolding lemma for `hoeffdingKernel` at arbitrary positive order `1 ≤ i`. -/
lemma hoeffdingKernel_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) {i : ℕ} (hi : 1 ≤ i) (x : Fin i → α) :
    hoeffdingKernel μ ν s h i x =
      hoeffdingCondProj μ ν s h i x -
        ∑ j ∈ Finset.Ico 1 i, ∑ e : Fin j ↪o Fin i, hoeffdingKernel μ ν s h j (x ∘ e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact hoeffdingKernel_succ μ ν s h m x

@[simp]
lemma hoeffdingKernel_one (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (x : Fin 1 → α) :
    hoeffdingKernel μ ν s h 1 x = hoeffdingCondProj μ ν s h 1 x := by
  simp [hoeffdingKernel_succ]

/-- Top-order randomized Hoeffding residual kernel
$h_s^{(s)}(D_{[s]}; \omega) = h_s(D_{[s]}; \omega) -
\sum_{j=1}^{s-1} \sum_{\ell \in L_{s,j}} h_s^{(j)}(D_\ell)$. -/
noncomputable def hoeffdingTopKernel (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (x : Fin s → α) (w : β) : ℝ :=
  h x w - ∑ j ∈ Finset.Ico 1 s, ∑ e : Fin j ↪o Fin s, hoeffdingKernel μ ν s h j (x ∘ e)

/-- Unfolding lemma for `hoeffdingTopKernel`. -/
lemma hoeffdingTopKernel_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (x : Fin s → α) (w : β) :
    hoeffdingTopKernel μ ν s h x w =
      h x w - ∑ j ∈ Finset.Ico 1 s, ∑ e : Fin j ↪o Fin s, hoeffdingKernel μ ν s h j (x ∘ e) :=
  (rfl)

/-- Centered top-order residual kernel $h_s^{(s)}(x; w) - \theta_s$. -/
noncomputable def hoeffdingTopKernelZero (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (x : Fin s → α) (w : β) : ℝ :=
  hoeffdingTopKernel μ ν s h x w - genKernelMean μ ν s h

/-- Unfolding lemma for `hoeffdingTopKernelZero`. -/
lemma hoeffdingTopKernelZero_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (x : Fin s → α) (w : β) :
    hoeffdingTopKernelZero μ ν s h x w =
      hoeffdingTopKernel μ ν s h x w - genKernelMean μ ν s h := (rfl)

/-- Order-$j$ Hoeffding projection $U$-statistic
$H_s^j(D_{[n]}) = \binom{n}{j}^{-1} \sum_{\ell \in L_{n,j}} h_s^{(j)}(D_\ell)$. -/
noncomputable def hoeffdingProjStat (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) : ℝ :=
  (n.choose j : ℝ)⁻¹ * ∑ ι : Fin j ↪o Fin n, hoeffdingKernel μ ν s h j (Z ∘ ι)

/-- Unfolding lemma for `hoeffdingProjStat`. -/
lemma hoeffdingProjStat_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) :
    hoeffdingProjStat μ ν s h j n Z =
      (n.choose j : ℝ)⁻¹ * ∑ ι : Fin j ↪o Fin n, hoeffdingKernel μ ν s h j (Z ∘ ι) := (rfl)

/-- Top-order randomized Hoeffding statistic
$H_s^s(D_{[n]}; \omega) = \binom{n}{s}^{-1} \sum_{\ell \in L_{n,s}} h_s^{(s)}(D_\ell; W_\ell)$. -/
noncomputable def hoeffdingTopStat (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) : ℝ :=
  (n.choose s : ℝ)⁻¹ * ∑ e : Fin s ↪o Fin n, hoeffdingTopKernel μ ν s h (Z ∘ e) (W e)

/-- Unfolding lemma for `hoeffdingTopStat`. -/
lemma hoeffdingTopStat_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) :
    hoeffdingTopStat μ ν s h n Z W =
      (n.choose s : ℝ)⁻¹ * ∑ e : Fin s ↪o Fin n, hoeffdingTopKernel μ ν s h (Z ∘ e) (W e) :=
  (rfl)

end

end HoeffdingProjections

/-! ### 2. Covariance and Variance Terms -/

section VarianceTerms

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Full-kernel variance $\zeta_s^s = \mathrm{Var}(h_s(D_{[s]}; \omega))$. -/
noncomputable def zetaFullVar (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) : ℝ :=
  Var[fun p : (Fin s → α) × β ↦ h p.1 p.2; (Measure.pi fun _ : Fin s ↦ μ).prod ν]

/-- Unfolding lemma for `zetaFullVar`. -/
lemma zetaFullVar_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) :
    zetaFullVar μ ν s h =
      Var[fun p : (Fin s → α) × β ↦ h p.1 p.2; (Measure.pi fun _ : Fin s ↦ μ).prod ν] := (rfl)

/-- Overlap covariance
$\zeta_{s,\omega}^c = \mathrm{Cov}(h(D_{[c]}, D_{[s-c]}; \omega),
h(D_{[c]}, D'_{[s-c]}; \omega'))$ for $c \le s$ (and $0$ for $s < c$). -/
noncomputable def zetaOverlapCov (μ : Measure α) (ν : Measure β) (s c : ℕ)
    (h : (Fin s → α) → β → ℝ) : ℝ :=
  if hc : c ≤ s then
    cov[fun q : (Fin c → α) × (((Fin (s - c) → α) × β) × ((Fin (s - c) → α) × β)) ↦
        h (joinTuple hc q.1 q.2.1.1) q.2.1.2,
      fun q ↦ h (joinTuple hc q.1 q.2.2.1) q.2.2.2;
      (Measure.pi fun _ : Fin c ↦ μ).prod
        (((Measure.pi fun _ : Fin (s - c) ↦ μ).prod ν).prod
          ((Measure.pi fun _ : Fin (s - c) ↦ μ).prod ν))]
  else 0

/-- Unfolding lemma for `zetaOverlapCov`. -/
lemma zetaOverlapCov_def (μ : Measure α) (ν : Measure β) (s c : ℕ)
    (h : (Fin s → α) → β → ℝ) :
    zetaOverlapCov μ ν s c h =
      if hc : c ≤ s then
        cov[fun q : (Fin c → α) × (((Fin (s - c) → α) × β) × ((Fin (s - c) → α) × β)) ↦
            h (joinTuple hc q.1 q.2.1.1) q.2.1.2,
          fun q ↦ h (joinTuple hc q.1 q.2.2.1) q.2.2.2;
          (Measure.pi fun _ : Fin c ↦ μ).prod
            (((Measure.pi fun _ : Fin (s - c) ↦ μ).prod ν).prod
              ((Measure.pi fun _ : Fin (s - c) ↦ μ).prod ν))]
      else 0 := (rfl)

lemma zetaOverlapCov_of_le (μ : Measure α) (ν : Measure β) {s c : ℕ} (hc : c ≤ s)
    (h : (Fin s → α) → β → ℝ) :
    zetaOverlapCov μ ν s c h =
      cov[fun q : (Fin c → α) × (((Fin (s - c) → α) × β) × ((Fin (s - c) → α) × β)) ↦
          h (joinTuple hc q.1 q.2.1.1) q.2.1.2,
        fun q ↦ h (joinTuple hc q.1 q.2.2.1) q.2.2.2;
        (Measure.pi fun _ : Fin c ↦ μ).prod
          (((Measure.pi fun _ : Fin (s - c) ↦ μ).prod ν).prod
            ((Measure.pi fun _ : Fin (s - c) ↦ μ).prod ν))] := by
  rw [zetaOverlapCov_def]; split_ifs; rfl

/-- Hoeffding projection variance $V_{s,\omega}^j = \mathrm{Var}(h_s^{(j)}(D_{[j]}))$. -/
noncomputable def hoeffdingProjVar (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (j : ℕ) : ℝ :=
  Var[hoeffdingKernel μ ν s h j; Measure.pi fun _ : Fin j ↦ μ]

/-- Unfolding lemma for `hoeffdingProjVar`. -/
lemma hoeffdingProjVar_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) (j : ℕ) :
    hoeffdingProjVar μ ν s h j =
      Var[hoeffdingKernel μ ν s h j; Measure.pi fun _ : Fin j ↦ μ] := (rfl)

/-- Top-order Hoeffding residual variance $V_s^s = \mathrm{Var}(h_s^{(s)}(D_{[s]}; \omega))$. -/
noncomputable def hoeffdingTopVar (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) : ℝ :=
  Var[fun p : (Fin s → α) × β ↦ hoeffdingTopKernel μ ν s h p.1 p.2;
    (Measure.pi fun _ : Fin s ↦ μ).prod ν]

/-- Unfolding lemma for `hoeffdingTopVar`. -/
lemma hoeffdingTopVar_def (μ : Measure α) (ν : Measure β) (s : ℕ)
    (h : (Fin s → α) → β → ℝ) :
    hoeffdingTopVar μ ν s h =
      Var[fun p : (Fin s → α) × β ↦ hoeffdingTopKernel μ ν s h p.1 p.2;
        (Measure.pi fun _ : Fin s ↦ μ).prod ν] := (rfl)

end VarianceTerms

/-! ### 3. Algebraic Hoeffding Decomposition and Delete-`d` Overlap Sums -/

section AlgebraicDecomposition

lemma image_orderEmbOfFin_eq {m n : ℕ} {S : Finset (Fin n)} (hS : S.card = m) :
    Finset.univ.image (S.orderEmbOfFin hS) = S := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Finset.range_orderEmbOfFin]

private lemma card_image_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n) :
    (Finset.univ.image e).card = m := by
  rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]

lemma orderEmb_eq_of_image_eq {j n : ℕ} {e₁ e₂ : Fin j ↪o Fin n}
    (h : Finset.univ.image e₁ = Finset.univ.image e₂) : e₁ = e₂ :=
  (Finset.orderEmbOfFin_unique' (card_image_orderEmb e₁) fun k ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ k)).trans
    ((Finset.orderEmbOfFin_unique' (card_image_orderEmb e₁) fun k ↦
      h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)).symm)

lemma not_image_subset_of_ne {j n : ℕ} {e₁ e₂ : Fin j ↪o Fin n} (hne : e₁ ≠ e₂) :
    ¬ Finset.univ.image e₂ ⊆ Finset.univ.image e₁ := fun hsub ↦
  hne (orderEmb_eq_of_image_eq (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_image_orderEmb, card_image_orderEmb]))).symm

lemma not_image_subset_of_lt {j k n : ℕ} (hjk : j < k) (ι₁ : Fin j ↪o Fin n)
    (ι₂ : Fin k ↪o Fin n) : ¬ Finset.univ.image ι₂ ⊆ Finset.univ.image ι₁ := fun hsub ↦ by
  have hcard := Finset.card_le_card hsub
  rw [card_image_orderEmb, card_image_orderEmb] at hcard; omega

private noncomputable def tuplesIn {n : ℕ} (R : Finset (Fin n)) (k : ℕ) :
    Finset (Fin k ↪o Fin n) :=
  Finset.univ.filter fun e ↦ Finset.univ.image e ⊆ R

private lemma mem_tuplesIn_iff {n k : ℕ} {R : Finset (Fin n)} {e : Fin k ↪o Fin n} :
    e ∈ tuplesIn R k ↔ Finset.univ.image e ⊆ R := by simp [tuplesIn]

private lemma sum_tuplesIn_comp_orderEmb {n j s : ℕ} (R : Finset (Fin n)) (hjs : j ≤ s)
    (f : (Fin j ↪o Fin n) → ℝ) :
    ∑ e ∈ tuplesIn R s, ∑ ι₀ : Fin j ↪o Fin s, f (ι₀.trans e) =
      ((R.card - j).choose (s - j) : ℝ) * ∑ ι ∈ tuplesIn R j, f ι := by
  classical
  have hmap : ∀ p ∈ tuplesIn R s ×ˢ (Finset.univ : Finset (Fin j ↪o Fin s)),
      p.2.trans p.1 ∈ tuplesIn R j := fun ⟨e, ι₀⟩ hp ↦ by
    rw [Finset.mem_product, mem_tuplesIn_iff] at hp
    exact mem_tuplesIn_iff.mpr (Finset.image_subset_iff.mpr fun a _ ↦
      hp.1 (Finset.mem_image_of_mem _ (Finset.mem_univ (ι₀ a))))
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι hι ↦ ?_
  rw [mem_tuplesIn_iff] at hι
  let fib := (tuplesIn R s ×ˢ (Finset.univ : Finset (Fin j ↪o Fin s))).filter
    fun p ↦ p.2.trans p.1 = ι
  rw [show ∑ p ∈ fib, f (p.2.trans p.1) = (fib.card : ℝ) * f ι by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]]
  congr 1; norm_cast
  let J := Finset.univ.image ι
  have hJ_card : J.card = j := card_image_orderEmb ι
  rw [show (R.card - j).choose (s - j) = ((R \ J).powersetCard (s - j)).card by
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hι, hJ_card]]
  have hJsub : ∀ p : (Fin s ↪o Fin n) × (Fin j ↪o Fin s),
      p.2.trans p.1 = ι → J ⊆ Finset.univ.image p.1 := fun p hp x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨p.2 a, Finset.mem_univ _, DFunLike.congr_fun hp a⟩
  refine Finset.card_nbij (fun p ↦ Finset.univ.image p.1 \ J) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hp_mem, hp_eq⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_product, mem_tuplesIn_iff] at hp_mem
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hp_mem.1 Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hJsub p hp_eq), card_image_orderEmb, hJ_card]
  · obtain ⟨_, hp1_eq⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hp2_eq⟩ := Finset.mem_filter.mp hp₂
    have he12 : p₁.1 = p₂.1 := orderEmb_eq_of_image_eq <| by
      rw [← Finset.sdiff_union_of_subset (hJsub p₁ hp1_eq),
        ← Finset.sdiff_union_of_subset (hJsub p₂ hp2_eq)]
      dsimp only at hEq; rw [hEq]
    ext1
    · exact he12
    · exact DFunLike.ext _ _ fun a ↦ p₁.1.injective <| by
        change (p₁.2.trans p₁.1) a = (p₂.2.trans p₁.1) a
        rw [hp1_eq, he12]; exact (DFunLike.congr_fun hp2_eq a).symm
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    have hdisj : Disjoint J T :=
      Finset.disjoint_left.mpr fun x hxJ hxT ↦ (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxJ
    have hS_card : (J ∪ T).card = s := by
      rw [Finset.card_union_of_disjoint hdisj, hJ_card, hT.2, Nat.add_sub_cancel' hjs]
    let S := J ∪ T; let e := S.orderEmbOfFin hS_card; let iso := S.orderIsoOfFin hS_card
    let ι₀ : Fin j ↪o Fin s :=
      { toFun := fun a ↦ iso.symm ⟨ι a, Finset.mem_union_left T
          (Finset.mem_image_of_mem ι (Finset.mem_univ a))⟩
        inj' := fun a₁ a₂ hEq ↦ ι.injective (by simpa using congrArg (fun x ↦ (iso x : Fin n)) hEq)
        map_rel_iff' := fun {a₁ a₂} ↦ by
          change iso.symm _ ≤ iso.symm _ ↔ a₁ ≤ a₂; rw [iso.symm.le_iff_le]; exact ι.map_rel_iff }
    have htrans : ι₀.trans e = ι := by
      ext1 a; rw [RelEmbedding.trans_apply]
      change e (iso.symm ⟨ι a, _⟩) = ι a
      rw [← Finset.coe_orderIsoOfFin_apply S hS_card, OrderIso.apply_symm_apply]
    refine ⟨(e, ι₀), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_tuplesIn_iff.mpr ((image_orderEmbOfFin_eq hS_card).symm ▸ Finset.union_subset hι
        (hT.1.trans Finset.sdiff_subset)), Finset.mem_univ _⟩, htrans⟩), ?_⟩
    dsimp only; rw [image_orderEmbOfFin_eq hS_card, Finset.union_sdiff_distrib, Finset.sdiff_self,
      Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint]
    exact hdisj.symm

private lemma choose_inv_mul_sub_choose {m s j : ℕ} (hjs : j ≤ s) (hsm : s ≤ m) :
    (m.choose s : ℝ)⁻¹ * ((m - j).choose (s - j) : ℝ) =
      (s.choose j : ℝ) * (m.choose j : ℝ)⁻¹ := by
  have hm_s : (m.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsm).ne'
  have hm_j : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hjs.trans hsm)).ne'
  have hmul : (m.choose s : ℝ) * (s.choose j : ℝ) =
      (m.choose j : ℝ) * ((m - j).choose (s - j) : ℝ) := by exact_mod_cast Nat.choose_mul hjs
  field_simp [hm_s, hm_j]; linarith

private lemma sum_univ_eq_sum_overlapStrata {j d n : ℕ} (ℓ : Fin d ↪o Fin n)
    (f : (Fin j ↪o Fin n) → ℝ) :
    ∑ ι : Fin j ↪o Fin n, f ι =
      (∑ a ∈ Finset.Icc 1 (min j d), ∑ ι ∈ overlapStratum j d n a ℓ, f ι) +
        ∑ ι ∈ avoidingTuples j d n ℓ, f ι := by
  classical
  have hpart : (Finset.univ : Finset (Fin j ↪o Fin n)) =
      (Finset.Icc 1 (min j d)).biUnion (fun a ↦ overlapStratum j d n a ℓ) ∪
        avoidingTuples j d n ℓ := by
    ext ι
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
      mem_overlapStratum_iff, avoidingTuples_def, true_iff]
    by_cases h0 : overlapCard ι ℓ = 0
    · exact Or.inr h0
    · exact Or.inl ⟨overlapCard ι ℓ, ⟨Nat.pos_of_ne_zero h0,
        le_min (overlapCard_le_left ι ℓ) (overlapCard_le_right ι ℓ)⟩, rfl⟩
  have hdisj : Disjoint ((Finset.Icc 1 (min j d)).biUnion (fun a ↦ overlapStratum j d n a ℓ))
      (avoidingTuples j d n ℓ) :=
    Finset.disjoint_left.mpr fun ι ha_mem h0_mem ↦ by
      rcases Finset.mem_biUnion.mp ha_mem with ⟨a, ha, hι⟩
      rw [avoidingTuples_def, mem_overlapStratum_iff] at h0_mem
      have ha1 := (Finset.mem_Icc.mp ha).1; have h1 := mem_overlapStratum_iff.mp hι; omega
  have hpair : (Finset.Icc 1 (min j d) : Set ℕ).PairwiseDisjoint
      (fun a ↦ overlapStratum j d n a ℓ) := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun ι ha hb ↦
      hab ((mem_overlapStratum_iff.mp ha).symm.trans (mem_overlapStratum_iff.mp hb))
  rw [hpart, Finset.sum_union hdisj, Finset.sum_biUnion hpair]

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma sum_kernel_eq_hoeffding_decomp {μ : Measure α} {ν : Measure β} {s n : ℕ}
    (R : Finset (Fin n)) (hsR : s ≤ R.card) (h : (Fin s → α) → β → ℝ) (Z : Fin n → α)
    (W : (Fin s ↪o Fin n) → β) :
    (R.card.choose s : ℝ)⁻¹ * ∑ e ∈ tuplesIn R s, h (Z ∘ e) (W e) =
      (∑ j ∈ Finset.Ico 1 s, (s.choose j : ℝ) * (R.card.choose j : ℝ)⁻¹ *
        ∑ ι ∈ tuplesIn R j, hoeffdingKernel μ ν s h j (Z ∘ ι)) +
        (R.card.choose s : ℝ)⁻¹ * ∑ e ∈ tuplesIn R s, hoeffdingTopKernel μ ν s h (Z ∘ e) (W e) := by
  have hpoint (e : Fin s ↪o Fin n) :
      h (Z ∘ e) (W e) =
        (∑ j ∈ Finset.Ico 1 s, ∑ ι₀ : Fin j ↪o Fin s,
          hoeffdingKernel μ ν s h j (Z ∘ (ι₀.trans e))) +
          hoeffdingTopKernel μ ν s h (Z ∘ e) (W e) := by
    rw [hoeffdingTopKernel_def]; simp only [RelEmbedding.coe_trans, Function.comp_assoc]; ring
  simp_rw [hpoint, Finset.sum_add_distrib, mul_add]
  congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjs : j ≤ s := (Finset.mem_Ico.mp hj).2.le
  rw [sum_tuplesIn_comp_orderEmb R hjs (fun ι ↦ hoeffdingKernel μ ν s h j (Z ∘ ι)),
    ← mul_assoc, choose_inv_mul_sub_choose hjs hsR]

/-- Exact algebraic generalized Hoeffding decomposition (`def:gen_HDecomp`) for any `s ≤ n`. -/
theorem completeGenUStat_eq_sum_hoeffding (μ : Measure α) (ν : Measure β) {s n : ℕ} (hsn : s ≤ n)
    (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) :
    completeGenUStat s n h Z W =
      (∑ j ∈ Finset.Ico 1 s, (s.choose j : ℝ) * hoeffdingProjStat μ ν s h j n Z) +
        hoeffdingTopStat μ ν s h n Z W := by
  have hR_card : (Finset.univ : Finset (Fin n)).card = n := by
    rw [Finset.card_univ, Fintype.card_fin]
  have htu : ∀ k, tuplesIn (Finset.univ : Finset (Fin n)) k = Finset.univ := fun k ↦ by
    ext e; simp [mem_tuplesIn_iff]
  have hid := sum_kernel_eq_hoeffding_decomp (μ := μ) (ν := ν) (Finset.univ : Finset (Fin n))
    (by omega) h Z W
  rw [hR_card] at hid; simp_rw [htu] at hid
  simp_rw [hoeffdingProjStat_def, hoeffdingTopStat_def, completeGenUStat_def]
  simpa only [mul_assoc] using hid

/-- Delete-$\ell$ order-$j$ Hoeffding projection statistic $H_{s,\ell}^j(D_{[n]})$. -/
noncomputable def hoeffdingProjStatDel (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) : ℝ :=
  ((n - d).choose j : ℝ)⁻¹ * ∑ ι ∈ avoidingTuples j d n ℓ, hoeffdingKernel μ ν s h j (Z ∘ ι)

/-- Unfolding lemma for `hoeffdingProjStatDel`. -/
lemma hoeffdingProjStatDel_def (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    hoeffdingProjStatDel μ ν s d h j n Z ℓ =
      ((n - d).choose j : ℝ)⁻¹ *
        ∑ ι ∈ avoidingTuples j d n ℓ, hoeffdingKernel μ ν s h j (Z ∘ ι) := (rfl)

/-- Delete-$\ell$ top-order Hoeffding residual statistic $H_{s,\ell}^s(D_{[n]}; \omega)$. -/
noncomputable def hoeffdingTopStatDel (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) : ℝ :=
  ((n - d).choose s : ℝ)⁻¹ *
    ∑ e ∈ avoidingTuples s d n ℓ, hoeffdingTopKernel μ ν s h (Z ∘ e) (W e)

/-- Unfolding lemma for `hoeffdingTopStatDel`. -/
lemma hoeffdingTopStatDel_def (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) :
    hoeffdingTopStatDel μ ν s d h n Z W ℓ =
      ((n - d).choose s : ℝ)⁻¹ *
        ∑ e ∈ avoidingTuples s d n ℓ, hoeffdingTopKernel μ ν s h (Z ∘ e) (W e) := (rfl)

/-- Exact algebraic Hoeffding decomposition for `completeGenUStatDel` (`s + d ≤ n`). -/
theorem completeGenUStatDel_eq_sum_hoeffding (μ : Measure α) (ν : Measure β) {s d n : ℕ}
    (hsd : s + d ≤ n) (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) :
    completeGenUStatDel s d n h Z W ℓ =
      (∑ j ∈ Finset.Ico 1 s, (s.choose j : ℝ) * hoeffdingProjStatDel μ ν s d h j n Z ℓ) +
        hoeffdingTopStatDel μ ν s d h n Z W ℓ := by
  let R : Finset (Fin n) := Finset.univ \ Finset.univ.image ℓ
  have hR_card : R.card = n - d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      card_image_orderEmb]
  have htu : ∀ k, tuplesIn R k = avoidingTuples k d n ℓ := fun k ↦ by
    ext e
    simp only [R, mem_tuplesIn_iff, mem_avoidingTuples_iff, Finset.subset_sdiff, Finset.subset_univ,
      true_and]
  have hid := sum_kernel_eq_hoeffding_decomp (μ := μ) (ν := ν) R (by omega) h Z W
  rw [hR_card] at hid; simp_rw [htu] at hid
  simp_rw [hoeffdingProjStatDel_def, hoeffdingTopStatDel_def, completeGenUStatDel_def]
  simpa only [mul_assoc] using hid

/-- Delete-$d$ difference $\delta_{j,\ell} = \Delta_\ell[H_s^j]$ of the order-$j$ Hoeffding
projection (`rem:delete_d_overlap`). -/
noncomputable def hoeffdingProjDelDiff (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) : ℝ :=
  hoeffdingProjStat μ ν s h j n Z - hoeffdingProjStatDel μ ν s d h j n Z ℓ

/-- Unfolding lemma for `hoeffdingProjDelDiff`. -/
lemma hoeffdingProjDelDiff_def (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    hoeffdingProjDelDiff μ ν s d h j n Z ℓ =
      hoeffdingProjStat μ ν s h j n Z - hoeffdingProjStatDel μ ν s d h j n Z ℓ := (rfl)

/-- Delete-$d$ difference $\delta_{s,\ell} = \Delta_\ell[H_s^s]$ of the top-order Hoeffding
residual (`rem:delete_d_overlap`). -/
noncomputable def hoeffdingTopDelDiff (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) : ℝ :=
  hoeffdingTopStat μ ν s h n Z W - hoeffdingTopStatDel μ ν s d h n Z W ℓ

/-- Unfolding lemma for `hoeffdingTopDelDiff`. -/
lemma hoeffdingTopDelDiff_def (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) :
    hoeffdingTopDelDiff μ ν s d h n Z W ℓ =
      hoeffdingTopStat μ ν s h n Z W - hoeffdingTopStatDel μ ν s d h n Z W ℓ := (rfl)

/-- Grouped projection sum $G_{j,a}^{(\ell)} = \sum_{\iota \in \mathcal{O}_{j,a}(\ell)}
h_s^{(j)}(D_\iota)$. -/
noncomputable def groupedProjSum (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j a n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) : ℝ :=
  ∑ ι ∈ overlapStratum j d n a ℓ, hoeffdingKernel μ ν s h j (Z ∘ ι)

/-- Unfolding lemma for `groupedProjSum`. -/
lemma groupedProjSum_def (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j a n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    groupedProjSum μ ν s d h j a n Z ℓ =
      ∑ ι ∈ overlapStratum j d n a ℓ, hoeffdingKernel μ ν s h j (Z ∘ ι) := (rfl)

/-- Grouped top-order residual sum $G_{s,a}^{(\ell)} = \sum_{\iota \in \mathcal{O}_{s,a}(\ell)}
h_s^{(s)}(D_\iota; W_\iota)$. -/
noncomputable def groupedTopSum (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (a n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) : ℝ :=
  ∑ ι ∈ overlapStratum s d n a ℓ, hoeffdingTopKernel μ ν s h (Z ∘ ι) (W ι)

/-- Unfolding lemma for `groupedTopSum`. -/
lemma groupedTopSum_def (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (a n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) :
    groupedTopSum μ ν s d h a n Z W ℓ =
      ∑ ι ∈ overlapStratum s d n a ℓ, hoeffdingTopKernel μ ν s h (Z ∘ ι) (W ι) := (rfl)

/-- Overlap-stratum expansion of $\delta_{j,\ell}$ (`rem:delete_d_overlap`). -/
theorem hoeffdingProjDelDiff_eq_grouped (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    hoeffdingProjDelDiff μ ν s d h j n Z ℓ =
      deleteDiffHitCoeff j n *
          ∑ a ∈ Finset.Icc 1 (min j d), groupedProjSum μ ν s d h j a n Z ℓ +
        deleteDiffAvoidCoeff j n d * groupedProjSum μ ν s d h j 0 n Z ℓ := by
  rw [hoeffdingProjDelDiff_def, hoeffdingProjStat_def, hoeffdingProjStatDel_def,
    deleteDiffHitCoeff_def, deleteDiffAvoidCoeff_def, sum_univ_eq_sum_overlapStrata ℓ]
  simp_rw [groupedProjSum_def, avoidingTuples_def]; ring

/-- Overlap-stratum expansion of $\delta_{s,\ell}$ (`rem:delete_d_overlap`). -/
theorem hoeffdingTopDelDiff_eq_grouped (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) :
    hoeffdingTopDelDiff μ ν s d h n Z W ℓ =
      deleteDiffHitCoeff s n *
          ∑ a ∈ Finset.Icc 1 (min s d), groupedTopSum μ ν s d h a n Z W ℓ +
        deleteDiffAvoidCoeff s n d * groupedTopSum μ ν s d h 0 n Z W ℓ := by
  rw [hoeffdingTopDelDiff_def, hoeffdingTopStat_def, hoeffdingTopStatDel_def,
    deleteDiffHitCoeff_def, deleteDiffAvoidCoeff_def, sum_univ_eq_sum_overlapStrata ℓ]
  simp_rw [groupedTopSum_def, avoidingTuples_def]; ring

/-- Hoeffding-order expansion of the complete delete-$d$ difference $\Delta_\ell[U_{n,s,\omega}]$.
-/
theorem completeGenUStatDeleteDiff_eq_sum (μ : Measure α) (ν : Measure β) {s d n : ℕ}
    (hsd : s + d ≤ n) (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) :
    genUStatDeleteDiff s d n h Z W (fun _ ↦ true) ℓ =
      (∑ j ∈ Finset.Ico 1 s, (s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n Z ℓ) +
        hoeffdingTopDelDiff μ ν s d h n Z W ℓ := by
  rw [genUStatDeleteDiff_def, genUStat_true (by omega), genUStatDel_true hsd,
    completeGenUStat_eq_sum_hoeffding μ ν (by omega),
    completeGenUStatDel_eq_sum_hoeffding μ ν hsd]
  simp_rw [hoeffdingProjDelDiff_def, hoeffdingTopDelDiff_def, mul_sub, Finset.sum_sub_distrib]
  ring

end

end AlgebraicDecomposition

end Papers.arxiv_2509_12356
