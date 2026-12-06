module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.HessianPosDef

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Parameter Homotopy Starting System and Homotopy Definitions (Base)

Formalization of the starting linear system Eq. (4.2), the
parameter homotopy Eq. (4.3), and the homotopy Viro family Eq. (4.4) from Feliu, Ferrer, and
Telek (`arXiv:2512.07373v3`,
`main.tex`), proved completely under standard Lean axioms.

## Main declarations

- `exists_pos_convex_weights_of_mem_intrinsicInterior_supportHull`: strictly positive convex
  weights realizing any point of $\mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$.
- `startingCoeff`, `startingCoeff_solves_eq_starting_system`: solution $\hat{c}$ of the linear
  starting system Eq. (4.2) with $\mathbbm{1} \in \mathrm{Sing}_{>0}(f_{\hat{c}})$.
- `homotopyCoeff`, `paramHomotopySignomial`, `paramHomotopy`, `laurentStartingCoeff`,
  `laurentParamHomotopySignomial`, `laurentParamHomotopy`: Eqs. (4.3)–(4.4) for real lifting
  heights $h \colon \mathcal{A} \to \mathbb{R}$.

## Source correspondence

Source: E. Feliu, J. Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Eq. (4.2) (`main.tex:2102-2124`): `startingCoeff`,
  `startingCoeff_solves_eq_starting_system`.
- Eq. (4.3) (`main.tex:2125-2127`): `homotopyCoeff`, `paramHomotopy`,
  `laurentParamHomotopy`.
- Eq. (4.4) (`main.tex:2129-2131`): `paramHomotopySignomial`,
  `laurentParamHomotopySignomial`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Positive convex weights in the relative interior and Eq. (4.2) starting system -/

section StartingSystem

/-- Any point $b \in \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ of a nonempty finite set
$\mathcal{A}_+ \subseteq \mathbb{R}^n$ is a strictly positive convex combination of the points
of $\mathcal{A}_+$, proved under standard Lean axioms. -/
theorem exists_pos_convex_weights_of_mem_intrinsicInterior_supportHull {n : ℕ}
    {A : Finset (Fin n → ℝ)} (hAne : A.Nonempty) {b : Fin n → ℝ}
    (hb : b ∈ intrinsicInterior ℝ (supportHull A)) :
    ∃ lam : ↥A → ℝ, (∀ a : ↥A, 0 < lam a) ∧ (∑ a : ↥A, lam a = 1) ∧
      (∑ a : ↥A, lam a • a.1 = b) := by
  classical
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hcard_ne : (A.card : ℝ) ≠ 0 := hcard_pos.ne'
  let m : Fin n → ℝ := ∑ a ∈ A, ((1 : ℝ) / (A.card : ℝ)) • a
  have hm_hull : m ∈ supportHull A := by
    rw [supportHull_def, Finset.mem_convexHull']
    refine ⟨fun _ ↦ 1 / (A.card : ℝ), fun _ _ ↦ by positivity, ?_, rfl⟩
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hm_span : m ∈ affineSpan ℝ (supportHull A) := subset_affineSpan ℝ _ hm_hull
  have hb_hull : b ∈ supportHull A := intrinsicInterior_subset hb
  have hb_span : b ∈ affineSpan ℝ (supportHull A) := subset_affineSpan ℝ _ hb_hull
  have hb_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hb).2
  have htend : Tendsto (fun s : ℝ ↦ b + s • (b - m)) (𝓝 (0 : ℝ)) (𝓝 b) := by
    have hc : ContinuousAt (fun s : ℝ ↦ b + s • (b - m)) (0 : ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    rwa [ContinuousAt, zero_smul, add_zero] at hc
  have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), b + s • (b - m) ∈ supportHull A :=
    (htend.eventually hb_ev).mono fun s hs ↦ by
      refine hs ?_
      have heq : b + s • (b - m) = s • (b -ᵥ m) +ᵥ b := by
        ext i; simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.sub_apply]; ring
      rw [heq]
      exact (affineSpan ℝ (supportHull A)).smul_vsub_vadd_mem s hb_span hm_span hb_span
  obtain ⟨ε, hε_pos, hε_mem⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hy_hull : b + δ • (b - m) ∈ convexHull ℝ (A : Set (Fin n → ℝ)) := by
    rw [← supportHull_def]
    exact hε_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hε_pos)
  obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp hy_hull
  let lam : ↥A → ℝ := fun a ↦ w a.1 / (1 + δ) + δ / ((1 + δ) * (A.card : ℝ))
  have h1δ_pos : 0 < 1 + δ := by positivity
  refine ⟨lam, fun a ↦ ?_, ?_, ?_⟩
  · have h1 : 0 ≤ w a.1 / (1 + δ) := div_nonneg (hw_nn a.1 a.2) h1δ_pos.le
    have h2 : 0 < δ / ((1 + δ) * (A.card : ℝ)) := by positivity
    linarith
  · change ∑ a : ↥A, (w a.1 / (1 + δ) + δ / ((1 + δ) * (A.card : ℝ))) = 1
    rw [Finset.sum_coe_sort A (fun a ↦ w a / (1 + δ) + δ / ((1 + δ) * (A.card : ℝ))),
      Finset.sum_add_distrib, ← Finset.sum_div, hw_sum, Finset.sum_const, nsmul_eq_mul]
    field_simp
  · change ∑ a : ↥A, (w a.1 / (1 + δ) + δ / ((1 + δ) * (A.card : ℝ))) • a.1 = b
    rw [Finset.sum_coe_sort A
      (fun a ↦ (w a / (1 + δ) + δ / ((1 + δ) * (A.card : ℝ))) • a)]
    simp_rw [add_smul, Finset.sum_add_distrib,
      show ∀ (c₁ c₂ : ℝ) (x : Fin n → ℝ), (c₁ / c₂) • x = c₂⁻¹ • (c₁ • x) from
        fun c₁ c₂ x ↦ by rw [div_eq_inv_mul, mul_smul]]
    have hsum1 : ∑ a ∈ A, (1 + δ)⁻¹ • (w a • a) = (1 + δ)⁻¹ • (b + δ • (b - m)) := by
      rw [← Finset.smul_sum, hw_comb]
    have hsum2 : ∑ a ∈ A, ((1 + δ) * (A.card : ℝ))⁻¹ • (δ • a) =
        (δ / (1 + δ)) • m := by
      rw [← Finset.smul_sum]
      ext i
      dsimp only [m]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      field_simp
    rw [hsum1, hsum2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

private lemma sum_coe_union_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (g : ↑(Apos ∪ Aneg) → ℝ) :
    ∑ u : ↑(Apos ∪ Aneg), g u =
      (∑ a : ↥Apos, g ⟨a.1, Finset.mem_union_left _ a.2⟩) +
        ∑ b : ↥Aneg, g ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
  let fext : (Fin n → ℝ) → ℝ := fun y ↦ if hy : y ∈ Apos ∪ Aneg then g ⟨y, hy⟩ else 0
  have hleft : ∑ u : ↑(Apos ∪ Aneg), g u = ∑ y ∈ Apos ∪ Aneg, fext y := by
    have hcon : ∑ u : ↑(Apos ∪ Aneg), g u = ∑ u : ↑(Apos ∪ Aneg), fext u.1 :=
      Finset.sum_congr rfl fun u _ ↦ by
        dsimp [fext]
        split_ifs with h
        · rfl
        · exact absurd u.2 h
    rw [hcon, Finset.sum_coe_sort (Apos ∪ Aneg) fext]
  have ha' : (∑ a : ↥Apos, g ⟨a.1, Finset.mem_union_left _ a.2⟩) = ∑ y ∈ Apos, fext y := by
    have hcon : (∑ a : ↥Apos, g ⟨a.1, Finset.mem_union_left _ a.2⟩) =
        ∑ a : ↥Apos, fext a.1 :=
      Finset.sum_congr rfl fun a _ ↦ by
        dsimp [fext]
        split_ifs with h
        · rfl
        · exact absurd (Finset.mem_union_left Aneg a.2) h
    rw [hcon, Finset.sum_coe_sort Apos fext]
  have hb' : (∑ b : ↥Aneg, g ⟨b.1, Finset.mem_union_right _ b.2⟩) = ∑ y ∈ Aneg, fext y := by
    have hcon : (∑ b : ↥Aneg, g ⟨b.1, Finset.mem_union_right _ b.2⟩) =
        ∑ b : ↥Aneg, fext b.1 :=
      Finset.sum_congr rfl fun b _ ↦ by
        dsimp [fext]
        split_ifs with h
        · rfl
        · exact absurd (Finset.mem_union_right Apos b.2) h
    rw [hcon, Finset.sum_coe_sort Aneg fext]
  rw [hleft, ha', hb', Finset.sum_union hdisj]

/-- Starting nonsigned coefficient vector $\hat{c} \in \mathbb{R}^{\mathcal{A}}$ for Eq. (4.2)
(`main.tex:2121-2124`): $\hat{c}_a = \lambda_a$ for $a \in \mathcal{A}_+$, $\hat{c}_{b_1} = 1$,
and $\hat{c}_b = 0$ for $b \in \mathcal{A}_- \setminus \{b_1\}$. -/
def startingCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (b₁ : ↥Aneg) (lam : ↥Apos → ℝ) (a : ↑(Apos ∪ Aneg)) : ℝ :=
  if ha : a.1 ∈ Apos then lam ⟨a.1, ha⟩ else if a.1 = b₁.1 then 1 else 0

theorem startingCoeff_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (b₁ : ↥Aneg) (lam : ↥Apos → ℝ) (a : ↑(Apos ∪ Aneg)) :
    startingCoeff Apos Aneg b₁ lam a =
      if ha : a.1 ∈ Apos then lam ⟨a.1, ha⟩ else if a.1 = b₁.1 then 1 else 0 := by rfl

@[simp]
theorem startingCoeff_apply_left {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (b₁ : ↥Aneg) (lam : ↥Apos → ℝ) (a : ↥Apos) :
    startingCoeff Apos Aneg b₁ lam ⟨a.1, Finset.mem_union_left _ a.2⟩ = lam a := by
  simp [startingCoeff_def, a.2]

@[simp]
theorem startingCoeff_apply_self {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (b₁ : ↥Aneg)
    (lam : ↥Apos → ℝ) :
    startingCoeff Apos Aneg b₁ lam ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩ = 1 := by
  simp [startingCoeff_def, Finset.disjoint_right.mp hdisj b₁.2]

@[simp]
theorem startingCoeff_apply_right_ne {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (b₁ : ↥Aneg)
    (lam : ↥Apos → ℝ) {b : ↥Aneg} (hb : b.1 ≠ b₁.1) :
    startingCoeff Apos Aneg b₁ lam ⟨b.1, Finset.mem_union_right _ b.2⟩ = 0 := by
  simp [startingCoeff_def, Finset.disjoint_right.mp hdisj b.2, hb]

theorem startingCoeff_nonneg {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (b₁ : ↥Aneg) {lam : ↥Apos → ℝ}
    (hlam : ∀ a : ↥Apos, 0 < lam a) (a : ↑(Apos ∪ Aneg)) :
    0 ≤ startingCoeff Apos Aneg b₁ lam a := by
  rw [startingCoeff_def]
  split_ifs with ha _
  · exact (hlam ⟨a.1, ha⟩).le
  · exact zero_le_one
  · exact le_rfl

/-- **Eq. (4.2)** (`main.tex:2102-2124`): choosing
$\hat{c}_a = \lambda_a$ ($a \in \mathcal{A}_+$), $\hat{c}_{b_1} = 1$, and $\hat{c}_b = 0$
($b \neq b_1$) solves the homogeneous linear starting system and satisfies
`critSystem Apos Aneg hat_c 1 = 0`, proved under standard Lean axioms. -/
theorem startingCoeff_solves_eq_starting_system {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (b₁ : ↥Aneg)
    {lam : ↥Apos → ℝ} (hlam_sum : ∑ a : ↥Apos, lam a = 1)
    (hlam_comb : ∑ a : ↥Apos, lam a • a.1 = b₁.1) :
    (∑ a : ↥Apos,
        startingCoeff Apos Aneg b₁ lam ⟨a.1, Finset.mem_union_left _ a.2⟩ • liftVec a.1) =
      (∑ b : ↥Aneg,
        startingCoeff Apos Aneg b₁ lam ⟨b.1, Finset.mem_union_right _ b.2⟩ • liftVec b.1) ∧
      critSystem Apos Aneg (startingCoeff Apos Aneg b₁ lam) 1 = 0 := by
  let c_hat := startingCoeff Apos Aneg b₁ lam
  have hlin : (∑ a : ↥Apos, c_hat ⟨a.1, Finset.mem_union_left _ a.2⟩ • liftVec a.1) =
      ∑ b : ↥Aneg, c_hat ⟨b.1, Finset.mem_union_right _ b.2⟩ • liftVec b.1 := by
    have hL : (∑ a : ↥Apos, c_hat ⟨a.1, Finset.mem_union_left _ a.2⟩ • liftVec a.1) =
        liftVec b₁.1 := by
      ext k
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec_zero, mul_one, c_hat,
          startingCoeff_apply_left]
        exact hlam_sum
      · have hci := congrFun hlam_comb i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec_succ, c_hat,
          startingCoeff_apply_left]
        exact hci
    have hR : (∑ b : ↥Aneg, c_hat ⟨b.1, Finset.mem_union_right _ b.2⟩ • liftVec b.1) =
        liftVec b₁.1 := by
      dsimp only [c_hat]
      rw [Finset.sum_eq_single b₁ (fun b _ hne ↦ by
        rw [startingCoeff_apply_right_ne hdisj b₁ lam (fun h ↦ hne (Subtype.ext h)), zero_smul])
        (fun hm ↦ absurd (Finset.mem_univ b₁) hm),
        startingCoeff_apply_self hdisj b₁ lam, one_smul]
    exact hL.trans hR.symm
  refine ⟨hlin, ?_⟩
  ext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [critSystem_zero, evalSignomial_signomialOfNonsigned hdisj, Pi.zero_apply]
    simp only [Signomial.monomialRpow_one, mul_one]
    have h0 := congrFun hlin 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec_zero, mul_one, c_hat] at h0
    rw [h0, sub_self]
  · rw [critSystem_succ, Pi.zero_apply, signomialOfNonsigned_def, toricGrad_finset_sum]
    rw [sum_coe_union_eq hdisj (fun u ↦
      toricGrad (Finsupp.single u.1 (signVec Apos Aneg u * c_hat u)) 1 i)]
    have hpos : (∑ a : ↥Apos,
        toricGrad (Finsupp.single a.1
          (signVec Apos Aneg ⟨a.1, Finset.mem_union_left _ a.2⟩ *
            c_hat ⟨a.1, Finset.mem_union_left _ a.2⟩)) 1 i) =
        ∑ a : ↥Apos, c_hat ⟨a.1, Finset.mem_union_left _ a.2⟩ * a.1 i :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [toricGrad_single, Signomial.monomialRpow_one, mul_one,
          signVec_of_mem_left (Aneg := Aneg) a.2, one_mul]
    have hneg : (∑ b : ↥Aneg,
        toricGrad (Finsupp.single b.1
          (signVec Apos Aneg ⟨b.1, Finset.mem_union_right _ b.2⟩ *
            c_hat ⟨b.1, Finset.mem_union_right _ b.2⟩)) 1 i) =
        -∑ b : ↥Aneg, c_hat ⟨b.1, Finset.mem_union_right _ b.2⟩ * b.1 i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [toricGrad_single, Signomial.monomialRpow_one, mul_one,
        signVec_of_mem_right hdisj b.2]
      ring
    have hi := congrFun hlin i.succ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftVec_succ] at hi
    rw [hpos, hneg, hi, add_neg_cancel]

end StartingSystem

/-! ### 2. Homotopy coefficient path and parameter homotopy definitions (Eqs. (4.3)–(4.4)) -/

section HomotopyDefs

/-- Linearly interpolated coefficient vector $s\, c + (1 - s)\, \hat{c}$. -/
def homotopyCoeff {I : Type*} (c c_hat : I → ℝ) (s : ℝ) : I → ℝ :=
  fun a ↦ s * c a + (1 - s) * c_hat a

theorem homotopyCoeff_def {I : Type*} (c c_hat : I → ℝ) (s : ℝ) :
    homotopyCoeff c c_hat s = fun a ↦ s * c a + (1 - s) * c_hat a := by rfl

@[grind =]
theorem homotopyCoeff_apply {I : Type*} (c c_hat : I → ℝ) (s : ℝ) (a : I) :
    homotopyCoeff c c_hat s a = s * c a + (1 - s) * c_hat a := by rfl

@[simp]
theorem homotopyCoeff_zero {I : Type*} (c c_hat : I → ℝ) :
    homotopyCoeff c c_hat 0 = c_hat := by ext a; rw [homotopyCoeff_apply]; ring

@[simp]
theorem homotopyCoeff_one {I : Type*} (c c_hat : I → ℝ) :
    homotopyCoeff c c_hat 1 = c := by ext a; rw [homotopyCoeff_apply]; ring

theorem homotopyCoeff_mem_posCoeffOrthant {I : Type*} {c c_hat : I → ℝ}
    (hc : c ∈ posCoeffOrthant I) (hc_hat : ∀ a, 0 ≤ c_hat a) {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    homotopyCoeff c c_hat s ∈ posCoeffOrthant I :=
  mem_posCoeffOrthant_iff.mpr fun a ↦ by
    have h1 : 0 < s * c a := mul_pos hs.1 (mem_posCoeffOrthant_iff.mp hc a)
    have h2 : 0 ≤ (1 - s) * c_hat a := mul_nonneg (sub_nonneg.mpr hs.2) (hc_hat a)
    rw [homotopyCoeff_apply]
    linarith

/-- Homotopy Viro signomial $f_{s,t}$ of **Eq. (4.4)** (
`main.tex:2129-2131`). -/
noncomputable def paramHomotopySignomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (s t : ℝ) : RealSignomial n :=
  viroSignomial Apos Aneg (homotopyCoeff c c_hat s) h t

theorem paramHomotopySignomial_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ) (s t : ℝ) :
    paramHomotopySignomial Apos Aneg c c_hat h s t =
      viroSignomial Apos Aneg (homotopyCoeff c c_hat s) h t := by rfl

/-- Parameter homotopy $H(s, (t, x)) = F((s\,c + (1 - s)\,\hat{c}) \star t^h, x)$ of
**Eq. (4.3)** (`main.tex:2125-2127`). -/
noncomputable def paramHomotopy {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (s : ℝ) (tx : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  viroCritMapSignomial Apos Aneg (homotopyCoeff c c_hat s) h tx

theorem paramHomotopy_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (s : ℝ) (tx : Fin (n + 1) → ℝ) :
    paramHomotopy Apos Aneg c c_hat h s tx =
      viroCritMapSignomial Apos Aneg (homotopyCoeff c c_hat s) h tx := by rfl

@[simp]
theorem paramHomotopy_one {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (tx : Fin (n + 1) → ℝ) :
    paramHomotopy Apos Aneg c c_hat h 1 tx = viroCritMapSignomial Apos Aneg c h tx := by
  simp [paramHomotopy_def]

/-- Starting nonsigned coefficient vector $\hat{c}$ for integer exponents
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{Z}^n$ (Eq. (4.2)). -/
def laurentStartingCoeff {n : ℕ} [DecidableEq (Fin n → ℤ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (b₁ : ↥Aneg) (lam : ↥Apos → ℝ)
    (a : ↑(Apos ∪ Aneg)) : ℝ :=
  if ha : a.1 ∈ Apos then lam ⟨a.1, ha⟩ else if a.1 = b₁.1 then 1 else 0

theorem laurentStartingCoeff_def {n : ℕ} [DecidableEq (Fin n → ℤ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (b₁ : ↥Aneg) (lam : ↥Apos → ℝ)
    (a : ↑(Apos ∪ Aneg)) :
    laurentStartingCoeff Apos Aneg b₁ lam a =
      if ha : a.1 ∈ Apos then lam ⟨a.1, ha⟩ else if a.1 = b₁.1 then 1 else 0 := by rfl

@[simp]
theorem laurentStartingCoeff_apply_left {n : ℕ} [DecidableEq (Fin n → ℤ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (b₁ : ↥Aneg) (lam : ↥Apos → ℝ) (a : ↥Apos) :
    laurentStartingCoeff Apos Aneg b₁ lam ⟨a.1, Finset.mem_union_left _ a.2⟩ = lam a := by
  simp [laurentStartingCoeff_def, a.2]

@[simp]
theorem laurentStartingCoeff_apply_self {n : ℕ} [DecidableEq (Fin n → ℤ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg) (b₁ : ↥Aneg)
    (lam : ↥Apos → ℝ) :
    laurentStartingCoeff Apos Aneg b₁ lam ⟨b₁.1, Finset.mem_union_right _ b₁.2⟩ = 1 := by
  simp [laurentStartingCoeff_def, Finset.disjoint_right.mp hdisj b₁.2]

@[simp]
theorem laurentStartingCoeff_apply_right_ne {n : ℕ} [DecidableEq (Fin n → ℤ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg) (b₁ : ↥Aneg)
    (lam : ↥Apos → ℝ) {b : ↥Aneg} (hb : b.1 ≠ b₁.1) :
    laurentStartingCoeff Apos Aneg b₁ lam ⟨b.1, Finset.mem_union_right _ b.2⟩ = 0 := by
  simp [laurentStartingCoeff_def, Finset.disjoint_right.mp hdisj b.2, hb]

/-- Homotopy Viro Laurent polynomial $f_{s,t}$ of **Eq. (4.4)** for integer exponents. -/
noncomputable def laurentParamHomotopySignomial {n : ℕ} [DecidableEq (Fin n → ℤ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (s t : ℝ) : LaurentPoly n ℝ :=
  viroLaurent Apos Aneg (homotopyCoeff c c_hat s) h t

theorem laurentParamHomotopySignomial_def {n : ℕ} [DecidableEq (Fin n → ℤ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ) (s t : ℝ) :
    laurentParamHomotopySignomial Apos Aneg c c_hat h s t =
      viroLaurent Apos Aneg (homotopyCoeff c c_hat s) h t := by rfl

/-- Parameter homotopy $H(s, (t, x))$ of **Eq. (4.3)** for integer exponents. -/
noncomputable def laurentParamHomotopy {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (s : ℝ) (tx : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  viroCritMap Apos Aneg (homotopyCoeff c c_hat s) h tx

theorem laurentParamHomotopy_def {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (s : ℝ) (tx : Fin (n + 1) → ℝ) :
    laurentParamHomotopy Apos Aneg c c_hat h s tx =
      viroCritMap Apos Aneg (homotopyCoeff c c_hat s) h tx := by rfl

@[simp]
theorem laurentParamHomotopy_one {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c c_hat h : ↑(Apos ∪ Aneg) → ℝ)
    (tx : Fin (n + 1) → ℝ) :
    laurentParamHomotopy Apos Aneg c c_hat h 1 tx = viroCritMap Apos Aneg c h tx := by
  simp [laurentParamHomotopy_def]

end HomotopyDefs

end Papers.arxiv_2512_07373
