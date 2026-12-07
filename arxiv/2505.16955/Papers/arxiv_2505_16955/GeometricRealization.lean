module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Papers.arxiv_2505_16955.GeometricModels

/-!
# Hyperbolic Geodesic Reflections, Irrational Rotation Density, and Rational-Angle Reduction

Formalizes Case 3 ($C(Q) > 4$, hyperbolic geodesic line realizations in $\mathbb{H}^2$) of the
alternative geometric argument in Section 3 (`main.tex` lines 680--722, Figures 4--5, Equation (4))
of `arXiv:2505.16955v3` on `TauCeti.hyperboloid E` and spacelike unit Lorentz normals.

## Main declarations

- `Papers.arxiv_2505_16955.spacelikeNormalWeight`, `Papers.arxiv_2505_16955.spacelikeReflect`,
  `Papers.arxiv_2505_16955.lorentzTripleGram`,
  `Papers.arxiv_2505_16955.four_lt_markov_lorentz_iff_linearIndependent`
- `Papers.arxiv_2505_16955.spacelikeAltSeq`,
  `Papers.arxiv_2505_16955.tendsto_spacelikeNormalWeight_spacelikeAltSeq_of_le`,
  `Papers.arxiv_2505_16955.tendsto_spacelikeNormalWeight_spacelikeAltSeq_or_swap`,
  `Papers.arxiv_2505_16955.tendsto_max_spacelikeNormalWeight_spacelikeAltSeq`,
  `Papers.arxiv_2505_16955.step3a_fixed_order_counterexample`
- `Papers.arxiv_2505_16955.exists_int_abs_cos_mul_sub_one_lt`,
  `Papers.arxiv_2505_16955.geodesicNormalAtAngle`,
  `Papers.arxiv_2505_16955.exists_ultraparallel_spacelikeAltSeq_of_irrational_angle`
- `Papers.arxiv_2505_16955.acyclic_angle_mutation_iff_eq_zero`,
  `Papers.arxiv_2505_16955.cyclic_angle_mutation_exists_eq_zero`

## Source correspondence

- `main.tex` lines 680--693, Figure 4 (`fig:H2disjointquiver`): hyperbolic spacelike-normal Lorentz
  reflections and Step 3(a) ultraparallel translation divergence.
- `main.tex` lines 695--704, Figure 5 (`fig:H2quiver`): Step 3(b) irrational-angle rotation density
  producing ultraparallel disjointness.
- `main.tex` lines 706--722, Equation (4): Step 3(c) cosine
  product-to-sum reduction to Equation (4).

## Formalization Notes

In `arXiv:2505.16955v3`, Step 3(a) (`main.tex` line 683) states that for any disjoint lines
$l_j, l_k$ in $\mathbb{H}^2$, regardless of the location of the third line $l_i$, alternating
reflections starting by reflecting $l_j$ across $l_k$ send $d(l_j', l_i)$ and $d(l_k', l_i)$ to
$+\infty$. When $l_i$ shares the forward ideal endpoint of the common perpendicular of $(l_j, l_k)$,
that fixed reflection order translates $(l_j, l_k)$ towards the shared ideal endpoint so the
weights decay to $0$ (`step3a_fixed_order_counterexample`), whereas reflecting in the opposite
alternating order `(n_k, n_j)` translates away from that endpoint and diverges to $+\infty$
(`tendsto_spacelikeNormalWeight_spacelikeAltSeq_or_swap`).
-/

public section

namespace Papers.arxiv_2505_16955

open Filter Matrix Set TauCeti TauCeti.Hyperboloid
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 3. Hyperbolic Geodesic Reflections and Step 3(a) Ultraparallel Divergence -/

section HyperbolicGeodesicModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Geodesic pairing weight `|2 * lorentzForm n m|` (`|2 cos α|` when intersecting/parallel,
`2 cosh d` when ultraparallel) of spacelike unit normals `n, m : ℝ × E`. -/
noncomputable def spacelikeNormalWeight (n m : ℝ × E) : ℝ := |2 * lorentzForm n m|

theorem spacelikeNormalWeight_def (n m : ℝ × E) :
    spacelikeNormalWeight n m = |2 * lorentzForm n m| := by rfl

theorem spacelikeNormalWeight_comm (n m : ℝ × E) :
    spacelikeNormalWeight n m = spacelikeNormalWeight m n := by
  rw [spacelikeNormalWeight_def, spacelikeNormalWeight_def, lorentzForm_comm]

theorem spacelikeNormalWeight_eq_two_cosh_arcosh {n m : ℝ × E} (h : 1 ≤ |lorentzForm n m|) :
    spacelikeNormalWeight n m = 2 * Real.cosh (Real.arcosh |lorentzForm n m|) := by
  rw [spacelikeNormalWeight_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.cosh_arcosh h]

theorem disjoint_hyperboloidGeodesic_of_one_lt_abs_lorentzForm {n m : ℝ × E}
    (hn : IsSpacelikeUnit n) (hm : IsSpacelikeUnit m) (h : 1 < |lorentzForm n m|) :
    hyperboloidGeodesic n ∩ hyperboloidGeodesic m = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro p ⟨hpn, hpm⟩
  have hle := abs_lorentzForm_le_neg_lorentzForm_of_mem_geodesic hn hm hpn hpm
  rw [lorentzForm_self_eq_neg_one, neg_neg] at hle; linarith

/-- Lorentz reflection `m - (2 * lorentzForm m n) • n` across the geodesic with normal `n`. -/
noncomputable def spacelikeReflect (n m : ℝ × E) : ℝ × E := m - (2 * lorentzForm m n) • n

theorem spacelikeReflect_def (n m : ℝ × E) :
    spacelikeReflect n m = m - (2 * lorentzForm m n) • n := by rfl

theorem lorentzForm_spacelikeReflect_spacelikeReflect {n : ℝ × E} (hn : IsSpacelikeUnit n)
    (u v : ℝ × E) :
    lorentzForm (spacelikeReflect n u) (spacelikeReflect n v) = lorentzForm u v := by
  have hnn : lorentzForm n n = 1 := isSpacelikeUnit_iff.mp hn
  rw [spacelikeReflect_def, spacelikeReflect_def]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hnn]
  rw [lorentzForm_comm n v]; ring

theorem isSpacelikeUnit_spacelikeReflect {n m : ℝ × E} (hn : IsSpacelikeUnit n)
    (hm : IsSpacelikeUnit m) : IsSpacelikeUnit (spacelikeReflect n m) := by
  rw [isSpacelikeUnit_iff, lorentzForm_spacelikeReflect_spacelikeReflect hn,
    isSpacelikeUnit_iff.mp hm]

@[grind =] theorem spacelikeReflect_involutive {n : ℝ × E} (hn : IsSpacelikeUnit n)
    (m : ℝ × E) : spacelikeReflect n (spacelikeReflect n m) = m := by
  have hnn : lorentzForm n n = 1 := isSpacelikeUnit_iff.mp hn
  rw [spacelikeReflect_def, spacelikeReflect_def]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hnn, mul_one]; module

@[grind =] theorem spacelikeReflect_self {n : ℝ × E} (hn : IsSpacelikeUnit n) :
    spacelikeReflect n n = -n := by
  rw [spacelikeReflect_def, isSpacelikeUnit_iff.mp hn, mul_one, two_smul]; abel

/-- Lorentzian `3 × 3` Gram matrix of three vectors `n₀, n₁, n₂ : ℝ × E`. -/
noncomputable def lorentzTripleGram (n₀ n₁ n₂ : ℝ × E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ lorentzForm (![n₀, n₁, n₂] i) (![n₀, n₁, n₂] j)

theorem lorentzTripleGram_def (n₀ n₁ n₂ : ℝ × E) :
    lorentzTripleGram n₀ n₁ n₂ =
      Matrix.of fun i j ↦ lorentzForm (![n₀, n₁, n₂] i) (![n₀, n₁, n₂] j) := by rfl

/-- Case 3 (`main.tex` line 680): in `ℝ × EuclideanSpace ℝ (Fin 2)`, three linearly independent
spacelike unit normals strictly satisfy `C > 4` (`det (lorentzTripleGram n₀ n₁ n₂) < 0`). -/
theorem four_lt_markov_lorentz_iff_linearIndependent
    {n₀ n₁ n₂ : ℝ × EuclideanSpace ℝ (Fin 2)}
    (h0 : IsSpacelikeUnit n₀) (h1 : IsSpacelikeUnit n₁) (h2 : IsSpacelikeUnit n₂) :
    (4 ≤ cyclicMarkov (2 * lorentzForm n₀ n₁) (2 * lorentzForm n₁ n₂) (2 * lorentzForm n₂ n₀)) ∧
      (4 < cyclicMarkov (2 * lorentzForm n₀ n₁) (2 * lorentzForm n₁ n₂) (2 * lorentzForm n₂ n₀) ↔
        LinearIndependent ℝ ![n₀, n₁, n₂]) ∧
      (4 < acyclicMarkov (-2 * lorentzForm n₀ n₁) (-2 * lorentzForm n₁ n₂)
          (-2 * lorentzForm n₂ n₀) ↔ LinearIndependent ℝ ![n₀, n₁, n₂]) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match j with
    | 0 => (![n₀, n₁, n₂] i).1
    | 1 => (![n₀, n₁, n₂] i).2 0
    | 2 => (![n₀, n₁, n₂] i).2 1
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hgram : lorentzTripleGram n₀ n₁ n₂ = M * J * Mᵀ := by
    refine Matrix.ext fun i k ↦ ?_
    have hL : lorentzForm (![n₀, n₁, n₂] i) (![n₀, n₁, n₂] k) =
        (![n₀, n₁, n₂] i).2 0 * (![n₀, n₁, n₂] k).2 0 +
          (![n₀, n₁, n₂] i).2 1 * (![n₀, n₁, n₂] k).2 1 -
          (![n₀, n₁, n₂] i).1 * (![n₀, n₁, n₂] k).1 := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have hR : (M * J * Mᵀ) i k = -((![n₀, n₁, n₂] i).1 * (![n₀, n₁, n₂] k).1) +
        (![n₀, n₁, n₂] i).2 0 * (![n₀, n₁, n₂] k).2 0 +
        (![n₀, n₁, n₂] i).2 1 * (![n₀, n₁, n₂] k).2 1 := by
      simp [M, J, Matrix.mul_apply, Fin.sum_univ_three]
    rw [lorentzTripleGram_def, of_apply, hL, hR]; ring
  have hdet_eq : (lorentzTripleGram n₀ n₁ n₂).det = -(M.det ^ 2) := by
    have hJdet : J.det = -1 := by simp [J, Fin.prod_univ_three]
    rw [hgram, det_mul, det_mul, det_transpose, hJdet]; ring
  have hmarkov : cyclicMarkov (2 * lorentzForm n₀ n₁) (2 * lorentzForm n₁ n₂)
      (2 * lorentzForm n₂ n₀) = 4 * (1 - (lorentzTripleGram n₀ n₁ n₂).det) := by
    rw [Matrix.det_fin_three, lorentzTripleGram_def]
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      isSpacelikeUnit_iff.mp h0, isSpacelikeUnit_iff.mp h1, isSpacelikeUnit_iff.mp h2,
      cyclicMarkov_def]
    rw [lorentzForm_comm n₁ n₀, lorentzForm_comm n₂ n₁, lorentzForm_comm n₀ n₂]; ring
  have hacyc : acyclicMarkov (-2 * lorentzForm n₀ n₁) (-2 * lorentzForm n₁ n₂)
      (-2 * lorentzForm n₂ n₀) =
      cyclicMarkov (2 * lorentzForm n₀ n₁) (2 * lorentzForm n₁ n₂) (2 * lorentzForm n₂ n₀) := by
    rw [acyclicMarkov_def, cyclicMarkov_def]; ring
  have hmul_zero : ∀ c : Fin 3 → ℝ,
      Mᵀ.mulVec c = 0 ↔ ∑ i : Fin 3, c i • ![n₀, n₁, n₂] i = 0 := fun c ↦ by
    refine ⟨fun hm ↦ ?_, fun hs ↦ ?_⟩
    · have e0 : (∑ i : Fin 3, c i • ![n₀, n₁, n₂] i).1 = 0 := by
        simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congr_fun hm 0
      have e1 : (∑ i : Fin 3, c i • ![n₀, n₁, n₂] i).2 0 = 0 := by
        simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congr_fun hm 1
      have e2 : (∑ i : Fin 3, c i • ![n₀, n₁, n₂] i).2 1 = 0 := by
        simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congr_fun hm 2
      refine Prod.ext e0 ?_; ext j; fin_cases j
      · exact e1
      · exact e2
    · ext j; fin_cases j
      · simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congr_arg Prod.fst hs
      · simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using
          congr_arg (fun v ↦ v.2 0) hs
      · simpa [M, mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using
          congr_arg (fun v ↦ v.2 1) hs
  have hli_iff : M.det ≠ 0 ↔ LinearIndependent ℝ ![n₀, n₁, n₂] := by
    rw [← det_transpose, Fintype.linearIndependent_iff]
    refine ⟨fun hdet c hc ↦ ?_, fun hli hdet ↦ ?_⟩
    · by_contra h_ex
      have hc_ne : c ≠ 0 := fun h0 ↦ h_ex (by simp [h0])
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, (hmul_zero c).mpr hc⟩)
    · obtain ⟨c, hc_ne, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      exact hc_ne (funext (hli c ((hmul_zero c).mp hm)))
  have hlt : 4 < cyclicMarkov (2 * lorentzForm n₀ n₁) (2 * lorentzForm n₁ n₂)
      (2 * lorentzForm n₂ n₀) ↔ LinearIndependent ℝ ![n₀, n₁, n₂] := by
    rw [hmarkov, hdet_eq, show 4 < 4 * (1 - -(M.det ^ 2)) ↔ M.det ≠ 0 by
      constructor
      · intro h hz; rw [hz] at h; norm_num at h
      · intro hne; linarith [sq_pos_of_ne_zero hne], hli_iff]
  exact ⟨by rw [hmarkov, hdet_eq]; nlinarith [sq_nonneg M.det], hlt, by rwa [hacyc]⟩

/-- Alternating Lorentz reflection sequence of two geodesics `(n_j, n_k)` (`main.tex` L683). -/
noncomputable def spacelikeAltSeq (n_j n_k : ℝ × E) : ℕ → ℝ × E
  | 0 => n_j
  | 1 => n_k
  | m + 2 => spacelikeReflect (spacelikeAltSeq n_j n_k (m + 1)) (spacelikeAltSeq n_j n_k m)

@[simp] theorem spacelikeAltSeq_zero (n_j n_k : ℝ × E) : spacelikeAltSeq n_j n_k 0 = n_j := by rfl
@[simp] theorem spacelikeAltSeq_one (n_j n_k : ℝ × E) : spacelikeAltSeq n_j n_k 1 = n_k := by rfl

theorem spacelikeAltSeq_add_two (n_j n_k : ℝ × E) (m : ℕ) :
    spacelikeAltSeq n_j n_k (m + 2) =
      spacelikeReflect (spacelikeAltSeq n_j n_k (m + 1)) (spacelikeAltSeq n_j n_k m) := by rfl

theorem isSpacelikeUnit_spacelikeAltSeq {n_j n_k : ℝ × E}
    (hj : IsSpacelikeUnit n_j) (hk : IsSpacelikeUnit n_k) (m : ℕ) :
    IsSpacelikeUnit (spacelikeAltSeq n_j n_k m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [spacelikeAltSeq_zero]; exact hj
    · rw [spacelikeAltSeq_one]; exact hk
    · rw [show k + 1 + 1 = k + 2 from rfl, spacelikeAltSeq_add_two]
      exact isSpacelikeUnit_spacelikeReflect (ih (k + 1) (by omega)) (ih k (by omega))

private lemma lorentzForm_spacelikeAltSeq_succ {n_j n_k : ℝ × E}
    (hj : IsSpacelikeUnit n_j) (hk : IsSpacelikeUnit n_k) (m : ℕ) :
    lorentzForm (spacelikeAltSeq n_j n_k m) (spacelikeAltSeq n_j n_k (m + 1)) =
      (-1 : ℝ) ^ m * lorentzForm n_j n_k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hu := isSpacelikeUnit_iff.mp (isSpacelikeUnit_spacelikeAltSeq hj hk (m + 1))
    rw [spacelikeAltSeq_add_two, spacelikeReflect_def]
    simp only [map_sub, map_smul, smul_eq_mul, hu, mul_one]
    rw [lorentzForm_comm (spacelikeAltSeq n_j n_k (m + 1)) (spacelikeAltSeq n_j n_k m), ih,
      pow_succ]; ring

/-- Alternating Lorentz reflections preserve `|lorentzForm s_m s_{m+1}| = |lorentzForm n_j n_k|`. -/
theorem abs_lorentzForm_spacelikeAltSeq_succ {n_j n_k : ℝ × E}
    (hj : IsSpacelikeUnit n_j) (hk : IsSpacelikeUnit n_k) (m : ℕ) :
    |lorentzForm (spacelikeAltSeq n_j n_k m) (spacelikeAltSeq n_j n_k (m + 1))| =
      |lorentzForm n_j n_k| := by
  rw [lorentzForm_spacelikeAltSeq_succ hj hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma chebyshev_rec_tendsto_abs {ch : ℝ} (hch : 1 < ch) {x : ℕ → ℝ}
    (hrec : ∀ m, x (m + 2) = 2 * ch * x (m + 1) - x m)
    (hle : |x 0| ≤ |x 1|) (hne : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    Tendsto (fun m ↦ |x m|) atTop atTop := by
  set d := Real.arcosh ch
  have hd : 0 < d := lt_of_le_of_ne (Real.arcosh_nonneg hch.le)
    (fun h0 ↦ hch.ne' ((Real.arcosh_eq_zero_iff hch.le).mp h0.symm))
  have hcosh : Real.cosh d = ch := Real.cosh_arcosh hch.le
  have hsinh : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
  set α := x 1 - Real.exp (-d) * x 0
  set β := x 1 - Real.exp d * x 0
  have hexp1 : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
  have hform : ∀ m : ℕ,
      2 * Real.sinh d * x m = (Real.exp d) ^ m * α - (Real.exp (-d)) ^ m * β := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | k
      · simp [α, β, Real.sinh_eq]; ring
      · simp only [α, β, Real.sinh_eq]; ring
      · have hk1 := ih (k + 1) (by omega)
        have hk0 := ih k (by omega)
        have hch_exp : 2 * ch = Real.exp d + Real.exp (-d) := by rw [← hcosh, Real.cosh_eq]; ring
        change 2 * Real.sinh d * x (k + 2) =
          (Real.exp d) ^ (k + 2) * α - (Real.exp (-d)) ^ (k + 2) * β
        have hmul : 2 * Real.sinh d * x (k + 2) =
            (Real.exp d + Real.exp (-d)) * (2 * Real.sinh d * x (k + 1)) -
              2 * Real.sinh d * x k := by rw [hrec k, ← hch_exp]; ring
        rw [hmul, hk1, hk0, pow_succ (Real.exp d) (k + 1), pow_succ (Real.exp d) k,
          pow_succ (Real.exp (-d)) (k + 1), pow_succ (Real.exp (-d)) k]
        linear_combination ((Real.exp d) ^ k * α - (Real.exp (-d)) ^ k * β) * hexp1
  have hx1_pos : 0 < |x 1| := hne.elim (fun h0 ↦ lt_of_lt_of_le (abs_pos.mpr h0) hle) abs_pos.mpr
  have hα_pos : 0 < |α| := by
    have hlt : |Real.exp (-d) * x 0| < |x 1| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos (-d))]
      calc Real.exp (-d) * |x 0| ≤ Real.exp (-d) * |x 1| :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos (-d)).le
        _ < 1 * |x 1| := mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.mpr (by linarith)) hx1_pos
        _ = |x 1| := one_mul _
    linarith [abs_sub_abs_le_abs_sub (x 1) (Real.exp (-d) * x 0)]
  have ht1 : Tendsto (fun m : ℕ ↦ (Real.exp d) ^ m * |α| + -|β|) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr hd)).atTop_mul_const
      hα_pos).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun m ↦ ?_)
    (ht1.atTop_mul_const (inv_pos.mpr (show 0 < 2 * Real.sinh d by positivity)))
  have hf := congr_arg abs (hform m)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sinh d)] at hf
  have htri := abs_sub_abs_le_abs_sub ((Real.exp d) ^ m * α) ((Real.exp (-d)) ^ m * β)
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos (Real.exp_pos d) m),
    abs_of_pos (pow_pos (Real.exp_pos (-d)) m)] at htri
  have hdecay : (Real.exp (-d)) ^ m * |β| ≤ |β| :=
    mul_le_of_le_one_left (abs_nonneg β)
      (pow_le_one₀ (Real.exp_pos (-d)).le (Real.exp_le_one_iff.mpr (by linarith)))
  change (Real.exp d ^ m * |α| + -|β|) * (2 * Real.sinh d)⁻¹ ≤ |x m|
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

/-- Step 3(a) unilateral form (`main.tex` line 683, Figure 4): when `1 < |lorentzForm n_j n_k|`,
`|lorentzForm n_j n_i| ≤ |lorentzForm n_k n_i|`, and the pairing with `n_i` is not identically
zero, `spacelikeNormalWeight (spacelikeAltSeq n_j n_k m) n_i → +∞` as `m → ∞`. -/
theorem tendsto_spacelikeNormalWeight_spacelikeAltSeq_of_le {n_j n_k n_i : ℝ × E}
    (hj : IsSpacelikeUnit n_j) (hk : IsSpacelikeUnit n_k) (h_ultra : 1 < |lorentzForm n_j n_k|)
    (hle : |lorentzForm n_j n_i| ≤ |lorentzForm n_k n_i|)
    (hconn : lorentzForm n_j n_i ≠ 0 ∨ lorentzForm n_k n_i ≠ 0) :
    Tendsto (fun m ↦ spacelikeNormalWeight (spacelikeAltSeq n_j n_k m) n_i) atTop atTop := by
  let c := lorentzForm n_j n_k
  let δ : ℝ := if 0 ≤ c then 1 else -1
  have hδ_abs : |δ| = 1 := by dsimp only [δ]; split_ifs <;> norm_num
  have hδ_sq : δ ^ 2 = 1 := by dsimp only [δ]; split_ifs <;> norm_num
  have hδc : δ * c = |c| := by
    dsimp only [δ]; split_ifs with hc
    · rw [one_mul, abs_of_nonneg hc]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hc)]
  let x : ℕ → ℝ := fun m ↦
    δ ^ m * (-1 : ℝ) ^ (m / 2) * lorentzForm (spacelikeAltSeq n_j n_k m) n_i
  have hx_abs : ∀ m, |x m| = |lorentzForm (spacelikeAltSeq n_j n_k m) n_i| := fun m ↦ by
    simp only [x, abs_mul, abs_pow, hδ_abs, abs_neg, abs_one, one_pow, one_mul]
  have hx_rec : ∀ m, x (m + 2) = 2 * |c| * x (m + 1) - x m := by
    intro m
    have hstep : lorentzForm (spacelikeAltSeq n_j n_k m) (spacelikeAltSeq n_j n_k (m + 1)) =
        (-1 : ℝ) ^ m * c := lorentzForm_spacelikeAltSeq_succ hj hk m
    have hdiv : (m + 2) / 2 = m / 2 + 1 := Nat.add_div_right m (by norm_num : 0 < 2)
    dsimp only [x]
    rw [spacelikeAltSeq_add_two, spacelikeReflect_def]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hstep, hdiv, pow_add δ m 2, pow_add δ m 1, pow_one, hδ_sq, mul_one, ← hδc]
    have hrhs : 2 * (δ * c) *
        (δ ^ m * δ * (-1 : ℝ) ^ ((m + 1) / 2) * lorentzForm (spacelikeAltSeq n_j n_k (m + 1)) n_i) =
        2 * c * δ ^ m * (-1 : ℝ) ^ ((m + 1) / 2) *
          lorentzForm (spacelikeAltSeq n_j n_k (m + 1)) n_i := by
      linear_combination 2 * c * δ ^ m * (-1 : ℝ) ^ ((m + 1) / 2) *
        lorentzForm (spacelikeAltSeq n_j n_k (m + 1)) n_i * hδ_sq
    rw [hrhs]
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · have h1 : (2 * q) / 2 = q := by omega
      have h2 : (2 * q + 1) / 2 = q := by omega
      have hp : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
      rw [h1, h2, hp, pow_succ]; ring
    · have h1 : (2 * q + 1) / 2 = q := by omega
      have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [h1, h2, hp, pow_succ]; ring
  have ht := chebyshev_rec_tendsto_abs h_ultra hx_rec (by rwa [hx_abs, hx_abs])
    (hconn.imp (fun h0 hz ↦ h0 (by simpa [x] using hz))
      (fun h1 hz ↦ h1 (abs_eq_zero.mp ((hx_abs 1).symm.trans (abs_eq_zero.mpr hz)))))
  refine tendsto_atTop_mono (fun m ↦ ?_) (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have heq : 2 * |x m| = spacelikeNormalWeight (spacelikeAltSeq n_j n_k m) n_i := by
    rw [hx_abs, spacelikeNormalWeight_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact heq.le

/-- Step 3(a) (`main.tex` line 683, Figure 4): for ultraparallel `1 < |lorentzForm n_j n_k|` and
`lorentzForm n_j n_i ≠ 0 ∨ lorentzForm n_k n_i ≠ 0`, alternating Lorentz reflections starting from
`(n_j, n_k)` or `(n_k, n_j)` send the weights with `n_i` to `+∞`. -/
theorem tendsto_spacelikeNormalWeight_spacelikeAltSeq_or_swap {n_j n_k n_i : ℝ × E}
    (hj : IsSpacelikeUnit n_j) (hk : IsSpacelikeUnit n_k) (h_ultra : 1 < |lorentzForm n_j n_k|)
    (hconn : lorentzForm n_j n_i ≠ 0 ∨ lorentzForm n_k n_i ≠ 0) :
    Tendsto (fun m ↦ spacelikeNormalWeight (spacelikeAltSeq n_j n_k m) n_i) atTop atTop ∨
      Tendsto (fun m ↦ spacelikeNormalWeight (spacelikeAltSeq n_k n_j m) n_i) atTop atTop := by
  rcases le_total |lorentzForm n_j n_i| |lorentzForm n_k n_i| with hle | hle
  · exact Or.inl (tendsto_spacelikeNormalWeight_spacelikeAltSeq_of_le hj hk h_ultra hle hconn)
  · exact Or.inr (tendsto_spacelikeNormalWeight_spacelikeAltSeq_of_le hk hj
      (by rwa [lorentzForm_comm]) hle hconn.symm)

/-- Step 3(a) pair-maximum form (`main.tex` line 683): along one of the two alternating Lorentz
reflection directions, `max (spacelikeNormalWeight s_m n_i) (spacelikeNormalWeight s_{m+1} n_i)`
tends to `+∞`. -/
theorem tendsto_max_spacelikeNormalWeight_spacelikeAltSeq {n_j n_k n_i : ℝ × E}
    (hj : IsSpacelikeUnit n_j) (hk : IsSpacelikeUnit n_k) (h_ultra : 1 < |lorentzForm n_j n_k|)
    (hconn : lorentzForm n_j n_i ≠ 0 ∨ lorentzForm n_k n_i ≠ 0) :
    Tendsto (fun m ↦ max (spacelikeNormalWeight (spacelikeAltSeq n_j n_k m) n_i)
      (spacelikeNormalWeight (spacelikeAltSeq n_j n_k (m + 1)) n_i)) atTop atTop ∨
    Tendsto (fun m ↦ max (spacelikeNormalWeight (spacelikeAltSeq n_k n_j m) n_i)
      (spacelikeNormalWeight (spacelikeAltSeq n_k n_j (m + 1)) n_i)) atTop atTop :=
  (tendsto_spacelikeNormalWeight_spacelikeAltSeq_or_swap hj hk h_ultra hconn).imp
    (tendsto_atTop_mono fun _ ↦ le_max_left _ _) (tendsto_atTop_mono fun _ ↦ le_max_left _ _)

theorem lorentzForm_spacelikeAltSeq_eq_zero {n_j n_k n_i : ℝ × E}
    (hj : lorentzForm n_j n_i = 0) (hk : lorentzForm n_k n_i = 0) (m : ℕ) :
    lorentzForm (spacelikeAltSeq n_j n_k m) n_i = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [spacelikeAltSeq_zero]; exact hj
    · rw [spacelikeAltSeq_one]; exact hk
    · rw [show k + 1 + 1 = k + 2 from rfl, spacelikeAltSeq_add_two, spacelikeReflect_def]
      simp [ih (k + 1) (by omega), ih k (by omega)]


/-- Concrete connected hyperbolic geodesic triple (`n_j = (0, ![1, 0])`,
`n_k = (4 / 3, ![5 / 3, 0])`, `n_i = (1, ![1, 1])`) with ultraparallel `(n_j, n_k)` and Markov
constant `100 / 9 > 4` for which the fixed reflection order `spacelikeAltSeq n_j n_k` translates
towards the ideal endpoint shared by `n_i` (`spacelikeNormalWeight = 2 * (1 / 3) ^ m ≤ 2`), whereas
the opposite order `spacelikeAltSeq n_k n_j` diverges to `+∞`. -/
theorem step3a_fixed_order_counterexample :
    let n_j : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1, 0])
    let n_k : ℝ × EuclideanSpace ℝ (Fin 2) := (4 / 3, WithLp.toLp 2 ![5 / 3, 0])
    let n_i : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, 1])
    IsSpacelikeUnit n_j ∧ IsSpacelikeUnit n_k ∧ IsSpacelikeUnit n_i ∧
      1 < |lorentzForm n_j n_k| ∧
      LinearIndependent ℝ ![n_i, n_j, n_k] ∧
      0 < spacelikeNormalWeight n_j n_i ∧ 0 < spacelikeNormalWeight n_k n_i ∧
      (∀ m : ℕ, spacelikeNormalWeight (spacelikeAltSeq n_j n_k m) n_i = 2 * (1 / 3 : ℝ) ^ m) ∧
      Tendsto (fun m ↦ spacelikeNormalWeight (spacelikeAltSeq n_k n_j m) n_i) atTop atTop := by
  dsimp only
  let n_j : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1, 0])
  let n_k : ℝ × EuclideanSpace ℝ (Fin 2) := (4 / 3, WithLp.toLp 2 ![5 / 3, 0])
  let n_i : ℝ × EuclideanSpace ℝ (Fin 2) := (1, WithLp.toLp 2 ![1, 1])
  have hj : IsSpacelikeUnit n_j := by
    rw [isSpacelikeUnit_iff, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [n_j]
  have hk : IsSpacelikeUnit n_k := by
    rw [isSpacelikeUnit_iff, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [n_k]; norm_num
  have hi : IsSpacelikeUnit n_i := by
    rw [isSpacelikeUnit_iff, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [n_i]
  have hjk : lorentzForm n_j n_k = 5 / 3 := by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [n_j, n_k]
  have hji : lorentzForm n_j n_i = 1 := by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [n_j, n_i]
  have hki : lorentzForm n_k n_i = 1 / 3 := by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [n_k, n_i]; norm_num
  have h_ultra : 1 < |lorentzForm n_j n_k| := by rw [hjk]; norm_num
  have hli : LinearIndependent ℝ ![n_i, n_j, n_k] := by
    refine (four_lt_markov_lorentz_iff_linearIndependent hi hj hk).2.1.mp ?_
    have hij : lorentzForm n_i n_j = 1 := by rw [lorentzForm_comm, hji]
    rw [hij, hjk, hki, cyclicMarkov_def]; norm_num
  have hdecay_signed : ∀ m : ℕ,
      lorentzForm (spacelikeAltSeq n_j n_k m) n_i = (-1 : ℝ) ^ (m / 2) * (1 / 3 : ℝ) ^ m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | q
      · simp [hji]
      · simp [hki]
      · have hstep := lorentzForm_spacelikeAltSeq_succ hj hk q
        rw [hjk] at hstep
        change lorentzForm (spacelikeAltSeq n_j n_k (q + 2)) n_i =
          (-1 : ℝ) ^ ((q + 2) / 2) * (1 / 3 : ℝ) ^ (q + 2)
        rw [spacelikeAltSeq_add_two, spacelikeReflect_def]
        simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
        rw [hstep, ih (q + 1) (by omega), ih q (by omega),
          Nat.add_div_right q (by norm_num : 0 < 2)]
        rcases Nat.even_or_odd' q with ⟨r, rfl | rfl⟩
        · have d1 : (2 * r) / 2 = r := by omega
          have d2 : (2 * r + 1) / 2 = r := by omega
          have p1 : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
          rw [d1, d2, p1]; ring
        · have d1 : (2 * r + 1) / 2 = r := by omega
          have d2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
          have p1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [d1, d2, p1]; ring
  have hdecay : ∀ m : ℕ,
      spacelikeNormalWeight (spacelikeAltSeq n_j n_k m) n_i = 2 * (1 / 3 : ℝ) ^ m := fun m ↦ by
    rw [spacelikeNormalWeight_def, hdecay_signed m, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (by norm_num) m)]
  have hdiv : Tendsto (fun m ↦ spacelikeNormalWeight (spacelikeAltSeq n_k n_j m) n_i) atTop atTop :=
    tendsto_spacelikeNormalWeight_spacelikeAltSeq_of_le hk hj
      (by rwa [lorentzForm_comm]) (by rw [hki, hji]; norm_num) (Or.inl (by rw [hki]; norm_num))
  exact ⟨hj, hk, hi, h_ultra, hli, by rw [spacelikeNormalWeight_def, hji]; norm_num,
    by rw [spacelikeNormalWeight_def, hki]; norm_num, hdecay, hdiv⟩

end HyperbolicGeodesicModel

/-! ### 4. Step 3(b) Irrational Rotation Density and Step 3(c) Angle Identity -/

section IrrationalRotationAndAngleIdentity

/-- When `θ / π` is irrational, `AddSubgroup.closure {θ, 2 * π}` is dense in `ℝ`, so integer
multiples `n * θ` make `cos (n * θ - φ)` arbitrarily close to `1` (`main.tex` line 695). -/
theorem exists_int_abs_cos_mul_sub_one_lt {θ : ℝ} (hirr : Irrational (θ / Real.pi))
    (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℤ, |Real.cos ((n : ℝ) * θ - φ) - 1| < ε := by
  have hirr2 : Irrational (θ / (2 * Real.pi)) := by
    rw [show θ / (2 * Real.pi) = ((1 / 2 : ℚ) : ℝ) * (θ / Real.pi) by push_cast; ring]
    exact hirr.ratCast_mul (by norm_num)
  have hdense : Dense (AddSubgroup.closure {θ, 2 * Real.pi} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr2
  obtain ⟨z, hz_dist, hz_mem⟩ := Metric.dense_iff.mp hdense φ ε hε
  have hle : AddSubgroup.closure ({θ, 2 * Real.pi} : Set ℝ) ≤
      AddSubgroup.zmultiples θ ⊔ AddSubgroup.zmultiples (2 * Real.pi) := by
    rw [AddSubgroup.closure_le, insert_subset_iff, singleton_subset_iff]
    exact ⟨AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples θ),
      AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples (2 * Real.pi))⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp (hle hz_mem)
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul] at hz_dist
  have hper : Real.cos ((n : ℝ) * θ - φ) =
      Real.cos ((n : ℝ) * θ + (k : ℝ) * (2 * Real.pi) - φ) := by
    rw [show (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi) - φ =
      ((n : ℝ) * θ - φ) + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  rw [hper, ← Real.cos_zero]
  have hlip := Real.abs_cos_sub_cos_le ((n : ℝ) * θ + (k : ℝ) * (2 * Real.pi) - φ) 0
  rw [sub_zero] at hlip
  rw [Metric.mem_ball, Real.dist_eq] at hz_dist
  exact lt_of_le_of_lt hlip hz_dist

/-- Unit spacelike normal `cos α • e₁ + sin α • e₂` at angle `α` in an orthonormal tangent plane. -/
noncomputable def geodesicNormalAtAngle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e₁ e₂ : ℝ × E) (α : ℝ) : ℝ × E :=
  Real.cos α • e₁ + Real.sin α • e₂

theorem geodesicNormalAtAngle_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e₁ e₂ : ℝ × E) (α : ℝ) :
    geodesicNormalAtAngle e₁ e₂ α = Real.cos α • e₁ + Real.sin α • e₂ := by rfl

private lemma spacelikeAltSeq_geodesicNormalAtAngle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ : ℝ × E}
    (he₁ : lorentzForm e₁ e₁ = 1) (he₂ : lorentzForm e₂ e₂ = 1) (he₁₂ : lorentzForm e₁ e₂ = 0)
    (α₀ δ : ℝ) (m : ℕ) :
    spacelikeAltSeq (geodesicNormalAtAngle e₁ e₂ α₀) (geodesicNormalAtAngle e₁ e₂ (α₀ + δ)) m =
      ((-1 : ℝ) ^ (m / 2)) • geodesicNormalAtAngle e₁ e₂ (α₀ + (m : ℝ) * δ) := by
  have he₂₁ : lorentzForm e₂ e₁ = 0 := by rw [lorentzForm_comm, he₁₂]
  have hrefl : ∀ α β : ℝ,
      spacelikeReflect (geodesicNormalAtAngle e₁ e₂ α) (geodesicNormalAtAngle e₁ e₂ β) =
        -geodesicNormalAtAngle e₁ e₂ (2 * α - β) := fun α β ↦ by
    rw [spacelikeReflect_def, geodesicNormalAtAngle_def, geodesicNormalAtAngle_def,
      geodesicNormalAtAngle_def]
    have hpair : lorentzForm (Real.cos β • e₁ + Real.sin β • e₂)
        (Real.cos α • e₁ + Real.sin α • e₂) = Real.cos (β - α) := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, he₁, he₂, he₁₂, he₂₁]
      rw [Real.cos_sub]; ring
    have hc : Real.cos β - 2 * Real.cos (β - α) * Real.cos α = -Real.cos (2 * α - β) := by
      rw [show 2 * α - β = α - (β - α) by ring, Real.cos_sub α (β - α), Real.cos_sub β α,
        Real.sin_sub β α]
      linear_combination -Real.cos β * Real.sin_sq_add_cos_sq α
    have hs : Real.sin β - 2 * Real.cos (β - α) * Real.sin α = -Real.sin (2 * α - β) := by
      rw [show 2 * α - β = α - (β - α) by ring, Real.sin_sub α (β - α), Real.cos_sub β α,
        Real.sin_sub β α]
      linear_combination -Real.sin β * Real.sin_sq_add_cos_sq α
    have hmod : (Real.cos β • e₁ + Real.sin β • e₂) -
        (2 * Real.cos (β - α)) • (Real.cos α • e₁ + Real.sin α • e₂) =
        (Real.cos β - 2 * Real.cos (β - α) * Real.cos α) • e₁ +
          (Real.sin β - 2 * Real.cos (β - α) * Real.sin α) • e₂ := by module
    rw [hpair, hmod, hc, hs]; module
  have hsmul_refl : ∀ (c d : ℝ) (u v : ℝ × E), c ^ 2 = 1 →
      spacelikeReflect (c • u) (d • v) = d • spacelikeReflect u v := fun c d u v hc ↦ by
    rw [spacelikeReflect_def, spacelikeReflect_def]
    simp only [map_smul, smul_apply, smul_eq_mul, smul_sub, smul_smul]
    rw [show 2 * (c * (d * lorentzForm v u)) * c = d * (2 * lorentzForm v u) * c ^ 2 by ring,
      hc, mul_one]
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · change spacelikeAltSeq _ _ (k + 2) =
        ((-1 : ℝ) ^ ((k + 2) / 2)) • geodesicNormalAtAngle e₁ e₂ (α₀ + ((k + 2 : ℕ) : ℝ) * δ)
      rw [spacelikeAltSeq_add_two, ih (k + 1) (by omega), ih k (by omega)]
      have hsq : ((-1 : ℝ) ^ ((k + 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm]; simp [pow_mul]
      rw [hsmul_refl _ _ _ _ hsq, hrefl,
        show 2 * (α₀ + ((k + 1 : ℕ) : ℝ) * δ) - (α₀ + (k : ℝ) * δ) =
          α₀ + ((k + 2 : ℕ) : ℝ) * δ by push_cast; ring,
        Nat.add_div_right k (by norm_num : 0 < 2), pow_succ, smul_neg]; module

private lemma lorentz_orthonormal_parseval {x : hyperboloid (EuclideanSpace ℝ (Fin 2))}
    {e₁ e₂ v : ℝ × EuclideanSpace ℝ (Fin 2)}
    (he₁ : lorentzForm e₁ e₁ = 1) (he₂ : lorentzForm e₂ e₂ = 1) (he₁₂ : lorentzForm e₁ e₂ = 0)
    (hxe₁ : lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) e₁ = 0)
    (hxe₂ : lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) e₂ = 0) :
    lorentzForm e₁ v ^ 2 + lorentzForm e₂ v ^ 2 -
      lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) v ^ 2 = lorentzForm v v := by
  let r : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2) := ![(x : ℝ × EuclideanSpace ℝ (Fin 2)), e₁, e₂]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match j with
    | 0 => (r i).1
    | 1 => (r i).2 0
    | 2 => (r i).2 1
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hMJM : M * J * Mᵀ = J := by
    have he₂₁ : lorentzForm e₂ e₁ = 0 := by rw [lorentzForm_comm, he₁₂]
    have he₁x : lorentzForm e₁ x = 0 := by rw [lorentzForm_comm, hxe₁]
    have he₂x : lorentzForm e₂ x = 0 := by rw [lorentzForm_comm, hxe₂]
    have hxx : lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) x = -1 :=
      lorentzForm_self_eq_neg_one x
    refine Matrix.ext fun i k ↦ ?_
    have hL : (M * J * Mᵀ) i k = -((r i).1 * (r k).1) +
        (r i).2 0 * (r k).2 0 + (r i).2 1 * (r k).2 1 := by
      simp [M, J, Matrix.mul_apply, Fin.sum_univ_three]
    have hR : lorentzForm (r i) (r k) =
        (r i).2 0 * (r k).2 0 + (r i).2 1 * (r k).2 1 - (r i).1 * (r k).1 := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have heq : (M * J * Mᵀ) i k = lorentzForm (r i) (r k) := by linarith
    rw [heq]
    fin_cases i <;> fin_cases k <;> simp [r, J, hxx, he₁, he₂, he₁₂, he₂₁, hxe₁, hxe₂, he₁x, he₂x]
  have hJJ : J * J = 1 := by ext i k; fin_cases i <;> fin_cases k <;> simp [J]
  have hleft : (J * Mᵀ * J) * M = 1 := mul_eq_one_comm.mp <| by
    calc M * (J * Mᵀ * J) = (M * J * Mᵀ) * J := by simp [Matrix.mul_assoc]
      _ = J * J := by rw [hMJM]
      _ = 1 := hJJ
  have hMTJM : Mᵀ * J * M = J := by
    calc Mᵀ * J * M = (J * J) * (Mᵀ * J * M) := by rw [hJJ, Matrix.one_mul]
      _ = J * ((J * Mᵀ * J) * M) := by simp [Matrix.mul_assoc]
      _ = J := by rw [hleft, Matrix.mul_one]
  let u : Fin 3 → ℝ := ![v.1, v.2 0, v.2 1]
  let w : Fin 3 → ℝ := (M * J).mulVec u
  have hw_apply : ∀ i : Fin 3, w i = lorentzForm (r i) v := fun i ↦ by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [w, M, J, u, mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply]; ring
  have hJT : Jᵀ = J := by simp [J]
  have hvec : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ), A.mulVec z = vecMul z Aᵀ :=
    fun A z ↦ by ext i; simp [mulVec, vecMul, dotProduct, mul_comm]
  have hquad : dotProduct w (J.mulVec w) = dotProduct u (J.mulVec u) := by
    have hmat : (M * J)ᵀ * J * (M * J) = J := by
      calc (M * J)ᵀ * J * (M * J) = J * (Mᵀ * J * M) * J := by
            rw [transpose_mul, hJT]; simp [Matrix.mul_assoc]
        _ = J * (J * J) := by rw [hMTJM, Matrix.mul_assoc]
        _ = J := by rw [hJJ, Matrix.mul_one]
    change dotProduct ((M * J).mulVec u) (J.mulVec ((M * J).mulVec u)) = _
    calc dotProduct ((M * J).mulVec u) (J.mulVec ((M * J).mulVec u))
        = dotProduct (vecMul u (M * J)ᵀ) (J.mulVec ((M * J).mulVec u)) := by rw [hvec (M * J) u]
      _ = dotProduct u ((M * J)ᵀ.mulVec (J.mulVec ((M * J).mulVec u))) :=
            (dotProduct_mulVec u (M * J)ᵀ _).symm
      _ = dotProduct u (((M * J)ᵀ * J * (M * J)).mulVec u) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct u (J.mulVec u) := by rw [hmat]
  have hL : dotProduct w (J.mulVec w) =
      -(lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) v ^ 2) +
        lorentzForm e₁ v ^ 2 + lorentzForm e₂ v ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, mulVec, J, hw_apply, r]; ring
  have hR : dotProduct u (J.mulVec u) = lorentzForm v v := by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [dotProduct, Fin.sum_univ_three, mulVec, J, u]; ring
  linarith

/-- Step 3(b) (`main.tex` line 695, Figure 5): if `n_j, n_k` meet at `x ∈ hyperboloid ℝ²` at angle
`θ ∈ (0, π)` with `Irrational (θ / π)` and `x ∉ hyperboloidGeodesic n_i`, alternating Lorentz
reflections produce a reflected geodesic disjoint (ultraparallel) from `n_i`. -/
theorem exists_ultraparallel_spacelikeAltSeq_of_irrational_angle
    {x : hyperboloid (EuclideanSpace ℝ (Fin 2))}
    {n_j n_k n_i : ℝ × EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hj : IsSpacelikeUnit n_j) (hk : IsSpacelikeUnit n_k) (hi : IsSpacelikeUnit n_i)
    (hxj : x ∈ hyperboloidGeodesic n_j) (hxk : x ∈ hyperboloidGeodesic n_k)
    (hxi : x ∉ hyperboloidGeodesic n_i)
    (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) (hcos : lorentzForm n_j n_k = Real.cos θ)
    (hirr : Irrational (θ / Real.pi)) :
    ∃ m : ℕ,
      (1 < |lorentzForm (spacelikeAltSeq n_j n_k m) n_i| ∧
        hyperboloidGeodesic (spacelikeAltSeq n_j n_k m) ∩ hyperboloidGeodesic n_i = ∅) ∨
      (1 < |lorentzForm (spacelikeAltSeq n_k n_j m) n_i| ∧
        hyperboloidGeodesic (spacelikeAltSeq n_k n_j m) ∩ hyperboloidGeodesic n_i = ∅) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  let e₁ := n_j
  let e₂ := (Real.sin θ)⁻¹ • (n_k - Real.cos θ • n_j)
  have he₁ : lorentzForm e₁ e₁ = 1 := isSpacelikeUnit_iff.mp hj
  have he₁₂ : lorentzForm e₁ e₂ = 0 := by
    simp only [e₁, e₂, map_smul, map_sub, smul_eq_mul, isSpacelikeUnit_iff.mp hj, hcos]; ring
  have he₂ : lorentzForm e₂ e₂ = 1 := by
    simp only [e₂, map_smul, map_sub, sub_apply, smul_apply, smul_eq_mul,
      isSpacelikeUnit_iff.mp hj, isSpacelikeUnit_iff.mp hk, hcos]
    rw [lorentzForm_comm n_k n_j, hcos]
    have hsq := Real.sin_sq_add_cos_sq θ; field_simp [hsin.ne']; nlinarith
  have hxe₁ : lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) e₁ = 0 :=
    mem_hyperboloidGeodesic.mp hxj
  have hxe₂ : lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) e₂ = 0 := by
    simp only [e₂, map_smul, map_sub, smul_eq_mul, mem_hyperboloidGeodesic.mp hxj,
      mem_hyperboloidGeodesic.mp hxk]; ring
  have hpars := lorentz_orthonormal_parseval he₁ he₂ he₁₂ hxe₁ hxe₂ (v := n_i)
  rw [isSpacelikeUnit_iff.mp hi] at hpars
  have hx_ne : lorentzForm (x : ℝ × EuclideanSpace ℝ (Fin 2)) n_i ≠ 0 := by
    simpa [mem_hyperboloidGeodesic] using hxi
  let A := lorentzForm e₁ n_i
  let B := lorentzForm e₂ n_i
  have hAB_gt : 1 < A ^ 2 + B ^ 2 := by nlinarith [sq_pos_of_ne_zero hx_ne]
  let R := Real.sqrt (A ^ 2 + B ^ 2)
  have hR_gt : 1 < R := by simpa using Real.sqrt_lt_sqrt (by norm_num) hAB_gt
  have hR_pos : 0 < R := by linarith
  have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by linarith)
  have hAR_le : |A / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg B])
  let φ : ℝ := if 0 ≤ B then Real.arccos (A / R) else -Real.arccos (A / R)
  have hcosφ : R * Real.cos φ = lorentzForm e₁ n_i := by
    have hc : Real.cos φ = A / R := by
      dsimp only [φ]; split_ifs <;>
        simp [Real.cos_arccos (neg_le_of_abs_le hAR_le) (le_of_abs_le hAR_le)]
    rw [hc, mul_div_cancel₀ _ hR_pos.ne']
  have hsinφ : R * Real.sin φ = lorentzForm e₂ n_i := by
    have hs_abs : Real.sin (Real.arccos (A / R)) = |B| / R := by
      rw [Real.sin_arccos, show 1 - (A / R) ^ 2 = (B / R) ^ 2 by
        field_simp [hR_pos.ne']; linarith, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hR_pos]
    dsimp only [φ]; split_ifs with hB
    · rw [hs_abs, abs_of_nonneg hB, mul_div_cancel₀ _ hR_pos.ne']
    · rw [Real.sin_neg, hs_abs, abs_of_neg (not_le.mp hB)]; field_simp [hR_pos.ne']; rfl
  have hpair_angle : ∀ α : ℝ,
      lorentzForm (geodesicNormalAtAngle e₁ e₂ α) n_i = R * Real.cos (α - φ) := fun α ↦ by
    rw [geodesicNormalAtAngle_def, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Real.cos_sub, ← hcosφ, ← hsinφ]; ring
  obtain ⟨n, hn⟩ := exists_int_abs_cos_mul_sub_one_lt hirr φ (div_pos (sub_pos.mpr hR_gt) hR_pos)
  have hgt_one : 1 < |R * Real.cos ((n : ℝ) * θ - φ)| := by
    have hcos_gt : 1 / R < Real.cos ((n : ℝ) * θ - φ) := by
      have hlow := neg_lt_of_abs_lt hn
      have : 1 - (R - 1) / R = 1 / R := by field_simp [hR_pos.ne']; ring
      linarith
    exact lt_of_lt_of_le (by
      calc (1 : ℝ) = R * (1 / R) := by field_simp [hR_pos.ne']
        _ < R * Real.cos ((n : ℝ) * θ - φ) := mul_lt_mul_of_pos_left hcos_gt hR_pos)
      (le_abs_self _)
  have hnj_eq : n_j = geodesicNormalAtAngle e₁ e₂ 0 := by simp [geodesicNormalAtAngle_def, e₁]
  have hnk_eq : n_k = geodesicNormalAtAngle e₁ e₂ θ := by
    rw [geodesicNormalAtAngle_def]
    simp only [e₁, e₂, smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; abel
  rcases le_or_gt 0 n with hn0 | hn0
  · refine ⟨n.toNat, Or.inl ?_⟩
    have hm_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    have hseq : spacelikeAltSeq n_j n_k n.toNat =
        ((-1 : ℝ) ^ (n.toNat / 2)) • geodesicNormalAtAngle e₁ e₂ ((n : ℝ) * θ) := by
      have h0 := spacelikeAltSeq_geodesicNormalAtAngle he₁ he₂ he₁₂ 0 θ n.toNat
      rw [zero_add, zero_add, ← hnj_eq, ← hnk_eq, hm_cast] at h0; exact h0
    have hultra : 1 < |lorentzForm (spacelikeAltSeq n_j n_k n.toNat) n_i| := by
      rw [hseq, map_smul, smul_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, hpair_angle]; exact hgt_one
    exact ⟨hultra, disjoint_hyperboloidGeodesic_of_one_lt_abs_lorentzForm
      (isSpacelikeUnit_spacelikeAltSeq hj hk _) hi hultra⟩
  · refine ⟨(1 - n).toNat, Or.inr ?_⟩
    have hm_cast : θ + (((1 - n).toNat : ℕ) : ℝ) * (-θ) = (n : ℝ) * θ := by
      have h1 : (((1 - n).toNat : ℕ) : ℝ) = 1 - (n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [h1]; ring
    have hseq : spacelikeAltSeq n_k n_j (1 - n).toNat =
        ((-1 : ℝ) ^ ((1 - n).toNat / 2)) • geodesicNormalAtAngle e₁ e₂ ((n : ℝ) * θ) := by
      have h0 := spacelikeAltSeq_geodesicNormalAtAngle he₁ he₂ he₁₂ θ (-θ) (1 - n).toNat
      rw [add_neg_cancel, ← hnj_eq, ← hnk_eq, hm_cast] at h0; exact h0
    have hultra : 1 < |lorentzForm (spacelikeAltSeq n_k n_j (1 - n).toNat) n_i| := by
      rw [hseq, map_smul, smul_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, hpair_angle]; exact hgt_one
    exact ⟨hultra, disjoint_hyperboloidGeodesic_of_one_lt_abs_lorentzForm
      (isSpacelikeUnit_spacelikeAltSeq hk hj _) hi hultra⟩

private lemma two_cos_mul_two_cos_eq_add_cos (θ₁ θ₂ : ℝ) :
    2 * Real.cos θ₁ * (2 * Real.cos θ₂) =
      2 * Real.cos (θ₁ - θ₂) + 2 * Real.cos (θ₁ + θ₂) := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Step 3(c), Equation (4) (`main.tex` lines 713--717):
`2 cos θ₁ · 2 cos θ₂ + 2 cos θ₃ = 2 cos φ ↔ cos φ - cos(θ₁ - θ₂) - cos(θ₁ + θ₂) - cos θ₃ = 0`. -/
theorem acyclic_angle_mutation_iff_eq_zero (θ₁ θ₂ θ₃ φ : ℝ) :
    2 * Real.cos θ₁ * (2 * Real.cos θ₂) + 2 * Real.cos θ₃ = 2 * Real.cos φ ↔
      Real.cos φ - Real.cos (θ₁ - θ₂) - Real.cos (θ₁ + θ₂) - Real.cos θ₃ = 0 := by
  rw [two_cos_mul_two_cos_eq_add_cos]; constructor <;> intro h <;> linarith

/-- Cyclic signed angle reduction to Equation (4) (`main.tex` lines 710, 718). -/
theorem cyclic_angle_mutation_exists_eq_zero {θ₁ θ₂ θ₃ φ : ℝ}
    (h : |(|2 * Real.cos θ₁ * (2 * Real.cos θ₂)| - |2 * Real.cos θ₃|)| = |2 * Real.cos φ|) :
    ∃ θ₁' ∈ ({θ₁, Real.pi - θ₁} : Set ℝ), ∃ θ₃' ∈ ({θ₃, Real.pi - θ₃} : Set ℝ),
      ∃ φ' ∈ ({φ, Real.pi - φ} : Set ℝ),
        Real.cos φ' - Real.cos (θ₁' - θ₂) - Real.cos (θ₁' + θ₂) - Real.cos θ₃' = 0 := by
  set A := 2 * Real.cos θ₁ * (2 * Real.cos θ₂)
  set B := 2 * Real.cos θ₃
  set C := 2 * Real.cos φ
  obtain hC | hC := abs_eq_abs.mp h.symm
  · rcases abs_cases A with ⟨hA, _⟩ | ⟨hA, _⟩ <;> rcases abs_cases B with ⟨hB, _⟩ | ⟨hB, _⟩
    · refine ⟨θ₁, by simp, Real.pi - θ₃, by simp, φ, by simp, ?_⟩
      rw [Real.cos_pi_sub]; rw [hA, hB] at hC
      linarith [two_cos_mul_two_cos_eq_add_cos θ₁ θ₂]
    · refine ⟨θ₁, by simp, θ₃, by simp, φ, by simp, ?_⟩
      rw [hA, hB] at hC; linarith [two_cos_mul_two_cos_eq_add_cos θ₁ θ₂]
    · refine ⟨Real.pi - θ₁, by simp, Real.pi - θ₃, by simp, φ, by simp, ?_⟩
      have hp := two_cos_mul_two_cos_eq_add_cos (Real.pi - θ₁) θ₂
      rw [Real.cos_pi_sub] at hp; rw [Real.cos_pi_sub]; rw [hA, hB] at hC; linarith
    · refine ⟨Real.pi - θ₁, by simp, θ₃, by simp, φ, by simp, ?_⟩
      have hp := two_cos_mul_two_cos_eq_add_cos (Real.pi - θ₁) θ₂
      rw [Real.cos_pi_sub] at hp; rw [hA, hB] at hC; linarith
  · rcases abs_cases A with ⟨hA, _⟩ | ⟨hA, _⟩ <;> rcases abs_cases B with ⟨hB, _⟩ | ⟨hB, _⟩
    · refine ⟨θ₁, by simp, Real.pi - θ₃, by simp, Real.pi - φ, by simp, ?_⟩
      rw [Real.cos_pi_sub, Real.cos_pi_sub]; rw [hA, hB] at hC
      linarith [two_cos_mul_two_cos_eq_add_cos θ₁ θ₂]
    · refine ⟨θ₁, by simp, θ₃, by simp, Real.pi - φ, by simp, ?_⟩
      rw [Real.cos_pi_sub]; rw [hA, hB] at hC; linarith [two_cos_mul_two_cos_eq_add_cos θ₁ θ₂]
    · refine ⟨Real.pi - θ₁, by simp, Real.pi - θ₃, by simp, Real.pi - φ, by simp, ?_⟩
      have hp := two_cos_mul_two_cos_eq_add_cos (Real.pi - θ₁) θ₂
      rw [Real.cos_pi_sub] at hp; rw [Real.cos_pi_sub, Real.cos_pi_sub]
      rw [hA, hB] at hC; linarith
    · refine ⟨Real.pi - θ₁, by simp, θ₃, by simp, Real.pi - φ, by simp, ?_⟩
      have hp := two_cos_mul_two_cos_eq_add_cos (Real.pi - θ₁) θ₂
      rw [Real.cos_pi_sub] at hp; rw [Real.cos_pi_sub]; rw [hA, hB] at hC; linarith

end IrrationalRotationAndAngleIdentity

end Papers.arxiv_2505_16955
