module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.MultiOperatorScaling
public import Papers.arxiv_2510_25379.SingleOperatorUniform

/-!
# Multi-Operator DeepMNO Realizations, Shared-Domain Variants, and AC Counterexample

Formalizes the `DeepMNO` (`Definition 3.3`) scaling realization (`exists_deepMNO_scaling_approx`),
the shared-input-domain `DeepMNO` variant (`exists_mno_scaling_approx_shared_domain`, `Remark 3.19`,
Tables 3–4 Cases IV & II), and the Axiom-of-Choice selection counterexample
(`rem_mnoScalingLaws_ac_counterexample`, `Remark 3.19`, L1396–1398) from Weihs–Sun–Zhang–Schaeffer
(`arXiv:2510.25379v1`), under standard Lean axioms. For Cases III & I (varying input domains
`U^{(α)}`), see `Papers.«arxiv-2510.25379».MultiOperatorDomainVariants`. For the orthonormal-basis
scaling rates (`Remark 3.18`), see `Papers.«arxiv-2510.25379».MultiOperatorRates`.

## Main declarations

- `exists_deepMNO_scaling_approx` (`Definition 3.3` & `Remark 3.19`, Table 4 Case IV).
- `exists_mno_scaling_approx_shared_domain` (`Remark 3.19`, Tables 3–4 Case II).
- `rem_mnoScalingLaws_ac_counterexample` (`Remark 3.19`, L1396–1398 AC selection erratum).
-/

public section

namespace Papers.arxiv_2510_25379

open MeasureTheory NeuralNetwork Set

/-! ### Section 1: Private Scaling and Error-Combination Helpers -/

private lemma ceil_max_le'' {k : ℕ} (hk2 : k ≤ 2) {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((max k ⌈A / ε⌉₊ : ℕ) : ℝ) ≤ (A + 1) * ε⁻¹ := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hceil : (⌈A / ε⌉₊ : ℝ) ≤ A * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity : 0 ≤ A / ε)).le
  push_cast
  exact max_le (le_trans (Nat.cast_le.mpr hk2) (by nlinarith only [hA, hinv2])) (by linarith)

private lemma weighted_sum_approx_err'' {M : ℕ} (hM : 1 ≤ M) {target err : ℝ}
    {f g w : Fin M → ℝ} (hw : ∀ i, |w i| ≤ 1) (h1 : |target - ∑ i, f i * w i| ≤ err / 2)
    (h2 : ∀ i, |f i - g i| ≤ err / (2 * (M : ℝ))) : |target - ∑ i, g i * w i| ≤ err := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsum : |∑ i, f i * w i - ∑ i, g i * w i| ≤ err / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (f i * w i - g i * w i)| ≤ ∑ i, |(f i - g i) * w i| := by
          simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin M, (err / (2 * (M : ℝ))) * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (h2 i) (hw i) (abs_nonneg _)
            (le_trans (abs_nonneg _) (h2 i))
      _ = err / 2 := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  linarith [h1, abs_sub_le target (∑ i, f i * w i) (∑ i, g i * w i)]

private lemma hypercube_mono' {d : ℕ} {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    hypercube d γ₁ ⊆ hypercube d γ₂ := fun _ hx ↦
  mem_hypercube_iff.mpr fun i ↦ by
    have ⟨hlo, hhi⟩ := (mem_hypercube_iff.mp hx) i
    exact ⟨by linarith, by linarith⟩

private lemma sum_altTrunk_mul_l_eq {d_U d_V n_cW n_cU M : ℕ}
    (G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (u_k : Fin n_cU → EuclideanSpace ℝ (Fin d_U) → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d_V))
    (τ : Fin M → EuclideanSpace ℝ (Fin d_V) → ℝ)
    (b : Fin n_cU → EuclideanSpace ℝ (Fin n_cW) → ℝ)
    (l_val : ℝ) (z : EuclideanSpace ℝ (Fin n_cW)) (x : EuclideanSpace ℝ (Fin d_V)) :
    (∑ k : Fin n_cU, l_val * b k z * altTrunk G u_k v τ k x) =
      ∑ ℓ : Fin M, ∑ k : Fin n_cU, G (u_k k) (v ℓ) * l_val * b k z * τ ℓ x := by
  calc (∑ k : Fin n_cU, l_val * b k z * altTrunk G u_k v τ k x)
      = l_val * ∑ k : Fin n_cU, b k z * altTrunk G u_k v τ k x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = l_val * ∑ ℓ : Fin M, ∑ k : Fin n_cU, G (u_k k) (v ℓ) * b k z * τ ℓ x := by
        rw [sum_mul_altTrunk_eq]
    _ = ∑ ℓ : Fin M, ∑ k : Fin n_cU, G (u_k k) (v ℓ) * l_val * b k z * τ ℓ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mno_w_discretize_step {d_W : ℕ} {γ_W β_W L_W L_fW : ℝ}
    (hγ_W : 0 < γ_W) (hβ_W : 0 < β_W) (hL_W : 0 < L_W) (hLfW : 0 < L_fW)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W) :
    ∃ C'' C_L3 C_K3 C_κ3 : ℝ, 0 < C'' ∧ 0 < C_L3 ∧ 0 < C_K3 ∧ 0 < C_κ3 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∀ {n_cW : ℕ} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)), (∀ m, y m ∈ hypercube d_W γ_W) →
          (∀ α_x ∈ hypercube d_W γ_W,
            ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ((1 / (4 * L_fW * L_W)) * ε)) →
          let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊; let ε₁ := ε / (2 * (P : ℝ) ^ n_cW)
          1 ≤ P ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧
            ∃ (L_3 K_3 : ℕ) (κ_3 : ℝ) (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
              (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ),
              (P : ℝ) ≤ (2 * C'' * Real.sqrt n_cW + 1) * ε⁻¹ ∧ (L_3 : ℝ) ≤ C_L3 * ((n_cW : ℝ) ^ 2 *
                (Real.log n_cW + Real.log (ε⁻¹))) ∧ (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 *
                (Real.log n_cW + Real.log (ε⁻¹))) ∧ κ_3 ≤ C_κ3 * (n_cW : ℝ) ^
                ((n_cW : ℝ) / 2 + 1) * ε ^ (-(n_cW : ℝ) - 1) ∧
              InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
              (∀ p z, 0 ≤ l p z ∧ l p z ≤ 1) ∧ (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧
              ∀ f : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ,
                (∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
                  |f α₁ - f α₂| ≤ L_fW * supCubeDist d_W γ_W α₁ α₂) →
                ∀ α ∈ W, |f α - ∑ p, f (α_p p) * l p (sampleAtCenters y α)| ≤ ε / 2 := by
  obtain ⟨C''_2, C_L3_0, C_K3_0, C_κ3_0, hC''2, hCL3, hCK3, hCκ3, hW_approx⟩ :=
    exists_functional_scaling_approx hβ_W (mul_pos two_pos hLfW)
  set C'' : ℝ := C''_2 / 2
  have hC'' : 0 < C'' := by dsimp [C'']; positivity
  refine ⟨C'', C_L3_0, C_K3_0, C_κ3_0, hC'', hCL3, hCK3, hCκ3, ?_⟩
  intro ε hε hε_half n_cW y hy_mem hy_cov P ε₁
  have hP1 : 1 ≤ P := le_trans (by decide) (le_max_left 2 _)
  have hP_pow1 : (1 : ℝ) ≤ (P : ℝ) ^ n_cW := one_le_pow₀ (by exact_mod_cast hP1)
  have hε₁_pos : 0 < ε₁ := by change 0 < ε / (2 * (P : ℝ) ^ n_cW); positivity
  have hε₁_half : ε₁ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by
    change ε ≤ 1 / 2 * (2 * (P : ℝ) ^ n_cW); linarith)
  let P' := max 2 ⌈C''_2 * Real.sqrt n_cW / ε⌉₊
  have hPP' : P = P' := by
    change max 2 ⌈2 * (C''_2 / 2) * Real.sqrt n_cW / ε⌉₊ = max 2 ⌈C''_2 * Real.sqrt n_cW / ε⌉₊
    rw [show 2 * (C''_2 / 2) * Real.sqrt n_cW / ε = C''_2 * Real.sqrt n_cW / ε by ring]
  obtain ⟨L_3, K_3, κ_3, l', α_p', hL3', hK3', hκ3', hl_class', hl_bdd', _, hαp', hfW_appr'⟩ :=
    hW_approx hγ_W hL_W hε hε_half y hy_mem fun α_x hα ↦ by
      obtain ⟨m, hm⟩ := hy_cov α_x hα; exact ⟨m, by convert hm using 2; ring⟩
  have hP_le : (P : ℝ) ≤ (2 * C'' * Real.sqrt n_cW + 1) * ε⁻¹ := by
    change ((max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊ : ℕ) : ℝ) ≤ _
    exact ceil_max_le'' le_rfl (by positivity) hε hε_half
  let eP : Fin (P ^ n_cW) ≃ Fin (P' ^ n_cW) := Fin.castOrderIso (congrArg (· ^ n_cW) hPP')
  refine ⟨hP1, hε₁_pos, hε₁_half, L_3, K_3, κ_3, fun p ↦ l' (eP p), fun p ↦ α_p' (eP p),
    hP_le, hL3'.trans_eq (by ring), hK3'.trans_eq (by ring), hκ3', ?_,
    fun p z ↦ hl_bdd' (eP p) z, fun p ↦ hαp' (eP p), ?_⟩
  · rw [inReluClass_iff]; exact fun p ↦ (inReluClass_iff.mp hl_class') (eP p)
  · intro f hf α hα; rw [Equiv.sum_comp eP fun p' ↦ f (α_p' p') * l' p' (sampleAtCenters y α)]
    have h2 := hfW_appr' hW (fun w ↦ 2 * f w) (fun w₁ hw₁ w₂ hw₂ ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf w₁ hw₁ w₂ hw₂) zero_le_two) α hα
    have hpull : 2 * f α - ∑ p', 2 * f (α_p' p') * l' p' (sampleAtCenters y α) =
        2 * (f α - ∑ p', f (α_p' p') * l' p' (sampleAtCenters y α)) := by
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, abs_mul, abs_of_pos two_pos] at h2; linarith

private lemma mno_variant_combine {d_W d_U d_V n_cW P : ℕ}
    {γ_W γ_V_eval β_W_ball L_G r_G ε : ℝ} (hγ_W : 0 < γ_W) (hγ_V_eval : 0 < γ_V_eval)
    (hL_G : 0 < L_G) (hr_G : 1 ≤ r_G) (hP1 : 1 ≤ P) (hε : 0 < ε)
    {U_eval : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    {V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    {γ_V L_V β_V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ}
    (hγ_V_le : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W_ball, γ_V_eval ≤ γ_V α')
    (hV : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W_ball,
      IsLipschitzBoundedSet d_V (γ_V α') (L_V α') (β_V α') (V α'))
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      EuclideanSpace ℝ (Fin d_V) → ℝ}
    (hG_V : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W_ball, ∀ u ∈ U_eval, G α' u ∈ V α')
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W_ball, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W_ball,
      ∀ u ∈ U_eval,
        supCubeDist d_V γ_V_eval (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W))
    (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
    (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ)
    (hl_abs : ∀ p, ∀ α ∈ W, |l p (sampleAtCenters y α)| ≤ 1)
    (hfW_appr : ∀ f : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ,
      (∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W_ball, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W_ball,
        |f α₁ - f α₂| ≤ (L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)) * supCubeDist d_W γ_W α₁ α₂) →
      ∀ α ∈ W, |f α - ∑ p, f (α_p p) * l p (sampleAtCenters y α)| ≤ ε / 2)
    (approx : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin d_U) → ℝ) → EuclideanSpace ℝ (Fin d_V) → ℝ)
    (happrox : ∀ p, ∀ u ∈ U_eval, ∀ x ∈ hypercube d_V γ_V_eval,
      |G (α_p p) u x - approx p u x| ≤ ε / (2 * (P : ℝ) ^ n_cW)) :
    (∀ α ∈ W, ∀ u ∈ U_eval, supCubeDist d_V γ_V_eval (G α u)
        (fun x ↦ ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x) ≤ ε ∧
      ∀ x ∈ hypercube d_V γ_V_eval,
        |G α u x - ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x| ≤ ε) ∧
    sSup (Set.range fun q : W × U_eval × hypercube d_V γ_V_eval ↦ |G q.1.1 q.2.1.1 q.2.2.1 -
      ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y q.1.1) * approx p q.2.1.1 q.2.2.1|) ≤ ε := by
  have hpt : ∀ α ∈ W, ∀ u ∈ U_eval, ∀ x ∈ hypercube d_V γ_V_eval,
      |G α u x - ∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x| ≤ ε := by
    intro α hα u hu x hx
    have hstep1 : |G α u x - ∑ p, G (α_p p) u x * l p (sampleAtCenters y α)| ≤ ε / 2 := by
      refine hfW_appr (fun α' ↦ G α' u x) (fun α₁ h₁ α₂ h₂ ↦ ?_) α hα
      have hbdd : ∀ y' ∈ hypercube d_V γ_V_eval, |G α₁ u y' - G α₂ u y'| ≤ β_V α₁ + β_V α₂ := by
        intro y' hy'
        have hb1 := (isLipschitzBoundedSet_iff.mp (hV α₁ h₁)).2 (G α₁ u) (hG_V α₁ h₁ u hu) y'
          (hypercube_mono' (hγ_V_le α₁ h₁) hy')
        have hb2 := (isLipschitzBoundedSet_iff.mp (hV α₂ h₂)).2 (G α₂ u) (hG_V α₂ h₂ u hu) y'
          (hypercube_mono' (hγ_V_le α₂ h₂) hy')
        exact (abs_sub _ _).trans (by linarith only [hb1, hb2])
      calc |G α₁ u x - G α₂ u x|
          ≤ supCubeDist d_V γ_V_eval (G α₁ u) (G α₂ u) := le_supCubeDist hbdd hx
        _ ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂ := hG_lip α₁ h₁ α₂ h₂ u hu
        _ ≤ L_G * (((2 * γ_W) ^ d_W) ^ (1 / r_G) * supCubeDist d_W γ_W α₁ α₂) :=
            mul_le_mul_of_nonneg_left (lpCubeDist_le_meas_mul_supCubeDist hγ_W.le hr_G h₁ h₂)
              hL_G.le
        _ = _ := by ring
    rw [show (∑ p : Fin (P ^ n_cW), l p (sampleAtCenters y α) * approx p u x) =
        ∑ p : Fin (P ^ n_cW), approx p u x * l p (sampleAtCenters y α) from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact weighted_sum_approx_err'' (Nat.one_le_pow n_cW P hP1) (fun p ↦ hl_abs p α hα) hstep1
      fun p ↦ by simpa only [Nat.cast_pow] using happrox p u hu x hx
  exact ⟨fun α hα u hu ↦ ⟨supCubeDist_le hγ_V_eval.le (hpt α hα u hu), hpt α hα u hu⟩,
    Real.sSup_le (by rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact hpt α.1 α.2 u.1 u.2 x.1 x.2) hε.le⟩

/-! ### Section 2: DeepMNO Realizations and Shared-Domain Variant (Tables 3–4 Cases IV & II) -/

/-- DeepMNO (`Definition 3.3`) realization of the multiple-operator ReLU scaling law
(`Theorem 3.16` and `Remark 3.19`, Table 4 Case IV: shared `U` and shared `V`). -/
theorem exists_deepMNO_scaling_approx {d_W d_U d_V : ℕ} (hd_V : 1 ≤ d_V)
    {γ_W γ_U γ_V β_W β_U β_V L_W L_U L_V L_G L_calG r_G r_calG : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_W : 0 < L_W) (hL_U : 0 < L_U) (hL_V : 0 < L_V)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W β_W, (∀ u ∈ BoundedCubeBall d_U γ_U β_U, G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ C_V C_δ C' C_ζ C'' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 C_L3 C_K3 C_κ3 : ℝ,
      0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_ζ ∧ 0 < C'' ∧ 0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧
      0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧ 0 < C_L3 ∧ 0 < C_K3 ∧ 0 < C_κ3 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let ζ := C_ζ * ε
        ∀ {n_cW : ℕ} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)), (∀ m, y m ∈ hypercube d_W γ_W) →
          (∀ α_x ∈ hypercube d_W γ_W, ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ζ) →
          let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊
          let M_P := 2 * C'' * Real.sqrt n_cW + 1; let M_N := 2 * C_V * Real.sqrt d_V + 1
          let N := max 2 ⌈4 * C_V * Real.sqrt d_V * (P : ℝ) ^ n_cW / ε⌉₊
          let δ := C_δ * ε ^ ((d_V + 1) * (n_cW + 1)) / (M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1))
          ∀ {n_cU : ℕ} (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
            (∀ u_x ∈ hypercube d_U γ_U, ∃ m : Fin n_cU, u_x ∈ Metric.ball (c m) δ) →
            let H := max 2 ⌈4 * C' * Real.sqrt n_cU * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V / ε⌉₊
            ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
              (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin n_cU) → ℝ)
              (u_k : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin d_U) → ℝ)
              (L_3 K_3 : ℕ) (κ_3 : ℝ) (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
              (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ) (net : DeepMNO n_cW n_cU d_V),
              net.P = P ^ n_cW ∧ (∀ p : Fin net.P, net.H p = H ^ n_cU) ∧
              (∀ (h : net.P = P ^ n_cW) p, net.l (Fin.cast h.symm p) = l p) ∧
              (P : ℝ) ≤ M_P * ε⁻¹ ∧
              (L_3 : ℝ) ≤ C_L3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
                (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
                (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              κ_3 ≤ C_κ3 * (n_cW : ℝ) ^ ((n_cW : ℝ) / 2 + 1) *
                ε ^ (-(n_cW : ℝ) - 1) ∧
              InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 net.l ∧
              (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧
              (N : ℝ) ≤ M_N * (2 * M_P ^ n_cW) * ε ^ (-(n_cW : ℝ) - 1) ∧
              (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) *
                Real.log (ε⁻¹) + (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) ∧
              (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) *
                Real.log (ε⁻¹) + (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) ∧
              κ_1 ≤ C_κ1 * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * (2 * M_P ^ n_cW) ^ ((d_V : ℝ) + 1) *
                ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧ InReluClass (hypercube d_V γ_V) L_1
                (2 * d_V) K_1 κ_1 1 τ ∧ (∀ (p : Fin net.P) (k : Fin (net.H p)),
                InLinearCombReluClass (N ^ d_V) (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1
                  (net.τ p k)) ∧
              (H : ℝ) ≤ (2 * C' * M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1) + 1) * Real.sqrt n_cU *
                ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧
              (L_2 : ℝ) ≤ C_L2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) ∧
              (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) ∧
              κ_2 ≤ C_κ2 * (n_cU : ℝ) ^ ((n_cU : ℝ) / 2 + 1) * (2 * M_N ^ d_V) ^ ((n_cU : ℝ) + 1) *
                (2 * M_P ^ n_cW) ^ (((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1)) *
                ε ^ (-((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧
              InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
              (∀ p : Fin net.P, InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1
                (net.b p)) ∧
              (∀ (p₁ p₂ : Fin net.P) (k₁ : Fin (net.H p₁)) (k₂ : Fin (net.H p₂)),
                (k₁ : ℕ) = (k₂ : ℕ) → net.b p₁ k₁ = net.b p₂ k₂) ∧
              (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
              (∀ αVec uVec x, net.eval αVec uVec x = ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU),
                ∑ ℓ : Fin (N ^ d_V), G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p αVec * b k uVec * τ ℓ x) ∧
              (∀ α ∈ W, ∀ u ∈ U, supCubeDist d_V γ_V (G α u)
                  (fun x ↦ net.eval (sampleAtCenters y α) (sampleAtCenters c u) x) ≤ ε ∧
                ∀ x ∈ hypercube d_V γ_V,
                  |G α u x - net.eval (sampleAtCenters y α) (sampleAtCenters c u) x| ≤ ε) ∧
              sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦ |G q.1.1 q.2.1.1 q.2.2.1 -
                net.eval (sampleAtCenters y q.1.1) (sampleAtCenters c q.2.1.1) q.2.2.1|) ≤ ε := by
  obtain ⟨C_V, C_δ, C', C_ζ, C'', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, C_L3, C_K3, C_κ3,
    hCV, hCδ, hC', hCζ, hC'', hCL1, hCK1, hCκ1, hCL2, hCK2, hCκ2, hCL3, hCK3, hCκ3, hmain⟩ :=
    exists_multiple_operator_scaling_approx hd_V hγ_W hγ_U hγ_V hβ_W hβ_U
      hL_W hL_U hL_V hL_G hL_calG hr_G hr_calG hW hU hV hG_range hG_lip
  refine ⟨C_V, C_δ, C', C_ζ, C'', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2, C_L3, C_K3, C_κ3,
    hCV, hCδ, hC', hCζ, hC'', hCL1, hCK1, hCκ1, hCL2, hCK2, hCκ2, hCL3, hCK3, hCκ3, ?_⟩
  intro ε hε hε_half ζ n_cW y hy_mem hy_cov P M_P M_N N δ n_cU c hc_mem hc_cov H
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p, hP, hL3, hK3, hκ3,
    hl_class, _, _, hαp, hN, hL1, hK1, hκ1, hτ_class, _, _, hH, hL2, hK2, hκ2, hb_class, _, _, huk,
    happr, hsup⟩ := hmain hε hε_half y hy_mem hy_cov c hc_mem hc_cov
  let net : DeepMNO n_cW n_cU d_V := ⟨P ^ n_cW, fun _ ↦ H ^ n_cU, l, fun _ ↦ b,
    fun p k ↦ altTrunk (G (α_p p)) u_k (uniformGridPoint d_V γ_V N) τ k⟩
  have heval : ∀ αVec uVec x, net.eval αVec uVec x = ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU),
      ∑ ℓ : Fin (N ^ d_V), G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
        l p αVec * b k uVec * τ ℓ x := fun αVec uVec x ↦ by
    rw [DeepMNO.eval_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_altTrunk_mul_l_eq, Finset.sum_comm]
  refine ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p, net, rfl, fun _ ↦ rfl,
    fun _ _ ↦ rfl, hP, hL3, hK3, hκ3, hl_class, hαp, hN, hL1, hK1, hκ1, hτ_class,
    fun p k ↦ altTrunk_mem_inLinearCombReluClass hτ_class k, hH, hL2, hK2, hκ2, hb_class,
    fun _ ↦ hb_class, fun _ _ k₁ k₂ hk ↦ by cases Fin.ext hk; rfl, huk, heval,
    by simpa only [heval] using happr, by simpa only [heval] using hsup⟩

/-- Remark 3.19, Tables 3–4, Case II (shared input domain `U`, distinct ranges `V^{(α)}`):
realizes shared `(c, H, b_k, u_k)` and `p`-dependent `(N^{(p)}, τ_{pℓ})` as a `DeepMNO`. -/
theorem exists_mno_scaling_approx_shared_domain {d_W d_U d_V : ℕ}
    (hd_V : 1 ≤ d_V)
    {γ_W γ_U β_W β_U L_W L_U L_G r_G γ_V_eval γ_V_sup L_V_sup L_fU_sup : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_W : 0 < L_W) (hL_U : 0 < L_U) (hL_G : 0 < L_G) (hr_G : 1 ≤ r_G) (hγ_V_eval : 0 < γ_V_eval)
    (hγ_V_sup : 0 < γ_V_sup) (hL_V_sup : 0 < L_V_sup) (hLfU_sup : 0 < L_fU_sup)
    {γ_V β_V L_V L_calG r_calG : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ}
    (hγ_V : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, γ_V_eval ≤ γ_V α' ∧ γ_V α' ≤ γ_V_sup)
    (hL_V : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < L_V α' ∧ L_V α' ≤ L_V_sup)
    (hL_calG : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < L_calG α')
    (hr_calG : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 1 ≤ r_calG α')
    (hLfU_bdd : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      L_calG α' * ((2 * γ_U) ^ d_U) ^ (1 / r_calG α') ≤ L_fU_sup)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      IsLipschitzBoundedSet d_V (γ_V α') (L_V α') (β_V α') (V α'))
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α' ∈ BoundedCubeBall d_W γ_W β_W,
      (∀ u ∈ BoundedCubeBall d_U γ_U β_U, G α' u ∈ V α') ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V (γ_V α') (G α' u₁) (G α' u₂) ≤
          L_calG α' * lpCubeDist d_U γ_U (r_calG α') u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V_eval (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ (C_V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ) (C_V_sup C_δ C' C_ζ C'' C_L1 C_K1 : ℝ)
      (C_κ1 : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ) (C_L2 C_K2 C_κ2 C_L3 C_K3 C_κ3 : ℝ),
      (∀ α' ∈ BoundedCubeBall d_W γ_W β_W, 0 < C_V α' ∧ C_V α' ≤ C_V_sup ∧ 0 < C_κ1 α') ∧
      0 < C_V_sup ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_ζ ∧ 0 < C'' ∧ 0 < C_L1 ∧ 0 < C_K1 ∧
      0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧ 0 < C_L3 ∧ 0 < C_K3 ∧ 0 < C_κ3 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let ζ := C_ζ * ε
        ∀ {n_cW : ℕ} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)), (∀ m, y m ∈ hypercube d_W γ_W) →
          (∀ α_x ∈ hypercube d_W γ_W, ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ζ) →
          let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊; let ε₁ := ε / (2 * (P : ℝ) ^ n_cW)
          let N_sup := max 2 ⌈2 * C_V_sup * Real.sqrt d_V / ε₁⌉₊; let δ := C_δ * ε₁ ^ (d_V + 1)
          ∀ {n_cU : ℕ} (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U)), (∀ m, c m ∈ hypercube d_U γ_U) →
            (∀ u_x ∈ hypercube d_U γ_U, ∃ m : Fin n_cU, u_x ∈ Metric.ball (c m) δ) →
            let H := max 2 ⌈2 * C' * Real.sqrt n_cU * (N_sup : ℝ) ^ d_V / ε₁⌉₊
            ∃ (N : Fin (P ^ n_cW) → ℕ) (L_1 K_1 : Fin (P ^ n_cW) → ℕ) (κ_1 : Fin (P ^ n_cW) → ℝ)
              (τ : ∀ p : Fin (P ^ n_cW), Fin (N p ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
              (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin n_cU) → ℝ)
              (u_k : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin d_U) → ℝ) (L_3 K_3 : ℕ) (κ_3 : ℝ)
              (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
              (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ) (net : DeepMNO n_cW n_cU d_V),
              net.P = P ^ n_cW ∧ (∀ p : Fin net.P, net.H p = H ^ n_cU) ∧
              (∀ (h : net.P = P ^ n_cW) p, net.l (Fin.cast h.symm p) = l p) ∧
              (P : ℝ) ≤ (2 * C'' * Real.sqrt n_cW + 1) * ε⁻¹ ∧
              (L_3 : ℝ) ≤ C_L3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
                (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
                (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              κ_3 ≤ C_κ3 * (n_cW : ℝ) ^ ((n_cW : ℝ) / 2 + 1) *
                ε ^ (-(n_cW : ℝ) - 1) ∧ InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3
                1 net.l ∧ (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧ (∀ p, N p ≤ N_sup) ∧
              (N_sup : ℝ) ≤ (2 * C_V_sup * Real.sqrt d_V + 1) * ε₁⁻¹ ∧
              (∀ p, (L_1 p : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 *
                Real.log (ε₁⁻¹))) ∧ (∀ p, (K_1 p : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
                (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹))) ∧ (∀ p, κ_1 p ≤ C_κ1 (α_p p) * (d_V : ℝ) ^
                ((d_V : ℝ) / 2 + 1) * ε₁ ^ (-(d_V : ℝ) - 1)) ∧ (∀ p, InReluClass (hypercube d_V
                (γ_V (α_p p))) (L_1 p) (2 * d_V) (K_1 p) (κ_1 p) 1 (τ p)) ∧
              (∀ (h : net.P = P ^ n_cW) (p : Fin (P ^ n_cW)) (k : Fin (net.H (Fin.cast h.symm p))),
                InLinearCombReluClass (N p ^ d_V) (hypercube d_V (γ_V (α_p p)))
                  (L_1 p) (2 * d_V) (K_1 p) (κ_1 p) 1 (net.τ (Fin.cast h.symm p) k)) ∧
              (H : ℝ) ≤ (2 * C' * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V + 1) * Real.sqrt n_cU *
                ε₁ ^ (-(d_V : ℝ) - 1) ∧
              (L_2 : ℝ) ≤ C_L2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
                (n_cU : ℝ) ^ 2 * Real.log (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V)) ∧
              (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
                (n_cU : ℝ) ^ 2 * Real.log (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V)) ∧
              κ_2 ≤ C_κ2 * (n_cU : ℝ) ^ ((n_cU : ℝ) / 2 + 1) *
                (2 * (2 * C_V_sup * Real.sqrt d_V + 1) ^ d_V) ^ ((n_cU : ℝ) + 1) *
                ε₁ ^ (-((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1)) ∧
              InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
              (∀ p : Fin net.P, InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1
                (net.b p)) ∧
              (∀ (p₁ p₂ : Fin net.P) (k₁ : Fin (net.H p₁)) (k₂ : Fin (net.H p₂)),
                (k₁ : ℕ) = (k₂ : ℕ) → net.b p₁ k₁ = net.b p₂ k₂) ∧
              (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
              (∀ αVec uVec x, net.eval αVec uVec x = ∑ p : Fin (P ^ n_cW), ∑ ℓ : Fin (N p ^ d_V),
                ∑ k : Fin (H ^ n_cU),
                  G (α_p p) (u_k k) (uniformGridPoint d_V (γ_V (α_p p)) (N p) ℓ) *
                    l p αVec * b k uVec * τ p ℓ x) ∧
              (∀ α ∈ W, ∀ u ∈ U, supCubeDist d_V γ_V_eval (G α u)
                  (fun x ↦ net.eval (sampleAtCenters y α) (sampleAtCenters c u) x) ≤ ε ∧
                ∀ x ∈ hypercube d_V γ_V_eval,
                  |G α u x - net.eval (sampleAtCenters y α) (sampleAtCenters c u) x| ≤ ε) ∧
              sSup (Set.range fun q : W × U × hypercube d_V γ_V_eval ↦ |G q.1.1 q.2.1.1 q.2.2.1 -
                net.eval (sampleAtCenters y q.1.1) (sampleAtCenters c q.2.1.1) q.2.2.1|) ≤ ε := by
  classical
  let J := BoundedCubeBall d_W γ_W β_W; set L_fW : ℝ := L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)
  have hLfW : 0 < L_fW := by positivity
  obtain ⟨C'', C_L3, C_K3, C_κ3, hC'', hCL3, hCK3, hCκ3, hW_disc⟩ :=
    mno_w_discretize_step hγ_W hβ_W hL_W hLfW hW
  obtain ⟨C_V', C_V_sup, C_δ, C', C_L1, C_K1, C_κ1', C_L2, C_K2, C_κ2,
    hCV_bdd', hCV_sup, hCδ, hC', hCL1, hCK1, hCL2, hCK2, hCκ2, hU_op⟩ :=
    exists_uniform_operator_approx_same_domain (J := J) hd_V hγ_U hβ_U hL_U hγ_V_sup hL_V_sup
      hLfU_sup (fun j ↦ lt_of_lt_of_le hγ_V_eval (hγ_V j.1 j.2).1)
      (fun j ↦ (hL_V j.1 j.2).1) (fun j ↦ hL_calG j.1 j.2) (fun j ↦ hr_calG j.1 j.2)
      (fun j ↦ (hγ_V j.1 j.2).2) (fun j ↦ (hL_V j.1 j.2).2) (fun j ↦ hLfU_bdd j.1 j.2) hU
      (fun j ↦ hV j.1 j.2) (fun j u hu ↦ (hG_range j.1 j.2).1 u hu)
      (fun j u₁ hu₁ u₂ hu₂ ↦ (hG_range j.1 j.2).2 u₁ hu₁ u₂ hu₂)
  let C_V : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ :=
    fun α' ↦ if h : α' ∈ J then C_V' ⟨α', h⟩ else C_V_sup
  let C_κ1 : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ :=
    fun α' ↦ if h : α' ∈ J then C_κ1' ⟨α', h⟩ else 1
  refine ⟨C_V, C_V_sup, C_δ, C', 1 / (4 * L_fW * L_W), C'', C_L1, C_K1, C_κ1, C_L2, C_K2, C_κ2,
    C_L3, C_K3, C_κ3, fun α' hα' ↦ by
      dsimp only [C_V, C_κ1]
      rw [dite_eq_left_of_eq_true (eq_true hα'), dite_eq_left_of_eq_true (eq_true hα')]
      exact hCV_bdd' ⟨α', hα'⟩,
    hCV_sup, hCδ, hC', by positivity, hC'', hCL1, hCK1, hCL2, hCK2, hCκ2, hCL3, hCK3, hCκ3, ?_⟩
  intro ε hε hε_half ζ n_cW y hy_mem hy_cov P ε₁ N_sup δ n_cU c hc_mem hc_cov H
  obtain ⟨hP1, hε₁_pos, hε₁_half, L_3, K_3, κ_3, l, α_p, hP_le, hL3', hK3', hκ3', hl_class,
    hl_bdd, hαp, hfW_appr⟩ := hW_disc hε hε_half y hy_mem hy_cov
  obtain ⟨L_1', K_1', κ_1', τ', L_2, K_2, κ_2, b, u_k, hN_bdd', hN_sup_le, hL1', hK1', hκ1',
    hτ_class', _, _, hH_le, hL2', hK2', hκ2', hb_class, _, _, huk, happr', _⟩ :=
    hU_op hε₁_pos hε₁_half c hc_mem hc_cov
  let j_p : Fin (P ^ n_cW) → J := fun p ↦ ⟨α_p p, hαp p⟩
  let N' : Fin (P ^ n_cW) → ℕ := fun p ↦ max 2 ⌈2 * C_V' (j_p p) * Real.sqrt d_V / ε₁⌉₊
  let net : DeepMNO n_cW n_cU d_V := ⟨P ^ n_cW, fun _ ↦ H ^ n_cU, l, fun _ ↦ b,
    fun p k ↦ altTrunk (G (α_p p)) u_k (uniformGridPoint d_V (γ_V (α_p p)) (N' p)) (τ' (j_p p)) k⟩
  have heval : ∀ αVec uVec x, net.eval αVec uVec x = ∑ p : Fin (P ^ n_cW), ∑ ℓ : Fin (N' p ^ d_V),
      ∑ k : Fin (H ^ n_cU), G (α_p p) (u_k k) (uniformGridPoint d_V (γ_V (α_p p)) (N' p) ℓ) *
        l p αVec * b k uVec * τ' (j_p p) ℓ x := fun αVec uVec x ↦ by
    rw [DeepMNO.eval_apply]; exact Finset.sum_congr rfl fun p _ ↦
      sum_altTrunk_mul_l_eq (G (α_p p)) u_k _ (τ' (j_p p)) b (l p αVec) uVec x
  have hcomb := mno_variant_combine (U_eval := U) hγ_W hγ_V_eval hL_G hr_G hP1 hε
    (fun α' hα' ↦ (hγ_V α' hα').1) hV
    (fun α' hα' u hu ↦ (hG_range α' hα').1 u (subset_boundedCubeBall_of_isLipschitzBoundedSet
      hL_U.le hU hu)) (fun α₁ h₁ α₂ h₂ u hu ↦ hG_lip α₁ h₁ α₂ h₂ u
      (subset_boundedCubeBall_of_isLipschitzBoundedSet hL_U.le hU hu)) y l α_p
    (fun p α _ ↦ abs_le.mpr ⟨by linarith [(hl_bdd p (sampleAtCenters y α)).1],
      (hl_bdd p (sampleAtCenters y α)).2⟩) hfW_appr
    (fun p u x ↦ ∑ k : Fin (H ^ n_cU), b k (sampleAtCenters c u) * net.τ p k x)
    (fun p u hu x hx ↦ by
      rw [sum_mul_altTrunk_eq]
      exact ((happr' (j_p p) u hu).2 x (hypercube_mono' (hγ_V (α_p p) (hαp p)).1 hx)).trans_eq
        (by change ε / (2 * (P : ℝ) ^ n_cW) = _; ring))
  have hCκ1_eq : ∀ p, C_κ1 (α_p p) = C_κ1' (j_p p) := fun p ↦ by
    dsimp only [C_κ1]; rw [dite_eq_left_of_eq_true (eq_true (hαp p))]
  have hsum_net : ∀ αVec uVec x,
      (∑ p : Fin (P ^ n_cW), l p αVec * ∑ k : Fin (H ^ n_cU), b k uVec * net.τ p k x) =
        net.eval αVec uVec x := fun αVec uVec x ↦ by
    rw [DeepMNO.eval_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [net]; ring
  refine ⟨N', fun p ↦ L_1' (j_p p), fun p ↦ K_1' (j_p p), fun p ↦ κ_1' (j_p p), fun p ↦ τ' (j_p p),
    L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p, net, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hP_le,
    hL3'.trans_eq (by ring), hK3'.trans_eq (by ring), hκ3', hl_class, hαp,
    fun p ↦ hN_bdd' (j_p p), hN_sup_le, fun p ↦ hL1' (j_p p),
    fun p ↦ hK1' (j_p p), fun p ↦ (hκ1' (j_p p)).trans_eq (by rw [hCκ1_eq p]),
    fun p ↦ hτ_class' (j_p p), fun h p k ↦ by
      have : h = rfl := Subsingleton.elim _ _; subst this
      exact altTrunk_mem_inLinearCombReluClass (hτ_class' (j_p p)) k,
    hH_le, hL2', hK2', hκ2', hb_class, fun _ ↦ hb_class,
    fun _ _ k₁ k₂ hk ↦ by cases Fin.ext hk; rfl,
    huk, heval, fun α hα u hu ↦ ?_, ?_⟩
  · have h1 := hcomb.1 α hα u hu
    refine ⟨h1.1.trans_eq' (congrArg _ (funext fun x ↦ hsum_net _ _ x)),
      fun x hx ↦ (h1.2 x hx).trans_eq' (by rw [hsum_net])⟩
  · exact hcomb.2.trans_eq' (by
      congr 1; ext r; simp only [Set.mem_range, Prod.exists, Subtype.exists]
      constructor <;> rintro ⟨α, hα, u, hu, x, hx, rfl⟩ <;>
        exact ⟨α, hα, u, hu, x, hx, by rw [hsum_net]⟩)

/-! ### Section 3: Remark 3.19 Axiom-of-Choice Selection Counterexample -/

private lemma continuous_inScalarReluClass {d L p K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {κ R : ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : InScalarReluClass Ω L p K κ R q) :
    Continuous q := by
  rw [inScalarReluClass_def] at hq; obtain ⟨Φ, hin, hout, heval, _⟩ := hq
  exact (funext heval) ▸ Φ.continuous_realizeEuclidScalar continuous_relu hin hout

/-- Counterexample refuting the Axiom-of-Choice selection step in `Remark 3.19` (`L1396–1398` of
`arXiv:2510.25379v1`) under all standing paper assumptions (`d = 1`, `γ = β = L = 1`). -/
theorem rem_mnoScalingLaws_ac_counterexample :
    let W : Set (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      {f | (∀ x ∈ hypercube 1 1, ∀ y ∈ hypercube 1 1, |f x - f y| ≤ 1 * ‖x - y‖) ∧
        ∀ x ∈ hypercube 1 1, |f x| ≤ 1}
    let G : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) →
        (EuclideanSpace ℝ (Fin 1) → ℝ) := fun _ u _ ↦ (1 / 2 : ℝ) * ∫ y in hypercube 1 1, u y
    let u_sel : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      fun α _ ↦ if 0 < α 0 then 1 else -1
    let x_sel : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let f : (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ := fun α ↦ G α (u_sel α) (x_sel α)
    IsLipschitzBoundedSet 1 1 1 1 W ∧
    (∀ α ∈ BoundedCubeBall 1 1 1, (∀ u ∈ BoundedCubeBall 1 1 1, G α u ∈ W) ∧
      ∀ r : ℝ, 1 ≤ r → ∀ u₁ ∈ BoundedCubeBall 1 1 1, ∀ u₂ ∈ BoundedCubeBall 1 1 1,
        supCubeDist 1 1 (G α u₁) (G α u₂) ≤ 1 * lpCubeDist 1 1 r u₁ u₂) ∧
    (∀ α₁ ∈ BoundedCubeBall 1 1 1, ∀ α₂ ∈ BoundedCubeBall 1 1 1, ∀ u ∈ BoundedCubeBall 1 1 1,
      ∀ r : ℝ, 1 ≤ r → supCubeDist 1 1 (G α₁ u) (G α₂ u) ≤ 1 * lpCubeDist 1 1 r α₁ α₂) ∧
    (∀ α, u_sel α ∈ W ∧ x_sel α ∈ hypercube 1 1) ∧
    (∀ L : ℝ, ∃ α₁ ∈ W, ∃ α₂ ∈ W, L * supCubeDist 1 1 α₁ α₂ < |f α₁ - f α₂|) ∧
    (∀ r : ℝ, 1 ≤ r → ∀ L : ℝ, ∃ α₁ ∈ W, ∃ α₂ ∈ W, L * lpCubeDist 1 1 r α₁ α₂ < |f α₁ - f α₂|) ∧
    (∀ {n_cW M L p K : ℕ} {κ R : ℝ} (y : Fin n_cW → EuclideanSpace ℝ (Fin 1))
      (α_p : Fin M → (EuclideanSpace ℝ (Fin 1) → ℝ))
      (l : Fin M → (EuclideanSpace ℝ (Fin n_cW) → ℝ)),
      InReluClass (hypercube n_cW 1) L p K κ R l →
      ∃ α ∈ W, 1 / 2 < |f α - ∑ m : Fin M, f (α_p m) * l m (sampleAtCenters y α)|) := by
  intro W G u_sel x_sel f
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.restrict volume (hypercube 1 1)
  have hμ_univ : μ Set.univ = ENNReal.ofReal 2 := by
    rw [Measure.restrict_apply_univ, volume_hypercube_eq 1 zero_le_one]; norm_num
  have hμ_real : μ.real Set.univ = 2 := by
    rw [Measure.real, hμ_univ, ENNReal.toReal_ofReal (by norm_num)]
  have : IsFiniteMeasure μ := ⟨hμ_univ.symm ▸ ENNReal.ofReal_lt_top⟩
  have hW : IsLipschitzBoundedSet 1 1 1 1 W :=
    isLipschitzBoundedSet_iff.mpr ⟨fun _ h ↦ h.1, fun _ h ↦ h.2⟩
  have hInt : ∀ {u : EuclideanSpace ℝ (Fin 1) → ℝ}, u ∈ BoundedCubeBall 1 1 1 → Integrable u μ :=
    fun {u} hu ↦ Integrable.of_bound (mem_boundedCubeBall_iff.mp hu).1 1
      (ae_restrict_of_forall_mem (isCompact_hypercube 1 1).isClosed.measurableSet fun x hx ↦ by
        simpa [Real.norm_eq_abs] using (mem_boundedCubeBall_iff.mp hu).2 x hx)
  have hG_W : ∀ α ∈ BoundedCubeBall 1 1 1, ∀ u ∈ BoundedCubeBall 1 1 1, G α u ∈ W := fun _ _ u hu ↦
    ⟨fun _ _ _ _ ↦ by simp [G], fun _ _ ↦ by
      have h1 : |∫ y in hypercube 1 1, u y| ≤ 2 := calc
        |∫ y in hypercube 1 1, u y| = ‖∫ y, u y ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖u y‖ ∂μ := norm_integral_le_integral_norm u
        _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono_ae (hInt hu).norm (integrable_const 1)
            (ae_restrict_of_forall_mem (isCompact_hypercube 1 1).isClosed.measurableSet
              fun y hy ↦ by
                simpa [Real.norm_eq_abs] using (mem_boundedCubeBall_iff.mp hu).2 y hy)
        _ = 2 := by rw [integral_const, smul_eq_mul, hμ_real, mul_one]
      dsimp only [G]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith⟩
  have hlp_nonneg : ∀ (u₁ u₂ : EuclideanSpace ℝ (Fin 1) → ℝ) (r : ℝ),
      0 ≤ lpCubeDist 1 1 r u₁ u₂ := fun _ _ _ ↦ by rw [lpCubeDist_def]; exact ENNReal.toReal_nonneg
  have hG_lip_u : ∀ α ∈ BoundedCubeBall 1 1 1, ∀ r : ℝ, 1 ≤ r →
      ∀ u₁ ∈ BoundedCubeBall 1 1 1, ∀ u₂ ∈ BoundedCubeBall 1 1 1,
        supCubeDist 1 1 (G α u₁) (G α u₂) ≤ 1 * lpCubeDist 1 1 r u₁ u₂ := by
    intro α _ r hr u₁ hu₁ u₂ hu₂; refine supCubeDist_le zero_le_one fun x _ ↦ ?_
    have hint_sub : Integrable (fun y ↦ u₁ y - u₂ y) μ := (hInt hu₁).sub (hInt hu₂)
    have hint_norm : ∫ y, ‖u₁ y - u₂ y‖ ∂μ = (eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ).toReal := by
      have hof : ENNReal.ofReal (∫ y, ‖u₁ y - u₂ y‖ ∂μ) = eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · simp_rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
          exact ofReal_integral_eq_lintegral_ofReal
            (by simp_rw [← Real.norm_eq_abs]; exact hint_sub.norm)
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        · exact hint_sub.aestronglyMeasurable
      have htr := congrArg ENNReal.toReal hof
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
    have hμ_rpow :
        (μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal ≤ 2 := by
      rw [hμ_univ, ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal (by linarith : 0 ≤ r),
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (sub_le_self _ (by positivity))).trans_eq (Real.rpow_one 2)
    have hae2 : ∀ᵐ y ∂μ, ‖u₁ y - u₂ y‖ ≤ (2 : ℝ) :=
      ae_restrict_of_forall_mem (isCompact_hypercube 1 1).isClosed.measurableSet fun y hy ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_sub (u₁ y) (u₂ y), (mem_boundedCubeBall_iff.mp hu₁).2 y hy,
          (mem_boundedCubeBall_iff.mp hu₂).2 y hy]
    have heLp_r_top : eLpNorm (fun y ↦ u₁ y - u₂ y) (ENNReal.ofReal r) μ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (hμ_univ ▸ ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top)
        (eLpNorm_le_of_ae_bound
          ((mem_boundedCubeBall_iff.mp hu₁).1.sub (mem_boundedCubeBall_iff.mp hu₂).1) hae2)
    have hμ_rpow_top :
        μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by
        rw [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal (by linarith : 0 ≤ r)]
        exact sub_nonneg.mpr (div_le_one_of_le₀ hr (by linarith))) (hμ_univ ▸ ENNReal.ofReal_ne_top)
    have hholder : (eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ).toReal ≤ 2 * lpCubeDist 1 1 r u₁ u₂ := calc
      (eLpNorm (fun y ↦ u₁ y - u₂ y) 1 μ).toReal
          ≤ (eLpNorm (fun y ↦ u₁ y - u₂ y) (ENNReal.ofReal r) μ *
              μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top heLp_r_top hμ_rpow_top)
              (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
                (by simpa using ENNReal.ofReal_le_ofReal hr) hint_sub.aestronglyMeasurable)
      _ = lpCubeDist 1 1 r u₁ u₂ *
            (μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal := by
          rw [ENNReal.toReal_mul, ← lpCubeDist_def]
      _ ≤ 2 * lpCubeDist 1 1 r u₁ u₂ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hμ_rpow (hlp_nonneg _ _ _)
    have hsub : |G α u₁ x - G α u₂ x| ≤ (1 / 2) * ∫ y, ‖u₁ y - u₂ y‖ ∂μ := by
      dsimp only [G]; rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← integral_sub (hInt hu₁) (hInt hu₂)]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
        (norm_integral_le_integral_norm _)) (by norm_num)
    linarith [hsub, hint_norm, hholder]
  have hconst_W : ∀ c : ℝ, |c| ≤ 1 → (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) ∈ W := fun c hc ↦
    ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ hc⟩
  have hf_val : ∀ α, f α = if 0 < α 0 then 1 else -1 := fun α ↦ by
    dsimp only [f, G, u_sel]; rw [integral_const, smul_eq_mul, hμ_real]; split_ifs <;> ring
  have hδ_step : ∀ L : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ L * (2 * δ) ≤ 1 := fun L ↦ by
    refine ⟨min (1 / 2) (1 / (2 * max L 1 + 1)),
      lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    calc L * (2 * min (1 / 2) (1 / (2 * max L 1 + 1)))
        ≤ max L 1 * (2 * (1 / (2 * max L 1 + 1))) :=
          mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
            (by positivity) (by positivity)
      _ = (2 * max L 1) / (2 * max L 1 + 1) := by ring
      _ ≤ 1 := div_le_one_of_le₀ (by linarith [le_max_right L 1]) (by positivity)
  refine ⟨hW, fun α hα ↦ ⟨hG_W α hα, hG_lip_u α hα⟩, fun α₁ _ α₂ _ u _ r _ ↦
      supCubeDist_le zero_le_one fun x _ ↦ by
        dsimp [G]; simp only [sub_self, abs_zero]
        exact mul_nonneg zero_le_one (hlp_nonneg _ _ _),
    fun α ↦ ⟨hconst_W _ (by split_ifs <;> norm_num), mem_hypercube_iff.mpr fun _ ↦ by simp [x_sel]⟩,
    fun L ↦ ?_, fun r hr L ↦ ?_, fun {n_cW M L p K κ R} y α_p l hl_class ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ_le, hLδ⟩ := hδ_step L
    refine ⟨fun _ ↦ 0, hconst_W 0 (by norm_num), fun _ ↦ δ,
      hconst_W δ (by rw [abs_of_pos hδ_pos]; linarith), ?_⟩
    have hsup := supCubeDist_le (u₁ := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (u₂ := fun _ ↦ δ) zero_le_one fun _ _ ↦ by
        simp only [zero_sub, abs_neg, abs_of_pos hδ_pos]; rfl
    have hf0 : f (fun _ ↦ 0) = -1 := by simpa using hf_val (fun _ ↦ 0)
    have hfδ : f (fun _ ↦ δ) = 1 := by simpa [hδ_pos] using hf_val (fun _ ↦ δ)
    rw [hf0, hfδ]
    have hLsup : L * supCubeDist 1 1 (fun _ ↦ (0 : ℝ)) (fun _ ↦ δ) ≤ 1 := by
      rcases le_total L 0 with hL | hL
      · exact (mul_nonpos_of_nonpos_of_nonneg hL (supCubeDist_nonneg _ _)).trans zero_le_one
      · exact (mul_le_mul_of_nonneg_left hsup hL).trans (by nlinarith only [hLδ, hδ_pos, hL])
    linarith only [hLsup, (by norm_num : (1 : ℝ) < |-1 - 1|)]
  · obtain ⟨δ, hδ_pos, hδ_le, hLδ⟩ := hδ_step L
    refine ⟨fun _ ↦ 0, hconst_W 0 (by norm_num), fun _ ↦ δ,
      hconst_W δ (by rw [abs_of_pos hδ_pos]; linarith), ?_⟩
    have hsup : supCubeDist 1 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (fun _ ↦ δ) ≤ δ :=
      supCubeDist_le zero_le_one fun _ _ ↦ by
        simp only [zero_sub, abs_neg, abs_of_pos hδ_pos]; rfl
    have hlp :
        lpCubeDist 1 1 r (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (fun _ ↦ δ) ≤ 2 * δ := by
      have h1 := lpCubeDist_le_meas_mul_supCubeDist zero_le_one hr
        (subset_boundedCubeBall_of_isLipschitzBoundedSet zero_le_one hW (hconst_W 0 (by norm_num)))
        (subset_boundedCubeBall_of_isLipschitzBoundedSet zero_le_one hW
          (hconst_W δ (by rw [abs_of_pos hδ_pos]; linarith)))
      have h2 : ((2 * 1 : ℝ) ^ 1) ^ (1 / r) ≤ 2 := by
        rw [mul_one, pow_one]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (div_le_one_of_le₀ hr (by linarith))).trans_eq (Real.rpow_one 2)
      nlinarith only [h1, h2, hsup, supCubeDist_nonneg (γ := 1)
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (fun _ ↦ δ)]
    have hf0 : f (fun _ ↦ 0) = -1 := by simpa using hf_val (fun _ ↦ 0)
    have hfδ : f (fun _ ↦ δ) = 1 := by simpa [hδ_pos] using hf_val (fun _ ↦ δ)
    rw [hf0, hfδ]
    rcases le_total L 0 with hL | hL
    · have : L * lpCubeDist 1 1 r (fun _ ↦ (0 : ℝ)) (fun _ ↦ δ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hL (hlp_nonneg _ _ _)
      linarith only [this, (by norm_num : (0 : ℝ) < |-1 - 1|)]
    · have : L * lpCubeDist 1 1 r (fun _ ↦ (0 : ℝ)) (fun _ ↦ δ) ≤ L * (2 * δ) :=
        mul_le_mul_of_nonneg_left hlp hL
      linarith only [this, hLδ, (by norm_num : (1 : ℝ) < |-1 - 1|)]
  · let g : ℝ → ℝ := fun t ↦ ∑ m : Fin M, f (α_p m) * l m (WithLp.toLp 2 fun _ ↦ t)
    have hg : Continuous g := by
      have hsum : ∀ S : Finset (Fin M),
          Continuous fun t ↦ ∑ m ∈ S, f (α_p m) * l m (WithLp.toLp 2 fun _ ↦ t) := by
        intro S; induction S using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | cons m s _ ih =>
            simp only [Finset.sum_cons]
            exact (continuous_const.mul ((continuous_inScalarReluClass
              ((inReluClass_iff.mp hl_class) m)).comp ((PiLp.continuous_toLp 2
              (fun _ : Fin n_cW ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)))).add ih
      exact hsum Finset.univ
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (1 / 2) (by norm_num)
    let δ := min (1 : ℝ) (η / 2); have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hη)
    have hg_close : |g δ - g 0| < 1 / 2 := by
      have hdist : dist δ 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; linarith [min_le_right (1 : ℝ) (η / 2)]
      simpa [Real.dist_eq] using hη_ball hdist
    have hsamp : ∀ t, sampleAtCenters y (fun _ : EuclideanSpace ℝ (Fin 1) ↦ t) =
        WithLp.toLp 2 fun _ ↦ t := fun _ ↦ by ext _; simp [sampleAtCenters_apply]
    by_contra hnot; push Not at hnot
    have h0 := hnot (fun _ ↦ 0) (hconst_W 0 (by norm_num))
    have hδ := hnot (fun _ ↦ δ) (hconst_W δ (by rw [abs_of_pos hδ_pos]; exact min_le_left _ _))
    dsimp only [f] at h0 hδ
    rw [hsamp 0] at h0; rw [hsamp δ] at hδ
    have hf0 : G (fun _ ↦ 0) (u_sel fun _ ↦ 0) (x_sel fun _ ↦ 0) = -1 := by
      simpa [f] using hf_val (fun _ ↦ 0)
    have hfδ : G (fun _ ↦ δ) (u_sel fun _ ↦ δ) (x_sel fun _ ↦ δ) = 1 := by
      simpa [f, hδ_pos] using hf_val (fun _ ↦ δ)
    rw [hf0] at h0; rw [hfδ] at hδ
    have hg0 : ∑ m : Fin M, G (α_p m) (u_sel (α_p m)) (x_sel (α_p m)) *
        l m (WithLp.toLp 2 fun _ ↦ 0) = g 0 := rfl
    have hgδ : ∑ m : Fin M, G (α_p m) (u_sel (α_p m)) (x_sel (α_p m)) *
        l m (WithLp.toLp 2 fun _ ↦ δ) = g δ := rfl
    rw [hg0] at h0; rw [hgδ] at hδ
    linarith [abs_le.mp h0, abs_le.mp hδ, abs_lt.mp hg_close]

end Papers.arxiv_2510_25379
