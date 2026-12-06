module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.Floquet

/-!
# Floquet Transform and Direct-Integral Fiberwise Operators

Appendix A and Appendix B of Rui Han and Moises Gomez Solis, *On the Ballistic Transport for
limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`):
- The Floquet Hilbert space $\mathcal{H}_q \cong \bigoplus_{k=0}^{q-1} L^2(\mathbb{T}; \mathbb{C})$
  with normalized Haar measure on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`FloquetSpace`).
- The unitary Floquet transform $\mathcal{F}_q : \ell^2(\mathbb{Z}) \xrightarrow{\sim}
  \mathcal{H}_q$ sending $(\mathcal{F}_q \phi)_k(\theta) = \sum_{p \in \mathbb{Z}} \phi_{k+pq}
  e^{-2\pi i p \theta}$ (`floquetTransform`).
- Direct-integral fiberwise multiplication operators $\int^\oplus_{[0,1)} M(\theta)\,d\theta$ on
  $\mathcal{H}_q$ (`fiberwiseOp`, `floquetConjugate`), their operator-norm bound, self-adjointness,
  algebraic composition, and the Hilbert–Schmidt $\ell^1(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ bound
  $\|(\mathcal{F}_q^{-1} (\int^\oplus M(\theta)\,d\theta) \mathcal{F}_q)\phi\|_{\ell^2}^2 \le
  \|\phi\|_{\ell^1}^2 \int_0^1 \|M(\theta)\|_{HS}^2\,d\theta$.
- Exact Floquet intertwining (`jacobiOperator_eq_floquetConjugate`,
  `momentumOperator_eq_floquetConjugate`) for $q$-periodic Jacobi operators $\mathfrak{J}_{a,b}$
  and momentum operators $A_a$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Appendix A:
  `FloquetSpace`, `floquetTransform`, `jacobiOperator_eq_floquetConjugate`.
- Appendix B:
  `floquetConjugate` under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Floquet Hilbert Space $\mathcal{H}_q$ and Unitary Transform $\mathcal{F}_q$ -/

/-- Normalized Haar measure on the unit circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
abbrev torusHaar : Measure (AddCircle (1 : ℝ)) :=
  @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩

/-- The Floquet Hilbert space $\mathcal{H}_q \cong L^2(\mathbb{T}; \mathbb{C}^q)$ realized as
the $\ell^2$-direct sum of $q$ copies of $L^2(\mathbb{T}, d\theta)$. -/
@[nolint defsWithUnderscore]
abbrev FloquetSpace (q : ℕ) : Type :=
  PiLp 2 (fun _ : Fin q ↦ Lp ℂ 2 torusHaar)

/-- Euclidean-division bijection $\mathrm{Fin}\, q \times \mathbb{Z} \simeq \mathbb{Z}$ given by
$(k, p) \mapsto k + p q$. -/
@[nolint defsWithUnderscore]
def periodModEquiv {q : ℕ} (hq : 0 < q) : Fin q × ℤ ≃ ℤ where
  toFun kp := (kp.1.1 : ℤ) + kp.2 * (q : ℤ)
  invFun n :=
    (⟨(n % (q : ℤ)).toNat, by
      have hnonneg : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hq.ne')
      have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hq)
      omega⟩,
     n / (q : ℤ))
  left_inv := fun ⟨k, p⟩ ↦ by
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hk_mod : ((k.1 : ℤ) + p * (q : ℤ)) % (q : ℤ) = (k.1 : ℤ) := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hk_div : ((k.1 : ℤ) + p * (q : ℤ)) / (q : ℤ) = p := by
      rw [Int.add_mul_ediv_right _ _ hq0, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    ext
    · simp [hk_mod]
    · simp [hk_div]
  right_inv n := by
    have hnonneg : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hq.ne')
    simp only [Int.toNat_of_nonneg hnonneg]
    linarith [Int.emod_add_mul_ediv n (q : ℤ)]

@[simp]
lemma periodModEquiv_apply {q : ℕ} (hq : 0 < q) (kp : Fin q × ℤ) :
    periodModEquiv hq kp = (kp.1.1 : ℤ) + kp.2 * (q : ℤ) := by rfl

/-- Square-summability of the $k$-th periodic slice $m \mapsto \phi_{k - mq}$. -/
lemma memℓp_slice_of_L2Z {q : ℕ} (hq : 0 < q) (ϕ : L2Z) (k : Fin q) :
    Memℓp (fun m : ℤ ↦ ϕ ((k.1 : ℤ) - m * (q : ℤ))) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hϕ2 : Summable (fun n : ℤ ↦ ‖ϕ n‖ ^ (2 : ℝ)) :=
    ϕ.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  let emb : ℤ ↪ ℤ :=
    ⟨fun m ↦ (k.1 : ℤ) - m * (q : ℤ), fun m₁ m₂ h ↦ by
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      have hmul : m₁ * (q : ℤ) = m₂ * (q : ℤ) := by linarith
      exact mul_right_cancel₀ hq0 hmul⟩
  exact hϕ2.comp_injective emb.injective

/-- The $k$-th slice sequence $m \mapsto \phi_{k - m q} \in \ell^2(\mathbb{Z})$ whose Fourier
series on $\mathbb{T}$ is $\sum_{p \in \mathbb{Z}} \phi_{k + pq} e^{-2\pi i p \theta}$. -/
@[nolint defsWithUnderscore]
def floquetSlice {q : ℕ} (hq : 0 < q) (ϕ : L2Z) (k : Fin q) : L2Z :=
  ⟨fun m : ℤ ↦ ϕ ((k.1 : ℤ) - m * (q : ℤ)), memℓp_slice_of_L2Z hq ϕ k⟩

@[simp]
lemma floquetSlice_apply {q : ℕ} (hq : 0 < q) (ϕ : L2Z) (k : Fin q) (m : ℤ) :
    floquetSlice hq ϕ k m = ϕ ((k.1 : ℤ) - m * (q : ℤ)) := by rfl

private lemma sum_norm_floquetSlice_sq {q : ℕ} (hq : 0 < q) (ϕ : L2Z) :
    ∑ k : Fin q, ‖floquetSlice hq ϕ k‖ ^ 2 = ‖ϕ‖ ^ 2 := by
  have hnorm_sq (ψ : L2Z) : ‖ψ‖ ^ 2 = ∑' n : ℤ, ‖ψ n‖ ^ 2 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hnn : 0 ≤ ∑' n : ℤ, ‖ψ n‖ ^ (2 : ℝ) := tsum_nonneg fun _ ↦ by positivity
    rw [ENNReal.toReal_ofNat, ← Real.rpow_two, ← Real.rpow_mul hnn,
      (by norm_num : (1 / (2 : ℝ)) * 2 = 1), Real.rpow_one]
    simp_rw [Real.rpow_two]
  simp_rw [hnorm_sq, floquetSlice_apply]
  let e_prod : Fin q × ℤ ≃ ℤ :=
    (Equiv.prodCongrRight fun _ ↦ Equiv.neg ℤ).trans (periodModEquiv hq)
  have hϕ_sq : Summable (fun n : ℤ ↦ ‖ϕ n‖ ^ 2) := by
    simpa [Real.rpow_two] using ϕ.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hprod : Summable (fun kp : Fin q × ℤ ↦ ‖ϕ ((kp.1.1 : ℤ) - kp.2 * (q : ℤ))‖ ^ 2) := by
    have h1 := (e_prod.summable_iff).2 hϕ_sq
    refine h1.congr fun ⟨k, m⟩ ↦ ?_
    simp [e_prod, periodModEquiv, sub_eq_add_neg]
  rw [← tsum_eq_sum (L := SummationFilter.unconditional _) (s := Finset.univ)
      (fun _ h ↦ (h (Finset.mem_univ _)).elim),
    ← Summable.tsum_prod' hprod (fun b ↦ hprod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
    ← e_prod.tsum_eq (fun n : ℤ ↦ ‖ϕ n‖ ^ 2)]
  refine tsum_congr fun ⟨k, m⟩ ↦ ?_
  simp [e_prod, periodModEquiv, sub_eq_add_neg]

/-- Square-summability of the inverse Floquet transform assembled from Fourier coefficients. -/
lemma memℓp_assemble_of_slices {q : ℕ} (hq : 0 < q) (g : FloquetSpace q) :
    Memℓp (fun n : ℤ ↦
      let kp := (periodModEquiv hq).symm n
      (@fourierBasis 1 ⟨zero_lt_one⟩).repr (g kp.1) (-kp.2)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  let e_prod : Fin q × ℤ ≃ ℤ :=
    (Equiv.prodCongrRight fun _ ↦ Equiv.neg ℤ).trans (periodModEquiv hq)
  rw [← e_prod.summable_iff]
  have hrow (k : Fin q) :
      Summable (fun m : ℤ ↦
        ‖(@fourierBasis 1 ⟨zero_lt_one⟩).repr (g k) m‖ ^ (2 : ℝ)) :=
    ((@fourierBasis 1 ⟨zero_lt_one⟩).repr (g k)).2.summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hprod : Summable (fun kp : Fin q × ℤ ↦
      ‖(@fourierBasis 1 ⟨zero_lt_one⟩).repr (g kp.1) kp.2‖ ^ (2 : ℝ)) :=
    (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨hrow, Summable.of_finite⟩
  refine hprod.congr fun ⟨k, m⟩ ↦ ?_
  have hinv : (periodModEquiv hq).symm (e_prod (k, m)) = (k, -m) := by
    change (periodModEquiv hq).symm ((periodModEquiv hq) (k, -m)) = (k, -m)
    exact (periodModEquiv hq).symm_apply_apply (k, -m)
  simp [hinv]

/-- The unitary $q$-periodic Floquet transform $\mathcal{F}_q : \ell^2(\mathbb{Z})
\xrightarrow{\sim} \mathcal{H}_q$, sending $(\mathcal{F}_q \phi)_k(\theta) =
\sum_{p \in \mathbb{Z}} \phi_{k+pq} e^{-2\pi i p \theta}$. -/
@[nolint defsWithUnderscore]
def floquetTransform {q : ℕ} (hq : 0 < q) : L2Z ≃ₗᵢ[ℂ] FloquetSpace q where
  toFun ϕ :=
    WithLp.toLp 2 fun k : Fin q ↦
      (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ k)
  invFun g :=
    ⟨fun n : ℤ ↦
      let kp := (periodModEquiv hq).symm n
      (@fourierBasis 1 ⟨zero_lt_one⟩).repr (g kp.1) (-kp.2),
     memℓp_assemble_of_slices hq g⟩
  left_inv ϕ := by
    ext n
    change (@fourierBasis 1 ⟨zero_lt_one⟩).repr
      ((@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ ((periodModEquiv hq).symm n).1))
      (-((periodModEquiv hq).symm n).2) = ϕ n
    rw [LinearIsometryEquiv.apply_symm_apply, floquetSlice_apply]
    have hn :
        (((periodModEquiv hq).symm n).1.1 : ℤ) - (-((periodModEquiv hq).symm n).2) * (q : ℤ) =
        n := by
      have h := (periodModEquiv hq).apply_symm_apply n
      change (((periodModEquiv hq).symm n).1.1 : ℤ) +
        ((periodModEquiv hq).symm n).2 * (q : ℤ) = n at h
      linarith
    exact congrArg ϕ hn
  right_inv g := by
    ext k : 1
    change (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm
      (floquetSlice hq ⟨_, memℓp_assemble_of_slices hq g⟩ k) = g k
    suffices hslice :
        floquetSlice hq ⟨_, memℓp_assemble_of_slices hq g⟩ k =
        (@fourierBasis 1 ⟨zero_lt_one⟩).repr (g k) by
      rw [hslice, LinearIsometryEquiv.symm_apply_apply]
    ext m
    have hkm : (periodModEquiv hq).symm ((k.1 : ℤ) - m * (q : ℤ)) = (k, -m) := by
      have heq : ((k.1 : ℤ) - m * (q : ℤ)) = (periodModEquiv hq) (k, -m) := by
        change ((k.1 : ℤ) - m * (q : ℤ)) = (k.1 : ℤ) + (-m) * (q : ℤ)
        ring
      rw [heq, (periodModEquiv hq).symm_apply_apply]
    simp [floquetSlice_apply, hkm]
  map_add' ϕ₁ ϕ₂ := by
    ext k : 1
    have hslice : floquetSlice hq (ϕ₁ + ϕ₂) k = floquetSlice hq ϕ₁ k + floquetSlice hq ϕ₂ k := by
      ext m; simp [floquetSlice_apply]
    change (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq (ϕ₁ + ϕ₂) k) =
      (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ₁ k) +
      (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ₂ k)
    rw [hslice, map_add]
  map_smul' r ϕ := by
    ext k : 1
    have hslice : floquetSlice hq (r • ϕ) k = r • floquetSlice hq ϕ k := by
      ext m; simp [floquetSlice_apply]
    change (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq (r • ϕ) k) =
      r • (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ k)
    rw [hslice, map_smul]
  norm_map' ϕ := by
    rw [PiLp.norm_eq_of_L2]
    change √(∑ k : Fin q,
        ‖(@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ k)‖ ^ 2) = ‖ϕ‖
    have hsq : ∑ k : Fin q,
        ‖(@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ k)‖ ^ 2 =
        ‖ϕ‖ ^ 2 := by
      simp_rw [LinearIsometryEquiv.norm_map]
      exact sum_norm_floquetSlice_sq hq ϕ
    rw [hsq, Real.sqrt_sq (norm_nonneg ϕ)]

@[simp]
lemma floquetTransform_ofLp_apply {q : ℕ} (hq : 0 < q) (ϕ : L2Z) (k : Fin q) :
    (floquetTransform hq ϕ).ofLp k =
      (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm (floquetSlice hq ϕ k) := by rfl

/-- Action of $\mathcal{F}_q$ on a Kronecker delta basis vector $\delta_{k + pq}$:
$\mathcal{F}_q(\delta_{k + pq}) = e^{-2\pi i p \theta} e_k$. -/
theorem floquetTransform_single {q : ℕ} (hq : 0 < q) (k : Fin q) (p : ℤ) :
    floquetTransform hq (lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) =
      WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k
        (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p))) := by
  ext k' : 1
  change (@fourierBasis 1 ⟨zero_lt_one⟩).repr.symm
    (floquetSlice hq (lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) k') =
    Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k
      (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)) k'
  by_cases hkk : k' = k
  · subst hkk
    rw [Pi.single_eq_same]
    have hslice : floquetSlice hq (lp.single 2 ((k'.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) k' =
        lp.single 2 (-p) (1 : ℂ) := by
      ext m
      simp only [floquetSlice_apply, lp.coeFn_single, Pi.single_apply]
      have hiff : (k'.1 : ℤ) - m * (q : ℤ) = (k'.1 : ℤ) + p * (q : ℤ) ↔ m = -p := by
        have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
        constructor
        · intro h
          have hmul : (-m) * (q : ℤ) = p * (q : ℤ) := by linarith
          have hm := mul_right_cancel₀ hq0 hmul
          linarith
        · intro hm; subst hm; ring
      simp [hiff]
    rw [hslice, HilbertBasis.repr_symm_single, coe_fourierBasis]
  · rw [Pi.single_eq_of_ne hkk]
    have hslice : floquetSlice hq (lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ)) k' = 0 := by
      ext m
      simp only [floquetSlice_apply, lp.coeFn_single, Pi.single_apply, lp.coeFn_zero, Pi.zero_apply]
      have hne : (k'.1 : ℤ) - m * (q : ℤ) ≠ (k.1 : ℤ) + p * (q : ℤ) := by
        intro heq
        have hk_mod : ((k'.1 : ℤ) - m * (q : ℤ)) % (q : ℤ) = (k'.1 : ℤ) := by
          have : (k'.1 : ℤ) - m * (q : ℤ) = (k'.1 : ℤ) + (-m) * (q : ℤ) := by ring
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        have hk2_mod : ((k.1 : ℤ) + p * (q : ℤ)) % (q : ℤ) = (k.1 : ℤ) := by
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        have : (k'.1 : ℤ) = (k.1 : ℤ) := by rw [← hk_mod, heq, hk2_mod]
        exact hkk (Fin.ext (by omega))
      simp [hne]
    rw [hslice, map_zero]

/-- Inverse Floquet transform on a pure Fourier mode $e^{-2\pi i p \theta} e_k$. -/
theorem floquetTransform_symm_single_fourierLp {q : ℕ} (hq : 0 < q) (k : Fin q) (p : ℤ) :
    (floquetTransform hq).symm
        (WithLp.toLp 2 (Pi.single (M := fun _ : Fin q ↦ Lp ℂ 2 torusHaar) k
          (@fourierLp 1 ⟨zero_lt_one⟩ 2 ⟨by norm_num⟩ (-p)))) =
      lp.single 2 ((k.1 : ℤ) + p * (q : ℤ)) (1 : ℂ) := by
  rw [← floquetTransform_single hq k p, LinearIsometryEquiv.symm_apply_apply]

/-! ### Direct-Integral Fiberwise Multiplication Operators on $\mathcal{H}_q$ -/

private lemma periodic_lift_measurable {f : ℝ → ℂ} (hmeas : Measurable f)
    (hper : Function.Periodic f 1) :
    Measurable (hper.lift : AddCircle (1 : ℝ) → ℂ) := by
  have heq : (hper.lift : AddCircle (1 : ℝ) → ℂ) =
      (fun y : Set.Ioc (0 : ℝ) (0 + 1) ↦ f y.1) ∘ (AddCircle.measurableEquivIoc 1 0) := by
    ext t
    simp only [Function.comp_apply]
    have hcoe : (((AddCircle.measurableEquivIoc 1 0 t).1 : ℝ) : AddCircle (1 : ℝ)) = t :=
      AddCircle.coe_equivIoc
    conv_lhs => rw [← hcoe, Function.Periodic.lift_coe]
  rw [heq]
  exact (hmeas.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIoc 1 0).measurable

private lemma periodic_lift_norm_le {f : ℝ → ℂ} (hper : Function.Periodic f 1) {C : ℝ}
    (hbdd : ∀ θ : ℝ, ‖f θ‖ ≤ C) (t : AddCircle (1 : ℝ)) :
    ‖hper.lift t‖ ≤ C := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [Function.Periodic.lift_coe]
  exact hbdd θ

/-- Entrywise norm of a complex matrix is bounded by its $\ell^2$ operator norm. -/
lemma matrix_entry_norm_le_opNorm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) (i j : Fin q) :
    ‖M i j‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let ej : EuclideanSpace ℂ (Fin q) := EuclideanSpace.single j (1 : ℂ)
  have hej : ‖ej‖ = 1 := by simp [ej]
  have h1 : ‖M.toEuclideanLin ej‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) M‖ := by
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) M) ej‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) M‖
    simpa [hej] using
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin q) M) ej
  have h2 : ‖(M.toEuclideanLin ej) i‖ ≤ ‖M.toEuclideanLin ej‖ :=
    PiLp.norm_apply_le (M.toEuclideanLin ej) i
  have h3 : (M.toEuclideanLin ej) i = M i j := by
    simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [h3] at h2
  exact h2.trans h1

/-- Membership in $L^2(\mathbb{T}; \mathbb{C})$ after multiplying by a bounded measurable
$1$-periodic function. -/
lemma memLp_periodic_mul {f : ℝ → ℂ} (hmeas : Measurable f) (hper : Function.Periodic f 1)
    {C : ℝ} (hbdd : ∀ θ : ℝ, ‖f θ‖ ≤ C) (g : Lp ℂ 2 torusHaar) :
    MemLp (fun t ↦ hper.lift t * g t) 2 torusHaar :=
  (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C)
    ((periodic_lift_measurable hmeas hper).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (ae_of_all _ fun t ↦ by
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (periodic_lift_norm_le hper hbdd t) (norm_nonneg _))
    2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp g))

/-- Pointwise multiplication of an $L^2(\mathbb{T}; \mathbb{C})$ function by a bounded
measurable $1$-periodic function $f : \mathbb{R} \to \mathbb{C}$. -/
@[nolint defsWithUnderscore]
def periodicMulL2 {f : ℝ → ℂ} (hmeas : Measurable f) (hper : Function.Periodic f 1)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ : ℝ, ‖f θ‖ ≤ C) :
    Lp ℂ 2 torusHaar →L[ℂ] Lp ℂ 2 torusHaar :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ MemLp.toLp (fun t ↦ hper.lift t * g t)
        (memLp_periodic_mul hmeas hper hbdd g)
      map_add' := fun g₁ g₂ ↦ by
        have hm12 := memLp_periodic_mul hmeas hper hbdd (g₁ + g₂)
        have hm1 := memLp_periodic_mul hmeas hper hbdd g₁
        have hm2 := memLp_periodic_mul hmeas hper hbdd g₂
        ext1
        filter_upwards [MemLp.coeFn_toLp hm12, MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2,
          Lp.coeFn_add g₁ g₂, Lp.coeFn_add (MemLp.toLp _ hm1) (MemLp.toLp _ hm2)] with
          t ht12 ht1 ht2 hadd1 hadd2
        simp only [ht12, ht1, ht2, hadd1, hadd2, Pi.add_apply]
        ring
      map_smul' := fun r g ↦ by
        have hmrg := memLp_periodic_mul hmeas hper hbdd (r • g)
        have hmg := memLp_periodic_mul hmeas hper hbdd g
        ext1
        filter_upwards [MemLp.coeFn_toLp hmrg, MemLp.coeFn_toLp hmg,
          Lp.coeFn_smul r g, Lp.coeFn_smul r (MemLp.toLp _ hmg)] with
          t hrg hg hsm1 hsm2
        simp only [RingHom.id_apply, hrg, hg, hsm1, hsm2, Pi.smul_apply, smul_eq_mul]
        ring }
    C
    fun g ↦ by
      have hm := memLp_periodic_mul hmeas hper hbdd g
      change ‖MemLp.toLp (fun t ↦ hper.lift t * g t) hm‖ ≤ C * ‖g‖
      rw [Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm (MemLp.toLp (fun t ↦ hper.lift t * g t) hm) 2 torusHaar ≤
          ENNReal.ofReal C * eLpNorm g 2 torusHaar := by
        calc eLpNorm (MemLp.toLp (fun t ↦ hper.lift t * g t) hm) 2 torusHaar
            = eLpNorm (fun t ↦ hper.lift t * g t) 2 torusHaar :=
              eLpNorm_congr_ae (MemLp.coeFn_toLp hm)
          _ ≤ ENNReal.ofReal C * eLpNorm g 2 torusHaar :=
              eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C)
                ((periodic_lift_measurable hmeas hper).aestronglyMeasurable.mul
                  (Lp.aestronglyMeasurable g))
                (ae_of_all _ fun t ↦ by
                  simp only [Pi.mul_apply, norm_mul]
                  exact mul_le_mul_of_nonneg_right
                    (periodic_lift_norm_le hper hbdd t) (norm_nonneg _)) 2
      have hfin1 : eLpNorm (MemLp.toLp (fun t ↦ hper.lift t * g t) hm) 2 torusHaar ≠ ⊤ :=
        (Lp.memLp (MemLp.toLp (fun t ↦ hper.lift t * g t) hm)).eLpNorm_ne_top
      have hfin2 : ENNReal.ofReal C * eLpNorm g 2 torusHaar ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top
      calc (eLpNorm (MemLp.toLp (fun t ↦ hper.lift t * g t) hm) 2 torusHaar).toReal
          ≤ (ENNReal.ofReal C * eLpNorm g 2 torusHaar).toReal :=
            (ENNReal.toReal_le_toReal hfin1 hfin2).2 hle
        _ = (ENNReal.ofReal C).toReal * (eLpNorm g 2 torusHaar).toReal := ENNReal.toReal_mul
        _ = C * (eLpNorm g 2 torusHaar).toReal := by rw [ENNReal.toReal_ofReal hC]

@[simp]
lemma periodicMulL2_apply {f : ℝ → ℂ} (hmeas : Measurable f) (hper : Function.Periodic f 1)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ : ℝ, ‖f θ‖ ≤ C) (g : Lp ℂ 2 torusHaar) :
    periodicMulL2 hmeas hper hC hbdd g =
      MemLp.toLp (fun t ↦ hper.lift t * g t) (memLp_periodic_mul hmeas hper hbdd g) := by rfl

/-- Direct-integral fiberwise multiplication operator $\int^\oplus_{[0,1)} M(\theta)\,d\theta$ on
$\mathcal{H}_q$ induced by a measurable, $1$-periodic, uniformly bounded family of $q \times q$
matrices $M(\theta)$. -/
@[nolint defsWithUnderscore]
def fiberwiseOp {q : ℕ} (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C) :
    FloquetSpace q →L[ℂ] FloquetSpace q :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        WithLp.toLp 2 fun i : Fin q ↦
          ∑ j : Fin q,
            periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
              (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)
      map_add' := fun g₁ g₂ ↦ by
        ext i : 1
        simp [Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        ext i : 1
        simp [Finset.smul_sum] }
    ((q : ℝ) * C)
    fun g ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      dsimp only
      have hqC : 0 ≤ (q : ℝ) * C := mul_nonneg (Nat.cast_nonneg q) hC
      have hrow (i : Fin q) :
          ‖∑ j : Fin q,
            periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
              (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)‖ ^ 2 ≤
          (q : ℝ) * C ^ 2 * ∑ j : Fin q, ‖g j‖ ^ 2 := by
        have htri : ‖∑ j : Fin q,
            periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
              (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)‖ ≤
            ∑ j : Fin q, C * ‖g j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          exact (ContinuousLinearMap.le_opNorm _ (g j)).trans
            (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg _))
        have hcs : (∑ j : Fin q, C * ‖g j‖) ^ 2 ≤
            (∑ _ : Fin q, C ^ 2) * (∑ j : Fin q, ‖g j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ C) (fun j ↦ ‖g j‖)
        have hsum_nn : 0 ≤ ∑ j : Fin q, C * ‖g j‖ :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg hC (norm_nonneg _)
        have habs_le : |‖∑ j : Fin q,
              periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
                (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)‖| ≤
            |∑ j : Fin q, C * ‖g j‖| := by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hsum_nn]
          exact htri
        calc ‖∑ j : Fin q,
              periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
                (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)‖ ^ 2
            ≤ (∑ j : Fin q, C * ‖g j‖) ^ 2 := sq_le_sq.mpr habs_le
          _ ≤ (∑ _ : Fin q, C ^ 2) * (∑ j : Fin q, ‖g j‖ ^ 2) := hcs
          _ = (q : ℝ) * C ^ 2 * ∑ j : Fin q, ‖g j‖ ^ 2 := by simp
      have hsum_le : ∑ i : Fin q,
          ‖∑ j : Fin q,
            periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
              (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)‖ ^ 2 ≤
          ((q : ℝ) * C) ^ 2 * ∑ j : Fin q, ‖g j‖ ^ 2 := by
        calc ∑ i : Fin q,
            ‖∑ j : Fin q,
              periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
                (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)‖ ^ 2
            ≤ ∑ _ : Fin q, ((q : ℝ) * C ^ 2 * ∑ j : Fin q, ‖g j‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hrow i
          _ = ((q : ℝ) * C) ^ 2 * ∑ j : Fin q, ‖g j‖ ^ 2 := by simp; ring
      calc √(∑ i : Fin q,
            ‖∑ j : Fin q,
              periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
                (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g j)‖ ^ 2)
          ≤ √(((q : ℝ) * C) ^ 2 * ∑ j : Fin q, ‖g j‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = √(((q : ℝ) * C) ^ 2) * √(∑ j : Fin q, ‖g j‖ ^ 2) := Real.sqrt_mul (sq_nonneg _) _
        _ = (q : ℝ) * C * √(∑ j : Fin q, ‖g j‖ ^ 2) := by rw [Real.sqrt_sq hqC]

@[simp]
lemma fiberwiseOp_ofLp_apply {q : ℕ} (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C)
    (g : FloquetSpace q) (i : Fin q) :
    (fiberwiseOp M hmeas hper hC hbdd g).ofLp i =
      ∑ j : Fin q,
        periodicMulL2 (hmeas i j) (fun θ ↦ congrFun (congrFun (hper θ) i) j) hC
          (fun θ ↦ (matrix_entry_norm_le_opNorm (M θ) i j).trans (hbdd θ)) (g.ofLp j) := by rfl

/-- Operator conjugated by the $q$-periodic Floquet transform:
$\widehat{M} = \mathcal{F}_q^{-1} (\int^\oplus_{[0,1)} M(\theta)\,d\theta) \mathcal{F}_q$. -/
@[nolint defsWithUnderscore]
def floquetConjugate {q : ℕ} (hq : 0 < q) (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C) :
    L2Z →L[ℂ] L2Z :=
  (floquetTransform hq).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (fiberwiseOp M hmeas hper hC hbdd ∘L
      (floquetTransform hq).toLinearIsometry.toContinuousLinearMap)

lemma floquetConjugate_def {q : ℕ} (hq : 0 < q) (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C) :
    floquetConjugate hq M hmeas hper hC hbdd =
      (floquetTransform hq).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (fiberwiseOp M hmeas hper hC hbdd ∘L
          (floquetTransform hq).toLinearIsometry.toContinuousLinearMap) := by rfl

@[simp]
lemma floquetConjugate_apply {q : ℕ} (hq : 0 < q) (M : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hmeas : ∀ i j, Measurable fun θ ↦ M θ i j)
    (hper : ∀ θ, M (θ + 1) = M θ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ θ, ‖M θ‖ ≤ C) (ϕ : L2Z) :
    floquetConjugate hq M hmeas hper hC hbdd ϕ =
      (floquetTransform hq).symm
        (fiberwiseOp M hmeas hper hC hbdd (floquetTransform hq ϕ)) := by rfl

end Papers.arxiv_2509_16787

