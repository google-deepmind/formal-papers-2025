module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm,
   Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum
   systems", arXiv:2508.15907 (v2), https://arxiv.org/abs/2508.15907v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15907.ClusterOperators

/-!
# Without-Loss-of-Generality Non-Positive Interaction Shift

Implements the without-loss-of-generality shift `v_x ≤ 0` of Section 2.1 (`sec:setup`) and its
simultaneous truncated variant for local indistinguishability (`sec:proof-LI`) of
`arXiv:2508.15907v2`: setting `ã = a / |B_R|`, `ĥ_z = (1 + ã N_Λ(z)) h_z`, and
`v̂_x = v_x - ã H^0_{B_R(x)} ≤ 0` leaves `H_Λ` unchanged while preserving the spectral gap and
doubling the relative form-bound constant to `2a`.

## Main declarations

* `ballCoverCount`, `ballCoverCount_le`.
* `shiftedH`, `shiftedV`, `shiftedVTrunc`, `shiftedVTrunc_eq_shiftedV_of_mem_interior`.
* `H_shifted_eq`, `Z_shifted_eq`, `H_shiftedTrunc_eq`.
* `isGappedOnSite_shiftedH`, `neg_shiftedV_posSemidef`, `neg_shiftedVTrunc_posSemidef`,
  `isRelFormBounded_shiftedV`, `isRelFormBounded_shiftedVTrunc`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* `sec:setup` (WLOG `v_x ≤ 0` reduction) and `sec:proof-LI` (truncated shifted interaction).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

section WlogShift

variable {D q : ℕ}

/-- Number of interior sites `x ∈ regionInterior R Λ` whose `R`-ball covers `z`. -/
def ballCoverCount (R : ℕ) (Λ : Finset (Lattice D)) (z : Lattice D) : ℕ :=
  #((regionInterior R Λ).filter fun x ↦ z ∈ latticeBall R x)

/-- Definitional expansion of `ballCoverCount`. -/
theorem ballCoverCount_def (R : ℕ) (Λ : Finset (Lattice D)) (z : Lattice D) :
    ballCoverCount R Λ z = #((regionInterior R Λ).filter fun x ↦ z ∈ latticeBall R x) :=
  (rfl)

/-- Every lattice site is covered by at most `#B_R(0)` interior `R`-balls. -/
theorem ballCoverCount_le (R : ℕ) (Λ : Finset (Lattice D)) (z : Lattice D) :
    ballCoverCount R Λ z ≤ #(latticeBall R (0 : Lattice D)) := by
  rw [ballCoverCount, ← card_latticeBall_eq R z]
  exact Finset.card_le_card fun _ hx ↦ mem_latticeBall_comm.mp (Finset.mem_filter.mp hx).2

/-- Shifted on-site Hamiltonian `h̃_z = (1 + (a / |B_R|) * ballCoverCount R Λ z) • h_z`. -/
noncomputable def shiftedH (R : ℕ) (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (a : ℝ) (z : Lattice D) :
    Matrix (Fin q) (Fin q) ℂ :=
  ((1 + (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) * (ballCoverCount R Λ z : ℝ) : ℝ) : ℂ) • h z

/-- Definitional expansion of `shiftedH`. -/
theorem shiftedH_def (R : ℕ) (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (a : ℝ) (z : Lattice D) :
    shiftedH R Λ h a z =
      ((1 + (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
        (ballCoverCount R Λ z : ℝ) : ℝ) : ℂ) • h z :=
  (rfl)

/-- Shifted interaction term `ṽ_x = v_x - (a / |B_R|) • H^0_{B_R(x)}`. -/
noncomputable def shiftedV (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) (x : Lattice D) :
    LocalAlg (latticeBall R x) q :=
  v x - ((a / (#(latticeBall R (0 : Lattice D)) : ℝ) : ℝ) : ℂ) • H0 h (latticeBall R x)

/-- Definitional expansion of `shiftedV`. -/
theorem shiftedV_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) (x : Lattice D) :
    shiftedV R h v a x =
      v x - ((a / (#(latticeBall R (0 : Lattice D)) : ℝ) : ℝ) : ℂ) • H0 h (latticeBall R x) :=
  (rfl)

/-- Truncated shifted interaction term for local indistinguishability on `Λ' ⊆ Λ`. -/
noncomputable def shiftedVTrunc (R : ℕ) (Λ' : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) (x : Lattice D) :
    LocalAlg (latticeBall R x) q :=
  (if x ∈ regionInterior R Λ' then v x else 0) -
    ((a / (#(latticeBall R (0 : Lattice D)) : ℝ) : ℝ) : ℂ) • H0 h (latticeBall R x)

/-- Definitional expansion of `shiftedVTrunc`. -/
theorem shiftedVTrunc_def (R : ℕ) (Λ' : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) (x : Lattice D) :
    shiftedVTrunc R Λ' h v a x =
      (if x ∈ regionInterior R Λ' then v x else 0) -
        ((a / (#(latticeBall R (0 : Lattice D)) : ℝ) : ℝ) : ℂ) • H0 h (latticeBall R x) :=
  (rfl)

/-- Inside `regionInterior R Λ'`, `shiftedVTrunc` agrees identically with `shiftedV`. -/
theorem shiftedVTrunc_eq_shiftedV_of_mem_interior (R : ℕ) (Λ' : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ)
    {x : Lattice D} (hx : x ∈ regionInterior R Λ') :
    shiftedVTrunc R Λ' h v a x = shiftedV R h v a x := by
  simp [shiftedVTrunc, shiftedV, hx]

/-- `shiftedH` is Hermitian whenever `h` is Hermitian. -/
theorem isHermitian_shiftedH {R : ℕ} {Λ : Finset (Lattice D)}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ} (hh : ∀ z, (h z).IsHermitian)
    (a : ℝ) (z : Lattice D) : (shiftedH R Λ h a z).IsHermitian := by
  rw [shiftedH, Complex.coe_smul]
  exact (hh z).smul (IsSelfAdjoint.all _)

/-- `shiftedV` is Hermitian whenever `h` and `v` are Hermitian. -/
theorem isHermitian_shiftedV {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ z, (h z).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (a : ℝ) (x : Lattice D) : (shiftedV R h v a x).IsHermitian := by
  rw [shiftedV, Complex.coe_smul]
  exact (hv x).sub ((isHermitian_H0 hh _).smul (IsSelfAdjoint.all _))

/-- `shiftedVTrunc` is Hermitian whenever `h` and `v` are Hermitian. -/
theorem isHermitian_shiftedVTrunc {R : ℕ} {Λ' : Finset (Lattice D)}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ z, (h z).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (a : ℝ) (x : Lattice D) : (shiftedVTrunc R Λ' h v a x).IsHermitian := by
  rw [shiftedVTrunc, Complex.coe_smul]
  refine Matrix.IsHermitian.sub ?_ ((isHermitian_H0 hh _).smul (IsSelfAdjoint.all _))
  split_ifs
  · exact hv x
  · exact Matrix.isHermitian_zero

private lemma onSiteTerm_shiftedH_eq (R : ℕ) (Λ Γ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (a : ℝ) (z : Lattice D) (hz : z ∈ Γ) :
    onSiteTerm (shiftedH R Λ h a) Γ z hz =
      onSiteTerm h Γ z hz +
        (((a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
          (ballCoverCount R Λ z : ℝ) : ℝ) : ℂ) • onSiteTerm h Γ z hz := by
  rw [onSiteTerm_def, onSiteTerm_def, shiftedH, Complex.ofReal_add, Complex.ofReal_one, add_smul,
    one_smul, siteOp_add, siteOp_smul, map_add, map_smul]

private lemma H0_shiftedH_eq (R : ℕ) (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (a : ℝ) :
    H0 (shiftedH R Λ h a) Λ =
      H0 h Λ +
        ((a / (#(latticeBall R (0 : Lattice D)) : ℝ) : ℝ) : ℂ) •
          ∑ x ∈ (regionInterior R Λ).attach,
            TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2
              (H0 h (latticeBall R x.1)) := by
  rw [sum_inclusion_H0_latticeBall R h (fun x hx ↦ (mem_regionInterior.mp hx).2),
    H0_def, H0_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [onSiteTerm_shiftedH_eq, Complex.ofReal_mul, Complex.ofReal_natCast, smul_smul, ballCoverCount]

/-- The WLOG shift leaves the full Hamiltonian `H_Λ` unchanged. -/
theorem H_shifted_eq (R : ℕ) (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) :
    H R (shiftedH R Λ h a) (shiftedV R h v a) Λ = H R h v Λ := by
  rw [H_def, H_def, H0_shiftedH_eq, V_def, V_def]
  simp only [shiftedV, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  abel

/-- The WLOG shift leaves the full partition function `Z_Λ` unchanged. -/
theorem Z_shifted_eq (R : ℕ) (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a β : ℝ) :
    Z R (shiftedH R Λ h a) (shiftedV R h v a) Λ β = Z R h v Λ β := by
  rw [Z_def, Z_def, H_shifted_eq]

/-- The truncated shifted Hamiltonian equals `H^0_Λ + ι_{Λ'→Λ}(V_{Λ'})` for `Λ' ⊆ Λ`. -/
theorem H_shiftedTrunc_eq (R : ℕ) {Λ' Λ : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) :
    H R (shiftedH R Λ h a) (shiftedVTrunc R Λ' h v a) Λ =
      H0 h Λ + TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ') := by
  rw [H_def, H0_shiftedH_eq, V_def, V_def, map_sum]
  simp only [shiftedVTrunc, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    TauCeti.QuantumSpin.inclusion_inclusion]
  have htrunc :
      ∑ x ∈ (regionInterior R Λ).attach,
          TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2
            (if x.1 ∈ regionInterior R Λ' then v x.1 else 0) =
        ∑ x ∈ (regionInterior R Λ').attach,
          TauCeti.QuantumSpin.inclusion ((mem_regionInterior.mp x.2).2.trans hΛ') (v x.1) := by
    have hite : ∀ x : {x // x ∈ regionInterior R Λ},
        TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2
          (if x.1 ∈ regionInterior R Λ' then v x.1 else 0) =
          if x.1 ∈ regionInterior R Λ' then
            TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2 (v x.1)
          else 0 := fun x ↦ by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun x _ ↦ ⟨x.1, regionInterior_mono R hΛ' x.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [htrunc]
  abel

/-- The shifted on-site Hamiltonian preserves the spectral gap condition for `a ≥ 0`. -/
theorem isGappedOnSite_shiftedH {R : ℕ} {Λ : Finset (Lattice D)}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ} {a : ℝ}
    (hh : ∀ z, IsGappedOnSite (h z)) (ha : 0 ≤ a) (z : Lattice D) :
    IsGappedOnSite (shiftedH R Λ h a z) := by
  have hc : 1 ≤ 1 + (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
      (ballCoverCount R Λ z : ℝ) := by
    have hnonneg : 0 ≤ (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
        (ballCoverCount R Λ z : ℝ) :=
      mul_nonneg (div_nonneg ha (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  exact (hh z).scale hc

/-- After the WLOG shift, every interaction term satisfies `-ṽ_x ≥ 0` (i.e., `ṽ_x ≤ 0`). -/
theorem neg_shiftedV_posSemidef {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {a : ℝ}
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a) (x : Lattice D) :
    (-(shiftedV R h v a x)).PosSemidef := by
  rw [posSemidef_iff_inner_toEuclideanLin_nonneg]
  refine ⟨(isHermitian_shiftedV (fun z ↦ (hh z).isHermitian) hfb.isHermitian a x).neg, fun ψ ↦ ?_⟩
  have hneg : -(shiftedV R h v a x) =
      ((a / (#(latticeBall R (0 : Lattice D)) : ℝ) : ℝ) : ℂ) • H0 h (latticeBall R x) - v x := by
    rw [shiftedV, neg_sub]
  rw [hneg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  linarith [Complex.re_le_norm ⟪ψ, (v x).toEuclideanLin ψ⟫_ℂ, hfb.form_bound x ψ]

/-- After the WLOG shift, every truncated interaction term satisfies `-ṽ'_x ≥ 0`. -/
theorem neg_shiftedVTrunc_posSemidef {R : ℕ} {Λ' : Finset (Lattice D)}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {a : ℝ}
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a) (ha : 0 ≤ a)
    (x : Lattice D) :
    (-(shiftedVTrunc R Λ' h v a x)).PosSemidef := by
  by_cases hx : x ∈ regionInterior R Λ'
  · rw [shiftedVTrunc_eq_shiftedV_of_mem_interior R Λ' h v a hx]
    exact neg_shiftedV_posSemidef hh hfb x
  · have heq : -(shiftedVTrunc R Λ' h v a x) =
        ((a / (#(latticeBall R (0 : Lattice D)) : ℝ) : ℝ) : ℂ) • H0 h (latticeBall R x) := by
      simp [shiftedVTrunc, hx]
    rw [heq]
    exact (H0_posSemidef (fun z ↦ (hh z).posSemidef) _).smul
      (Complex.zero_le_real.mpr (div_nonneg ha (Nat.cast_nonneg _)))

private lemma re_inner_H0_le_shiftedH {R : ℕ} {Λ : Finset (Lattice D)}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ} {a : ℝ}
    (hh : ∀ z, IsGappedOnSite (h z)) (ha : 0 ≤ a)
    (Γ : Finset (Lattice D)) (ψ : EuclideanSpace ℂ (Γ → Fin q)) :
    (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re ≤
      (⟪ψ, (H0 (shiftedH R Λ h a) Γ).toEuclideanLin ψ⟫_ℂ).re := by
  have hdiff : (H0 (shiftedH R Λ h a) Γ - H0 h Γ).PosSemidef := by
    rw [H0_def, H0_def, ← Finset.sum_sub_distrib]
    refine Matrix.posSemidef_sum _ fun z _ ↦ ?_
    rw [onSiteTerm_shiftedH_eq, add_sub_cancel_left]
    exact (posSemidef_onSiteTerm z.2 (hh z.1).posSemidef).smul
      (Complex.zero_le_real.mpr
        (mul_nonneg (div_nonneg ha (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hnonneg := (posSemidef_iff_inner_toEuclideanLin_nonneg.mp hdiff).2 ψ
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re] at hnonneg
  linarith

private lemma norm_inner_H0_eq_re {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ z, (h z).PosSemidef) (Γ : Finset (Lattice D)) (ψ : EuclideanSpace ℂ (Γ → Fin q)) :
    ‖⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ‖ = (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re := by
  have hpsd : (H0 h Γ).PosSemidef := H0_posSemidef hh Γ
  have hre0 : 0 ≤ (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re :=
    (posSemidef_iff_inner_toEuclideanLin_nonneg.mp hpsd).2 ψ
  have him0 : (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).im = 0 :=
    isHermitian_inner_toEuclideanLin_im_eq_zero hpsd.isHermitian ψ
  have hof : ⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ = ((⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re : ℂ) :=
    Complex.ext rfl him0
  calc ‖⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ‖
      = ‖((⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re : ℂ)‖ := by conv_lhs => rw [hof]
    _ = (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re := by
        rw [Complex.norm_real, Real.norm_of_nonneg hre0]

/-- The shifted interaction `shiftedV` is relatively `(2a)`-form-bounded w.r.t. `shiftedH`. -/
theorem isRelFormBounded_shiftedV {R : ℕ} {Λ : Finset (Lattice D)}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {a : ℝ}
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a) (ha : 0 ≤ a) :
    IsRelFormBounded R (shiftedH R Λ h a) (shiftedV R h v a) (2 * a) := by
  rw [isRelFormBounded_def]
  refine ⟨fun x ↦ isHermitian_shiftedV (fun z ↦ (hh z).isHermitian) hfb.isHermitian a x,
    fun x ψ ↦ ?_⟩
  let c : ℝ := a / (#(latticeBall R (0 : Lattice D)) : ℝ)
  have hc : 0 ≤ c := div_nonneg ha (Nat.cast_nonneg _)
  have hnorm0 := norm_inner_H0_eq_re (fun z ↦ (hh z).posSemidef) (latticeBall R x) ψ
  have hleH := re_inner_H0_le_shiftedH (R := R) (Λ := Λ) hh ha (latticeBall R x) ψ
  calc ‖⟪ψ, (shiftedV R h v a x).toEuclideanLin ψ⟫_ℂ‖
      = ‖⟪ψ, (v x).toEuclideanLin ψ⟫_ℂ -
          (c : ℂ) * ⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ‖ := by
        simp [shiftedV, c, map_sub, map_smul, inner_sub_right, inner_smul_right]
    _ ≤ ‖⟪ψ, (v x).toEuclideanLin ψ⟫_ℂ‖ +
          ‖(c : ℂ) * ⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ‖ := norm_sub_le _ _
    _ = ‖⟪ψ, (v x).toEuclideanLin ψ⟫_ℂ‖ +
          c * (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, hnorm0]
    _ ≤ c * (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re +
          c * (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re := by
        linarith [hfb.form_bound x ψ]
    _ = ((2 * a) / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
          (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re := by dsimp only [c]; ring
    _ ≤ ((2 * a) / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
          (⟪ψ, (H0 (shiftedH R Λ h a) (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re :=
        mul_le_mul_of_nonneg_left hleH (div_nonneg (by linarith) (Nat.cast_nonneg _))

/-- The truncated shifted interaction `shiftedVTrunc` is relatively `(2a)`-form-bounded w.r.t.
`shiftedH`. -/
theorem isRelFormBounded_shiftedVTrunc {R : ℕ} {Λ Λ' : Finset (Lattice D)}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {a : ℝ}
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a) (ha : 0 ≤ a) :
    IsRelFormBounded R (shiftedH R Λ h a) (shiftedVTrunc R Λ' h v a) (2 * a) := by
  rw [isRelFormBounded_def]
  refine ⟨fun x ↦ isHermitian_shiftedVTrunc (fun z ↦ (hh z).isHermitian) hfb.isHermitian a x,
    fun x ψ ↦ ?_⟩
  by_cases hx : x ∈ regionInterior R Λ'
  · rw [shiftedVTrunc_eq_shiftedV_of_mem_interior R Λ' h v a hx]
    exact (isRelFormBounded_shiftedV (Λ := Λ) hh hfb ha).form_bound x ψ
  · let c : ℝ := a / (#(latticeBall R (0 : Lattice D)) : ℝ)
    have hc : 0 ≤ c := div_nonneg ha (Nat.cast_nonneg _)
    have hre0 : 0 ≤ (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re :=
      (posSemidef_iff_inner_toEuclideanLin_nonneg.mp
        (H0_posSemidef (fun z ↦ (hh z).posSemidef) _)).2 ψ
    have hnorm0 := norm_inner_H0_eq_re (fun z ↦ (hh z).posSemidef) (latticeBall R x) ψ
    have hleH := re_inner_H0_le_shiftedH (R := R) (Λ := Λ) hh ha (latticeBall R x) ψ
    have hval : shiftedVTrunc R Λ' h v a x = -(c : ℂ) • H0 h (latticeBall R x) := by
      simp [shiftedVTrunc, hx, c]
    rw [hval, map_smul, LinearMap.smul_apply, inner_smul_right, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hc, hnorm0]
    calc c * (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re
        ≤ (2 * c) * (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re := by nlinarith
      _ = ((2 * a) / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
            (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re := by dsimp only [c]; ring
      _ ≤ ((2 * a) / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
            (⟪ψ, (H0 (shiftedH R Λ h a) (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re :=
          mul_le_mul_of_nonneg_left hleH (div_nonneg (by linarith) (Nat.cast_nonneg _))

end WlogShift

end Papers.arxiv_2508_15907

end
