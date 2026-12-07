module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.TwistedSpectralTriple
public import Papers.arxiv_2502_18105.ChiralTwistAndKrein
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Twisted Real Structures, Type 1/2 Fluctuations, and Twisted Clifford Relations

Formalization of Sections 2.2 (fluctuations), 2.3 (twisted real structures), and 2.4 (twisted
Clifford relations and reflections) of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an
almost-commutative twisted spectral triple* (`arXiv:2502.18105v3`):

1. Twisted real structures `J = K Ĵ` (`twistedRealJ`), realizing the twisted left/right
   bimodule action `l(a) = J r̂(a)† J⁻¹ = ρ(a)` and the `K`-unitary bimodule adjoint action
   `u_K J u_K J⁻¹ = u_K r̂(u_K^{+_K})`.
2. Type 1 and Type 2 twisted fluctuations (`twistedFluctuation_eq_type1`,
   `twistedFluctuation_eq_type2`).
3. Twisted Clifford relations `ρ(u) v + v ρ(u) = 2 g̃(u, v) 1` (`TwistedCliffordRelation`),
   proving `ρ` is a reflection (`IsReflection`), constructing the untwisted Clifford metric
   `g(u, v) := g̃(ρ u, v)`, proving `ρ ∈ Aut(Cl(V, g))`, and deriving
   `c̃(u) c̃(v) + ρ(c̃(v) c̃(u)) = 2 g̃(u, v) 1`.

## Main declarations

* `Papers.arxiv_2502_18105.twistedRealJ`, `Papers.arxiv_2502_18105.twistedRealJ_conj_hatOpp`,
  `Papers.arxiv_2502_18105.twistedRealJ_oppRep_eq`,
  `Papers.arxiv_2502_18105.kUnitary_bimodule_conj_eq`,
  `Papers.arxiv_2502_18105.twistedFluctuation_eq_type1`,
  `Papers.arxiv_2502_18105.twistedFluctuation_eq_type2`
* `Papers.arxiv_2502_18105.IsReflection`, `Papers.arxiv_2502_18105.TwistedCliffordRelation`,
  `Papers.arxiv_2502_18105.TwistedCliffordRelation.cliffordAut`,
  `Papers.arxiv_2502_18105.twistedClifford_tilde_rel`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §2.2 (Type 1 / Type 2 fluctuations), §2.3, and §2.4.

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Complex Filter
open scoped InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2502_18105

/-! ### 1. Twisted Real Structure & Twisted Fluctuations (§2.2–2.3) -/

section TwistedRealStructureSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Construct the **twisted real structure** `J := K ∘ Ĵ` (`EqRelJ`) as an antiunitary
isometry `H ≃ₗᵢ⋆[ℂ] H` from a fundamental twist `K` and a reference real structure `Ĵ`. -/
@[expose] def twistedRealJ (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (Jhat : H ≃ₗᵢ⋆[ℂ] H) : H ≃ₗᵢ⋆[ℂ] H where
  toFun x := K (Jhat x)
  invFun x := Jhat.symm (K x)
  left_inv x := by
    dsimp only
    have hKK : K (K (Jhat x)) = Jhat x := by
      simpa [ContinuousLinearMap.mul_def] using
        congrArg (fun T : H →L[ℂ] H ↦ T (Jhat x)) hK.mul_self
    rw [hKK, Jhat.symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [Jhat.apply_symm_apply]
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x) hK.mul_self
  map_add' x y := by rw [map_add, K.map_add]
  map_smul' c x := by rw [map_smulₛₗ, K.map_smul]
  norm_map' x := (Unitary.norm_map ⟨K, hK.1⟩ (Jhat x)).trans (Jhat.norm_map x)

@[simp] theorem twistedRealJ_apply (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (Jhat : H ≃ₗᵢ⋆[ℂ] H) (x : H) : twistedRealJ K hK Jhat x = K (Jhat x) := rfl

@[simp] theorem twistedRealJ_symm_apply (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (Jhat : H ≃ₗᵢ⋆[ℂ] H) (x : H) : (twistedRealJ K hK Jhat).symm x = Jhat.symm (K x) := rfl

/-- Left action `l(a) = J r̂(a)† J⁻¹ = ρ(a)` from `J = K Ĵ` and `r̂(a) = Ĵ a† Ĵ⁻¹`
(`Eq 715–716`). -/
theorem twistedRealJ_conj_hatOpp (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (Jhat : H ≃ₗᵢ⋆[ℂ] H) {ε₀ : ℤ} (hε₀ : ε₀ ^ 2 = 1) (hJhat : ∀ x, Jhat (Jhat x) = ε₀ • x)
    (a : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM (twistedRealJ K hK Jhat)
      (star (TauCeti.SpectralTriple.antiunitaryConjCLM Jhat (star a))) = K * a * K := by
  have hsymm : ∀ x : H, Jhat.symm x = ε₀ • Jhat x := fun x ↦
    Jhat.symm_apply_eq.mpr <| by
      rw [map_zsmul, hJhat, smul_smul, ← sq, hε₀, one_smul]
  rw [TauCeti.SpectralTriple.star_antiunitaryConjCLM, star_star]
  ext x
  simp only [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, twistedRealJ_apply,
    twistedRealJ_symm_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [hsymm (Jhat.symm (K x)), Jhat.apply_symm_apply, map_zsmul a, hJhat]
  simp only [smul_smul, ← sq, hε₀, one_smul]

/-- Opposite algebra relation `a° = ρ(a^{∘̂}) = J a† J⁻¹` (`L723`). -/
theorem twistedRealJ_oppRep_eq (K : H →L[ℂ] H) (hK : IsFundamentalTwist K)
    (Jhat : H ≃ₗᵢ⋆[ℂ] H) (a : H →L[ℂ] H) :
    TauCeti.SpectralTriple.antiunitaryConjCLM (twistedRealJ K hK Jhat) (star a) =
      K * TauCeti.SpectralTriple.antiunitaryConjCLM Jhat (star a) * K := by
  ext x
  simp only [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, twistedRealJ_apply,
    twistedRealJ_symm_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- **Twisted bimodule adjoint action** of a `K`-unitary `u_K` (`EqAdjActionUni`, `L728`):
`u_K J u_K J⁻¹ = u_K r̂(u_K^{+_K})` when `K Ĵ = ε Ĵ K`. -/
theorem kUnitary_bimodule_conj_eq (K : H →L[ℂ] H)
    (hK : IsFundamentalTwist K) (Jhat : H ≃ₗᵢ⋆[ℂ] H) {ε : ℤ} (hε : ε ^ 2 = 1)
    (hcomm : ∀ x : H, K (Jhat x) = ε • Jhat (K x)) (u : H →L[ℂ] H) :
    u * TauCeti.SpectralTriple.antiunitaryConjCLM (twistedRealJ K hK Jhat) u =
      u * TauCeti.SpectralTriple.antiunitaryConjCLM Jhat (star (twistAdjoint K u)) := by
  rw [hK.twistAdjoint_eq, star_mul, star_mul, hK.2.star_eq, star_star]
  have h := twistedRealJ_oppRep_eq K hK Jhat (star u)
  rw [star_star] at h
  rw [h]
  congr 1
  ext x
  simp only [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  have hsymm : Jhat.symm (K x) = ε • K (Jhat.symm x) := by
    apply Jhat.symm_apply_eq.mpr
    rw [map_zsmul]
    conv_lhs => rw [← Jhat.apply_symm_apply x, hcomm (Jhat.symm x)]
  rw [hcomm, hsymm]
  simp only [map_zsmul, smul_smul, ← sq, hε, one_smul]

omit [CompleteSpace H] in
private theorem antiunitaryConjCLM_conj_K {K : H →L[ℂ] H}
    (J : H ≃ₗᵢ⋆[ℂ] H) {ε : ℤ} (hε : ε ^ 2 = 1)
    (hcomm : ∀ x : H, K (J x) = ε • J (K x)) (T : H →L[ℂ] H) :
    K * TauCeti.SpectralTriple.antiunitaryConjCLM J T * K =
      TauCeti.SpectralTriple.antiunitaryConjCLM J (K * T * K) := by
  ext x
  simp only [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  have hsymm : J.symm (K x) = ε • K (J.symm x) := by
    apply J.symm_apply_eq.mpr
    rw [map_zsmul]
    conv_lhs => rw [← J.apply_symm_apply x, hcomm (J.symm x)]
  rw [hsymm]
  simp only [map_zsmul, hcomm, smul_smul, ← sq, hε, one_smul]

/-- **Type 1 twisted fluctuation** (§2.2, `L660`): for a unitary element `u ∈ A` and a
fundamental twist `K` implementing `S.twist` with `K J = ε J K`, setting
`U := S.rep u * J (S.rep u) J⁻¹` and `A_ρ := S.rep u * [D, S.twist (star u)]_ρ ∈ Ω¹_D(A, ρ)`,
we have `U D U^{+_K} = D_{A_ρ}` on `S.dirac.domain`. -/
theorem twistedFluctuation_eq_type1 {A : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A]
    {S : TwistedSpectralTriple A H} {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁)
    {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)
    {ε : ℤ} (hε : ε ^ 2 = 1) (hcomm : ∀ x : H, K (R.conj x) = ε • R.conj (K x))
    {u : A} (hu : S.rep u ∈ unitary (H →L[ℂ] H)) (x : S.dirac.domain) :
    ∃ hdom : twistAdjoint K
        (S.rep u * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u)) x ∈
        S.dirac.domain,
      (S.rep u * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u))
          (S.dirac ⟨_, hdom⟩) =
        TwistedSpectralTriple.twistedFluctuation S.dirac
          (S.rep u * S.twistedCommutator (S.twist (star u))) R.conj ε₁ x := by
  have hu1 : S.rep u * S.rep (star u) = 1 := by
    rw [map_star S.rep u]
    exact Unitary.mul_star_self_of_mem hu
  let U : H →L[ℂ] H := S.rep u * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u)
  let Aρ : H →L[ℂ] H := S.rep u * S.twistedCommutator (S.twist (star u))
  have hJu : TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) = R.oppRep (star u) := by
    rw [R.oppRep_def, star_star]
  have htwSymm_star_u : S.rep (S.twistSymm (star (S.twist (star u)))) = S.rep u := by
    have hreg := congrArg star (S.regular_twist (star (S.twist (star u))))
    rw [star_star, star_star] at hreg
    calc S.rep (S.twistSymm (star (S.twist (star u))))
        = star (S.rep (S.twist (S.twist (star u)))) := hreg.symm
      _ = star (K * (K * S.rep (star u) * K) * K) := by rw [htw, htw]
      _ = star ((K * K) * S.rep (star u) * (K * K)) := by simp only [mul_assoc]
      _ = star (S.rep (star u)) := by rw [hK.mul_self, one_mul, mul_one]
      _ = S.rep (star (star u)) := (map_star S.rep (star u)).symm
      _ = S.rep u := by rw [star_star]
  have hstar_U_K : twistAdjoint K U =
      S.rep (S.twist (star u)) *
        TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (S.twist (star u))) := by
    rw [hK.twistAdjoint_eq]
    calc K * star U * K
        = K * (star (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u)) *
            star (S.rep u)) * K := by rw [star_mul]
      _ = (K * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (star u)) * K) *
            (K * S.rep (star u) * K) := by
          rw [TauCeti.SpectralTriple.star_antiunitaryConjCLM, ← map_star S.rep]
          calc K * (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (star u)) *
                S.rep (star u)) * K
              = K * (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (star u)) *
                  (K * K) * S.rep (star u)) * K := by rw [hK.mul_self, mul_one]
            _ = _ := by simp only [mul_assoc]
      _ = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (K * S.rep (star u) * K) *
            S.rep (S.twist (star u)) := by
          rw [antiunitaryConjCLM_conj_K R.conj hε hcomm, ← htw]
      _ = R.oppRep (star (S.twist (star u))) * S.rep (S.twist (star u)) := by
          rw [R.oppRep_def, star_star, htw]
      _ = S.rep (S.twist (star u)) * R.oppRep (star (S.twist (star u))) :=
          (R.commute_rep_oppRep (S.twist (star u)) (star (S.twist (star u)))).symm.eq
      _ = S.rep (S.twist (star u)) *
            TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (S.twist (star u))) := by
          rw [R.oppRep_def, star_star]
  have hopp_eq : R.oppRep (star (S.twist (star u))) =
      TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (S.twist (star u))) := by
    rw [R.oppRep_def, star_star]
  have hmem_opp : ∀ z : S.dirac.domain,
      TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (S.twist (star u))) z ∈
        S.dirac.domain := by
    intro z
    rw [← hopp_eq]
    exact R.oppRep_mem_domain _ z
  have hdom : twistAdjoint K U x ∈ S.dirac.domain := by
    rw [hstar_U_K]
    change S.rep (S.twist (star u))
      (TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (S.twist (star u))) (x : H)) ∈
      S.dirac.domain
    exact S.rep_mem_domain (S.twist (star u)) ⟨_, hmem_opp x⟩
  refine ⟨hdom, ?_⟩
  have hmid : ∀ z : S.dirac.domain,
      S.rep u (S.dirac ⟨S.rep (S.twist (star u)) z, S.rep_mem_domain _ z⟩) =
        Aρ (z : H) + S.dirac z := by
    intro z
    have htw2 : S.rep (S.twist (S.twist (star u))) = S.rep (star u) := by
      rw [htw, htw]; simp only [mul_assoc, hK.mul_self, mul_one]
      rw [← mul_assoc, hK.mul_self, one_mul]
    calc S.rep u (S.dirac ⟨S.rep (S.twist (star u)) z, S.rep_mem_domain _ z⟩)
        = S.rep u (S.twistedCommutator (S.twist (star u)) (z : H) +
            S.rep (S.twist (S.twist (star u))) (S.dirac z)) := by
          rw [S.apply_twistedCommutator_domain, sub_add_cancel]
      _ = S.rep u (S.twistedCommutator (S.twist (star u)) (z : H)) +
            (S.rep u * S.rep (star u)) (S.dirac z) := by
          rw [(S.rep u).map_add, htw2]; rfl
      _ = Aρ (z : H) + S.dirac z := by rw [hu1]; rfl
  have hUeq : U = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) * S.rep u := by
    simpa [U, R.oppRep_def] using (R.commute_rep_oppRep u (star u)).eq
  let y : S.dirac.domain :=
    ⟨TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep (S.twist (star u))) x, hmem_opp x⟩
  have hy_sub : (⟨twistAdjoint K U x, hdom⟩ : S.dirac.domain) =
      ⟨S.rep (S.twist (star u)) y, S.rep_mem_domain _ y⟩ :=
    Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T (x : H)) hstar_U_K)
  rw [hy_sub]
  change U (S.dirac ⟨S.rep (S.twist (star u)) y, S.rep_mem_domain _ y⟩) = _
  rw [hUeq]
  change TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u)
      (S.rep u (S.dirac ⟨S.rep (S.twist (star u)) y, S.rep_mem_domain _ y⟩)) = _
  rw [hmid y]
  have hJop : ∀ w : H,
      TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) w =
        R.conj (S.rep u (R.conj.symm w)) := fun w ↦
    TauCeti.SpectralTriple.antiunitaryConjCLM_apply _ _ _
  have hy_eq : (y : H) = R.conj (S.rep (S.twist (star u)) (R.conj.symm x)) :=
    TauCeti.SpectralTriple.antiunitaryConjCLM_apply _ _ _
  have hfirst : R.oppRep (star u) * (S.twistedCommutator (S.twist (star u)) *
      R.oppRep (star (S.twist (star u)))) = S.twistedCommutator (S.twist (star u)) := by
    have hfo := R.twisted_firstOrder (S.twist (star u)) (star (S.twist (star u)))
    have htw_star : S.rep (star (S.twistSymm (star (S.twist (star u))))) = S.rep (star u) := by
      rw [map_star S.rep, htwSymm_star_u, ← map_star S.rep]
    rw [star_star] at hfo
    rw [R.oppRep_def, R.oppRep_def, star_star, star_star, hfo, ← mul_assoc, htw_star,
      ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul, hu1]
    ext v
    simp [TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
  have hAρ_part : TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) (Aρ y) = Aρ x := by
    have hy_opp : (y : H) = R.oppRep (star (S.twist (star u))) x := by
      dsimp only [y]; rw [hopp_eq]
    rw [hJu, hy_opp]
    change (R.oppRep (star u) * Aρ * R.oppRep (star (S.twist (star u)))) x = Aρ x
    have hcomm_u : R.oppRep (star u) * (S.rep u * S.twistedCommutator (S.twist (star u))) =
        S.rep u * (R.oppRep (star u) * S.twistedCommutator (S.twist (star u))) := by
      have hc : R.oppRep (star u) * S.rep u = S.rep u * R.oppRep (star u) := by
        simpa [R.oppRep_def] using (R.commute_rep_oppRep u (star u)).symm.eq
      rw [← mul_assoc, hc, mul_assoc]
    calc (R.oppRep (star u) * Aρ * R.oppRep (star (S.twist (star u)))) x
        = (S.rep u * (R.oppRep (star u) * (S.twistedCommutator (S.twist (star u)) *
            R.oppRep (star (S.twist (star u)))))) x := by
          change ((R.oppRep (star u) * (S.rep u * S.twistedCommutator (S.twist (star u)))) *
            R.oppRep (star (S.twist (star u)))) x = _
          rw [hcomm_u, mul_assoc, mul_assoc]
      _ = Aρ x := by rw [hfirst]
  have hD_part : TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) (S.dirac y) =
      S.dirac x + ε₁ • R.conj (Aρ (R.conj.symm x)) := by
    have hDx_mem : S.rep (S.twist (star u)) (R.conj.symm x) ∈ S.dirac.domain :=
      S.rep_mem_domain _ ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩
    have hy_sub2 : y = ⟨R.conj (S.rep (S.twist (star u)) (R.conj.symm x)),
        R.conj_mem_domain ⟨_, hDx_mem⟩⟩ := Subtype.ext hy_eq
    have hDy : S.dirac y = ε₁ • R.conj (S.dirac ⟨_, hDx_mem⟩) := by
      rw [hy_sub2]; exact R.dirac_conj ⟨_, hDx_mem⟩
    rw [hJop, hDy, map_zsmul, map_zsmul (S.rep u), map_zsmul R.conj,
      R.conj.symm_apply_apply, hmid ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩, map_add,
      R.dirac_conj_symm x, map_zsmul, R.conj.apply_symm_apply, smul_add, smul_smul,
      ← sq, R.eps₁_sq, one_smul, add_comm]
  rw [map_add, hAρ_part, hD_part]
  exact Eq.trans (by abel)
    (TwistedSpectralTriple.twistedFluctuation_apply S.dirac Aρ R.conj ε₁ ⟨x.1, x.2⟩).symm

/-- **Type 2 twisted fluctuation** (§2.2, `L661`): for a `K`-unitary element `u ∈ A` and a
fundamental twist `K` implementing `S.twist`, setting `U_ρ := S.rep u * J (S.rep u) J⁻¹` and
`A_ρ := S.rep u * [D, star u]_ρ ∈ Ω¹_D(A, ρ)`, we have `U_ρ D U_ρ† = D_{A_ρ}` on
`S.dirac.domain`. -/
theorem twistedFluctuation_eq_type2 {A : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A]
    {S : TwistedSpectralTriple A H} {ε₀ ε₁ : ℤ} (R : S.RealStructure ε₀ ε₁)
    {K : H →L[ℂ] H} (hK : IsFundamentalTwist K)
    (htw : ∀ a : A, S.rep (S.twist a) = K * S.rep a * K)
    {u : A} (hu : IsKUnitary K (S.rep u)) (x : S.dirac.domain) :
    ∃ hdom : star (S.rep u * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u)) x ∈
        S.dirac.domain,
      (S.rep u * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u))
          (S.dirac ⟨_, hdom⟩) =
        TwistedSpectralTriple.twistedFluctuation S.dirac
          (S.rep u * S.twistedCommutator (star u)) R.conj ε₁ x := by
  have htw_u : twistAdjoint K (S.rep u) = S.rep (S.twist (star u)) := by
    rw [hK.twistAdjoint_eq, ← map_star S.rep, htw]
  have hu1 : S.rep u * S.rep (S.twist (star u)) = 1 := by
    rw [← htw_u]
    exact hu.1
  let U : H →L[ℂ] H := S.rep u * TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u)
  let Aρ : H →L[ℂ] H := S.rep u * S.twistedCommutator (star u)
  have hJu : TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) = R.oppRep (star u) := by
    rw [R.oppRep_def, star_star]
  have htwSymm_u : S.rep (star (S.twistSymm u)) = S.rep (S.twist (star u)) := by
    rw [map_star S.rep, ← S.regular_twist u]
  have hstar_U : star U = S.rep (star u) * R.oppRep u := by
    dsimp only [U]
    rw [hJu, star_mul, R.oppRep_def, star_star, TauCeti.SpectralTriple.star_antiunitaryConjCLM,
      ← map_star S.rep, ← R.oppRep_def]
    exact (R.commute_rep_oppRep (star u) u).symm.eq
  have hdom : star U x ∈ S.dirac.domain := by
    rw [hstar_U]
    change S.rep (star u) (R.oppRep u (x : H)) ∈ S.dirac.domain
    exact S.rep_mem_domain (star u) ⟨R.oppRep u x, R.oppRep_mem_domain u x⟩
  refine ⟨hdom, ?_⟩
  have hmid : ∀ z : S.dirac.domain,
      S.rep u (S.dirac ⟨S.rep (star u) z, S.rep_mem_domain _ z⟩) =
        Aρ (z : H) + S.dirac z := by
    intro z
    calc S.rep u (S.dirac ⟨S.rep (star u) z, S.rep_mem_domain _ z⟩)
        = S.rep u (S.twistedCommutator (star u) (z : H) +
            S.rep (S.twist (star u)) (S.dirac z)) := by
          rw [S.apply_twistedCommutator_domain, sub_add_cancel]
      _ = S.rep u (S.twistedCommutator (star u) (z : H)) +
            (S.rep u * S.rep (S.twist (star u))) (S.dirac z) := by
          rw [(S.rep u).map_add]; rfl
      _ = Aρ (z : H) + S.dirac z := by rw [hu1]; rfl
  have hUeq : U = TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) * S.rep u := by
    simpa [U, R.oppRep_def] using (R.commute_rep_oppRep u (star u)).eq
  let y : S.dirac.domain := ⟨R.oppRep u x, R.oppRep_mem_domain u x⟩
  have hy_sub : (⟨star U x, hdom⟩ : S.dirac.domain) =
      ⟨S.rep (star u) y, S.rep_mem_domain _ y⟩ :=
    Subtype.ext (congrArg (fun T : H →L[ℂ] H ↦ T (x : H)) hstar_U)
  rw [hy_sub]
  change U (S.dirac ⟨S.rep (star u) y, S.rep_mem_domain _ y⟩) = _
  rw [hUeq]
  change TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u)
      (S.rep u (S.dirac ⟨S.rep (star u) y, S.rep_mem_domain _ y⟩)) = _
  rw [hmid y]
  have hJop : ∀ w : H,
      TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) w =
        R.conj (S.rep u (R.conj.symm w)) := fun w ↦
    TauCeti.SpectralTriple.antiunitaryConjCLM_apply _ _ _
  have hy_eq : (y : H) = R.conj (S.rep (star u) (R.conj.symm x)) := by
    change R.oppRep u x = _
    rw [R.oppRep_def, TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
  have hfirst : R.oppRep (star u) * (S.twistedCommutator (star u) * R.oppRep u) =
      S.twistedCommutator (star u) := by
    have hfo := R.twisted_firstOrder (star u) u
    rw [R.oppRep_def, R.oppRep_def, star_star, hfo, ← mul_assoc, htwSymm_u,
      ← TauCeti.SpectralTriple.antiunitaryConjCLM_mul, hu1]
    ext v
    simp [TauCeti.SpectralTriple.antiunitaryConjCLM_apply]
  have hAρ_part : TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) (Aρ y) = Aρ x := by
    rw [hJu]
    dsimp only [y]
    change (R.oppRep (star u) * Aρ * R.oppRep u) x = Aρ x
    have hcomm_u : R.oppRep (star u) * (S.rep u * S.twistedCommutator (star u)) =
        S.rep u * (R.oppRep (star u) * S.twistedCommutator (star u)) := by
      have hc : R.oppRep (star u) * S.rep u = S.rep u * R.oppRep (star u) := by
        simpa [R.oppRep_def] using (R.commute_rep_oppRep u (star u)).symm.eq
      rw [← mul_assoc, hc, mul_assoc]
    calc (R.oppRep (star u) * Aρ * R.oppRep u) x
        = (S.rep u * (R.oppRep (star u) * (S.twistedCommutator (star u) * R.oppRep u))) x := by
          change ((R.oppRep (star u) * (S.rep u * S.twistedCommutator (star u))) *
            R.oppRep u) x = _
          rw [hcomm_u, mul_assoc, mul_assoc]
      _ = Aρ x := by rw [hfirst]
  have hD_part : TauCeti.SpectralTriple.antiunitaryConjCLM R.conj (S.rep u) (S.dirac y) =
      S.dirac x + ε₁ • R.conj (Aρ (R.conj.symm x)) := by
    have hDx_mem : S.rep (star u) (R.conj.symm x) ∈ S.dirac.domain :=
      S.rep_mem_domain _ ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩
    have hy_sub2 : y = ⟨R.conj (S.rep (star u) (R.conj.symm x)),
        R.conj_mem_domain ⟨_, hDx_mem⟩⟩ := Subtype.ext hy_eq
    have hDy : S.dirac y = ε₁ • R.conj (S.dirac ⟨_, hDx_mem⟩) := by
      rw [hy_sub2]; exact R.dirac_conj ⟨_, hDx_mem⟩
    rw [hJop, hDy, map_zsmul, map_zsmul (S.rep u), map_zsmul R.conj,
      R.conj.symm_apply_apply, hmid ⟨R.conj.symm x, R.conj_symm_mem_domain x⟩, map_add,
      R.dirac_conj_symm x, map_zsmul, R.conj.apply_symm_apply, smul_add, smul_smul,
      ← sq, R.eps₁_sq, one_smul, add_comm]
  rw [map_add, hAρ_part, hD_part]
  exact Eq.trans (by abel)
    (TwistedSpectralTriple.twistedFluctuation_apply S.dirac Aρ R.conj ε₁ ⟨x.1, x.2⟩).symm

end TwistedRealStructureSection

/-! ### 2. Twisted Clifford Relation and Reflections (§2.4 `SubsectwistCliffRel`) -/

section TwistedClifford

/-- **Twisted Clifford structure** (`EqDefTwCliff`, `L741–748`): a linear embedding `c : V →ₗ[k] A`,
an algebra automorphism `ρ : A ≃ₐ[k] A` restricting to an involution `ρV : V ≃ₗ[k] V`, and a
symmetric bilinear metric `g̃` satisfying `ρ(c u) * c v + c v * ρ(c u) = (2 * g̃ u v) • 1`. -/
structure TwistedCliffordRelation (k V A : Type*) [Field k] [AddCommGroup V] [Module k V]
    [Ring A] [Algebra k A] where
  /-- Embedding of `V` into the algebra `A`. -/
  cliff : V →ₗ[k] A
  /-- Symmetric bilinear metric `g̃` on `V`. -/
  metric : LinearMap.BilinForm k V
  /-- Symmetry of `g̃`. -/
  isSymm_metric : metric.IsSymm
  /-- Automorphism `ρ` on `A`. -/
  twistAlg : A ≃ₐ[k] A
  /-- Induced linear involution `ρV` on `V`. -/
  twistVec : V ≃ₗ[k] V
  /-- Intertwining `ρ(c(v)) = c(ρV(v))`. -/
  twistAlg_cliff (v : V) : twistAlg (cliff v) = cliff (twistVec v)
  /-- Involution property `ρV² = id_V`. -/
  twistVec_involutive (v : V) : twistVec (twistVec v) = v
  /-- Twisted Clifford relation `c(ρV u) * c v + c v * c(ρV u) = (2 * g̃ u v) • 1`. -/
  twisted_clifford_rel (u v : V) :
    cliff (twistVec u) * cliff v + cliff v * cliff (twistVec u) = (2 * metric u v) • (1 : A)

variable {k V A : Type*} [Field k] [AddCommGroup V] [Module k V] [Ring A] [Algebra k A]

/-- A **reflection** (`DefReflection`, `L753–756`) on `(V, g)` is a `g`-isometric involution
`r : V →ₗ[k] V`. -/
@[expose] def IsReflection (g : V → V → k) (r : V →ₗ[k] V) : Prop :=
  (∀ v : V, r (r v) = v) ∧ ∀ u v : V, g (r u) (r v) = g u v

/-- Definitional unfolding of `IsReflection`. -/
theorem isReflection_iff {g : V → V → k} {r : V →ₗ[k] V} :
    IsReflection g r ↔ (∀ v : V, r (r v) = v) ∧ ∀ u v : V, g (r u) (r v) = g u v := Iff.rfl

/-- The untwisted bilinear metric `g(u, v) := g̃(ρV u, v)` (`L773`). -/
@[expose] def TwistedCliffordRelation.untwistedMetric (T : TwistedCliffordRelation k V A) :
    LinearMap.BilinForm k V :=
  T.metric.compLeft T.twistVec.toLinearMap

@[simp] theorem TwistedCliffordRelation.untwistedMetric_apply
    (T : TwistedCliffordRelation k V A) (u v : V) :
    T.untwistedMetric u v = T.metric (T.twistVec u) v := rfl

/-- Untwisted Clifford relation `c u * c v + c v * c u = (2 * g u v) • 1` (`EqDefCliff`, `L788`). -/
theorem TwistedCliffordRelation.clifford_rel (T : TwistedCliffordRelation k V A) (u v : V) :
    T.cliff u * T.cliff v + T.cliff v * T.cliff u = (2 * T.untwistedMetric u v) • (1 : A) := by
  have h := T.twisted_clifford_rel (T.twistVec u) v
  rwa [T.twistVec_involutive] at h

/-- Proposition (`L758–768`): `ρV` is a reflection for `g̃`. -/
theorem TwistedCliffordRelation.isReflection_metric [NeZero (2 : k)] [Nontrivial A]
    [Module.IsTorsionFree k A] (T : TwistedCliffordRelation k V A) :
    IsReflection (fun u v ↦ T.metric u v) T.twistVec.toLinearMap := by
  refine ⟨T.twistVec_involutive, fun u v ↦ ?_⟩
  have h1 := congrArg T.twistAlg (T.twisted_clifford_rel u v)
  rw [map_add, map_mul, map_mul, T.twistAlg_cliff, T.twistAlg_cliff, T.twistVec_involutive,
    map_smul, map_one] at h1
  have h2 := T.twisted_clifford_rel (T.twistVec u) (T.twistVec v)
  rw [T.twistVec_involutive] at h2
  have heq : (2 * T.metric (T.twistVec u) (T.twistVec v)) • (1 : A) =
      (2 * T.metric u v) • (1 : A) :=
    h2.symm.trans h1
  have hsmul : (2 * T.metric (T.twistVec u) (T.twistVec v) - 2 * T.metric u v) • (1 : A) = 0 := by
    rw [sub_smul, heq, sub_self]
  have hscalar : 2 * T.metric (T.twistVec u) (T.twistVec v) - 2 * T.metric u v = 0 := by
    by_contra hnz
    exact one_ne_zero (smul_eq_zero_iff_right hnz |>.mp hsmul)
  have heqv := sub_eq_zero.mp hscalar
  exact mul_left_cancel₀ (NeZero.ne 2) heqv

/-- Symmetry of `g(u, v) = g̃(ρV u, v)` (`L776–779`). -/
theorem TwistedCliffordRelation.isSymm_untwistedMetric [NeZero (2 : k)] [Nontrivial A]
    [Module.IsTorsionFree k A] (T : TwistedCliffordRelation k V A) :
    T.untwistedMetric.IsSymm := ⟨fun u v ↦ by
  have href := T.isReflection_metric
  calc T.metric (T.twistVec u) v = T.metric v (T.twistVec u) := T.isSymm_metric.eq _ _
    _ = T.metric (T.twistVec v) (T.twistVec (T.twistVec u)) := (href.2 v (T.twistVec u)).symm
    _ = T.metric (T.twistVec v) u := by rw [T.twistVec_involutive]⟩

/-- Canonical algebra homomorphism `Cl(V, g) →ₐ[k] A` induced by `T.cliff`. -/
def TwistedCliffordRelation.toCliffordAlgHom [NeZero (2 : k)] (T : TwistedCliffordRelation k V A) :
    CliffordAlgebra T.untwistedMetric.toQuadraticMap →ₐ[k] A :=
  CliffordAlgebra.lift T.untwistedMetric.toQuadraticMap
    ⟨T.cliff, fun v ↦ by
      have h := T.clifford_rel v v
      rw [← two_smul k (T.cliff v * T.cliff v)] at h
      have hsq : T.cliff v * T.cliff v = T.untwistedMetric v v • (1 : A) := by
        have h' : (2 : k) • (T.cliff v * T.cliff v) =
            (2 : k) • (T.untwistedMetric v v • (1 : A)) := by
          simpa [smul_smul] using h
        have h2 : (2 : k) ≠ 0 := NeZero.ne 2
        calc T.cliff v * T.cliff v = ((2 : k)⁻¹ * 2) • (T.cliff v * T.cliff v) := by
              rw [inv_mul_cancel₀ h2, one_smul]
          _ = (2 : k)⁻¹ • ((2 : k) • (T.cliff v * T.cliff v)) := (smul_smul _ _ _).symm
          _ = (2 : k)⁻¹ • ((2 : k) • (T.untwistedMetric v v • (1 : A))) := by rw [h']
          _ = T.untwistedMetric v v • (1 : A) := by
              rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      simpa [Algebra.algebraMap_eq_smul_one] using hsq⟩

/-- `ρV` is also a reflection for the untwisted metric `g` (`L807`). -/
theorem TwistedCliffordRelation.isReflection_untwistedMetric [NeZero (2 : k)] [Nontrivial A]
    [Module.IsTorsionFree k A] (T : TwistedCliffordRelation k V A) :
    IsReflection (fun u v ↦ T.untwistedMetric u v) T.twistVec.toLinearMap := by
  refine ⟨T.twistVec_involutive, fun u v ↦ ?_⟩
  have h := T.isReflection_metric.2 (T.twistVec u) v
  simpa [untwistedMetric_apply, T.twistVec_involutive] using h

/-- Proposition (`L794–805`, `EqAutomPr`): `ρV` induces an involutive algebra automorphism of
`Cl(V, g)` preserving `g` (`ρ ∈ Aut(Cl(V, g))`). -/
@[expose] def TwistedCliffordRelation.cliffordAut [NeZero (2 : k)] [Nontrivial A]
    [Module.IsTorsionFree k A] (T : TwistedCliffordRelation k V A) :
    CliffordAlgebra T.untwistedMetric.toQuadraticMap ≃ₐ[k]
      CliffordAlgebra T.untwistedMetric.toQuadraticMap :=
  let iso : T.untwistedMetric.toQuadraticMap.IsometryEquiv T.untwistedMetric.toQuadraticMap :=
    { toLinearEquiv := T.twistVec
      map_app' := fun v ↦ T.isReflection_untwistedMetric.2 v v }
  CliffordAlgebra.equivOfIsometry iso

@[simp] theorem TwistedCliffordRelation.cliffordAut_ι [NeZero (2 : k)] [Nontrivial A]
    [Module.IsTorsionFree k A] (T : TwistedCliffordRelation k V A) (v : V) :
    T.cliffordAut (CliffordAlgebra.ι T.untwistedMetric.toQuadraticMap v) =
      CliffordAlgebra.ι T.untwistedMetric.toQuadraticMap (T.twistVec v) := by
  rw [cliffordAut, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  rfl

@[simp] theorem TwistedCliffordRelation.cliffordAut_cliffordAut [NeZero (2 : k)] [Nontrivial A]
    [Module.IsTorsionFree k A] (T : TwistedCliffordRelation k V A)
    (x : CliffordAlgebra T.untwistedMetric.toQuadraticMap) :
    T.cliffordAut (T.cliffordAut x) = x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [T.twistVec_involutive]
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- Reformulation in terms of `c̃(v) := K * c(v)` (`Eq 812`, `DefRelDeuxTwRel`):
`c̃(u) c̃(v) + ρ(c̃(v) c̃(u)) = 2 g̃(u, v) 1`. -/
theorem twistedClifford_tilde_rel (T : TwistedCliffordRelation k V A) (K : A)
    (hK : K * K = 1) (hρK : ∀ x : A, T.twistAlg x = K * x * K) (u v : V) :
    (K * T.cliff u) * (K * T.cliff v) +
        T.twistAlg ((K * T.cliff v) * (K * T.cliff u)) =
      (2 * T.metric u v) • (1 : A) := by
  have h1 : (K * T.cliff u) * (K * T.cliff v) = T.cliff (T.twistVec u) * T.cliff v := by
    have hu : T.cliff (T.twistVec u) = K * T.cliff u * K := by
      rw [← T.twistAlg_cliff, hρK]
    calc (K * T.cliff u) * (K * T.cliff v)
        = (K * T.cliff u * K) * T.cliff v := by simp only [mul_assoc]
      _ = T.cliff (T.twistVec u) * T.cliff v := by rw [← hu]
  have h2 : T.twistAlg ((K * T.cliff v) * (K * T.cliff u)) =
      T.cliff v * T.cliff (T.twistVec u) := by
    calc T.twistAlg ((K * T.cliff v) * (K * T.cliff u))
        = K * ((K * T.cliff v) * (K * T.cliff u)) * K := hρK _
      _ = (K * K) * T.cliff v * (K * T.cliff u * K) := by simp only [mul_assoc]
      _ = T.cliff v * T.cliff (T.twistVec u) := by
          rw [hK, one_mul, ← hρK, T.twistAlg_cliff]
  rw [h1, h2]
  exact T.twisted_clifford_rel u v

end TwistedClifford

end Papers.arxiv_2502_18105
