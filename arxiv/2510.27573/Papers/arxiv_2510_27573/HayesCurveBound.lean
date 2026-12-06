module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Kowalska, "Sárközy's theorem
   in $\mathbf{F}_2[x]$", arXiv:2510.27573, https://arxiv.org/abs/2510.27573. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierEuler
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
public import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
public import Papers.arxiv_2510_27573.HayesCyclotomic

import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# Hayes's Prime-Polynomial Exponential Sum Bound via Curve Riemann Hypothesis

Unconditional proof of Hayes's exponential sum bound over irreducible polynomials in
$\mathbf{F}_2[x]$ (`\label{grhlemma}` in Kowalska `arXiv:2510.27573`; Hayes 1966 Thm. 5.3 /
Lem. 7.1):

1. **Artin/Galois zeta polynomial divisibility**:
   `rayLPoly s ℓ χ` divides the cleared zeta polynomial of the ray-class Carlitz compositum
   `rField s ℓ` (`rayLPoly_dvd_zeta`).
2. **Curve Riemann Hypothesis bound on ray-character trace sums**:
   `norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero` yields `norm_monicTraceSum_rayWeight_le`.
3. **Major-arc prime exponential sum bound**:
   `hayes_prime_exp_sum_bound` (`\label{grhlemma}`).
-/

@[expose] public section

open scoped BigOperators IntermediateField LaurentSeries Polynomial PowerSeries
open TauCeti

namespace Papers.arxiv_2510_27573

open Finset IntermediateField IsLocalRing Place Polynomial Real FunctionField

private abbrev RayChar (s : F2X) (ℓ : ℕ) := RayGroup s ℓ →* ℂˣ
private noncomputable abbrev irredsLe := ZMod.monicIrredsLe (p := 2)
private noncomputable abbrev adicIrr {q : F2X} (hq : Irreducible q) := adicOfIrreducible hq
private noncomputable def placeOfPoly (q : F2X) : Place F2 K2 :=
  let _ := Classical.propDecidable; if hq : Irreducible q then adicIrr hq else infty F2
private noncomputable def fibPlaces (E : Type*) [Field E] [Algebra F2 E] [Algebra K2 E]
    [IsScalarTower F2 K2 E] [FiniteDimensional K2 E] (P : Place F2 K2) : Finset (Place F2 E) :=
  let _ := Classical.propDecidable; (finite_setOf_restrict_eq (k' := F2) (F' := E) F2 K2 P).toFinset
private noncomputable def dvdPolys (s : F2X) : Finset F2X :=
  let _ := Classical.propDecidable; (irredsLe s.natDegree).filter (· ∣ s)
private noncomputable abbrev rayTrace (s : F2X) (ℓ : ℕ) (χ : RayChar s ℓ) (k : ℕ) : ℂ :=
  ZMod.monicTraceSum (p := 2) (rayWeight s ℓ χ) k
private lemma mem_irredsLe {n : ℕ} {q : F2X} :
    q ∈ irredsLe n ↔ q.Monic ∧ Irreducible q ∧ q.natDegree ≤ n := ZMod.mem_monicIrredsLe
private lemma mem_fibPlaces {E : Type*} [Field E] [Algebra F2 E] [Algebra K2 E]
    [IsScalarTower F2 K2 E] [FiniteDimensional K2 E] {P : Place F2 K2} {Q : Place F2 E} :
    Q ∈ fibPlaces E P ↔ Q.restrict F2 K2 = P := by
  classical simp [fibPlaces, Set.Finite.mem_toFinset]

/-! ### 1. Artin/Galois Zeta Polynomial Divisibility and Curve RH Bound -/

section RayCompositumRH

open PowerSeries

private lemma exists_lift_rayClass {s : F2X} (hs : s ≠ 0) (ℓ m : ℕ) (hm : 1 ≤ m)
    (g : RayGroup s ℓ) : ∃ (f : F2X) (hfm : f.Monic) (hcop : IsCoprime f s),
      f.natDegree = s.natDegree + ℓ + m ∧ rayClassOf s ℓ f hfm.ne_zero hcop = g := by
  classical
  rcases g with ⟨a, v⟩; let hsm : s.Monic := monic_of_ne_zero hs
  let u_s : (ModInf ℓ)ˣ := (isUnit_mk_modInf_reverse hs ℓ).unit
  let w : ModInf ℓ := ((u_s⁻¹ * v : (ModInf ℓ)ˣ) : ModInf ℓ); let L := liftRev (ℓ + m) ℓ w
  have hlt := liftRev_mem_polyDegreeLt (ℓ + m) ℓ w; have hdeg_le : L.natDegree ≤ ℓ + m := by
    by_cases hL0 : L = 0; · simp [hL0]
    · exact Nat.lt_succ_iff.mp ((mem_polyDegreeLt_iff_natDegree_lt hL0).mp hlt)
  have hc : L.coeff (ℓ + m) = 1 := by
    rw [coeff_liftRev (by omega) _ le_rfl, ite_eq_left (by omega), Nat.sub_self,
      coeff_modByMonic_X_pow w.out (ℓ + 1) 0 (by omega)]
    obtain ⟨q_u, hq_u⟩ := isUnit_iff_exists_inv.mp
      (by rw [Ideal.Quotient.mk_out]; exact (u_s⁻¹ * v).isUnit : IsUnit (mkModInf ℓ w.out))
    obtain ⟨r_u, hr_u⟩ : (X : F2X) ^ (ℓ + 1) ∣ w.out * q_u.out - 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
        Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, sub_eq_zero, ← Ideal.Quotient.mk_out w,
        hq_u, map_one]
    have hprod0 : (w.out * q_u.out).coeff 0 = 1 := by
      have h0 := congrArg (fun p : F2X ↦ p.coeff 0) hr_u
      rwa [coeff_sub, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega), sub_eq_zero] at h0
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hprod0
    rcases zmod2_cases (w.out.coeff 0) with h0 | h1; · simp [h0] at hprod0
    exact h1
  have hld : L.natDegree = ℓ + m :=
    le_antisymm hdeg_le (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have hlm : L.Monic := by rw [Monic, leadingCoeff, hld, hc]
  let f : F2X := s * L + ((a : ModFin s).out %ₘ s)
  have hrem_deg : ((a : ModFin s).out %ₘ s).degree < (s * L).degree := by
    refine (degree_modByMonic_lt _ hsm).trans_le ?_; rw [degree_mul, degree_eq_natDegree hs,
      degree_eq_natDegree hlm.ne_zero]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hfm : f.Monic := by
    dsimp only [f]; rw [Monic, add_comm, leadingCoeff_add_of_degree_lt hrem_deg]
    exact (hsm.mul hlm).leadingCoeff
  have hfd : f.natDegree = s.natDegree + ℓ + m := by
    rw [natDegree_add_eq_left_of_degree_lt hrem_deg, hsm.natDegree_mul hlm, hld]; omega
  have hmk : mkMod s f = (a : ModFin s) := by
    dsimp only [f]; rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
      rfl), zero_mul, zero_add, mk_modByMonic_eq]; exact Quotient.out_eq' (a : ModFin s)
  have hcop_f : IsCoprime f s := by rw [← isUnit_mk_modFin_iff, hmk]; exact a.isUnit
  refine ⟨f, hfm, hcop_f, hfd, ?_⟩; ext
  · exact hmk
  · change mkModInf ℓ f.reverse = (v : ModInf ℓ)
    have hrev := reverse_add_of_degree_lt hrem_deg
    rw [hsm.natDegree_mul hlm, hld, reverse_mul_of_domain] at hrev
    have hmk' := congrArg (mkModInf ℓ) hrev; rw [map_add, map_mul] at hmk'
    have hzero : mkModInf ℓ
        ((X : F2X) ^ (s.natDegree + (ℓ + m) - ((a : ModFin s).out %ₘ s).natDegree) *
          ((a : ModFin s).out %ₘ s).reverse) = 0 := by
      rcases eq_or_ne ((a : ModFin s).out %ₘ s) 0 with hr0 | hr0
      · simp [hr0]
      · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        refine dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
        have hr_lt : ((a : ModFin s).out %ₘ s).natDegree < s.natDegree :=
          (natDegree_lt_iff_degree_lt hr0).mpr
            ((degree_eq_natDegree hs) ▸ degree_modByMonic_lt _ hsm); omega
    rw [hzero, add_zero] at hmk'
    have hL_rev : mkModInf ℓ L.reverse = w := by
      rw [← Ideal.Quotient.mk_out w, Ideal.Quotient.eq, Ideal.mem_span_singleton,
        Polynomial.X_pow_dvd_iff]
      intro j hj
      rw [coeff_sub, coeff_reverse, revAt_le (by omega : j ≤ L.natDegree), hld,
        coeff_liftRev (by omega) _ (by omega), ite_eq_left (by omega),
        show ℓ + m - (ℓ + m - j) = j by omega,
        coeff_modByMonic_X_pow w.out (ℓ + 1) j hj, sub_self]
    rw [hmk', hL_rev]
    change (u_s : ModInf ℓ) * ((u_s⁻¹ * v : (ModInf ℓ)ˣ) : ModInf ℓ) = (v : ModInf ℓ)
    rw [← Units.val_mul, mul_inv_cancel_left]

private lemma exists_gal_coprime {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    {g : F2X} (hgm : g.Monic) (hcop : IsCoprime g s) :
    ∃ σ : rField s ℓ ≃ₐ[K2] rField s ℓ,
      rayGalHom hs ℓ σ = rayClassOf s ℓ g hgm.ne_zero hcop ∧
      ∀ c : _root_.algebraicClosure F2 (rField s ℓ), σ c.1 = c.1 ^ (2 ^ g.natDegree) := by
  classical
  let _ := finiteDimensional_rayCarlitzField hs ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  suffices h : ∀ d : ℕ, ∀ f : F2X, f.natDegree = d → ∀ (hfm : f.Monic) (hcop_f : IsCoprime f s),
      ∃ σ : rField s ℓ ≃ₐ[K2] rField s ℓ, rayGalHom hs ℓ σ = rayClassOf s ℓ f hfm.ne_zero hcop_f ∧
        ∀ c : _root_.algebraicClosure F2 (rField s ℓ),
          σ c.1 = c.1 ^ (2 ^ d) from h g.natDegree g rfl hgm hcop
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hfd hfm hcop_f; rcases eq_or_ne d 0 with rfl | hd0
    · have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hfm hfd
      subst hf1; exact ⟨1, by rw [rayClassOf_one, map_one], fun _ ↦ by simp⟩
    · have hnu : ¬ IsUnit f := by
        rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hfm.ne_zero, hfd]; exact_mod_cast hd0
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hfm.ne_zero
      have hq_mon : q.Monic := monic_of_ne_zero hq_irr.ne_zero
      have hq_ndvd_s : ¬ q ∣ s := fun hqs ↦ hq_irr.not_isUnit (hcop_f.isUnit_of_dvd' hq_dvd hqs)
      have hcop_q : IsCoprime q s := hq_irr.coprime_iff_not_dvd.mpr hq_ndvd_s
      obtain ⟨_, Q, g_q, _, hg_frob, hray_q⟩ :=
        isUnramified_and_frobenius_rayCarlitzField hs ℓ hq_irr hq_ndvd_s
      let f' : F2X := f /ₘ q; have hf_mul : q * f' = f := by
        have h := modByMonic_add_div f q
        rwa [(modByMonic_eq_zero_iff_dvd hq_mon).mpr hq_dvd, zero_add] at h
      have hf'_mon : f'.Monic := by
        have hlc := congrArg leadingCoeff hf_mul
        rwa [leadingCoeff_mul, hq_mon.leadingCoeff, one_mul, hfm.leadingCoeff] at hlc
      have hf'_deg : f'.natDegree < d := by
        have hdeg := congrArg natDegree hf_mul; rw [hq_mon.natDegree_mul hf'_mon, hfd] at hdeg
        have hq_pos : 0 < q.natDegree := hq_irr.natDegree_pos; omega
      have hcop_f' : IsCoprime f' s := by rw [← hf_mul] at hcop_f; exact hcop_f.of_mul_left_right
      obtain ⟨σ', hσ'_ray, hσ'_act⟩ := ih f'.natDegree hf'_deg f' rfl hf'_mon hcop_f'
      refine ⟨g_q.1 * σ', ?_, fun c ↦ ?_⟩
      · rw [map_mul, hray_q, hσ'_ray,
          ← rayClassOf_mul hq_mon.ne_zero hf'_mon.ne_zero hcop_q hcop_f']; congr 1
      · have hc_int_alg : IsIntegral F2 c.1 := c.2
        have hc_int : c.1 ∈ Q.integers := Q.mem_integers_of_isIntegral (R := F2)
          (fun a ↦ by rcases zmod2_cases a with rfl | rfl <;> simp) hc_int_alg
        have hgq_c : g_q.1 c.1 = c.1 ^ (2 ^ q.natDegree) := by
          have hres_eq := residueAut_residue K2 Q g_q ⟨c.1, hc_int⟩; rw [hg_frob] at hres_eq
          have hdiff_sub : (⟨g_q.1 c.1 - c.1 ^ (2 ^ q.natDegree),
                Q.integers.sub_mem (g_q • (⟨c.1, hc_int⟩ : Q.integers)).2
                  (Q.integers.pow_mem hc_int _)⟩ : Q.integers) =
              (g_q • (⟨c.1, hc_int⟩ : Q.integers)) -
                (⟨c.1, hc_int⟩ : Q.integers) ^ (2 ^ q.natDegree) := Subtype.ext rfl
          have hdiff_max : (⟨g_q.1 c.1 - c.1 ^ (2 ^ q.natDegree),
                Q.integers.sub_mem (g_q • (⟨c.1, hc_int⟩ : Q.integers)).2
                  (Q.integers.pow_mem hc_int _)⟩ : Q.integers) ∈ maximalIdeal Q.integers := by
            rw [← residue_eq_zero_iff, hdiff_sub, RingHom.map_sub, RingHom.map_pow, hres_eq,
              sub_self]
          by_contra hne
          have h1_int := IsIntegral.map (g_q.1.restrictScalars F2).toAlgHom hc_int_alg
          have hord0 : Q.ord (g_q.1 c.1 - c.1 ^ (2 ^ q.natDegree)) = 0 :=
            Q.ord_eq_zero_of_isAlgebraic
              ((h1_int.sub (hc_int_alg.pow (2 ^ q.natDegree))).isAlgebraic)
          have hval_lt := (mem_maximalIdeal_iff_valuation_lt_one Q).mp hdiff_max
          rw [Q.valuation_eq_exp_neg_ord (sub_ne_zero.mpr hne), hord0, neg_zero,
            WithZero.exp_zero] at hval_lt; exact lt_irrefl _ hval_lt
        rw [AlgEquiv.mul_apply, hσ'_act c, map_pow, hgq_c, ← pow_mul, ← pow_add]; congr 2
        have hdeg := congrArg natDegree hf_mul
        rw [hq_mon.natDegree_mul hf'_mon, hfd] at hdeg; omega

private noncomputable def rayGalEquiv {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    (rField s ℓ ≃ₐ[K2] rField s ℓ) ≃* RayGroup s ℓ :=
  MulEquiv.ofBijective (rayGalHom hs ℓ) ⟨rayGalHom_injective hs ℓ, fun g ↦ by
    obtain ⟨f, hfm, hcop, _, hray⟩ := exists_lift_rayClass hs ℓ 1 le_rfl g
    obtain ⟨σ, hσ, _⟩ := exists_gal_coprime hs ℓ hfm hcop; exact ⟨σ, hσ.trans hray⟩⟩

private lemma finrank_dvd_of_frob_fix {k L' : Type*} [Field k] [Finite k]
    [Field L'] [Algebra k L'] [FiniteDimensional k L'] [Algebra.IsSeparable k L']
    {N : ℕ} (hN : 0 < N) (hall : ∀ c : L', c ^ (Nat.card k ^ N) = c) :
    Module.finrank k L' ∣ N := by
  classical
  have hk_gt1 : 1 < Nat.card k := Finite.one_lt_card
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k L'
  let L := SplittingField ((X : k[X]) ^ (Nat.card k ^ N) - (X : k[X]))
  have hsplitL : IsSplittingField k L ((X : k[X]) ^ (Nat.card k ^ N) - (X : k[X])) := inferInstance
  obtain ⟨_, hrankL, _⟩ := natCard_eq_pow_of_isSplittingField_X_pow_sub_X hN hsplitL
  have hmin_dvd : minpoly k α ∣ ((X : k[X]) ^ (Nat.card k ^ N) - (X : k[X])) :=
    minpoly.dvd k α (by simp [hall α])
  have hmin_splits : ((minpoly k α).map (algebraMap k L)).Splits :=
    hsplitL.splits.of_dvd (map_ne_zero (fun h0 ↦ by
      have := congrArg (fun p : k[X] ↦ p.natDegree) h0
      rw [natDegree_X_pow_sub_X (Nat.one_lt_pow hN.ne' hk_gt1), natDegree_zero] at this
      exact absurd this (pow_ne_zero N (by omega)))) (map_dvd _ hmin_dvd)
  have hmin_deg : (minpoly k α).degree ≠ 0 := by
    rw [degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))]
    exact_mod_cast (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)).ne'
  obtain ⟨β, hβ⟩ := hmin_splits.exists_eval_eq_zero (by
    rwa [Polynomial.degree_map_eq_of_injective (algebraMap k L).injective])
  have hβ_aeval : aeval β (minpoly k α) = 0 := by rwa [aeval_def, ← eval_map]
  let e : L' ≃ₐ[k] k⟮α⟯ := topEquiv.symm.trans (equivOfEq hα.symm)
  let ψ : L' →ₐ[k] L := (AdjoinRoot.liftAlgHom (minpoly k α) (Algebra.ofId k L) β hβ_aeval).comp
    ((adjoinRootEquivAdjoin k (Algebra.IsIntegral.isIntegral α)).symm.toAlgHom.comp e.toAlgHom)
  let _ : Algebra L' L := ψ.toRingHom.toAlgebra; have _ : IsScalarTower k L' L :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  rw [← hrankL, ← Module.finrank_mul_finrank k L' L]; exact dvd_mul_right _ _

private lemma isIntegrallyClosedIn_rayCarlitzField {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    IsIntegrallyClosedIn F2 (rField s ℓ) := by
  classical
  let _ := finiteDimensional_rayCarlitzField hs ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  have hE : IsFunctionField F2 (rField s ℓ) := (IsFunctionField.ratFunc F2).finite_extension
  set kE := _root_.algebraicClosure F2 (rField s ℓ)
  have _ : FiniteDimensional F2 kE := hE.finiteDimensional_algebraicClosure
  have _ : Finite kE := Module.finite_of_finite F2
  have _ : Algebra.IsSeparable F2 kE := inferInstance
  have hdvd_deg (m : ℕ) (hm : 1 ≤ m) : Module.finrank F2 kE ∣ s.natDegree + ℓ + m := by
    obtain ⟨f, hfm, hcop, hfd, hray⟩ := exists_lift_rayClass hs ℓ m hm 1
    obtain ⟨σ, hσ_ray, hσ_act⟩ := exists_gal_coprime hs ℓ hfm hcop
    have hσ1 : σ = 1 := rayGalHom_injective hs ℓ (hσ_ray.trans (hray.trans (map_one _).symm))
    refine finrank_dvd_of_frob_fix (by omega) fun c ↦ Subtype.ext ?_
    have h1 := hσ_act c
    rw [hσ1, AlgEquiv.one_apply, hfd] at h1
    simpa [Nat.card_zmod] using h1.symm
  rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one]
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (hdvd_deg 1 le_rfl)).mpr
    (by simpa [Nat.add_assoc] using hdvd_deg 2 (by norm_num)))

private lemma traceSum_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ZMod.monicTraceSum (p := 2) (fun _ ↦ (1 : ℂ)) n = (2 : ℂ) ^ n := by
  have h1 : seqZeta (ZMod.monicTraceSum (p := 2) (fun _ ↦ (1 : ℂ))) =
      seqZeta (fun m ↦ (2 : ℂ) ^ m) := by
    rw [← ZMod.monicLSeries_eq_seqZeta (p := 2) rfl (fun _ _ _ _ ↦ by ring)]
    have heul : rescale (2 : ℂ) (eulerFactor ℂ 1) = seqZeta (fun m ↦ (2 : ℂ) ^ m) := by
      have hrat : PowerSeries.map (Rat.castHom ℂ) (eulerFactor ℚ 1) = eulerFactor ℂ 1 := by
        ext m; simp [coeff_eulerFactor]
      rw [← hrat, eulerFactor_eq_seqZeta one_pos, ZMod.map_ratCast_seqZeta, rescale_seqZeta]
      exact seqZeta_congr fun m _ ↦ by simp
    rw [← heul]; ext m
    rw [ZMod.coeff_monicLSeries, sum_const, nsmul_eq_mul, mul_one, ZMod.card_monicPolys,
      coeff_rescale, coeff_eulerFactor]; simp
  have hlog := congrArg logOf h1; rw [logOf_seqZeta, logOf_seqZeta] at hlog
  have hc := congrArg (PowerSeries.coeff n) hlog; simp only [PowerSeries.coeff_mk,
    Algebra.smul_def] at hc
  exact mul_left_cancel₀ (by rw [map_inv₀, map_natCast]; exact inv_ne_zero (by exact_mod_cast (by
    omega : n ≠ 0))) hc

private lemma sum_rayChars {s : F2X} (ℓ : ℕ) [Fintype (RayGroup s ℓ)]
    [DecidableEq (RayGroup s ℓ)] (x : RayGroup s ℓ) :
    let _ : Fintype (RayChar s ℓ) := Fintype.ofFinite _
    (∑ χ : RayChar s ℓ, ((χ x : ℂˣ) : ℂ)) =
      if x = 1 then (Fintype.card (RayGroup s ℓ) : ℂ) else 0 := by
  classical
  let _ : Fintype (RayChar s ℓ) := Fintype.ofFinite _; dsimp only; by_cases hx : x = 1
  · subst hx; simp only [↓reduceIte, map_one, Units.val_one, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
    rw [← Nat.card_eq_fintype_card, card_charGroup, Nat.card_eq_fintype_card]
  · rw [ite_eq_right hx]; exact sum_dual_char_eval_eq_zero hx

private lemma eulerProd_mul_seqZeta {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ S, 0 < d i) : (∏ i ∈ S, (1 - PowerSeries.X ^ d i : PowerSeries ℂ)) *
      seqZeta (fun n ↦ ∑ i ∈ S with d i ∣ n, (d i : ℂ)) = 1 := by
  have hmap : (∏ i ∈ S, PowerSeries.map (Rat.castHom ℂ) (eulerFactor ℚ (d i))) =
      seqZeta (fun n ↦ ∑ i ∈ S with d i ∣ n, (d i : ℂ)) := by
    have h := congrArg (PowerSeries.map (Rat.castHom ℂ)) (prod_eulerFactor_eq_seqZeta S d hd)
    rw [map_prod, ZMod.map_ratCast_seqZeta] at h
    exact h.trans (seqZeta_congr fun n _ ↦ by push_cast; rfl)
  rw [← hmap, ← prod_mul_distrib]; refine prod_eq_one fun i hi ↦ ?_
  have hdi : 0 < d i := hd i hi; ext m; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  have hce (r : ℕ) : coeff r (PowerSeries.map (Rat.castHom ℂ) (eulerFactor ℚ (d i))) =
      if d i ∣ r then (1 : ℂ) else 0 := by
    rw [PowerSeries.coeff_map, coeff_eulerFactor]; split_ifs <;> simp
  simp_rw [hce]; rcases eq_or_ne m 0 with rfl | hm0
  · simp [hdi.ne]
  · simp only [hm0, ↓reduceIte]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j r ↦ coeff j (1 - PowerSeries.X ^ d i : PowerSeries ℂ) *
        if d i ∣ r then (1 : ℂ) else 0)]
    have hterm : ∀ j ∈ range (m + 1), coeff j (1 - PowerSeries.X ^ d i : PowerSeries ℂ) *
          (if d i ∣ m - j then (1 : ℂ) else 0) =
        (if j = 0 then (if d i ∣ m then 1 else 0) else 0) -
          (if j = d i then (if d i ∣ m - d i then 1 else 0) else 0) := by
      intro j _; simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      by_cases hj0 : j = 0
      · subst hj0; simp [hdi.ne]
      · by_cases hjd : j = d i
        · subst hjd; simp [hdi.ne']; split_ifs <;> ring
        · simp [hj0, hjd]
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left (mem_range.mpr (by omega))]
    by_cases h1 : d i ∣ m
    · have h2 : d i ∈ range (m + 1) :=
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h1))
      simp [h1, h2, Nat.dvd_sub h1 (dvd_refl _)]
    · by_cases h2 : d i ∈ range (m + 1)
      · have h3 : ¬ d i ∣ m - d i := fun ⟨q, hq⟩ ↦ h1 ⟨q + 1, by
          have hle : d i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp h2); rw [mul_add, mul_one]; omega⟩
        simp [h1, h2, h3]
      · simp [h1, h2]

private lemma logOf_prod_sub (R : Multiset ℂ) :
    logOf (R.map fun ω ↦ (1 - PowerSeries.C ω * PowerSeries.X : PowerSeries ℂ)).prod =
      PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • -((R.map fun ω ↦ ω ^ m).sum) := by
  have hc1 : constantCoeff (R.map fun ω ↦ (1 - PowerSeries.C ω *
      PowerSeries.X : PowerSeries ℂ)).prod = 1 := by
    induction R using Multiset.induction with | empty => simp | cons ω S ih => simp [ih]
  rw [logOf_eq_mk_iff hc1]; induction R using Multiset.induction with
  | empty => ext m; simp
  | cons ω S ih =>
    have hcS : constantCoeff (S.map fun z ↦ (1 - PowerSeries.C z *
        PowerSeries.X : PowerSeries ℂ)).prod = 1 := by simpa using hc1
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Derivation.leibniz,
      map_sub, PowerSeries.derivative_one, PowerSeries.derivative_C, PowerSeries.derivative_X,
      mul_one, mul_zero, add_zero, zero_sub, smul_eq_mul]
    have hderiv_sum : (PowerSeries.mk fun m ↦ -(ω ^ (m + 1) + (S.map fun z ↦ z ^ (m + 1)).sum)) =
        (PowerSeries.mk fun m ↦ -(ω ^ (m + 1))) +
          (PowerSeries.mk fun m ↦ -((S.map fun z ↦ z ^ (m + 1)).sum)) := by
      ext m; simp only [PowerSeries.coeff_mk, map_add, neg_add_rev, add_comm]
    have hω_ode : -(PowerSeries.C ω) =
        (1 - PowerSeries.C ω * PowerSeries.X) * (PowerSeries.mk fun m ↦ -(ω ^ (m + 1))) := by
      ext m; rcases m with _ | m
      · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      · simp only [sub_mul, one_mul, map_sub, map_neg, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C,
          ite_eq_right (Nat.succ_ne_zero m), pow_succ']; ring
    rw [hderiv_sum, add_mul, ← ih hcS, hω_ode]; ring

private lemma fibre_deg_sum_eq {s q : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    [FiniteDimensional K2 (rField s ℓ)] [Fintype (RayChar s ℓ)]
    (hq : Irreducible q) (hndvd : ¬ q ∣ s) (n : ℕ) :
    (if q.natDegree ∣ n then
      (q.natDegree : ℂ) * ∑ ψ : RayChar s ℓ, (rayWeight s ℓ ψ q) ^ (n / q.natDegree)
    else 0) = ∑ Q ∈ fibPlaces (rField s ℓ) (adicIrr hq) with Q.degree ∣ n, (Q.degree : ℂ) := by
  classical
  let E := rField s ℓ; let _ : Fintype (ModFin s) := fintypeModFin hs
  let _ : Fintype (ModInf ℓ) := fintypeModFin (pow_ne_zero (ℓ + 1) X_ne_zero)
  let _ : Fintype (RayGroup s ℓ) := inferInstance; let _ := isGalois_rayCarlitzField hs ℓ
  have hK : IsFunctionField F2 K2 := IsFunctionField.ratFunc F2
  have hE : IsFunctionField F2 E := hK.finite_extension
  have hcard_gal : Fintype.card (RayGroup s ℓ) = Module.finrank K2 E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (rayGalEquiv hs ℓ).toEquiv,
      IsGalois.card_aut_eq_finrank K2 E]
  have hcop_q : IsCoprime q s := hq.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨hunr, Q₀, g₀, hQ₀, hg₀_frob, hray_q⟩ :=
    isUnramified_and_frobenius_rayCarlitzField hs ℓ hq hndvd
  let u_q : RayGroup s ℓ := rayClassOf s ℓ q hq.ne_zero hcop_q
  let f_q : ℕ := relativeDegree F2 K2 Q₀
  have hram₀ : ramificationIdx K2 Q₀ = 1 := ((isUnramified_iff _).mp hunr).2 Q₀ hQ₀ |>.1
  let P₀ := Q₀.restrict F2 K2
  have _ : Module.Finite F2 P₀.ResidueField := P₀.finiteDimensional_residueField hK
  have _ : Module.Finite F2 Q₀.ResidueField := Q₀.finiteDimensional_residueField hE
  have _ : Finite P₀.ResidueField := Module.finite_of_finite F2
  have _ : Finite Q₀.ResidueField := Module.finite_of_finite F2
  have _ : Algebra.IsSeparable P₀.ResidueField Q₀.ResidueField := inferInstance
  have hI₀_bot : Q₀.integers.inertiaSubgroup K2 = ⊥ := by
    have hc := card_inertiaSubgroup_eq_ramificationIdx_mul_finInsepDegree K2 Q₀
    rw [hram₀, one_mul, Algebra.IsSeparable.finInsepDegree_eq] at hc
    exact Subgroup.card_eq_one.mp hc
  have hord_iff (r : ℕ) : u_q ^ r = 1 ↔ f_q ∣ r := by
    have h1 : u_q ^ r = 1 ↔ g₀ ^ r = 1 := by
      dsimp only [u_q]; rw [← hray_q, ← map_pow]
      refine ⟨fun h ↦ Subtype.ext (rayGalHom_injective hs ℓ (h.trans (map_one _).symm)),
        fun h ↦ by rw [← Subtype.coe_inj, Subgroup.coe_pow, Subgroup.coe_one] at h; rw [h, map_one]⟩
    let FP := P₀.ResidueField; let FQ := Q₀.ResidueField
    let _ : Fintype FP := Fintype.ofFinite FP; let _ : Fintype FQ := Fintype.ofFinite FQ
    have hcard_FP : Fintype.card FP = 2 ^ q.natDegree := by
      rw [Module.card_eq_pow_finrank (K := F2) (V := FP), ZMod.card, ← degree_eq_finrank]
      dsimp only [P₀]; rw [hQ₀, degree_adicOfIrreducible hq]
    have hres_pow (t : ℕ) (y : FQ) : residueAut K2 Q₀ (g₀ ^ t) y = y ^ ((2 ^ q.natDegree) ^ t) := by
      induction t with | zero => simp | succ t ih =>
        rw [pow_succ', map_mul, AlgEquiv.mul_apply, ih, hg₀_frob, ← pow_mul, ← pow_succ]
    have h2 : g₀ ^ r = 1 ↔ ∀ y : FQ, y ^ ((2 ^ q.natDegree) ^ r) = y := by
      refine ⟨fun h y ↦ by rw [← hres_pow, h, map_one, AlgEquiv.one_apply], fun h ↦ ?_⟩
      rw [← Subgroup.mem_bot, ← hI₀_bot, ValuationSubring.mem_inertiaSubgroup_iff]; intro x
      have h3 := residueAut_residue K2 Q₀ (g₀ ^ r) x; rw [hres_pow, h] at h3; exact h3.symm
    rw [h1, h2]; refine ⟨fun hall ↦ ?_, fun hdvd y ↦ ?_⟩
    · rcases eq_or_ne r 0 with rfl | hr0
      · exact dvd_zero _
      · dsimp only [f_q]; rw [relativeDegree_def]
        refine finrank_dvd_of_frob_fix (Nat.pos_of_ne_zero hr0) fun y ↦ ?_
        rw [Nat.card_eq_fintype_card, hcard_FP]; exact hall y
    · obtain ⟨t, rfl⟩ := hdvd; have hfq : f_q = Module.finrank FP FQ := relativeDegree_def F2 K2 Q₀
      have hcfq : Fintype.card FQ = (2 ^ q.natDegree) ^ f_q := by
        rw [Module.card_eq_pow_finrank (K := FP) (V := FQ), hcard_FP, hfq]
      have hbase : y ^ ((2 ^ q.natDegree) ^ f_q) = y := by
        rw [← hcfq]; exact FiniteField.pow_card y
      clear h1 h2; induction t with | zero => simp | succ t ih =>
        rw [Nat.mul_succ, pow_add, pow_mul, ih, hbase]
  have hfin_q := finite_setOf_restrict_eq (k' := F2) (F' := E) F2 K2 (adicIrr hq)
  have hQ_deg (Q : Place F2 E) (hQ : Q ∈ fibPlaces E (adicIrr hq)) :
      Q.degree = q.natDegree * f_q := by
    have hQ' := mem_fibPlaces.mp hQ
    rw [degree_eq_degree_restrict_mul_relativeDegree F2 K2 Q, hQ',
      degree_adicOfIrreducible hq, relativeDegree_eq_of_restrict_eq (hQ'.trans hQ₀.symm)]
  have hfib_card : (fibPlaces E (adicIrr hq)).card * f_q = Fintype.card (RayGroup s ℓ) := by
    have hfund := ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := F2) (F := K2) Q₀
    have hset_eq : fibPlaces E (adicIrr hq) = hfin_q.toFinset := by
      ext Q; simp [mem_fibPlaces, Set.Finite.mem_toFinset]
    rw [hQ₀, hram₀, one_mul, Set.ncard_eq_toFinset_card _ hfin_q, ← hset_eq] at hfund
    rwa [hcard_gal]
  have hsum_char : (∑ ψ : RayChar s ℓ, (rayWeight s ℓ ψ q) ^ (n / q.natDegree)) =
      if f_q ∣ n / q.natDegree then (Fintype.card (RayGroup s ℓ) : ℂ) else 0 := by
    have hw_q (ψ : RayChar s ℓ) :
        (rayWeight s ℓ ψ q) ^ (n / q.natDegree) = ((ψ (u_q ^ (n / q.natDegree)) : ℂˣ) : ℂ) := by
      rw [rayWeight_of_coprime ψ hq.ne_zero hcop_q, map_pow, Units.val_pow_eq_pow_val]
    simp_rw [hw_q]
    have hchars_eq : (∑ ψ : RayChar s ℓ, ((ψ (u_q ^ (n / q.natDegree)) : ℂˣ) : ℂ)) =
        if u_q ^ (n / q.natDegree) = 1 then (Fintype.card (RayGroup s ℓ) : ℂ) else 0 := by
      convert sum_rayChars ℓ (u_q ^ (n / q.natDegree))
    rw [hchars_eq]; simp [hord_iff]
  rw [hsum_char]; by_cases hqn : q.natDegree ∣ n
  · rw [ite_eq_left hqn]
    have hdvd_iff : ∀ Q ∈ fibPlaces E (adicIrr hq), Q.degree ∣ n ↔ f_q ∣ n / q.natDegree :=
      fun Q hQ ↦ by rw [hQ_deg Q hQ]; exact ⟨fun h ↦ Nat.dvd_div_of_mul_dvd h,
        fun ⟨r, hr⟩ ↦ ⟨r, by rw [mul_assoc, ← hr, Nat.mul_div_cancel' hqn]⟩⟩
    split_ifs with hfn
    · rw [filter_true_of_mem fun Q hQ ↦ (hdvd_iff Q hQ).mpr hfn,
        sum_congr rfl fun Q hQ ↦ by rw [hQ_deg Q hQ, Nat.cast_mul],
        sum_const, nsmul_eq_mul, ← Nat.cast_mul, mul_left_comm, ← Nat.cast_mul, hfib_card,
        Nat.cast_mul]
    · rw [mul_zero]; exact (sum_eq_zero fun Q hQ ↦
        absurd ((hdvd_iff Q (mem_filter.mp hQ).1).mp (mem_filter.mp hQ).2) hfn).symm
  · rw [ite_eq_right hqn]; refine (sum_eq_zero fun Q hQ ↦ ?_).symm
    obtain ⟨hQ1, hQ2⟩ := mem_filter.mp hQ; rw [hQ_deg Q hQ1] at hQ2
    exact absurd (dvd_trans (dvd_mul_right q.natDegree f_q) hQ2) hqn

private noncomputable def badPlacesAbove {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    Finset (Place F2 (rField s ℓ)) := by
  classical
  let _ := finiteDimensional_rayCarlitzField hs ℓ
  exact (insert (infty F2) ((dvdPolys s).image placeOfPoly)).biUnion (fibPlaces (rField s ℓ))

private lemma placeDegreeDivSum_rayCarlitzField {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    [FiniteDimensional K2 (rField s ℓ)] [Fintype (RayChar s ℓ)] {n : ℕ} (hn : 1 ≤ n) :
    (placeDegreeDivSum F2 (rField s ℓ) n : ℂ) =
      (∑ Q ∈ badPlacesAbove hs ℓ with Q.degree ∣ n, (Q.degree : ℂ)) +
      ∑ q ∈ irredsLe n, if q.natDegree ∣ n then
        (q.natDegree : ℂ) * ∑ ψ : RayChar s ℓ, (rayWeight s ℓ ψ q) ^ (n / q.natDegree) else 0 := by
  classical
  let E := rField s ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  have hK : IsFunctionField F2 K2 := IsFunctionField.ratFunc F2
  have hE : IsFunctionField F2 E := hK.finite_extension
  let S_K : Finset (Place F2 K2) := insert (infty F2) ((dvdPolys s).image placeOfPoly)
  set S_E : Finset (Place F2 E) := badPlacesAbove hs ℓ
  have hSE_mem (Q : Place F2 E) : Q ∈ S_E ↔ Q.restrict F2 K2 ∈ S_K := by
    simp only [S_E, badPlacesAbove, S_K, mem_biUnion, mem_fibPlaces]
    exact ⟨fun ⟨_, hP, hQ⟩ ↦ hQ ▸ hP, fun h ↦ ⟨Q.restrict F2 K2, h, rfl⟩⟩
  let T_E : Finset (Place F2 E) := (finite_setOf_degree_le hE n).toFinset
  have htot : (placeDegreeDivSum F2 E n : ℂ) =
      ∑ Q ∈ T_E, if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
    have hnat : placeDegreeDivSum F2 E n = ∑ Q ∈ T_E, if Q.degree ∣ n then Q.degree else 0 := by
      rw [placeDegreeDivSum_def]; refine finsum_eq_sum_of_support_subset _ fun Q hQ ↦ ?_
      rw [Function.mem_support] at hQ; by_cases hd : Q.degree ∣ n
      · dsimp only [T_E]; rw [mem_coe, Set.Finite.mem_toFinset]; exact Nat.le_of_dvd (by omega) hd
      · simp [hd] at hQ
    rw [hnat, Nat.cast_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hpart : (∑ Q ∈ T_E, if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (∑ Q ∈ S_E with Q.degree ∣ n, (Q.degree : ℂ)) +
      ∑ Q ∈ T_E.filter (fun Q ↦ Q ∉ S_E), if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
    rw [← sum_filter_add_sum_filter_not T_E (fun Q ↦ Q ∈ S_E)]; congr 1
    rw [← sum_filter, filter_filter]; congr 1; ext Q
    simp only [T_E, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hS, hd⟩ ↦ ⟨hS, hd⟩, fun ⟨hS, hd⟩ ↦ ⟨Nat.le_of_dvd (by omega) hd, hS, hd⟩⟩
  rw [htot, hpart]; congr 1; let unram := (irredsLe n).filter (fun q ↦ ¬ q ∣ s)
  have hplace_irr {q : F2X} (hq : Irreducible q) : placeOfPoly q = adicIrr hq := by
    simp [placeOfPoly, hq]
  have hbi_eq : (T_E.filter (fun Q ↦ Q ∉ S_E)).filter (fun Q ↦ Q.degree ∣ n) =
      unram.biUnion fun q ↦ (fibPlaces E (placeOfPoly q)).filter (fun Q ↦ Q.degree ∣ n) := by
    ext Q; simp only [T_E, unram, mem_filter, mem_biUnion, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, mem_irredsLe, mem_fibPlaces]
    refine ⟨fun ⟨⟨_, hnot_SE⟩, hdvd⟩ ↦ ?_, fun ⟨q, ⟨⟨hqm, hqi, _⟩, hndvd⟩, hQ', hdvd⟩ ↦ ?_⟩
    · have hnot_inf : Q.restrict F2 K2 ≠ infty F2 :=
        fun hinf ↦ hnot_SE ((hSE_mem Q).mpr (mem_insert.mpr (Or.inl hinf)))
      obtain ⟨q, hqi, hPq⟩ := (eq_infty_or_exists_eq_adicOfIrreducible
        (Q.restrict F2 K2)).resolve_left hnot_inf
      have hndvd : ¬ q ∣ s := fun hqs ↦ hnot_SE ((hSE_mem Q).mpr (mem_insert.mpr (Or.inr
        (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_irredsLe.mpr
          ⟨monic_of_ne_zero hqi.ne_zero, hqi, natDegree_le_of_dvd hqs hs⟩, hqs⟩,
          (hplace_irr hqi).trans hPq.symm⟩))))
      have hdeg_div : q.natDegree ∣ Q.degree := by
        rw [← degree_adicOfIrreducible hqi, ← hPq]
        exact ⟨relativeDegree F2 K2 Q, degree_eq_degree_restrict_mul_relativeDegree F2 K2 Q⟩
      exact ⟨q, ⟨⟨monic_of_ne_zero hqi.ne_zero, hqi, Nat.le_of_dvd (by omega) (dvd_trans
        hdeg_div hdvd)⟩, hndvd⟩, hPq.trans (hplace_irr hqi).symm, hdvd⟩
    · rw [hplace_irr hqi] at hQ'
      refine ⟨⟨Nat.le_of_dvd (by omega) hdvd, fun hmem ↦ ?_⟩, hdvd⟩
      rw [hSE_mem, hQ', mem_insert, mem_image] at hmem; rcases hmem with hinf | ⟨r, hr, hr_eq⟩
      · exact adicOfIrreducible_ne_infty hqi hinf
      · obtain ⟨hr1, hrs⟩ := mem_filter.mp hr; obtain ⟨hrm, hri, _⟩ := mem_irredsLe.mp hr1
        rw [hplace_irr hri] at hr_eq
        exact hndvd ((eq_of_monic_of_associated hqm hrm
          ((adicOfIrreducible_eq_adicOfIrreducible_iff hqi hri).mp hr_eq.symm)) ▸ hrs)
  have hdisj_unram : Set.PairwiseDisjoint (unram : Set F2X) fun q ↦
      (fibPlaces E (placeOfPoly q)).filter (fun Q ↦ Q.degree ∣ n) := by
    intro q₁ hq₁ q₂ hq₂ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro Q h1 h2
    have hq₁i := (mem_irredsLe.mp (mem_filter.mp hq₁).1).2.1
    have hq₂i := (mem_irredsLe.mp (mem_filter.mp hq₂).1).2.1
    have hq₁m := (mem_irredsLe.mp (mem_filter.mp hq₁).1).1
    have hq₂m := (mem_irredsLe.mp (mem_filter.mp hq₂).1).1
    have hp1 := mem_fibPlaces.mp (mem_filter.mp h1).1
    have hp2 := mem_fibPlaces.mp (mem_filter.mp h2).1
    rw [hplace_irr hq₁i] at hp1; rw [hplace_irr hq₂i] at hp2
    exact hne (eq_of_monic_of_associated hq₁m hq₂m
      ((adicOfIrreducible_eq_adicOfIrreducible_iff hq₁i hq₂i).mp (hp1.symm.trans hp2)))
  rw [← sum_filter, hbi_eq, sum_biUnion hdisj_unram]
  have hsum_unram :
      (∑ q ∈ unram, ∑ Q ∈ fibPlaces E (placeOfPoly q) with Q.degree ∣ n, (Q.degree : ℂ)) =
      ∑ q ∈ unram, if q.natDegree ∣ n then
        (q.natDegree : ℂ) * ∑ ψ : RayChar s ℓ, (rayWeight s ℓ ψ q) ^ (n / q.natDegree) else 0 := by
    refine sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq1, hndvd⟩ := mem_filter.mp hq; obtain ⟨_, hqi, _⟩ := mem_irredsLe.mp hq1
    rw [hplace_irr hqi]; exact (fibre_deg_sum_eq hs ℓ hqi hndvd n).symm
  rw [hsum_unram]; symm; rw [← sum_filter_add_sum_filter_not (irredsLe n) (fun q ↦ ¬ q ∣ s)]
  have hzero_dvd : (∑ q ∈ (irredsLe n).filter (fun q ↦ ¬ ¬ q ∣ s), if q.natDegree ∣ n then
        (q.natDegree : ℂ) *
          ∑ ψ : RayChar s ℓ, (rayWeight s ℓ ψ q) ^ (n / q.natDegree) else 0) = 0 := by
    refine sum_eq_zero fun q hq ↦ ?_; obtain ⟨hq1, hqs⟩ := mem_filter.mp hq; rw [not_not] at hqs
    obtain ⟨_, hqi, _⟩ := mem_irredsLe.mp hq1; split_ifs with hdvd
    · have hdiv_pos : 0 < n / q.natDegree :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hqi.natDegree_pos
      have hw0 (ψ : RayChar s ℓ) : rayWeight s ℓ ψ q = 0 :=
        rayWeight_of_not ψ fun h ↦ (hqi.coprime_iff_not_dvd.mp h.2) hqs
      simp [hw0, hdiv_pos.ne']
    · rfl
  rw [hzero_dvd, add_zero]

private lemma trace_rayWeight_one_add {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ZMod.monicTraceSum (p := 2) (rayWeight s ℓ 1) n +
      (∑ q ∈ dvdPolys s with q.natDegree ∣ n, (q.natDegree : ℂ)) = (2 : ℂ) ^ n := by
  classical
  rw [← traceSum_one_eq hn, ZMod.monicTraceSum_def, ZMod.monicTraceSum_def]
  have hfilt_eq : (dvdPolys s).filter (fun q ↦ q.natDegree ∣ n) =
      (irredsLe n).filter (fun q ↦ q.natDegree ∣ n ∧ q ∣ s) := by
    ext q; simp only [mem_filter, dvdPolys, mem_irredsLe]
    exact ⟨fun ⟨⟨⟨hm, hi, _⟩, hqs⟩, hdvd⟩ ↦ ⟨⟨hm, hi, Nat.le_of_dvd (by omega) hdvd⟩, hdvd,
      hqs⟩, fun ⟨⟨hm, hi, _⟩, hdvd, hqs⟩ ↦ ⟨⟨⟨hm, hi, natDegree_le_of_dvd hqs hs⟩, hqs⟩, hdvd⟩⟩
  rw [hfilt_eq, sum_filter, ← sum_add_distrib]; refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨_, hqi, _⟩ := mem_irredsLe.mp hq; split_ifs with hdvd hconj
  · have hncop : ¬ IsCoprime q s := fun hc ↦ hqi.not_isUnit (hc.isUnit_of_dvd' dvd_rfl hconj.2)
    have hpos : 0 < n / q.natDegree :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hqi.natDegree_pos
    have hw0 : rayWeight s ℓ 1 q = 0 := rayWeight_of_not 1 fun h ↦ hncop h.2
    rw [hw0, zero_pow hpos.ne', mul_zero, zero_add, one_pow, mul_one]
  · have hw1 : rayWeight s ℓ 1 q = 1 := by
      rw [rayWeight_of_coprime 1 hqi.ne_zero
        (hqi.coprime_iff_not_dvd.mpr fun hqs ↦ hconj ⟨hdvd, hqs⟩)]; simp
    rw [hw1, one_pow, mul_one, add_zero]
  · simp_all
  · simp

private lemma trace_identity_rayCarlitzField {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    [FiniteDimensional K2 (rField s ℓ)] [Fintype (RayChar s ℓ)]
    [DecidableEq (RayChar s ℓ)] {n : ℕ} (hn : 1 ≤ n) :
    (1 + (2 : ℂ) ^ n) + (∑ ψ ∈ (univ.erase (1 : RayChar s ℓ)), rayTrace s ℓ ψ n) +
      (∑ Q ∈ badPlacesAbove hs ℓ with Q.degree ∣ n, (Q.degree : ℂ)) =
    (1 + (placeDegreeDivSum F2 (rField s ℓ) n : ℂ)) +
      (∑ q ∈ dvdPolys s with q.natDegree ∣ n, (q.natDegree : ℂ)) := by
  classical
  have hsum_all_chars : (∑ ψ : RayChar s ℓ, rayTrace s ℓ ψ n) =
      ∑ q ∈ irredsLe n, if q.natDegree ∣ n then
        (q.natDegree : ℂ) * ∑ ψ : RayChar s ℓ, (rayWeight s ℓ ψ q) ^ (n / q.natDegree) else 0 := by
    simp_rw [ZMod.monicTraceSum_def]; rw [sum_comm]
    exact sum_congr rfl fun q _ ↦ by split_ifs <;> simp [mul_sum]
  rw [placeDegreeDivSum_rayCarlitzField hs ℓ hn, ← hsum_all_chars,
    ← add_sum_erase univ (fun ψ : RayChar s ℓ ↦ rayTrace s ℓ ψ n) (mem_univ 1),
    ← trace_rayWeight_one_add hs ℓ hn]
  abel

private lemma poly_coe_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (((∏ i ∈ s, f i : ℂ[X]) : PowerSeries ℂ)) = ∏ i ∈ s, ((f i : ℂ[X]) : PowerSeries ℂ) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

-- Power-series clearing of denominators for the Artin/Galois zeta identity
private lemma rayLPoly_dvd_zeta {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    {χ : RayGroup s ℓ →* ℂˣ} (hχ : χ ≠ 1) :
    rayLPoly s ℓ χ ∣ ((zetaPolynomial F2 (rField s ℓ)).map (Int.castRingHom ℂ)) *
      ∏ Q ∈ badPlacesAbove hs ℓ, (1 - Polynomial.X ^ Q.degree) := by
  classical
  let _ : Fintype (ModFin s) := fintypeModFin hs
  let _ : Fintype (ModInf ℓ) := fintypeModFin (pow_ne_zero (ℓ + 1) X_ne_zero)
  let _ : Fintype (RayChar s ℓ) := Fintype.ofFinite _; set E := rField s ℓ
  let _ := finiteDimensional_rayCarlitzField hs ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  have _ : Algebra.IsIntegral K2 E := Algebra.IsIntegral.of_finite _ _
  have hK : IsFunctionField F2 K2 := IsFunctionField.ratFunc F2
  have hE : IsFunctionField F2 E := hK.finite_extension
  have hex : IsIntegrallyClosedIn F2 E := isIntegrallyClosedIn_rayCarlitzField hs ℓ
  obtain ⟨D₁, hD₁⟩ := exists_divisor_degree_eq_one hE hex
  set ne1 : Finset (RayChar s ℓ) := univ.erase 1
  set S_poly : Finset F2X := dvdPolys s
  set S_E : Finset (Place F2 E) := badPlacesAbove hs ℓ
  set P1 : PowerSeries ℂ := 1 - PowerSeries.X
  set P2 : PowerSeries ℂ := 1 - PowerSeries.C (2 : ℂ) * PowerSeries.X
  set PE : PowerSeries ℂ := ∏ Q ∈ S_E, (1 - PowerSeries.X ^ Q.degree : PowerSeries ℂ)
  set PS : PowerSeries ℂ := ∏ q ∈ S_poly, (1 - PowerSeries.X ^ q.natDegree : PowerSeries ℂ)
  set LP : PowerSeries ℂ := ∏ ψ ∈ ne1, ((rayLPoly s ℓ ψ : ℂ[X]) : PowerSeries ℂ)
  have hL_prod : seqZeta (fun n ↦ ∑ ψ ∈ ne1, ZMod.monicTraceSum (p :=
    2) (rayWeight s ℓ ψ) n) = LP := by
    rw [seqZeta_sum]; refine prod_congr rfl fun ψ hψ ↦ ?_
    rw [← ZMod.monicLSeries_eq_seqZeta (p := 2) (rayWeight_one s ℓ ψ)
      (fun _ _ _ _ ↦ rayWeight_mul s ℓ ψ _ _), coe_rayLPoly_eq hs ℓ (mem_erase.mp hψ).1]
  have hSE_prod := eulerProd_mul_seqZeta S_E (fun Q ↦ Q.degree)
    (fun Q _ ↦ Q.one_le_degree_of_isFunctionField hE)
  have hSpoly_prod := eulerProd_mul_seqZeta S_poly (fun q ↦ q.natDegree) (fun q hq ↦ by
    dsimp only [S_poly, dvdPolys] at hq
    exact (mem_irredsLe.mp (mem_filter.mp hq).1).2.1.natDegree_pos)
  have h1_prod : P1 * seqZeta (fun _ ↦ (1 : ℂ)) = 1 := by
    simpa [P1] using eulerProd_mul_seqZeta ({()} : Finset Unit) (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  have hzeta_E : (P1 * P2) * seqZeta (fun n ↦ (placeDegreeDivSum F2 E n : ℂ)) =
      (((zetaPolynomial F2 E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) := by
    have hmap1 : PowerSeries.map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) (zetaSeries F2 E)) =
        map (Int.castRingHom ℂ) (zetaSeries F2 E) := by ext m; simp
    have hseq_rat :
        PowerSeries.map (Rat.castHom ℂ) (seqZeta fun n ↦ (placeDegreeDivSum F2 E n : ℚ)) =
        seqZeta (fun n ↦ (placeDegreeDivSum F2 E n : ℂ)) :=
      ZMod.map_ratCast_seqZeta (fun n ↦ (placeDegreeDivSum F2 E n : ℚ))
    have hpoly_coe : (((zetaPolynomial F2 E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) ((zetaPolynomial F2 E : ℤ[X]) : PowerSeries ℤ) := by
      ext m; simp
    rw [← hseq_rat, ← map_zetaSeries_eq_seqZeta hE, hmap1, hpoly_coe,
      coe_zetaPolynomial hE ⟨D₁, hD₁⟩, clearedZetaSeries_def]; dsimp only [P1, P2]
    ext m; simp [map_ofNat]
  have hrearr1 : ∀ a b c d e f g h : PowerSeries ℂ,
      a * ((a * b) * c * d * ((e * f) * g * h)) =
        (a * e) * (b * f) * (c * h) * (a * g * d) := fun _ _ _ _ _ _ _ _ ↦ by ac_rfl
  have hrearr2 : ∀ a b c d e f g : PowerSeries ℂ,
      a * ((a * b) * c * d * ((e * f) * g)) =
        ((a * b) * f) * (d * g) * (a * e) * c := fun _ _ _ _ _ _ _ ↦ by ac_rfl
  have h2 : P2 * seqZeta (fun n ↦ (2 : ℂ) ^ n) = 1 := by
    have h2_seq : seqZeta (fun n ↦ (2 : ℂ) ^ n * 1) = seqZeta (fun n ↦ (2 : ℂ) ^ n) :=
      seqZeta_congr fun n _ ↦ mul_one ((2 : ℂ) ^ n)
    have hsc := congrArg (rescale (2 : ℂ)) h1_prod
    rw [map_mul, map_sub, map_one, rescale_X, rescale_seqZeta] at hsc
    exact (congrArg ((1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) * ·) h2_seq).symm.trans hsc
  have hseq_eq : seqZeta (((fun _ ↦ (1 : ℂ)) + fun n ↦ (2 : ℂ) ^ n) +
      (fun n ↦ ∑ ψ ∈ ne1, ZMod.monicTraceSum (p := 2) (rayWeight s ℓ ψ) n) +
      (fun n ↦ ∑ Q ∈ S_E with Q.degree ∣ n, (Q.degree : ℂ))) =
    seqZeta (((fun _ ↦ (1 : ℂ)) + fun n ↦ (placeDegreeDivSum F2 E n : ℂ)) +
      (fun n ↦ ∑ q ∈ S_poly with q.natDegree ∣ n, (q.natDegree : ℂ))) :=
    seqZeta_congr fun n hn ↦
      trace_identity_rayCarlitzField hs ℓ (Nat.one_le_iff_ne_zero.mpr hn)
  rw [seqZeta_add, seqZeta_add, seqZeta_add, seqZeta_add, seqZeta_add, hL_prod] at hseq_eq
  have hmul_clear := congrArg (fun F : PowerSeries ℂ ↦ P1 * ((P1 * P2) * PE * PS * F)) hseq_eq
  change P1 * ((P1 * P2) * PE * PS * ((seqZeta (fun _ ↦ (1 : ℂ)) * seqZeta (fun n ↦ (2 : ℂ) ^ n)) *
      LP * seqZeta (fun n ↦ ∑ Q ∈ S_E with Q.degree ∣ n, (Q.degree : ℂ)))) =
    P1 * ((P1 * P2) * PE * PS * ((seqZeta (fun _ ↦ (1 : ℂ)) *
      seqZeta (fun n ↦ (placeDegreeDivSum F2 E n : ℂ))) *
      seqZeta (fun n ↦ ∑ q ∈ S_poly with q.natDegree ∣ n, (q.natDegree : ℂ)))) at hmul_clear
  conv_lhs at hmul_clear => rw [hrearr1, h1_prod, h2, hSE_prod, one_mul, one_mul, one_mul]
  conv_rhs at hmul_clear => rw [hrearr2, hzeta_E, hSpoly_prod, h1_prod, mul_one, mul_one]
  have hLHS_poly : P1 * LP * PS =
      (((1 - Polynomial.X) * (∏ ψ ∈ ne1, rayLPoly s ℓ ψ) *
        ∏ q ∈ S_poly, (1 - Polynomial.X ^ q.natDegree) : ℂ[X]) : PowerSeries ℂ) := by
    dsimp only [P1, LP, PS]
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, poly_coe_prod, poly_coe_prod]
    congr 1; refine prod_congr rfl fun q _ ↦ ?_
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  have hRHS_poly : (((zetaPolynomial F2 E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) *
        PE =
      ((((zetaPolynomial F2 E).map (Int.castRingHom ℂ)) *
        ∏ Q ∈ S_E, (1 - Polynomial.X ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) := by
    dsimp only [PE]; rw [Polynomial.coe_mul, poly_coe_prod]
    congr 1; refine prod_congr rfl fun Q _ ↦ ?_
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hLHS_poly, hRHS_poly] at hmul_clear
  have hpoly_eq : ((1 - Polynomial.X) * (∏ ψ ∈ ne1, rayLPoly s ℓ ψ) *
        ∏ q ∈ S_poly, (1 - Polynomial.X ^ q.natDegree) : ℂ[X]) =
      ((zetaPolynomial F2 E).map (Int.castRingHom ℂ)) *
        ∏ Q ∈ S_E, (1 - Polynomial.X ^ Q.degree) := by
    ext m; have hc := congrArg (PowerSeries.coeff m) hmul_clear
    simpa only [Polynomial.coeff_coe] using hc
  rw [← hpoly_eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_prod_of_mem _ (mem_erase.mpr ⟨hχ, mem_univ _⟩)) _) _

/-- Curve Riemann Hypothesis bound on character trace sums (`\label{grhlemma}`): for $s \ne 0$,
$\ell \in \mathbb{N}$, and any nontrivial character
$\chi : \mathrm{RayGroup}(s, \ell) \to^* \mathbb{C}^\times$,
$$ \left\| \sum_{\deg q \mid k} (\deg q)\, w_\chi(q)^{k / \deg q} \right\|
  \le ((\deg s + \ell - 1 : \mathbb{N}) : \mathbb{R}) \cdot 2^{k / 2}
$$
for all $k \ge 1$. -/
theorem norm_monicTraceSum_rayWeight_le {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    {χ : RayGroup s ℓ →* ℂˣ} (hχ : χ ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖ZMod.monicTraceSum (p := 2) (rayWeight s ℓ χ) k‖ ≤
      ((s.natDegree + ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
  classical
  let _ : Fintype (ModFin s) := fintypeModFin hs
  let _ : Fintype (ModInf ℓ) := fintypeModFin (pow_ne_zero (ℓ + 1) X_ne_zero); let E := rField s ℓ
  let _ := finiteDimensional_rayCarlitzField hs ℓ; let _ := isGalois_rayCarlitzField hs ℓ
  have _ : Algebra.IsIntegral K2 E := Algebra.IsIntegral.of_finite _ _
  have hK : IsFunctionField F2 K2 := IsFunctionField.ratFunc F2
  have hE : IsFunctionField F2 E := hK.finite_extension
  have hex : IsIntegrallyClosedIn F2 E := isIntegrallyClosedIn_rayCarlitzField hs ℓ
  have hdvd_L := rayLPoly_dvd_zeta hs ℓ hχ; have hpos_deg : 1 ≤ s.natDegree + ℓ := by
    by_contra h0
    have hs1 : s = 1 := eq_one_of_monic_natDegree_zero (monic_of_ne_zero hs) (by omega)
    have hℓ0 : ℓ = 0 := by omega
    have hcard1 : Nat.card (RayGroup s ℓ) = 1 := by
      rw [natCard_rayGroup hs ℓ]; subst hs1; subst hℓ0; simp [polyTotient_one]
    have hsub : Subsingleton (RayGroup s ℓ) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hχ (MonoidHom.ext fun x ↦ by rw [Subsingleton.elim x 1, map_one, map_one])
  obtain ⟨R, hR_card, hR_ne, hR_prod⟩ :=
    exists_multiset_one_sub_mul_X_eq (coeff_zero_rayLPoly s ℓ χ hpos_deg)
  have hR_bound : ∀ ω ∈ R, ‖ω‖ ≤ sqrt 2 := by
    intro ω hω; have hev0 : (rayLPoly s ℓ χ).eval ω⁻¹ = 0 := by
      rw [hR_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff]
      refine Multiset.mem_map.mpr ⟨1 - Polynomial.C ω *
        Polynomial.X, Multiset.mem_map_of_mem _ hω, ?_⟩
      simp [mul_inv_cancel₀ (hR_ne ω hω)]
    have hrhs0 := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_L hev0
    simp only [eval_mul, mul_eq_zero] at hrhs0; rcases hrhs0 with hz | hQ0
    · have haev : aeval ω⁻¹ (zetaPolynomial F2 E) = 0 := by rwa [aeval_def, ← eval_map]
      have hnorm_inv := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hE hex haev
      rw [Nat.card_zmod, norm_inv] at hnorm_inv; exact (inv_inj.mp hnorm_inv).le
    · rw [eval_prod, Finset.prod_eq_zero_iff] at hQ0; obtain ⟨Q, _, hQ_ev⟩ := hQ0
      simp only [eval_sub, eval_one, eval_pow, eval_X] at hQ_ev
      have hnorm_pow := congrArg norm (sub_eq_zero.mp hQ_ev).symm
      rw [norm_pow, norm_inv, norm_one] at hnorm_pow
      rw [inv_eq_one.mp ((pow_eq_one_iff_of_nonneg (inv_nonneg.mpr (norm_nonneg ω))
        (by have := Q.one_le_degree_of_isFunctionField hE; omega : Q.degree ≠ 0)).mp hnorm_pow)]
      exact one_le_sqrt.mpr (by norm_num)
  have hlog : logOf ((rayLPoly s ℓ χ : ℂ[X]) : PowerSeries ℂ) =
      logOf (seqZeta (ZMod.monicTraceSum (p := 2) (rayWeight s ℓ χ))) := by
    rw [coe_rayLPoly_eq hs ℓ hχ, ZMod.monicLSeries_eq_seqZeta (p := 2) (rayWeight_one s ℓ χ)
      (fun _ _ _ _ ↦ rayWeight_mul s ℓ χ _ _)]
  have hR_coe : ((rayLPoly s ℓ χ : ℂ[X]) : PowerSeries ℂ) =
      (R.map fun ω ↦ (1 - PowerSeries.C ω * PowerSeries.X : PowerSeries ℂ)).prod := by
    rw [hR_prod]; clear hR_card hR_ne hR_prod hR_bound
    induction R using Multiset.induction with
    | empty => simp
    | cons ω S ih => simp [ih, Polynomial.coe_C, Polynomial.coe_X]
  rw [hR_coe, logOf_prod_sub, logOf_seqZeta] at hlog
  have htr_k : ZMod.monicTraceSum (p := 2) (rayWeight s ℓ χ) k = -((R.map fun ω ↦ ω ^ k).sum) := by
    have hc := congrArg (PowerSeries.coeff k) hlog; simp only [PowerSeries.coeff_mk,
      Algebra.smul_def] at hc
    exact (mul_left_cancel₀ (by rw [map_inv₀, map_natCast]; exact inv_ne_zero (by exact_mod_cast
      (by omega : k ≠ 0))) hc).symm
  rw [htr_k, norm_neg]
  have hsum_norm : ∀ M : Multiset ℂ, ‖(M.map fun ω ↦ ω ^ k).sum‖ ≤ (M.map fun ω ↦ ‖ω‖ ^ k).sum :=
    fun M ↦ by induction M using Multiset.induction with
    | empty => simp
    | cons ω S ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add (norm_pow_le ω k) ih)
  have hpow_le : ∀ x ∈ R.map (fun ω ↦ ‖ω‖ ^ k), x ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    intro x hx; obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hx
    calc ‖ω‖ ^ k ≤ (sqrt 2) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hR_bound ω hω) k
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by rw [sqrt_eq_rpow]
      _ = (2 : ℝ) ^ (((1 : ℝ) / 2) * (k : ℝ)) := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((k : ℝ) / 2) := by congr 1; ring
  calc ‖(R.map fun ω ↦ ω ^ k).sum‖ ≤ (R.map fun ω ↦ ‖ω‖ ^ k).sum := hsum_norm R
    _ ≤ (R.map fun ω ↦ ‖ω‖ ^ k).card • (2 : ℝ) ^ ((k : ℝ) / 2) := Multiset.sum_le_card_nsmul _ _
      hpow_le
    _ = (R.card : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by rw [Multiset.card_map, nsmul_eq_mul]
    _ ≤ ((s.natDegree + ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast hR_card.trans_le (natDegree_rayLPoly_le s ℓ χ))
          (rpow_nonneg (by norm_num) _)

end RayCompositumRH

/-! ### 2. Hayes's Prime-Polynomial Exponential Sum Bound (`\label{grhlemma}`) -/

section HayesBound

private noncomputable def ppBound : ℕ → ℝ
  | 1 => 0 | 2 => 2 | 3 => 2 | 4 => 8 | k => (k : ℝ) * (2 : ℝ) ^ (k / 2)

private lemma ppDegSum_le {k : ℕ} (hk : 1 ≤ k) :
    (∑ q ∈ (irredsLe k).filter (fun q ↦ q.natDegree ∣ k ∧ q.natDegree ≤ k / 2),
      (q.natDegree : ℝ)) ≤ ppBound k := by
  classical
  match k with
  | 0 => omega
  | 1 =>
    refine le_of_eq (sum_eq_zero fun q hq ↦ ?_); obtain ⟨hq1, hdvd, _⟩ := mem_filter.mp hq
    have := (mem_irredsLe.mp hq1).2.1.natDegree_pos; have := Nat.le_of_dvd zero_lt_one hdvd; omega
  | 2 =>
    have hsub : (irredsLe 2).filter
        (fun q ↦ q.natDegree ∣ 2 ∧ q.natDegree ≤ 2 / 2) ⊆ ZMod.monicPolys (p := 2) 1 :=
      fun q hq ↦ by
        obtain ⟨hq1, _, hle⟩ := mem_filter.mp hq; obtain ⟨hqm, hqi, _⟩ := mem_irredsLe.mp hq1
        have := hqi.natDegree_pos; exact ZMod.mem_monicPolys (p := 2).mpr ⟨hqm, by omega⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (by
      rw [sum_congr rfl fun q hq ↦ by rw [(ZMod.mem_monicPolys (p := 2).mp hq).2, Nat.cast_one]]
      simp [ZMod.card_monicPolys, ppBound])
  | 3 =>
    have hsub : (irredsLe 3).filter
        (fun q ↦ q.natDegree ∣ 3 ∧ q.natDegree ≤ 3 / 2) ⊆ ZMod.monicPolys (p := 2) 1 :=
      fun q hq ↦ by
        obtain ⟨hq1, _, hle⟩ := mem_filter.mp hq; obtain ⟨hqm, hqi, _⟩ := mem_irredsLe.mp hq1
        have := hqi.natDegree_pos; exact ZMod.mem_monicPolys (p := 2).mpr ⟨hqm, by omega⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (by
      rw [sum_congr rfl fun q hq ↦ by rw [(ZMod.mem_monicPolys (p := 2).mp hq).2, Nat.cast_one]]
      simp [ZMod.card_monicPolys, ppBound])
  | 4 =>
    have hpart : (irredsLe 4).filter (fun q ↦ q.natDegree ∣ 4 ∧ q.natDegree ≤ 4 / 2) ⊆
        ZMod.monicPolys (p := 2) 1 ∪ ((ZMod.monicPolys (p := 2) 2).erase (X ^ 2)) := fun q hq ↦ by
      obtain ⟨hq1, _, hle⟩ := mem_filter.mp hq; obtain ⟨hqm, hqi, _⟩ := mem_irredsLe.mp hq1
      have := hqi.natDegree_pos
      rw [mem_union, mem_erase, ZMod.mem_monicPolys (p := 2), ZMod.mem_monicPolys (p := 2)]
      rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with hd1 | hd2
      · exact Or.inl ⟨hqm, hd1⟩
      · exact Or.inr ⟨fun hx2 ↦ irreducible_X.not_isUnit
          ((hqi.isUnit_or_isUnit (hx2.trans (sq X))).elim id id), hqm, hd2⟩
    have hdisj : Disjoint (ZMod.monicPolys (p := 2) 1)
        ((ZMod.monicPolys (p := 2) 2).erase (X ^ 2)) := disjoint_left.mpr fun q hq1 hq2 ↦ by
      have := (ZMod.mem_monicPolys (p := 2).mp hq1).2
      have := (ZMod.mem_monicPolys (p := 2).mp (mem_of_mem_erase hq2)).2; omega
    have hx2 : (X ^ 2 : F2X) ∈ ZMod.monicPolys (p := 2) 2 :=
      ZMod.mem_monicPolys (p := 2).mpr ⟨monic_X_pow 2, natDegree_X_pow 2⟩
    have hs1 : ∑ q ∈ ZMod.monicPolys (p := 2) 1, (q.natDegree : ℝ) = 2 := by
      rw [sum_congr rfl fun q hq ↦ by rw [(ZMod.mem_monicPolys (p := 2).mp hq).2, Nat.cast_one]]
      simp [ZMod.card_monicPolys]
    have hs2 : ∑ q ∈ (ZMod.monicPolys (p := 2) 2).erase (X ^ 2), (q.natDegree : ℝ) = 6 := by
      rw [sum_congr rfl fun q hq ↦ by
        rw [(ZMod.mem_monicPolys (p := 2).mp (mem_of_mem_erase hq)).2, Nat.cast_two]]
      simp [ZMod.card_monicPolys, card_erase_of_mem hx2]; norm_num
    refine (sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦ Nat.cast_nonneg _).trans ?_
    rw [sum_union hdisj, hs1, hs2]; simp [ppBound]; norm_num
  | k + 5 =>
    have h1' := norm_monicTraceSum_sub_vonMangoldt_le (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp) (k + 5)
    rw [traceSum_sub_deg_k] at h1'
    have hnn : ‖∑ q ∈ (irredsLe (k + 5)).filter
          (fun q ↦ q.natDegree ∣ k + 5 ∧ q.natDegree ≤ (k + 5) / 2),
          (q.natDegree : ℂ) * (1 : ℂ) ^ ((k + 5) / q.natDegree)‖ =
        ∑ q ∈ (irredsLe (k + 5)).filter
          (fun q ↦ q.natDegree ∣ k + 5 ∧ q.natDegree ≤ (k + 5) / 2), (q.natDegree : ℝ) := by
      simp only [one_pow, mul_one, ← Nat.cast_sum, Complex.norm_natCast]
    rw [hnn] at h1'; simpa [ppBound] using h1'

private lemma hayes_numeric_bound {k M D : ℕ} (hk : 1 ≤ k) (hM : M ≤ (k + 1) / 2)
    (hD : D ≤ k / 2) :
    ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k : ℝ) + (M : ℝ)) / 2) +
      (1 + (2 : ℝ) ^ ((M : ℝ) / 2)) * ppBound k + (D : ℝ) <
      (k : ℝ) * (2 : ℝ) ^ ((3 * (k : ℝ) + 5) / 4) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ge1 : (1 : ℝ) ≤ 2 := by norm_num
  have h2M_le2 (hM2 : M ≤ 2) : (2 : ℝ) ^ ((M : ℝ) / 2) ≤ 2 := by
    have : (M : ℝ) ≤ 2 := by exact_mod_cast hM2
    exact (rpow_le_rpow_of_exponent_le h2ge1 (by linarith)).trans_eq (rpow_one 2)
  match k with
  | 0 => omega
  | 1 =>
    have hM0 : M - 1 = 0 := by omega
    have hD0 : D = 0 := by omega
    simp only [hM0, hD0, ppBound, Nat.cast_zero, zero_mul, Nat.cast_one,
      mul_one, add_zero, one_mul, mul_zero]; positivity
  | 2 =>
    have hM0 : M - 1 = 0 := by omega
    have hD1 : (D : ℝ) ≤ 1 := by exact_mod_cast (by omega : D ≤ 1)
    have hpow : (6 : ℝ) < (2 : ℝ) ^ ((3 * (2 : ℝ) + 5) / 4) := by
      have hx : 0 ≤ (2 : ℝ) ^ ((3 * (2 : ℝ) + 5) / 4) := rpow_nonneg h2pos.le _
      have h1 : ((2 : ℝ) ^ ((3 * (2 : ℝ) + 5) / 4)) ^ 4 = 2048 := by
        rw [← rpow_natCast ((2 : ℝ) ^ _) 4, ← rpow_mul h2pos.le, Nat.cast_ofNat,
          show (3 * (2 : ℝ) + 5) / 4 * 4 = (11 : ℝ) by ring]; norm_num
      by_contra hle; push Not at hle; generalize (2 : ℝ) ^ ((3 * (2 : ℝ) + 5) / 4) = x at hx h1 hle
      have hp4 := pow_le_pow_left₀ hx hle 4; norm_num at hp4; linarith
    have := h2M_le2 (by omega)
    simp only [hM0, ppBound, Nat.cast_zero, zero_mul, zero_add]; norm_num at hpow; linarith
  | 3 =>
    have hM1 : ((M - 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : M - 1 ≤ 1)
    have : (M : ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
    have hD1 : (D : ℝ) ≤ 1 := by exact_mod_cast (by omega : D ≤ 1)
    have h1 : ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((3 : ℝ) + M) / 2) ≤ 8 :=
      (mul_le_mul hM1 (rpow_le_rpow_of_exponent_le h2ge1 (by linarith : ((3 : ℝ) + M) / 2 ≤ 3))
        (rpow_nonneg h2pos.le _) zero_le_one).trans_eq (by norm_num)
    have hpow : (8 : ℝ) < (2 : ℝ) ^ ((3 * (3 : ℝ) + 5) / 4) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
      exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have := h2M_le2 (by omega); simp only [ppBound]; norm_num at hpow; linarith
  | 4 =>
    have hM1 : ((M - 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : M - 1 ≤ 1)
    have : (M : ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
    have hD2 : (D : ℝ) ≤ 2 := by exact_mod_cast (by omega : D ≤ 2)
    have h1 : ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((4 : ℝ) + M) / 2) ≤ 8 :=
      (mul_le_mul hM1 (rpow_le_rpow_of_exponent_le h2ge1 (by linarith : ((4 : ℝ) + M) / 2 ≤ 3))
        (rpow_nonneg h2pos.le _) zero_le_one).trans_eq (by norm_num)
    have hpow : (16 : ℝ) < (2 : ℝ) ^ ((3 * (4 : ℝ) + 5) / 4) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
      exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have := h2M_le2 (by omega); simp only [ppBound]; norm_num at hpow; linarith
  | k + 5 =>
    simp only [ppBound]; set n := k + 5
    have hn_ge5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
    have hM_real : (M : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      have : (2 : ℝ) * (M : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * M ≤ n + 1)
      linarith
    have hM1_real : ((M - 1 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
      have : (2 : ℝ) * ((M - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (M - 1) ≤ n - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this; linarith
    have hD_real : (D : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) * (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * D ≤ n)
      linarith
    have hpow1 : (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) = 2 * (2 : ℝ) ^ ((3 * (n : ℝ) + 1) / 4) := by
      rw [show (3 * (n : ℝ) + 5) / 4 = 1 + (3 * (n : ℝ) + 1) / 4 by ring, rpow_add h2pos, rpow_one]
    have hterm1 : ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((n : ℝ) + (M : ℝ)) / 2) ≤
        (((n : ℝ) - 1) / 4) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) := by
      calc _ ≤ (((n : ℝ) - 1) / 2) * (2 : ℝ) ^ ((3 * (n : ℝ) + 1) / 4) :=
            mul_le_mul hM1_real (rpow_le_rpow_of_exponent_le h2ge1 (by linarith))
              (rpow_nonneg h2pos.le _) (by linarith)
        _ = (((n : ℝ) - 1) / 4) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) := by rw [hpow1]; ring
    have hpow_k2 : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← rpow_natCast]; refine rpow_le_rpow_of_exponent_le h2ge1 ?_
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      linarith
    have hpow2 : (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) =
        (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (((n : ℝ) + 5) / 4) := by
      rw [← rpow_add h2pos]; congr 1; ring
    have h52 : (22 : ℝ) / 4 < (2 : ℝ) ^ ((5 : ℝ) / 2) := by
      have hsq : ((22 : ℝ) / 4) ^ 2 < ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
        rw [← rpow_natCast ((2 : ℝ) ^ ((5 : ℝ) / 2)) 2, ← rpow_mul h2pos.le]; norm_num
      nlinarith [rpow_nonneg h2pos.le ((5 : ℝ) / 2)]
    have hpow_gt : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ (2 : ℝ) ^ (((n : ℝ) + 5) / 4) :=
      rpow_le_rpow_of_exponent_le h2ge1 (by linarith)
    have hterm2a : (2 : ℝ) ^ ((M : ℝ) / 2) * ((n : ℝ) * (2 : ℝ) ^ (n / 2)) ≤
        ((n : ℝ) / 2) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) := by
      calc (2 : ℝ) ^ ((M : ℝ) / 2) * ((n : ℝ) * (2 : ℝ) ^ (n / 2))
          ≤ (2 : ℝ) ^ (((n : ℝ) + 1) / 4) * ((n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
            mul_le_mul (rpow_le_rpow_of_exponent_le h2ge1 (by linarith))
              (mul_le_mul_of_nonneg_left hpow_k2 (by linarith)) (by positivity) (by positivity)
        _ = (n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 1) / 4) := by
            rw [show (3 * (n : ℝ) + 1) / 4 = ((n : ℝ) + 1) / 4 + (n : ℝ) / 2 by ring,
              rpow_add h2pos]; ring
        _ = ((n : ℝ) / 2) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) := by rw [hpow1]; ring
    have h6n : 6 * (n : ℝ) < ((n : ℝ) + 1) * (2 : ℝ) ^ (((n : ℝ) + 5) / 4) := by
      rcases (by omega : n = 5 ∨ n = 6 ∨ 7 ≤ n) with hn5 | hn6 | hn7
      · have : (n : ℝ) = 5 := by exact_mod_cast hn5
        nlinarith
      · have : (n : ℝ) = 6 := by exact_mod_cast hn6
        nlinarith
      · have hn7' : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
        have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) + 5) / 4) :=
          (show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num).trans_le
            (rpow_le_rpow_of_exponent_le h2ge1 (by linarith))
        nlinarith
    have hD_le : (D : ℝ) ≤ ((n : ℝ) / 2) * (2 : ℝ) ^ (n / 2) :=
      hD_real.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ h2ge1))
    have hterm2b : (n : ℝ) * (2 : ℝ) ^ (n / 2) + (D : ℝ) <
        (((n : ℝ) + 1) / 4) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) := by
      rw [hpow2]
      calc (n : ℝ) * (2 : ℝ) ^ (n / 2) + (D : ℝ)
          ≤ (3 * (n : ℝ) / 2) * (2 : ℝ) ^ (n / 2) := by linarith
        _ ≤ (3 * (n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpow_k2 (by linarith)
        _ = (6 * (n : ℝ)) / 4 * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
        _ < (((n : ℝ) + 1) * (2 : ℝ) ^ (((n : ℝ) + 5) / 4)) / 4 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h6n (by norm_num))
              (rpow_pos_of_pos h2pos _)
        _ = (((n : ℝ) + 1) / 4) * ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (((n : ℝ) + 5) / 4)) := by
            ring
    have hsplit_pp : (1 + (2 : ℝ) ^ ((M : ℝ) / 2)) * ((n : ℝ) * (2 : ℝ) ^ (n / 2)) =
        (n : ℝ) * (2 : ℝ) ^ (n / 2) + (2 : ℝ) ^ ((M : ℝ) / 2) * ((n : ℝ) * (2 : ℝ) ^ (n / 2)) := by
      ring
    linarith

/-- Lemma `\label{grhlemma}` (Hayes 1966 Theorem 5.3 / Lemma 7.1): for every $k \ge 1$,
coprime $u', s' \in \mathbf{F}_2[x]$ with $s' \ne 0$ and $\deg s' \le k / 2$, and
$\eta' \in \mathbf{K}_\infty$ with $|\eta'|_\infty < 2^{-\deg s' - \lfloor k/2 \rfloor}$,
$$ \left| \sum_{\deg f = k} \Lambda'(f)\, e\!\left(f\left(\frac{u'}{s'} + \eta'\right)\right)
    - \frac{\mu(s')}{\phi(s')}\, 2^k\, c(k, \eta') \right|
  < k \cdot 2^{(3k + 5)/4}.
$$ -/
theorem hayes_prime_exp_sum_bound {k : ℕ} (hk : 1 ≤ k)
    {s' u' : F2[X]} (hs' : s' ≠ 0) (hcop : IsCoprime u' s')
    (hdeg : s'.natDegree ≤ k / 2) {η' : LaurentSeries F2}
    (hη' : LaurentSeries.infNorm 2 η' < (2 : ℝ) ^ (-((s'.natDegree : ℤ) + ((k / 2 : ℕ) : ℤ)))) :
    |∑ f ∈ (polyDegreeLt (k + 1)).filter (fun f ↦ f.natDegree = k),
        (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * (fracToLaurentInf u' s' + η')) -
      (UniqueFactorizationMonoid.moebius s' : ℝ) / (polyTotient s' : ℝ) *
        (2 : ℝ) ^ k * cTail k η'| <
      (k : ℝ) * (2 : ℝ) ^ ((3 * (k : ℝ) + 5) / 4) := by
  classical
  set ℓ := truncDegInf k η'; set M := s'.natDegree + ℓ
  have hM_le : M ≤ (k + 1) / 2 := natDegree_add_truncDegInf_le hdeg hη'
  have hℓk : ℓ ≤ k := by omega
  have hη'_torus : η' ∈ torusInf := by
    rw [mem_torusInf_iff_infNorm_lt_one]
    exact hη'.trans_le ((zpow_zero (2 : ℝ)) ▸ zpow_le_zpow_right₀ (by norm_num) (by omega))
  let _ : Fintype (ModFin s') := fintypeModFin hs'
  let _ : Fintype (ModInf ℓ) := fintypeModFin (pow_ne_zero (ℓ + 1) X_ne_zero)
  let _ : Fintype (RayChar s' ℓ) := Fintype.ofFinite _
  set ne1 : Finset (RayChar s' ℓ) := univ.erase 1
  set C0 : ℂ := (UniqueFactorizationMonoid.moebius s' : ℂ) /
    (polyTotient s' : ℂ) * (cTail k η' : ℂ)
  set Ginv : ℂ := ((Nat.card (RayGroup s' ℓ) : ℂ))⁻¹
  have htot_pos : 0 < polyTotient s' := by
    rw [polyTotient_of_ne_zero hs', Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hcard_G_le : Fintype.card (RayGroup s' ℓ) ≤ 2 ^ M := by
    rw [Fintype.card_eq_nat_card.trans (natCard_rayGroup hs' ℓ),
      show M = s'.natDegree + ℓ from rfl, pow_add]
    refine Nat.mul_le_mul_right _ ?_; rw [polyTotient_of_ne_zero hs', Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective Units.val Units.val_injective).trans_eq
      (fintypeCard_quotient_span_eq hs')
  let ψ : RayGroup s' ℓ → ℝ := fun ⟨a, v⟩ ↦ addCharMod s' ((a : ModFin s') * mkMod s' u') *
      addCharInf (polyToLaurentInf (liftRev k ℓ (v : ModInf ℓ)) * η')
  have hψ_bound : ∀ g : RayGroup s' ℓ, |ψ g| ≤ 1 := fun ⟨a, v⟩ ↦ by
    dsimp only [ψ]; rw [abs_mul, abs_addCharInf, mul_one]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((a : ModFin s') * mkMod s' u')
    rw [← hp, addCharMod_mk, abs_addCharInf]
  have hf1 : fourierCoeff ψ 1 =
      (UniqueFactorizationMonoid.moebius s' : ℂ) * ((2 : ℂ) ^ ℓ * (cTail k η' : ℂ)) := by
    have hreal : (∑ g : RayGroup s' ℓ, ψ g) =
        (UniqueFactorizationMonoid.moebius s' : ℝ) * ((2 : ℝ) ^ ℓ * cTail k η') := by
      change (∑ x : (ModFin s')ˣ × (ModInf ℓ)ˣ, ψ x) = _
      rw [Fintype.sum_prod_type]; simp_rw [ψ, ← mul_sum, ← sum_mul,
        sum_units_addCharMod_mul_eq_moebius hs' hcop,
        sum_units_addCharInf_liftRev_eq_cTail hℓk hη'_torus le_rfl]
    calc fourierCoeff ψ 1 = ((∑ g : RayGroup s' ℓ, ψ g : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum, fourierCoeff_one_eq_sum]
      _ = (UniqueFactorizationMonoid.moebius s' : ℂ) * ((2 : ℂ) ^ ℓ * (cTail k η' : ℂ)) := by
            rw [hreal]; push_cast; rfl
  have hG_inv_f1 : Ginv * fourierCoeff ψ 1 = C0 := by
    dsimp only [Ginv, C0]; rw [hf1, natCard_rayGroup hs' ℓ, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have h2l : ((2 : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_comm (polyTotient s' : ℂ) ((2 : ℂ) ^ ℓ), mul_inv_rev, mul_assoc,
      mul_left_comm (UniqueFactorizationMonoid.moebius s' : ℂ) ((2 : ℂ) ^ ℓ),
      ← mul_assoc ((2 : ℂ) ^ ℓ)⁻¹ ((2 : ℂ) ^ ℓ), inv_mul_cancel₀ h2l, one_mul]; ring
  let S_k := (polyDegreeLt (k + 1)).filter (fun f ↦ f.natDegree = k)
  let sumDeg (χ : RayChar s' ℓ) : ℂ := ∑ f ∈ S_k, (vonMangoldtDeg f : ℂ) * rayWeight s' ℓ χ f
  let tr (χ : RayChar s' ℓ) : ℂ := rayTrace s' ℓ χ k
  have hterm_eq : ∀ f ∈ S_k, ((vonMangoldtDeg f : ℂ) *
        (addCharInf (polyToLaurentInf f * (fracToLaurentInf u' s' + η')) : ℂ)) =
      ((vonMangoldtDeg f : ℂ) * (C0 * rayWeight s' ℓ 1 f)) +
      Ginv * ∑ χ ∈ ne1, fourierCoeff ψ χ * ((vonMangoldtDeg f : ℂ) * rayWeight s' ℓ χ f) := by
    intro f hf; obtain ⟨_, hfd⟩ := mem_filter.mp hf; by_cases hfirr : Irreducible f
    · have hf0 : f ≠ 0 := hfirr.ne_zero
      have hcop_f : IsCoprime f s' := hfirr.coprime_iff_not_dvd.mpr fun hfs ↦ by
        have := natDegree_le_of_dvd hfs hs'; omega
      have hphase : addCharInf (polyToLaurentInf f * (fracToLaurentInf u' s' + η')) =
          ψ (rayClassOf s' ℓ f hf0 hcop_f) := by
        dsimp only [ψ]; rw [rayClassOf_def, mul_add, addCharInf_add]; congr 1
        · rw [fracToLaurentInf_def, ← mul_div_assoc, ← map_mul, ← fracToLaurentInf_def,
            ← addCharMod_mk s' (f * u'), map_mul]; rfl
        · exact addCharInf_polyToLaurentInf_mul_eq_liftRev hℓk le_rfl hfd rfl
      have hinv := fourier_inversion_finGroup ψ (rayClassOf s' ℓ f hf0 hcop_f); dsimp only at hinv
      rw [← add_sum_erase _ _ (mem_univ (1 : RayChar s' ℓ))] at hinv
      simp only [MonoidHom.one_apply, Units.val_one, mul_one] at hinv
      have hw1 : rayWeight s' ℓ 1 f = 1 := by
        rw [rayWeight_of_coprime 1 hf0 hcop_f, MonoidHom.one_apply, Units.val_one]
      have hwχ (χ : RayChar s' ℓ) : rayWeight s' ℓ χ f =
        (χ (rayClassOf s' ℓ f hf0 hcop_f) : ℂ) := rayWeight_of_coprime χ hf0 hcop_f
      rw [hphase, hinv]; change (vonMangoldtDeg f : ℂ) * (Ginv * (fourierCoeff ψ 1 +
            ∑ χ ∈ ne1, fourierCoeff ψ χ * (χ (rayClassOf s' ℓ f hf0 hcop_f) : ℂ))) = _
      rw [mul_add, mul_add, mul_assoc, hG_inv_f1, hw1, mul_one,
        mul_left_comm (vonMangoldtDeg f : ℂ) Ginv]; congr 1; congr 1
      rw [mul_sum]; refine sum_congr rfl fun χ _ ↦ ?_; rw [hwχ]; ring
    · simp [vonMangoldtDeg_of_not_irreducible hfirr]
  have hsum_decomp : (∑ f ∈ S_k, ((vonMangoldtDeg f : ℂ) *
        (addCharInf (polyToLaurentInf f * (fracToLaurentInf u' s' + η')) : ℂ))) -
      C0 * (2 : ℂ) ^ k = C0 * (sumDeg 1 - (2 : ℂ) ^ k) +
      Ginv * ∑ χ ∈ ne1, fourierCoeff ψ χ * tr χ +
      Ginv * ∑ χ ∈ ne1, fourierCoeff ψ χ * (sumDeg χ - tr χ) := by
    dsimp only [sumDeg, tr]
    rw [sum_congr rfl hterm_eq, sum_add_distrib, ← mul_sum, sum_comm]; simp_rw [← mul_sum]
    have hf1_eq : ∑ f ∈ S_k, (vonMangoldtDeg f : ℂ) * (C0 * rayWeight s' ℓ 1 f) =
        C0 * ∑ f ∈ S_k, (vonMangoldtDeg f : ℂ) * rayWeight s' ℓ 1 f := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hsplit_ne1 : ∑ χ ∈ ne1, fourierCoeff ψ χ *
          ∑ f ∈ S_k, (vonMangoldtDeg f : ℂ) * rayWeight s' ℓ χ f =
        (∑ χ ∈ ne1, fourierCoeff ψ χ * rayTrace s' ℓ χ k) +
        ∑ χ ∈ ne1, fourierCoeff ψ χ * ((∑ f ∈ S_k, (vonMangoldtDeg f : ℂ) * rayWeight s' ℓ χ f) -
          rayTrace s' ℓ χ k) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hf1_eq, hsplit_ne1, mul_add]; ring
  have hw_bound (χ : RayChar s' ℓ) (q : F2X) : ‖rayWeight s' ℓ χ q‖ ≤ 1 := by
    by_cases h : q ≠ 0 ∧ IsCoprime q s'
    · rw [rayWeight_of_coprime χ h.1 h.2]; exact (norm_char_eq_one χ _).le
    · rw [rayWeight_of_not χ h]; simp
  have hmoeb_ct : ‖C0‖ ≤ 1 := by
    dsimp only [C0]; rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast,
      Complex.norm_real, norm_eq_abs]
    have h1 : |(UniqueFactorizationMonoid.moebius s' : ℝ)| / (polyTotient s' : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast htot_pos)]
      have hm1 : |(UniqueFactorizationMonoid.moebius s' : ℝ)| ≤ 1 := by
        exact_mod_cast abs_moebius_le_one s'
      exact hm1.trans (by exact_mod_cast htot_pos)
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
      (by rw [one_mul]; exact abs_cTail_le_one k η')
  have hsub_bound (w : F2X → ℂ) (hw : ∀ q, ‖w q‖ ≤ 1) :
      ‖ZMod.monicTraceSum (p := 2) w k - ∑ f ∈ S_k, (vonMangoldtDeg f : ℂ) * w f‖ ≤ ppBound k := by
    rw [traceSum_sub_deg_k]
    refine ((norm_sum_le _ _).trans (sum_le_sum fun q _ ↦ ?_)).trans (ppDegSum_le hk)
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k / q.natDegree) (norm_nonneg _) (hw q))
      (Nat.cast_nonneg q.natDegree)).trans_eq (mul_one _)
  have hGinv_four : (Nat.card (RayGroup s' ℓ) : ℝ)⁻¹ * ∑ χ ∈ ne1, ‖fourierCoeff ψ χ‖ ≤
      (2 : ℝ) ^ ((M : ℝ) / 2) := by
    have hfour := sum_norm_fourierCoeff_ne_one_le ψ hψ_bound; dsimp only at hfour
    rw [filter_ne'] at hfour
    have hcard_pos : (0 : ℝ) < Nat.card (RayGroup s' ℓ) := by
      rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr Fintype.card_pos
    have hle : ((Nat.card (RayGroup s' ℓ) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) := by
      rw [Nat.card_eq_fintype_card, rpow_natCast]
      exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ 1)) (by exact_mod_cast hcard_G_le)
    calc _ ≤ (Nat.card (RayGroup s' ℓ) : ℝ)⁻¹ *
            ((Nat.card (RayGroup s' ℓ) : ℝ) * sqrt (Nat.card (RayGroup s' ℓ) - 1 : ℕ)) :=
          mul_le_mul_of_nonneg_left hfour (inv_nonneg.mpr hcard_pos.le)
      _ = sqrt (Nat.card (RayGroup s' ℓ) - 1 : ℕ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
      _ ≤ sqrt ((2 : ℝ) ^ (M : ℝ)) := sqrt_le_sqrt hle
      _ = (2 : ℝ) ^ ((M : ℝ) / 2) := by
        rw [sqrt_eq_rpow, ← rpow_mul (by norm_num)]; congr 1; ring
  have hpiece1 : ‖C0 * (sumDeg 1 - (2 : ℂ) ^ k)‖ ≤ ppBound k + (s'.natDegree : ℝ) := by
    have htr1 : ‖sumDeg 1 - (2 : ℂ) ^ k‖ ≤ ppBound k + (s'.natDegree : ℝ) := by
      let S_dvd := (dvdPolys s').filter (fun q ↦ q.natDegree ∣ k)
      have h2k_eq : (2 : ℂ) ^ k = tr 1 + ∑ q ∈ S_dvd, (q.natDegree : ℂ) :=
        (trace_rayWeight_one_add hs' ℓ hk).symm
      have hdiff_eq : sumDeg 1 - (2 : ℂ) ^ k = -(tr 1 - sumDeg 1) -
          ∑ q ∈ S_dvd, (q.natDegree : ℂ) := by rw [h2k_eq]; ring
      have hdvd_deg : (∑ q ∈ S_dvd, (q.natDegree : ℝ)) ≤ (s'.natDegree : ℝ) := by
        have hprod_dvd : (∏ q ∈ S_dvd, q) ∣ s' := Finset.prod_dvd_of_coprime
          (fun q₁ hq₁ q₂ hq₂ hne ↦ by
            have hm1 := (mem_irredsLe.mp (mem_filter.mp (mem_filter.mp hq₁).1).1).1
            have hi1 := (mem_irredsLe.mp (mem_filter.mp (mem_filter.mp hq₁).1).1).2.1
            have hm2 := (mem_irredsLe.mp (mem_filter.mp (mem_filter.mp hq₂).1).1).1
            have hi2 := (mem_irredsLe.mp (mem_filter.mp (mem_filter.mp hq₂).1).1).2.1
            exact hi1.coprime_iff_not_dvd.mpr fun hdvd ↦
              hne (eq_of_monic_of_associated hm1 hm2 (hi1.associated_of_dvd hi2 hdvd)))
          (fun q hq ↦ (mem_filter.mp (mem_filter.mp hq).1).2)
        have hnat_le : (∑ q ∈ S_dvd, q.natDegree) ≤ s'.natDegree := by
          rw [← natDegree_prod S_dvd (fun q ↦ q) fun q hq ↦
            (mem_irredsLe.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.1.ne_zero]
          exact natDegree_le_of_dvd hprod_dvd hs'
        exact_mod_cast hnat_le
      rw [hdiff_eq]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]; exact hsub_bound _ (hw_bound 1)
      · rw [← Nat.cast_sum, Complex.norm_natCast, Nat.cast_sum]; exact hdvd_deg
    rw [norm_mul]; exact (mul_le_mul hmoeb_ct htr1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hpiece2 : ‖Ginv * ∑ χ ∈ ne1, fourierCoeff ψ χ * tr χ‖ ≤
      ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k : ℝ) + (M : ℝ)) / 2) := by
    dsimp only [Ginv]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_ne : ‖∑ χ ∈ ne1, fourierCoeff ψ χ * tr χ‖ ≤
        (∑ χ ∈ ne1, ‖fourierCoeff ψ χ‖) * (((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) :=
      ((norm_sum_le _ _).trans (sum_le_sum fun χ hχ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left
          (norm_monicTraceSum_rayWeight_le hs' ℓ (mem_erase.mp hχ).1 hk) (norm_nonneg _))).trans_eq
        (sum_mul _ _ _).symm
    calc _ ≤ ((Nat.card (RayGroup s' ℓ) : ℝ)⁻¹ * ∑ χ ∈ ne1, ‖fourierCoeff ψ χ‖) *
            (((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_ne (by positivity)
      _ ≤ (2 : ℝ) ^ ((M : ℝ) / 2) * (((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hGinv_four
            (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by norm_num) _))
      _ = ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k : ℝ) + (M : ℝ)) / 2) := by
          rw [show ((k : ℝ) + (M : ℝ)) / 2 = (M : ℝ) / 2 + (k : ℝ) / 2 by ring,
            rpow_add (by norm_num)]; ring
  have hpiece3 : ‖Ginv * ∑ χ ∈ ne1, fourierCoeff ψ χ * (sumDeg χ - tr χ)‖ ≤
      (2 : ℝ) ^ ((M : ℝ) / 2) * ppBound k := by
    dsimp only [Ginv]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hpp_nonneg : 0 ≤ ppBound k := by
      match k with
      | 0 => omega
      | 1 | 2 | 3 | 4 => simp [ppBound]
      | k + 5 => simp only [ppBound]; positivity
    have hsum_ne : ‖∑ χ ∈ ne1, fourierCoeff ψ χ * (sumDeg χ - tr χ)‖ ≤
        (∑ χ ∈ ne1, ‖fourierCoeff ψ χ‖) * ppBound k :=
      ((norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ by
        rw [norm_mul]; conv_lhs => arg 2; rw [← norm_neg, neg_sub]
        exact mul_le_mul_of_nonneg_left (hsub_bound _ (hw_bound χ)) (norm_nonneg _))).trans_eq
        (sum_mul _ _ _).symm
    calc _ ≤ ((Nat.card (RayGroup s' ℓ) : ℝ)⁻¹ * ∑ χ ∈ ne1, ‖fourierCoeff ψ χ‖) * ppBound k := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_ne (by positivity)
      _ ≤ (2 : ℝ) ^ ((M : ℝ) / 2) * ppBound k := mul_le_mul_of_nonneg_right hGinv_four hpp_nonneg
  have hreal_norm :
      |∑ f ∈ S_k, (vonMangoldtDeg f : ℝ) *
            addCharInf (polyToLaurentInf f * (fracToLaurentInf u' s' + η')) -
        (UniqueFactorizationMonoid.moebius s' : ℝ) / (polyTotient s' : ℝ) *
          (2 : ℝ) ^ k * cTail k η'| =
      ‖(∑ f ∈ S_k, ((vonMangoldtDeg f : ℂ) *
            (addCharInf (polyToLaurentInf f * (fracToLaurentInf u' s' + η')) : ℂ))) -
        C0 * (2 : ℂ) ^ k‖ := by
    dsimp only [C0]; rw [← norm_eq_abs, ← Complex.norm_real]; congr 1; push_cast; ring
  rw [hreal_norm, hsum_decomp]
  calc _ ≤ ‖C0 * (sumDeg 1 - (2 : ℂ) ^ k)‖ + ‖Ginv * ∑ χ ∈ ne1, fourierCoeff ψ χ * tr χ‖ +
          ‖Ginv * ∑ χ ∈ ne1, fourierCoeff ψ χ * (sumDeg χ - tr χ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ppBound k + (s'.natDegree : ℝ)) +
          ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k : ℝ) + (M : ℝ)) / 2) +
          (2 : ℝ) ^ ((M : ℝ) / 2) * ppBound k :=
        add_le_add (add_le_add hpiece1 hpiece2) hpiece3
    _ = ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((k : ℝ) + (M : ℝ)) / 2) +
          (1 + (2 : ℝ) ^ ((M : ℝ) / 2)) * ppBound k + (s'.natDegree : ℝ) := by ring
    _ < (k : ℝ) * (2 : ℝ) ^ ((3 * (k : ℝ) + 5) / 4) := hayes_numeric_bound hk hM_le hdeg

end HayesBound

end Papers.arxiv_2510_27573
