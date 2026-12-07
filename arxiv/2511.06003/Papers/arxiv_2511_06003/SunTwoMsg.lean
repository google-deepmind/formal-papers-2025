module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v4), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06003.CapacityConverse
public import Papers.arxiv_2511_06003.Confirmation

import Mathlib.Tactic

/-!
# 2-Message Vandermonde Sun–Jafar / Banawan–Ulukus Linear PIR Scheme and Correctness

Constructs the unified 2-message ($M = 2$) Vandermonde-encoded linear PIR query family
`sunTwoMsgQuery` for parameters $1 \le T < S \le N$, message length $L_w = S^2$, and per-server
query height $L_q = S + T$ over a field $K$ with an injective evaluation map
$z : \mathrm{Fin}\ (N \cdot S) \to K$. Establishes Vandermonde submatrix rank and determinant
lemmas, right-equivalence of full-row-rank matrices under $\mathrm{GL}_c(K)$, and Theorem 1
correctness both on every $S$-server subset $\kappa$ and on all $N$ servers.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06003

open Matrix
open scoped BigOperators

section SunTwoMsgScheme

/-- Full-row-rank $r \times c$ matrices over a field $K$. -/
abbrev FullRankMatrix (r c : ℕ) (K : Type*) [Field K] :=
  {W : Matrix (Fin r) (Fin c) K // W.rank = r}

/-- Random factor space $\mathrm{GL}_{S^2}(K) \times \mathrm{FullRank}_{(T S) \times S^2}(K)$
for the unified 2-message Vandermonde PIR scheme. -/
abbrev SunTwoMsgFactor (S T : ℕ) (K : Type*) [Field K] :=
  Matrix.GeneralLinearGroup (Fin (S * S)) K × FullRankMatrix (T * S) (S * S) K

/-- Decidable equality on `FullRankMatrix r c K` when `K` has decidable equality. -/
scoped instance instDecidableEqFullRankMatrix (r c : ℕ) (K : Type*) [Field K] [DecidableEq K] :
    DecidableEq (FullRankMatrix r c K) :=
  Subtype.instDecidableEq

/-- Finite type instance on `FullRankMatrix r c K` over a finite field. -/
scoped instance instFintypeFullRankMatrix (r c : ℕ) (K : Type*) [Field K] [Fintype K] :
    Fintype (FullRankMatrix r c K) := by
  classical
  exact Subtype.fintype (fun W : Matrix (Fin r) (Fin c) K ↦ W.rank = r)

/-- Nonemptiness of `SunTwoMsgFactor S T K` whenever $T < S$. -/
theorem sunTwoMsgFactor_nonempty {S T : ℕ} {K : Type*} [Field K] (hTS : T < S) :
    Nonempty (SunTwoMsgFactor S T K) := by
  have hle : T * S ≤ S * S := Nat.mul_le_mul_right S hTS.le
  let W₀ : Matrix (Fin (T * S)) (Fin (S * S)) K :=
    Matrix.of fun r c ↦ if (r : ℕ) = (c : ℕ) then 1 else 0
  have hrank : W₀.rank = T * S := by
    apply le_antisymm
    · simpa using W₀.rank_le_card_height
    · let colEmb : Fin (T * S) → Fin (S * S) := Fin.castLE hle
      have hsub : W₀.submatrix id colEmb = (1 : Matrix (Fin (T * S)) (Fin (T * S)) K) := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp [W₀, colEmb]
        · have hval : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hrc (Fin.ext h)
          simp [W₀, colEmb, hrc, hval]
      have h1 : (W₀.submatrix id colEmb).rank = T * S := by
        rw [hsub, Matrix.rank_one, Fintype.card_fin]
      have hle' := Matrix.rank_submatrix_le W₀ id colEmb
      rw [h1] at hle'
      exact hle'
  exact ⟨(1, ⟨W₀, hrank⟩)⟩

/-- Rectangular $(N S) \times S^2$ Vandermonde matrix $V_{\mathrm{full}}(z)_{i, c} = z_i^c$. -/
def sunVFull {N S : ℕ} {K : Type*} [Field K] (z : Fin (N * S) → K) :
    Matrix (Fin (N * S)) (Fin (S * S)) K :=
  Matrix.of fun i c ↦ z i ^ (c : ℕ)

@[simp]
theorem sunVFull_apply {N S : ℕ} {K : Type*} [Field K] (z : Fin (N * S) → K) (i : Fin (N * S))
    (c : Fin (S * S)) : sunVFull z i c = z i ^ (c : ℕ) := by
  simp [sunVFull]

/-- Rectangular $(N S) \times (T S)$ Vandermonde matrix $V_{\mathrm{int}}(z)_{i, c} = z_i^c$. -/
def sunVInt {N S T : ℕ} {K : Type*} [Field K] (z : Fin (N * S) → K) :
    Matrix (Fin (N * S)) (Fin (T * S)) K :=
  Matrix.of fun i c ↦ z i ^ (c : ℕ)

@[simp]
theorem sunVInt_apply {N S T : ℕ} {K : Type*} [Field K] (z : Fin (N * S) → K) (i : Fin (N * S))
    (c : Fin (T * S)) : sunVInt (T := T) z i c = z i ^ (c : ℕ) := by
  simp [sunVInt]

/-- Flattened server-slot index $j \cdot S + s \in \mathrm{Fin}\ (N \cdot S)$. -/
def sunSlot {N S : ℕ} (j : Fin N) (s : Fin S) : Fin (N * S) :=
  ⟨j.1 * S + s.1, by
    have hj : j.1 + 1 ≤ N := j.2
    have hs : s.1 < S := s.2
    have hmul : (j.1 + 1) * S ≤ N * S := Nat.mul_le_mul_right S hj
    nlinarith⟩

theorem sunSlot_injective {N S : ℕ} :
    Function.Injective (fun p : Fin N × Fin S ↦ sunSlot p.1 p.2) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ hEq
  have hval : j₁.1 * S + s₁.1 = j₂.1 * S + s₂.1 := congr_arg Fin.val hEq
  have hj : j₁.1 = j₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (j₁.1 + 1) * S ≤ j₂.1 * S := Nat.mul_le_mul_right S hlt
      have hs₁ : s₁.1 < S := s₁.2
      nlinarith
    · have hmul : (j₂.1 + 1) * S ≤ j₁.1 * S := Nat.mul_le_mul_right S hgt
      have hs₂ : s₂.1 < S := s₂.2
      nlinarith
  have hs : s₁.1 = s₂.1 := by rw [hj] at hval; exact Nat.add_left_cancel hval
  exact Prod.ext (Fin.ext hj) (Fin.ext hs)

/-- Unified 2-message ($M = 2$) Vandermonde-encoded Sun–Jafar / Banawan–Ulukus linear PIR query
family for $N$ servers, decoding threshold $S$, collusion threshold $T < S$, message length
$L_w = S^2$, and per-server query height $L_q = S + T$. -/
def sunTwoMsgQuery {N S T : ℕ} {K : Type*} [Field K]
    (_hTS : T < S) (z : Fin (N * S) → K) (m : Fin 2) (f : SunTwoMsgFactor S T K) :
    LinearPIRQuery N 2 (S * S) (fun _ ↦ S + T) K where
  block j k :=
    let EA : Matrix (Fin (N * S)) (Fin (S * S)) K :=
      if m = 0 then sunVFull z * f.1.1 else sunVInt z * f.2.1
    let EB : Matrix (Fin (N * S)) (Fin (S * S)) K :=
      if m = 1 then sunVFull z * f.1.1 else sunVInt z * f.2.1
    Matrix.of fun r c ↦
      if hr1 : r.1 < T then
        if k = 0 then EA (sunSlot j ⟨r.1, lt_trans hr1 _hTS⟩) c else 0
      else if _hr2 : r.1 < 2 * T then
        if k = 1 then EB (sunSlot j ⟨r.1 - T, by omega⟩) c else 0
      else
        if k = 0 then EA (sunSlot j ⟨r.1 - T, by omega⟩) c
        else EB (sunSlot j ⟨r.1 - T, by omega⟩) c

theorem sunTwoMsgQuery_block_apply {N S T : ℕ} {K : Type*} [Field K]
    (hTS : T < S) (z : Fin (N * S) → K) (m : Fin 2) (f : SunTwoMsgFactor S T K)
    (j : Fin N) (k : Fin 2) (r : Fin (S + T)) (c : Fin (S * S)) :
    (sunTwoMsgQuery hTS z m f).block j k r c =
      let EA : Matrix (Fin (N * S)) (Fin (S * S)) K :=
        if m = 0 then sunVFull z * f.1.1 else sunVInt z * f.2.1
      let EB : Matrix (Fin (N * S)) (Fin (S * S)) K :=
        if m = 1 then sunVFull z * f.1.1 else sunVInt z * f.2.1
      if hr1 : r.1 < T then
        if k = 0 then EA (sunSlot j ⟨r.1, lt_trans hr1 hTS⟩) c else 0
      else if _hr2 : r.1 < 2 * T then
        if k = 1 then EB (sunSlot j ⟨r.1 - T, by omega⟩) c else 0
      else
        if k = 0 then EA (sunSlot j ⟨r.1 - T, by omega⟩) c
        else EB (sunSlot j ⟨r.1 - T, by omega⟩) c := by
  simp [sunTwoMsgQuery]

/-- Key linear-algebra transitivity helper: any two full-row-rank $r \times c$ matrices over a
field $K$ are right-equivalent under $\mathrm{GL}_c(K)$. -/
theorem exists_gl_mul_eq_of_rank_eq {r c : ℕ} {K : Type*} [Field K]
    {A X : Matrix (Fin r) (Fin c) K} (hA : A.rank = r) (hX : X.rank = r) :
    ∃ g : Matrix.GeneralLinearGroup (Fin c) K, A * g.1 = X := by
  obtain ⟨sA, hsA⟩ := LinearMap.exists_rightInverse_of_surjective A.mulVecLin
    (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hA))
  obtain ⟨sX, hsX⟩ := LinearMap.exists_rightInverse_of_surjective X.mulVecLin
    (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hX))
  have hsA_apply : ∀ y, A.mulVecLin (sA y) = y := congr_fun (congr_arg DFunLike.coe hsA)
  have hsX_apply : ∀ y, X.mulVecLin (sX y) = y := congr_fun (congr_arg DFunLike.coe hsX)
  have hker_dim :
      Module.finrank K (LinearMap.ker A.mulVecLin) =
        Module.finrank K (LinearMap.ker X.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    have hA' : Module.finrank K A.mulVecLin.range = r := hA
    have hX' : Module.finrank K X.mulVecLin.range = r := hX
    omega
  let eKer := LinearEquiv.ofFinrankEq _ _ hker_dim
  let kX : (Fin c → K) →ₗ[K] LinearMap.ker X.mulVecLin :=
    { toFun := fun v ↦
        ⟨v - sX (X.mulVecLin v), by rw [LinearMap.mem_ker, map_sub, hsX_apply, sub_self]⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [map_add]; ring)
      map_smul' := fun a v ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  let kA : (Fin c → K) →ₗ[K] LinearMap.ker A.mulVecLin :=
    { toFun := fun w ↦
        ⟨w - sA (A.mulVecLin w), by rw [LinearMap.mem_ker, map_sub, hsA_apply, sub_self]⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [map_add]; ring)
      map_smul' := fun a w ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  let Φ : (Fin c → K) →ₗ[K] (Fin c → K) :=
    sA.comp X.mulVecLin + (LinearMap.ker A.mulVecLin).subtype.comp (eKer.symm.toLinearMap.comp kX)
  let Ψ : (Fin c → K) →ₗ[K] (Fin c → K) :=
    sX.comp A.mulVecLin + (LinearMap.ker X.mulVecLin).subtype.comp (eKer.toLinearMap.comp kA)
  have hAΦ : ∀ v, A.mulVecLin (Φ v) = X.mulVecLin v := fun v ↦ by
    have hA0 : A.mulVecLin (eKer.symm (kX v) : Fin c → K) = 0 :=
      LinearMap.mem_ker.mp (eKer.symm (kX v)).2
    change A.mulVecLin (sA (X.mulVecLin v) + (eKer.symm (kX v) : Fin c → K)) = X.mulVecLin v
    rw [map_add, hsA_apply, hA0, add_zero]
  have hXΨ : ∀ w, X.mulVecLin (Ψ w) = A.mulVecLin w := fun w ↦ by
    have hX0 : X.mulVecLin (eKer (kA w) : Fin c → K) = 0 :=
      LinearMap.mem_ker.mp (eKer (kA w)).2
    change X.mulVecLin (sX (A.mulVecLin w) + (eKer (kA w) : Fin c → K)) = A.mulVecLin w
    rw [map_add, hsX_apply, hX0, add_zero]
  have hΨΦ : Ψ.comp Φ = LinearMap.id := LinearMap.ext fun v ↦ by
    have hkA : kA (Φ v) = eKer.symm (kX v) := Subtype.ext (by
      change Φ v - sA (A.mulVecLin (Φ v)) = (eKer.symm (kX v) : Fin c → K)
      rw [hAΦ]
      change sA (X.mulVecLin v) + (eKer.symm (kX v) : Fin c → K) - sA (X.mulVecLin v) = _
      exact add_sub_cancel_left _ _)
    change sX (A.mulVecLin (Φ v)) + (eKer (kA (Φ v)) : Fin c → K) = v
    rw [hAΦ, hkA, LinearEquiv.apply_symm_apply]
    exact add_sub_cancel _ v
  have hΦΨ : Φ.comp Ψ = LinearMap.id := LinearMap.ext fun w ↦ by
    have hkX : kX (Ψ w) = eKer (kA w) := Subtype.ext (by
      change Ψ w - sX (X.mulVecLin (Ψ w)) = (eKer (kA w) : Fin c → K)
      rw [hXΨ]
      change sX (A.mulVecLin w) + (eKer (kA w) : Fin c → K) - sX (A.mulVecLin w) = _
      exact add_sub_cancel_left _ _)
    change sA (X.mulVecLin (Ψ w)) + (eKer.symm (kX (Ψ w)) : Fin c → K) = w
    rw [hXΨ, hkX, LinearEquiv.symm_apply_apply]
    exact add_sub_cancel _ w
  let g : Matrix.GeneralLinearGroup (Fin c) K :=
    ⟨LinearMap.toMatrix' Φ, LinearMap.toMatrix' Ψ,
      by rw [← LinearMap.toMatrix'_comp, hΦΨ, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, hΨΦ, LinearMap.toMatrix'_id]⟩
  refine ⟨g, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul,
    show g.1.mulVecLin = Φ from by rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']]
  exact LinearMap.ext hAΦ

end SunTwoMsgScheme

section SunTwoMsgCorrectness

/-- For any injective map `idx : Fin k → Fin (N * S)` with `k ≤ S * S` and injective `z`,
the $k \times S^2$ Vandermonde row-submatrix `(sunVFull z).submatrix idx id` has rank `k`. -/
theorem rank_sunVFull_submatrix_eq {N S k : ℕ} {K : Type*} [Field K]
    (hk : k ≤ S * S) {z : Fin (N * S) → K} (hz : Function.Injective z)
    {idx : Fin k → Fin (N * S)} (hidx : Function.Injective idx) :
    ((sunVFull z).submatrix idx id).rank = k := by
  let A := (sunVFull z).submatrix idx id
  apply le_antisymm
  · simpa using A.rank_le_card_height
  · let colEmb : Fin k → Fin (S * S) := Fin.castLE hk
    have hsub : A.submatrix id colEmb = Matrix.vandermonde (z ∘ idx) := by
      ext r c
      simp [A, sunVFull, colEmb, Matrix.vandermonde_apply]
    have hdet : (Matrix.vandermonde (z ∘ idx)).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr (hz.comp hidx)
    have h1 : (A.submatrix id colEmb).rank = k := by
      rw [hsub, Matrix.rank_of_isUnit _
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)), Fintype.card_fin]
    have hle := Matrix.rank_submatrix_le A id colEmb
    rw [h1] at hle
    exact hle

/-- For any injective map `idx : Fin (T * S) → Fin (N * S)` and injective `z`,
the $(T S) \times (T S)$ Vandermonde row-submatrix `(sunVInt z).submatrix idx id`
has unit determinant. -/
theorem isUnit_det_sunVInt_submatrix {N S T : ℕ} {K : Type*} [Field K]
    {z : Fin (N * S) → K} (hz : Function.Injective z)
    {idx : Fin (T * S) → Fin (N * S)} (hidx : Function.Injective idx) :
    IsUnit ((sunVInt (T := T) z).submatrix idx id).det := by
  have hsub : (sunVInt (T := T) z).submatrix idx id = Matrix.vandermonde (z ∘ idx) := by
    ext r c
    simp [sunVInt, Matrix.vandermonde_apply]
  rw [hsub, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact hz.comp hidx

/-- For any injective map `idx : Fin (S * S) → Fin (N * S)` and injective `z`,
the $S^2 \times S^2$ Vandermonde row-submatrix `(sunVFull z).submatrix idx id`
has unit determinant. -/
theorem isUnit_det_sunVFull_submatrix {N S : ℕ} {K : Type*} [Field K]
    {z : Fin (N * S) → K} (hz : Function.Injective z)
    {idx : Fin (S * S) → Fin (N * S)} (hidx : Function.Injective idx) :
    IsUnit ((sunVFull z).submatrix idx id).det := by
  have hsub : (sunVFull z).submatrix idx id = Matrix.vandermonde (z ∘ idx) := by
    ext r c
    simp [sunVFull, Matrix.vandermonde_apply]
  rw [hsub, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact hz.comp hidx

/-- Row-submatrix multiplication on the left commutes with `submatrix r id`. -/
theorem submatrix_mul_left_id {l m n p : Type*} [Fintype m]
    {R : Type*} [CommSemiring R] (M : Matrix l m R) (N : Matrix m n R) (r : p → l) :
    (M * N).submatrix r id = M.submatrix r id * N := by
  ext i j
  simp [Matrix.mul_apply]

/-- Helper: unified decoder verification for `sunTwoMsgQuery` restricted to `S` servers
(`e : Fin S ≃ κ`) and message `m : Fin 2`. For `m = 0`, message `0` is in `EA` (with pure rows
`0..T-1` and sum rows `2T..S+T-1`) and interference is in `EB` (with pure rows `T..2T-1` and sum
rows `2T..S+T-1`); for `m = 1`, `EA` and `EB` swap roles. -/
private lemma sunTwoMsgQuery_restrictServers_decoder_aux
    {N S T : ℕ} {K : Type*} [Field K]
    (hTS : T < S) {z : Fin (N * S) → K} (hz : Function.Injective z)
    {κ : Finset (Fin N)} (e : Fin S ≃ κ) (m : Fin 2) (f : SunTwoMsgFactor S T K) :
    ((sunTwoMsgQuery hTS z m f).restrictServers e).SatisfiesCorrectnessCondition m := by
  let Qκ := (sunTwoMsgQuery hTS z m f).restrictServers e
  let idxAll : Fin S × Fin S → Fin (N * S) := fun js ↦ sunSlot (e js.1).1 js.2
  have hidxAll : Function.Injective idxAll := by
    rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h
    have hpair := @sunSlot_injective N S ((e j₁).1, s₁) ((e j₂).1, s₂) h
    exact Prod.ext (e.injective (Subtype.ext (Prod.mk.inj hpair).1)) (Prod.mk.inj hpair).2
  let eAll : Fin S × Fin S ≃ Fin (S * S) := finProdFinEquiv
  let idxSq : Fin (S * S) → Fin (N * S) := idxAll ∘ eAll.symm
  let VfullSq : Matrix (Fin (S * S)) (Fin (S * S)) K := (sunVFull z).submatrix idxSq id
  have hVfullSq_unit : IsUnit VfullSq.det :=
    isUnit_det_sunVFull_submatrix hz (hidxAll.comp eAll.symm.injective)
  have hVP_unit : IsUnit (VfullSq * f.1.1).det := by
    rw [Matrix.det_mul]
    exact hVfullSq_unit.mul (isUnit_iff_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero f.1))
  let idxPure : Fin S × Fin T → Fin (N * S) :=
    fun jt ↦ sunSlot (e jt.1).1 ⟨jt.2.1, lt_trans jt.2.2 hTS⟩
  have hidxPure : Function.Injective idxPure := by
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
    have hpair :=
      @sunSlot_injective N S ((e j₁).1, ⟨t₁.1, lt_trans t₁.2 hTS⟩)
        ((e j₂).1, ⟨t₂.1, lt_trans t₂.2 hTS⟩) h
    exact Prod.ext (e.injective (Subtype.ext (Prod.mk.inj hpair).1))
      (Fin.ext (Fin.mk.inj (Prod.mk.inj hpair).2))
  let ePure : Fin S × Fin T ≃ Fin (T * S) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm S T))
  let idxPureSq : Fin (T * S) → Fin (N * S) := idxPure ∘ ePure.symm
  let VintPure : Matrix (Fin (T * S)) (Fin (T * S)) K :=
    (sunVInt (T := T) z).submatrix idxPureSq id
  have hVintPure_unit : IsUnit VintPure.det :=
    isUnit_det_sunVInt_submatrix hz (hidxPure.comp ePure.symm.injective)
  let idxSum : Fin S × Fin (S - T) → Fin (N * S) :=
    fun js ↦ sunSlot (e js.1).1 ⟨T + js.2.1, by omega⟩
  let VintSum : Matrix (Fin S × Fin (S - T)) (Fin (T * S)) K :=
    (sunVInt (T := T) z).submatrix idxSum id
  let Ccancel : Matrix (Fin S × Fin (S - T)) (Fin (T * S)) K := VintSum * VintPure⁻¹
  have hcancel : Ccancel * VintPure = VintSum := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVintPure_unit, Matrix.mul_one]
  let Eint : Matrix (Fin (N * S)) (Fin (S * S)) K := sunVInt (T := T) z * f.2.1
  have hcancel_Eint : Ccancel * Eint.submatrix idxPureSq id = Eint.submatrix idxSum id := by
    rw [submatrix_mul_left_id, submatrix_mul_left_id, ← Matrix.mul_assoc, hcancel]
  let Row := LinearPIRQuery.StackedRow S (fun _ ↦ S + T)
  let mkPureRow : Fin T → Fin (S + T) := fun t ↦ ⟨t.1, by omega⟩
  let mkSumRow : Fin S → Fin (S + T) := fun s ↦ ⟨T + s.1, by omega⟩
  let mkDiffNat : ℕ → Fin (S - T) := fun n ↦
    if hn : n - T < S - T then ⟨n - T, hn⟩ else ⟨0, Nat.sub_pos_of_lt hTS⟩
  let targetRow (s : Fin S) : Fin (S + T) :=
    if m = 0 ∧ s.1 < T then ⟨s.1, by omega⟩ else mkSumRow s
  let intPureRow (t : Fin T) : Fin (S + T) :=
    if m = 0 then mkSumRow ⟨t.1, lt_trans t.2 hTS⟩ else mkPureRow t
  let D : Matrix (Fin (S * S)) Row K := Matrix.of fun c jr ↦
    let js := finProdFinEquiv.symm c
    let s := js.2
    if s.1 < T then
      if jr = ⟨js.1, targetRow s⟩ then 1 else 0
    else
      (if jr = ⟨js.1, targetRow s⟩ then 1 else 0) -
        ∑ p : Fin (T * S),
          let jt := ePure.symm p
          if jr = ⟨jt.1, intPureRow jt.2⟩ then Ccancel (js.1, mkDiffNat s.1) p else 0
  have hunit_sum : ∀ (j₀ : Fin S) (r₀ : Fin (S + T)) (g : Fin S → Fin (S + T) → K),
      (∑ j : Fin S, ∑ r : Fin (S + T),
        (if (⟨j, r⟩ : Row) = ⟨j₀, r₀⟩ then (1 : K) else 0) * g j r) = g j₀ r₀ := by
    intro j₀ r₀ g
    rw [Finset.sum_eq_single j₀, Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr
      simp [show (⟨j₀, r⟩ : Row) ≠ ⟨j₀, r₀⟩ from fun h ↦ hr (eq_of_heq (Sigma.ext_iff.mp h).2)]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro j _ hj
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp [show (⟨j, r⟩ : Row) ≠ ⟨j₀, r₀⟩ from fun h ↦ hj (Sigma.ext_iff.mp h).1]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hm01 : m = 0 ∨ m = 1 := by omega
  have htarget_block : ∀ (s : Fin S) (j : Fin S) (col : Fin (S * S)),
      Qκ.block j m (targetRow s) col = (sunVFull z * f.1.1) (sunSlot (e j).1 s) col := by
    intro s j col
    simp only [Qκ, LinearPIRQuery.restrictServers_block]
    rw [sunTwoMsgQuery_block_apply]
    rcases hm01 with rfl | rfl
    · by_cases hs : s.1 < T
      · simp [targetRow, hs]
      · have hr1 : ¬(targetRow s).1 < T := by simp [targetRow, hs, mkSumRow]
        have hr2 : ¬(targetRow s).1 < 2 * T := by simp [targetRow, hs, mkSumRow]; omega
        have hsub : (targetRow s).1 - T = s.1 := by simp [targetRow, hs, mkSumRow]
        simp only [↓reduceIte, hr1, hr2, ↓reduceDIte, hsub]
    · have hr1 : ¬(targetRow s).1 < T := by simp [targetRow, mkSumRow]
      have hsub : (targetRow s).1 - T = s.1 := by simp [targetRow, mkSumRow]
      by_cases hr2 : (targetRow s).1 < 2 * T
      · simp only [Fin.isValue, ↓reduceIte, hr1, hr2, ↓reduceDIte, hsub]
      · simp only [Fin.isValue, ↓reduceIte, hr1, hr2, ↓reduceDIte, hsub]
        rfl
  have hint_block : ∀ (k : Fin 2), k ≠ m →
      (∀ (s : Fin S) (j : Fin S) (col : Fin (S * S)),
        Qκ.block j k (targetRow s) col =
          if s.1 < T then 0 else Eint (sunSlot (e j).1 s) col) ∧
      (∀ (t : Fin T) (j : Fin S) (col : Fin (S * S)),
        Qκ.block j k (intPureRow t) col =
          Eint (sunSlot (e j).1 ⟨t.1, lt_trans t.2 hTS⟩) col) := by
    intro k hkm
    simp only [Qκ, LinearPIRQuery.restrictServers_block]
    rcases hm01 with rfl | rfl
    · obtain rfl : k = 1 := Fin.ext (by omega)
      refine ⟨fun s j col ↦ ?_, fun t j col ↦ ?_⟩
      · rw [sunTwoMsgQuery_block_apply]
        by_cases hs : s.1 < T
        · simp [targetRow, hs]
        · have hr1 : ¬(targetRow s).1 < T := by simp [targetRow, hs, mkSumRow]
          have hr2 : ¬(targetRow s).1 < 2 * T := by simp [targetRow, hs, mkSumRow]; omega
          have hsub : (targetRow s).1 - T = s.1 := by simp [targetRow, hs, mkSumRow]
          simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hr1, hr2, ↓reduceDIte, hs, hsub, Eint]
          rfl
      · rw [sunTwoMsgQuery_block_apply]
        have hr1 : ¬(intPureRow t).1 < T := by simp [intPureRow, mkSumRow]
        have hr2 : (intPureRow t).1 < 2 * T := by simp [intPureRow, mkSumRow]; omega
        have hsub : (intPureRow t).1 - T = t.1 := by simp [intPureRow, mkSumRow]
        simp only [Fin.isValue, ↓reduceIte, hr1, hr2, ↓reduceDIte, hsub, Eint]
        rfl
    · obtain rfl : k = 0 := Fin.ext (by omega)
      refine ⟨fun s j col ↦ ?_, fun t j col ↦ ?_⟩
      · rw [sunTwoMsgQuery_block_apply]
        have hr1 : ¬(targetRow s).1 < T := by simp [targetRow, mkSumRow]
        by_cases hs : s.1 < T
        · have hr2 : (targetRow s).1 < 2 * T := by simp [targetRow, mkSumRow]; omega
          simp [hr1, hr2, hs]
        · have hr2 : ¬(targetRow s).1 < 2 * T := by simp [targetRow, mkSumRow]; omega
          have hsub : (targetRow s).1 - T = s.1 := by simp [targetRow, mkSumRow]
          simp only [↓reduceIte, Fin.isValue, one_ne_zero, hr1, hr2, ↓reduceDIte, hs, hsub, Eint]
      · rw [sunTwoMsgQuery_block_apply]
        have hr1 : (intPureRow t).1 < T := by simp [intPureRow, mkPureRow]
        simp only [↓reduceIte, Fin.isValue, one_ne_zero, hr1, ↓reduceDIte, Eint]
        rfl
  have hDrow_lt : ∀ (j₀ : Fin S) (s : Fin S), s.1 < T → ∀ (j : Fin S) (r : Fin (S + T)),
      D (eAll (j₀, s)) ⟨j, r⟩ = if (⟨j, r⟩ : Row) = ⟨j₀, targetRow s⟩ then 1 else 0 := by
    intro j₀ s hs j r
    dsimp [D]; rw [Equiv.symm_apply_apply]; simp only [hs, ↓reduceIte]
  have hDrow_ge : ∀ (j₀ : Fin S) (s : Fin S), ¬(s.1 < T) → ∀ (j : Fin S) (r : Fin (S + T)),
      D (eAll (j₀, s)) ⟨j, r⟩ =
        (if (⟨j, r⟩ : Row) = ⟨j₀, targetRow s⟩ then 1 else 0) -
          ∑ p : Fin (T * S),
            let jt := ePure.symm p
            if (⟨j, r⟩ : Row) = ⟨jt.1, intPureRow jt.2⟩ then
              Ccancel (j₀, mkDiffNat s.1) p
            else 0 := by
    intro j₀ s hs j r
    dsimp [D]; rw [Equiv.symm_apply_apply]; simp only [hs, ↓reduceIte]
  have hDm : D * Qκ.stackedBlock m = VfullSq * f.1.1 := by
    rw [← submatrix_mul_left_id (sunVFull z) f.1.1 idxSq]
    ext c col
    obtain ⟨⟨j₀, s⟩, rfl⟩ := eAll.surjective c
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [LinearPIRQuery.stackedBlock_apply]
    have hidx_eq : idxSq (eAll (j₀, s)) = sunSlot (e j₀).1 s := by simp [idxSq, idxAll]
    by_cases hs : s.1 < T
    · simp_rw [hDrow_lt j₀ s hs]
      rw [hunit_sum j₀ (targetRow s) (fun j r ↦ Qκ.block j m r col), htarget_block s j₀ col]
      simp [hidx_eq]
    · simp_rw [hDrow_ge j₀ s hs, sub_mul, Finset.sum_sub_distrib]
      rw [hunit_sum j₀ (targetRow s) (fun j r ↦ Qκ.block j m r col)]
      have hkill :
          (∑ j : Fin S, ∑ r : Fin (S + T),
            (∑ p : Fin (T * S),
              let jt := ePure.symm p
              if (⟨j, r⟩ : Row) = ⟨jt.1, intPureRow jt.2⟩ then
                Ccancel (j₀, mkDiffNat s.1) p
              else 0) * Qκ.block j m r col) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr_int : ∃ t : Fin T, r = intPureRow t
        · rcases hr_int with ⟨t, rfl⟩
          have hblk0 : Qκ.block j m (intPureRow t) col = 0 := by
            simp only [Qκ, LinearPIRQuery.restrictServers_block]
            rw [sunTwoMsgQuery_block_apply]
            rcases hm01 with rfl | rfl
            · have hr1 : ¬(intPureRow t).1 < T := by simp [intPureRow, mkSumRow]
              have hr2 : (intPureRow t).1 < 2 * T := by simp [intPureRow, mkSumRow]; omega
              simp [hr1, hr2]
            · have hr1 : (intPureRow t).1 < T := by simp [intPureRow, mkPureRow]
              simp [hr1]
          rw [hblk0, mul_zero]
        · push Not at hr_int
          have hp0 :
              (∑ p : Fin (T * S),
                let jt := ePure.symm p
                if (⟨j, r⟩ : Row) = ⟨jt.1, intPureRow jt.2⟩ then
                  Ccancel (j₀, mkDiffNat s.1) p
                else 0) = 0 := Finset.sum_eq_zero fun p _ ↦ by
            dsimp only
            split_ifs with hEq
            · exact absurd (eq_of_heq (Sigma.ext_iff.mp hEq).2) (hr_int (ePure.symm p).2)
            · rfl
          rw [hp0, zero_mul]
      rw [hkill, sub_zero, htarget_block s j₀ col]
      simp [hidx_eq]
  refine ⟨(VfullSq * f.1.1)⁻¹ * D, ?_⟩
  rw [Qκ.mul_stackedMatrix_eq_targetBlockMatrix_iff m ((VfullSq * f.1.1)⁻¹ * D)]
  refine ⟨?_, fun k hkm ↦ ?_⟩
  · rw [Matrix.mul_assoc, hDm, Matrix.nonsing_inv_mul _ hVP_unit]
  · have hDk0 : D * Qκ.stackedBlock k = 0 := by
      ext c col
      obtain ⟨⟨j₀, s⟩, rfl⟩ := eAll.surjective c
      rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.zero_apply]
      simp only [LinearPIRQuery.stackedBlock_apply]
      by_cases hs : s.1 < T
      · simp_rw [hDrow_lt j₀ s hs]
        rw [hunit_sum j₀ (targetRow s) (fun j r ↦ Qκ.block j k r col),
          (hint_block k hkm).1 s j₀ col]
        simp [hs]
      · simp_rw [hDrow_ge j₀ s hs, sub_mul, Finset.sum_sub_distrib]
        rw [hunit_sum j₀ (targetRow s) (fun j r ↦ Qκ.block j k r col),
          (hint_block k hkm).1 s j₀ col]
        simp only [hs, ↓reduceIte]
        have hswap :
            (∑ j : Fin S, ∑ r : Fin (S + T),
              (∑ p : Fin (T * S),
                let jt := ePure.symm p
                if (⟨j, r⟩ : Row) = ⟨jt.1, intPureRow jt.2⟩ then
                  Ccancel (j₀, mkDiffNat s.1) p
                else 0) * Qκ.block j k r col) =
              ∑ p : Fin (T * S),
                Ccancel (j₀, mkDiffNat s.1) p * Eint (idxPureSq p) col := by
          simp_rw [Finset.sum_mul]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          set jt := ePure.symm p
          let coeff : K := Ccancel (j₀, mkDiffNat s.1) p
          change (∑ j : Fin S, ∑ r : Fin (S + T),
              (if (⟨j, r⟩ : Row) = ⟨jt.1, intPureRow jt.2⟩ then coeff else 0) *
                Qκ.block j k r col) =
            coeff * Eint (idxPureSq p) col
          have hite :
              (∑ j : Fin S, ∑ r : Fin (S + T),
                (if (⟨j, r⟩ : Row) = ⟨jt.1, intPureRow jt.2⟩ then coeff else 0) *
                  Qκ.block j k r col) =
                ∑ j : Fin S, ∑ r : Fin (S + T),
                  (if (⟨j, r⟩ : Row) = ⟨jt.1, intPureRow jt.2⟩ then (1 : K) else 0) *
                    (coeff * Qκ.block j k r col) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by
              split_ifs <;> simp [coeff]
          have hterm := hunit_sum jt.1 (intPureRow jt.2) (fun j r ↦ coeff * Qκ.block j k r col)
          rw [hite, hterm, (hint_block k hkm).2 jt.2 jt.1 col]
          rfl
        have hn : s.1 - T < S - T := by omega
        have hmk : mkDiffNat s.1 = ⟨s.1 - T, hn⟩ := by simp [mkDiffNat, hn]
        have hmul_entry :=
          congr_fun (congr_fun hcancel_Eint (j₀, ⟨s.1 - T, hn⟩)) col
        have hidx_sum : idxSum (j₀, ⟨s.1 - T, hn⟩) = sunSlot (e j₀).1 s := by
          simp only [idxSum, sunSlot]; congr 1; omega
        rw [hswap, hmk]
        have hcancel_eq :
            (∑ p : Fin (T * S), Ccancel (j₀, ⟨s.1 - T, hn⟩) p * Eint (idxPureSq p) col) =
              Eint (sunSlot (e j₀).1 s) col := by
          simpa [Matrix.mul_apply, Matrix.submatrix_apply, hidx_sum] using hmul_entry
        rw [hcancel_eq, sub_self]
    rw [Matrix.mul_assoc, hDk0, Matrix.mul_zero]

/-- **Correctness on any $S$-server subset $\kappa$**: for `1 ≤ T < S ≤ N` and injective `z`,
restricting `sunTwoMsgQuery hTS z m f` to any $S$-server subset $\kappa$ (via `e : Fin S ≃ κ`)
satisfies Theorem 1 correctness for message `m`. -/
theorem sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition
    {N S T : ℕ} {K : Type*} [Field K]
    (_hT : 1 ≤ T) (hTS : T < S)
    {z : Fin (N * S) → K} (hz : Function.Injective z)
    {κ : Finset (Fin N)} (e : Fin S ≃ κ) (m : Fin 2) (f : SunTwoMsgFactor S T K) :
    ((sunTwoMsgQuery hTS z m f).restrictServers e).SatisfiesCorrectnessCondition m :=
  sunTwoMsgQuery_restrictServers_decoder_aux hTS hz e m f

/-- **Correctness on $N = S + \mu$ servers** from $S$-subset correctness when $S \le N$:
for `1 ≤ T < S ≤ N` and injective `z`, `sunTwoMsgQuery hTS z m f` satisfies Theorem 1 correctness
for message `m` across all $N$ servers by decoding from the first $S$ servers and padding with `0`.
-/
theorem sunTwoMsgQuery_satisfiesCorrectnessCondition_of_le
    {N S T : ℕ} {K : Type*} [Field K]
    (hT : 1 ≤ T) (hTS : T < S) (hSN : S ≤ N)
    {z : Fin (N * S) → K} (hz : Function.Injective z)
    (m : Fin 2) (f : SunTwoMsgFactor S T K) :
    (sunTwoMsgQuery hTS z m f).SatisfiesCorrectnessCondition m := by
  let κ₀ : Finset (Fin N) := Finset.univ.image (Fin.castLE hSN)
  let e₀ : Fin S ≃ κ₀ :=
    { toFun := fun j ↦ ⟨Fin.castLE hSN j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨j.1, by rcases Finset.mem_image.mp hj with ⟨j', _, rfl⟩; exact j'.2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  obtain ⟨D₀, hD₀⟩ :=
    sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition hT hTS hz e₀ m f
  let D : Matrix (Fin (S * S)) (LinearPIRQuery.StackedRow N (fun _ ↦ S + T)) K :=
    Matrix.of fun c ⟨j, r⟩ ↦ if hj : j.1 < S then D₀ c ⟨⟨j.1, hj⟩, r⟩ else 0
  refine ⟨D, ?_⟩
  ext c kc
  rw [← congr_fun (congr_fun hD₀ c) kc]
  simp only [Matrix.mul_apply, LinearPIRQuery.stackedMatrix_apply, Fintype.sum_sigma, D]
  change (∑ j : Fin N, ∑ r : Fin (S + T),
      (if hj : j.1 < S then D₀ c ⟨⟨j.1, hj⟩, r⟩ else 0) *
        (sunTwoMsgQuery hTS z m f).block j kc.1 r kc.2) =
    ∑ j₀ : Fin S, ∑ r : Fin (S + T),
      D₀ c ⟨j₀, r⟩ * ((sunTwoMsgQuery hTS z m f).restrictServers e₀).block j₀ kc.1 r kc.2
  rw [← Finset.sum_subset (Finset.subset_univ κ₀)]
  · rw [← Finset.sum_coe_sort κ₀]
    refine Fintype.sum_equiv e₀.symm _ _ fun j₀ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hjlt : j₀.1.1 < S := (e₀.symm j₀).2
    have hblk : ((sunTwoMsgQuery hTS z m f).restrictServers e₀).block (e₀.symm j₀) kc.1 r kc.2 =
        (sunTwoMsgQuery hTS z m f).block j₀.1 kc.1 r kc.2 := by
      simp [LinearPIRQuery.restrictServers_block, e₀]
    rw [hblk]
    simp [e₀, hjlt]
  · intro j _ hj_not
    have hnot_lt : ¬(j.1 < S) := fun hjlt ↦
      hj_not (Finset.mem_image.mpr ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hnot_lt]

end SunTwoMsgCorrectness

end Papers.arxiv_2511_06003

end
