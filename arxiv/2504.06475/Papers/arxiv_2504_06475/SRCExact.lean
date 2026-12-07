module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06475.KhatriRaoQB
public import Papers.arxiv_2504_06475.SRCContraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Exact Recovery Theorem for Successive Randomized Compression (`arXiv:2504.06475v2`)

Formalizes Theorem 3 (`thm:src-exact`, Appendix B `app:src-exact-proof`) of Camaño–Epperly–Tropp
(*Successive randomized compression: A randomized algorithm for the compressed MPO-MPS product*,
`arXiv:2504.06475v2`) under standard Lean axioms:

1. **Orthonormal column bases and rank-preserving unfolding compression**
   (`exists_orthonormalColBasis`, `unfoldingColBasis`, `unfoldingBaseMat`,
   `rank_unfoldingBaseMat_le`): decomposes every unfolding `T_k = Q_k * B_k` into a fixed
   orthonormal column basis `Q_k` and reduced unfolding `B_k` of rank `T_k.rank ≤ χBar`.
2. **Deterministic projector invariance** (`tailProj_eq_of_srcScheme`,
   `srcCompress_eval_eq_of_baseExact`): proves by backward induction from `k = n` down to `k = 1`
   that if Khatri–Rao randomized QB recovers `B_k` at each interior cut `0 < k < n`, then
   `E_k * E_kᴴ * T_k = T_k` and `(srcCompress χBar H ψ Ω).eval = mpoApplyMPS H ψ`.
3. **Theorem 3 (`thm:src-exact`)** (`srcCompress_exact_real`, `srcCompress_exact_complex`):
   marginalizes the shared Khatri–Rao Gaussian ensemble `(Ω_0, ..., Ω_{n-2})` onto each prefix
   sub-ensemble via `TauCeti.measurePreserving_pi_comp_embedding` to conclude almost-sure exact
   recovery for all `n, d, χBar : ℕ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped BigOperators ComplexOrder Matrix
open Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability TensorTrain

/-! ### 1. Orthonormal Column Bases for Unfoldings -/

section OrthonormalColBasis

/-- Every complex matrix `A : Matrix m n ℂ` admits an orthonormal column basis
`Q : Matrix m (Fin A.rank) ℂ` spanning `range A.toEuclideanLin`, satisfying `Qᴴ * Q = 1`,
`Q * (Qᴴ * A) = A`, and `(Qᴴ * A).rank = A.rank`. -/
theorem exists_orthonormalColBasis {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    ∃ Q : Matrix m (Fin A.rank) ℂ,
      Qᴴ * Q = 1 ∧ Q * (Qᴴ * A) = A ∧ (Qᴴ * A).rank = A.rank ∧
        LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  classical
  let W : Submodule ℂ (EuclideanSpace ℂ m) := LinearMap.range A.toEuclideanLin
  have hdim : A.rank = Module.finrank ℂ W := A.rank_eq_finrank_range_toEuclideanLin
  let b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  let Q : Matrix m (Fin A.rank) ℂ :=
    Matrix.of fun i α ↦ ((b (Fin.cast hdim α) : W) : EuclideanSpace ℂ m).ofLp i
  have hQ : Qᴴ * Q = 1 := by
    ext α₁ α₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hortho := (orthonormal_iff_ite.mp b.orthonormal) (Fin.cast hdim α₁) (Fin.cast hdim α₂)
    have hinn : (∑ i : m, Qᴴ α₁ i * Q i α₂) =
        inner ℂ (b (Fin.cast hdim α₁)) (b (Fin.cast hdim α₂)) := by
      change (∑ i : m, star (Q i α₁) * Q i α₂) =
        inner ℂ ((b (Fin.cast hdim α₁) : W) : EuclideanSpace ℂ m)
          ((b (Fin.cast hdim α₂) : W) : EuclideanSpace ℂ m)
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Q, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinn, hortho]
    by_cases h : α₁ = α₂
    · subst h; simp
    · have hne : Fin.cast hdim α₁ ≠ Fin.cast hdim α₂ := fun heq ↦
        h (Fin.ext (by simpa using congrArg Fin.val heq))
      simp [h, hne]
  have hfac : Q * (Qᴴ * A) = A := by
    ext i j
    let e_j : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    let w : W := ⟨A.toEuclideanLin e_j, ⟨e_j, rfl⟩⟩
    have hw_coord : ∀ r : m, ((w : EuclideanSpace ℂ m).ofLp r) = A r j := fun r ↦ by
      change (A *ᵥ e_j.ofLp) r = A r j
      simp [e_j, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrepr := congrArg (fun u : W ↦ ((u : EuclideanSpace ℂ m).ofLp i)) (b.sum_repr' w)
    have hsum_cast : (∑ α' : Fin (Module.finrank ℂ W),
          ((inner ℂ (b α') w • b α' : W) : EuclideanSpace ℂ m).ofLp i) =
        ∑ α : Fin A.rank, Q i α * (Qᴴ * A) α j := by
      refine Fintype.sum_equiv (finCongr hdim.symm)
        (fun α' ↦ ((inner ℂ (b α') w • b α' : W) : EuclideanSpace ℂ m).ofLp i)
        (fun α ↦ Q i α * (Qᴴ * A) α j) fun α' ↦ ?_
      have hcast : Fin.cast hdim (finCongr hdim.symm α') = α' := Fin.ext rfl
      have hinner : inner ℂ (b α') w = (Qᴴ * A) (finCongr hdim.symm α') j := by
        change inner ℂ ((b α' : W) : EuclideanSpace ℂ m) (w : EuclideanSpace ℂ m) = _
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
        simp only [dotProduct, Pi.star_apply, Matrix.conjTranspose_apply, Q, Matrix.of_apply,
          hcast]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hw_coord r, mul_comm]
      have hsmul : ((inner ℂ (b α') w • b α' : W) : EuclideanSpace ℂ m).ofLp i =
          inner ℂ (b α') w * ((b α' : W) : EuclideanSpace ℂ m).ofLp i := rfl
      rw [hsmul, hinner]
      simp only [Q, Matrix.of_apply, hcast]
      exact mul_comm _ _
    have hsum_eval : ((∑ α' : Fin (Module.finrank ℂ W), inner ℂ (b α') w • b α' : W) :
          EuclideanSpace ℂ m).ofLp i =
        ∑ α' : Fin (Module.finrank ℂ W),
          ((inner ℂ (b α') w • b α' : W) : EuclideanSpace ℂ m).ofLp i := by
      rw [Submodule.coe_sum]
      suffices h : ∀ s : Finset (Fin (Module.finrank ℂ W)),
          (∑ α' ∈ s, ((inner ℂ (b α') w • b α' : W) : EuclideanSpace ℂ m)).ofLp i =
            ∑ α' ∈ s, ((inner ℂ (b α') w • b α' : W) : EuclideanSpace ℂ m).ofLp i from h _
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, Finset.sum_cons, ih]
    rw [Matrix.mul_apply, ← hsum_cast, ← hsum_eval, hrepr, hw_coord i]
  have hrank : (Qᴴ * A).rank = A.rank := by
    refine le_antisymm (Matrix.rank_mul_le_right Qᴴ A) ?_
    conv_lhs => rw [← hfac]
    exact Matrix.rank_mul_le_right Q (Qᴴ * A)
  have hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
    have hle : LinearMap.range A.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin := by
      conv_lhs => rw [← hfac, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Q (Qᴴ * A)]
      exact LinearMap.range_comp_le_range _ _
    have hQrank : Q.rank = A.rank := by
      refine le_antisymm ?_ ?_
      · simpa using Q.rank_le_card_width
      · conv_lhs => rw [← hfac]
        exact Matrix.rank_mul_le_left Q (Qᴴ * A)
    have hfin : Module.finrank ℂ (LinearMap.range A.toEuclideanLin) =
        Module.finrank ℂ (LinearMap.range Q.toEuclideanLin) := by
      rw [← A.rank_eq_finrank_range_toEuclideanLin,
        ← Q.rank_eq_finrank_range_toEuclideanLin, hQrank]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  exact ⟨Q, hQ, hfac, hrank, hrange⟩

/-- Canonical orthonormal column basis `Q_k` (`(d^{n-k}) × r_k`) for the column space of
`suffixPrefixUnfolding k hk T`. -/
def unfoldingColBasis {n d : ℕ} (T : (Fin n → Fin d) → ℂ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin (n - k) → Fin d) (Fin (suffixPrefixUnfolding k hk T).rank) ℂ :=
  (exists_orthonormalColBasis (suffixPrefixUnfolding k hk T)).choose

/-- `unfoldingColBasis T k hk` has orthonormal columns (`Q_kᴴ * Q_k = 1`). -/
theorem unfoldingColBasis_conjTranspose_mul_self {n d : ℕ} (T : (Fin n → Fin d) → ℂ)
    (k : ℕ) (hk : k ≤ n) :
    (unfoldingColBasis T k hk)ᴴ * unfoldingColBasis T k hk = 1 :=
  (exists_orthonormalColBasis (suffixPrefixUnfolding k hk T)).choose_spec.1

/-- The column space of `unfoldingColBasis T k hk` equals the column space of
`suffixPrefixUnfolding k hk T`. -/
theorem range_unfoldingColBasis {n d : ℕ} (T : (Fin n → Fin d) → ℂ) (k : ℕ) (hk : k ≤ n) :
    LinearMap.range (unfoldingColBasis T k hk).toEuclideanLin =
      LinearMap.range (suffixPrefixUnfolding k hk T).toEuclideanLin :=
  (exists_orthonormalColBasis (suffixPrefixUnfolding k hk T)).choose_spec.2.2.2

/-- Compressed fixed unfolding matrix `B_k = Q_kᴴ * T_k` (`rank(T_k) × d^k`) independent of any
random test matrices. -/
def unfoldingBaseMat {n d : ℕ} (T : (Fin n → Fin d) → ℂ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin (suffixPrefixUnfolding k hk T).rank) (Fin k → Fin d) ℂ :=
  (unfoldingColBasis T k hk)ᴴ * suffixPrefixUnfolding k hk T

/-- Definitional unfolding of `unfoldingBaseMat`. -/
theorem unfoldingBaseMat_def {n d : ℕ} (T : (Fin n → Fin d) → ℂ) (k : ℕ) (hk : k ≤ n) :
    unfoldingBaseMat T k hk = (unfoldingColBasis T k hk)ᴴ * suffixPrefixUnfolding k hk T := by rfl

/-- Exact factorization `Q_k * B_k = T_k`. -/
theorem unfoldingColBasis_mul_unfoldingBaseMat {n d : ℕ} (T : (Fin n → Fin d) → ℂ)
    (k : ℕ) (hk : k ≤ n) :
    unfoldingColBasis T k hk * unfoldingBaseMat T k hk = suffixPrefixUnfolding k hk T :=
  (exists_orthonormalColBasis (suffixPrefixUnfolding k hk T)).choose_spec.2.1

/-- `unfoldingBaseMat T k hk` preserves the rank of `suffixPrefixUnfolding k hk T`. -/
theorem rank_unfoldingBaseMat {n d : ℕ} (T : (Fin n → Fin d) → ℂ) (k : ℕ) (hk : k ≤ n) :
    (unfoldingBaseMat T k hk).rank = (suffixPrefixUnfolding k hk T).rank :=
  (exists_orthonormalColBasis (suffixPrefixUnfolding k hk T)).choose_spec.2.2.1

/-- If `T` admits an MPS representation of bond dimension at most `χBar`, then
`(unfoldingBaseMat T k hk).rank ≤ χBar` at every interior cut `0 < k < n`. -/
theorem rank_unfoldingBaseMat_le {n d χBar : ℕ} {T : (Fin n → Fin d) → ℂ}
    (hT : AdmitsMPSWithBondDim χBar T) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (unfoldingBaseMat T k hkn.le).rank ≤ χBar := by
  rw [rank_unfoldingBaseMat]
  exact rank_suffixPrefixUnfolding_le_of_admitsMPS hT hk0 hkn

end OrthonormalColBasis

/-! ### 2. Deterministic Exact-Recovery Criterion -/

section DeterministicExact

private lemma submatrix_cast_mul_conjTranspose_eq {M p q : ℕ} (h : q = p)
    (Q : Matrix (Fin M) (Fin p) ℂ) :
    Q.submatrix id (Fin.cast h) * (Q.submatrix id (Fin.cast h))ᴴ = Q * Qᴴ := by
  subst h
  ext i j
  simp

private lemma isometry_mul_basis_of_proj_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r]
    {P : Matrix m m ℂ} {Q : Matrix m r ℂ} {A : Matrix m n ℂ} (hP : P * A = A)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin) :
    P * Q = Q := by
  classical
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  have hv : Q.toEuclideanLin v ∈ LinearMap.range A.toEuclideanLin := by
    rw [← hrange]
    exact LinearMap.mem_range_self _ v
  rcases hv with ⟨w, hw⟩
  rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) P Q, LinearMap.comp_apply, ← hw,
    ← LinearMap.comp_apply (f := P.toEuclideanLin),
    ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) P A, hP]

private lemma colProj_mul_eq_of_range_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    {Q : Matrix m p ℂ} {A : Matrix m n ℂ}
    (hle : LinearMap.range A.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin) :
    Matrix.colProj Q * A = A := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) (Matrix.colProj Q) A, LinearMap.comp_apply,
    Matrix.toEuclideanLin_colProj]
  exact Submodule.starProjection_eq_self_iff.mpr (hle (LinearMap.mem_range_self _ v))

/-- Generic step propagation of exact tail projection: if `E_next` projects faithfully onto
`T_{k+1}` (`E_nextᴴ * E_next = 1` and `E_next * E_nextᴴ * T_{k+1} = T_{k+1}`),
`U = tailStepIsometry E_next`, `Q = thinQ Y` for an unfolding sketch `Y` with
`randomizedQB (Uᴴ * T_k) Ω_pref = Uᴴ * T_k` (where `Y = Uᴴ * T_k * Ω_pref`), and
`E_curr = U * Q.submatrix id (Fin.cast hcast)`, then `E_curr * E_currᴴ * T_k = T_k`. -/
theorem tailProj_step_of_qb_base {n d χBar : ℕ} (T : (Fin n → Fin d) → ℂ)
    {k : ℕ} (hlt : k < n)
    (E_next : Matrix (Fin (n - (k + 1)) → Fin d)
      (Fin (srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩)) ℂ)
    (hE_iso : E_nextᴴ * E_next = 1)
    (hE_proj : E_next * E_nextᴴ * suffixPrefixUnfolding (k + 1) hlt T =
      suffixPrefixUnfolding (k + 1) hlt T)
    (P : ℕ) (Ω_pref : Matrix (Fin k → Fin d) (Fin P) ℂ)
    (hQB : randomizedQB (unfoldingBaseMat T k hlt.le) Ω_pref = unfoldingBaseMat T k hlt.le)
    (hcast : srcRank d χBar n ⟨k, Nat.lt_succ_of_le hlt.le⟩ =
      min (d * srcRank d χBar n ⟨k + 1, Nat.succ_lt_succ hlt⟩) P) :
    let U := tailStepIsometry hlt E_next
    let E_curr := U * (thinQ (Uᴴ * suffixPrefixUnfolding k hlt.le T * Ω_pref)).submatrix id
      (Fin.cast hcast)
    E_curr * E_currᴴ * suffixPrefixUnfolding k hlt.le T = suffixPrefixUnfolding k hlt.le T := by
  intro U E_curr
  let Tk := suffixPrefixUnfolding k hlt.le T
  let Qk := unfoldingColBasis T k hlt.le
  let Bk := unfoldingBaseMat T k hlt.le
  let Y := Uᴴ * Tk * Ω_pref
  have hUU : Uᴴ * U = 1 := tailStepIsometry_conjTranspose_mul_self hlt hE_iso
  have hUT : U * Uᴴ * Tk = Tk := tailStepIsometry_mul_conjTranspose_unfolding hlt T E_next hE_proj
  have hUUQk : (U * Uᴴ) * Qk = Qk :=
    isometry_mul_basis_of_proj_eq hUT (range_unfoldingColBasis T k hlt.le)
  have hW_iso : (Uᴴ * Qk)ᴴ * (Uᴴ * Qk) = 1 := by
    calc (Uᴴ * Qk)ᴴ * (Uᴴ * Qk) = Qkᴴ * ((U * Uᴴ) * Qk) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp [Matrix.mul_assoc]
      _ = Qkᴴ * Qk := by rw [hUUQk]
      _ = 1 := unfoldingColBasis_conjTranspose_mul_self T k hlt.le
  have hWB : (Uᴴ * Qk) * Bk = Uᴴ * Tk := by
    rw [Matrix.mul_assoc, unfoldingColBasis_mul_unfoldingBaseMat]
  have hQBU : randomizedQB (Uᴴ * Tk) Ω_pref = Uᴴ * Tk := by
    rw [← hWB]
    exact (randomizedQB_mul_left_isometry_exact_iff hW_iso Bk Ω_pref).mpr hQB
  have hrange : LinearMap.range (Uᴴ * Tk).toEuclideanLin ≤
      LinearMap.range (thinQ Y).toEuclideanLin := by
    have h1 := (randomizedQB_eq_self_iff_range_le (Uᴴ * Tk) Ω_pref).mp hQBU
    have h2 : Y = Uᴴ * Tk * Ω_pref := rfl
    rw [← h2] at h1
    exact h1.trans (range_le_range_thinQ Y)
  have hcolProj : Matrix.colProj (thinQ Y) * (Uᴴ * Tk) = Uᴴ * Tk :=
    colProj_mul_eq_of_range_le hrange
  let Qre := (thinQ Y).submatrix id (Fin.cast hcast)
  have hQre : Qre * Qreᴴ = Matrix.colProj (thinQ Y) := by
    rw [submatrix_cast_mul_conjTranspose_eq hcast (thinQ Y), colProj_thinQ]
  calc E_curr * E_currᴴ * Tk
      = (U * Qre) * (U * Qre)ᴴ * Tk := rfl
    _ = U * (Qre * Qreᴴ) * (Uᴴ * Tk) := by
          rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
    _ = U * (Matrix.colProj (thinQ Y) * (Uᴴ * Tk)) := by
          rw [hQre, Matrix.mul_assoc]
    _ = (U * Uᴴ) * Tk := by rw [hcolProj, Matrix.mul_assoc]
    _ = Tk := hUT

/-- Deterministic tail-projector invariant for Algorithm 1 (`srcCompress`): if Khatri–Rao
randomized QB recovers `unfoldingBaseMat (mpoApplyMPS H ψ) j.1 _` at every interior site
`0 < j.1`, then `E_k * E_kᴴ * suffixPrefixUnfolding k hk (mpoApplyMPS H ψ) =
suffixPrefixUnfolding k hk (mpoApplyMPS H ψ)` for every `0 < k ≤ n`. -/
theorem tailProj_eq_of_srcScheme {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hd : 0 < d)
    (hexact : ∀ j : Fin n, 0 < j.1 →
      randomizedQB (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le)
        (khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2)) =
        unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le)
    {k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) :
    let E := mpsTailMat (srcCompress χBar H ψ Ω) hd k hk
    E * Eᴴ * suffixPrefixUnfolding k hk (mpoApplyMPS H ψ) =
      suffixPrefixUnfolding k hk (mpoApplyMPS H ψ) := by
  have hgen : ∀ (m k : ℕ) (hk0 : 0 < k) (hk : k ≤ n), n - k = m →
      let E := mpsTailMat (srcCompress χBar H ψ Ω) hd k hk
      E * Eᴴ * suffixPrefixUnfolding k hk (mpoApplyMPS H ψ) =
        suffixPrefixUnfolding k hk (mpoApplyMPS H ψ) := by
    intro m
    induction m with
    | zero =>
      intro k hk0 hk hm E
      have hkn : k = n := by omega
      subst k
      dsimp only [E]
      rw [mpsTailMat_last_mul_conjTranspose, Matrix.one_mul]
    | succ m ih =>
      intro k hk0 hk hm
      have hlt : k < n := by omega
      let j : Fin n := ⟨k, hlt⟩
      let η := srcCompress χBar H ψ Ω
      let E_next := mpsTailMat η hd (k + 1) hlt
      let U := tailStepIsometry hlt E_next
      let Ω_pref := khatriRaoPrefix Ω k (Nat.le_pred_of_lt hlt)
      have hE_iso : E_nextᴴ * E_next = 1 :=
        mpsTailMat_conjTranspose_mul_self_of_isRightCanonical (srcRank_last d χBar n) η
          (isRightCanonical_srcCompress χBar H ψ Ω) hd (Nat.succ_pos k) hlt
      have hE_proj : E_next * E_nextᴴ * suffixPrefixUnfolding (k + 1) hlt (mpoApplyMPS H ψ) =
          suffixPrefixUnfolding (k + 1) hlt (mpoApplyMPS H ψ) :=
        ih (k + 1) (Nat.succ_pos k) hlt (by omega)
      have hstep := tailProj_step_of_qb_base (mpoApplyMPS H ψ) hlt E_next hE_iso hE_proj χBar
        Ω_pref (hexact j hk0) (srcRank_interior_eq d χBar j hk0)
      have hE_eq : mpsTailMat η hd k hlt.le =
          U * (thinQ (Uᴴ * suffixPrefixUnfolding k hlt.le (mpoApplyMPS H ψ) * Ω_pref)).submatrix id
            (Fin.cast (srcRank_interior_eq d χBar j hk0)) := by
        rw [mpsTailMat_eq_tailStepIsometry_mul η hd hlt]
        congr 1
        rw [← srcUnfoldingSketch_eq H ψ Ω hd j]
        ext idx α
        obtain ⟨⟨s, β⟩, rfl⟩ := finProdFinEquiv.surjective idx
        simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Equiv.symm_apply_apply,
          Fin.cast_refl]
        exact srcCompress_cores_pos H ψ Ω (j := j) hk0 α s β
      dsimp only
      rw [hE_eq]
      exact hstep
  exact hgen (n - k) k hk0 hk rfl

/-- Deterministic exact recovery for Algorithm 1 (`srcCompress`) when `0 < n`, `0 < d`, and
Khatri–Rao randomized QB recovers `unfoldingBaseMat (mpoApplyMPS H ψ) j.1 _` at every interior
cut `0 < j.1`. -/
theorem srcCompress_eval_eq_of_baseExact {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ)
    (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (hn : 0 < n) (hd : 0 < d)
    (hexact : ∀ j : Fin n, 0 < j.1 →
      randomizedQB (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le)
        (khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2)) =
        unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le) :
    (srcCompress χBar H ψ Ω).eval = mpoApplyMPS H ψ := by
  funext i
  rw [srcCompress_eval_eq_tailProj H ψ Ω hn hd i]
  have htp := tailProj_eq_of_srcScheme H ψ Ω hd hexact Nat.zero_lt_one hn
  dsimp only at htp ⊢
  rw [htp, suffixPrefixUnfolding_apply]
  congr 1
  funext q
  simp only [splitIndex_symm_apply]
  by_cases hq : q.1 < 1
  · have hq0 : q = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hq)
    simp [hq0]
  · have hqge : 1 ≤ q.1 := Nat.le_of_not_lt hq
    simp only [hq, ↓reduceDIte]
    exact congrArg i (Fin.ext (by dsimp; omega))

end DeterministicExact

/-! ### 3. Almost-Sure Exact Recovery (Theorem 3, `thm:src-exact`) -/

section AlmostSureExact

/-- Under the real Khatri–Rao Gaussian law on `(Ω_0, ..., Ω_{n-2})`, randomized QB recovers every
interior compressed unfolding `unfoldingBaseMat (mpoApplyMPS H ψ) j.1 _` simultaneously with
probability one. -/
theorem ae_unfoldingBaseMat_real {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) (hadm : AdmitsMPSWithBondDim χBar (mpoApplyMPS H ψ)) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      ∀ j : Fin n, 0 < j.1 →
        randomizedQB (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le)
          (khatriRaoPrefix (fun k ↦ (Ω k).map Complex.ofReal) j.1 (Nat.le_pred_of_lt j.2)) =
          unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le := by
  rw [MeasureTheory.ae_all_iff]
  intro j
  by_cases hj : 0 < j.1
  · have hrank : (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le).rank ≤ χBar :=
      rank_unfoldingBaseMat_le hadm hj j.2
    have hqb := khatriRaoQB_exact_real_uniform (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le) hrank
    let emb : Fin j.1 ↪ Fin (n - 1) := Fin.castLEEmb (Nat.le_pred_of_lt j.2)
    have hmp : MeasurePreserving
        (fun (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℝ) (i : Fin j.1) ↦ Ω (emb i))
        (khatriRaoRealGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar)
        (khatriRaoRealGaussianLaw (fun _ : Fin j.1 ↦ d) χBar) := by
      rw [khatriRaoRealGaussianLaw_def, khatriRaoRealGaussianLaw_def]
      exact TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (n - 1) ↦ TauCeti.Probability.stdGaussianMatrix d χBar) emb
    have hae := hmp.quasiMeasurePreserving.ae hqb
    have hkr : ∀ Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℝ,
        khatriRaoPrefix (fun k ↦ (Ω k).map Complex.ofReal) j.1 (Nat.le_pred_of_lt j.2) =
          Matrix.piKhatriRao fun i ↦ (Ω (emb i)).map Complex.ofReal := fun Ω ↦ by
      ext col a
      simp only [khatriRaoPrefix_apply, Matrix.map_apply, Matrix.piKhatriRao_apply]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
    filter_upwards [hae] with Ω hΩ _
    simpa [hkr Ω] using hΩ
  · exact Filter.Eventually.of_forall fun _ hj' ↦ absurd hj' hj

/-- Under the complex Khatri–Rao Gaussian law on `(Ω_0, ..., Ω_{n-2})`, randomized QB recovers every
interior compressed unfolding `unfoldingBaseMat (mpoApplyMPS H ψ) j.1 _` simultaneously with
probability one. -/
theorem ae_unfoldingBaseMat_complex {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) (hadm : AdmitsMPSWithBondDim χBar (mpoApplyMPS H ψ)) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      ∀ j : Fin n, 0 < j.1 →
        randomizedQB (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le)
          (khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2)) =
          unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le := by
  rw [MeasureTheory.ae_all_iff]
  intro j
  by_cases hj : 0 < j.1
  · have hrank : (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le).rank ≤ χBar :=
      rank_unfoldingBaseMat_le hadm hj j.2
    have hqb := khatriRaoQB_exact_complex_uniform
      (unfoldingBaseMat (mpoApplyMPS H ψ) j.1 j.2.le) hrank
    let emb : Fin j.1 ↪ Fin (n - 1) := Fin.castLEEmb (Nat.le_pred_of_lt j.2)
    have hmp : MeasurePreserving
        (fun (Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ) (i : Fin j.1) ↦ Ω (emb i))
        (khatriRaoComplexGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar)
        (khatriRaoComplexGaussianLaw (fun _ : Fin j.1 ↦ d) χBar) := by
      rw [khatriRaoComplexGaussianLaw_def, khatriRaoComplexGaussianLaw_def]
      exact TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (n - 1) ↦ ProbabilityTheory.stdComplexGaussianMatrix d χBar) emb
    have hae := hmp.quasiMeasurePreserving.ae hqb
    have hkr : ∀ Ω : Fin (n - 1) → Matrix (Fin d) (Fin χBar) ℂ,
        khatriRaoPrefix Ω j.1 (Nat.le_pred_of_lt j.2) =
          Matrix.piKhatriRao fun i ↦ Ω (emb i) := fun Ω ↦ by
      ext col a
      simp only [khatriRaoPrefix_apply, Matrix.piKhatriRao_apply]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
    filter_upwards [hae] with Ω hΩ _
    simpa [hkr Ω] using hΩ
  · exact Filter.Eventually.of_forall fun _ hj' ↦ absurd hj' hj

private lemma eval_srcCompress_eq_applyMPS_zero {d χBar : ℕ} {D χ : Fin 1 → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last 0))] [NeZero (χ 0)] [NeZero (χ (Fin.last 0))]
    (H : MPO 0 d D) (ψ : MPS 0 d χ) (Ω : Fin 0 → Matrix (Fin d) (Fin χBar) ℂ) :
    (srcCompress χBar H ψ Ω).eval = mpoApplyMPS H ψ := by
  funext i
  have hsub : Subsingleton (Fin 0 → Fin d) := ⟨fun x y ↦ funext fun k ↦ Fin.elim0 k⟩
  rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_zero, Matrix.one_apply,
    mpoApplyMPS_apply]
  rw [Finset.sum_eq_single i (fun t _ hne ↦ absurd (Subsingleton.elim t i) hne)
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  rw [TTOperator.eval_def, TTOperator.prefixMat_zero, TTDecomposition.eval_def,
    TTDecomposition.prefixMat_zero, Matrix.one_apply, Matrix.one_apply]
  simp

/-- **Theorem 3 (`thm:src-exact`), real Gaussian case**: if `H |ψ⟩` admits an MPS representation of
bond dimension at most `χBar`, then Algorithm 1 (`srcCompress`) with real standard Gaussian test
matrices `Ω^{(0)}, ..., Ω^{(n-2)}` recovers `H |ψ⟩` exactly with probability one. -/
theorem srcCompress_exact_real {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ)
    (hadm : AdmitsMPSWithBondDim χBar (mpoApplyMPS H ψ)) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      (srcCompress χBar H ψ (fun j ↦ (Ω j).map Complex.ofReal)).eval = mpoApplyMPS H ψ := by
  by_cases hn : 0 < n
  · by_cases hd : 0 < d
    · filter_upwards [ae_unfoldingBaseMat_real H ψ hadm] with Ω hΩ
      exact srcCompress_eval_eq_of_baseExact H ψ _ hn hd hΩ
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst hd0
      exact Filter.Eventually.of_forall fun _ ↦ funext fun i ↦ Fin.elim0 (i ⟨0, hn⟩)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact Filter.Eventually.of_forall fun Ω ↦ eval_srcCompress_eq_applyMPS_zero H ψ _

/-- **Theorem 3 (`thm:src-exact`), complex Gaussian case**: if `H |ψ⟩` admits an MPS representation
of bond dimension at most `χBar`, then Algorithm 1 (`srcCompress`) with complex standard Gaussian
test matrices `Ω^{(0)}, ..., Ω^{(n-2)}` recovers `H |ψ⟩` exactly with probability one. -/
theorem srcCompress_exact_complex {n d χBar : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ)
    (hadm : AdmitsMPSWithBondDim χBar (mpoApplyMPS H ψ)) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin (n - 1) ↦ d) χBar,
      (srcCompress χBar H ψ Ω).eval = mpoApplyMPS H ψ := by
  by_cases hn : 0 < n
  · by_cases hd : 0 < d
    · filter_upwards [ae_unfoldingBaseMat_complex H ψ hadm] with Ω hΩ
      exact srcCompress_eval_eq_of_baseExact H ψ Ω hn hd hΩ
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst hd0
      exact Filter.Eventually.of_forall fun _ ↦ funext fun i ↦ Fin.elim0 (i ⟨0, hn⟩)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact Filter.Eventually.of_forall fun Ω ↦ eval_srcCompress_eq_applyMPS_zero H ψ _

end AlmostSureExact

end Papers.arxiv_2504_06475

end

end
