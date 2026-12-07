module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Finite Simplex Lattice, Multinomial Weights, and Aomoto–Gelfand Sums

Defines the finite integer simplex lattice `Site n N`, step operators `siteStepUp`/`siteStepDown`,
multinomial weights bridged to `TauCeti.Probability.multinomialWeightReal`, and terminating
Aomoto–Gelfand `(n+1, 2n+2)` hypergeometric sums `aomotoPolyFinite` and `aomotoPolyGeneral`.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

/-- Finite `n`-dimensional integer simplex lattice `X = {x ∈ ℕ^n | ∑ i, xᵢ ≤ N}`. -/
@[ext]
structure Site (n N : ℕ) where
  /-- Coordinate vector of site occupation numbers. -/
  val : Fin n → ℕ
  /-- Simplex upper bound on total coordinate sum. -/
  sum_le : ∑ i, val i ≤ N

@[simp]
theorem Site.val_mk {n N : ℕ} (v : Fin n → ℕ) (h : ∑ i, v i ≤ N) :
    (Site.mk v h).val = v := (rfl)

/-- Appended simplex count vector `(x₁, …, xₙ, N - ∑ i, xᵢ)` on `Fin (n + 1)`. -/
def siteToSimplexCount {n N : ℕ} (x : Site n N) : Fin (n + 1) → ℕ :=
  Fin.snoc x.val (N - ∑ i, x.val i)

theorem siteToSimplexCount_castSucc {n N : ℕ} (x : Site n N) (i : Fin n) :
    siteToSimplexCount x i.castSucc = x.val i := by
  unfold siteToSimplexCount
  exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) (N - ∑ j, x.val j) x.val i

theorem siteToSimplexCount_last {n N : ℕ} (x : Site n N) :
    siteToSimplexCount x (Fin.last n) = N - ∑ i, x.val i := by
  unfold siteToSimplexCount
  exact Fin.snoc_last (α := fun _ ↦ ℕ) (N - ∑ i, x.val i) x.val

theorem sum_siteToSimplexCount {n N : ℕ} (x : Site n N) :
    ∑ i, siteToSimplexCount x i = N := by
  rw [Fin.sum_univ_castSucc]
  simp only [siteToSimplexCount_castSucc, siteToSimplexCount_last]
  exact Nat.add_sub_cancel' x.sum_le

theorem siteToSimplexCount_injective {n N : ℕ} :
    Function.Injective (siteToSimplexCount (n := n) (N := N)) := by
  intro x y hxy
  ext i
  simpa [siteToSimplexCount] using congrFun hxy i.castSucc

/-- Equivalence between `Site n N` and `Finset.piAntidiag Finset.univ N` on `Fin (n + 1)`. -/
def siteEquivAntidiag (n N : ℕ) :
    Site n N ≃ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N where
  toFun x :=
    ⟨siteToSimplexCount x, Finset.mem_piAntidiag.2
      ⟨sum_siteToSimplexCount x, fun _ _ ↦ Finset.mem_univ _⟩⟩
  invFun k :=
    ⟨Fin.init k.1, by
      have hk := (Finset.mem_piAntidiag.1 k.2).1
      rw [Fin.sum_univ_castSucc] at hk
      exact Nat.le.intro hk⟩
  left_inv x := by
    ext i
    simp [siteToSimplexCount, Fin.init]
  right_inv k := by
    ext i
    have hk := (Finset.mem_piAntidiag.1 k.2).1
    rw [Fin.sum_univ_castSucc] at hk
    refine Fin.lastCases ?_ ?_ i
    · simp only [siteToSimplexCount_last]
      have hinit : (∑ j, Fin.init k.1 j) = ∑ j, k.1 (Fin.castSucc j) := rfl
      omega
    · intro j
      simp [siteToSimplexCount, Fin.init]

instance instDecidableEqSite (n N : ℕ) : DecidableEq (Site n N) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨Site.ext, congrArg Site.val⟩

theorem Site.val_injective {n N : ℕ} : Function.Injective (Site.val (n := n) (N := N)) :=
  fun _ _ h ↦ Site.ext h

instance instLinearOrderSite (n N : ℕ) : LinearOrder (Site n N) :=
  @LinearOrder.lift' (Site n N) (Fin n → ℕ) Pi.Lex.linearOrder Site.val Site.val_injective

instance instFintypeSite (n N : ℕ) : Fintype (Site n N) :=
  Fintype.ofEquiv _ (siteEquivAntidiag n N).symm

instance instZeroSite (n N : ℕ) : Zero (Site n N) :=
  ⟨⟨0, by simp⟩⟩

@[simp]
theorem Site.zero_val {n N : ℕ} (i : Fin n) : (0 : Site n N).val i = 0 := by rfl

instance instNonemptySite (n N : ℕ) : Nonempty (Site n N) := ⟨0⟩

/-- Coordinate sum `|x| = ∑ i, xᵢ`. -/
def siteSum {n N : ℕ} (x : Site n N) : ℕ := ∑ i, x.val i

theorem siteSum_def {n N : ℕ} (x : Site n N) : siteSum x = ∑ i, x.val i := by rfl

/-- Complementary coordinate `x₀ = N - |x|`. -/
def siteComplement {n N : ℕ} (x : Site n N) : ℕ := N - siteSum x

theorem siteComplement_def {n N : ℕ} (x : Site n N) :
    siteComplement x = N - ∑ i, x.val i := by rfl

/-- Step `x + eⱼ` when `∑ i, xᵢ < N`. -/
def siteStepUp {n N : ℕ} (x : Site n N) (j : Fin n) (h : ∑ i, x.val i < N) : Site n N :=
  ⟨fun i ↦ if i = j then x.val j + 1 else x.val i, by
    classical
    have hsum : (∑ i, if i = j then x.val j + 1 else x.val i) = (∑ i, x.val i) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]
      have herase : (∑ i ∈ Finset.univ.erase j, if i = j then x.val j + 1 else x.val i) =
          ∑ i ∈ Finset.univ.erase j, x.val i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [herase, add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    omega⟩

@[simp]
theorem siteStepUp_val {n N : ℕ} (x : Site n N) (j : Fin n) (h : ∑ i, x.val i < N) (i : Fin n) :
    (siteStepUp x j h).val i = if i = j then x.val j + 1 else x.val i := by rfl

theorem siteSum_siteStepUp {n N : ℕ} (x : Site n N) (j : Fin n) (h : ∑ i, x.val i < N) :
    ∑ i, (siteStepUp x j h).val i = (∑ i, x.val i) + 1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), siteStepUp_val]
  simp only [↓reduceIte]
  have herase : (∑ i ∈ Finset.univ.erase j, (siteStepUp x j h).val i) =
      ∑ i ∈ Finset.univ.erase j, x.val i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [herase, add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- Step `x - eⱼ` when `0 < xⱼ`. -/
def siteStepDown {n N : ℕ} (x : Site n N) (j : Fin n) (h : 0 < x.val j) : Site n N :=
  ⟨fun i ↦ if i = j then x.val j - 1 else x.val i, by
    classical
    have hsum : (∑ i, if i = j then x.val j - 1 else x.val i) ≤ ∑ i, x.val i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    exact hsum.trans x.sum_le⟩

@[simp]
theorem siteStepDown_val {n N : ℕ} (x : Site n N) (j : Fin n) (h : 0 < x.val j) (i : Fin n) :
    (siteStepDown x j h).val i = if i = j then x.val j - 1 else x.val i := by rfl

theorem siteSum_siteStepDown {n N : ℕ} (x : Site n N) (j : Fin n) (h : 0 < x.val j) :
    ∑ i, (siteStepDown x j h).val i + 1 = ∑ i, x.val i := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), siteStepDown_val]
  simp only [↓reduceIte]
  have herase : (∑ i ∈ Finset.univ.erase j, (siteStepDown x j h).val i) =
      ∑ i ∈ Finset.univ.erase j, x.val i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [herase, add_assoc, add_comm (∑ i ∈ Finset.univ.erase j, x.val i) 1, ← add_assoc,
    Nat.sub_add_cancel h, Finset.add_sum_erase _ _ (Finset.mem_univ j)]

theorem siteStepDown_siteStepUp {n N : ℕ} (x : Site n N) (j : Fin n) (h : ∑ i, x.val i < N) :
    siteStepDown (siteStepUp x j h) j (by simp) = x := by
  ext i
  by_cases hi : i = j <;> simp [hi, siteStepDown_val, siteStepUp_val]

theorem siteStepUp_siteStepDown {n N : ℕ} (x : Site n N) (j : Fin n) (h : 0 < x.val j) :
    siteStepUp (siteStepDown x j h) j (by
      have := siteSum_siteStepDown x j h
      have := x.sum_le
      omega) = x := by
  ext i
  by_cases hi : i = j
  · subst hi; simp [Nat.sub_add_cancel h]
  · simp [hi]

theorem siteStepUp_eq_iff {n N : ℕ} (x y : Site n N) (j : Fin n) (h : ∑ i, x.val i < N) :
    siteStepUp x j h = y ↔
      (0 < y.val j ∧ ∀ i, x.val i = if i = j then y.val j - 1 else y.val i) := by
  constructor
  · intro hxy
    subst hxy
    refine ⟨by simp, fun i ↦ ?_⟩
    by_cases hi : i = j <;> simp [hi]
  · rintro ⟨hy, hval⟩
    ext i
    by_cases hi : i = j
    · subst hi; simp [hval i]; omega
    · simp [hi, hval i]

theorem siteStepDown_eq_iff {n N : ℕ} (x y : Site n N) (j : Fin n) (h : 0 < x.val j) :
    siteStepDown x j h = y ↔
      (∑ i, y.val i < N ∧ ∀ i, x.val i = if i = j then y.val j + 1 else y.val i) := by
  constructor
  · intro hxy
    subst hxy
    refine ⟨by
      have := siteSum_siteStepDown x j h
      have := x.sum_le
      omega, fun i ↦ ?_⟩
    by_cases hi : i = j
    · subst hi; simp [Nat.sub_add_cancel h]
    · simp [hi]
  · rintro ⟨hy, hval⟩
    ext i
    by_cases hi : i = j
    · subst hi; simp [hval i]
    · simp [hi, hval i]

/-- Multinomial coefficient `N! / (x₁! ⋯ xₙ! (N - |x|)!)` on `Site n N`. -/
def siteMultiChoose {n N : ℕ} (x : Site n N) : ℕ :=
  Nat.multinomial Finset.univ (siteToSimplexCount x)

theorem siteMultiChoose_pos {n N : ℕ} (x : Site n N) : 0 < siteMultiChoose x :=
  Nat.multinomial_pos Finset.univ (siteToSimplexCount x)

theorem siteMultiChoose_ne_zero {n N : ℕ} (x : Site n N) : (siteMultiChoose x : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (siteMultiChoose_pos x).ne'

theorem siteMultiChoose_eq_div {n N : ℕ} (x : Site n N) :
    (siteMultiChoose x : ℝ) =
      (N.factorial : ℝ) /
        ((∏ i, ((x.val i).factorial : ℝ)) * ((N - ∑ i, x.val i).factorial : ℝ)) := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (n + 1))) (siteToSimplexCount x)
  rw [sum_siteToSimplexCount, Fin.prod_univ_castSucc] at hspec
  simp only [siteToSimplexCount_castSucc, siteToSimplexCount_last] at hspec
  have hspecR :
      ((∏ i, ((x.val i).factorial : ℝ)) * ((N - ∑ i, x.val i).factorial : ℝ)) *
        (siteMultiChoose x : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast hspec
  have hden : (∏ i, ((x.val i).factorial : ℝ)) * ((N - ∑ i, x.val i).factorial : ℝ) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_) ?_ <;>
      exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  exact (eq_div_iff_mul_eq hden).2 (by linarith)

theorem siteMultiChoose_siteStepUp {n N : ℕ} (x : Site n N) (j : Fin n) (h : ∑ i, x.val i < N) :
    (siteMultiChoose (siteStepUp x j h) : ℝ) * ((x.val j + 1 : ℕ) : ℝ) =
      (siteMultiChoose x : ℝ) * ((N - ∑ i, x.val i : ℕ) : ℝ) := by
  classical
  rw [siteMultiChoose_eq_div, siteMultiChoose_eq_div, siteSum_siteStepUp]
  have hprod : (∏ i, (((siteStepUp x j h).val i).factorial : ℝ)) =
      (∏ i, ((x.val i).factorial : ℝ)) * ((x.val j + 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i ↦ ((x.val i).factorial : ℝ)) (Finset.mem_univ j)]
    have herase : (∏ i ∈ Finset.univ.erase j, (((siteStepUp x j h).val i).factorial : ℝ)) =
        ∏ i ∈ Finset.univ.erase j, ((x.val i).factorial : ℝ) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [herase, siteStepUp_val]
    simp only [↓reduceIte, Nat.factorial_succ]
    push_cast
    ring
  have hfac : ((N - ∑ i, x.val i).factorial : ℝ) =
      ((N - ∑ i, x.val i : ℕ) : ℝ) * ((N - (∑ i, x.val i + 1)).factorial : ℝ) := by
    have hsub : N - ∑ i, x.val i = (N - (∑ i, x.val i + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
    push_cast
    ring
  rw [hprod, hfac]
  have hn0 : (∏ i, ((x.val i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn1 : ((x.val j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((N - (∑ i, x.val i + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn3 : ((N - ∑ i, x.val i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N - ∑ i, x.val i ≠ 0)
  field_simp

theorem siteMultiChoose_siteStepDown {n N : ℕ} (x : Site n N) (j : Fin n) (h : 0 < x.val j) :
    (siteMultiChoose (siteStepDown x j h) : ℝ) * ((N - ∑ i, x.val i + 1 : ℕ) : ℝ) =
      (siteMultiChoose x : ℝ) * (x.val j : ℝ) := by
  have hsum : ∑ i, (siteStepDown x j h).val i < N := by
    have := siteSum_siteStepDown x j h
    have := x.sum_le
    omega
  have hup := siteMultiChoose_siteStepUp (siteStepDown x j h) j hsum
  have hsubsum : N - ∑ i, (siteStepDown x j h).val i = N - ∑ i, x.val i + 1 := by
    have := siteSum_siteStepDown x j h
    have := x.sum_le
    omega
  have hj : (siteStepDown x j h).val j + 1 = x.val j := by
    simp [Nat.sub_add_cancel h]
  rw [siteStepUp_siteStepDown, hj, hsubsum] at hup
  linarith

/-- Multinomial distribution weight `W(x, N, η)` on `Site n N`. -/
def multinomialDist {n N : ℕ} (η : Fin n → ℝ) (x : Site n N) : ℝ :=
  (siteMultiChoose x : ℝ) * (1 - ∑ i, η i) ^ (N - ∑ i, x.val i) * ∏ i, η i ^ x.val i

theorem multinomialDist_def {n N : ℕ} (η : Fin n → ℝ) (x : Site n N) :
    multinomialDist η x =
      (siteMultiChoose x : ℝ) * (1 - ∑ i, η i) ^ (N - ∑ i, x.val i) * ∏ i, η i ^ x.val i :=
  by rfl

theorem multinomialDist_eq_tauCeti {n N : ℕ} (η : Fin n → ℝ) (hη : ∀ i, 0 ≤ η i)
    (hsum : ∑ i, η i ≤ 1) (x : Site n N) :
    multinomialDist η x =
      TauCeti.Probability.multinomialWeightReal
        (Fin.snoc (fun i ↦ (⟨η i, hη i⟩ : NNReal)) ⟨1 - ∑ i, η i, sub_nonneg.2 hsum⟩)
        (siteToSimplexCount x) := by
  let w : Fin (n + 1) → NNReal :=
    Fin.snoc (fun i ↦ (⟨η i, hη i⟩ : NNReal)) ⟨1 - ∑ i, η i, sub_nonneg.2 hsum⟩
  rw [multinomialDist_def, TauCeti.Probability.multinomialWeightReal_def]
  simp only [siteMultiChoose, Fin.prod_univ_castSucc, siteToSimplexCount_castSucc,
    siteToSimplexCount_last]
  have hcast : (∏ i : Fin n, ((w i.castSucc : NNReal) : ℝ) ^ x.val i) = ∏ i, η i ^ x.val i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (w i.castSucc : NNReal) = ⟨η i, hη i⟩ from Fin.snoc_castSucc _ _ i]
    rfl
  have hlast : ((w (Fin.last n) : NNReal) : ℝ) = 1 - ∑ i, η i := by
    rw [show (w (Fin.last n) : NNReal) = ⟨1 - ∑ i, η i, sub_nonneg.2 hsum⟩ from Fin.snoc_last _ _]
    rfl
  change _ = _ * ((∏ i : Fin n, ((w i.castSucc : NNReal) : ℝ) ^ x.val i) *
    ((w (Fin.last n) : NNReal) : ℝ) ^ (N - ∑ i, x.val i))
  rw [hcast, hlast]
  ring

theorem multinomialDist_pos {n N : ℕ} {η : Fin n → ℝ} (hη : ∀ i, 0 < η i)
    (hsum : ∑ i, η i < 1) (x : Site n N) : 0 < multinomialDist η x := by
  rw [multinomialDist_def]
  refine mul_pos (mul_pos (Nat.cast_pos.2 (siteMultiChoose_pos x)) ?_) ?_
  · exact pow_pos (sub_pos.2 hsum) _
  · exact Finset.prod_pos fun i _ ↦ pow_pos (hη i) _

theorem multinomialDist_nonneg {n N : ℕ} {η : Fin n → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hsum : ∑ i, η i ≤ 1) (x : Site n N) : 0 ≤ multinomialDist η x := by
  rw [multinomialDist_def η x]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 hsum) _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hη i) _)

/-- General multinomial summation identity over `Site n N` in any commutative semiring. -/
theorem sum_site_multinomial_mul_prod {R : Type*} [CommSemiring R] {n N : ℕ}
    (A₀ : R) (A : Fin n → R) :
    (∑ x : Site n N,
      (siteMultiChoose x : R) * A₀ ^ (N - ∑ i, x.val i) * ∏ i, A i ^ x.val i) =
      (A₀ + ∑ i, A i) ^ N := by
  have hsum : (∑ x : Site n N,
      (siteMultiChoose x : R) * A₀ ^ (N - ∑ i, x.val i) * ∏ i, A i ^ x.val i) =
      ∑ k : Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N,
        (Nat.multinomial Finset.univ k.1 : R) * ∏ i, Fin.snoc A A₀ i ^ k.1 i := by
    refine Fintype.sum_equiv (siteEquivAntidiag n N) _ _ fun x ↦ ?_
    simp only [siteEquivAntidiag, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, siteToSimplexCount_castSucc, siteToSimplexCount_last, siteMultiChoose]
    ring
  rw [hsum, Finset.univ_eq_attach]
  have hattach := Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N)
    (fun k ↦ (Nat.multinomial Finset.univ k : R) * ∏ i, Fin.snoc A A₀ i ^ k i)
  rw [hattach, ← Finset.sum_pow_eq_sum_piAntidiag, Fin.sum_univ_castSucc]
  simp [add_comm]

theorem sum_multinomialDist_eq_one {n N : ℕ} (η : Fin n → ℝ) :
    ∑ x : Site n N, multinomialDist η x = 1 := by
  have h := sum_site_multinomial_mul_prod (R := ℝ) (N := N) (1 - ∑ i, η i) η
  simpa [multinomialDist_def] using h

/-- Dual multinomial weight `W̄(m, N, p̄) = \binom{N}{m} ∏ j, p̄ⱼ ^ mⱼ` (`(2.13)`, `(4.18)`). -/
def multiChooseWeight {n N : ℕ} (pBar : Fin n → ℝ) (m : Site n N) : ℝ :=
  (siteMultiChoose m : ℝ) * ∏ j, pBar j ^ m.val j

theorem multiChooseWeight_def {n N : ℕ} (pBar : Fin n → ℝ) (m : Site n N) :
    multiChooseWeight pBar m = (siteMultiChoose m : ℝ) * ∏ j, pBar j ^ m.val j := by rfl

theorem sum_multiChooseWeight_eq {n N : ℕ} (pBar : Fin n → ℝ) :
    ∑ m : Site n N, multiChooseWeight pBar m = (1 + ∑ j, pBar j) ^ N := by
  simpa [multiChooseWeight_def] using sum_site_multinomial_mul_prod (R := ℝ) (N := N) (1 : ℝ) pBar

theorem multiChooseWeight_pos {n N : ℕ} {pBar : Fin n → ℝ} (hp : ∀ j, 0 < pBar j) (m : Site n N) :
    0 < multiChooseWeight pBar m :=
  mul_pos (Nat.cast_pos.2 (siteMultiChoose_pos m)) (Finset.prod_pos fun j _ ↦ pow_pos (hp j) _)

/-- Finite set of `n × n` nonnegative integer matrices with total sum `≤ B`. -/
def cMatFinset (n B : ℕ) : Finset (Fin n → Fin n → ℕ) :=
  (Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.range (B + 1)).filter
    fun c ↦ ∑ i, ∑ j, c i j ≤ B

theorem mem_cMatFinset {n B : ℕ} (c : Fin n → Fin n → ℕ) :
    c ∈ cMatFinset n B ↔ ∑ i, ∑ j, c i j ≤ B := by
  simp only [cMatFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i j
  have h1 : c i j ≤ ∑ j', c i j' :=
    Finset.single_le_sum (f := fun j' ↦ c i j') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j', c i j' ≤ ∑ i', ∑ j', c i' j' :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j', c i' j') (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- Single summand of the Aomoto–Gelfand `(n+1, 2n+2)` hypergeometric sum. -/
def aomotoTerm {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (x m : Fin n → ℕ)
    (denom : ℕ → ℝ) (c : Fin n → Fin n → ℕ) : ℝ :=
  (∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))) *
    (∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
    denom (∑ i, ∑ j, c i j) *
    ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))

theorem aomotoTerm_def {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (x m : Fin n → ℕ)
    (denom : ℕ → ℝ) (c : Fin n → Fin n → ℕ) :
    aomotoTerm u x m denom c =
      (∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))) *
        (∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
        denom (∑ i, ∑ j, c i j) *
        ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ))) := (rfl)

/-- Terminating Aomoto–Gelfand hypergeometric polynomial `P_m(x; u)` (`(2.8)`, `(4.11)`). -/
def aomotoPolyFinite {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) : ℝ :=
  ∑ c ∈ cMatFinset n N, aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval (-(N : ℝ))) c

theorem aomotoPolyFinite_def {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) :
    aomotoPolyFinite N u x m =
      ∑ c ∈ cMatFinset n N, aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval (-(N : ℝ))) c :=
  (rfl)

/-- Terminating Aomoto–Gelfand hypergeometric polynomial `P_m(x; β, u)` (`(3.7)`). -/
def aomotoPolyGeneral {n : ℕ} (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) : ℝ :=
  ∑ c ∈ cMatFinset n (∑ i, x i), aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval β) c

theorem aomotoPolyGeneral_def {n : ℕ} (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) :
    aomotoPolyGeneral β u x m =
      ∑ c ∈ cMatFinset n (∑ i, x i), aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval β) c :=
  (rfl)

private lemma ascPochhammer_eval_neg_natCast_eq (a k : ℕ) :
    (ascPochhammer ℝ k).eval (-(a : ℝ)) = (-1 : ℝ) ^ k * (a.descFactorial k : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]

theorem aomotoTerm_eq_zero_of_not_le_row {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) (denom : ℕ → ℝ) (c : Fin n → Fin n → ℕ)
    (h : ¬ ∀ i, ∑ j, c i j ≤ x i) : aomotoTerm u x m denom c = 0 := by
  push Not at h
  rcases h with ⟨i, hi⟩
  have h0 : (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ)) = 0 :=
    ascPochhammer_eval_neg_natCast_of_lt hi
  have hp : (∏ i', (ascPochhammer ℝ (∑ j, c i' j)).eval (-(x i' : ℝ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  simp [aomotoTerm_def, hp]

theorem aomotoTerm_eq_zero_of_not_le_col {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) (denom : ℕ → ℝ) (c : Fin n → Fin n → ℕ)
    (h : ¬ ∀ j, ∑ i, c i j ≤ m j) : aomotoTerm u x m denom c = 0 := by
  push Not at h
  rcases h with ⟨j, hj⟩
  have h0 : (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ)) = 0 :=
    ascPochhammer_eval_neg_natCast_of_lt hj
  have hp : (∏ j', (ascPochhammer ℝ (∑ i, c i j')).eval (-(m j' : ℝ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) h0
  simp [aomotoTerm_def, hp]

theorem aomotoPolyGeneral_eq_sum_of_le {n : ℕ} (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) {B : ℕ} (hB : min (∑ i, x i) (∑ j, m j) ≤ B) :
    aomotoPolyGeneral β u x m =
      ∑ c ∈ cMatFinset n B, aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval β) c := by
  let S := B + ∑ i, x i
  have hsub1 : cMatFinset n (∑ i, x i) ⊆ cMatFinset n S := fun c hc ↦
    (mem_cMatFinset c).2 (((mem_cMatFinset c).1 hc).trans (Nat.le_add_left _ _))
  have hsub2 : cMatFinset n B ⊆ cMatFinset n S := fun c hc ↦
    (mem_cMatFinset c).2 (((mem_cMatFinset c).1 hc).trans (Nat.le_add_right _ _))
  have hzero1 : ∀ c ∈ cMatFinset n S, c ∉ cMatFinset n (∑ i, x i) →
      aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval β) c = 0 := by
    intro c _ hc
    rw [mem_cMatFinset] at hc
    by_contra hne
    have hrow : ∀ i, ∑ j, c i j ≤ x i := by
      by_contra hn
      exact hne (aomotoTerm_eq_zero_of_not_le_row u x m _ c hn)
    exact hc (Finset.sum_le_sum fun i _ ↦ hrow i)
  have hzero2 : ∀ c ∈ cMatFinset n S, c ∉ cMatFinset n B →
      aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval β) c = 0 := by
    intro c _ hc
    rw [mem_cMatFinset] at hc
    by_contra hne
    have hrow : ∀ i, ∑ j, c i j ≤ x i := by
      by_contra hn
      exact hne (aomotoTerm_eq_zero_of_not_le_row u x m _ c hn)
    have hcol : ∀ j, ∑ i, c i j ≤ m j := by
      by_contra hn
      exact hne (aomotoTerm_eq_zero_of_not_le_col u x m _ c hn)
    have hxle : ∑ i, ∑ j, c i j ≤ ∑ i, x i := Finset.sum_le_sum fun i _ ↦ hrow i
    have hmle : ∑ i, ∑ j, c i j ≤ ∑ j, m j := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ ↦ hcol j
    exact hc (le_trans (le_min hxle hmle) hB)
  rw [aomotoPolyGeneral_def, Finset.sum_subset hsub1 hzero1, ← Finset.sum_subset hsub2 hzero2]

theorem aomotoPolyFinite_eq_aomotoPolyGeneral {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    {x m : Fin n → ℕ} (h : min (∑ i, x i) (∑ j, m j) ≤ N) :
    aomotoPolyFinite N u x m = aomotoPolyGeneral (-(N : ℝ)) u x m := by
  rw [aomotoPolyGeneral_eq_sum_of_le (-(N : ℝ)) u x m h, aomotoPolyFinite_def]

private lemma aomotoTerm_transpose {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (x m : Fin n → ℕ) (denom : ℕ → ℝ) (c : Fin n → Fin n → ℕ) :
    aomotoTerm uᵀ m x denom c = aomotoTerm u x m denom (fun i j ↦ c j i) := by
  dsimp only [aomotoTerm, Matrix.transpose_apply]
  have hsum : (∑ i, ∑ j, c i j) = ∑ i, ∑ j, c j i := Finset.sum_comm
  have hpow : (∏ i, ∏ j, u j i ^ c i j) = ∏ i, ∏ j, u i j ^ c j i := Finset.prod_comm
  have hfac : (∏ i, ∏ j, ((c i j).factorial : ℝ)) = ∏ i, ∏ j, ((c j i).factorial : ℝ) :=
    Finset.prod_comm
  rw [mul_comm (∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(m i : ℝ))), hsum, hpow, hfac]

private lemma sum_transpose_cMatFinset {n B : ℕ}
    (f : (Fin n → Fin n → ℕ) → ℝ) :
    (∑ c ∈ cMatFinset n B, f c) = ∑ c ∈ cMatFinset n B, f (fun i j ↦ c j i) := by
  refine (Finset.sum_bij (fun c _ ↦ fun i j ↦ c j i) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro c hc
    rw [mem_cMatFinset] at hc ⊢
    rw [Finset.sum_comm]
    exact hc
  · intro c₁ _ c₂ _ h
    ext i j
    exact congrFun (congrFun h j) i
  · intro c hc
    refine ⟨fun i j ↦ c j i, ?_, rfl⟩
    rw [mem_cMatFinset] at hc ⊢
    rw [Finset.sum_comm]
    exact hc

theorem aomotoPolyFinite_swap {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) (x m : Fin n → ℕ) :
    aomotoPolyFinite N uᵀ m x = aomotoPolyFinite N u x m := by
  rw [aomotoPolyFinite_def, aomotoPolyFinite_def, sum_transpose_cMatFinset]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simpa using aomotoTerm_transpose u x m
    (fun k ↦ (ascPochhammer ℝ k).eval (-(N : ℝ))) (fun i j ↦ c j i)

theorem aomotoPolyGeneral_swap {n : ℕ} (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ) (x m : Fin n → ℕ) :
    aomotoPolyGeneral β uᵀ m x = aomotoPolyGeneral β u x m := by
  let B := min (∑ i, x i) (∑ j, m j)
  rw [aomotoPolyGeneral_eq_sum_of_le (B := B) β uᵀ m x (Nat.le_of_eq (min_comm _ _)),
    aomotoPolyGeneral_eq_sum_of_le (B := B) β u x m (le_refl B), sum_transpose_cMatFinset]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simpa using aomotoTerm_transpose u x m
    (fun k ↦ (ascPochhammer ℝ k).eval β) (fun i j ↦ c j i)

theorem aomotoPolyFinite_zero_right {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) : aomotoPolyFinite N u x 0 = 1 := by
  rw [aomotoPolyFinite_def]
  have h0 : (0 : Fin n → Fin n → ℕ) ∈ cMatFinset n N := by rw [mem_cMatFinset]; simp
  rw [Finset.sum_eq_single 0]
  · simp [aomotoTerm_def]
  · intro c _ hne
    refine aomotoTerm_eq_zero_of_not_le_col u x 0 _ c fun hle ↦ hne ?_
    ext i j
    have hij : c i j ≤ ∑ i', c i' j :=
      Finset.single_le_sum (f := fun i' ↦ c i' j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hj := hle j
    simp only [Pi.zero_apply] at hj ⊢
    omega
  · intro h; exact absurd h0 h

theorem aomotoPolyFinite_zero_left {n : ℕ} (N : ℕ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℕ) : aomotoPolyFinite N u 0 m = 1 := by
  rw [← aomotoPolyFinite_swap, aomotoPolyFinite_zero_right]

end

end

end Papers.arxiv_2502_05455
