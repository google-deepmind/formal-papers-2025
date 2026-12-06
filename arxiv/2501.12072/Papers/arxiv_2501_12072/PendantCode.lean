module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Gupta, Mainak Bhattacharyya, Ritik
   Jain, Ankur Raina, "Bare-ancilla fault-tolerant syndrome extraction: General extensions of
   distance-three codes and structural criteria for graph codes", arXiv:2501.12072 (v4),
   https://arxiv.org/abs/2501.12072v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.StabilizerCheck
public import PaperLib.InformationTheory.ConstacyclicQMDS.QuantumSingletonBound

/-!
# Pendant Extension of Distance-Three Stabilizer Codes (Section 4.1)

Formalizes Section 4.1 of `arXiv:2501.12072v4` under standard Lean axioms: the Quantum Singleton
Bound bridge, pendant check matrices (`pendantHX`, `pendantHZ`), `pendantCZUnitary`, and
minimum distance preservation (`thm:pendant-parameters`).
-/

public section

namespace Papers.arxiv_2501_12072

open scoped Matrix InnerProductSpace
open QuantumCode QuantumInformation

private theorem zmod2_add_self' (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide
private theorem zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private theorem neg_one_pow_val_add (x y : ZMod 2) :
    (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val = (-1 : ℂ) ^ (x + y).val := by
  have h1 : ZMod.val (1 : ZMod 2) = 1 := by decide
  rcases zmod2_cases' x with rfl | rfl <;> rcases zmod2_cases' y with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, h1]
private theorem neg_one_pow_val_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_one_pow_val_add]
private theorem zmod2_add_eq_iff {κ : Type*} (x y z : κ → ZMod 2) : x = y + z ↔ z = x + y :=
  ⟨fun h ↦ by subst h; ext i; simp [add_right_comm, zmod2_add_self'],
   fun h ↦ by subst h; ext i; simp [add_left_comm, zmod2_add_self']⟩
private theorem zmod2_add_eq_zero_iff {κ : Type*} (u y : κ → ZMod 2) : u + y = 0 ↔ u = y :=
  ⟨fun h ↦ funext fun i ↦ by
      simpa [add_assoc, zmod2_add_self'] using congrArg (· + y i) (congrFun h i),
   fun h ↦ by subst h; ext i; exact zmod2_add_self' _⟩
private theorem dotProduct_single_right {κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]
    (v : κ → R) (j : κ) : v ⬝ᵥ Pi.single j 1 = v j := by
  simp [dotProduct, Pi.single_apply]

/-! ## Section 1: Quantum Singleton Bound Bridge for Binary Stabilizer Codes -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- L2-embedded stabilizer codespace inside `QuditSpace (ZMod 2) ι`. -/
@[nolint defsWithUnderscore]
noncomputable def stabilizerQuditCodespace
    (S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)) : Submodule ℂ (QuditSpace (ZMod 2) ι) :=
  (stabilizerCodespace S).map (WithLp.linearEquiv 2 ℂ ((ι → ZMod 2) → ℂ)).symm.toLinearMap
theorem stabilizerQuditCodespace_def (S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)) :
    stabilizerQuditCodespace S = (stabilizerCodespace S).map
      (WithLp.linearEquiv 2 ℂ ((ι → ZMod 2) → ℂ)).symm.toLinearMap := by rfl
@[simp] theorem mem_stabilizerQuditCodespace_iff
    {S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} {ψ : QuditSpace (ZMod 2) ι} :
    ψ ∈ stabilizerQuditCodespace S ↔ ψ.ofLp ∈ stabilizerCodespace S := by
  rw [stabilizerQuditCodespace_def, Submodule.mem_map]
  exact ⟨fun ⟨φ, hφ, heq⟩ ↦ heq ▸ hφ, fun hψ ↦ ⟨ψ.ofLp, hψ, rfl⟩⟩
theorem finrank_stabilizerQuditCodespace (S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)) :
    Module.finrank ℂ (stabilizerQuditCodespace S) = Module.finrank ℂ (stabilizerCodespace S) :=
  LinearEquiv.finrank_map_eq _ (stabilizerCodespace S)

private theorem zmod2_char_sum (w : ι → ZMod 2) : ∑ b : ι → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ w).val =
    if w = 0 then ((2 ^ Fintype.card ι : ℕ) : ℂ) else 0 := by
  by_cases hw : w = 0
  · subst hw; simp [Finset.sum_const, ZMod.card]
  · simp only [hw, ite_false]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    let σ : Equiv.Perm (ι → ZMod 2) := Equiv.addRight (Pi.single i (1 : ZMod 2))
    have hs : ∑ b, (-1 : ℂ) ^ (b ⬝ᵥ w).val = ∑ b, -((-1 : ℂ) ^ (b ⬝ᵥ w).val) :=
      Fintype.sum_equiv σ _ _ fun b ↦ by
        rw [show σ b ⬝ᵥ w = b ⬝ᵥ w + 1 by simp [σ, add_dotProduct,
          (zmod2_cases' (w i)).resolve_left hi], ← neg_one_pow_val_add,
          show (1 : ZMod 2).val = 1 by decide]; ring
    rw [Finset.sum_neg_distrib] at hs; exact mul_left_cancel₀ two_ne_zero (by linear_combination hs)

private theorem trace_conjTranspose_pauliOp_mul_mat (a b : ι → ZMod 2)
    (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    ((Matrix.pauliOp a b)ᴴ * M).trace = ∑ u, (-1 : ℂ) ^ (b ⬝ᵥ u).val * M (u + a) u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.pauliOp_apply]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_eq_single (u + a)
    (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

/-- Unitary Pauli basis expansion of any complex matrix on `ι → ZMod 2`. -/
theorem pauliOp_basis_expansion (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    M = ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ • ∑ ab : (ι → ZMod 2) × (ι → ZMod 2),
      ((Matrix.pauliOp ab.1 ab.2)ᴴ * M).trace • Matrix.pauliOp ab.1 ab.2 := by
  ext x y; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.sum_prod_type,
    trace_conjTranspose_pauliOp_mul_mat, Matrix.pauliOp_apply, zmod2_add_eq_iff]
  rw [Finset.sum_eq_single (x + y) (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp only [ite_true]
  rw [show (∑ b : ι → ZMod 2, (∑ u : ι → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ u).val *
      M (u + (x + y)) u) * (-1 : ℂ) ^ (b ⬝ᵥ y).val) = ∑ u : ι → ZMod 2, M (u + (x + y)) u *
      ∑ b : ι → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ (u + y)).val by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [dotProduct_add, ← neg_one_pow_val_add]; ring]
  simp_rw [zmod2_char_sum, zmod2_add_eq_zero_iff]; rw [Finset.sum_eq_single y
    (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [ite_true, ((zmod2_add_eq_iff x y (x + y)).mpr rfl).symm]
  rw [mul_comm (M x y), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))), one_mul]

/-- Pauli basis coefficients of an operator supported on `T` vanish outside `T`. -/
theorem trace_conjTranspose_pauliOp_opMat_eq_zero_of_not_subset {T : Finset ι}
    {E : QuditSpace (ZMod 2) ι →ₗ[ℂ] QuditSpace (ZMod 2) ι}
    (hE : IsSupportedOn T E) {a b : ι → ZMod 2} (hnot : ¬ (∀ i ∉ T, a i = 0 ∧ b i = 0)) :
    ((Matrix.pauliOp a b)ᴴ * Matrix.of (opMat E)).trace = 0 := by
  obtain ⟨K, hK⟩ := hE; rw [trace_conjTranspose_pauliOp_mul_mat]
  change ∑ u : ι → ZMod 2, (-1 : ℂ) ^ (b ⬝ᵥ u).val * opMat E (u + a) u = 0
  by_cases ha : ∃ j ∉ T, a j ≠ 0
  · obtain ⟨j, hjT, haj⟩ := ha; refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [hK (u + a) u, ite_eq_right_iff.mpr fun hc ↦ (haj <| by
      simpa [← add_assoc, zmod2_add_self'] using congrArg (u j + ·) (hc j hjT)).elim, mul_zero]
  · push Not at ha; obtain ⟨j, hjT, hbj⟩ : ∃ j ∉ T, b j ≠ 0 := by
      by_contra hnb; push Not at hnb; exact hnot fun i hi ↦ ⟨ha i hi, hnb i hi⟩
    let σ : Equiv.Perm (ι → ZMod 2) := Equiv.addRight (Pi.single j (1 : ZMod 2))
    have heqT : ∀ v, (fun i : T ↦ σ v i.1) = fun i : T ↦ v i.1 := fun v ↦
      funext fun ⟨i, hi⟩ ↦ by simp [σ, Pi.single_eq_of_ne (fun (he : i = j) ↦ hjT (he ▸ hi))]
    have hs : (∑ u, (-1 : ℂ) ^ (b ⬝ᵥ u).val * opMat E (u + a) u) =
        ∑ u, -((-1 : ℂ) ^ (b ⬝ᵥ u).val * opMat E (u + a) u) := Fintype.sum_equiv σ _ _ fun u ↦ by
      rw [show b ⬝ᵥ σ u = b ⬝ᵥ u + 1 by rw [dotProduct_comm, show σ u ⬝ᵥ b = u ⬝ᵥ b + 1 by
          simp [σ, add_dotProduct, (zmod2_cases' (b j)).resolve_left hbj], dotProduct_comm],
        ← neg_one_pow_val_add, show opMat E (σ u + a) (σ u) = opMat E (u + a) u by
          rw [hK (σ u + a) (σ u), hK (u + a) u,
            ite_eq_left_iff.mpr fun hc ↦ (hc fun i hi ↦ by simp [ha i hi]).elim,
            ite_eq_left_iff.mpr fun hc ↦ (hc fun i hi ↦ by simp [ha i hi]).elim,
            show σ u + a = σ (u + a) by ext i; simp [σ, add_right_comm], heqT _, heqT _],
        show (1 : ZMod 2).val = 1 by decide]; ring
    rw [Finset.sum_neg_distrib] at hs; exact mul_left_cancel₀ two_ne_zero (by linear_combination hs)

/-- Knill-Laflamme error detection for the L2-embedded stabilizer codespace. -/
theorem detectsQuantumErrors_stabilizerQuditCodespace
    {S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ stabilizerMinDist S) :
    DetectsQuantumErrors (stabilizerQuditCodespace S) (d - 1) := by
  intro T hT E hE; let M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := Matrix.of (opMat E)
  let coeff (ab : (ι → ZMod 2) × (ι → ZMod 2)) : ℂ :=
    ((2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ * ((Matrix.pauliOp ab.1 ab.2)ᴴ * M).trace
  have hterm : ∀ ab : (ι → ZMod 2) × (ι → ZMod 2), ∃ c : ℂ,
      ∀ ψ ∈ stabilizerQuditCodespace S, ∀ φ ∈ stabilizerQuditCodespace S,
        coeff ab * (star ψ.ofLp ⬝ᵥ (Matrix.pauliOp ab.1 ab.2 *ᵥ φ.ofLp)) = c * ⟪ψ, φ⟫_ℂ := by
    intro ⟨a, b⟩; by_cases hsub : ∀ i ∉ T, a i = 0 ∧ b i = 0
    · have hwt : pauliSymplecticWeight a b < d := by
        rw [pauliSymplecticWeight_def]; refine (Finset.card_le_card fun i hi ↦ ?_).trans_lt
          (hT.trans_lt (Nat.sub_lt hd1 Nat.one_pos))
        by_contra hiT; rcases (Finset.mem_filter.mp hi).2 with h1 | h1
        exacts [h1 (hsub i hiT).1, h1 (hsub i hiT).2]
      let U : Matrix.pauliGroup ι :=
        ⟨Matrix.pauliOpUnitary a b, Matrix.pauliOpUnitary_mem_pauliGroup a b⟩
      by_cases hnorm : U ∈ Subgroup.normalizer
          (S.subgroupOf (Matrix.pauliGroup ι) : Set (Matrix.pauliGroup ι))
      · obtain ⟨r, V, hV, hUV⟩ := (mem_center_sup_subgroupOf_iff S U).mp (by_contra fun hnot ↦ by
          have hle := stabilizerMinDist_le hnorm hnot; rw [pauliWeight_pauliOp] at hle; omega)
        refine ⟨coeff (a, b) * Complex.I ^ r.val, fun ψ _ φ hφ ↦ ?_⟩
        rw [mem_stabilizerQuditCodespace_iff, mem_stabilizerCodespace_iff] at hφ
        rw [show Matrix.pauliOp a b *ᵥ φ.ofLp = (Complex.I ^ r.val) • φ.ofLp from by
            change U.1.1 *ᵥ φ.ofLp = _; rw [hUV, Matrix.smul_mulVec, hφ V hV],
          dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        ring
      · refine ⟨0, fun ψ hψ φ hφ ↦ ?_⟩; rw [mem_stabilizerQuditCodespace_iff] at hψ hφ
        have h0 := error_detection_stabilizerCodespace hS hnorm hψ hφ
        change coeff (a, b) * (star ψ.ofLp ⬝ᵥ (Matrix.pauliOp a b *ᵥ φ.ofLp)) = 0 * ⟪ψ, φ⟫_ℂ
        rw [show U.1.1 = Matrix.pauliOp a b from rfl] at h0; rw [h0, mul_zero, zero_mul]
    · exact ⟨0, fun _ _ _ _ ↦ by
        simp [coeff, M, trace_conjTranspose_pauliOp_opMat_eq_zero_of_not_subset hE hsub]⟩
  choose c hc using hterm; refine ⟨∑ ab, c ab, fun ψ hψ φ hφ ↦ ?_⟩
  rw [inner_op_eq_sum_opMat, show (∑ x, ∑ y, star (ψ.ofLp x) * φ.ofLp y * opMat E x y) =
      star ψ.ofLp ⬝ᵥ (M *ᵥ φ.ofLp) by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, M]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      change _ = star (ψ.ofLp x) * (opMat E x y * φ.ofLp y); ring]
  conv_lhs => rw [pauliOp_basis_expansion M, Finset.smul_sum, Matrix.sum_mulVec, dotProduct_sum]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [smul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact hc ab ψ hψ φ hφ

/-- A binary stabilizer subgroup of dimension `2 ^ k` and distance `≥ d ≥ 1` gives an
`[[n, k, d]]_2` quantum code on `QuditSpace (ZMod 2) ι`. -/
theorem isQuantumCodeQary_stabilizerQuditCodespace
    {S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {k d : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ k)
    (hd1 : 1 ≤ d) (hd : d ≤ stabilizerMinDist S) :
    IsQuantumCodeQary (Q := ZMod 2) (stabilizerQuditCodespace S) k d :=
  ⟨Nat.one_le_pow _ _ (by decide), hd1, by rw [finrank_stabilizerQuditCodespace, hdim, ZMod.card],
    detectsQuantumErrors_stabilizerQuditCodespace hS hd1 hd⟩

/-- Quantum Singleton Bound for any binary stabilizer subgroup. -/
theorem isStabilizerSubgroup_quantumSingletonBound
    {S : Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {k d : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ k)
    (hd : stabilizerMinDist S = d) (hk : 1 ≤ k) (hd1 : 1 ≤ d) :
    2 * (d - 1) ≤ Fintype.card ι ∧ k + 2 * (d - 1) ≤ Fintype.card ι := by
  have hq : 2 ≤ Fintype.card (ZMod 2) := by rw [ZMod.card]
  have hcode := isQuantumCodeQary_stabilizerQuditCodespace hS hdim hd1 hd.ge
  have h2d : 2 * (d - 1) ≤ Fintype.card ι := by
    by_contra hlt; push Not at hlt
    have h1 := quantum_singleton_bound_eq_one_of_lt hq hcode hlt; rw [ZMod.card] at h1
    have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have hpow := quantum_singleton_bound_le hq hcode h2d; rw [ZMod.card] at hpow
  exact ⟨h2d, by have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow; omega⟩
end

/-- Any symplectic check pair with `finrank = 2 ^ k` and positive minimum distance
`0 < stabilizerMinDist` necessarily encodes at least one logical qubit (`1 ≤ k`). -/
theorem one_le_k_of_stabilizerMinDist_pos {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) {k : ℕ}
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : 0 < stabilizerMinDist (checkStabilizerSubgroup HX HZ)) :
    1 ≤ k := by
  by_contra hk0
  have hk : k = 0 := by omega
  subst hk; simp only [pow_zero] at hdim
  cases nonempty_fintype r
  have hprod := natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_checkStabilizerSubgroup hsymp hli)
  rw [natCard_checkStabilizerSubgroup hsymp hli, hdim, mul_one] at hprod
  have hcard : Fintype.card r = Fintype.card ι :=
    Nat.pow_right_injective (by decide : 1 < 2) hprod
  have hne : {d : ℕ | ∃ U : Matrix.pauliGroup ι, U ∈ Subgroup.normalizer
      ((checkStabilizerSubgroup HX HZ).subgroupOf (Matrix.pauliGroup ι) :
        Set (Matrix.pauliGroup ι)) ∧ U ∉ Subgroup.center (Matrix.pauliGroup ι) ⊔
      (checkStabilizerSubgroup HX HZ).subgroupOf (Matrix.pauliGroup ι) ∧
      pauliWeight U = d}.Nonempty := by
    by_contra he
    rw [stabilizerMinDist_def, Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at hd
    omega
  obtain ⟨_, U, hnorm, hnot, _⟩ := hne
  let a := (Matrix.pauliSymplecticRepr U).1
  let b := (Matrix.pauliSymplecticRepr U).2
  have hsyn : checkPairSyndrome HX HZ a b = 0 :=
    (mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mp hnorm
  have hnotrow : (a, b) ∉ checkRowSpace HX HZ :=
    (mem_center_sup_checkStabilizerSubgroup_iff U).not.mp hnot
  let A : Matrix r (ι ⊕ ι) (ZMod 2) := Matrix.fromCols HZ HX
  have hkerT : LinearMap.ker Aᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hZ : c ᵥ* HZ = 0 := funext fun q ↦ by
      have hq := congrFun hc (Sum.inl q)
      simpa [A, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hq
    have hX : c ᵥ* HX = 0 := funext fun q ↦ by
      have hq := congrFun hc (Sum.inr q)
      simpa [A, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hq
    exact funext (Fintype.linearIndependent_iff.mp hli c (by
      ext q
      · simpa [Prod.fst_sum, Matrix.vecMul, dotProduct] using congrFun hX q
      · simpa [Prod.snd_sum, Matrix.vecMul, dotProduct] using congrFun hZ q))
  have hrankT : Aᵀ.rank = Fintype.card r := by
    have h := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [hkerT, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at h
    exact h
  have hrank : Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = Fintype.card r := by
    change A.rank = Fintype.card r
    rw [← Matrix.rank_transpose, hrankT]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = Fintype.card ι := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hcard] at h
    omega
  let e : ((ι → ZMod 2) × (ι → ZMod 2)) ≃ₗ[ZMod 2] ((ι ⊕ ι) → ZMod 2) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr)
      left_inv := fun ⟨x, z⟩ ↦ Prod.ext rfl rfl
      right_inv := fun v ↦ funext fun x ↦ by cases x <;> rfl
      map_add' := fun p q ↦ funext fun x ↦ by cases x <;> rfl
      map_smul' := fun s p ↦ funext fun x ↦ by cases x <;> rfl }
  have he_ker : ∀ p : (ι → ZMod 2) × (ι → ZMod 2),
      e p ∈ LinearMap.ker A.mulVecLin ↔ checkPairSyndrome HX HZ p.1 p.2 = 0 := fun p ↦ by
    rw [LinearMap.mem_ker]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i
    · have hi := congrFun h i
      simpa [A, e, checkPairSyndrome_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        add_comm] using hi
    · have hi := congrFun h i
      simpa [A, e, checkPairSyndrome_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        add_comm] using hi
  let W : Submodule (ZMod 2) ((ι ⊕ ι) → ZMod 2) :=
    (checkRowSpace HX HZ).map e.toLinearMap
  have hW_lt : W < LinearMap.ker A.mulVecLin := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (he_ker p).mpr (checkPairSyndrome_eq_zero_of_mem_checkRowSpace hsymp hp)
    · intro heq
      have hmem : e (a, b) ∈ W := by rw [heq]; exact (he_ker (a, b)).mpr hsyn
      rcases hmem with ⟨p, hp, hpab⟩
      exact hnotrow (e.injective hpab ▸ hp)
  have hlt := Submodule.finrank_lt_finrank_of_lt hW_lt
  have hW_dim : Module.finrank (ZMod 2) W = Fintype.card r := by
    let T : (r → ZMod 2) →ₗ[ZMod 2] ((ι ⊕ ι) → ZMod 2) :=
      { toFun := fun c ↦ e (c ᵥ* HX, c ᵥ* HZ)
        map_add' := fun c₁ c₂ ↦ by
          rw [← map_add]; congr 1; ext q <;> simp [Matrix.add_vecMul]
        map_smul' := fun s c ↦ by
          rw [RingHom.id_apply, ← map_smul]; congr 1; ext q <;> simp [Matrix.smul_vecMul] }
    have hTrange : LinearMap.range T = W := by
      ext v; constructor
      · rintro ⟨c, rfl⟩
        exact ⟨(c ᵥ* HX, c ᵥ* HZ), (mem_checkRowSpace_iff.mpr ⟨c, rfl⟩), rfl⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨c, hc⟩ := mem_checkRowSpace_iff.mp hp
        exact ⟨c, by simp [T, ← hc]⟩
    have hTinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      have hc' : (c ᵥ* HX, c ᵥ* HZ) = 0 := e.injective (by simpa [T] using hc)
      exact funext (Fintype.linearIndependent_iff.mp hli c (by
        ext q
        · simpa [Prod.fst_sum, Matrix.vecMul, dotProduct] using congrFun (congrArg Prod.fst hc') q
        · simpa [Prod.snd_sum, Matrix.vecMul, dotProduct] using congrFun (congrArg Prod.snd hc') q))
    rw [← hTrange, LinearMap.finrank_range_of_inj hTinj, Module.finrank_fintype_fun_eq_card]
  omega

/-- Quantum Singleton Bound for check-matrix binary stabilizer codes. -/
theorem stabilizer_quantumSingletonBound {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) {k d : ℕ}
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = d) (hd1 : 1 ≤ d) :
    2 * (d - 1) ≤ Fintype.card ι ∧ k + 2 * (d - 1) ≤ Fintype.card ι :=
  isStabilizerSubgroup_quantumSingletonBound
    (isStabilizerSubgroup_checkStabilizerSubgroup hsymp hli) hdim hd
    (one_le_k_of_stabilizerMinDist_pos hsymp hli hdim (hd.symm ▸ hd1)) hd1

/-- Existence of a weight-3 logical Pauli operator and an idle physical hub qubit `h`
for any `[[n, k, 3]]` stabilizer code. -/
theorem exists_weight_three_logical_and_hub {r ι : Type*} [Finite r] [Fintype ι]
    [DecidableEq ι] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) {k : ℕ}
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3) :
    5 ≤ Fintype.card ι ∧ ∃ L₀ : Matrix.pauliGroup ι,
      L₀ ∈ Subgroup.normalizer ((checkStabilizerSubgroup HX HZ).subgroupOf (Matrix.pauliGroup ι) :
          Set (Matrix.pauliGroup ι)) ∧
      L₀ ∉ Subgroup.center (Matrix.pauliGroup ι) ⊔
        (checkStabilizerSubgroup HX HZ).subgroupOf (Matrix.pauliGroup ι) ∧
      pauliWeight L₀ = 3 ∧ ∃ h : ι,
        (Matrix.pauliSymplecticRepr L₀).1 h = 0 ∧ (Matrix.pauliSymplecticRepr L₀).2 h = 0 := by
  have hk := one_le_k_of_stabilizerMinDist_pos hsymp hli hdim (by rw [hd]; decide)
  have ⟨_, hb⟩ := stabilizer_quantumSingletonBound hsymp hli hdim hd (by decide)
  have hne : {d : ℕ | ∃ U : Matrix.pauliGroup ι, U ∈ Subgroup.normalizer
      ((checkStabilizerSubgroup HX HZ).subgroupOf (Matrix.pauliGroup ι) :
        Set (Matrix.pauliGroup ι)) ∧ U ∉ Subgroup.center (Matrix.pauliGroup ι) ⊔
      (checkStabilizerSubgroup HX HZ).subgroupOf (Matrix.pauliGroup ι) ∧
      pauliWeight U = d}.Nonempty := by
    by_contra he; rw [stabilizerMinDist_def, Set.not_nonempty_iff_eq_empty.mp he,
      Nat.sInf_empty] at hd; cases hd
  obtain ⟨L₀, hnorm, hnot, hwt⟩ := Nat.sInf_mem hne
  rw [← stabilizerMinDist_def, hd] at hwt; refine ⟨by omega, L₀, hnorm, hnot, hwt, ?_⟩
  let supp := Finset.univ.filter fun i : ι ↦
    (Matrix.pauliSymplecticRepr L₀).1 i ≠ 0 ∨ (Matrix.pauliSymplecticRepr L₀).2 i ≠ 0
  have hc : supp.card = 3 := by rwa [pauliWeight_def, pauliSymplecticWeight_def] at hwt
  obtain ⟨h, hh⟩ : ∃ h : ι, h ∉ supp := by
    by_contra hno; push Not at hno
    have := (Finset.eq_univ_iff_forall.mpr hno) ▸ hc; rw [Finset.card_univ] at this; omega
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hh
  exact ⟨h, hh.1, hh.2⟩

/-! ## Section 2: Pendant Check Matrices and Symplectic Properties -/
section
variable {r ι : Type*}

/-- Parity vector `γ_a = ω(g_a, Z_h) = (H_X)_{a, h}` measuring anticommutation with `Z_h`. -/
@[nolint defsWithUnderscore]
def gammaVec [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2)) (h : ι) : r → ZMod 2 :=
  fun a ↦ symplecticPairing (HX.row a) (HZ.row a) 0 (Pi.single h (1 : ZMod 2) : ι → ZMod 2)
theorem gammaVec_def [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2)) (h : ι) :
    gammaVec HX HZ h = fun a ↦ symplecticPairing (HX.row a) (HZ.row a) 0 (Pi.single h 1) := by rfl
@[simp] theorem gammaVec_apply [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (h : ι) (a : r) : gammaVec HX HZ h a = HX a h := by simp [gammaVec_def, symplecticPairing_def]

/-- X-check matrix `[H_X | 0 ; 0 | I_J]` of the pendant extension on `ι ⊕ J`. -/
@[nolint defsWithUnderscore]
def pendantHX (HX : Matrix r ι (ZMod 2)) (J : Type*) [DecidableEq J] :
    Matrix (r ⊕ J) (ι ⊕ J) (ZMod 2) := Matrix.fromBlocks HX 0 0 1
theorem pendantHX_def (HX : Matrix r ι (ZMod 2)) (J : Type*) [DecidableEq J] :
    pendantHX HX J = Matrix.fromBlocks HX 0 0 1 := by rfl
@[simp] theorem pendantHX_row_inl (HX : Matrix r ι (ZMod 2)) (J : Type*) [DecidableEq J] (a : r) :
    (pendantHX HX J).row (Sum.inl a) = Sum.elim (HX.row a) (0 : J → ZMod 2) := by
  ext col; cases col <;> rfl
@[simp] theorem pendantHX_row_inr (HX : Matrix r ι (ZMod 2)) (J : Type*) [DecidableEq J] (ℓ : J) :
    (pendantHX HX J).row (Sum.inr ℓ) =
      Sum.elim (0 : ι → ZMod 2) (Pi.single ℓ (1 : ZMod 2) : J → ZMod 2) := by
  ext (i | ℓ') <;> simp [pendantHX, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Z-check matrix of the pendant extension on `ι ⊕ J`. -/
@[nolint defsWithUnderscore]
def pendantHZ [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (J : Type*) :
    Matrix (r ⊕ J) (ι ⊕ J) (ZMod 2) := Matrix.fromBlocks HZ (Matrix.of fun a _ ↦ HX a h)
    (Matrix.of fun _ i ↦ (Pi.single h (1 : ZMod 2) : ι → ZMod 2) i) 0
theorem pendantHZ_def [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (J : Type*) :
    pendantHZ HX HZ h J = Matrix.fromBlocks HZ (Matrix.of fun a _ ↦ HX a h)
      (Matrix.of fun _ i ↦ (Pi.single h (1 : ZMod 2) : ι → ZMod 2) i) 0 := by rfl
@[simp] theorem pendantHZ_row_inl [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2)) (h : ι)
    (J : Type*) (a : r) :
    (pendantHZ HX HZ h J).row (Sum.inl a) = Sum.elim (HZ.row a) (fun _ ↦ HX a h) := by
  ext col; cases col <;> rfl
@[simp] theorem pendantHZ_row_inr [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2)) (h : ι)
    (J : Type*) (ℓ : J) : (pendantHZ HX HZ h J).row (Sum.inr ℓ) =
      Sum.elim (Pi.single h (1 : ZMod 2) : ι → ZMod 2) (0 : J → ZMod 2) := by
  ext col; cases col <;> rfl
end

/-- Extended logical pair `L^{(r)} = L ∏_{ℓ ∈ J} Z_ℓ^{ω(L, Z_h)}` on `ι ⊕ J`. -/
@[nolint defsWithUnderscore]
def pendantLogical {ι : Type*} (h : ι) (J : Type*) (L : (ι → ZMod 2) × (ι → ZMod 2)) :
    ((ι ⊕ J) → ZMod 2) × ((ι ⊕ J) → ZMod 2) := (Sum.elim L.1 0, Sum.elim L.2 (fun _ ↦ L.1 h))
theorem pendantLogical_def {ι : Type*} (h : ι) (J : Type*) (L : (ι → ZMod 2) × (ι → ZMod 2)) :
    pendantLogical h J L = (Sum.elim L.1 0, Sum.elim L.2 (fun _ ↦ L.1 h)) := by rfl
@[simp] theorem pendantLogical_fst {ι : Type*} (h : ι) (J : Type*)
    (L : (ι → ZMod 2) × (ι → ZMod 2)) : (pendantLogical h J L).1 = Sum.elim L.1 0 := by rfl
@[simp] theorem pendantLogical_snd {ι : Type*} (h : ι) (J : Type*)
    (L : (ι → ZMod 2) × (ι → ZMod 2)) :
    (pendantLogical h J L).2 = Sum.elim L.2 (fun _ ↦ L.1 h) := by rfl

private theorem symplecticPairing_sum_elim {ι J : Type*} [Fintype ι] [Fintype J]
    (a₁ b₁ a₂ b₂ : ι → ZMod 2) (c₁ d₁ c₂ d₂ : J → ZMod 2) :
    symplecticPairing (Sum.elim a₁ c₁) (Sum.elim b₁ d₁) (Sum.elim a₂ c₂) (Sum.elim b₂ d₂) =
      symplecticPairing a₁ b₁ a₂ b₂ + symplecticPairing c₁ d₁ c₂ d₂ := by
  simp only [symplecticPairing_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

theorem isSymplecticCheckPair_pendant {r ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (h : ι) : IsSymplecticCheckPair (pendantHX HX J) (pendantHZ HX HZ h J) := by
  rw [isSymplecticCheckPair_iff_symplecticPairing] at hsymp ⊢; rintro (a | ℓ₁) (b | ℓ₂)
  · simp only [pendantHX_row_inl, pendantHZ_row_inl, symplecticPairing_sum_elim, hsymp a b]
    simp [symplecticPairing_def]
  · simp only [pendantHX_row_inl, pendantHZ_row_inl, pendantHX_row_inr, pendantHZ_row_inr,
      symplecticPairing_sum_elim]; simp [symplecticPairing_def, zmod2_add_self']
  · rw [symplecticPairing_comm]; simp only [pendantHX_row_inl, pendantHZ_row_inl,
      pendantHX_row_inr, pendantHZ_row_inr, symplecticPairing_sum_elim]
    simp [symplecticPairing_def, zmod2_add_self']
  · simp only [pendantHX_row_inr, pendantHZ_row_inr, symplecticPairing_sum_elim]
    simp [symplecticPairing_def]

theorem linearIndependent_pendant {r ι J : Type*} [Finite r] [DecidableEq ι] [Finite J]
    [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) (h : ι) :
    LinearIndependent (ZMod 2) (fun u : r ⊕ J ↦
      ((pendantHX HX J).row u, (pendantHZ HX HZ h J).row u)) := by
  cases nonempty_fintype r; cases nonempty_fintype J
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc
  have hc_inr : ∀ ℓ : J, c (Sum.inr ℓ) = 0 := fun ℓ ↦ by
    simpa [Prod.fst_sum, Pi.single_apply] using congrArg
      (fun p : ((ι ⊕ J) → ZMod 2) × ((ι ⊕ J) → ZMod 2) ↦ p.1 (Sum.inr ℓ)) hc
  have hc_inl := hli (fun a ↦ c (Sum.inl a)) <| by
    ext q <;> [simpa [Prod.fst_sum, hc_inr] using congrArg
        (fun p : ((ι ⊕ J) → ZMod 2) × ((ι ⊕ J) → ZMod 2) ↦ p.1 (Sum.inl q)) hc;
      simpa [Prod.snd_sum, hc_inr] using congrArg
        (fun p : ((ι ⊕ J) → ZMod 2) × ((ι ⊕ J) → ZMod 2) ↦ p.2 (Sum.inl q)) hc]
  rintro (a | ℓ) <;> [exact hc_inl a; exact hc_inr ℓ]

theorem finrank_stabilizerCodespace_pendant {r ι J : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) {k : ℕ}
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (h : ι) : Module.finrank ℂ (stabilizerCodespace
      (checkStabilizerSubgroup (pendantHX HX J) (pendantHZ HX HZ h J))) = 2 ^ k := by
  cases nonempty_fintype r
  have hprod := natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_checkStabilizerSubgroup hsymp hli)
  rw [natCard_checkStabilizerSubgroup hsymp hli, hdim, ← pow_add] at hprod
  have hcard := Nat.pow_right_injective (by decide : 1 < 2) hprod
  have hfr := finrank_stabilizerCodespace_checkStabilizerSubgroup
    (isSymplecticCheckPair_pendant (J := J) hsymp h) (linearIndependent_pendant (J := J) hli h)
    (by simp only [Fintype.card_sum]; omega)
  rwa [Fintype.card_sum, Fintype.card_sum, ← hcard,
    show Fintype.card r + k + Fintype.card J - (Fintype.card r + Fintype.card J) = k by omega]
    at hfr

theorem checkPairSyndrome_pendantLogical_eq_zero {r ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} (h : ι)
    {L : (ι → ZMod 2) × (ι → ZMod 2)} (hsyn : checkPairSyndrome HX HZ L.1 L.2 = 0) :
    checkPairSyndrome (pendantHX HX J) (pendantHZ HX HZ h J)
      (pendantLogical h J L).1 (pendantLogical h J L).2 = 0 := by
  ext (a | ℓ) <;> rw [checkPairSyndrome_apply_eq_symplecticPairing, Pi.zero_apply]
  · rw [pendantHX_row_inl, pendantHZ_row_inl, pendantLogical_fst, pendantLogical_snd,
      symplecticPairing_sum_elim, ← checkPairSyndrome_apply_eq_symplecticPairing, hsyn]
    simp [symplecticPairing_def]
  · rw [pendantHX_row_inr, pendantHZ_row_inr, pendantLogical_fst, pendantLogical_snd,
      symplecticPairing_sum_elim]; simp [symplecticPairing_def, zmod2_add_self']

theorem symplecticPairing_pendantLogical {ι J : Type*} [Fintype ι] [Fintype J] (h : ι)
    (L₁ L₂ : (ι → ZMod 2) × (ι → ZMod 2)) :
    symplecticPairing (pendantLogical h J L₁).1 (pendantLogical h J L₁).2
      (pendantLogical h J L₂).1 (pendantLogical h J L₂).2 =
      symplecticPairing L₁.1 L₁.2 L₂.1 L₂.2 := by
  rw [pendantLogical_def, pendantLogical_def, symplecticPairing_sum_elim]
  simp [symplecticPairing_def]

theorem pendantLogical_mem_checkRowSpace_iff {r ι J : Type*} [Finite r] [DecidableEq ι]
    [Finite J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} (h : ι)
    (L : (ι → ZMod 2) × (ι → ZMod 2)) :
    pendantLogical h J L ∈ checkRowSpace (pendantHX HX J) (pendantHZ HX HZ h J) ↔
      L ∈ checkRowSpace HX HZ := by
  cases nonempty_fintype r; cases nonempty_fintype J
  rw [mem_checkRowSpace_iff, mem_checkRowSpace_iff]; constructor
  · rintro ⟨c', hc'⟩
    have hc_inr : ∀ ℓ : J, c' (Sum.inr ℓ) = 0 := fun ℓ ↦ by
      simpa [pendantHX_def, Matrix.vecMul, dotProduct, Matrix.one_apply] using (congrArg
        (fun p : ((ι ⊕ J) → ZMod 2) × ((ι ⊕ J) → ZMod 2) ↦ p.1 (Sum.inr ℓ)) hc').symm
    refine ⟨fun a ↦ c' (Sum.inl a), Prod.ext ?_ ?_⟩ <;> ext i
    · simpa [pendantHX_def, Matrix.vecMul, dotProduct, hc_inr] using congrArg
        (fun p : ((ι ⊕ J) → ZMod 2) × ((ι ⊕ J) → ZMod 2) ↦ p.1 (Sum.inl i)) hc'
    · simpa [pendantHZ_def, Matrix.vecMul, dotProduct, hc_inr] using congrArg
        (fun p : ((ι ⊕ J) → ZMod 2) × ((ι ⊕ J) → ZMod 2) ↦ p.2 (Sum.inl i)) hc'
  · rintro ⟨c, hc⟩; rcases Prod.ext_iff.mp hc with ⟨hc1, hc2⟩
    refine ⟨Sum.elim c 0, Prod.ext ?_ ?_⟩ <;> ext (i | ℓ)
    · simpa [pendantHX_def, Matrix.vecMul, dotProduct] using congrFun hc1 i
    · simp [pendantHX_def, Matrix.vecMul, dotProduct]
    · simpa [pendantHZ_def, Matrix.vecMul, dotProduct] using congrFun hc2 i
    · simpa [pendantHZ_def, Matrix.vecMul, dotProduct] using congrFun hc1 h

theorem pendantLogical_not_mem_checkRowSpace {r ι J : Type*} [Finite r] [DecidableEq ι]
    [Finite J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} (h : ι)
    {L : (ι → ZMod 2) × (ι → ZMod 2)} (hnot : L ∉ checkRowSpace HX HZ) :
    pendantLogical h J L ∉ checkRowSpace (pendantHX HX J) (pendantHZ HX HZ h J) :=
  fun hmem ↦ hnot ((pendantLogical_mem_checkRowSpace_iff h L).mp hmem)

theorem pauliSymplecticWeight_pendantLogical_of_fst_eq_zero {ι J : Type*} [Fintype ι] [Fintype J]
    {h : ι} {L : (ι → ZMod 2) × (ι → ZMod 2)} (hh : L.1 h = 0) :
    pauliSymplecticWeight (pendantLogical h J L).1 (pendantLogical h J L).2 =
      pauliSymplecticWeight L.1 L.2 := by
  rw [pauliSymplecticWeight_def, pauliSymplecticWeight_def, show (Finset.univ.filter fun u : ι ⊕ J ↦
      (pendantLogical h J L).1 u ≠ 0 ∨ (pendantLogical h J L).2 u ≠ 0) = (Finset.univ.filter
      fun i : ι ↦ L.1 i ≠ 0 ∨ L.2 i ≠ 0).map Function.Embedding.inl by
    ext (i | ℓ) <;> simp [pendantLogical_def, hh], Finset.card_map]

/-! ## Section 3: Hilbert-Space Pendant Unitary and Codespace Evolution -/

private noncomputable def diagPM {κ : Type*} [Fintype κ]
    (g : (κ → ZMod 2) → ZMod 2) : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ :=
  Matrix.diagonal fun x ↦ (-1 : ℂ) ^ (g x).val
private theorem diagPM_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → ZMod 2) → ZMod 2) : diagPM g * diagPM g = 1 := by
  ext y x; simp only [diagPM, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> [rw [neg_one_pow_val_add, zmod2_add_self', ZMod.val_zero, pow_zero]; rfl]
private noncomputable def diagPMUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → ZMod 2) → ZMod 2) : Matrix.unitaryGroup (κ → ZMod 2) ℂ :=
  ⟨diagPM g, by
    have hct : (diagPM g)ᴴ = diagPM g := by
      ext y x; simp only [diagPM, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      split_ifs <;> simp_all
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct, diagPM_mul_self]⟩
private theorem diagPMUnitary_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → ZMod 2) → ZMod 2) : diagPMUnitary g ^ 2 = 1 :=
  Subtype.ext (by rw [sq, Submonoid.coe_mul]; exact diagPM_mul_self g)
private theorem diagPM_conj_pauliOp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → ZMod 2) → ZMod 2) {a b d : κ → ZMod 2} {c : ZMod 2}
    (hg : ∀ x, g (x + a) + g x = c + d ⬝ᵥ x) :
    diagPM g * Matrix.pauliOp a b * diagPM g = (-1 : ℂ) ^ c.val • Matrix.pauliOp a (b + d) := by
  ext y x; simp only [diagPM, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.pauliOp_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x (fun _ _ hne ↦ by simp [hne]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single y (fun _ _ hne ↦ by simp [hne.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [ite_true]; by_cases hy : y = x + a
  · subst hy; simp only [ite_true]; rw [mul_right_comm ((-1 : ℂ) ^ (g (x + a)).val),
      neg_one_pow_val_add, hg x, neg_one_pow_val_add, neg_one_pow_val_add, add_dotProduct]; ring
  · simp [hy]
private theorem diagPMUnitary_conj_pauliHermUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : (κ → ZMod 2) → ZMod 2) {a b b' d : κ → ZMod 2} (hb' : b' = b + d)
    (hs : ∑ i : κ, (a i * b i).val = ∑ i : κ, (a i * b' i).val)
    (hg : ∀ x, g (x + a) + g x = 0 + d ⬝ᵥ x) :
    diagPMUnitary g * pauliHermUnitary a b * diagPMUnitary g = pauliHermUnitary a b' := by
  apply Subtype.ext; simp only [Submonoid.coe_mul, coe_pauliHermUnitary,
    Matrix.pauliHermOp_eq_smul_pauliOp]; change diagPM g * _ * diagPM g = _
  rw [← hs, Matrix.mul_smul, Matrix.smul_mul, diagPM_conj_pauliOp g hg,
    ZMod.val_zero, pow_zero, one_smul, hb']

/-- Controlled-Z unitary `CZ_{u, v}` in `Matrix.unitaryGroup (κ → ZMod 2) ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def czUnitary {κ : Type*} [Fintype κ] [DecidableEq κ] (u v : κ) :
    Matrix.unitaryGroup (κ → ZMod 2) ℂ := diagPMUnitary fun x ↦ x u * x v
@[simp] theorem coe_czUnitary {κ : Type*} [Fintype κ] [DecidableEq κ] (u v : κ) :
    (czUnitary u v : Matrix (κ → ZMod 2) (κ → ZMod 2) ℂ) =
      Matrix.diagonal fun x ↦ (-1 : ℂ) ^ (x u * x v).val := by rfl
@[simp] theorem czUnitary_sq_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] (u v : κ) :
    czUnitary u v ^ 2 = 1 := diagPMUnitary_sq _
@[simp] theorem czUnitary_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (u v : κ) :
    (czUnitary u v)⁻¹ = czUnitary u v :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using czUnitary_sq_eq_one u v)
private theorem single_mul_single_sum_val {κ : Type*} [Fintype κ] [DecidableEq κ] {u v : κ}
    (huv : u ≠ v) : ∑ i : κ, ((Pi.single u (1 : ZMod 2) : κ → ZMod 2) i *
      (Pi.single v (1 : ZMod 2) : κ → ZMod 2) i).val = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = u <;> simp [hi, huv]
private theorem czUnitary_conj_pauliX_aux {κ : Type*} [Fintype κ] [DecidableEq κ] {u v : κ}
    (huv : u ≠ v) : czUnitary u v * pauliHermUnitary (Pi.single u 1) 0 * czUnitary u v =
      pauliHermUnitary (Pi.single u 1) (Pi.single v 1) :=
  diagPMUnitary_conj_pauliHermUnitary _ (zero_add _).symm
    (by simp [single_mul_single_sum_val huv]) fun x ↦ by
      simp [Pi.single_eq_same, Pi.single_eq_of_ne huv.symm]; ring_nf; simp [zmod2_two_eq_zero]

/-- Controlled-Z conjugation rule `CZ_{u,v} X_u CZ_{u,v} = X_u Z_v`. -/
theorem czUnitary_conj_pauliX_left {κ : Type*} [Fintype κ] [DecidableEq κ] {u v : κ}
    (huv : u ≠ v) : czUnitary u v * pauliHermUnitary (Pi.single u 1) 0 * czUnitary u v =
      pauliHermUnitary (Pi.single u 1) 0 * pauliHermUnitary 0 (Pi.single v 1) := by
  rw [czUnitary_conj_pauliX_aux huv]; apply Subtype.ext
  simp [Matrix.pauliHermOp_eq_smul_pauliOp, single_mul_single_sum_val huv, Matrix.pauliOp_mul]
/-- Controlled-Z conjugation rule `CZ_{u,v} Z_u CZ_{u,v} = Z_u`. -/
theorem czUnitary_conj_pauliZ_left {κ : Type*} [Fintype κ] [DecidableEq κ] (u v : κ) :
    czUnitary u v * pauliHermUnitary 0 (Pi.single u 1) * czUnitary u v =
      pauliHermUnitary 0 (Pi.single u 1) :=
  diagPMUnitary_conj_pauliHermUnitary _ (add_zero _).symm rfl fun x ↦ by simp [zmod2_add_self']
/-- Controlled-Z conjugation rule `CZ_{u,v} X_v CZ_{u,v} = Z_u X_v`. -/
theorem czUnitary_conj_pauliX_right {κ : Type*} [Fintype κ] [DecidableEq κ] {u v : κ}
    (huv : u ≠ v) : czUnitary u v * pauliHermUnitary (Pi.single v 1) 0 * czUnitary u v =
      pauliHermUnitary 0 (Pi.single u 1) * pauliHermUnitary (Pi.single v 1) 0 := by
  rw [show czUnitary u v = czUnitary v u from Subtype.ext (by ext y x; simp [mul_comm]),
    czUnitary_conj_pauliX_aux huv.symm]; apply Subtype.ext
  simp [Matrix.pauliHermOp_eq_smul_pauliOp, single_mul_single_sum_val huv.symm, Matrix.pauliOp_mul,
    Pi.single_eq_of_ne huv.symm, add_comm]

/-- Pendant entangling unitary `U_J = ∏_{ℓ ∈ J} CZ_{h, ℓ}` in `Matrix.unitaryGroup`. -/
@[nolint defsWithUnderscore]
noncomputable def pendantCZUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι) (J : Type*)
    [Fintype J] [DecidableEq J] : Matrix.unitaryGroup ((ι ⊕ J) → ZMod 2) ℂ :=
  diagPMUnitary fun x ↦ x (Sum.inl h) * ∑ ℓ : J, x (Sum.inr ℓ)
@[simp] theorem coe_pendantCZUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι) (J : Type*)
    [Fintype J] [DecidableEq J] :
    (pendantCZUnitary h J : Matrix ((ι ⊕ J) → ZMod 2) ((ι ⊕ J) → ZMod 2) ℂ) =
      Matrix.diagonal fun x ↦ ∏ ℓ : J, (-1 : ℂ) ^ (x (Sum.inl h) * x (Sum.inr ℓ)).val := by
  ext y x; change diagPM (fun z ↦ z (Sum.inl h) * ∑ ℓ : J, z (Sum.inr ℓ)) y x = _
  simp only [diagPM, Matrix.diagonal_apply]
  split_ifs with hyx <;> [rw [neg_one_pow_val_sum, Finset.mul_sum]; rfl]
@[simp] theorem pendantCZUnitary_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι)
    (J : Type*) [Fintype J] [DecidableEq J] : pendantCZUnitary h J ^ 2 = 1 := diagPMUnitary_sq _
@[simp] theorem pendantCZUnitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι) (J : Type*)
    [Fintype J] [DecidableEq J] : (pendantCZUnitary h J)⁻¹ = pendantCZUnitary h J :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using pendantCZUnitary_sq_eq_one h J)
theorem pendantCZUnitary_conj_pendantLogical {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι)
    (J : Type*) [Fintype J] [DecidableEq J] (a b : ι → ZMod 2) :
    pendantCZUnitary h J * pauliHermUnitary (Sum.elim a 0) (Sum.elim b 0) * pendantCZUnitary h J =
      pauliHermUnitary (pendantLogical h J (a, b)).1 (pendantLogical h J (a, b)).2 :=
  diagPMUnitary_conj_pauliHermUnitary _ (d := Sum.elim 0 (fun _ ↦ a h))
    (by rw [pendantLogical_snd]; ext (i | ℓ) <;> simp)
    (Finset.sum_congr rfl fun u _ ↦ by cases u <;> simp) fun x ↦ by
      simp only [dotProduct, Fintype.sum_sum_type, Pi.add_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, add_zero, zero_add, zero_mul, Finset.sum_const_zero]
      ring_nf; simp [Finset.mul_sum, zmod2_two_eq_zero]
theorem pendantCZUnitary_conj_pendantX {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι) (J : Type*)
    [Fintype J] [DecidableEq J] (ℓ : J) :
    pendantCZUnitary h J * pauliHermUnitary (Sum.elim 0 (Pi.single ℓ 1)) 0 * pendantCZUnitary h J =
      pauliHermUnitary (Sum.elim 0 (Pi.single ℓ 1)) (Sum.elim (Pi.single h 1) 0) :=
  diagPMUnitary_conj_pauliHermUnitary _ (zero_add _).symm
    (by simp only [Pi.zero_apply, mul_zero, ZMod.val_zero, Finset.sum_const_zero]
        exact (Finset.sum_eq_zero fun u _ ↦ by cases u <;> simp).symm)
    fun x ↦ by simp [dotProduct, Finset.sum_add_distrib, Pi.single_apply, mul_add]; ring_nf
               simp [zmod2_two_eq_zero]

/-- Linear embedding `ψ ↦ ψ ⊗ |+⟩^{⊗ J}` from `(ι → ZMod 2) → ℂ` into `(ι ⊕ J → ZMod 2) → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def tensorPlusLinearMap {ι : Type*} (J : Type*) [Fintype J] :
    ((ι → ZMod 2) → ℂ) →ₗ[ℂ] (((ι ⊕ J) → ZMod 2) → ℂ) where
  toFun ψ z := ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card J * ψ (z ∘ Sum.inl)
  map_add' ψ₁ ψ₂ := by ext z; simp [mul_add]
  map_smul' c ψ := by ext z; simp [mul_left_comm]
@[simp] theorem tensorPlusLinearMap_apply {ι : Type*} (J : Type*) [Fintype J]
    (ψ : (ι → ZMod 2) → ℂ) (z : (ι ⊕ J) → ZMod 2) : tensorPlusLinearMap J ψ z =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card J * ψ (z ∘ Sum.inl) := by rfl

/-- Tensor-extension codespace `C ⊗ |+⟩^{⊗ J}` inside `((ι ⊕ J) → ZMod 2) → ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def codespaceTensorPlus {ι : Type*} (J : Type*) [Fintype J]
    (C : Submodule ℂ ((ι → ZMod 2) → ℂ)) : Submodule ℂ (((ι ⊕ J) → ZMod 2) → ℂ) :=
  C.map (tensorPlusLinearMap J)
theorem codespaceTensorPlus_def {ι : Type*} (J : Type*) [Fintype J]
    (C : Submodule ℂ ((ι → ZMod 2) → ℂ)) :
    codespaceTensorPlus J C = C.map (tensorPlusLinearMap J) := by rfl

private theorem mem_stabilizerCodespace_checkStabilizerSubgroup_iff {r ι : Type*} [Finite r]
    [Fintype ι] [DecidableEq ι] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {ψ : (ι → ZMod 2) → ℂ} : ψ ∈ stabilizerCodespace (checkStabilizerSubgroup HX HZ) ↔
      ∀ i : r, Matrix.pauliHermOp (HX.row i) (HZ.row i) *ᵥ ψ = ψ := by
  cases nonempty_fintype r
  classical
  rw [mem_stabilizerCodespace_iff]
  refine ⟨fun h i ↦ by simpa using h _ (pauliHermUnitary_row_mem_checkStabilizerSubgroup HX HZ i),
    fun h U hU ↦ ?_⟩
  obtain ⟨c, hc⟩ := mem_checkRowSpace_iff.mp (pauliSymplecticRepr_mem_checkRowSpace hU)
  have hprod : ∀ s : Finset r, ∃ (V : Matrix.unitaryGroup (ι → ZMod 2) ℂ)
      (hV : V ∈ checkStabilizerSubgroup HX HZ), V.1 *ᵥ ψ = ψ ∧
      Matrix.pauliSymplecticRepr ⟨V, checkStabilizerSubgroup_le_pauliGroup HX HZ hV⟩ =
        (∑ i ∈ s, c i • HX.row i, ∑ i ∈ s, c i • HZ.row i) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, by
        rw [show (⟨1, checkStabilizerSubgroup_le_pauliGroup HX HZ (one_mem _)⟩ :
          Matrix.pauliGroup ι) = 1 from rfl, Matrix.pauliSymplecticRepr_one]; simp⟩
    | insert i s hi ih =>
      obtain ⟨V, hV, hVψ, hVr⟩ := ih; rcases zmod2_cases' (c i) with hc0 | hc1
      · exact ⟨V, hV, hVψ, by simp [Finset.sum_insert hi, hc0, hVr]⟩
      · refine ⟨pauliHermUnitary (HX.row i) (HZ.row i) * V, mul_mem
            (pauliHermUnitary_row_mem_checkStabilizerSubgroup HX HZ i) hV, by
          rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hVψ]; simpa using h i, ?_⟩
        change Matrix.pauliSymplecticRepr (⟨pauliHermUnitary (HX.row i) (HZ.row i),
          pauliHermUnitary_mem_pauliGroup _ _⟩ *
            ⟨V, checkStabilizerSubgroup_le_pauliGroup HX HZ hV⟩) = _
        rw [Matrix.pauliSymplecticRepr_mul, hVr, pauliSymplecticRepr_pauliHermUnitary,
          Finset.sum_insert hi, Finset.sum_insert hi, hc1, one_smul, one_smul]; rfl
  obtain ⟨V, hV, hVψ, hVr⟩ := hprod Finset.univ
  let VP : Matrix.pauliGroup ι := ⟨V, checkStabilizerSubgroup_le_pauliGroup HX HZ hV⟩
  have h0 : Matrix.pauliSymplecticRepr VP⁻¹ + Matrix.pauliSymplecticRepr VP = 0 := by
    rw [← Matrix.pauliSymplecticRepr_mul, inv_mul_cancel]; exact Matrix.pauliSymplecticRepr_one
  have hVU : (⟨V⁻¹ * U, checkStabilizerSubgroup_le_pauliGroup HX HZ
      (mul_mem (inv_mem hV) hU)⟩ : Matrix.pauliGroup ι) ∈
      Subgroup.center (Matrix.pauliGroup ι) := by
    rw [Matrix.mem_center_pauliGroup_iff]
    change Matrix.pauliSymplecticRepr
      (VP⁻¹ * ⟨U, checkStabilizerSubgroup_le_pauliGroup HX HZ hU⟩) = (0, 0)
    rw [Matrix.pauliSymplecticRepr_mul, show Matrix.pauliSymplecticRepr VP⁻¹ =
        Matrix.pauliSymplecticRepr VP by ext q <;> simp [eq_neg_of_add_eq_zero_left h0,
          neg_eq_iff_add_eq_zero.mpr (zmod2_add_self' _)],
      show Matrix.pauliSymplecticRepr VP = (c ᵥ* HX, c ᵥ* HZ) by
        rw [hVr]; ext q <;> simp [Matrix.vecMul_eq_sum], hc]
    ext q <;> simp [zmod2_add_self']
  rw [(inv_mul_eq_one.mp ((isStabilizerSubgroup_checkStabilizerSubgroup hsymp
    hli).eq_one_of_mem_center (mul_mem (inv_mem hV) hU) hVU)).symm]; exact hVψ

private theorem pauliOp_mulVec_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ → ZMod 2)
    (ψ : (κ → ZMod 2) → ℂ) (x : κ → ZMod 2) :
    (Matrix.pauliOp a b *ᵥ ψ) x = (-1 : ℂ) ^ (b ⬝ᵥ (x + a)).val * ψ (x + a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.pauliOp_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (x + a) (fun w _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by
      ext i; simpa [add_assoc, zmod2_add_self'] using (congrArg (· + a i) (congrFun h i)).symm)
      hne) (fun hm ↦ (hm (Finset.mem_univ _)).elim),
    ite_eq_left_iff.mpr fun hne ↦ absurd (by ext i; simp [add_assoc, zmod2_add_self']) hne]

private theorem pauliHermOp_elim_zero_mulVec {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] (a b : ι → ZMod 2) (ψ : ((ι ⊕ J) → ZMod 2) → ℂ)
    (x : ι → ZMod 2) (y : J → ZMod 2) :
    (Matrix.pauliHermOp (Sum.elim a 0) (Sum.elim b 0) *ᵥ ψ) (Sum.elim x y) =
      (Matrix.pauliHermOp a b *ᵥ (fun x' ↦ ψ (Sum.elim x' y))) x := by
  simp only [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    pauliOp_mulVec_apply]
  rw [show (∑ u : ι ⊕ J, (Sum.elim a (0 : J → ZMod 2) u * Sum.elim b (0 : J → ZMod 2) u).val) =
      ∑ i : ι, (a i * b i).val by simp, show Sum.elim b (0 : J → ZMod 2) ⬝ᵥ
      (Sum.elim x y + Sum.elim a 0) = b ⬝ᵥ (x + a) by simp [dotProduct],
    show Sum.elim x y + Sum.elim a 0 = Sum.elim (x + a) y by ext (i | ℓ) <;> simp]

private theorem pauliHermOp_X_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ZMod 2)
    (ψ : (κ → ZMod 2) → ℂ) (z : κ → ZMod 2) : (Matrix.pauliHermOp a 0 *ᵥ ψ) z = ψ (z + a) := by
  simp [Matrix.pauliHermOp_eq_smul_pauliOp, pauliOp_mulVec_apply]

private theorem mem_codespaceTensorPlus_checkStabilizer_iff {r ι J : Type*} [Finite r]
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)}
    (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    (φ : ((ι ⊕ J) → ZMod 2) → ℂ) :
    φ ∈ codespaceTensorPlus J (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) ↔
      (∀ a : r, Matrix.pauliHermOp (Sum.elim (HX.row a) 0) (Sum.elim (HZ.row a) 0) *ᵥ φ = φ) ∧
      (∀ ℓ : J, Matrix.pauliHermOp (Sum.elim 0 (Pi.single ℓ 1)) 0 *ᵥ φ = φ) := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ Fintype.card J
  have hc_ne : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  constructor
  · rintro ⟨ψ, hψ, rfl⟩; change ψ ∈ stabilizerCodespace (checkStabilizerSubgroup HX HZ) at hψ
    rw [mem_stabilizerCodespace_checkStabilizerSubgroup_iff hsymp hli] at hψ
    refine ⟨fun a ↦ funext fun z ↦ ?_, fun ℓ ↦ funext fun z ↦ ?_⟩
    · rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) by ext (i | ℓ) <;> rfl,
        pauliHermOp_elim_zero_mulVec]
      change (Matrix.pauliHermOp (HX.row a) (HZ.row a) *ᵥ (c • ψ)) (z ∘ Sum.inl) = _
      rw [Matrix.mulVec_smul, Pi.smul_apply, hψ a]; rfl
    · rw [pauliHermOp_X_mulVec, tensorPlusLinearMap_apply, tensorPlusLinearMap_apply]
      exact congrArg (c * ψ ·) (funext fun i ↦ by simp)
  · rintro ⟨ha, hℓ⟩
    have hy_eq : ∀ (S : Finset J) (x : ι → ZMod 2) (y : J → ZMod 2),
        (∀ ℓ ∉ S, y ℓ = 0) → φ (Sum.elim x y) = φ (Sum.elim x 0) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro x y hy; congr 1; ext (i | ℓ) <;> simp [hy]
      | insert ℓ S _ ih =>
        intro x y hy; by_cases h0 : y ℓ = 0
        · exact ih x y fun ℓ' h' ↦ if he : ℓ' = ℓ then he ▸ h0 else hy ℓ' (by simp [h', he])
        · have hstep : φ (Sum.elim x (y + Pi.single ℓ (1 : ZMod 2))) = φ (Sum.elim x y) := by
            rw [show Sum.elim x (y + Pi.single ℓ (1 : ZMod 2)) = Sum.elim x y +
                Sum.elim (0 : ι → ZMod 2) (Pi.single ℓ (1 : ZMod 2)) by
                ext (i | ℓ') <;> simp [Pi.single_apply],
              ← pauliHermOp_X_mulVec (Sum.elim 0 (Pi.single ℓ 1)) φ (Sum.elim x y), hℓ ℓ]
          rw [← ih x (y + Pi.single ℓ 1) fun ℓ' h' ↦ if he : ℓ' = ℓ then by
              subst he; simp [(zmod2_cases' (y ℓ')).resolve_left h0, zmod2_add_self']
            else by simp [Pi.single_eq_of_ne he, hy ℓ' (by simp [h', he])], hstep]
    let ψ : (ι → ZMod 2) → ℂ := fun x ↦ c⁻¹ * φ (Sum.elim x 0)
    refine ⟨ψ, (mem_stabilizerCodespace_checkStabilizerSubgroup_iff hsymp hli).mpr fun a ↦
      funext fun x ↦ ?_, funext fun z ↦ ?_⟩
    · have hpa := congrFun (ha a) (Sum.elim x 0)
      rw [pauliHermOp_elim_zero_mulVec, show (fun x' ↦ φ (Sum.elim x' 0)) = c • ψ from funext
          fun x' ↦ by simp [ψ, mul_inv_cancel_left₀ hc_ne], Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul, show φ (Sum.elim x 0) = c * ψ x by simp [ψ, mul_inv_cancel_left₀ hc_ne]] at hpa
      exact mul_left_cancel₀ hc_ne hpa
    · rw [tensorPlusLinearMap_apply]; dsimp only [ψ, c]
      rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul,
        ← hy_eq Finset.univ (z ∘ Sum.inl) (z ∘ Sum.inr) (by simp)]
      exact congrArg φ (by ext (i | ℓ) <;> rfl)

/-- `pendantCZUnitary` maps `C ⊗ |+⟩^{⊗ J}` onto the pendant stabilizer codespace
(`prop:pendant-stabilizers`). -/
theorem map_codespaceTensorPlus_pendantCZUnitary {r ι J : Type*} [Finite r] [Fintype ι]
    [DecidableEq ι] [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)}
    (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) (h : ι) :
    (codespaceTensorPlus J (stabilizerCodespace (checkStabilizerSubgroup HX HZ))).map
        (pendantCZUnitary h J).1.mulVecLin =
      stabilizerCodespace (checkStabilizerSubgroup (pendantHX HX J) (pendantHZ HX HZ h J)) := by
  let U := (pendantCZUnitary h J).1
  have hsq : U * U = 1 := by
    simpa [U, sq, Submonoid.coe_mul] using congrArg Subtype.val (pendantCZUnitary_sq_eq_one h J)
  have hUU : ∀ χ, U *ᵥ (U *ᵥ χ) = χ := fun χ ↦ by rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
  have hconj : ∀ (A B : Matrix ((ι ⊕ J) → ZMod 2) ((ι ⊕ J) → ZMod 2) ℂ) χ,
      U * A * U = B → (A *ᵥ (U *ᵥ χ) = U *ᵥ χ ↔ B *ᵥ χ = χ) := fun A B χ hAB ↦ ⟨fun hA ↦ by
    have h1 := congrArg (U *ᵥ ·) hA
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsq,
      Matrix.one_mulVec, hAB] at h1, fun hB ↦ by
    rw [← show U *ᵥ ((U * A * U) *ᵥ χ) = A *ᵥ (U *ᵥ χ) by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hsq, Matrix.one_mul], hAB, hB]⟩
  have hconjL (a : r) : U * Matrix.pauliHermOp (Sum.elim (HX.row a) 0) (Sum.elim (HZ.row a) 0) *
      U = Matrix.pauliHermOp ((pendantHX HX J).row (Sum.inl a))
        ((pendantHZ HX HZ h J).row (Sum.inl a)) := by
    simpa [U, pendantLogical_fst, pendantLogical_snd] using
      congrArg Subtype.val (pendantCZUnitary_conj_pendantLogical h J (HX.row a) (HZ.row a))
  have hconjX (ℓ : J) : U * Matrix.pauliHermOp (Sum.elim 0 (Pi.single ℓ 1)) 0 * U =
      Matrix.pauliHermOp ((pendantHX HX J).row (Sum.inr ℓ))
        ((pendantHZ HX HZ h J).row (Sum.inr ℓ)) := by
    simpa [U] using congrArg Subtype.val (pendantCZUnitary_conj_pendantX h J ℓ)
  ext χ; rw [Submodule.mem_map, mem_stabilizerCodespace_checkStabilizerSubgroup_iff
    (isSymplecticCheckPair_pendant (J := J) hsymp h) (linearIndependent_pendant (J := J) hli h)]
  refine ⟨?_, fun hχ ↦ ⟨U *ᵥ χ, (mem_codespaceTensorPlus_checkStabilizer_iff hsymp hli _).mpr
    ⟨fun a ↦ (hconj _ _ χ (hconjL a)).mpr (hχ (Sum.inl a)),
     fun ℓ ↦ (hconj _ _ χ (hconjX ℓ)).mpr (hχ (Sum.inr ℓ))⟩, hUU χ⟩⟩
  rintro ⟨φ, hφ, rfl⟩ (a | ℓ)
  · exact (hconj _ _ (U *ᵥ φ) (hconjL a)).mp (by
      rw [hUU]; exact ((mem_codespaceTensorPlus_checkStabilizer_iff hsymp hli φ).mp hφ).1 a)
  · exact (hconj _ _ (U *ᵥ φ) (hconjX ℓ)).mp (by
      rw [hUU]; exact ((mem_codespaceTensorPlus_checkStabilizer_iff hsymp hli φ).mp hφ).2 ℓ)

/-! ## Section 4: Theorem 7 — Minimum Distance Preservation (`thm:pendant-parameters`) -/

/-- Pulled-back logical component `L` on `ι` via `U_J†`-conjugation and restriction off `J`. -/
@[nolint defsWithUnderscore]
def pendantPullbackLogical {ι : Type*} (J : Type*) [Fintype J] [DecidableEq ι] (h : ι)
    (a' b' : (ι ⊕ J) → ZMod 2) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (a' ∘ Sum.inl, b' ∘ Sum.inl + (∑ ℓ : J, a' (Sum.inr ℓ)) • Pi.single h (1 : ZMod 2))
theorem pendantPullbackLogical_def {ι : Type*} (J : Type*) [Fintype J] [DecidableEq ι] (h : ι)
    (a' b' : (ι ⊕ J) → ZMod 2) : pendantPullbackLogical J h a' b' =
      (a' ∘ Sum.inl, b' ∘ Sum.inl + (∑ ℓ : J, a' (Sum.inr ℓ)) • Pi.single h 1) := by rfl

private theorem pendantSyndrome_inr_eq {r ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} {h : ι} {a' b' : (ι ⊕ J) → ZMod 2}
    (hsyn' : checkPairSyndrome (pendantHX HX J) (pendantHZ HX HZ h J) a' b' = 0) (ℓ : J) :
    b' (Sum.inr ℓ) = a' (Sum.inl h) := by
  have hr := congrFun hsyn' (Sum.inr ℓ)
  simp only [checkPairSyndrome_apply_eq_symplecticPairing, Pi.zero_apply, pendantHX_row_inr,
    pendantHZ_row_inr, symplecticPairing_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.single_apply,
    ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hr
  simpa [add_assoc, zmod2_add_self'] using congrArg (· + a' (Sum.inl h)) hr

theorem checkPairSyndrome_pendantPullbackLogical {r ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} {h : ι} {a' b' : (ι ⊕ J) → ZMod 2}
    (hsyn' : checkPairSyndrome (pendantHX HX J) (pendantHZ HX HZ h J) a' b' = 0) :
    checkPairSyndrome HX HZ (pendantPullbackLogical J h a' b').1
      (pendantPullbackLogical J h a' b').2 = 0 := by
  ext i; have hr := congrFun hsyn' (Sum.inl i)
  rw [checkPairSyndrome_apply_eq_symplecticPairing, Pi.zero_apply, pendantHX_row_inl,
    pendantHZ_row_inl, symplecticPairing_def] at hr
  rw [checkPairSyndrome_apply_eq_symplecticPairing, Pi.zero_apply, pendantPullbackLogical_def,
    symplecticPairing_def, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single_right]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Function.comp_apply] at hr ⊢
  rw [← Finset.mul_sum] at hr; rw [mul_comm _ (HX.row i h), add_assoc, add_comm (HX.row i h * _)]
  exact hr

theorem pendantPullbackLogical_not_mem_checkRowSpace {r ι J : Type*} [Finite r]
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)}
    {h : ι} {a' b' : (ι ⊕ J) → ZMod 2}
    (hsyn' : checkPairSyndrome (pendantHX HX J) (pendantHZ HX HZ h J) a' b' = 0)
    (hnot' : (a', b') ∉ checkRowSpace (pendantHX HX J) (pendantHZ HX HZ h J)) :
    pendantPullbackLogical J h a' b' ∉ checkRowSpace HX HZ := by
  cases nonempty_fintype r; intro hm; obtain ⟨c, hc⟩ := mem_checkRowSpace_iff.mp hm
  rcases Prod.ext_iff.mp hc with ⟨hc1, hc2⟩; apply hnot'; rw [mem_checkRowSpace_iff]
  refine ⟨Sum.elim c (fun ℓ ↦ a' (Sum.inr ℓ)), Prod.ext ?_ ?_⟩ <;> ext (q | ℓ)
  · simpa [pendantPullbackLogical_def, pendantHX_def, Matrix.vecMul, dotProduct] using
      congrFun hc1 q
  · simp [pendantHX_def, Matrix.vecMul, dotProduct, Matrix.one_apply]
  · have hq := congrArg (· + (∑ ℓ : J, a' (Sum.inr ℓ)) * if q = h then 1 else 0)
      (congrFun hc2 q)
    simp only [pendantPullbackLogical_def, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, add_assoc, zmod2_add_self', add_zero] at hq
    simpa [pendantHZ_def, Matrix.vecMul, dotProduct, Finset.sum_mul, Pi.single_apply] using hq
  · simpa [pendantPullbackLogical_def, pendantHZ_def, Matrix.vecMul, dotProduct,
      pendantSyndrome_inr_eq hsyn' ℓ] using congrFun hc1 h

theorem pauliSymplecticWeight_pendantPullbackLogical_le {ι J : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype J] (h : ι) (a' b' : (ι ⊕ J) → ZMod 2) :
    pauliSymplecticWeight (pendantPullbackLogical J h a' b').1
      (pendantPullbackLogical J h a' b').2 ≤ pauliSymplecticWeight a' b' := by
  classical
  let L := pendantPullbackLogical J h a' b'
  let S₀ := Finset.univ.filter fun q ↦ L.1 q ≠ 0 ∨ L.2 q ≠ 0
  let S₁ := Finset.univ.filter fun u ↦ a' u ≠ 0 ∨ b' u ≠ 0
  have hne : ∀ q ≠ h, L.1 q = a' (Sum.inl q) ∧ L.2 q = b' (Sum.inl q) := fun q hq ↦ by
    simp [L, pendantPullbackLogical_def, Pi.single_eq_of_ne hq]
  change S₀.card ≤ S₁.card
  by_cases hc : h ∉ S₀ ∨ a' (Sum.inl h) ≠ 0 ∨ (∑ ℓ : J, a' (Sum.inr ℓ)) = 0
  · refine (Finset.card_map (Function.Embedding.inl : ι ↪ ι ⊕ J)).symm.le.trans
      (Finset.card_le_card fun u hu ↦ ?_)
    rcases Finset.mem_map.mp hu with ⟨q, hq, rfl⟩; rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩; by_cases hqh : q = h
    · subst hqh; rcases hc with hnot | ha | hs
      exacts [absurd hq.2 (by simpa [S₀] using hnot), Or.inl ha,
        by simpa [L, pendantPullbackLogical_def, hs] using hq.2]
    · obtain ⟨h1, h2⟩ := hne q hqh; simpa [h1, h2] using hq.2
  · push Not at hc; obtain ⟨ℓ₀, -, hℓ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.2.2
    rw [← Finset.card_erase_add_one hc.1,
      ← Finset.card_map Function.Embedding.inl (s := S₀.erase h),
      ← Finset.card_insert_of_notMem (a := Sum.inr ℓ₀) (by simp)]
    refine Finset.card_le_card <| Finset.insert_subset_iff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hℓ₀⟩, fun u hu ↦ ?_⟩
    rcases Finset.mem_map.mp hu with ⟨q, hq, rfl⟩; have hq' := hne q (Finset.ne_of_mem_erase hq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [hq'.1, hq'.2] using (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2⟩

/-- Pendant extension preserves minimum distance `3` (`thm:pendant-parameters`). -/
theorem stabilizerMinDist_pendant_eq_three {r ι J : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3) (h : ι)
    (hL₀ : ∃ L₀ : (ι → ZMod 2) × (ι → ZMod 2), checkPairSyndrome HX HZ L₀.1 L₀.2 = 0 ∧
      L₀ ∉ checkRowSpace HX HZ ∧ pauliSymplecticWeight L₀.1 L₀.2 = 3 ∧
      L₀.1 h = 0 ∧ L₀.2 h = 0) :
    stabilizerMinDist (checkStabilizerSubgroup (pendantHX HX J) (pendantHZ HX HZ h J)) = 3 := by
  obtain ⟨L₀, hsyn₀, hnot₀, hwt₀, hh1₀, _⟩ := hL₀; let L0' := pendantLogical h J L₀
  have hsyn0' : checkPairSyndrome (pendantHX HX J) (pendantHZ HX HZ h J) L0'.1 L0'.2 = 0 :=
    checkPairSyndrome_pendantLogical_eq_zero (J := J) h hsyn₀
  have hnot0' := pendantLogical_not_mem_checkRowSpace (J := J) h hnot₀
  have hwt0' : pauliSymplecticWeight L0'.1 L0'.2 = 3 := by
    rw [pauliSymplecticWeight_pendantLogical_of_fst_eq_zero hh1₀, hwt₀]
  have hsymp' := isSymplecticCheckPair_pendant (J := J) hsymp h
  have hli' := linearIndependent_pendant (J := J) hli h
  let U0' : Matrix.pauliGroup (ι ⊕ J) :=
    ⟨Matrix.pauliOpUnitary L0'.1 L0'.2, Matrix.pauliOpUnitary_mem_pauliGroup L0'.1 L0'.2⟩
  refine le_antisymm ?_ ?_
  · simpa [U0', hwt0'] using stabilizerMinDist_le ((mem_normalizer_checkStabilizerSubgroup_iff
      hsymp' hli' (U := U0')).mpr (by simpa [U0'] using hsyn0'))
      ((mem_center_sup_checkStabilizerSubgroup_iff U0').not.mpr (by simpa [U0'] using hnot0'))
  · rw [le_stabilizerMinDist_checkStabilizerSubgroup_iff hsymp' hli' ⟨L0'.1, L0'.2, hsyn0', hnot0'⟩]
    exact fun a' b' hsyn' hnot' ↦ ((le_stabilizerMinDist_checkStabilizerSubgroup_iff hsymp hli
      ⟨L₀.1, L₀.2, hsyn₀, hnot₀⟩).mp hd.ge _ _ (checkPairSyndrome_pendantPullbackLogical hsyn')
      (pendantPullbackLogical_not_mem_checkRowSpace hsyn' hnot')).trans
      (pauliSymplecticWeight_pendantPullbackLogical_le (J := J) h a' b')

/-- Combined `[[n + |J|, k, 3]]` pendant extension theorem (`thm:pendant-parameters`). -/
theorem pendant_parameters {r ι : Type*} (J : Type*) [Finite r] [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) {k : ℕ}
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3) :
    ∃ h : ι, IsSymplecticCheckPair (pendantHX HX J) (pendantHZ HX HZ h J) ∧
      LinearIndependent (ZMod 2) (fun u : r ⊕ J ↦
        ((pendantHX HX J).row u, (pendantHZ HX HZ h J).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (pendantHX HX J) (pendantHZ HX HZ h J))) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup (pendantHX HX J) (pendantHZ HX HZ h J)) = 3 := by
  obtain ⟨_, L₀, hnorm, hnot, _, h, hh1, hh2⟩ :=
    exists_weight_three_logical_and_hub hsymp hli hdim hd
  exact ⟨h, isSymplecticCheckPair_pendant hsymp h, linearIndependent_pendant hli h,
    finrank_stabilizerCodespace_pendant hsymp hli hdim h,
    stabilizerMinDist_pendant_eq_three hsymp hli hd h ⟨Matrix.pauliSymplecticRepr L₀,
      (mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mp hnorm,
      (mem_center_sup_checkStabilizerSubgroup_iff L₀).not.mp hnot,
      by rwa [← pauliWeight_def L₀], hh1, hh2⟩⟩

end Papers.arxiv_2501_12072
