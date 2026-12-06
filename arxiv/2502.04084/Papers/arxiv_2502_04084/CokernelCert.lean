module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvira Lupoian, "Modular Units on $X_{1}(
   p)$ and Quotients of the Cuspidal Group", arXiv:2502.04084 (v1),
   https://arxiv.org/abs/2502.04084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04084.CuspidalOrders

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unimodular Integer Divisor Matrices and Cokernel Certificates (§7 Infrastructure)

This module develops the general unimodular reduction and Smith/Bezout cokernel certification
machinery underlying the explicit computations of $C_1(p)$ and $C_1(p)(\mathbb{Q})$ in Section 7
(`\label{examples1}`, `main.tex:1089-1245`) of Elvira Lupoian, *"Modular Units on $X_1(p)$ and
Quotients of the Cuspidal Group"* (`arXiv:2502.04084v1`):

1. **Smith/Bezout Cokernel Certificate Isomorphisms**:
   - `cokerEquivOfCert`, `cokerEquivUnitOfCert`, `cokerEquivZModOfCert`,
     `cokerEquivZModProdOfCert`: construct explicit `AddEquiv`s from finite abelian invariant-factor
     products to `(Fin m → ℤ) ⧸ range M.mulVecLin`, mapping standard basis generators to explicit
     divisor vectors `[g_i]`.
2. **Unimodular Reduction to Pure Integer Matrices**:
   - `matDivModExplicit` and `PrimeData.range_matDiv_eq`: reduces `PrimeData.matA` modulo $12p$ via
     a nilpotent elementary matrix `matU` (`(1 + U)(1 - U) = 1`).
   - `matDivInftyExplicit` and `PrimeData.range_matDivInfty_eq`: reduces `PrimeData.matAInfty` by
     unimodular column operations to a lower-triangular Hermite-form matrix of determinant $p$.
   - `PrimeData.C_1_equiv_coker` and coordinate evaluations on `divisorD` (`P_0 - Q_0`) and
     `divisorDPrime` (`P_0 - P_{n-1}`).
-/

public section

open Complex Matrix Subgroup.CompactifiedQuotient
open UpperHalfPlane hiding I
open TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
open scoped BigOperators MatrixGroups

namespace Papers.arxiv_2502_04084

/-! ### 1. Cokernel Congruence, Reindexing, and Smith/Bezout Certificate Isomorphisms -/

/-- Cokernel isomorphism induced by equality of column spaces. -/
def congrRangeCoker {m : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin m) ℤ}
    (h : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin) :
    ((Fin m → ℤ) ⧸ (LinearMap.range M₁.mulVecLin).toAddSubgroup) ≃+
      ((Fin m → ℤ) ⧸ (LinearMap.range M₂.mulVecLin).toAddSubgroup) where
  toFun := QuotientAddGroup.lift _ (QuotientAddGroup.mk' _) fun _ hv ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (h ▸ hv)
  invFun := QuotientAddGroup.lift _ (QuotientAddGroup.mk' _) fun _ hv ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (h.symm ▸ hv)
  left_inv x := QuotientAddGroup.induction_on x fun _ ↦ rfl
  right_inv x := QuotientAddGroup.induction_on x fun _ ↦ rfl
  map_add' := map_add _

@[simp]
theorem congrRangeCoker_symm_mk {m : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin m) ℤ}
    (h : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin) (v : Fin m → ℤ) :
    (congrRangeCoker h).symm (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := by rfl

/-- Cokernel isomorphism across `finCongr` matrix reindexing. -/
def reindexCoker {m₁ m₂ : ℕ} {M₁ : Matrix (Fin m₁) (Fin m₁) ℤ}
    {M₂ : Matrix (Fin m₂) (Fin m₂) ℤ} (hm : m₁ = m₂)
    (hM : M₁.reindex (finCongr hm) (finCongr hm) = M₂) :
    ((Fin m₁ → ℤ) ⧸ (LinearMap.range M₁.mulVecLin).toAddSubgroup) ≃+
      ((Fin m₂ → ℤ) ⧸ (LinearMap.range M₂.mulVecLin).toAddSubgroup) := by
  subst hm
  have hM' : M₁ = M₂ := by ext i j; exact congrFun (congrFun hM i) j
  subst hM'
  exact AddEquiv.refl _

@[simp]
theorem reindexCoker_symm_mk {m₁ m₂ : ℕ} {M₁ : Matrix (Fin m₁) (Fin m₁) ℤ}
    {M₂ : Matrix (Fin m₂) (Fin m₂) ℤ} (hm : m₁ = m₂)
    (hM : M₁.reindex (finCongr hm) (finCongr hm) = M₂) (w : Fin m₂ → ℤ) :
    (reindexCoker hm hM).symm (QuotientAddGroup.mk w) =
      QuotientAddGroup.mk (w ∘ finCongr hm) := by
  subst hm
  have hM' : M₁ = M₂ := by ext i j; exact congrFun (congrFun hM i) j
  subst hM'
  rfl

private def cokerInvHom {m k : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {d : Fin k → ℕ}
    {r : Fin k → Fin m → ℤ}
    (hr : ∀ (i : Fin k) (c : Fin m), ((r i ᵥ* M) c) % (d i : ℤ) = 0) :
    ((Fin m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup) →+
      (∀ i : Fin k, ZMod (d i)) :=
  QuotientAddGroup.lift (LinearMap.range M.mulVecLin).toAddSubgroup
    { toFun := fun v i ↦ ((r i ⬝ᵥ v : ℤ) : ZMod (d i))
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp [dotProduct_add] }
    (by
      rintro _ ⟨u, rfl⟩; ext i
      change ((r i ⬝ᵥ (M *ᵥ u) : ℤ) : ZMod (d i)) = 0
      have hdot : r i ⬝ᵥ (M *ᵥ u) = ∑ c : Fin m, (r i ᵥ* M) c * u c := by
        simp only [dotProduct, mulVec, vecMul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_
      rw [hdot]
      exact Finset.dvd_sum fun c _ ↦ dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (hr i c)) _)

private lemma cokerCert_left_inv {m k : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] {g r : Fin k → Fin m → ℤ}
    (hr : ∀ (i : Fin k) (c : Fin m), ((r i ᵥ* M) c) % (d i : ℤ) = 0)
    (hrg : ∀ i j : Fin k, (r i ⬝ᵥ g j) % (d i : ℤ) = (if i = j then 1 else 0) % (d i : ℤ)) :
    Function.LeftInverse (cokerInvHom hr)
      (fun a : (∀ i : Fin k, ZMod (d i)) ↦
        (QuotientAddGroup.mk (∑ i : Fin k, ((a i).val : ℤ) • g i) :
          (Fin m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup)) := by
  intro a; ext i
  change ((r i ⬝ᵥ ∑ j : Fin k, ((a j).val : ℤ) • g j : ℤ) : ZMod (d i)) = a i
  have hsum : (r i ⬝ᵥ ∑ j : Fin k, ((a j).val : ℤ) • g j) =
      ∑ j : Fin k, ((a j).val : ℤ) * (r i ⬝ᵥ g j) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; push_cast
  have hterm (j : Fin k) : ((r i ⬝ᵥ g j : ℤ) : ZMod (d i)) =
      if i = j then (1 : ZMod (d i)) else 0 := by
    simpa using (ZMod.intCast_eq_intCast_iff (r i ⬝ᵥ g j) (if i = j then 1 else 0) (d i)).mpr
      (hrg i j)
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private lemma cokerCert_right_inv {m k : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] {g r W : Fin k → Fin m → ℤ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hW : ∀ i : Fin k, M *ᵥ W i = (d i : ℤ) • g i)
    (hr : ∀ (i : Fin k) (c : Fin m), ((r i ᵥ* M) c) % (d i : ℤ) = 0)
    (hK : ∀ c : Fin m,
      M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1 - ∑ i : Fin k, r i c • g i) :
    Function.RightInverse (cokerInvHom hr)
      (fun a : (∀ i : Fin k, ZMod (d i)) ↦
        (QuotientAddGroup.mk (∑ i : Fin k, ((a i).val : ℤ) • g i) :
          (Fin m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup)) := by
  let R := (LinearMap.range M.mulVecLin).toAddSubgroup
  let qmk := QuotientAddGroup.mk' R
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H v =>
    have hd0 (i : Fin k) : (d i : ℤ) • qmk (g i) = 0 := by
      rw [← map_zsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨W i, hW i⟩
    have hz_mod (i : Fin k) (z : ℤ) :
        (((z : ZMod (d i)).val : ℤ)) • qmk (g i) = z • qmk (g i) := by
      have hcast : ((((z : ZMod (d i)).val : ℤ) - z : ℤ) : ZMod (d i)) = 0 := by
        push_cast; simp
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
      have hval : ((z : ZMod (d i)).val : ℤ) = z + q * (d i : ℤ) := by linarith
      rw [hval, add_zsmul, mul_zsmul, hd0 i, smul_zero, add_zero]
    have hc (c : Fin m) :
        qmk (Pi.single (M := fun _ ↦ ℤ) c 1) = ∑ i : Fin k, r i c • qmk (g i) := by
      apply eq_of_sub_eq_zero
      have hmap : qmk (Pi.single (M := fun _ ↦ ℤ) c 1) - ∑ i : Fin k, r i c • qmk (g i) =
          qmk (Pi.single (M := fun _ ↦ ℤ) c 1 - ∑ i : Fin k, r i c • g i) := by
        rw [map_sub, map_sum]; simp only [map_zsmul]
      rw [hmap]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨fun l ↦ K l c, hK c⟩
    have hv_sum : v = ∑ c : Fin m, v c • Pi.single (M := fun _ ↦ ℤ) c 1 := by
      ext l; simp [Pi.single_apply]
    change qmk (∑ i : Fin k, ((((r i ⬝ᵥ v : ℤ) : ZMod (d i)).val : ℤ)) • g i) = qmk v
    rw [map_sum]; simp_rw [map_zsmul, hz_mod]
    conv_rhs => rw [hv_sum, map_sum]
    simp_rw [map_zsmul, hc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; simp only [dotProduct]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

/-- General kernel-decidable certificate isomorphism presenting the cokernel of `M` as
`∀ i : Fin k, ZMod (d i)` with explicit generator vectors `g i`. -/
def cokerEquivOfCert {m k : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] {g r W : Fin k → Fin m → ℤ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hW : ∀ i : Fin k, M *ᵥ W i = (d i : ℤ) • g i)
    (hr : ∀ (i : Fin k) (c : Fin m), ((r i ᵥ* M) c) % (d i : ℤ) = 0)
    (hrg : ∀ i j : Fin k, (r i ⬝ᵥ g j) % (d i : ℤ) = (if i = j then 1 else 0) % (d i : ℤ))
    (hK : ∀ c : Fin m,
      M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1 - ∑ i : Fin k, r i c • g i) :
    (∀ i : Fin k, ZMod (d i)) ≃+
      ((Fin m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup) where
  toFun a := QuotientAddGroup.mk (∑ i : Fin k, ((a i).val : ℤ) • g i)
  invFun := cokerInvHom hr
  left_inv := cokerCert_left_inv hr hrg
  right_inv := cokerCert_right_inv hW hr hK
  map_add' a b := (cokerCert_right_inv hW hr hK).injective (by
    rw [map_add, cokerCert_left_inv hr hrg, cokerCert_left_inv hr hrg, cokerCert_left_inv hr hrg])

theorem cokerEquivOfCert_single {m k : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {d : Fin k → ℕ}
    [∀ i, NeZero (d i)] {g r W : Fin k → Fin m → ℤ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hW : ∀ i : Fin k, M *ᵥ W i = (d i : ℤ) • g i)
    (hr : ∀ (i : Fin k) (c : Fin m), ((r i ᵥ* M) c) % (d i : ℤ) = 0)
    (hrg : ∀ i j : Fin k, (r i ⬝ᵥ g j) % (d i : ℤ) = (if i = j then 1 else 0) % (d i : ℤ))
    (hK : ∀ c : Fin m,
      M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1 - ∑ i : Fin k, r i c • g i)
    (i₀ : Fin k) (hd : 1 < d i₀) :
    cokerEquivOfCert hW hr hrg hK (Pi.single i₀ 1) = QuotientAddGroup.mk (g i₀) := by
  have : Fact (1 < d i₀) := ⟨hd⟩
  change QuotientAddGroup.mk
    (∑ i : Fin k, ((Pi.single (M := fun j ↦ ZMod (d j)) i₀ 1 i).val : ℤ) • g i) = _
  rw [Finset.sum_eq_single i₀]
  · simp [ZMod.val_one]
  · intro i _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hm; exact absurd (Finset.mem_univ i₀) hm

/-- Trivial cokernel certificate (`M * K = 1`). -/
def cokerEquivUnitOfCert {m : ℕ} {M K : Matrix (Fin m) (Fin m) ℤ}
    (hK : ∀ c : Fin m, M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1) :
    Unit ≃+ ((Fin m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup) where
  toFun _ := 0
  invFun _ := ()
  left_inv := fun ⟨⟩ ↦ rfl
  right_inv x := QuotientAddGroup.induction_on x fun v ↦ by
    symm
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨K *ᵥ v, ?_⟩
    have hv : v = ∑ c : Fin m, v c • Pi.single (M := fun _ ↦ ℤ) c 1 := by
      ext l; simp [Pi.single_apply]
    have hKv : K *ᵥ v = ∑ c : Fin m, v c • (fun l ↦ K l c) := by
      ext l; simp [mulVec, dotProduct, mul_comm]
    change M.mulVecLin (K *ᵥ v) = v
    rw [hKv]; conv_rhs => rw [hv]
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by
      change M *ᵥ (v c • fun l ↦ K l c) = v c • Pi.single c 1
      rw [Matrix.mulVec_smul, hK c]
  map_add' _ _ := (zero_add 0).symm

/-- Cyclic cokernel certificate (`ZMod d₀`). -/
def cokerEquivZModOfCert {m d₀ : ℕ} [NeZero d₀] {M : Matrix (Fin m) (Fin m) ℤ}
    {g₀ r₀ W₀ : Fin m → ℤ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hW : M *ᵥ W₀ = (d₀ : ℤ) • g₀)
    (hr : ∀ c : Fin m, ((r₀ ᵥ* M) c) % (d₀ : ℤ) = 0)
    (hrg : (r₀ ⬝ᵥ g₀) % (d₀ : ℤ) = 1 % (d₀ : ℤ))
    (hK : ∀ c : Fin m, M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1 - r₀ c • g₀) :
    ZMod d₀ ≃+ ((Fin m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup) :=
  (AddEquiv.piUnique (fun _ : Fin 1 ↦ ZMod d₀)).symm.trans
    (cokerEquivOfCert (d := fun _ : Fin 1 ↦ d₀) (g := fun _ ↦ g₀) (r := fun _ ↦ r₀)
      (W := fun _ ↦ W₀) (K := K) (fun _ ↦ hW) (fun _ ↦ hr)
      (fun i j ↦ by simp [Subsingleton.elim i j, hrg])
      (fun c ↦ by simpa using hK c))

theorem cokerEquivZModOfCert_one {m d₀ : ℕ} [NeZero d₀] {M : Matrix (Fin m) (Fin m) ℤ}
    {g₀ r₀ W₀ : Fin m → ℤ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hW : M *ᵥ W₀ = (d₀ : ℤ) • g₀)
    (hr : ∀ c : Fin m, ((r₀ ᵥ* M) c) % (d₀ : ℤ) = 0)
    (hrg : (r₀ ⬝ᵥ g₀) % (d₀ : ℤ) = 1 % (d₀ : ℤ))
    (hK : ∀ c : Fin m, M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1 - r₀ c • g₀)
    (hd : 1 < d₀) :
    cokerEquivZModOfCert hW hr hrg hK 1 = QuotientAddGroup.mk g₀ := by
  have h1 : (AddEquiv.piUnique (fun _ : Fin 1 ↦ ZMod d₀)).symm 1 =
      Pi.single (M := fun _ : Fin 1 ↦ ZMod d₀) 0 1 := by ext i; fin_cases i; rfl
  unfold cokerEquivZModOfCert
  simp only [AddEquiv.trans_apply]
  rw [h1]; exact cokerEquivOfCert_single _ _ _ _ 0 hd

private def twoIdx {α : Type*} (x₀ x₁ : α) : Fin 2 → α
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

private instance instNeZeroTwoIdx (d₀ d₁ : ℕ) [NeZero d₀] [NeZero d₁] (i : Fin 2) :
    NeZero (twoIdx d₀ d₁ i) := by
  rcases i with ⟨_ | _ | k, hk⟩
  · change NeZero d₀; infer_instance
  · change NeZero d₁; infer_instance
  · omega

private def zmodProdEquivFin2 (d₀ d₁ : ℕ) :
    ZMod d₀ × ZMod d₁ ≃+ (∀ i : Fin 2, ZMod (twoIdx d₀ d₁ i)) where
  toFun
    | (a, _), ⟨0, _⟩ => a
    | (_, b), ⟨1, _⟩ => b
  invFun f := (f 0, f 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv f := by
    ext ⟨k, hk⟩; rcases k with _ | _ | k
    · rfl
    · rfl
    · omega
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
    ext ⟨k, hk⟩; rcases k with _ | _ | k
    · rfl
    · rfl
    · omega

/-- Rank-2 cokernel certificate (`ZMod d₀ × ZMod d₁`). -/
def cokerEquivZModProdOfCert {m d₀ d₁ : ℕ} [NeZero d₀] [NeZero d₁]
    {M : Matrix (Fin m) (Fin m) ℤ} {g₀ g₁ r₀ r₁ W₀ W₁ : Fin m → ℤ}
    {K : Matrix (Fin m) (Fin m) ℤ}
    (hW₀ : M *ᵥ W₀ = (d₀ : ℤ) • g₀) (hW₁ : M *ᵥ W₁ = (d₁ : ℤ) • g₁)
    (hr₀ : ∀ c : Fin m, ((r₀ ᵥ* M) c) % (d₀ : ℤ) = 0)
    (hr₁ : ∀ c : Fin m, ((r₁ ᵥ* M) c) % (d₁ : ℤ) = 0)
    (hrg₀₀ : (r₀ ⬝ᵥ g₀) % (d₀ : ℤ) = 1 % (d₀ : ℤ)) (hrg₀₁ : (r₀ ⬝ᵥ g₁) % (d₀ : ℤ) = 0)
    (hrg₁₀ : (r₁ ⬝ᵥ g₀) % (d₁ : ℤ) = 0) (hrg₁₁ : (r₁ ⬝ᵥ g₁) % (d₁ : ℤ) = 1 % (d₁ : ℤ))
    (hK : ∀ c : Fin m,
      M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1 - (r₀ c • g₀ + r₁ c • g₁)) :
    ZMod d₀ × ZMod d₁ ≃+ ((Fin m → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup) :=
  (zmodProdEquivFin2 d₀ d₁).trans
    (cokerEquivOfCert
      (d := twoIdx d₀ d₁)
      (g := twoIdx g₀ g₁)
      (r := twoIdx r₀ r₁)
      (W := twoIdx W₀ W₁)
      (K := K)
      (fun i ↦ by fin_cases i <;> [exact hW₀; exact hW₁])
      (fun i c ↦ by fin_cases i <;> [exact hr₀ c; exact hr₁ c])
      (fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact hrg₀₀
        · simpa [twoIdx] using hrg₀₁
        · simpa [twoIdx] using hrg₁₀
        · exact hrg₁₁)
      (fun c ↦ by simpa [Fin.sum_univ_two, twoIdx] using hK c))

theorem cokerEquivZModProdOfCert_gens {m d₀ d₁ : ℕ} [NeZero d₀] [NeZero d₁]
    {M : Matrix (Fin m) (Fin m) ℤ} {g₀ g₁ r₀ r₁ W₀ W₁ : Fin m → ℤ}
    {K : Matrix (Fin m) (Fin m) ℤ}
    (hW₀ : M *ᵥ W₀ = (d₀ : ℤ) • g₀) (hW₁ : M *ᵥ W₁ = (d₁ : ℤ) • g₁)
    (hr₀ : ∀ c : Fin m, ((r₀ ᵥ* M) c) % (d₀ : ℤ) = 0)
    (hr₁ : ∀ c : Fin m, ((r₁ ᵥ* M) c) % (d₁ : ℤ) = 0)
    (hrg₀₀ : (r₀ ⬝ᵥ g₀) % (d₀ : ℤ) = 1 % (d₀ : ℤ)) (hrg₀₁ : (r₀ ⬝ᵥ g₁) % (d₀ : ℤ) = 0)
    (hrg₁₀ : (r₁ ⬝ᵥ g₀) % (d₁ : ℤ) = 0) (hrg₁₁ : (r₁ ⬝ᵥ g₁) % (d₁ : ℤ) = 1 % (d₁ : ℤ))
    (hK : ∀ c : Fin m,
      M *ᵥ (fun l ↦ K l c) = Pi.single (M := fun _ ↦ ℤ) c 1 - (r₀ c • g₀ + r₁ c • g₁))
    (hd₀ : 1 < d₀) (hd₁ : 1 < d₁) :
    cokerEquivZModProdOfCert hW₀ hW₁ hr₀ hr₁ hrg₀₀ hrg₀₁ hrg₁₀ hrg₁₁ hK (1, 0) =
        QuotientAddGroup.mk g₀ ∧
      cokerEquivZModProdOfCert hW₀ hW₁ hr₀ hr₁ hrg₀₀ hrg₀₁ hrg₁₀ hrg₁₁ hK (0, 1) =
        QuotientAddGroup.mk g₁ := by
  have h10 : zmodProdEquivFin2 d₀ d₁ (1, 0) =
      Pi.single (M := fun i : Fin 2 ↦ ZMod (twoIdx d₀ d₁ i)) 0 1 := by
    ext ⟨k, hk⟩; rcases k with _ | _ | k
    · change (1 : ZMod d₀) = Pi.single (M := fun i : Fin 2 ↦ ZMod (twoIdx d₀ d₁ i)) 0 1 0
      rw [Pi.single_eq_same]; rfl
    · change (0 : ZMod d₁) = Pi.single (M := fun i : Fin 2 ↦ ZMod (twoIdx d₀ d₁ i)) 0 1 1
      rw [Pi.single_eq_of_ne (by decide)]; rfl
    · omega
  have h01 : zmodProdEquivFin2 d₀ d₁ (0, 1) =
      Pi.single (M := fun i : Fin 2 ↦ ZMod (twoIdx d₀ d₁ i)) 1 1 := by
    ext ⟨k, hk⟩; rcases k with _ | _ | k
    · change (0 : ZMod d₀) = Pi.single (M := fun i : Fin 2 ↦ ZMod (twoIdx d₀ d₁ i)) 1 1 0
      rw [Pi.single_eq_of_ne (by decide)]; rfl
    · change (1 : ZMod d₁) = Pi.single (M := fun i : Fin 2 ↦ ZMod (twoIdx d₀ d₁ i)) 1 1 1
      rw [Pi.single_eq_same]; rfl
    · omega
  unfold cokerEquivZModProdOfCert
  simp only [AddEquiv.trans_apply]
  refine ⟨?_, ?_⟩
  · rw [h10]; exact cokerEquivOfCert_single _ _ _ _ 0 hd₀
  · rw [h01]; exact cokerEquivOfCert_single _ _ _ _ 1 hd₁

/-! ### 2. Pure Integer Divisor Matrices and Unimodular Equivalence with `matDiv` / `matDivInfty` -/

/-- Scaled integer Bernoulli entry `12 * p * bernA(k mod n)`. -/
@[expose] def bernANum (p n : ℕ) (α : ℤ) (k : ℕ) : ℤ :=
  let r : ℤ := (α ^ (k % n)) % (p : ℤ)
  6 * r * (r - (p : ℤ)) + (p : ℤ) ^ 2

/-- Scaled integer matrix `12 * p * matB`. -/
@[expose] def matBNum (p n m : ℕ) (α : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r c ↦
    if r.1 < n then
      if c.1 < n then bernANum p n α (r.1 + c.1) else (p : ℤ)
    else
      if c.1 < n then (p : ℤ) else bernANum p n α ((r.1 - n + 1) + (c.1 - n))

/-- Exponent matrix `matA` reduced modulo `12 * p` by unimodular row operations. -/
@[expose] def matAMod (p n m : ℕ) (α β : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r c ↦
    let mod12p : ℤ := 12 * (p : ℤ)
    if r.1 < n - 1 then
      let rem : ℤ := (α ^ (2 * r.1 + 2)) % mod12p
      if c.1 = r.1 then 1
      else if c.1 = n - 1 then -rem
      else if c.1 = m - 1 then (p : ℤ) * (rem - 1)
      else 0
    else if r.1 = n - 1 then
      if c.1 = n - 1 then (p : ℤ)
      else if c.1 = m - 1 then -β * (p : ℤ)
      else 0
    else if r.1 < m - 1 then
      let rem : ℤ := (α ^ (2 * (r.1 - n + 1) + 2)) % mod12p
      if c.1 = r.1 then 1
      else if c.1 = m - 1 then -rem + (p : ℤ) * β * (rem - 1)
      else 0
    else
      if c.1 = m - 1 then 12 * (p : ℤ) else 0

/-- Pure integer divisor matrix `((matAMod * matBNum)ᵀ) / (12 * p)`. -/
@[expose] def matDivModExplicit (p n m : ℕ) (α β : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r c ↦ ((matAMod p n m α β * matBNum p n m α) c r) / (12 * (p : ℤ))

/-- Scaled integer matrix `12 * p * matBInfty`. -/
@[expose] def matBInftyNum (p n mi : ℕ) (α : ℤ) : Matrix (Fin mi) (Fin mi) ℤ :=
  Matrix.of fun r j ↦ bernANum p n α (r.1 + j.1) - bernANum p n α (r.1 + (n - 1))

/-- Lower-triangular Hermite-form matrix of determinant `p` column-equivalent to `matAInfty`. -/
@[expose] def matAInftySimpleExplicit (p n mi : ℕ) (α : ℤ) : Matrix (Fin mi) (Fin mi) ℤ :=
  let invDen : ℤ := (α ^ (2 * (n - 2)) - α ^ (2 * (n - 1))) ^ (p - 2)
  Matrix.of fun j k ↦
    if k.1 < mi - 1 then
      if j.1 = k.1 then 1
      else if j.1 = mi - 1 then ((α ^ (2 * (n - 1)) - α ^ (2 * k.1)) * invDen) % (p : ℤ)
      else 0
    else
      if j.1 = mi - 1 then (p : ℤ) else 0

/-- Pure integer infinity-cusp divisor matrix `(matBInftyNum * matAInftySimpleExplicit) / (12 * p)`.
-/
@[expose] def matDivInftyExplicit (p n mi : ℕ) (α : ℤ) : Matrix (Fin mi) (Fin mi) ℤ :=
  Matrix.of fun r k ↦
    ((matBInftyNum p n mi α * matAInftySimpleExplicit p n mi α) r k) / (12 * (p : ℤ))

/-- Coordinate vector of `D = P_0 - Q_0` in the `(P_0, ..., P_{n-1}, Q_0, ..., Q_{n-2})` basis. -/
@[expose] def vecD (n m : ℕ) (r : Fin m) : ℤ :=
  if r.1 = 0 then 1 else if r.1 = n then -1 else 0

/-- Coordinate vector of `D' = P_0 - P_{n-1}` in the `(P_0, ..., P_{n-1}, Q_0, ..., Q_{n-2})` basis.
-/
@[expose] def vecDp (n m : ℕ) (r : Fin m) : ℤ :=
  if r.1 = 0 then 1 else if r.1 = n - 1 then -1 else 0

/-- Coordinate vector of `D' = P_0 - P_{n-1}` in the `(P_0 - P_{n-1}, ..., P_{n-2} - P_{n-1})`
basis. -/
@[expose] def vecDpInfty (mi : ℕ) (r : Fin mi) : ℤ :=
  if r.1 = 0 then 1 else 0

theorem matDivModExplicit_reindex_eq {p₁ p₂ n₁ n₂ m₁ m₂ : ℕ} {α₁ α₂ β₁ β₂ : ℤ}
    (hp : p₁ = p₂) (hn : n₁ = n₂) (hm : m₁ = m₂) (hα : α₁ = α₂) (hβ : β₁ = β₂) :
    (matDivModExplicit p₁ n₁ m₁ α₁ β₁).reindex (finCongr hm) (finCongr hm) =
      matDivModExplicit p₂ n₂ m₂ α₂ β₂ := by
  subst hp; subst hn; subst hm; subst hα; subst hβ; simp

theorem matDivInftyExplicit_reindex_eq {p₁ p₂ n₁ n₂ mi₁ mi₂ : ℕ} {α₁ α₂ : ℤ}
    (hp : p₁ = p₂) (hn : n₁ = n₂) (hmi : mi₁ = mi₂) (hα : α₁ = α₂) :
    (matDivInftyExplicit p₁ n₁ mi₁ α₁).reindex (finCongr hmi) (finCongr hmi) =
      matDivInftyExplicit p₂ n₂ mi₂ α₂ := by
  subst hp; subst hn; subst hmi; subst hα; simp

theorem vecD_comp_finCongr {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) :
    vecD n₂ m₂ ∘ finCongr hm = vecD n₁ m₁ := by
  subst hn; subst hm; rfl

theorem vecDp_comp_finCongr {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) :
    vecDp n₂ m₂ ∘ finCongr hm = vecDp n₁ m₁ := by
  subst hn; subst hm; rfl

theorem vecDpInfty_comp_finCongr {mi₁ mi₂ : ℕ} (hmi : mi₁ = mi₂) :
    vecDpInfty mi₂ ∘ finCongr hmi = vecDpInfty mi₁ := by
  subst hmi; rfl

namespace PrimeData

private lemma bernANum_mod (p n : ℕ) (α : ℤ) (k : ℕ) :
    bernANum p n α (k % n) = bernANum p n α k := by
  simp [bernANum]

private lemma bernANum_eq (d : PrimeData) (i : Fin d.n) :
    (bernANum d.p d.n d.α i.1 : ℚ) = (12 * (d.p : ℚ)) * d.bernA i := by
  have hi : i.1 % d.n = i.1 := Nat.mod_eq_of_lt i.isLt
  let a : ℤ := d.α ^ i.1
  let r : ℤ := a % (d.p : ℤ)
  have hp_pos : (0 : ℤ) < d.p := by exact_mod_cast d.hp.pos
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg a hp_pos.ne'
  have hr_lt : r < d.p := Int.emod_lt_of_pos a hp_pos
  have hpq : (d.p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hp.ne_zero
  have hfract : Int.fract ((d.α : ℚ) ^ i.1 / d.p) = (r : ℚ) / d.p := by
    have ha : ((d.α : ℚ) ^ i.1) = (a : ℚ) := by simp [a]
    rw [ha]
    have hdiv : (a : ℚ) / d.p = (r : ℚ) / d.p + (a / (d.p : ℤ) : ℤ) := by
      have h := Int.mul_ediv_add_emod a (d.p : ℤ)
      have hq : (a : ℚ) = (d.p : ℚ) * (a / (d.p : ℤ) : ℤ) + (r : ℚ) := by exact_mod_cast h.symm
      field_simp [hpq]; linarith
    rw [hdiv, Int.fract_add_intCast, Int.fract_eq_self.mpr]
    exact ⟨div_nonneg (by exact_mod_cast hr_nonneg) (by exact_mod_cast hp_pos.le),
      (div_lt_one (by exact_mod_cast hp_pos)).mpr (by exact_mod_cast hr_lt)⟩
  have hbern : (Polynomial.bernoulli 2).eval ((r : ℚ) / d.p) =
      ((r : ℚ) / d.p) ^ 2 - (r : ℚ) / d.p + 1 / 6 := by
    rw [Polynomial.bernoulli_def]
    simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two]; ring
  rw [bernANum, hi]
  change ((6 * r * (r - (d.p : ℤ)) + (d.p : ℤ) ^ 2 : ℤ) : ℚ) = _
  rw [d.bernA_def, hfract, hbern]; push_cast; field_simp [hpq]; ring

private lemma matBNum_map_ratCast (d : PrimeData) :
    (matBNum d.p d.n (d.p - 2) d.α).map (Int.cast : ℤ → ℚ) = (12 * (d.p : ℚ)) • d.matB := by
  ext r c
  simp only [matBNum, d.matB_def, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hr : r.1 < d.n <;> by_cases hc : c.1 < d.n
  · simp only [hr, hc, ↓reduceIte, ↓reduceDIte, ← bernANum_eq d, Fin.val_add, bernANum_mod]
  · simp only [hr, hc, ↓reduceIte, ↓reduceDIte, Int.cast_natCast]; ring
  · simp only [hr, hc, ↓reduceIte, ↓reduceDIte, Int.cast_natCast]; ring
  · simp only [hr, hc, ↓reduceIte, ↓reduceDIte, ← bernANum_eq d, Fin.val_add, bernANum_mod]

private def matU (d : PrimeData) : Matrix (Fin (d.p - 2)) (Fin (d.p - 2)) ℤ :=
  Matrix.of fun r c ↦
    let mod12p : ℤ := 12 * (d.p : ℤ)
    if r.1 < d.n - 1 then
      let q : ℤ := (d.α ^ (2 * r.1 + 2)) / mod12p
      if c.1 = d.n - 1 then 12 * q
      else if c.1 = d.p - 3 then (d.β - (d.p : ℤ)) * q
      else 0
    else if r.1 = d.n - 1 then 0
    else if r.1 < d.p - 3 then
      let q : ℤ := (d.α ^ (2 * (r.1 - d.n + 1) + 2)) / mod12p
      if c.1 = d.p - 3 then -((d.p : ℤ) * d.β - 1) * q
      else 0
    else 0

private lemma matU_col_eq_zero (d : PrimeData) (r k : Fin (d.p - 2))
    (hk1 : k.1 ≠ d.n - 1) (hk2 : k.1 ≠ d.p - 3) : matU d r k = 0 := by
  dsimp only [matU]; rw [Matrix.of_apply]; split_ifs <;> omega

private lemma matU_mul_self (d : PrimeData) : matU d * matU d = 0 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk1 : k.1 = d.n - 1
  · have h0 : matU d k c = 0 := by
      dsimp only [matU]; rw [Matrix.of_apply]; split_ifs <;> omega
    rw [h0, mul_zero]
  · by_cases hk2 : k.1 = d.p - 3
    · have h0 : matU d k c = 0 := by
        have := d.two_mul_n; have := d.two_le_n
        dsimp only [matU]; rw [Matrix.of_apply]; split_ifs <;> omega
      rw [h0, mul_zero]
    · rw [matU_col_eq_zero d r k hk1 hk2, zero_mul]

private lemma one_add_matU_mul_one_sub_matU (d : PrimeData) :
    (1 + matU d) * (1 - matU d) = 1 ∧ (1 - matU d) * (1 + matU d) = 1 := by
  refine ⟨?_, ?_⟩
  · calc (1 + matU d) * (1 - matU d)
        = 1 - matU d + matU d - matU d * matU d := by noncomm_ring
      _ = 1 := by rw [matU_mul_self d]; abel
  · calc (1 - matU d) * (1 + matU d)
        = 1 + matU d - matU d - matU d * matU d := by noncomm_ring
      _ = 1 := by rw [matU_mul_self d]; abel

private lemma one_add_matU_mul_matA (d : PrimeData) :
    (1 + matU d) * d.matA = matAMod d.p d.n (d.p - 2) d.α d.β := by
  have h2n := d.two_mul_n; have hn2 := d.two_le_n; have hp5 := d.hp5
  let idxMid : Fin (d.p - 2) := ⟨d.n - 1, by omega⟩
  let idxTop : Fin (d.p - 2) := ⟨d.p - 3, by omega⟩
  have hne_mt : idxMid ≠ idxTop := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idxMid, idxTop] at this; omega
  have hm1 : (d.p - 2) - 1 = d.p - 3 := by omega
  ext r c
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ idxMid),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mt.symm, Finset.mem_univ idxTop⟩),
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_top : k ≠ idxTop := (Finset.mem_erase.mp hk).1
      have hk_mid : k ≠ idxMid := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [matU_col_eq_zero d r k (fun h ↦ hk_mid (Fin.ext h)) (fun h ↦ hk_top (Fin.ext h)),
        zero_mul]]
  rw [add_zero]
  have hAmid : d.matA idxMid c =
      if c.1 = d.n - 1 then (d.p : ℤ) else if c.1 = d.p - 3 then -d.β * (d.p : ℤ) else 0 := by
    simp [d.matA_def, idxMid]
  have hAtop : d.matA idxTop c = if c.1 = d.p - 3 then 12 * (d.p : ℤ) else 0 := by
    simp [d.matA_def, idxTop, show ¬ d.p - 3 < d.n - 1 by omega, show d.p - 3 ≠ d.n - 1 by omega]
  rw [hAmid, hAtop]
  dsimp only [matAMod, matU, idxMid, idxTop]
  rw [d.matA_def, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, hm1]
  dsimp only
  by_cases hr1 : r.1 < d.n - 1
  · have hX : d.α ^ (2 * r.1 + 2) =
        12 * (d.p : ℤ) * (d.α ^ (2 * r.1 + 2) / (12 * (d.p : ℤ))) +
          d.α ^ (2 * r.1 + 2) % (12 * (d.p : ℤ)) :=
      (Int.mul_ediv_add_emod _ _).symm
    generalize d.α ^ (2 * r.1 + 2) / (12 * (d.p : ℤ)) = q,
      d.α ^ (2 * r.1 + 2) % (12 * (d.p : ℤ)) = rem at hX ⊢
    rw [hX]
    split_ifs <;> first | omega | ring
  · by_cases hr2 : r.1 = d.n - 1
    · split_ifs <;> omega
    · by_cases hr3 : r.1 < d.p - 3
      · have hX : d.α ^ (2 * (r.1 - d.n + 1) + 2) =
            12 * (d.p : ℤ) * (d.α ^ (2 * (r.1 - d.n + 1) + 2) / (12 * (d.p : ℤ))) +
              d.α ^ (2 * (r.1 - d.n + 1) + 2) % (12 * (d.p : ℤ)) :=
          (Int.mul_ediv_add_emod _ _).symm
        generalize d.α ^ (2 * (r.1 - d.n + 1) + 2) / (12 * (d.p : ℤ)) = q,
          d.α ^ (2 * (r.1 - d.n + 1) + 2) % (12 * (d.p : ℤ)) = rem at hX ⊢
        rw [hX]
        split_ifs <;> first | omega | ring
      · split_ifs <;> omega

private lemma matDivModExplicit_eq_mul (d : PrimeData) :
    matDivModExplicit d.p d.n (d.p - 2) d.α d.β = d.matDiv * (1 + matU d)ᵀ := by
  let P : Matrix (Fin (d.p - 2)) (Fin (d.p - 2)) ℤ := d.matDiv * (1 + matU d)ᵀ
  change matDivModExplicit d.p d.n (d.p - 2) d.α d.β = P
  have hmap {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℤ) :
      (X * Y).map (Int.cast : ℤ → ℚ) = X.map (Int.cast : ℤ → ℚ) * Y.map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [Matrix.mul_apply]
  have hdivT : d.matA.map (Int.cast : ℤ → ℚ) * d.matB = (d.matDivᵀ).map (Int.cast : ℤ → ℚ) := by
    have ht := congrArg Matrix.transpose d.matDiv_map_ratCast
    rw [Matrix.transpose_transpose] at ht
    exact ht.symm.trans (by ext i j; rfl)
  have hQ : (matAMod d.p d.n (d.p - 2) d.α d.β * matBNum d.p d.n (d.p - 2) d.α).map
      (Int.cast : ℤ → ℚ) =
      (12 * (d.p : ℚ)) • (((1 + matU d) * d.matDivᵀ).map (Int.cast : ℤ → ℚ)) := by
    rw [hmap, ← one_add_matU_mul_matA d, hmap, matBNum_map_ratCast d, mul_smul_comm, mul_assoc,
      hdivT, ← hmap]
  ext r c
  rw [matDivModExplicit, Matrix.of_apply]
  have hrc := congrFun (congrFun hQ c) r
  have htr : ((1 + matU d) * d.matDivᵀ) c r = P r c := by
    dsimp only [P]
    rw [← Matrix.transpose_apply (d.matDiv * (1 + matU d)ᵀ) c r, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, htr, smul_eq_mul] at hrc
  have hZ : (matAMod d.p d.n (d.p - 2) d.α d.β * matBNum d.p d.n (d.p - 2) d.α) c r =
      (12 * (d.p : ℤ)) * P r c := by exact_mod_cast hrc
  rw [hZ, Int.mul_ediv_cancel_left _ (by have := d.hp5; omega)]

/-- Column-space equality between `d.matDiv` and `matDivModExplicit`. -/
theorem range_matDiv_eq (d : PrimeData) :
    LinearMap.range d.matDiv.mulVecLin =
      LinearMap.range (matDivModExplicit d.p d.n (d.p - 2) d.α d.β).mulVecLin := by
  have h1 := matDivModExplicit_eq_mul d
  have h2 : d.matDiv = matDivModExplicit d.p d.n (d.p - 2) d.α d.β * (1 - matU d)ᵀ := by
    rw [h1, mul_assoc, ← Matrix.transpose_mul, (one_add_matU_mul_one_sub_matU d).2,
      Matrix.transpose_one, mul_one]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨(1 - matU d)ᵀ *ᵥ v, by
      change matDivModExplicit d.p d.n (d.p - 2) d.α d.β *ᵥ ((1 - matU d)ᵀ *ᵥ v) = d.matDiv *ᵥ v
      rw [mulVec_mulVec, ← h2]⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨(1 + matU d)ᵀ *ᵥ v, by
      change d.matDiv *ᵥ ((1 + matU d)ᵀ *ᵥ v) = matDivModExplicit d.p d.n (d.p - 2) d.α d.β *ᵥ v
      rw [mulVec_mulVec, ← h1]⟩

private lemma det_matAInftySimple (d : PrimeData) :
    (matAInftySimpleExplicit d.p d.n (d.n - 1) d.α).det = (d.p : ℤ) := by
  let S := matAInftySimpleExplicit d.p d.n (d.n - 1) d.α
  have hup : Sᵀ.IsUpperTriangular := by
    intro r c hcr
    change S c r = 0
    dsimp only [S, matAInftySimpleExplicit]; rw [Matrix.of_apply]
    have hlt : c.1 < r.1 := hcr
    have hc_lt : c.1 < (d.n - 1) - 1 := by have := r.isLt; omega
    split_ifs with h1 h2 h3 h4 <;> omega
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]
  let kLast : Fin (d.n - 1) := ⟨d.n - 2, by have := d.two_le_n; omega⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ kLast)]
  have hm1 : (d.n - 1) - 1 = d.n - 2 := by omega
  have hlast : Sᵀ kLast kLast = (d.p : ℤ) := by
    change S kLast kLast = (d.p : ℤ); simp [S, matAInftySimpleExplicit, kLast, hm1]
  have hrest : (∏ k ∈ Finset.univ.erase kLast, Sᵀ k k) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hne : k ≠ kLast := (Finset.mem_erase.mp hk).1
    have hlt : k.1 < (d.n - 1) - 1 := by
      have : k.1 ≠ d.n - 2 := fun h ↦ hne (Fin.ext h)
      have := k.isLt; omega
    change S k k = 1; simp [S, matAInftySimpleExplicit, hlt]
  rw [hlast, hrest, mul_one]

private lemma p_dvd_matAInfty_rel (d : PrimeData) (k : Fin (d.n - 1)) :
    let S := matAInftySimpleExplicit d.p d.n (d.n - 1) d.α
    let kLast : Fin (d.n - 1) := ⟨d.n - 2, by have := d.two_le_n; omega⟩
    (d.p : ℤ) ∣
      d.matAInfty kLast k - ∑ j ∈ Finset.univ.erase kLast, S kLast j * d.matAInfty j k := by
  intro S kLast
  obtain ⟨hp_dvd, -, -⟩ := (d.X1Congruences_def _ _).mp (d.unitI_X1Congruences k)
  have hsum0 := d.sum_unitIe k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.lastIdx)] at hsum0 hp_dvd
  have herase_eq (f : Fin d.n → ℤ) :
      (∑ i ∈ Finset.univ.erase d.lastIdx, f i) =
        ∑ j : Fin (d.n - 1), f ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩ := by
    symm
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, j.isLt.trans_le (Nat.sub_le d.n 1)⟩)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastIdx] at hv; dsimp at hv; omega,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨⟨b.1, by
        have hne : b ≠ d.lastIdx := (Finset.mem_erase.mp hb).1
        have : b.1 ≠ d.n - 1 := fun h ↦ hne (Fin.ext (by rw [val_lastIdx]; exact h))
        have := b.isLt; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hs1 := herase_eq (d.unitIe k)
  have hs2 := herase_eq (fun x : Fin d.n ↦ d.unitIe k x * d.α ^ (2 * (x : ℕ)))
  dsimp only at hs1 hs2
  rw [hs1] at hsum0
  rw [hs2] at hp_dvd
  let col : Fin (d.n - 1) → ℤ := fun j ↦ d.matAInfty j k
  have hlast_e : d.unitIe k d.lastIdx = -∑ j : Fin (d.n - 1), col j := by
    simp only [← d.matAInfty_apply] at hsum0; dsimp only [col]; linarith
  simp only [← d.matAInfty_apply] at hp_dvd
  rw [hlast_e, val_lastIdx] at hp_dvd
  have hz0 : ((∑ j : Fin (d.n - 1),
      d.matAInfty j k * (d.α ^ (2 * j.1) - d.α ^ (2 * (d.n - 1))) : ℤ) : ZMod d.p) = 0 := by
    have h1 : (-∑ j : Fin (d.n - 1), col j) * d.α ^ (2 * (d.n - 1)) +
        ∑ j : Fin (d.n - 1), col j * d.α ^ (2 * j.1) =
        ∑ j : Fin (d.n - 1), col j * (d.α ^ (2 * j.1) - d.α ^ (2 * (d.n - 1))) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [col] at h1
    rw [← h1]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_dvd
  let denZ : ℤ := d.α ^ (2 * (d.n - 2)) - d.α ^ (2 * (d.n - 1))
  let den : ZMod d.p := (denZ : ZMod d.p)
  have hden_ne : den ≠ 0 := by
    have hexp : 2 * (d.n - 1) = 2 * (d.n - 2) + 2 := by have := d.two_le_n; omega
    have hfac : den = (d.α : ZMod d.p) ^ (2 * (d.n - 2)) * (1 - (d.α : ZMod d.p) ^ 2) := by
      dsimp [den, denZ]; push_cast; rw [hexp, pow_add]; ring
    rw [hfac]
    refine mul_ne_zero (pow_ne_zero _ d.alpha_zmod_ne_zero) (fun h0 ↦ ?_)
    have heq : (d.α : ZMod d.p) ^ 2 = (d.α : ZMod d.p) ^ 0 := by
      rw [pow_zero]; exact (sub_eq_zero.mp h0).symm
    have := d.hα.injOn_pow (Finset.mem_range.mpr (by have := d.hp5; omega))
      (Finset.mem_range.mpr (by have := d.hp5; omega)) heq
    omega
  have hfermat : den ^ (d.p - 2) * den = 1 := by
    calc den ^ (d.p - 2) * den = den ^ ((d.p - 2) + 1) := (pow_succ den (d.p - 2)).symm
      _ = den ^ (d.p - 1) := by rw [show d.p - 2 + 1 = d.p - 1 by have := d.hp5; omega]
      _ = 1 := ZMod.pow_card_sub_one_eq_one hden_ne
  have hS_entry (j : Fin (d.n - 1)) (hj : j ∈ Finset.univ.erase kLast) :
      (S kLast j : ZMod d.p) * den =
        ((d.α ^ (2 * (d.n - 1)) - d.α ^ (2 * j.1) : ℤ) : ZMod d.p) := by
    have hlt : j.1 < (d.n - 1) - 1 := by
      have hne : j ≠ kLast := (Finset.mem_erase.mp hj).1
      have : j.1 ≠ d.n - 2 := fun h ↦ hne (Fin.ext h)
      have := j.isLt; omega
    have hj_ne : kLast.1 ≠ j.1 := by dsimp [kLast]; omega
    have hj_last : kLast.1 = (d.n - 1) - 1 := by dsimp [kLast]; have := d.two_le_n; omega
    have hSj : S kLast j =
        ((d.α ^ (2 * (d.n - 1)) - d.α ^ (2 * j.1)) * denZ ^ (d.p - 2)) % (d.p : ℤ) := by
      dsimp only [S, matAInftySimpleExplicit, denZ]
      rw [Matrix.of_apply, ite_eq_left hlt, ite_eq_right hj_ne, ite_eq_left hj_last]
    have hmod : (S kLast j : ZMod d.p) =
        (((d.α ^ (2 * (d.n - 1)) - d.α ^ (2 * j.1)) * denZ ^ (d.p - 2) : ℤ) : ZMod d.p) := by
      rw [hSj, ZMod.intCast_eq_intCast_iff]; exact Int.mod_modEq _ _
    rw [hmod, Int.cast_mul, Int.cast_pow, show (denZ : ZMod d.p) = den from rfl, mul_assoc,
      hfermat, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kLast)] at hz0
  push_cast at hz0
  have hprod0 : (((d.matAInfty kLast k -
      ∑ j ∈ Finset.univ.erase kLast, S kLast j * d.matAInfty j k : ℤ) : ZMod d.p)) * den = 0 := by
    push_cast; rw [sub_mul, Finset.sum_mul]
    have hsum_eq : (∑ j ∈ Finset.univ.erase kLast,
        (S kLast j : ZMod d.p) * (d.matAInfty j k : ZMod d.p) * den) =
        -∑ j ∈ Finset.univ.erase kLast,
          (d.matAInfty j k : ZMod d.p) * ((d.α : ZMod d.p) ^ (2 * j.1) -
            (d.α : ZMod d.p) ^ (2 * (d.n - 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hs := hS_entry j hj; push_cast at hs
      calc (S kLast j : ZMod d.p) * (d.matAInfty j k : ZMod d.p) * den
          = (d.matAInfty j k : ZMod d.p) * ((S kLast j : ZMod d.p) * den) := by ring
        _ = -((d.matAInfty j k : ZMod d.p) * ((d.α : ZMod d.p) ^ (2 * j.1) -
              (d.α : ZMod d.p) ^ (2 * (d.n - 1)))) := by rw [hs]; ring
    rw [hsum_eq]
    have hd : den = (d.α : ZMod d.p) ^ (2 * kLast.1) - (d.α : ZMod d.p) ^ (2 * (d.n - 1)) := by
      dsimp [den, denZ, kLast]; push_cast; rfl
    rw [hd]; linear_combination hz0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hprod0).resolve_right hden_ne)

/-- Column-space equality between `d.matDivInfty` and `matDivInftyExplicit`. -/
theorem range_matDivInfty_eq (d : PrimeData) :
    LinearMap.range d.matDivInfty.mulVecLin =
      LinearMap.range (matDivInftyExplicit d.p d.n (d.n - 1) d.α).mulVecLin := by
  let S := matAInftySimpleExplicit d.p d.n (d.n - 1) d.α
  let kLast : Fin (d.n - 1) := ⟨d.n - 2, by have := d.two_le_n; omega⟩
  have hm1 : (d.n - 1) - 1 = d.n - 2 := by omega
  let T : Matrix (Fin (d.n - 1)) (Fin (d.n - 1)) ℤ :=
    Matrix.of fun j k ↦
      if j.1 < d.n - 2 then d.matAInfty j k
      else (d.matAInfty kLast k - ∑ l ∈ Finset.univ.erase kLast, S kLast l * d.matAInfty l k) /
        (d.p : ℤ)
  have hST : S * T = d.matAInfty := by
    ext j k; rw [Matrix.mul_apply]
    by_cases hj : j.1 < d.n - 2
    · rw [Finset.sum_eq_single j]
      · have hSj : S j j = 1 := by simp [S, matAInftySimpleExplicit, hm1, hj]
        simp [T, hj, hSj]
      · intro l _ hlj
        have hS0 : S j l = 0 := by
          have : j.1 ≠ l.1 := fun h ↦ hlj (Fin.ext h).symm
          dsimp [S, matAInftySimpleExplicit]; split_ifs <;> omega
        rw [hS0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · have hjeq : j = kLast := Fin.ext (by dsimp [kLast]; have := j.isLt; omega)
      subst hjeq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kLast)]
      have hSl : S kLast kLast = (d.p : ℤ) := by simp [S, matAInftySimpleExplicit, kLast, hm1]
      have hTl : T kLast k =
          (d.matAInfty kLast k - ∑ l ∈ Finset.univ.erase kLast, S kLast l * d.matAInfty l k) /
            (d.p : ℤ) := by simp [T, kLast]
      have hrest : (∑ l ∈ Finset.univ.erase kLast, S kLast l * T l k) =
          ∑ l ∈ Finset.univ.erase kLast, S kLast l * d.matAInfty l k := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlt : l.1 < d.n - 2 := by
          have hne : l ≠ kLast := (Finset.mem_erase.mp hl).1
          have : l.1 ≠ d.n - 2 := fun h ↦ hne (Fin.ext h)
          have := l.isLt; omega
        simp [T, hlt]
      rw [hSl, hTl, hrest, Int.mul_ediv_cancel' (p_dvd_matAInfty_rel d k)]; ring
  have hT_det : T.det = 1 := by
    have hd := congrArg Matrix.det hST
    rw [Matrix.det_mul, det_matAInftySimple d, d.det_matAInfty] at hd
    exact mul_left_cancel₀ (by have := d.hp5; omega : (d.p : ℤ) ≠ 0)
      (hd.trans (mul_one (d.p : ℤ)).symm)
  have huT : IsUnit T.det := by rw [hT_det]; exact isUnit_one
  have hS_eq : S = d.matAInfty * T⁻¹ := by
    rw [← hST, mul_assoc, Matrix.mul_nonsing_inv T huT, mul_one]
  have hBnum : (matBInftyNum d.p d.n (d.n - 1) d.α).map (Int.cast : ℤ → ℚ) =
      (12 * (d.p : ℚ)) • d.matBInfty := by
    ext r j
    simp only [matBInftyNum, d.matBInfty_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Int.cast_sub]
    have h1 := bernANum_eq d (⟨r.1, by omega⟩ + ⟨j.1, by omega⟩)
    have h2 := bernANum_eq d (⟨r.1, by omega⟩ + d.lastIdx)
    rw [Fin.val_add, bernANum_mod] at h1 h2; rw [val_lastIdx] at h2; rw [h1, h2]; ring
  have hmap (X Y : Matrix (Fin (d.n - 1)) (Fin (d.n - 1)) ℤ) :
      (X * Y).map (Int.cast : ℤ → ℚ) = X.map (Int.cast : ℤ → ℚ) * Y.map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [Matrix.mul_apply]
  have hQ : (matBInftyNum d.p d.n (d.n - 1) d.α * S).map (Int.cast : ℤ → ℚ) =
      (12 * (d.p : ℚ)) • ((d.matDivInfty * T⁻¹).map (Int.cast : ℤ → ℚ)) := by
    rw [hmap, hBnum, hS_eq, hmap, smul_mul_assoc, ← mul_assoc, ← d.matDivInfty_map_ratCast, ← hmap]
  have hM_eq : matDivInftyExplicit d.p d.n (d.n - 1) d.α = d.matDivInfty * T⁻¹ := by
    ext r k; rw [matDivInftyExplicit, Matrix.of_apply]
    have hrk := congrFun (congrFun hQ r) k
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hrk
    have hZ : (matBInftyNum d.p d.n (d.n - 1) d.α * S) r k =
        (12 * (d.p : ℤ)) * (d.matDivInfty * T⁻¹) r k := by exact_mod_cast hrk
    rw [hZ, Int.mul_ediv_cancel_left _ (by have := d.hp5; omega)]
  have hM_inv : d.matDivInfty = matDivInftyExplicit d.p d.n (d.n - 1) d.α * T := by
    rw [hM_eq, mul_assoc, Matrix.nonsing_inv_mul T huT, mul_one]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨T *ᵥ v, by
      change matDivInftyExplicit d.p d.n (d.n - 1) d.α *ᵥ (T *ᵥ v) = d.matDivInfty *ᵥ v
      rw [mulVec_mulVec, ← hM_inv]⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨T⁻¹ *ᵥ v, by
      change d.matDivInfty *ᵥ (T⁻¹ *ᵥ v) = matDivInftyExplicit d.p d.n (d.n - 1) d.α *ᵥ v
      rw [mulVec_mulVec, ← hM_eq]⟩

/-! ### 3. Transparent Cokernel Presentation of `C_1 d` and Coordinate Evaluation -/

private noncomputable def cuspBaseComp (d : PrimeData) : X1Cusp d.p := d.cuspOrbitQ d.lastIdx

private noncomputable def cuspRestComp (d : PrimeData) (r : Fin (d.p - 2)) : X1Cusp d.p :=
  if hr : r.1 < d.n then d.cuspOrbitP ⟨r.1, hr⟩
  else d.cuspOrbitQ ⟨r.1 - d.n, by have := r.isLt; have := d.two_mul_n; have := d.hp5; omega⟩

private lemma cuspBaseComp_cuspRestComp_injective (d : PrimeData) :
    Function.Injective (Sum.elim (fun _ : Unit ↦ cuspBaseComp d) (cuspRestComp d)) := by
  rintro (⟨⟩ | r₁) (⟨⟩ | r₂) h
  · rfl
  · dsimp [cuspBaseComp, cuspRestComp] at h; split_ifs at h
    · exact absurd h.symm (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · have hv := congrArg Fin.val (d.cuspOrbitQ_injective h).symm
      rw [val_lastIdx] at hv; dsimp at hv
      have := r₂.isLt; have := d.n_pos; have := d.two_mul_n; have := d.hp5; omega
  · dsimp [cuspBaseComp, cuspRestComp] at h; split_ifs at h
    · exact absurd h (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · have hv := congrArg Fin.val (d.cuspOrbitQ_injective h)
      rw [val_lastIdx] at hv; dsimp at hv
      have := r₁.isLt; have := d.n_pos; have := d.two_mul_n; have := d.hp5; omega
  · dsimp [cuspRestComp] at h; split_ifs at h
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (d.cuspOrbitP_injective h)))
    · exact absurd h (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · exact absurd h.symm (d.cuspOrbitP_ne_cuspOrbitQ _ _)
    · exact congrArg Sum.inr (Fin.ext (by
        have := congrArg Fin.val (d.cuspOrbitQ_injective h); dsimp at this; omega))

private lemma cuspBaseComp_cuspRestComp_surjective (d : PrimeData) :
    Function.Surjective (Sum.elim (fun _ : Unit ↦ cuspBaseComp d) (cuspRestComp d)) := by
  intro C; rcases d.cuspOrbit_Gamma1_eq_P_or_Q C with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨Sum.inr ⟨i.1, by have := d.two_mul_n; omega⟩, by simp [cuspRestComp, i.isLt]⟩
  · by_cases hj : j.1 = d.n - 1
    · have hjeq : j = d.lastIdx := Fin.ext (by simpa using hj)
      exact ⟨Sum.inl (), by simp [cuspBaseComp, hjeq]⟩
    · exact ⟨Sum.inr ⟨d.n + j.1, by have := d.two_mul_n; omega⟩, by
        simp [cuspRestComp, show ¬ d.n + j.1 < d.n from by omega]⟩

private lemma coeff_div_basisUnits_eq_matDiv_comp (d : PrimeData) (r c : Fin (d.p - 2)) :
    WeilDivisor.coeff ((ModularForm.modularUnitDivisorHom (CongruenceSubgroup.Gamma1 d.p)
        (Additive.ofMul (d.basisUnits c)) : Div_c d) : WeilDivisor (X1 d.p))
        (ofCusp (cuspRestComp d r)) = d.matDiv r c := by
  apply Rat.intCast_injective
  have h2n := d.two_mul_n; have hn2 := d.two_le_n
  let idxLast : Fin (d.p - 2) := ⟨d.n - 1, by omega⟩
  let idxTop : Fin (d.p - 2) := ⟨d.p - 3, by omega⟩
  have hsum : ∑ k : Fin (d.p - 2), (d.matA c k : ℚ) * d.matB k r =
      if c.1 < d.n - 1 then
        d.matB c r - (d.α : ℚ) ^ (2 * c.1 + 2) * d.matB idxLast r +
          (d.p : ℚ) * ((d.α : ℚ) ^ (2 * c.1 + 2) - 1) * d.matB idxTop r
      else if c.1 = d.n - 1 then
        (d.p : ℚ) * d.matB idxLast r - (d.β : ℚ) * d.p * d.matB idxTop r
      else if c.1 < d.p - 3 then
        d.matB c r + (-((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2)) +
          (d.p : ℚ) * d.β * ((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2) - 1)) * d.matB idxTop r
      else 12 * (d.p : ℚ) * d.matB idxTop r := by
    split_ifs with hc1 hc2 hc3
    · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
          (if k = c then 1 else 0) + (if k = idxLast then -((d.α : ℚ) ^ (2 * c.1 + 2)) else 0) +
            (if k = idxTop then (d.p : ℚ) * ((d.α : ℚ) ^ (2 * c.1 + 2) - 1) else 0) := by
        simp only [d.matA_def, Matrix.of_apply, hc1, ↓reduceIte, Fin.ext_iff, idxLast, idxTop]
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      simp only [hrow, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; ring
    · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
          (if k = idxLast then (d.p : ℚ) else 0) +
            (if k = idxTop then -(d.β : ℚ) * d.p else 0) := by
        simp only [d.matA_def, Matrix.of_apply, hc2, lt_self_iff_false, ↓reduceIte, Fin.ext_iff,
          idxLast, idxTop]
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      simp only [hrow, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; ring
    · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
          (if k = c then 1 else 0) + (if k = idxTop then -((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2)) +
            (d.p : ℚ) * d.β * ((d.α : ℚ) ^ (2 * (c.1 - d.n + 1) + 2) - 1) else 0) := by
        simp only [d.matA_def, Matrix.of_apply, hc1, hc2, hc3, ↓reduceIte, Fin.ext_iff, idxTop]
        split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
      simp only [hrow, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; ring
    · have hrow (k : Fin (d.p - 2)) : (d.matA c k : ℚ) =
          if k = idxTop then 12 * (d.p : ℚ) else 0 := by
        simp only [d.matA_def, Matrix.of_apply, hc1, hc2, hc3, ↓reduceIte, Fin.ext_iff, idxTop]
        split_ifs <;> push_cast <;> ring
      simp only [hrow, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmat : (d.matDiv r c : ℚ) = ∑ k : Fin (d.p - 2), (d.matA c k : ℚ) * d.matB k r := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin (d.p - 2)) (Fin (d.p - 2)) ℚ ↦
      M r c) d.matDiv_map_ratCast
  rw [hmat, hsum]
  have hidL : idxLast.1 < d.n := by dsimp [idxLast]; omega
  have hidT : ¬ idxTop.1 < d.n := by dsimp [idxTop]; omega
  have hidTeq : (⟨idxTop.1 - d.n + 1, by omega⟩ : Fin d.n) = d.lastIdx :=
    Fin.ext (by dsimp [idxTop]; rw [val_lastIdx]; omega)
  have hidLeq : (⟨idxLast.1, hidL⟩ : Fin d.n) = d.lastIdx :=
    Fin.ext (by simp [idxLast, val_lastIdx])
  have hB_ll {k s : Fin (d.p - 2)} (hk : k.1 < d.n) (hs : s.1 < d.n) :
      d.matB k s = d.bernA (⟨k.1, hk⟩ + ⟨s.1, hs⟩) := by
    simp only [d.matB_def, Matrix.of_apply, hk, hs, ↓reduceDIte]
  have hB_lg {k s : Fin (d.p - 2)} (hk : k.1 < d.n) (hs : ¬ s.1 < d.n) : d.matB k s = 1 / 12 := by
    simp only [d.matB_def, Matrix.of_apply, hk, hs, ↓reduceDIte]
  have hB_gl {k s : Fin (d.p - 2)} (hk : ¬ k.1 < d.n) (hs : s.1 < d.n) : d.matB k s = 1 / 12 := by
    simp only [d.matB_def, Matrix.of_apply, hk, hs, ↓reduceDIte, ↓reduceIte]
  have hB_gg {k s : Fin (d.p - 2)} (hk : ¬ k.1 < d.n) (hs : ¬ s.1 < d.n) :
      d.matB k s = d.bernA (⟨k.1 - d.n + 1, by omega⟩ + ⟨s.1 - d.n, by omega⟩) := by
    simp only [d.matB_def, Matrix.of_apply, hk, hs, ↓reduceDIte, ↓reduceIte]
  by_cases hr : r.1 < d.n <;>
    simp only [cuspRestComp, hr, ↓reduceDIte, ← d.pointP_def, ← d.pointQ_def]
  · by_cases hc : c.1 < d.n
    · rw [d.basisUnits_lt hc, d.coeff_div_unitG_P]
      by_cases hc1 : c.1 < d.n - 1
      · simp only [hc1, ↓reduceIte]
        rw [hB_ll hc hr, hB_ll hidL hr, hB_gl hidT hr, hidLeq,
          add_comm (⟨c.1, hc⟩ : Fin d.n), add_comm d.lastIdx]; ring
      · have hc2 : c.1 = d.n - 1 := by omega
        simp only [hc2, lt_self_iff_false, ↓reduceIte]
        rw [hB_ll hidL hr, hB_gl hidT hr, hidLeq, add_comm d.lastIdx]; ring
    · rw [d.basisUnits_ge hc, d.coeff_div_unitH_P]
      have h1 : ¬ c.1 < d.n - 1 := by omega
      have h2 : c.1 ≠ d.n - 1 := by omega
      by_cases hc3 : c.1 < d.p - 3
      · have hlt : (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hlt, ↓reduceIte]; rw [hB_gl hc hr, hB_gl hidT hr]; ring
      · have hge : ¬ (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hge, ↓reduceIte]; rw [hB_gl hidT hr]; ring
  · by_cases hc : c.1 < d.n
    · rw [d.basisUnits_lt hc, d.coeff_div_unitG_Q]
      by_cases hc1 : c.1 < d.n - 1
      · simp only [hc1, ↓reduceIte]
        rw [hB_lg hc hr, hB_lg hidL hr, hB_gg hidT hr, hidTeq, add_comm d.lastIdx]; ring
      · have hc2 : c.1 = d.n - 1 := by omega
        simp only [hc2, lt_self_iff_false, ↓reduceIte]
        rw [hB_lg hidL hr, hB_gg hidT hr, hidTeq, add_comm d.lastIdx]; ring
    · rw [d.basisUnits_ge hc, d.coeff_div_unitH_Q]
      have h1 : ¬ c.1 < d.n - 1 := by omega
      have h2 : c.1 ≠ d.n - 1 := by omega
      by_cases hc3 : c.1 < d.p - 3
      · have hlt : (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hlt, ↓reduceIte]
        rw [hB_gg hc hr, hB_gg hidT hr, hidTeq, add_comm d.lastIdx,
          add_comm (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n)]
      · have hge : ¬ (⟨c.1 - d.n + 1, by omega⟩ : Fin d.n).1 < d.n - 1 := by simp; omega
        simp only [h1, h2, hc3, hge, ↓reduceIte]
        rw [hB_gg hidT hr, hidTeq, add_comm d.lastIdx]

private noncomputable def divCEquivFunComp (d : PrimeData) :
    Div_c d ≃ₗ[ℤ] (Fin (d.p - 2) → ℤ) :=
  CongruenceSubgroup.cuspidalDivisorsEquivFun (H := CongruenceSubgroup.Gamma1 d.p)
    (cuspBaseComp_cuspRestComp_injective d) (cuspBaseComp_cuspRestComp_surjective d)

private lemma principalDiv_c_map_eq (d : PrimeData) :
    (principalDiv_c d).map (divCEquivFunComp d).toAddMonoidHom =
      (LinearMap.range d.matDiv.mulVecLin).toAddSubgroup := by
  have heval (v : Fin (d.p - 2) → ℤ) :
      divCEquivFunComp d (CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits v) =
        d.matDiv *ᵥ v := by
    rw [CongruenceSubgroup.cuspidalDivisorsMap_apply, map_sum]; ext r
    simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [divCEquivFunComp, CongruenceSubgroup.cuspidalDivisorsEquivFun_apply,
      coeff_div_basisUnits_eq_matDiv_comp d, mul_comm]
  ext w; rw [← d.principalDiv_c_eq_range_basisUnits]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (heval v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨CongruenceSubgroup.cuspidalDivisorsMap d.basisUnits v, ⟨v, rfl⟩, heval v⟩

/-- Cokernel presentation `C_1 d ≃+ ((Fin (d.p - 2) → ℤ) ⧸ range d.matDiv.mulVecLin)`
(using `CongruenceSubgroup.takagi_cuspidalClassNumber_Gamma1_prime`). -/
noncomputable def C_1_equiv_coker (d : PrimeData) :
    C_1 d ≃+
      ((Fin (d.p - 2) → ℤ) ⧸ (LinearMap.range d.matDiv.mulVecLin).toAddSubgroup) :=
  let φ : C_1 d →+ ((Fin (d.p - 2) → ℤ) ⧸ (LinearMap.range d.matDiv.mulVecLin).toAddSubgroup) :=
    QuotientAddGroup.lift (principalDiv_c d)
      ((QuotientAddGroup.mk' (LinearMap.range d.matDiv.mulVecLin).toAddSubgroup).comp
        (divCEquivFunComp d).toAddMonoidHom)
      fun D hD ↦ (QuotientAddGroup.eq_zero_iff _).mpr (principalDiv_c_map_eq d ▸ ⟨D, hD, rfl⟩)
  AddEquiv.ofBijective φ ⟨by
    rw [injective_iff_map_eq_zero]; intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H D =>
      have hw : divCEquivFunComp d D ∈ (LinearMap.range d.matDiv.mulVecLin).toAddSubgroup :=
        (QuotientAddGroup.eq_zero_iff _).mp hx
      obtain ⟨D', hD', hEq⟩ := (principalDiv_c_map_eq d).symm ▸ hw
      have hDD' : D' = D := (divCEquivFunComp d).injective hEq
      subst hDD'; exact (QuotientAddGroup.eq_zero_iff D').mpr hD',
    fun y ↦ QuotientAddGroup.induction_on y fun w ↦
      ⟨QuotientAddGroup.mk ((divCEquivFunComp d).symm w), by
        change QuotientAddGroup.mk (divCEquivFunComp d ((divCEquivFunComp d).symm w)) =
          QuotientAddGroup.mk w
        rw [(divCEquivFunComp d).apply_symm_apply]⟩⟩

@[simp]
theorem C_1_equiv_coker_symm_mk_divisorD (d : PrimeData) :
    d.C_1_equiv_coker.symm (QuotientAddGroup.mk (vecD d.n (d.p - 2))) =
      QuotientAddGroup.mk d.divisorD := by
  apply d.C_1_equiv_coker.injective
  rw [d.C_1_equiv_coker.apply_symm_apply]
  change QuotientAddGroup.mk (vecD d.n (d.p - 2)) =
    QuotientAddGroup.mk (divCEquivFunComp d d.divisorD)
  congr 1; ext r
  rw [divCEquivFunComp, CongruenceSubgroup.cuspidalDivisorsEquivFun_apply, d.divisorD_coe]
  by_cases hr : r.1 < d.n
  · simp only [cuspRestComp, hr, ↓reduceDIte, ← d.pointP_def, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ _ 0), sub_zero, vecD,
      show r.1 ≠ d.n by omega]
    by_cases hr0 : r.1 = 0
    · have h0 : (⟨r.1, hr⟩ : Fin d.n) = 0 := Fin.ext hr0
      rw [h0, WeilDivisor.coeff_ofPoint_self]; simp [hr0]
    · have hne : d.pointP ⟨r.1, hr⟩ ≠ d.pointP 0 := fun h ↦
        hr0 (congrArg Fin.val (d.pointP_injective h))
      simp [hr0, WeilDivisor.coeff_ofPoint_of_ne hne]
  · simp only [cuspRestComp, hr, ↓reduceDIte, ← d.pointQ_def, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ 0 _).symm, zero_sub, vecD,
      show r.1 ≠ 0 by have := d.two_le_n; omega, ↓reduceIte]
    by_cases hrn : r.1 = d.n
    · have h0 : (⟨r.1 - d.n, by have := r.isLt; have := d.two_mul_n; have := d.hp5; omega⟩ :
          Fin d.n) = 0 := Fin.ext (by dsimp; omega)
      rw [h0, WeilDivisor.coeff_ofPoint_self]; simp [hrn]
    · have hne : d.pointQ ⟨r.1 - d.n,
          by have := r.isLt; have := d.two_mul_n; have := d.hp5; omega⟩ ≠ d.pointQ 0 := fun h ↦ by
        have hv := congrArg Fin.val (d.pointQ_injective h); dsimp at hv; omega
      simp [hrn, WeilDivisor.coeff_ofPoint_of_ne hne]

@[simp]
theorem C_1_equiv_coker_symm_mk_divisorDPrime (d : PrimeData) :
    d.C_1_equiv_coker.symm (QuotientAddGroup.mk (vecDp d.n (d.p - 2))) =
      QuotientAddGroup.mk d.divisorDPrime.1 := by
  apply d.C_1_equiv_coker.injective
  rw [d.C_1_equiv_coker.apply_symm_apply]
  change QuotientAddGroup.mk (vecDp d.n (d.p - 2)) =
    QuotientAddGroup.mk (divCEquivFunComp d d.divisorDPrime.1)
  congr 1; ext r
  rw [divCEquivFunComp, CongruenceSubgroup.cuspidalDivisorsEquivFun_apply, d.divisorDPrime_coe]
  by_cases hr : r.1 < d.n
  · simp only [cuspRestComp, hr, ↓reduceDIte, ← d.pointP_def, WeilDivisor.coeff_sub, vecDp]
    by_cases hr0 : r.1 = 0
    · have h0 : (⟨r.1, hr⟩ : Fin d.n) = 0 := Fin.ext hr0
      have hneL : d.pointP 0 ≠ d.pointP d.lastIdx := fun h ↦ by
        have hv := congrArg Fin.val (d.pointP_injective h)
        rw [val_lastIdx] at hv; dsimp at hv; have := d.two_le_n; omega
      rw [h0, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hneL]; simp [hr0]
    · have hne0 : d.pointP ⟨r.1, hr⟩ ≠ d.pointP 0 := fun h ↦
        hr0 (congrArg Fin.val (d.pointP_injective h))
      by_cases hrL : r.1 = d.n - 1
      · have hL : (⟨r.1, hr⟩ : Fin d.n) = d.lastIdx := Fin.ext (by rw [val_lastIdx]; exact hrL)
        rw [WeilDivisor.coeff_ofPoint_of_ne hne0, hL, WeilDivisor.coeff_ofPoint_self]
        simp only [hr0, ↓reduceIte]
        simp only [hrL, ↓reduceIte]; ring
      · have hneL : d.pointP ⟨r.1, hr⟩ ≠ d.pointP d.lastIdx := fun h ↦ by
          have hv := congrArg Fin.val (d.pointP_injective h); rw [val_lastIdx] at hv; exact hrL hv
        simp [hr0, hrL, WeilDivisor.coeff_ofPoint_of_ne hne0,
          WeilDivisor.coeff_ofPoint_of_ne hneL]
  · have hn_pos := d.n_pos
    simp only [cuspRestComp, hr, ↓reduceDIte, ← d.pointQ_def, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ 0 _).symm,
      WeilDivisor.coeff_ofPoint_of_ne (d.pointP_ne_pointQ d.lastIdx _).symm, sub_self, vecDp,
      show r.1 ≠ 0 by omega, show r.1 ≠ d.n - 1 by omega, ↓reduceIte]

@[simp]
theorem C_1_infty_equiv_coker_symm_mk_divisorDPrime (d : PrimeData) :
    d.C_1_infty_equiv_coker.symm (QuotientAddGroup.mk (vecDpInfty (d.n - 1))) =
      QuotientAddGroup.mk d.divisorDPrime := by
  apply d.C_1_infty_equiv_coker.injective
  rw [d.C_1_infty_equiv_coker.apply_symm_apply, d.C_1_infty_equiv_coker_mk]
  congr 1; ext r
  rw [d.divCInftyEquivFun_apply, d.divisorDPrime_coe, WeilDivisor.coeff_sub]
  have hneL : d.pointP ⟨r.1, r.isLt.trans_le (Nat.sub_le d.n 1)⟩ ≠ d.pointP d.lastIdx := fun h ↦ by
    have hv := congrArg Fin.val (d.pointP_injective h)
    rw [val_lastIdx] at hv; dsimp at hv; have := r.isLt; omega
  rw [WeilDivisor.coeff_ofPoint_of_ne hneL, sub_zero]
  by_cases hr0 : r.1 = 0
  · have h0 : (⟨r.1, r.isLt.trans_le (Nat.sub_le d.n 1)⟩ : Fin d.n) = 0 := Fin.ext hr0
    rw [h0, WeilDivisor.coeff_ofPoint_self]
    simp [vecDpInfty, hr0]
  · have hne0 : d.pointP ⟨r.1, r.isLt.trans_le (Nat.sub_le d.n 1)⟩ ≠ d.pointP 0 := fun h ↦
      hr0 (congrArg Fin.val (d.pointP_injective h))
    simp [vecDpInfty, hr0, WeilDivisor.coeff_ofPoint_of_ne hne0]

end PrimeData

end Papers.arxiv_2502_04084
