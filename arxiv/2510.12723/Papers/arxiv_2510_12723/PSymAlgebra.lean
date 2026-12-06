module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.Combinatorics
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import PaperLib.Combinatorics.SymmetricFunction.Bases

/-!
# The Graded Algebra of Polysymmetric Functions

Formalizes `PSym R` in `x_{i, j}` (`i, j : ℕ+`, `deg x_{i, j} = i`), graded submodules
`PSymDeg R n`, generators `HGen`, `EPlusGen`, `EGen`, `PGen`, Adams endomorphisms `adamsHom`,
row embeddings `rowEmbed`, and the power-sum divisor decomposition `evalBlock_PGen_eq_sum_divisors`.

## Source (`psymTM_draft7.tex`)
Sec 1.3 (222-251): `PSym`, `PSymDeg`, `HGen`, `EPlusGen`, `EGen`, `PGen`, `adamsHom`, `evalBlock`,
`evalComp`, `evalType`, `rowEmbed`, `evalBlock_PGen_eq_sum_divisors`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries

/-! ### Weighted degree, row symmetry, `PSym`, and `PSymDeg` -/

/-- Variable weight on `(ℕ+ × ℕ+)` assigning weighted degree `i` to `x_{i, j}`. -/
@[expose] def rowWeight (p : ℕ+ × ℕ+) : ℕ := (p.1 : ℕ)
/-- Weighted degree `∑ i j, i * e (i, j)` of a monomial exponent vector `e`. -/
@[expose] def monoDeg (e : (ℕ+ × ℕ+) →₀ ℕ) : ℕ := e.sum fun p k ↦ (p.1 : ℕ) * k
theorem monoDeg_eq_weight (e : (ℕ+ × ℕ+) →₀ ℕ) :
    monoDeg e = Finsupp.weight rowWeight e := by classical
  simp only [monoDeg, Finsupp.weight_apply, rowWeight]
  exact Finsupp.sum_congr fun _ _ ↦ mul_comm _ _
@[simp] theorem monoDeg_zero : monoDeg 0 = 0 := by simp [monoDeg]
@[simp] theorem monoDeg_single (p : ℕ+ × ℕ+) (k : ℕ) :
    monoDeg (Finsupp.single p k) = (p.1 : ℕ) * k := by
  rw [monoDeg, Finsupp.sum_single_index (mul_zero _)]
@[simp] theorem monoDeg_add (e₁ e₂ : (ℕ+ × ℕ+) →₀ ℕ) :
    monoDeg (e₁ + e₂) = monoDeg e₁ + monoDeg e₂ := by simp only [monoDeg_eq_weight, map_add]
@[simp] theorem monoDeg_smul (c : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    monoDeg (c • e) = c * monoDeg e := by simp only [monoDeg_eq_weight, map_nsmul, smul_eq_mul]
theorem monoDeg_eq_zero_iff {e : (ℕ+ × ℕ+) →₀ ℕ} : monoDeg e = 0 ↔ e = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun p ↦ ?_, fun h ↦ h ▸ monoDeg_zero⟩
  rw [monoDeg, Finsupp.sum, sum_eq_zero_iff] at h; by_cases hp : p ∈ e.support
  exacts [(mul_eq_zero.mp (h p hp)).resolve_left p.1.ne_zero, Finsupp.notMem_support_iff.mp hp]
theorem monoDeg_of_row {i : ℕ+} {e : (ℕ+ × ℕ+) →₀ ℕ} (hrow : ∀ p ∈ e.support, p.1 = i) :
    monoDeg e = (i : ℕ) * e.degree := by
  rw [monoDeg, Finsupp.sum, Finsupp.degree_apply, mul_sum]
  exact sum_congr rfl fun p hp ↦ by rw [hrow p hp]
/-- Permutation of `(ℕ+ × ℕ+)` permuting columns in row `i` by `σ` and fixing other rows. -/
@[expose] def rowPerm (i : ℕ+) (σ : Equiv.Perm ℕ+) : Equiv.Perm (ℕ+ × ℕ+) where
  toFun p := if p.1 = i then (p.1, σ p.2) else p
  invFun p := if p.1 = i then (p.1, σ.symm p.2) else p
  left_inv p := by rcases p with ⟨a, _⟩; by_cases h : a = i <;> simp [h]
  right_inv p := by rcases p with ⟨a, _⟩; by_cases h : a = i <;> simp [h]
@[simp] theorem rowPerm_apply_of_eq (i : ℕ+) (σ : Equiv.Perm ℕ+) {p : ℕ+ × ℕ+} (hp : p.1 = i) :
    rowPerm i σ p = (p.1, σ p.2) := ite_eq_left hp
@[simp] theorem rowPerm_apply_of_ne (i : ℕ+) (σ : Equiv.Perm ℕ+) {p : ℕ+ × ℕ+} (hp : p.1 ≠ i) :
    rowPerm i σ p = p := ite_eq_right hp
@[simp] theorem rowPerm_fst (i : ℕ+) (σ : Equiv.Perm ℕ+) (p : ℕ+ × ℕ+) :
    (rowPerm i σ p).1 = p.1 := by by_cases hp : p.1 = i <;> simp [hp]
@[simp] theorem monoDeg_mapDomain_rowPerm (i : ℕ+) (σ : Equiv.Perm ℕ+)
    (e : (ℕ+ × ℕ+) →₀ ℕ) : monoDeg (Finsupp.mapDomain (rowPerm i σ) e) = monoDeg e := by
  classical
  rw [monoDeg, Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  exact Finsupp.sum_congr fun _ _ ↦ by simp
theorem mapDomain_rowPerm_support (i : ℕ+) (σ : Equiv.Perm ℕ+) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (Finsupp.mapDomain (rowPerm i σ) e).support = e.support.map (rowPerm i σ).toEmbedding := by
  rw [← Equiv.coe_toEmbedding (rowPerm i σ), ← Finsupp.embDomain_eq_mapDomain,
    Finsupp.support_embDomain]
theorem mapDomain_rowPerm_apply (i : ℕ+) (σ : Equiv.Perm ℕ+) (e : (ℕ+ × ℕ+) →₀ ℕ)
    (p : ℕ+ × ℕ+) : Finsupp.mapDomain (rowPerm i σ) e (rowPerm i σ p) = e p :=
  Finsupp.mapDomain_apply_of_injective (rowPerm i σ).injective e p
theorem forall_support_mapDomain_rowPerm (P : ℕ+ → Prop) (a : ℕ+) (σ : Equiv.Perm ℕ+)
    (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (∀ p ∈ (Finsupp.mapDomain (rowPerm a σ) e).support, P p.1) ↔ ∀ p ∈ e.support, P p.1 := by
  rw [mapDomain_rowPerm_support]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, rowPerm_fst]
theorem rowPerm_support_card_and_le_one (i : ℕ+) (σ : Equiv.Perm ℕ+) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (Finsupp.mapDomain (rowPerm i σ) e).support.card = e.support.card ∧
      ((∀ p ∈ (Finsupp.mapDomain (rowPerm i σ) e).support,
        (Finsupp.mapDomain (rowPerm i σ) e) p ≤ 1) ↔ ∀ p ∈ e.support, e p ≤ 1) := by
  refine ⟨by rw [mapDomain_rowPerm_support, Finset.card_map], ?_⟩
  simp only [mapDomain_rowPerm_support, Finset.mem_map, Equiv.coe_toEmbedding,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mapDomain_rowPerm_apply]
/-- Weighted homogeneity of degree `n` in `MvPowerSeries (ℕ+ × ℕ+) R`. -/
@[expose] def IsWeightedHomogeneous {R : Type*} [CommRing R] (n : ℕ)
    (f : MvPowerSeries (ℕ+ × ℕ+) R) : Prop := ∀ ⦃e : (ℕ+ × ℕ+) →₀ ℕ⦄, f.coeff e ≠ 0 → monoDeg e = n
theorem isWeightedHomogeneous_iff_mvPowerSeries {R : Type*} [CommRing R] (n : ℕ)
    (f : MvPowerSeries (ℕ+ × ℕ+) R) :
    IsWeightedHomogeneous n f ↔ MvPowerSeries.IsWeightedHomogeneous rowWeight f n := by
  simp only [IsWeightedHomogeneous, MvPowerSeries.IsWeightedHomogeneous, monoDeg_eq_weight]
/-- Bounded weighted degree for a formal power series in `x_{i, j}`. -/
@[expose]
def HasBoundedWeightedDegree {R : Type*} [CommRing R] (f : MvPowerSeries (ℕ+ × ℕ+) R) : Prop :=
  ∃ N : ℕ, ∀ e : (ℕ+ × ℕ+) →₀ ℕ, f.coeff e ≠ 0 → monoDeg e ≤ N
/-- Row symmetry: invariance of coefficients under permuting the column index in each row. -/
@[expose] def IsRowSymmetric {R : Type*} [CommRing R] (f : MvPowerSeries (ℕ+ × ℕ+) R) : Prop :=
  ∀ (i : ℕ+) (σ : Equiv.Perm ℕ+) (e : (ℕ+ × ℕ+) →₀ ℕ),
    f.coeff (Finsupp.mapDomain (rowPerm i σ) e) = f.coeff e
theorem isRowSymmetric_iff_rename {R : Type*} [CommRing R] (f : MvPowerSeries (ℕ+ × ℕ+) R) :
    IsRowSymmetric f ↔ ∀ i σ, rename (rowPerm i σ).toEmbedding f = f := by
  refine ⟨fun hf i σ ↦ MvPowerSeries.ext fun e ↦ ?_, fun hf i σ e ↦ ?_⟩
  · have he : Finsupp.embDomain (rowPerm i σ).toEmbedding
        (Finsupp.mapDomain (rowPerm i σ).symm e) = e := by
      rw [Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding, ← Finsupp.mapDomain_comp]; simp
    nth_rw 1 [← he]; rw [coeff_embDomain_rename]; nth_rw 2 [← he]
    rw [Finsupp.embDomain_eq_mapDomain]; exact (hf i σ _).symm
  · have h := congrArg (coeff (Finsupp.embDomain (rowPerm i σ).toEmbedding e)) (hf i σ)
    rwa [coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain, eq_comm] at h
/-- The graded `R`-algebra `PSym R` of polysymmetric functions over `R`. -/
@[expose] def PSym (R : Type*) [CommRing R] : Subalgebra R (MvPowerSeries (ℕ+ × ℕ+) R) where
  carrier := {f | HasBoundedWeightedDegree f ∧ IsRowSymmetric f}
  mul_mem' {a b} ha hb := by classical
    rcases ha, hb with ⟨⟨⟨Na, hNa⟩, hsa⟩, ⟨⟨Nb, hNb⟩, hsb⟩⟩
    refine ⟨⟨Na + Nb, fun e he ↦ ?_⟩, (isRowSymmetric_iff_rename _).mpr fun i σ ↦ by
      rw [map_mul, (isRowSymmetric_iff_rename _).mp hsa i σ,
        (isRowSymmetric_iff_rename _).mp hsb i σ]⟩
    rw [coeff_mul] at he; obtain ⟨⟨e₁, e₂⟩, hm, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    rw [← mem_antidiagonal.mp hm, monoDeg_add]
    exact Nat.add_le_add (hNa e₁ (left_ne_zero_of_mul hne)) (hNb e₂ (right_ne_zero_of_mul hne))
  add_mem' {a b} ha hb := by
    rcases ha, hb with ⟨⟨⟨Na, hNa⟩, hsa⟩, ⟨⟨Nb, hNb⟩, hsb⟩⟩
    refine ⟨⟨max Na Nb, fun e he ↦ ?_⟩, fun i σ e ↦ by simp [map_add, hsa i σ e, hsb i σ e]⟩
    by_cases hfe : a.coeff e = 0
    exacts [(hNb e (by simpa [hfe] using he)).trans (le_max_right _ _),
      (hNa e hfe).trans (le_max_left _ _)]
  zero_mem' := ⟨⟨0, fun _ h ↦ absurd rfl h⟩, fun _ _ _ ↦ rfl⟩
  one_mem' := ⟨⟨0, fun e he ↦ (eq_or_ne e 0).elim (· ▸ Nat.zero_le 0) fun h0 ↦
    absurd (coeff_C_of_ne_zero h0 (1 : R)) he⟩,
    (isRowSymmetric_iff_rename _).mpr fun _ _ ↦ rename_C _ 1⟩
  algebraMap_mem' r := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact ⟨⟨0, fun e he ↦ (eq_or_ne e 0).elim (· ▸ Nat.zero_le 0) fun h0 ↦
      absurd (coeff_C_of_ne_zero h0 r) he⟩,
      (isRowSymmetric_iff_rename _).mpr fun _ _ ↦ rename_C _ r⟩
theorem mem_PSym_iff {R : Type*} [CommRing R] {f : MvPowerSeries (ℕ+ × ℕ+) R} :
    f ∈ PSym R ↔ HasBoundedWeightedDegree f ∧ IsRowSymmetric f := Iff.rfl
@[ext] theorem PSym.ext {R : Type*} [CommRing R] {f g : PSym R}
    (h : ∀ e : (ℕ+ × ℕ+) →₀ ℕ, f.1.coeff e = g.1.coeff e) : f = g :=
  Subtype.ext (MvPowerSeries.ext h)
/-- The `n`-th graded piece `PSym(n)` as an `R`-submodule of `PSym R`. -/
@[expose] def PSymDeg (R : Type*) [CommRing R] (n : ℕ) : Submodule R (PSym R) where
  carrier := {f | IsWeightedHomogeneous n (f : MvPowerSeries (ℕ+ × ℕ+) R)}
  add_mem' {f g} hf hg e he := by
    rw [Subalgebra.coe_add, map_add] at he; by_cases hfe : f.1.coeff e = 0
    exacts [hg (by simpa [hfe] using he), hf hfe]
  zero_mem' _ he := False.elim (he rfl)
  smul_mem' _ {f} hf _ he := by
    rw [SetLike.val_smul, coeff_smul] at he; exact hf (right_ne_zero_of_mul he)
@[simp] theorem mem_PSymDeg_iff {R : Type*} [CommRing R] {n : ℕ} {f : PSym R} :
    f ∈ PSymDeg R n ↔ IsWeightedHomogeneous n (f : MvPowerSeries (ℕ+ × ℕ+) R) := Iff.rfl
/-- Construct a homogeneous polysymmetric function of degree `n`. -/
@[expose] def mkHomogPSym {R : Type*} [CommRing R] (n : ℕ) (c : ((ℕ+ × ℕ+) →₀ ℕ) → R)
    (hdeg : ∀ e, c e ≠ 0 → monoDeg e = n) (hsym : ∀ (i : ℕ+) (σ : Equiv.Perm ℕ+)
      (e : (ℕ+ × ℕ+) →₀ ℕ), c (Finsupp.mapDomain (rowPerm i σ) e) = c e) : PSym R :=
  ⟨c, mem_PSym_iff.mpr ⟨⟨n, fun e he ↦ (hdeg e he).le⟩, hsym⟩⟩
theorem mkHomogPSym_mem_PSymDeg {R : Type*} [CommRing R] (n : ℕ) (c : ((ℕ+ × ℕ+) →₀ ℕ) → R)
    (hdeg : ∀ e, c e ≠ 0 → monoDeg e = n) (hsym : ∀ (i : ℕ+) (σ : Equiv.Perm ℕ+)
      (e : (ℕ+ × ℕ+) →₀ ℕ), c (Finsupp.mapDomain (rowPerm i σ) e) = c e) :
    mkHomogPSym n c hdeg hsym ∈ PSymDeg R n := fun _ he ↦ hdeg _ he

section HomogProps
variable {R : Type*} [CommRing R]
theorem one_mem_PSymDeg : (1 : PSym R) ∈ PSymDeg R 0 := fun e he ↦ (eq_or_ne e 0).elim
  (· ▸ monoDeg_zero) fun h0 ↦ by
    rw [OneMemClass.coe_one] at he; exact absurd (coeff_C_of_ne_zero h0 _) he
theorem mul_mem_PSymDeg {m n : ℕ} {f g : PSym R} (hf : f ∈ PSymDeg R m) (hg : g ∈ PSymDeg R n) :
    f * g ∈ PSymDeg R (m + n) := by classical
  intro e he; rw [Subalgebra.coe_mul, coeff_mul] at he
  obtain ⟨⟨e₁, e₂⟩, hm, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [← mem_antidiagonal.mp hm, monoDeg_add, hf (left_ne_zero_of_mul hne),
    hg (right_ne_zero_of_mul hne)]
theorem prod_mem_PSymDeg {ι : Type*} (s : Finset ι) (f : ι → PSym R) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ PSymDeg R (deg i)) : ∏ i ∈ s, f i ∈ PSymDeg R (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_PSymDeg
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact mul_mem_PSymDeg (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
/-- Projection of a polysymmetric function onto its degree-`n` homogeneous component. -/
@[expose] def homPart (n : ℕ) : PSym R →ₗ[R] PSymDeg R n where
  toFun f := ⟨mkHomogPSym n (fun e ↦ if monoDeg e = n then f.1.coeff e else 0)
      (fun _ he ↦ by_contra fun hm ↦ he (ite_eq_right hm)) (fun i σ e ↦ by
        simp only [monoDeg_mapDomain_rowPerm]; split_ifs
        exacts [(mem_PSym_iff.mp f.2).2 i σ e, rfl]), mkHomogPSym_mem_PSymDeg _ _ _ _⟩
  map_add' f g := by
    ext e; simp only [Submodule.coe_add, Subalgebra.coe_add, map_add]
    change (if monoDeg e = n then _ else 0) =
      (if monoDeg e = n then _ else 0) + (if monoDeg e = n then _ else 0); split_ifs <;> simp
  map_smul' r f := by
    ext e; simp only [SetLike.val_smul, RingHom.id_apply, coeff_smul]
    change (if monoDeg e = n then _ else 0) = r * (if monoDeg e = n then _ else 0)
    split_ifs <;> simp
@[simp] theorem coeff_homPart (n : ℕ) (f : PSym R) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    ((homPart n f : PSym R) : MvPowerSeries (ℕ+ × ℕ+) R).coeff e =
      if monoDeg e = n then f.1.coeff e else 0 := rfl
theorem homPart_of_mem_PSymDeg {m n : ℕ} {f : PSym R} (hf : f ∈ PSymDeg R m) :
    (homPart n f : PSym R) = if n = m then f else 0 := by
  ext e; rw [coeff_homPart]; split_ifs with h1 h2 h3
  · rfl
  · rw [ZeroMemClass.coe_zero, map_zero]; exact by_contra fun hfe ↦ h2 (h1.symm.trans (hf hfe))
  · exact (by_contra fun hfe ↦ h1 (h3 ▸ hf hfe)).symm
  · simp
/-- Every element of `PSym R` is a finite sum of its homogeneous components. -/
theorem sum_homPart (f : PSym R) : ∃ N : ℕ, f = ∑ n ∈ range (N + 1), (homPart n f : PSym R) := by
  classical
  rcases (mem_PSym_iff.mp f.2).1 with ⟨N, hN⟩; refine ⟨N, ?_⟩; ext e
  change f.1.coeff e = ((PSym R).val (∑ n ∈ range (N + 1), (homPart n f : PSym R))).coeff e
  rw [map_sum, map_sum]; simp_rw [Subalgebra.val_apply, coeff_homPart]
  by_cases hfe : f.1.coeff e = 0
  · simp [hfe]
  · exact ((sum_eq_single (monoDeg e) (fun _ _ hne ↦ ite_eq_right (Ne.symm hne)) fun hm ↦
      absurd (mem_range.mpr (Nat.lt_succ_of_le (hN e hfe))) hm).trans (ite_eq_left rfl)).symm
end HomogProps

/-! ### Plethystic generator families `H_d`, `E^+_d`, `E_d`, `P_d` -/

/-- The complete homogeneous polysymmetric generator `H_d` (`H_0 = 1`). -/
@[expose] def HGen (R : Type*) [CommRing R] (d : ℕ) : PSym R :=
  mkHomogPSym d (fun e ↦ if monoDeg e = d then 1 else 0)
    (fun _ he ↦ by_contra fun hm ↦ he (ite_eq_right hm)) (fun _ _ _ ↦ by simp)
/-- The unsigned elementary polysymmetric generator `E^+_d` (`E^+_0 = 1`). -/
@[expose] def EPlusGen (R : Type*) [CommRing R] (d : ℕ) : PSym R :=
  mkHomogPSym d (fun e ↦ if monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1 then 1 else 0)
    (fun _ he ↦ by_contra fun hm ↦ he (ite_eq_right fun h ↦ hm h.1)) fun i σ e ↦ by
      simp only [monoDeg_mapDomain_rowPerm, (rowPerm_support_card_and_le_one i σ e).2]
/-- The signed elementary polysymmetric generator `E_d` (`E_0 = 1`). -/
@[expose] def EGen (R : Type*) [CommRing R] (d : ℕ) : PSym R := mkHomogPSym d
  (fun e ↦ if monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1 then (-1 : R) ^ e.support.card else 0)
  (fun _ he ↦ by_contra fun hm ↦ he (ite_eq_right fun h ↦ hm h.1)) fun i σ e ↦ by
    have hc := rowPerm_support_card_and_le_one i σ e
    simp only [monoDeg_mapDomain_rowPerm, hc.1, hc.2]
/-- The power-sum polysymmetric generator `P_d = ∑_{k∣d} ∑_{j≥1} k x_{k,j}^{d/k}` (`P_0 = 1`). -/
@[expose] def PGen (R : Type*) [CommRing R] (d : ℕ) : PSym R :=
  mkHomogPSym d (fun e ↦ if d = 0 then (if e = 0 then 1 else 0)
      else if monoDeg e = d ∧ e.support.card = 1 then e.sum fun p _ ↦ (p.1 : R) else 0)
    (fun e he ↦ by
      rcases eq_or_ne d 0 with rfl | hd
      · by_cases h0 : e = 0 <;> simp [h0] at he ⊢
      · rw [ite_eq_right hd] at he; exact by_contra fun hm ↦ he (ite_eq_right fun h ↦ hm h.1))
    (fun i σ e ↦ by
      classical
      rcases eq_or_ne d 0 with rfl | hd
      · simp [← monoDeg_eq_zero_iff]
      · simp only [ite_eq_right hd, monoDeg_mapDomain_rowPerm,
          (rowPerm_support_card_and_le_one i σ e).1]
        split_ifs; exacts [by simp [Finsupp.sum], rfl])

section GenAPI
variable {R : Type*} [CommRing R]
@[simp] theorem coeff_HGen (d : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (HGen R d).1.coeff e = if monoDeg e = d then 1 else 0 := rfl
@[simp] theorem coeff_EPlusGen (d : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (EPlusGen R d).1.coeff e = if monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1 then 1 else 0 := rfl
@[simp] theorem coeff_EGen (d : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) : (EGen R d).1.coeff e =
    if monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1 then (-1 : R) ^ e.support.card else 0 := rfl
@[simp] theorem coeff_PGen (d : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) : (PGen R d).1.coeff e =
    if d = 0 then (if e = 0 then 1 else 0)
    else if monoDeg e = d ∧ e.support.card = 1 then e.sum fun p _ ↦ (p.1 : R) else 0 := rfl
theorem coeff_PGen_single {d : ℕ} (hd : d ≠ 0) (k j : ℕ+) (m : ℕ) :
    (PGen R d).1.coeff (Finsupp.single (k, j) m) = if (k : ℕ) * m = d then (k : R) else 0 := by
  classical
  rw [coeff_PGen, ite_eq_right hd]
  rcases eq_or_ne m 0 with rfl | hm <;> simp [hd.symm, Finsupp.support_single, *, Finsupp.sum]
@[simp] theorem HGen_zero : HGen R 0 = 1 := by classical
  ext e; simp [OneMemClass.coe_one, coeff_one, monoDeg_eq_zero_iff]
@[simp] theorem EPlusGen_zero : EPlusGen R 0 = 1 := by classical
  ext e; by_cases h0 : e = 0 <;> simp [h0, monoDeg_eq_zero_iff, OneMemClass.coe_one, coeff_one]
@[simp] theorem EGen_zero : EGen R 0 = 1 := by classical
  ext e; by_cases h0 : e = 0 <;> simp [h0, monoDeg_eq_zero_iff, OneMemClass.coe_one, coeff_one]
@[simp] theorem PGen_zero : PGen R 0 = 1 := by
  ext e; rw [coeff_PGen, ite_eq_left rfl, OneMemClass.coe_one, coeff_one]
theorem HGen_mem_PSymDeg (d : ℕ) : HGen R d ∈ PSymDeg R d := mkHomogPSym_mem_PSymDeg _ _ _ _
theorem EPlusGen_mem_PSymDeg (d : ℕ) : EPlusGen R d ∈ PSymDeg R d :=
  mkHomogPSym_mem_PSymDeg _ _ _ _
theorem EGen_mem_PSymDeg (d : ℕ) : EGen R d ∈ PSymDeg R d := mkHomogPSym_mem_PSymDeg _ _ _ _
theorem PGen_mem_PSymDeg (d : ℕ) : PGen R d ∈ PSymDeg R d := mkHomogPSym_mem_PSymDeg _ _ _ _
end GenAPI

/-! ### Adams operations and evaluations on blocks, polycompositions, and types -/

private theorem expand_smul_div {r : ℕ+} {e : (ℕ+ × ℕ+) →₀ ℕ} (hdvd : ∀ p, (r : ℕ) ∣ e p) :
    (r : ℕ) • e.mapRange (· / (r : ℕ)) (Nat.zero_div _) = e :=
  Finsupp.ext fun p ↦ Nat.mul_div_cancel' (hdvd p)

section AdamsEval
variable {R : Type*} [CommRing R]
/-- Expanding indeterminates `x_{i, j} ↦ x_{i, j}^r` preserves `PSym R`. -/
theorem expand_mem_PSym (r : ℕ+) {f : MvPowerSeries (ℕ+ × ℕ+) R} (hf : f ∈ PSym R) :
    expand (r : ℕ) r.ne_zero f ∈ PSym R := by classical
  rcases mem_PSym_iff.mp hf with ⟨⟨N, hN⟩, hsym⟩
  refine mem_PSym_iff.mpr ⟨⟨(r : ℕ) * N, fun e he ↦ ?_⟩, fun i σ e ↦ ?_⟩
  · have hm := expand_smul_div fun p ↦
      by_contra fun hnd ↦ he (coeff_expand_of_not_dvd _ r.ne_zero f hnd)
    rw [← hm, coeff_expand_smul] at he; rw [← hm, monoDeg_smul]
    exact Nat.mul_le_mul_left _ (hN _ he)
  · by_cases hdvd : ∀ p, (r : ℕ) ∣ e p
    · have hm := expand_smul_div hdvd
      conv_lhs => rw [← hm, Finsupp.mapDomain_smul, coeff_expand_smul]
      conv_rhs => rw [← hm, coeff_expand_smul]
      exact hsym i σ _
    · obtain ⟨p, hp⟩ := not_forall.mp hdvd
      rw [coeff_expand_of_not_dvd _ r.ne_zero f (by rwa [mapDomain_rowPerm_apply]),
        coeff_expand_of_not_dvd _ r.ne_zero f hp]
/-- The `r`-th Adams endomorphism `f(x_{**}) ↦ f(x_{**}^r)` on `PSym R`. -/
@[expose] noncomputable def adamsHom (r : ℕ+) : PSym R →ₐ[R] PSym R where
  toFun f := ⟨expand (r : ℕ) r.ne_zero f.1, expand_mem_PSym r f.2⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext ((expand (r : ℕ) r.ne_zero).commutes c)
@[simp] theorem adamsHom_one (f : PSym R) : adamsHom 1 f = f := Subtype.ext (expand_one_apply f.1)
theorem adamsHom_mul (r₁ r₂ : ℕ+) (f : PSym R) :
    adamsHom (r₁ * r₂) f = adamsHom r₁ (adamsHom r₂ f) :=
  Subtype.ext (expand_mul (r₁ : ℕ) r₁.ne_zero (r₂ : ℕ) r₂.ne_zero f.1)
theorem adamsHom_PSymDeg (r : ℕ+) {d : ℕ} {f : PSym R} (hf : f ∈ PSymDeg R d) :
    adamsHom r f ∈ PSymDeg R (d * (r : ℕ)) := by classical
  intro e he; have hm := expand_smul_div fun p ↦
    by_contra fun hnd ↦ he (coeff_expand_of_not_dvd _ r.ne_zero f.1 hnd)
  rw [← hm, show (adamsHom r f).1 = expand (r : ℕ) r.ne_zero f.1 from rfl, coeff_expand_smul] at he
  rw [← hm, monoDeg_smul, hf he, mul_comm]
/-- Evaluation `F_{d^r} = adamsHom r (F d)` of `F : ℕ → PSym R` on `b = d^r`. -/
@[expose] noncomputable def evalBlock (F : ℕ → PSym R) (b : PolyBlock) : PSym R :=
  adamsHom b.mult (F b.deg)
theorem evalBlock_def (F : ℕ → PSym R) (b : PolyBlock) :
    evalBlock F b = adamsHom b.mult (F b.deg) := rfl
/-- Evaluation `F_δ = ∏_{b ∈ δ} F_b` on a polycomposition `δ`. -/
@[expose] noncomputable def evalComp (F : ℕ → PSym R) {n : ℕ} (δ : PolyComp n) : PSym R :=
  (δ.blocks.map (evalBlock F)).prod
theorem evalComp_def (F : ℕ → PSym R) {n : ℕ} (δ : PolyComp n) :
    evalComp F δ = (δ.blocks.map (evalBlock F)).prod := rfl
/-- Evaluation `F_τ = F_{τ.toPolyComp}` on a type `τ`. -/
@[expose] noncomputable def evalType (F : ℕ → PSym R) {n : ℕ} (τ : PolyType n) : PSym R :=
  evalComp F τ.toPolyComp
theorem evalType_def (F : ℕ → PSym R) {n : ℕ} (τ : PolyType n) :
    evalType F τ = evalComp F τ.toPolyComp := rfl
@[simp] theorem evalComp_empty (F : ℕ → PSym R) : evalComp F PolyComp.empty = 1 := rfl
@[simp] theorem evalType_empty (F : ℕ → PSym R) : evalType F PolyType.empty = 1 := rfl
@[simp] theorem evalComp_single (F : ℕ → PSym R) (d r : ℕ+) :
    evalComp F (PolyComp.single d r) = evalBlock F ⟨d, r⟩ := List.prod_singleton
@[simp] theorem evalComp_cast (F : ℕ → PSym R) {m n : ℕ} (h : m = n) (δ : PolyComp m) :
    evalComp F (δ.cast h) = evalComp F δ := rfl
theorem evalComp_eq_evalType_psort (F : ℕ → PSym R) {n : ℕ} (δ : PolyComp n) :
    evalComp F δ = evalType F (psort δ) := ((psort_perm δ).map (evalBlock F)).prod_eq.symm
/-- Weighted size of a block `b` as the product `b.deg * b.mult`. -/
theorem polyBlock_size_eq (b : PolyBlock) : b.size = (b.deg : ℕ) * (b.mult : ℕ) := rfl
/-- Length of a polycomposition `δ` equals the length of its block list. -/
theorem polyComp_length_eq {n : ℕ} (δ : PolyComp n) : δ.length = δ.blocks.length := rfl
theorem evalComp_mem_PSymDeg {F : ℕ → PSym R} (hF : ∀ d, F d ∈ PSymDeg R d) {n : ℕ}
    (δ : PolyComp n) : evalComp F δ ∈ PSymDeg R n := by
  suffices ∀ l : List PolyBlock, (l.map (evalBlock F)).prod ∈ PSymDeg R (l.map PolyBlock.size).sum
    by have h := this δ.blocks; rwa [δ.sum_size] at h
  intro l; induction l with
  | nil => simpa using one_mem_PSymDeg
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, evalBlock, polyBlock_size_eq]
    exact mul_mem_PSymDeg (adamsHom_PSymDeg b.mult (hF b.deg)) ih
theorem evalType_mem_PSymDeg {F : ℕ → PSym R} (hF : ∀ d, F d ∈ PSymDeg R d) {n : ℕ}
    (τ : PolyType n) : evalType F τ ∈ PSymDeg R n := evalComp_mem_PSymDeg hF τ.toPolyComp
theorem evalComp_adams (F : ℕ → PSym R) (r : ℕ+) {n : ℕ} (δ : PolyComp n) :
    evalComp F (δ.adams r) = adamsHom r (evalComp F δ) := by
  rw [evalComp, PolyComp.adams_blocks, evalComp, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ ↦ adamsHom_mul r b.mult (F b.deg))
theorem evalComp_append (F : ℕ → PSym R) {m n : ℕ} (δ₁ : PolyComp m) (δ₂ : PolyComp n)
    (hle : ∀ a ∈ δ₁.blocks, ∀ b ∈ δ₂.blocks, a.mult ≤ b.mult) :
    evalComp F (δ₁.append δ₂ hle) = evalComp F δ₁ * evalComp F δ₂ := by
  rw [evalComp, show (δ₁.append δ₂ hle).blocks = δ₁.blocks ++ δ₂.blocks from rfl,
    List.map_append, List.prod_append, evalComp, evalComp]
theorem evalComp_ofComposition (F : ℕ → PSym R) {n : ℕ} (α : Composition n) :
    evalComp F (PolyComp.ofComposition α) = (α.blocks.map F).prod := by
  rw [evalComp, show (PolyComp.ofComposition α).blocks =
    α.blocks.pmap (fun d hd ↦ ⟨⟨d, hd⟩, 1⟩) (fun _ h ↦ α.blocks_pos h) from rfl, List.map_pmap]
  exact congrArg List.prod (List.ext_getElem (by simp) fun i _ _ ↦ by simp [evalBlock])
end AdamsEval

/-! ### Row embeddings `Λ_R →ₐ[R] PSym R` and power-sum divisor relations -/

/-- Embedding `Fin N ↪ ℕ+ × ℕ+` into row `i` via `k ↦ (i, k + 1)`. -/
@[expose] def rowFinEmb (i : ℕ+) (N : ℕ) : Fin N ↪ ℕ+ × ℕ+ where
  toFun k := (i, ⟨k.1 + 1, Nat.succ_pos _⟩)
  inj' _ _ h := Fin.ext (Nat.succ.inj (congrArg (fun p : ℕ+ × ℕ+ ↦ (p.2 : ℕ)) h))
@[simp] theorem rowFinEmb_apply (i : ℕ+) (N : ℕ) (k : Fin N) :
    rowFinEmb i N k = (i, ⟨k.1 + 1, Nat.succ_pos _⟩) := rfl
/-- Maximum column index appearing in the support of `e : (ℕ+ × ℕ+) →₀ ℕ`. -/
@[expose] def colSup (e : (ℕ+ × ℕ+) →₀ ℕ) : ℕ := e.support.sup fun p ↦ (p.2 : ℕ)
theorem le_colSup_of_mem {e : (ℕ+ × ℕ+) →₀ ℕ} {p : ℕ+ × ℕ+} (hp : p ∈ e.support) :
    (p.2 : ℕ) ≤ colSup e := Finset.le_sup (f := fun q : ℕ+ × ℕ+ ↦ (q.2 : ℕ)) hp
theorem colSup_mono {e₁ e₂ : (ℕ+ × ℕ+) →₀ ℕ} (h : e₁ ≤ e₂) :
    colSup e₁ ≤ colSup e₂ := Finset.sup_mono (Finsupp.support_mono h)
/-- Restricting an exponent vector `e` to the first `N` columns of row `i`. -/
@[expose] noncomputable def rowComap (i : ℕ+) (N : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) : Fin N →₀ ℕ :=
  e.comapDomain (rowFinEmb i N) (rowFinEmb i N).injective.injOn
@[simp] theorem rowComap_apply (i : ℕ+) (N : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) (k : Fin N) :
    rowComap i N e k = e (rowFinEmb i N k) := rfl
theorem embDomain_rowComap {i : ℕ+} {N : ℕ} {e : (ℕ+ × ℕ+) →₀ ℕ}
    (hrow : ∀ p ∈ e.support, p.1 = i) (hcol : colSup e ≤ N) :
    Finsupp.embDomain (rowFinEmb i N) (rowComap i N e) = e :=
  Finsupp.embDomain_comapDomain fun p hp ↦
    ⟨⟨(p.2 : ℕ) - 1, by have := p.2.pos; have := (le_colSup_of_mem hp).trans hcol; omega⟩,
      Prod.ext (hrow p hp).symm (PNat.eq (Nat.sub_add_cancel p.2.pos))⟩
theorem rowComap_deg_card {i : ℕ+} {N : ℕ} {e : (ℕ+ × ℕ+) →₀ ℕ}
    (hrow : ∀ p ∈ e.support, p.1 = i) (hcol : colSup e ≤ N) :
    (rowComap i N e).degree = e.degree ∧ (rowComap i N e).support.card = e.support.card :=
  have hemb := embDomain_rowComap hrow hcol
  ⟨by conv_rhs => rw [← hemb, Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain],
    by conv_rhs => rw [← hemb, Finsupp.support_embDomain, Finset.card_map]⟩
private theorem notMem_range_castSucc (N : ℕ) :
    Fin.last N ∉ Set.range (Fin.castSucc : Fin N → _) :=
  fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj
private theorem rowComap_succ (i : ℕ+) {N : ℕ} {e : (ℕ+ × ℕ+) →₀ ℕ} (hcol : colSup e ≤ N) :
    rowComap i (N + 1) e = Finsupp.mapDomain Fin.castSucc (rowComap i N e) := Finsupp.ext fun k ↦
  k.lastCases (by
    rw [Finsupp.mapDomain_of_notMem_range _ _ (notMem_range_castSucc N)]
    by_contra hne
    have := (le_colSup_of_mem (Finsupp.mem_support_iff.mpr hne)).trans hcol
    dsimp only [rowComap_apply, rowFinEmb_apply, Fin.val_last, PNat.mk_coe] at *; omega)
    fun j ↦ by rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective N)]; rfl
private theorem coeff_aeval_snoc_zero {R : Type*} [CommRing R] (d : ℕ)
    (p : MvPolynomial (Fin (d + 1)) R) (u : Fin d →₀ ℕ) :
    (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0) p).coeff
        u = p.coeff (Finsupp.mapDomain Fin.castSucc u) := by classical
  induction p using MvPolynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial v r =>
    by_cases hv : v (Fin.last d) = 0
    · have hve : v = Finsupp.mapDomain Fin.castSucc
          (v.comapDomain Fin.castSucc (Fin.castSucc_injective d).injOn) := Finsupp.ext fun k ↦
        k.lastCases (by rw [hv, Finsupp.mapDomain_of_notMem_range _ _ (notMem_range_castSucc d)])
          fun j ↦ by rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective d)]; rfl
      rw [hve, ← MvPolynomial.rename_monomial, MvPolynomial.aeval_rename,
        show Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R) 0 ∘ Fin.castSucc =
          MvPolynomial.X from funext (Fin.snoc_castSucc _ _), MvPolynomial.aeval_X_left_apply,
        MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective d)]
    · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        prod_eq_zero (mem_univ (Fin.last d)) (by rw [Fin.snoc_last, zero_pow hv]), mul_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial, eq_comm,
        ite_eq_right_iff]
      exact fun h ↦ absurd (h ▸ Finsupp.mapDomain_of_notMem_range _ _ (notMem_range_castSucc d)) hv
private theorem coeff_stableSymmetricProj_rowComap_eq {R : Type*} [CommRing R] (i : ℕ+)
    {m N : ℕ} (f : TauCeti.stableSymmetricSubmodule R m) {e : (ℕ+ × ℕ+) →₀ ℕ}
    (hcol : colSup e ≤ N) :
    (TauCeti.stableSymmetricProj R m N f : MvPolynomial (Fin N) R).coeff (rowComap i N e) =
      (TauCeti.stableSymmetricProj R m (colSup e) f : MvPolynomial (Fin (colSup e)) R).coeff
        (rowComap i (colSup e) e) := by
  induction N, hcol using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [rowComap_succ i hk, ← coeff_aeval_snoc_zero]
    exact (congrArg (fun p : MvPolynomial (Fin k) R ↦ p.coeff (rowComap i k e))
      (TauCeti.aeval_snoc_zero_stableSymmetricProj k f)).trans ih
theorem multiset_rowComap_eq {i : ℕ+} {N : ℕ} {e : (ℕ+ × ℕ+) →₀ ℕ}
    (hrow : ∀ p ∈ e.support, p.1 = i) (hcol : colSup e ≤ N) :
    Multiset.map (rowComap i N e) (rowComap i N e).support.val = Multiset.map e e.support.val := by
  conv_rhs => rw [← embDomain_rowComap hrow hcol]
  rw [Finsupp.support_embDomain, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ ↦ (Finsupp.embDomain_apply_self _ _ _).symm

/-- Underlying power series of `rowEmbed i (DirectSum.of _ m f)`. -/
@[expose] noncomputable def rowEmbedDegSeries (R : Type*) [CommRing R] (i : ℕ+) (m : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R m) : MvPowerSeries (ℕ+ × ℕ+) R :=
  fun e ↦ if ∀ p ∈ e.support, p.1 = i then
    (TauCeti.stableSymmetricProj R m (colSup e) f : MvPolynomial (Fin (colSup e)) R).coeff
      (rowComap i (colSup e) e) else 0
private theorem rowEmbedDegSeries_homog {R : Type*} [CommRing R] (i : ℕ+) (m : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R m) :
    IsWeightedHomogeneous ((i : ℕ) * m) (rowEmbedDegSeries R i m f) := by classical
  intro e he; change rowEmbedDegSeries R i m f e ≠ 0 at he
  by_cases hrow : ∀ p ∈ e.support, p.1 = i
  · rw [rowEmbedDegSeries, ite_eq_left hrow] at he
    have hu : (rowComap i (colSup e) e).degree = m := by_contra fun hne ↦
      he ((TauCeti.mem_symmetricHomogeneousSubmodule.mp (Subtype.prop _)).2.coeff_eq_zero hne)
    rw [monoDeg_of_row hrow, ← (rowComap_deg_card hrow le_rfl).1, hu]
  · exact False.elim (he (ite_eq_right hrow))
theorem rowEmbedDegSeries_mem_PSym {R : Type*} [CommRing R] (i : ℕ+) (m : ℕ)
    (f : TauCeti.stableSymmetricSubmodule R m) : rowEmbedDegSeries R i m f ∈ PSym R := by
  classical
  refine mem_PSym_iff.mpr
    ⟨⟨(i : ℕ) * m, fun e he ↦ (rowEmbedDegSeries_homog i m f he).le⟩, fun a σ e ↦ ?_⟩
  let e' := Finsupp.mapDomain (rowPerm a σ) e
  have hiff := forall_support_mapDomain_rowPerm (· = i) a σ e
  change rowEmbedDegSeries R i m f e' = rowEmbedDegSeries R i m f e
  by_cases hrow : ∀ p ∈ e.support, p.1 = i
  · have hrow' := hiff.mpr hrow; let N := max (colSup e) (colSup e')
    have hcl := le_max_left (colSup e) (colSup e'); have hcr := le_max_right (colSup e) (colSup e')
    rw [rowEmbedDegSeries, ite_eq_left hrow', rowEmbedDegSeries, ite_eq_left hrow,
      ← coeff_stableSymmetricProj_rowComap_eq i f hcr,
      ← coeff_stableSymmetricProj_rowComap_eq i f hcl]
    have hp := TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (Subtype.prop (TauCeti.stableSymmetricProj R m N f))
    have hdeg : (rowComap i N e').degree = (rowComap i N e).degree := by
      rw [(rowComap_deg_card hrow' hcr).1, (rowComap_deg_card hrow hcl).1, Finsupp.degree_mapDomain]
    by_cases hu : (rowComap i N e).degree = m
    · rw [TauCeti.coeff_eq_coeff_partWeight hp.1 (hdeg.trans hu),
        TauCeti.coeff_eq_coeff_partWeight hp.1 hu]
      refine congrArg (fun μ ↦ (TauCeti.stableSymmetricProj R m N f :
          MvPolynomial (Fin N) R).coeff (TauCeti.partWeight (Fin N) μ)) (Nat.Partition.ext ?_)
      rw [TauCeti.weightPartition_parts, TauCeti.weightPartition_parts,
        multiset_rowComap_eq hrow' hcr, multiset_rowComap_eq hrow hcl, mapDomain_rowPerm_support,
        Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun p _ ↦ mapDomain_rowPerm_apply a σ e p
    · rw [hp.2.coeff_eq_zero (fun h ↦ hu (hdeg.symm.trans h)), hp.2.coeff_eq_zero hu]
  · rw [rowEmbedDegSeries, ite_eq_right (fun h ↦ hrow (hiff.mp h)),
      rowEmbedDegSeries, ite_eq_right hrow]
/-- Linear map `TauCeti.stableSymmetricSubmodule R m →ₗ[R] PSym R` embedding into row `i`. -/
@[expose] noncomputable def rowEmbedDeg (R : Type*) [CommRing R] (i : ℕ+) (m : ℕ) :
    TauCeti.stableSymmetricSubmodule R m →ₗ[R] PSym R where
  toFun f := ⟨rowEmbedDegSeries R i m f, rowEmbedDegSeries_mem_PSym i m f⟩
  map_add' f g := PSym.ext fun e ↦ by
    rw [Subalgebra.coe_add, map_add]
    change rowEmbedDegSeries R i m (f + g) e =
      rowEmbedDegSeries R i m f e + rowEmbedDegSeries R i m g e
    simp only [rowEmbedDegSeries, map_add, Submodule.coe_add, AddMonoidAlgebra.coeff_add]
    split_ifs <;> simp
  map_smul' r f := PSym.ext fun e ↦ by
    rw [SetLike.val_smul, coeff_smul, RingHom.id_apply]
    change rowEmbedDegSeries R i m (r • f) e = r * rowEmbedDegSeries R i m f e
    simp only [rowEmbedDegSeries, map_smul, SetLike.val_smul, MvPolynomial.coeff_smul,
      smul_eq_mul]
    split_ifs <;> simp
private theorem coeff_rename_rowFinEmb_eq {R : Type*} [CommRing R] (i : ℕ+) {m N : ℕ}
    (f : TauCeti.stableSymmetricSubmodule R m) {e : (ℕ+ × ℕ+) →₀ ℕ}
    (hrow : ∀ p ∈ e.support, p.1 = i) (hcol : colSup e ≤ N) :
    (rename (rowFinEmb i N) ((TauCeti.stableSymmetricProj R m N f : MvPolynomial (Fin N) R) :
        MvPowerSeries (Fin N) R)).coeff e = (rowEmbedDeg R i m f).1.coeff e := by
  conv_lhs => rw [← embDomain_rowComap hrow hcol, coeff_embDomain_rename, MvPolynomial.coeff_coe]
  change _ = rowEmbedDegSeries R i m f e
  rw [rowEmbedDegSeries, ite_eq_left hrow, coeff_stableSymmetricProj_rowComap_eq i f hcol]
theorem rowEmbedDeg_gOne {R : Type*} [CommRing R] (i : ℕ+) :
    rowEmbedDeg R i 0
      (GradedMonoid.GOne.one (A := fun m ↦ TauCeti.stableSymmetricSubmodule R m)) = 1 := by
  classical
  ext e; change rowEmbedDegSeries R i 0 (TauCeti.stableSymmetricOne R) e =
    (1 : MvPowerSeries (ℕ+ × ℕ+) R).coeff e
  by_cases hrow : ∀ p ∈ e.support, p.1 = i
  · rw [rowEmbedDegSeries, ite_eq_left hrow, TauCeti.coe_stableSymmetricProj_stableSymmetricOne,
      MvPolynomial.coeff_one, coeff_one]
    simp only [show (0 : Fin (colSup e) →₀ ℕ) = rowComap i (colSup e) e ↔ e = 0 from
      ⟨fun h ↦ by rw [← embDomain_rowComap hrow le_rfl, ← h, Finsupp.embDomain_zero],
        fun h ↦ by subst h; simp [rowComap]⟩]
  · rw [rowEmbedDegSeries, ite_eq_right hrow, coeff_one, ite_eq_right]
    rintro rfl; exact hrow fun _ hp ↦ absurd hp (by simp)
theorem rowEmbedDeg_gMul {R : Type*} [CommRing R] (i : ℕ+) {m₁ m₂ : ℕ}
    (f₁ : TauCeti.stableSymmetricSubmodule R m₁) (f₂ : TauCeti.stableSymmetricSubmodule R m₂) :
    rowEmbedDeg R i (m₁ + m₂)
        (GradedMonoid.GMul.mul (A := fun m ↦ TauCeti.stableSymmetricSubmodule R m) f₁ f₂) =
      rowEmbedDeg R i m₁ f₁ * rowEmbedDeg R i m₂ f₂ := by classical
  ext e; by_cases hrow : ∀ p ∈ e.support, p.1 = i
  · change (rowEmbedDeg R i (m₁ + m₂) (TauCeti.stableSymmetricMul R m₁ m₂ f₁ f₂)).1.coeff e = _
    rw [← coeff_rename_rowFinEmb_eq i _ hrow le_rfl,
      TauCeti.coe_stableSymmetricProj_stableSymmetricMul, MvPolynomial.coe_mul, map_mul, coeff_mul,
      Subalgebra.coe_mul, coeff_mul]
    refine sum_congr rfl fun ⟨e₁, e₂⟩ hmem ↦ ?_
    have h1 := mem_antidiagonal.mp hmem ▸ le_add_right le_rfl
    have h2 := mem_antidiagonal.mp hmem ▸ le_add_left le_rfl
    rw [coeff_rename_rowFinEmb_eq i f₁ (fun p hp ↦ hrow p (Finsupp.support_mono h1 hp))
        (colSup_mono h1), coeff_rename_rowFinEmb_eq i f₂
        (fun p hp ↦ hrow p (Finsupp.support_mono h2 hp)) (colSup_mono h2)]
  · change rowEmbedDegSeries R i (m₁ + m₂) _ e = _
    rw [rowEmbedDegSeries, ite_eq_right hrow, Subalgebra.coe_mul, coeff_mul]
    symm; refine sum_eq_zero fun ⟨e₁, e₂⟩ hmem ↦ ?_
    push Not at hrow; obtain ⟨p, hp, hpi⟩ := hrow
    have he : e₁ p + e₂ p ≠ 0 := by
      rw [← Finsupp.add_apply, mem_antidiagonal.mp hmem]; exact Finsupp.mem_support_iff.mp hp
    have hz {k : ℕ} (g : TauCeti.stableSymmetricSubmodule R k) {u : (ℕ+ × ℕ+) →₀ ℕ}
        (hu : u p ≠ 0) : (rowEmbedDeg R i k g).1.coeff u = 0 := by
      change rowEmbedDegSeries R i k g u = 0
      exact ite_eq_right fun ha ↦ hpi (ha p (Finsupp.mem_support_iff.mpr hu))
    by_cases h1 : e₁ p = 0
    · exact mul_eq_zero_of_right _ (hz f₂ fun h2 ↦ he (by simp [h1, h2]))
    · exact mul_eq_zero_of_left (hz f₁ h1) _
/-- Embedding `TauCeti.SymmetricFunction R →ₐ[R] PSym R` into row `i` (`x_{i, *}`). -/
@[expose] noncomputable def rowEmbed (R : Type*) [CommRing R] (i : ℕ+) :
    TauCeti.SymmetricFunction R →ₐ[R] PSym R :=
  DirectSum.toAlgebra R _ (rowEmbedDeg R i) (rowEmbedDeg_gOne i)
    fun {_ _} f₁ f₂ ↦ rowEmbedDeg_gMul i f₁ f₂

section RowEmbedAPI
variable {R : Type*} [CommRing R]
theorem rowEmbed_of_apply (i : ℕ+) (m : ℕ) (f : TauCeti.stableSymmetricSubmodule R m) :
    rowEmbed R i (DirectSum.of _ m f) = rowEmbedDeg R i m f :=
  DirectSum.toSemiring_of (fun k ↦ (rowEmbedDeg R i k).toAddMonoidHom) (rowEmbedDeg_gOne i)
    (fun {_ _} f₁ f₂ ↦ rowEmbedDeg_gMul i f₁ f₂) m f
theorem rowEmbed_of_mem_PSymDeg (i : ℕ+) {m : ℕ} (f : TauCeti.stableSymmetricSubmodule R m) :
    rowEmbed R i (DirectSum.of _ m f) ∈ PSymDeg R ((i : ℕ) * m) :=
  rowEmbed_of_apply i m f ▸ rowEmbedDegSeries_homog i m f
theorem coeff_rowEmbed_of_ne_row (i : ℕ+) {m : ℕ} (f : TauCeti.stableSymmetricSubmodule R m)
    {e : (ℕ+ × ℕ+) →₀ ℕ} (h : ∃ p ∈ e.support, p.1 ≠ i) :
    (rowEmbed R i (DirectSum.of _ m f)).1.coeff e = 0 := by
  rw [rowEmbed_of_apply]; change rowEmbedDegSeries R i m f e = 0
  rw [rowEmbedDegSeries, ite_eq_right fun ha ↦ by rcases h with ⟨p, hp, hne⟩; exact hne (ha p hp)]
theorem coeff_rowEmbed_of_eq (i : ℕ+) {m N : ℕ} (f : TauCeti.stableSymmetricSubmodule R m)
    {e : (ℕ+ × ℕ+) →₀ ℕ} (hrow : ∀ p ∈ e.support, p.1 = i) (hcol : colSup e ≤ N) :
    (rowEmbed R i (DirectSum.of _ m f)).1.coeff e =
      (TauCeti.stableSymmetricProj R m N f : MvPolynomial (Fin N) R).coeff (rowComap i N e) := by
  rw [rowEmbed_of_apply]; change rowEmbedDegSeries R i m f e = _
  rw [rowEmbedDegSeries, ite_eq_left hrow, coeff_stableSymmetricProj_rowComap_eq i f hcol]
theorem eq_single_of_support_eq_singleton {α : Type*} (e : α →₀ ℕ) {p : α}
    (hp : e.support = {p}) : e = Finsupp.single p (e p) := Finsupp.ext fun q ↦ by classical
  rcases eq_or_ne q p with rfl | hqp
  exacts [Finsupp.single_eq_same.symm, (Finsupp.notMem_support_iff.mp
    (by rw [hp]; simp [hqp])).trans (Finsupp.single_eq_of_ne hqp).symm]
theorem coeff_rowEmbed_of_stableHsymm (i : ℕ+) (m : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (rowEmbed R i (DirectSum.of _ m (TauCeti.stableHsymm R m))).1.coeff e =
      if (∀ p ∈ e.support, p.1 = i) ∧ e.degree = m then 1 else 0 := by classical
  by_cases hrow : ∀ p ∈ e.support, p.1 = i
  · rw [coeff_rowEmbed_of_eq i _ hrow le_rfl, TauCeti.coe_stableSymmetricProj_stableHsymm,
      TauCeti.hsymm_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hmon (γ : Fin (colSup e) → ℕ) :
        (∏ j : Fin (colSup e), (MvPolynomial.X j : MvPolynomial (Fin (colSup e)) R) ^ γ j) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (1 : R) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
    simp_rw [hmon, MvPolynomial.coeff_monomial, Equiv.symm_apply_eq, sum_ite_eq', mem_piAntidiag]
    have hsum : (∑ x : Fin (colSup e), Finsupp.equivFunOnFinite (rowComap i (colSup e) e) x) =
        e.degree := by rw [← (rowComap_deg_card hrow le_rfl).1, Finsupp.degree_eq_sum]; rfl
    by_cases he : e.degree = m
    · exact (ite_eq_left ⟨hsum.trans he, fun _ _ ↦ mem_univ _⟩).trans (ite_eq_left ⟨hrow, he⟩).symm
    · exact (ite_eq_right fun h ↦ he (hsum.symm.trans h.1)).trans
        (ite_eq_right fun h ↦ he h.2).symm
  · rw [ite_eq_right fun h ↦ hrow h.1]; push Not at hrow; exact coeff_rowEmbed_of_ne_row i _ hrow
theorem coeff_rowEmbed_of_stableEsymm (i : ℕ+) (m : ℕ) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (rowEmbed R i (DirectSum.of _ m (TauCeti.stableEsymm R m))).1.coeff e =
      if (∀ p ∈ e.support, p.1 = i) ∧ e.degree = m ∧ ∀ p ∈ e.support, e p ≤ 1 then 1 else 0 := by
  classical
  by_cases hrow : ∀ p ∈ e.support, p.1 = i
  · rw [coeff_rowEmbed_of_eq i _ hrow le_rfl, TauCeti.coe_stableSymmetricProj_stableEsymm,
      MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]; let u := rowComap i (colSup e) e
    have hsum : ∀ (t : Finset (Fin (colSup e))) (j), (∑ k ∈ t, Finsupp.single k 1) j =
        if j ∈ t then 1 else 0 := fun t j ↦ by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    have h1_iff : (∀ j ∈ u.support, u j = 1) ↔ ∀ p ∈ e.support, e p ≤ 1 := by
      have hemb := embDomain_rowComap hrow le_rfl
      refine ⟨fun h p hp ↦ ?_, fun h j hj ↦ ?_⟩
      · rw [← hemb, Finsupp.support_embDomain, mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
        rw [← rowComap_apply i (colSup e) e j]; exact (h j hj).le
      · have hnz : u j ≠ 0 := Finsupp.mem_support_iff.mp hj
        have hle : u j ≤ 1 := h _ (Finsupp.mem_support_iff.mpr hnz); omega
    have heq (t : Finset (Fin (colSup e))) :
        ((∑ j ∈ t, Finsupp.single j 1) = u) ↔ t = u.support ∧ ∀ j ∈ u.support, u j = 1 :=
      ⟨fun he ↦ ⟨Finset.ext fun j ↦ by simp [Finsupp.mem_support_iff, ← he, hsum], fun j hj ↦ by
          have hmem : j ∈ t := by simpa [Finsupp.mem_support_iff, ← he, hsum] using hj
          rw [← he, hsum, ite_eq_left hmem]⟩,
        fun ⟨ht, h1⟩ ↦ Finsupp.ext fun j ↦ by
          rw [hsum, ht]; split_ifs with hj
          exacts [(h1 j hj).symm, (Finsupp.notMem_support_iff.mp hj).symm]⟩
    have hcard (h1 : ∀ j ∈ u.support, u j = 1) : u.support.card = e.degree := by
      rw [← (rowComap_deg_card hrow le_rfl).1, Finsupp.degree_apply,
        sum_congr rfl fun j hj ↦ h1 j hj, sum_const, smul_eq_mul, mul_one]
    by_cases hc : e.degree = m ∧ ∀ p ∈ e.support, e p ≤ 1
    · rw [ite_eq_left ⟨hrow, hc⟩, sum_eq_single u.support
          (fun t _ hne ↦ ite_eq_right fun h ↦ hne ((heq t).mp h).1) fun hm ↦
          absurd (mem_powersetCard.mpr ⟨subset_univ _, (hcard (h1_iff.mpr hc.2)).trans hc.1⟩) hm,
        ite_eq_left ((heq u.support).mpr ⟨rfl, h1_iff.mpr hc.2⟩)]
    · rw [ite_eq_right fun h ↦ hc h.2]; refine sum_eq_zero fun t ht ↦ ite_eq_right fun h ↦ ?_
      obtain ⟨rfl, h1⟩ := (heq t).mp h
      exact hc ⟨(hcard h1).symm.trans (mem_powersetCard.mp ht).2, h1_iff.mp h1⟩
  · rw [ite_eq_right fun h ↦ hrow h.1]; push Not at hrow; exact coeff_rowEmbed_of_ne_row i _ hrow
theorem coeff_rowEmbed_of_stablePsum (i : ℕ+) {m : ℕ} (hm : m ≠ 0) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (rowEmbed R i (DirectSum.of _ m (TauCeti.stablePsum R hm))).1.coeff e =
      if (∀ p ∈ e.support, p.1 = i) ∧ e.support.card = 1 ∧ e.degree = m then 1 else 0 := by
  classical
  by_cases hrow : ∀ p ∈ e.support, p.1 = i
  · rw [coeff_rowEmbed_of_eq i _ hrow le_rfl, TauCeti.coe_stableSymmetricProj_stablePsum,
      MvPolynomial.psum, MvPolynomial.coeff_sum]; have hdc := rowComap_deg_card hrow le_rfl
    simp_rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hcond : (∀ p ∈ e.support, p.1 = i) ∧ e.support.card = 1 ∧ e.degree = m
    · rw [ite_eq_left hcond]; obtain ⟨k, hk⟩ := card_eq_one.mp (hdc.2.trans hcond.2.1)
      have heq : rowComap i (colSup e) e = Finsupp.single k m := by
        rw [← show rowComap i (colSup e) e k = m by
          rw [← hcond.2.2, ← hdc.1, Finsupp.degree_apply, hk, sum_singleton]]
        exact eq_single_of_support_eq_singleton _ hk
      rw [sum_congr rfl fun j _ ↦ if_congr (by rw [heq, Finsupp.single_left_inj hm]) rfl rfl,
        sum_ite_eq', ite_eq_left (mem_univ k)]
    · rw [ite_eq_right hcond]; refine sum_eq_zero fun _ _ ↦ ite_eq_right fun hs ↦ hcond ⟨hrow,
        by rw [← hdc.2, ← hs, Finsupp.support_single _ hm, card_singleton],
        by rw [← hdc.1, ← hs, Finsupp.degree_single]⟩
  · rw [ite_eq_right (fun h ↦ hrow h.1)]; push Not at hrow; exact coeff_rowEmbed_of_ne_row i _ hrow
theorem coeff_rowEmbed_of_stableMsymm (i : ℕ+) {m : ℕ} (μ : m.Partition) (e : (ℕ+ × ℕ+) →₀ ℕ) :
    (rowEmbed R i (DirectSum.of _ m (TauCeti.stableMsymm R μ))).1.coeff e =
      if h : (∀ p ∈ e.support, p.1 = i) ∧ e.degree = m then
        if TauCeti.weightPartition (rowComap i (colSup e) e)
          ((rowComap_deg_card h.1 le_rfl).1.trans h.2) = μ then 1 else 0
      else 0 := by classical
  by_cases h : (∀ p ∈ e.support, p.1 = i) ∧ e.degree = m
  · rw [dite_eq_left h, coeff_rowEmbed_of_eq i _ h.1 le_rfl,
      TauCeti.coe_stableSymmetricProj_stableMsymm,
      TauCeti.coeff_msymm R μ ((rowComap_deg_card h.1 le_rfl).1.trans h.2)]
  · rw [dite_eq_right h]; by_cases hrow : ∀ p ∈ e.support, p.1 = i
    · rw [coeff_rowEmbed_of_eq i _ hrow le_rfl, TauCeti.coe_stableSymmetricProj_stableMsymm]
      exact TauCeti.coeff_msymm_eq_zero_of_degree_ne R μ fun hd ↦
        h ⟨hrow, (rowComap_deg_card hrow le_rfl).1.symm.trans hd⟩
    · push Not at hrow; exact coeff_rowEmbed_of_ne_row i _ hrow
end RowEmbedAPI

/-- Natural-number coefficient of `x^e` in `P_{b.deg^{b.mult}}`. -/
def pgenCoeffNat (b : PolyBlock) (e : (ℕ+ × ℕ+) →₀ ℕ) : ℕ :=
  if e.support.card = 1 ∧ monoDeg e = b.size ∧ ∀ p ∈ e.support, (b.mult : ℕ) ∣ e p then
    e.sum fun p _ ↦ (p.1 : ℕ) else 0
theorem coeff_evalBlock_PGen_eq {R : Type*} [CommRing R] (b : PolyBlock)
    (e : (ℕ+ × ℕ+) →₀ ℕ) : (evalBlock (PGen R) b).1.coeff e = (pgenCoeffNat b e : R) := by
  classical
  change (expand (b.mult : ℕ) b.mult.ne_zero (PGen R b.deg).1).coeff e = _
  by_cases hdvd : ∀ p, (b.mult : ℕ) ∣ e p
  · let u := e.mapRange (· / (b.mult : ℕ)) (Nat.zero_div _); have hm := expand_smul_div hdvd
    have hsupp : u.support = e.support := by rw [← hm, Finsupp.support_smul_eq b.mult.ne_zero]
    have hdeg : monoDeg e = b.size ↔ monoDeg u = b.deg := by
      rw [← hm, monoDeg_smul, polyBlock_size_eq, mul_comm (b.deg : ℕ),
        Nat.mul_right_inj b.mult.ne_zero]
    conv_lhs => rw [← hm]
    rw [coeff_expand_smul, coeff_PGen, ite_eq_right b.deg.ne_zero, pgenCoeffNat]
    by_cases h1 : monoDeg u = (b.deg : ℕ) ∧ u.support.card = 1
    · rw [ite_eq_left h1, ite_eq_left ⟨hsupp ▸ h1.2, hdeg.mpr h1.1, fun p _ ↦ hdvd p⟩,
        Finsupp.sum, Finsupp.sum, hsupp, Nat.cast_sum]
    · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 ⟨hdeg.mp h.2.1, hsupp ▸ h.1⟩, Nat.cast_zero]
  · obtain ⟨p, hp⟩ := not_forall.mp hdvd
    rw [coeff_expand_of_not_dvd _ b.mult.ne_zero _ hp, pgenCoeffNat, ite_eq_right fun h ↦
      hp (h.2.2 p (Finsupp.mem_support_iff.mpr fun h0 ↦ hp (h0 ▸ dvd_zero _))), Nat.cast_zero]
theorem pgenCoeffNat_single_dvd {b : PolyBlock} {p : ℕ+ × ℕ+} (hkd : (p.1 : ℕ) ∣ b.deg) :
    pgenCoeffNat b (Finsupp.single p ((b.mult : ℕ) * ((b.deg : ℕ) / p.1))) = p.1 := by classical
  have hs := Finsupp.support_single p
    (Nat.mul_pos b.mult.pos (Nat.div_pos (Nat.le_of_dvd b.deg.pos hkd) p.1.pos)).ne'
  rw [pgenCoeffNat, ite_eq_left ⟨by rw [hs, card_singleton],
    by rw [monoDeg_single, polyBlock_size_eq, mul_left_comm, Nat.mul_div_cancel' hkd, mul_comm],
    fun q hq ↦ by rw [hs, mem_singleton] at hq; subst hq; simp⟩, Finsupp.sum, hs, sum_singleton]
theorem pgenCoeffNat_ne_zero_iff {b : PolyBlock} {e : (ℕ+ × ℕ+) →₀ ℕ} :
    pgenCoeffNat b e ≠ 0 ↔ ∃ p : ℕ+ × ℕ+,
      e = Finsupp.single p ((b.mult : ℕ) * ((b.deg : ℕ) / p.1)) ∧ (p.1 : ℕ) ∣ (b.deg : ℕ) := by
  classical
  refine ⟨fun h ↦ ?_, by rintro ⟨p, rfl, hkd⟩; rw [pgenCoeffNat_single_dvd hkd]; exact p.1.ne_zero⟩
  have hc : e.support.card = 1 ∧ monoDeg e = b.size ∧ ∀ p ∈ e.support, (b.mult : ℕ) ∣ e p :=
    by_contra fun hc ↦ h (ite_eq_right hc)
  obtain ⟨p, hp⟩ := card_eq_one.mp hc.1; obtain ⟨m, hm⟩ := hc.2.2 p (hp ▸ mem_singleton_self p)
  have hd : (p.1 : ℕ) * m = (b.deg : ℕ) := Nat.mul_right_cancel b.mult.pos (by
    rw [mul_assoc, mul_comm m _, ← hm, ← show monoDeg e = (p.1 : ℕ) * e p from by
      rw [monoDeg, Finsupp.sum, hp, sum_singleton], hc.2.1, polyBlock_size_eq])
  exact ⟨p, (show e p = (b.mult : ℕ) * ((b.deg : ℕ) / p.1) by
    rw [hm, ← hd, Nat.mul_div_cancel_left _ p.1.pos]) ▸ eq_single_of_support_eq_singleton e hp,
    ⟨m, hd.symm⟩⟩
/-- Power-sum divisor decomposition: `P_{d^r} = ∑_{k ∣ d} k * p_{r * d / k}(x_{k*})`. -/
theorem evalBlock_PGen_eq_sum_divisors {R : Type*} [CommRing R] (b : PolyBlock) :
    evalBlock (PGen R) b = ∑ k ∈ (b.deg : ℕ).divisors.attach,
      (k.1 : R) • rowEmbed R (⟨k.1, Nat.pos_of_mem_divisors k.2⟩ : ℕ+) (DirectSum.of _
        ((b.mult : ℕ) * (b.deg : ℕ) / k.1) (TauCeti.stablePsum R (by
          have hkd := Nat.dvd_of_mem_divisors k.2; rw [Nat.mul_div_assoc _ hkd]
          exact (Nat.mul_pos b.mult.pos (Nat.div_pos (Nat.le_of_dvd b.deg.pos hkd)
            (Nat.pos_of_mem_divisors k.2))).ne'))) := by
  classical
  ext e; rw [coeff_evalBlock_PGen_eq, ← Subalgebra.val_apply (PSym R), map_sum, map_sum]
  have hrhs (k : (b.deg : ℕ).divisors) :
      ((PSym R).val ((k.1 : R) • rowEmbed R (⟨k.1, Nat.pos_of_mem_divisors k.2⟩ : ℕ+)
        (DirectSum.of _ ((b.mult : ℕ) * (b.deg : ℕ) / k.1) (TauCeti.stablePsum R (by
          have hkd := Nat.dvd_of_mem_divisors k.2; rw [Nat.mul_div_assoc _ hkd]
          exact (Nat.mul_pos b.mult.pos (Nat.div_pos (Nat.le_of_dvd b.deg.pos hkd)
            (Nat.pos_of_mem_divisors k.2))).ne'))))).coeff e =
      (k.1 : R) * if (∀ p ∈ e.support, (p.1 : ℕ) = k.1) ∧ e.support.card = 1 ∧
        e.degree = (b.mult : ℕ) * (b.deg : ℕ) / k.1 then 1 else 0 := by
    rw [map_smul (PSym R).val, coeff_smul, Subalgebra.val_apply]
    refine (congrArg ((k.1 : R) * ·) (coeff_rowEmbed_of_stablePsum
      (⟨k.1, Nat.pos_of_mem_divisors k.2⟩ : ℕ+) _ e)).trans ?_
    classical
    split_ifs with h1 h2 h2
    exacts [rfl, absurd ⟨fun p hp ↦ congrArg Subtype.val (h1.1 p hp), h1.2⟩ h2,
      absurd ⟨fun p hp ↦ Subtype.ext (h2.1 p hp), h2.2⟩ h1, rfl]
  simp_rw [hrhs]
  by_cases hnz : pgenCoeffNat b e = 0
  · rw [hnz, Nat.cast_zero]; symm; refine sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right, mul_zero]; rintro ⟨hrow, hcard, hdeg⟩
    obtain ⟨p, hp⟩ := card_eq_one.mp hcard; have hp1 := hrow p (hp ▸ mem_singleton_self p)
    have hpd : (p.1 : ℕ) ∣ (b.deg : ℕ) := hp1 ▸ Nat.dvd_of_mem_divisors k.2
    exact absurd hnz (pgenCoeffNat_ne_zero_iff.mpr ⟨p, (show e p = (b.mult : ℕ) *
      ((b.deg : ℕ) / p.1) by rw [← Nat.mul_div_assoc _ hpd, hp1, ← hdeg, Finsupp.degree_apply,
        hp, sum_singleton]) ▸ eq_single_of_support_eq_singleton e hp, hpd⟩)
  · obtain ⟨p, rfl, hkd⟩ := pgenCoeffNat_ne_zero_iff.mp hnz
    have hpos : (b.mult : ℕ) * ((b.deg : ℕ) / (p.1 : ℕ)) ≠ 0 :=
      (Nat.mul_pos b.mult.pos (Nat.div_pos (Nat.le_of_dvd b.deg.pos hkd) p.1.pos)).ne'
    let k₀ : (b.deg : ℕ).divisors := ⟨p.1, Nat.mem_divisors.mpr ⟨hkd, b.deg.ne_zero⟩⟩
    rw [pgenCoeffNat_single_dvd hkd]; symm
    refine (sum_eq_single k₀ (fun k _ hne ↦ by
      rw [ite_eq_right, mul_zero]; exact fun h ↦ hne (Subtype.ext (h.1 p (by simp [hpos])).symm))
      fun hnm ↦ absurd (mem_attach _ k₀) hnm).trans ?_
    rw [ite_eq_left ⟨fun q hq ↦ congrArg (fun x : ℕ+ × ℕ+ ↦ (x.1 : ℕ))
        (mem_singleton.mp (Finsupp.support_single p hpos ▸ hq)),
      by simp [hpos], by simp [k₀, Nat.mul_div_assoc _ hkd]⟩, mul_one]

end Papers.arxiv_2510_12723
