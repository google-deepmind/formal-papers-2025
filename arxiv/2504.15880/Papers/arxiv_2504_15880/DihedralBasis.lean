module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "On key exchange
   protocol based on Two-side multiplication action", arXiv:2504.15880 (v2),
   https://arxiv.org/abs/2504.15880v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2504_15880.DihedralProtocol

/-!
# Explicit Bases and End-to-End Dihedral Linear Cryptanalysis

This module formalizes Equations (13)–(15) and the end-to-end linear cryptanalysis of the dihedral
twisted group ring key exchange protocol from Section 2.2 (`\subsection{Finite ring}`,
lines 442–455) of Alvaro Otero Sanchez, *On key exchange protocol based on Two-side multiplication
action* (`arXiv:2504.15880v2`):

1. **Symmetric reflection basis elements and $K$-bases of $R_1$ and $A_2$**:
   - `dihedralSymRefl` and `dihedralSymRefl_mem_dihedralA2`: the symmetric reflection sums
     $(x^j + x^{-j}) y = \overline{x^j y} + \overline{x^{-j} y} \in A_2$.
   - `dihedralR1KBasis`: the canonical $K$-basis $\{\overline{x^j} : j \in \mathrm{Fin}\ m\}$ of
     $R_1 = K C_m$.
   - `dihedralA2KBasisOdd`: for odd $m$, the $K$-basis of $A_2$ consisting of $\overline{y}$ and
     $(x^j + x^{m - j}) y$ for $1 \le j \le (m - 1) / 2$.
   - `dihedralA2KBasisEven`: for even $m$, the $K$-basis of $A_2$ consisting of $\overline{y}$,
     $\overline{x^{m/2} y}$, and $(x^j + x^{m - j}) y$ for $1 \le j \le (m - 2) / 2$.
2. **Explicit $F$-bases via `PowerBasis F K` and finite-field primitive roots over `ZMod p`**:
   - `dihedralR1FBasis` (Equation (13)), `dihedralA2FBasisOdd` (repaired Equation (14) for odd
     $m$), and `dihedralA2FBasisEven` (repaired Equation (15) for even $m$), obtained via
     `Module.Basis.smulTower` from a power basis `pb : PowerBasis F K` with `pb.gen = (t : K)`.
   - `powerBasisOfPrimitiveRoot`: given a finite field `K` of prime characteristic `p` and a
     primitive `(Fintype.card K - 1)`-th root of unity `t : Kˣ`, constructs `PowerBasis (ZMod p) K`
     with `.gen = (t : K)` and `.dim = Module.finrank (ZMod p) K`.
3. **End-to-end dihedral linear cryptanalysis (lines 442–455)**:
   - `dihedral_attack_exists_solution_odd`, `dihedral_full_cryptanalysis_odd`,
     `dihedral_attack_exists_solution_even`, `dihedral_full_cryptanalysis_even`: proving both
     existence of a solution $z$ to the $F$-linear system for $p_A = g_1 h k_1$ in the explicit
     bases of Equations (13)–(15) and recovery of the shared secret key $K_A = K_B$ from $p_B$
     for any solution $z$.

## Source correspondence and parity/reflection correction

In `Arkiv.tex` lines 448–453, Equations (14)–(15) swap the odd and
even parity labels on $m$ (listing $x^{m/2}$ under odd $m$ and omitting it under even $m$) and omit
the reflection factor $y$. Here `dihedralA2KBasisOdd` / `dihedralA2FBasisOdd` formalize the true
basis for odd $m$, and `dihedralA2KBasisEven` / `dihedralA2FBasisEven` formalize the true basis
for even $m$, matching the symmetric reflection subspace $A_2 \le R_2$ from line 407.
-/

@[expose] public section

namespace Papers.arxiv_2504_15880

section SymmetricReflectionAndKBases

variable {m : ℕ} [NeZero m] {K : Type*} [CommRing K] (t : Kˣ) [Fact (t ^ m = 1)]

/-- Symmetric reflection element $(x^j + x^{-j}) y = \overline{x^j y} + \overline{x^{-j} y}$ in
$K^\alpha D_{2m}$. -/
noncomputable def dihedralSymRefl (j : ZMod m) : DihedralTwistedRing m t :=
  TauCeti.TwistedMonoidAlgebra.of (dihedralRefl j) +
    TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-j))

/-- Definitional equality for `dihedralSymRefl`. -/
theorem dihedralSymRefl_def (j : ZMod m) :
    dihedralSymRefl t j =
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl j) +
        TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-j)) := rfl

/-- Every symmetric reflection `dihedralSymRefl t j` lies in the submodule $A_2 \le R_2$. -/
theorem dihedralSymRefl_mem_dihedralA2 (j : ZMod m) :
    dihedralSymRefl t j ∈ dihedralA2Submodule t := by
  refine ⟨fun i ↦ (if i = j then 1 else 0) + (if i = -j then 1 else 0), fun i ↦ ?_, ?_⟩
  · have h1 : (-i = j) ↔ (i = -j) := neg_eq_iff_eq_neg
    have h2 : (-i = -j) ↔ (i = j) := neg_inj
    simp only [h1, h2, add_comm]
  · simp only [dihedralSymRefl_def, mkDihedralR2_def, add_smul, Finset.sum_add_distrib, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma of_dihedralRefl_mem_dihedralA2 {a : ZMod m} (ha : -a = a) :
    (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl a) : DihedralTwistedRing m t) ∈
      dihedralA2Submodule t :=
  ⟨fun i ↦ if i = a then 1 else 0, fun i ↦ by
    simp only [show (-i = a) ↔ (i = a) by rw [neg_eq_iff_eq_neg, ha]], by simp [mkDihedralR2_def]⟩

omit [NeZero m] in
private lemma fin_natCast_zmod_inj : Function.Injective (fun j : Fin m ↦ ((j : ℕ) : ZMod m)) := by
  intro i j hij
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hval
  exact Fin.ext hval

private lemma sum_fin_eq_sum_zmod (f : ZMod m → DihedralTwistedRing m t) :
    ∑ j : Fin m, f (j : ZMod m) = ∑ i : ZMod m, f i := by
  refine Fintype.sum_bijective (fun j : Fin m ↦ ((j : ℕ) : ZMod m)) ?_ _ _ fun _ ↦ rfl
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fin_natCast_zmod_inj, by simp⟩

/-- The canonical $K$-basis $\{\overline{x^j} : j \in \mathrm{Fin}\ m\}$ of the rotation subspace
$R_1 = K C_m$. -/
noncomputable def dihedralR1KBasis :
    Module.Basis (Fin m) K (dihedralR1Submodule (m := m) t) :=
  have hmem : ∀ j : Fin m,
      (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j : ZMod m)) : DihedralTwistedRing m t) ∈
        dihedralR1Submodule t :=
    fun j ↦ ⟨fun i ↦ if i = (j : ZMod m) then 1 else 0, by simp [mkDihedralR1_def]⟩
  have hli : LinearIndependent K (fun j : Fin m ↦
      (⟨TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j : ZMod m)), hmem j⟩ :
        dihedralR1Submodule t)) := by
    refine LinearIndependent.of_comp (dihedralR1Submodule t).subtype ?_
    have hbas : LinearIndependent K (fun g : DihedralGroup m ↦
        (TauCeti.TwistedMonoidAlgebra.of g : DihedralTwistedRing m t)) := by
      rw [show (fun g : DihedralGroup m ↦
          (TauCeti.TwistedMonoidAlgebra.of g : DihedralTwistedRing m t)) =
          ⇑(TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) (dihedralCocycle (m := m) t))
        from funext fun g ↦ (TauCeti.TwistedMonoidAlgebra.basis_apply K (DihedralGroup m) _ g).symm]
      exact (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) _).linearIndependent
    exact hbas.comp _ (fun i j h ↦ fin_natCast_zmod_inj (DihedralGroup.r.inj h))
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun j : Fin m ↦
      (⟨TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j : ZMod m)), hmem j⟩ :
        dihedralR1Submodule t)) := by
    rintro ⟨x, r, rfl⟩ _
    have hsum : (⟨mkDihedralR1 t r, ⟨r, rfl⟩⟩ : dihedralR1Submodule t) =
        ∑ j : Fin m, r (j : ZMod m) •
          ⟨TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j : ZMod m)), hmem j⟩ := by
      apply Subtype.ext
      simp only [mkDihedralR1_def, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact (sum_fin_eq_sum_zmod t fun i ↦
        r i • (TauCeti.TwistedMonoidAlgebra.of (dihedralRot i) : DihedralTwistedRing m t)).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  Module.Basis.mk hli hsp

@[simp]
theorem coe_dihedralR1KBasis_apply (j : Fin m) :
    (dihedralR1KBasis t j : DihedralTwistedRing m t) =
      TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j : ZMod m)) := by
  simp [dihedralR1KBasis]

omit [NeZero m] in
private lemma natCast_zmod_ne_zero {n : ℕ} (hn0 : 0 < n) (hnm : n < m) : (n : ZMod m) ≠ 0 :=
  fun h ↦ absurd (Nat.le_of_dvd hn0 ((ZMod.natCast_eq_zero_iff n m).mp h)) (not_le_of_gt hnm)

omit [NeZero m] in
private lemma natCast_zmod_ne_neg {n : ℕ} (hn0 : 0 < n) (h2n : 2 * n < m) :
    (n : ZMod m) ≠ -(n : ZMod m) := by
  intro h
  have h2 : ((2 * n : ℕ) : ZMod m) = 0 := by rw [two_mul, Nat.cast_add, eq_neg_iff_add_eq_zero.mp h]
  exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (2 * n) m).mp h2))
    (not_le_of_gt h2n)

omit [NeZero m] in
private lemma natCast_zmod_symm_inj {a b : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (habm : a + b < m)
    (hab : (a : ZMod m) = (b : ZMod m) ∨ (a : ZMod m) = -(b : ZMod m)) : a = b := by
  rcases hab with h | h
  · have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  · have hsum : ((a + b : ℕ) : ZMod m) = 0 := by rw [Nat.cast_add, eq_neg_iff_add_eq_zero.mp h]
    exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ m).mp hsum))
      (not_le_of_gt habm)

private lemma symRefl_sum_zmod {ι : Type*} [Fintype ι] (f : ι → ZMod m) (g : ι → K)
    (hf : ∀ j, f j ≠ -(f j)) :
    ∑ j : ι, ∑ i : ZMod m,
        (if i = f j ∨ i = -(f j) then
          g j • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i) : DihedralTwistedRing m t)
        else 0) =
      ∑ j : ι, g j • dihedralSymRefl t (f j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (f j)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(hf j).symm, Finset.mem_univ _⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase (f j)).erase (-(f j)),
      (if i = f j ∨ i = -(f j) then
        g j • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i) : DihedralTwistedRing m t)
      else 0) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h2 := (Finset.mem_erase.mp hi).1
    rw [ite_eq_right_iff.mpr (fun h ↦ (h.elim h1 h2).elim)]
  rw [hrest, add_zero, ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl rfl)).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr rfl)).elim), ← smul_add, dihedralSymRefl_def]

private theorem symmPartition_li {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (a : ι₁ → ZMod m) (b : ι₂ → ZMod m) (ha : Function.Injective a)
    (hb_ne_neg : ∀ j, b j ≠ -(b j)) (hb_inj : ∀ j k, b j = b k ∨ b j = -(b k) → j = k)
    (hab : ∀ i j, a i ≠ b j ∧ a i ≠ -(b j)) :
    LinearIndependent K (Sum.elim
      (fun i ↦ (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (a i)) : DihedralTwistedRing m t))
      (fun j ↦ dihedralSymRefl t (b j))) := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfun : (fun g : DihedralGroup m ↦
      (TauCeti.TwistedMonoidAlgebra.of g : DihedralTwistedRing m t)) =
      ⇑(TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) (dihedralCocycle (m := m) t)) :=
    funext fun g ↦ (TauCeti.TwistedMonoidAlgebra.basis_apply K (DihedralGroup m) _ g).symm
  have hbas : LinearIndependent K (fun g : DihedralGroup m ↦
      (TauCeti.TwistedMonoidAlgebra.of g : DihedralTwistedRing m t)) := by
    rw [hfun]
    exact (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) _).linearIndependent
  have hli := Fintype.linearIndependent_iff.1
    (hbas.comp dihedralRefl (fun x y h ↦ neg_inj.1 (DihedralGroup.sr.inj h)))
  let d : ZMod m → K := fun z ↦ (∑ i : ι₁, if z = a i then c (Sum.inl i) else 0) +
    ∑ j : ι₂, if z = b j ∨ z = -(b j) then c (Sum.inr j) else 0
  have hd : ∑ z : ZMod m,
      d z • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) : DihedralTwistedRing m t) = 0 := by
    have hsplit : ∀ z : ZMod m,
        d z • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) : DihedralTwistedRing m t) =
          (∑ i : ι₁, if z = a i then
            c (Sum.inl i) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0) +
          ∑ j : ι₂, if z = b j ∨ z = -(b j) then
            c (Sum.inr j) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0 := fun z ↦ by
      dsimp only [d]; rw [add_smul, Finset.sum_smul, Finset.sum_smul]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have hL : (∑ i : ι₁, ∑ z : ZMod m, if z = a i then
        c (Sum.inl i) •
          (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) : DihedralTwistedRing m t) else 0) =
        ∑ i : ι₁, c (Sum.inl i) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (a i)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hL, symRefl_sum_zmod t b (fun j ↦ c (Sum.inr j)) hb_ne_neg]
    simpa [Fintype.sum_sum_type] using hc
  have hd0 := hli d hd
  rintro (i | j)
  · have hi := hd0 (a i); simp only [d] at hi
    rw [Finset.sum_eq_single i
        (fun i' _ hii' ↦ ite_eq_right_iff.mpr fun h ↦ (hii' (ha h.symm)).elim) (by simp),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
        (h.elim (hab i j).1 (hab i j).2).elim),
      add_zero] at hi
    exact hi
  · have hj := hd0 (b j); simp only [d] at hj
    rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ ((hab i j).1 h.symm).elim),
      zero_add,
      Finset.sum_eq_single j
        (fun j' _ hjj' ↦ ite_eq_right_iff.mpr fun h ↦ (hjj' (hb_inj j j' h).symm).elim) (by simp),
      ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl rfl)).elim)] at hj
    exact hj

private theorem symmPartition_span {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₁ → ZMod m) (b : ι₂ → ZMod m) (ha : Function.Injective a)
    (hb_ne_neg : ∀ j, b j ≠ -(b j)) (hb_inj : ∀ j k, b j = b k ∨ b j = -(b k) → j = k)
    (hab : ∀ i j, a i ≠ b j ∧ a i ≠ -(b j))
    (hcov : ∀ z : ZMod m, (∃ i, z = a i) ∨ ∃ j, z = b j ∨ z = -(b j))
    {r : ZMod m → K} (hr : ∀ z, r (-z) = r z) :
    mkDihedralR2 t r =
      (∑ i : ι₁, r (a i) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (a i))) +
        ∑ j : ι₂, r (b j) • dihedralSymRefl t (b j) := by
  classical
  have hsplit : ∀ z : ZMod m,
      r z • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) : DihedralTwistedRing m t) =
        (∑ i : ι₁, if z = a i then
          r (a i) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0) +
        ∑ j : ι₂, if z = b j ∨ z = -(b j) then
          r (b j) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0 := fun z ↦ by
    rcases hcov z with ⟨i, rfl⟩ | ⟨j, hbj⟩
    · rw [Finset.sum_eq_single i
          (fun i' _ hii' ↦ ite_eq_right_iff.mpr fun h ↦ (hii' (ha h.symm)).elim) (by simp),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Finset.sum_eq_zero (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
          (h.elim (hab i j).1 (hab i j).2).elim),
        add_zero]
    · have hno2 : ∀ j' : ι₂, j' ≠ j → ¬(z = b j' ∨ z = -(b j')) := fun j' hjj' hz ↦ by
        rcases hbj with rfl | rfl <;> rcases hz with h | h
        · exact hjj' (hb_inj j j' (Or.inl h)).symm
        · exact hjj' (hb_inj j j' (Or.inr h)).symm
        · exact hjj' (hb_inj j j' (Or.inr (neg_eq_iff_eq_neg.mp h))).symm
        · exact hjj' (hb_inj j j' (Or.inl (neg_inj.mp h))).symm
      rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
          (hbj.elim (fun h1 ↦ (hab i j).1 (h.symm.trans h1))
            (fun h2 ↦ (hab i j).2 (h.symm.trans h2))).elim),
        zero_add,
        Finset.sum_eq_single j
          (fun j' _ hjj' ↦ ite_eq_right_iff.mpr fun h ↦ (hno2 j' hjj' h).elim) (by simp),
        ite_eq_left_iff.mpr (fun h ↦ (h hbj).elim)]
      rcases hbj with rfl | rfl <;> [rfl; rw [hr]]
  calc
    mkDihedralR2 t r
      = ∑ z : ZMod m,
          ((∑ i : ι₁, if z = a i then
            r (a i) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0) +
          ∑ j : ι₂, if z = b j ∨ z = -(b j) then
            r (b j) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0) :=
        Finset.sum_congr rfl fun z _ ↦ hsplit z
    _ = (∑ i : ι₁, ∑ z : ZMod m, if z = a i then
          r (a i) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0) +
        ∑ j : ι₂, ∑ z : ZMod m, if z = b j ∨ z = -(b j) then
          r (b j) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl z) else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]; conv_lhs => arg 2; rw [Finset.sum_comm]
    _ = (∑ i : ι₁, r (a i) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (a i))) +
        ∑ j : ι₂, r (b j) • dihedralSymRefl t (b j) := by
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by simp
        · exact symRefl_sum_zmod t b (fun j ↦ r (b j)) hb_ne_neg

private lemma zmod_symm_range_mem {k : ℕ} (i : ZMod m) (hi0 : i ≠ 0)
    (hhi : i.val ≤ k ∨ m - i.val ≤ k) :
    ∃ j : Fin k, i = ((j.1 + 1 : ℕ) : ZMod m) ∨ i = -((j.1 + 1 : ℕ) : ZMod m) := by
  have hi_pos : 0 < i.val :=
    Nat.pos_of_ne_zero fun hz ↦ hi0 (by rw [← ZMod.natCast_zmod_val i, hz, Nat.cast_zero])
  have hi_lt : i.val < m := ZMod.val_lt i
  rcases hhi with h | h
  · exact ⟨⟨i.val - 1, by omega⟩, Or.inl (by rw [Nat.sub_add_cancel hi_pos, ZMod.natCast_zmod_val])⟩
  · refine ⟨⟨m - i.val - 1, by omega⟩, Or.inr ?_⟩
    rw [Nat.sub_add_cancel (by omega), Nat.cast_sub hi_lt.le, ZMod.natCast_self, zero_sub,
      ZMod.natCast_zmod_val, neg_neg]

theorem symmPartition_basis_spec {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (a : ι₁ → ZMod m) (b : ι₂ → ZMod m)
    (hspec : (∀ i, -(a i) = a i) ∧ Function.Injective a ∧ (∀ j, b j ≠ -(b j)) ∧
      (∀ j k, b j = b k ∨ b j = -(b k) → j = k) ∧ (∀ i j, a i ≠ b j ∧ a i ≠ -(b j)) ∧
      (∀ z : ZMod m, (∃ i, z = a i) ∨ ∃ j, z = b j ∨ z = -(b j))) :
    let vec : ι₁ ⊕ ι₂ → DihedralTwistedRing m t := Sum.elim
      (fun i ↦ TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (a i)))
      (fun j ↦ dihedralSymRefl t (b j))
    ∃ hmem : ∀ x, vec x ∈ dihedralA2Submodule t,
      LinearIndependent K (fun x ↦ (⟨vec x, hmem x⟩ : dihedralA2Submodule t)) ∧
        ⊤ ≤ Submodule.span K (Set.range fun x ↦ (⟨vec x, hmem x⟩ : dihedralA2Submodule t)) := by
  classical
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  let vec : ι₁ ⊕ ι₂ → DihedralTwistedRing m t := Sum.elim
    (fun i ↦ TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (a i)))
    (fun j ↦ dihedralSymRefl t (b j))
  have hmem : ∀ x, vec x ∈ dihedralA2Submodule t := by
    rintro (i | j)
    · exact of_dihedralRefl_mem_dihedralA2 t (hspec.1 i)
    · exact dihedralSymRefl_mem_dihedralA2 t (b j)
  refine ⟨hmem, LinearIndependent.of_comp (dihedralA2Submodule t).subtype
    (symmPartition_li t a b hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1), ?_⟩
  rintro ⟨x, r, hr, rfl⟩ _
  have hsum : (⟨mkDihedralR2 t r, ⟨r, hr, rfl⟩⟩ : dihedralA2Submodule t) =
      (∑ i : ι₁, r (a i) • ⟨vec (Sum.inl i), hmem (Sum.inl i)⟩) +
        ∑ j : ι₂, r (b j) • ⟨vec (Sum.inr j), hmem (Sum.inr j)⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower, vec]
    exact symmPartition_span t a b hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1
      hspec.2.2.2.2.2 hr
  rw [hsum]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i,
      rfl⟩))
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j,
      rfl⟩))

/-- For odd $m$, the canonical $K$-basis of $A_2$ consisting of $\overline{y}$ together with
$(x^{j+1} + x^{m-(j+1)}) y$ for $0 \le j < (m - 1)/2$. -/
noncomputable def dihedralA2KBasisOdd (hm : Odd m) :
    Module.Basis (Unit ⊕ Fin ((m - 1) / 2)) K (dihedralA2Submodule (m := m) t) :=
  have hspec :
      let a : Unit → ZMod m := fun _ ↦ 0
      let b : Fin ((m - 1) / 2) → ZMod m := fun j ↦ ((j.1 + 1 : ℕ) : ZMod m)
      (∀ i, -(a i) = a i) ∧ Function.Injective a ∧ (∀ j, b j ≠ -(b j)) ∧
        (∀ j k, b j = b k ∨ b j = -(b k) → j = k) ∧ (∀ i j, a i ≠ b j ∧ a i ≠ -(b j)) ∧
        (∀ z : ZMod m, (∃ i, z = a i) ∨ ∃ j, z = b j ∨ z = -(b j)) := by
    rcases hm with ⟨r, rfl⟩
    refine ⟨fun _ ↦ neg_zero, fun _ _ _ ↦ rfl,
      fun j ↦ natCast_zmod_ne_neg (Nat.succ_pos j.1) (by omega),
      fun j k h ↦ Fin.ext (Nat.succ.inj (natCast_zmod_symm_inj (Nat.succ_pos j.1)
        (Nat.succ_pos k.1) (by omega) h)),
      fun _ j ↦ ⟨(natCast_zmod_ne_zero (Nat.succ_pos j.1) (by omega)).symm,
        fun h ↦ natCast_zmod_ne_zero (Nat.succ_pos j.1) (by omega) (neg_eq_zero.mp h.symm)⟩,
      fun i ↦ ?_⟩
    by_cases hi0 : i = 0
    · exact Or.inl ⟨(), hi0⟩
    · exact Or.inr (zmod_symm_range_mem i hi0 (by have := ZMod.val_lt i; omega))
  let h := symmPartition_basis_spec t (fun _ ↦ 0) (fun j ↦ ((j.1 + 1 : ℕ) : ZMod m)) hspec
  Module.Basis.mk h.2.1 h.2.2

@[simp]
theorem coe_dihedralA2KBasisOdd_inl (hm : Odd m) :
    (dihedralA2KBasisOdd t hm (Sum.inl ()) : DihedralTwistedRing m t) =
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (0 : ZMod m)) := by
  simp [dihedralA2KBasisOdd]

@[simp]
theorem coe_dihedralA2KBasisOdd_inr (hm : Odd m) (j : Fin ((m - 1) / 2)) :
    (dihedralA2KBasisOdd t hm (Sum.inr j) : DihedralTwistedRing m t) =
      dihedralSymRefl t ((j.1 + 1 : ℕ) : ZMod m) := by
  simp [dihedralA2KBasisOdd]

/-- For even $m$, the canonical $K$-basis of $A_2$ consisting of $\overline{y}$,
$\overline{x^{m/2} y}$, and $(x^{j+1} + x^{m-(j+1)}) y$ for $0 \le j < (m - 2)/2$. -/
noncomputable def dihedralA2KBasisEven (hm : Even m) :
    Module.Basis ((Unit ⊕ Unit) ⊕ Fin ((m - 2) / 2)) K (dihedralA2Submodule (m := m) t) :=
  have hspec :
      let a : Unit ⊕ Unit → ZMod m := Sum.elim (fun _ ↦ 0) (fun _ ↦ ((m / 2 : ℕ) : ZMod m))
      let b : Fin ((m - 2) / 2) → ZMod m := fun j ↦ ((j.1 + 1 : ℕ) : ZMod m)
      (∀ i, -(a i) = a i) ∧ Function.Injective a ∧ (∀ j, b j ≠ -(b j)) ∧
        (∀ j k, b j = b k ∨ b j = -(b k) → j = k) ∧ (∀ i j, a i ≠ b j ∧ a i ≠ -(b j)) ∧
        (∀ z : ZMod m, (∃ i, z = a i) ∨ ∃ j, z = b j ∨ z = -(b j)) := by
    rcases hm with ⟨r, rfl⟩
    have hr : r ≠ 0 := fun hr0 ↦ NeZero.ne (r + r) (by omega)
    have hhalf_eq : (r + r) / 2 = r := by omega
    have hhalf_neg : -(((r + r) / 2 : ℕ) : ZMod (r + r)) =
        (((r + r) / 2 : ℕ) : ZMod (r + r)) := by
      rw [hhalf_eq, neg_eq_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_self]
    have hhalf_ne0 : (((r + r) / 2 : ℕ) : ZMod (r + r)) ≠ 0 := by
      rw [hhalf_eq]; exact natCast_zmod_ne_zero (by omega) (by omega)
    have hne_half : ∀ j : Fin (((r + r) - 2) / 2),
        ((j.1 + 1 : ℕ) : ZMod (r + r)) ≠ (((r + r) / 2 : ℕ) : ZMod (r + r)) := fun j h ↦ by
      have hval := congrArg ZMod.val h
      rw [hhalf_eq, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
    refine ⟨fun u ↦ by rcases u with ⟨⟩ | ⟨⟩ <;> [exact neg_zero; exact hhalf_neg],
      fun u v huv ↦ by
        rcases u with ⟨⟩ | ⟨⟩ <;> rcases v with ⟨⟩ | ⟨⟩ <;>
          first | rfl | exact False.elim (hhalf_ne0 huv.symm) | exact False.elim (hhalf_ne0 huv),
      fun j ↦ natCast_zmod_ne_neg (Nat.succ_pos j.1) (by omega),
      fun j k h ↦ Fin.ext (Nat.succ.inj (natCast_zmod_symm_inj (Nat.succ_pos j.1)
        (Nat.succ_pos k.1) (by omega) h)),
      fun u j ↦ by
        rcases u with ⟨⟩ | ⟨⟩
        · exact ⟨(natCast_zmod_ne_zero (Nat.succ_pos j.1) (by omega)).symm,
            fun h ↦ natCast_zmod_ne_zero (Nat.succ_pos j.1) (by omega) (neg_eq_zero.mp h.symm)⟩
        · exact ⟨(hne_half j).symm, fun h ↦ hne_half j (by
            dsimp only [Sum.elim_inr] at h; rw [← hhalf_neg]; exact neg_eq_iff_eq_neg.mp h.symm)⟩,
      fun i ↦ ?_⟩
    by_cases hi0 : i = 0
    · exact Or.inl ⟨Sum.inl (), hi0⟩
    · by_cases hihalf : i = (((r + r) / 2 : ℕ) : ZMod (r + r))
      · exact Or.inl ⟨Sum.inr (), hihalf⟩
      · have hi_ne : i.val ≠ r := fun h ↦ hihalf (by rw [hhalf_eq, ← ZMod.natCast_zmod_val i, h])
        exact Or.inr (zmod_symm_range_mem i hi0 (by have := ZMod.val_lt i; omega))
  let h := symmPartition_basis_spec t (Sum.elim (fun _ ↦ 0) (fun _ ↦ ((m / 2 : ℕ) : ZMod m)))
    (fun j ↦ ((j.1 + 1 : ℕ) : ZMod m)) hspec
  Module.Basis.mk h.2.1 h.2.2

@[simp]
theorem coe_dihedralA2KBasisEven_inl_inl (hm : Even m) :
    (dihedralA2KBasisEven t hm (Sum.inl (Sum.inl ())) : DihedralTwistedRing m t) =
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (0 : ZMod m)) := by
  simp [dihedralA2KBasisEven]

@[simp]
theorem coe_dihedralA2KBasisEven_inl_inr (hm : Even m) :
    (dihedralA2KBasisEven t hm (Sum.inl (Sum.inr ())) : DihedralTwistedRing m t) =
      TauCeti.TwistedMonoidAlgebra.of (dihedralRefl ((m / 2 : ℕ) : ZMod m)) := by
  simp [dihedralA2KBasisEven]

@[simp]
theorem coe_dihedralA2KBasisEven_inr (hm : Even m) (j : Fin ((m - 2) / 2)) :
    (dihedralA2KBasisEven t hm (Sum.inr j) : DihedralTwistedRing m t) =
      dihedralSymRefl t ((j.1 + 1 : ℕ) : ZMod m) := by
  simp [dihedralA2KBasisEven]

end SymmetricReflectionAndKBases

section BaseFieldBases

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
variable {m : ℕ} [NeZero m] (t : Kˣ) [Fact (t ^ m = 1)]

/-- **Equation (13)**: explicit $F$-basis $\{t^i \overline{x^j} : i < \mathrm{dim}(pb),\ j < m\}$
of $R_1 = K C_m$ obtained from a power basis `pb : PowerBasis F K` with `pb.gen = (t : K)`. -/
noncomputable def dihedralR1FBasis (pb : PowerBasis F K) :
    Module.Basis (Fin pb.dim × Fin m) F ((dihedralR1Submodule (m := m) t).restrictScalars F) :=
  pb.basis.smulTower ((dihedralR1KBasis t).map
    (Submodule.restrictScalarsEquiv F K _ (dihedralR1Submodule t)).symm)

@[simp]
theorem coe_dihedralR1FBasis_apply (pb : PowerBasis F K) (ht : pb.gen = (t : K))
    (i : Fin pb.dim) (j : Fin m) :
    (dihedralR1FBasis t pb (i, j) : DihedralTwistedRing m t) =
      ((t : K) ^ (i : ℕ)) • TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j : ZMod m)) := by
  simp only [dihedralR1FBasis, Module.Basis.smulTower_apply, Module.Basis.map_apply,
    Submodule.restrictScalarsEquiv_symm_apply, pb.basis_eq_pow, ht]
  exact congrArg (((t : K) ^ (i : ℕ)) • ·) (coe_dihedralR1KBasis_apply t j)

/-- **Repaired Equation (14) for odd $m$**: explicit $F$-basis of $A_2$ obtained from a power
basis `pb : PowerBasis F K`. -/
noncomputable def dihedralA2FBasisOdd (pb : PowerBasis F K) (hm : Odd m) :
    Module.Basis (Fin pb.dim × (Unit ⊕ Fin ((m - 1) / 2))) F
      ((dihedralA2Submodule (m := m) t).restrictScalars F) :=
  pb.basis.smulTower ((dihedralA2KBasisOdd t hm).map
    (Submodule.restrictScalarsEquiv F K _ (dihedralA2Submodule t)).symm)

@[simp]
theorem coe_dihedralA2FBasisOdd_inl (pb : PowerBasis F K) (ht : pb.gen = (t : K))
    (hm : Odd m) (i : Fin pb.dim) :
    (dihedralA2FBasisOdd t pb hm (i, Sum.inl ()) : DihedralTwistedRing m t) =
      ((t : K) ^ (i : ℕ)) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (0 : ZMod m)) := by
  simp only [dihedralA2FBasisOdd, Module.Basis.smulTower_apply, Module.Basis.map_apply,
    Submodule.restrictScalarsEquiv_symm_apply, pb.basis_eq_pow, ht]
  exact congrArg (((t : K) ^ (i : ℕ)) • ·) (coe_dihedralA2KBasisOdd_inl t hm)

@[simp]
theorem coe_dihedralA2FBasisOdd_inr (pb : PowerBasis F K) (ht : pb.gen = (t : K))
    (hm : Odd m) (i : Fin pb.dim) (j : Fin ((m - 1) / 2)) :
    (dihedralA2FBasisOdd t pb hm (i, Sum.inr j) : DihedralTwistedRing m t) =
      ((t : K) ^ (i : ℕ)) • dihedralSymRefl t ((j.1 + 1 : ℕ) : ZMod m) := by
  simp only [dihedralA2FBasisOdd, Module.Basis.smulTower_apply, Module.Basis.map_apply,
    Submodule.restrictScalarsEquiv_symm_apply, pb.basis_eq_pow, ht]
  exact congrArg (((t : K) ^ (i : ℕ)) • ·) (coe_dihedralA2KBasisOdd_inr t hm j)

/-- **Repaired Equation (15) for even $m$**: explicit $F$-basis of $A_2$ obtained from a power
basis `pb : PowerBasis F K`. -/
noncomputable def dihedralA2FBasisEven (pb : PowerBasis F K) (hm : Even m) :
    Module.Basis (Fin pb.dim × ((Unit ⊕ Unit) ⊕ Fin ((m - 2) / 2))) F
      ((dihedralA2Submodule (m := m) t).restrictScalars F) :=
  pb.basis.smulTower ((dihedralA2KBasisEven t hm).map
    (Submodule.restrictScalarsEquiv F K _ (dihedralA2Submodule t)).symm)

@[simp]
theorem coe_dihedralA2FBasisEven_inl_inl (pb : PowerBasis F K) (ht : pb.gen = (t : K))
    (hm : Even m) (i : Fin pb.dim) :
    (dihedralA2FBasisEven t pb hm (i, Sum.inl (Sum.inl ())) : DihedralTwistedRing m t) =
      ((t : K) ^ (i : ℕ)) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (0 : ZMod m)) := by
  simp only [dihedralA2FBasisEven, Module.Basis.smulTower_apply, Module.Basis.map_apply,
    Submodule.restrictScalarsEquiv_symm_apply, pb.basis_eq_pow, ht]
  exact congrArg (((t : K) ^ (i : ℕ)) • ·) (coe_dihedralA2KBasisEven_inl_inl t hm)

@[simp]
theorem coe_dihedralA2FBasisEven_inl_inr (pb : PowerBasis F K) (ht : pb.gen = (t : K))
    (hm : Even m) (i : Fin pb.dim) :
    (dihedralA2FBasisEven t pb hm (i, Sum.inl (Sum.inr ())) : DihedralTwistedRing m t) =
      ((t : K) ^ (i : ℕ)) •
        TauCeti.TwistedMonoidAlgebra.of (dihedralRefl ((m / 2 : ℕ) : ZMod m)) := by
  simp only [dihedralA2FBasisEven, Module.Basis.smulTower_apply, Module.Basis.map_apply,
    Submodule.restrictScalarsEquiv_symm_apply, pb.basis_eq_pow, ht]
  exact congrArg (((t : K) ^ (i : ℕ)) • ·) (coe_dihedralA2KBasisEven_inl_inr t hm)

@[simp]
theorem coe_dihedralA2FBasisEven_inr (pb : PowerBasis F K) (ht : pb.gen = (t : K))
    (hm : Even m) (i : Fin pb.dim) (j : Fin ((m - 2) / 2)) :
    (dihedralA2FBasisEven t pb hm (i, Sum.inr j) : DihedralTwistedRing m t) =
      ((t : K) ^ (i : ℕ)) • dihedralSymRefl t ((j.1 + 1 : ℕ) : ZMod m) := by
  simp only [dihedralA2FBasisEven, Module.Basis.smulTower_apply, Module.Basis.map_apply,
    Submodule.restrictScalarsEquiv_symm_apply, pb.basis_eq_pow, ht]
  exact congrArg (((t : K) ^ (i : ℕ)) • ·) (coe_dihedralA2KBasisEven_inr t hm j)

end BaseFieldBases

section PrimitiveRootPowerBasis

/-- Given a finite field $K$ over $\mathbb{F}_p$ and a primitive $(|K| - 1)$-th root of unity
$t \in K^\times$, $K = \mathbb{F}_p(t)$ has a canonical `PowerBasis (ZMod p) K` with generator `t`
and dimension `Module.finrank (ZMod p) K`. -/
noncomputable def powerBasisOfPrimitiveRoot {K : Type*} [Field K] [Fintype K] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) K] (t : Kˣ)
    (ht : IsPrimitiveRoot (t : K) (Fintype.card K - 1)) :
    PowerBasis (ZMod p) K := by
  let L := IntermediateField.adjoin (ZMod p) {(t : K)}
  have hint : IsIntegral (ZMod p) (t : K) := Algebra.IsIntegral.isIntegral (t : K)
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem L
    · have hq0 : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
      have : NeZero (Fintype.card K - 1) := ⟨hq0.ne'⟩
      obtain ⟨k, _, rfl⟩ := ht.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx)
      exact pow_mem (IntermediateField.subset_adjoin (ZMod p) {(t : K)} (Set.mem_singleton _)) k
  let pb₀ := PowerBasis.ofAdjoinSimpleEqTop hint htop
  exact
    { gen := (t : K)
      dim := Module.finrank (ZMod p) K
      basis := pb₀.basis.reindex (finCongr pb₀.finrank.symm)
      basis_eq_pow := fun i ↦ by
        rw [Module.Basis.reindex_apply, pb₀.basis_eq_pow, PowerBasis.ofAdjoinSimpleEqTop_gen]; rfl }

@[simp]
theorem powerBasisOfPrimitiveRoot_gen {K : Type*} [Field K] [Fintype K] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) K] (t : Kˣ)
    (ht : IsPrimitiveRoot (t : K) (Fintype.card K - 1)) :
    (powerBasisOfPrimitiveRoot p t ht).gen = (t : K) := rfl

@[simp]
theorem powerBasisOfPrimitiveRoot_dim {K : Type*} [Field K] [Fintype K] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) K] (t : Kˣ)
    (ht : IsPrimitiveRoot (t : K) (Fintype.card K - 1)) :
    (powerBasisOfPrimitiveRoot p t ht).dim = Module.finrank (ZMod p) K := rfl

end PrimitiveRootPowerBasis

section DihedralCryptanalysis

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
variable {m : ℕ} [NeZero m] (t : Kˣ) [Fact (t ^ m = 1)]

private lemma mem_span_coe_basis {ι : Type*} {S : Submodule K (DihedralTwistedRing m t)}
    (b : Module.Basis ι F (S.restrictScalars F)) {x : DihedralTwistedRing m t} (hx : x ∈ S) :
    x ∈ Submodule.span F (Set.range fun i : ι ↦ (b i : DihedralTwistedRing m t)) := by
  have hx' : (⟨x, hx⟩ : S.restrictScalars F) ∈ Submodule.span F (Set.range b) := b.mem_span ⟨x, hx⟩
  have hmap : x ∈ (Submodule.span F (Set.range b)).map (S.restrictScalars F).subtype :=
    ⟨⟨x, hx⟩, hx', rfl⟩
  rwa [Submodule.map_span, ← Set.range_comp] at hmap

/-- **Existence of linear-system solution for odd $m$ (Equations (13)–(14))**: for any Alice secret
$(g_1, k_1) \in R_1 \times A_2$ and public element $h$, there exists an $F$-coefficient matrix
$z$ in the explicit bases `dihedralR1FBasis` and `dihedralA2FBasisOdd` such that
$\sum_{i, j} z_{ij} (L_i^1 h L_j^2) = p_A = g_1 h k_1$. -/
theorem dihedral_attack_exists_solution_odd (pb : PowerBasis F K) (hm : Odd m)
    (h : DihedralTwistedRing m t) {g₁ k₁ : DihedralTwistedRing m t}
    (hg₁ : g₁ ∈ dihedralR1 t) (hk₁ : k₁ ∈ dihedralA2 t) :
    ∃ z : (Fin pb.dim × Fin m) → (Fin pb.dim × (Unit ⊕ Fin ((m - 1) / 2))) → F,
      adjointBilinearExpansion z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t)) h
          (fun j ↦ (dihedralA2FBasisOdd t pb hm j : DihedralTwistedRing m t)) =
        twoSidedPublicKey h g₁ k₁ :=
  exists_adjointBilinearExpansion_eq h
    (mem_span_coe_basis t (dihedralR1FBasis t pb) hg₁)
    (mem_span_coe_basis t (dihedralA2FBasisOdd t pb hm) hk₁)

/-- **End-to-end dihedral linear cryptanalysis for odd $m$ (lines 442–455)**: using the explicit
$F$-bases `dihedralR1FBasis` (Equation (13)) and `dihedralA2FBasisOdd` (repaired Equation (14)),
the linear system for $p_A = g_1 h k_1$ always admits a solution $z$, and *any* solution $z$
recovers the shared secret key $K_A = K_B$ from Bob's public key $p_B = g_2 h k_2$. -/
theorem dihedral_full_cryptanalysis_odd (pb : PowerBasis F K) (hm : Odd m)
    (h : DihedralTwistedRing m t) {g₁ g₂ k₁ k₂ : DihedralTwistedRing m t}
    (hg₁ : g₁ ∈ dihedralR1 t) (hg₂ : g₂ ∈ dihedralR1 t)
    (hk₁ : k₁ ∈ dihedralA2 t) (hk₂ : k₂ ∈ dihedralA2 t) :
    (∃ z : (Fin pb.dim × Fin m) → (Fin pb.dim × (Unit ⊕ Fin ((m - 1) / 2))) → F,
      adjointBilinearExpansion z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t)) h
          (fun j ↦ (dihedralA2FBasisOdd t pb hm j : DihedralTwistedRing m t)) =
        twoSidedPublicKey h g₁ k₁) ∧
    (∀ z : (Fin pb.dim × Fin m) → (Fin pb.dim × (Unit ⊕ Fin ((m - 1) / 2))) → F,
      adjointBilinearExpansion z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t)) h
          (fun j ↦ (dihedralA2FBasisOdd t pb hm j : DihedralTwistedRing m t)) =
        twoSidedPublicKey h g₁ k₁ →
      adjointAttackEval (dihedralStar t) z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t))
          (twoSidedPublicKey h g₂ k₂)
          (fun j ↦ (dihedralA2FBasisOdd t pb hm j : DihedralTwistedRing m t)) =
        bobAdjointSharedKey (dihedralStar t) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ∧
      adjointAttackEval (dihedralStar t) z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t))
          (twoSidedPublicKey h g₂ k₂)
          (fun j ↦ (dihedralA2FBasisOdd t pb hm j : DihedralTwistedRing m t)) =
        aliceAdjointSharedKey (dihedralStar t) g₁ k₁ (twoSidedPublicKey h g₂ k₂)) :=
  ⟨dihedral_attack_exists_solution_odd t pb hm h hg₁ hk₁, fun z hz ↦
    dihedral_attack_key_recovery t (fun i ↦ (dihedralR1FBasis t pb i).2)
      (fun j ↦ (dihedralA2FBasisOdd t pb hm j).2) hg₁ hg₂ hk₁ hk₂ h z hz⟩

/-- **Existence of linear-system solution for even $m$ (Equations (13) and (15))**: for any Alice
secret $(g_1, k_1) \in R_1 \times A_2$ and public element $h$, there exists an $F$-coefficient
matrix $z$ in the explicit bases `dihedralR1FBasis` and `dihedralA2FBasisEven` such that
$\sum_{i, j} z_{ij} (L_i^1 h L_j^2) = p_A = g_1 h k_1$. -/
theorem dihedral_attack_exists_solution_even (pb : PowerBasis F K) (hm : Even m)
    (h : DihedralTwistedRing m t) {g₁ k₁ : DihedralTwistedRing m t}
    (hg₁ : g₁ ∈ dihedralR1 t) (hk₁ : k₁ ∈ dihedralA2 t) :
    ∃ z : (Fin pb.dim × Fin m) → (Fin pb.dim × ((Unit ⊕ Unit) ⊕ Fin ((m - 2) / 2))) → F,
      adjointBilinearExpansion z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t)) h
          (fun j ↦ (dihedralA2FBasisEven t pb hm j : DihedralTwistedRing m t)) =
        twoSidedPublicKey h g₁ k₁ :=
  exists_adjointBilinearExpansion_eq h
    (mem_span_coe_basis t (dihedralR1FBasis t pb) hg₁)
    (mem_span_coe_basis t (dihedralA2FBasisEven t pb hm) hk₁)

/-- **End-to-end dihedral linear cryptanalysis for even $m$ (lines 442–455)**: using the explicit
$F$-bases `dihedralR1FBasis` (Equation (13)) and `dihedralA2FBasisEven` (repaired Equation (15)),
the linear system for $p_A = g_1 h k_1$ always admits a solution $z$, and *any* solution $z$
recovers the shared secret key $K_A = K_B$ from Bob's public key $p_B = g_2 h k_2$. -/
theorem dihedral_full_cryptanalysis_even (pb : PowerBasis F K) (hm : Even m)
    (h : DihedralTwistedRing m t) {g₁ g₂ k₁ k₂ : DihedralTwistedRing m t}
    (hg₁ : g₁ ∈ dihedralR1 t) (hg₂ : g₂ ∈ dihedralR1 t)
    (hk₁ : k₁ ∈ dihedralA2 t) (hk₂ : k₂ ∈ dihedralA2 t) :
    (∃ z : (Fin pb.dim × Fin m) → (Fin pb.dim × ((Unit ⊕ Unit) ⊕ Fin ((m - 2) / 2))) → F,
      adjointBilinearExpansion z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t)) h
          (fun j ↦ (dihedralA2FBasisEven t pb hm j : DihedralTwistedRing m t)) =
        twoSidedPublicKey h g₁ k₁) ∧
    (∀ z : (Fin pb.dim × Fin m) → (Fin pb.dim × ((Unit ⊕ Unit) ⊕ Fin ((m - 2) / 2))) → F,
      adjointBilinearExpansion z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t)) h
          (fun j ↦ (dihedralA2FBasisEven t pb hm j : DihedralTwistedRing m t)) =
        twoSidedPublicKey h g₁ k₁ →
      adjointAttackEval (dihedralStar t) z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t))
          (twoSidedPublicKey h g₂ k₂)
          (fun j ↦ (dihedralA2FBasisEven t pb hm j : DihedralTwistedRing m t)) =
        bobAdjointSharedKey (dihedralStar t) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ∧
      adjointAttackEval (dihedralStar t) z
          (fun i ↦ (dihedralR1FBasis t pb i : DihedralTwistedRing m t))
          (twoSidedPublicKey h g₂ k₂)
          (fun j ↦ (dihedralA2FBasisEven t pb hm j : DihedralTwistedRing m t)) =
        aliceAdjointSharedKey (dihedralStar t) g₁ k₁ (twoSidedPublicKey h g₂ k₂)) :=
  ⟨dihedral_attack_exists_solution_even t pb hm h hg₁ hk₁, fun z hz ↦
    dihedral_attack_key_recovery t (fun i ↦ (dihedralR1FBasis t pb i).2)
      (fun j ↦ (dihedralA2FBasisEven t pb hm j).2) hg₁ hg₂ hk₁ hk₂ h z hz⟩

end DihedralCryptanalysis

end Papers.arxiv_2504_15880
