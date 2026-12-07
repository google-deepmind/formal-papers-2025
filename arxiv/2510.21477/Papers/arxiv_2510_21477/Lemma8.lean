module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21477.SuperJordanForm
public import Papers.arxiv_2510_21477.OddOrbits
public import Papers.arxiv_2510_21477.OspChainsAndLemma6

/-!
# Lemma 8: Odd-Block Super Jordan Characterization of Odd Nilpotent Orbits

Formalization of Section 4.2 (Lemma 8) of Junseo Ko, *Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2510_21477.isSuperJordanMatrix_jnMatrix_of_isOddBlockType`: under
  `d.IsOddBlockType`, `jnMatrix K d` is itself an all-odd-block eigenvalue-`0` super Jordan matrix.
- `Papers.arxiv_2510_21477.lemma8_jnMatrix_iff`,
  `Papers.arxiv_2510_21477.lemma8_iff`: Lemma 8 characterizing when an odd nilpotent matrix lies
  in the $(\mathrm{GL}_m \times \mathrm{GL}_n)$-orbit of an all-odd-block super Jordan matrix via
  `JenkinsNakanoData.IsOddBlockType`.

## Source correspondence

- `main.tex` (Section 4.2, lines 1465–1574).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix
open scoped Finset

section Lemma8

private noncomputable def stdBasisProd (K : Type*) [Semiring K] (m n : ℕ) :
    _root_.Module.Basis (Fin m ⊕ Fin n) K ((Fin m → K) × (Fin n → K)) :=
  (Pi.basisFun K (Fin m ⊕ Fin n)).map (sumFunProdEquiv K (Fin m) (Fin n)).symm

private lemma stdBasisProd_mem_grading (K : Type*) [Semiring K] (m n : ℕ) (x : Fin m ⊕ Fin n) :
    stdBasisProd K m n x ∈ prodGrading K (Fin m → K) (Fin n → K) (parityOfSum x) := by
  rcases x with a | b
  · have h : stdBasisProd K m n (.inl a) = (Pi.single a 1, 0) := by
      ext w <;> simp [stdBasisProd, Pi.single_apply]
    rw [h]; simp
  · have h : stdBasisProd K m n (.inr b) = (0, Pi.single b 1) := by
      ext w <;> simp [stdBasisProd, Pi.single_apply]
    rw [h]; simp

private lemma glMatrixEquivEnd_apply_stdBasisProd {K : Type*} [CommRing K] {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) (x : Fin m ⊕ Fin n) :
    glMatrixEquivEnd K (Fin m) (Fin n) M (stdBasisProd K m n x) =
      (sumFunProdEquiv K (Fin m) (Fin n)).symm (M *ᵥ Pi.single x 1) := by
  rw [glMatrixEquivEnd_apply_apply]
  simp only [stdBasisProd, _root_.Module.Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.apply_symm_apply]

private lemma superJordan_zero_odd_jordanDegreeType {K : Type*} [Field K] {m n b : ℕ}
    {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K} {r : Fin b → ℕ}
    (hSJ : IsSuperJordanMatrix K M b (fun _ ↦ 0) r)
    (hodd : ∀ i : Fin b, Odd (r i))
    (hM_hom : TauCeti.LinearMap.IsHomogeneous (glMatrixEquivEnd K (Fin m) (Fin n) M)
      (prodGrading K (Fin m → K) (Fin n → K))
      (prodGrading K (Fin m → K) (Fin n → K)) 1)
    (hM_nil : IsNilpotent (glMatrixEquivEnd K (Fin m) (Fin n) M)) :
    ∀ p ∈ _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
      (glMatrixEquivEnd K (Fin m) (Fin n) M) hM_hom hM_nil, Odd p.1 := by
  obtain ⟨hr_pos, σ, _, hre⟩ := hSJ
  have hM_eq :
      M = Matrix.reindex σ σ (Matrix.blockDiagonal' fun i ↦ jordanBlockMatrix K (r i)) := by
    have h1 := congrArg (Matrix.reindex σ σ) hre
    simpa [Matrix.reindex_apply] using h1
  have hmulVec : ∀ (i : Fin b) (u : Fin (r i)),
      M *ᵥ Pi.single (σ ⟨i, u⟩) (1 : K) =
        if hu : 0 < u.1 then Pi.single (σ ⟨i, ⟨u.1 - 1, by omega⟩⟩) 1 else 0 := by
    intro i u
    ext w
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hM_eq, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases hw : σ.symm w with ⟨i', v⟩
    rw [Matrix.blockDiagonal'_apply]
    by_cases hu : 0 < u.1
    · simp only [hu, ↓reduceDIte, Pi.single_apply]
      by_cases hii' : i' = i
      · subst hii'
        simp only [↓reduceDIte, cast_eq, jordanBlockMatrix_apply]
        have hiff : (v.1 + 1 = u.1) ↔ w = σ ⟨i', ⟨u.1 - 1, by omega⟩⟩ := by
          refine ⟨fun hv ↦ ?_, fun hweq ↦ ?_⟩
          · rw [← σ.apply_symm_apply w, hw]
            exact congrArg σ (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
          · rw [hweq, Equiv.symm_apply_apply] at hw
            have hv' : v = ⟨u.1 - 1, by omega⟩ := eq_of_heq (Sigma.mk.inj hw).2.symm
            have hval := congrArg Fin.val hv'; dsimp only at hval; omega
        simp only [hiff]
      · simp only [hii', ↓reduceDIte]
        have hne : w ≠ σ ⟨i, ⟨u.1 - 1, by omega⟩⟩ := fun hweq ↦ by
          rw [hweq, Equiv.symm_apply_apply] at hw
          exact hii' (Sigma.mk.inj hw).1.symm
        simp [hne]
    · simp only [hu, ↓reduceDIte, Pi.zero_apply]
      split_ifs with hii'
      · subst hii'
        simp only [cast_eq, jordanBlockMatrix_apply]
        exact ite_eq_right_iff.mpr fun hv ↦ by omega
      · rfl
  let head : Fin b → (Fin m → K) × (Fin n → K) := fun i ↦
    stdBasisProd K m n (σ ⟨i, ⟨r i - 1, Nat.sub_lt (hr_pos i) Nat.zero_lt_one⟩⟩)
  have hpow : ∀ (i : Fin b) (k : ℕ) (hk : k < r i),
      (glMatrixEquivEnd K (Fin m) (Fin n) M ^ k) (head i) =
        stdBasisProd K m n (σ ⟨i, Fin.rev ⟨k, hk⟩⟩) := by
    intro i k
    induction k with
    | zero =>
      intro hk
      have hrev0 : (Fin.rev ⟨0, hk⟩ : Fin (r i)) =
          ⟨r i - 1, Nat.sub_lt (hr_pos i) Nat.zero_lt_one⟩ :=
        Fin.ext (by simp [Fin.val_rev])
      simp [head, hrev0]
    | succ k ih =>
      intro hk
      rw [pow_succ', mul_apply_eq_comp, ih (Nat.lt_of_succ_lt hk),
        glMatrixEquivEnd_apply_stdBasisProd, hmulVec]
      have hpos : 0 < (Fin.rev ⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (r i)).1 := by
        rw [Fin.val_rev]; dsimp only; omega
      simp only [hpos, ↓reduceDIte]
      have hrev : (⟨(Fin.rev ⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (r i)).1 - 1, by omega⟩ :
          Fin (r i)) = Fin.rev ⟨k + 1, hk⟩ :=
        Fin.ext (by dsimp only; simp only [Fin.val_rev]; omega)
      rw [hrev]
      simp [stdBasisProd]
  have hpow_len : ∀ i : Fin b,
      (glMatrixEquivEnd K (Fin m) (Fin n) M ^ r i) (head i) = 0 := by
    intro i
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hr_pos i))
    have h1 : glMatrixEquivEnd K (Fin m) (Fin n) M ^ r i =
        glMatrixEquivEnd K (Fin m) (Fin n) M ^ (k + 1) := by rw [hk]
    rw [h1, pow_succ', mul_apply_eq_comp, hpow i k (by omega),
      glMatrixEquivEnd_apply_stdBasisProd, hmulVec]
    have hnp : ¬ 0 < (Fin.rev ⟨k, by omega⟩ : Fin (r i)).1 := by
      rw [Fin.val_rev]; dsimp only; omega
    simp only [hnp, ↓reduceDIte, map_zero]
  let revSigma : (Σ i : Fin b, Fin (r i)) ≃ Fin m ⊕ Fin n :=
    (Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm).trans σ
  have hfn : (fun p : Σ i : Fin b, Fin (r i) ↦
      (glMatrixEquivEnd K (Fin m) (Fin n) M ^ (p.2 : ℕ)) (head p.1)) =
      stdBasisProd K m n ∘ revSigma :=
    funext fun ⟨i, u⟩ ↦ hpow i u.1 u.isLt
  let c : _root_.Module.End.JordanChainBasis (glMatrixEquivEnd K (Fin m) (Fin n) M) (Fin b) :=
    { len := r
      head := head
      len_pos := hr_pos
      pow_len_apply_head := hpow_len
      linearIndependent := by
        rw [hfn]
        exact (stdBasisProd K m n).linearIndependent.comp _ revSigma.injective
      span_eq_top := by
        rw [hfn, EquivLike.range_comp, (stdBasisProd K m n).span_eq] }
  let dHead : Fin b → ZMod 2 := fun i ↦
    parityOfSum (σ ⟨i, ⟨r i - 1, Nat.sub_lt (hr_pos i) Nat.zero_lt_one⟩⟩)
  have hc_hom : c.IsHomogeneous (prodGrading K (Fin m → K) (Fin n → K)) dHead := fun i ↦
    stdBasisProd_mem_grading K m n _
  have hdt := c.jordanDegreeType_eq hc_hom hM_hom hM_nil
  rw [hdt, _root_.Module.End.JordanChainBasis.degreeType_def]
  intro p hp
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
  exact hodd i

private abbrev OddJNBlockIdx {m n : ℕ} (d : JenkinsNakanoData m n) : Type :=
  Fin d.r₁ ⊕ Fin d.r₂ ⊕ Fin (m - (d.r + d.r₁)) ⊕ Fin (n - (d.r + d.r₂))

private def oddJNBlockLen {m n : ℕ} (d : JenkinsNakanoData m n) : OddJNBlockIdx d → ℕ
  | .inl p => 2 * d.k (d.colBlock p) + 1
  | .inr (.inl q) => 2 * d.k (d.rowBlock q) + 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 1

private def oddJNBlockMap {m n : ℕ} (d : JenkinsNakanoData m n) :
    (Σ c : OddJNBlockIdx d, Fin (oddJNBlockLen d c)) → Fin m ⊕ Fin n
  | ⟨.inl p, j⟩ => colChainIdx d p (Fin.rev j)
  | ⟨.inr (.inl q), j⟩ => rowChainIdx d q (Fin.rev j)
  | ⟨.inr (.inr (.inl u)), _⟩ =>
      .inl ⟨d.r + d.r₁ + u.1, by have := d.r_add_r₁_le_m; have := u.isLt; omega⟩
  | ⟨.inr (.inr (.inr u)), _⟩ =>
      .inr ⟨d.r + d.r₂ + u.1, by have := d.r_add_r₂_le_n; have := u.isLt; omega⟩

private lemma parityOfSum_colChainIdx {m n : ℕ} (d : JenkinsNakanoData m n) (p : Fin d.r₁)
    (t : Fin (2 * d.k (d.colBlock p) + 1)) :
    parityOfSum (colChainIdx d p t) = (t.1 : ZMod 2) := by
  rw [colChainIdx_def]
  by_cases ht0 : t.1 = 0
  · simp [ht0]
  · simp only [ht0, ↓reduceDIte]
    by_cases hodd : t.1 % 2 = 1
    · simp only [hodd, ↓reduceIte, parityOfSum_inr]
      have h1 : t.1 = 2 * (t.1 / 2) + 1 := by omega
      conv_rhs => rw [h1]
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    · simp only [hodd, ↓reduceIte, parityOfSum_inl]
      have h0 : t.1 = 2 * (t.1 / 2) := by omega
      conv_rhs => rw [h0]
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma parityOfSum_rowChainIdx {m n : ℕ} (d : JenkinsNakanoData m n) (q : Fin d.r₂)
    (t : Fin (2 * d.k (d.rowBlock q) + 1)) :
    parityOfSum (rowChainIdx d q t) = (t.1 : ZMod 2) + 1 := by
  rw [rowChainIdx_def]; dsimp only
  by_cases ht : t.1 < 2 * d.k (d.rowBlock q)
  · simp only [ht, ↓reduceDIte]
    by_cases hev : t.1 % 2 = 0
    · simp only [hev, ↓reduceIte, parityOfSum_inr]
      have h0 : t.1 = 2 * (t.1 / 2) := by omega
      conv_rhs => rw [h0]
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    · simp only [hev, ↓reduceIte, parityOfSum_inl]
      have h1 : t.1 = 2 * (t.1 / 2) + 1 := by omega
      conv_rhs => rw [h1]
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
      decide
  · simp only [ht, ↓reduceDIte, parityOfSum_inr]
    have htop : t.1 = 2 * d.k (d.rowBlock q) := by have := t.isLt; omega
    rw [htop]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]

private lemma sum_col_add_row_eq_r {m n : ℕ} {d : JenkinsNakanoData m n}
    (hd : d.IsOddBlockType) :
    (∑ p : Fin d.r₁, d.k (d.colBlock p)) + (∑ q : Fin d.r₂, d.k (d.rowBlock q)) = d.r := by
  rw [jnData_r_eq_sum d]
  let sC : Finset (Fin d.t) := Finset.univ.image d.colBlock
  let sR : Finset (Fin d.t) := Finset.univ.image d.rowBlock
  have hC : (∑ p : Fin d.r₁, d.k (d.colBlock p)) = ∑ i ∈ sC, d.k i :=
    (Finset.sum_image fun _ _ _ _ h ↦ d.colBlock.injective h).symm
  have hR : (∑ q : Fin d.r₂, d.k (d.rowBlock q)) = ∑ i ∈ sR, d.k i :=
    (Finset.sum_image fun _ _ _ _ h ↦ d.rowBlock.injective h).symm
  have hdisj : Disjoint sC sR := Finset.disjoint_left.mpr fun i hiC hiR ↦ by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hiC
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hiR
    rcases (d.isOddBlockType_iff.mp hd).1 i with ⟨_, hnr⟩ | ⟨hnc, _⟩
    · exact hnr ⟨q, hq⟩
    · exact hnc ⟨p, hp⟩
  have hunion : sC ∪ sR = Finset.univ := Finset.ext fun i ↦ by
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases (d.isOddBlockType_iff.mp hd).1 i with ⟨⟨p, hp⟩, _⟩ | ⟨_, ⟨q, hq⟩⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
  rw [hC, hR, ← Finset.sum_union hdisj, hunion]

/-- Under `d.IsOddBlockType`, `jnMatrix K d` is itself a standard super Jordan matrix with all
blocks of odd size and eigenvalue `0` (`main.tex` lines 1476–1521). -/
theorem isSuperJordanMatrix_jnMatrix_of_isOddBlockType (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hd : d.IsOddBlockType) :
    ∃ (b : ℕ) (r : Fin b → ℕ),
      IsSuperJordanMatrix K (jnMatrix K d) b (fun _ ↦ 0) r ∧ ∀ i : Fin b, Odd (r i) := by
  have hsurj : Function.Surjective (oddJNBlockMap d) := fun x ↦ by
    rcases exists_chainIdx_of_isOddBlockType hd x with
        ⟨p, t, rfl⟩ | ⟨q, t, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨⟨.inl p, Fin.rev t⟩, by dsimp only [oddJNBlockMap, oddJNBlockLen]; rw [Fin.rev_rev]⟩
    · exact ⟨⟨.inr (.inl q), Fin.rev t⟩,
        by dsimp only [oddJNBlockMap, oddJNBlockLen]; rw [Fin.rev_rev]⟩
    · refine ⟨⟨.inr (.inr (.inl ⟨a.1 - (d.r + d.r₁), by omega⟩)), ⟨0, Nat.zero_lt_one⟩⟩, ?_⟩
      simp only [oddJNBlockMap, Sum.inl.injEq]; exact Fin.ext (by dsimp only; omega)
    · refine ⟨⟨.inr (.inr (.inr ⟨b.1 - (d.r + d.r₂), by omega⟩)), ⟨0, Nat.zero_lt_one⟩⟩, ?_⟩
      simp only [oddJNBlockMap, Sum.inr.injEq]; exact Fin.ext (by dsimp only; omega)
  have hcard : Fintype.card (Σ c : OddJNBlockIdx d, Fin (oddJNBlockLen d c)) =
      Fintype.card (Fin m ⊕ Fin n) := by
    rw [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Finset.sum_congr rfl fun c _ ↦ Fintype.card_fin (oddJNBlockLen d c)]
    dsimp only [OddJNBlockIdx]
    simp only [Fintype.sum_sum_type, oddJNBlockLen, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_one, Nat.cast_id, ← Finset.mul_sum]
    have hcr := sum_col_add_row_eq_r hd
    have hm_le := d.r_add_r₁_le_m
    have hn_le := d.r_add_r₂_le_n
    omega
  let σ₀ : (Σ c : OddJNBlockIdx d, Fin (oddJNBlockLen d c)) ≃ Fin m ⊕ Fin n :=
    Equiv.ofBijective (oddJNBlockMap d) ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨hsurj, hcard⟩)
  let b := Fintype.card (OddJNBlockIdx d)
  let eIdx : Fin b ≃ OddJNBlockIdx d := (Fintype.equivFin (OddJNBlockIdx d)).symm
  let r : Fin b → ℕ := oddJNBlockLen d ∘ eIdx
  let eTot : (Σ i : Fin b, Fin (r i)) ≃ Σ c : OddJNBlockIdx d, Fin (oddJNBlockLen d c) :=
    Equiv.sigmaCongrLeft (β := fun c ↦ Fin (oddJNBlockLen d c)) eIdx
  let σ : (Σ i : Fin b, Fin (r i)) ≃ Fin m ⊕ Fin n := eTot.trans σ₀
  have hσ_apply : ∀ (i : Fin b) (v : Fin (r i)), σ ⟨i, v⟩ = oddJNBlockMap d ⟨eIdx i, v⟩ :=
    fun i v ↦ by simp [σ, eTot, σ₀]
  have hsig : ∀ {i : Fin b} {c₀ : OddJNBlockIdx d} (h_ei : eIdx i = c₀) (k : ℕ)
      (hk : k < r i) (hk' : k < oddJNBlockLen d c₀),
      (⟨eIdx i, ⟨k, hk⟩⟩ : Σ c, Fin (oddJNBlockLen d c)) = ⟨c₀, ⟨k, hk'⟩⟩ :=
    fun h_ei _ _ _ ↦ Sigma.ext h_ei ((Fin.heq_ext_iff (congrArg (oddJNBlockLen d) h_ei)).mpr rfl)
  have hr_pos : ∀ i : Fin b, 0 < r i := fun i ↦ by
    dsimp only [r, Function.comp_apply]
    rcases eIdx i with p | q | u | u <;> simp [oddJNBlockLen]
  have hr_odd : ∀ i : Fin b, Odd (r i) := fun i ↦ by
    dsimp only [r, Function.comp_apply]
    rcases eIdx i with p | q | u | u
    · exact ⟨d.k (d.colBlock p), rfl⟩
    · exact ⟨d.k (d.rowBlock q), rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
  have halt : IsAlternatingParityBasisPerm r σ := by
    intro i j hj
    rcases h_ei : eIdx i with p | q | u | u
    · rw [hσ_apply, hσ_apply]
      have hj' : j + 1 < 2 * d.k (d.colBlock p) + 1 := by simpa [r, h_ei, oddJNBlockLen] using hj
      rw [hsig h_ei (j + 1) hj hj', hsig h_ei j (Nat.lt_of_succ_lt hj) (Nat.lt_of_succ_lt hj')]
      dsimp only [oddJNBlockMap, oddJNBlockLen]
      simp only [parityOfSum_colChainIdx, Fin.val_rev]
      rw [show (j + 1 + 1 : ℕ) = j + 2 from rfl] at *
      have hsub' : 2 * d.k (d.colBlock p) + 1 - (j + 1) =
          (2 * d.k (d.colBlock p) + 1 - (j + 2)) + 1 := by omega
      rw [hsub']; push_cast
      rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
    · rw [hσ_apply, hσ_apply]
      have hj' : j + 1 < 2 * d.k (d.rowBlock q) + 1 := by simpa [r, h_ei, oddJNBlockLen] using hj
      rw [hsig h_ei (j + 1) hj hj', hsig h_ei j (Nat.lt_of_succ_lt hj) (Nat.lt_of_succ_lt hj')]
      dsimp only [oddJNBlockMap, oddJNBlockLen]
      simp only [parityOfSum_rowChainIdx, Fin.val_rev]
      have hsub' : 2 * d.k (d.rowBlock q) + 1 - (j + 1) =
          (2 * d.k (d.rowBlock q) + 1 - (j + 1 + 1)) + 1 := by omega
      rw [hsub']; push_cast
      rw [add_assoc (_ + 1), show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
    · simp [r, h_ei, oddJNBlockLen] at hj
    · simp [r, h_ei, oddJNBlockLen] at hj
  refine ⟨b, r, ⟨hr_pos, σ, halt, ?_⟩, hr_odd⟩
  suffices hcol : ∀ z : Σ i : Fin b, Fin (r i),
      jnMatrix K d *ᵥ Pi.single (σ z) (1 : K) =
        if hz : 0 < z.2.1 then Pi.single (σ ⟨z.1, ⟨z.2.1 - 1, by omega⟩⟩) (1 : K) else 0 by
    ext z₁ z₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.blockDiagonal'_apply, superJordanBlock_zero]
    have hv := congrArg (fun v ↦ v (σ z₁)) (hcol z₂)
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hv
    rw [hv]
    rcases z₁ with ⟨i₁, u₁⟩; rcases z₂ with ⟨i₂, u₂⟩
    dsimp only
    by_cases hu : 0 < u₂.1
    · simp only [hu, ↓reduceDIte, Pi.single_apply, σ.injective.eq_iff]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceDIte, cast_eq, jordanBlockMatrix_apply, Sigma.mk.inj_iff, true_and,
          heq_eq_eq, Fin.ext_iff]
        by_cases hstep : u₂.1 - 1 = u₁.1
        · have h1 : u₁.1 + 1 = u₂.1 := by omega
          simp [hstep, h1]
        · have h1 : u₁.1 + 1 ≠ u₂.1 := by omega
          have h2 : u₁.1 ≠ u₂.1 - 1 := by omega
          simp [h1, h2]
      · simp [hi]
    · simp only [hu, ↓reduceDIte, Pi.zero_apply]
      split_ifs with hi
      · subst hi
        simp only [cast_eq, jordanBlockMatrix_apply]
        exact (ite_eq_right_iff.mpr fun h1 ↦ by omega).symm
      · rfl
  rintro ⟨i, v⟩
  dsimp only
  rcases h_ei : eIdx i with p | q | u | u
  · rw [hσ_apply]
    have hv_lt : v.1 < 2 * d.k (d.colBlock p) + 1 := by simpa [r, h_ei, oddJNBlockLen] using v.isLt
    let v' : Fin (2 * d.k (d.colBlock p) + 1) := ⟨v.1, hv_lt⟩
    have hv'_val : v'.1 = v.1 := rfl
    have hv_eq : (⟨eIdx i, v⟩ : Σ c, Fin (oddJNBlockLen d c)) = ⟨.inl p, v'⟩ :=
      hsig h_ei v.1 v.isLt hv_lt
    have hnr : ¬ d.IsRowBlock (d.colBlock p) := by
      rcases hd.1 (d.colBlock p) with ⟨_, hnr⟩ | ⟨hnc, _⟩
      · exact hnr
      · exact absurd ⟨p, rfl⟩ hnc
    rw [hv_eq]
    dsimp only [oddJNBlockMap, oddJNBlockLen]
    rw [jnMatrix_mulVec_colChainIdx K hd.2 p hnr (Fin.rev v')]
    by_cases hv0 : 0 < v.1
    · have hlt : (Fin.rev v').1 + 1 < 2 * d.k (d.colBlock p) + 1 := by
        rw [Fin.val_rev, hv'_val]; omega
      simp only [hv0, hlt, ↓reduceDIte]
      congr 1
      have hv_pred_lt : v.1 - 1 < 2 * d.k (d.colBlock p) + 1 := by omega
      rw [hσ_apply, hsig h_ei (v.1 - 1) _ hv_pred_lt]
      dsimp only [oddJNBlockMap, oddJNBlockLen]
      congr 1; apply Fin.ext
      dsimp only; rw [Fin.val_rev, Fin.val_rev]; dsimp only [v']; omega
    · have hlt : ¬ (Fin.rev v').1 + 1 < 2 * d.k (d.colBlock p) + 1 := by
        rw [Fin.val_rev, hv'_val]; omega
      simp only [hv0, hlt, ↓reduceDIte]
  · rw [hσ_apply]
    have hv_lt : v.1 < 2 * d.k (d.rowBlock q) + 1 := by simpa [r, h_ei, oddJNBlockLen] using v.isLt
    let v' : Fin (2 * d.k (d.rowBlock q) + 1) := ⟨v.1, hv_lt⟩
    have hv'_val : v'.1 = v.1 := rfl
    have hv_eq : (⟨eIdx i, v⟩ : Σ c, Fin (oddJNBlockLen d c)) = ⟨.inr (.inl q), v'⟩ :=
      hsig h_ei v.1 v.isLt hv_lt
    rw [hv_eq]
    dsimp only [oddJNBlockMap, oddJNBlockLen]
    rw [jnMatrix_mulVec_rowChainIdx K hd.2 q (Fin.rev v')]
    by_cases hv0 : 0 < v.1
    · have hlt : (Fin.rev v').1 + 1 < 2 * d.k (d.rowBlock q) + 1 := by
        rw [Fin.val_rev, hv'_val]; omega
      simp only [hv0, hlt, ↓reduceDIte]
      congr 1
      have hv_pred_lt : v.1 - 1 < 2 * d.k (d.rowBlock q) + 1 := by omega
      rw [hσ_apply, hsig h_ei (v.1 - 1) _ hv_pred_lt]
      dsimp only [oddJNBlockMap, oddJNBlockLen]
      congr 1; apply Fin.ext
      dsimp only; rw [Fin.val_rev, Fin.val_rev]; dsimp only [v']; omega
    · have hlt : ¬ (Fin.rev v').1 + 1 < 2 * d.k (d.rowBlock q) + 1 := by
        rw [Fin.val_rev, hv'_val]; omega
      simp only [hv0, hlt, ↓reduceDIte]
  · rw [hσ_apply]
    have hv0 : ¬ 0 < v.1 := by
      have hv1 : v.1 < 1 := by simpa [r, h_ei, oddJNBlockLen] using v.isLt
      omega
    have hvz : v = ⟨0, hr_pos i⟩ := Fin.ext (by dsimp only; omega)
    have hv_eq : (⟨eIdx i, v⟩ : Σ c, Fin (oddJNBlockLen d c)) =
        ⟨.inr (.inr (.inl u)), ⟨0, Nat.zero_lt_one⟩⟩ := by
      rw [hvz]; exact hsig h_ei 0 (hr_pos i) Nat.zero_lt_one
    rw [hv_eq]; simp only [hv0, ↓reduceDIte, oddJNBlockMap]
    ext (w | w)
    · rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [jnMatrix_def]
    · rw [Matrix.mulVec_single_one, Matrix.col_apply]
      simp only [jnMatrix_def, Matrix.fromBlocks_apply₂₁, jnLower_apply, Pi.zero_apply,
        show ¬ d.r + d.r₁ + u.1 < d.r by omega, show ¬ d.r + d.r₁ + u.1 < d.r + d.r₁ by omega,
        ↓reduceDIte]
      by_cases hw : w.1 < d.r
      · simp [hw]
      · by_cases hw2 : w.1 < d.r + d.r₂
        · simp [hw, hw2]
        · simp [hw, hw2, hd.2]
  · rw [hσ_apply]
    have hv0 : ¬ 0 < v.1 := by
      have hv1 : v.1 < 1 := by simpa [r, h_ei, oddJNBlockLen] using v.isLt
      omega
    have hvz : v = ⟨0, hr_pos i⟩ := Fin.ext (by dsimp only; omega)
    have hv_eq : (⟨eIdx i, v⟩ : Σ c, Fin (oddJNBlockLen d c)) =
        ⟨.inr (.inr (.inr u)), ⟨0, Nat.zero_lt_one⟩⟩ := by
      rw [hvz]; exact hsig h_ei 0 (hr_pos i) Nat.zero_lt_one
    rw [hv_eq]; simp only [hv0, ↓reduceDIte, oddJNBlockMap]
    ext (w | w)
    · rw [Matrix.mulVec_single_one, Matrix.col_apply]
      simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₂, jnUpper_apply, Pi.zero_apply]
      have hnot : ¬ (w.1 < d.r ∧ w.1 = d.r + d.r₂ + u.1) := by omega
      simp [hnot]
    · rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [jnMatrix_def]

/-- **Lemma 8 (Jenkins–Nakano representative form)**
(`main.tex`, lines 1467–1574):
over any field `K`, `jnMatrix K d` lies in the $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbit
of an all-odd-block super Jordan matrix if and only if `d.IsOddBlockType`. -/
theorem lemma8_jnMatrix_iff (K : Type*) [Field K] {m n : ℕ} (d : JenkinsNakanoData m n) :
    InEvenGLOrbitOfAllOddSuperJordanMatrix K (jnMatrix K d) ↔ d.IsOddBlockType := by
  constructor
  · rintro ⟨b, lam, r, M, g, hSJ, hodd, hg⟩
    have hM_odd : M ∈ blockMatrixGrading K (Fin m) (Fin n) 1 := by
      rw [← hg]; exact (conjByEvenGL K (Fin m) (Fin n) g).map_mem (jnMatrix_mem_odd d)
    have hlam0 : lam = fun _ ↦ 0 := funext (eq_zero_of_odd_isSuperJordanMatrix hM_odd hSJ)
    subst hlam0
    obtain ⟨_, hM_nil⟩ := isSuperJordanMatrix_zero_mem_odd_and_nilpotent hSJ
    have hdt_eq : jnJordanDegreeType d =
        _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
          (glMatrixEquivEnd K (Fin m) (Fin n) M)
          (glMatrixEquivEnd_isHomogeneous_one K hM_odd)
          (glMatrixEquivEnd_isNilpotent K hM_nil) := by
      rw [← jnMatrix_jordanDegreeType K d
        (h_hom := glMatrixEquivEnd_isHomogeneous_one K (jnMatrix_mem_odd d))
        (h_nil := glMatrixEquivEnd_isNilpotent K (jnMatrix_isNilpotent K d))]
      exact (odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType K (jnMatrix_mem_odd d)
        hM_odd (jnMatrix_isNilpotent K d) hM_nil).mp ⟨g, hg⟩
    rw [← jnJordanDegreeType_all_odd_iff d, hdt_eq]
    exact superJordan_zero_odd_jordanDegreeType hSJ hodd _ _
  · intro hd
    obtain ⟨b, r, hSJ, hodd⟩ := isSuperJordanMatrix_jnMatrix_of_isOddBlockType K hd
    exact ⟨b, fun _ ↦ 0, r, jnMatrix K d, 1, hSJ, hodd, by simp [conjByEvenGL_one]⟩

/-- **Lemma 8** (`main.tex`, lines 1467–1574):
for any odd nilpotent matrix `e` in the $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbit of
`jnMatrix K d`, `e` lies in the $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbit of an
all-odd-block super Jordan matrix if and only if `d.IsOddBlockType`. -/
theorem lemma8_iff (K : Type*) [Field K] {m n : ℕ}
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    {d : JenkinsNakanoData m n}
    {g₀ : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K}
    (hg₀ : conjByEvenGL K (Fin m) (Fin n) g₀ e = jnMatrix K d) :
    InEvenGLOrbitOfAllOddSuperJordanMatrix K e ↔ d.IsOddBlockType := by
  rw [← lemma8_jnMatrix_iff K d]
  constructor
  · rintro ⟨b, lam, r, M, g, hSJ, hodd, hg⟩
    refine ⟨b, lam, r, M, g * g₀⁻¹, hSJ, hodd, ?_⟩
    rw [← hg₀, ← LieSuperalgebra.Equiv.trans_apply, ← conjByEvenGL_mul,
      mul_assoc, inv_mul_cancel, mul_one, hg]
  · rintro ⟨b, lam, r, M, g, hSJ, hodd, hg⟩
    refine ⟨b, lam, r, M, g * g₀, hSJ, hodd, ?_⟩
    rw [conjByEvenGL_mul, LieSuperalgebra.Equiv.trans_apply, hg₀, hg]

end Lemma8

end Papers.arxiv_2510_21477
