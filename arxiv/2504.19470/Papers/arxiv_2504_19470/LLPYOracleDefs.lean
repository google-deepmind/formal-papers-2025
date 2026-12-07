module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.DistDefs
public import Papers.arxiv_2504_19470.LLPYDecoderSpec

/-!
# Section 5 `[LLPY24]` Distributional Oracle Definitions

This module defines the Section 5 `[LLPY24]` relation `R_H`, single-level oracles
`O_n^b[H, r]` (with query access to `r`), and the combined distributional oracle
`llpyDistOracle b H` encoding `{(O_n^{b_n}[H_n, r_n], r_n)}_{n ≥ 1}` as a `DistributionalOracle`.

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyHashType`: hash family `H : Fin n → (Fin L → Bool) → Bool`.
* `Papers.arxiv_2504_19470.LLPY.llpyBlockOfWord`, `wordBlockEquiv`: partition of an
  `llpyWordBits n`-bit string into `n` blocks of `llpyBlockBits n` bits.
* `Papers.arxiv_2504_19470.LLPY.llpyFunc`, `llpyRelation`: `f_C^H` and `R_H`.
* `Papers.arxiv_2504_19470.LLPY.type0Query`, `type1Query`: query encodings for `r_n` and
  `O_n^{b_n}[H_n, r_n]`.
* `Papers.arxiv_2504_19470.LLPY.llpyOracle`: single-level oracle `(O_n^b[H, r], r)`.
* `Papers.arxiv_2504_19470.LLPY.llpyGlobalOracle`, `llpyDistOracle`: full distributional oracle.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Finset

/-! ### 1. Block Partition and the `[LLPY24]` Relation `R_H` -/

/-- Type of block hash functions `H : [n] × {0,1}^{L(n)} → {0,1}` at security parameter `n`. -/
abbrev llpyHashType (n : ℕ) : Type :=
  Fin n → (Fin (llpyBlockBits n) → Bool) → Bool

theorem card_llpyHashType (n : ℕ) :
    Fintype.card (llpyHashType n) = (Fintype.card ((Fin (llpyBlockBits n) → Bool) → Bool)) ^ n := by
  simp [llpyHashType]

/-- Equivalence between `Fin n × Fin (llpyBlockBits n)` and `Fin (llpyWordBits n)`. -/
@[expose] def blockBitEquiv (n : ℕ) : Fin n × Fin (llpyBlockBits n) ≃ Fin (llpyWordBits n) where
  toFun p := ⟨p.1.1 * llpyBlockBits n + p.2.1, by
    simp only [llpyWordBits_eq]
    have h1 : p.1.1 + 1 ≤ n := p.1.2
    nlinarith [p.2.2]⟩
  invFun k :=
    have hL : 0 < llpyBlockBits n := by
      simp only [llpyBlockBits_eq]
      have := llpyM_ge n; have := eight_le_llpyT n; nlinarith
    (⟨k.1 / llpyBlockBits n, Nat.div_lt_of_lt_mul (by
        have hk := k.2; simp only [llpyWordBits_eq] at hk; rwa [mul_comm])⟩,
      ⟨k.1 % llpyBlockBits n, Nat.mod_lt k.1 hL⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hL : 0 < llpyBlockBits n := by
      simp only [llpyBlockBits_eq]
      have := llpyM_ge n; have := eight_le_llpyT n; nlinarith
    ext
    · dsimp only
      rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt j.2, zero_add]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  right_inv k := by
    ext; dsimp only
    rw [mul_comm (k.1 / llpyBlockBits n), Nat.div_add_mod]

theorem blockBitEquiv_apply_val (n : ℕ) (i : Fin n) (j : Fin (llpyBlockBits n)) :
    (blockBitEquiv n (i, j) : ℕ) = i.1 * llpyBlockBits n + j.1 := by rfl

/-- Extract the `i`-th `llpyBlockBits n`-bit block of a word `v : Fin (llpyWordBits n) → Bool`. -/
@[expose] def llpyBlockOfWord (n : ℕ) (v : Fin (llpyWordBits n) → Bool) (i : Fin n) :
    Fin (llpyBlockBits n) → Bool :=
  fun j => v (blockBitEquiv n (i, j))

theorem llpyBlockOfWord_apply (n : ℕ) (v : Fin (llpyWordBits n) → Bool) (i : Fin n)
    (j : Fin (llpyBlockBits n)) :
    llpyBlockOfWord n v i j = v (blockBitEquiv n (i, j)) := rfl

/-- Equivalence `(Fin (llpyWordBits n) → Bool) ≃ (Fin n → Fin (llpyBlockBits n) → Bool)`. -/
@[expose] def wordBlockEquiv (n : ℕ) :
    (Fin (llpyWordBits n) → Bool) ≃ (Fin n → Fin (llpyBlockBits n) → Bool) where
  toFun := llpyBlockOfWord n
  invFun f k := f ((blockBitEquiv n).symm k).1 ((blockBitEquiv n).symm k).2
  left_inv v := by
    funext k
    simp [llpyBlockOfWord]
  right_inv f := by
    funext i j
    simp [llpyBlockOfWord]

theorem wordBlockEquiv_apply (n : ℕ) (v : Fin (llpyWordBits n) → Bool) :
    wordBlockEquiv n v = llpyBlockOfWord n v := rfl

theorem wordBlockEquiv_symm_apply (n : ℕ) (f : Fin n → Fin (llpyBlockBits n) → Bool)
    (k : Fin (llpyWordBits n)) :
    (wordBlockEquiv n).symm f k = f ((blockBitEquiv n).symm k).1 ((blockBitEquiv n).symm k).2 := rfl

/-- Convert a Boolean word `v : Fin (llpyWordBits n) → Bool` to a `ZMod 2` vector. -/
@[expose] def z2VecOfBool (n : ℕ) (v : Fin (llpyWordBits n) → Bool) :
    Fin (llpyWordBits n) → ZMod 2 :=
  fun k => bitToZ2 (v k)

/-- Convert a `ZMod 2` vector to a Boolean word `Fin (llpyWordBits n) → Bool`. -/
@[expose] def boolOfZ2Vec (n : ℕ) (v : Fin (llpyWordBits n) → ZMod 2) :
    Fin (llpyWordBits n) → Bool :=
  fun k => z2ToBit (v k)

theorem boolOfZ2Vec_apply (n : ℕ) (v : Fin (llpyWordBits n) → ZMod 2) (k : Fin (llpyWordBits n)) :
    boolOfZ2Vec n v k = z2ToBit (v k) := rfl

@[simp] theorem boolOfZ2Vec_z2VecOfBool (n : ℕ) (v : Fin (llpyWordBits n) → Bool) :
    boolOfZ2Vec n (z2VecOfBool n v) = v := by
  funext k; simp [boolOfZ2Vec, z2VecOfBool]

@[simp] theorem z2VecOfBool_boolOfZ2Vec (n : ℕ) (v : Fin (llpyWordBits n) → ZMod 2) :
    z2VecOfBool n (boolOfZ2Vec n v) = v := by
  funext k; simp [boolOfZ2Vec, z2VecOfBool]

theorem z2VecOfBool_injective (n : ℕ) : Function.Injective (z2VecOfBool n) :=
  Function.LeftInverse.injective (boolOfZ2Vec_z2VecOfBool n)

theorem boolOfZ2Vec_injective (n : ℕ) : Function.Injective (boolOfZ2Vec n) :=
  Function.LeftInverse.injective (z2VecOfBool_boolOfZ2Vec n)

theorem z2VecOfBool_xor (n : ℕ) (u v : Fin (llpyWordBits n) → Bool) :
    z2VecOfBool n (fun k => xor (u k) (v k)) = z2VecOfBool n u + z2VecOfBool n v := by
  funext k; exact bitToZ2_xor (u k) (v k)

/-- Map `f_C^H(v_1, …, v_n) = (H(1, v_1), …, H(n, v_n)) ∈ {0,1}^n`. -/
@[expose] def llpyFunc (n : ℕ) (H : llpyHashType n)
    (v : Fin (llpyWordBits n) → Bool) : Fin n → Bool :=
  fun i => H i (llpyBlockOfWord n v i)

theorem llpyFunc_apply (n : ℕ) (H : llpyHashType n) (v : Fin (llpyWordBits n) → Bool) (i : Fin n) :
    llpyFunc n H v i = H i (llpyBlockOfWord n v i) := rfl

/-- Relation `R_H(v, r) ↔ v ∈ C_n ∧ f_C^H(v) = r`. -/
@[expose] def llpyRelation (n : ℕ) (H : llpyHashType n)
    (v : Fin (llpyWordBits n) → Bool) (r : Fin n → Bool) : Prop :=
  z2VecOfBool n v ∈ primalBitCode n ∧ llpyFunc n H v = r

theorem llpyRelation_iff (n : ℕ) (H : llpyHashType n) (v : Fin (llpyWordBits n) → Bool)
    (r : Fin n → Bool) :
    llpyRelation n H v r ↔ z2VecOfBool n v ∈ primalBitCode n ∧ llpyFunc n H v = r := Iff.rfl

/-- Blockwise field vector corresponding to `v : Fin (llpyWordBits n) → Bool` in basis `B`. -/
noncomputable def blockFieldOfBits (n : ℕ)
    (B : Module.Basis (Fin (llpyT n)) (ZMod 2) (llpyField n))
    (x : Fin (llpyBlockBits n) → Bool) : Fin (llpyM n) → llpyField n :=
  fun j => ∑ a : Fin (llpyT n),
    bitToZ2 (x ⟨j.1 * llpyT n + a.1, by
      simp only [llpyBlockBits_eq]; have hj : j.1 + 1 ≤ llpyM n := j.2; nlinarith [a.2]⟩) • B a

theorem bitExpand_symm_eq_blockFieldOfBits (n : ℕ)
    (B : Module.Basis (Fin (llpyT n)) (ZMod 2) (llpyField n))
    (v : Fin (llpyWordBits n) → Bool) (i : Fin n) :
    (bitExpand n B).symm (z2VecOfBool n v) i =
      blockFieldOfBits n B (llpyBlockOfWord n v i) := by
  funext j
  apply B.repr.injective
  ext a
  have h1 := congrFun ((bitExpand n B).apply_symm_apply (z2VecOfBool n v))
    (wordBitEquiv n (i, j, a))
  rw [bitExpand_apply, z2VecOfBool] at h1
  rw [h1]
  unfold blockFieldOfBits llpyBlockOfWord
  rw [map_sum,
    show ∀ f : Fin (llpyT n) → (Fin (llpyT n) →₀ ZMod 2), (∑ b, f b) a = ∑ b, f b a from
      fun f => map_sum (Finsupp.applyAddHom a) f _]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, mul_one]; congr 2; ext
    rw [wordBitEquiv_val, blockBitEquiv_apply_val]; simp only [llpyBlockBits_eq]; ring
  · intro b _ hba; simp [hba]
  · intro ha; exact absurd (Finset.mem_univ _) ha

theorem blockFieldOfBits_injective (n : ℕ)
    (B : Module.Basis (Fin (llpyT n)) (ZMod 2) (llpyField n)) :
    Function.Injective (blockFieldOfBits n B) := by
  intro x₁ x₂ h
  funext k
  have ht : 0 < llpyT n := by have := eight_le_llpyT n; omega
  let j : Fin (llpyM n) := ⟨k.1 / llpyT n, Nat.div_lt_of_lt_mul (by
    have hk : k.1 < llpyM n * llpyT n := k.2; rwa [mul_comm])⟩
  let a : Fin (llpyT n) := ⟨k.1 % llpyT n, Nat.mod_lt k.1 ht⟩
  have hk_eq : j.1 * llpyT n + a.1 = k.1 := by
    dsimp only [j, a]; rw [mul_comm, Nat.div_add_mod]
  have hrepr := congrArg (fun f => B.repr (f j) a) h
  have heval (x : Fin (llpyBlockBits n) → Bool) :
      B.repr (blockFieldOfBits n B x j) a = bitToZ2 (x k) := by
    unfold blockFieldOfBits
    rw [map_sum,
      show ∀ f : Fin (llpyT n) → (Fin (llpyT n) →₀ ZMod 2), (∑ b, f b) a = ∑ b, f b a from
        fun f => map_sum (Finsupp.applyAddHom a) f _]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one]; congr 2; exact Fin.ext hk_eq
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [heval x₁, heval x₂] at hrepr
  have h1 := congrArg z2ToBit hrepr
  simpa using h1

/-- Minimum block-Hamming weight of every nonzero dual codeword `c ∈ dualBitCode n`:
at least `4 n / 5` (in fact `5 * weight ≥ 4 * n`). -/
theorem dualBitCode_blockWeight_ge {n : ℕ} (hn : 1 ≤ n) {c : Fin (llpyWordBits n) → ZMod 2}
    (hc : c ∈ dualBitCode n) (hne : c ≠ 0) :
    4 * n ≤ 5 * (Finset.univ.filter fun i : Fin n =>
      llpyBlockOfWord n (boolOfZ2Vec n c) i ≠ fun _ => false).card := by
  obtain ⟨y, hy_mem, hy_eq⟩ := mem_dualBitCode.mp hc
  have hinj := injective_llpyGen_pow n
  have hK_le : llpyK n ≤ llpyM n * n := (llpyK_bounds hn).2.1.le
  obtain ⟨f, hf_deg, hf_eval⟩ :=
    InformationTheory.mem_frsCode.mp ((FoldedRS.mem_frsDualCode_iff hinj hK_le y).mp hy_mem)
  have hf_ne : f ≠ 0 := by
    intro h0
    apply hne
    rw [← hy_eq]
    have hy0 : y = 0 := by
      apply (FoldedRS.unscaleDual hinj).injective
      rw [map_zero]
      funext i j
      rw [← hf_eval i j, h0, Polynomial.eval_zero]
      rfl
    rw [hy0, map_zero]
  -- Every block `i` where `llpyBlockOfWord n (boolOfZ2Vec n c) i = 0` yields `llpyM n` distinct
  -- roots of `f`!
  set Z := Finset.univ.filter fun i : Fin n =>
    llpyBlockOfWord n (boolOfZ2Vec n c) i = fun _ => false
  have hblock_zero (i : Fin n) (hi : i ∈ Z) (j : Fin (llpyM n)) :
      f.eval (llpyGen n ^ (i.1 * llpyM n + j.1)) = 0 := by
    have hbi : llpyBlockOfWord n (boolOfZ2Vec n c) i = fun _ => false := (Finset.mem_filter.mp hi).2
    have hsymm : (bitExpand n (llpyDualBasis n)).symm c i = 0 := by
      have hc' : c = z2VecOfBool n (boolOfZ2Vec n c) := (z2VecOfBool_boolOfZ2Vec n c).symm
      rw [hc', bitExpand_symm_eq_blockFieldOfBits, hbi]
      funext j'
      simp [blockFieldOfBits, bitToZ2_eq]
    have hyi : y i = 0 := by
      have : y = (bitExpand n (llpyDualBasis n)).symm c := by
        rw [← hy_eq, LinearEquiv.symm_apply_apply]
      rw [this, hsymm]
    have hu0 : FoldedRS.unscaleDual hinj y i j = 0 := by
      have hsym := FoldedRS.unscaleDual_symm_apply hinj (FoldedRS.unscaleDual hinj y) i j
      rw [LinearEquiv.symm_apply_apply, hyi] at hsym
      exact (mul_eq_zero.mp hsym.symm).resolve_left (Units.ne_zero _)
    rw [hf_eval i j, hu0]
  -- Count roots of `f` across `Z × Fin (llpyM n)`.
  let rootPts : Finset (llpyField n) :=
    (Z ×ˢ (Finset.univ : Finset (Fin (llpyM n)))).image fun p =>
      llpyGen n ^ (p.1.1 * llpyM n + p.2.1)
  have hsub_roots : rootPts ⊆ f.roots.toFinset := by
    intro a ha
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
    exact hblock_zero i (Finset.mem_product.mp hij).1 j
  have hcard_pts : rootPts.card = Z.card * llpyM n := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    dsimp only at heq
    rw [← FoldedRS.blockIndexEquiv_val (llpyM n) n i₁ j₁,
      ← FoldedRS.blockIndexEquiv_val (llpyM n) n i₂ j₂] at heq
    have hinj' := hinj heq
    exact (FoldedRS.blockIndexEquiv (llpyM n) n).injective hinj'
  have hroots_le : rootPts.card ≤ f.natDegree := by
    calc rootPts.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  have hdeg_lt : f.natDegree < llpyDualK n := by
    have hlt := Polynomial.mem_degreeLT.mp hf_deg
    rw [Polynomial.degree_eq_natDegree hf_ne] at hlt
    exact_mod_cast hlt
  have hZm_lt : Z.card * llpyM n < llpyDualK n := by omega
  have hDK5 : 5 * llpyDualK n ≤ llpyM n * n := (llpyK_bounds hn).2.2.1
  have hm_pos : 0 < llpyM n := by have := llpyM_ge n; omega
  have hZ5 : 5 * Z.card ≤ n := by
    have : 5 * Z.card * llpyM n < n * llpyM n := by nlinarith
    have : 5 * Z.card < n := Nat.lt_of_mul_lt_mul_right this
    omega
  have hcomp : Z.card + (Finset.univ.filter fun i : Fin n =>
      llpyBlockOfWord n (boolOfZ2Vec n c) i ≠ fun _ => false).card = n := by
    have := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
      (fun i : Fin n => llpyBlockOfWord n (boolOfZ2Vec n c) i = fun _ => false)
    simpa [Z] using this
  omega

/-! ### 2. Query Encodings and Distributional Oracle Construction -/

/-- Strict unary prefix parser `1^k ++ 0 :: rest ↦ some (k, rest)`. -/
@[expose] def parseUnaryStrict : List Bool → Option (ℕ × List Bool)
  | true :: rest => (parseUnaryStrict rest).map fun p => (p.1 + 1, p.2)
  | false :: rest => some (0, rest)
  | [] => none

theorem parseUnaryStrict_nil : parseUnaryStrict List.nil = none := rfl

theorem parseUnaryStrict_false (rest : List Bool) :
    parseUnaryStrict (false :: rest) = some (0, rest) := rfl

theorem parseUnaryStrict_true (rest : List Bool) :
    parseUnaryStrict (true :: rest) = (parseUnaryStrict rest).map fun p => (p.1 + 1, p.2) := rfl

theorem parseUnaryStrict_replicate (k : ℕ) (rest : List Bool) :
    parseUnaryStrict (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, parseUnaryStrict, ih, Option.map_some]

theorem parseUnaryStrict_length {s rest : List Bool} {k : ℕ}
    (h : parseUnaryStrict s = some (k, rest)) : k + 1 + rest.length = s.length := by
  induction s generalizing k rest with
  | nil => simp [parseUnaryStrict] at h
  | cons b s ih =>
    cases b
    · simp only [parseUnaryStrict, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp; omega
    · simp only [parseUnaryStrict, Option.map_eq_some_iff] at h
      obtain ⟨⟨k', rest'⟩, hk', heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have := ih hk'
      simp only [List.length_cons]; omega

/-- Type-0 query encoding `r_n(j)` for `j < n`: `false :: 1^j ++ false :: 1^{n - 1 - j}`
(exact length `n + 1`). -/
@[expose] def type0Query (n j : ℕ) : List Bool :=
  false :: (List.replicate j true ++ false :: List.replicate (n - 1 - j) true)

theorem type0Query_eq (n j : ℕ) :
    type0Query n j =
      false :: (List.replicate j true ++ false :: List.replicate (n - 1 - j) true) := rfl

theorem length_type0Query {n j : ℕ} (hj : j < n) : (type0Query n j).length = n + 1 := by
  simp [type0Query]; omega

/-- Type-1 query encoding `O_n^{b_n}[H_n, r_n](v)`: `true :: 1^n ++ false :: v`
(exact length `n + 2 + v.length`). -/
@[expose] def type1Query (n : ℕ) (v : List Bool) : List Bool :=
  true :: (List.replicate n true ++ false :: v)

theorem type1Query_eq (n : ℕ) (v : List Bool) :
    type1Query n v = true :: (List.replicate n true ++ false :: v) := rfl

theorem length_type1Query (n : ℕ) (v : List Bool) :
    (type1Query n v).length = n + 2 + v.length := by
  simp [type1Query]; omega

/-- Combined classical oracle realization `(O_n^{b_n}[H_n, r_n], r_n)_{n ≥ 1}` from families
`b`, `H`, and sampled indices `r`. -/
@[expose] noncomputable def llpyGlobalOracle (b : ℕ → Bool) (H : ∀ n, llpyHashType n)
    (r : ∀ n, Fin n → Bool) : ClassicalOracle := fun q =>
  match q with
  | [] => false
  | false :: rest =>
    match parseUnaryStrict rest with
    | some (j, tail) =>
      if tail.all id then r (j + tail.length + 1) ⟨j, by omega⟩ else false
    | none => false
  | true :: rest =>
    match parseUnaryStrict rest with
    | some (m, v) =>
      if hm : 1 ≤ m ∧ v.length = llpyWordBits m then
        if b m then
          @decide (llpyRelation m (H m) (fun k => v.getD k.1 false) (r m))
            (Classical.propDecidable _)
        else false
      else false
    | none => false

theorem llpyGlobalOracle_nil (b : ℕ → Bool) (H : ∀ n, llpyHashType n) (r : ∀ n, Fin n → Bool) :
    llpyGlobalOracle b H r [] = false := rfl

theorem llpyGlobalOracle_false (b : ℕ → Bool) (H : ∀ n, llpyHashType n) (r : ∀ n, Fin n → Bool)
    (rest : List Bool) :
    llpyGlobalOracle b H r (false :: rest) =
      match parseUnaryStrict rest with
      | some (j, tail) =>
        if tail.all id then r (j + tail.length + 1) ⟨j, by omega⟩ else false
      | none => false := rfl

theorem llpyGlobalOracle_true (b : ℕ → Bool) (H : ∀ n, llpyHashType n) (r : ∀ n, Fin n → Bool)
    (rest : List Bool) :
    llpyGlobalOracle b H r (true :: rest) =
      match parseUnaryStrict rest with
      | some (m, v) =>
        if _hm : 1 ≤ m ∧ v.length = llpyWordBits m then
          if b m then
            @decide (llpyRelation m (H m) (fun k => v.getD k.1 false) (r m))
              (Classical.propDecidable _)
          else false
        else false
      | none => false := rfl

theorem llpyGlobalOracle_type0 (b : ℕ → Bool) (H : ∀ n, llpyHashType n)
    (r : ∀ n, Fin n → Bool) {n : ℕ} (j : Fin n) :
    llpyGlobalOracle b H r (type0Query n j.1) = r n j := by
  unfold llpyGlobalOracle type0Query
  dsimp only
  rw [parseUnaryStrict_replicate]
  dsimp only
  have hall : (List.replicate (n - 1 - j.1) true).all id = true := by simp
  rw [hall, ite_eq_left rfl]
  have hlen : j.1 + (List.replicate (n - 1 - j.1) true).length + 1 = n := by
    rw [List.length_replicate]; omega
  have haux : ∀ (m : ℕ) (hm : j.1 < m), m = n → r m ⟨j.1, hm⟩ = r n j := by
    rintro _ hm rfl; rfl
  exact haux _ _ hlen

theorem llpyGlobalOracle_type1 (b : ℕ → Bool) (H : ∀ n, llpyHashType n)
    (r : ∀ n, Fin n → Bool) {n : ℕ} (hn : 1 ≤ n) (v : Fin (llpyWordBits n) → Bool) :
    llpyGlobalOracle b H r (type1Query n (List.ofFn v)) =
      if b n then @decide (llpyRelation n (H n) v (r n)) (Classical.propDecidable _)
      else false := by
  unfold llpyGlobalOracle type1Query
  dsimp only
  rw [parseUnaryStrict_replicate]
  dsimp only
  have hcond : 1 ≤ n ∧ (List.ofFn v).length = llpyWordBits n := ⟨hn, List.length_ofFn⟩
  rw [dite_eq_left hcond]
  have hv : (fun k : Fin (llpyWordBits n) => (List.ofFn v).getD k.1 false) = v := by
    funext k
    simp [List.getD_eq_getElem?_getD]
  rw [hv]

theorem llpyGlobalOracle_local_dep (b : ℕ → Bool) (H : ∀ n, llpyHashType n)
    (r₁ r₂ : ∀ n, Fin n → Bool) (q : List Bool) (h : ∀ m ≤ q.length, r₁ m = r₂ m) :
    llpyGlobalOracle b H r₁ q = llpyGlobalOracle b H r₂ q := by
  cases q with
  | nil => rfl
  | cons tag rest =>
    cases tag
    · unfold llpyGlobalOracle; dsimp only
      cases hp : parseUnaryStrict rest with
      | none => rfl
      | some p =>
        rcases p with ⟨j, tail⟩
        dsimp only
        have hlen := parseUnaryStrict_length hp
        have hle : j + tail.length + 1 ≤ (false :: rest).length := by
          simp only [List.length_cons]; omega
        rw [h _ hle]
    · unfold llpyGlobalOracle; dsimp only
      cases hp : parseUnaryStrict rest with
      | none => rfl
      | some p =>
        rcases p with ⟨m, v⟩
        dsimp only
        have hlen := parseUnaryStrict_length hp
        have hle : m ≤ (true :: rest).length := by simp only [List.length_cons]; omega
        rw [h _ hle]

/-- Single-level Section 5 oracle `(O_n^b[H, r], r)` for fixed `n ≥ 1`, `b`, `H`, `r`. -/
@[expose] noncomputable def llpyOracle (n : ℕ) (b : Bool) (H : llpyHashType n) (r : Fin n → Bool) :
    ClassicalOracle :=
  llpyGlobalOracle
    (fun m => if m = n then b else false)
    (fun m => if h : m = n then h ▸ H else fun _ _ => false)
    (fun m => if h : m = n then h ▸ r else fun _ => false)

theorem llpyOracle_eq (n : ℕ) (b : Bool) (H : llpyHashType n) (r : Fin n → Bool) :
    llpyOracle n b H r =
      llpyGlobalOracle
        (fun m => if m = n then b else false)
        (fun m => if h : m = n then h ▸ H else fun _ _ => false)
        (fun m => if h : m = n then h ▸ r else fun _ => false) := rfl

theorem llpyOracle_type0 {n : ℕ} (b : Bool) (H : llpyHashType n) (r : Fin n → Bool) (j : Fin n) :
    llpyOracle n b H r (type0Query n j.1) = r j := by
  unfold llpyOracle
  rw [llpyGlobalOracle_type0]
  simp

theorem llpyOracle_type1 {n : ℕ} (hn : 1 ≤ n) (b : Bool) (H : llpyHashType n) (r : Fin n → Bool)
    (v : Fin (llpyWordBits n) → Bool) :
    llpyOracle n b H r (type1Query n (List.ofFn v)) =
      if b then @decide (llpyRelation n H v r) (Classical.propDecidable _) else false := by
  unfold llpyOracle
  rw [llpyGlobalOracle_type1 _ _ _ hn v, ite_eq_left rfl]
  cases b
  · rfl
  · have hH : (if h : n = n then h ▸ H else fun _ _ => false) = H := dite_eq_left rfl
    have hr : (if h : n = n then h ▸ r else fun _ => false) = r := dite_eq_left rfl
    exact (@decide_eq_decide _ _ (Classical.propDecidable _) (Classical.propDecidable _)).mpr
      (by rw [hH, hr])

/-- Full `[LLPY24]` distributional oracle `{(O_n^{b_n}[H_n, r_n], r_n)}_{n ≥ 1}` with uniform
index string `r_n ∈ {0,1}^n`. -/
@[expose] noncomputable def llpyDistOracle (b : ℕ → Bool) (H : ∀ n, llpyHashType n) :
    DistributionalOracle where
  indexBits n := n
  polyIndexBits := ⟨Polynomial.X, fun n => by simp⟩
  oracle r := llpyGlobalOracle b H r
  local_dep r₁ r₂ q h := llpyGlobalOracle_local_dep b H r₁ r₂ q h

theorem llpyDistOracle_indexBits (b : ℕ → Bool) (H : ∀ n, llpyHashType n) (n : ℕ) :
    (llpyDistOracle b H).indexBits n = n := rfl

theorem llpyDistOracle_oracle (b : ℕ → Bool) (H : ∀ n, llpyHashType n) (r : ∀ n, Fin n → Bool) :
    (llpyDistOracle b H).oracle r = llpyGlobalOracle b H r := rfl

end LLPY

end Papers.arxiv_2504_19470
