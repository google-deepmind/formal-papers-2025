module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.MainTheoremBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Main Technical Theorem (`thm:main`): Point vs. Zero Obfuscation Indistinguishability

This module proves Theorem `thm:main` (`main_theorem.tex:23-37`) of Morimae, Shirakawa, and
Yamakawa (`arXiv:2506.19542`): assuming `NP ⊈ i.o.BQP` and an `(X, Y, Z)`-iO scheme `(Obf, Eval)`
for classical circuits, there exist classical-polynomial-time-computable functions `m, s : ℕ → ℕ`
(with `sMin (m λ) ≤ s λ`) such that for every polynomial `ℓ`, `ℓ(λ)` independent obfuscations of
the point circuit `P_{k, s(λ)}` (for random `k ← {0, 1}^{m(λ)}`) are computationally
indistinguishable against uniform QPT adversaries from `ℓ(λ)` independent obfuscations of the zero
circuit `Z_{m(λ), s(λ)}`.

## Main results

* `thm_main_classical`: classical-encoding (`Z = .C`) statement of Theorem `thm:main`.
* `thm_main_quantum`: quantum-encoding (`Z = .Q`) statement of Theorem `thm:main`.
* `thm_main` (Theorem `thm:main`): unified `(X, Y, Z)`-iO statement dispatching on `Z : Mode`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Classical-Encoding Case (`Z = .C`) of Theorem `thm:main` -/

private theorem one_le_sMin (n : ℕ) : 1 ≤ sMin n := by
  by_contra h
  have h0 : sMin n = 0 := by omega
  set c := pointCircuit (List.replicate n false) (sMin n)
  have hsz : c.size = 0 := by
    rw [size_pointCircuit (by simp [h0]), h0]
  have hev : c.eval Boolean.interpretation (fun _ => false) 0 = true := by
    rw [eval_pointCircuit]
    simp
  cases hwire : c.outputs 0 with
  | input i =>
    have hfalse : c.eval Boolean.interpretation (fun _ => false) 0 = false := by
      simp [Circuits.Circuit.eval, Program.trace_input, hwire]
    exact Bool.noConfusion (hev.symm.trans hfalse)
  | gate j =>
    exact absurd j.isLt (by omega)

/-- Classical-encoding (`Z = .C`) statement of Theorem `thm:main` (`main_theorem.tex:23-37`):
assuming `NP ⊈ i.o.BQP` and a classical-encoding `(X, Y, C)`-iO `O`, there exist classical
polynomial-time-computable `m, s : ℕ → ℕ` (`sMin (m λ) ≤ s λ`) such that `ℓ(λ)` copies of
`O.obf(1^λ, P_{k, s(λ)})` (for uniform `k ← {0,1}^{m(λ)}`) and `ℓ(λ)` copies of
`O.obf(1^λ, Z_{m(λ), s(λ)})` are computationally indistinguishable against uniform QPT. -/
theorem thm_main_classical {X Y : Mode} {O : ClassicalEncObf X Y} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    ∃ (m s : ℕ → ℕ),
      ComputableInPolyTime m encUnary encUnary ∧
      ComputableInPolyTime s encUnary encUnary ∧
      (∀ lam, sMin (m lam) ≤ s lam) ∧
      ∀ (ℓ : Polynomial ℕ) (A : ClassicalQPT),
        Negligible fun lam =>
          Real.toNNReal
            |(((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
                (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
                  (ℓ.eval lam)).bind fun v =>
                  A.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal -
             (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
                  (ℓ.eval lam)).bind fun v =>
                  A.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal|
    := by
  classical
  have hUP : ¬ (PromiseUP ⊆ ioBQP) := cor_VV hNP
  rw [Set.not_subset] at hUP
  obtain ⟨P, hP_UP, hP_no_io⟩ := hUP
  obtain ⟨m_poly, M, hM_pt, hP_yes, hP_no⟩ := hP_UP
  let m (lam : ℕ) : ℕ := m_poly.eval lam
  have hm_pt : ComputableInPolyTime m encUnary encUnary := computableInPolyTime_poly_eval m_poly
  have hm_pb : PolynomiallyBounded m := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hm_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  obtain ⟨s, Vbase, _, hs_pt, hs_ge, hVbase_sz, _, hVbase_ev, _, hVbase_pt, _⟩ :=
    exists_verifierShiftCircuit hM_pt hm_pt
  let Vpad (lam : ℕ) (x : List Bool) (v : BitString (m lam)) :
      Circuit Boolean.signature (m lam) 1 :=
    padCircuit (Vbase lam x (List.ofFn v)) (s lam)
  have hVpad_sz (lam : ℕ) (x : List Bool) (v : BitString (m lam)) :
      (Vpad lam x v).size = s lam :=
    size_padCircuit_of_le _ (by have := hVbase_sz lam x (List.ofFn v); omega)
  have hVpad_ev (lam : ℕ) (x : List Bool) (v z : BitString (m lam)) (hx : x.length = lam) :
      (Vpad lam x v).eval Boolean.interpretation z 0 =
        M (x, List.ofFn fun i : Fin (m lam) => xor (v i) (z i)) := by
    dsimp only [Vpad]
    rw [congrFun (eval_padCircuit _ _ z) 0, hVbase_ev lam x (List.ofFn v) z hx List.length_ofFn]
    congr 3; funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have hs_pb : PolynomiallyBounded s := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hs_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  refine ⟨m, s, hm_pt, hs_pt, hs_ge, fun ℓ A => ?_⟩
  by_contra hnot_neg
  obtain ⟨p, hside⟩ := not_negligible_exists_io_inv_poly hnot_neg
  have hex_pos : ∃ A0 : ClassicalQPT, ∀ N : ℕ, ∃ lam ≥ N,
      1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
            (ℓ.eval lam)).bind fun v =>
            A0.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal -
        (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
            (ℓ.eval lam)).bind fun v =>
            A0.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal := by
    rcases hside with hpos | hneg
    · exact ⟨A, hpos⟩
    · have hflip_pt : ComputableInPolyTime (fun w : List Bool => [!(w.headD false)])
          encBits encBits := by
        have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
        exact hsing.comp (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.headD false))
      refine ⟨A.postprocess (fun w => [!(w.headD false)]) hflip_pt, fun N => ?_⟩
      obtain ⟨lam, hlam, hge⟩ := hneg N
      refine ⟨lam, hlam, ?_⟩
      have hflip_prob (μ : PMF (List Bool)) :
          ((μ.bind fun inp => (A.postprocess _ hflip_pt).evalBit inp) true).toReal =
            1 - ((μ.bind fun inp => A.evalBit inp) true).toReal := by
        have hcomp : (μ.bind fun inp => (A.postprocess _ hflip_pt).evalBit inp) =
            (μ.bind fun inp => A.evalBit inp).map Bool.not := by
          rw [PMF.map_bind]
          congr 1; funext inp
          simp only [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_postprocess, PMF.map_comp]
          rfl
        rw [hcomp]
        have hsum := ((μ.bind fun inp => A.evalBit inp).map Bool.not).tsum_coe
        rw [tsum_bool] at hsum
        have hmap_f : ((μ.bind fun inp => A.evalBit inp).map Bool.not) false =
            (μ.bind fun inp => A.evalBit inp) true := by
          rw [PMF.map_apply, tsum_bool]; simp
        rw [hmap_f] at hsum
        have hreal := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at hreal
        linarith
      have h1 := hflip_prob ((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
        (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
          (ℓ.eval lam)).map fun v => encPair encUnary (encList encBits) (lam, List.ofFn v))
      have h2 := hflip_prob ((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
          (ℓ.eval lam)).map fun v => encPair encUnary (encList encBits) (lam, List.ofFn v))
      simp only [PMF.bind_bind, PMF.bind_map] at h1 h2
      have h1' :
          (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
            (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun v =>
              (A.postprocess _ hflip_pt).evalBit (encPair encUnary (encList encBits)
                (lam, List.ofFn v))) true).toReal =
          1 - (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
            (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩) (ℓ.eval lam)).bind fun v =>
              A.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal := h1
      have h2' :
          (((PMF.iid (O.obfEval lam ⟨m lam,
            zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind fun v =>
              (A.postprocess _ hflip_pt).evalBit (encPair encUnary (encList encBits)
                (lam, List.ofFn v))) true).toReal =
          1 - (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
            (ℓ.eval lam)).bind fun v =>
              A.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal := h2
      linarith
  obtain ⟨A0, hA0_io⟩ := hex_pos
  have hdropZ : ComputableInPolyTime
      (fun q : ℕ × (List (List Bool) × List Bool) =>
        encPair encUnary (encList encBits) (q.1, q.2.1))
      (encPair encUnary (encPair (encList encBits) encBits)) encBits := by
    have hlam := ComputableInPolyTime.fst encUnary (encPair (encList encBits) encBits)
    have hobfs := (ComputableInPolyTime.fst (encList encBits) encBits).comp
      (ComputableInPolyTime.snd encUnary (encPair (encList encBits) encBits))
    exact ComputableInPolyTime.encoding_comp (hlam.prod hobfs)
  obtain ⟨cD, dD, hpbD⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hdropZ)
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A0.polyTime_width
  let WA (L : ℕ) : ℕ := cA * (cD * (L + 1) ^ dD + 1) ^ dA
  have hWA : ComputableInPolyTime WA encUnary encUnary :=
    (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp
        (((ComputableInPolyTime.const cD).unary_mul'
          ((ComputableInPolyTime.unary_pow dD).comp
            ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))).unary_add'
          (.const 1)))
  obtain ⟨Aext, hAext⟩ := exists_classicalQPT_ofOraclePPTOn WA hWA
    (fun q : ℕ × (List (List Bool) × List Bool) =>
      let inp := encPair encUnary (encList encBits) (q.1, q.2.1)
      shiftProgram 0 (A0.width inp.length) (A0.program inp))
    (isOraclePPTOn_shiftProgram A0.oraclePPT hdropZ (.const 0)
      (A0.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hdropZ)))
  have hAext_eq (lam : ℕ) (obfs : List (List Bool)) (z : List Bool) :
      Aext.evalBit (encPair encUnary (encPair (encList encBits) encBits) (lam, (obfs, z))) =
      A0.evalBit (encPair encUnary (encList encBits) (lam, obfs)) := by
    rw [ClassicalQPT.evalBit_eq, ClassicalQPT.evalBit_eq, hAext]
    have hlen := hpbD (lam, (obfs, z))
    simp only [Function.comp_apply] at hlen
    have hlen' : (encPair encUnary (encList encBits) (lam, obfs)).length ≤
        cD * ((encPair encUnary (encPair (encList encBits) encBits) (lam, (obfs, z))).length + 1) ^
          dD := hlen
    have hw := hpbA (encPair encUnary (encList encBits) (lam, obfs)).length
    simp only [encUnary_apply, List.length_replicate] at hw
    have hw_le : A0.width (encPair encUnary (encList encBits) (lam, obfs)).length ≤
        WA (encPair encUnary (encPair (encList encBits) encBits) (lam, (obfs, z))).length :=
      le_trans hw (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (Nat.add_le_add_right hlen' 1) dA))
    rw [runWith_shiftProgram_zero_classical A0 _ hw_le]
  let ℓ' (lam : ℕ) : ℕ := max 1 (ℓ.eval lam)
  have hℓ'_pt : ComputableInPolyTime ℓ' encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 1).prod
      (computableInPolyTime_poly_eval ℓ))
  have hℓ'_pos : ∀ lam, 0 < ℓ' lam := fun lam => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hℓ'_pb : PolynomiallyBounded ℓ' := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hℓ'_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  let accC (lam : ℕ) (C : Circuit Boolean.signature (m lam) 1) : ℝ :=
    (((PMF.iid (O.obfEval lam ⟨m lam, C⟩) (ℓ' lam)).bind fun v =>
      Aext.evalBit (encPair encUnary (encPair (encList encBits) encBits)
        (lam, (List.ofFn v, [])))) true).toReal
  have hpoly4 : PolynomiallyBounded fun lam => 4 * (p.eval lam + 1) := by
    obtain ⟨g, hg, hle⟩ := (computableInPolyTime_poly_eval p).polyBounded
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hg
    rw [polynomiallyBounded_iff_le]
    refine ⟨4 * c + 4, d, fun lam => ?_⟩
    have h1 := hle lam; simp only [encUnary_apply, List.length_replicate] at h1
    have h2 := hcd lam; have hp1 : 1 ≤ (lam + 1) ^ d := one_le_pow₀ (by omega)
    nlinarith
  have hZ_pad_close : ∃ Nz : ℕ, ∀ lam ≥ Nz,
      |accC lam (zeroCircuit (m lam) (s lam)) -
       accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam))| ≤
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    have hneg := O.multiCopy_indistinguishable hO.2
      (fun lam => zeroCircuit (m lam) (s lam))
      (fun lam => padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam))
      hm_pb
      (by simpa only [fun lam => size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam))]
        using hs_pb)
      (fun lam => by
        rw [size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam)),
          size_padCircuit_of_le _
            (by rw [size_zeroCircuit (one_le_sMin (m lam))]; exact hs_ge lam)])
      (fun lam x => by
        rw [congrFun (eval_padCircuit _ _ x) 0, eval_zeroCircuit, eval_zeroCircuit])
      ℓ' hℓ'_pb (fun _ => []) (by rw [polynomiallyBounded_iff_le]; exact ⟨0, 0, fun _ => by simp⟩)
      Aext
    obtain ⟨Nz, hNz⟩ := Filter.eventually_atTop.mp
      (hneg.eventually_le_inv_polynomial hpoly4 (fun _ => by omega))
    refine ⟨Nz, fun lam hlam => ?_⟩
    have h1 := hNz lam hlam
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at h1
    simpa only [accC, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h1
  have hVP_close : ∃ Nvp : ℕ, ∀ lam ≥ Nvp, ∀ x ∈ P.yes, x.length = lam →
      ∀ (w v : BitString (m lam)), M (x, List.ofFn w) = true →
      |accC lam (Vpad lam x v) -
       accC lam (pointCircuitBit (fun i => xor (w i) (v i)) (s lam))| ≤
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    by_contra hno
    push Not at hno
    let bad (lam : ℕ) : Prop :=
      ∃ x ∈ P.yes, x.length = lam ∧ ∃ (w v : BitString (m lam)),
        M (x, List.ofFn w) = true ∧
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) <
          |accC lam (Vpad lam x v) -
           accC lam (pointCircuitBit (fun i => xor (w i) (v i)) (s lam))|
    let D₀ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      if h : bad lam then
        let x := Classical.choose h
        let h2 := (Classical.choose_spec h).2.2
        let v := Classical.choose (Classical.choose_spec h2)
        Vpad lam x v
      else zeroCircuit (m lam) (s lam)
    let D₁ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      if h : bad lam then
        let h2 := (Classical.choose_spec h).2.2
        let w := Classical.choose h2
        let v := Classical.choose (Classical.choose_spec h2)
        pointCircuitBit (fun i => xor (w i) (v i)) (s lam)
      else zeroCircuit (m lam) (s lam)
    have hD_sz (lam : ℕ) : (D₀ lam).size = s lam ∧ (D₁ lam).size = s lam := by
      dsimp only [D₀, D₁]
      split_ifs with hb
      · exact ⟨hVpad_sz lam _ _, size_pointCircuitBit _ (hs_ge lam)⟩
      · exact ⟨size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam)),
          size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam))⟩
    have hD_eq (lam : ℕ) (z : BitString (m lam)) :
        (D₀ lam).eval Boolean.interpretation z 0 = (D₁ lam).eval Boolean.interpretation z 0 := by
      dsimp only [D₀, D₁]
      split_ifs with hb
      · set x := Classical.choose hb
        have hx_yes : x ∈ P.yes := (Classical.choose_spec hb).1
        have hx_len : x.length = lam := (Classical.choose_spec hb).2.1
        set h2 := (Classical.choose_spec hb).2.2
        set w := Classical.choose h2
        set v := Classical.choose (Classical.choose_spec h2)
        have hw_M : M (x, List.ofFn w) = true :=
          (Classical.choose_spec (Classical.choose_spec h2)).1
        rw [hVpad_ev lam x v z hx_len, eval_pointCircuitBit, Bool.eq_iff_iff, decide_eq_true_eq]
        obtain ⟨wu, -, hwu_uniq⟩ := hP_yes x hx_yes
        have hml : m_poly.eval x.length = m lam := congrArg m_poly.eval hx_len
        have hofFn_cast (f : BitString (m lam)) :
            List.ofFn (f ∘ Fin.cast hml) = List.ofFn f :=
          List.ext_getElem (by simp [hml]) fun j _ _ => by simp
        have hw_eq : w ∘ Fin.cast hml = wu :=
          hwu_uniq (w ∘ Fin.cast hml) (by dsimp only; rw [hofFn_cast]; exact hw_M)
        constructor
        · intro hMz
          have hz_eq : (fun i => xor (v i) (z i)) ∘ Fin.cast hml = wu :=
            hwu_uniq _ (by dsimp only; rw [hofFn_cast]; exact hMz)
          funext i
          have h1 := congrFun (hz_eq.trans hw_eq.symm) (Fin.cast hml.symm i)
          simp only [Function.comp_apply,
            show Fin.cast hml (Fin.cast hml.symm i) = i from Fin.ext rfl] at h1
          change z i = xor (w i) (v i)
          cases hvj : v i <;> cases hzz : z i <;> cases hwj : w i <;> simp [hvj, hzz, hwj] at h1 ⊢
        · intro hzeq
          have hzw : (fun i : Fin (m lam) => xor (v i) (z i)) = w := by
            funext i
            rw [hzeq]
            change xor (v i) (xor (w i) (v i)) = w i
            cases v i <;> cases w i <;> simp
          rw [hzw]; exact hw_M
      · rfl
    have hneg := O.multiCopy_indistinguishable hO.2 D₀ D₁ hm_pb
      (by simpa only [fun lam => (hD_sz lam).1] using hs_pb)
      (fun lam => by rw [(hD_sz lam).1, (hD_sz lam).2]) hD_eq ℓ' hℓ'_pb
      (fun _ => []) (by rw [polynomiallyBounded_iff_le]; exact ⟨0, 0, fun _ => by simp⟩) Aext
    obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp
      (hneg.eventually_le_inv_polynomial hpoly4 (fun _ => by omega))
    obtain ⟨lam, hlam, x, hx_yes, hx_len, w, v, hw_M, hgt⟩ := hno Nb
    have hbad : bad lam := ⟨x, hx_yes, hx_len, w, v, hw_M, hgt⟩
    have h1 := hNb lam hlam
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at h1
    have hgt' := (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hbad).2.2)).2
    have hD0_eq : D₀ lam = Vpad lam (Classical.choose hbad)
        (Classical.choose (Classical.choose_spec (Classical.choose_spec hbad).2.2)) :=
      dite_eq_left hbad
    have hD1_eq : D₁ lam = pointCircuitBit (fun i =>
        xor (Classical.choose (Classical.choose_spec hbad).2.2 i)
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hbad).2.2) i))
        (s lam) := dite_eq_left hbad
    have h1' : |accC lam (D₀ lam) - accC lam (D₁ lam)| ≤
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
      simpa only [accC, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h1
    rw [hD0_eq, hD1_eq] at h1'
    linarith
  let p4 : Polynomial ℕ := Polynomial.C 4 * (p + 1)
  obtain ⟨Ext, hExt⟩ := O.lem_diO_multiCopy_of_hybrids hO.2 ℓ' hℓ'_pt hℓ'_pos Aext p4
  have hExt_unif : ∃ Next : ℕ, ∀ lam ≥ Next, ∀ x ∈ P.yes, x.length = lam →
      ∀ v : BitString (m lam),
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
          accC lam (Vpad lam x v) -
          accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) →
        (1 / 2 : ℝ) ≤
          ((Ext.eval (encPair encUnary
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
            (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).toOuterMeasure
            { z | ∃ u : BitString (m lam), z = List.ofFn u ∧
              (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 ≠
              (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 }).toReal := by
    by_contra hno
    push Not at hno
    let badE (lam : ℕ) : Prop :=
      ∃ x ∈ P.yes, x.length = lam ∧ ∃ v : BitString (m lam),
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
          accC lam (Vpad lam x v) -
          accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) ∧
        ((Ext.eval (encPair encUnary
          (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
          (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
            (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).toOuterMeasure
          { z | ∃ u : BitString (m lam), z = List.ofFn u ∧
            (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 ≠
            (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 }).toReal < 1 / 2
    let B₀ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      zeroCircuit (m lam) (sMin (m lam))
    let B₁ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      if h : badE lam then
        let x := Classical.choose h
        let v := Classical.choose (Classical.choose_spec h).2.2
        Vbase lam x (List.ofFn v)
      else zeroCircuit (m lam) (sMin (m lam))
    have hB0_sz (lam : ℕ) : (B₀ lam).size = sMin (m lam) :=
      size_zeroCircuit (one_le_sMin (m lam))
    have hB0_pb : PolynomiallyBounded (fun lam => (B₀ lam).size) := by
      have hsmin_pb : PolynomiallyBounded (fun lam => sMin (m lam)) := by
        obtain ⟨c, d, hcd⟩ := exists_poly_bound (computableInPolyTime_sMin.comp hm_pt)
        rw [polynomiallyBounded_iff_le]
        exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
      simpa only [hB0_sz] using hsmin_pb
    have hB1_pb : PolynomiallyBounded (fun lam => (B₁ lam).size) := by
      obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs_pb
      rw [polynomiallyBounded_iff_le]
      refine ⟨cs, ds, fun lam => ?_⟩
      dsimp only [B₁]
      split_ifs
      · have h1 := hVbase_sz lam (Classical.choose ‹badE lam›)
          (List.ofFn (Classical.choose (Classical.choose_spec ‹badE lam›).2.2))
        have h2 := hcs lam; omega
      · have h1 := hs_ge lam; have h2 := hcs lam
        rw [size_zeroCircuit (one_le_sMin (m lam))]; omega
    have huniq : ∀ lam (u₁ u₂ : BitString (m lam)),
        (B₀ lam).eval Boolean.interpretation u₁ 0 ≠ (B₁ lam).eval Boolean.interpretation u₁ 0 →
        (B₀ lam).eval Boolean.interpretation u₂ 0 ≠ (B₁ lam).eval Boolean.interpretation u₂ 0 →
        u₁ = u₂ := by
      intro lam u₁ u₂ hne1 hne2
      dsimp only [B₀, B₁] at hne1 hne2
      split_ifs at hne1 hne2 with hb
      · set x := Classical.choose hb
        have hx_yes : x ∈ P.yes := (Classical.choose_spec hb).1
        have hx_len : x.length = lam := (Classical.choose_spec hb).2.1
        set v := Classical.choose (Classical.choose_spec hb).2.2
        have hv1 : (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u₁ 0 = true := by
          rw [eval_zeroCircuit] at hne1; exact Bool.eq_true_of_not_eq_false (Ne.symm hne1)
        have hv2 : (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u₂ 0 = true := by
          rw [eval_zeroCircuit] at hne2; exact Bool.eq_true_of_not_eq_false (Ne.symm hne2)
        rw [hVbase_ev lam x (List.ofFn v) u₁ hx_len List.length_ofFn] at hv1
        rw [hVbase_ev lam x (List.ofFn v) u₂ hx_len List.length_ofFn] at hv2
        obtain ⟨wu, -, hwu_uniq⟩ := hP_yes x hx_yes
        have hml : m_poly.eval x.length = m lam := congrArg m_poly.eval hx_len
        have harg (u : BitString (m lam)) :
            (List.ofFn fun i : Fin (m lam) => xor ((List.ofFn v).getD i.val false) (u i)) =
            List.ofFn ((fun i : Fin (m lam) => xor (v i) (u i)) ∘ Fin.cast hml) := by
          refine List.ext_getElem (by simp [hml]) fun j hj1 hj2 => ?_
          simp [List.getD_eq_getElem?_getD]
        rw [harg u₁] at hv1; rw [harg u₂] at hv2
        have heq1 := hwu_uniq _ hv1
        have heq2 := hwu_uniq _ hv2
        funext i
        have h1 := congrFun (heq1.trans heq2.symm) (Fin.cast hml.symm i)
        simp only [Function.comp_apply,
          show Fin.cast hml (Fin.cast hml.symm i) = i from Fin.ext rfl] at h1
        cases hvi : v i <;> cases hu1 : u₁ i <;> cases hu2 : u₂ i <;> simp [hvi, hu1, hu2] at h1 ⊢
      · exact absurd rfl hne1
    obtain ⟨Ne, hNe⟩ := hExt m B₀ B₁ hm_pb hB0_pb hB1_pb huniq
      (fun _ => []) (by rw [polynomiallyBounded_iff_le]; exact ⟨0, 0, fun _ => by simp⟩)
    obtain ⟨lam, hlam, x, hx_yes, hx_len, v, hadv, hlt⟩ := hno Ne
    have hb : badE lam := ⟨x, hx_yes, hx_len, v, hadv, hlt⟩
    set xb := Classical.choose hb
    set vb := Classical.choose (Classical.choose_spec hb).2.2
    have hb_spec := Classical.choose_spec (Classical.choose_spec hb).2.2
    have hB1_eq : B₁ lam = Vbase lam xb (List.ofFn vb) := dite_eq_left hb
    have hS_eq : (B₀ lam).size + (B₁ lam).size + 4 * m lam + 8 = s lam := by
      rw [hB0_sz, hB1_eq]
      have := hVbase_sz lam xb (List.ofFn vb); omega
    have hp4_le : 1 / (((p4.eval lam : ℕ) : ℝ) + 1) ≤ 1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
      have hp4_val : ((p4.eval lam : ℕ) : ℝ) + 1 = 4 * (((p.eval lam : ℕ) : ℝ) + 1) + 1 := by
        simp only [p4, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_one]
        push_cast; ring
      rw [hp4_val]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hres := hNe lam hlam (by
      rw [hS_eq, hB1_eq]
      exact le_trans hp4_le hb_spec.1)
    rw [hB1_eq] at hres
    exact not_lt.mpr hres hb_spec.2
  obtain ⟨Nz, hNz⟩ := hZ_pad_close
  obtain ⟨Nvp, hNvp⟩ := hVP_close
  obtain ⟨Next, hNext⟩ := hExt_unif
  apply hP_no_io
  refine mem_ioBQP_of_good_extractor hM_pt hP_no hVbase_ev hVbase_pt Ext p fun N => ?_
  obtain ⟨lam, hlam, hA0_gap⟩ := hA0_io (max N (max Nz (max Nvp Next)))
  have hlamN : N ≤ lam := le_trans (le_max_left _ _) hlam
  have hlamNz : Nz ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
  have hlamNvp : Nvp ≤ lam :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlam
  have hlamNext : Next ≤ lam :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlam
  have hℓ_pos_lam : 0 < ℓ.eval lam := by
    by_contra h0
    have heq0 : ℓ.eval lam = 0 := by omega
    rw [heq0] at hA0_gap
    have hiid0 (μ : PMF (List Bool)) : PMF.iid μ 0 = PMF.pure Fin.elim0 := rfl
    simp only [hiid0, PMF.pure_bind, PMF.bind_const] at hA0_gap
    have hpos : (0 : ℝ) < 1 / (((p.eval lam : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hℓ'_eq : ℓ' lam = ℓ.eval lam := max_eq_right hℓ_pos_lam
  refine ⟨lam, hlamN, fun x hx_yes hx_len => ?_⟩
  obtain ⟨w, hw_M, _⟩ := hP_yes x hx_yes
  let w' : BitString (m lam) := w ∘ Fin.cast (by rw [hx_len])
  have hw'_M : M (x, List.ofFn w') = true := by
    have : List.ofFn w' = List.ofFn w :=
      List.ext_getElem (by simp [hx_len, m]) fun j _ _ => by simp [w']
    rwa [this]
  have havg_V :
      1 / (2 * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
        (1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
          (accC lam (Vpad lam x v) -
           accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam))) := by
    have hA0_acc :
        1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
          (1 / (2 ^ m lam : ℝ)) * ∑ k : BitString (m lam),
            accC lam (pointCircuitBit k (s lam)) -
          accC lam (zeroCircuit (m lam) (s lam)) := by
      rw [uniformBitString_bind_toReal] at hA0_gap
      have hconv (C : Circuit Boolean.signature (m lam) 1) :
          (((PMF.iid (O.obfEval lam ⟨m lam, C⟩) (ℓ.eval lam)).bind fun v =>
            A0.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal =
          accC lam C := by
        dsimp only [accC]; rw [hℓ'_eq]
        congr 3; funext v; exact (hAext_eq lam (List.ofFn v) []).symm
      simpa only [hconv] using hA0_gap
    have hshift := sum_xor_shift w' (fun k => accC lam (pointCircuitBit k (s lam)))
    have hvp_avg :
        |(1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
            (accC lam (Vpad lam x v) -
             accC lam (pointCircuitBit (fun i => xor (w' i) (v i)) (s lam)))| ≤
          1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m lam : ℝ))]
      calc (1 / (2 ^ m lam : ℝ)) * |∑ v : BitString (m lam), _|
          ≤ (1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
              |accC lam (Vpad lam x v) -
               accC lam (pointCircuitBit (fun i => xor (w' i) (v i)) (s lam))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (2 ^ m lam : ℝ)) * ∑ _v : BitString (m lam),
              (1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
              hNvp lam hlamNvp x hx_yes hx_len w' v hw'_M) (by positivity)
        _ = 1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
            simp [Fintype.card_bool, Fintype.card_fin]
    have hz_c := abs_le.mp (hNz lam hlamNz)
    have hvp_c := abs_le.mp hvp_avg
    have hconst_sum :
        (1 / (2 ^ m lam : ℝ)) * ∑ _v : BitString (m lam),
          accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) =
        accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [Finset.sum_sub_distrib, mul_sub, hconst_sum]
    rw [Finset.sum_sub_distrib, mul_sub] at hvp_c
    rw [hshift] at hvp_c
    have hfrac : 1 / (((p.eval lam : ℕ) : ℝ) + 1) -
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) -
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) =
        1 / (2 * (((p.eval lam : ℕ) : ℝ) + 1)) := by field_simp; ring
    linarith
  have hmarkov := markov_good_density (τ := 1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)))
    (f := fun v => accC lam (Vpad lam x v) -
      accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)))
    (fun v => by
      have h1 : accC lam (Vpad lam x v) ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ true)
      have h2 : 0 ≤ accC lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) :=
        ENNReal.toReal_nonneg
      linarith)
    (by positivity)
    (by
      have h2 : 2 * (1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1))) =
          1 / (2 * (((p.eval lam : ℕ) : ℝ) + 1)) := by field_simp; ring
      rw [h2]; exact havg_V)
  refine le_trans hmarkov (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    push_cast at hv
    exact hNext lam hlamNext x hx_yes hx_len v hv

/-! ### Quantum-Encoding Case (`Z = .Q`) of Theorem `thm:main` -/

/-- Casting `QuantumState` along an equality `hq : q₁ = q₂` leaves `PMF.iid` tensor-tuple
evaluation by any `QuantumInputQPT` unchanged. -/
private theorem iid_cast_evalBit (A : QuantumInputQPT) (cls : List Bool) {k q₁ q₂ : ℕ}
    (hq : q₁ = q₂) (μ : PMF (QuantumState q₁)) :
    ((PMF.iid (μ.map (QuantumState.cast hq)) k).bind fun f =>
      A.evalBit cls (QuantumState.tensorTuple f)) =
    (PMF.iid μ k).bind fun f => A.evalBit cls (QuantumState.tensorTuple f) := by
  subst hq
  have hcast : QuantumState.cast (rfl : q₁ = q₁) = id := by
    funext ρ
    ext u v
    rfl
  rw [hcast, PMF.map_id]

/-- Quantum-encoding (`Z = .Q`) statement of Theorem `thm:main` (`main_theorem.tex:23-37`):
assuming `NP ⊈ i.o.BQP` and a quantum-encoding `(Q, Q, Q)`-iO `O`, there exist classical
polynomial-time-computable `m, s : ℕ → ℕ` (`sMin (m λ) ≤ s λ`) such that `ℓ(λ)` tensor copies of
`O.obf(1^λ, P_{k, s(λ)})` (for uniform `k ← {0,1}^{m(λ)}`) and `ℓ(λ)` tensor copies of
`O.obf(1^λ, Z_{m(λ), s(λ)})` are computationally indistinguishable against uniform QPT. -/
theorem thm_main_quantum {O : QuantumEncObf} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    ∃ (m s : ℕ → ℕ),
      ComputableInPolyTime m encUnary encUnary ∧
      ComputableInPolyTime s encUnary encUnary ∧
      (∀ lam, sMin (m lam) ≤ s lam) ∧
      ∀ (ℓ : Polynomial ℕ) (A : QuantumInputQPT),
        Negligible fun lam =>
          Real.toNNReal
            |(((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
                (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
                  (ℓ.eval lam)).bind fun f =>
                  A.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal -
             (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
                  (ℓ.eval lam)).bind fun f =>
                  A.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal| := by
  classical
  have hUP : ¬ (PromiseUP ⊆ ioBQP) := cor_VV hNP
  rw [Set.not_subset] at hUP
  obtain ⟨P, hP_UP, hP_no_io⟩ := hUP
  obtain ⟨m_poly, M, hM_pt, hP_yes, hP_no⟩ := hP_UP
  let m (lam : ℕ) : ℕ := m_poly.eval lam
  have hm_pt : ComputableInPolyTime m encUnary encUnary := computableInPolyTime_poly_eval m_poly
  have hm_pb : PolynomiallyBounded m := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hm_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  obtain ⟨s, Vbase, _, hs_pt, hs_ge, hVbase_sz, _, hVbase_ev, _, hVbase_pt, _⟩ :=
    exists_verifierShiftCircuit hM_pt hm_pt
  let Vpad (lam : ℕ) (x : List Bool) (v : BitString (m lam)) :
      Circuit Boolean.signature (m lam) 1 :=
    padCircuit (Vbase lam x (List.ofFn v)) (s lam)
  have hVpad_sz (lam : ℕ) (x : List Bool) (v : BitString (m lam)) :
      (Vpad lam x v).size = s lam :=
    size_padCircuit_of_le _ (by have := hVbase_sz lam x (List.ofFn v); omega)
  have hVpad_ev (lam : ℕ) (x : List Bool) (v z : BitString (m lam)) (hx : x.length = lam) :
      (Vpad lam x v).eval Boolean.interpretation z 0 =
        M (x, List.ofFn fun i : Fin (m lam) => xor (v i) (z i)) := by
    dsimp only [Vpad]
    rw [congrFun (eval_padCircuit _ _ z) 0, hVbase_ev lam x (List.ofFn v) z hx List.length_ofFn]
    congr 3; funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have hs_pb : PolynomiallyBounded s := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hs_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  refine ⟨m, s, hm_pt, hs_pt, hs_ge, fun ℓ A => ?_⟩
  by_contra hnot_neg
  obtain ⟨p, hside⟩ := not_negligible_exists_io_inv_poly hnot_neg
  have hex_pos : ∃ A0 : QuantumInputQPT, ∀ N : ℕ, ∃ lam ≥ N,
      1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
            (ℓ.eval lam)).bind fun f =>
            A0.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal -
        (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
            (ℓ.eval lam)).bind fun f =>
            A0.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal := by
    rcases hside with hpos | hneg
    · exact ⟨A, hpos⟩
    · have hflip_pt : ComputableInPolyTime (fun w : List Bool => [!(w.headD false)])
          encBits encBits := by
        have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
        exact hsing.comp (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.headD false))
      refine ⟨A.postprocess (fun w => [!(w.headD false)]) hflip_pt, fun N => ?_⟩
      obtain ⟨lam, hlam, hge⟩ := hneg N
      refine ⟨lam, hlam, ?_⟩
      have hflip_prob {q : ℕ} (μ : PMF (QuantumState q)) :
          ((μ.bind fun ρ =>
            (A.postprocess _ hflip_pt).evalBit (encUnary lam) ρ) true).toReal =
          1 - ((μ.bind fun ρ => A.evalBit (encUnary lam) ρ) true).toReal := by
        have hcomp : (μ.bind fun ρ => (A.postprocess _ hflip_pt).evalBit (encUnary lam) ρ) =
            (μ.bind fun ρ => A.evalBit (encUnary lam) ρ).map Bool.not := by
          rw [PMF.map_bind]
          congr 1; funext ρ
          simp only [QuantumInputQPT.evalBit_eq, QuantumInputQPT.eval_postprocess, PMF.map_comp]
          rfl
        rw [hcomp]
        have hsum := ((μ.bind fun ρ => A.evalBit (encUnary lam) ρ).map Bool.not).tsum_coe
        rw [tsum_bool] at hsum
        have hmap_f : ((μ.bind fun ρ => A.evalBit (encUnary lam) ρ).map Bool.not) false =
            (μ.bind fun ρ => A.evalBit (encUnary lam) ρ) true := by
          rw [PMF.map_apply, tsum_bool]; simp
        rw [hmap_f] at hsum
        have hreal := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at hreal
        linarith
      have h1_k (k : BitString (m lam)) :
          (((PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
              (ℓ.eval lam)).bind fun f =>
              (A.postprocess _ hflip_pt).evalBit (encUnary lam)
                (QuantumState.tensorTuple f)) true).toReal =
          1 - (((PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
              (ℓ.eval lam)).bind fun f =>
              A.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal := by
        have h := hflip_prob
          ((PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
            (ℓ.eval lam)).map QuantumState.tensorTuple)
        rw [PMF.bind_map, PMF.bind_map] at h
        exact h
      have h1 : (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
            (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
              (ℓ.eval lam)).bind fun f =>
              (A.postprocess _ hflip_pt).evalBit (encUnary lam)
                (QuantumState.tensorTuple f)) true).toReal =
          1 - (((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
            (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
              (ℓ.eval lam)).bind fun f =>
              A.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal := by
        rw [uniformBitString_bind_toReal, uniformBitString_bind_toReal]
        simp_rw [h1_k]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_ofNat, mul_sub]
        have hne : (2 ^ m lam : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have h2 := hflip_prob ((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
          (ℓ.eval lam)).map QuantumState.tensorTuple)
      rw [PMF.bind_map, PMF.bind_map] at h2
      have h2' :
          (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind
            fun f => (A.postprocess _ hflip_pt).evalBit (encUnary lam)
              (QuantumState.tensorTuple f)) true).toReal =
          1 - (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩) (ℓ.eval lam)).bind
            fun f => A.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal := h2
      linarith
  obtain ⟨A0, hA0_io⟩ := hex_pos
  -- Wrap `A0` into `Aext` expecting `encPair encUnary encBits (lam, z)` by dropping `z`.
  obtain ⟨cA, dA, hpbA⟩ := exists_poly_bound A0.polyTime_width
  let WA (L q : ℕ) : ℕ := max q (cA * (2 * L + 1 + q + 1) ^ dA)
  have hWA : ComputableInPolyTime (fun r : ℕ × ℕ => WA r.1 r.2)
      (encPair encUnary encUnary) encUnary := by
    have hL := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have harg := ((((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
      hq).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (hq.prod ((ComputableInPolyTime.const cA).unary_mul'
        ((ComputableInPolyTime.unary_pow dA).comp harg)))
  have hdrop : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × ℕ => (encUnary r.1.1, r.2))
      (encPair (encPair encUnary encBits) encUnary) (encPair encBits encUnary) := by
    have hlam := (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary)
    have hq := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    exact (ComputableInPolyTime.encoding_comp hlam).prod hq
  obtain ⟨Aext, hAext⟩ := exists_quantumInputQPT_ofOraclePPTOn WA hWA (fun _ _ => le_max_left _ _)
    (fun r : (ℕ × List Bool) × ℕ =>
      shiftProgram 0 (A0.width (encUnary r.1.1).length r.2) (A0.program (encUnary r.1.1, r.2)))
    (isOraclePPTOn_shiftProgram A0.oraclePPT hdrop (.const 0)
      (A0.polyTime_width.comp
        ((ComputableInPolyTime.length_bits.comp
          ((ComputableInPolyTime.fst encBits encUnary).comp hdrop)).prod
          ((ComputableInPolyTime.snd encBits encUnary).comp hdrop))))
  have hAext_eq (lam : ℕ) (z : List Bool) {q : ℕ} (ρ : QuantumState q) :
      Aext.evalBit (encPair encUnary encBits (lam, z)) ρ = A0.evalBit (encUnary lam) ρ := by
    rw [QuantumInputQPT.evalBit_eq, QuantumInputQPT.evalBit_eq, hAext (lam, z) ρ]
    have hlamL : lam ≤ (encPair encUnary encBits (lam, z)).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hw := hpbA (lam, q)
    simp only [length_encPair, encUnary_apply, List.length_replicate] at hw
    have hw_le : A0.width (encUnary lam).length q ≤
      WA (encPair encUnary encBits (lam, z)).length q := by
      simp only [encUnary_apply, List.length_replicate, WA]
      exact le_trans (le_trans hw (Nat.mul_le_mul_left cA
        (Nat.pow_le_pow_left (by omega) dA))) (le_max_right _ _)
    rw [runWith_shiftProgram_zero_quantumInput A0 (encUnary lam) (le_max_left _ _) hw_le ρ]
  let ℓ' (lam : ℕ) : ℕ := max 1 (ℓ.eval lam)
  have hℓ'_pt : ComputableInPolyTime ℓ' encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 1).prod
      (computableInPolyTime_poly_eval ℓ))
  have hℓ'_pos : ∀ lam, 0 < ℓ' lam := fun lam => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hℓ'_pb : PolynomiallyBounded ℓ' := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hℓ'_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  let accQ (lam : ℕ) (C : Circuit Boolean.signature (m lam) 1) : ℝ :=
    (((PMF.iid (O.obfEval lam ⟨m lam, C⟩) (ℓ' lam)).bind fun f =>
      Aext.evalBit (encPair encUnary encBits (lam, []))
        (QuantumState.tensorTuple f)) true).toReal
  have hpoly4 : PolynomiallyBounded fun lam => 4 * (p.eval lam + 1) := by
    obtain ⟨g, hg, hle⟩ := (computableInPolyTime_poly_eval p).polyBounded
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hg
    rw [polynomiallyBounded_iff_le]
    refine ⟨4 * c + 4, d, fun lam => ?_⟩
    have h1 := hle lam; simp only [encUnary_apply, List.length_replicate] at h1
    have h2 := hcd lam; have hp1 : 1 ≤ (lam + 1) ^ d := one_le_pow₀ (by omega)
    nlinarith
  have hZ_pad_close : ∃ Nz : ℕ, ∀ lam ≥ Nz,
      |accQ lam (zeroCircuit (m lam) (s lam)) -
       accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam))| ≤
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    have hneg := O.multiCopy_indistinguishable hO.2
      (fun lam => zeroCircuit (m lam) (s lam))
      (fun lam => padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam))
      hm_pb
      (by simpa only [fun lam => size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam))]
        using hs_pb)
      (fun lam => by
        rw [size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam)),
          size_padCircuit_of_le _
            (by rw [size_zeroCircuit (one_le_sMin (m lam))]; exact hs_ge lam)])
      (fun lam x => by
        rw [congrFun (eval_padCircuit _ _ x) 0, eval_zeroCircuit, eval_zeroCircuit])
      ℓ' hℓ'_pb (fun _ => []) (by rw [polynomiallyBounded_iff_le]; exact ⟨0, 0, fun _ => by simp⟩)
      Aext
    obtain ⟨Nz, hNz⟩ := Filter.eventually_atTop.mp
      (hneg.eventually_le_inv_polynomial hpoly4 (fun _ => by omega))
    refine ⟨Nz, fun lam hlam => ?_⟩
    have h1 := hNz lam hlam
    rw [Real.coe_toNNReal _ (abs_nonneg _), iid_cast_evalBit] at h1
    simpa only [accQ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h1
  have hVP_close : ∃ Nvp : ℕ, ∀ lam ≥ Nvp, ∀ x ∈ P.yes, x.length = lam →
      ∀ (w v : BitString (m lam)), M (x, List.ofFn w) = true →
      |accQ lam (Vpad lam x v) -
       accQ lam (pointCircuitBit (fun i => xor (w i) (v i)) (s lam))| ≤
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
    by_contra hno
    push Not at hno
    let bad (lam : ℕ) : Prop :=
      ∃ x ∈ P.yes, x.length = lam ∧ ∃ (w v : BitString (m lam)),
        M (x, List.ofFn w) = true ∧
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) <
          |accQ lam (Vpad lam x v) -
           accQ lam (pointCircuitBit (fun i => xor (w i) (v i)) (s lam))|
    let D₀ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      if h : bad lam then
        let x := Classical.choose h
        let h2 := (Classical.choose_spec h).2.2
        let v := Classical.choose (Classical.choose_spec h2)
        Vpad lam x v
      else zeroCircuit (m lam) (s lam)
    let D₁ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      if h : bad lam then
        let h2 := (Classical.choose_spec h).2.2
        let w := Classical.choose h2
        let v := Classical.choose (Classical.choose_spec h2)
        pointCircuitBit (fun i => xor (w i) (v i)) (s lam)
      else zeroCircuit (m lam) (s lam)
    have hD_sz (lam : ℕ) : (D₀ lam).size = s lam ∧ (D₁ lam).size = s lam := by
      dsimp only [D₀, D₁]
      split_ifs with hb
      · exact ⟨hVpad_sz lam _ _, size_pointCircuitBit _ (hs_ge lam)⟩
      · exact ⟨size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam)),
          size_zeroCircuit (le_trans (one_le_sMin (m lam)) (hs_ge lam))⟩
    have hD_eq (lam : ℕ) (z : BitString (m lam)) :
        (D₀ lam).eval Boolean.interpretation z 0 = (D₁ lam).eval Boolean.interpretation z 0 := by
      dsimp only [D₀, D₁]
      split_ifs with hb
      · set x := Classical.choose hb
        have hx_yes : x ∈ P.yes := (Classical.choose_spec hb).1
        have hx_len : x.length = lam := (Classical.choose_spec hb).2.1
        set h2 := (Classical.choose_spec hb).2.2
        set w := Classical.choose h2
        set v := Classical.choose (Classical.choose_spec h2)
        have hw_M : M (x, List.ofFn w) = true :=
          (Classical.choose_spec (Classical.choose_spec h2)).1
        rw [hVpad_ev lam x v z hx_len, eval_pointCircuitBit, Bool.eq_iff_iff, decide_eq_true_eq]
        obtain ⟨wu, -, hwu_uniq⟩ := hP_yes x hx_yes
        have hml : m_poly.eval x.length = m lam := congrArg m_poly.eval hx_len
        have hofFn_cast (f : BitString (m lam)) :
            List.ofFn (f ∘ Fin.cast hml) = List.ofFn f :=
          List.ext_getElem (by simp [hml]) fun j _ _ => by simp
        have hw_eq : w ∘ Fin.cast hml = wu :=
          hwu_uniq (w ∘ Fin.cast hml) (by dsimp only; rw [hofFn_cast]; exact hw_M)
        constructor
        · intro hMz
          have hz_eq : (fun i => xor (v i) (z i)) ∘ Fin.cast hml = wu :=
            hwu_uniq _ (by dsimp only; rw [hofFn_cast]; exact hMz)
          funext i
          have h1 := congrFun (hz_eq.trans hw_eq.symm) (Fin.cast hml.symm i)
          simp only [Function.comp_apply,
            show Fin.cast hml (Fin.cast hml.symm i) = i from Fin.ext rfl] at h1
          change z i = xor (w i) (v i)
          cases hvj : v i <;> cases hzz : z i <;> cases hwj : w i <;> simp [hvj, hzz, hwj] at h1 ⊢
        · intro hzeq
          have hzw : (fun i : Fin (m lam) => xor (v i) (z i)) = w := by
            funext i
            rw [hzeq]
            change xor (v i) (xor (w i) (v i)) = w i
            cases v i <;> cases w i <;> simp
          rw [hzw]; exact hw_M
      · rfl
    have hneg := O.multiCopy_indistinguishable hO.2 D₀ D₁ hm_pb
      (by simpa only [fun lam => (hD_sz lam).1] using hs_pb)
      (fun lam => by rw [(hD_sz lam).1, (hD_sz lam).2]) hD_eq ℓ' hℓ'_pb
      (fun _ => []) (by rw [polynomiallyBounded_iff_le]; exact ⟨0, 0, fun _ => by simp⟩) Aext
    obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp
      (hneg.eventually_le_inv_polynomial hpoly4 (fun _ => by omega))
    obtain ⟨lam, hlam, x, hx_yes, hx_len, w, v, hw_M, hgt⟩ := hno Nb
    have hbad : bad lam := ⟨x, hx_yes, hx_len, w, v, hw_M, hgt⟩
    have h1 := hNb lam hlam
    rw [Real.coe_toNNReal _ (abs_nonneg _), iid_cast_evalBit] at h1
    have hgt' := (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec hbad).2.2)).2
    have hD0_eq : D₀ lam = Vpad lam (Classical.choose hbad)
        (Classical.choose (Classical.choose_spec (Classical.choose_spec hbad).2.2)) :=
      dite_eq_left hbad
    have hD1_eq : D₁ lam = pointCircuitBit (fun i =>
        xor (Classical.choose (Classical.choose_spec hbad).2.2 i)
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hbad).2.2) i))
        (s lam) := dite_eq_left hbad
    have h1' : |accQ lam (D₀ lam) - accQ lam (D₁ lam)| ≤
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
      simpa only [accQ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h1
    rw [hD0_eq, hD1_eq] at h1'
    linarith
  let p4 : Polynomial ℕ := Polynomial.C 4 * (p + 1)
  obtain ⟨Ext, hExt⟩ := O.lem_diO_multiCopy_of_hybrids hO.2 ℓ' hℓ'_pt hℓ'_pos Aext p4
  have hExt_unif : ∃ Next : ℕ, ∀ lam ≥ Next, ∀ x ∈ P.yes, x.length = lam →
      ∀ v : BitString (m lam),
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
          accQ lam (Vpad lam x v) -
          accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) →
        (1 / 2 : ℝ) ≤
          ((Ext.eval (encPair encUnary
            (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
            (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
              (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).toOuterMeasure
            { z | ∃ u : BitString (m lam), z = List.ofFn u ∧
              (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 ≠
              (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 }).toReal := by
    by_contra hno
    push Not at hno
    let badE (lam : ℕ) : Prop :=
      ∃ x ∈ P.yes, x.length = lam ∧ ∃ v : BitString (m lam),
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
          accQ lam (Vpad lam x v) -
          accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) ∧
        ((Ext.eval (encPair encUnary
          (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
          (lam, (⟨m lam, zeroCircuit (m lam) (sMin (m lam))⟩,
            (⟨m lam, Vbase lam x (List.ofFn v)⟩, []))))).toOuterMeasure
          { z | ∃ u : BitString (m lam), z = List.ofFn u ∧
            (zeroCircuit (m lam) (sMin (m lam))).eval Boolean.interpretation u 0 ≠
            (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u 0 }).toReal < 1 / 2
    let B₀ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      zeroCircuit (m lam) (sMin (m lam))
    let B₁ (lam : ℕ) : Circuit Boolean.signature (m lam) 1 :=
      if h : badE lam then
        let x := Classical.choose h
        let v := Classical.choose (Classical.choose_spec h).2.2
        Vbase lam x (List.ofFn v)
      else zeroCircuit (m lam) (sMin (m lam))
    have hB0_sz (lam : ℕ) : (B₀ lam).size = sMin (m lam) :=
      size_zeroCircuit (one_le_sMin (m lam))
    have hB0_pb : PolynomiallyBounded (fun lam => (B₀ lam).size) := by
      have hsmin_pb : PolynomiallyBounded (fun lam => sMin (m lam)) := by
        obtain ⟨c, d, hcd⟩ := exists_poly_bound (computableInPolyTime_sMin.comp hm_pt)
        rw [polynomiallyBounded_iff_le]
        exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
      simpa only [hB0_sz] using hsmin_pb
    have hB1_pb : PolynomiallyBounded (fun lam => (B₁ lam).size) := by
      obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs_pb
      rw [polynomiallyBounded_iff_le]
      refine ⟨cs, ds, fun lam => ?_⟩
      dsimp only [B₁]
      split_ifs
      · have h1 := hVbase_sz lam (Classical.choose ‹badE lam›)
          (List.ofFn (Classical.choose (Classical.choose_spec ‹badE lam›).2.2))
        have h2 := hcs lam; omega
      · have h1 := hs_ge lam; have h2 := hcs lam
        rw [size_zeroCircuit (one_le_sMin (m lam))]; omega
    have huniq : ∀ lam (u₁ u₂ : BitString (m lam)),
        (B₀ lam).eval Boolean.interpretation u₁ 0 ≠ (B₁ lam).eval Boolean.interpretation u₁ 0 →
        (B₀ lam).eval Boolean.interpretation u₂ 0 ≠ (B₁ lam).eval Boolean.interpretation u₂ 0 →
        u₁ = u₂ := by
      intro lam u₁ u₂ hne1 hne2
      dsimp only [B₀, B₁] at hne1 hne2
      split_ifs at hne1 hne2 with hb
      · set x := Classical.choose hb
        have hx_yes : x ∈ P.yes := (Classical.choose_spec hb).1
        have hx_len : x.length = lam := (Classical.choose_spec hb).2.1
        set v := Classical.choose (Classical.choose_spec hb).2.2
        have hv1 : (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u₁ 0 = true := by
          rw [eval_zeroCircuit] at hne1; exact Bool.eq_true_of_not_eq_false (Ne.symm hne1)
        have hv2 : (Vbase lam x (List.ofFn v)).eval Boolean.interpretation u₂ 0 = true := by
          rw [eval_zeroCircuit] at hne2; exact Bool.eq_true_of_not_eq_false (Ne.symm hne2)
        rw [hVbase_ev lam x (List.ofFn v) u₁ hx_len List.length_ofFn] at hv1
        rw [hVbase_ev lam x (List.ofFn v) u₂ hx_len List.length_ofFn] at hv2
        obtain ⟨wu, -, hwu_uniq⟩ := hP_yes x hx_yes
        have hml : m_poly.eval x.length = m lam := congrArg m_poly.eval hx_len
        have harg (u : BitString (m lam)) :
            (List.ofFn fun i : Fin (m lam) => xor ((List.ofFn v).getD i.val false) (u i)) =
            List.ofFn ((fun i : Fin (m lam) => xor (v i) (u i)) ∘ Fin.cast hml) := by
          refine List.ext_getElem (by simp [hml]) fun j hj1 hj2 => ?_
          simp [List.getD_eq_getElem?_getD]
        rw [harg u₁] at hv1; rw [harg u₂] at hv2
        have heq1 := hwu_uniq _ hv1
        have heq2 := hwu_uniq _ hv2
        funext i
        have h1 := congrFun (heq1.trans heq2.symm) (Fin.cast hml.symm i)
        simp only [Function.comp_apply,
          show Fin.cast hml (Fin.cast hml.symm i) = i from Fin.ext rfl] at h1
        cases hvi : v i <;> cases hu1 : u₁ i <;> cases hu2 : u₂ i <;> simp [hvi, hu1, hu2] at h1 ⊢
      · exact absurd rfl hne1
    obtain ⟨Ne, hNe⟩ := hExt m B₀ B₁ hm_pb hB0_pb hB1_pb huniq
      (fun _ => []) (by rw [polynomiallyBounded_iff_le]; exact ⟨0, 0, fun _ => by simp⟩)
    obtain ⟨lam, hlam, x, hx_yes, hx_len, v, hadv, hlt⟩ := hno Ne
    have hb : badE lam := ⟨x, hx_yes, hx_len, v, hadv, hlt⟩
    set xb := Classical.choose hb
    set vb := Classical.choose (Classical.choose_spec hb).2.2
    have hb_spec := Classical.choose_spec (Classical.choose_spec hb).2.2
    have hB1_eq : B₁ lam = Vbase lam xb (List.ofFn vb) := dite_eq_left hb
    have hS_eq : (B₀ lam).size + (B₁ lam).size + 4 * m lam + 8 = s lam := by
      rw [hB0_sz, hB1_eq]
      have := hVbase_sz lam xb (List.ofFn vb); omega
    have hp4_le : 1 / (((p4.eval lam : ℕ) : ℝ) + 1) ≤ 1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
      have hp4_val : ((p4.eval lam : ℕ) : ℝ) + 1 = 4 * (((p.eval lam : ℕ) : ℝ) + 1) + 1 := by
        simp only [p4, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_one]
        push_cast; ring
      rw [hp4_val]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hres := hNe lam hlam (by
      rw [hS_eq, hB1_eq]
      exact le_trans hp4_le hb_spec.1)
    rw [hB1_eq] at hres
    exact not_lt.mpr hres hb_spec.2
  obtain ⟨Nz, hNz⟩ := hZ_pad_close
  obtain ⟨Nvp, hNvp⟩ := hVP_close
  obtain ⟨Next, hNext⟩ := hExt_unif
  apply hP_no_io
  refine mem_ioBQP_of_good_extractor hM_pt hP_no hVbase_ev hVbase_pt Ext p fun N => ?_
  obtain ⟨lam, hlam, hA0_gap⟩ := hA0_io (max N (max Nz (max Nvp Next)))
  have hlamN : N ≤ lam := le_trans (le_max_left _ _) hlam
  have hlamNz : Nz ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
  have hlamNvp : Nvp ≤ lam :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlam
  have hlamNext : Next ≤ lam :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlam
  have hℓ_pos_lam : 0 < ℓ.eval lam := by
    by_contra h0
    have heq0 : ℓ.eval lam = 0 := by omega
    rw [heq0] at hA0_gap
    have h0q (q : ℕ) (μ : PMF (QuantumState q)) :
        (PMF.iid μ 0).bind (fun f => A0.evalBit (encUnary lam) (QuantumState.tensorTuple f)) =
        A0.evalBit (encUnary lam) (QuantumState.zero 0) := by
      have hiid0 : PMF.iid μ 0 = PMF.pure Fin.elim0 := rfl
      rw [hiid0, PMF.pure_bind, QuantumState.tensorTuple_zero]
      have hcast_eval : ∀ {a b : ℕ} (hab : a = b) (σ : QuantumState a),
          A0.evalBit (encUnary lam) (σ.cast hab) = A0.evalBit (encUnary lam) σ := by
        intro a b hab σ; subst hab; rw [QuantumState.cast_rfl]
      exact hcast_eval (Nat.zero_mul q).symm (QuantumState.zero 0)
    simp only [h0q, PMF.bind_const] at hA0_gap
    have hpos : (0 : ℝ) < 1 / (((p.eval lam : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hℓ'_eq : ℓ' lam = ℓ.eval lam := max_eq_right hℓ_pos_lam
  refine ⟨lam, hlamN, fun x hx_yes hx_len => ?_⟩
  obtain ⟨w, hw_M, _⟩ := hP_yes x hx_yes
  let w' : BitString (m lam) := w ∘ Fin.cast (by rw [hx_len])
  have hw'_M : M (x, List.ofFn w') = true := by
    have : List.ofFn w' = List.ofFn w :=
      List.ext_getElem (by simp [hx_len, m]) fun j _ _ => by simp [w']
    rwa [this]
  have havg_V :
      1 / (2 * (((p.eval lam : ℕ) : ℝ) + 1)) ≤
        (1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
          (accQ lam (Vpad lam x v) -
           accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam))) := by
    have hA0_acc :
        1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
          (1 / (2 ^ m lam : ℝ)) * ∑ k : BitString (m lam),
            accQ lam (pointCircuitBit k (s lam)) -
          accQ lam (zeroCircuit (m lam) (s lam)) := by
      rw [uniformBitString_bind_toReal] at hA0_gap
      have hconv (C : Circuit Boolean.signature (m lam) 1) :
          (((PMF.iid (O.obfEval lam ⟨m lam, C⟩) (ℓ.eval lam)).bind fun f =>
            A0.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal =
          accQ lam C := by
        dsimp only [accQ]; rw [hℓ'_eq]
        congr 3; funext f; exact (hAext_eq lam [] (QuantumState.tensorTuple f)).symm
      simpa only [hconv] using hA0_gap
    have hshift := sum_xor_shift w' (fun k => accQ lam (pointCircuitBit k (s lam)))
    have hvp_avg :
        |(1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
            (accQ lam (Vpad lam x v) -
             accQ lam (pointCircuitBit (fun i => xor (w' i) (v i)) (s lam)))| ≤
          1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m lam : ℝ))]
      calc (1 / (2 ^ m lam : ℝ)) * |∑ v : BitString (m lam), _|
          ≤ (1 / (2 ^ m lam : ℝ)) * ∑ v : BitString (m lam),
              |accQ lam (Vpad lam x v) -
               accQ lam (pointCircuitBit (fun i => xor (w' i) (v i)) (s lam))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (2 ^ m lam : ℝ)) * ∑ _v : BitString (m lam),
              (1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
              hNvp lam hlamNvp x hx_yes hx_len w' v hw'_M) (by positivity)
        _ = 1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) := by
            simp [Fintype.card_bool, Fintype.card_fin]
    have hz_c := abs_le.mp (hNz lam hlamNz)
    have hvp_c := abs_le.mp hvp_avg
    have hconst_sum :
        (1 / (2 ^ m lam : ℝ)) * ∑ _v : BitString (m lam),
          accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) =
        accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [Finset.sum_sub_distrib, mul_sub, hconst_sum]
    rw [Finset.sum_sub_distrib, mul_sub] at hvp_c
    rw [hshift] at hvp_c
    have hfrac : 1 / (((p.eval lam : ℕ) : ℝ) + 1) -
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) -
        1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)) =
        1 / (2 * (((p.eval lam : ℕ) : ℝ) + 1)) := by field_simp; ring
    linarith
  have hmarkov := markov_good_density (τ := 1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1)))
    (f := fun v => accQ lam (Vpad lam x v) -
      accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)))
    (fun v => by
      have h1 : accQ lam (Vpad lam x v) ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ true)
      have h2 : 0 ≤ accQ lam (padCircuit (zeroCircuit (m lam) (sMin (m lam))) (s lam)) :=
        ENNReal.toReal_nonneg
      linarith)
    (by positivity)
    (by
      have h2 : 2 * (1 / (4 * (((p.eval lam : ℕ) : ℝ) + 1))) =
          1 / (2 * (((p.eval lam : ℕ) : ℝ) + 1)) := by field_simp; ring
      rw [h2]; exact havg_V)
  refine le_trans hmarkov (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    push_cast at hv
    exact hNext lam hlamNext x hx_yes hx_len v hv

/-! ### Unified Theorem `thm:main` for All `(X, Y, Z)`-iO Schemes -/

/-- Multi-copy point-vs-zero indistinguishability predicate for an `(X, Y, Z)`-obfuscation scheme
with parameters `m, s : ℕ → ℕ` (`main_theorem.tex:27-37`). -/
@[expose] def PointZeroIndistinguishable {X Y Z : Mode} :
    ObfScheme X Y Z → (ℕ → ℕ) → (ℕ → ℕ) → Prop :=
  match Z with
  | .C => fun O m s =>
      ∀ (ℓ : Polynomial ℕ) (A : ClassicalQPT),
        Negligible fun lam =>
          Real.toNNReal
            |(((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
                (PMF.iid (O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
                  (ℓ.eval lam)).bind fun v =>
                  A.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal -
             (((PMF.iid (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
                  (ℓ.eval lam)).bind fun v =>
                  A.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) true).toReal|
  | .Q => fun O m s =>
      ∀ (ℓ : Polynomial ℕ) (A : QuantumInputQPT),
        Negligible fun lam =>
          Real.toNNReal
            |(((PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
                (PMF.iid (O.2.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩)
                  (ℓ.eval lam)).bind fun f =>
                  A.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal -
             (((PMF.iid (O.2.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
                  (ℓ.eval lam)).bind fun f =>
                  A.evalBit (encUnary lam) (QuantumState.tensorTuple f)) true).toReal|

/-- **Theorem `thm:main`** (`main_theorem.tex:23-37`): assuming `NP ⊈ i.o.BQP` and an
`(X, Y, Z)`-iO scheme `O` for classical circuits, there exist classical polynomial-time-computable
functions `m, s : ℕ → ℕ` (with `sMin (m λ) ≤ s λ`) such that for every polynomial `ℓ`, `ℓ(λ)`
independent obfuscations of `P_{k, s(λ)}` (with uniform `k ← {0,1}^{m(λ)}`) are computationally
indistinguishable against uniform QPT adversaries from `ℓ(λ)` independent obfuscations of
`Z_{m(λ), s(λ)}`. -/
theorem thm_main {X Y Z : Mode} {O : ObfScheme X Y Z} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    ∃ (m s : ℕ → ℕ),
      ComputableInPolyTime m encUnary encUnary ∧
      ComputableInPolyTime s encUnary encUnary ∧
      (∀ lam, sMin (m lam) ≤ s lam) ∧
      PointZeroIndistinguishable O m s := by
  cases Z with
  | C => exact thm_main_classical hO hNP
  | Q => exact thm_main_quantum hO hNP

end Papers.arxiv_2506_19542
