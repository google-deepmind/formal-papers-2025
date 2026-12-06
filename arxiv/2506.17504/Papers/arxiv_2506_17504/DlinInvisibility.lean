module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Nishino, Kazumasa Omote, Keita
   Emura, "A Smart Contract-based Non-Transferable Signature Verification System using
   Nominative Signatures", arXiv:2506.17504, https://arxiv.org/abs/2506.17504. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game.Experiment
public import Papers.arxiv_2506_17504.GroupAssignment
public import Papers.arxiv_2506_17504.HanaokaSchuldt
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring

/-!
# Asymmetric Decision Linear (DLIN) Assumption and Invisibility Reduction

Formalization of the modified Decision Linear (DLIN) problem over asymmetric bilinear groups
and its embedding into the modified asymmetric Hanaoka–Schuldt nominative signature scheme from
Section 5 of Nishino, Omote, and Emura (*"A Smart Contract-based Non-Transferable Signature
Verification System using Nominative Signatures"*, `arXiv:2506.17504`, `main.tex:524-527`).

## Main definitions

* `Papers.arxiv_2506_17504.symDlinRealExperiment`, `symDlinRandomExperiment`,
  `symDlinAdvantage`: original symmetric DLIN experiments `(x₁, x₂, x₁^a, x₂^b, g^c)`
  (`main.tex:525`).
* `Papers.arxiv_2506_17504.AsymDlinTuple`, `mkAsymDlinTuple`, `asymDlinRealExperiment`,
  `asymDlinRandomExperiment`, `asymDlinAdvantage`: modified asymmetric DLIN tuple
  `(x_{1,1}, x_{2,1}, x_{1,1}^a, x_{2,1}^b, x_{1,2}, x_{2,2}, x_{1,2}^a, x_{2,2}^b, g₂^c)
  ∈ G₁⁴ × G₂⁵` and distinguishing experiments (`main.tex:525`).
* `Papers.arxiv_2506_17504.dlinEmbedSignature` and `dlinInvisibilityDistinguisher`: the
  paper's embedding of an asymmetric DLIN challenge into a nominative signature
  (`main.tex:525-526`).
* `Papers.arxiv_2506_17504.asymUniformSig` and `watersHashZeroProb`: uniform random signature
  sampler and probability of the combined Waters hash vanishing.

## Main results

* `Papers.arxiv_2506_17504.dlinEmbed_valid_of_eq`: when `c = a + b`, the embedded signature
  passes `Convert` and `TkVerify` (`main.tex:525-526`).
* `Papers.arxiv_2506_17504.dlinEmbed_invalid_of_ne`: when `c ≠ a + b` and
  `F_S(M_S) + F_N(M_N) ≠ 0`, the embedded signature fails `Convert` and `TkVerify` for all tokens.
* `Papers.arxiv_2506_17504.dlinEmbed_real_eq_invisibilityReal`: under a real asymmetric DLIN
  instance (`c = a + b`), the embedding reproduces the exact distribution of an honest nominative
  signature (`asymHSScheme.invisibilityRealExperiment`).
* `Papers.arxiv_2506_17504.asymHS_invisibility_le_asymDlin`: full invisibility reduction
  bounding any distinguisher's invisibility advantage (even holding `sk_S`) by
  `asymDlinAdvantage + watersHashZeroProb`.
* `Papers.arxiv_2506_17504.watersHashZeroProb_eq_inv_order` and
  `asymHS_invisibility_le_asymDlin_add_inv`: when `H₂` does not depend on `pk_S.u0`,
  `watersHashZeroProb = (P.G₀.order d)⁻¹`.
-/

public section

namespace Papers.arxiv_2506_17504

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Original Symmetric DLIN Problem (`main.tex:525`) -/

section SymmetricDlin

variable {G : Type} [AddCommGroup G] (q : ℕ) [Fact q.Prime] [Module (ZMod q) G] (g : G)

/-- Real-world symmetric DLIN experiment (`main.tex:525`): sample invertible `y₁, y₂ ∈ Z_pˣ`
(`x_i = y_i⁻¹ • g`) and uniform `a, b ∈ Z_p`, and give `(x₁, x₂, a • x₁, b • x₂, (a + b) • g)`
to `D`. -/
@[expose] noncomputable def symDlinRealExperiment
    (D : G → G → G → G → G → Experiment) : Experiment := do
  let y1 ← $ᵗ (ZMod q)ˣ
  let y2 ← $ᵗ (ZMod q)ˣ
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let x1 := (y1⁻¹ : ZMod q) • g
  let x2 := (y2⁻¹ : ZMod q) • g
  D x1 x2 (a • x1) (b • x2) ((a + b) • g)

/-- Random-world symmetric DLIN experiment (`main.tex:525`): as `symDlinRealExperiment`, but
with an independent uniform `c • g` in place of `(a + b) • g`. -/
@[expose] noncomputable def symDlinRandomExperiment
    (D : G → G → G → G → G → Experiment) : Experiment := do
  let y1 ← $ᵗ (ZMod q)ˣ
  let y2 ← $ᵗ (ZMod q)ˣ
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let c ← $ᵗ ZMod q
  let x1 := (y1⁻¹ : ZMod q) • g
  let x2 := (y2⁻¹ : ZMod q) • g
  D x1 x2 (a • x1) (b • x2) (c • g)

/-- Distinguishing advantage for the original symmetric DLIN problem (`main.tex:525`). -/
noncomputable def symDlinAdvantage (D : G → G → G → G → G → Experiment) : ℝ≥0 :=
  Experiment.advantage (symDlinRealExperiment q g D) (symDlinRandomExperiment q g D)

end SymmetricDlin

/-! ### Modified Asymmetric DLIN Problem (`main.tex:525`) -/

/-- Modified asymmetric DLIN challenge tuple
`(x_{1,1}, x_{2,1}, x_{1,1}^a, x_{2,1}^b, x_{1,2}, x_{2,2}, x_{1,2}^a, x_{2,2}^b, g₂^c)
∈ G₁⁴ × G₂⁵` (`main.tex:525`). -/
@[ext] structure AsymDlinTuple (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- `x_{1,1} = y₁⁻¹ • g₁ ∈ G₁`. -/
  x11 : P.G₀.Carrier d
  /-- `x_{2,1} = y₂⁻¹ • g₁ ∈ G₁`. -/
  x21 : P.G₀.Carrier d
  /-- `a • x_{1,1} ∈ G₁`. -/
  x11a : P.G₀.Carrier d
  /-- `b • x_{2,1} ∈ G₁`. -/
  x21b : P.G₀.Carrier d
  /-- `x_{1,2} = y₁⁻¹ • g₂ ∈ G₂`. -/
  x12 : P.G₁.Carrier d
  /-- `x_{2,2} = y₂⁻¹ • g₂ ∈ G₂`. -/
  x22 : P.G₁.Carrier d
  /-- `a • x_{1,2} ∈ G₂`. -/
  x12a : P.G₁.Carrier d
  /-- `b • x_{2,2} ∈ G₂`. -/
  x22b : P.G₁.Carrier d
  /-- Challenge element `c • g₂ ∈ G₂`. -/
  g2c : P.G₁.Carrier d

/-- Construct an asymmetric DLIN tuple from trapdoor exponents `(y₁, y₂) ∈ (Z_pˣ)²` and scalars
`(a, b, c) ∈ Z_p³` (`main.tex:525`). -/
@[expose] def mkAsymDlinTuple (P : PairingGroupFamily) (d : P.G₀.Desc)
    (y1 y2 : (ZMod (P.G₀.order d))ˣ) (a b c : ZMod (P.G₀.order d)) : AsymDlinTuple P d :=
  let x11 := (y1⁻¹ : ZMod (P.G₀.order d)) • P.G₀.generator d
  let x21 := (y2⁻¹ : ZMod (P.G₀.order d)) • P.G₀.generator d
  let x12 := (y1⁻¹ : ZMod (P.G₀.order d)) • P.G₁.generator d
  let x22 := (y2⁻¹ : ZMod (P.G₀.order d)) • P.G₁.generator d
  ⟨x11, x21, a • x11, b • x21, x12, x22, a • x12, b • x22, c • P.G₁.generator d⟩

/-- Real-world modified asymmetric DLIN experiment (`main.tex:525`, `c = a + b`). -/
@[expose] noncomputable def asymDlinRealExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : AsymDlinTuple P d → Experiment) : Experiment := do
  let y1 ← $ᵗ (ZMod (P.G₀.order d))ˣ
  let y2 ← $ᵗ (ZMod (P.G₀.order d))ˣ
  let a ← $ᵗ ZMod (P.G₀.order d)
  let b ← $ᵗ ZMod (P.G₀.order d)
  D (mkAsymDlinTuple P d y1 y2 a b (a + b))

/-- Random-world modified asymmetric DLIN experiment (`main.tex:525`, independent uniform `c`). -/
@[expose] noncomputable def asymDlinRandomExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : AsymDlinTuple P d → Experiment) : Experiment := do
  let y1 ← $ᵗ (ZMod (P.G₀.order d))ˣ
  let y2 ← $ᵗ (ZMod (P.G₀.order d))ˣ
  let a ← $ᵗ ZMod (P.G₀.order d)
  let b ← $ᵗ ZMod (P.G₀.order d)
  let c ← $ᵗ ZMod (P.G₀.order d)
  D (mkAsymDlinTuple P d y1 y2 a b c)

/-- Distinguishing advantage for the modified asymmetric DLIN problem (`main.tex:525`). -/
noncomputable def asymDlinAdvantage (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : AsymDlinTuple P d → Experiment) : ℝ≥0 :=
  Experiment.advantage (asymDlinRealExperiment P d D) (asymDlinRandomExperiment P d D)

/-! ### Asymmetric DLIN Embedding into Nominative Signatures (`main.tex:525-526`) -/

/-- Nominee public key assembled from `(α_N, v'_0, v', h_N, k)` and asymmetric DLIN elements
`x₁ := T.x12`, `x₂ := T.x22` (`main.tex:525`). -/
@[expose] def dlinNomineePK {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (alphaN v0' : ZMod (P.G₀.order d)) (v' : Fin ℓ → ZMod (P.G₀.order d))
    (hN k : P.G₁.Carrier d) (T : AsymDlinTuple P d) : AsymNomineePK P d ℓ where
  gN := alphaN • P.G₀.generator d
  hN := hN
  k := k
  u0' := v0' • P.G₁.generator d
  u' := fun i => v' i • P.G₁.generator d
  x1 := T.x12
  x2 := T.x22

/-- Embedded nominative signature `(σ₁, σ₂, σ₃, s)` constructed from an asymmetric DLIN tuple
`T` (`main.tex:525-526`): `σ₁ := x_{1,1}^a`, `σ₂ := x_{2,1}^b`, and
`σ₃ := α_S • h_S + F_S_exp • g₂^c + α_N • h_N + F_N_exp • g₂^c` (using the sum exponent
`watersExp`; see `## Formalization Notes`). -/
@[expose] def dlinEmbedSignature {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ} {Msg : Type}
    (hp : AsymHashParams P d ℓ Msg)
    (alphaS v0 : ZMod (P.G₀.order d)) (v : Fin ℓ → ZMod (P.G₀.order d)) (hS : P.G₁.Carrier d)
    (alphaN v0' : ZMod (P.G₀.order d)) (v' : Fin ℓ → ZMod (P.G₀.order d))
    (hN k : P.G₁.Carrier d)
    (m : Msg) (s : ZMod (P.G₀.order d)) (T : AsymDlinTuple P d) : AsymSignature P d :=
  let pkS : AsymSignerPK P d ℓ :=
    ⟨alphaS • P.G₀.generator d, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
  let pkN := dlinNomineePK alphaN v0' v' hN k T
  let mS := hp.H1 pkN m
  let σ1 := T.x11a
  let σ2 := T.x21b
  let t := hp.H2 pkS σ1 σ2 m
  let mN := hp.groupBits (t • P.G₁.generator d + s • k)
  let σ3 := alphaS • hS + watersExp v0 v mS • T.g2c +
    alphaN • hN + watersExp v0' v' mN • T.g2c
  ⟨σ1, σ2, σ3, s⟩

/-- **Validity of embedded signature when `c = a + b`** (`main.tex:525-526`): on a real DLIN
tuple `mkAsymDlinTuple P d y1 y2 a b (a + b)`, `dlinEmbedSignature` satisfies `Convert` and
passes `TkVerify` with token `(a • g₁, b • g₁)`. -/
theorem dlinEmbed_valid_of_eq {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ} {Msg : Type}
    (hp : AsymHashParams P d ℓ Msg)
    (alphaS v0 : ZMod (P.G₀.order d)) (v : Fin ℓ → ZMod (P.G₀.order d)) (hS : P.G₁.Carrier d)
    (alphaN v0' : ZMod (P.G₀.order d)) (v' : Fin ℓ → ZMod (P.G₀.order d))
    (hN k : P.G₁.Carrier d)
    (y1 y2 : (ZMod (P.G₀.order d))ˣ) (a b : ZMod (P.G₀.order d))
    (m : Msg) (s : ZMod (P.G₀.order d)) :
    let pkS : AsymSignerPK P d ℓ :=
      ⟨alphaS • P.G₀.generator d, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
    let skN : AsymNomineeSK P d ℓ := ⟨alphaN, v0', v', y1, y2, hN, k⟩
    let σ := dlinEmbedSignature hp alphaS v0 v hS alphaN v0' v' hN k m s
      (mkAsymDlinTuple P d y1 y2 a b (a + b))
    asymHSConvertCheck hp pkS m σ skN ∧
    asymHSTkVerify hp pkS skN.toPK m σ ⟨a • P.G₀.generator d, b • P.G₀.generator d⟩ = true := by
  intro pkS skN σ
  have hpkN : dlinNomineePK alphaN v0' v' hN k (mkAsymDlinTuple P d y1 y2 a b (a + b)) =
      skN.toPK := rfl
  have htk1 : (skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1 = a • P.G₀.generator d := by
    dsimp only [σ, dlinEmbedSignature, mkAsymDlinTuple, skN]
    rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ y1.ne_zero, one_mul]
  have htk2 : (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2 = b • P.G₀.generator d := by
    dsimp only [σ, dlinEmbedSignature, mkAsymDlinTuple, skN]
    rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ y2.ne_zero, one_mul]
  have hconv : asymHSConvertCheck hp pkS m σ skN := by
    rw [asymHSConvertCheck_iff]
    dsimp only
    rw [htk1, htk2, ← add_smul]
    set mS := hp.H1 skN.toPK m
    set mN := hp.groupBits (hp.H2 pkS σ.sigma1 σ.sigma2 m • P.G₁.generator d + σ.s • skN.toPK.k)
    have hFS : watersHash pkS.u0 pkS.u mS = watersExp v0 v mS • P.G₁.generator d :=
      watersHash_of_smul (P.G₁.generator d) v0 v mS
    have hFN : watersHash skN.toPK.u0' skN.toPK.u' mN = watersExp v0' v' mN • P.G₁.generator d :=
      watersHash_of_smul (P.G₁.generator d) v0' v' mN
    rw [hFS, hFN, ← add_smul]
    have hσ3 : σ.sigma3 = alphaS • hS + watersExp v0 v mS • ((a + b) • P.G₁.generator d) +
        alphaN • hN + watersExp v0' v' mN • ((a + b) • P.G₁.generator d) := by
      dsimp only [σ, dlinEmbedSignature]
      rw [hpkN]
      rfl
    rw [hσ3]
    simp only [map_add, map_smul, LinearMap.smul_apply, pkS, skN, AsymNomineeSK.toPK_gN,
      AsymNomineeSK.toPK_hN]
    rw [P.pair_generator, smul_smul, smul_smul, smul_smul]
    have hcomb : (watersExp v0 v mS * (a + b)) • P.GT.generator d +
        (watersExp v0' v' mN * (a + b)) • P.GT.generator d =
        ((watersExp v0 v mS + watersExp v0' v' mN) * (a + b)) • P.GT.generator d := by
      rw [← add_smul, ← add_mul]
    calc alphaS • P.pair d (P.G₀.generator d) hS +
          (watersExp v0 v mS * (a + b)) • P.GT.generator d +
          alphaN • P.pair d (P.G₀.generator d) hN +
          (watersExp v0' v' mN * (a + b)) • P.GT.generator d
        = alphaS • P.pair d (P.G₀.generator d) hS + alphaN • P.pair d (P.G₀.generator d) hN +
          ((watersExp v0 v mS * (a + b)) • P.GT.generator d +
            (watersExp v0' v' mN * (a + b)) • P.GT.generator d) := by abel
      _ = alphaS • P.pair d (P.G₀.generator d) hS + alphaN • P.pair d (P.G₀.generator d) hN +
          ((watersExp v0 v mS + watersExp v0' v' mN) * (a + b)) • P.GT.generator d := by
          rw [hcomb]
  refine ⟨hconv, (asymHS_tkVerify_iff hp pkS skN m σ _).mpr ⟨?_, hconv⟩⟩
  ext
  · exact htk1.symm
  · exact htk2.symm

/-- **Invalidity of embedded signature when `c ≠ a + b`** (`main.tex:525-526`): if `c ≠ a + b`
and the combined Waters hash exponent `watersExp v0 v mS + watersExp v0' v' mN` is nonzero,
then `dlinEmbedSignature` fails `Convert` and is rejected by `TkVerify` for every token. -/
theorem dlinEmbed_invalid_of_ne {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ} {Msg : Type}
    (hp : AsymHashParams P d ℓ Msg)
    (alphaS v0 : ZMod (P.G₀.order d)) (v : Fin ℓ → ZMod (P.G₀.order d)) (hS : P.G₁.Carrier d)
    (alphaN v0' : ZMod (P.G₀.order d)) (v' : Fin ℓ → ZMod (P.G₀.order d))
    (hN k : P.G₁.Carrier d)
    (y1 y2 : (ZMod (P.G₀.order d))ˣ) (a b c : ZMod (P.G₀.order d)) (hne : c ≠ a + b)
    (m : Msg) (s : ZMod (P.G₀.order d))
    (hExpNe :
      let pkS : AsymSignerPK P d ℓ :=
        ⟨alphaS • P.G₀.generator d, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
      let skN : AsymNomineeSK P d ℓ := ⟨alphaN, v0', v', y1, y2, hN, k⟩
      let T := mkAsymDlinTuple P d y1 y2 a b c
      let mS := hp.H1 skN.toPK m
      let mN := hp.groupBits (hp.H2 pkS T.x11a T.x21b m • P.G₁.generator d + s • k)
      watersExp v0 v mS + watersExp v0' v' mN ≠ 0) :
    let pkS : AsymSignerPK P d ℓ :=
      ⟨alphaS • P.G₀.generator d, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
    let skN : AsymNomineeSK P d ℓ := ⟨alphaN, v0', v', y1, y2, hN, k⟩
    let σ := dlinEmbedSignature hp alphaS v0 v hS alphaN v0' v' hN k m s
      (mkAsymDlinTuple P d y1 y2 a b c)
    ¬ asymHSConvertCheck hp pkS m σ skN ∧
    ∀ tk : AsymToken P d, asymHSTkVerify hp pkS skN.toPK m σ tk = false := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pkS skN σ
  have hpkN : dlinNomineePK alphaN v0' v' hN k (mkAsymDlinTuple P d y1 y2 a b c) = skN.toPK := rfl
  have hnotconv : ¬ asymHSConvertCheck hp pkS m σ skN := by
    intro hconv
    have htk1 : (skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1 = a • P.G₀.generator d := by
      dsimp only [σ, dlinEmbedSignature, mkAsymDlinTuple, skN]
      rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ y1.ne_zero, one_mul]
    have htk2 : (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2 = b • P.G₀.generator d := by
      dsimp only [σ, dlinEmbedSignature, mkAsymDlinTuple, skN]
      rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ y2.ne_zero, one_mul]
    rw [asymHSConvertCheck_iff] at hconv
    dsimp only at hconv
    rw [htk1, htk2, ← add_smul] at hconv
    set mS := hp.H1 skN.toPK m
    set mN := hp.groupBits (hp.H2 pkS σ.sigma1 σ.sigma2 m • P.G₁.generator d + σ.s • skN.toPK.k)
    have hFS : watersHash pkS.u0 pkS.u mS = watersExp v0 v mS • P.G₁.generator d :=
      watersHash_of_smul (P.G₁.generator d) v0 v mS
    have hFN : watersHash skN.toPK.u0' skN.toPK.u' mN = watersExp v0' v' mN • P.G₁.generator d :=
      watersHash_of_smul (P.G₁.generator d) v0' v' mN
    rw [hFS, hFN, ← add_smul] at hconv
    have hσ3 : σ.sigma3 = alphaS • hS + watersExp v0 v mS • (c • P.G₁.generator d) +
        alphaN • hN + watersExp v0' v' mN • (c • P.G₁.generator d) := by
      dsimp only [σ, dlinEmbedSignature]
      rw [hpkN]
      rfl
    rw [hσ3] at hconv
    simp only [map_add, map_smul, LinearMap.smul_apply, pkS, skN, AsymNomineeSK.toPK_gN,
      AsymNomineeSK.toPK_hN] at hconv
    rw [P.pair_generator, smul_smul, smul_smul, smul_smul] at hconv
    set E := watersExp v0 v mS + watersExp v0' v' mN
    have hlhs : alphaS • P.pair d (P.G₀.generator d) hS +
        (watersExp v0 v mS * c) • P.GT.generator d +
        alphaN • P.pair d (P.G₀.generator d) hN +
        (watersExp v0' v' mN * c) • P.GT.generator d =
        alphaS • P.pair d (P.G₀.generator d) hS + alphaN • P.pair d (P.G₀.generator d) hN +
          (E * c) • P.GT.generator d := by
      have h1 : (watersExp v0 v mS * c) • P.GT.generator d +
          (watersExp v0' v' mN * c) • P.GT.generator d = (E * c) • P.GT.generator d := by
        rw [← add_smul, ← add_mul]
      calc _ = alphaS • P.pair d (P.G₀.generator d) hS + alphaN • P.pair d (P.G₀.generator d) hN +
              ((watersExp v0 v mS * c) • P.GT.generator d +
                (watersExp v0' v' mN * c) • P.GT.generator d) := by abel
        _ = _ := by rw [h1]
    rw [hlhs] at hconv
    have hgt : (E * c) • P.GT.generator d = (E * (a + b)) • P.GT.generator d :=
      add_left_cancel hconv
    have hscal : E * c = E * (a + b) := P.GT.toFamily.smul_generator_injective d hgt
    have hEne : E ≠ 0 := hExpNe
    exact hne (mul_left_cancel₀ hEne hscal)
  refine ⟨hnotconv, fun tk => Bool.eq_false_iff.mpr fun htrue => ?_⟩
  exact hnotconv ((asymHS_tkVerify_iff hp pkS skN m σ tk).mp htrue).2

/-! ### Invisibility Reduction from Modified Asymmetric DLIN (`main.tex:259, 524-527`) -/

/-- Uniform random element sampler on the modified asymmetric signature space
`G₁ × G₁ × G₂ × Z_p` (`main.tex:259`). -/
@[expose] noncomputable def asymUniformSig (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ProbComp (AsymSignature P d) := do
  let a1 ← $ᵗ ZMod (P.G₀.order d)
  let a2 ← $ᵗ ZMod (P.G₀.order d)
  let a3 ← $ᵗ ZMod (P.G₀.order d)
  let s ← $ᵗ ZMod (P.G₀.order d)
  return ⟨a1 • P.G₀.generator d, a2 • P.G₀.generator d, a3 • P.G₁.generator d, s⟩

/-- Asymmetric DLIN distinguisher built from an invisibility distinguisher `D` (which receives
`((), pk_S, sk_S, pk_N, σ)`, including `sk_S`, `main.tex:259, 525-526`). -/
@[expose] noncomputable def dlinInvisibilityDistinguisher (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ : ℕ) {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg)
    (D : Unit × AsymSignerPK P d ℓ × AsymSignerSK P d ℓ × AsymNomineePK P d ℓ ×
      AsymSignature P d → Experiment)
    (T : AsymDlinTuple P d) : Experiment := do
  let alphaS ← $ᵗ ZMod (P.G₀.order d)
  let hSExp ← $ᵗ ZMod (P.G₀.order d)
  let v0 ← $ᵗ ZMod (P.G₀.order d)
  let v ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
  let alphaN ← $ᵗ ZMod (P.G₀.order d)
  let v0' ← $ᵗ ZMod (P.G₀.order d)
  let v' ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
  let hNExp ← $ᵗ ZMod (P.G₀.order d)
  let kExp ← $ᵗ ZMod (P.G₀.order d)
  let s ← $ᵗ ZMod (P.G₀.order d)
  let hS := hSExp • P.G₁.generator d
  let hN := hNExp • P.G₁.generator d
  let k := kExp • P.G₁.generator d
  let skS : AsymSignerSK P d ℓ :=
    ⟨alphaS, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
  let pkN := dlinNomineePK alphaN v0' v' hN k T
  let σ := dlinEmbedSignature hp alphaS v0 v hS alphaN v0' v' hN k m s T
  D ((), skS.toPK, skS, pkN, σ)

/-- Exact real-world simulation identity (`main.tex:525-526`): running
`dlinInvisibilityDistinguisher` on a real asymmetric DLIN tuple (`c = a + b`) produces the
exact same experiment distribution as `asymHSScheme.invisibilityRealExperiment`. -/
theorem dlinEmbed_real_eq_invisibilityReal (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg)
    (D : Unit × AsymSignerPK P d ℓ × AsymSignerSK P d ℓ × AsymNomineePK P d ℓ ×
      AsymSignature P d → Experiment) :
    ProbComp.eval (asymDlinRealExperiment P d (dlinInvisibilityDistinguisher P d ℓ hp m D)) =
      ProbComp.eval ((asymHSScheme P d ℓ hp).invisibilityRealExperiment
        (fun _ => ⟨0, 0, 0, 0⟩) m D) := by
  set q := P.G₀.order d
  rw [NominativeSignatureScheme.eval_invisibilityRealExperiment, eval_asymHSScheme_setup]
  simp only [asymDlinRealExperiment, dlinInvisibilityDistinguisher, asymHSScheme_keyGenS,
    asymHSScheme_keyGenN, eval_asymHSKeyGenS, eval_asymHSKeyGenN, eval_asymHSScheme_sign,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  -- Pull `alphaS, hSExp, v0, v, alphaN, v0', v'` outside `(y1, y2, a, b)` on LHS.
  have bind_eq : ∀ {α β : Type} (p : PMF α) {f g : α → PMF β},
      (∀ x, f x = g x) → p.bind f = p.bind g := fun p _ _ h => congrArg (PMF.bind p) (funext h)
  -- Reorder LHS outer binds to match RHS order:
  -- alphaS, hSExp, v0, v, alphaN, v0', v', y1, y2, hNExp, kExp, a, b, s.
  trans
    ((PMF.uniformOfFintype (ZMod q)).bind fun alphaS =>
     (PMF.uniformOfFintype (ZMod q)).bind fun hSExp =>
     (PMF.uniformOfFintype (ZMod q)).bind fun v0 =>
     (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun v =>
     (PMF.uniformOfFintype (ZMod q)).bind fun alphaN =>
     (PMF.uniformOfFintype (ZMod q)).bind fun v0' =>
     (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun v' =>
     (PMF.uniformOfFintype (ZMod q)ˣ).bind fun y1 =>
     (PMF.uniformOfFintype (ZMod q)ˣ).bind fun y2 =>
     (PMF.uniformOfFintype (ZMod q)).bind fun hNExp =>
     (PMF.uniformOfFintype (ZMod q)).bind fun kExp =>
     (PMF.uniformOfFintype (ZMod q)).bind fun a =>
     (PMF.uniformOfFintype (ZMod q)).bind fun b =>
     (PMF.uniformOfFintype (ZMod q)).bind fun s =>
       let hS := hSExp • P.G₁.generator d
       let hN := hNExp • P.G₁.generator d
       let k := kExp • P.G₁.generator d
       let skS : AsymSignerSK P d ℓ :=
         ⟨alphaS, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
       let T := mkAsymDlinTuple P d y1 y2 a b (a + b)
       ProbComp.eval (D ((), skS.toPK, skS, dlinNomineePK alphaN v0' v' hN k T,
         dlinEmbedSignature hp alphaS v0 v hS alphaN v0' v' hN k m s T)))
  · -- Commute `(y1, y2, a, b)` rightward to the target positions.
    have comm2 : ∀ {A B C D' : Type} (pA : PMF A) (pB : PMF B) (pC : PMF C)
        (f : A → B → C → PMF D'),
        (pA.bind fun x => pB.bind fun y => pC.bind fun z => f x y z) =
        (pC.bind fun z => pA.bind fun x => pB.bind fun y => f x y z) := by
      intro A B C D' pA pB pC f
      simp_rw [PMF.bind_comm pB pC]
      rw [PMF.bind_comm pA pC]
    have comm4 : ∀ {A B C E F G' : Type} (pA : PMF A) (pB : PMF B) (pC : PMF C) (pE : PMF E)
        (pF : PMF F) (f : A → B → C → E → F → PMF G'),
        (pA.bind fun a => pB.bind fun b => pC.bind fun c => pE.bind fun e => pF.bind fun x =>
          f a b c e x) =
        (pF.bind fun x => pA.bind fun a => pB.bind fun b => pC.bind fun c => pE.bind fun e =>
          f a b c e x) := by
      intro A B C E F G' pA pB pC pE pF f
      simp_rw [PMF.bind_comm pE pF, PMF.bind_comm pC pF, PMF.bind_comm pB pF]
      rw [PMF.bind_comm pA pF]
    rw [comm4]; refine bind_eq _ fun alphaS => ?_
    rw [comm4]; refine bind_eq _ fun hSExp => ?_
    rw [comm4]; refine bind_eq _ fun v0 => ?_
    rw [comm4]; refine bind_eq _ fun v => ?_
    rw [comm4]; refine bind_eq _ fun alphaN => ?_
    rw [comm4]; refine bind_eq _ fun v0' => ?_
    rw [comm4]; refine bind_eq _ fun v' => ?_
    refine bind_eq _ fun y1 => bind_eq _ fun y2 => ?_
    rw [comm2]; refine bind_eq _ fun hNExp => ?_
    rw [comm2]
  · -- Now match inner randomness `(a, b, s)` against `(r0, r, r', s)` on RHS.
    refine bind_eq _ fun alphaS => bind_eq _ fun hSExp => bind_eq _ fun v0 =>
      bind_eq _ fun v => bind_eq _ fun alphaN => bind_eq _ fun v0' => bind_eq _ fun v' =>
      bind_eq _ fun y1 => bind_eq _ fun y2 => bind_eq _ fun hNExp => bind_eq _ fun kExp => ?_
    set hS := hSExp • P.G₁.generator d
    set hN := hNExp • P.G₁.generator d
    set k := kExp • P.G₁.generator d
    set skS : AsymSignerSK P d ℓ :=
      ⟨alphaS, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
    set skN : AsymNomineeSK P d ℓ := ⟨alphaN, v0', v', y1, y2, hN, k⟩
    -- On RHS, `Receive` always accepts honest `Sign` outputs.
    symm
    have hfor_r0 : ∀ r0 : ZMod q,
        ((ProbComp.eval ((asymHSScheme P d ℓ hp).receive () skS.toPK m
            (asymHSSignDet hp skN.toPK m skS r0) skN)).bind fun sigOpt =>
          ProbComp.eval (D ((), skS.toPK, skS, skN.toPK, sigOpt.getD ⟨0, 0, 0, 0⟩))) =
        ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
         (PMF.uniformOfFintype (ZMod q)).bind fun b =>
         (PMF.uniformOfFintype (ZMod q)).bind fun s =>
           let T := mkAsymDlinTuple P d y1 y2 a b (a + b)
           ProbComp.eval (D ((), skS.toPK, skS, dlinNomineePK alphaN v0' v' hN k T,
             dlinEmbedSignature hp alphaS v0 v hS alphaN v0' v' hN k m s T))) := by
      intro r0
      rw [eval_asymHSScheme_receive_of_check P d ℓ hp () skS.toPK m _ skN
        (asymHS_sign_passes_receive hp skS skN.toPK m r0)]
      simp only [PMF.bind_bind, PMF.pure_bind, Option.getD_some]
      symm
      rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
      symm
      refine bind_eq _ fun b => ?_
      refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective
        (f := fun r' : ZMod q => r0 + r' - b)
        ((Equiv.addLeft r0).trans (Equiv.subRight b)).bijective fun r' => ?_
      refine bind_eq _ fun s => ?_
      have hsig_eq :
          asymHSReceiveDet hp skS.toPK m (asymHSSignDet hp skN.toPK m skS r0) skN b r' s =
            dlinEmbedSignature hp alphaS v0 v hS alphaN v0' v' hN k m s
              (mkAsymDlinTuple P d y1 y2 (r0 + r' - b) b ((r0 + r' - b) + b)) := by
        rw [asymHSReceiveDet_of_signDet hp skS skN m r0 b r' s]
        have hab : (r0 + r' - b) + b = r0 + r' := sub_add_cancel _ _
        have hpkEq : dlinNomineePK alphaN v0' v' hN k
            (mkAsymDlinTuple P d y1 y2 (r0 + r' - b) b ((r0 + r' - b) + b)) = skN.toPK := rfl
        ext
        · rfl
        · rfl
        · dsimp only [dlinEmbedSignature]
          rw [hpkEq]
          dsimp only [mkAsymDlinTuple, skS, skN]
          rw [hab]
          have hFS : watersHash (v0 • P.G₁.generator d) (fun i => v i • P.G₁.generator d)
              (hp.H1 skN.toPK m) =
              watersExp v0 v (hp.H1 skN.toPK m) • P.G₁.generator d :=
            watersHash_of_smul (P.G₁.generator d) v0 v (hp.H1 skN.toPK m)
          rw [hFS]
          have h1 : (r0 + r') • (watersExp v0 v (hp.H1 skN.toPK m) • P.G₁.generator d) =
              watersExp v0 v (hp.H1 skN.toPK m) • ((r0 + r') • P.G₁.generator d) := by
            rw [smul_smul, smul_smul, mul_comm]
          rw [h1]
          rfl
        · rfl
      have hpkEq : dlinNomineePK alphaN v0' v' hN k
          (mkAsymDlinTuple P d y1 y2 (r0 + r' - b) b ((r0 + r' - b) + b)) = skN.toPK := rfl
      rw [hsig_eq, hpkEq]
    have hrhs_eq :
        ((PMF.uniformOfFintype (ZMod q)).bind fun r0 =>
          (ProbComp.eval ((asymHSScheme P d ℓ hp).receive () skS.toPK m
              (asymHSSignDet hp skN.toPK m skS r0) skN)).bind fun sigOpt =>
            ProbComp.eval (D ((), skS.toPK, skS, skN.toPK, sigOpt.getD ⟨0, 0, 0, 0⟩))) =
        ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
         (PMF.uniformOfFintype (ZMod q)).bind fun b =>
         (PMF.uniformOfFintype (ZMod q)).bind fun s =>
           let T := mkAsymDlinTuple P d y1 y2 a b (a + b)
           ProbComp.eval (D ((), skS.toPK, skS, dlinNomineePK alphaN v0' v' hN k T,
             dlinEmbedSignature hp alphaS v0 v hS alphaN v0' v' hN k m s T))) := by
      simp_rw [hfor_r0]
      exact PMF.bind_const _ _
    exact hrhs_eq

/-- Probability over honest key generation and uniform `(σ₁, σ₂, s)` that the combined Waters
hash `F_S(M_S) + F_N(M_N)` vanishes (`watersExp v0 v mS + watersExp v0' v' mN = 0`). -/
@[expose] noncomputable def watersHashZeroExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ : ℕ) {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg) : Experiment := do
  let (pkS, _) ← asymHSKeyGenS P d ℓ
  let (pkN, _) ← asymHSKeyGenN P d ℓ
  let a1 ← $ᵗ ZMod (P.G₀.order d)
  let a2 ← $ᵗ ZMod (P.G₀.order d)
  let s ← $ᵗ ZMod (P.G₀.order d)
  let σ1 := a1 • P.G₀.generator d
  let σ2 := a2 • P.G₀.generator d
  let mS := hp.H1 pkN m
  let mN := hp.groupBits (hp.H2 pkS σ1 σ2 m • P.G₁.generator d + s • pkN.k)
  return decide (watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN = 0)

/-- Probability that the combined Waters hash vanishes in the random-world DLIN embedding. -/
noncomputable def watersHashZeroProb (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg) : ℝ≥0 :=
  (watersHashZeroExperiment P d ℓ hp m).succProbability

/-- Random-world DLIN embedding vs. uniform signature space: their distinguishing advantage is
bounded by `watersHashZeroProb`. -/
theorem asymDlinRandom_advantage_le_watersHashZeroProb (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ : ℕ) {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg)
    (D : Unit × AsymSignerPK P d ℓ × AsymSignerSK P d ℓ × AsymNomineePK P d ℓ ×
      AsymSignature P d → Experiment) :
    Experiment.advantage
      (asymDlinRandomExperiment P d (dlinInvisibilityDistinguisher P d ℓ hp m D))
      ((asymHSScheme P d ℓ hp).invisibilityRandomExperiment (fun _ => asymUniformSig P d) D) ≤
    watersHashZeroProb P d ℓ hp m := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  set q := P.G₀.order d
  -- Express both games as binds over the shared tuple
  -- `(alphaS, hSExp, v0, v, alphaN, v0', v', y1, y2, hNExp, kExp, a1, a2, s)`.
  let Shared := ZMod q × ZMod q × ZMod q × (Fin ℓ → ZMod q) ×
    ZMod q × ZMod q × (Fin ℓ → ZMod q) × (ZMod q)ˣ × (ZMod q)ˣ ×
    ZMod q × ZMod q × ZMod q × ZMod q × ZMod q
  let mkState (u : Shared) :
      AsymSignerSK P d ℓ × AsymNomineePK P d ℓ × P.G₀.Carrier d × P.G₀.Carrier d ×
      ZMod q × ZMod q × P.G₁.Carrier d :=
    let (alphaS, hSExp, v0, v, alphaN, v0', v', y1, y2, hNExp, kExp, a1, a2, s) := u
    let hS := hSExp • P.G₁.generator d
    let hN := hNExp • P.G₁.generator d
    let k := kExp • P.G₁.generator d
    let skS : AsymSignerSK P d ℓ :=
      ⟨alphaS, hS, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
    let skN : AsymNomineeSK P d ℓ := ⟨alphaN, v0', v', y1, y2, hN, k⟩
    let σ1 := a1 • P.G₀.generator d
    let σ2 := a2 • P.G₀.generator d
    let mS := hp.H1 skN.toPK m
    let mN := hp.groupBits (hp.H2 skS.toPK σ1 σ2 m • P.G₁.generator d + s • k)
    (skS, skN.toPK, σ1, σ2, s, watersExp v0 v mS + watersExp v0' v' mN, alphaS • hS + alphaN • hN)
  let sharedLaw : PMF Shared := PMF.uniformOfFintype Shared
  let gameRandDlin (u : Shared) : Game :=
    let (skS, pkN, σ1, σ2, s, eSN, base) := mkState u
    (PMF.uniformOfFintype (ZMod q)).bind fun c =>
      ProbComp.eval (D ((), skS.toPK, skS, pkN, ⟨σ1, σ2, base + (eSN * c) • P.G₁.generator d, s⟩))
  let gameUnif (u : Shared) : Game :=
    let (skS, pkN, σ1, σ2, s, _, _) := mkState u
    (PMF.uniformOfFintype (ZMod q)).bind fun a3 =>
      ProbComp.eval (D ((), skS.toPK, skS, pkN, ⟨σ1, σ2, a3 • P.G₁.generator d, s⟩))
  -- Step 1: On any `u` with `eSN ≠ 0`, `gameRandDlin u = gameUnif u`!
  have heq_of_ne : ∀ u : Shared, (mkState u).2.2.2.2.2.1 ≠ 0 → gameRandDlin u = gameUnif u := by
    intro u hne
    dsimp only [gameRandDlin, gameUnif]
    rcases hst : mkState u with ⟨skS, pkN, σ1, σ2, s, eSN, base⟩
    rw [hst] at hne
    dsimp only at hne ⊢
    have hsurj : Function.Surjective (fun α : ZMod q => α • P.G₁.generator d) :=
      P.G₁.toFamily.smul_generator_surjective d
    obtain ⟨b0, hb0⟩ := hsurj base
    dsimp only at hb0
    have hbij : Function.Bijective (fun c : ZMod q => b0 + eSN * c) :=
      ((Equiv.mulLeft₀ eSN hne).trans (Equiv.addLeft b0)).bijective
    refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective hbij fun c => ?_
    rw [← hb0, add_smul]
  -- Step 2: Pointwise advantage bound by indicator of `eSN = 0`.
  have hpoint_adv : ∀ u : Shared,
      Game.advantage (gameRandDlin u) (gameUnif u) ≤
        if (mkState u).2.2.2.2.2.1 = 0 then 1 else 0 := by
    intro u
    split_ifs with h0
    · exact Game.advantage_le_one _ _
    · rw [heq_of_ne u h0, Game.advantage_self]
  -- Step 3: Average the pointwise advantage over `sharedLaw`.
  have hbind_adv : Game.advantage (sharedLaw.bind gameRandDlin) (sharedLaw.bind gameUnif) ≤
      Game.succProbability (sharedLaw.bind fun u =>
        PMF.pure (decide ((mkState u).2.2.2.2.2.1 = 0))) := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage]
    have h1 : ∀ g₁ g₂ : Game, |(g₁ true).toReal - (g₂ true).toReal| = (Game.advantage g₁ g₂ : ℝ) :=
      fun g₁ g₂ => (Game.coe_advantage g₁ g₂).symm
    have hle_sum :
        |((sharedLaw.bind gameRandDlin) true).toReal - ((sharedLaw.bind gameUnif) true).toReal| ≤
        ∑ u : Shared, (sharedLaw u).toReal *
          |((gameRandDlin u) true).toReal - ((gameUnif u) true).toReal| := by
      have hbindR : ((sharedLaw.bind gameRandDlin) true).toReal =
          ∑ u : Shared, (sharedLaw u).toReal * ((gameRandDlin u) true).toReal := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_mul
      have hbindU : ((sharedLaw.bind gameUnif) true).toReal =
          ∑ u : Shared, (sharedLaw u).toReal * ((gameUnif u) true).toReal := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_mul
      rw [hbindR, hbindU, ← Finset.sum_sub_distrib]
      calc |∑ u : Shared, ((sharedLaw u).toReal * ((gameRandDlin u) true).toReal -
              (sharedLaw u).toReal * ((gameUnif u) true).toReal)|
          ≤ ∑ u : Shared, |(sharedLaw u).toReal * ((gameRandDlin u) true).toReal -
              (sharedLaw u).toReal * ((gameUnif u) true).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : Shared, (sharedLaw u).toReal *
              |((gameRandDlin u) true).toReal - ((gameUnif u) true).toReal| := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hrhs_eq :
        ((Game.succProbability (sharedLaw.bind fun u =>
            PMF.pure (decide ((mkState u).2.2.2.2.2.1 = 0))) : ℝ≥0) : ℝ) =
        ∑ u : Shared, (sharedLaw u).toReal *
          (if (mkState u).2.2.2.2.2.1 = 0 then (1 : ℝ) else 0) := by
      simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, PMF.bind_apply, tsum_fintype]
      rw [ENNReal.toReal_sum (fun u _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ENNReal.toReal_mul]
      congr 1
      by_cases h0 : (mkState u).2.2.2.2.2.1 = 0 <;> simp [h0]
    rw [hrhs_eq]
    refine hle_sum.trans (Finset.sum_le_sum fun u _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [h1]
    have hp := NNReal.coe_le_coe.mpr (hpoint_adv u)
    simpa only [apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero] using hp
  -- Step 4: Identify the 3 games with `sharedLaw.bind ...`.
  have bind_eq : ∀ {α β : Type} (p : PMF α) {f g : α → PMF β},
      (∀ x, f x = g x) → p.bind f = p.bind g := fun p _ _ h => congrArg (PMF.bind p) (funext h)
  have hflatten : ∀ {β : Type} (g : Shared → PMF β),
      sharedLaw.bind g =
      ((PMF.uniformOfFintype (ZMod q)).bind fun alphaS =>
       (PMF.uniformOfFintype (ZMod q)).bind fun hSExp =>
       (PMF.uniformOfFintype (ZMod q)).bind fun v0 =>
       (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun v =>
       (PMF.uniformOfFintype (ZMod q)).bind fun alphaN =>
       (PMF.uniformOfFintype (ZMod q)).bind fun v0' =>
       (PMF.uniformOfFintype (Fin ℓ → ZMod q)).bind fun v' =>
       (PMF.uniformOfFintype (ZMod q)ˣ).bind fun y1 =>
       (PMF.uniformOfFintype (ZMod q)ˣ).bind fun y2 =>
       (PMF.uniformOfFintype (ZMod q)).bind fun hNExp =>
       (PMF.uniformOfFintype (ZMod q)).bind fun kExp =>
       (PMF.uniformOfFintype (ZMod q)).bind fun a1 =>
       (PMF.uniformOfFintype (ZMod q)).bind fun a2 =>
       (PMF.uniformOfFintype (ZMod q)).bind fun s =>
         g (alphaS, hSExp, v0, v, alphaN, v0', v', y1, y2, hNExp, kExp, a1, a2, s)) := by
    intro β g
    simp only [sharedLaw, Shared, ← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
  -- Match `asymDlinRandomExperiment` with `sharedLaw.bind gameRandDlin`.
  have hdlin_eq :
      ProbComp.eval (asymDlinRandomExperiment P d (dlinInvisibilityDistinguisher P d ℓ hp m D)) =
        sharedLaw.bind gameRandDlin := by
    rw [hflatten]
    simp only [asymDlinRandomExperiment, dlinInvisibilityDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    have comm5 : ∀ {A B C E F G' H' : Type} (pA : PMF A) (pB : PMF B) (pC : PMF C) (pE : PMF E)
        (pF : PMF F) (pG : PMF G') (f : A → B → C → E → F → G' → PMF H'),
        (pA.bind fun a => pB.bind fun b => pC.bind fun c => pE.bind fun e => pF.bind fun x =>
          pG.bind fun g => f a b c e x g) =
        (pG.bind fun g => pA.bind fun a => pB.bind fun b => pC.bind fun c => pE.bind fun e =>
          pF.bind fun x => f a b c e x g) := by
      intro A B C E F G' H' pA pB pC pE pF pG f
      simp_rw [PMF.bind_comm pF pG, PMF.bind_comm pE pG, PMF.bind_comm pC pG, PMF.bind_comm pB pG]
      rw [PMF.bind_comm pA pG]
    have comm3 : ∀ {A B C E H' : Type} (pA : PMF A) (pB : PMF B) (pC : PMF C) (pE : PMF E)
        (f : A → B → C → E → PMF H'),
        (pA.bind fun a => pB.bind fun b => pC.bind fun c => pE.bind fun e => f a b c e) =
        (pE.bind fun e => pA.bind fun a => pB.bind fun b => pC.bind fun c => f a b c e) := by
      intro A B C E H' pA pB pC pE f
      simp_rw [PMF.bind_comm pC pE, PMF.bind_comm pB pE]
      rw [PMF.bind_comm pA pE]
    rw [comm5]; refine bind_eq _ fun alphaS => ?_
    rw [comm5]; refine bind_eq _ fun hSExp => ?_
    rw [comm5]; refine bind_eq _ fun v0 => ?_
    rw [comm5]; refine bind_eq _ fun v => ?_
    rw [comm5]; refine bind_eq _ fun alphaN => ?_
    rw [comm5]; refine bind_eq _ fun v0' => ?_
    rw [comm5]; refine bind_eq _ fun v' => ?_
    refine bind_eq _ fun y1 => bind_eq _ fun y2 => ?_
    rw [comm3]; refine bind_eq _ fun hNExp => ?_
    rw [comm3]; refine bind_eq _ fun kExp => ?_
    -- Reparametrize `a ↦ a1 = a * y1⁻¹`, `b ↦ a2 = b * y2⁻¹`, and swap `s` before `c`.
    refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective
      (f := fun a : ZMod q => a * (y1⁻¹ : ZMod q))
      (Equiv.mulRight₀ _ (inv_ne_zero y1.ne_zero)).bijective fun a => ?_
    refine Cslib.Probability.PMF.uniformOfFintype_bind_bijective
      (f := fun b : ZMod q => b * (y2⁻¹ : ZMod q))
      (Equiv.mulRight₀ _ (inv_ne_zero y2.ne_zero)).bijective fun b => ?_
    rw [PMF.bind_comm]
    refine bind_eq _ fun s => bind_eq _ fun c => ?_
    dsimp only [gameRandDlin, mkState, dlinEmbedSignature, dlinNomineePK, mkAsymDlinTuple]
    have hσ1 : a • ((y1⁻¹ : ZMod q) • P.G₀.generator d) =
        (a * (y1⁻¹ : ZMod q)) • P.G₀.generator d := smul_smul _ _ _
    have hσ2 : b • ((y2⁻¹ : ZMod q) • P.G₀.generator d) =
        (b * (y2⁻¹ : ZMod q)) • P.G₀.generator d := smul_smul _ _ _
    rw [hσ1, hσ2]
    congr 2
    ext <;> try rfl
    dsimp only
    have hrearr : ∀ (A B g : P.G₁.Carrier d) (e1 e2 c' : ZMod (P.G₀.order d)),
        A + e1 • (c' • g) + B + e2 • (c' • g) = (A + B) + ((e1 + e2) * c') • g := by
      intro A B g e1 e2 c'
      rw [add_mul, add_smul, mul_smul, mul_smul]
      abel
    exact hrearr _ _ _ _ _ _
  -- Match `invisibilityRandomExperiment` with `sharedLaw.bind gameUnif`.
  have hunif_eq :
      ProbComp.eval ((asymHSScheme P d ℓ hp).invisibilityRandomExperiment
        (fun _ => asymUniformSig P d) D) = sharedLaw.bind gameUnif := by
    rw [hflatten, NominativeSignatureScheme.eval_invisibilityRandomExperiment,
      eval_asymHSScheme_setup]
    simp only [asymHSScheme_keyGenS, asymHSScheme_keyGenN, eval_asymHSKeyGenS, eval_asymHSKeyGenN,
      asymUniformSig, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine bind_eq _ fun alphaS => bind_eq _ fun hSExp => bind_eq _ fun v0 =>
      bind_eq _ fun v => bind_eq _ fun alphaN => bind_eq _ fun v0' => bind_eq _ fun v' =>
      bind_eq _ fun y1 => bind_eq _ fun y2 => bind_eq _ fun hNExp => bind_eq _ fun kExp =>
      bind_eq _ fun a1 => bind_eq _ fun a2 => ?_
    rw [PMF.bind_comm]
  -- Match `watersHashZeroExperiment` with `sharedLaw.bind fun u => PMF.pure (decide (eSN = 0))`.
  have hzero_eq :
      ProbComp.eval (watersHashZeroExperiment P d ℓ hp m) =
        sharedLaw.bind fun u => PMF.pure (decide ((mkState u).2.2.2.2.2.1 = 0)) := by
    rw [hflatten]
    simp only [watersHashZeroExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, eval_asymHSKeyGenS, eval_asymHSKeyGenN, PMF.bind_bind, PMF.pure_bind]
    refine bind_eq _ fun alphaS => bind_eq _ fun hSExp => bind_eq _ fun v0 =>
      bind_eq _ fun v => bind_eq _ fun alphaN => bind_eq _ fun v0' => bind_eq _ fun v' =>
      bind_eq _ fun y1 => bind_eq _ fun y2 => bind_eq _ fun hNExp => bind_eq _ fun kExp =>
      bind_eq _ fun a1 => bind_eq _ fun a2 => bind_eq _ fun s => ?_
    dsimp only [mkState]
    congr 1
    simp only [decide_eq_decide]
    set skS : AsymSignerSK P d ℓ :=
      ⟨alphaS, hSExp • P.G₁.generator d, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
    set skN : AsymNomineeSK P d ℓ :=
      ⟨alphaN, v0', v', y1, y2, hNExp • P.G₁.generator d, kExp • P.G₁.generator d⟩
    set mS := hp.H1 skN.toPK m
    set mN := hp.groupBits (hp.H2 skS.toPK (a1 • P.G₀.generator d) (a2 • P.G₀.generator d) m •
      P.G₁.generator d + s • (kExp • P.G₁.generator d))
    have hFS : watersHash skS.toPK.u0 skS.toPK.u mS = watersExp v0 v mS • P.G₁.generator d :=
      watersHash_of_smul (P.G₁.generator d) v0 v mS
    have hFN : watersHash skN.toPK.u0' skN.toPK.u' mN = watersExp v0' v' mN • P.G₁.generator d :=
      watersHash_of_smul (P.G₁.generator d) v0' v' mN
    have hsum : watersHash skS.toPK.u0 skS.toPK.u mS + watersHash skN.toPK.u0' skN.toPK.u' mN =
        (watersExp v0 v mS + watersExp v0' v' mN) • P.G₁.generator d := by
      rw [hFS, hFN, add_smul]
    change watersHash skS.toPK.u0 skS.toPK.u mS + watersHash skN.toPK.u0' skN.toPK.u' mN = 0 ↔ _
    rw [hsum]
    constructor
    · intro h0
      exact P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0)
    · intro h0
      rw [h0, zero_smul]
  dsimp only [Experiment.advantage, watersHashZeroProb, Experiment.succProbability]
  rw [hdlin_eq, hunif_eq, hzero_eq]
  exact hbind_adv

/-- **Invisibility of the modified asymmetric Hanaoka–Schuldt scheme under modified asymmetric
DLIN** (`main.tex:259, 524-527`): for any distinguisher `D` (even holding `sk_S`), its
invisibility advantage is bounded by the asymmetric DLIN advantage of
`dlinInvisibilityDistinguisher` plus `watersHashZeroProb`. -/
theorem asymHS_invisibility_le_asymDlin (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg)
    (D : Unit × AsymSignerPK P d ℓ × AsymSignerSK P d ℓ × AsymNomineePK P d ℓ ×
      AsymSignature P d → Experiment) :
    (asymHSScheme P d ℓ hp).invisibilityAdvantage (fun _ => ⟨0, 0, 0, 0⟩)
        (fun _ => asymUniformSig P d) m D ≤
      asymDlinAdvantage P d (dlinInvisibilityDistinguisher P d ℓ hp m D) +
        watersHashZeroProb P d ℓ hp m := by
  rw [NominativeSignatureScheme.invisibilityAdvantage_eq]
  dsimp only [asymDlinAdvantage, Experiment.advantage]
  have hreal := dlinEmbed_real_eq_invisibilityReal P d ℓ hp m D
  rw [← hreal]
  have htri := Game.advantage_triangle
    (ProbComp.eval (asymDlinRealExperiment P d (dlinInvisibilityDistinguisher P d ℓ hp m D)))
    (ProbComp.eval (asymDlinRandomExperiment P d (dlinInvisibilityDistinguisher P d ℓ hp m D)))
    (ProbComp.eval ((asymHSScheme P d ℓ hp).invisibilityRandomExperiment
      (fun _ => asymUniformSig P d) D))
  exact htri.trans (add_le_add le_rfl (asymDlinRandom_advantage_le_watersHashZeroProb P d ℓ hp m D))

/-- When `H₂` does not depend on `pk_S.u0`, the probability `watersHashZeroProb` that
`F_S(M_S) + F_N(M_N) = 0` is identically `(P.G₀.order d)⁻¹`. -/
theorem watersHashZeroProb_eq_inv_order (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg)
    (hIndep : ∀ (pk₁ pk₂ : AsymSignerPK P d ℓ) (σ₁ σ₂ : P.G₀.Carrier d),
      pk₁.gS = pk₂.gS → pk₁.hS = pk₂.hS → pk₁.u = pk₂.u →
        hp.H2 pk₁ σ₁ σ₂ m = hp.H2 pk₂ σ₁ σ₂ m) :
    watersHashZeroProb P d ℓ hp m = (P.G₀.order d : ℝ≥0)⁻¹ := by
  set q := P.G₀.order d
  have hmass : ProbComp.eval (watersHashZeroExperiment P d ℓ hp m) true = (q : ℝ≥0∞)⁻¹ := by
    simp only [watersHashZeroExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, eval_asymHSKeyGenS, eval_asymHSKeyGenN, PMF.bind_bind, PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_apply_of_forall _ fun alphaS =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun hSExp => ?_
    -- Commute `v0` all the way inside so it masks the fixed remainder.
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun v => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun alphaN => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun v0' => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun v' => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun y1 => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun y2 => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun hNExp => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun kExp => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun a1 => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun a2 => ?_
    rw [PMF.bind_comm]; refine Cslib.Probability.PMF.bind_apply_of_forall _ fun s => ?_
    set pk0 : AsymSignerPK P d ℓ :=
      ⟨alphaS • P.G₀.generator d, hSExp • P.G₁.generator d, 0, fun i => v i • P.G₁.generator d⟩
    set skN : AsymNomineeSK P d ℓ :=
      ⟨alphaN, v0', v', y1, y2, hNExp • P.G₁.generator d, kExp • P.G₁.generator d⟩
    set mS := hp.H1 skN.toPK m
    set mN := hp.groupBits (hp.H2 pk0 (a1 • P.G₀.generator d) (a2 • P.G₀.generator d) m •
      P.G₁.generator d + s • (kExp • P.G₁.generator d))
    set rem : ZMod q :=
      (∑ i : Fin ℓ, if mS i then v i else 0) + watersExp v0' v' mN
    have hpred : ∀ v0 : ZMod (P.G₀.order d),
        decide (watersHash (v0 • P.G₁.generator d) (fun i => v i • P.G₁.generator d) mS +
          watersHash skN.toPK.u0' skN.toPK.u'
            (hp.groupBits (hp.H2 ⟨alphaS • P.G₀.generator d, hSExp • P.G₁.generator d,
              v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
              (a1 • P.G₀.generator d) (a2 • P.G₀.generator d) m • P.G₁.generator d +
              s • (kExp • P.G₁.generator d))) = 0) = decide (v0 = -rem) := by
      intro v0
      have hh2 := hIndep ⟨alphaS • P.G₀.generator d, hSExp • P.G₁.generator d,
        v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩ pk0
        (a1 • P.G₀.generator d) (a2 • P.G₀.generator d) rfl rfl rfl
      rw [hh2]
      have hFS : watersHash (v0 • P.G₁.generator d) (fun i => v i • P.G₁.generator d) mS =
          watersExp v0 v mS • P.G₁.generator d :=
        watersHash_of_smul (P.G₁.generator d) v0 v mS
      have hFN : watersHash skN.toPK.u0' skN.toPK.u' mN =
          watersExp v0' v' mN • P.G₁.generator d :=
        watersHash_of_smul (P.G₁.generator d) v0' v' mN
      change decide (watersHash (v0 • P.G₁.generator d) (fun i => v i • P.G₁.generator d) mS +
          watersHash skN.toPK.u0' skN.toPK.u' mN = 0) = decide (v0 = -rem)
      rw [hFS, hFN, ← add_smul, decide_eq_decide]
      constructor
      · intro h0
        have hsc : watersExp v0 v mS + watersExp v0' v' mN = 0 :=
          P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0)
        have hsc' : v0 + rem = 0 := by
          dsimp only [rem]
          rw [← add_assoc]
          exact hsc
        exact eq_neg_of_add_eq_zero_left hsc'
      · intro hv0
        have hsc : watersExp v0 v mS + watersExp v0' v' mN = 0 := by
          change v0 + (∑ i : Fin ℓ, if mS i then v i else 0) + watersExp v0' v' mN = 0
          rw [add_assoc]
          change v0 + rem = 0
          rw [hv0, neg_add_cancel]
        rw [hsc, zero_smul]
    have hbind_eq :
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v0 =>
          PMF.pure (decide (watersHash (v0 • P.G₁.generator d) (fun i => v i • P.G₁.generator d)
            mS + watersHash skN.toPK.u0' skN.toPK.u'
              (hp.groupBits (hp.H2 ⟨alphaS • P.G₀.generator d, hSExp • P.G₁.generator d,
                v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
                (a1 • P.G₀.generator d) (a2 • P.G₀.generator d) m • P.G₁.generator d +
                s • (kExp • P.G₁.generator d))) = 0))) =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v0 =>
          PMF.pure (decide (v0 = -rem))) :=
      congrArg (PMF.bind _) (funext fun v0 => congrArg PMF.pure (hpred v0))
    change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v0 =>
          PMF.pure (decide (watersHash (v0 • P.G₁.generator d) (fun i => v i • P.G₁.generator d)
            mS + watersHash skN.toPK.u0' skN.toPK.u'
              (hp.groupBits (hp.H2 ⟨alphaS • P.G₀.generator d, hSExp • P.G₁.generator d,
                v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
                (a1 • P.G₀.generator d) (a2 • P.G₀.generator d) m • P.G₁.generator d +
                s • (kExp • P.G₁.generator d))) = 0))) true = _
    rw [hbind_eq, PMF.bind_apply, tsum_fintype]
    have hcard : (Fintype.card (ZMod (P.G₀.order d)) : ℝ≥0∞) = (q : ℝ≥0∞) := by
      rw [ZMod.card]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, hcard]
    trans (∑ x : ZMod (P.G₀.order d), if x = -rem then (q : ℝ≥0∞)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = -rem <;> simp [hx]
    · simp
  dsimp only [watersHashZeroProb, Experiment.succProbability, Game.succProbability]
  rw [hmass, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Corollary: when `H₂` does not depend on `pk_S.u0`, invisibility of the modified asymmetric
Hanaoka–Schuldt scheme holds up to `asymDlinAdvantage + (P.G₀.order d)⁻¹`. -/
theorem asymHS_invisibility_le_asymDlin_add_inv (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (m : Msg)
    (hIndep : ∀ (pk₁ pk₂ : AsymSignerPK P d ℓ) (σ₁ σ₂ : P.G₀.Carrier d),
      pk₁.gS = pk₂.gS → pk₁.hS = pk₂.hS → pk₁.u = pk₂.u →
        hp.H2 pk₁ σ₁ σ₂ m = hp.H2 pk₂ σ₁ σ₂ m)
    (D : Unit × AsymSignerPK P d ℓ × AsymSignerSK P d ℓ × AsymNomineePK P d ℓ ×
      AsymSignature P d → Experiment) :
    (asymHSScheme P d ℓ hp).invisibilityAdvantage (fun _ => ⟨0, 0, 0, 0⟩)
        (fun _ => asymUniformSig P d) m D ≤
      asymDlinAdvantage P d (dlinInvisibilityDistinguisher P d ℓ hp m D) +
        (P.G₀.order d : ℝ≥0)⁻¹ := by
  rw [← watersHashZeroProb_eq_inv_order P d ℓ hp m hIndep]
  exact asymHS_invisibility_le_asymDlin P d ℓ hp m D

end Papers.arxiv_2506_17504
