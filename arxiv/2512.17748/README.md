# Methods and Tools for Secure Quantum Clouds with a Specific Case Study on Homomorphic Encryption (`arXiv:2512.17748`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical constructions, algebraic identities, homomorphic addition
properties, and carry-assisted arithmetic extensions from Sections 4 and 5 of *Methods and Tools
for Secure Quantum Clouds with a specific Case Study on Homomorphic Encryption*
(`arXiv:2512.17748`). All theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2512_17748`.

## Source & Attribution

- **Title**: *Methods and Tools for Secure Quantum Clouds with a specific Case Study on Homomorphic Encryption*
- **Author(s)**: Aurelia Kusumastuti, Nikolay Tcholtchev, Philipp Lämmel, Sebastian Bock, Manfred Hauswirth
- **Copyright**: Copyright © 2025 Aurelia Kusumastuti, Nikolay Tcholtchev, Philipp Lämmel, Sebastian Bock, Manfred Hauswirth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17748 (`arXiv:2512.17748`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Sections 1–3 and 7–8 of `arXiv:2512.17748` discuss qualitative cloud-security requirements,
system architectures, and cybersecurity recommendations, and Section 6 reports empirical runtime
and memory measurements of Python/Eclipse Qrisp implementations. The mathematical content of the
preprint resides in Section 4 (*Concepts*, `main.tex:323–480`) and the algorithmic realizations in
Section 5 (*Implementation*, `main.tex:526–682`), covering three homomorphic encryption protocols
for integer addition:

1. **Chen (McEliece Variant)** — Hamming code parameters, generator, right-inverse decoding,
   and parity-check matrix construction, Hamming(7,4) unique single-bit syndrome bijection and
   minimum Hamming distance 3 (`TauCeti.InformationTheory.Coding`), multi-summand XOR homomorphism
   (Equation (1), `eq:heChen`), and carry-assisted 4-bit segmented arithmetic addition.
2. **Gentry–Sahai–Waters (GSW)** — Sophie Germain prime moduli, Minelli-style LWE key
   generation and exact key cancellation, powers-of-two gadget matrix (bridged to
   `Cslib.Crypto.Homomorphic.GSW.gadgetMatrix`), decryption phase identity (Equation (3),
   `eq:gsw_dec`), homomorphic ciphertext addition (Equation (4)), and unique minimum-distance
   decryption under explicit centered modular Euclidean noise bounds.
3. **Quantum One-Time Pad (QOTP)** — pure-state and density-matrix QOTP encryption and perfect
   secrecy via `Cslib.Crypto.Protocols.Quantum.OneTimePad`, exact transversal CNOT Clifford–Pauli
   conjugation and key update (Equation (7)), single-qubit and multi-qubit Toffoli carry circuits
   via `Cslib.Quantum.Gate.toffoli` (Equation (8)), and end-to-end QOTP homomorphic arithmetic
   addition.

## Modules

- `Papers/arxiv_2512_17748.lean`: umbrella re-export module for `Papers.arxiv_2512_17748`.
- `Papers/arxiv_2512_17748/CarryAddition.lean`: carry-split addition
  `a + b = (a ^^^ b) + ((a &&& b) <<< 1)` on `ℕ` and `Cslib.BitString`, and fixed-width bit
  chunking over `ZMod 2`.
- `Papers/arxiv_2512_17748/Chen.lean`: Chen's McEliece/Hamming homomorphic encryption scheme,
  Hamming(7,4) syndrome bijection and minimum distance 3, Equation (1), carry-assisted segmented
  integer addition, and non-degenerate Hamming(7,4) witness.
- `Papers/arxiv_2512_17748/GSW.lean`: GSW key generation, gadget matrix, Equations (2)–(4),
  centered modular Euclidean distance, minimum-distance decryption, `Cslib.Crypto.Homomorphic.GSW`
  bridge, and Sophie Germain prime (`q = 11`) witness.
- `Papers/arxiv_2512_17748/QOTP.lean`: QOTP encryption and perfect secrecy, transversal CNOT
  Clifford conjugation, Equation (7) density-matrix and pure-state analysis, Toffoli carry circuit
  (Equation (8)), and end-to-end 4-qubit arithmetic addition witness.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2512_17748.*`) |
| :--- | :--- |
| §4.1 Hamming parameters (`main.tex:332–336`) | `hammingCodewordLen`, `hammingMessageLen`, `hammingMessageLen_eq_sub`, `hammingMessageLen_add_eq`, `hamming74_params` |
| §4.1, §5.2 Chen generator & Hamming(7,4) (`main.tex:338, 340–353, 527, 548`) | `complementId`, `chenParityBlock`, `chenGenerator`, `chenDecoder`, `chenParityCheck`, `chenGenerator_mul_chenDecoder`, `generatedBy_chenGenerator_eq_checkedBy_chenParityCheck`, `chenGenerator_mul_chenParityCheck_transpose`, `chenHamming74_syndrome_bijection`, `chenGenerator_hamming74_minDist_and_finrank` |
| §4.1 Chen encryption, decryption & Eq. (1) (`main.tex:355–369`) | `ChenKey`, `ChenKey.encMatrix`, `ChenKey.encrypt`, `ChenKey.decrypt`, `ChenKey.decrypt_encrypt`, `ChenKey.decrypt_encrypt_add`, `ChenKey.sum_encrypt`, `ChenKey.decrypt_sum_encrypt`, `ChenKey.isPermutationEquivalent_generatedBy_encMatrix` |
| §4.1, §5.2 Chen carry-assisted chunked addition (`main.tex:371, 548–579`) | `nat_add_eq_xor_add_shiftLeft_and`, `reassembleChunks_xor_add_carry`, `ChenKey.homomorphicAddNat`, `ChenKey.homomorphicAddNat_eq`, `chenHamming74_nonvacuity` |
| §4.2 Sophie Germain primes & GSW keys (`main.tex:391–418`) | `IsSophieGermainPrime`, `gswSecretKey`, `gswPublicKey`, `gswSecretKey_vecMul_gswPublicKey`, `gswGadgetMatrix`, `gswGadgetMatrix_transpose_eq_cslib`, `smul_gswSecretKey_vecMul_gswGadgetMatrix_injective` |
| §4.2 Eqs. (2)–(4) GSW encryption, decryption & addition (`main.tex:422–449`) | `GSWKey`, `GSWKey.encrypt`, `GSWKey.secretKey_vecMul_encrypt`, `GSWKey.encrypt_add_encrypt`, `GSWKey.secretKey_vecMul_add`, `GSWKey.secretKey_vecMul_sum` |
| §4.2, §5.3 GSW minimum-distance decoding (`main.tex:441, 616–626`) | `centeredVal`, `gswNorm`, `gswDist`, `GSWKey.decrypt_unique_minimizer`, `GSWKey.minDistDecrypt`, `GSWKey.minDistDecrypt_encrypt`, `GSWKey.minDistDecrypt_add`, `GSWKey.minDistDecrypt_add_noisefree`, `gsw_cslib_encryptWithCoins_correct`, `gsw_sophieGermain11_nonvacuity`, `gsw_noisy_add_nonvacuity` |
| §4.3 Eqs. (5)–(6) QOTP encryption & perfect secrecy (`main.tex:451–466`) | `qotpEncryptState`, `qotpDecryptState`, `qotpEncryptState_ket`, `pureState_qotpEncryptState`, `qotp_decrypt_encrypt`, `qotp_perfect_secrecy`, `qotp_indistinguishable`, `qotp_perfect_secrecy_with_reference` |
| §4.3 Eq. (7) QOTP homomorphic CNOT (`main.tex:467–471`) | `bitwiseCnotMatrix`, `bitwiseCnotMatrix_one_eq_cnotMatrix`, `bitwiseCnotMatrix_mul_pauliString_kronecker`, `qotp_homomorphic_cnot_density`, `qotp_homomorphic_cnot_literal_eq7_density`, `qotp_homomorphic_cnot_ket`, `bitwiseCnotCircuit`, `bitwiseCnotCircuit_eval_ket` |
| §4.3 Eq. (8), §5.4 Toffoli carry & arithmetic addition (`main.tex:473–479, 652–682`) | `toffoli_eval_ket_zero`, `carryCircuit`, `carryCircuit_eval_ket`, `val_equivFin_add_eq_xor_add_shiftLeftOne_and`, `qotp_homomorphic_arithmetic_add`, `qotp_arithmetic_add_nonvacuity` |

## Formalization Notes

1. **Chen right-inverse decoding matrix equation (`main.tex:350`, `arXiv:2512.17748`)**:
   Section 4.1 (item 3, `main.tex:350`) describes $R$ as an $N \times n$ matrix satisfying
   $G R^T = I$. Since $G$ has shape $n \times N$ and $R$ has shape $N \times n$ (matching the
   decryption product $\Phi P^{-1} R S^{-1}$ at `main.tex:357` and the implementation description
   at `main.tex:527`), the dimensionally well-typed right-inverse relation is $G R = I_n$ rather
   than $G R^T = I$. In the formalization, `ChenKey` requires `generator * decoder = 1`, which is
   proved automatically for the paper's construction (`chenGenerator_mul_chenDecoder`), and
   `chen_right_inverse_vs_parity_check_witness` exhibits on Hamming(7,4) both the decoding
   right-inverse identity $G R = I_4$ and the standard parity-check orthogonality $G H^T = 0$
   for the $3 \times 7$ parity-check matrix $H$.

2. **GSW matrix dimensions and Equation (4) notation (`main.tex:428, 441, 446`, `arXiv:2512.17748`)**:
   - Equation (2) (`main.tex:428`) writes $\boldsymbol{C} \in \mathbb{Z}_q^{m \times n}$, whereas
     $pk \in \mathbb{Z}_q^{n \times m}$, $\boldsymbol{R} \in \{0,1\}^{m \times m}$, and
     $\boldsymbol{G} \in \mathbb{Z}_q^{n \times m}$ yield $\boldsymbol{C} \in \mathbb{Z}_q^{n \times m}$
     (as required for $\hat{s}^T \boldsymbol{C}$ in Equation (3), `main.tex:434`).
   - Equation (4) (`main.tex:446`) writes
     $\hat{s}^T (\boldsymbol{C}_1 + \boldsymbol{C}_2) = (\boldsymbol{e}_1^T + \boldsymbol{e}_2^T) + (\mu_1^T + \mu_2^T) \hat{s}^T \boldsymbol{G}$,
     where $\boldsymbol{e}_i^T$ abbreviates the ciphertext noise $\boldsymbol{e}^T \boldsymbol{R}_i$
     and $\mu_i^T$ is a typographical transpose on the scalar plaintext $\mu_i$. The formalized
     theorem `GSWKey.secretKey_vecMul_add` records the exact identity
     `ŝ ᵥ* (C₁ + C₂) = (e ᵥ* R₁ + e ᵥ* R₂) + (μ₁ + μ₂) • (ŝ ᵥ* G)`.
   - The prose at `main.tex:441` writes the decoding distance as $d = \|s^T \boldsymbol{G} - \hat{s}^T \boldsymbol{C}\|$,
     omitting the candidate scalar $\mu'$ and the hat on $\hat{s}$; matching the implementation in
     Section 5.3 (`main.tex:616–626`), `GSWKey.decrypt_unique_minimizer` and
     `GSWKey.minDistDecrypt` minimize the centered modular Euclidean distance
     `gswDist (μ' • (ŝ ᵥ* G)) (ŝ ᵥ* C)` over candidate plaintexts `μ'`.

3. **QOTP Equation (7) Pauli operator ordering (`main.tex:470`, `arXiv:2512.17748`)**:
   Equation (7) (`main.tex:470`) writes decryption of the parity register as
   $\mathbf{X}^{a[i] \oplus c[i]} \mathbf{Z}^{d[i]} \ket{\mathrm{Enc}(m_3[i])}$. Because
   $\mathbf{Z}\mathbf{X} = -\mathbf{X}\mathbf{Z}$, we have
   $(\mathbf{X}^u \mathbf{Z}^v)^2 = (-1)^{u \cdot v} I$ (`pauliString_mul_self`). On density
   matrices $\rho \mapsto P \rho P^\dagger$, this global sign squares to $+1$, so the literal
   Equation (7) operator order decrypts CNOT-transformed states identically
   (`qotp_homomorphic_cnot_literal_eq7_density`). On pure state vectors, however, applying
   $\mathbf{X}^{a \oplus c} \mathbf{Z}^d$ twice introduces a global phase $(-1)^{(a \oplus c) \cdot d}$
   (witnessed at `n = 1` by `qotp_literal_eq7_global_phase_witness`, where
   $\mathbf{X}\mathbf{Z}(\mathbf{X}\mathbf{Z}\ket{0}) = -\ket{0} \neq \ket{0}$). Exact pure-state
   recovery without global phase uses the adjoint $(\mathbf{X}^{a \oplus c} \mathbf{Z}^d)^\dagger = \mathbf{Z}^d \mathbf{X}^{a \oplus c}$
   (`qotp_homomorphic_cnot_ket`), which matches the gate ordering `x(res.reg[i])` followed by
   `z(res.reg[i])` in the Section 5.4 implementation (`main.tex:661–664`).
