# Clock Speeds of Candidate Quantum-Computing Architectures

*A reference note on the logical clock rate of fault-tolerant quantum computers, intended for long-term security arguments. Literature status: November 2026.*

---

## 1. Summary

| Architecture | Operating temperature | QEC cycle today | Plausible long-term QEC cycle |
|---|---|---|---|
| Superconducting (transmon) | 10–20 mK | **1.1 µs** (demonstrated) | 0.3–1 µs |
| Cat / bosonic (superconducting) | ~10 mK | **~2–3 µs** (demonstrated) | ~1 µs |
| Silicon spin qubits | 0.1–1 K | no full QEC loop yet; readout-limited, ~µs | 1–10 µs |
| Majorana / topological | ~10–50 mK | not yet demonstrated | ~µs (100 ns measurements projected) |
| Neutral atoms (Rydberg) | µK atoms in a room-temperature apparatus | **4.45 ms** (demonstrated) | 0.1–1 ms; possibly ~10 µs with fast readout |
| Trapped ions (QCCD) | µK–mK ion motion; room temperature or 4 K cryostat | **≫ 1 ms**; likely ~10–100 ms on *Helios* (transport- and cooling-limited) | ~0.1–1 ms |
| Photonic (fusion-based) | detectors at ~2–4 K | not yet demonstrated | ns–µs per layer; feed-forward-limited |

**Main conclusion.** The architectures fall into two clock regimes separated by about **three orders of magnitude**:

- the **fast-clock** regime (superconducting, cat and spin qubits, and probably Majorana qubits): about **1 µs per QEC cycle**;
- the **slow-clock** regime (neutral atoms, trapped ions): about **1 ms per QEC cycle**.

Neither regime has a credible path to logical clocks much faster than about **1 MHz**. Two things limit them: the energy scales allowed at millikelvin temperatures (§3), and above all the latency of classical decoding and feed-forward (§2, §4.1).

**Recommended defaults** (justified in §5). τ_step is the wall-clock time per logical step on the critical path of a sequential computation:

| Scenario | QEC cycle t_cyc | Reaction time t_react | Time per logical step τ_step |
|---|---|---|---|
| Slow-clock (atoms / ions), current | 1 ms | 1 ms | 1–10 ms |
| Slow-clock, mature | 100 µs | 100 µs | 0.1–1 ms |
| Fast-clock (superconducting), standard | **1 µs** | **10 µs** | **~10 µs** |
| Aggressive long-term floor (any platform) | 100 ns | 1 µs | **~1 µs** |

---

## 2. Which "clock speed" matters

Physical gate times are a poor proxy for computational speed. A fault-tolerant machine has three relevant timescales.

1. **QEC cycle time t_cyc.** One round of syndrome extraction: entangling gates, ancilla measurement and reset, plus transport for atoms and ions. This is the basic "tick" of the logical layer.
   - With lattice surgery on the surface code [G3], a logical operation takes about *d* cycles, where the code distance *d* is typically 15–30.
   - Transversal gates combined with correlated decoding ("algorithmic fault tolerance") reduce this to **O(1) cycles per logical operation** [N6, A9]. That matters most for slow-clock platforms, where transversal gates come naturally because atoms can be moved.

2. **Reaction time t_react.** The time from measuring a qubit to applying a correction that depends on the result, i.e. decoding plus classical control latency.
   - Non-Clifford gates (T or Toffoli) are applied by gate teleportation. Each one requires a measurement-dependent correction before the next non-Clifford gate *on the same data* can be applied.
   - Clifford gates can be tracked in software (the Pauli/Clifford frame), so they do not add to the reaction-limited chain.
   - Hence the wall-clock time of a computation is bounded below by **(non-Clifford depth) × t_react**. This bound is a property of the computation and cannot be removed by adding qubits.

3. **Throughput constraints.** Magic-state production rate, decoder throughput and routing. These can be traded against qubit count (a space-time trade-off), but only down to the reaction-limited floor.

For **inherently sequential** computations, the relevant quantity is the time per logical step on the critical path:

```
τ_step ≈ max( t_react , k · t_cyc ),     1 ≤ k ≲ d
```

Here k = 1 corresponds to algorithmic fault tolerance and teleported or transversal gates; k ≈ d corresponds to plain lattice surgery. The reaction time is the true floor even for lattice surgery: Fowler's time-optimal construction [G4] runs a surface-code computation at one non-Clifford layer per t_react, at the price of more qubits (the measurements of about d cycles each are pipelined across extra logical patches). So for an adversary with unlimited qubits, τ_step ≈ t_react, and k · t_cyc only matters when qubits are scarce. Grover iterations are the standard example, since parallelising them only buys a √(#machines) speedup. Kong, Zhang & Chen [G6] formalise a related throughput metric, QLOPS (logical operations per second), which includes decoder latency and throughput explicitly.

The community baseline **t_cyc = 1 µs, t_react = 10 µs, physical error rate 10⁻³** goes back to Fowler et al. [G3] and Gidney–Ekerå [C1]. It is still used as the default assumption for superconducting machines in essentially all recent resource estimates [C2, C3].

---

## 3. A temperature-based argument for solid-state qubits

A qubit with level splitting ħω in contact with a bath at temperature T has thermal excited-state population about exp(−ħω / k_B T). Requiring this to be ≲ 10⁻⁴ gives ħω ≳ 9 k_B T. With k_B/h ≈ 20.8 GHz/K:

| T | Minimum qubit frequency ω/2π | Comment |
|---|---|---|
| 20 mK | ≈ 4 GHz | why transmons sit at 4–8 GHz |
| 100 mK | ≈ 20 GHz | spin qubits (Zeeman splitting ≈ 10–40 GHz) |
| 1 K | ≈ 190 GHz | "hot" spin qubits rely on active reset and isolation, not thermal purity |
| 4 K | ≈ 750 GHz | out of reach for superconducting circuits; they also need T ≪ T_c (T_c of Al ≈ 1.2 K) |

Practical gate rates are a small fraction (10⁻³–10⁻²) of the qubit frequency. The reasons are spectral crowding, leakage (bounded by transmon anharmonicity) and control bandwidth. At 10–20 mK this gives **physical gates at 10–100 MHz and QEC cycles at about 1 MHz**.

The fundamental quantum speed limit (Margolus–Levitin, τ ≥ πħ / 2E [G1]; see also Lloyd [G2]) gives about 50 ps at 5 GHz, so it is not binding. The practical limits are engineering ones: readout signal-to-noise ratio, decoding and wiring. Running hotter does *not* automatically speed things up. It requires higher-frequency qubits, which are harder to control and couple.

Atoms, ions and photons **escape this argument**. Their qubits are isolated by vacuum, or use optical transitions (≈ 200–500 THz, with negligible thermal occupation at 300 K). Their clocks are instead set by *mechanical* constraints (atom or ion transport, motional modes) and *photon-collection* constraints (readout). See §4.

---

## 4. Architecture-by-architecture

### 4.1 Superconducting qubits (fast-clock reference)

| Operation | Time | Limiting physics |
|---|---|---|
| 1-qubit gate | 10–25 ns | anharmonicity α/2π ≈ 200–300 MHz; need t ≫ 1/α for low leakage |
| 2-qubit gate | 20–60 ns | coupler strength g/2π ≈ 10–50 MHz |
| Readout | 40–500 ns | resonator linewidth κ and signal-to-noise ratio; 98–99 % fidelity in 40–90 ns demonstrated [S2, S3] |
| QEC cycle | **1.1 µs** (Google *Willow*, d = 7, below threshold) [S1] | ≈ 4 CZ + measurement + reset |
| Real-time decoding latency | **63 µs** average at d = 5 [S1] | the demonstrated decoder is still slower than the usual 10 µs assumption |

Decoding hardware is improving quickly:

- Riverlane's Collision Clustering decoder handles a surface code of about 1000 qubits in ≈ 0.8 µs on an FPGA and ≈ 0.24 µs on an ASIC [S4].
- A 2026 open-source RFSoC stack reports 446 ns end-to-end decode-and-feedback at d = 3 [S5].

So a reaction time of **about 1 µs looks like a realistic long-term target**, not just about 10 µs. Simulations suggest that readout of about 5 ns may be possible with a quarton coupler [S6]. If that is realised, QEC cycles of a few hundred ns become conceivable. Together, these motivate the aggressive 100 ns / 1 µs row in §1.

### 4.2 Bosonic / cat qubits

AWS's *Ocelot* chip runs a repetition code of dissipative cat qubits with an **error-correction cycle of about 2–3 µs** [B1]; a follow-up analysis uses 2.8 µs. Noise-biased cat qubits mainly reduce the *qubit count*, not the cycle time. Architecture studies assume sub-µs to µs cycles; for example, Gouzien et al. assume a 500 ns cycle [B2]. Treat this platform as fast-clock.

### 4.3 Silicon spin qubits

- Zeeman splittings of ≈ 10–40 GHz and exchange couplings J ≈ 10–100 MHz give 2-qubit gates of about 50–500 ns.
- Spin-to-charge readout takes about 1–10 µs and dominates the cycle [P4, P5].
- Operation above 1 K has been demonstrated [P1, P2], as have high-fidelity 2-qubit gates [P3].
- Weight-4 parity checks and first error-detection experiments exist. No below-threshold memory had been reported as of 2026.

Expect the QEC cycle to be **~1–10 µs**.

### 4.4 Majorana / topological qubits

Computation proceeds by joint parity measurements. Microsoft's tetron device reports interferometric X and Z loop measurements [T1]:

- X-loop parity lifetime ≈ 14.5 µs, with about 16 % assignment error;
- Z-loop lifetime ≈ 12 ms.

This is far from a qubit ready for error correction. Resource estimators assume **about 100 ns measurements** for this platform [G5]. That is a projection, not a demonstration.

### 4.5 Neutral atoms (slow-clock, near-term front-runner)

| Operation | Time | Limiting physics |
|---|---|---|
| Rydberg CZ gate | ≈ 250–600 ns (99.5 % [A1]); 316 ns at 99.76 % in a cryogenic array [A2] | Rabi frequency Ω; time-optimal bound T ≥ 7.6/Ω [A3] |
| Atom transport | ~100 µs per move | maximum acceleration ≈ U/(m w₀), see below |
| Readout (fluorescence) | 0.1–10 ms standard; fast destructive or ancilla imaging in 2–20 µs [A6, A7] | scattering rate ≤ Γ/2 ≈ 2×10⁷ s⁻¹, collection ≈ a few %, atom heating and loss |
| **QEC cycle** | **4.45 ms** per surface-code round (Harvard/MIT/QuEra, 448 atoms) [A4] | transport (2.57 ms) + time between gates (0.47 ms) + rest |
| Logical operations | 0.655 ms per transversal CNOT (average); 41.9 ms per logical teleportation layer, bottlenecked by desktop-PC processing [A4] | classical processing; ≈ 4 ms considered achievable |

**Transport estimate.** Take Rb in a tweezer of depth U ≈ k_B·1 mK and waist w₀ ≈ 1 µm. Then a_max ≈ U/(m w₀) ≈ 10⁵ m/s². Heating forces operation at a few percent of that, a ≈ 10³–10⁴ m/s². Moving d = 50 µm then takes t ≈ 2√(d/a) ≈ 0.1–0.5 ms.

**Readout estimate.** Detecting about 20 photons at 5 % collection efficiency requires about 400 scattered photons. That takes ≥ 20 µs even at saturation. Keeping the atom trapped and cold stretches this to milliseconds.

Bluvstein et al. [A4] report that re-using qubits mid-circuit raised experimental cycle rates by two orders of magnitude (no absolute baseline given). A repeated calibration loop with non-destructive measurement and re-initialisation, optimised for speed, reached a 4 ms cycle. They expect logical teleportation cycles of comparable duration to be achievable. By the authors' own estimate, their present methods are "slower by a factor of ∼10−20 relative to a conventional planar architecture with 1 μs speed per stabilizer measurement cycle." That comparison is made at the level of logical operations: the slower physical cycle is partly offset by transversal gates. They also demonstrated deep circuits with dozens of logical qubits and continuous reloading of a 3000-atom system [A5]. Decoding fits comfortably within ms-scale cycles [A11], so the reaction time is set by measurement, not by the decoder.

**Routes to a faster clock:**

- *Algorithmic fault tolerance* (transversal gates, one syndrome round per logical gate) [N6]: about d ≈ 10–30× more logical operations per second at fixed t_cyc.
- *Fast readout* (cavity readout, a second atomic species as ancilla, or destructive µs-scale imaging) [A6, A7]: could push the cycle toward 10–100 µs. Cain et al. explicitly outline a route from about 1 ms to about 1 µs measurement times [C4].
- *Shorter or velocity-matched transport* (2026 proposals [A8]).

### 4.6 Trapped ions

| Operation | Time | Limiting physics |
|---|---|---|
| 2-qubit Mølmer–Sørensen gate | 40–250 µs typical [I2] | must resolve or adiabatically follow motional modes (ω_trap/2π ≈ 1–5 MHz) with limited laser power. Sub-µs impulsive gates shown at reduced fidelity (99.8 % at 1.6 µs, ≈ 60 % at 480 ns) [I1] |
| Shuttling (QCCD) | 10–100 µs per move; split/merge ~80 µs; junctions ~100 µs [I2] | adiabaticity relative to trap frequency; heating |
| Recooling | ~50–100 µs (exchange cooling ≈ 107 µs) [I3] | sympathetic cooling rate |
| Readout | 50 µs–1 ms | photon collection, as for neutral atoms |
| **QEC round** | **≫ 1 ms**; *Helios* QEC round time not published, estimated ~10–100 ms (see below) | transport and cooling dominate |

Trapped ions have the best gate fidelities: 99.99 % 2-qubit gates (IonQ, 2025), and a logical error of 5×10⁻⁶ per round for a distance-7 color code on Quantinuum's 98-qubit *Helios* (October 2026) [I4].

**Helios timing.** Neither primary paper states a QEC round duration.

- The QEC paper [I4] says only that its neural decoders, at 0.22–0.52 ms per round, have "a latency that is much lower than the relevant operations timescale." So a round takes well over 0.5 ms.
- It also says ground-state cooling and ion transport are "the two most time-consuming operations on Helios." One leakage-repump cycle takes ≈ 340 µs, and three of them fit inside a cooling period that is "roughly twice as long." Cooling is therefore a few ms per gating batch.
- The hardware paper [I5] gives ≈ 70 µs per 2-qubit gate, ≈ 300 µs of extra cooling after each shift, and **≈ 55 ms per depth-1 layer** of a random 98-qubit circuit.

A syndrome-extraction round consists of several such gate layers. That suggests rounds of order **10–100 ms**; this is my inference, not a published figure. A secondary source's "~0.2 s per round" claim could not be traced to either paper. But they are firmly in the **slow-clock** regime, comparable to or slower than neutral atoms.

### 4.7 Photonics (fusion-based)

Photons see essentially no thermal noise. The native "clock" is set by:

- the repetition rate of the photon sources;
- the reset times of switches and detectors (SNSPDs), from ns to tens of ns;
- **feed-forward latency** through fibre delay lines and fast classical electronics.

PsiQuantum's 2025 *Nature* paper [Ph1] reports component fidelities (99.98 % SPAM, 99.22 % fusion), conditional on photon detection and excluding loss. **It reports no logical clock rate.** Architecture papers [Ph2, Ph3] trade hardware for time by interleaving (using fibre delay lines). In principle, resource-state layers could approach GHz rates.

However, no below-threshold photonic logical qubit has been demonstrated, and GHz claims are speculative. The reaction time is still bounded by classical decoding (≳ 0.3–1 µs; §4.1). For sequential computations, the photonic advantage is therefore at most about the same as the aggressive fast-clock floor.

---

## 5. Recommended parameters and how to use them

For a statement like "a computation of logical depth D on architecture X takes wall-clock time at least T":

```
T  ≳  D_seq · τ_step,      τ_step ≈ max( t_react , k · t_cyc ),  1 ≤ k ≲ d
```

Here D_seq is the number of *sequential* non-Clifford layers. The τ_step column is a **lower bound** in each row: it assumes the adversary has enough qubits to run at the reaction limit (§2). Use these parameters:

| Scenario | t_cyc | t_react | τ_step | Justification |
|---|---|---|---|---|
| **Slow-clock, current** (neutral atoms, ions) | 1 ms | 1 ms | 1–10 ms | 4.45 ms QEC round demonstrated for atoms [A4], ions ≳ 10 ms [I4, I5]; 1 ms is the standard modelling assumption [C3, C4, C5]; reaction time is limited by measurement |
| Slow-clock, mature | 100 µs | 100 µs | 0.1–1 ms | fast readout + algorithmic fault tolerance [A6, A7, N6] |
| **Fast-clock, standard** (superconducting, cat, spin) | **1 µs** | **10 µs** | **~10 µs** | 1.1 µs cycle demonstrated [S1]; community baseline [G3, C1, C2]. The reaction-time floor [G4]: plain lattice surgery at d = 15–30 would take 15–30 µs per step |
| **Aggressive long-term floor** | 100 ns | 1 µs | **~1 µs** | fast readout [S2, S3, S6]; sub-µs FPGA/ASIC decoding [S4, S5]; mK energy scales (§3) and classical latency |

**Conversion to wall-clock time.** For reference, here is the wall-clock time for the NIST PQC MAXDEPTH bounds 2⁴⁰, 2⁶⁴ and 2⁹⁶ at various τ_step:

| τ_step | 2⁴⁰ steps | 2⁶⁴ steps | 2⁹⁶ steps |
|---|---|---|---|
| 100 ns (beyond aggressive) | 1.3 days | 5.8 × 10⁴ years | 2.5 × 10¹⁴ years |
| **1 µs** (aggressive floor) | 13 days | 5.8 × 10⁵ years | 2.5 × 10¹⁵ years |
| **10 µs** (fast-clock standard) | 4.2 months | 5.8 × 10⁶ years | 2.5 × 10¹⁶ years |
| 1 ms (slow-clock) | 35 years | 5.8 × 10⁸ years | 2.5 × 10¹⁸ years |

These are lower bounds on time per sequential *logical* step. Real logical steps such as a reversible circuit layer or an oracle query consist of many such non-Clifford layers.

**Conservative position.** For long-term security, assume a fast-clock adversary with τ_step ≈ 1 µs, i.e. a logical clock of about 1 MHz. That is about 10× faster than the standard baseline. No credible physical argument currently puts this much below 1 µs, because classical decoding plus signal propagation dominate. Even with logical depth of order 10 ns per step (a speculative photonic or THz-scale scenario), the 2⁶⁴ entry would still be thousands of years.

---

## 6. Caveats

- Cycle times for neutral atoms and ions are improving quickly: mid-circuit qubit re-use alone raised experimental cycle rates by two orders of magnitude [A4]. Further 10× gains are plausible.
- Fast-clock numbers depend on cryogenic wiring and on how decoders scale. The demonstrated real-time decoder latency (63 µs) is still **above** the 10 µs assumption.
- Several 2026 figures come from preprints, or from secondary sources where marked. Check the primary papers before relying on a specific number.

---

## References

### General / theory
- **[G1]** N. Margolus, L. B. Levitin, "The maximum speed of dynamical evolution," *Physica D* 120, 188 (1998). [arXiv:quant-ph/9710043](https://arxiv.org/abs/quant-ph/9710043)
- **[G2]** S. Lloyd, "Ultimate physical limits to computation," *Nature* 406, 1047 (2000). [arXiv:quant-ph/9908043](https://arxiv.org/abs/quant-ph/9908043)
- **[G3]** A. G. Fowler, M. Mariantoni, J. M. Martinis, A. N. Cleland, "Surface codes: Towards practical large-scale quantum computation," *PRA* 86, 032324 (2012). [arXiv:1208.0928](https://arxiv.org/abs/1208.0928)
- **[G4]** A. G. Fowler, "Time-optimal quantum computation" (2012). Surface-code computation at one non-Clifford layer per reaction time, given extra qubits. [arXiv:1210.4626](https://arxiv.org/abs/1210.4626)
- **[G5]** M. E. Beverland et al., "Assessing requirements to scale to practical quantum advantage" (2022). Includes ns- and µs-regime qubit parameter sets. [arXiv:2211.07629](https://arxiv.org/abs/2211.07629)
- **[G6]** L. Kong, F. Zhang, J. Chen, "Benchmarking fault-tolerant quantum computing hardware via QLOPS," *ACM TQC* (2026). [arXiv:2507.12024](https://arxiv.org/abs/2507.12024)

### Resource-estimation works (cited only for their clock assumptions)
- **[C1]** C. Gidney, M. Ekerå, "How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits," *Quantum* 5, 433 (2021). [arXiv:1905.09749](https://arxiv.org/abs/1905.09749)
- **[C2]** C. Gidney, "How to factor 2048 bit RSA integers with less than a million noisy qubits" (2025). Uses 1 µs / 10 µs. [arXiv:2505.15917](https://arxiv.org/abs/2505.15917)
- **[C3]** R. Babbush, A. Zalcman, C. Gidney et al., "Securing Elliptic Curve Cryptocurrencies against Quantum Vulnerabilities" (2026). Explicitly distinguishes fast-clock (µs) and slow-clock (≳ 100 µs) architectures. [arXiv:2603.28846](https://arxiv.org/abs/2603.28846)
- **[C4]** M. Cain et al., "Shor's algorithm is possible with as few as 10,000 reconfigurable atomic qubits" (2026). Assumes a 1 ms cycle for neutral atoms and discusses fast-readout routes. [arXiv:2603.28627](https://arxiv.org/abs/2603.28627)
- **[C5]** Quantum resource estimates for binary elliptic curve discrete logarithms (2025). Assumes 1 µs (superconducting) vs. 1 ms (ions/atoms) cycles. [arXiv:2503.02984](https://arxiv.org/abs/2503.02984)

### Superconducting
- **[S1]** Google Quantum AI, "Quantum error correction below the surface code threshold," *Nature* 638, 920 (2025). [arXiv:2408.13687](https://arxiv.org/abs/2408.13687)
- **[S2]** T. Walter et al., "Rapid high-fidelity single-shot dispersive readout of superconducting qubits," *Phys. Rev. Applied* 7, 054020 (2017). Preprint title: "Realizing rapid, high-fidelity, single-shot dispersive readout of superconducting qubits." [arXiv:1701.06933](https://arxiv.org/abs/1701.06933)
- **[S3]** Y. Sunada et al., "Fast readout and reset of a superconducting qubit coupled to a resonator with an intrinsic Purcell filter," *Phys. Rev. Applied* 17, 044016 (2022). [arXiv:2202.06202](https://arxiv.org/abs/2202.06202)
- **[S4]** B. Barber et al. (Riverlane), "A real-time, scalable, fast and highly resource efficient decoder for a quantum computer" (2023). [arXiv:2309.05558](https://arxiv.org/abs/2309.05558)
- **[S5]** "A Scalable Open-Source QEC System with …" (RFSoC real-time decoding and feedback, 2026). [arXiv:2603.16203](https://arxiv.org/abs/2603.16203)
- **[S6]** Y. Ye et al., "Ultrafast superconducting qubit readout with the quarton coupler" (2024, simulation). [arXiv:2402.15664](https://arxiv.org/abs/2402.15664)

### Bosonic / cat qubits
- **[B1]** H. Putterman et al. (AWS), "Hardware-efficient quantum error correction via concatenated bosonic qubits," *Nature* 638, 927–934 (2025). [arXiv:2409.13025](https://arxiv.org/abs/2409.13025)
- **[B2]** É. Gouzien et al., "Performance analysis of a repetition cat code architecture: computing 256-bit elliptic curve logarithm in 9 hours with 126 133 cat qubits," *PRL* 131, 040602 (2023). Assumes a 500 ns cycle. [arXiv:2302.06639](https://arxiv.org/abs/2302.06639)

### Spin qubits
- **[P1]** C. H. Yang et al., "Operation of a silicon quantum processor unit cell above one kelvin," *Nature* 580, 350 (2020).
- **[P2]** L. Petit et al., "Universal quantum logic in hot silicon qubits," *Nature* 580, 355 (2020).
- **[P3]** X. Xue et al., *Nature* 601, 343 (2022); A. Noiri et al., *Nature* 601, 338 (2022). High-fidelity 2-qubit gates in silicon.
- **[P4]** "Comparison of spin-qubit architectures for quantum error-correcting codes" (2025/26). [arXiv:2506.17190](https://arxiv.org/abs/2506.17190)
- **[P5]** "Performance of the spin qubit shuttling architecture for a surface code implementation," *Quantum* 10, 2219 (2026). [link](https://quantum-journal.org/papers/q-2026-09-30-2219/)

### Majorana
- **[T1]** Microsoft Quantum, "Distinct lifetimes for X and Z loop measurements in a Majorana tetron device" (2025). [arXiv:2507.08795](https://arxiv.org/abs/2507.08795)

### Neutral atoms
- **[A1]** S. J. Evered et al., "High-fidelity parallel entangling gates on a neutral-atom quantum computer," *Nature* 622, 268 (2023). [arXiv:2304.05420](https://arxiv.org/abs/2304.05420)
- **[A2]** "High-fidelity universal quantum gates in a cryogenic atom array" (2026). [arXiv:2610.40329](https://arxiv.org/abs/2610.40329)
- **[A3]** S. Jandura, G. Pupillo, "Time-optimal two- and three-qubit gates for Rydberg atoms," *Quantum* 6, 712 (2022). [arXiv:2202.00903](https://arxiv.org/abs/2202.00903)
- **[A4]** D. Bluvstein et al., "A fault-tolerant neutral-atom architecture for universal quantum computation," *Nature* 649 (2026). Preprint title: "Architectural mechanisms of a universal fault-tolerant quantum computer." [arXiv:2506.20661](https://arxiv.org/abs/2506.20661). Timings (4.45 ms QEC round, 4 ms calibration cycle, 0.655 ms per transversal CNOT, 41.9 ms teleportation layer) are from the Methods section "Processor clock speed" of arXiv v1.
- **[A5]** N.-C. Chiu et al., "Continuous operation of a coherent 3,000-qubit system" (2025).
- **[A6]** "Fast single atom imaging for optical lattice arrays" (2.4 µs imaging, 2024). [arXiv:2404.09978](https://arxiv.org/abs/2404.09978)
- **[A7]** "Universal quantum operations and ancilla-based read-out for tweezer clocks," *Nature* (2024), [link](https://www.nature.com/articles/s41586-024-08005-8). Cavity readout: [arXiv:2205.14138](https://arxiv.org/abs/2205.14138)
- **[A8]** "Velocity-enabled quantum computing with neutral atoms" (2026). [arXiv:2603.15561](https://arxiv.org/abs/2603.15561)
- **[A9]** M. Cain et al., "Correlated decoding of logical algorithms with transversal gates," *PRL* 133, 240602 (2024). [arXiv:2403.03272](https://arxiv.org/abs/2403.03272)
- **[A10]** H. J. Manetsch et al., "A tweezer array with 6100 highly coherent atomic qubits" (2024). [arXiv:2403.12021](https://arxiv.org/abs/2403.12021)
- **[A11]** "An architecture for real-time quantum error correction with neutral atoms" (2026). Shows decoding fits within ms-scale cycles. [arXiv:2611.15104](https://arxiv.org/abs/2611.15104)
- **[N6]** H. Zhou, C. Zhao, M. Cain et al., "Low-overhead transversal fault tolerance for universal quantum computation," *Nature* 646, 303 (2025). Preprint title: "Algorithmic fault tolerance for fast quantum computing." [arXiv:2406.17653](https://arxiv.org/abs/2406.17653)

### Trapped ions
- **[I1]** V. M. Schäfer et al., "Fast quantum logic gates with trapped-ion qubits," *Nature* 555, 75 (2018). [arXiv:1709.06952](https://arxiv.org/abs/1709.06952)
- **[I2]** QCCD timing models: "THeatA: Transport- and heating-aware QEC simulation…" (2026), [arXiv:2611.30676](https://arxiv.org/abs/2611.30676); "Architecting scalable trapped ion quantum computers using surface codes" (2025), [arXiv:2510.23519](https://arxiv.org/abs/2510.23519)
- **[I3]** "Rapid exchange cooling with trapped ions," *Nat. Commun.* 15 (2024). [link](https://www.nature.com/articles/s41467-024-45232-z)
- **[I4]** A. Lavasani, A. P. Reed et al. (Quantinuum), "Quantum error correction well below the color code threshold," technical report (October 2026). [PDF](https://www.quantinuum.com/fault-tolerance-by-2029); see also the [Quantinuum blog](https://www.quantinuum.com/blog/quantinuum-closes-in-on-one-million-error-free-operations). States no round duration.
- **[I5]** A. Ransford et al., "Helios: A 98-qubit trapped-ion quantum computer" (2025). [arXiv:2511.05465](https://arxiv.org/abs/2511.05465)

### Photonics
- **[Ph1]** PsiQuantum, "A manufacturable platform for photonic quantum computing," *Nature* 641, 876 (2025). [link](https://www.nature.com/articles/s41586-025-08820-7)
- **[Ph2]** S. Bartolucci et al., "Fusion-based quantum computation," *Nat. Commun.* 14, 912 (2023). [arXiv:2101.09310](https://arxiv.org/abs/2101.09310)
- **[Ph3]** H. Bombín et al., "Interleaving: Modular architectures for fault-tolerant photonic quantum computing" (2021). [arXiv:2103.08612](https://arxiv.org/abs/2103.08612)
