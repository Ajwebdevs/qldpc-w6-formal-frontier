# Dual-Certified Weight-6 Zero-4-Cycle CSS qLDPC Codes up to [[512, 64, 16]], Universal Abelian-Lift Distance Ceilings, Pure-Kernel Lean 4 Certification at d = 12, and Circuit-Level Evaluation

**Author:** Arjun S. Nair (`@Ajwebdevs`)  
**Date:** December 2026  
**Code & Verification Artifacts:** `qldpc-w6-formal-frontier` (`campaigns/qldpc-w6`, Lean `v4.36.0`, C++23/ARM64 NEON, Stim + BP+LSD/OSD)

---

## Abstract

We construct, independently certify, and physically benchmark 33 non-dominated weight-6, zero-4-cycle CSS quantum low-density parity-check (qLDPC) codes spanning block lengths $n \in [90, 512]$ and distances $d \in [8, 16]$ (with one additional dominated intermediate code `252-36-11` retained only in raw `n <= 252` solver receipts), building on pair-partition cyclic permutation matrix (CPM) lifts (Okada–Kasai, T. Keller, M. de Messieres) and two-block group-algebra coset lifted products (Rajpurohit–Lalitha–Garani). Every code in the 33-code non-dominated suite reaches evidence tier **T2** (two independent exact distance implementations: upstream `dist-m4ri method=2` with zero random-window steps and an independent zero-symmetry C++23/ARM64 NEON branch-and-bound solver). At $w \le 6, n \le 512$, our `t7x16_b` cyclic lift `[[512, 64, 16]]` achieves exact $kd^2/n = 32.00$ (`T2`) with zero 4-cycles and `448` six-cycles, ranking `#1` at $w \le 6, n \le 512$ and exceeding the highest exact weight-6 efficiency at $n \le 512$ (`28.00`, `@omar7550`'s `448-64-14` and `462-66-14`, and `24.14`, Keller's `434-62-13`) on the `unitaryfoundation/qldpc-challenge` board by `+14.3%` (for context, the live board's unbounded $w \le 6$ leaders at larger blocklengths are `768-98-18` at `41.34`, `784-112-17` at `41.29`, and `944-120-18` at `41.19`). Meanwhile `f8x18_a` reaches exact `[[450, 50, 16]]` (`28.44`, `T2`) and a new `keller_518` lift `[[294, 42, 12]]` (`T2`) improves upon Keller's exact `[[294, 42, 11]]` by $+1$ in distance.

Beyond finite parameter search, we establish four structural, formal, and physical results: (1) **Algebraic Rate and Universal Distance Ceilings**, proving the exact Smith-normal-form rate formula over $\mathbb{F}_2[x]/(x^\ell - 1)$ (verified across 116/116 lifts, including an unconditional power-of-2 rate law $k(2^a) = (L - 2J)2^a$), universal $\mathbb{Z}^{b_1}$-cover constant distance ceilings over *all* finite abelian lifts $|G| \to \infty$ showing that `[[512, 64, 16]]` and `[[450, 50, 16]]` saturate the $d \le 16$ algebraic ceilings of `t7x16_b` and `f8x18_a`, and an even-distance parity law forbidding odd distances on every abelian lift of `keller_518`; (2) **Pure-Kernel Lean 4 Formal Certification (`T4`)**, introducing GMP-bitmask bytecode proof-tree replay (`RefuteTree*`) with Lean-proven cyclic-shift orbit reduction to produce the highest board-bound pure-kernel Lean 4 formal certificate (`d = 12` on `[[252, 36, 12]]`, above the committed `d = 10` `native_decide` cert `663-351-10` and matching `QECLean/bb-distance-lean`'s unbound `d = 12` Gross proof), alongside `[[90, 10, 8]]` and `[[154, 22, 9]]` (`template6x14` / `keller_294` base), using strictly `[propext, Classical.choice, Quot.sound]` with `scripts/check_binding.py` bit-for-bit matrix binding and independent `leanchecker -v` replay; (3) **Fault-Tolerant Logical Gates**, verifying fixed-point-free involutory ZX-dualities yielding fold-transversal Hadamard ($10/10$ pass `verify/transversal_gates.py`), canonical 2-cycle symplectic cyclic automorphisms, and depth-1 Pauli-framed fold-CZ across all flagship codes; and (4) **Circuit-Level Noise & Hardware Layout Trade-Offs**, reproducing IBM Gross `[[144, 12, 12]]` (Bravyi et al., *Nature* 2024) as a mandatory control, measuring pre-registered per-round per-logical-qubit LER at $p = 0.001$ under identical schedules (where `448-56-15`, `160-8-14`, `252-28-13`, and `294-42-12` all exhibit 95% Wilson confidence intervals overlapping IBM Gross's `[1.08e-6, 7.14e-6]`, with point estimates ranging from `9.3x` lower on `448-56-15` at `4.67x` logicals to `1.57x` higher on `294-42-12` at `3.5x` logicals), certifying exact `C1` $d_{\mathrm{circ}} = 8 = d$ on flagged `90-10-8` at full $r = 8$, and quantifying exact thickness-2 biplanarity (`124-10-12`, `160-8-14`), `local-2d-bilayer` embeddings (`252-36-12`, `294-42-12`, `252-28-13`), and constant-depth 7–8 neutral-atom AOD shift layers up to `512-64-16`.

---

## 1. Evidence Tiers & Constructions with Prior-Art Attribution

Every quantitative claim in this paper is tagged by the weakest verified evidence tier among the objects compared:

- **T0 / `T0_interval`:** Heuristic/RIS upper bound (`d <= x`), or verified lower bound + RW upper bound (`[dmin, dmax]`).
- **T2 (Dual-Solver Exact):** Two independent exact implementations agree on both $d_X$ and $d_Z$ (`dist-m4ri method=2` with `rw_steps = 0` and our zero-symmetry C++512 B&B).
- **T4 (Formally Verified Exact):** Two-sided exact rank (`HasExactRank`, exact `k`) and exact distance ($\forall v,\, \mathrm{IsLogical}\,v \to d \le \mathrm{wt}(v)$ + explicit dual witness) verified in pure-kernel Lean 4 (`v4.36.0`) with strictly 3 standard axioms, bit-for-bit JSON binding (`scripts/check_binding.py`), and independent `leanchecker -v` replay.
- **C1 / C2 (Circuit Tier):** Canonical Stim circuit verified with exact DEM $d_{\mathrm{circ}}$ (`C1`) and circuit-level BP+LSD/OSD LER with mandatory IBM Gross control reproduced (`C2`).

### Constructions and Credits

1. **Pair-Partition Cyclic Permutation Matrix (CPM) Lifts:** Built directly on the pair-partition framework of Okada–Kasai (`arXiv:2607.14091`), the sparse weight-6 base templates of T. Keller (`@TimoKellerMath`, specifically `keller_294` / `template6x14` and `keller_518` on $6 \times 14$), the $7 \times 16$ sparse shapes explored by M. de Messieres (`@MicheldeMessieres`), and related sparse board constructions by `@omar7550`. Our acyclic-forest zero-weak-qubit base templates (`t7x16_a`, `t7x16_b` on $7 \times 16$; `f8x18_a`, `f8x18_b` on $8 \times 18$) eliminate degree-$(2,2)$ weak qubits and degree-4 check hubs while maintaining $w_{\max} = 6$ and $c_4 = 0$.
2. **Two-Block Group-Algebra Coset Lifted Products (`2bga-coset`):** Built on Rajpurohit–Lalitha–Garani (`arXiv:2610.12782`) and early board implementations by `@vprusso`, `@MathysRennela`, and `@rajendrarajpurohit`, yielding $(3,6)$-regular, exact thickness-2 biplanar codes `[[124, 10, 12]]` (`Reg_C31`) and `[[160, 8, 14]]` (`TwistedN2(5,4)`).

---

## 2. Certified Parameter Frontier (`33/33` Non-Dominated T2 Exact, `3` T4 Lean-Exact)

All 29 primary non-dominated exports (`n = 90..496`, excluding dominated intermediate `252-36-11` which appears only in raw `n <= 252` solver receipts) and all 4 new `d = 16` exports (`n = 450..512`) pass `check_codes_format.py`, `check_authorship.py --author Ajwebdevs`, `qldpc_verify.py`, and `validate_candidate.py` (0 refuted, 0 exact duplicates, 33/33 `board_advancing = true`, `dedup = null/null`). Every `c_6` entry below is the exact bipartite 6-cycle total `c_6(X) + c_6(Z)` computed directly from `codes/*.json`. Representative flagship codes:

| Code `[[n, k, d]]` | Family / Lift | `kd²/n` | `n/k` | `c_4` / `c_6` | Evidence Tier | Independent Exact Solvers |
|---|---|---:|---:|---:|---|---|
| **`[[512, 64, 16]]`** | `t7x16_b`, $\mathbb{Z}_{32}$ | **32.00** | 8.0 | 0 / 448 | **T2** | `dist-m4ri` (`7.13s`) + C++512 `sym=0` (`18.50s`) |
| **`[[450, 50, 16]]`** | `f8x18_a`, $\mathbb{Z}_{25}$ | **28.44** | 9.0 | 0 / 550 | **T2** | `dist-m4ri` (`4.02s`) + C++512 `sym=0` (`10.62s`) |
| `[[486, 54, 16]]` | `f8x18_b`, $\mathbb{Z}_{27}$ | 28.44 | 9.0 | 0 / 432 | **T2** | `dist-m4ri` (`4.92s`) + C++512 `sym=0` (`10.85s`) |
| `[[504, 56, 16]]` | `f8x18_b`, $\mathbb{Z}_{28}$ | 28.44 | 9.0 | 0 / 448 | **T2** | `dist-m4ri` (`4.55s`) + C++512 `sym=0` (`10.11s`) |
| **`[[448, 56, 15]]`** | `t7x16_b`, $\mathbb{Z}_{28}$ | **28.12** | 8.0 | 0 / 392 | **T2** | `dist-m4ri` (`2.13s`) + C++512 `sym=0` (`5.86s`) |
| `[[480, 60, 15]]` | `t7x16_b`, $\mathbb{Z}_{30}$ | 28.12 | 8.0 | 0 / 420 | **T2** | `dist-m4ri` (`2.75s`) + C++512 `sym=0` (`5.57s`) |
| `[[496, 62, 15]]` | `t7x16_b`, $\mathbb{Z}_{31}$ | 28.12 | 8.0 | 0 / 434 | **T2** | `dist-m4ri` (`2.70s`) + C++512 `sym=0` (`5.08s`) |
| `[[378, 42, 15]]` | `f8x18_a`, $\mathbb{Z}_{21}$ | 25.00 | 9.0 | 0 / 462 | **T2** | `dist-m4ri` (`1.04s`) + C++512 `sym=0` (`2.92s`) |
| `[[432, 48, 15]]` | `f8x18_a`, $\mathbb{Z}_{24}$ | 25.00 | 9.0 | 0 / 528 | **T2** | `dist-m4ri` (`1.18s`) + C++512 `sym=0` (`3.30s`) |
| **`[[294, 42, 12]]`** | `keller_518`, $\mathbb{Z}_{21}$ | **20.57** | **7.0** | 0 / 336 | **T2** | `dist-m4ri` (`0.05s`) + C++512 `sym=0` (`0.22s`); beats Keller `294-42-11` |
| **`[[252, 36, 12]]`** | `keller_518`, $\mathbb{Z}_{18}$ | **20.57** | **7.0** | 0 / 288 | **T4 (Lean 4)** | Lean 4 `Cert252Top1Exact` + `dist-m4ri` (`0.16s`) + C++ `sym=0` |
| **`[[252, 28, 13]]`** | `f8x18_a`, $\mathbb{Z}_{14}$ | **18.78** | 9.0 | 0 / 476 | **T2** | `dist-m4ri` (`0.40s`) + C++ `sym=0` |
| `[[160, 8, 14]]` | `TwistedN2(5,4)` | 9.80 | 20.0 | 0 / 280 | **T2** | `dist-m4ri` (`0.34s`) + C++ `sym=0` |
| `[[124, 10, 12]]` | `Reg_C31` | 11.61 | 12.4 | 0 / 372 | **T2** | `dist-m4ri` (`0.10s`) + C++ `sym=0` |
| **`[[154, 22, 9]]`** | `template6x14` (`keller_294` base), $\mathbb{Z}_{11}$ | 11.57 | 7.0 | 0 / 198 | **T4 (Lean 4)** | Lean 4 `Cert154Exact` + SAT + `dist-m4ri` (`0.02s`) + C++ `sym=0` |
| **`[[90, 10, 8]]`** | `f8x18_a`, $\mathbb{Z}_{5}$ | 7.11 | 9.0 | 0 / 280 | **T4 (Lean 4)** | Lean 4 `Cert90Exact` + SAT + HiGHS + `dist-m4ri` (`0.01s`) + C++ `sym=0` |

*Control benchmarks on current board:* IBM Gross `[[144, 12, 12]]` (`kd²/n = 12.00`, `12.0 q/L`, `c_6 = 288`); `@omar7550` `[[448, 64, 14]]` & `[[462, 66, 14]]` (`28.00`, solver-exact); Keller `[[434, 62, 13]]` (`24.14`, solver-exact). Across unbounded blocklengths ($w \le 6$), the current board leaders are `768-98-18` (`41.34`), `784-112-17` (`41.29`), and `944-120-18` (`41.19`), while `512-64-16` (`32.00`, `T2`) ranks `#1` at $w \le 6, n \le 512$.

![Weight-6 Zero-4-Cycle CSS qLDPC Frontier vs. Live Board](figures/pareto_frontier_w6.png)

---

## 3. Multi-Tier Verification Stack & Pure-Kernel Lean 4 Certification at `d = 12`

1. **Differential Fuzzing of Primitives and Exact Pruners:** Pure-Python stdlib exact oracles guard our C++23/ARM64 NEON 256-bit and 512-bit engines across `1,000/1,000` (`256`-bit) + `1,000/1,000` (`512`-bit) RREF/nullspace trials, `2,042/2,042` small-code exhaustive exact-B&B trials, and `106/106` deep $d \in [6, 12]$ structured Künneth HGP, benchmark, and adversarial trials (`8.13M` B&B nodes).
2. **Independent External Solvers:** Upstream `QEC-pages/dist-m4ri` v0.17.5 (`method=2`, zero `dmax` hint, `rw_steps = 0`) certifies all `33/33` non-dominated codes exact (plus dominated `252-36-11` in raw `n <= 252` receipts), agreeing bit-for-bit with our `sym=0` C++512 B&B (`29.41s` across all 16 wide exports `272..496`). Official `sat_certify.py` (CryptoMiniSat 5.14) confirms `4/14` full exact and `10/14` certified UNSAT lower bounds (`d >= 8..10`), HiGHS MILP confirms `3/14` full exact, and `leader_audit.py pair` returns `9/9 credible` on all `d_only_peers`.
3. **Pure-Kernel Lean 4 GMP-Bitmask Proof-Tree Replay (`T4`):** Brute-force kernel `decide` on `refute_blocks_exact_lower_bound` scales well through `[[90, 10, 8]]` and `[[154, 22, 9]]` (`Cert90Exact`, `Cert154Exact`), but stalls at $n \ge 252, d \ge 12$. We resolve this by separating untrusted C++23 search from a pure-kernel bytecode proof-tree checker (`FoundryCore.RefuteTree{Core,Helper,Match,Sound,Final}`):
   - Lean proves cyclic-shift invariance (`shiftVec_preserves_isLogical`), reducing 252 seed roots to 14 orbit representatives with zero unproven symmetry assumptions.
   - Lean proves depth-1 child splitting (`blockRefuted_of_split` / `splitStatesAux_sound`), splitting the heaviest blocks (`B00`, `B01`) into independent leaf modules compiled in parallel.
   - For **`[[252, 36, 12]]`** (`Cert252Top1Exact`: `99,285` X nodes, `100,160` Z nodes), the Block-0 timing gate on the heaviest single leaf (`20,580` nodes) completes in `59.66s`, and all 25 X+Z leaf modules compile in `~5.5 min` wall-clock. This yields the **highest board-bound pure-kernel Lean 4 formal certificate (`d = 12`)** (above the committed `d = 10` `native_decide` cert `663-351-10` on `qldpc-challenge`, and matching `QECLean/bb-distance-lean`'s unbound `d = 12` proof for IBM Gross).
   - Each formal certificate exposes a single combined exact CSS theorem (`cert252Top1_exact_css_certificate`, `cert154_exact_css_certificate`, `cert90_exact_css_certificate`) proving exact GF(2) ranks + exact `k` (`HasExactRank`) and two-sided exact distance (`d_X = d_Z = d`, lower bound + dual-witness upper bound), audited in `AuditGate.lean` to use strictly `[propext, Classical.choice, Quot.sound]`, bound bit-for-bit to `codes/*.json` via `scripts/check_binding.py` (`BINDING_ALL_OK count=3`), and independently replayed by `leanchecker -v` via `scripts/replay_lean.py`.

---

## 4. Algebraic Rate Law, Universal Abelian-Lift Distance Ceilings & Negative Searches

### Theorem 1 (Exact Block-Circulant Rate Law over $\mathbb{F}_2[x]/(x^\ell - 1)$)
For any pair-partition lift with base $J \times L$ polynomial parity-check matrices $H_X(x), H_Z(x) \in \mathbb{F}_2[x]^{J \times L}$ having $\mathbb{F}_2[x]$ Smith Normal Form invariant factors $\{f_i(x)\}$ and $\{g_i(x)\}$, the exact logical dimension at lift order $\ell$ is
$$k(\ell) = (L - 2J)\ell + \delta_X(\ell) + \delta_Z(\ell), \quad \delta_X(\ell) = \sum_{i=1}^J \deg\gcd(f_i(x), x^\ell - 1),$$
with $\delta_X(\ell) = \delta_Z(\ell)$ whenever ZX-duality holds. Moreover, whenever $\mathrm{rank}_{\mathbb{F}_2}(B_X) = \mathrm{rank}_{\mathbb{F}_2}(B_Z) = J$, every lift of power-of-2 order $\ell = 2^a$ obeys $k(2^a) = (L - 2J)2^a$ unconditionally (since $x^{2^a} - 1 = (x - 1)^{2^a}$ in $\mathbb{F}_2[x]$ and $H_X(1) = B_X$ has full rank). Verified `116/116` across all 115 lifts in `receipts/scaling_family_table.json` plus `[[512, 64, 16]]` ($\ell = 32$).

### Theorem 2 (Universal $\mathbb{Z}^{b_1}$-Cover Distance Ceilings Over All Finite Abelian Lifts)
By lifting each template to its universal abelian cover $\mathbb{F}_2[\mathbb{Z}^{b_1}]$ and constructing explicit finite-weight Laurent-polynomial kernel vectors in $\ker_{\mathbb{F}_2[\mathbb{Z}^{b_1}]}(H_Z(\mathbf{t}^{-1}))$ with non-vanishing dual pairing, we prove constant upper bounds over *every* finite abelian group $G$ of arbitrary order $|G| \to \infty$:
- **`t7x16_a`:** $d \le 12$ for every abelian lift with $\phi(t_3) \ne 1$ ($d \le 15$ unconditionally), explaining its flat $d = 12$ ceiling across $\ell \in [17, 31]$.
- **`t7x16_b`:** $d \le 16$ generically ($d \le 17$ unconditionally) — **saturated by our T2 `[[512, 64, 16]]`**.
- **`f8x18_a`:** $d \le 16$ unconditionally for every finite abelian lift — **saturated by our T2 `[[450, 50, 16]]`**.
- **`keller_518`:** $d \le 16$ unconditionally, plus **Proposition 3 (Even-Distance Parity Law)**: since $\mathbf{1}_{14} \in \mathrm{rowspace}(B_X) \cap \mathrm{rowspace}(B_Z)$, $\mathbf{1}_{14|G|} \in \mathrm{rowspace}(H_X) \cap \mathrm{rowspace}(H_Z)$, forcing every logical operator of every abelian lift of `keller_518` to have **strictly even weight** (algebraically forbidding $d = 13$ and explaining the $\ell \in [21, 36]$ $d = 12$ plateau prior to $\ell = 37$, $d = 14$; by contrast, odd-distance `[[154, 22, 9]]` uses `template6x14` based on `keller_294`, where $\mathbf{1}_{14} \notin \mathrm{rowspace}(B_X)$).

![Algebraic Rate Law and Universal Abelian-Lift Distance Ceilings](figures/universal_cover_scaling.png)

### Honest Negative-Search Results (Scoped Strictly to Searched Families)
- Exhaustive negative search over 93 coset systems and `1,575,936` lifts at $n = 144$ found 0 weight-6 codes beating IBM Gross `[[144, 12, 12]]`; algebraic inspection of all 25 $C_{36}$ trinomials with $\deg\gcd(a, x^{36}-1) \ge 6$ confirms only 4 degenerate cases force $d \le 12$ by annihilator weight, so the broader $n = 144$ negative result is strictly a family-restricted exhaustive search, not a general impossibility proof.
- Unit-$c_0$ exhaustive NEON search found `0` $d=15$ codes on `t7x16_b` for $\ell \in [23, 27]$, `0` $d=16$ codes on `t7x16_b` for $\ell \in [29, 31]$, and `0` $d=16$ codes on `f8x18_b` at $\ell = 24$.

---

## 5. Circuit-Level Noise (`C1`/`C2`) vs. IBM Gross `[[144, 12, 12]]`

![Circuit-level, phenomenological, and code-capacity LER vs. IBM Gross](figures/ler_vs_ibm_gross.png)

### Mandatory Control Check (`BRAVYI_144`)
Running IBM Gross's 7-CX-slot unflagged interleaved circuit (`288` qubits, `R = 12`, `d_circ <= 10`, `bplsd-cs-10`) yields `p_L_rnd = 4.17e-6` (`1/20,000`, `p_L/(k·R) = 3.47e-7`, 95% CI `[6.10e-8, 1.97e-6]`) at `p = 0.001`, `2.37e-4` at `p = 0.002`, `2.25e-3` at `p = 0.003`, and `1.21e-2` at `p = 0.004`, matching Bravyi et al. (*Nature* 2024, Fig. 3b: `~2e-6, ~2e-4, ~2e-3, ~1.2e-2`) within 95% confidence intervals.

### Pre-Registered Primary Metric (`p_L / (k · R)` at `p = 0.001`, Identical Schedule, `R = d`)

| Code | Tier | `n/k` | Fails / Shots (`p=.001`) | `p_L / (k · R)` | 95% Wilson CI | `ms/shot` | Assessment vs. Gross (`2.78e-6`, CI `[1.08e-6, 7.14e-6]`) |
|---|---|---:|---:|---:|---|---:|---|
| **`448-56-15`** | T2 | 8.0 | `1 / 4,000` | **`2.98e-7`** | `[5.30e-8, 1.68e-6]` | 25.59 | Point estimate `9.3×` lower (`4.67×` logicals); 95% Wilson CI overlaps Gross |
| **`160-8-14`** | T2 | 20.0 | `2 / 10,000` | **`1.79e-6`** | `[4.90e-7, 6.51e-6]` | 5.52 | Point estimate `36%` lower under identical schedule; 95% Wilson CI overlaps Gross |
| **`252-28-13`** | T2 | 9.0 | `7 / 10,000` | **`1.92e-6`** | `[9.32e-7, 3.97e-6]` | 8.61 | Point estimate `31%` lower (`2.33×` logicals); 95% Wilson CI overlaps Gross |
| **IBM Gross `144-12-12`** | T2 | 12.0 | `4 / 10,000` | **`2.78e-6`** | `[1.08e-6, 7.14e-6]` | 3.10 | Control baseline (identical schedule) |
| **`294-42-12`** | T2 | 7.0 | `22 / 10,000` | **`4.36e-6`** | `[2.88e-6, 6.61e-6]` | 10.86 | Point estimate `1.57×` higher (`3.5×` logicals; beats `294-42-11` `4.98e-6`); 95% Wilson CI overlaps Gross |
| `252-36-12` | T4 | 7.0 | `30 / 10,000` | `6.94e-6` | `[4.87e-6, 9.91e-6]` | 8.45 | Naive hook drop (`d_circ <= 7`); motivates lifted base-template depth-7/8 schedules |

At `p = 0.001` under the identical sequential schedule, all four codes `448-56-15`, `160-8-14`, `252-28-13`, and `294-42-12` have 95% Wilson confidence intervals overlapping IBM Gross's `[1.08e-6, 7.14e-6]` due to low failure counts (`1–22` failures in `4,000–10,000` shots); larger shot counts are required to establish strict CI separation at `p = 0.001`. Head-to-head under identical schedules at `p = 0.001`: `90-10-8` beats `90-10-7` by **4.1×**, `124-10-12` beats `124-10-10` by **1.42×**, and `294-42-12` beats `294-42-11` by **1.14×**. In code-capacity (`p = 0.03`) and phenomenological (`p = 0.01`) noise, our flagships beat IBM Gross by **3×–89×**.

![Pure-BP convergence and LER ratios vs. Tanner 6-cycles](figures/bp_convergence_vs_c6.png)

**Honest decoder & hook-schedule caveats:** (1) At code-capacity `p = 0.04`, within `(3,6)`-regular codes, lower `c_6` slightly raises pure-BP convergence (`93.3–93.4%` vs `93.0%`), whereas irregular `(c_2, c_3)` higher-rate codes exhibit *lower* pre-OSD pure-BP convergence (`71.5–83.5%` vs `90.7–93.6%`) due to degree-2 variable nodes while still achieving `2.2–4.1×` lower post-OSD/LSD LER. (2) Base-lifted depth-7/8 interleaved schedules cut bare CX depth by `43–56%`; on `90-10-8`, `dist-m4ri method=2` (`rw_steps = 0`) certifies exact **`C1` `d_circ = 8 = d`** at both `r = 2` and full `r = 8 = d` using Johnson-coil flags. On flagged `d = 12..16` DEMs (including Gross itself), 20 s connected-cluster runs certify exact `d_circ >= 8..9` with zero RW faults below `d` (`T0_interval`).

---

## 6. Fault-Tolerant Logical Gates & 2D / Neutral-Atom Hardware Layout Trade-Offs

### Fault-Tolerant Logical Gates (`verify/transversal_gates.py` 10/10 PASS)
- **Fold-Transversal Hadamard (`H`):** Despite $H_X \neq H_Z$, **all 9 flagship codes** admit fixed-point-free involutory ZX-dualities $\tau^2 = I$ ($H_X \tau = \Pi H_Z$), passing `verify/transversal_gates.py` (`10/10` with IBM Gross) and generating dihedral logical groups $|\langle \mathrm{Aut}, H_\tau \rangle| = 2|\mathrm{LogAut}| \in [10, 64]$.
- **Canonical Automorphisms:** On all 7 cyclic pair-partition lifts (`90..512`), a canonical symplectic basis decomposes the cyclic shift simultaneously into **two pure $\ell$-cycles** on $X$ and $Z$.
- **Pauli-Framed Fold-`CZ` (honest Stage-2 distinction):** Raw zero-frame (`v = 0`) Stage-2 `match` finds `0` phase-clean involutions on our 9 codes (vs. Gross's `6/84`). Adding a depth-1 Pauli-$Z^v$ frame ($U_v = Z^v \mathrm{CZ}^{\otimes n/2}$, unconditionally solvable whenever $H_X$ has full row rank and explicitly solved on 100% of involutions across all 10 codes) preserves every stabilizer with exact $+1$ phase and induces $k/2$ simultaneous logical `CZ` gates.

### Hardware Layout Cost Study (Constructive Planarity, `local2d`, Neutral-Atom AOD)
- **Where IBM Gross wins:** Gross has exact algebraic thickness **2** (`0%` layer-3 edges, `r = 6.00`, `18,380` crossings). Our cyclic pair-partition codes (`252..512`) require constructive thickness $\le 3$ (`7.6%–13.2%` of edges in layer 3), and `n >= 378` codes remain `unrestricted` (`r = 10.54–11.00`) under 400k-iteration 2D bilayer annealing.
- **Where our codes match or win:**
  - **Exact thickness-2 biplanarity (`networkx.check_planarity`):** Both **`124-10-12`** (`r = 6.00`, `546` MST swaps vs Gross `762`, mean wire `3.87` vs `4.10`, crossings `13,606` vs `18,380`) and **`160-8-14`** (`d = 14`, `r = 6.93`) decompose into **2 exact planar layers** (`0%` overflow).
  - **`local-2d-bilayer` routing savings (`r = 6.93 <= 7.00`, max check swaps `12` matching Gross):** **`252-36-12`** (`41.3` MST swaps/logical, `-35.0%` vs Gross `63.5`, `3.0×` logicals) and **`294-42-12`** (`44.2` MST swaps/logical, `-30.3%`, `3.5×` logicals) cut per-logical routing swaps by `30–35%` at `3.0–3.5×` logical density, while **`252-28-13`** achieves `53.6` MST swaps/logical (`-15.6%` vs Gross `63.5`) at `2.33×` logicals and higher distance `d = 13`.
  - **Reconfigurable neutral-atom arrays:** Every cyclic-lift code up to **`[[512, 64, 16]]`** maps each base edge to a single uniform 1D parallel AOD shift of an $\ell$-atom register (`7–8` interleaved CX layers total, independent of $n$).

![2D Hardware Layout Cost and Formal Lean 4 Certificates Across the Board](figures/hardware_and_formal_summary.png)

---

## References

1. S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder, "High-threshold and low-overhead fault-tolerant quantum memory," *Nature* **627**, 778–782 (2024).
2. K. Okada and K. Kasai, pair-partition CPM weight-6 CSS constructions, `arXiv:2607.14091` (2026).
3. R. Rajpurohit, V. Lalitha, and S. S. Garani, coset lifted product qLDPC codes, `arXiv:2610.12782` (2026).
4. Unitary Foundation `qldpc-challenge` live benchmark & contributors (`@TimoKellerMath`, `@MicheldeMessieres`, `@omar7550`, `@vprusso`, `@MathysRennela`, `@rajendrarajpurohit`), `https://github.com/unitaryfoundation/qldpc-challenge`.
5. L. Pryadko et al., `QEC-pages/dist-m4ri` v0.17.5 exact minimum-distance cluster solver, `https://github.com/QEC-pages/dist-m4ri`.
6. QECLean, `bb-distance-lean`: Lean 4 formal distance verification of the `[[144, 12, 12]]` bivariate bicycle Gross code, `https://github.com/QECLean/bb-distance-lean`.
