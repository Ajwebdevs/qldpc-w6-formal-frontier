# Weight-6 & Geometric qLDPC Frontier up to `[[882, 98, 20]]`: Pure-Kernel Lean 4 Formal Proofs up to `d = 14`, 2D-Local Bilayer & Planar Crowns, and Circuit-Level Evaluation

**Author:** Arjun S. Nair (`@Ajwebdevs`)  
**Preprint & Theory:** [Markdown](paper/qldpc_w6_frontier_preprint.md) · [LaTeX (arXiv source)](paper/qldpc_w6_frontier_preprint.tex) · [Algebraic Scaling & Logical Gates](theory/ft_gates_and_algebraic_scaling.md) · [Template Lemmas](theory/acyclic_forest_8x18_lemmas.md)

This repository contains the **complete public research artifact, standalone preprint, mathematical proofs, 42 verified parity-check matrices in `codes/`, independent zero-symmetry C++23 exact verifiers (`n <= 512` and `n <= 1024`), and zero-cheat pure-kernel Lean 4 formal certificates up to `d = 14`** (ready for `unitaryfoundation/qldpc-challenge` `verify/replay_formal.py`).

---

## Headline Verified Crowns (December 2026)

Every result below is strictly tagged with its verified evidence tier:
- **T4 (Formally Verified Exact — Pure-Kernel Lean 4):** Two-sided exact rank (`HasExactRank`, exact `k`) and exact distance ($\forall v,\, \mathrm{IsLogical}\,v \to d \le \mathrm{wt}(v)$ + explicit dual witness) verified in Lean `v4.36.0` using **strictly `[propext, Classical.choice, Quot.sound]`** (zero `sorry`, zero `native_decide`, zero `bv_decide`, zero custom axioms), bound bit-for-bit to `codes/*.json` via `scripts/check_binding.py`, and independently replayed by `leanchecker -v`.
- **T2 (Dual-Solver Exact):** Confirmed independently on both $X$ and $Z$ sectors by upstream `QEC-pages/dist-m4ri` v0.17.5 (`method=2`, zero `dmax` hint, `rw_steps = 0`) and our independent zero-symmetry C++23 branch-and-bound verifiers (`verify/cpp/w6_exact_cert1024.cpp --no-sym` / `verify/cpp/json_exact_certify512.cpp --no-sym`).
- **T0 (Witness-Backed Upper Bound):** Verified logical witness + 250k–500k step `dist-m4ri method=1`, full group-translation shift scoring (for mirror folds), 1,500-trial NEON direct Pauli-RIS, and all 4 `qldpc-challenge` gates; **not** an exact lower-bound certificate.
- **C1 / C2 (Circuit Tier):** Canonical Stim circuit verification (`C1`: exact DEM $d_{\mathrm{circ}}$) and circuit-level BP+LSD/OSD LER with mandatory IBM Gross `[[144, 12, 12]]` (*Nature* 2024) control reproduced (`C2`).

### Primary Exact & Formally Verified Crowns

| Code `[[n, k, d]]` | Type / `w` | Layout / Radius | `kd²/n` | `g` | Tier | Standing (`unitaryfoundation/qldpc-challenge`) |
|---|---|---|---:|---:|---|---|
| **`[[882, 98, 20]]`** | CSS, `w = 6` (`c_4 = 0`) | Unrestricted | **44.4444** | — | **T2 (Exact)** | **#1 weight `<= 6` CSS** (`+7.50%` over `768-98-18` `41.3438`); original `8x18` `Z = pi(X)` template `opt8_2_p1`, $\mathbb{Z}_{49}$ lift; `dist-m4ri` (`194.2s/218.1s`) + `w6_exact_cert1024 --no-sym` (`146.4s`) |
| **`[[984, 114, 4]]`** | CSS, `w = 4` | `local-2d-single`, $\rho = 1$, $r = \sqrt{2}$ | 1.8537 | **1.8537** | **T2 (Exact)** | **#1 geometric efficiency $g$** (`1.8537` vs `982-113-4` `1.8411`); 4-corner staircase-clipped split-boundary planar surface code; `dist-m4ri` (`0.038s/0.043s`) + NEON connected-support |
| **`[[512, 64, 16]]`** | CSS, `w = 6` (`c_4 = 0`) | `local-2d-bilayer`, $\rho = 2$, $r = 7.0$ | **32.0000** | 0.0133 | **T2 (Exact)** | **#1 `local-2d-bilayer` weight `<= 6`** (`+14.3%` over `518-74-14` `28.00`); `t7x16_b`, $\mathbb{Z}_{32}$ lift; saturates universal abelian-lift ceiling ($d \le 16$); `dist-m4ri` (`11.20s/8.25s`) + C++512 `sym=0` |
| **`[[204, 34, 14]]`** | CSS, `w = 8` | `local-2d-bilayer`, $\rho = 2$, $r = 6.9283$ | **32.6667** | 0.0142 | **T2 (Exact)** | **#1 `local-2d-bilayer` weight `<= 8`** (`+8.6%` over `240-20-19` `30.0833`, `n=204 < 240`, `k=34 > 20`, $r = \sqrt{48} < 7.0$); `5x12` CPM $\mathbb{Z}_{17}$ lift; `dist-m4ri` (`1.31s/0.98s`) |
| **`[[228, 38, 14]]`** | CSS, `w = 8` | `local-2d-bilayer`, $\rho = 2$, $r = 7.0$ | **32.6667** | 0.0136 | **T2 (Exact)** | **Co-#1 `local-2d-bilayer` weight `<= 8`** (`+4 d` over `228-38-10`); `5x12` CPM $\mathbb{Z}_{19}$ lift; `dist-m4ri` (`1.21s/1.72s`) |
| **`[[160, 8, 14]]`** | CSS, `w = 6` (`c_4 = 0`) | Thickness-2 biplanar | 9.8000 | — | **T4 (Lean 4 `d = 14`) / C2** | **Highest pure-kernel Lean 4 formal distance certificate (`d = 14`)** via `EquivariantOrbit` ($C_{20}$) + `EquivariantDual` (ZX-duality), 3 standard axioms only (`Cert160Exact`); `36%` lower LER point estimate vs IBM Gross |
| **`[[252, 36, 12]]`** | CSS, `w = 6` (`c_4 = 0`) | `local-2d-bilayer`, $r = 6.93$ | 20.5714 | — | **T4 (Lean 4 `d = 12`)** | Pure-kernel Lean 4 formal certificate (`Cert252Top1Exact`, `keller_518` $\mathbb{Z}_{18}$ lift); `-35.0%` swaps/logical vs IBM Gross |
| **`[[154, 22, 9]]`** | CSS, `w = 6` (`c_4 = 0`) | Unrestricted | 11.5714 | — | **T4 (Lean 4 `d = 9`)** | Pure-kernel Lean 4 exact (`Cert154Exact`, `template6x14` $\mathbb{Z}_{11}$ lift) + SAT + T2 |
| **`[[90, 10, 8]]`** | CSS, `w = 6` (`c_4 = 0`) | Unrestricted | 7.1111 | — | **T4 (Lean 4 `d = 8`) / C1** | Pure-kernel Lean 4 exact (`Cert90Exact`) + exact `C1` $d_{\mathrm{circ}} = 8 = d$ at full `r = 8` |

### Non-Abelian Dihedral-Metacyclic & Mirror-Fold `T0` Upper-Bound Frontier (`n <= 1000`)

*Honest scope note:* On `unitaryfoundation/qldpc-challenge`, check weight `w <= 7` is a **custom filter**, not a primary leaderboard cell (`w <= 6`, `w <= 8`, etc.). All 5 entries below are strictly **`T0`** witness-backed upper bounds (no `d_exact: true` claim):

| Code `[[n, k, <=d]]` | Type / `w` | Group / Construction | `kd²/n` | Tier | Notes |
|---|---|---|---:|---|---|
| **`[[980, 196, <=20]]`** | Stabilizer, `w = 7` | $C_7 : C_{28}$ mirror fold (`N=1960 -> n=980`) | 80.00 | **T0 (UB)** | Custom `w <= 7` filter; non-CSS under all local Cliffords; shift-scored over all 196 group translations + 1,500 NEON Pauli-RIS |
| **`[[1000, 200, <=20]]`** | Stabilizer, `w = 7` | $C_5 : C_{40}$ mirror fold (`N=2000 -> n=1000`) | 80.00 | **T0 (UB)** | Custom `w <= 7` filter; non-CSS under all local Cliffords; shift-scored over all 200 group translations + 1,500 NEON Pauli-RIS |
| **`[[980, 196, <=19]]`** | CSS, `w = 7` (`c_4 = 0`) | $C_7 : C_{14}$ twisted-cohomology pair-partition | 72.20 | **T0 (UB)** | Custom `w <= 7` filter; `(d_X <= 19, d_Z <= 19)`; single-certifier CC verified $d_X \ge 16$ |
| **`[[1000, 200, <=19]]`** | CSS, `w = 7` (`c_4 = 0`) | $C_5 : C_{20}$ twisted-cohomology pair-partition | 72.20 | **T0 (UB)** | Custom `w <= 7` filter; `(d_X <= 19, d_Z <= 19)` tightened with verified weight-19 X & Z witnesses |
| **`[[980, 140, <=17]]`** | Stabilizer, `w = 6` | $C_7 : C_{20}$ mirror fold (`N=1960 -> n=980`) | 41.29 | **T0 (UB)** | Non-CSS stabilizer `w <= 6` cell (`+29.0%` over `1000-125-16` `32.00`); shift-scored over all 140 group translations + 1,500 NEON Pauli-RIS |

### Additional `n <= 512` Weight-6 Exact Frontier Highlights (`codes/`)

| Code `[[n, k, d]]` | Family / Lift | `kd²/n` | `n/k` | `c_4` / `c_6` | Tier | Notes |
|---|---|---:|---:|---:|---|---|
| **`[[450, 50, 16]]`** | `f8x18_a`, $\mathbb{Z}_{25}$ | 28.44 | 9.0 | 0 / 550 | **T2** | Saturates universal abelian-lift ceiling ($d \le 16$) |
| **`[[448, 56, 15]]`** | `t7x16_b`, $\mathbb{Z}_{28}$ | 28.12 | 8.0 | 0 / 392 | **T2 / C2** | Point estimate `9.3x` lower per-logical LER than IBM Gross (`2.98e-7` vs `2.78e-6`, overlapping 95% Wilson CIs) |
| **`[[294, 42, 12]]`** | `keller_518`, $\mathbb{Z}_{21}$ | 20.57 | 7.0 | 0 / 336 | **T2 / C2** | Beats exact `294-42-11` by `+1 d`; `local-2d-bilayer` (`r = 6.93`) |
| **`[[252, 28, 13]]`** | `f8x18_a`, $\mathbb{Z}_{14}$ | 18.78 | 9.0 | 0 / 476 | **T2 / C2** | Point estimate `31%` lower per-logical LER than IBM Gross |
| **`[[124, 10, 12]]`** | `Reg_C31` | 11.61 | 12.4 | 0 / 372 | **T2** | Exact thickness-2 biplanar, `r = 6.00` |

*Note on `c_6` convention:* Every `c_6` entry above is the exact total simple bipartite 6-cycle count across both X and Z Tanner graphs (`c_6(X) + c_6(Z)`) computed directly from `codes/*.json`.

---

![Weight-6 Zero-4-Cycle CSS qLDPC Frontier vs. Live Board](paper/figures/pareto_frontier_w6.png)

## Core Theorems & Physical Findings

1. **Exact Block-Circulant Rate Law (`theory/ft_gates_and_algebraic_scaling.md`, Theorem 1):** Proves $k(\ell) = (L - 2J)\ell + \delta_X(\ell) + \delta_Z(\ell)$ via $\mathbb{F}_2[x]$ Smith Normal Form invariant factors and an unconditional power-of-2 rate law $k(2^a) = (L - 2J)2^a$, matching `116/116` lifts.
2. **Universal $\mathbb{Z}^{b_1}$-Cover Distance Ceilings (Theorem 2 & Proposition 3):** Explicit finite-weight Laurent-polynomial kernel vectors prove constant distance bounds across *all* finite abelian lifts $|G| \to \infty$: $d \le 12$ generically on `t7x16_a`, $d \le 16$ generically on `t7x16_b` (**saturated by `[[512, 64, 16]]`**), $d \le 16$ unconditionally on `f8x18_a` (**saturated by `[[450, 50, 16]]`**), and $d \le 16$ with strictly **even distance** on every abelian lift of `keller_518`. Breaking past $d = 16$ at `w = 6` requires higher-permanent templates (`opt8_2_p1`, permanent bound `30`, yielding exact **`[[882, 98, 20]]`**) or non-abelian dihedral-metacyclic lifts.

![Algebraic Rate Law and Universal Abelian-Lift Distance Ceilings](paper/figures/universal_cover_scaling.png)

3. **Pure-Kernel Lean 4 Equivariant & Proof-Tree Replay Engine (`core/lean/FoundryCore/Equivariant*.lean`, `RefuteTree*.lean`):** Combines Lean-proven finite-group orbit reduction (`EquivariantOrbit`), involutory ZX-duality (`EquivariantDual`), depth-1 parallel child splitting (`EquivariantSplit`), and GMP-bitmask proof-tree replay to formally certify **`[[160, 8, 14]]` (`d = 14`)**, **`[[252, 36, 12]]` (`d = 12`)**, `[[154, 22, 9]]`, and `[[90, 10, 8]]` using strictly `[propext, Classical.choice, Quot.sound]` (zero `native_decide`/`bv_decide`, `scripts/check_binding.py` bit-for-bit matrix binding, and independent `leanchecker -v` replay).
4. **Fault-Tolerant Logical Gates (`receipts/ft_logical_gates_receipts.json`):** All 9 flagship codes + IBM Gross pass `verify/transversal_gates.py` (`10/10`), admitting fixed-point-free involutory ZX-dualities giving fold-transversal Hadamard, canonical 2-cycle symplectic cyclic automorphisms, and depth-1 Pauli-framed fold-CZ ($k/2$ simultaneous logical CZ gates).
5. **Hardware Layout Cost & Formal-Board Standing (`receipts/hardware_layout_2d_receipts.json`):** `252-36-12` (`41.3` swaps/logical, `-35.0%`, `3.0x` logicals), `294-42-12` (`44.2` swaps/logical, `-30.3%`, `3.5x` logicals), and `252-28-13` (`53.6` swaps/logical, `-15.6%`, `2.33x` logicals) all qualify for `local-2d-bilayer` (`r = 6.93 <= 7.00`), while `124-10-12` and `160-8-14` achieve exact thickness-2 biplanarity.

![2D Hardware Layout Cost and Formal Lean 4 Certificates Across the Board](paper/figures/hardware_and_formal_summary.png)

6. **Circuit-Level LER vs. IBM Gross (`receipts/bposd_ler_results.json`):**

![Circuit-level LER vs. IBM Gross](paper/figures/ler_vs_ibm_gross.png)

![Pure-BP Convergence and LER Ratios vs. Tanner 6-Cycles](paper/figures/bp_convergence_vs_c6.png)

---

## Independent Reproduction

### 1. Lean-to-JSON Binding, Pure-Kernel Lean 4 Build, Axiom Audit & `leanchecker -v` Replay
Requires Lean `v4.36.0` (pinned in `lean-toolchain`):
```bash
python3 scripts/check_binding.py
lake build CampaignQldpcW6.AuditGate
python3 scripts/replay_lean.py \
  --modules CampaignQldpcW6.Cert160Exact CampaignQldpcW6.Cert252Top1Exact CampaignQldpcW6.Cert154Exact CampaignQldpcW6.Cert90Exact CampaignQldpcW6.AuditGate \
  --workers 4
```
Expected outputs:
- `BINDING_ALL_OK count=4`
- `PROOF_AUDIT_PASS: ... use only propext, Classical.choice, Quot.sound`
- `REPLAY_ALL_OK modules=5` (or run `python3 scripts/replay_lean.py FoundryCore CampaignQldpcW6 --workers 4` to replay every leaf module)

Key combined formally verified CSS certificate theorems:
- `CampaignQldpcW6.Cert160Exact.cert160_exact_css_certificate` (`[[160, 8, 14]]`, exact rank/`k=8` + exact `d_X=d_Z=14`)
- `CampaignQldpcW6.Cert252Top1Exact.cert252Top1_exact_css_certificate` (`[[252, 36, 12]]`, exact rank/`k=36` + exact `d_X=d_Z=12`)
- `CampaignQldpcW6.Cert154Exact.cert154_exact_css_certificate` (`[[154, 22, 9]]`, exact rank/`k=22` + exact `d_X=d_Z=9`)
- `CampaignQldpcW6.Cert90Exact.cert90_exact_css_certificate` (`[[90, 10, 8]]`, exact rank/`k=10` + exact `d_X=d_Z=8`)

### 2. Independent Zero-Symmetry C++23 Exact Distance Verifiers (`n <= 1024` and `n <= 512`)
```bash
mkdir -p build
clang++ -std=c++23 -O3 -mcpu=native -pthread verify/cpp/w6_exact_cert1024.cpp -o build/w6_exact_cert1024
./build/w6_exact_cert1024 --no-sym --json codes/160-8-14.json --threads 12
./build/w6_exact_cert1024 --no-sym --json codes/882-98-20.json --threads 14

clang++ -std=c++23 -O3 -mcpu=native -pthread verify/cpp/json_exact_certify512.cpp -o build/json_exact_certify512
./build/json_exact_certify512 --no-sym --json codes/252-36-12.json --threads 6
./build/json_exact_certify512 --no-sym --json codes/512-64-16.json --threads 6
```

---

## Repository Layout

```text
.
├── lean-toolchain               # Pinned leanprover/lean4:v4.36.0
├── lakefile.toml                # Standalone Lean 4 build
├── .github/workflows/           # CI workflow: binding check + lake build + leanchecker replay
├── core/lean/FoundryCore/       # Pure-kernel GF(2), RankCertSound, ExactBb*, RefuteTree*, Equivariant*, ProofAudit
├── campaigns/qldpc-w6/lean/     # Cert90Exact, Cert154Exact, Cert160Exact (d=14), Cert252Top1Exact (d=12), AuditGate
├── scripts/check_binding.py     # Stdlib-only Lean-to-JSON bit-for-bit matrix binding & checks_sha256 checker (4 certs)
├── scripts/replay_lean.py       # Independent per-module leanchecker -v replay driver
├── codes/                       # 42 verified code JSONs (exact w<=6, bilayer, planar, formal d=14, and T0 non-abelian UB)
├── verify/cpp/                  # Standalone zero-symmetry C++23 exact distance verifiers (n <= 512 and n <= 1024)
├── paper/                       # Preprint (.md, .tex) & 300 DPI figures
├── theory/                      # Complete algebraic rate/ceiling proofs & template lemmas
└── receipts/                    # Scrubbed solver, bilayer/planar, non-abelian, SAT, MILP, LER, d_circ, and layout receipts
```

---

## Prior-Art Attribution

This work builds directly on and explicitly credits:
- **K. Okada & K. Kasai** (`arXiv:2607.14091`) — pair-partition CPM weight-6 CSS construction;
- **J. Lee et al.** (`arXiv:2609.30069`) — permanent-vector distance bounds and symplectic halving (mirror folding);
- **T. Keller (`@TimoKellerMath`)** — sparse weight-6 base templates including `keller_294` (`template6x14`), `keller_518`, and `codes/742-106-15.json`;
- **M. de Messieres (`@MicheldeMessieres`)**, **`@jacksongquera`**, **`@metaspartan`**, & **`@omar7550`** — `5x12` base template (`PR #4045`, `codes/996-166-32.json`), `5x12` pairing (`PR #4102`, `codes/972-166-34.json`), `Z = pi(X)` symmetry (`codes/938-134-16.json`, `codes/944-120-18.json`), and sparse `4x10`/`7x16` board constructions;
- **`@bargainlandz-code`** (`codes/982-113-4.json`) & **`@vaibhav-baj`** (`codes/957-105-4.json`) — split-boundary planar CSS surface codes on $\mathbb{Z}^2$;
- **R. Rajpurohit, V. Lalitha, & S. S. Garani** (`arXiv:2610.12782`), **`@vprusso`**, **`@MathysRennela`**, & **`@rajendrarajpurohit`** — two-block group-algebra coset lifted products;
- **S. Bravyi et al.** (*Nature* **627**, 778–782, 2024) — IBM Gross `[[144, 12, 12]]` control benchmark;
- **QECLean (`QECLean/bb-distance-lean`)** — independent unbound Lean 4 formal distance proof at $d = 12$ for the IBM Gross bivariate bicycle code;
- **L. Pryadko et al.** — `QEC-pages/dist-m4ri` v0.17.5 exact minimum-distance cluster solver;
- **Unitary Foundation (`unitaryfoundation/qldpc-challenge`)** — Apache-2.0 open benchmark schemas, verifiers, and board entries.

## Citation & Licensing

If you use these codes, Lean 4 formal certificates, algebraic proofs, or benchmark receipts, please cite this repository (GitHub’s **Cite this repository** button is enabled via [CITATION.cff](CITATION.cff)):

```bibtex
@misc{nair2026qldpcw6,
  author       = {Arjun S. Nair},
  title        = {Weight-6 and Geometric qLDPC Frontier up to [[882, 98, 20]], Pure-Kernel Lean 4 Formal Certification up to d = 14, and Circuit-Level Evaluation},
  year         = {2026},
  howpublished = {\url{https://github.com/Ajwebdevs/qldpc-w6-formal-frontier}}
}
```

- **Code, Lean 4 formal proofs, & verifiers** (`core/lean/`, `campaigns/qldpc-w6/lean/`, `verify/`, `scripts/`): **GNU Affero General Public License v3.0 (`AGPL-3.0`)** — see [LICENSE](LICENSE) and [NOTICE](NOTICE).
- **Preprint, figures, algebraic proofs, & receipts** (`paper/`, `theory/`, `receipts/`): **Creative Commons Attribution-ShareAlike 4.0 International (`CC-BY-SA-4.0`)** — see [LICENSE-CONTENT](LICENSE-CONTENT).
- **Certified code matrices (`codes/`) and PR-submitted `certs/` / `notes/`:** Additionally granted under the **Apache License 2.0 (`Apache-2.0`)** for seamless compatibility with `unitaryfoundation/qldpc-challenge` — see [NOTICE](NOTICE).
