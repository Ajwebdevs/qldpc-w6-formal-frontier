# Structural Analysis of Sparse Weight-6 Acyclic-Forest Pair-Partition Templates (`7×16` and `8×18` vs. `4×9`, `5×11`, `6×14`)

**Scope & Verification Status:** The double-counting, parity, and Euler-characteristic identities in Lemmas 1–2 and Lemma 4 are elementary combinatorial facts, machine-checked in pure Lean 4 (`campaigns/qldpc-w6/lean/CampaignQldpcW6/TemplateTopologyTheorems.lean`, zero cheats, audited in `AuditGate.lean` and replayed via `leanchecker -v`). They do **not** by themselves prove non-existence of $b_1 \ge 3$ pairings on $4\times 9$ or $5\times 11$ (indeed, T. Keller's successful $6\times 14$ templates carry $n_{22} = 2$ weak `(2,2)` qubits and still achieve $d = 11$–$15$). Rather, the $4\times 9$ obstruction ($\max b_1 = 2$) is a **computational result** established by exhaustive pure-Python backtracking (`campaigns/qldpc-w6/oracle/analyze_forest_topology.py`), and the $5\times 11$ obstruction is credited to **T. Keller's exhaustive census** (`unitaryfoundation/qldpc-challenge`: `notes/294-42-11.md`, `notes/518-74-14.md`, `notes/742-106-15.md`). All template invariants in Section 3 are computed directly from exact integer Smith Normal Form (`snf_kernel`) and pure-Python GF(2) algebra.

---

## 1. Definitions: Pair-Partition Square Complex & Unimodular Integer $H^1$ Lift

Let $(B_X, B_Z)$ be a balanced binary base CSS template with $r_X = r_Z = J$ check block rows, $L$ qubit block columns, uniform check weight $w = 6$, and no degree-1 leaves or degree-4 hubs — i.e., every column $u \in \{0, \dots, L-1\}$ satisfies
$$d_X(u),\, d_Z(u) \in \{2, 3\}.$$
Define the **rate surplus** (logical qubits per lift order $\ell$ at generic full row rank) as
$$s := L - 2J \ge 1, \qquad R_{\text{design}} = \frac{s}{L}.$$

Assume every X/Z row overlap $O_{ij} := \mathrm{supp}(B_{X,i}) \cap \mathrm{supp}(B_{Z,j})$ has even cardinality, and let $\mathcal{P}$ be a **pair partition** (Okada–Kasai, arXiv:2607.14091) partitioning each $O_{ij}$ into disjoint unordered pairs $\{u, v\}$.

**Definition 1 (Pairing Square Complex $X$).** Associate to $(B_X, B_Z, \mathcal{P})$ the 2-dimensional CW square complex $X = X(B_X, B_Z, \mathcal{P})$:
- **0-cells ($V$):** $J$ X-check vertices, $J$ Z-check vertices, and $L$ column vertices, so $V = 2J + L = 4J + s$.
- **1-cells ($E$):** one edge $e^X_{i,u}$ for each nonzero entry $B_X[i,u] = 1$, and one edge $e^Z_{j,u}$ for each nonzero entry $B_Z[j,u] = 1$, so $E = 6J + 6J = 12J$.
- **2-cells ($F$):** one oriented square $\sigma_{i,j;u,v}$ for each pair $\{u,v\} \in \mathcal{P}_{ij}$, with boundary relation
  $$e^X_{i,u} - e^Z_{j,u} - e^X_{i,v} + e^Z_{j,v} = 0.$$

**Definition 2 (Unimodular Integer $H^1$ Cocycle Lift & Girth Rule).** Fix a spanning tree $T \subset X^{(1)}$ of $|T| = V - 1$ edges (removing gauge degrees of freedom by setting $x_e = 0$ for all $e \in T$), and let $M \in \mathbb{Z}^{(F + |T|) \times E}$ be the integer matrix of square-boundary and tree-gauge equations.
- The free cocycle dimension (first Betti number) is $b_1(X) := \mathrm{rank}_{\mathbb{Z}}\ker_{\mathbb{Z}}(M) = \mathrm{rank}_{\mathbb{Z}} H^1(X; \mathbb{Z})$.
- Let $d_1 \mid d_2 \mid \dots \mid d_r$ be the nonzero Smith Normal Form (SNF) invariant factors of $M$. The pairing complex is **unimodular (torsion-free)** if and only if $d_1 = \dots = d_r = 1$, i.e., $\mathrm{Tor}(H_1(X;\mathbb{Z})) = 0$. In that case, reducing integer $\ker_{\mathbb{Z}}(M)$ basis vectors modulo any finite abelian group $G$ (e.g., $\mathbb{Z}_\ell$ or $\mathbb{Z}_{p_1} \times \mathbb{Z}_{p_2}$) yields exact CSS-commuting lifts for **every** lift order $\ell$ without order-divisibility obstructions.
- A **forced 4-cycle** is a pair of distinct same-side rows $(i_1, i_2)$ and shared columns $\{u, v\}$ whose 4-cycle voltage $x_{i_1,u} - x_{i_2,u} - x_{i_1,v} + x_{i_2,v}$ vanishes identically on all of $H^1(X;\mathbb{Z})$. The **girth rule** requires $\mathrm{forced\_4cyc} = 0$.

**Definition 3 (Degree-2 Row-Incidence Subgraph $G_2^{(S)}$).** For each side $S \in \{X, Z\}$, let $G_2^{(S)}$ be the graph on $J$ check-row vertices whose edges are the columns $u$ with $d_S(u) = 2$ (each connecting its two incident rows). Its cyclomatic number is $\beta_1(G_2^{(S)}) = |E(G_2^{(S)})| - J + c(G_2^{(S)})$, where $c(G_2^{(S)})$ is its number of connected components. We call the template an **acyclic forest** when $\beta_1(G_2^{(X)}) = \beta_1(G_2^{(Z)}) = 0$.

---

## 2. Elementary Counting Lemmas & Computational Obstructions

### Lemma 1 (Degree-Count, Acyclicity Necessity, and Parity Law — Lean-Verified)
Let $(B_X, B_Z, \mathcal{P})$ be any $J \times L$ weight-6 pair-partition template with $d_X(u), d_Z(u) \in \{2, 3\}$ and rate surplus $s = L - 2J \ge 1$. Let $c_2^{(S)}, c_3^{(S)}$ denote the number of degree-2 and degree-3 columns on side $S$, and let $n_{ab} := |\{u : (d_X(u), d_Z(u)) = (a, b)\}|$ for $a, b \in \{2, 3\}$. Then:

1. **(Side Degree Counts)** On each side $S \in \{X, Z\}$,
   $$c_2^{(S)} = 3s, \qquad c_3^{(S)} = 2J - 2s.$$
2. **(Joint Degree & Weak-Qubit Lower Bound)**
   $$n_{23} = n_{32} = 3s - n_{22}, \qquad n_{33} - n_{22} = 2J - 5s \quad\Longrightarrow\quad n_{22} \ge \max(0,\, 5s - 2J).$$
3. **(Acyclic-Forest Edge Bound — Necessary Condition for Acyclicity)** Every simple forest on $J$ vertices with $c$ connected components has $J - c \le J - 1$ edges. Therefore, if $G_2^{(S)}$ is acyclic, then necessarily
   $$3s \le J - 1 \iff J \ge 3s + 1.$$
   *(Note: $|E| \le J - 1$ is necessary, not sufficient, for an arbitrary graph to be a forest, because a graph with $\le J - 1$ edges may contain a cycle plus isolated vertices; rather, $3s \le J - 1$ is the exact threshold for an acyclic graph with $3s$ edges on $J$ vertices to exist.)*
4. **(Exact Square Count & Parity Law)** The number of 2-cells (squares) in $X$ is
   $$F = \frac{1}{2}\sum_{u=0}^{L-1} d_X(u)\, d_Z(u) = \frac{18J - 9s + n_{22}}{2}.$$
   In particular, because $F \in \mathbb{Z}$,
   $$\boxed{n_{22} \equiv s \pmod{2}.}$$

**Proof.**
1. Summing column counts and column degrees on side $S$ gives $c_2 + c_3 = L = 2J + s$ and $2 c_2 + 3 c_3 = 6J$. Subtracting $2(c_2 + c_3) = 4J + 2s$ from $2 c_2 + 3 c_3 = 6J$ yields $c_3 = 2J - 2s$, hence $c_2 = L - c_3 = 3s$.
2. By definition $n_{22} + n_{23} = c_2^{(X)} = 3s$ and $n_{22} + n_{32} = c_2^{(Z)} = 3s$, so $n_{23} = n_{32} = 3s - n_{22}$. Substituting into $n_{22} + n_{23} + n_{32} + n_{33} = L = 2J + s$ yields $6s - n_{22} + n_{33} = 2J + s$, i.e., $n_{33} - n_{22} = 2J - 5s$. Nonnegativity of $n_{33}$ gives $n_{22} \ge 5s - 2J$.
3. Every forest on $J$ vertices with $c \ge 1$ connected components has $|E| = J - c \le J - 1$ edges. Setting $|E| = c_2^{(S)} = 3s$ gives the necessary condition $3s \le J - 1 \iff J \ge 3s + 1$. Conversely, any forest of $3s$ edges on $J \ge 3s + 1$ vertices can be constructed as a tree on $3s + 1$ vertices plus $J - 3s - 1$ isolated vertices.
4. Each column $u$ participates in exactly $d_X(u)\, d_Z(u)$ X/Z row-overlap incidences $(i, j)$, and $\mathcal{P}$ partitions all incidences into disjoint pairs of size $2$, giving $2F = \sum_u d_X(u)\, d_Z(u)$. Expanding by joint degree and applying (2):
   $$2F = 4 n_{22} + 6(n_{23} + n_{32}) + 9 n_{33} = 4 n_{22} + 6(6s - 2 n_{22}) + 9(2J - 5s + n_{22}) = 18J - 9s + n_{22}.$$
   Reducing modulo $2$ gives $0 \equiv -s + n_{22} \pmod 2$, i.e., $n_{22} \equiv s \pmod 2$. $\square$

**Corollary 1.1 (Minimal Acyclic Zero-`(2,2)` Shapes — Lean-Verified).** Every weight-6 pair-partition template with $s = 1$ satisfies $n_{22} \equiv 1 \pmod 2$, so $n_{22} \ge 1$. Achieving **both** $n_{22} = 0$ and an acyclic degree-2 forest requires $s \ge 2$ even and $J \ge 3s + 1 \ge 7$, making **$7\times 16$** the minimal such shape (where `t7x16_b` achieves `kd²/n = 28.12` on `[[448,56,15]]` and `kd²/n = 32.00` on `[[512,64,16]]` at Tier T2 via `dist-m4ri method=2` and C++512 `sym=0`) and **$8\times 18$** the minimal shape additionally achieving exact $1:1:1$ degree equipartition ($n_{23} = n_{32} = n_{33} = 6$, where `f8x18_a` achieves `b_1 = 5`, T4 exact `[[90,10,8]]`, and T2 exact `[[216,24,12]]`, `[[252,28,13]]`, `[[342,38,14]]`, `[[378,42,15]]`, and `[[450,50,16]]` at `kd²/n = 28.44`).

---

### Lemma 2 (Exact Euler–Betti Balance Law — Lean-Verified)
Let $X = X(B_X, B_Z, \mathcal{P})$ be a connected pairing square complex ($b_0(X) = 1$) of a $J \times L$ weight-6 template with $d_X(u), d_Z(u) \in \{2, 3\}$. Let $b_1(X) = \mathrm{rank}_{\mathbb{Z}} H_1(X;\mathbb{Z})$ and $b_2(X) = \mathrm{rank}_{\mathbb{Z}} H_2(X;\mathbb{Z})$ (the number of independent linear syzygies among the $F$ square equations). Then:
$$\boxed{b_1(X) - b_2(X) = 1 - J + \frac{7s - n_{22}}{2}.}$$

**Proof.** By the Euler–Poincaré formula for the 2-dimensional CW complex $X$ with $b_0(X) = 1$,
$$1 - b_1(X) + b_2(X) = \chi(X) = V - E + F.$$
Substituting $V = 4J + s$, $E = 12J$, and $F = 9J - \frac{9s - n_{22}}{2}$ from Lemma 1(4):
$$b_1(X) - b_2(X) = 1 - V + E - F = 1 - (4J + s) + 12J - 9J + \frac{9s - n_{22}}{2} = 1 - J + \frac{7s - n_{22}}{2}. \qquad \square$$

**Corollary 2.1 (Weak-Qubit Tax on $b_1$).** At fixed $(J, s)$ and fixed syzygy rank $b_2(X)$, introducing two $(2,2)$ weak qubits ($\Delta n_{22} = +2$) increases the square count by $\Delta F = +1$ and strictly decreases the free cocycle dimension by $\Delta b_1 = -1$. This is directly witnessed by our two $8\times 18$ templates in Section 3: `f8x18_a` ($n_{22} = 0, F = 63, b_2 = 5 \implies b_1 = 5$) versus `f8x18_b` ($n_{22} = 2, F = 64, b_2 = 5 \implies b_1 = 4$).

---

### Computational & Census Results (Obstructions on `4×9`, `5×11`, and Structural Constraints on `5×12` / `6×14`)

1. **Computational Exhaustion on $4\times 9$ ($J = 4, L = 9, s = 1$, `analyze_forest_topology.py`):**
   - By Lemma 1(1,4), $c_2 = 3$, $c_3 = 6$, and $n_{22} \in \{1, 3\}$ (forced odd: at least one $(2,2)$ weak qubit).
   - For an acyclic forest on $J = 4$ vertices with $c_2 = 3$ edges, $G_2$ must be a spanning tree: either the path $P_4$ or the star $K_{1,3}$. Each degree-3 column omits exactly one row, and row $r$ omits $\deg_{G_2}(r)$ degree-3 columns, uniquely fixing $B_X$ up to column permutation into **exactly 2 isomorphism classes** ($P_4$ and $K_{1,3}$).
   - Exhaustive pure-Python enumeration of weight-6 vectors in $\ker_{\mathbb{F}_2}(B_X)$ (`campaigns/qldpc-w6/oracle/analyze_forest_topology.py`) finds:
     - $K_{1,3}$ admits **0** orthogonal acyclic-forest $Z$-matrices.
     - $P_4$ admits **4** orthogonal acyclic-forest $Z$-matrices, forming a **single orbit** under $\mathrm{Aut}(P_4) \cong \mathbb{Z}_2 \times \mathbb{Z}_2$. Thus there is a **unique** $4\times 9$ acyclic-forest CSS base template up to isomorphism, with $n_{22} = 1$, $V = 17$, $E = 48$, $F = 32$, and $b_1 - b_2 = 0$.
   - Exhaustive backtracking over all local-girth-rule pairings on this unique $4\times 9$ template finds **1,780 pairings**, with $b_1$ distribution $\{0: 1371,\; 1: 393,\; 2: 16\}$ and strict `forced_4cyc = 0` distribution $\{1: 16,\; 2: 4\}$. By the Universal Coefficient Theorem, $\mathrm{rank}_{\mathbb{Z}} H^1(X;\mathbb{Z}) \le \dim_{\mathbb{F}_p} H^1(X;\mathbb{F}_p) \le 2$ for every pairing. This computational check reproduces T. Keller's exhaustive census finding (`notes/294-42-11.md`, Dead ends). Moreover, its base 6-cycle density is $116 / 9 = 12.89$ per column.

2. **T. Keller's Exhaustive Census & Euler–Betti Balance on $5\times 11$ ($J = 5, L = 11, s = 1$):**
   - By Lemma 1(4), $n_{22} \in \{1, 3\}$ (at least one $(2,2)$ weak qubit).
   - By Lemma 2, the Euler–Betti balance becomes **strictly negative**:
     $$b_1(X) - b_2(X) = 1 - 5 + \frac{7 - n_{22}}{2} = \begin{cases} -1 & (n_{22} = 1,\; F = 41 > E - V + 1 = 40), \\ -2 & (n_{22} = 3,\; F = 42 > E - V + 1 = 40). \end{cases}$$
   - The pairing linear system has strictly more square constraints than 1-skeleton cycles ($F > E - V + 1$). Achieving $b_1 \ge 3$ would require $b_2 \ge 4$ independent 2-cycles without forcing any 4-cycle. **T. Keller's exhaustive census** (`notes/294-42-11.md`, `notes/518-74-14.md`, `notes/742-106-15.md`) established that **zero** girth-rule $5\times 11$ forest pairings attain $b_1 \ge 3$ (the best $b_1 = 2$ lift screened at $n = 660, k = 64, d \le 13$). Our explicit specimen `f5x11_tor` illustrates both failure modes simultaneously: $b_1 = 1$, $n_{22} = 1$, $\mathbb{Z}/2\mathbb{Z}$ SNF torsion (`torsion = [2]`), and high base 6-cycle density $136 / 11 = 12.36$ per column.

3. **Structural Constraints on $5\times 12$ and $6\times 14$ at $s = 2$:**
   - **$5\times 12$ ($J = 5, s = 2$):** Lemma 1(2,3) forces $n_{33} = n_{22}$ (so $n_{22} = 0$ leaves **zero** $(3,3)$ anchor qubits, `0/6/6/0/0`) and $\beta_1(G_2) \ge 6 - 5 + 1 = 2$ (at least two independent degree-2 cycles per side).
   - **$6\times 14$ ($J = 6, s = 2$, Keller's `294`/`518`/`742`):** Lemma 1(3) gives $c_2 = 6 = J$, so $G_2$ **cannot be acyclic** ($\beta_1(G_2) \ge 1$: unicyclic degree-2 subgraph on both sides). Furthermore, all four of Keller's $6\times 14$ templates carry $n_{22} = 2$ weak $(2,2)$ qubits, and `keller_294`/`keller_518` exhibit weight-2 base-complex logicals (`base_d = (2, 2)`).

---

### Lemma 4 (Minimal Acyclic Zero-`(2,2)` Shapes at $s = 2$: `7×16` vs. `8×18` Degree Equipartition — Lean-Verified)
Among all balanced $J \times L$ weight-6 pair-partition templates with column degrees in $\{2, 3\}$ and rate surplus $s = 2$ ($k/\ell = 2$):
1. **Minimal Acyclic + Zero `(2,2)` Shape ($7\times 16$):** By Lemma 1(3,4), $J = 7$ ($7\times 16$) is the minimal shape permitting both $n_{22} = 0$ and an acyclic $G_2$ (a spanning tree on 7 vertices), with $n_{23} = n_{32} = 6$ and $n_{33} = 4$ (`t7x16_a`, `t7x16_b`, $b_1 = 4$). Empirically across our 115-lift scaling sweep (`receipts/scaling_family_table.json`) and $d = 16$ lifts, `t7x16_b` outperforms `f8x18_a` on both $kd^2/n$ (`28.12` vs `25.00` at $d = 15$, and `32.00` vs `28.44` at $d = 16$, all Tier T2) and lifted 6-cycle density (`0.875` vs `1.222` per qubit).
2. **Minimal $1:1:1$ Degree-Equipartitioned Acyclic Shape ($8\times 18$):** **$J = 8$ ($8\times 18$)** is the minimal shape additionally achieving exact $1:1:1$ degree equipartition $(n_{23}, n_{32}, n_{33}) = (6, 6, 6)$ with $n_{22} = 0$ and zero degree-4 hubs, because $n_{33} = 2J - 5s = 6 \iff 2J = 16 \iff J = 8$.
3. On $8\times 18$ with $n_{22} = 0$, $G_2$ is a **2-component acyclic forest** ($c_2 = 6 = J - 2$, $\beta_1(G_2^{(X)}) = \beta_1(G_2^{(Z)}) = 0$), eliminating degree-2 cycle holonomy words.
4. By Lemma 2, $b_1(X) - b_2(X) = 1 - 8 + 7 = 0$ (exact square/cycle balance: $F = 63 = E - V + 1$). Our specimen `f8x18_a` realizes **unimodular (zero-torsion) $b_1 = b_2 = 5$** with `forced_4cyc = 0` and `base_d = (3, 3)`, cutting base 6-cycle density to $139/18 = 7.72$ per column (`40.1%` lower than $4\times 9$'s $12.89$ and `37.5%` lower than $5\times 11$'s $12.36$).

Neither `7×16` nor `8×18` is claimed to be globally optimal over all pair-partition shapes: `t7x16_b` achieves higher asymptotic $kd^2/n$ and lower $c_6/n$ (`14\ell / 16\ell = 0.875`), while `f8x18_a` reaches distance milestones (`d = 8, 12, 13, 14, 15`) at smaller blocklengths `n` (`90, 216, 252, 342, 378`) and cuts lifted 6-cycles by `33%–66%` compared to the board entries it beats at those blocklengths (`90-10-7.json`, `112-12-8.json`, `224-18-12.json`).

---

## 3. Verified Topological & Homological Invariant Comparison Table

Generated directly by `python3 campaigns/qldpc-w6/oracle/analyze_forest_topology.py`:

| Template | Shape | $s = k/\ell$ | $(V, E, F)$ | $b_1$ | $b_2$ | SNF Torsion | `(2,2)/(2,3)/(3,2)/(3,3)/h4` | $\beta_1(G_2)$ `(X,Z)` | `forced_4cyc` | Base `c6` `(X,Z)` | Base `c6/L` | Forced `c6/ℓ` `(X,Z)` | `base_k` | `base_d` `(X,Z)` |
|---|---|---:|---|---:|---:|---|---|---|---|---:|---|---:|---:|---|
| `f4x9_max` | `4×9` | `1` | `(17, 48, 32)` | `2` | `2` | `[]` | `1 / 2 / 2 / 4 / 0` | `(0, 0)` | `0` | `(116, 116)` | `12.89` | `(4, 9)` | `1` | `(3, 3)` |
| `f5x11_tor` | `5×11` | `1` | `(21, 60, 41)` | `1` | `2` | `[2]` | `1 / 2 / 2 / 6 / 0` | `(0, 0)` | `0` | `(136, 136)` | `12.36` | `(11, 13)` | `1` | `(3, 3)` |
| `5x12_b4` | `5×12` | `2` | `(22, 60, 36)` | `4` | `1` | `[]` | `0 / 6 / 6 / 0 / 0` | `(2, 2)` | `0` | `(102, 102)` | `8.50` | `(8, 8)` | `2` | `(3, 3)` |
| `keller_294` | `6×14` | `2` | `(26, 72, 46)` | `3` | `2` | `[]` | `2 / 4 / 4 / 4 / 0` | `(1, 1)` | `0` | `(88, 88)` | `6.29` | `(5, 5)` | `2` | `(2, 2)` |
| `keller_518` | `6×14` | `2` | `(26, 72, 46)` | `3` | `2` | `[]` | `2 / 4 / 4 / 4 / 0` | `(1, 1)` | `0` | `(118, 118)` | `8.43` | `(8, 8)` | `2` | `(2, 2)` |
| `keller_742` | `6×14` | `2` | `(26, 72, 46)` | `4` | `3` | `[]` | `2 / 4 / 4 / 4 / 0` | `(1, 1)` | `0` | `(117, 117)` | `8.36` | `(6, 6)` | `2` | `(3, 3)` |
| `t7x16_a` | `7×16` | `2` | `(30, 84, 54)` | `4` | `3` | `[]` | `0 / 6 / 6 / 4 / 0` | `(0, 0)` | `0` | `(121, 121)` | `7.56` | `(8, 8)` | `2` | `(3, 3)` |
| `t7x16_b` | `7×16` | `2` | `(30, 84, 54)` | `4` | `3` | `[]` | `0 / 6 / 6 / 4 / 0` | `(0, 0)` | `0` | `(134, 134)` | `8.38` | `(7, 7)` | `2` | `(3, 3)` |
| **`f8x18_a`** | **`8×18`** | **`2`** | **`(34, 96, 63)`** | **`5`** | **`5`** | **`[]`** | **`0 / 6 / 6 / 6 / 0`** | **`(0, 0)`** | **`0`** | **`(139, 139)`** | **`7.72`** | **`(11, 11)`** | **`2`** | **`(3, 3)`** |
| `f8x18_b` | `8×18` | `2` | `(34, 96, 64)` | `4` | `5` | `[]` | `2 / 4 / 4 / 8 / 0` | `(0, 0)` | `0` | `(128, 128)` | `7.11` | `(8, 8)` | `2` | `(3, 3)` |

Exhaustive $4\times 9$ computational receipt: `EXHAUSTIVE_4X9_FOREST_OBSTRUCTION: {'total_local_girth': 1780, 'max_b1': 2, 'b1_ge_3': 0}`.
