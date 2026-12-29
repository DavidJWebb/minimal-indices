# Minimal indices and truth-table reducibility

An AI-generated Lean 4 formalization of *On Meyer’s Minimal Indices Question*.

[Main theorems](MinimalIndices/Main.lean) · [Further properties](#further-properties) · [Build and import](#build-and-import) · [Proof outline](#proof-outline) · [File guide](#file-guide) · [Dependencies and credits](#dependencies-and-credits) · [License](#license)

## Meyer’s question

In a numbering $\varphi$ of the partial computable functions, an index $e$ is **minimal** if no earlier program computes the same partial function. Equality here means having the same domain and agreeing on every input in it.

$$
e \in \mathrm{MIN}_{\varphi} \quad\Longleftrightarrow\quad \varphi_j \ne \varphi_e \text{ for every } j < e.
$$

A numbering $\varphi$ is **acceptable** if the map $(e,x)\mapsto\varphi_e(x)$ is partial computable and every computable numbering $\psi$ admits a computable translation $t$ with $\varphi_{t(e)}=\psi_e$ for all $e$.

In his [1972 paper](https://doi.org/10.1016/S0019-9958(72)90592-X), Albert R. Meyer proved that for every acceptable numbering, $\mathrm{MIN}_\varphi$ is Turing equivalent to $K'$, the jump of the halting problem $K$. He asked whether **truth-table equivalence** also holds for every acceptable numbering.

## Results

**Theorem 3.1 answers Meyer’s question negatively.** There is an acceptable numbering $\varphi$ for which $M=\mathrm{MIN}_\varphi$ satisfies

$$
K\nleq_{\mathrm{tt}}M
\qquad\text{and}\qquad
M\equiv_{\mathrm{wtt}}K'.
$$

The distinction lies in what happens on incorrect oracle answers. To decide whether $x\in K'$, we can compute a bound $u(x)$, read the first $u(x)$ bits of $M$ and run a decoder that halts on this prefix. This is a **weak truth-table** (wtt) reduction. A **truth-table** (tt) decoder must halt on every possible answer string. Under that requirement, $M$ cannot compute even $K$.

**Corollary 3.9** describes the same $M$ more precisely.

$$
M\perp_{\mathrm{tt}}K,\qquad
M<_{\mathrm{tt}}K',\qquad
M\oplus K\equiv_{\mathrm{tt}}K'.
$$

Thus $M$ and $K$ are tt-incomparable, yet together they compute $K'$ by a truth table. The formalization also proves Kinber’s existence result by constructing an acceptable numbering $\psi$ with $`\mathrm{MIN}_\psi\equiv_{\mathrm{tt}}K'`$. Hence the tt-degree of the minimal indices depends on the choice of acceptable numbering.

| Result | Lean declaration in the `MinimalIndices` namespace |
| --- | --- |
| Theorem 3.1 | [`exists_acceptable_tt_incomplete`](MinimalIndices/Main.lean) |
| The specific numbering and its degrees | [`Construction.φ` and `Construction.φ_degrees`](MinimalIndices/Main.lean) |
| Corollary 3.9 | [`corollary_3_9`](MinimalIndices/Main.lean) |
| Kinber’s example | [`exists_acceptable_tt_complete`](MinimalIndices/Background.lean) |
| Distinct tt-degrees of minimal index sets | [`exists_two_tt_degrees`](MinimalIndices/Main.lean) |

## Further properties

**The arXiv version of the paper does not include the following two theorems, nor their corollary.** They concern the same `Construction.φ` as Theorem 3.1, and were discovered in the course of preparing the manuscript for submission.

- **Immunity.** $M$ is $\Pi^0_1$-immune. It is infinite, and every co-c.e. subset of $M$ is finite.
- **Density.** $M$ has lower asymptotic density zero. In fact, for arbitrarily large $m$, the entire interval $[m,2^m)$ is disjoint from $M$.

It follows that $\varphi$ **cannot be a Kolmogorov numbering**. In such a numbering every computable numbering has a linearly bounded computable translation. Translating just the constant functions gives a positive lower bound on the proportion of minimal indices in all sufficiently long initial segments, as in [Teutsch and Zimand, Lemma 3.2](https://doi.org/10.1145/2799561).

| Result | Lean declaration in the `MinimalIndices` namespace |
| --- | --- |
| The requirements that act form a c.e. 1-complete set | [`Action.ce_R` and `Action.R_complete`](MinimalIndices/Immunity.lean) |
| Immunity of the prefix set $S(R)$ | [`Action.R_prefix_immune`](MinimalIndices/Immunity.lean) |
| Immunity of the minimal indices in both projects’ definitions | [`Construction.φ_MIN_pi01Immune` and `Construction.φ_MIN_tour`](MinimalIndices/Immunity.lean) |
| Exponential gaps and zero lower density | [`Construction.φ_MIN_gaps` and `Construction.φ_MIN_lowerDensity`](MinimalIndices/Density.lean) |
| Positive lower density for Kolmogorov numberings | [`Kolmogorov.positive_lowerDensity`](MinimalIndices/Density.lean) |
| The constructed numbering is not Kolmogorov | [`Construction.φ_not_kolmogorov`](MinimalIndices/Density.lean) |

## Build and import

Install [Elan](https://github.com/leanprover/elan) and Git. The [toolchain](lean-toolchain) pins Lean 4.36.0. To build from a fresh checkout, run

```sh
git clone https://github.com/DavidJWebb/minimal-indices.git
cd minimal-indices
lake exe cache get
lake build
```

The first Lake command fetches the Mathlib cache. The second builds the project, including the imported parts of the Tour. The first checkout of the Tour’s dependencies is large. To build just the original theorems, use `lake build MinimalIndices.Main`.

To inspect the statements and their axioms, put the following in `Check.lean` at the project root and run `lake env lean Check.lean`.

```lean
import MinimalIndices

open MinimalIndices

#check exists_acceptable_tt_incomplete
#check Construction.φ_acceptable
#check Construction.φ_diagonal
#check Construction.φ_recovery
#check corollary_3_9
#check exists_two_tt_degrees
#check Construction.φ_MIN_pi01Immune
#check Construction.φ_MIN_tour
#check Construction.φ_MIN_lowerDensity
#check Construction.φ_not_kolmogorov

#print axioms exists_acceptable_tt_incomplete
#print axioms corollary_3_9
#print axioms Construction.φ_MIN_pi01Immune
#print axioms Construction.φ_MIN_lowerDensity
#print axioms Construction.φ_not_kolmogorov
```

All five results inspected with `#print axioms` depend only on `propext`, `Classical.choice` and `Quot.sound`. The definition of `Construction.φ` uses choice to name the numbering determined by the enumerated graph. The proof of `Construction.φ_acceptable` includes its uniform partial computability.

[MinimalIndices.lean](MinimalIndices.lean) imports `MinimalIndices.Density`, which imports `MinimalIndices.LowerDensity` and `MinimalIndices.Immunity`. The latter imports the original `MinimalIndices.Main` and the interface to the Tour in `MinimalIndices.Dekker`. Like the Tour, the full project uses ordinary `import` syntax. Files that begin with `module` can still import `MinimalIndices.Main` for the original results. For a smaller import, use `import MinimalIndices.Background` for the background theorems, `import MinimalIndices.Reductions` for tt and wtt reducibility, or `import MinimalIndices.Numbering` for the basic computability definitions.

## Proof outline

Fix an acceptable reference numbering $\theta$ and let $W_e$ be the domain of $\theta_e$. Then $e\in K$ if and only if $\theta_e(e)$ halts, and $e\in\mathrm{FIN}$ if and only if $W_e$ is finite. These sets stay fixed as $\varphi$ varies.

[Schaefer’s criterion](https://doi.org/10.1007/s001530050112), formalized as [`schaefer`](MinimalIndices/Background.lean), explains the strategy. For the minimal indices $M$ of a computable numbering,

$$
M\equiv_{\mathrm{tt}}K'
\quad\Longleftrightarrow\quad
K\leq_{\mathrm{tt}}M\ \text{ and }\ K'\leq_{\mathrm{wtt}}M.
$$

The construction prevents the first reduction on the right while ensuring the second.

1. **Control the shape of $M$.** Partition $[2,\infty)$ into computable intervals $I_n=[p_n,p_{n+1})$. In each interval the construction chooses a triple $a<b<c$ and may move it strictly to the left at most $2n+2$ times. For the final triple, $M\cap I_n$ must be either $[a,b)$ or $[a,c)$. Both patterns have their first 1 at $a$ and differ at $b$.
2. **Diagonalize against both shapes at once.** For each partial computable table producer $e$, wait for its tables on $p_e+1$ fresh inputs. Every total producer eventually supplies them. At the first stage $s\geq e$ when all their queries lie below $p_{s+1}$, apply finite Ramsey successively from $I_s$ back to $I_e$. In each interval retain a set of endpoints on which the two shapes give identical table outputs. The remaining $p_e$ oracle bits yield at most $2^{p_e}$ of the $2^{p_e+1}$ possible output vectors. Choose a missing vector as the bits of a computably enumerable (c.e.) set $D$ on those inputs. The same $D$ satisfies $D\nleq_{\mathrm{tt}}B$ for every oracle $B$ with the permitted shapes. Since $D\leq_m K$, this gives $K\nleq_{\mathrm{tt}}M$.
3. **Realize the shapes.** In $I_{2m}$ the last index and every middle index ever chosen copy $\theta_m$. This gives the computable translation $m\mapsto p_{2m+1}-1$ witnessing acceptability. In $I_{2m+1}$, the programs at indices in $[b,c)$ compute restrictions of $\varphi_a$ that grow with $W_m$. They coincide with $\varphi_a$ exactly when $W_m$ is infinite. Consequently, $b\in M\iff m\in\mathrm{FIN}$.
4. **Decode $\mathrm{FIN}$.** Read $M$ below $p_{2m+2}$. The first 1 in the odd interval identifies $a$. Since every replacement moves left, $a$ uniquely identifies a triple in the computable history. Search for it and return the bit already read at $b$. The search needs no settling-time bound and may diverge on a false prefix. This yields $\mathrm{FIN}\leq_{\mathrm{wtt}}M$. The background results $M\leq_m\mathrm{FIN}\equiv_m K'$ finish the proof.

### Why the same construction gives immunity and sparsity

The set $R$ of requirements that act is c.e. and 1-complete. By [Corollary 4.6 of *A Tour of $\Pi^0_1$-Immunity*](https://github.com/DavidJWebb/Pi01-Tour/blob/b25e54a59b03e65a7d59a9cc6bd6de30d9dbb6e1/Pi01Tour/Representatives.lean#L139), some c.e. set $A$ has a $\Pi^0_1$-immune set of prefixes $S(A)$. Since $A\leq_1 R$, [Corollary 4.9](https://github.com/DavidJWebb/Pi01-Tour/blob/b25e54a59b03e65a7d59a9cc6bd6de30d9dbb6e1/Pi01Tour/WeakTruthTable.lean#L69) gives the same property for $S(R)$.

Suppose the complement of $W_e$ is contained in $M$. For each $n$, wait for a stage $s(n)\geq n$ by whose end every point in $I_n$ to the left of the current triple has entered $W_e$. This search succeeds because the triple stabilizes and its final left endpoint is the first member of $M$ in $I_n$.

Guess the first $n$ bits of $R$ using the requirements that have acted by the end of stage $s(n)$. If the guess is wrong, some requirement of index below $n$ acts later. Its action moves the triple entirely into the part of $I_n$ already covered by $W_e$. Thus every interval meeting the complement of $W_e$ gives a correct guess. The [correct guesses](https://github.com/DavidJWebb/Pi01-Tour/blob/b25e54a59b03e65a7d59a9cc6bd6de30d9dbb6e1/Pi01Tour/Robinson.lean#L102) form a co-c.e. subset of $S(R)$, so only finitely many intervals can meet that complement.

The sequence $2^{p_n}$ has computable tail ranges. Immunity forces $M$ to miss arbitrarily late terms. Since $p_{n+1}>2^{2^{p_n}}$ and $M$ forms a single block in $I_n$, either $[p_n,2^{p_n})$ or $[2^{p_n},2^{2^{p_n}})$ must then be empty of minimal indices. At the right endpoint of such a gap the proportion of minimal indices is at most $m/2^m$, where $m$ is the left endpoint.

## File guide

For the main argument, start with [Main.lean](MinimalIndices/Main.lean). The key intermediate results are [`Schedule.schedule`](MinimalIndices/Injury.lean), [`Construction.realization`](MinimalIndices/Columns.lean) and [`wtt_of_oddCoding`](MinimalIndices/Recovery.lean).

The tables list the modules in dependency order. The middle column gives the direct imports within this project, omitting the `MinimalIndices.` prefix.

### Background and finite combinatorics

| File | Local imports | Contents |
| --- | --- | --- |
| [Enumeration.lean](MinimalIndices/Enumeration.lean) | None | Finite stages of c.e. sets and uniform searches over stages. |
| [Numbering.lean](MinimalIndices/Numbering.lean) | `Enumeration` | Numberings, acceptability, minimal indices, the reference programs and finite stages. |
| [Lists.lean](MinimalIndices/Lists.lean) | None | Computable list maps and filters with an extra parameter. |
| [Agreement.lean](MinimalIndices/Agreement.lean) | `Numbering`, `Lists` | Lemma 3.3 constructs $V_e$ uniformly from a graph enumeration, with $V_e$ finite exactly when $e$ is minimal. This gives $\mathrm{MIN}_\varphi\leq_1\mathrm{FIN}$. |
| [Jump.lean](MinimalIndices/Jump.lean) | `Agreement` | Relative enumerability, jump strictness and $\mathrm{FIN}\equiv_m K'$. |
| [Reductions.lean](MinimalIndices/Reductions.lean) | `Jump` | Truth tables, bounded oracle use, equivalent machine formulations, composition and joins. |
| [Meyer.lean](MinimalIndices/Meyer.lean) | `Reductions` | Meyer’s reduction $K\leq_{\mathrm{wtt}}\mathrm{MIN}_\varphi$ and its behavior on the empty and full oracles. |
| [Positive.lean](MinimalIndices/Positive.lean) | `Reductions` | An acceptable numbering whose minimal indices are tt-equivalent to $K'$. |
| [Ramsey.lean](MinimalIndices/Ramsey.lean) | None | Finite Ramsey theorem for pairs with an explicit multicolor bound. |
| [Coloring.lean](MinimalIndices/Coloring.lean) | `Enumeration`, `Ramsey`, `Lists` | Effective search for a largest homogeneous subset. |
| [Background.lean](MinimalIndices/Background.lean) | `Meyer`, `Positive`, `Coloring` | Schaefer’s criterion, Kinber’s existence theorem and the final deductions from the reduction hypotheses. |

### The priority construction

| File | Local imports | Contents |
| --- | --- | --- |
| [Triples.lean](MinimalIndices/Triples.lean) | `Background` | Intervals, permitted shapes, odd coding and stabilization under leftward movement. |
| [Recovery.lean](MinimalIndices/Recovery.lean) | `Triples` | The partial decoder for $\mathrm{FIN}$ and its computable use bound. |
| [Tables.lean](MinimalIndices/Tables.lean) | `Triples` | Color pairs by induced truth tables and find an omitted output vector. |
| [Endpoints.lean](MinimalIndices/Endpoints.lean) | `Tables` | Compute interval sizes and prove enough endpoints survive each change. |
| [Action.lean](MinimalIndices/Action.lean) | `Endpoints` | Process the affected intervals from right to left, preserving the table on every allowed continuation. |
| [Diagonal.lean](MinimalIndices/Diagonal.lean) | `Action`, `Recovery` | Detect the first stage when a batch of tables is ready and enumerate $D$ on disjoint batches. |
| [Schedule.lean](MinimalIndices/Schedule.lean) | `Diagonal` | Compute the history of all choices, including those replaced within a stage. |
| [Injury.lean](MinimalIndices/Injury.lean) | `Schedule` | Bound changes in $I_n$ by $2n+2$, avoid recorded columns and prove diagonalization for every permitted shape. |

### The numbering and the main theorems

| File | Local imports | Contents |
| --- | --- | --- |
| [Graph.lean](MinimalIndices/Graph.lean) | `Injury` | Enumerate the graph using the complete list of earlier snapshots. |
| [Limit.lean](MinimalIndices/Limit.lean) | `Graph` | Identify the limit of each row and prove single-valuedness and acceptability. |
| [Columns.lean](MinimalIndices/Columns.lean) | `Limit` | Prove the last-triple lemma, the shape of the minimal indices and the coding law in odd intervals. |
| [Main.lean](MinimalIndices/Main.lean) | `Columns` | Name the witness and derive Theorem 3.1, Corollary 3.9 and the existence of two tt-degrees. |
| [Dekker.lean](MinimalIndices/Dekker.lean) | `Reductions` | Relate the two definitions of immunity and the two representations of prefixes. Apply the Tour’s Corollaries 4.6 and 4.9. |
| [Immunity.lean](MinimalIndices/Immunity.lean) | `Main`, `Dekker` | Prove 1-completeness of $R$ and use the correct guesses about $R$ to prove $\Pi^0_1$-immunity of $M$. |
| [LowerDensity.lean](MinimalIndices/LowerDensity.lean) | None | Define lower density and prove that arbitrarily late exponential gaps force zero lower density. |
| [Density.lean](MinimalIndices/Density.lean) | `Immunity`, `LowerDensity` | Prove the gap and lower-density theorems, then exclude Kolmogorov numberings. |

### How Lean handles stages

The schedule records every change of triple. In an even interval, a middle index chosen and replaced within a single stage still copies $\theta_m$ permanently. Lemma 3.3 lets the construction make the rest of $[b,c)$ agree with $b$ on minimality by extending the corresponding rows as $V_b$ grows.

Stage $s$ considers graph entries $(x,y,v)$ of code at most $s$. To compute $V_{b,s}$, it uses only snapshots through stage $s-1$. The proofs of `G_copy` and `G_ordinary` in [Limit.lean](MinimalIndices/Limit.lean) identify the limit rows under this timing convention. The Ramsey bounds are symbolic because even the first interval is too large for practical evaluation.

## Dependencies and credits

The [Lake configuration](lakefile.toml) declares three direct dependencies. The [manifest](lake-manifest.json) records the exact revisions of these packages and their transitive dependencies. This branch uses Lean and Mathlib 4.36.0 to match the Tour. The separate `palomar` branch retains the original Lean 4.37.0 environment.

- [**Mathlib 4.36.0**](https://github.com/leanprover-community/mathlib4/tree/v4.36.0/Mathlib/Computability) supplies partial recursive functions, program codes, bounded evaluation, and one-one and many-one reducibility. It also supplies the combinatorics for the Ramsey argument, the limit inferior and the estimate that $m/2^m$ tends to zero. The reference numbering $\theta$ uses `Nat.Partrec.Code.eval`. A c.e. set `A` is represented by `CE A`, an abbreviation for `REPred (· ∈ A)`.
- [**lattice-initial-segments**](https://github.com/bjoernkjoshanssen/lattice-initial-segments/tree/5c0ad2b26b9aeea24294c306ea1deca6c29ffc05) by Bjørn Kjos-Hanssen is pinned to `5c0ad2b`. `Lists` imports `LatticeInitialSegments.Projection` for computable list operations. `Jump` imports `LatticeInitialSegments.TotalityDegree` for the oracle machinery, the relative Post theorem and completeness of non-totality.
- [**Pi01-Tour**](https://github.com/DavidJWebb/Pi01-Tour/tree/b25e54a59b03e65a7d59a9cc6bd6de30d9dbb6e1) by David J. Webb is pinned to `b25e54a`. The import `Pi01Tour.Representatives` supplies the results on Dekker sets. [Dekker.lean](MinimalIndices/Dekker.lean) proves `pi01Immune_iff_tour` and `bits_eq_oraclePrefix`, so results about co-c.e. subsets and finite bit strings can be used in either project’s notation.

[Reductions.lean](MinimalIndices/Reductions.lean) defines `≤ᵗᵗ` and `≤ʷᵗᵗ` on `Set ℕ` using finite Boolean prefixes. At the interface with `LatticeInitialSegments`, `χ A` converts a set to its characteristic sequence. Since `LIS.Post.jump` returns 0 for a positive answer, `jump` uses the predicate `LIS.Post.Halt` directly. The theorems `tt_iff_total_functional` and `wtt_iff_bounded_machine` relate the prefix decoders to oracle computations.

<details>
<summary>Direct external imports by file</summary>

| File | Imported modules |
| --- | --- |
| [Coloring.lean](MinimalIndices/Coloring.lean) | `Mathlib.Data.Finset.Dedup` |
| [Dekker.lean](MinimalIndices/Dekker.lean) | `Pi01Tour.Representatives` |
| [Enumeration.lean](MinimalIndices/Enumeration.lean) | `Mathlib.Computability.Halting` |
| [Jump.lean](MinimalIndices/Jump.lean) | `Mathlib.Data.Set.BoolIndicator`<br>`LatticeInitialSegments.TotalityDegree` |
| [Lists.lean](MinimalIndices/Lists.lean) | `LatticeInitialSegments.Projection` |
| [LowerDensity.lean](MinimalIndices/LowerDensity.lean) | `Mathlib.Analysis.SpecificLimits.Normed`<br>`Mathlib.Topology.Algebra.Order.LiminfLimsup` |
| [Numbering.lean](MinimalIndices/Numbering.lean) | `Mathlib.Computability.Reduce`<br>`Mathlib.Data.Finset.Card`<br>`Mathlib.Data.Finset.Dedup`<br>`Mathlib.Data.Set.Finite.Basic` |
| [Ramsey.lean](MinimalIndices/Ramsey.lean) | `Mathlib.Combinatorics.Pigeonhole`<br>`Mathlib.Data.Finset.Max`<br>`Mathlib.Data.Fintype.BigOperators` |

</details>

### Adapted proofs and related projects

These sources do not require additional Lake packages.

- Alexey Milovanov’s [Approximation.lean](https://github.com/AlexeyMilovanov/ComputabilityTheory/blob/ab8a46f160f48a8591db29cf22a39b00f020b72e/ComputabilityTheory/Enumeration/Approximation.lean) and [Stage.lean](https://github.com/AlexeyMilovanov/ComputabilityTheory/blob/ab8a46f160f48a8591db29cf22a39b00f020b72e/ComputabilityTheory/Enumeration/Stage.lean) supply the finite-stage proofs adapted in [Enumeration.lean](MinimalIndices/Enumeration.lean) under [Apache 2.0](LICENSES/Apache-2.0.txt). The adaptation uses lists and handles uniformly computable families. See also the [upstream attribution notices](https://github.com/AlexeyMilovanov/ComputabilityTheory/blob/ab8a46f160f48a8591db29cf22a39b00f020b72e/NOTICE.md).
- [Liuning Peng’s multicolor Ramsey argument](https://gist.github.com/Magicalliuning/ad96f8b7fd123b312ef1cfec2d915420/dc4a68fcb94c1be1d2d5a65c25dcb08894fd7910) is adapted in [Ramsey.lean](MinimalIndices/Ramsey.lean) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The specialization to natural-number vertices retains the bound $c^{c(k-1)}$.
- [Webb’s formalization of c.e. sets](https://github.com/DavidJWebb/Formalization_of_Computability/blob/bacd1e88061a4930e7c06862a980cd356cb86805/FormalizationOfComputability/Phi.lean) and [Kjos-Hanssen’s tt-auto](https://github.com/bjoernkjoshanssen/tt-auto/tree/968b04527849fc6e2e3b055f53733b6c06ae7fdb/RequestProject/TT) informed the indexing and join arguments.

## License

The [Apache License 2.0](LICENSE) applies to this project, including the code adapted from Alexey Milovanov in [Enumeration.lean](MinimalIndices/Enumeration.lean).

The one exception is [Ramsey.lean](MinimalIndices/Ramsey.lean), which adapts Liuning Peng’s proof. The entire file is licensed under [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt).

## Formalization status

<details>
<summary>All 21 original proof obligations, both additional theorems and their corollary are complete</summary>

- **Unwritten** means the target theorem has no Lean statement yet.
- **Stated** means the target is stated and at least one proof it needs still uses `sorry`.
- **Complete** means the stated result and the proofs it depends on are free of `sorry`.

| Paper | Proof obligation | Status | Lean source |
| --- | --- | --- | --- |
| §§1–2 | Numberings, acceptability, uniform c.e. families and finite stages | Complete | [Numbering](MinimalIndices/Numbering.lean), [Enumeration](MinimalIndices/Enumeration.lean) |
| §2 | Truth tables, bounded use, oracle machines, composition and joins | Complete | [Reductions](MinimalIndices/Reductions.lean) |
| §2 | The jump, relative Post theorem and $\mathrm{FIN}\equiv_m K'$ | Complete | [Jump](MinimalIndices/Jump.lean) |
| §2 | Schaefer’s criterion and Kinber’s positive example | Complete | [Background](MinimalIndices/Background.lean), [Positive](MinimalIndices/Positive.lean) |
| §2.1 | Meyer’s reduction and its behavior on the empty and full oracles | Complete | [Meyer](MinimalIndices/Meyer.lean) |
| Appendix, Lemma 3.3 | Uniform $V_e$, initial segments and $\mathrm{MIN}_\varphi\leq_1\mathrm{FIN}$ | Complete | [Agreement](MinimalIndices/Agreement.lean) |
| §3.1 | Finite Ramsey bound for pairs and effective choice of a largest homogeneous set | Complete | [Ramsey](MinimalIndices/Ramsey.lean), [Coloring](MinimalIndices/Coloring.lean) |
| §3.1 | Color pairs by induced tables and exclude an output vector | Complete | [Tables](MinimalIndices/Tables.lean) |
| §3.2 | Column functions, reserved copies and the final triple | Complete | [Limit](MinimalIndices/Limit.lean), [Columns](MinimalIndices/Columns.lean) |
| §3.3 | Endpoint bounds, remaining reserve and the descending pass | Complete | [Endpoints](MinimalIndices/Endpoints.lean), [Action](MinimalIndices/Action.lean) |
| §§3.3–3.4 | Wait for tables, act once and enumerate $D$ on disjoint inputs | Complete | [Diagonal](MinimalIndices/Diagonal.lean) |
| §3.4, steps 1–3 | Computable history, recorded columns and former middle indices | Complete | [Schedule](MinimalIndices/Schedule.lean) |
| §3.4, step 4 | Graph enumeration from earlier snapshots | Complete | [Graph](MinimalIndices/Graph.lean) |
| §3.5 | At most $2n+2$ changes, stabilization, avoidance and persistence | Complete | [Triples](MinimalIndices/Triples.lean), [Injury](MinimalIndices/Injury.lean) |
| §3.5 | One c.e. set $D$ defeating every oracle with an allowed shape | Complete | [Diagonal](MinimalIndices/Diagonal.lean), [Injury](MinimalIndices/Injury.lean) |
| §3.5 | Consistency, acceptability, shape and odd coding for the numbering | Complete | [Limit](MinimalIndices/Limit.lean), [Columns](MinimalIndices/Columns.lean) |
| §3.5 | Recover $\mathrm{FIN}$ from the history, shape and odd coding | Complete | [Recovery](MinimalIndices/Recovery.lean) |
| §3.5 | Final deduction from those two properties | Complete | [`conclude_main`](MinimalIndices/Background.lean) |
| Theorem 3.1 | Existence of the required acceptable numbering | Complete | [`exists_acceptable_tt_incomplete`](MinimalIndices/Main.lean) |
| Corollary 3.9 | Three tt-degree conclusions under the reduction hypotheses | Complete | [`tt_consequences`](MinimalIndices/Background.lean) |
| Corollary 3.9 | Apply the conclusions to the numbering of Theorem 3.1 | Complete | [`corollary_3_9`](MinimalIndices/Main.lean) |
| Beyond the arXiv version | $\Pi^0_1$-immunity | Complete | [`φ_MIN_pi01Immune`](MinimalIndices/Immunity.lean) |
| Beyond the arXiv version | Zero lower asymptotic density | Complete | [`φ_MIN_lowerDensity`](MinimalIndices/Density.lean) |
| Beyond the arXiv version | Failure of the Kolmogorov property | Complete | [`φ_not_kolmogorov`](MinimalIndices/Density.lean) |

</details>
