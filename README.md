# Minimal indices

A Lean 4 formalization of David J. Webb’s *On Meyer’s Minimal Indices Question*.

**Theorem 3.1.** There exists an acceptable numbering $\varphi$ whose set of minimal indices $M=\mathrm{MIN}_\varphi$ satisfies

$$
K \nleq_{\mathrm{tt}} M
\qquad\text{and}\qquad
M \equiv_{\mathrm{wtt}} K'.
$$

For this same numbering, Corollary 3.9 gives

$$
M\perp_{\mathrm{tt}} K,\qquad M<_{\mathrm{tt}} K',\qquad
M\oplus K\equiv_{\mathrm{tt}} K'.
$$

[Main.lean](MinimalIndices/Main.lean) exports `exists_acceptable_tt_incomplete` and `corollary_3_9`. The witness is `Construction.φ`. Comparing it with the positive example gives `exists_two_tt_degrees`.

**All sections of the Lean plan are complete.** All 61 results from the background outline have proofs, including the 54 originally marked `sorry`. The scope is the active proof through Corollary 3.9, including the appendix, Meyer’s reduction and the background results. The separate Kolmogorov-numbering questions are outside this plan.

## Progress by section

Each row tracks one proof obligation. Update its status and source link when the corresponding Lean changes.

- **Unwritten** means the target theorem has no Lean statement yet.
- **Stated** means the target is stated and at least one proof it needs still uses `sorry`.
- **Complete** means the stated result and the proofs it depends on are free of `sorry`.

| Paper | Proof obligation | Status | Lean source or next step |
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

## How the proofs fit together

1. **Build the schedule.** The endpoints start at $p_0=2$. The descending pass chooses a largest homogeneous subset in each affected interval. The pools are stored in decreasing order, with the current triple at the head. Each replacement drops these three entries before any further thinning. The proof of the reserve counts the requirements and recorded columns that can still cause changes. The algorithm never queries that count.
2. **Prove diagonalization.** `Schedule.schedule` gives final triples $T$ and one c.e. set $D$ such that $D\nleq_{\mathrm{tt}} B$ for every $B$ with $B\cap I_n=[a_n,b_n)$ or $[a_n,c_n)$ for all $n$. The vector chosen by $R_e$ is outside the final table’s range. Later triples keep all three endpoints in the sets selected by the pass.
3. **Realize the schedule.** In $I_{2m}$ every middle index ever chosen and the reserved last index copy $\theta_m$. This gives the translation $m\mapsto p_{2m+1}-1$. In each interval, ordinary rows between $b$ and $c$ grow into the full column at $a$ exactly when the extension count is unbounded. For even intervals Lemma 3.3 links boundedness to $b\in M$. For odd intervals boundedness gives $b_{2m+1}\in M\iff m\in\mathrm{FIN}$.
4. **Recover FIN.** The decoder uses the prefix below $p_{2m+2}$. Its first 1 in the odd interval identifies the final left endpoint. The decoder searches the computable history for that triple and returns the bit at its middle index. The proof uses no computable settling time. On the empty oracle the search diverges.

## Stages in Lean

Two timing conventions make the finite computations explicit.

- The schedule subdivides each stage into individual actions and column checks. The history includes triples replaced within a stage. Before an interval becomes active its history repeats its initial triple. The graph uses the triple at the end of the stage and remembers all former middle indices.
- At stage $s$ the graph considers triples $(x,y,v)$ of code at most $s$. The list of earlier snapshots supplies the data for $V_{b,s}$ through stage $s-1$. The proofs of `G_copy` and `G_ordinary` show that this enumeration gives exactly the intended rows in the limit.

The Ramsey bounds are symbolic. Even the first interval is too large for direct evaluation. The computability proofs establish uniform procedures without running the construction on concrete inputs.

## Using the library

The project pins Lean and Mathlib to **4.37.0**. With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake exe cache get
lake build
```

The root import exposes the background and construction.

```lean
import MinimalIndices

open MinimalIndices

#check Construction.φ_acceptable
#check Construction.φ_diagonal
#check Construction.φ_recovery
#check exists_acceptable_tt_incomplete
#check corollary_3_9
#print axioms exists_acceptable_tt_incomplete
#print axioms corollary_3_9
#print axioms exists_two_tt_degrees
```

The expected axiom list for each of these results is `propext`, `Classical.choice` and `Quot.sound`. The definition of `Construction.φ` uses choice to name the numbering with the enumerated graph. Its partial computability is included in `Construction.φ_acceptable`.

`CE A` abbreviates Mathlib’s `REPred (· ∈ A)`. The reference numbering $\theta$ fixes $W_e$, $K$ and $\mathrm{FIN}$ independently of $\varphi$. A tt decoder is total on every Boolean prefix. A wtt decoder has a computable use and need only converge on the true prefix. The jump interface uses the halting predicate directly because the upstream jump function returns 0 for a positive answer.

## Sources and ports

- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.37.0/Mathlib/Computability) and [Bjørn Kjos-Hanssen’s lattice-initial-segments](https://github.com/bjoernkjoshanssen/lattice-initial-segments/tree/5c0ad2b26b9aeea24294c306ea1deca6c29ffc05) are the two direct Lake dependencies.
- [Alexey Milovanov’s finite stages](https://github.com/AlexeyMilovanov/ComputabilityTheory/blob/ab8a46f160f48a8591db29cf22a39b00f020b72e/ComputabilityTheory/Enumeration/Approximation.lean) are adapted in [Enumeration](MinimalIndices/Enumeration.lean) under [Apache 2.0](LICENSES/Apache-2.0.txt). The local version also handles uniformly computable list families.
- [Liuning Peng’s multicolor Ramsey argument](https://gist.github.com/Magicalliuning/ad96f8b7fd123b312ef1cfec2d915420/dc4a68fcb94c1be1d2d5a65c25dcb08894fd7910) is adapted in [Ramsey](MinimalIndices/Ramsey.lean) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The specialization to natural-number vertices retains the bound $c^{c(k-1)}$.
- [Webb’s formalization of c.e. sets](https://github.com/DavidJWebb/Formalization_of_Computability/blob/bacd1e88061a4930e7c06862a980cd356cb86805/FormalizationOfComputability/Phi.lean) and [Kjos-Hanssen’s tt-auto](https://github.com/bjoernkjoshanssen/tt-auto/tree/968b04527849fc6e2e3b055f53733b6c06ae7fdb/RequestProject/TT) informed the indexing and join arguments. Here both join projections are instances of `tt_of_manyOne`.
