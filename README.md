# Minimal indices

A Lean 4 formalization of David J. Webb’s *On Meyer’s Minimal Indices Question*.

The main goal is Theorem 3.1. Construct an acceptable numbering $\varphi$ whose set of minimal indices $M=\mathrm{MIN}_\varphi$ satisfies

$$
K \nleq_{\mathrm{tt}} M
\qquad\text{and}\qquad
M \equiv_{\mathrm{wtt}} K'.
$$

**The background is complete. The priority construction is unwritten.** The 61 theorems in the original background outline have proofs, including all 54 that initially had a `sorry`. The remaining task is to construct $\varphi$ and a c.e. set $D$ satisfying the hypotheses of [`conclude_main`](MinimalIndices/Background.lean).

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
| §3.1 | Color pairs by induced tables and exclude an output vector | Unwritten | Prove the restriction lemma for the two allowed interval shapes. |
| §3.2 | Column functions, reserved copies and the final triple | Unwritten | Describe the rows of $\varphi$ within one interval. |
| §3.3 | Endpoint bounds and the action of one requirement | Unwritten | Compute the interval sizes and formalize the descending pass through the tables. |
| §3.4 | Computable schedule and graph enumeration | Unwritten | Define the stage updates and prove uniform computability. |
| §3.5 | Injuries, consistency, acceptability and shape | Unwritten | Show stabilization, single-valuedness and the final pattern of minimal indices. |
| §3.5 | Diagonalization and recovery of $\mathrm{FIN}$ | Unwritten | Prove $D\nleq_{\mathrm{tt}}M$ and $\mathrm{FIN}\leq_{\mathrm{wtt}}M$ for the construction. |
| §3.5 | Final deduction from those two properties | Complete | [`conclude_main`](MinimalIndices/Background.lean) |
| Theorem 3.1 | Existence of the required acceptable numbering | Unwritten | Supply the constructed witnesses to `conclude_main`. |
| Corollary 3.9 | Three tt-degree conclusions under the reduction hypotheses | Complete | [`tt_consequences`](MinimalIndices/Background.lean) |
| Corollary 3.9 | Apply the conclusions to the numbering of Theorem 3.1 | Unwritten | Instantiate the general result with the constructed $M$. |

## What the construction must supply

The first three steps at each stage choose triples and enumerate $D$. Only the fourth reads the graph of $\varphi$. This separates the proof into two construction lemmas and a decoder.

1. **Build the schedule.** Partition $[2,\infty)$ into computable intervals $I_n=[p_n,p_{n+1})$. Enumerate a computable history of triples with final values $(a_n,b_n,c_n)$. Bound changes in $I_n$ by $2n+2$. Prove that the same c.e. set $D$ defeats every oracle $B$ for which each $B\cap I_n$ is either $[a_n,b_n)$ or $[a_n,c_n)$. Once a requirement thins the available endpoints, every later triple must respect that restriction.
2. **Realize the schedule.** Enumerate a single-valued graph. In $I_{2m}$ preserve the rightmost copy of $\theta_m$ and the earlier middle copies. Use graph snapshots through stage $s$ to form $V_{b,s+1}$. Prove the allowed shape for $M$ and the coding law $b_{2m+1}\in M\iff m\in\mathrm{FIN}$.
3. **Recover FIN.** Read the odd interval below $p_{2m+2}$. Its first 1 identifies the final left endpoint. Search the history for that triple and return the bit at its middle position. The search may diverge on a false prefix, which is why this gives a wtt reduction.

The decoder is a useful next step. It can be proved from a computable history, strict leftward movement, the shape condition and the coding law before the full stage construction is available.

## Using the library

The project pins Lean and Mathlib to **4.37.0**. With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake exe cache get
lake build
```

The import below exposes all the background results.

```lean
import MinimalIndices.Background

open MinimalIndices

#check MIN_oneOne_FIN
#check schaefer
#check conclude_main
#print axioms conclude_main
```

`CE A` abbreviates Mathlib’s `REPred (· ∈ A)`. The reference numbering $\theta$ fixes $W_e$, $K$ and $\mathrm{FIN}$ independently of $\varphi$. A tt decoder is total on every Boolean prefix. A wtt decoder has a computable use and need only converge on the true prefix. The jump interface uses the halting predicate directly because the upstream jump function returns 0 for a positive answer.

## Sources and ports

- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.37.0/Mathlib/Computability) and [Bjørn Kjos-Hanssen’s lattice-initial-segments](https://github.com/bjoernkjoshanssen/lattice-initial-segments/tree/5c0ad2b26b9aeea24294c306ea1deca6c29ffc05) are the two direct Lake dependencies.
- [Alexey Milovanov’s finite stages](https://github.com/AlexeyMilovanov/ComputabilityTheory/blob/ab8a46f160f48a8591db29cf22a39b00f020b72e/ComputabilityTheory/Enumeration/Approximation.lean) are adapted in [Enumeration](MinimalIndices/Enumeration.lean) under [Apache 2.0](LICENSES/Apache-2.0.txt). The local version also handles uniformly computable list families.
- [Liuning Peng’s multicolor Ramsey argument](https://gist.github.com/Magicalliuning/ad96f8b7fd123b312ef1cfec2d915420/dc4a68fcb94c1be1d2d5a65c25dcb08894fd7910) is adapted in [Ramsey](MinimalIndices/Ramsey.lean) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The specialization to natural-number vertices retains the bound $c^{c(k-1)}$.
- [Webb’s formalization of c.e. sets](https://github.com/DavidJWebb/Formalization_of_Computability/blob/bacd1e88061a4930e7c06862a980cd356cb86805/FormalizationOfComputability/Phi.lean) and [Kjos-Hanssen’s tt-auto](https://github.com/bjoernkjoshanssen/tt-auto/tree/968b04527849fc6e2e3b055f53733b6c06ae7fdb/RequestProject/TT) informed the indexing and join arguments. Here both join projections are instances of `tt_of_manyOne`.
