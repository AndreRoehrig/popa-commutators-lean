# The sharp logarithmic exponent in Popa’s commutator problem

[André Röhrig](https://github.com/AndreRoehrig) · [ORCID 0009-0003-0553-6680](https://orcid.org/0009-0003-0553-6680) · [Theorem statements](Challenge.lean) · [Proofs](Solution.lean) · [Sources and attribution](formalization.yaml)

How small can the product of the norms of two bounded operators be if their commutator misses the identity by **exactly** a given amount? This is the first question in [Sorin Popa’s Remark 2.9, pp. 17–18 of the preprint](https://imar.ro/~increst/1981/12_1981.pdf#page=21).

For an infinite-dimensional complex Hilbert space $H$ and $0\lt\varepsilon\lt1$, put

```math
E_H(\varepsilon)=\inf\{\|S\|\,\|T\| : S,T\in B(H),\ \|ST-TS-I\|=\varepsilon\}.
```

I prove that the **logarithmic exponent is one**.

```math
\lim_{\varepsilon\downarrow 0}
\frac{\log E_H(\varepsilon)}{\log\log(1/\varepsilon)} = 1.
```

Write $L=\log(1/\varepsilon)$. Popa’s lower bound gives $E_H(\varepsilon)\ge L/2$. For any fixed $\delta,c\gt0$ and every sufficiently small prescribed error, the construction gives operators with

```math
\|S\|=1,\qquad \|ST-TS-I\|=\varepsilon,\qquad
L/2\le\|T\|\lt cL^{1+\delta}.
```

The threshold can depend on $c$ and $\delta$ and works simultaneously for all such spaces in each universe. No separability assumption is needed. These estimates leave open whether a fixed multiple of $L$ suffices. Popa’s second question concerns the cost for an arbitrary specified commutator and is outside this result.

## What the six statements establish

[Challenge.lean](Challenge.lean) expresses each claim directly with Mathlib’s continuous linear maps, composition, identity, real infimum and filters. The condition `¬ Module.Finite ℂ H` means infinite dimension. All norms on operators are operator norms. Every infimum below is over a nonempty set of nonnegative costs.

| Theorem in the Popa namespace | Conclusion |
| --- | --- |
| `exponent` | The displayed ordinary limit exists and equals one. |
| `uniform_witnesses` | One error threshold gives the normalized pairs above for every such space. |
| `inverse_powers` | For each $a,c\gt0$, every sufficiently small error admits cost below $c\varepsilon^{-a}$, including the test $a=2$ in Remark 2.9(1). |
| `equal_costs` | Prescribing the error gives the same infimum as allowing any error up to that value, at each tolerance in the interval. |
| `feasible_and_lower` | At every such error a pair exists, and every pair at that error has cost at least $L/2$. |
| `near_one` | For $1/2\le\varepsilon\lt1$, the cost lies between $(1-\varepsilon)/2$ and $C_H(1-\varepsilon)$ for some $C_H\gt0$. |

## Why the exponent transfers to Popa’s formulation

My [earlier proof](https://github.com/AndreRoehrig/optimization-constants-certificates/blob/ebea777ed1aff946e2c7b3fcf922447d9355e315/commutator-exponent-one/PROOF.md) takes the infimum over errors **at most** $\varepsilon$. I include that construction here and extend it to an arbitrary universe and to the exact constraint.

Start with any admissible pair $D,X$. The error is below one, so $D$ is nonzero. Set $S=D/\lVert D\rVert$ and $Y=\lVert D\rVert X$. As $t$ runs from zero to one, the continuous function

```math
t\longmapsto\|S(tY)-(tY)S-I\|
```

starts at one and ends at or below $\varepsilon$. At a crossing, $T=tY$ realizes the prescribed error without increasing the norm product. The converse comparison follows by inclusion. This [argument](C85/ExactError.lean) requires no minimizing pair.

At the other end, take one pair with error at most $1/2$. Multiplying its first operator by $2(1-\varepsilon)$ makes the error at most $\varepsilon$ when $\varepsilon\ge1/2$. The preceding equality of infima gives the upper estimate in [the last theorem](Solution.lean). The triangle inequality gives the lower estimate. See [PopaBounds.lean](PopaBounds.lean).

## Where the exponent comes from

[Popa’s inequality](C85/Lower.lean) follows by expanding the commutator with a power of the first operator, as in [Tao’s Theorem 1.1](https://jot.theta.ro/jot/archive/2019-082-002/2019-082-002-005.pdf). Tao’s exponent-five estimate already excludes inverse-power lower bounds by the rescaling above. The sharper conclusion here concerns how close an upper exponent can get to one.

For a fixed positive integer $K$, the upper construction matches diagonal coefficients to high order in two families of finite blocks. A return edge of a chosen length first changes its designated coefficient. [Splitting those changes among many arms](C85/Match.lean) makes the simultaneous corrections contractive. The [change of basis](C85/Gauge.lean) then controls the remaining coefficients. The resulting [block rows](C85/Rows.lean) cancel except for one corner, suppressed by a diagonal similarity. [Quantitative.lean](C85/Quantitative.lean) transfers the matrices to the Hilbert space.

Taking the block size proportional to $L$ gives cost at most $C_K L^{1+2/K}$ for small errors. [Limit.lean](C85/Limit.lean) takes the limit at fixed $K$ before using arbitrarily large $K$. [Popa.lean](C85/Popa.lean) chooses $2/K\lt\delta$ to absorb any fixed multiplicative constant. The construction supplies feasibility at every tolerance by first taking a smaller error.

## Citation

Please cite the accompanying preprint for this result.

> André Röhrig (2026). *The sharp logarithmic exponent in Popa’s commutator problem*. Preprint with Lean 4 supplement, version 1.0.0. [doi.org/10.5281/zenodo.25203280](https://doi.org/10.5281/zenodo.25203280)

The [citation file](CITATION.cff) identifies the paper as the preferred citation. The preprint and its TeX source carry CC BY 4.0. The files in this Lean project carry Apache-2.0.

## Reproduction and provenance

Lean 4.36.0 and the exact Mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). With elan, Git and Bubblewrap on Linux, run the following from the root of a fresh checkout.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --paranoid --config=comparator.json
```

Only the six statements in Challenge have deliberate placeholders, as required for comparison. Solution has no dependency on Challenge. The [configuration](comparator.json) permits only `propext`, `Quot.sound` and `Classical.choice`. The proof uses no numerical oracle. The repository contains the substantive proof development.

In the local run, the shared Mathlib cache lay outside the sandbox’s project directory. I built both modules locally and ran the sandboxed comparator on separate exports of all six claims, the allowed axioms and the toolchain’s built-in targets. See the [build output](verification/build.txt), [comparison and export hashes](verification/comparator.txt) and [axiom reports](verification/axioms.txt). These are local checks. The warning about each statement placeholder is expected.

[Jacob’s exponent-three project](https://github.com/Jac0xb/c85a-norm-bound-lean/tree/7c12274da164abad86083eacdfd0a8f87063189d) supplied the block and Hilbert-space infrastructure adapted in [Template.lean](C85/Template.lean). [Will Kirschenman](https://github.com/teorth/optimizationproblems/pull/803#issuecomment-7702779194) independently replayed the earlier tolerance proof and pointed out the universe lift. His report covers that earlier version. The [metadata](formalization.yaml) records the scope of review and the AI-assisted proof and verification process.

Released under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for the adapted sources.

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
