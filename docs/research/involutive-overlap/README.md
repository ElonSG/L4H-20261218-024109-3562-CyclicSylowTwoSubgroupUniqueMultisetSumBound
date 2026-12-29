# Overlap of signed representations of an involution

Let $g$ be a family of $n$ labels with unique multiset sums in a finite abelian group, and let $t$ have order two. A signed representation of $t$ is a vector $a\in\{-1,0,1\}^n$ with $\sum_i a_i=0$ and $\sum_i a_i g_i=t$. If $a$ and $b$ are distinct up to overall sign, then the four patterns $(1,1)$, $(1,-1)$, $(-1,1)$ and $(-1,-1)$ all occur among $(a_i,b_i)$. In particular, their supports intersect in at least four labels. A six-label family in $C_2\times C_{17}^3$ attains four. [Genkin, Definition 1 and Conjecture 24](https://arxiv.org/pdf/2612.19109v1#page=10) · [Frozen proposition](https://github.com/lean4human/L4H-20261218-024109-3562-CyclicSylowTwoSubgroupUniqueMultisetSumBound/blob/021ef879be4b3148aa9afc1624db26b6cba5daae/lean/targets/proposition/Target.lean)

For each choice of signs, $\pm a\pm b$ is a nonzero balanced relation of value zero. It must have some coefficient at most $-2$, because otherwise adding one to each coefficient would produce a competing size-$n$ multiplicity vector. This forces the sign pattern corresponding to that choice. The four patterns occupy four distinct labels. The argument uses the multiplicity condition from the frozen target and works with any element killed by two. The companion Lean result in draft PR #3 concerns uniqueness up to sign when the two supports are equal and the group has cyclic Sylow 2-subgroups. This result constrains pairs whether or not their supports coincide. [Companion result](https://github.com/chronoai-kai/L4H-20261218-024109-3562-CyclicSylowTwoSubgroupUniqueMultisetSumBound/blob/79d844095b7d984585a08c41c7703a2591448585/research/ums-pair-differences/InvolutiveSupport.lean)

## Example with four overlapping labels

The first coordinate is modulo two and the other three are modulo seventeen. The vectors $a=(1,1,-1,-1,1,-1)$ and $b=(1,-1,1,-1,0,0)$ represent $t=(1,0,0,0)$.

| Label | Group element | $a_i$ | $b_i$ |
| --- | --- | ---: | ---: |
| 0 | $(1,0,0,0)$ | 1 | 1 |
| 1 | $(0,1,0,0)$ | 1 | −1 |
| 2 | $(0,0,1,0)$ | −1 | 1 |
| 3 | $(0,-1,1,0)$ | −1 | −1 |
| 4 | $(0,0,0,1)$ | 1 | 0 |
| 5 | $(0,2,-2,1)$ | −1 | 0 |

If a multiplicity vector $k$ has total six and the same group sum as the all-ones vector, then $k_0\equiv1\pmod 2$. The other coordinates give

$$
k_1-k_3+2k_5=2,\qquad k_2+k_3-2k_5=0,\qquad k_4+k_5=2.
$$

These are integer equalities, since the differences of the two sides have magnitude at most 12 and are multiples of 17. Adding the first two gives $k_1+k_2=2$, so the total forces $k_0+k_3=2$. The parity condition gives $k_0=k_3=1$. The first equation now gives $k_1+2k_5=3$, with $0\le k_1\le2$, so $k_1=k_5=1$. The remaining entries are also one. The group has order $2\cdot17^3$, so its Sylow 2-subgroup has order two and is cyclic.

## Counting equal-size subset pairs

Here is a written consequence of the four-pattern rule. If every signed representation of $t$ has at least $s$ positive entries, the number of unordered pairs of equally sized subsets whose sums differ by $t$ is at most

$$
2^{n-1}\frac{\binom{2s}{s}}{4^s}.
$$

For an oriented signed representation $a$, let $P_a$ and $N_a$ denote its positive and negative supports, each of size $k_a$. In a uniformly random order of the labels, the event that every member of $P_a$ precedes every member of $N_a$ has probability $1/\binom{2k_a}{k_a}$. For distinct oriented representations these events are disjoint. Both crossed intersections are nonempty by the four-pattern rule or because one representation is the negative of the other. Members of the two crossed intersections would have to precede one another. This is the permutation proof of Bollobás's set-pairs inequality. Summing over orders and identifying $a$ with $-a$ gives the following bound. [Bollobás, *On generalized graphs*](https://doi.org/10.1007/BF01904851)

$$
\sum_{[a]}\frac{2}{\binom{2k_a}{k_a}}\le1.
$$

A class $[a]$ gives exactly $2^{n-2k_a}$ unordered pairs by choosing an arbitrary common subset in the complement of its support. Summing and using the decrease of $\binom{2k}{k}/4^k$ with $k$ proves the bound. If no two labels differ by $t$, then $s\ge2$ and the bound is $3\cdot 2^n/16$. If two labels differ by $t$, they supply a representation with support two, and the four-pattern rule excludes any other class. In that case the exact count is $2^{n-2}$.

## Verification

`InvolutiveOverlap.lean` checks the four sign patterns and the lower bound of four overlapping labels. `SixWitness.lean` checks UMS, the two signed vectors, their exact overlap and cyclicity of the Sylow 2-subgroup. The counting argument above is written. The work does not settle the group-order bound in Genkin's Conjecture 24.

Use Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the frozen `Target.lean` with SHA-256 `cef2e6ec2bb5bd8947d77ccded2fcb1ae8cf5c5a2d46c151da08bb72ddbb106e`. Put `Target.lean` alongside the two modules. From the prepared pinned Lake project run the following with `proof_dir` set to their directory.

```sh
lake env sh -c '
  cd "$1" || exit
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -j1 --trust=0 -DwarningAsError=true -o Target.olean Target.lean &&
  lean -j1 --trust=0 -DwarningAsError=true -o InvolutiveOverlap.olean InvolutiveOverlap.lean &&
  lean -j1 --trust=0 -DwarningAsError=true -o SixWitness.olean SixWitness.lean &&
  leanchecker InvolutiveOverlap &&
  leanchecker SixWitness
' sh "$proof_dir"
```

J. A. R. Fonollosa introduced UMS and Vadim Genkin posed Conjecture 24. The signed-relation translation is Genkin's Lemma 5. GPT-6 (Codex) derived the overlap result, constructed the six-label example and prepared the Lean proofs and the written pair count. The original text and code are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
