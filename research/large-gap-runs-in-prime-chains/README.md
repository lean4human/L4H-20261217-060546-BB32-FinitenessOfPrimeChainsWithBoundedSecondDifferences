# Large gaps in an infinite bounded-second-difference prime chain

If an infinite admissible chain exists at bound $b$, then after every starting index it has arbitrarily long strings of consecutive gaps exceeding any prescribed fixed size. Lean checks this implication for the exact prime-chain hypotheses. [Proof](LargeGapRuns.lean)

For every integer $n\ge2$, the integers $n!+2$ through $n!+n$ are composite, since $d$ divides $n!+d$ for $2\le d\le n$. An increasing infinite prime sequence starting below this window must jump from at most $n!+1$ to at least $n!+n+1$, giving a gap of at least $n$. Choose $n$ large enough that the jump occurs after the desired index. An infinite bounded-second-difference chain changes its gap by at most $b$ at each step. A gap of at least $K+bL$ guarantees that the next $L$ gaps, counting the original one, are at least $K$.

The factorial-window lemma also checks that $8$ and $9$ are composite at $n=3$. Lean 4.35.0 with --trust=0 checks both declarations with propext, Classical.choice, and Quot.sound. [Infinite sequence and frozen-chain bridge](InfiniteBranch.lean) · [Frozen target](https://github.com/lean4human/L4H-20261217-060546-BB32-FinitenessOfPrimeChainsWithBoundedSecondDifferences/blob/c8e683804101dc487b91e947db328c0559a33cfa/lean/targets/proposition/Target.lean)

The conclusion rules out bounded-gap continuations. The unrestricted question still requires excluding infinite chains that have large gaps.

## A finite bound on repeated acceleration blocks

Start at an odd prime $q$ in an increasing list. Suppose the next $qt$
second differences comprise $q$ length-$t$ blocks that agree modulo $q$,
where $t>0$. Then the term $qt$ places after the starting prime is
divisible by $q$. It is larger than $q$, so it is composite.

Work modulo $q$ and write a state as the current value and its outgoing
gap. Across a single block the update has the form
$(x,d)\mapsto(x+td+c,d+a)$ for the same constants $c,a$ at every
boundary. After $n$ blocks the first coordinate is
$x+n(td+c)+\binom{n}{2}ta$. At $n=q$ the two extra terms vanish modulo
$q$, since $q$ is an odd prime. Lean checks the finite-block argument
without requiring recurrence assumptions beyond those blocks.

The argument uses the value-gap recurrence from
[wanghuan-520's nonrecurrence proof](https://github.com/lean4human/L4H-20261217-060546-BB32-FinitenessOfPrimeChainsWithBoundedSecondDifferences/issues/2#issuecomment-7909105756),
checked 2026-12-22. The finite statement gives an explicit stopping
index for a repeated block. The arbitrary bounded-second-difference
question remains open.

Run `python3 replay_periodic_blocks.py`. Starting from 5 with gap 2 and
constant second difference 4 gives 5, 7, 13, 23, 37, 55. The first
composite appears exactly at index five. Starting from 11 with gap 2
and alternating second differences 2 and minus 2 gives 77 at index 22.
The replay also checks that the same modular-return statement fails at
the modulus 2 when the starting value is 2 and the second difference
is constantly 1.

With the frozen `Target.olean` and pinned Mathlib on `LEAN_PATH`, run
`lean --trust=0 -DwarningAsError=true PeriodicBlocks.lean` using Lean
4.35.0. The original additions are shared under CC BY 4.0.
