# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common cycle length of an ornament with exactly two attachment vertices

## Original statement

    For every positive integer $p$, determine the least common length $L\ge 3$ such that $p$ vertex-disjoint directed $L$-cycles form an ornament with exactly two attachment vertices on some finite difference distance magic oriented base. The proposed minimum is $8$ when $p=1$, $3$ when $4\mid p$ or $p$ is odd and $p\ge 5$, and $4$ for all other positive $p$. For each $p$, show that the proposed length is attained and that no smaller length is feasible.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Question 1.10 restricted to exactly two attachment vertices.

## Definitions and assumptions

    Use the unshifted weighted sum of Definitions 1.4 and 1.5. The base is a finite oriented graph of arbitrary order $n$, with a bijective DDM labeling by $1,\ldots,n$, and the cycle vertices use $n+1,\ldots,n+pL$ bijectively. The weight at a vertex is the sum of incoming-neighbor labels minus the sum of outgoing-neighbor labels. Inside a directed cycle this is the predecessor label minus the successor label. Each nonzero internal weight uses the base vertex labeled by its magnitude. A positive weight sends an arc to that base vertex and a negative weight receives one from it. There must be exactly two distinct positive magnitudes, each at most $n$. At each magnitude, the sums of the actual cycle labels on the two signed sides must agree over the whole ornament.
