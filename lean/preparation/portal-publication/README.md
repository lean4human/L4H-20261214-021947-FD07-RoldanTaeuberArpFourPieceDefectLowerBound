# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is there an analogue of Corollary 5.2 for four pieces?

## Original statement

    > Is there an analogue of Corollary 5.2 for four pieces?
    
    The following bound gives an affirmative answer. For each integer $n\ge 2$, define
    
    $$\delta_4(n)=\min_{\substack{x\in\mathbb{Z}\\ n<x<2n}} |2x^2-5n^2|.$$
    
    Show that the four-piece minimum defect satisfies
    
    $$D_4(n)\ge \min\!\left\{n,\left\lceil\frac{2\delta_4(n)}{3}\right\rceil\right\}.$$
    
    Equivalently, the right-hand side bounds the defect $\Delta$ of every admissible partition from below.

## Source or original work

    Érika Roldán, The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds, arXiv:2612.12915v1, Section 10, problem (2), third subquestion.

## Definitions and assumptions

    Let $n\ge 2$ be an integer. Consider partitions of the regular side-$n$ hexagon on the triangular lattice into exactly four nonempty, pairwise noncongruent convex polyiamonds. Each piece is a convex union of elementary triangles, and congruence allows all plane isometries, including reflection. Area counts elementary triangles, and the defect $\Delta$ is the largest area minus the smallest. The minimum of these defects is $D_4(n)$, with $D_4(n)=+\infty$ if there is no admissible partition.
