# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Oboudi’s Conjecture 2 on chain length in the independence-polynomial order of trees

## Original statement

    For a positive integer $n$, let $\mathcal T_n$ consist of all trees on $n$ vertices in Oboudi’s independence-polynomial order. Must every strict chain
    $$
    T_1\succ T_2\succ\cdots\succ T_\ell\qquad (T_i\in\mathcal T_n,\ \ell\ge 1)
    $$
    satisfy $\ell\le n-2$?

## Source or original work

    Mohammad Reza Oboudi, On the largest real root of independence polynomials of graphs, an ordering on graphs, and starlike trees, arXiv:1303.3222v1 (13 March 2013), DOI 10.48550/arXiv.1303.3222. §4, printed and PDF p. 9, Conjecture 2 and the preceding Remark 4. The graph order is defined in §3, printed pp. 3–4.

## Definitions and assumptions

    All trees are finite, simple and undirected. Write $I(G,x)=\sum_{j=0}^n s_j(G)x^j$, where $s_j(G)$ counts independent vertex sets of size $j$. Write $\xi(G)$ for the largest real root of $I(G,x)$. The paper defines $G\succeq H$ by $I(G,x)\le I(H,x)$ for every $x\in[\xi(G),0]$, and $G\succ H$ by $G\succeq H$ and $I(G,\cdot)\ne I(H,\cdot)$. The poset identifies trees with equal independence polynomials. Remark 4 counts the length of a chain by its number of elements.
