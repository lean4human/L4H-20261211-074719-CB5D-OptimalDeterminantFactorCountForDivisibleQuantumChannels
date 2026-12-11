# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal factor count for infinitesimally Markovian divisible quantum channels

## Original statement

    For each positive integer $d$, call an integer $k$ admissible if $0\le k<d^2$ and every infinitesimally Markovian divisible quantum channel $T:M_d(\mathbb C)\to M_d(\mathbb C)$ satisfies
    $$
    0\le \det(T)\le \prod_{i=1}^{k} s_i^\uparrow(T).
    $$
    Here $s_i^\uparrow(T)$ are the singular values in nondecreasing order with multiplicity. Is the greatest admissible count exactly $2d-2$ in every dimension?
    
    Corollary Four dot Sixteen proves admissibility at $\lfloor 2d-2\sqrt{2d}+1\rfloor$. In every dimension $d\ge 2$, the channel in Example Four dot Seventeen violates the inequality for every $2d-2<k<d^2$. The remaining question at the proposed endpoint is universal validity at $k=2d-2$.

## Source or original work

    Matthias C. Caro and Benedikt R. Graswald, Necessary Criteria for Markovian Divisibility of Linear Maps. Section Five, page twenty-two, and Remark Four dot Twenty, page nineteen, in the third arXiv version.

## Definitions and assumptions

    A quantum channel is a complex-linear, completely positive, trace-preserving map. Infinitesimal Markovian divisibility here means membership in the norm closure of the finite products of exponentials of Lindblad generators on $M_d(\mathbb C)$. This description follows from the authors' definition because each Lindblad generator can be divided by any positive integer and its exponential split into the corresponding factors. The determinant and singular values are those of the map on the $d^2$-dimensional matrix space with its Hilbert–Schmidt inner product. The determinant is real because the map preserves Hermiticity. Singular channels in the closure are included. The full product at $k=d^2$ equals $\lvert\det(T)\rvert$, so only proper prefixes are considered. The empty product is one and covers $d=1$, where the only channel is the identity and the only proper count is zero.
