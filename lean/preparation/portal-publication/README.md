# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A consequence of the Bateman–Horn conjecture for square sums of two primes

## Original statement

    Let $R$ consist of all positive integers $k$ such that $k^2=p+(p+6)$ for some prime $p$ with $p+6$ prime.
    
    Assume the Bateman–Horn conjecture in the following form. For every finite nonempty set $F$ of nonconstant irreducible polynomials over $\mathbb Z$ with positive leading coefficients, suppose that for each prime $p$ some integer avoids the zeros of every member modulo $p$. Write $r=|F|$, $D$ for the product of the degrees, $\omega(p)$ for the number of residues at which some member vanishes modulo $p$, and $Q(N)$ for the number of integers $1\le n\le N$ where all values are positive primes. The prediction for each such $F$ is
    $$C=\lim_{M\to\infty}\prod_{p<M,\ p\ \mathrm{prime}} (1-1/p)^{-r}(1-\omega(p)/p)>0,\qquad Q(N)\sim\frac{C}{D}\frac{N}{(\log N)^r}.$$
    
    Under this hypothesis, $R$ is infinite.

## Source or original work

    Peer Stelldinger and Anna Kathrin Holtwiesche state the implication in A401045. The premise uses the Lean4Human formulation of the conjecture by Paul T. Bateman and Roger A. Horn. The proposed reduction by para1lel concerns the corresponding squares under two additional inputs.

## Definitions and assumptions

    Use positive integer roots. The two primes may have other primes between them.
