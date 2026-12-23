# A consequence of the Bateman–Horn conjecture for square sums of two primes

## Original statement

Let $R$ consist of all positive integers $k$ such that $k^2=p+(p+6)$ for some prime $p$ with $p+6$ prime.

Assume the Bateman–Horn conjecture in the following form. For every finite nonempty set $F$ of nonconstant irreducible polynomials over $\mathbb Z$ with positive leading coefficients, suppose that for each prime $p$ some integer avoids the zeros of every member modulo $p$. Write $r=|F|$, $D$ for the product of the degrees, $\omega(p)$ for the number of residues at which some member vanishes modulo $p$, and $Q(N)$ for the number of integers $1\le n\le N$ where all values are positive primes. The prediction for each such $F$ is
$$C=\lim_{M\to\infty}\prod_{p<M,\ p\ \mathrm{prime}} (1-1/p)^{-r}(1-\omega(p)/p)>0,\qquad Q(N)\sim\frac{C}{D}\frac{N}{(\log N)^r}.$$

Under this hypothesis, $R$ is infinite.

## Source or original work

Peer Stelldinger and Anna Kathrin Holtwiesche state the implication in A401045. The premise uses the Lean4Human formulation of the conjecture by Paul T. Bateman and Roger A. Horn. The proposed reduction by para1lel concerns the corresponding squares under two additional inputs.

## Definitions and assumptions

Use positive integer roots. The two primes may have other primes between them.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Square roots of sums of two primes differing by six

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A401/A401045.seq

Paper 6b2b888648baa47a9b8b3e5d / 3 / root

SHA-256: 552668a2719fa3e9e45da1a47dee9e388421b62dbddd617728c86d025c5dce3b

OEIS A401045, revision thirty eight, line ten, second sentence, consequence of the Bateman and Horn prediction for the pair from line six.

%N A401045 Sexy roots: Numbers k such that k^2 is the sum of a pair of sexy primes (p,p'=p+6).
%C A401045 k^2 = p + (p+6) with p and p+6 prime. Then k = 2m and p = 2m^2 - 3.
%C A401045 Theorem: all terms except a(1) = 4 are divisible by 10, so k^2 is divisible by 100 for every term except 16 = 5 + 11.
%C A401045 Proof: For p = 2 and p = 3, p+6 is composite. For p > 5, p ends in 1, 3, 7 or 9. If p ends in 9, then p+6 ends in 5 and is composite (it is > 5). If p ends in 1 or 3, then p + (p+6) ends in 8 or 2, which is never a square. So p ends in 7, p+6 ends in 3, and k^2 ends in 0. A square ending in 0 has a root ending in 0, so k^2 is divisible by 100. Only p = 5 remains: 5 + 11 = 16.
%C A401045 No sexy root is divisible by 3, which implies that sexy roots are disjoint from integer roots of sums of twin primes, as these are always divisible by 3.
%C A401045 It is not known whether this sequence is infinite. However, assuming the Bateman-Horn conjecture, infinitude would follow.
