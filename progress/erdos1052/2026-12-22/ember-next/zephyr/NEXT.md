# A stronger harmonic estimate for the Zephyr sieve

The [Yucca density note](../yucca/DENSITY.md) predates Zephyr. Its second moment and inequality (4) now have Lean proofs. See the Zephyr README for the status of the additional transfer to forest witnesses at a fixed gap. The harmonic estimate, the average over gaps and the density estimates below are **paper arguments for future formalization**.

## Checked starting point

Write \(\omega(b)\) for the number of distinct prime divisors of \(b\). For natural numbers \(D,R\) put

\[
 C(D,R)=\{1\le b\le D\mid b\text{ squarefree},\ \gcd(b,R)=1\},
 \qquad H(D,R)=\sum_{b\in C(D,R)}\frac{2^{\omega(b)}}b .
\]

For \(R=6|g-4|\) these are [zephyrDivisors](ZephyrDivisors.lean) and its sum of [zephyrMass](ZephyrPair.lean). The Lean expression for \(|g-4|\) adds the two truncated natural differences. Write \(S_g\) for the elements \(x\) of \(\{0,\ldots,N-1\}\) for which \(h=x+1\) satisfies

\[
 h\not\equiv0\pmod p,\qquad 4h+g\not\equiv4\pmod p
\]

for every prime \(4<p\le D\) with \(g\bmod p\ne4\). These are precisely the primes through \(D\) coprime to \(R\). The shift by one matches the interval in Yucca.

[zephyr_sift](ZephyrSift.lean) and [zephyr_count](ZephyrCount.lean) give the finite second moment \(|S_g|H^2\le NH+D^4\). With \(0<D\) and \(D^4\le N\), [zephyr_sieve](ZephyrSieve.lean) proves over the rationals

\[
                   |S_g|H(D,R)\le2N. \tag{1}
\]

This theorem allows any natural \(g\). The next argument requires \(R>0\), hence \(g\ne4\). Odd gaps meet this condition.

## Proposed lower bound

Take \(r\ge1,\ X=2^r,\ D=X^2\) and any integer \(R\ge1\). Define

\[
 A=\sum_{a\in C(X,R)}\frac1a,\qquad
 \sigma(R)=\sum_{m\mid R}\frac1m,\qquad
 L_X=\sum_{n=1}^X\frac1n,\qquad T_X=\sum_{s=1}^X\frac1{s^2}.
\]

Here \(A\) includes **only squarefree terms**. Each block \(2^i<n\le2^{i+1}\) for \(0\le i<r\) contributes at least \(1/2\) to \(L_X\). Also \(1/s^2\le 1/(s-1)-1/s\) for \(s\ge2\). Thus \(L_X\ge r/2\) and \(T_X\le2\).

For each \(1\le n\le X\) choose \(n=s^2 b\) with \(s,b>0\) and \(b\) squarefree. Put \(m=\gcd(b,R)\) and \(a=b/m\). Since \(b\) is squarefree, \(a\) is squarefree and coprime to \(R\). We have \(s\le X,\ m\mid R,\ a\in C(X,R)\). Each triple determines \(n=s^2ma\), so summing over the entire product of these three sets gives

\[
                  r/2\le L_X\le T_X\sigma(R)A\le2\sigma(R)A. \tag{2}
\]

Now take \(a,b\in C(X,R)\) and put

\[
 k=\gcd(a,b),\qquad x=a/k,\qquad y=b/k,\qquad d=xy .
\]

Both quotients are squarefree and coprime to \(R\), and \(\gcd(x,y)=1\). Hence \(d\in C(X^2,R)\). The triple \((k,d,x)\), with \(1\le k\le X\) and \(x\mid d\), recovers the ordered pair \((kx,k(d/x))\). Its weight is \(1/(k^2d)\) because \(ab=k^2d\). We can sum over all such triples, including ones whose decoded pair lies outside the original set. Every positive divisor of a squarefree \(d\) is determined by its subset of the prime factors of \(d\). Consequently

\[
 \begin{aligned}
 A^2
 &\le \sum_{k=1}^{X}\frac1{k^2}
      \sum_{d\in C(X^2,R)}\frac{\#\{x>0\mid x\mid d\}}d\\
 &\le T_X H(X^2,R)\le2H(X^2,R).
 \end{aligned} \tag{3}
\]

The common divisor \(k\) accounts for every pair with a repeated prime in its product. This removes the estimate for the union over bad primes in Yucca. Squaring (2) and applying (3) gives the **next central Lean target**

\[
 \boxed{\quad r^2\le32\,\sigma(R)^2 H((2^r)^2,R).\quad} \tag{4}
\]

For \(R=6|g-4|>0\) and \(D^4\le N\), multiply (4) by \(|S_g|\) and use (1). This gives

\[
                 r^2|S_g|\le64N\,\sigma(6|g-4|)^2. \tag{5}
\]

The same deduction applies to any count \(B_g\) satisfying \(B_gH(D,R)\le2N\). It needs no division by \(H\).

## Lean plan for (4)

Use rational weights and natural indices. It suffices to specialize \(R\) to zephyrOmit \(g\) throughout, with the explicit hypothesis \(g\ne4\). In particular the divisor sum of zero in Lean would be empty.

1. Prove a finite covering inequality. Given finite sets \(U,V\), a map \(f\) with \(U\subseteq f(V)\) and a nonnegative rational weight \(w\), prove \(\sum_{u\in U}w(u)\le\sum_{v\in V}w(f(v))\). First enlarge to the image by Finset.sum_le_sum_of_subset_of_nonneg. For the second step group the sum over \(V\) by the value of \(f\). Every fiber over the image is nonempty, so its sum is at least one term. This lemma allows both covers above without a canonical choice of representatives.
2. Prove \(T_X\le2\) by induction using the stronger bound \(T_X\le2-1/X\) for \(X\ge1\). Prove the dyadic bound for \(L_X\) by induction on \(r\), splitting off the final interval and using its cardinality.
3. For (2) use Nat.sq_mul_squarefree_of_pos, which returns \(b,s\) in that order with \(s^2 b=n\). Use Nat.coprime_div_gcd_of_squarefree with \(R\ne0\) and Squarefree.squarefree_of_dvd for \(a\). Apply the cover to \((s,m,a)\mapsto s^2ma\) with \(m\) in Nat.divisors \(R\). Expand the product sum with Finset.sum_product.
4. Prove \(\#d.\mathrm{divisors}\le2^{\omega(d)}\) for squarefree \(d\). Send \(x\mid d\) to its prime factors in the powerset of the prime factors of \(d\). Use Nat.primeFactors_mono with \(d\ne0\), recover \(x\) by Nat.prod_primeFactors_of_squarefree and conclude with Finset.card_le_card_of_injOn and Finset.card_powerset.
5. For (3) use Nat.coprime_div_gcd_div_gcd with \(0<k\), then Nat.squarefree_mul_iff. Use Finset.sigma for \((d,x)\) with \(x\in d.\mathrm{divisors}\). Apply the cover to the map \((k,d,x)\mapsto(kx,k(d/x))\) and weight \(w(a,b)=1/(ab)\). Use Nat.div_mul_cancel before casting the product to the rationals. Finset.sum_sigma makes the inner sum a constant times the divisor count.
6. Combine (2) and (3) by nonnegative multiplication and squaring. With \(D=(2^r)^2\), the right side of (4) should use the exact sum of zephyrMass over zephyrDivisors \(D,g\). This allows direct use of zephyr_sieve or the corresponding fixed-gap count.

## Proposed density constants

For every integer \(Y\ge1\), expand \(\sigma(m)^2\), sort the two divisors \(a,b\) by size and allow both orders. For \(a\le b\) drop \(a\mid m\) and count at most \(Y/b\) positive multiples of \(b\). This gives

\[
 \sum_{m=1}^Y\sigma(m)^2
 \le 2Y\sum_{a=1}^Y\frac1a\sum_{b=a}^Y\frac1{b^2}
 \le8Y .
\]

Indeed the inner sum is at most \(2/a\), by \(T_Y\le2\) at \(a=1\) and by \(1/(a-1)\le2/a\) after telescoping for \(a\ge2\). Apply \(T_Y\le2\) again. For odd \(3\le g\le Z\) each value of \(R=6|g-4|\) is between \(1\) and \(6Z\) and occurs at most twice. Thus

\[
 \sum_{\substack{3\le g\le Z\\ g\ {\rm odd}}}\sigma(6|g-4|)^2\le96Z. \tag{6}
\]

Use the set \(E_F(N,Z)\) of [Yucca](../yucca/DENSITY.md). Count each odd exponent \(1\le e\le N\) once if some nonempty [NettleForest](../nettle/NettleForest.lean) has root product dividing \(2^e+1\), prime cost \(h\) at its least label, and gap \(g=e+4-4h\le Z\). For composite \(e\) require [WoodruffAdmissible](../woodruff/WoodruffFactor.lean) at its least prime factor. By [fern_forest](../fern/FernForest.lean), \(4h\le e+1\), so \(g\ge3\) is odd and \(1\le h\le e\). The original restricted witnesses are included by [camellia_decode](../camellia/CamelliaDecode.lean) and primality of the least leaf cost.

Take \(N,Z\ge1,\ t=\lfloor\log_2 N\rfloor,\ 2Z\le t\). For \(t\ge320\) choose

\[
 r=\lfloor t/10\rfloor,\quad X=2^r,\quad D=X^2,\quad M=128 D^4t.
\]

Then \(r\ge32,\ t\le11r,\ D\ge256,\ D^4=2^{8r}\le N\). By [umber_growth](../umber/UmberGrowth.lean),

\[
 r^2M\le128\cdot10(r+1)^3\,2^{8r}\le2^{9r}\le N .
\]

For each \(g\le Z\), \(M\ge4D+g\) and \(M\ge256D^4g\). Thus for \(e>M\), \(h>D\) is prime. A prime \(e\) exceeds \(D\) too. A composite \(e\) with least prime factor at most \(D\) would satisfy \(e<256D^4g\) by [woodruff_factor](../woodruff/WoodruffFactor.lean), a contradiction. Hence \(x=h-1\) survives by \(4h+g=e+4\), and \(x,g\) determine \(e\). This explains why the fixed-gap count applies above the common cutoff \(M\).

Allow all exponents through \(M\) once, then sum (5) over gaps using (6). The proposed bounds are

\[
 \begin{aligned}
 r^2|E_F(N,Z)|&\le N+64\cdot96NZ\le6145NZ,\\
 t^2|E_F(N,Z)|&\le121\cdot6145NZ=743545NZ\le750000NZ .
 \end{aligned}
\]

For \(t<320\) the last bound follows from \(|E_F|\le N\). For \(t\ge320\), Mathlib's Chebyshev.pi_ge gives \(\pi(N)\ge N/(3t)\) as in Yucca, using \(N+1\le2^{t+1}\) and \(t+1\le N/2\). This yields the proposed integer form

\[
               t\,|E_F(N,Z)|\le2250000\, Z\,\pi(N).
\]

Formalize (6), the cutoff and the finite union bound before introducing real logarithms for Chebyshev. For \(Z=o(t)\) this argument gives relative density zero for the exceptional primes among **all** primes through \(N\). The frequency among represented primes remains open. The argument leaves the pointwise target \(g\ge\lfloor\log_2 e\rfloor-11\), the general cost bound and Erdős 1052 unresolved.
