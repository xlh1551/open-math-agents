# Small height gaps among prime exponents

**Status on 22 December 2026.** This is a paper proof for future formalization. The forest and factor results cited below have Lean certificates. The sieve, its transfer and the density bounds in this note still need Lean verification. They use no calculation from the Yucca finite search.

## Statement

Use the restricted five-prime hypotheses of [Camellia](../camellia/README.md). A witness consists of natural numbers \(n,d\) and a finite set \(S\) of natural numbers satisfying FiveNoFive.Data \(n,S\) and CamelliaFree \(n,S,d\). The latter requires \(d>1\), \(d\mid 2^e+1\), \(3\nmid d\) and zero odd cost for the ordinary forest of \(d\). Write

\[
 e=v_2(n),\qquad h=\operatorname{bayHeight}(d),\qquad G=e+4-4h.
\]

The height is the least odd integer at least \(j-\lfloor\log_2(2^j-d)\rfloor\), where \(j=\lfloor\log_2 d\rfloor+1\).

For an integer \(N\ge1\), put \(t=\lfloor\log_2 N\rfloor\). For a positive integer \(Z\) with \(2Z\le t\), let \(E(N,Z)\) consist of the integers \(1\le e\le N\) for which **some** witness has \(G\le Z\). Count each exponent once. The proposed bound is

\[
 \boxed{\quad t^2\,|E(N,Z)|\le 1{,}500{,}000\,N Z.\quad} \tag{1}
\]

This includes composite exponents and imposes no restriction on \(j\). If \(\pi(N)\) counts all primes through \(N\), then for \(t\ge320\),

\[
 \frac{|\{e\in E(N,Z)\mid e\text{ prime}\}|}{\pi(N)}
 \le \frac{|E(N,Z)|}{\pi(N)}
 \le 4{,}500{,}000\,\frac{Z}{t}. \tag{2}
\]

Consequently for any positive integer function \(Z=Z(N)=o(t)\), the fraction of primes through \(N\) admitting a witness with \(4h\ge e+4-Z(N)\) tends to zero. For example, take \(Z=\lfloor\sqrt{t}\rfloor\). Outside this exceptional set every witness at such a prime satisfies \(4h<e+4-\sqrt{t}\), since \(G\) is integral. The same conclusion holds with any fixed power \(t^\alpha\) for \(0<\alpha<1\).

The numerical bound in (2) falls below 1 only for \(t>4{,}500{,}000Z\). Its denominator includes primes with no witnesses. The relative frequency among represented primes remains unknown. The target \(4h+\lfloor\log_2 e\rfloor\le e+15\) requires \(G\ge\lfloor\log_2 e\rfloor-11\). Estimate (2) leaves gaps of order \(\log e\) unresolved. It gives no pointwise exclusion, no general cost bound and no solution of Erdős 1052.

## Forest extension

Both (1) and (2) also hold with \(E(N,Z)\) replaced by the following larger set \(E_F(N,Z)\). Count odd exponents \(1\le e\le N\) for which some nonempty [NettleForest](../nettle/NettleForest.lean) \(F\) satisfies these conditions.

* The root product \(d=F.\mathrm{value}\) divides \(2^e+1\). The cost \(h=F.\mathrm{cost}(m)\) of the least label \(m\) is **prime**, and \(G=e+4-4h\le Z\).
* For composite \(e\), put \(p=\operatorname{minFac}(e)\), the least prime factor, and require [WoodruffAdmissible](../woodruff/WoodruffFactor.lean) \(F,e,p\). Prime \(e\) needs no extra condition.

In detail, the forest is a finite set of distinct integer labels exceeding 1 and congruent to 1 modulo 3. Its child sets are disjoint subsets of the labels, and every label \(a\) has a positive cost \(c\) with \(a+1=2^c\prod_{b\text{ child of }a} b\). The roots are the labels with no parent. Woodruff admissibility holds if all labels are prime or if \(d\) is prime. Its other alternative uses \(U=2^{e/p}+1\) and a positive integer \(L\) satisfying

\[
 U\mid Ld\quad\text{or}\quad Ud\mid L(2^e+1),\qquad
 L\le e^8\quad\text{or}\quad
 \exists\ell\ge0,\ L\le2^\ell\text{ and }16\ell^2\le e.
\]

The multiplier must meet one divisibility condition and one size condition. This includes the unscaled choices from [Vervain](../vervain/VervainSide.lean) by taking \(L=1\). The scaled choices are defined in [WoodruffSide](../woodruff/WoodruffSide.lean).

[nettle_least and nettle_leaf](../nettle/NettleForest.lean) give \(m=2^h-1\) and \(h\ge3\). Thus the primality of \(m\) suffices for that of \(h\), since a proper factor \(1<b<h\) of \(h\) gives a proper divisor \(2^b-1>1\) of \(m\). In particular all prime-labelled forests meet the primality requirement. For composite labels it must be checked separately. [fern_forest](../fern/FernForest.lean) gives \(4h\le e+1\), so \(G\ge3\), \(G\) is odd, and \(e\ge11\).

For the original witnesses, [camellia_decode](../camellia/CamelliaDecode.lean) supplies a prime-labelled forest with exactly the same \(d,h\). Data makes \(e\) odd. Consequently \(E(N,Z)\subseteq E_F(N,Z)\).

## Checked inputs and choice of scale

The following inputs suffice.

* Data gives \(e\equiv1\pmod6\). [camellia_leaf](../camellia/CamelliaDecode.lean) gives primality of \(h\) for every witness. [fern_candidate](../fern/FernForest.lean) gives \(4h\le e+1\). Thus \(3\le G\), \(G\) is odd, and \(1\le h\le e\).
* A witness with \(e+15<4h+\lfloor\log_2 e\rfloor\) gives [PoppyBad](../poppy/PoppyData.lean) \(e,d\). For such a pair, [tansy_factor](../tansy/TansyCoefficient.lean) gives

  \[
     e<128a^4(\lfloor\log_2 e\rfloor-12)
  \]

  for every \(p>1\) dividing \(e\) and every \(a\ge\max(256,p)\). The subtraction in the Lean statement is natural subtraction.
* [umber_growth](../umber/UmberGrowth.lean) gives \(128\cdot16\cdot25(r+1)^3\le2^r\) whenever \(r\ge32\).
* For a nonempty forest as above, [woodruff_factor](../woodruff/WoodruffFactor.lean) gives \(e<256a^4G\) whenever \(p>1\) divides \(e\), WoodruffAdmissible holds for that \(p\), and \(a\ge\max(256,p)\).

For \(t<320\), (1) follows from \(|E|\le N\) and \(Z\ge1\). Henceforth let \(t\ge320\) and put

\[
 r=\lfloor t/10\rfloor,\qquad X=2^r,\qquad D=X^2,\qquad M=128 D^4 t .
\]

Then \(r\ge32\), \(t\le11r\), \(D^4=2^{8r}\le N\), and

\[
 r^2 M\le128\cdot10(r+1)^3\,2^{8r}\le2^{9r}\le N. \tag{3}
\]

We allow every \(e\le M\) in the exceptional set at a total cost of at most \(M\).

Take a witness with \(e>M\) and \(G=g\le Z\). Since \(e>2^{8r}\) and \(Z\le t/2<5(r+1)\), we have \(\lfloor\log_2 e\rfloor\ge8r\ge g+12\). This proves the strict failure required by Tansy. Also \(e>4D+Z\), so \(4h=e+4-g>4D\). Therefore the prime \(h\) exceeds \(D\).

For prime \(e\), both primes \(h,e\) now exceed \(D\). For original witnesses with composite \(e\), if a prime \(p\le D\) divided \(e\), Tansy with \(a=D\ge256\) would give \(e<128D^4t=M\).

For a direct proof covering the whole forest extension, \(h>D\) follows from the same inequality \(e>4D+Z\). Suppose a composite \(e>M\) has any prime divisor at most \(D\). Then \(1<p=\operatorname{minFac}(e)\le D\), so woodruff_factor with this \(p\) and \(a=D\) gives

\[
 e<256 D^4 G\le256D^4 Z\le128D^4t=M,
\]

a contradiction. This argument uses the assumption \(2Z\le t\). It requires admissibility only at the least prime factor and is independent of the strict logarithmic failure used by Tansy.

Thus throughout \(E_F(N,Z)\) above \(M\), **neither \(h\) nor \(e=4h+g-4\) has a prime divisor at most \(D\)**. The rest of the proof counts possible \(h\) for fixed \(g\).

## A second moment for two linear forms

Fix an odd \(3\le g\le Z\). Set \(\delta=|g-4|\ge1\) and \(R=6\delta\). For every prime \(p\le D\) with \(p\nmid R\), mark the residues of \(x\) satisfying

\[
 x\equiv0\pmod p\qquad\text{or}\qquad4x+g\equiv4\pmod p.
\]

These are exactly two distinct residues. Indeed \(p\ge5\) makes \(4\) invertible, and \(p\nmid\delta\) makes the second residue nonzero. The primes 2 and 3 and all prime divisors of \(\delta\) are omitted throughout the sieve. The sign of \(g-4\) causes no difficulty even at \(g=3\).

Let \(S_g\) be the integers \(1\le x\le N\) avoiding every marked residue. Define

\[
 f_p(x)=\frac2p-\mathbf1_{\{x\text{ marked modulo }p\}},\qquad
 F_b(x)=\prod_{p\mid b} f_p(x)
\]

for \(b\) in the set \(\mathcal B\) of positive squarefree integers through \(D\) coprime to \(R\). Products run over distinct primes and \(F_1=1\). Write \(\omega(b)\) for the number of distinct prime divisors. Set

\[
 H=\sum_{b\in\mathcal B}\frac{2^{\omega(b)}}b,\qquad
 T(x)=\sum_{b\in\mathcal B}F_b(x).
\]

Here \(H\ge1\) from \(b=1\), and \(T(x)=H\) on \(S_g\). The complete residue averages of \(f_p\) and \(f_p^2\) are \(0\) and \(2(p-2)/p^2\) respectively. Also \(|f_p(x)|\le1\).

For \(b,c\in\mathcal B\), put \(L=\operatorname{lcm}(b,c)\). As \(L\) is squarefree, the Chinese remainder theorem factors the average of \(F_b F_c\) over one period of length \(L\) into the local averages. If \(b\ne c\) there is a prime dividing exactly one, whose local average is zero. If \(b=c\) the average is

\[
 \prod_{p\mid b}\frac{2(p-2)}{p^2}
 \le\prod_{p\mid b}\frac2p=\frac{2^{\omega(b)}}b .
\]

Divide the interval \(1,\ldots,N\) into full periods and a tail of length less than \(L\). The tail contributes at most \(L\le D^2\), since \(|F_bF_c|\le1\). There are at most \(D^2\) ordered pairs. Expanding the square gives

\[
 |S_g| H^2\le\sum_{x=1}^N T(x)^2\le NH+D^4\le2NH.
\]

Thus

\[
 |S_g|\le 2N/H. \tag{4}
\]

## Lower bound for the sum over squarefree integers

Define

\[
 A=\sum_{\substack{1\le a\le X\\(a,R)=1}}\frac1a,\qquad
 \sigma_{-1}(R)=\sum_{m\mid R}\frac1m .
\]

Consider the ordered pairs \((a,b)\) in \(A^2\), with weight \(1/(ab)\). If \(ab\) is squarefree it belongs to \(\mathcal B\) since \(ab\le X^2=D\). Each squarefree integer \(c\) has \(2^{\omega(c)}\) ordered positive factorizations, by assigning each of its prime factors to one of the two entries. Thus \(H\) bounds the weight of the squarefree products from above.

For each prime \(p\nmid R\) the weight in \(A\) of multiples of \(p^i\) is at most \(A/p^i\), by dividing out \(p^i\). If \(ab\) fails to be squarefree then for some prime \(p\ge5\) we have \(p^2\mid a\), \(p^2\mid b\), or \(p\mid a\) and \(p\mid b\). Hence the total weight lost is at most

\[
 3A^2\sum_{m=5}^{X}\frac1{m^2}
 \le3A^2\sum_{m=5}^{X}\left(\frac1{m-1}-\frac1m\right)
 \le\frac34 A^2 .
\]

It follows that \(H\ge A^2/4\).

To compare \(A\) with the full harmonic sum, factor each \(1\le n\le X\) as \(n=s^2 b\) with \(b\) squarefree. Let \(m=\gcd(b,R)\) and \(a=b/m\). Then \(m\mid R\), and \(\gcd(a,R)=1\) by squarefreeness of \(b\). We have \(a,s\le X\), and each chosen triple \((s,m,a)\) determines \(n\) uniquely. Therefore

\[
 \frac r2\le\sum_{n=1}^{2^r}\frac1n
 \le\left(\sum_{s=1}^X\frac1{s^2}\right)\sigma_{-1}(R) A
 \le 2\sigma_{-1}(R)A .
\]

The lower bound uses the \(r\) intervals \(2^{i-1}<n\le2^i\), each contributing at least \(1/2\). For the upper bound, sum \(1/s^2\le1/(s-1)-1/s\) from \(s=2\) onward. Consequently \(H\ge r^2/(64\sigma_{-1}(R)^2)\). From (4),

\[
 r^2 |S_g|\le128N\,\sigma_{-1}(6|g-4|)^2. \tag{5}
\]

## Average over the gap

For every positive integer \(Y\), expanding the divisor sums and splitting the ordered pairs of divisors at \(a\le b\) gives

\[
 \begin{aligned}
 \sum_{m=1}^Y\sigma_{-1}(m)^2
 &\le 2\sum_{1\le a\le b\le Y}\frac1{ab}
          \#\{m\le Y\mid 1\le m,\ b\mid m\}\\
 &\le 2Y\sum_{a=1}^Y\frac1a\sum_{b=a}^Y\frac1{b^2}
 \le 8Y .
 \end{aligned}
\]

The first inequality drops the condition \(a\mid m\). For \(a=1\) the inner sum is at most 2. For \(a\ge2\) it is at most \(1/(a-1)\le2/a\) by telescoping. The last inequality then uses \(\sum_{a\le Y}a^{-2}\le2\).

As \(g\) runs through odd integers from 3 to \(Z\), each \(R=6|g-4|\) occurs at most twice, and \(1\le R\le6Z\). Thus the sum of \(\sigma_{-1}(R)^2\) over these gaps is at most \(96Z\). At fixed \(g\) each admissible \(h\) determines just one \(e=4h+g-4\). By (3) and (5),

\[
 r^2 |E(N,Z)|\le r^2 |E_F(N,Z)|\le r^2 M+128\cdot96NZ\le12{,}289NZ .
\]

Multiplying by \(121\) proves (1), since \(t\le11r\) and \(121\cdot12{,}289=1{,}486{,}969\). By [quill_unique](../quill/QuillPointwise.lean), (1) also bounds the number of distinct **PoppyBad pairs** \((e,d)\) with \(e\le N\) and \(G\le Z\). For this corollary the strict logarithmic failure is required even on the initial interval through \(M\).

Finally the Mathlib theorem Chebyshev.pi_ge gives

\[
 \pi(N)\ge\frac{N\log 2-\log(N+1)}{\log N}
 \ge\frac{N}{2(t+1)}\ge\frac{N}{3t}
\]

for \(t\ge320\). Here \(\log\) is natural, \(N+1\le2^{t+1}\), and \(t+1\le N/2\). This yields (2).

## Proposed Lean work

1. Prove the one-prime mean and square mean over ZMod \(p\) with the hypotheses \(p\) prime and \(p\nmid 6|g-4|\). Next prove the product average by induction over the prime divisors of \(L\), using ZMod.chineseRemainder. The key first target is the zero off-diagonal average for distinct squarefree \(b,c\) with \(\gcd(bc,R)=1\).
2. Transfer the complete averages to intervals using full periods and a remainder. Prove (4) for finite sums with rational or real coefficients. All subsequent bounds through (1) use finite sums only.
3. Prove the harmonic estimates separately. Nat.sq_mul_squarefree_of_pos in Mathlib.Data.Nat.Squarefree supplies the factorization of \(n\). Establish the weighted count of pairs whose product is squarefree, the bound \(H\ge A^2/4\), and the second moment of \(\sigma_{-1}\).
4. Formalize (5), sum over \(g\), and transfer to \(E_F\). Use woodruff_factor at the least prime factor for composites and camellia_decode for inclusion of the original witnesses. The independent transfer through tansy_factor needs PoppyBad for \(e>M\). Prove (1) before introducing any real logarithms.
5. Derive (2) with Mathlib.NumberTheory.Chebyshev. A convenient integer version is \(t\,|E(N,Z)|\le4{,}500{,}000\,Z\,\pi(N)\) for \(t\ge320\). Then any positive integer \(k\) with \(4{,}500{,}000\,kZ\le t\) gives \(k|E(N,Z)|\le\pi(N)\).
