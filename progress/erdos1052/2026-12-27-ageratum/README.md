# Erdős 1052 · Arbitrarily long blocks with any logarithmic saving

Choose any natural numbers $K,B,L$. There is a starting exponent $E>B$ such that **every qualifying case with $E\le e\le E+L$ satisfies**

$$
4h+K\lfloor\log_2 e\rfloor\le e.
$$

Here $e=\nu_2(n)$ and $h=\mathrm{bayHeight}(d)$. [agr_blocks](AgeratumBlocks.lean) assumes **FiveNoFive.Data n S** and **CamelliaFree n S d**, the [five-prime case with zero odd cost](../2026-12-22/ember-next/camellia/README.md). The same block works at every width and requires no factorization of $e$.

The block has $L+1$ integer positions. Its location can depend on all three parameters. The proof gives no density estimate and does not guarantee a qualifying witness in any such block. In particular the [necessary conditions on prime divisors of the exponent](../2026-12-27-adenium/README.md) still apply. The general height and cost bounds and Erdős 1052 remain open.

## An unconditional prime-gap theorem

[agr_consecutive](AgeratumConsecutive.lean) gives a separate conclusion with no unitary-perfect-number hypotheses. For all natural $K,B,L$ there are consecutive primes $B<p<q$ with

$$
q-p>K\lfloor\log_2 p\rfloor+L.
$$

This is a formal proof of the classical unboundedness of prime gaps relative to the logarithm. The argument first produces a long run of nonprimes, then takes the nearest primes on its two sides. No claim of novelty for the prime-gap theorem is intended.

## How the proof works

1. **Translate a prime gap into a height bound.** The earlier Camellia and Fern results give primality of $h$ and $4h\le e+1$. Suppose $A+1,\ldots,A+Cx$ are all nonprime. For $e\le4(A+Cx)$, integrality gives $h\le A+Cx$, so in fact $h\le A$. The [interval argument](AgeratumBridge.lean) takes the last $L+1$ exponents through $4(A+Cx)$. Choosing $C=2K+1$, $x\ge L$ and keeping that endpoint below $2^{7x+1}$ gives the desired saving.
2. **Choose a common shift.** Put $M=C!$, $D=2^{16CM}$ and $Q=D!$. Set $x=2^{2t}$ with $t$ large compared with $D!$. For a fixed prime offset $n\in(x,Cx]$, the values $n+Mj$ for $0\le j<Q/M$ occupy distinct positions in an interval of length $Q$. At most $\varphi(Q)$ are coprime to $Q$. A [dyadic divisor-sum bound](AgeratumTotient.lean) gives $8C M\varphi(Q)\le Q$. [Averaging](AgeratumAverage.lean) selects one $z=Mj$ leaving at most a $1/(8C)$ fraction of these prime offsets uncovered.
3. **Cover the other offsets.** Prescribe $A\equiv z$ for primes through $D$ and $A\equiv0$ for primes in $(D,x]$. An offset with a factor in that middle range is covered. A composite offset with a prime factor above $x$ has a small cofactor, also covered. [Squarefree decomposition](AgeratumSmooth.lean) bounds the number of offsets supported entirely on primes through $D$. Combining this with the prime-offset count leaves at most $\lfloor x/t\rfloor$ [exceptional offsets](AgeratumOffsets.lean).
4. **Assign distinct larger primes.** [Prime-counting estimates](AgeratumPrimes.lean) provide enough primes in $(x,x^2]$ to give each exception its own divisor. The [Chinese remainder theorem](AgeratumCRT.lean) gives $A>x^2$, making each assigned divisor proper. The [period estimate](AgeratumGap.lean) gives $A\le x^2+2^{6x}$. The [parameter choices](AgeratumGrowth.lean) ensure the desired endpoint size and allow any lower threshold $B$.

The lower prime-count estimate follows the earlier Anise binomial argument. The upper estimate uses Mathlib's primorial bound. All parameters are finite. The factorial sizes are too large for a practical search.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 11 modules and 34 matching named axiom reports. The [kernel replay](kernel.log) checked all 96 declarations, including 94 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

The [independent check](check.py) tests the totient inequality and reconstructs four smaller covering examples with reduced cutoffs. It also checks a numerical prime gap and the height implication across 33 exponents. The [sample calculations](independent.log) illustrate the proof steps. Lean verifies the universal statements.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on LEAN_PATH. Include Mathlib's Primorial, ChineseRemainder and other imports listed in [AgeratumPrimes](AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md) and [Adonis sources](../2026-12-27-adonis/README.md), and compare the Lean reports and kernel log.

If SapDependency009 and its imports are already on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. If AdonisHeight and its imports are also available, use `PREBUILT=1 bash verify.sh`.
