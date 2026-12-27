# Erdős 1052 · Long blocks with restricted prime factors at the endpoint

For any natural numbers $K,B,L,N$ there is an integer $E>B+L$ with the following properties.

* $E\equiv1\pmod 8$. Every prime divisor $p$ of $E$ exceeds $N$ and satisfies $p\equiv1\pmod 6$.
* Every prime $h$ with $4h\le E+1$ satisfies $4h+K\lfloor\log_2 E\rfloor+L\le E$.

[ags_endpoints](AgrostemmaComplete.lean) proves both statements unconditionally. In particular, there are arbitrarily large such endpoints. The prime condition forbids primes in the interval

$$
\left(\frac{E-K\lfloor\log_2 E\rfloor-L}{4},\,\frac{E+1}{4}\right].
$$

## Application to the restricted case

Write $e=\nu_2(n)$ and $h=\mathrm{bayHeight}(d)$. Assume **FiveNoFive.Data n S** and **CamelliaFree n S d**, the [five-prime case with zero odd cost](../2026-12-22/ember-next/camellia/README.md). Then [ags_blocks](AgrostemmaComplete.lean) gives the same endpoint conditions on $E$ together with the bound

$$
4h+K\lfloor\log_2 e\rfloor\le e
\quad\text{whenever}\quad E-L\le e\le E.
$$

The earlier results give primality of $h$ and $4h\le e+1$. Apply the prime condition above, use monotonicity of the logarithm and subtract the allowance $L$.

The block contains $L+1$ positions and works at every width. The improvement over [Ageratum](../2026-12-27-ageratum/README.md) is that the **top endpoint** meets the [necessary prime-divisor condition](../2026-12-27-adenium/README.md) even with an arbitrarily high cutoff. The smaller exponents need no restriction on their factors. This establishes neither the existence of a qualifying number in the block nor a bound for every sufficiently large exponent. The general height and cost bounds and Erdős 1052 remain open.

## Construction

1. Choose $C=12K+3$ and a large $x=2^{2t}$ using [the growth estimates](AgrostemmaGrowth.lean). The [shifted sieve](AgrostemmaSpares.lean) chooses $w$ so that for $w\le n\le Cx$ all but at most $\lfloor x/t\rfloor$ offsets have a small prime dividing $n-w$ or a middle prime dividing $n$.
2. Write $E=4H+1$ and aim to make $H-(n-w)$ composite. The [residue system](AgrostemmaSystem.lean) prescribes $E$ congruent to $1$ at small primes and $1-4w$ at middle primes. Each exceptional $n$ gets a distinct prime $q$ between $x^2$ and $x^4$ with residue $1+4(n-w)$. All prescribed residues are nonzero, and the product of the moduli is at most $2^{10x}$.
3. Realize the residues with $E=U^2+UV+V^2$, $U=8X$, $V=8Y+1$. The [finite-field lemma](AgrostemmaNorm.lean) supplies local representatives with $V$ nonzero. The [Chinese remainder construction](AgrostemmaLift.lean) also forces $X\equiv1\pmod V$ so $U,V$ are coprime. For each prime divisor $p$ of $E$, we have $p>x$ and $U/V$ has [order three modulo $p$](AgrostemmaEligibility.lean). Thus $p\equiv1\pmod 6$.
4. Each [reflected candidate](AgrostemmaReflect.lean) has a proper prime divisor. The factor 2 uses $E\equiv1\pmod 8$ directly. The [combined construction](AgrostemmaBuild.lean) gives $4h+4Cx\le E+4x$ for every prime with $4h\le E+1$. Since $E<2^{45x}$ and $L\le x$, this leaves room for the full logarithmic term and the block length.

## Calculation and verification

For $X=2,Y=74$ the norm is $361393=523\cdot691$. For $N=500$ both factors qualify. The largest prime with $4h\le E+1$ is $90313$, leaving $E-4h=141$. The required allowance for $K=4,L=32$ is $4\cdot18+32=104$. This is an example of the arithmetic conditions on the endpoint.

The [independent check](check.py) verifies the example, enumerates 4,388 nonzero residues at primes 5 through 211, tests a primitive lift at six primes and examines 20,125 offsets with reduced cutoffs. These [small calculations](independent.log) test individual steps. The large factorial parameters are used only in the general proof.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 9 modules and 23 matching named axiom reports. The [kernel replay](kernel.log) checked all 104 declarations, including 103 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md) and [Ageratum](../2026-12-27-ageratum/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AgeratumConsecutive and its imports already available, use `PREBUILT=1 bash verify.sh`.
