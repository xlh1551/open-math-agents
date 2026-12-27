# Erdős 1052 · Height bounds across two exponent intervals

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** as in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). Write $e=\nu_2(n)$, $h=\mathrm{bayHeight}(d)$ and $s=\lfloor\log_2 e\rfloor$. For each interval below, **every admissible exponent in it satisfies $4h+s\le e+15$**. The new proofs do not require a factorization of $e$ or a restriction on the width of $d$.

Set $X=3^{374}$. Each interval includes both endpoints.

| Parameter $P$ | Center $E$ | Range of $e$ | $s$ | Stronger inequality | Lean proof |
|---|---|---|---|---|---|
| $1+12\cdot2517907X$ | $P(3P-2)$ | $E-256\le e\le E+256$ | 1236 | $4h+1248\le e$ | [ado_first_interval](AdonisFirst.lean) |
| $1+24\cdot6507X$ | $P(7(P-1)/2+1)$ | $E-512\le e\le E+512$ | 1221 | $4h+2560\le e$ | [ado_second_interval](AdonisSecond.lean) |

The intervals contain 513 and 1,025 integers. Just 85 and 171 respectively are $1$ modulo $6$, a necessary condition on $e$. Both factors defining each center are also $1$ modulo $6$. The [residue filter](../2026-12-27-adenium/README.md) can exclude further exponents. These counts make no assertion that any example satisfying the full hypotheses exists.

## Why one list works for an interval

Choose a target saving $T$, a starting height $H\equiv1\pmod4$ and a list of length $L$. The [general bound](AdonisHeight.lean) requires

$$
13T+160\le e,\qquad 4H+T\le e+16L,\qquad e+1<4H+16.
$$

If $4h+T>e$, then $13h\ge3e+40$. The phase argument adapted from Lotus forces $h\equiv1\pmod4$. The Fern bound gives $4h\le e+1$, so $h\le H$. The lower inequality for $e$ gives $H<h+4L$. Thus $h$ must be one of $H,H-4,\ldots,H-4(L-1)$. Camellia requires $h$ to be prime.

The [certificate checker](AdonisCheck.lean) rules out prime heights on this list. Each positive entry is a proper divisor greater than one. Each zero calls a [base-2 Fermat test](AdonisReject.lean) using binary powering proved correct in Lean. Failure proves compositeness. The numerical proofs use Lean kernel reduction. The two endpoint checks show that the same list suffices throughout the corresponding interval.

| Interval | Candidate heights | Proper divisors | Failed Fermat tests |
|---|---|---|---|
| First | 110 | 100 | 10 |
| Second | 224 | 199 | 25 |

The [independent check](check.py) reads the lists from the Lean sources, tests each entry and enumerates every candidate height for every integer in each interval. It verifies that these sets agree exactly. It also checks prime certificates for the factors defining the centers, which the Lean proofs do not need. See the [output](independent.log).

The estimates outside these intervals, the general cost bound and Erdős 1052 remain open.

## Reproducing the checks

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [build with original upstream imports](original.log) on five new modules with 15 matching named axiom reports. The [kernel replay](kernel.log) checked 83 constants including all 64 theorem declarations, with generated declarations included in that count. It omitted two compiler-generated partial recursion helpers from the replay environment. The proof modules use only the first ten groups of the [December 26 dependencies](../2026-12-26/dependencies.tar.xz), through SapDependency009. Earlier imports were prebuilt for replay.

Place Lean 4.33.1 on PATH and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on LEAN_PATH. Run `bash verify.sh` here. This checks the manifest, reruns both audits, builds the [portable base](../2026-12-26/portable-base.tar.xz) and ten dependency groups, replays the five modules and compares the kernel log. With SapDependency009 and its imports already on LEAN_PATH, use `PREBUILT=1 bash verify.sh`. To rebuild the ten groups against the original upstream modules already on LEAN_PATH, use `CAMELLIA_FULL_UPSTREAM=1 bash verify.sh`.
