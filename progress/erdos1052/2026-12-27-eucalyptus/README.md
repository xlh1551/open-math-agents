# Divisibility at 53 and ten large primes outside the binary forest

Assume *FiveNoFive.Data* for $n,S$ with $\nu_2(n)\ge17$ and $53\in S$. [EucalyptusLevels](EucalyptusLevels.lean) proves

$$262144\mid \nu_{53}(n).$$

There is no additional cost hypothesis for this step. If the odd cost $K$ of the binary forest is at most 22, then [EucalyptusComplete](EucalyptusComplete.lean) also gives at least **ten** ordinary prime divisors outside that forest of size at least $2^{21}$. At least **nine** have size at least $2^{40}$. These counts overlap. The argument leaves open whether $K\le22$ is possible.

## Five lifts

[Digitalis](../2026-12-27-digitalis/DigitalisLevels.lean) gives $2^{13}\mid\nu_{53}(n)$. If the quotient by $2^j$ is odd, then the witness in the next table divides $53^{\nu_{53}(n)}+1$. Each row yields an obstruction and therefore one more factor of 2.

| $j$ | Divisor of $53^{2^j}+1$ | Obstruction |
| ---: | ---: | --- |
| 13 | 497221633 | Its shift and $13+1$ both use 7. |
| 14 | 65537 | Its residue modulo 3 is 2. |
| 15 | 2752513 | Its shift forces 1376257, whose shift and $103+1$ both use 13. |
| 16 | 983826433 | Its shift forces the forbidden divisor 173. |
| 17 | 786433 | Its shift forces the forbidden divisor 35747. |

The forced shifts in the first and third rows would use an ordinary prime twice.

## How the exponent forces large divisors

Write $m=\nu_2(n)+1$ minus the charge at 2 of the binary forest. When $K\le22$, the price bound gives $2^m<2\cdot79^{22}$, so $m\le139$. Let $u$ count ordinary primes outside the forest of size at least $2^h$. Put the five repeated primes and these $u$ primes in one set. There are at most $m-5-u$ other outside primes. Move their contribution into the coefficient $B$, which is at most $2^{m+h(m-5-u)}$.

[EucalyptusBound](EucalyptusBound.lean) checks the coprimality required to cancel the repeated powers, including the exceptional exponent of 11 via residues modulo 624. In the [Digitalis product bound](../2026-12-27-digitalis/DigitalisBound.lean), only the $u$ ordinary primes incur a squaring. Since $53^2>2^{11}$, the divisibility result above implies that for $u\le11$,

$$1441792 < (4+m+h(m-5-u))\,2^u.$$

For $h=40$ and $u\le8$ the right side is at most 1,326,848. For $h=21$ and $u\le9$ it is at most 1,417,216. Both contradict the inequality.

## Verification

[The independent check](check.py) verifies the prime witnesses, shifts, periodic residues and extremal values with integer arithmetic. See [independent.log](independent.log). The [audit](audit.py) covers 14 named proofs in three modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [fresh portable](fresh.log) and [original project import](original.log) builds match. [Kernel replay](kernel.log) checked 47 declarations including 46 theorem declarations without omissions. The local builds used proof bodies selected from the signed prerequisite sources. The original project run retains those same intermediate modules with the original base imports.

For a full source rebuild, keep the dated folders together and run `bash verify.sh` with Lean 4.33.1 on PATH, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. The script rebuilds the earlier packages through Digitalis. With DigitalisLevels and its imports available, `PREBUILT=1 bash verify.sh` checks this package alone. That option was tested on the unpacked archive.
