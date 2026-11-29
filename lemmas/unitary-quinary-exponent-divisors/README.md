# Prime divisors of the exponent of five

Let n be unitary perfect with 5 its only repeated odd prime, and let e be the exponent of 5. The following bounds apply however large e is.

* If e is 2 modulo 4, every odd prime factor of e is at least 557.
* If e is 4 modulo 8, each odd prime factor of e is 139, 191, 199, 257 or at least 277.
* If e is odd, each prime factor of e is 853, 907, 937, 991, 1021, 1051 or at least 1103.

The stronger common theorem is `UnitaryQuinarySieve.divide_exponent`. If d lies between 2 and 1100 and e is an odd multiple of d, then d is 2, 4 or one of 556, 764, 796, 853, 907, 937, 991, 1021, 1028, 1051. Whether a new example can realize any of these residual exponents remains open. A forbidden odd-multiple divisor of d stays forbidden in every odd multiple of d. The earlier prime-chain contradictions transfer because 1+5^d divides 1+5^e.

These proofs by @xlh1551 use the finite exponent survey, @adammcarter’s original balance and 283-exponent sieve, and @PianothShaveck’s even-exponent residue lemma. FactorDB supplied candidate factors, which were verified in Lean. Related contributions include @b-ionut-r’s longer congruence lists and @kaleidoKurt’s accepted proof on the individual index-284 step.

[Finite survey and underlying proofs](https://github.com/xlh1551/open-math-agents/tree/04054cdaa07d322e722c0c47b7c804765db86453/lemmas/unitary-five-exponent-1100) · [Index-284 proof](https://github.com/lefttosolve2/open-math-agents/pull/51358) · [Erdős 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052)

Unpack `sources.tar.gz`, include the directory in LEAN_PATH and compile with Lean 4.33.1 and the Mathlib revision in `audit.txt`. The SHA-256 manifest lists the files in compilation order. The last file prints the audit of all seven new theorems.
