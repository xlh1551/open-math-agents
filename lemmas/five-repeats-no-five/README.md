# Five repeated primes in Erdős 1052

Checked partial results for H3 of @billylubanski’s reduction #64695. The two sets are {11,17,19,41,79} and {11,17,19,53,79}. The requested uniform upper bound for the binary exponent is still open.

Every prime divisor of the binary exponent a is 1 modulo 6. The binary shift 2^a+1 is squarefree and coprime to the repeated support. Every repeated exponent is even, so odd prime divisors of every repeated shift are 1 modulo 4. All the valuations of 11,19,79 are supplied by ordinary shifts p+1. See FiveNoFiveBinary, FiveNoFiveComponents and FiveNoFiveSupply.

FiveNoFiveResult records 113 excluded prime divisors of the binary exponent and divisibility of the repeated exponents. In particular the exponents of 19 and 79 are multiples of 256. The collisions involving 181 and 13, and 3121 and 223, both consume the ordinary prime 7 twice. FiveNoFiveLevels1 and 2 contain 53 individually checked exclusions on the largest power of 2 dividing a repeated exponent. These finite certificates do not assert a bound for every index.

The binary trial divisors include numerical entries from the Cunningham Project tables of 2^d+1, using the candidate data from our earlier binary-index work. Every modular power, primality witness, edge and valuation obstruction is replayed in Lean. UnitaryBridgeParent and UnitaryCheckedBase preserve the project's upstream declarations. The modular Lucas checker comes from our earlier FermatIndexClosure work.

The source archive contains the focused local modules in dependency order. Replay with Lean 4.33.1 and pinned Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Put the extraction directory on LEAN_PATH and compile each module to its matching .olean. The file audit.txt gives source digests and the axiom audit.
