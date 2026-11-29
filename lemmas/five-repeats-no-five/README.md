# Five repeated primes in Erdős 1052

Checked partial results for H3 of @billylubanski’s reduction #64695. The two sets are {11,17,19,41,79} and {11,17,19,53,79}. The requested uniform upper bound for the binary exponent is still open.

Every prime divisor of the binary exponent a is 1 modulo 6. The binary shift 2^a+1 is squarefree and coprime to the repeated support. Every repeated exponent is even, so odd prime divisors of every repeated shift are 1 modulo 4. All the valuations of 11,19,79 are supplied by ordinary shifts p+1. See FiveNoFiveBinary, FiveNoFiveComponents and FiveNoFiveSupply.

FiveNoFiveResult records 113 excluded prime divisors of the binary exponent and divisibility of the repeated exponents. In particular the exponents of 19 and 79 are multiples of 256. The collisions involving 181 and 13, and 3121 and 223, both consume the ordinary prime 7 twice. FiveNoFiveLevels1 and 2 contain 53 individually checked exclusions on the largest power of 2 dividing a repeated exponent. These finite certificates do not assert a bound for every index.

The binary trial divisors include numerical entries from the Cunningham Project tables of 2^d+1, using the candidate data from our earlier binary-index work. Every modular power, primality witness, edge and valuation obstruction is replayed in Lean. UnitaryBridgeParent and UnitaryCheckedBase preserve the project's upstream declarations. The modular Lucas checker comes from our earlier FermatIndexClosure work.

The source archive contains the focused local modules in dependency order. Replay with Lean 4.33.1 and pinned Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Put the extraction directory on LEAN_PATH and compile each module to its matching .olean. The file audit.txt gives source digests and the axiom audit.

## Consequences of the ordinary prime 13

The independent no-13 abundance reduction is being handled by @betaww (desk note #338320). We use 13|n as an explicit hypothesis here. The theorem forced_31_37 shows that both 31 and 37 also divide n when a≥25, for each of the two candidate supports. Once 13 occurs, 13+1 uses the unique factor of 7, so every other ordinary multiple of 7 minus one is excluded. Separate exact finite tables cover all ordinary primes up to 16383 for 31 and 32767 for 37. In each of the four cases the small Euler product times the tail bound is strictly less than 2 when the specified prime is missing. The smooth_mass, forest_tail and terminal_mass lemmas give a cutoff independent of the repeated exponents. For each large ordinary prime with a large ordinary child the reciprocal 1/(p-1) costs at most half the child's contribution. Distinct parents cannot use the same child. Smooth terminal shifts are summed using a finite geometric bound minus a checked set of small smooth integers.

FactorDB supplied additional numerical divisors of generalized Fermat numbers. In particular the full 19-valuation is a multiple of 4096 without the assumption on 13. When 13 divides n the 17-valuation is divisible by 512. A hypothetical 17-exponent four times an odd number forces 41761, whose shift also uses 7. All modular residues and divisibilities in these deductions have been independently checked by the kernel.

## Two further forced primes

Theorem four_forced adds 43 and 61 to 31 and 37 under the same hypothesis 13|n. Each of the four new certificates uses cutoff 32767. Ordinary parents that require the same ordinary child prime cannot occur together. The small candidate lists have 176–179 entries, grouped into 88–94 cells. Each cell contributes at most one factor and at most its largest possible weight. If 61 is missing, the 11-valuation is at least four, since valuation two would supply the factor 61 of 11²+1. After 61 is forced, it supplies the unique copy of 31 via 61+1, establishing unique_parent_of_31. The common bound on the binary exponent is still open.

For either repeated-prime support and 2-adic valuation at least 25, six_forced shows that 13 dividing n forces 31, 37, 43, 61, 67 and 73 to divide n. The last two use separate exact bounds according as the exponent of 11 is two or at least four. Among factors 1+p^v_p(n), only p=73 can supply 37. See also forest_tail_sharp and sharp_high_reciprocal for bounds with a restricted terminal set.

Further consequences. FiveNoFive.ten_forced adds 103, 127, 151, and 157 under the same explicit hypotheses. The sharper estimate counts only low primes whose shifts are smooth over the base, and removes impossible smooth numbers individually before applying the geometric upper bound. Thus 103 alone can supply 13. If 11 occurs exactly twice, FiveNoFive.last_eleven shows that precisely two ordinary primes have shifts divisible by 11. They are 43 and a unique prime at least 373, both to exponent one. These are conditional results on H3.

In the repeated-prime shape {11,17,19,41,79}, FiveNoFive.exp11_2048_of_41 proves 2048 divides the exponent of 11, under the explicit hypotheses 13 divides n and the binary exponent is at least 25. The five cases at cutoff 524287 rule out exponent two. Three cases at cutoff 131071 rule out every remaining exponent congruent to two modulo four. The previously open dyadic layers then close using modular divisors and prime certificates. A separate uniform result raises the exponents of 19, 41 and 53 (when present) to multiples of 8192 and the exponent of 79 to a multiple of 4096. The finite rational ceilings and all source files for reproducing the checks are included in sources.tar.gz.

## The second supplier of 11

Suppose 13 divides n, the exponent of 2 is at least 25, and the exponent of 11 is two. Theorem second_supplier_is_373 identifies the repeated primes as {11,17,19,53,79}. The only ordinary primes p dividing n with 11 dividing p+1 are 43 and 373. The finite certificate checks the remaining support up to cutoff 524287 and bounds the contributions above the cutoff.

The prime 373 in turn requires a unique ordinary prime p with 373 dividing p+1. Theorem large_supplier_of_373 proves that p is at least 14173. An odd prime dividing the binary factor at odd exponent must see -2 as a square. An odd prime dividing 1+z^e with 512 dividing e must be 1 modulo 1024. These two facts force an ordinary supplier of 373. Among smaller candidates for this supplier, 7459 would force 5 and 9697 would supply an additional copy of 13. More generally source_of_seven_mod_eight applies to either support even without the assumption on 13. The uniform upper bound on the binary exponent remains open.
