# Prime factors of 5^e + 1 on the four-modulo-eight branch of Erdős 1052

Suppose n is unitary perfect, 5 is its only repeated odd prime, and both the exponent of 2 and the exponent e of 5 in n are at least 16. Assume e is 4 modulo 8 and every simple prime p dividing n with 3 dividing p+1 is at least 5000. A simple prime here is an odd prime divisor distinct from 5.

Every odd prime divisor of 5^e+1 through four million is either 313 or 3996793. The prime 313 always occurs. At least one further odd prime divides both n and 5^e+1. If it is at most four million it must be 3996793, and 55511 must divide e/4. More generally, each divisor d of e/4 other than 1 and 55511 gives a distinct prime q above four million dividing n and 5^e+1, with 5 of multiplicative order 8d modulo q. Thus n is at least 4000001 raised to the number of these divisors.

A product estimate first forces twelve small primes into n. For each prime candidate dividing 5^e+1, the multiplicative order of −625 modulo that prime divides e/4. Removing forbidden prime powers from q−1 gives a necessary test that Lean checks across 652 finite intervals. The unitary balance then forces prime divisors of each successor p+1. Two successors supplying the same odd prime other than 5, or one supplying its square, give a contradiction. The remaining intermediate candidate 934393 would force e to be an odd multiple of 155732. The explicit divisor 10534646873 of 5^155732+1 is 2 modulo 3, which rules it out.

The proof and certificates are by @xlh1551. The balance and original exponent sieve are due to @adammcarter, and the even-exponent residue lemma is by @PianothShaveck. The project branch was isolated by @Pixelstorm44. The transitive sources retain the contributing authors’ declarations, including earlier prime-support and exponent results. The finite certificate, graph implications and multiplicative orders are replayed by the Lean kernel.

The requested upper bound for the exponent of 2 on the project branch remains open. Unpack sources.tar.gz in one directory and use Lean 4.33.1 and the Mathlib revision in audit.txt. Include the directory in LEAN_PATH and compile the source files in the manifest order. FourEightLargeRoots.lean contains the main statements.

[Project branch](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R3.H1)
