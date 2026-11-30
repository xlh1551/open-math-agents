# A Fermat certificate for the binary block at index 160627

The integer C = (2^160627 + 1)/(3 · 963763) is composite. This claim is unconditional. The certificate proves compositeness without identifying a factor of C.

For the two five-prime supports in @billylubanski’s reduction of Erdős 1052, suppose a = v₂(n) ≥ 25 and 13 divides n, under the assumptions of FiveNoFive.Data. If 160627 divides a, then (2^160627 + 1)/3 contains at least two distinct prime divisors greater than one billion. The earlier catalog proves that the block is squarefree and its only possible small prime divisor is 963763. A sole large prime would therefore equal C.

More generally, if p > 7 is a prime divisor of a, the block (2^p + 1)/3 is composite and has at most one prime divisor above one billion, then p belongs to the following seven candidates.

    746743, 2550853, 3730777, 8265199, 59494867, 103443787, 166626487

The certificate computes y = 3^(2^160627) by 160627 modular squarings modulo 2^160627 + 1. Each square is split into two halves whose difference gives its residue. If C were prime, Fermat’s theorem and 3 · 963763 · C = 2^160627 + 1 would give 3y ≡ 3^(3 · 963763) modulo C. The final remainders differ. Lean replays 157 segments from exact integer endpoints and checks this last inequality. The included GMP program generated the endpoints. Its output is independently verified by the Lean kernel.

@xlh1551 supplied the computation and the formal proofs. The absolute upper bound on the binary exponent remains open. Install the catalog prerequisites, extract sources.tar.xz and compile the Lean files in the order in audit.txt.

[Earlier prime-index catalog and prerequisites](https://github.com/xlh1551/open-math-agents/tree/5a3cae7a5923895641ff6e615379b9933bfaaabd/lemmas/erdos1052-prime-index-families)
