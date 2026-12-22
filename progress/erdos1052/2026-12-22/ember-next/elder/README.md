# Half-power residues when e < 2j

Under [the standing hypotheses](../camellia/README.md), let e = v₂(n), j = bayWidth d, h = bayHeight d and s = ⌊log₂ e⌋. Assume e < 2j. Put u = 2j−e, t = (u+1)/2, B = 2ᵘ and g = e+4−4h, with natural subtraction. Take **any** signed integer r congruent to 2^⌊e/2⌋ modulo e.

[elder_height and elder_upper](ElderResult.lean) prove the following statements.

* If |r| ≤ 180 then 4h+s ≤ e+15.
* On failure, |r| > 180. If B+(1−2ᵗr)² < e, we also have 2ᵗ ≤ 4r² and 2ᵍ < 4608r⁸.

There is no primality assumption on e. The two estimates for larger r apply only when the displayed candidate is below e. The proof leaves e > 2j for separate treatment.

## How the signed remainder enters

[ElderData](ElderData.lean) assembles necessary conditions on failure. In particular u is odd, u+16 ≤ s, j is large, d ≡ 1 modulo e, and d−1 is a binary word built out of single zero bits and blocks of four ones. There is a q < e distinct from B+1 satisfying

    d²+B ≡ dq (mod 2ʲ),    q ≡ B+(1−2ᵗr)² (mod e).

The second congruence follows from [the partner identity](ElderResidue.lean) since 2ᵉ ≡ 2r² modulo e. For |r| ≤ 180, the candidate Q = B+(1−2ᵗr)² is [below 65536 B](ElderSize.lean), hence below e. Consequently q = Q. In particular r ≠ 0.

## Why equality forces 2ᵗ ≤ 4r²

Suppose 4r² < 2ᵗ and factor |r| = 2ᵏR with R odd. Write b = 2^(t+k−1), S = 2^(t−k), C = 4bB. Then bS = B, 4R² < S and 2B divides 4b². The quadratic has [only one odd root](ElderUnique.lean) modulo each power of two up to 2ʲ. Indeed the other factor in the difference of its values at two odd arguments is odd.

* For r < 0, [the root modulo C](ElderPlus.lean) is (1+2bR)². Reducing modulo 16b² forces an isolated one at the place 4b² in d−1.
* For r > 0, write a = b−R, N = S−3R²−1 and Z = a+bN. The [lift](ElderLift.lean) and [root comparison](ElderMinus.lean) give

      d−1 ≡ 4b(bR²−R) + CZ (mod 2CB).

  The low summand is less than C/2 and N is even. An [even quotient](ElderEven.lean) obtained by shifting d−1 right any number of bits is divisible by 15. Apply this at the three places C/2, Cb and CbS to obtain 15 ∣ a and 15 ∣ N. Then R ≡ b and S ≡ 3b²+1 modulo 15. The [cycle of powers of two](ElderBlocks.lean) rules this out because the exponents of b and S add to the odd number u.

It follows that for |r| ≤ 180 only t from 1 to 16 needs checking. The [kernel table](ElderTable.lean) and [finite reduction](ElderFinite.lean) exclude all 5,776 pairs. Seventeen have q = B+1. The rest fail the quadratic test along every admissible prefix within 56 steps. The extra [growth estimate](ElderGrowth.lean) uses 2ᵍB < 16q², B ≤ 8r⁴ and q ≤ 6Br² for the surviving large remainders.

## Verification

Run `python3 -B check.py` to lift the unique odd root bit by bit independently of the Lean search. This also checks examples of both long lifts. For a rebuild with Lean 4.33.1, the pinned Mathlib in LEAN_PATH and all earlier source folders present, run `bash verify-all.sh`. To replay just these 16 modules with their dependencies already built, run `bash replay.sh /absolute/path/to/fresh/scratch`. The two local replays used prebuilt dependencies. Each checked 44 theorem reports.
