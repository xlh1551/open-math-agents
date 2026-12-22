# Nerine | Prime-square exponents

## What Lean proves

Use `FiveNoFive.Data n S` and `CamelliaFree n S d` as in [Myrtle](../myrtle/README.md). Let e = v₂(n) = p² for some prime p, j = bayWidth d, h = bayHeight d, u = |e−2j|, G = e+4−4h and s = ⌊log₂ e⌋. The upper side means e < 2j.

[NerineData](NerineData.lean) gives the following bounds **without assuming failure** of the estimate 4h+s ≤ e+15.

| Hypotheses | Conclusion |
|---|---|
| Either side | max(2u, u+G) ≥ s+10 |
| Upper | max(2u, u+G) ≥ s+11 and 8h+s+14 ≤ 2e |
| Upper and G ≤ s+1 | u+8 ≤ G and u+G ≥ s+14 |

[NerineFailure](NerineFailure.lean) shows that **if 4h+s > e+15**, then u ≥ 17, and on the upper side

    e ≥ 2^61,    G ≥ 49,    27 ≤ u ≤ G−8,    u+G ≥ s+14.

In fact Gardenia gives G ≤ s−12 and G mod 3 ≠ 2 on failure. The upper height bound gives 2G ≥ s+22, so G ≥ 34. The odd square e and odd h give G ≡ 1 modulo 8. The first possibility 41 is excluded modulo 3. Hence G ≥ 49 and s ≥ 61. The unrestricted estimate, the original cost target and Erdős 1052 remain open.

## How the bound arises

For e ≥ 361, G ≤ s+10 and u ≤ s+3, [NerineSingle](NerineSingle.lean) forces a single leaf and obtains Ivy(d−1) and 120e ∣ d−1. [NerinePeriod](NerinePeriod.lean) uses the size of d to show that the order of −2 modulo d is e. A proper divisor of odd e would be at most e/3, too small to accommodate d. Put B = 2^u, V = 2^((u+3)/2), 2K+4h = e+u, and C = 1 on the lower side and B on the upper side. As in [Lantana](../lantana/README.md), the auxiliary odd integer q satisfies 2^K < q ≤ 2^(K+2).

The two prime factors coincide, so the two congruences from Myrtle provide the same information. [NerinePartner](NerinePartner.lean) uses the positive sign of 2^⌊e/2⌋ modulo 15p to obtain

    V+q ≡ 1+B+2C  modulo 15p,     q ≡ 1+B  modulo 8.

Equality in the first congruence is impossible. On the lower side the residues modulo 4 differ. On the upper side equality forces q = B+(2^((u+1)/2)−1)². Lantana's low digit constraint then forces u ≡ 1 modulo 8, which conflicts with the range of K permitted by the size of q. The nonzero difference has magnitude at least 30p on the lower side and 120p on the upper side. Thus either q or B reaches 30p on either side. The sharper upper alternatives are q ≥ 120p or B ≥ 40p.

### Using the digits to separate u from G

[NerinePrefix](NerinePrefix.lean) proves that every binary prefix of d−1 has residue 0, 1, 3 or 7 modulo 15, since its runs of ones have lengths divisible by four before cutting. For e = x+j with x < j put f = (2^e+1)/d, so f ≡ 3 modulo 15. The upper identity gives, for i+c = j−x,

    ⌊(d−1)/2^i⌋ + 2^c f = 2^(x+1+c) + ⌊(q−1)/2^i⌋.

[NerineWide](NerineWide.lean) tests the possible positions with u+6 > G using this identity, Lantana's excluded interval and [an additional excluded interval](NerineHigh.lean). [NerineExtra](NerineExtra.lean) also excludes G = u+6. In that case K = u+1. Write y = ⌊(d−1)/B⌋ and N = ⌊(q−1)/B⌋. Then 2 ≤ N < 8, y+3 ≡ 1+N modulo 15 and y+1 ≡ N modulo 4. None of the resulting y modulo 60 allows all three prefixes y, ⌊y/2⌋ and ⌊y/4⌋. Thus u+8 ≤ G.

Squaring the two upper alternatives gives u+G ≥ s+14 or 2u ≥ s+11, respectively. The eight units of separation imply both u+G ≥ s+14 and 2G ≥ s+22. [NerineMixed](NerineMixed.lean) handles larger u or G. [NerineSmall](NerineSmall.lean) treats e < 361. G = 17 would force h = 3 and e = 25. For G = 9 the remaining heights are 11, 29, 41 and 71. The respective factors 23, 233, 13367 and 228479 contradict primality of 2^h−1.

## Verification

The stage contains 21 Lean modules and 39 theorem reports. [audit.py](audit.py) checks the reports against the allowed axioms. [replay.sh](replay.sh) builds this stage using the preceding chain on `LEAN_PATH`. The two stage replays use portable and original upstream dependencies.

To rebuild the complete archive use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies built and on `LEAN_PATH`. Set `TMPDIR` to scratch space and run `bash ember-next/nerine/verify-all.sh` from the archive root. For the original route supply the original objects and set `CAMELLIA_FULL_UPSTREAM=1`. See [Camellia](../camellia/README.md) for the portable base and [NEXT.md](NEXT.md) for the next proof target.
