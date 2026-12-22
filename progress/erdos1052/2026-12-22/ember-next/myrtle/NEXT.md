# After Myrtle — the equal-prime case and a common sign test

**Proof designs only.** The proposed priority is e=p², then a composite extension of Jade. When the two primes coincide the gap in Myrtle vanishes, and its two congruences agree. A single signed congruence still gives a useful bound. The high and low digit tests in [Lantana's next note](../lantana/NEXT.md) remain separate possible advances for e+1=4h.

## First target

Under FiveNoFive.Data and CamelliaFree put e=v₂(n), j=bayWidth d, h=bayHeight d, u=|e−2j|, s=⌊log₂ e⌋ and G=e+4−4h. Suppose the estimate 4h+s≤e+15 fails. If e=p² with p prime, aim to prove

    max(2u,u+G) ≥ s+10,
    e<2j  implies  max(2u,u+G) ≥ s+11  and  8h+s ≤ 2e+1.

For example, on the lower side one gets 4h+s≤e+u−6 whenever 2u<s+10. This leaves larger lower gaps open. The upper height estimate 8h+s≤2e+1 here is conditional on failure of the original estimate.

## Common frame and signed congruence

Use [gardenia_data](../gardenia/GardeniaData.lean), [iris_candidate](../iris/IrisCandidate.lean), [camellia_residue](../camellia/CamelliaResidue.lean) and `kalmia_index` as in [MyrtleData](MyrtleData.lean). Then s≥16, 3≤G≤s−12, u odd, 120e divides d−1, and Ivy(d−1). On the upper side e<2j one has u≤G+2. Write

    B=2^u,   v=(u+1)/2,   V=2^(v+1),   2K+4h=e+u.

Take q,C from KalmiaSide, with C=1 on the lower side and C=B on the upper. Then 16q²<Be, V²=8B and q≡1+B modulo 8.

Work with u≤s. Larger u already gives 2u≥s+11 in the p² problem. We have q<e/4. Use `lantana_frame` with dummy r=7 and scale parameter s+7. The needed bounds 3(s+7)<j−h and s+7<h follow from 32(s+3)≤e by `lantana_growth`, 4h≤e+1 and the failure assumption. In particular `lantana_bound` yields

    2^K<q≤4·2^K,     q²≤2^(u+G).

For an odd modulus M dividing d−1, if 2^⌊e/2⌋≡χ modulo M with χ=±1, use [kalmia_pos or kalmia_neg](../kalmia/KalmiaPair.lean) with their parameters p=e and r=1. This gives

    q ≡ α = 1+B+2C−χV   modulo M.

Move V to the left for χ positive. The following exclusions of equality do not depend on M.

## Excluding q=α

**Lower, either sign.** Equality would give 2≡χV modulo 8, impossible since 4 divides V.

**Upper, positive.** Equality reads q=B+(2^v−1)². By [lantana_upper](../lantana/LantanaUnique.lean), v≡1 modulo 4. This is automatic for v=1. Otherwise v+1≤u and 2(v+1)≤j as required. Thus u≡1 modulo 8. Since d≡1 modulo 5 and dq=(2^j−d)²+B,

    (2^j−1)² ≡ q−B ≡ 1  modulo 5.

Hence j≡1 modulo 4 by the four powers of 2 modulo 5. On the upper side K=j−2h, and h is odd, so K−u≡2 modulo 4. But B<q<3B and 2^K<q≤4·2^K imply u−1≤K≤u+1.

**Upper, negative.** This part is needed only for the second target. Equality reads q=B+(2^v+1)². For v≥2 apply `lantana_root` with exponent v+1 and x=2^(v−1)+1. Then

    d−1 ≡ 2^(v+1)(2^(v−1)+1)   modulo 2^(2v+2).

The bottom three bits after dividing d−1 by 2^(v+1) are 011, 101 or 001. The quotient is Ivy by `lantana_cut` at offset v, so its odd residue must be 7 modulo 8. For v=1, q=11 and B=2. The odd x=1145 satisfies x²+2≡11x modulo 4096. Apply `nettle_unique` at width 12 to deduce d≡1145 there. This contradicts `iris_forbidden` at offset 9.

## Quantitative step for e=p²

Use `myrtle_half` with r=p and gap zero to get the positive sign modulo p. Also e≡1 modulo 8 implies 4 divides ⌊e/2⌋, giving the same sign modulo 15. As 3 and 5 do not divide e the congruence holds modulo 15p. Both q and α are odd. On the upper side q≡α even modulo 8 because 2B=V for u=1 and both vanish modulo 8 for u≥3.

* Lower. Here 0<α=1+2(2^(v−1)−1)²≤B. The nonzero difference has magnitude at least 30p, so max(q²,B²)≥900e.
* Upper. Here 0<α<3B. The nonzero difference has magnitude at least 120p, so max(q²,B²)≥1600e.

Use 2^s≤e and max(q²,B²)≤2^max(2u,u+G) to get both targets. For the last upper claim, u≤G+2 implies s+11≤2G+4.

## Second target

Suppose 2^⌊e/2⌋≡1 or −1 modulo e, allowing composite e satisfying this Euler congruence. Aim to prove the original logarithmic estimate whenever e≤2j+s. On a failure u≤s by this assumption on the lower side and automatically on the upper side. Thus q<e/4 and V≤e/4. The lower right side 1+B+2C+V is at most 3+e+e/4. On the upper side B≤e/1024 since u≤G+2≤s−10, so 1+3B+V<2e as well. Both natural sides of the congruence have the same parity and are below 2e. Equality follows, contradicting the exclusions above. This extends the logarithmic band to a new class of composite exponents. For prime e use the stronger existing [Jade result](../jade/README.md).

The unrestricted logarithmic bound, the original cost bound, the Birch alternative and Erdős 1052 remain open.
