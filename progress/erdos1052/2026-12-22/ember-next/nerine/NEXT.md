# From Nerine to a count of exceptional primes

Astra recommends the following target ahead of the signed congruence in [Myrtle](../myrtle/NEXT.md). This is a proof plan. Nothing in the Nerine certificate relies on the count.

For M ≥ 1 let E be the primes p ≤ M having some FiveNoFive.Data and CamelliaFree witness with e = v₂(n) = p², 4h+s > e+15 and e ≤ 2j+s+3. This includes every upper case and the lower cases with u ≤ s+3. Aim for

    |E|^32 ≤ 2^702 M^31.

This measures the possible primes among integers up to M. It gives no fraction among actual Data witnesses. A pointwise bound for every p remains open.

1. Put t = ⌊log₂ M⌋ and N = 2(t+1), so s < N and 2^N ≤ 4M². Gardenia gives 3 ≤ G ≤ s−12 and u ≤ G+2 on the upper side. Thus u ≤ s+3 on either side. Use the near frame of [NerineForest](NerineForest.lean). Put a = j−h, D = 2^j−d, 2K = u+G−4 and m = K+2. Then m ≤ s and m ≤ a.
2. Assign each witness the side, u, K and z = ⌊(d−1)/2^(a−m)⌋ mod 2^N. By [ivy_words](../ivy/IvyWords.lean), z ∈ ivyWords N. Its low m bits suffice to recover w = ⌊D/2^(a−m)⌋. Indeed with Y = 2^m, Y ≤ w < 2Y and z mod Y + w + 1 = 2Y.
3. The strict bounds in LantanaBand give w² < 4Yq < (w+1)² + 4Y ≤ w² + 8Y. The integer q is odd, so it is unique.
4. Put L = q+2^((u+3)/2) and R = 1+2^u+2C. By Nerine the two distinct integers agree modulo 30p. For distinct p < P with the same four entries they would agree modulo 30pP. Both are smaller than 30p² since q, 2^((u+3)/2) ≤ p² and C ≤ 2^u ≤ 8p². Thus distinct primes require different entries.
5. Count at most 2(N+3)N |ivyWords N| possibilities. [ivy_power](../ivy/IvyCount.lean) bounds their 32nd power by 2^190 (N+3)^64 M^30. For b = ⌊t/64⌋ use N+3 ≤ 256(b+1) ≤ 256·2^b to conclude.

## Stronger version selected for Orchid

Replace Ivy by [Wattle](../wattle/WattleWords.lean) to target |E|^38 ≤ 2^1236 M^31. For a WattlePath p, prove that every ⌊(p−1)/2^i⌋ is ⌊(y−1)/2^l⌋ for a WattlePath y and l ≤ 12. Induct on i, stopping for i ≤ 12. Steps of length v = 1, 5 or 9 strip v bits directly. For v ≥ 13 use wattle_strip. After 12 bits the quotient is y, and the next bit removes the difference between the odd y and y−1. This saves the full grammar restriction on high blocks. The possible z now belong to the image of 13 offsets and wattleAll(N+12). Use wattle_all_count and 117^38 ≤ 89^38 · 2^15. For the polynomial factor use b = ⌊t/76⌋. The first nine draft files have been extended to include this change. Check the latest checkpoint for replay status.
