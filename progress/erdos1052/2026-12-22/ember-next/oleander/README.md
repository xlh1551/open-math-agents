# A uniform height bound for prime indices

Let F be a nonempty NettleForest as described in ../nettle/README.md. Its width c is the sum of its node costs, d is its root product and the least node m satisfies m+1 = 2^h where h is its cost.

**Theorem** (`oleander_height` in OleanderHeight.lean). For every prime e with d dividing 2^e+1 and e < 2c,

    4h + floor(log₂ e) ≤ e + 14.

There is no lower cutoff on e. No assumption on the primality of the node labels, total cost of the original integer, or failure of an alternative is needed. The conclusion is local to forests with the displayed divisibility and width. It does not exclude such forests or settle Erdős 1052.

## Check the proof

* The prime 2 is impossible by d > 1 and d ≡ 1 modulo 3. For odd e we have 3 dividing f = (2^e+1)/d, so d is proper. Put e = a+c and B = 2^(c−a). Use the integer q from d+Bf = 2·2^c+q in NettleUpper.
* Two or more leaves give 13h ≤ 3e+39 by NettleMulti. For 2^s ≤ e, NettleHeight proves 13s ≤ e+36, hence 4h+s ≤ e+14.
* With one leaf the whole forest is a path rooted at d. NettlePath proves that a node 2^w b+r with 0 < 2r ≤ 2^w must have 3 dividing b. Applying this to d gives B < 2q.
* Suppose e > 8q. SorrelOrder gives d ≡ 1 and f ≡ 3 modulo e. The square of 2·2^c modulo e and the size bounds force q = 1+3B ± 2^((c−a+3)/2). OleanderValue rules out q < 9 and checks that 5(c−a)+15 ≤ c.
* OleanderDigits and Minus produce an odd solution x of x²+B ≡ xq modulo 8·2^w, with 2·2^w ≤ x < 3·2^w and w+3 ≤ c. Odd-root uniqueness gives d = 8·2^w j+x. Applying the prefix rule twice forces 3 to divide both j and 4j+1. Thus e ≤ 8q.
* The two bounds B < 2q and e ≤ 8q, together with q·2^(2h) < 2^(c+6), give 4h+s ≤ e+14. The entry point sets s = floor(log₂ e).

The sign and digit arguments adapt the earlier Maple and Willow lemmas. Their hypotheses here are supplied by the local forest and prime index. The combined archive includes the previous standalone stages, with no dependency on the long concrete bridge build.

## Reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put Lean on PATH, the built Mathlib and its packages on LEAN_PATH, and select scratch space with TMPDIR. From the root of the combined archive run

```bash
bash ember-next/oleander/verify-all.sh
```

The script checks each required manifest, compiles in a fresh directory and compares every axiom report with the archived copy. The permitted axioms are propext, Classical.choice and Quot.sound. The local audit.py also checks declaration coverage and rejects placeholders.
