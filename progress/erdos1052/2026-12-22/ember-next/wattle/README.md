# Wattle | Prime paths modulo seven

Fix M ≥ 32 and put S = ⌊log₂ M⌋. The Lean theorem [wattle_uniform](WattleForest.lean) gives a single finite set E = wattleBand M ⌊5S/2⌋ such that

    |E|^76 ≤ 2^760 M^75,    or |E| ≤ 1024 M^(75/76).

Take a prime e in (100M, 200M] outside E and a nonempty [NettleForest](../nettle/NettleForest.lean) with prime labels. Its root product must divide 2ᵉ + 1. Let j be the sum of the node costs, h the cost of the least node and s = ⌊log₂ e⌋. Then

    e ≤ 2j + 4S + 2    implies    4h + s ≤ e + 15.

[Violet](../violet/README.md) gives a smaller exceptional-set bound on the narrower range e ≤ 2j + 3S + 3. Both counts concern integer exponents. Neither controls the fraction of candidates in its exceptional set. The estimates may be numerically trivial at small scales.

## The five residues

Any failure reduces to a path by Peony. By the mod-5 and mod-8 argument in Violet and WattlePath, its labels have residue 1 modulo 5. The steps are p + 1 = 2ᵛx with v ≡ 1 modulo 4. Here x is the child or the terminal value 1. Neither p nor x can be 7, so the possible residues of p modulo 7 are 1 through 5.

WattleWords records the last k bits of p − 1. For k ≥ 12, WattleCover uses four images. Steps of cost 1, 5 and 9 append the bits given by 2ᵛ(x − 1) + 2ᵛ − 2. For v ≥ 13 the shorter step y + 1 = 2^(v−12)x preserves y ≡ p modulo 7 and p − 1 = 4096(y − 1) + 8190. The inductive predicate allows this intermediate y to be composite.

| Parent | v = 1 | v = 5 | v = 9 | Strip 12 bits | Weight |
|---|---|---|---|---|---|
| 1 | 1 | 4 | 2 | 1 | 194 |
| 2 | 5 | — | 3 | 2 | 213 |
| 3 | 2 | 1 | 4 | 3 | 227 |
| 4 | — | 3 | 5 | 4 | 82 |
| 5 | 3 | 5 | — | 5 | 244 |

A dash denotes the excluded residue 6. For λ = 117/89, WattleCount proves 16 |Wᵣ(k)| ≤ bᵣ λᵏ with bᵣ the last column. WattleWeights bounds the first twelve lengths using the four-bit recurrence for Ivy words. This sharper initial estimate reduces the constant in the final count.

## Transfer to the height estimate

For a failure, write u = e − 2j > 0 and dq = 2ᵘ(2ʲ − d)² + 1 for root d. We have 2q ≤ 2ᵘ. If q < 2ᵗ then the last min(t,u) bits of d − 1 determine q. WattleRead bounds the union over lengths up to t by 256 λᵗ. Acacia gives u ≤ 2t, and for 2t < M, Magnolia contributes at most four exponents per reading. The scale bound follows from λ^38 ≤ 2^15 and 2t ≤ 5S.

Outside this set q ≥ 2ᵗ. By Violet, q · 2^(2h) < 2^(j+u+3). Thus 4h + 2t ≤ e + u + 4 and failure requires u + S ≥ 2t + 4. Setting t = ⌊5S/2⌋ gives u ≥ 4S + 3. The parameterized theorem wattle_forest also retains the upper restriction u² < (2e − u)(s − 10).

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/wattle/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, beech, holly, ivy, linden, sorrel, acacia, laurel, magnolia, nettle, oleander, peony, rose, sage, thyme, ulex, violet, wattle in order. Each module must compile without warnings and match its archived axiom report byte for byte.
