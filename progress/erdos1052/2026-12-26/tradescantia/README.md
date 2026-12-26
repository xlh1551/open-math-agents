# Prime divisors forced by a binary prefix

Under the [Saponaria hypotheses](../README.md), suppose $t\equiv2\pmod4$ and $e\equiv3\pmod4$. If the normalized difference $\beta$ is so close to 1 that

$$
p_{t-2}=\lfloor2^{t-2}\beta\rfloor=2^{t-2},
$$

then [trd_primes](TradescantiaPrimes.lean) forces

$$
2^{11}\mid d-1,\qquad 143\mid d-1.
$$

If $t\ge120$, it also forces $2^{59}\mid d-1$ and $61\mid d-1$. These are necessary conditions for this prefix. Ruling out the prefix would improve the exponent in this residue class from $t-1$ to $t-5$. That step remains open.

## How the proof works

1. [Starting values](TradescantiaStart.lean). The phase is excluded at depth $t-1$ by Saponaria, so $p_{t-1}=2^{t-1}+1$. The exact sum for the two prefixes and the bit recurrence give $\lfloor(q-1)/2^u\rfloor=2^{t-3}$. Then $Y=\lfloor(d-1)/2^u\rfloor$ satisfies $Y\equiv3\pmod{15}$. The depth $m$ is at least $2t-4$.
2. [Suffix constraint](TradescantiaSuffix.lean). Write $A=d-1$, $df=2^e+1$. The record gives $Y+f=2^{x+1}+2^{t-3}$ and $x+1=t-2+2h$. Thus $(A+1)Y+1\equiv0\pmod{2^i}$ whenever $i\le t-3$.
3. [Finite search](TradescantiaWalk.lean). Starting from the two empty suffixes, extend both by a bit. Besides the congruence, each suffix must be compatible with a higher prefix whose residue modulo 15 belongs to $\{0,1,3,7\}$. The first three bits of $A$ are zero. Lean proves that every admissible pair survives these filters and checks the two finite implications by kernel reduction.

| Bits tested | Forced zero bits in $d-1$ | Possible pairs at final depth |
|---:|---:|---:|
| 21 | 11 | 3 |
| 117 | 59 | 15 |

4. [Prime divisors](TradescantiaPrimes.lean). Each prime $p$ among 11, 13 and 61 has 2 as a primitive root. The earlier gap lemma converts $2^{p-2}\mid d-1$ into $p\mid d-1$ here. This yields 11 and 13 in the first range and adds 61 in the second.

Lean supplies the implications for all records satisfying the stated hypotheses. [The independent arithmetic check](check.py) counts the possibilities in the table. It also checks the orders of 2 at all three primes.

## Verification

[First pass](replay.log) · [Fresh portable replay](fresh.log) · [Original imports replay](original.log)

Each pass reproduced all ten axiom reports in the four modules. See the [package instructions](../README.md#reproduce-the-checks) for the combined kernel replay. The [remaining prefix searches](../exploratory/phase-2-3.md) are exploratory.
