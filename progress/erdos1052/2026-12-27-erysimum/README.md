# At least 35 small ordinary primes and 87 powers of two

Assume *FiveNoFive.Data* for $n,S$ and $e=\nu_2(n)\ge17$. Write $S=\{11,17,19,t,79\}$ for the five repeated odd primes, $\alpha=\nu_{11}(n)$ and $U$ for the odd prime factors outside $S$ and $\{3\}$. Set $U_0=\{q\in U:q\le24547\}$. The two principal conclusions are

$$|U_0|\ge35,\qquad e\ge87+\sum_{q\in U\setminus U_0}\nu_2(q+1).$$

See [erm_complete](EremurusComplete.lean) and [eys_complete](ErysimumComplete.lean). Both hold without a bound on the odd cost of the binary forest. These necessary conditions leave both supports open.

| $t$ | Condition on $\alpha$ | Lower bound on $\lvert U_0\rvert$ | Lower bound on $e$ after subtracting the sum above |
| --- | --- | ---: | ---: |
| 41 | $4\mid\alpha$ | 42 | 102 |
| 53 | $\alpha=2$ | 35 | 87 |
| 53 | $\alpha\ge6$ and $4\nmid\alpha$ | 54 | 135 |
| 53 | $4\mid\alpha$ | 39 | 96 |

The cases use [Elecampane](../2026-12-27-elecampane/README.md) and evenness of $\alpha$. These are lower bounds. The argument does not assert that a case attains them.

## Which primes must occur?

[Elderberry](ElderberryComplete.lean) forces 7, 31, 37, 43, 67, 127, 151, 157 and 271 as terminals in $U$. For $\alpha=2$ it also forces 373. The two shifts $43+1$ and $373+1$ exhaust the factors of 11 in the unitary perfect identity. Consequently these are the only two ordinary primes with $11\mid q+1$ in that case. This identifies the key 373 with an actual divisor. [Emilia](EmiliaComplete.lean) refines the reciprocal sum estimates and forces 373 on support 53 for $\alpha\ge6$, and 1801 there when also $4\nmid\alpha$.

## From a price for each missing prime to a count

Work on $W=U\setminus\{31,61\}$ when $4\nmid\alpha$, and on $U$ otherwise. Each row of the [Eremurus table](EremurusData.lean) specifies a candidate prime $q$ and, where applicable, a designated parent. The [multiplier tests](EremurusTests.lean) restrict alternatives $r+1=kq$ when that parent is missing. A lower bound for $k$ gives a gain in the ratio comparison. An absent terminal has a separate gain.

The [sum argument](EremurusCount.lean) cancels prices along chains of missing primes. It bounds the combined price of all missing vertices by a budget from the ratio comparison. In the second case, the total price is 8,291 millionths and the budget is 1,887 millionths. At most 32 present vertices would cover at most $32\cdot200$ millionths, leaving 1,891 millionths unpaid. Thus at least 33 are present, plus 31 and 61.

## Counting the powers of two directly

[Erysimum](ErysimumGain.lean) retains the individual prices of present vertices and [bounds each one](ErysimumData.lean) by a constant times $\nu_2(q+1)$. The same budget now controls the sum of these valuations. The four lower bounds on the tracked part of $W$ are 96, 75, 123 and 90. Restoring the removed pair adds 7 in the two affected cases. The five repeated primes contribute at least five powers of two and 3 contributes two. Subtract one for the factor 2 in $2n$. Every tracked prime lies in $U_0$, so all terms outside $U_0$ can still be charged at full value. The [final calculation](ErysimumComplete.lean) gives the four bounds in the table.

## Verification

[The four arithmetic checks](check.py) use Python 3 and Node.js. They recompute the tables, including an independent exact optimization over chain prefixes. See [independent.log](independent.log). The [audit](audit.py) checks 107 named theorem reports in 25 modules and permits only propext, Classical.choice and Quot.sound.

The [first build](replay.log) records the four groups separately. A [fresh portable build](fresh.log) and a [build with the original project imports](original.log) check the combined package. Both give the same [kernel replay](kernel.log) of 422 declarations including 325 theorem declarations, with no omissions. The local runs used a compact set of prerequisite proof bodies selected from 212 files checked against the earlier signed archives, with Elecampane compiled above those prerequisites. The original project run changes the base import path while retaining those selected intermediate modules.

For a full rebuild from the adjacent archives, keep the dated directories together. Use Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and the dependencies listed in [Elecampane](../2026-12-27-elecampane/README.md). From this directory run `bash verify.sh` with Lean on PATH and Mathlib and its dependencies on LEAN_PATH. The script checks the manifests and builds the prerequisite packages through Elecampane. With ElecampaneComplete and its imports already on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. The latter option was tested on the unpacked archive.
