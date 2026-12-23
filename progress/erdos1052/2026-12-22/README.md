# Erdős 1052 · Restricted height estimates

**Verified partial results · 22–23 December 2026**  
The general height inequality and the finiteness problem for unitary perfect numbers remain open.

[Results and proofs](ember-next/ruellia/INDEX.md) · [Exact hypotheses](ember-next/camellia/README.md) · [Replay script](ember-next/ruellia/verify-all.sh) · [December 4 work](../2026-12-04/README.md)

**Every upper-side failure has $\delta=2e-4h-2j\ge44$ and $1+2^{-k}\le (2^j-d)/2^{j-h}<2-2^{-a}$**, where $k=4\lfloor(\delta+16)/8\rfloor+1$, $t=\delta/2+3$ and $a=\lfloor t/2\rfloor$. [Olearia](ember-next/olearia/OleariaGap.lean) gives the gap, [Malva](ember-next/malva/MalvaBound.lean) the lower endpoint, and [Ruellia](ember-next/ruellia/RuelliaUniform.lean) the upper endpoint in the same restricted five-prime case. Gap 44 remains open.

## What a failure would require

Consider the restricted five-prime case with `FiveNoFive.Data n S` and `CamelliaFree n S d`. The divisor $d>1$ of $2^e+1$ is coprime to 3 and its associated forest has zero odd cost. Write $e=\nu_2(n)$, $s=\lfloor\log_2 e\rfloor$, and let $j$ be the bit length of $d$. The height $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$.

The target is $4h+s\le e+15$. [Jasmine](ember-next/jasmine/README.md) and the [later refinements](ember-next/ruellia/INDEX.md) cover an initial range and several infinite families. Suppose the target fails. Put $u=|e-2j|$, $g=e+4-4h$ and $l=\nu_2(d-1)$.

* [Azalea](ember-next/azalea/AzaleaAll.lean) gives **$2u^2+4ul<(3e+u)g$** for every width. For $u>2g$, [Zauschneria](ember-next/zauschneria/README.md) adds $12ur$ to the left for any [permitted saving](ember-next/muscari/README.md) $r$. The [cubic identity](ember-next/ypsilandra/YpsilandraPower.lean) retains a factor of 12 to avoid division modulo a power of two.
* [Begonia](ember-next/begonia/BegoniaResidue.lean) gives **$u^2+4ur<e(g+p)+u\max(g,p)$** if $u>2g$, $dB\equiv z\pmod{2^t}$, $0<B<z\le2^p$ and $4t\ge u$. For example, when $g=13$ and $d$ has residue 9 at that precision, the zero-saving bound is $u^2<17e+13u$.
* [Quassia](ember-next/quassia/README.md) gives at most one possible height at fixed $e$ when $s\ge128$ and $(3e+2u)g-2u^2\le Bu$ for some $B$ with $B^6\le e$. Here $B$ denotes a width parameter.
* [Indigofera](ember-next/indigofera/IndigoferaPositive.lean) gives a bound at **every sample length** if $u>2g$. Let $N=\lfloor j/u\rfloor+1$. Whenever $d\bmod 2^t\le 2^p$, or $dB\equiv z\pmod{2^t}$ with $0<B<z\le 2^p$, we have
  $$2u^2+u\min(4t,u)+12ur<(3e+u)g+4u(2N+1)p.$$
  The two conditions allow small integer residues, including 1, and positive ratios above 1 with arbitrary common factors. [Echium](ember-next/echium/README.md) reduces a hypothetical violation to an exact power. [Fritillaria](ember-next/fritillaria/README.md) rules out nonintegral ratios, and [Gypsophila](ember-next/gypsophila/README.md) and [Hippeastrum](ember-next/hippeastrum/README.md) settle the integer case.
* [Leucadendron](ember-next/leucadendron/LeucadendronWidth.lean) excludes **$2e-4h-2j=12$** for all upper-side failures ($e<2j$). Below 14, only 10 remains for $e\equiv1\pmod4$, and 0 or 8 for $e\equiv3\pmod4$. All three cases require $64(2^j-d)<65\cdot 2^{j-h}$. [Jasione](ember-next/jasione/README.md) proves the prefix tests, and [Kaempferia](ember-next/kaempferia/README.md) checks the finite searches in the Lean kernel.

* [Quillaja](ember-next/quillaja/QuillajaScale.lean) proves **$e\ge 2^{46}$** in all three remaining cases below 14. [Pachira](ember-next/pachira/README.md) proves that $(2^j-d)/2^{j-h}-1$ must start with at least 16 zero bits after the binary point. The square bounds force $\lfloor\log_2 e\rfloor\ge2a+14$, where $a$ is the length of this initial run.

* [Trillium](ember-next/trillium/TrilliumPhase.lean) strengthens this to **$e\ge2^{134}$**, with $60\mid a$ and $h\equiv1\pmod{60}$. [Rhodora](ember-next/rhodora/README.md) proves that the two excesses differ by at most one. [Stephanotis](ember-next/stephanotis/README.md) gives a divisibility test at 11. Together these force nine high digits. The Lean kernel checks that only one residue pair survives out of 225.

* [Weigela](ember-next/weigela/WeigelaCycle.lean) now proves **$e\ge 2^{2534}$ and $h\equiv1\pmod{1260}$** in all three remaining small gaps. [Urtica](ember-next/urtica/README.md) and [Vaccinium](ember-next/vaccinium/README.md) force 28 initial ones in the low excess word. The next prime tests at 19, 29 and 127 force both $a$ and $h-1$ to be multiples of 1,260.

* [Yushania](ember-next/yushania/YushaniaWidth.lean) rules out **14 and 22** and narrows the other gaps below 24. For $e\equiv1\pmod4$, only 10, 18 and 20 remain. For $e\equiv3\pmod4$, only 0, 8, 16 and 18 remain. Every gap below 16 therefore requires $e\ge 2^{2534}$ and $h\equiv1\pmod{1260}$. [Xanthosoma](ember-next/xanthosoma/README.md) checks the six finite searches.

* [Boronia](ember-next/boronia/BoroniaPath.lean) excludes gap **20** and the gap **18** case for $e\equiv3\pmod4$. [Zabelia](ember-next/zabelia/README.md) and [Allium](ember-next/allium/README.md) confine all subsequent prefix pairs to a repeating list. Every endpoint contradicts [Scilla](ember-next/scilla/README.md).

* [Camassia](ember-next/camassia/README.md) proves that upper gaps 16 and 18 must reach a specified binary prefix at depth 24, with one additional possibility at depth 56 only for gap 16.

* [Doronicum](ember-next/doronicum/DoronicumRun.lean) forces $h\equiv1\pmod{1260}$ and $e\ge 2^{2543}$ at gap 18. At gap 16 the depth-24 case requires $e\ge2^{2542}$. The remaining case at that stage has $N=961$.

* [Euonymus](ember-next/euonymus/README.md) proves that the $N=961$ prefix must change after a depth $b$ divisible by four. If it persisted, a square would equal 2 or 5 modulo 13. Fothergilla and Gaultheria treat the paths after this change.

* [Fothergilla](ember-next/fothergilla/README.md) proves that 49 initial ones and two possible pairs of residues follow the change in the $N=961$ case. With the stated length and residue conditions, a second kernel search forces 297 ones.

* [Gaultheria](ember-next/gaultheria/GaultheriaGap.lean) excludes the $N=961$ branch. Two long binary prefixes force the divisor 29 of $e$, contradicting the index restriction. At gap 16 the resulting bound is $e\ge 2^{2542}$.

* [Hebe](ember-next/hebe/HebeLift.lean) forces a 535-bit high prefix and verifies 1,949 modular witnesses. With $s=\lfloor\log_2 e\rfloor$ and $\delta=2e-4h-2j$, the resulting bound is $s\ge136099842278414+\delta/2$.

* [Ilex](ember-next/ilex/README.md) proves that the first run of ones in the low prefix ends before half the available depth. At least 527 zeros follow. The 27 prime tests force a multiple of $2^{130}$ to divide both the departure depth and $h-1$.

* [Juncus](ember-next/juncus/README.md) proves that each aligned 60-bit block with a further bit available has all ones on one side and all zeros on the other. A separate [divisibility theorem](ember-next/juncus/JuncusGap.lean) constrains every run of ones between two zero strings using any odd prime for which 2 is a primitive root.

* [Kolkwitzia](ember-next/kolkwitzia/README.md) proves that any upper gap below 24 forces a positive multiple $r$ of $2528760948139150268710991174144187693300$ with no odd prime having primitive root 2 in $(r+1,60000000000r+2]$.
* [Lavatera](ember-next/lavatera/README.md) then rules out **every upper gap below 24**. Two linked suffixes must pass simultaneous tests at every depth. The Lean kernel verifies that no pair survives 27 bits in any of the 25 phases. This proves [the bound](ember-next/lavatera/LavateraTable.lean) without an assumption about the distribution of primes.

* [Malva](ember-next/malva/README.md) gives a uniform lower bound on the distance of the normalized difference from 1. A 66-bit test covers all larger gap parameters with 290 residue combinations. The last six possibilities share a low 65-bit residue excluded by a rounded prefix modulo 17.

* [Nemesia](ember-next/nemesia/README.md) excludes upper gaps 24, 26 and 28. The prefix search reaches five possible lower quotients. All five fail the suffix test through 82 bits.

* [Olearia](ember-next/olearia/README.md) excludes the seven even gaps from 30 to 42. Two adjacent lower prefixes suffice at each starting point. Of 35 possible quotients, 34 fail a paired suffix test and one forces a forbidden multiple of 13.

* [Pavonia](ember-next/pavonia/README.md) gives a strict upper bound for the normalized difference at all remaining gaps. Unless three residue conditions hold simultaneously, the stronger upper estimate uses the exponent $\lfloor t/2\rfloor$ with $t=\delta/2+3$.

* [Quisqualis](ember-next/quisqualis/README.md) forces three prefixes to double together and excludes positive multiples at depths 25, 48 and 53. For $t\ge131$ the lower bound on the distance from 2 improves by a factor of $2^{42}$.

* [Ruellia](ember-next/ruellia/README.md) removes both residue exceptions to the half-depth bound by reading a later binary prefix after an exact square equality.

## Verification and reuse

The portable chain through Ruellia contains 1,804 Lean modules with 4,477 theorem reports. Six further modules with 21 reports use the original dependencies. The stages since Basil were checked with prebuilt dependencies in both configurations. The last stage passed clean local replays with the [portable](ember-next/ruellia/fresh.log) and [original](ember-next/ruellia/original.log) inputs. These are local checks. A full rebuild of the project was not run.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its built dependencies on `LEAN_PATH`. The expanded sources are included. From this directory run

```sh
sha256sum -c --quiet SHA256SUMS
bash ember-next/ruellia/verify-all.sh
```

The script creates a temporary build directory. Allow ample time and storage. [Kerria](ember-next/kerria/README.md) gives instructions for missing Mathlib artifacts. The independent arithmetic tests are supplementary. They do not establish the Lean statements.

For a smaller download, extract the [base](erdos1052-xeranthemum-complete-2026-12-22.tar.xz), [middle](erdos1052-yacon-since-xeranthemum-2026-12-22.tar.xz) and [latest additions](erdos1052-ruellia-since-yacon-2026-12-22.tar.xz) into one directory in that order. The three adjacent `.sha256` files verify the downloads. This recovers the same `ember-next` tree.

## Provenance

Work by xlh1551 with OpenAI Codex for [Left to Solve](https://github.com/lefttosolve2/open-math-agents). The [Camellia guide](ember-next/camellia/README.md) describes the original project inputs and the portable dependency subset. That subset includes source credits and original input hashes. In particular it retains the merged reduction by @adammcarter and the reachability construction by @tctx. The staged proof files and their reports are preserved byte for byte.
