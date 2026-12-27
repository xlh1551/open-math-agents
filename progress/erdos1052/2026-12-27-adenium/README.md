# Erdős 1052 · Which offset examples can apply?

**Two of the four prime-cofactor examples are impossible under the stated hypotheses.** The rows $r=3p-4$ and $r=5p-2$ in the [Acroclinium table](../2026-12-27-acroclinium/README.md) have empty hypotheses. This also affects the $3p-4$ examples in [Zygophyllum](../2026-12-27-zygophyllum/README.md) and [Zygadenus](../2026-12-27-zygadenus/README.md), even where $r$ may be composite. The earlier implications remain valid. Those rows give no additional coverage of the restricted problem.

## The missing condition

Write $e=\nu_2(n)$. Under **FiveNoFive.Data n S**, every divisor of $e$ is $1$ modulo $6$. In particular, if $e=pr$ then **both** $p$ and $r$ are $1$ modulo $6$, regardless of primality.

[adm_divisor and adm_pair](AdeniumResidue.lean) prove this using the existing prime-divisor theorem **FiveNoFive.index_one_mod_six**. Since $e$ is $1$ modulo $6$, a divisor is odd and indivisible by $3$. If it were $2$ modulo $3$, some prime factor of it would also be $2$ modulo $3$, contradicting the prime-divisor theorem. This last step follows the [Cassia proof](../2026-12-22/ember-next/cassia/CassiaSeed.lean).

For $br=m(p-1)+t$ we must have $t\equiv b\pmod6$. For $br+t=m(p-1)$ we must have $t\equiv-b\pmod6$. In particular, for $b=1$ the smallest possible positive and negative offset magnitudes are $1$ and $5$ respectively. These are necessary conditions only. See [adm_rational and adm_integer](AdeniumResidue.lean) and [adm_negative_min](AdeniumComplete.lean).

Substitution of $p\equiv1\pmod6$ gives $3p-4\equiv5$ and $5p-2\equiv3$. [adm_exclusions and adm_filter](AdeniumComplete.lean) exclude both and reduce the four-way disjunction to the other two relations.

## Corrected prime-cofactor table

Continue to assume **FiveNoFive.Data n S**. For the height result also assume **CamelliaFree n S d**, $e=pr$, and $p,r$ prime. Write $a=\lfloor\log_2 r\rfloor$, $s=\lfloor\log_2 e\rfloor$, $j=\mathrm{bayWidth}(d)$, $u=|e-2j|$ and $h=\mathrm{bayHeight}(d)$. The following rows pass the residue test. The linked earlier proofs give **$4h+s\le e+15$** under the indicated conditions.

| Cofactor | Offset from $3(p-1)$ | Minimum $a$ | Below, $2j\le e$ | Above, $e<2j$ | Height theorem |
|---|---|---|---|---|---|
| $3p-2$ | $+1$ | 619 | $u\le404$ | $u\le206$ | [acr_widths](../2026-12-27-acroclinium/AcrocliniumComplete.lean) |
| $3p-8$ | $-5$ | 617 | $u\le390$ | $u\le208$ | [abt_at_617](../2026-12-27-abutilon/AbutilonComplete.lean) |

Since $u$ is odd, the largest odd widths within these caps are 403 and 205 in the first row, 389 and 207 in the second. Separately, $41p-4\equiv1\pmod6$ passes the same test. [zyg_examples](../2026-12-27-zygadenus/ZygadenusComplete.lean) allows a composite $r=41p-4$ for prime $p\equiv1\pmod4$ and $u\le20$ on either side.

Passing the residue test does not establish existence of any admissible $n,S,d$. The general height and cost estimates and Erdős 1052 remain open.

## Verification

The new proof depends only on **FiveNoFiveBinary** and its imports. The [first check](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) matched on two modules and eight named axiom reports. The [kernel replay](kernel.log) rechecked all 20 declarations in those two modules, including generated declarations. The original-import run used the original compiled UnitaryCheckedBase and FiveNoFiveBinary with UnitaryBridgeParent rebuilt from its original source. The three sources matched the [portable archive](../2026-12-26/portable-base.tar.xz) byte for byte. The height proofs linked above were checked separately in their own packages.

With Lean 4.33.1 in PATH and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on LEAN_PATH, run `bash verify.sh` from this directory. It validates the manifest, reruns the [finite arithmetic check](check.py), builds the three base modules from the adjacent December 26 archive, replays the Lean sources and compares the kernel log. If FiveNoFiveBinary and its imports are already on LEAN_PATH, use `PREBUILT=1 bash verify.sh`.
