# Reed | The height estimate for multiples of seven

Under [the Camellia hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`, put e=v₂(n), j=⌊log₂ d⌋+1, h=bayHeight d and s=⌊log₂ e⌋.

[reed_height](ReedData.lean) proves

    7 ∣ e    implies    4h+s ≤ e+15.

This holds on both sides of e=2j, with **no width restriction** and no conditions on the cofactor e/7. In the notation of [Quill](../quill/README.md), no exponent divisible by seven admits any exceptional divisor. The unrestricted height estimate and Erdős 1052 remain open.

## Consequences with the original index classification

The optional [SevenIndex](SevenIndex.lean) imports the project's existing `FiveNoFiveIndexShapes` module. Together with Reed it gives the following additional results.

* Every prime factor of an exceptional exponent is at least 1777.
* Every exceptional exponent below 3,157,729 = 1777² must be prime. In particular the height estimate holds for **all composite exponents below 3,157,729** under the stated hypotheses.

The existing classification permits a factor seven. The new proof removes it from the exceptional case. The classification is outside the portable dependency set. These corollaries require the original upstream objects. The number 3,157,729 itself is outside this strict interval.

## Proof

Suppose there is an [exception](../poppy/PoppyData.lean) at e=7v. Let u=|e−2j|. By [quill_facts](../quill/QuillPointwise.lean), d is prime, e≥65536 and 146u<e. In particular j≥v+2 and d>2^v+1.

Take m,q,x,P from the [Poppy record](../poppy/PoppyRecord.lean). Then 2m≤u+s, q and x are odd, 1≤q≤2^m and P is either 1 or 2^u. Both u and v are odd. Write

    B=2^u,  T=2^v,  U=T+1,  R=2^((v+u)/2),  H=RT³=2^((e+u)/2).

Thus R²=BT and H²=B·2^e. Put M=2^max(u,m). [ReedGrowth](ReedGrowth.lean) uses 128(s+3)≤e to prove the separation inequalities

    7M ≤ R,      64M⁵R < T.

### One residue from the complementary divisor

The two Poppy identities are x²+4B=4qH+q² and 2Pd+x=2H+q. Set Y=(x+q)/2. [ReedSquare](ReedSquare.lean) proves

    Y²+B = qY+qH,    Pd(H+Y) = H²+B = B(2^e+1).

Since U divides T⁷+1 and is coprime to Pd, it divides H+Y. It also divides H+R because T³+1 is a multiple of T+1. Now Y²+B ≥ RT³ and (3RT)²+B < RT³. Hence Y>3RT, and we can write Y=R+Ua with a>R.

### The second residue is impossible

[Substitution and division by U](ReedSplit.lean) give

    Ua² + 2Ra+B+qRT = qa+qR(T²+1).

In particular a²≤qRT by [ReedSize](ReedSize.lean). Reducing modulo U gives 2Ra+B ≡ qa+3qR. Multiply by 2R+q and use R²≡−B to obtain [the lifted congruence](ReedReduce.lean)

    (4B+q²)a+3q²R ≡ 2BR+7Bq    modulo U.

[ReedBounds](ReedBounds.lean) gives 2BR+7Bq ≤ 3BR < 4Ba. On the other hand the left side is at most 8M²a, whose square is at most 64M⁵RT < T². Thus both sides lie in [0,U) and are strictly ordered, [a contradiction](ReedSeven.lean).

## Verification

The stage contains 8 Lean modules with 19 theorem reports in the portable chain. The additional original-only module has three theorem reports. The independent checks in [check.py](check.py) exercise 352,608 residue cases including 8,139 hits, 20,000 polynomial identities and 245,319 exponent bounds. The proof does not use these tests.

For a full replay use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/reed/verify-all.sh` from the archive root. Use `CAMELLIA_FULL_UPSTREAM=1` with original dependencies to include the index corollaries. The original route requires the project's original FiveNoFiveIndexShapes module on LEAN_PATH. The [general lift](NEXT.md) is an exploratory successor plan.
