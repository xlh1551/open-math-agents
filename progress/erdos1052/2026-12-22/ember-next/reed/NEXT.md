# After Quill and Reed | A proposed lift at every prime divisor

**Exploratory proof design, December 22, 2026.** This note contains no Lean certificate. The new bounds below await formal verification. The proposed argument uses the checked Poppy record, Iris width bound and Quill uniqueness. The factor-seven proof has a shorter two-step calculation and should be retained separately.

## Goals and limitations

Take an exceptional pair as defined by [PoppyBad](../poppy/PoppyData.lean). Thus some restricted five-prime-support witness has exponent e, a free divisor d of 2^e+1, width j, height h and 4h+s > e+15, where s = floor(log₂ e). Write u = |e−2j| and w = max(u,s).

For **every prime p dividing e**, aim to prove

    e ≤ 7p²(s+4w+10) ≤ 42p²w,
    e ≤ 3528p⁴s.

The first bound gives e ≤ 42p²s on the entire upper side 2j > e, since Gardenia gives u ≤ s−10 there. The second holds on both sides without any width restriction. It would eliminate every fixed factor p once e is large enough. For large e, at most four prime factors could occur, counting multiplicity. For u ≤ s, at most two could occur.

Next, let P(N) count distinct exceptional pairs with e ≤ N, **without a width restriction**. Aim to prove

    floor(log₂ N) · P(N) ≤ 512N.

This would imply zero density among all integers. [Quill](../quill/README.md) gives stronger power savings in its own ranges. Neither result would show relative density zero among primes or admissible witnesses. Prime exponents, larger factors, the general height estimate, the original cost bound and Erdős 1052 remain unresolved.

## 1. Recover the quadratic and the residue

Use [quill_facts](../quill/QuillPointwise.lean) for primality of d, e ≥ 65536 and 146u < e. The original FiveNoFive.index_one_mod_six gives p ≡ 1 mod 6, hence p ≥ 7. Both e and v = e/p are odd. In particular d > 2^v+1 since j ≥ v+2 and d ≥ 2^(j−1).

Take m,q,X from [poppy_data](../poppy/PoppyData.lean) and [PoppyRecord](../poppy/PoppyRecord.lean). The distance parameter in the record equals u by its scale identity, 2m = poppyWidth e d and 4h ≤ e+1. Consequently 2m ≤ u+s, 1 ≤ q ≤ 2^m, and X is positive and odd. Define

    n = (p−1)/2,    T = 2^v,    U = T+1,    B = 2^u,
    R = 2^((v+u)/2),    F = R T^n = 2^((e+u)/2),
    M = 2^w,    σ = (−1)^n.

Both v and u are odd. Thus R² = BT and B,q ≤ M. The two record identities give

    X² + 4B = 4qF + q²,          2Pd + X = 2F + q

for P equal to 1 or B. Multiplying the second identity in difference-of-squares form gives

    2Pd(2F+q+X) = (2F+q)² − X² = 4B(2^e+1).

Since p is odd, U divides 2^e+1. Since U is odd, d is prime and d > U, the factor 2Pd is coprime to U. Cancel it and use T ≡ −1 mod U to obtain

    X ≡ −q−2σR   mod U.

Work over the integers from this point. Set

    Z = (2σR−q)X,    C = q²+4B,    D = Z−C,    A = Z²−C².

The congruence gives Z ≡ q²−4R² ≡ C mod U. Thus U divides both D and A. No inverse of C modulo U will be needed. The important expression for A is

    A = (2σR−q)²(q²−4B+4qR T^n) − C².

## 2. Precision and scale

Take a = 1 if p ≡ 1 mod 4 and a = 2 if p ≡ 3 mod 4. Set

    4k = p+2a+1,    N₀ = 2p,    H = 2^(s+4w+10).

Here k is an integer, k ≥ 2 and 16k ≤ 7p. For contradiction suppose v > 7p(s+4w+10). Then

    H^(16k) < T,    H ≥ N₀,    R ≥ 4M,    2C ≤ H.

Indeed p ≤ e < 2^(s+1), R² = BT ≥ T and C ≤ 5M². The variable N₀ controls the effect of multiplying by T^n. It is unrelated to the counting cutoff N.

We will show that

    W = Z · (q+2σR)^(a−1),    V = (2C)^(2k) W

has an integer representative modulo U^k smaller in absolute value than V, while 2|V| < U^k. The optional factor in W ensures the same quarter-power gap for both residues of p modulo 4.

## 3. Small representatives using only integer arithmetic

For an integer x and a natural cost bound c, define Box(x,c) by the following quantified property. For every natural i and b equal to 0 or 1 there is an integer z with

    z ≡ x U^i R^b  mod U^k,
    N₀^i |z| ≤ c · L,           L = N₀^(k−1) R U^(k−1).

Here i is unrestricted, and only b is bounded. One can use integer congruences and natural absolute values. Prove these closure rules directly.

* Box(1,1) holds by taking z = 0 if i ≥ k, and z = U^i R^b otherwise. If U^k divides x then Box(x,0).
* Increase a bound freely. Addition and subtraction add the bounds. Multiplication by an integer t multiplies the bound by |t|.
* Box(x,c) implies Box(Rx,2Bc). For b = 0 reuse the witness with b = 1. For b = 1 use R² = B(U−1) and take B times the difference of the b = 0 witnesses at i+1 and i.
* Box(x,c) implies Box(T^n x,2c). For every t ≤ n prove by induction that the witnesses for T^t x can be chosen with

      (N₀−t) N₀^i |z| ≤ N₀ c L.

  The base follows from Box(x,c). At the step take the difference of the witnesses at i+1 and i, because T = U−1. After multiplying the desired bound by N₀, use

      (N₀−t−1)(N₀+1) ≤ (N₀−t)N₀.

  At t = n, use N₀ ≤ 2(N₀−n). This saves an exponential factor in p compared with expanding (U−1)^n by the triangle inequality.

These rules apply to an arbitrary input x. No general multiplication rule for two Box witnesses is required. Applied as multipliers, q ± 2σR cost at most 5M each, and q²−4B+4qR T^n costs at most 21M². Indeed the last summand costs at most 4M · 2M · 2. Also C² ≤ 25M⁴. Consequently

    Box(x,c) implies Box(Ax,550M⁴ c) and hence Box(Ax,J c),
    J = H/2 = 2^(s+4w+9).

The inequality 550M⁴ ≤ J uses s ≥ 16. Iteration from 1 gives Box(A^j,J^j) for every natural j. In the rest of the lift j denotes a power index.

## 4. Lift without any modular division

For natural r,i,j satisfying r+i+2j ≥ 2k, prove

    Box((2C)^r A^j D^i, H^r J^j).

Induct on r, generalizing i and j. At r = 0 we have i+j ≥ k, so the argument is divisible by U^k. At i = 0 use the bound for A^j and 2C ≤ H. For positive r,i use A = D²+2CD, giving

    2C A^j D^i = A^(j+1) D^(i−1) − A^j D^(i+1).

Both children with r decreased by one still meet the index inequality. Their bounds sum to H^(r−1) J^j (J+1) ≤ H^r J^j. The factor J in place of H on the powers of A leaves the required slack for this addition.

Apply the result at (r,i,j) = (2k,1,0). Add (2C)^(2k) C to recover (2C)^(2k) Z. Its cost is at most H^(2k)(1+C) ≤ H^(2k+1). Use the optional factor q+2σR at cost ≤ 5M ≤ H. Thus Box(V,H^(2k+2)). Take i = b = 0 to obtain

    z ≡ V  mod U^k,        |z| ≤ H^(2k+2) N₀^(k−1) R U^(k−1).

## 5. The size contradiction

Use R ≥ 4M, 1 ≤ q ≤ M and B ≤ M in the quadratic to get

    R T^n ≤ X² ≤ 5M R T^n,      T^p ≤ X⁴ ≤ 25 M³ T^p.

Each factor 2σR−q or q+2σR has absolute value between R and 3R. There are a factors in W besides X, so R⁴ = B²T² gives

    T^(4k−1) ≤ |W|⁴ ≤ 25 · 3^8 M^7 T^(4k−1) ≤ H² T^(4k−1).

The scaling of V is positive. Hence

    T^(4k−1) ≤ |V|⁴,
    16 |V|⁴ ≤ H^(8k+3) T^(4k−1) < T^(4k) ≤ U^(4k).

Meanwhile N₀ ≤ H, U ≤ 2T, R⁴ ≤ M²T² and 16 ≤ H give

    |z|⁴ ≤ H^(12k+4) R⁴ U^(4k−4)
         ≤ H^(13k+6) T^(4k−2) < T^(4k−1).

The last step uses 13k+6 ≤ 16k for k ≥ 2. Therefore |z| < |V| and 2|V| < U^k. The nonzero multiple V−z of U^k has absolute value less than U^k. This contradiction establishes v ≤ 7p(s+4w+10).

Multiply by p. Since 10 ≤ s ≤ w, this yields e ≤ 42p²w. From [iris_candidate](../iris/IrisCandidate.lean), 2u² < (3e+u)(e+4−4h), u < e and e+4−4h ≤ s. Thus u² ≤ 2es. Also s ≤ e, so w² ≤ 2es. Squaring and cancelling the positive e gives e ≤ 3528p⁴s.

For example, if e > (3528s)^5 then every prime divisor satisfies p^5 > e. This excludes five prime factors with repetitions. For u ≤ s, e > (42s)^3 likewise implies p³ > e.

## 6. Count all exceptional pairs

By [quill_unique](../quill/QuillPointwise.lean) it suffices to count exceptional exponents. Define the unrestricted pair set as in PoppyPairs but with no width condition. The same projection proof applies. All exponents are positive.

For a fixed integer b ≥ 1 call an integer y > 1 rough if all its prime divisors are greater than 2^b. Write R_b(M) for the number of such y ≤ M. For M ≤ 2^(j b), j ≥ 1, aim for

    b R_b(M) ≤ C_j M,     C₁ = 0,     C_j = 2+(j−1)C_(j−1)  for j ≥ 2.

The base follows by taking any prime divisor. Let P be the primes in (2^b,M]. Their product divides the primorial of M. The Mathlib theorem primorial_le_four_pow in Mathlib/NumberTheory/Primorial.lean gives

    2^(b |P|) ≤ ∏_{p∈P} p ≤ 4^M,      so b |P| ≤ 2M.

For each 1 ≤ y ≤ M, the product of its distinct prime divisors in P divides y, so at most j−1 of them can occur. Double count (p,z) with p in P and 1 ≤ z ≤ floor(M/p) by sending them to (pz,p). This gives

    ∑_{p∈P} floor(M/p) ≤ (j−1)M.

Every composite rough y is pz for some p in P and rough z > 1. In particular floor(M/p) ≤ 2^((j−1)b). Sum the inductive bound for R_b(floor(M/p)) over p and add the prime term. This proves the recurrence with values 0, 2, 6, 20, 82 through j = 5.

Now take N ≥ 1, t = floor(log₂ N). If t < 512 use P(N) ≤ N. Otherwise let r = floor(t/5), b = r+1. We have N < 2^(5b) and

    3528 t² · 2^(4b) < 2^t.

For this inequality use t < 5(r+1) and prove 3528 · 25 · 16 · (r+1)² < 2^r by induction from r = 102. At the step use (r+2)² ≤ 2(r+1)². If t e > N, the new prime bound e ≤ 3528p⁴t forces every prime divisor p > 2^b. The other exponents number at most floor(N/t). Hence

    t P(N) ≤ N + 5b R_b(N) ≤ 411N.

Combining the ranges gives the proposed constant 512. For N = 0 the set is empty.

## Exploratory checks

Integer tests covered 2,420 algebraic lift cases with p in {7,13,19,31,37,43,61,67,73,79,97}, odd v from 1 to 19, odd u ≤ v, d equal to 1 or (2^e+1)/U and P equal to 1 or B. They verified the quadratic, congruences, formula for A and the lifted recurrence modulo U^k. These synthetic factors need not satisfy Data, positivity of X or the bounds on q. The count recurrence and growth base were checked separately. These tests do not verify the Box estimates, the proposed Lean theorems or the original problem.
