# Next target for prime exponents near powers of two

Astra proposes two related restrictions. Both are **exploratory** here. The integer tests in [explore.py](explore.py) pass. They support a proof strategy and supply no Lean assumption.

Use GingerRecord. Let a ≥ 61, 1 ≤ c ≤ 15 and e = 2ᵃ ± c be prime. Aim to show that any failure requires u ≥ s+48 below 2ᵃ and u ≥ s+46 above it. The special case c=1 below should give u ≥ s+57.

Write r = u−a, b = ⌊(u+3)/2⌋, V = 2ᵇ, Δ = 2ʳ−k, Z = cΔ. Use χ = 1 in the e ≡ 1 or 7 mod 8 branch of XenonEq and χ = −1 otherwise. Work with natural additions by moving negative terms across the equality. Assume a counterexample to the proposed bounds.

## Below

Here s = a−1. In the main case r ≤ 46. For c=1 also allow r ≤ 54. Ginger gives r ≥ 2 and the signed equation is

    q + χV = Δ·2ᵃ + c·k + 3.

First k ≤ 2ʳ, since c·2ʳ+3+V < e. We have k ≡ 2 modulo 4 from ek ≡ 2 modulo 8 and e odd, so Δ ≥ 2. We have b ≥ r+5 and b ≤ a−2. Since 2m ≤ 2a+r−13 and q < 2ᵐ, we need r ≥ 15 and Δ ≤ 2^⌊(r−13)/2⌋. Reduce q+χV+cΔ=2ᵃΔ+c·2ʳ+3 modulo 2ʳ. By iris_inverse,

    d(3−Z) ≡ 1  (mod 2ʳ).

For each row use the first w bits of an Ivy prefix a₀ of d to compute t = yuccaQ (2ʷ) a₀. Check a₀ t ≡ 1 and recover Z as (2ʷ+3−t) modulo 2ʷ. We know Z ≤ 2ʷ and Z ≡ 2 modulo 4, hence the remainder gives Z exactly. Test a second inverse of 3−Z modulo 2ᵂ by multiplication and require that the inverse minus one fails yuccaBits W unless Z = 2. The four rows cover the stated ranges.

| r | w | W | Leaves |
|---|---:|---:|---:|
| 15–24 | 9 | 15 | 10 |
| 25 | 10 | 25 | 14 |
| 26–36 | 15 | 26 | 69 |
| 37–46, or through 54 at c=1 | 20 | 37 | 345 |

Z=2 forces c=1 and Δ=2, since e is odd. Now a is odd by e ≡ 1 modulo 6, so r is even. Therefore k modulo 120 is 14 or 62. For e modulo 120 equal to 7 or 31, directly evaluate xenonK at the four odd u residues modulo 8. Only e ≡ 7 modulo 120, u ≡ 7 modulo 8 works. This gives a ≡ 3 modulo 4 and m ≡ 3 modulo 4 since g ≡ 7 modulo 8. But the signed equation gives 2ᵃ < q < 2^(a+1), so m must be a+1 or a+2, impossible.

## Above

Here s=a, 3 ≤ r ≤ 45 and q+χV+ck=2ᵃΔ+3. Derive r ≥ 14 and Δ ≤ 2^⌊(r−12)/2⌋ using q<2ᵐ and the same smallness estimates. Since b ≥ r+6,

    q ≡ 3+Z−c·2ʳ  (mod 2^(r+6)).

The four rows (w,W)=(9,14),(10,24),(15,26),(20,36) cover r=14–23,24–25,26–35,36–45. Compute Z as (t+2ʷ−3) modulo 2ʷ. The inverse of 3+Z modulo 2ᵂ leaves 6,4,13,18 possibilities. For each surviving Z test all r in its row and all odd c ≤ 15 with (2^(1+r%2)+c)%6=1, c ∣ Z, (Z/c)%4=2 and Z/c ≤ 2^⌊(r−12)/2⌋. This gives 4,3,36,63 triples. All 106 fail the Ivy test on the inverse of 3+Z−c·2ʳ modulo 2^(r+6). For that last inverse extend the yuccaQ product by (1+z^16) with z the input minus one, and verify the result by multiplication.
