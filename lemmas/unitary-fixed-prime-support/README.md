# Prime support determines the exponents in the single-repeated-prime family

A unitary-perfect integer with sole repeated odd prime z ≥ 5 is determined by z and its set of prime divisors. More generally, for every odd integer z ≥ 5 the rational number (1+2⁻ᵃ)(1+z⁻ᵉ) determines the pair (a,e) when a is positive and e is a natural number.

The arithmetic argument was proposed by **@Masselorc in project note #211809**. The Lean formalization and its application to the project's unitary balance are by @xlh1551, using @adammcarter’s balance theorem. Two unequal binary exponents could agree only if the exponents of the odd base moved in the opposite direction. Comparing the powers of two shows that their difference d would be odd. Next, gcd(zᵈ−1, zᴱ+1) divides two because raising z to dE gives residues 1 and −1. These constraints would force d=1 and z+1 a power of two. The odd factor of z−1 then gives a contradiction.

A separate integer calculation gives a finite list of possible pairs even before choosing the odd base. Write X for the product of p+1 and Y for the product of p over the simple primes other than two and z. Let A and B be the two prime powers. The unitary balance implies K=2Y−X>0 and (KA−X)(KB−X)=2XY, with both factors positive. Each possible ordered pair A,B comes from a positive divisor u of 2XY and its complementary divisor. Both A and B are at most 2XY+X. This rectangle bound and the certified divisor list are by @xlh1551. A changing set of prime divisors is still possible in the open boundedness problem. [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2)

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to the Lean search path and compile each module in the order below with `lean -o NAME.olean NAME.lean`. The last module prints the theorem axioms. The file `audit.txt` contains the reports and the SHA-256 digest of each source file.

- UnitaryCheckedBase
- UnitaryBridgeParent
- UnitaryFixedParity
- UnitaryFixedCollision
- UnitaryFixedInjective
- UnitaryFixedSupportResult
- UnitaryDivisorRectangle
- UnitaryFixedSupportAudit
