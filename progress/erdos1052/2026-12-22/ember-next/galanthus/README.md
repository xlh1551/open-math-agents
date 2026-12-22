# Exact orders of signed differences

[GalanthusValue](GalanthusValue.lean) represents the statement \(\nu_2(a)=k\) for an integer \(a\) by
\[
             a\equiv 2^k\pmod{2^{k+1}}.
\]
This excludes zero and treats negative odd multiples of \(2^k\) correctly. The [arithmetic](GalanthusArithmetic.lean) and [cancellation lemmas](GalanthusCancel.lean) handle products, negation and addition or subtraction at distinct orders. If two numbers agree modulo \(2^w\), one can transfer an order \(k\) only when \(k<w\). [GalanthusPrecision](GalanthusPrecision.lean) tracks the available precision after division by a power of two.

## Two restricted binary words

Let \(X,Y\) satisfy the run condition that each maximal string of ones has length a multiple of four. For any integer \(p\ge0\), write \(y=\lfloor Y/2^p\rfloor\). Suppose \(f\) is odd, \(2^\ell\mid y+1+f\), and \(X+f\) has order \(k<\ell\). Then
\[
                    k\equiv0\text{ or }1\pmod4.
\]
Indeed \(y\) is even. [GalanthusWords](GalanthusWords.lean) gives orders 0 and 1 modulo 4 for \(X+1\) and \(y+2\), respectively. Their difference has the smaller of the two orders. The congruence identifies this difference with \(X+f\) modulo \(2^\ell\). The result applies at both positions recorded by [Fuchsia](../fuchsia/README.md).

## Verification

Local Lean 4.33.1. See the [portable replay](fresh.log), [original replay](original.log) and [arithmetic tests](check.py). The tests cover 145,924 nonzero signed pairs and 81,890 comparisons formed from the 95 legal words below \(2^{16}\).
