# Adding the two losses

Assume a failure of the [restricted height estimate](../camellia/README.md), \(u>2g\), and the lower-side quotient of [Sweetpea](../sweetpea/README.md). For **every** saving \(r\) permitted by [Muscari](../muscari/README.md), [za_combined](ZauschneriaCombined.lean) gives
\[
                 2u^2+4u\,\nu_2(d-1)+12ur<(3e+u)g .
\]
This includes the choice \(r=0\). It adds the loss from the trailing zeros of \(d-1\) to the loss from the descending coordinates.

## Proof

[Torenia](../torenia/README.md) constructs a terminal state for any violation. [Vinca](../vinca/README.md) rules out the central range. [Watsonia](../watsonia/README.md) forces a unit coordinate and \(1\le T<H^3\) for \(H=2^m\). By [Xylopia](../xylopia/README.md), with \(L=2N+1,\ \beta=\lfloor s/2\rfloor,\ P=2^{m-\beta}\), the hypotheses of the [cubic identity](../ypsilandra/README.md) hold, so \(P^4\mid12C\).

The coefficient of \(H^3\) is between \(84N^3\) and \(330N^3\). The subtracted term is at most \(72N^3H^2\), and the other terms total at most \(24N^3H^3\). Hence
\[
                 0<12C<8192N^3H^3\le P^4 .
\]
The last comparison uses \(N\le2^\beta,\ m\ge7\beta+13\). This contradicts divisibility and excludes the final case. The general height bound remains open.

[Arithmetic checks](check.py) cover 40,000 endpoint tests. See [portable](fresh.log) and [original](original.log) replays.
