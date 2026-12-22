# The trailing-zero bound at every width

For a restricted failure as in [Camellia](../camellia/README.md), put \(e=\nu_2(n),\ j=\mathrm{bayWidth}(d),\ h=\mathrm{bayHeight}(d),\ g=e+4-4h,\ u=|e-2j|\), and \(l=\nu_2(d-1)\). The [all-width theorem](AzaleaAll.lean) gives
\[
                           2u^2+4ul<(3e+u)g .
\]

If \(u>2g\) it also gives \(2u^2+4ul+12ur<(3e+u)g\) for every [Muscari saving](../muscari/README.md). In this range \(e=2j+u\), \(l\ge3\) and \(r=0\) is always admissible. See [Zauschneria](../zauschneria/README.md) for the proof combining the two terms.

For \(2j\le e,\ u\le2g\), [Gladiolus](../gladiolus/README.md) gives \(2l<u+g\), so the left side is less than \(10ug\). This suffices by \(146u<e\).

For \(2j>e\), [Gardenia](../gardenia/README.md) gives \(u\le g+2\), and \(g\) is odd with \(g\ge5\) because \(g=3\) requires the lower side. Then \(15u\le21g\). Use \(2l<2j=e+u\) and \(146u<e\) to conclude.

This is a necessary condition for failure of the height estimate. It leaves open the general restricted bound and Erdős 1052.

[Arithmetic checks](check.py) test the small-width comparisons at the largest orders permitted by the relaxed hypotheses. See [portable](fresh.log) and [original](original.log) replays.
