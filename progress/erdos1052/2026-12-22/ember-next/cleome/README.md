# A lower bound on the number of steps

For each [Sweetpea](../sweetpea/README.md) witness to a restricted failure, [ce_width](CleomeGrowth.lean) gives
\[
            N=\lfloor j/u\rfloor+1>g,\qquad 2ug<e.
\]
Indeed \(s=\lfloor\log_2 e\rfloor\ge19,\ g\le s-12\). If \(N\le g\), the [terminal exponents](../reseda/README.md) give \(u<(4N+1)g\), so
\(e<(2N+1)u<(2s+1)(4s+1)s<2^s\).
The last comparison follows by induction.

For the long samples of [Begonia](../begonia/README.md) with \(p\ge1\), multiply that bound by three and use \(e\le u(2N+1)\) and \(3u\max(g,p)\le ep+ug\). The result is
\[
         2u^2+u\min(4t,u)+12ur<(3e+u)g+4u(2N+1)p .
\]
Here \(4t\ge u\). Extending this formula to short samples requires additional arguments.

[Arithmetic checks](check.py) verify the comparison for 4,078 values of \(s\) and 40,000 sampled parameters. See [portable](fresh.log) and [original](original.log) replays.
