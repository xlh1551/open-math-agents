# Necessary bounds for a violation of the proposed estimate

The target for \(u>2g\) is
\[
                   2u^2+4ul+12ur<(3e+u)g,
\]
where \(l=\nu_2(d-1)\) and \(r\) is a permissible Muscari saving. This stage gives **necessary conditions for a violation**. The target is still open here.

[Take a witness](ToreniaGrowth.lean) from the weighted descent, with \(N=\lfloor j/u\rfloor+1,\ w=j\bmod u,\ m=\min(w,u-w)\) and \(V=A+C=Ng-2r\). The earlier trailing-zero bound gives \(4l<u+g\). Negating the target and substituting \(e+u=2Nu+2w\) gives
\[
           3Vu+3wg\le u^2+2lu+ug,\qquad 2Vu+2wg<u^2+ug .
\]
[Use the side of the remainder](ToreniaGrowth.lean) and the relation between \(A,m,V\) to get \(2V<u+g,\ V+m<u,\ 4A<3m\). On the left \(4A<2m\).

Since \(V\ge2N\), the exponent satisfies \(2e<(u+g+2)u\). [Two comparisons](ToreniaGrowth.lean) with \(2^s,\ s=\lfloor\log_2 e\rfloor\ge19\) give \(3e<2u^2\) and \(45s<u\). This leaves enough room for the later expansion estimates.

[Tests of scalar parameters](check.py) include 1,218 left and 1,210 right cases. They impose a subset of the hypotheses and give no examples of a genuine violation. See [portable](fresh.log) and [original](original.log) replays.
