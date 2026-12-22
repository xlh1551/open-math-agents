# A gain at every full step after the first

Suppose the restricted height inequality fails. Put \(e=v_2(n_0)\), \(j=\mathrm{bayWidth}(d)\), \(h=\mathrm{bayHeight}(d)\), \(u=|e-2j|\), \(g=e+4-4h\), and \(n=\lfloor j/u\rfloor\). Assume \(u>2g\). Then \(e=2j+u\) and with \(K=2^k,\ 2k=u+g,\ D=2^j-d\), the quotient \(q=(2^uD^2+1)/d\) is less than \(K\).

[The result](MuscariData.lean) applies to every choice of natural \(P,Q,r\) with \(Q>0\) satisfying
\[
  \big(Pq\le QK\ \text{or}\ (P,Q)=(2^g,2^g-1)\big),\qquad
                   2^rQ^{n-1}\le P^{n-1}.
\]
It gives the strict improvement
\[
                 2u^2+12ur<(3e+u)g.
\]
The second choice gives a contraction even when \(q/K\) is close to one. A positive integer \(r\) requires sufficient accumulation over the descent.

## Proof

Write \(B=2^u\). The recurrence \(BX_{i+1}=qX_i-X_{i-1}\) starts at \(X_{-1}=-1,\ X_0=D\). Positivity and \(q+1\le K\) give \(BX_{i+1}\le KX_i\), hence \(KX_{i+1}\le 2^g X_i\). For \(i\ge1\) this latter inequality at the previous step saves at least \(KX_i\) when the recurrence is multiplied by \(2^g\). Thus [the one-step estimate](MuscariStep.lean) gives \(PBX_{i+1}\le QKX_i\) in either case.

[Induct](MuscariRun.lean) with both the ordinary and the weighted upper bounds. [Cancel](MuscariBound.lean) the weight before the final partial division. Both terminal exponents now lose \(r\). If \(w=j\bmod u,\ m=\min(w,u-w)\), put \(J=(2n+1)g\) on the left and \(J=(2n+3)g\) on the right. [The terminal argument](MuscariWidth.lean) uses
\[
 m+2r<(n+1)g,\qquad u+4r+4\le 2m+J,
\]
and \(u+2m+8r<J+2(n+1)g\) when \(3\le m,\ 3m+3\le u\). The proof covers both orientations, including the endpoints.

[Arithmetic checks](check.py) used 27,242 exact rational steps and 439,404 feasible sets of terminal parameters, taking the largest admissible saving in each case. These are tests of the inequalities. They make no assertion that the tested parameters arise from unitary perfect numbers. See [portable](fresh.log) and [original](original.log) replays.
