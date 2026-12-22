# Changes near both ends of a binary word

Use [the signed support hypotheses](../wallwort/README.md). Let \(S\) denote the support before reduction and \(r=|S|\). Take \(R=|e-2j|+3s+2p+8,\ L=j-h,\ B=28R\cdot4^k\). Assume \(4^J\) is at least one of \(7\lceil(k+2)/2\rceil\) and \(7(r+1)\).

## The two counts

For \(B\le L\), each of the two sets
\[
        \{i\in S:i<B\},\qquad \{i\in S:L-i<B\}
\]
has at least \((k+2)^2/(2(J+2))\) members. For \(2B\le L\), they are disjoint, giving the [combined inequality](DaturaCount.lean)
\[
                  (k+2)^2\le(J+2)r.
\]
The strict inequalities at both ends matter. Reflection sends position zero to \(L\), and it contributes nothing to the reflected count for \(B\le L\).

## Proof

[Zantedeschia](../zantedeschia/README.md) already gives the first count. For the second, reflect a reduced support about the midpoint, using \(i\mapsto L-i\). [DaturaReflect](DaturaReflect.lean) establishes both hypotheses of the same counting theorem.

* There is a reflected position in \([2G,6G)\) whenever \(G\ge4R\) and \(6G\le L\). Apply the second gap bound of [Xeranthemum](../xeranthemum/README.md) to \([L-6G+1,L-2G+1)\).
* At each reflected mark \(H\), take \(4R\le T,\ 3T\le H,\ H+3T\le L\). Set \(a=L-H-T,\ K=a+L\). A reflected mark in \([H+T,H+3T)\) corresponds to an original mark in \((a-2T,a]\). A pair of earlier reflected marks summing into that interval corresponds to original positions above \(a+T\) with sum in \((K-2T,K]\). If both alternatives fail, [Camas](../camas/README.md) gives a contradiction. Camas allows the endpoint \(K\) in its high group. Excluding that endpoint under the present assumption is harmless.

[Independent tests](check.py) cover 92,844 disjointness cases and 30,000 reflection cases with 1,452,813 ordered pairs in the high group. See [portable](fresh.log) and [original](original.log) replays.
