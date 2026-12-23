# Entry to the two remaining searches near 7/4

Consider \((T,w)=(12,3)\) or \((13,1)\), with \(w=e\bmod4\). Write
\(P_k=7\cdot2^{k-2}+X\), \(n_k=49\cdot2^{k-6}+Y\).
[ZabeliaCenter](ZabeliaCenter.lean) proves that **a failure in either case must reach depth 18, with \((X,Y)=(0,0)\) or \((8,7)\)**.

The two checks **zab_twelve** and **zab_thirteen** use the [Xanthosoma](../xanthosoma/README.md) tests, allowing the earlier endpoints with \(Y=0\) and the two indicated pairs at depth 18. The Lean kernel shows that nothing else survives. **zab_entry** and **zab_start** relate the searches to [actual records](../yushania/README.md).

At an endpoint \(m\ge15\), [Scilla](../scilla/README.md) gives \(q+C<16(q-C)^2\) for \(C=49\cdot2^{m-6}\). But \(n_m=q-1=C+Y\) with \(0\le Y\le7\) gives \(16(q-C)^2\le1024<C\). Thus **zab_far** rules out every earlier endpoint allowed by the search. For a full exclusion one must also control every subsequent depth.

[Integer replay](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
