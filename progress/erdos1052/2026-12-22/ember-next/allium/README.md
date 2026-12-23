# The allowed pairs repeat every four steps

Keep the [two cases and offsets](../zabelia/README.md) near \(7/4\). [AlliumStep](AlliumStep.lean) proves **allm_step**. From depth 18 onward, any child passing the prefix tests stays on the following list.

| Depth modulo 4 | Allowed pairs \((X,Y)\) |
|---|---|
| 0 | (0,0), (2,1), (3,3) |
| 1 | (0,0), (4,3), (7,7) |
| 2 | (0,0), (8,7) |
| 3 | (0,0), (1,0), (1,1) |

At the new depth \(k\) put \(T'=2^{k-6}\). The new prefixes are \(112T'+X,\ 49T'+Y\). Each offset is twice its parent plus one bit, so \(X\le17\). The square comparison gives
\[
       7X<8(Y+1),\qquad 8Y\le7(X+1).
\]
Indeed the leading squares cancel, and \((X+1)^2<32T'\). The high residue is \(2^{k-2}-X-1\) modulo 15. In both cases the low residue is \(Y\) modulo 15. Both must lie in \(\{0,1,3,7\}\).

**allm_table** checks all four phases and all child bits by kernel reduction. The bound \(Y\le7\) is independent of the depth.

[Integer check](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
