# Three finite prefix searches

[KaempferiaTree](KaempferiaTree.lean) tests all \(256\le p<512\) at depth eight for each listed starting value of \(n\). A pair that satisfies [Jasione](../jasione/README.md) can extend to at most four children, according to its two new bits. The theorem **kmp_path** proves that the actual pair must survive at every available level. The kernel evaluates each of the following three searches by **decide +kernel**.

| \(e\bmod4\) | \(t\) | Initial \(n\) | Last depth | Reason for exclusion |
|---|---|---|---|---|
| 1 | 9 | 64, 241, 248 | 17 | No pair remains |
| 3 | 3 | 71 | 27 | No pair remains |
| 3 | 3 | 71 | 25 | At \(m=25\) the final coordinate \(q-1\) has to be even. The only surviving value before that test is 9,402,623. |

The theorem **kmp_apply** connects a checked empty search to the initial coordinate of any Endive record with enough digits. Applying it to all relevant records requires separate bounds on \(m\) and \(j-h\). See [independent checks](check.py), [portable replay](fresh.log) and [original replay](original.log).
