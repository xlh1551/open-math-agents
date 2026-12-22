# Six finite checks for the first run

[OenotheraSearch](OenotheraSearch.lean) checks all six combinations of \(T=3,7,8\) and \(a=8,12\) using **decide +kernel**. Each starts at depth eight with \((p,n)=(256,64)\) and ranges over all 15 values of \(h\bmod60\) that equal 1 modulo 4.

At every depth the pair must pass the [overlap and residue tests](../jasione/README.md) and the [prime tests](../nymphaea/README.md). At depths \(a,a+1\) the two prescribed high prefixes must agree with the first change. At any earlier termination \(m=k<50\), the final pair must pass the square and congruence tests. A path that passes all prefix tests up to depth 50 is counted as surviving even without the final tests.

All six searches return no survivor. [Independent checks](check.py) recompute the trees directly. The application to upper failures requires showing that a real pair traces a path in this search. See the [portable](fresh.log) and [original](original.log) replays.
