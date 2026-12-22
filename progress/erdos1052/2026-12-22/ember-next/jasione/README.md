# Matching two prefixes at arbitrary depth

Use the upper-side [Endive record](../endive/EndiveData.lean) with \(D=2^j-d,\ a=j-h,\ u=2j-e,\ 2m=u+g,\ t=m+1-u\). Assume \(t\le9\) and put \(w=e\bmod4\). At every depth \(8\le k\le\min(a,m)\), define
\[
      p=\lfloor D/2^{a-k}\rfloor,\quad
      n=\lfloor(q-1)/2^{m-k}\rfloor,\quad c=k+1-t.
\]
[JasionePrefix](JasionePrefix.lean) proves that the two rounding intervals overlap after squaring, in the precise form
\[
       p^2 < 2^{k+2}(n+1),\qquad 2^{k+2}n <(p+1)^2.
\]
Further, the residues of \(2^{k+1}-1-p\) and \(n+2^c(2^t-2^w-1)\) modulo 15 both belong to \(\{0,1,3,7\}\). These are the residues of two different prefixes of \(d-1\), using the cofactor relation for the second one. At depth \(k+1\), each coordinate doubles and acquires a bit in \(\{0,1\}\).

The [integer search](check.py) applies those tests starting with three possible values of \(n\) for \(t=9\), and separately with \(n=71\) for \(t=3\). The two lists become empty at depths 17 and 27, respectively. This module checks the general tests and the child relation. The finite search and the availability of enough digits require further proof. See [portable](fresh.log) and [original](original.log) replays.
