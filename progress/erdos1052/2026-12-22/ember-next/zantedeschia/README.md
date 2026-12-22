# Counting positions in an initial interval

Keep the [signed expansion](../wallwort/README.md) for a restricted height failure. Let \(S\) be its original support, \(r=|S|,\ L=j-h,\ R=|e-2j|+3\lfloor\log_2e\rfloor+2p+8\). Write \(G_i=4R\cdot4^i\).

The [counting theorem](ZantedeschiaTotal.lean) states that for every \(k,J\ge0\) with \(7G_k\le L\) and either \(7\lceil(k+2)/2\rceil\le4^J\) or \(7(r+1)\le4^J\),
\[
  (k+2)^2\le 2(J+2)\#(S\cap[0,7G_k)).
\]
The bound concerns positions in the indicated initial interval. Any marks above that interval make no contribution. The argument also works directly for abstract sets satisfying the two [Yacon properties](../yacon/README.md). For the signed expansion use the subset supplied there and then enlarge it back to \(S\).

## Distances and endpoints

Put \(G=G_k\) and choose a mark \(H\in[G,6G)\) such that all earlier marks are at most \(H-U\). For every \(i<k\), Yacon gives either a mark \(x\) or two earlier marks \(x,y\) whose sum lies in \([H+G_i,H+3G_i)\). In the pair case order them so \(x\ge y\). Use the interval \([H,x)\) or \([H-y,x)\) respectively. Its length lies in \([G_i,3G_i)\). Each exceeds the total length of all earlier intervals because \(3\sum_{a<i}G_a=G_i-G_0\).

[Endpoint selection](ZantedeschiaScale.lean) chooses an integer covered for the first time by each interval and rounds it down to the nearest available endpoint. The new point remains in that interval and outside all earlier intervals. The largest endpoint is never used.

Take \(V\le G/2\), \(B=S\cap[U,7G)\) and \(E=S\cap[V,7G)\). Both marks in a pair are at least \(U\) by the gap before \(H\), and \(x\ge G/2\). Hence the [available points](ZantedeschiaWindow.lean) lie in \(E\cup\{H-y:y\in B\setminus\{H\}\}\) with natural subtraction. This set contains \(H\), even at \(k=0\). Omitting \(H\) from the reflected set and omitting the maximum from the injection give \(k+2\le |B|+|E|\).

## Counting overlapping intervals

Use \(U=7G_{k-J}\) for \(k\ge J\) and zero otherwise. Similarly take \(V=7G_{k-2}\) for \(k\ge2\) and zero otherwise. [The slot argument](ZantedeschiaShell.lean) fits \(\lceil(k+2)/2\rceil\) disjoint slots of length \(U\) in \([G,2G)\). If there are already that many positions in \(B\cap E\), the bound holds directly. Otherwise one slot is empty. Take the first mark after it, which exists by the middle interval property. The variant with \(r+1\) slots always has an empty one.

Put \(C(0)=0,\ C(k+1)=\#(S\cap[0,7G_k))\). Use natural subtraction on indices. Each index now satisfies
\[
 k+2+C(k+1-J)+C(k+1-2)\le2C(k+1).
\]
With \(F_d(n)=\sum_{i<d}C(n-i)\), the identity \(F_d(n+1)+C(n+1-d)=F_d(n)+C(n+1)\) gives \(n(n+3)\le 2(F_J(n)+F_2(n))\le2(J+2)C(n)\). Set \(n=k+1\).

[Independent tests](check.py) cover 41,400 endpoint selections, both types of distance witness and 61,106 moving sum identities. See [portable](fresh.log) and [original](original.log) replays.
