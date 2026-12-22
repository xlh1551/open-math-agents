# Prime exceptions in a wider range of widths

Take any arithmetic progression \(e=E+Di\), \(0\le i<N\), with \(E\ge0\) and \(D,N\ge1\). Write \(j\) for the bit length of \(d\), \(h=\operatorname{bayHeight}(d)\), and \(s=\lfloor\log_2e\rfloor\).

Count the positions where \(e\) is prime and there is a witness to [Camellia's restricted hypotheses](../camellia/README.md) with
\[
 e+15<4h+s,\qquad e\le2j+s+b.
\]
This is the cardinality \(P\) of [ylangSlice](../ylang/YlangLength.lean). Multiple witnesses at one position count once.

## Results

For every integer \(0\le b\le2\lfloor\log_2N\rfloor\), [yellow_progression](YellowwoodProgression.lean) proves
\[
\boxed{P^{162}\le2^{9700}D^{45}N^{155}.}
\]

* For intervals (\(D=1\)), \(P\le2^{9700/162}N^{155/162}\), uniformly in the starting point. The allowable \(b\) extends to three times the real threshold for [Ylang's general progression estimate](../ylang/README.md).
* For \(D^9\le N\), \(P^{162}\le2^{9700}N^{160}\), so the fraction of positions counted tends to zero uniformly even as the step increases. [yellow_uniform](YellowwoodDensity.lean) gives \(AP<N\) once \(N>2^{4850}A^{81}\).
* If \(N^7>2^{9700}D^{45}\), [yellow_gap](YellowwoodDensity.lean) guarantees at least one position outside the set. Such a position can have composite exponent.

The constants are large. For short progressions the trivial bound \(P\le N\) can be better. Ylang gives stronger bounds when \(b\) is small or \(2^b\mid D\). These are counts of possible exceptions among positions. The proof does not settle individual exceptions or the height and cost inequalities. See the [results guide](INDEX.md).

## Two parts of the same word

First take \(N=2^w\) and \(D<2^y\). Put
\[
 K_r=\lceil5r/18\rceil,\quad K=K_{2w},\qquad T=3w+y-K.
\]
For \(s\le T\), [choose one witness](YellowwoodSmall.lean) at each counted position. The [Quill pair count](../quill/QuillAssign.lean) bounds the number by \(2^{30}(40/33)^{T+w}\).

For \(s>T\), put \(u=e-2j\), \(r=u-s\), \(g=e+4-4h\), \(2m=u+g\). Then \(3\le r\le2w\) and \(g+12\le s\). [YellowwoodRow.lean](YellowwoodRow.lean) retains the sign in
\[
 q+ek=3+2^u\pm2^{\lfloor(u+3)/2\rfloor},\qquad
 qd\equiv1\pmod{2^u},\qquad k\equiv2\pmod4,\quad k<2^{r+1}.
\]
Along with the sign, [record](YellowwoodCode.lean) the parity of \(s\), \(r\bmod4\), and
\[
 2^{K_r+3}+(k\bmod2^{K_r+3}).
\]
The highest bit gives \(K_r\), which together with \(r\bmod4\) determines \(r\). Two values of \(s>T\) in the same progression differ by at most one, so parity determines \(s\). Two more samples recover the index.

1. **High bits constrain \(q\).** Let \(B=s+K_r\) and \(t=\max(0,m-B)\le w-K\). Take the \(t\)-bit sample of \(d-1\) ending immediately below position \(j-h\) and record its length. If \(t=0\) then \(q<2^B\). For \(t>0\), [the sample](YellowwoodTop.lean) determines \(\lfloor V/2^B\rfloor\) for \(V=\lfloor(2^j-d)/2^{j-h-m}\rfloor\). The inequalities
   \[
   V<2^{m+1},\qquad V^2<4\cdot2^m q<V^2+8\cdot2^m
   \]
   give [\(|q-q'|<2^B+2\)](YellowwoodVariation.lean) for two records with the same sample, \(s\) and \(r\).
2. **Recover \(k\).** We have \(w+y+r\le B\). Equal records give \(q+ek=q'+e'k'\). Using \(|e-e'|<2^{w+y}\) and \(k'<2^{r+1}\) gives [\(|k-k'|<2^{K_r+3}\)](YellowwoodClose.lean). The recorded residues force equality.
3. **Low bits recover the index.** Record the \(w\) bits of \(d-1\) beginning at position \(v_2(D)+1\). With \(k\) fixed, [Ylang's cancellation](../ylang/YlangDecode.lean) determines \(i\bmod2^w\). This gives [injectivity](YellowwoodDecode.lean) on all positions including zero.

[The number of records](YellowwoodLarge.lean) is bounded by \(2^{57+K}(40/33)^{2w-K}\). Raise both counts to power 162 and use \(40^{162}\le33^{162}2^{45}\). The exponents satisfy
\[
45(T+w)\le155w+45y,\qquad 162(57+K)+45(2w-K)\le9338+155w.
\]
Twice the larger count yields [the dyadic estimate](YellowwoodDyadic.lean) with exponent \(9500+155w+45y\). For arbitrary lengths take \(w=\lfloor\log_2N\rfloor+1\) and \(y=\lfloor\log_2D\rfloor+1\). Rounding costs at most another 200 in the exponent.

## Verification

Lean 4.33.1 checks 15 modules and 29 theorem reports. Replays use empty output directories with prebuilt dependencies. For a portable cumulative replay extract the Xeranthemum base and the archive of additions into one folder, then run `bash ember-next/yellowwood/verify-all.sh` with the [pinned dependencies](../camellia/README.md).

The independent check.py tests 263,169 width and offset pairs and 239,929 synthetic rows. Of these, 187,204 have a nonempty high sample. It finds 143,527 rows where the low sample distinguishes indices and 49,292 where the high sample distinguishes coefficients. These are arithmetic tests of the reconstruction. They do not assume the path condition or supply examples of exceptional prime exponents.
