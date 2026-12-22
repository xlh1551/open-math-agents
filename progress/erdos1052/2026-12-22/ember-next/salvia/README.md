# A bound for the cubic denominator

[SalviaLimit](SalviaLimit.lean) proves
\[
J<a+2^{26}\ell+12
\]
under the Redbud hypotheses. These include a height failure, the Ivy condition on \(d-1\), the Osmanthus data for \(D\), the divisibility \(D\mid(2^\ell-1)^3\), and a coprime signed numerator \(\xi\) with \(Dd\equiv\xi\bmod 2^J,\ |\xi|<2^a\).

## Why a long progression is impossible

1. Suppose the precision reaches the stated threshold. The Primrose states \(z_i\) at \(s_i=a+\ell i\) exist through \(N+1\), where \(N=2\cdot8192\cdot4095=67\,092\,480\). By [Redbud](../redbud/RedbudSequence.lean) their differences \(\delta_i=((2^\ell-1)z_{i+1})\bmod D\) form a progression modulo \(D\) with no positive return through 8192.
2. Place the first 8193 multiples of the modular step in 8192 intervals. A repeated interval gives a positive step \(y\) in one direction with \(8192y<D\). From the middle index, choose the direction that stays within the range of ordinary residues. This produces 4096 terms \(A+ky\) without wrapping around \(D\). See [SalviaProgression](SalviaProgression.lean).
3. Factor \(y=2^v b\) with \(b\) odd. Since \(y<D<2^{3\ell}\), we have \(v<3\ell\). Thus \(s_{i+1}+v+12\le J\) throughout. Put \(Y_i=\lfloor(d-1)/2^{s_i}\rfloor\). We have \(\delta_i+z_{i+1}=z_i+D\epsilon_i\) with \(\epsilon_i\in\{0,1\}\). Choose a natural \(W\equiv Y_i-Y_{i+1}-\epsilon_i\bmod 2^{v+12}\). [SalviaDifference](SalviaDifference.lean) then gives \(DW+\delta_i\equiv0\bmod 2^{v+12}\).
4. After division by \(2^v\), the [borrow](SalviaBorrow.lean) is still zero or one. Three overlapping [Oxalis windows](../oxalis/OxalisWindow.lean) constrain the two shifted \(Y\) values to 178 possible residues modulo 4096. [SalviaWords](SalviaWords.lean) verifies by kernel computation that every allowed triple yields a residue in the displayed bit mask and both offsets 1461 and 1462 are absent. Thus \(\lfloor W/2^v\rfloor\bmod4096\) [cannot be 2634](SalviaAvoid.lean), since \(4096-2634=1462\).
5. On the progression, these 12-bit residues are all distinct by [odd cancellation](SalviaDistinct.lean) using \(D\) and \(b\). Hence they must [cover all 4096 values](SalviaDigits.lean), a contradiction.

The [final argument](SalviaSweep.lean) uses inequalities for the indices. No enumeration of 67 million states is required.

## Verification

Run `python3 -B check.py` to regenerate the mask independently using the Ivy recursion, compare it with the triples and test the carry and odd-step formulas. The Lean proof checks the mask directly and does not rely on the Python computation. See [the proof guide](INDEX.md) for the broader problem.
