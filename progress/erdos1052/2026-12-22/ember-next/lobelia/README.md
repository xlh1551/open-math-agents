# The middle half of the width remainders

Suppose the restricted height inequality fails, and put \(j=\mathrm{bayWidth}(d)\), \(u=|e-2j|\), \(g=e+4-4h\), \(n=\lfloor j/u\rfloor\), \(w=j\bmod u\). If
\[
        (4e+u)g\le3u^2,\qquad u\le4\min(w,u-w),
\]
then [the full phase theorem](LobeliaWindow.lean) requires
\[
       2w>u,\quad 3w\le2u+2,\quad j\equiv3\pmod4,\quad n\equiv5\pmod6.
\]
It also gives \((u-w)\bmod4\in\{1,3\}\).

In particular \(3u^2<(4e+u)g\) throughout \(u/4\le w\le u/2\), and throughout the middle half when either congruence fails. Other remainders and the surviving right-hand cases still need work.

## Proof

[Initialize](LobeliaInitial.lean) using \(15\mid d-1\). [Run the descent](LobeliaRun.lean) with the integer state, the positivity and size estimates, and the residues of both coordinates from [Kalanchoe](../kalanchoe/README.md). The integer version handles the initial \(-1\). [At the terminal step](LobeliaTerminal.lean), use the *same* coordinate pair for both arguments. The isolated block gives \(Ta^2\equiv1\pmod{15}\) by [Jaborosa](../jaborosa/README.md). Thus the table excludes the left orientation and forces the two congruences on the right. [Apply this to the quotient](LobeliaDescent.lean) of a putative failure.

[Independent tests](check.py) ran 20,000 descents of between 3 and 240 steps, computing residues directly. Of these 459 passed the residue test and 303 also passed the remainder inequality. The tests make no claim that any of these cases comes from a unitary perfect number. See [portable](fresh.log) and [original](original.log) replays.
