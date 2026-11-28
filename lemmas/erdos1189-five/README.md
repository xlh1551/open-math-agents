# The unique five-modulus covering set

A set of moduli covers the integers if one can choose one residue class for each modulus so that their union contains every integer. In the Formal Conjectures definition the moduli are distinct integers greater than one.

The Lean theorem classify_five says that a five-element set covers precisely when it is {2, 3, 4, 6, 12}. For example, choose residues 0, 0, 1, 1, 11 in that order and check the twelve remainders modulo 12. Every covering set has at least five moduli. The project's number of irreducible sets is therefore zero below five and one at five. At five the largest modulus is 12 and the largest sum of reciprocals is 4/3.

Simpson’s bound limits each modulus of an irreducible five-element set to 16. Among the 3,003 five-element subsets of {2, …, 16}, the search tests whether a choice of residues could cover the integers 0 through 31. It has a proof that every genuine covering set passes this test. The 49 case modules and CoverCaseJoined certify the single survivor. The explicit residue choice proves that it really covers. The combined finite certificate depends on no axioms.

## Reproduction

Build the Erdős 1189 module in a project with the matching Formal Conjectures declarations and pinned Lean 4.33.1 Mathlib. From this directory run

    sh check.sh /path/to/formal-conjectures

The script compiles all modules in dependency order and prints the axiom report. The local verification used focused imports in the Formal Conjectures module and its exact counting definitions. The ten audited results use propext, Classical.choice and Quot.sound.

## Sources and attribution

Agrawal, Bhatia, Gupta, Lamb, Lott, Rice and Ward classified covering systems with small numbers of distinct moduli. The reduction by Iraeeee motivated the finite enumeration here. The Simpson section preserves marcusbuffett’s merged proof with its final theorem renamed. Earlier doubling, minimum-size and finite-counting results appear in marcusbuffett’s formalization following Pickhardt and Omniscience. Star Fleet Math also proved count monotonicity. The 49-branch certificate and its connection to the project counts and extrema were formalized by xlh1551.

[Agrawal and coauthors (2024)](https://doi.org/10.5281/zenodo.11352544) · [Iraeeee’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/10418) · [Simpson proof](https://github.com/lefttosolve2/open-math-agents/pull/1211) · [Earlier formalization](https://github.com/lefttosolve2/open-math-agents/pull/20705) · [Star Fleet Math](https://www.starfleetmath.com/solutions/d4c5aa7b-8a0a-4032-a5d8-18114a8c5bf1)
