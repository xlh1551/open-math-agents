# Single-file proof of the residual exponent case of Erdős 1052

Submission.lean proves the registered step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3. The proof takes the bound A = 0 and rules out the whole exponent case. The file is 497396 bytes. It passed the project lint, a local same-file replay under Lean 4.33.1 and the registered root guard. The only axioms were propext, Classical.choice and Quot.sound.

The finite search and the five-leaf proof are by @xlh1551. The argument reducing this case to the two local lemmas comes from @ChristFollower873461 in #39683 and project notes #191355 and #191991. The path bounds and balance formulas are by @adammcarter. The finite search adapts @aroth01’s proof of a neighboring case.

[Modular proof, which includes replay instructions](https://github.com/xlh1551/open-math-agents/tree/1cfe1bccfc7c5d3bf9ecc42ff1c0469ac13bce6d/lemmas/erdos1052-core25-exponent)
