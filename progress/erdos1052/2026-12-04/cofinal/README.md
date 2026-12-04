# Cofinal supplier and payment bounds for Erdős 1052

These Lean results give partial progress on the support-specific uniform exponent bounds following reduction #103232. A cofinal profile records finite observations realized at arbitrarily large binary exponent.

- `FiveNoFiveCofinalRootOrChain` gives the ordinary-root or ascending-chain alternative.
- `FiveNoFiveCofinalGroupExternalPayment` constrains external payments to growing repeated bases.
- `FiveNoFiveCofinalProperDescendantTail` localizes payments to proper descendants above prime and index cutoffs in the single-growing-source branch.
- `FiveNoFiveCofinalFiveIndexPayment` retains blocks with indices divisible by five and high source valuation. It requires that the exponent profile admits divisibility by 625 and the specified source powers.
- `FiveRepeatedSelectedRootSource` and its dependencies split the selected payments exactly by primitive root. The weighted source budget saves one bit per source-paying root. The scaled full dyadic bound accounts for the root's own dyadic unit and includes the cutoff-dependent Mersenne correction.

The uniform exponent bound and complementary exponent profiles remain open. The proofs build on @billylubanski's support split, @usjpin's reduction #103232 and the existing supplier-forest constraints.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Extract `sources.tar.xz` into a scratch directory. From the Mathlib checkout obtain `lake env printenv LEAN_PATH`, resolve relative paths against that checkout, and prepend the scratch directory. Compile the modules in `module-order.txt` in order using `lean -j1 -DElab.async=false -o Module.olean Module.lean`. For dotted module names use path separators in the filenames. For the older large numeric dependencies, use at least 8 GiB of memory.

The archive contains 3550 local Lean modules. Its SHA-256 is `71b9ae699dce95cae63077c278df5ce7e8516d1594d87843b8b3e344355fa7f5`.


## December 4 extension

The December 4 archive adds 59 modules. Extract it into the same scratch directory after the original source archive and compile the modules in `dec04-module-order.txt` after `module-order.txt`. Its SHA-256 is `e1b80e3b0bfc7b1f70d6c7bc056d9b864f09cf3a6e7e61c5e7efb10b964f2486`.

- `FiveRepeatedCanonicalExactForkPressure` retains the additional height forced at signed and mixed forks in the all-active exponent inequality.
- `FiveRepeatedCanonicalPairedChainCount` bounds the number of two-child forks with one direct payer and one payer reached by a clean doubling chain.
- `FiveRepeatedCanonicalTwoDelayedPacking` treats two delayed payers and bounds the excess over previous charges by the remaining cyclotomic height budget.

These results leave the uniform exponent bound open, including branches with further non-doubling edges on the way to a payer.
