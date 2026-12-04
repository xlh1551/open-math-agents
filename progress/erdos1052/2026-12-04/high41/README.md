Erdős 1052, support {11,17,19,41,79}

Assume FiveNoFive.Data, 13∣n and 25≤v₂(n). Lean checks a cover of ordinary primes up to 524287 by a list of 727 candidates. The cover uses 87382 rows of divisibility certificates and the previously checked unique supplier constraints.

Then 487∣n. Assuming 487 is absent, the candidate mask, group certificates and rational weights give an explicit upper bound for unitary abundance of about 1.99989369559, with the exact rational bound strictly below 2. The kernel verified the cover, the individual directed weight inequalities, the head product and the smooth tail calculation. The final theorem is FiveHigh41Forces487.forced. It uses only propext, Classical.choice and Quot.sound. The proof reuses the previous forced-prime estimates, @billylubanski's two-support split, and the 41-support case from @usjpin's reduction #103232. @xlh1551 supplied the extended cover and weighted certificate.

The same method verifies 631∣n and 967∣n. Their conditional abundance ceilings are approximately 1.99970951251 and 1.99983116832 respectively, each computed from a strict exact rational inequality below 2. The corresponding theorems are FiveHigh41Forces631.forced and FiveHigh41Forces967.forced. Both passed with the same three axioms.

This is partial progress on the 41-support exponent bound.

Lean additionally verifies that 487 is the unique ordinary supplier of 61. The ordinary suppliers of 487, 631 and 967 have lower bounds 15583, 23977 and 1933 respectively. A single ordinary supplier of two of these primes exceeds 524287. The supplier theorems are in FiveHigh41SupplierRoots.lean.

Using the same 41-support assumptions, Lean now verifies 823∣n. The larger cover uses a cutoff of 16,777,215 and exhausts 24,924 possible half-successors. A product below 8,388,608 has at most one factor above 4,096. This split puts the enumeration in small independently checked batches. The exact upper bound for abundance when 823 is absent is about 1.999960198727. The theorem FiveSparse41.forced823 depends only on propext, Classical.choice and Quot.sound. @xlh1551 supplied this sparse cover and weighted proof, reusing the previous forced primes, @billylubanski's two-support split, and @usjpin's reduction #103232.

The follow-up FiveSparse41Supplier823 verifies that 823 is the unique ordinary supplier of 103, and 823 has a unique ordinary supplier at least 110281. Below that threshold the checked 524287-cover would only permit 21397. It cannot occur because it would supply 13, whose ordinary supplier is already 103. The follow-up's standard-axiom audit is check-five-special-criterion-supplier823-v2.log.

One of 1087 and 1153 must divide n in this same case. Using the existing cutoff of 524287, the assumption that both are absent leaves 368 candidates and a conditional abundance ceiling of approximately 1.999379551334. FiveHigh41Forces1087Or1153.forced verifies the disjunction using only the standard three axioms. In particular the certificate uses the previously proved assignment of 823 as the ordinary supplier of 103.

Lean strengthens this to at least five of six primes dividing n: 1087, 1153, 1213, 1291, 1303 and 2311. The certificate multiplies the weight of each of these primes by a fixed common factor greater than 1 in the local inequalities. The proof charges this factor only to primes actually present. At most four charges would force abundance at most approximately 1.999994123342. FiveHigh41ForcesFiveOfSix.forced and its quota lemmas use only propext, Classical.choice and Quot.sound. The six-prime conclusion implies every pair disjunction among these primes. The exponent bound itself remains open.

FiveHigh41QuotaSuppliers checks the ordinary-supplier consequences. At least five of the six primes have a unique ordinary supplier. For the six primes in order, the supplier lower bounds are 93481, 147583, 46093, 49057, 57331 and 4621. Any ordinary supplier serving two of the six is at least 2506621, because its successor is divisible by twice their product. All three conclusions use only the standard axioms.

## Replaying the Lean proofs

The archive contains the checked project sources and their complete local import closure.
Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
Extract the sources into a scratch directory. Obtain Mathlib build artifacts for the
pinned commit. From the Mathlib checkout, read its dependency path with
`lake env printenv LEAN_PATH` and resolve relative entries to absolute paths.
Prepend the scratch directory to that path, then compile the modules from scratch
in the order listed in `module-order.txt`, using
`lean -j1 -DElab.async=false -o Module.olean Module.lean` for each module.
`audit.txt` records the theorem axiom output from the original checks.

SHA-256 for sources.tar.xz: `3dc1bd774a6c98607899548cc99e56634b27d8a5a60a4b94f8418b4ddbb852f8`
