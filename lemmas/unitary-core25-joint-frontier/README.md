# Forced prime factors for Erdős 1052 in the joint 19 and 79 case

Let P be the simple odd prime divisors of a unitary perfect number with repeated odd part 25. Suppose 3, 7, 13, 19 and 79 belong to P, the exponent of 2 is at least 64, and every p in P with 3 dividing p+1 is at least one million. Then P contains **31 and 37**. It must also contain **61 or both 73 and 127**. The primes below 1,025 in P comprise one of 22 explicitly listed sets, each of size 9 through 12. These are necessary conditions. Existence of a unitary perfect number realizing any of the lists remains open.

Use UnitaryJoint.context_of_balance to build the checker context from the balance identity, followed by UnitaryJoint.exact_profiles or UnitaryJoint.consequences. UnitaryJoint.five_spent proves that the successors of 19 and 79 consume both available factors of five.

The verified finite search extends the closure window by factoring every possible successor or branching on its membership. Lower and upper bounds on the product of (1+1/p) eliminate branches. The adapted ledger allows two factors of five and excludes small sources of three.

The original bounds for paths and tails and the balance facts are by @adammcarter. The finite-window checker and abundance argument for a neighboring case are by @aroth01. The simple-prime and large-source hypotheses were established in project note #191355 by @ChristFollower873461, who identified the joint 19 and 79 case in note #191358. The checker generalization, search certificates, finite profiles and deductions here are by @xlh1551.

Recheck with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. With this directory and Mathlib on LEAN_PATH, compile UnitaryCheckedBase, UnitaryJointChecker, UnitaryJointFrontier, UnitaryJointProfiles, and UnitaryJointConsequences in that order with lean -o NAME.olean NAME.lean. profiles.json lists each set in increasing order. The certificate is included directly in the Lean source.
