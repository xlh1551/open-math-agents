# Updating the available odd primes after removing one vertex

In the index-sixty case of Erdős 1052, consider the ordinary vertices remaining after removing the selected keys from either side of a closed split. The available set A initially contains those selected keys on that side and the residual labels it can use. The [initialization theorem](Violet53Split.lean) vlt_split establishes this for both sides, allowing the complement to use only a subset of its budget.

## Maintaining the constraint

The [charge lemmas](Violet53Start.lean) show that every odd prime dividing any remaining shift q+1 appears at most once over all those shifts. An ordinary prime has exponent one in n and the shifted product divides 2n. For support primes the required bound follows from the residual budget after the selected keys have been removed. Each odd prime belongs to the remaining vertices W or to A.

Let m be the least remaining vertex. Its shift m+1 is even, and every odd prime factor is smaller than m. Hence

    m+1 = 2ⁱ · ∏ D,   i ≥ 1,   D ⊆ A.

Here D is the [set of odd prime factors](Violet53Factor.lean) of m+1. On removing m, update the available set to (A ∖ D) ∪ {m}. No prime in D can recur. Prime factors equal to the removed vertex remain available for later shifts.

The theorem [vlt_complete](Violet53Complete.lean) proves this transition, the ratio identity and the necessary tests on m. It must be prime, congruent to 1 modulo 6 and outside the fourteen mandatory keys. Combined with [Vinca53](../2026-12-28-vinca53/README.md) this bounds the candidates for a finite search once a target interval is given. The tight ratio intervals and the certified finite enumeration are separate steps. The prime square case remains open.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Four modules report eleven theorems. The [checker](check.py) tests 2,750 transitions on 660 synthetic sets drawn from both sides of the 22 proper states in [Verbena53](../2026-12-28-verbena53/README.md). These examples test the update and ratio identities only. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Vinca53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Verbena53 package.

The [kernel replay](kernel.log) checked 23 declarations including 21 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
