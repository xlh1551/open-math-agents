# Coverage of two packed residue tables

[alnComplete](Alnus53Complete.lean) certifies the two tables required by [Alyssum53](../2026-12-28-alyssum53/README.md). For each table and every eligible positive integer z up to the stated cap, Lean proves that the lookup in row z modulo 1536 finds z within 56 digits. It also proves that every ordinary base is prime and outside the five fixed labels.

| Cap | Ordinary bases | Entries | Longest row | Certificate |
|---|---:|---:|---:|---|
| 2^35 | 23 | 17,414 | 56 | [aln35cert](Alnus53Cert35.lean) |
| 2^44 | 6 | 13,728 | 39 | [aln44cert](Alnus53Complete.lean) |

Each product can use 11, 17, 19, 53 and 79 to arbitrary exponents. The listed ordinary primes may each occur at most once. The [first table](Alnus53Data35.lean) and [second table](Alnus53Data44.lean) pack each increasing row into a natural number with 45 bits per digit, least entry first.

## Checking coverage

The four half-open residue intervals have endpoints 0, 384, 768, 1152 and 1536. For each table, four proofs use `decide +kernel` to establish the generator checks. The [coverage lemma](../2026-12-28-alisma53/Alisma53Scan.lean) combines these results. The [independent checker](check.py) builds products in increasing prime order and compares the full dispatch expressions and packed literals. The [counts](independent.log) give the size and lookup cost for each interval.

The two table hypotheses can now be discharged. **Fifteen search decisions remain** before Alyssum53 can lower the proved root bound from 19 to 18 for the specified index-60 case.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Alyssum53Complete` and its dependencies on `LEAN_PATH`. The arithmetic checker needs only this directory.

The [kernel replay](kernel.log) checked 103 declarations including 27 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

