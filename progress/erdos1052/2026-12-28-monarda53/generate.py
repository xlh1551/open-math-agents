"""Write the specified Monarda53 decision or assembly module to standard output."""
from itertools import pairwise
import sys

# Endpoints are chosen by cost profiling only. The kernel checks both
# coverage of all affordable triples and every interval evaluation.
ends = {
    'true': [39, 65, 184, 200, 213, 236, 351, 378, 392, 521, 560, 714, 898, 1351, 1858, 2028],
    'false': [17, 28, 39, 44, 54, 57, 78, 94, 176, 185, 196, 198, 200, 209, 210, 212, 222, 224,
              235, 236, 238, 260, 340, 352, 354, 364, 365, 366, 376, 378, 379,
              380, 389, 391, 392, 393, 404, 417, 442, 521, 524, 534, 535, 536,
              537, 547, 559, 560, 561, 572, 574, 677, 690, 702, 705, 715, 716,
              717, 718, 755, 859, 871, 884, 898, 1039, 1055, 1366, 1858, 2028]
}
width = 8
tests = []
blocks = {}
for branch, cuts in ends.items():
    if cuts != sorted(set(cuts)) or cuts[-1] != 2028:
        raise ValueError('Invalid endpoints')
    blocks[branch] = []
    for left, right in pairwise([-1] + cuts):
        name = f'mnx_{len(tests):02d}'
        blocks[branch].append((name, left+1, right))
        tests.append((name, branch, left+1, right))


def reports(names):
    return ''.join(f'#print axioms {name}\n' for name in names)


def chunked(xs, size, indent):
    return (',\n' + ' '*indent).join(', '.join(xs[i:i+size]) for i in range(0, len(xs), size))


def wrap(parent, body):
    return f'''import {parent}

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

{body}
end FiveSeedForest'''


def decision(rows):
    return ''.join(f'theorem {name} : mmxBatch {b} {lo} {hi} = true := by decide +kernel\n\n'
                   for name, b, lo, hi in rows) + reports(row[0] for row in rows)


def combined():
    result = ''
    for branch, suffix in [('true', 'Low'), ('false', 'High')]:
        entries = blocks[branch]
        ranges = chunked([f'({lo},{hi})' for _, lo, hi in entries], 6, 2)
        proofs = chunked([name for name, _, _ in entries], 8, 6)
        result += f'''def mnx{suffix} : List (ℕ × ℕ) := [
  {ranges}]

theorem mnx_{suffix.lower()} : ∀ z ∈ mnx{suffix}, mmxBatch {branch} z.1 z.2 = true := by
  simp only [mnx{suffix}, List.forall_mem_cons]
  exact ⟨{proofs}, by simp⟩

'''
    return result + '''def mnxBlocks (b : Bool) := if b then mnxLow else mnxHigh

theorem mnx_cover (b : Bool) : mmxCover (mnxBlocks b) := by
  cases b <;> decide +kernel

theorem mnx_tests (b : Bool) : ∀ z ∈ mnxBlocks b, mmxBatch b z.1 z.2 = true := by
  cases b with
  | false => exact mnx_high
  | true => exact mnx_low

/-- Every admissible numerical selection contains a recorded mask
in the group indexed by the same branch and charge vector. -/
theorem mnx_classify {b : Bool} {h : ChvVector} {G E : Finset ℕ}
    (ok : mlwValid b h G E) :
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∃ A ∈ M, A.toFinset ⊆ G ∪ E := by
  obtain ⟨A, mem, sub⟩ := mmx_cover b (mnxBlocks b) (mnx_cover b) (mnx_tests b)
    h G (G ∪ E) (mrg_root ok)
  obtain ⟨M, hit, inside⟩ := mmx_group mem
  exact ⟨M, hit, A, inside, sub⟩

/-- In particular there is a mask disjoint from the entire outside
forest. The outside exclusion for each group remains a separate step. -/
theorem mnx_complete {n : ℕ} {S : Finset ℕ} {b : Bool}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∃ A ∈ M, Disjoint A.toFinset (kdnOutside n S b) :=
  mmx_complete D large shape cost ha (mnxBlocks b) (mnx_cover b) (mnx_tests b)

#print axioms mnx_low
#print axioms mnx_high
#print axioms mnx_cover
#print axioms mnx_tests
#print axioms mnx_classify
#print axioms mnx_complete
'''


modules = {}
previous = 'Mimosa53Complete'
for offset in range(0, len(tests), width):
    current = 'Monarda53' + chr(65 + offset//width)
    modules[current] = wrap(previous, decision(tests[offset:offset+width]))
    previous = current
modules['Monarda53Complete'] = wrap(previous, combined())
if len(sys.argv) != 2 or sys.argv[1] not in modules:
    raise SystemExit('Supply one module name from ' + ' '.join(modules))
print(modules[sys.argv[1]])
