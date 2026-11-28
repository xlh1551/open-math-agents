# Generic CP rank of complex tensors

For n=6 or 7 and every m ≥ n, the generic rank in format n × m × (m+1) is exactly the ceiling of nm(m+1)/(2m+n−1). In particular 7 × 39 × 40 has generic rank 130. Here generic rank means that every tensor in a dense open subset of the complex tensor space has that same CP rank.

For eight slices and 8 ≤ m ≤ 15, the generic rank equals the dimension-count ceiling. For every m ≥ 9 it lies between the ceiling and 4m−7 and is at most two above the ceiling. The verified border at middle size ten allows the even and odd families to share the same affine upper bound. The first nine-slice family member, 9 × 9 × 10, has generic rank 32. All these statements hold in every ordering of the three axes.

## Two general lemmas

Every complex three-tensor format has a generic CP rank, including formats with a zero dimension. The rank-at-most-r tensors are exactly the image of the polynomial map taking r triples of factors to the sum of their tensor products. A closure with nonempty interior forces the corresponding polynomial image to contain a dense open subset. Taking the first such r separates its dense open set from the closure of the lower-rank tensors.

For arbitrary finite lists of dimensions, permuting axes preserves individual CP ranks over any commutative ring, and hence preserves the range of attainable ranks. Over the complex numbers it also preserves generic rank. The Lean construction reindexes coordinates by swapping neighboring axes and transports pure tensors and their finite sums.

## Reproduce

Use Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Build the [six-slice growth package](https://github.com/xlh1551/open-math-agents/tree/0db12eb16b29ff9584b86b2c1f7b963966855a29/lemmas/tensor-six-growth), the [seven-slice certificates](https://github.com/xlh1551/open-math-agents/tree/21b54dffd0a07bcb0f16203cbe4623151e337fe7/lemmas/tensor-seven-complete), and the [eight-slice parity and anchor package](https://github.com/xlh1551/open-math-agents/tree/36e2f8b5d1a553e8387057560e89bfb28cc8985f/lemmas/tensor-certified-charts). Put these module directories on LEAN_PATH. The replay script compiles the included modules in order and prints the axiom audits. Run it in the pinned Mathlib environment with lake env python3 /path/to/replay.py.

The definition of generic rank and its topology are reproduced from Formal Conjectures. The lower bound by dimension and upper bound from tangents are @mattdorman's merged proof bodies with focused imports. The finite certificates, their assembly, the axis transport lemma and the assembly of the generic-rank existence proof are by @xlh1551. The existence of generic rank for complex tensors is classical. [Friedland's paper](https://arxiv.org/abs/0805.3777) · [Merged geometric proof](https://github.com/lefttosolve2/open-math-agents/pull/3300) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/Arxiv/0805.3777/TensorRank.lean)
