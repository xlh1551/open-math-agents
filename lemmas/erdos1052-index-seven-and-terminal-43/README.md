# When 43 is the only small terminal witness

In either five-repeated-prime case of Erdős 1052, let a be the exponent of 2. Suppose d > 1 divides a and its binary component uses just one repeated odd prime occurrence. Lean proves that d = 7, or the component contains 7 or 31. In particular, a component with 43 and neither 7 nor 31 is exactly the index-7 component, which consists of 43 alone.

Here is the numerical distinction used in the proof. When 7 does not divide d, the only possible leading factors are 1, 3/2 and 2/3, each controlled to within the multiplicative factor 262144/262143. The presence of 43 fixes the odd payment at 11. For a component of abundance at most 11/10, the only possible abundance is therefore within that same factor of 33/32. If it also contains 127, the two primes alone give (44/43)(128/127), already too large. Otherwise, deleting 43 makes at most one new terminal. That prime must be at least 500, and the remaining terminals have Mersenne exponents greater than 11. The resulting upper bound lies below the permitted interval.

A second theorem controls what is lost by enumerating only the primes below a cutoff. Remove all vertices below 2^b, with b odd and at least three. The remaining forest's reciprocal abundance deficit is at most 16/(21·2^b) plus 2(H+e)/(2^b−1). Here H counts the removed vertices without a parent among the removed vertices, and e counts the repeated odd occurrences in the remaining forest. Different new terminals must have different removed children. This allows finite enumeration of the small primes while rigorously accounting for every larger one.

The absolute bound on a is still open. @xlh1551 supplied the new proofs. The cases are from @billylubanski's reduction and the forest extends @tctx's fixed-257 construction. Compile the sources in audit.txt order with the packages listed below.

Prerequisites and earlier results

- https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five
- https://github.com/xlh1551/open-math-agents/tree/5a3cae7a5923895641ff6e615379b9933bfaaabd/lemmas/erdos1052-prime-index-families
- https://github.com/xlh1551/open-math-agents/tree/c2de57423a070a3b1f45d115ccfeee56338f404f/lemmas/erdos1052-binary-block-160627
- https://github.com/xlh1551/open-math-agents/tree/16abbdc361d26e87d69a936f5e26264e67012103/lemmas/erdos1052-absolute-cofactor-pair
- https://github.com/xlh1551/open-math-agents/tree/ae7f304207f97b3088ee37aae81c90a706b9c47a/lemmas/erdos1052-large-binary-divisor-spectrum
- https://github.com/xlh1551/open-math-agents/tree/72020d25cc931b5b6f38f2a0fe9ec8f7f920d9b6/lemmas/erdos1052-simultaneous-exceptional-blocks
- https://github.com/xlh1551/open-math-agents/tree/17d8ae3d4da2ff8ffa8e68566b098c39845881e6/lemmas/erdos1052-local-large-prime-count
- https://github.com/xlh1551/open-math-agents/tree/1d7731a9341ce63a196091446455aa2dd9b038f9/lemmas/erdos1052-all-prime-families
- https://github.com/xlh1551/open-math-agents/tree/c7b21cd2200efff5b1d726258ceb610554f77f89/lemmas/erdos1052-exceptional-prime-children
- https://github.com/xlh1551/open-math-agents/tree/6892559899647ec677d135b04fc113d165c4d078/lemmas/erdos1052-binary-forest-mersenne-window
- https://github.com/xlh1551/open-math-agents/tree/fbe13efb436cfdb445e981e4848687283fd34bb4/lemmas/erdos1052-every-nested-binary-quotient
- https://github.com/xlh1551/open-math-agents/tree/6e2e2a6b4be4799431b3d9ff96cd7335eb31f57d/lemmas/erdos1052-all-divisor-valuation-bound
- https://github.com/xlh1551/open-math-agents/tree/9a1de406eec1df607051e0157fa803c90a4093eb/lemmas/erdos1052-odd-prime-cost-growth
- https://github.com/xlh1551/open-math-agents/tree/59c68c090e872e8c951347f8a8b017752c800319/lemmas/erdos1052-divisor-multiplicity-growth
- https://github.com/xlh1551/open-math-agents/tree/545f427c9cf7697cab3632235f96a980b2c300aa/lemmas/erdos1052-small-terminal-primes
- https://github.com/xlh1551/open-math-agents/tree/4c06c9f55e693c4d2160b85be071130a69a20b64/lemmas/erdos1052-six-source-forests
