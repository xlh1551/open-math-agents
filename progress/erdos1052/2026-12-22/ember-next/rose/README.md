# Rose | How close can a divisor of 2ᵉ + 1 get to a power of two?

For natural numbers e, j, h and a proper divisor 1 < d < 2ᵉ + 1, suppose |d − 2ʲ| · 2ʰ ≤ 2ʲ. The Lean theorem `rose_geometric` gives, for h ≥ 1,

    (2h − 1)² < j(e − j)

with the following exceptions.

* For e = 3v with v ≥ 1, the two cases are (j,d) = (v,2ᵛ + 1) and (2v,2²ᵛ − 2ᵛ + 1).
* The isolated case is (e,j,d,h) = (5,2,3,2).

The assumptions force 0 < j < e. The exponent can be composite or even. No forest hypothesis enters this theorem.

For 0 ≤ j ≤ e including h = 0, `rose_two` gives |e − 2j|² + 8eh < 2e(e + 2) with the same exceptions. The originally targeted bound with e + 4 needs only the 3v family (`rose_four`). The isolated example fails both stronger bounds (`rose_five`). The subtraction of one inside the square is sharp. For e = 5v and h = v, the factor 2ᵛ + 1 at j = v and its cofactor at j = 4v both satisfy the hypothesis and (2h)² = j(e − j) outside the exception list (`rose_sharp`).

## Proof map

Write a = min(j,e − j), c = max(j,e − j), u = c − a, B = 2ᵘ. RoseGeometric treats h = 1 and reduces to RoseSides including a separate midpoint argument. Off the midpoint let f be the factor near 2ᵃ and d′ its partner. Yew gives d′q = (2ᶜ − d′)² + B and fq = B(2ᵃ − f)² + 1. RoseCaps and RoseCases handle the exceptional configurations and establish the size bounds on q and |2ᵃ − f|.

In the regular case, start at (x,y,r) = (2ᵃ − f,−1,a). RoseState preserves Bx² − qxy + y² = q·2ʳ, odd y and q dividing neither coordinate. The norm gives 2^min(r,u) | qx − y. While r ≥ u replace the state by ((qx − y)/B,x,r − u).

Write a = nu + w, 0 ≤ w < u. RoseSize uses (qx − y)² + Bx² ≤ q²x² + 2q·2ʳ to propagate strict bounds. At the endpoint put z = (qx − y)/2ʷ. RoseNorm gives 2^(u−w)x² + 2ʷz² = q(1 + xz) and 2^min(w,u−w) ≤ |1 + xz|. With b = a + 1 − h, k = c + 1 − 2h, A = b + nk − nu and C = A + k − w the bounds give |x| < 2ᴬ, |z| < 2^C, A,C > 0 and min(w,u−w) < A + C.

RoseArithmetic sets G = e + 2 − 4h. Then 4A + u = 2w + (2n + 1)G + 2 and 4C + 2w = u + (2n + 3)G + 2. When G < u choose K = 4n + 3 for 2w ≤ u and K = 4n + 5 otherwise. The preceding bounds give u < KG and u + Ku + G ≤ 2e + KG. Multiplication yields u² + G² < 2eG. The same inequality is immediate for u ≤ G ≤ e. RoseInitial translates this to the geometric bound.

This is a separation theorem for a step of the Erdős 1052 investigation. The original problem remains open.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/rose/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, acacia, rose in order. Each module must compile without warnings and match its archived axiom report byte for byte.
