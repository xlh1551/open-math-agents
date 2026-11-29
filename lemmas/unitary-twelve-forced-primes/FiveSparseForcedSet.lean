import FiveSparseResidues
import FiveSparseRows7
import FiveSparseRows13
import FiveSparseRows19
import FiveSparseRows31
import FiveSparseRows37
import FiveSparseRows61
import FiveSparseRows73
import FiveSparseRows79
import FiveSparseRows127
import FiveSparseRows157
import FiveSparseRows199

namespace FiveLeafProduct
open EvenFiveSource

theorem twelve_required {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (sieve : ∀ r∈forbiddenBinaryIndices, padicValNat 2 n%2^(r+1)≠2^r)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5)
    (branch : Odd (padicValNat 2 n) ∨ 4∣padicValNat 2 n) :
    {7,13,19,31,37,61,73,79,103,127,157,199} ⊆ simple n := by
  have source : ∀ p∈simple n, 3∣p+1 → 131073≤p := branch.elim
    (odd_binary_source h hs) (fun four => large_binary_source h hs (core_of_binary_sieve four sieve))
  intro p pm
  simp only [Finset.mem_insert,Finset.mem_singleton] at pm
  rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact force_7 h hs source big large
  · exact force_13 h hs source big large
  · exact force_19 h hs source big large
  · exact force_31 h hs source big large
  · exact force_37 h hs source big large
  · exact force_61 h hs source big large
  · exact force_73 h hs source big large
  · exact force_79 h hs source big large
  · exact force_103 h hs source big large
  · exact force_127 h hs source big large
  · exact force_157 h hs source big large
  · exact force_199 h hs source big large

end FiveLeafProduct
