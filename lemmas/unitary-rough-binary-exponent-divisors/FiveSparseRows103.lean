import FiveSparseMass

namespace FiveLeafProduct
private def rows : List WeightRow := [
  ⟨7, 123640651, 26⟩,
  ⟨13, 108185569, 438⟩,
  ⟨19, 109715143, 49⟩,
  ⟨31, 105155064, 109⟩,
  ⟨37, 104229385, 136⟩,
  ⟨61, 101868968, 887⟩,
  ⟨73, 101486506, 1740⟩,
  ⟨79, 102289753, 199⟩,
  ⟨127, 100859270, 2806⟩,
  ⟨157, 101011131, 539⟩,
  ⟨199, 100771533, 749⟩,
  ⟨313, 100371820, 3836⟩,
  ⟨337, 100458028, 1245⟩,
  ⟨397, 100267675, 12703⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100363480, 1230⟩,
  ⟨673, 100160814, 16385⟩,
  ⟨997, 100162753, 3207⟩,
  ⟨1249, 100092281, 16385⟩,
  ⟨1279, 100149131, 2823⟩,
  ⟨1459, 100115066, 4303⟩,
  ⟨1993, 100062389, 16385⟩,
  ⟨1999, 100062540, 15990⟩,
  ⟨2503, 100052164, 16385⟩,
  ⟨2539, 100071306, 6270⟩,
  ⟨2557, 100070889, 6297⟩,
  ⟨2917, 100046494, 16384⟩,
  ⟨4999, 100032214, 16385⟩,
  ⟨5077, 100031907, 16384⟩,
  ⟨5113, 100031768, 16385⟩,
  ⟨5119, 100031745, 16385⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem checks : validRows rows 103=true ∧ sparseTest rows 103<2 := by decide +kernel

theorem force_103 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (source : ∀ p∈EvenFiveSource.simple n, 3∣p+1 → 131073≤p)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    103∈EvenFiveSource.simple n := force_of_rows h hs source big large rows checks.1 checks.2
def certificate103 : List WeightRow := rows

theorem valid103 : validRows certificate103 103=true := checks.1

end FiveLeafProduct
