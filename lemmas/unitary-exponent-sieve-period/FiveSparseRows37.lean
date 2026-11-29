import FiveSparseMass

namespace FiveLeafProduct
private def rows : List WeightRow := [
  ⟨7, 124438035, 24⟩,
  ⟨13, 108883280, 182⟩,
  ⟨19, 106030485, 276⟩,
  ⟨31, 105155064, 109⟩,
  ⟨61, 101868968, 887⟩,
  ⟨79, 102289753, 199⟩,
  ⟨103, 101105902, 1497⟩,
  ⟨127, 100859270, 2806⟩,
  ⟨151, 100728960, 3019⟩,
  ⟨157, 101011131, 539⟩,
  ⟨199, 100771533, 749⟩,
  ⟨313, 100371820, 3836⟩,
  ⟨397, 100267675, 12703⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100363480, 1230⟩,
  ⟨823, 100133729, 16385⟩,
  ⟨997, 100162753, 3207⟩,
  ⟨1249, 100092281, 16385⟩,
  ⟨1279, 100149131, 2823⟩,
  ⟨1993, 100062389, 16385⟩,
  ⟨1999, 100062540, 15990⟩,
  ⟨2503, 100052164, 16385⟩,
  ⟨2539, 100071306, 6270⟩,
  ⟨2557, 100070889, 6297⟩,
  ⟨4999, 100032214, 16385⟩,
  ⟨5077, 100031907, 16384⟩,
  ⟨5113, 100031768, 16385⟩,
  ⟨5119, 100031745, 16385⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem checks : validRows rows 37=true ∧ sparseTest rows 37<2 := by decide +kernel

theorem force_37 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (source : ∀ p∈EvenFiveSource.simple n, 3∣p+1 → 131073≤p)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    37∈EvenFiveSource.simple n := force_of_rows h hs source big large rows checks.1 checks.2
def certificate37 : List WeightRow := rows

theorem valid37 : validRows certificate37 37=true := checks.1

end FiveLeafProduct
