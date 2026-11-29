import FiveNoFiveResidualIndex
namespace FiveNoFive
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
private theorem middlePrime1229 : Nat.Prime 1229 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(307,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime1543 : Nat.Prime 1543 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=11) (fs:=[(2,1),(3,1),(257,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime45512329 : Nat.Prime 45512329 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=26) (fs:=[(2,3),(3,1),(1229,1),(1543,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact middlePrime1229
  · exact middlePrime1543

private theorem middlePrime1657 : Nat.Prime 1657 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=11) (fs:=[(2,3),(3,2),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime2161 : Nat.Prime 2161 := by
  apply FermatIndexClosure.prime_certificate (a:=23) (fuel:=12) (fs:=[(2,4),(3,3),(5,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime1151642337187 : Nat.Prime 1151642337187 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=41) (fs:=[(2,1),(3,1),(11,2),(443,1),(1657,1),(2161,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact middlePrime1657
  · exact middlePrime2161

private theorem middlePrime541 : Nat.Prime 541 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(3,3),(5,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime1831 : Nat.Prime 1831 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(5,1),(61,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime71321113 : Nat.Prime 71321113 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=27) (fs:=[(2,3),(3,2),(541,1),(1831,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact middlePrime541
  · exact middlePrime1831

private theorem middlePrime1873 : Nat.Prime 1873 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=11) (fs:=[(2,4),(3,2),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime881 : Nat.Prime 881 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=10) (fs:=[(2,4),(5,1),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime883 : Nat.Prime 883 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(3,2),(7,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime14009 : Nat.Prime 14009 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,3),(17,1),(103,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime28019 : Nat.Prime 28019 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=15) (fs:=[(2,1),(14009,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (by norm_num1)
  · exact middlePrime14009

private theorem middlePrime56039 : Nat.Prime 56039 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=16) (fs:=[(2,1),(28019,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (by norm_num1)
  · exact middlePrime28019

private theorem middlePrime1743761079881 : Nat.Prime 1743761079881 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=41) (fs:=[(2,3),(5,1),(881,1),(883,1),(56039,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact middlePrime881
  · exact middlePrime883
  · exact middlePrime56039

private theorem middlePrime2193521580602679261931 : Nat.Prime 2193521580602679261931 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=71) (fs:=[(2,1),(3,1),(5,1),(61,1),(367,1),(1873,1),(1743761079881,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact middlePrime1873
  · exact middlePrime1743761079881

private theorem middlePrime1699 : Nat.Prime 1699 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(283,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime1879 : Nat.Prime 1879 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=11) (fs:=[(2,1),(3,1),(313,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime11353 : Nat.Prime 11353 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=14) (fs:=[(2,3),(3,1),(11,1),(43,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)

private theorem middlePrime1522229335747 : Nat.Prime 1522229335747 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=41) (fs:=[(2,1),(3,1),(7,1),(1699,1),(1879,1),(11353,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact middlePrime1699
  · exact middlePrime1879
  · exact middlePrime11353

private theorem middleIndex1543 : BadIndex 1543 := by
  apply badIndex (q:=45512329) middlePrime45512329 (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u:=5) middlePrime45512329 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide

private theorem middleIndex1549 : BadIndex 1549 := by
  exact badIndex_divisor (v:=4451998869061989312519568123125572017257251) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1597 : BadIndex 1597 := by
  exact badIndex_divisor (v:=154414585369847792316011) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1657 : BadIndex 1657 := by
  apply badIndex (q:=1151642337187) middlePrime1151642337187 (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u:=3797441) middlePrime1151642337187 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide

private theorem middleIndex1663 : BadIndex 1663 := by
  exact badIndex_divisor (v:=2581722618387947) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1693 : BadIndex 1693 := by
  exact badIndex_divisor (v:=4948983910284158284280949700383491609217577054379) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1723 : BadIndex 1723 := by
  exact badIndex_divisor (v:=12209847761303531) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1741 : BadIndex 1741 := by
  exact badIndex_divisor (v:=130611215276657814724409) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1747 : BadIndex 1747 := by
  exact badIndex_divisor (v:=1016572313) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1753 : BadIndex 1753 := by
  exact badIndex_divisor (v:=4893972298219433321) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1759 : BadIndex 1759 := by
  exact badIndex_divisor (v:=15099257) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1783 : BadIndex 1783 := by
  exact badIndex_divisor (v:=26617305107) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1801 : BadIndex 1801 := by
  exact badIndex_divisor (v:=7408690271475603907656605363) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1831 : BadIndex 1831 := by
  apply badIndex (q:=71321113) middlePrime71321113 (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u:=23) middlePrime71321113 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide

private theorem middleIndex1861 : BadIndex 1861 := by
  exact badIndex_divisor (v:=855074120363) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1867 : BadIndex 1867 := by
  exact badIndex_divisor (v:=239827826219) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))

private theorem middleIndex1873 : BadIndex 1873 := by
  apply badIndex (q:=2193521580602679261931) middlePrime2193521580602679261931 (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u:=10873451) middlePrime2193521580602679261931 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide

private theorem middleIndex1879 : BadIndex 1879 := by
  apply badIndex (q:=1522229335747) middlePrime1522229335747 (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))
  apply block_complement (u:=284927) middlePrime1522229335747 (by decide) (by decide) (by decide) (by decide) (by decide)
  intro b bm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  rcases bm with rfl|rfl|rfl|rfl <;> decide

private theorem middleIndex1951 : BadIndex 1951 := by
  exact badIndex_divisor (v:=4084579398971) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))
def middleIndices : List ℕ := [1543,1549,1597,1657,1663,1693,1723,1741,1747,1753,1759,1783,1801,1831,1861,1867,1873,1879,1951]
theorem excluded_middle_indices : ∀d∈middleIndices,BadIndex d := by
  intro d hd
  simp only [middleIndices,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact middleIndex1543
  · exact middleIndex1549
  · exact middleIndex1597
  · exact middleIndex1657
  · exact middleIndex1663
  · exact middleIndex1693
  · exact middleIndex1723
  · exact middleIndex1741
  · exact middleIndex1747
  · exact middleIndex1753
  · exact middleIndex1759
  · exact middleIndex1783
  · exact middleIndex1801
  · exact middleIndex1831
  · exact middleIndex1861
  · exact middleIndex1867
  · exact middleIndex1873
  · exact middleIndex1879
  · exact middleIndex1951
end FiveNoFive
#print axioms FiveNoFive.excluded_middle_indices
