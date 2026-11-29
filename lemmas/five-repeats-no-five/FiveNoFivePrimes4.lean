import FiveNoFivePrimes3
namespace FiveNoFive
theorem cert26891 : Nat.Prime 26891 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=15) (fs:=[(2,1),(5,1),(2689,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2689
theorem cert2707 : Nat.Prime 2707 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,1),(3,1),(11,1),(41,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert43313 : Nat.Prime 43313 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,4),(2707,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert2707
theorem cert2719 : Nat.Prime 2719 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,1),(3,2),(151,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert174017 : Nat.Prime 174017 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=18) (fs:=[(2,6),(2719,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert2719
theorem cert2767 : Nat.Prime 2767 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,1),(3,1),(461,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert44273 : Nat.Prime 44273 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,4),(2767,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert2767
theorem cert2851 : Nat.Prime 2851 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,1),(3,1),(5,2),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert17107 : Nat.Prime 17107 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=15) (fs:=[(2,1),(3,1),(2851,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2851
end FiveNoFive
