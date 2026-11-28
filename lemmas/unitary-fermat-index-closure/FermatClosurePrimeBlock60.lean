import FermatClosurePrimeBlock48
namespace FermatIndexClosure
theorem prime9318347 : Nat.Prime 9318347 := by
  apply prime_certificate (a:=2) (fuel:=24) (fs:=[(2,1),(17,1),(274069,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime274069
theorem prime1766730974551267606529 : Nat.Prime 1766730974551267606529 := by
  apply prime_certificate (a:=11) (fuel:=71) (fs:=[(2,36),(31,1),(89,1),(9318347,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime9318347
theorem prime536699 : Nat.Prime 536699 := by
  apply prime_certificate (a:=2) (fuel:=20) (fs:=[(2,1),(149,1),(1801,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime140091319777 : Nat.Prime 140091319777 := by
  apply prime_certificate (a:=10) (fuel:=38) (fs:=[(2,5),(3,1),(2719,1),(536699,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime536699
theorem prime46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  apply prime_certificate (a:=5) (fuel:=76) (fs:=[(2,33),(3,1),(13,1),(140091319777,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime140091319777
theorem prime22433 : Nat.Prime 22433 := by
  apply prime_certificate (a:=3) (fuel:=15) (fs:=[(2,5),(701,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime314063 : Nat.Prime 314063 := by
  apply prime_certificate (a:=5) (fuel:=19) (fs:=[(2,1),(7,1),(22433,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime22433
theorem prime628127 : Nat.Prime 628127 := by
  apply prime_certificate (a:=5) (fuel:=20) (fs:=[(2,1),(314063,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact prime314063
theorem prime5736551 : Nat.Prime 5736551 := by
  apply prime_certificate (a:=7) (fuel:=23) (fs:=[(2,1),(5,2),(31,1),(3701,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime1009632977 : Nat.Prime 1009632977 := by
  apply prime_certificate (a:=3) (fuel:=30) (fs:=[(2,4),(11,1),(5736551,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime5736551
theorem prime3352259691276003929527 : Nat.Prime 3352259691276003929527 := by
  apply prime_certificate (a:=3) (fuel:=72) (fs:=[(2,1),(3,1),(7,1),(127,1),(991,1),(628127,1),(1009632977,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime628127
  · exact prime1009632977
theorem prime12704513261569 : Nat.Prime 12704513261569 := by
  apply prime_certificate (a:=11) (fuel:=44) (fs:=[(2,33),(3,1),(17,1),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
end FermatIndexClosure
