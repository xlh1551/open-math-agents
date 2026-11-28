import FermatClosurePrimeBlock12
namespace FermatIndexClosure
theorem prime752107 : Nat.Prime 752107 := by
  apply prime_certificate (a:=2) (fuel:=20) (fs:=[(2,1),(3,1),(103,1),(1217,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime2710954639361 : Nat.Prime 2710954639361 := by
  apply prime_certificate (a:=3) (fuel:=42) (fs:=[(2,16),(5,1),(11,1),(752107,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime752107
theorem prime553309 : Nat.Prime 553309 := by
  apply prime_certificate (a:=6) (fuel:=20) (fs:=[(2,2),(3,1),(7,2),(941,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime9959563 : Nat.Prime 9959563 := by
  apply prime_certificate (a:=2) (fuel:=24) (fs:=[(2,1),(3,2),(553309,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime553309
theorem prime518411 : Nat.Prime 518411 := by
  apply prime_certificate (a:=2) (fuel:=19) (fs:=[(2,1),(5,1),(47,1),(1103,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime2937316727 : Nat.Prime 2937316727 := by
  apply prime_certificate (a:=5) (fuel:=32) (fs:=[(2,1),(2833,1),(518411,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime518411
theorem prime761145015334071629 : Nat.Prime 761145015334071629 := by
  apply prime_certificate (a:=2) (fuel:=60) (fs:=[(2,2),(13,1),(1439,1),(3463,1),(2937316727,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime2937316727
theorem prime188107 : Nat.Prime 188107 := by
  apply prime_certificate (a:=3) (fuel:=18) (fs:=[(2,1),(3,1),(107,1),(293,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime6269 : Nat.Prime 6269 := by
  apply prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(1567,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime50153 : Nat.Prime 50153 := by
  apply prime_certificate (a:=3) (fuel:=16) (fs:=[(2,3),(6269,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact prime6269
theorem prime5227 : Nat.Prime 5227 := by
  apply prime_certificate (a:=2) (fuel:=13) (fs:=[(2,1),(3,1),(13,1),(67,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime5613799 : Nat.Prime 5613799 := by
  apply prime_certificate (a:=15) (fuel:=23) (fs:=[(2,1),(3,1),(179,1),(5227,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime5227
end FermatIndexClosure
