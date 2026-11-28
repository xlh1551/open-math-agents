import FermatClosurePrimeBlock60
namespace FermatIndexClosure
theorem prime10243 : Nat.Prime 10243 := by
  apply prime_certificate (a:=7) (fuel:=14) (fs:=[(2,1),(3,2),(569,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime40087 : Nat.Prime 40087 := by
  apply prime_certificate (a:=3) (fuel:=16) (fs:=[(2,1),(3,2),(17,1),(131,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime5011 : Nat.Prime 5011 := by
  apply prime_certificate (a:=2) (fuel:=13) (fs:=[(2,1),(3,1),(5,1),(167,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime6287 : Nat.Prime 6287 := by
  apply prime_certificate (a:=7) (fuel:=13) (fs:=[(2,1),(7,1),(449,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime23539 : Nat.Prime 23539 := by
  apply prime_certificate (a:=2) (fuel:=15) (fs:=[(2,1),(3,1),(3923,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
end FermatIndexClosure
