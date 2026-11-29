import FiveNoFiveObstruction
namespace FiveNoFive
theorem cert7321 : Nat.Prime 7321 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=13) (fs:=[(2,3),(3,1),(5,1),(61,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert523 : Nat.Prime 523 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(3,2),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert17911 : Nat.Prime 17911 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=15) (fs:=[(2,1),(3,2),(5,1),(199,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert6304673 : Nat.Prime 6304673 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=23) (fs:=[(2,5),(11,1),(17911,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert17911
theorem cert51329 : Nat.Prime 51329 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,7),(401,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert15361 : Nat.Prime 15361 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=14) (fs:=[(2,10),(3,1),(5,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert7681 : Nat.Prime 7681 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=13) (fs:=[(2,9),(3,1),(5,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert163841 : Nat.Prime 163841 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=18) (fs:=[(2,15),(5,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert65537 : Nat.Prime 65537 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=17) (fs:=[(2,16)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact (by norm_num1)
theorem cert18913 : Nat.Prime 18913 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=15) (fs:=[(2,5),(3,1),(197,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1409 : Nat.Prime 1409 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,7),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert769 : Nat.Prime 769 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=10) (fs:=[(2,8),(3,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert3329 : Nat.Prime 3329 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,8),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert3833 : Nat.Prime 3833 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,3),(479,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert15073 : Nat.Prime 15073 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=14) (fs:=[(2,5),(3,1),(157,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert7537 : Nat.Prime 7537 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=13) (fs:=[(2,4),(3,1),(157,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert3769 : Nat.Prime 3769 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=12) (fs:=[(2,3),(3,1),(157,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert151681 : Nat.Prime 151681 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=18) (fs:=[(2,7),(3,1),(5,1),(79,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert36097 : Nat.Prime 36097 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=16) (fs:=[(2,8),(3,1),(47,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert18049 : Nat.Prime 18049 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=15) (fs:=[(2,7),(3,1),(47,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert18433 : Nat.Prime 18433 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=15) (fs:=[(2,11),(3,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert709 : Nat.Prime 709 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(3,1),(59,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert286721 : Nat.Prime 286721 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=19) (fs:=[(2,13),(5,1),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1087 : Nat.Prime 1087 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(181,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert4349 : Nat.Prime 4349 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(1087,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert1087
theorem cert8699 : Nat.Prime 8699 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,1),(4349,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert4349
theorem cert30707471 : Nat.Prime 30707471 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=25) (fs:=[(2,1),(5,1),(353,1),(8699,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert8699
theorem cert61414943 : Nat.Prime 61414943 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=26) (fs:=[(2,1),(30707471,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert30707471
theorem cert234850742033 : Nat.Prime 234850742033 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=38) (fs:=[(2,4),(239,1),(61414943,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert61414943
theorem cert120577 : Nat.Prime 120577 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=17) (fs:=[(2,8),(3,1),(157,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert60289 : Nat.Prime 60289 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=16) (fs:=[(2,7),(3,1),(157,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert59393 : Nat.Prime 59393 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=16) (fs:=[(2,11),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert133121 : Nat.Prime 133121 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=18) (fs:=[(2,11),(5,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert12289 : Nat.Prime 12289 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=14) (fs:=[(2,12),(3,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert29009 : Nat.Prime 29009 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=15) (fs:=[(2,4),(7,2),(37,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
end FiveNoFive
