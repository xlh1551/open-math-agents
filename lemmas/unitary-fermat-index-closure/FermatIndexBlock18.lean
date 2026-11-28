import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude21 {S : Finset ℕ} (C : Rules 21 S) : False := by
  have hit : 4485296422913∣residue 4485296422913 21+1 := by decide +kernel
  have h0 := C.root 4485296422913 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=10487) prime10487 (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬10487∣residue 10487 21+1) (C.exceptional h1 (by decide))
theorem exclude22 {S : Finset ℕ} (C : Rules 22 S) : False := by
  have hit : 64658705994591851009055774868504577∣residue 64658705994591851009055774868504577 22+1 := by decide +kernel
  have h0 := C.root 64658705994591851009055774868504577 prime64658705994591851009055774868504577 (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude23 {S : Finset ℕ} (C : Rules 23 S) : False := by
  have hit : 167772161∣residue 167772161 23+1 := by decide +kernel
  have h0 := C.root 167772161 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=27962027) prime27962027 (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬27962027∣residue 27962027 23+1) (C.exceptional h1 (by decide))
theorem exclude25 {S : Finset ℕ} (C : Rules 25 S) : False := by
  have hit : 204393464266227713∣residue 204393464266227713 25+1 := by decide +kernel
  have h0 := C.root 204393464266227713 prime204393464266227713 (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude26 {S : Finset ℕ} (C : Rules 26 S) : False := by
  have hit : 76861124116481∣residue 76861124116481 26+1 := by decide +kernel
  have h0 := C.root 76861124116481 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=12810187352747) prime12810187352747 (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬12810187352747∣residue 12810187352747 26+1) (C.exceptional h1 (by decide))
theorem exclude27 {S : Finset ℕ} (C : Rules 27 S) : False := by
  have hit : 151413703311361∣residue 151413703311361 27+1 := by decide +kernel
  have h0 := C.root 151413703311361 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=179) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬179∣residue 179 27+1) (C.exceptional h1 (by decide))
#print axioms exclude21
#print axioms exclude22
#print axioms exclude23
#print axioms exclude25
#print axioms exclude26
#print axioms exclude27
end FermatIndexClosure
