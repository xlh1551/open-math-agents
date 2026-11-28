import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude2 {S : Finset ℕ} (C : Rules 2 S) : False := by
  have hit : 17∣residue 17 2+1 := by decide +kernel
  have h0 := C.root 17 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude3 {S : Finset ℕ} (C : Rules 3 S) : False := by
  have hit : 257∣residue 257 3+1 := by decide +kernel
  have h0 := C.root 257 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=43) (by norm_num) (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=43+1) (a:=2) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=43+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (2+0)) par
theorem exclude4 {S : Finset ℕ} (C : Rules 4 S) : False := by
  have hit : 65537∣residue 65537 4+1 := by decide +kernel
  have h0 := C.root 65537 prime65537 (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude5 {S : Finset ℕ} (C : Rules 5 S) : False := by
  have hit : 641∣residue 641 5+1 := by decide +kernel
  have h0 := C.root 641 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=107) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬107∣residue 107 5+1) (C.exceptional h1 (by decide))
theorem exclude6 {S : Finset ℕ} (C : Rules 6 S) : False := by
  have hit : 274177∣residue 274177 6+1 := by decide +kernel
  have h0 := C.root 274177 prime274177 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=137089) prime137089 (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=137089+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=137089+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude7 {S : Finset ℕ} (C : Rules 7 S) : False := by
  have hit : 5704689200685129054721∣residue 5704689200685129054721 7+1 := by decide +kernel
  have h0 := C.root 5704689200685129054721 prime5704689200685129054721 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=407477800048937789623) prime407477800048937789623 (by decide) (by decide) (by decide)
  have h2 := C.child h1 (q:=59) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬59∣residue 59 7+1) (C.exceptional h2 (by decide))
#print axioms exclude2
#print axioms exclude3
#print axioms exclude4
#print axioms exclude5
#print axioms exclude6
#print axioms exclude7
end FermatIndexClosure
