import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude8 {S : Finset ℕ} (C : Rules 8 S) : False := by
  have hit : 1238926361552897∣residue 1238926361552897 8+1 := by decide +kernel
  have h0 := C.root 1238926361552897 prime1238926361552897 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=206487726925483) prime206487726925483 (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=206487726925483+1) (a:=2) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=206487726925483+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (2+0)) par
theorem exclude9 {S : Finset ℕ} (C : Rules 9 S) : False := by
  have hit : 2424833∣residue 2424833 9+1 := by decide +kernel
  have h0 := C.root 2424833 prime2424833 (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude10 {S : Finset ℕ} (C : Rules 10 S) : False := by
  have hit : 45592577∣residue 45592577 10+1 := by decide +kernel
  have h0 := C.root 45592577 prime45592577 (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude11 {S : Finset ℕ} (C : Rules 11 S) : False := by
  have hit : 319489∣residue 319489 11+1 := by decide +kernel
  have h0 := C.root 319489 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have par := C.parity h0 (by decide)
  rw [valuation (x:=319489+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=319489+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude12 {S : Finset ℕ} (C : Rules 12 S) : False := by
  have hit : 26017793∣residue 26017793 12+1 := by decide +kernel
  have h0 := C.root 26017793 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude13 {S : Finset ℕ} (C : Rules 13 S) : False := by
  have hit : 2710954639361∣residue 2710954639361 13+1 := by decide +kernel
  have h0 := C.root 2710954639361 prime2710954639361 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=59) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬59∣residue 59 13+1) (C.exceptional h1 (by decide))
#print axioms exclude8
#print axioms exclude9
#print axioms exclude10
#print axioms exclude11
#print axioms exclude12
#print axioms exclude13
end FermatIndexClosure
