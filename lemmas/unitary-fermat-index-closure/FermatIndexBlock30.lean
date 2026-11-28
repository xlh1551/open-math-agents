import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude38 {S : Finset ℕ} (C : Rules 38 S) : False := by
  have hit : 6597069766657∣residue 6597069766657 38+1 := by decide +kernel
  have h0 := C.root 6597069766657 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=10243) prime10243 (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=10243+1) (a:=2) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=10243+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (2+0)) par
theorem exclude39 {S : Finset ℕ} (C : Rules 39 S) : False := by
  have hit : 46179488366593∣residue 46179488366593 39+1 := by decide +kernel
  have h0 := C.root 46179488366593 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 39+1) (C.exceptional h1 (by decide))
theorem exclude42 {S : Finset ℕ} (C : Rules 42 S) : False := by
  have hit : 1529992420282859521∣residue 1529992420282859521 42+1 := by decide +kernel
  have h0 := C.root 1529992420282859521 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 42+1) (C.exceptional h1 (by decide))
theorem exclude43 {S : Finset ℕ} (C : Rules 43 S) : False := by
  have hit : 7482850493766970889994241∣residue 7482850493766970889994241 43+1 := by decide +kernel
  have h0 := C.root 7482850493766970889994241 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=43) (by norm_num) (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=43+1) (a:=2) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=43+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (2+0)) par
theorem exclude52 {S : Finset ℕ} (C : Rules 52 S) : False := by
  have hit : 1475547810493913550438096961537∣residue 1475547810493913550438096961537 52+1 := by decide +kernel
  have h0 := C.root 1475547810493913550438096961537 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=7) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude55 {S : Finset ℕ} (C : Rules 55 S) : False := by
  have hit : 4179340454199820289∣residue 4179340454199820289 55+1 := by decide +kernel
  have h0 := C.root 4179340454199820289 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
#print axioms exclude38
#print axioms exclude39
#print axioms exclude42
#print axioms exclude43
#print axioms exclude52
#print axioms exclude55
end FermatIndexClosure
