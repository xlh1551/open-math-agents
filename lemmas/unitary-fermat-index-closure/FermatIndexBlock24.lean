import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude28 {S : Finset ℕ} (C : Rules 28 S) : False := by
  have hit : 1766730974551267606529∣residue 1766730974551267606529 28+1 := by decide +kernel
  have h0 := C.root 1766730974551267606529 prime1766730974551267606529 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 28+1) (C.exceptional h1 (by decide))
theorem exclude29 {S : Finset ℕ} (C : Rules 29 S) : False := by
  have hit : 2405286912458753∣residue 2405286912458753 29+1 := by decide +kernel
  have h0 := C.root 2405286912458753 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude30 {S : Finset ℕ} (C : Rules 30 S) : False := by
  have hit : 640126220763137∣residue 640126220763137 30+1 := by decide +kernel
  have h0 := C.root 640126220763137 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=53) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬53∣residue 53 30+1) (C.exceptional h1 (by decide))
theorem exclude31 {S : Finset ℕ} (C : Rules 31 S) : False := by
  have hit : 46931635677864055013377∣residue 46931635677864055013377 31+1 := by decide +kernel
  have h0 := C.root 46931635677864055013377 prime46931635677864055013377 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=3352259691276003929527) prime3352259691276003929527 (by decide) (by decide) (by decide)
  have h2 := C.child h1 (q:=41) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬41∣residue 41 31+1) (C.exceptional h2 (by decide))
theorem exclude32 {S : Finset ℕ} (C : Rules 32 S) : False := by
  have hit : 25409026523137∣residue 25409026523137 32+1 := by decide +kernel
  have h0 := C.root 25409026523137 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=12704513261569) prime12704513261569 (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=12704513261569+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=12704513261569+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude36 {S : Finset ℕ} (C : Rules 36 S) : False := by
  have hit : 2748779069441∣residue 2748779069441 36+1 := by decide +kernel
  have h0 := C.root 2748779069441 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=23) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬23∣residue 23 36+1) (C.exceptional h1 (by decide))
#print axioms exclude28
#print axioms exclude29
#print axioms exclude30
#print axioms exclude31
#print axioms exclude32
#print axioms exclude36
end FermatIndexClosure
