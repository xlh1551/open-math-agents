import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude58 {S : Finset ℕ} (C : Rules 58 S) : False := by
  have hit : 219055085875300925441∣residue 219055085875300925441 58+1 := by decide +kernel
  have h0 := C.root 219055085875300925441 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=1667) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬1667∣residue 1667 58+1) (C.exceptional h1 (by decide))
theorem exclude61 {S : Finset ℕ} (C : Rules 61 S) : False := by
  have hit : 4057181540151185357230047233∣residue 4057181540151185357230047233 61+1 := by decide +kernel
  have h0 := C.root 4057181540151185357230047233 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 61+1) (C.exceptional h1 (by decide))
theorem exclude62 {S : Finset ℕ} (C : Rules 62 S) : False := by
  have hit : 12857380619375557476353∣residue 12857380619375557476353 62+1 := by decide +kernel
  have h0 := C.root 12857380619375557476353 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 62+1) (C.exceptional h1 (by decide))
theorem exclude65 {S : Finset ℕ} (C : Rules 65 S) : False := by
  have hit : 357393347081793620781479724788482049∣residue 357393347081793620781479724788482049 65+1 := by decide +kernel
  have h0 := C.root 357393347081793620781479724788482049 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude71 {S : Finset ℕ} (C : Rules 71 S) : False := by
  have hit : 6450752615599935361908737∣residue 6450752615599935361908737 71+1 := by decide +kernel
  have h0 := C.root 6450752615599935361908737 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude73 {S : Finset ℕ} (C : Rules 73 S) : False := by
  have hit : 188894659314785808547841∣residue 188894659314785808547841 73+1 := by decide +kernel
  have h0 := C.root 188894659314785808547841 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=7) (by norm_num) (by decide) (by decide) (by decide)
#print axioms exclude58
#print axioms exclude61
#print axioms exclude62
#print axioms exclude65
#print axioms exclude71
#print axioms exclude73
end FermatIndexClosure
