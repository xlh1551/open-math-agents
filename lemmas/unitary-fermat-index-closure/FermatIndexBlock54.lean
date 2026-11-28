import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude117 {S : Finset ℕ} (C : Rules 117 S) : False := by
  have hit : 9304595970494411110326649421962412033∣residue 9304595970494411110326649421962412033 117+1 := by decide +kernel
  have h0 := C.root 9304595970494411110326649421962412033 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude122 {S : Finset ℕ} (C : Rules 122 S) : False := by
  have hit : 111331351706159727817280425663664652445286401∣residue 111331351706159727817280425663664652445286401 122+1 := by decide +kernel
  have h0 := C.root 111331351706159727817280425663664652445286401 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=197) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬197∣residue 197 122+1) (C.exceptional h1 (by decide))
theorem exclude125 {S : Finset ℕ} (C : Rules 125 S) : False := by
  have hit : 850705917302346158658436518579420528641∣residue 850705917302346158658436518579420528641 125+1 := by decide +kernel
  have h0 := C.root 850705917302346158658436518579420528641 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=23) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬23∣residue 23 125+1) (C.exceptional h1 (by decide))
theorem exclude133 {S : Finset ℕ} (C : Rules 133 S) : False := by
  have hit : 3836232386548105510567872577199319351015739156856833∣residue 3836232386548105510567872577199319351015739156856833 133+1 := by decide +kernel
  have h0 := C.root 3836232386548105510567872577199319351015739156856833 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=4057) (by norm_num) (by decide) (by decide) (by decide)
  have h2 := C.child h1 (q:=2029) (by norm_num) (by decide) (by decide) (by decide)
  have par := C.parity h2 (by decide)
  rw [valuation (x:=2029+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=2029+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude142 {S : Finset ℕ} (C : Rules 142 S) : False := by
  have hit : 363618066009591119386121910507749518730588867002369∣residue 363618066009591119386121910507749518730588867002369 142+1 := by decide +kernel
  have h0 := C.root 363618066009591119386121910507749518730588867002369 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have par := C.parity h0 (by decide)
  rw [valuation (x:=363618066009591119386121910507749518730588867002369+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=363618066009591119386121910507749518730588867002369+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude144 {S : Finset ℕ} (C : Rules 144 S) : False := by
  have hit : 3032901347000164747248857685080177164813336577∣residue 3032901347000164747248857685080177164813336577 144+1 := by decide +kernel
  have h0 := C.root 3032901347000164747248857685080177164813336577 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 144+1) (C.exceptional h1 (by decide))
#print axioms exclude117
#print axioms exclude122
#print axioms exclude125
#print axioms exclude133
#print axioms exclude142
#print axioms exclude144
end FermatIndexClosure
