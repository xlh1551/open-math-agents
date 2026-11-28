import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude147 {S : Finset ℕ} (C : Rules 147 S) : False := by
  have hit : 2230074519853062314153571827264836150598041600001∣residue 2230074519853062314153571827264836150598041600001 147+1 := by decide +kernel
  have h0 := C.root 2230074519853062314153571827264836150598041600001 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=3469) (by norm_num) (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=3469+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=3469+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude164 {S : Finset ℕ} (C : Rules 164 S) : False := by
  have hit : 343390041044181900054983258125842173093877961821829176754177∣residue 343390041044181900054983258125842173093877961821829176754177 164+1 := by decide +kernel
  have h0 := C.root 343390041044181900054983258125842173093877961821829176754177 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=17) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬17∣residue 17 164+1) (C.exceptional h1 (by decide))
theorem exclude166 {S : Finset ℕ} (C : Rules 166 S) : False := by
  have hit : 8005705634611551271269985633916919970948098093294822472135213057∣residue 8005705634611551271269985633916919970948098093294822472135213057 166+1 := by decide +kernel
  have h0 := C.root 8005705634611551271269985633916919970948098093294822472135213057 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=40087) prime40087 (by decide) (by decide) (by decide)
  have h2 := C.child h1 (q:=5011) prime5011 (by decide) (by decide) (by decide)
  have par := C.parity h2 (by decide)
  rw [valuation (x:=5011+1) (a:=2) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=5011+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (2+0)) par
theorem exclude178 {S : Finset ℕ} (C : Rules 178 S) : False := by
  have hit : 479744144560996421795040836675707785358665797968769873751310337∣residue 479744144560996421795040836675707785358665797968769873751310337 178+1 := by decide +kernel
  have h0 := C.root 479744144560996421795040836675707785358665797968769873751310337 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=23) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬23∣residue 23 178+1) (C.exceptional h1 (by decide))
theorem exclude184 {S : Finset ℕ} (C : Rules 184 S) : False := by
  have hit : 22953190542224652377639611826608942557783370967811443134226759681∣residue 22953190542224652377639611826608942557783370967811443134226759681 184+1 := by decide +kernel
  have h0 := C.root 22953190542224652377639611826608942557783370967811443134226759681 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude195 {S : Finset ℕ} (C : Rules 195 S) : False := by
  have hit : 9761213910603494986281795830720869047027739722070601061612088452553113601∣residue 9761213910603494986281795830720869047027739722070601061612088452553113601 195+1 := by decide +kernel
  have h0 := C.root 9761213910603494986281795830720869047027739722070601061612088452553113601 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=17) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬17∣residue 17 195+1) (C.exceptional h1 (by decide))
#print axioms exclude147
#print axioms exclude164
#print axioms exclude166
#print axioms exclude178
#print axioms exclude184
#print axioms exclude195
end FermatIndexClosure
