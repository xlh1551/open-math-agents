import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude14 {S : Finset ℕ} (C : Rules 14 S) : False := by
  have hit : 116928085873074369829035993834596371340386703423373313∣residue 116928085873074369829035993834596371340386703423373313 14+1 := by decide +kernel
  have h0 := C.root 116928085873074369829035993834596371340386703423373313 prime116928085873074369829035993834596371340386703423373313 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=9661881871) prime9661881871 (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=9661881871+1) (a:=4) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=9661881871+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (4+0)) par
theorem exclude15 {S : Finset ℕ} (C : Rules 15 S) : False := by
  have hit : 1214251009∣residue 1214251009 15+1 := by decide +kernel
  have h0 := C.root 1214251009 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have par := C.parity h0 (by decide)
  rw [valuation (x:=1214251009+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=1214251009+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude16 {S : Finset ℕ} (C : Rules 16 S) : False := by
  have hit : 825753601∣residue 825753601 16+1 := by decide +kernel
  have h0 := C.root 825753601 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=113) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬113∣residue 113 16+1) (C.exceptional h1 (by decide))
theorem exclude17 {S : Finset ℕ} (C : Rules 17 S) : False := by
  have hit : 31065037602817∣residue 31065037602817 17+1 := by decide +kernel
  have h0 := C.root 31065037602817 prime31065037602817 (by decide) (by decide) hit
  have h1 := C.child h0 (q:=67) (by norm_num) (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=67+1) (a:=2) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=67+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (2+0)) par
theorem exclude18 {S : Finset ℕ} (C : Rules 18 S) : False := by
  have hit : 13631489∣residue 13631489 18+1 := by decide +kernel
  have h0 := C.root 13631489 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=3) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude19 {S : Finset ℕ} (C : Rules 19 S) : False := by
  have hit : 70525124609∣residue 70525124609 19+1 := by decide +kernel
  have h0 := C.root 70525124609 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=3467) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬3467∣residue 3467 19+1) (C.exceptional h1 (by decide))
#print axioms exclude14
#print axioms exclude15
#print axioms exclude16
#print axioms exclude17
#print axioms exclude18
#print axioms exclude19
end FermatIndexClosure
