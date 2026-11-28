import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude75 {S : Finset ℕ} (C : Rules 75 S) : False := by
  have hit : 520961043404985083798310879233∣residue 520961043404985083798310879233 75+1 := by decide +kernel
  have h0 := C.root 520961043404985083798310879233 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=17) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬17∣residue 17 75+1) (C.exceptional h1 (by decide))
theorem exclude77 {S : Finset ℕ} (C : Rules 77 S) : False := by
  have hit : 256896736668108699625062401∣residue 256896736668108699625062401 77+1 := by decide +kernel
  have h0 := C.root 256896736668108699625062401 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude81 {S : Finset ℕ} (C : Rules 81 S) : False := by
  have hit : 5241902353849032101525979137∣residue 5241902353849032101525979137 81+1 := by decide +kernel
  have h0 := C.root 5241902353849032101525979137 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=227) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬227∣residue 227 81+1) (C.exceptional h1 (by decide))
theorem exclude83 {S : Finset ℕ} (C : Rules 83 S) : False := by
  have hit : 246947940268608417020015902258307792897∣residue 246947940268608417020015902258307792897 83+1 := by decide +kernel
  have h0 := C.root 246947940268608417020015902258307792897 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=43) (by norm_num) (by decide) (by decide) (by decide)
  have par := C.parity h1 (by decide)
  rw [valuation (x:=43+1) (a:=2) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=43+1) (a:=0) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (2+0)) par
theorem exclude86 {S : Finset ℕ} (C : Rules 86 S) : False := by
  have hit : 6195449970597928748332522715641578258433∣residue 6195449970597928748332522715641578258433 86+1 := by decide +kernel
  have h0 := C.root 6195449970597928748332522715641578258433 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=1109) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬1109∣residue 1109 86+1) (C.exceptional h1 (by decide))
theorem exclude88 {S : Finset ℕ} (C : Rules 88 S) : False := by
  have hit : 148481934042154969241780501829489000449∣residue 148481934042154969241780501829489000449 88+1 := by decide +kernel
  have h0 := C.root 148481934042154969241780501829489000449 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=373) (by norm_num) (by decide) (by decide) (by decide)
  have h2 := C.child h1 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 88+1) (C.exceptional h2 (by decide))
#print axioms exclude75
#print axioms exclude77
#print axioms exclude81
#print axioms exclude83
#print axioms exclude86
#print axioms exclude88
end FermatIndexClosure
