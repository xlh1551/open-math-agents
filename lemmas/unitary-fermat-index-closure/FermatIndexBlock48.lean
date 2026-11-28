import FermatIndexClosure
import FermatClosurePrimeBlock72
namespace FermatIndexClosure
theorem exclude90 {S : Finset ℕ} (C : Rules 90 S) : False := by
  have hit : 985016348367230226078056532654006730753∣residue 985016348367230226078056532654006730753 90+1 := by decide +kernel
  have h0 := C.root 985016348367230226078056532654006730753 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=23) (by norm_num) (by decide) (by decide) (by decide)
theorem exclude93 {S : Finset ℕ} (C : Rules 93 S) : False := by
  have hit : 7316007754729683197725441917976577∣residue 7316007754729683197725441917976577 93+1 := by decide +kernel
  have h0 := C.root 7316007754729683197725441917976577 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=41) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬41∣residue 41 93+1) (C.exceptional h1 (by decide))
theorem exclude99 {S : Finset ℕ} (C : Rules 99 S) : False := by
  have hit : 329244355096077565991935730125897729∣residue 329244355096077565991935730125897729 99+1 := by decide +kernel
  have h0 := C.root 329244355096077565991935730125897729 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have par := C.parity h0 (by decide)
  rw [valuation (x:=329244355096077565991935730125897729+1) (a:=1) Nat.prime_two (by decide) (by decide) (by decide),
      valuation (x:=329244355096077565991935730125897729+1) (a:=1) Nat.prime_five (by decide) (by decide) (by decide)] at par
  exact (by decide : ¬Odd (1+1)) par
theorem exclude103 {S : Finset ℕ} (C : Rules 103 S) : False := by
  have hit : 308096120572890968848095925369777111595921440769∣residue 308096120572890968848095925369777111595921440769 103+1 := by decide +kernel
  have h0 := C.root 308096120572890968848095925369777111595921440769 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=11) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬11∣residue 11 103+1) (C.exceptional h1 (by decide))
theorem exclude107 {S : Finset ℕ} (C : Rules 107 S) : False := by
  have hit : 3346902437331832346018436558958369334886401∣residue 3346902437331832346018436558958369334886401 107+1 := by decide +kernel
  have h0 := C.root 3346902437331832346018436558958369334886401 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  have h1 := C.child h0 (q:=1877) (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬1877∣residue 1877 107+1) (C.exceptional h1 (by decide))
theorem exclude116 {S : Finset ℕ} (C : Rules 116 S) : False := by
  have hit : 4563438810603420826872624280490561141381005313∣residue 4563438810603420826872624280490561141381005313 116+1 := by decide +kernel
  have h0 := C.root 4563438810603420826872624280490561141381005313 (prime_of_hit (by decide) (by decide +kernel) hit) (by decide) (by decide) hit
  exact C.noSquare h0 (q:=29) (by norm_num) (by decide) (by decide) (by decide)
#print axioms exclude90
#print axioms exclude93
#print axioms exclude99
#print axioms exclude103
#print axioms exclude107
#print axioms exclude116
end FermatIndexClosure
