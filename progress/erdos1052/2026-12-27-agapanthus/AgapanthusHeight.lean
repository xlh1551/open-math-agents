import AgapanthusCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {H P d j k n : ℕ} {xs : List ℕ}

open FiveNoFive FiveSuccessorCatalog

def agpCenter (H P j : ℕ) : ℕ := 4*(H+4*P*j)+13

theorem agp_ceiling {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (check : adoCheck k H xs=true) (phase : H%4=1)
    (big : 13*(16*xs.length+13)+160+(16*xs.length+14)≤4*H+13)
    (top : padicValNat 2 n≤4*H+13) :
    4*bayHeight d+(16*xs.length+13)≤4*H+13 := by
  by_cases far : padicValNat 2 n+(16*xs.length+14)≤4*H+13
  · have := fern_candidate D free
    omega
  have bound := ado_height (T:=padicValNat 2 n+(16*xs.length+13)-(4*H+13))
    D free check phase (by omega) (by omega) (by omega)
  omega

theorem agp_periodic {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (check : agpCheck (4*P) H xs=true) (room : 4*xs.length≤H) (phase : H%4=1)
    (big : 13*(16*xs.length+13)+160+(16*xs.length+14)≤4*H+13)
    (top : padicValNat 2 n≤agpCenter H P j) :
    4*bayHeight d+(16*xs.length+13)≤agpCenter H P j := by
  have lifted := agp_lift j check room
  have res : (H+4*P*j)%4=1 := by rw [mul_assoc 4 P j];omega
  unfold agpCenter at top ⊢
  exact agp_ceiling D free lifted res (by omega) top

theorem agp_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (check : agpCheck (4*P) H xs=true) (len : xs.length=512)
    (room : 4*512≤H) (phase : H%4=1) (big : 13*8205+160+8206≤4*H+13)
    (top : padicValNat 2 n≤agpCenter H P j) :
    4*bayHeight d+8205≤agpCenter H P j := by
  have bound := agp_periodic D free check (by rwa [len]) phase (by rw [len]; exact big) top
  omega

#print axioms agp_ceiling
#print axioms agp_periodic
#print axioms agp_height

end FiveSeedForest
