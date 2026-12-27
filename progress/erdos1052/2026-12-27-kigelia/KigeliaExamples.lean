import KigeliaWidths

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem kgl_mod16_7 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤28)
    (res : p%16=7) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width28 D free pp fac near
  have tab : ∀ i : Fin 256, kglClear (7+16*i.val) 6 0 1=true := by
    decide +kernel
  let i : Fin 256 := ⟨p%4096/16,by omega⟩
  rw [show p%4096=7+16*i.val by dsimp [i];omega]
  exact tab i

theorem kgl_mod32_31 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤30)
    (res : p%32=31) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width30 D free pp fac near
  have tab : ∀ i : Fin 128, kglClear (31+32*i.val) 12 0 3=true := by
    decide +kernel
  let i : Fin 128 := ⟨p%4096/32,by omega⟩
  rw [show p%4096=31+32*i.val by dsimp [i];omega]
  exact tab i

theorem kgl_mod64_25 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤32)
    (res : p%64=25) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width32 D free pp fac near
  have tab : ∀ i : Fin 64, kglClear (25+64*i.val) 24 0 6=true := by
    decide +kernel
  let i : Fin 64 := ⟨p%4096/64,by omega⟩
  rw [show p%4096=25+64*i.val by dsimp [i];omega]
  exact tab i

theorem kgl_mod256_45 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤34)
    (res : p%256=45) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width34 D free pp fac near
  have tab : ∀ i : Fin 16, kglClear (45+256*i.val) 48 0 12=true := by
    decide +kernel
  let i : Fin 16 := ⟨p%4096/256,by omega⟩
  rw [show p%4096=45+256*i.val by dsimp [i];omega]
  exact tab i

theorem kgl_mod512_47 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤36)
    (res : p%512=47) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width36 D free pp fac near
  have tab : ∀ i : Fin 8, kglClear (47+512*i.val) 96 0 24=true := by
    decide +kernel
  let i : Fin 8 := ⟨p%4096/512,by omega⟩
  rw [show p%4096=47+512*i.val by dsimp [i];omega]
  exact tab i

theorem kgl_mod512_383 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤36)
    (res : p%512=383) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width36 D free pp fac near
  have tab : ∀ i : Fin 8, kglClear (383+512*i.val) 96 0 24=true := by
    decide +kernel
  let i : Fin 8 := ⟨p%4096/512,by omega⟩
  rw [show p%4096=383+512*i.val by dsimp [i];omega]
  exact tab i

theorem kgl_mod2048_15 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤38)
    (res : p%2048=15) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width38 D free pp fac near
  have tab : ∀ i : Fin 2, kglClear (15+2048*i.val) 193 1 48=true := by
    decide +kernel
  let i : Fin 2 := ⟨p%4096/2048,by omega⟩
  rw [show p%4096=15+2048*i.val by dsimp [i];omega]
  exact tab i

theorem kgl_mod4096_1359 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤40)
    (res : p%4096=1359) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width40 D free pp fac near
  rw [res]
  decide +kernel

theorem kgl_mod4096_3071 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : elmDistance (padicValNat 2 n) (2*bayWidth d)≤40)
    (res : p%4096=3071) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  apply kgl_width40 D free pp fac near
  rw [res]
  decide +kernel

#print axioms kgl_mod16_7
#print axioms kgl_mod32_31
#print axioms kgl_mod64_25
#print axioms kgl_mod256_45
#print axioms kgl_mod512_47
#print axioms kgl_mod512_383
#print axioms kgl_mod2048_15
#print axioms kgl_mod4096_1359
#print axioms kgl_mod4096_3071

end FiveSeedForest
