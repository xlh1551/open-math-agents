import GleditsiaDefs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def gltMask (w b : ℕ) : ℕ :=
  if w=1 then
    if b=0 then 108938723484783862970664878080 else 54469361742391931485332439040
  else if b=0 then 6493253915595046458880 else 3246626957797523229440

def gltReady (k p : ℕ) : Bool :=
  (153504574053254441046200393472/2^((p^2/2^(k+2)+2^(k+1))%120))%2 == 1

def gltTry (k p w b : ℕ) : Bool :=
  (gltMask w b/2^((p^2/2^(k+2)+2^(k+1))%120))%2 == 1

theorem glt_masks : ∀ z : Fin 120, ∀ v b : Fin 2,
    let w := 2*v.val+1
    let y := endiveDiff (z.val+b.val) (2^w+1)
    endiveDigit y=true → endiveSuffix (z.val+b.val) y=true →
    (153504574053254441046200393472/2^z.val)%2=1 ∧
      (gltMask w b.val/2^z.val)%2=1 := by decide +kernel

theorem glt_gate (H : EndiveRecord e d j h u g m t f x q)
    (tp : 31≤t) (eq : k+1=t) (ew : e%4 ∈ [1,3]) (hb : b ∈ [0,1])
    (bot : jsnBottom q m k=p^2/2^(k+2)+b) :
    gltReady k p=true ∧ gltTry k p (e%4) b=true := by
  have off := H.offset
  rw [jsnBottom,show m-k=u by omega] at bot
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ew hb
  have pow : 2^t%8=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3≤t))
  let z := (p^2/2^(k+2)+2^t)%120
  have lt : z<120 := Nat.mod_lt _ (by decide)
  have zz : (z+b)%15=(2^t+(q-1)/2^u)%15 := by unfold z;omega
  have bz : (z+b)%8=((q-1)/2^u)%8 := by unfold z;omega
  have y : endiveDiff (z+b) (2^(e%4)+1)=((d-1)/2^u)%15 := by
    rw [←cms_low H rfl]
    unfold endiveDiff
    rw [zz]
  have dig : endiveDigit (((d-1)/2^u)%15)=true := endive_digit H.band.legal _
  have suff := (endive_bottom H.main H.band.legal H.eight (by have := H.large;omega)
    H.room rfl (cms_shift H)).1
  have sz : endiveSuffix (z+b) (((d-1)/2^u)%15)=true := by
    unfold endiveSuffix at suff ⊢
    rwa [bz]
  have line := glt_masks ⟨z,lt⟩ ⟨e%4/2,by omega⟩ ⟨b,by omega⟩
  dsimp only at line
  rw [show 2*(e%4/2)+1=e%4 by omega,y] at line
  simp only [gltReady,gltTry,beq_iff_eq,eq]
  exact line dig sz

#print axioms glt_masks
#print axioms glt_gate

end FiveSeedForest
