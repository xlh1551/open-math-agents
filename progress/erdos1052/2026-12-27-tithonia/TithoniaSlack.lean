import TagetesAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tthGap (m u v : ℕ) := 513-v-(v%2)*u-m
def tthSide (u v : ℕ) := if v%2=0 then 1 else 2^u

theorem tth_slack (ou : u%2=1) (he : h%2=0) (hs : h+1=m+g)
    (alt : C=1 ∨ C=2^u) (sq : T^2=2^h) (ct : C*T^2≤2^512) :
    ∃ v : ℕ, v<513 ∧ tthGap m u v=g ∧ tthSide u v=C ∧ C*T^2=2^(512-v) := by
  rcases alt with rfl|rfl
  · rw [sq,one_mul] at ct
    have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ct
    have par : (512-h)%2=0 := by omega
    refine ⟨512-h,by omega,?_,?_,?_⟩
    · rw [tthGap,par,zero_mul];omega
    · simp [tthSide,par]
    rw [sq,one_mul,show 512-(512-h)=h by omega]
  rw [sq,←pow_add] at ct
  have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ct
  have par : (512-(u+h))%2=1 := by omega
  refine ⟨512-(u+h),by omega,?_,?_,?_⟩
  · rw [tthGap,par,one_mul];omega
  · simp [tthSide,par]
  rw [sq,←pow_add,show 512-(512-(u+h))=u+h by omega]

def tthPlus (l : ℕ) := if l<2^128 then l else 0
def tthMinus (l : ℕ) := l-2^128
def tthLength (v : ℕ) := 2*2^128+2^(140-v)

theorem tth_encode (zero : a=0 ∨ b=0) (ha : a<2^128) (hb : b<2^128+2^(140-v)) :
    ∃ l : ℕ, l<tthLength v ∧ tthPlus l=a ∧ tthMinus l=b := by
  unfold tthLength tthPlus tthMinus
  rcases zero with rfl|rfl
  · exact ⟨2^128+b,by omega,if_neg (by omega),by omega⟩
  exact ⟨a,by omega,if_pos ha,by omega⟩

#print axioms tth_slack
#print axioms tth_encode

end FiveSeedForest
