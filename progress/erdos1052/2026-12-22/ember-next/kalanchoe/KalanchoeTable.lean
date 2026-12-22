import JaborosaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- A byte stores 16X+Y with coordinates reduced modulo 15. -/
def kaCode : ℕ → ℕ → ℕ
  | 0, 1 => 5857300918670467255441744513976601010334223248212529545230
  | 0, 3 => 5857910334399194158267001540994393956879396038707492560910
  | 1, 1 => 5753192214303555748100198404350174175812700534674527756574
  | 1, 3 => 5831654788752016447884049949210203172075438371012854763806
  | 2, 1 => 5623439723189603391096084742830116338703891788067821773630
  | 2, 3 => 5701600568889291512688445337056563464925486744936477184830
  | 3, 1 => 5675340243529174918118820157477258405972746875033661613950
  | 3, 3 => 5519639861156441576007098580616728556304482646085667317630
  | _, _ => 0

def kaX (j u n : ℕ) := (kaCode j u / 256^n % 256)/16
def kaY (j u n : ℕ) := kaCode j u / 256^n % 16
def kaQ (j u : ℕ) := (1+2^u*(2^j-1)^2)%15
def kaZ (j u n w : ℕ) := ((kaQ j u*kaX j u n+15-kaY j u n)*2^(4-w))%15
def kaT (a b m : ℕ) := ((1+a*b)*2^(4-m))%15
def kaW (j u n : ℕ) := (j+72-n*u)%4

def KaStep (j u n : ℕ) : Prop :=
  kaX j u n<15 ∧ kaY j u n<15 ∧ kaX j u ((n+1)%24)=kaZ j u n u ∧
    kaY j u ((n+1)%24)=kaX j u n

instance (j u n : ℕ) : Decidable (KaStep j u n) := by unfold KaStep;infer_instance

theorem ka_first : ∀ j<4, ∀ u<4, u%2=1 → kaX j u 0=2^j-1 ∧ kaY j u 0=14 := by
  decide +kernel

theorem ka_step : ∀ j<4, ∀ u<4, u%2=1 → ∀ n<24, KaStep j u n := by
  decide +kernel

#print axioms ka_first
#print axioms ka_step

end FiveSeedForest
