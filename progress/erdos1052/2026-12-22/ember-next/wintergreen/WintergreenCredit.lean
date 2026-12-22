import WintergreenIsolate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def winterCredit (d a f : ℕ) : ℕ := if 2^9 ∣ (d-1)/2^a then f-6 else 0

theorem winter_limit (d a f : ℕ) : winterCredit d a f≤f-6 := by
  unfold winterCredit
  split <;> omega

theorem winter_pair (bad : PoppyBad e d)
    (bit : d-1=P+2^b*(15+16*X)) (low : P<2^a) (gap : a+9≤b) :
    winterCredit d a f=f-6 ∧ winterCredit d (b+4) f=0 := by
  have pw : 2^b=2^a*2^(b-a) := by rw [←pow_add,show a+(b-a)=b by omega]
  have div : 2^9 ∣ (d-1)/2^a := by
    rw [bit,pw,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt low,zero_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have cut : (d-1)/2^(b+4)=X := by
    have prev := low.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show a≤b by omega))
    rw [bit,pow_add 2 b 4,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt prev,zero_add]
    norm_num
    omega
  have no : ¬2^9 ∣ X := by
    rintro ⟨Y,rfl⟩
    exact winter_isolate bad (X:=Y) (by rw [bit];ring) low gap
  unfold winterCredit
  rw [if_pos div,cut,if_neg no]
  exact ⟨rfl,rfl⟩

theorem winter_charge (bad : PoppyBad e d) (bit : d-1=P+2^b*(15+16*X))
    (low : P<2^a) (cost : 6≤f) (pos : 1≤t) (span : b≤a+f+2*t) :
    2*(b+4)+winterCredit d (b+4) f≤2*a+4*t+(f+14)+winterCredit d a f := by
  by_cases long : a+9≤b
  · obtain ⟨bef,aft⟩ := winter_pair (f:=f) bad bit low long
    omega
  have := winter_limit d (b+4) f
  omega

#print axioms winter_limit
#print axioms winter_pair
#print axioms winter_charge

end FiveSeedForest
