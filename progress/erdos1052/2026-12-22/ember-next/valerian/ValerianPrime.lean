import ValerianRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

open FiveNoFive FiveSuccessorCatalog

theorem valerian_fail (bad : PoppyBad e d) (ep : e.Prime)
    (cp : 1≤c) (cm : c≤B) (amp : 1≤A) (am : A≤B) (form : e+c=A*2^a)
    (uniform : ∀ A c k r : ℕ, A≤B → c≤B → k≤2^(b+1) → r≤B+b → ValerianLimit A c k r K)
    (large : 8*(B*2^(b+1)+3)+B+b+6*K+4≤a) :
    2*bayWidth d+Nat.log 2 e+b≤e := by
  by_contra! fail
  obtain ⟨low,lo,hi⟩ := valerian_log (by omega) cp cm amp am form
  have wide : e≤3*bayWidth d := by
    have := (quill_facts bad).2.2.2.1
    unfold elmDistance at this
    omega
  have high : a≤e := by have := Nat.lt_two_pow_self (n:=a-1);omega
  have short : e-2*bayWidth d≤Nat.log 2 e+b := by omega
  have record : ∃ m q k, GingerRecord e d (bayWidth d) (bayHeight d) (e-2*bayWidth d)
      (e+4-4*bayHeight d) m q k := by
    obtain ⟨n,S,D,free,rfl,no⟩ := bad
    exact ginger_data D free ep no
  have res : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  obtain ⟨m,q,k,H⟩ := record
  obtain ⟨kb,r,w,range,rm,split,wk,wa⟩ :=
    valerian_params (K:=K) H res ep.pos short lo hi (by omega)
  have shape := valerian_shape H.witness.eq form range split
  have quad := valerian_quad H.witness.lower range split
  have limit := uniform A c k r am cm kb rm e d q w bad (hyssop_even H)
    (by have := Nat.mul_le_mul cm kb;omega) shape quad
  have := valerian_large (K:=K) (by omega) (by omega) low wide wa
  omega

#print axioms valerian_fail

end FiveSeedForest
