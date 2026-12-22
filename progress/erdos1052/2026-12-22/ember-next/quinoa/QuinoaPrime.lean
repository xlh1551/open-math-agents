import QuinoaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem quinoa_path (bad : PoppyBad e d) : QuillPath d := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  have no : ¬4*bayHeight d+Nat.log 2 E≤E+15 := Nat.not_le_of_gt fail
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨large,width,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,prime,_,cost,_⟩ := camellia_decode D free
  have dvd : F.value∣2^E+1 := by rw [val];exact free.2.1
  rw [cost] at fail
  have single := nerine_single F mm least odd dvd (by omega) (by omega)
  have edt := quill_path F prime mm single (nettle_value_large F mm least) odd dvd
  rwa [val] at edt

theorem quinoa_prime (bad : PoppyBad e d) (ep : e.Prime)
    (pos : 1≤w) (wv : w≤(e-2*bayWidth d+3)/2) (low : e%2^w≤2^L) :
    let m := e-2*bayWidth d-Nat.log 2 e+L+1
    33^m*w≤33^m*m+2^23*40^m := by
  have path := quinoa_path bad
  have dp := (quill_facts bad).1.pos
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,q,k,H⟩ := ginger_data D free ep fail
  obtain ⟨Q,gt,cap,hit⟩ := quinoa_size H ep D.residue pos wv low
  exact quinoa_bound path (wattle_ivy H.witness.path) (jade_small_mod H.witness.dv dp).2.2
    gt cap hit

#print axioms quinoa_path
#print axioms quinoa_prime

end FiveSeedForest
