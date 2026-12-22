import OrchidCongruence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def orchidCodes (n : ℕ) := range 2 ×ˢ (range (n+3) ×ˢ (range n ×ˢ orchidSamples n))

def OrchidFor (p : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : Prop :=
  OrchidCode p c.1 c.2.1 c.2.2.1 c.2.2.2

theorem orchid_frame (H : KalmiaSide e d j h u q C)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1)
    (path : WattlePath d) (oh : h%2=1) (ou : u%2=1)
    (near : (2^j-d)*2^h≤2*2^j)
    (ht : 4*h≤e+1) (gap : e+4-4*h+12≤Nat.log 2 e)
    (width : u≤Nat.log 2 e+3) (distance : u=elmDistance e (2*j))
    (sn : Nat.log 2 e<N) :
    ∃ c∈orchidCodes N, OrchidFor p c := by
  have legal := wattle_ivy path
  have grow := (nerine_growth large).2
  unfold elmDistance at distance
  let k := (e+u)/2-2*h
  have sc : 2*k+4*h=e+u := by unfold k;omega
  have kcap : k+2≤Nat.log 2 e := by omega
  have lim := nerine_limit H sc (show k≤Nat.log 2 e+4 by omega)
  have eight := (jade_small_mod dv (kalmia_limit H).1).2.2
  have band := (lantana_frame (r:=7) (s:=Nat.log 2 e+11) H sc legal eight near
    (by omega) (by omega) (by omega) lim le_rfl).1
  obtain ⟨lo,hi⟩ := lantana_bound band
  obtain ⟨oq,ne,md⟩ := orchid_congruence H pp op fac large dv legal oh ou
    (by omega) sc lo hi
  obtain ⟨left,right⟩ := orchid_size fac large width kcap (kalmia_limit H).2.1 hi
  obtain ⟨b,hb,bc⟩ : ∃ b : ℕ, b<2 ∧ (if b=0 then 1 else 2^u)=C := by
    rcases H with ⟨one,_⟩|⟨two,_⟩
    · exact ⟨0,by decide,one.symm⟩
    exact ⟨1,by decide,two.symm⟩
  have ma : k+2≤j-h := by omega
  obtain ⟨z,hz,word⟩ := orchid_word band path ma (show k+2≤N by omega)
  obtain ⟨l,r⟩ := orchid_scale band ma
  refine ⟨(b,u,k,z),?_,?_⟩
  · simp only [orchidCodes,mem_product,mem_range]
    exact ⟨hb,by omega,by omega,hz⟩
  dsimp only [OrchidFor,OrchidCode]
  rw [bc]
  exact ⟨_,q,word,l,r,oq,ne,left,right,md⟩

#print axioms orchid_frame

end FiveSeedForest
