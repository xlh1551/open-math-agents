import EndiveLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def EndiveCases (w t n : ℕ) : Prop :=
    (w=3 ∧ ((t=3 ∧ (n=64 ∨ n=71)) ∨ (t=7 ∧ n=64))) ∨
    (w=1 ∧ ((t=8 ∧ n=64) ∨ (t=9 ∧ (n=64 ∨ n=241 ∨ n=248))))

theorem endive_reduce (odd : w=1 ∨ w=3) (keep : endiveKeep w t n=true)
    (a : n/2^(9-t)=8 → endiveY w t n 0≠3)
    (b : n/2^(9-t)=113 → endiveY w t n 0≠0)
    (c : n/2^(9-t)=120 → endiveY w t n 0≠7)
    (d : n/2^(9-t)=248 → endiveY w t n 0≠1) :
    EndiveCases w t n := by
  simp only [endiveKeep,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at keep
  have six : ¬(w=3 ∧ t=6 ∧ (n=70 ∨ n=71)) := by
    rintro ⟨rfl,rfl,rfl|rfl⟩ <;> exact a rfl rfl
  have eight : ¬(w=3 ∧ t=8 ∧ (n=226 ∨ n=241)) := by
    rintro ⟨rfl,rfl,rfl|rfl⟩
    · exact b rfl rfl
    exact c rfl rfl
  have nine : ¬(w=3 ∧ t=9 ∧ n=248) := by
    rintro ⟨rfl,rfl,rfl⟩
    exact d rfl rfl
  clear a b c d
  simp only [or_assoc] at keep
  rcases keep with ⟨z,ha|hb|hc⟩|⟨z,ha|hb⟩|⟨z,ha|hb⟩
  · exact Or.inl ⟨z,Or.inl ha⟩
  · exact (six ⟨z,hb⟩).elim
  · exact Or.inl ⟨z,Or.inr hc⟩
  · exact Or.inr ⟨ha.1,Or.inl ⟨z,ha.2⟩⟩
  · exact (eight ⟨hb.1,z,hb.2⟩).elim
  · exact Or.inr ⟨ha.1,Or.inr ⟨z,ha.2.imp_right Or.inl⟩⟩
  · rcases odd with hw|hw
    · exact Or.inr ⟨hw,Or.inr ⟨z,Or.inr (Or.inr hb)⟩⟩
    exact (nine ⟨hw,z,hb⟩).elim

theorem endive_cases (H : NettleUpper e d f x j h q)
    (band : LantanaBand d j (j-h) (2^j-d) k q) (eight : d%8=1)
    (large : 15≤e) (room : 15≤x+1) (wide : 8≤j-h)
    (oh : h%2=1) (oe : e%2=1) (ux : u=j-x)
    (scale : 2*m=u+(e+4-4*h)) (ht : 4*h≤e+1) (off : m+1=u+t)
    (deep : 8≤m) (kk : k+2=m) (size : t≤9) :
    EndiveCases (e%4) t ((q-1)/2^(m-8)) := by
  have sp := H.split
  have lt := H.lt
  obtain ⟨low,high,hi⟩ := endive_high band (by omega : j=j-h+h) oh wide rfl
  obtain ⟨left,right⟩ := endive_band band wide deep kk rfl rfl
  have xm : (x+1)%4=t%4 := by omega
  obtain ⟨lo,a,b,c,r⟩ := endive_low H band.legal eight large room ux rfl xm size off deep rfl
  have odd : e%4=1 ∨ e%4=3 := by omega
  exact endive_reduce odd (endive_table hi lo low high left right size odd) a b c r

#print axioms endive_reduce
#print axioms endive_cases

end FiveSeedForest
