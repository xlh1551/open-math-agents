import EndiveCases

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

structure EndiveRecord (e d j h u g m t f x q : ℕ) : Prop where
  main : NettleUpper e d f x j h q
  ux : u=j-x
  grade : g+4*h=e+4
  scale : 2*m=u+g
  offset : m+1=u+t
  large : 65536≤e
  room : 15≤x+1
  deep : 8≤m
  gap : 27≤g
  odd : h%2=1
  ou : u%2=1
  eight : d%8=1
  band : LantanaBand d j (j-h) (2^j-d) (m-2) q
  cases : t≤9 → EndiveCases (e%4) t ((q-1)/2^(m-8))

theorem endive_record (H : KalmiaSide e d j h u q C) (legal : Ivy (d-1))
    (eight : d%8=1) (near : (2^j-d)*2^h≤2*2^j) (dist : u=elmDistance e (2*j))
    (large : 65536≤e) (side : e<2*j) (oh : h%2=1) (oe : e%2=1)
    (grade : g+4*h=e+4) (ht : 4*h≤e+1) (gap : 27≤g)
    (cap : g≤Nat.log 2 e-12) (up : u≤g+2) (scale : 2*m=u+g) :
    ∃ t f x, EndiveRecord e d j h u g m t f x q := by
  have grow := (nerine_growth (by omega : 361≤e)).2
  unfold elmDistance at dist
  have sc : 2*(m-2)+4*h=e+u := by omega
  have lim := nerine_limit H sc (show m-2≤Nat.log 2 e+4 by omega)
  have band := (lantana_frame (r:=7) (s:=Nat.log 2 e+11) H sc legal eight near
    (by omega) (by omega) (by omega) lim le_rfl).1
  rcases H with ⟨_,L⟩|⟨_,f,x,ux,U⟩
  · have := L.split
    omega
  have sp := U.split
  let t := m+1-u
  have off : m+1=u+t := by unfold t;omega
  refine ⟨t,f,x,U,ux,grade,scale,off,large,by omega,by omega,gap,oh,by omega,
    eight,band,?_⟩
  exact endive_cases U band eight (by omega) (by omega) (by omega) oh oe ux
    (by omega) ht off (by omega) (by omega)

theorem endive_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    ∃ m t f x q, EndiveRecord e d j h u g m t f x q := by
  intro e j h u g
  have oe : e%6=1 := D.residue
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  have ht := fern_candidate D free
  obtain ⟨large,_,_,_,_,cap,_,up,_⟩ :=
    (gardenia_data D free).resolve_left (Nat.not_le.mpr bad)
  have gap := (dill_gap D free bad).resolve_right (by omega)
  obtain ⟨q,C,m,H,eight,ivy,_,scale,_⟩ := dill_data D free bad
  obtain ⟨t,f,x,result⟩ := endive_record H ivy eight (lantana_near D free bad) rfl
    large upper oh (by omega) (by omega : g+4*h=e+4) ht gap cap (up upper) scale
  exact ⟨m,t,f,x,q,result⟩

#print axioms endive_record
#print axioms endive_data

end FiveSeedForest
