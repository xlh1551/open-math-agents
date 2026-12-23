import KolkwitziaStart

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kol_interval (H : DorRun e d u g m t f x q a) : KolResult (a-1260) := by
  have rm := H.room
  have gr := H.main.grade
  have eqs : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    have sc := H.main.scale
    have lt := H.main.main.lt
    have sp := H.main.main.split
    have ux := H.main.ux
    unfold elmDistance
    omega
  have hl := (waterlily_room H.bad eqs).2.1
  have ap := H.ap
  have lb := Nat.le_of_dvd (by omega : 0<a) (heb_phase H).2.1
  have prior : 2^60∣kolLow d u a t q m 0 := by
    have sm := H.small
    rw [(kol_origin H).1,steBase]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 60≤a+2-t)) _
  obtain ⟨r,rp,rd,deep,lo,stop⟩ := kol_run (kol_words H) (dvd_zero _) (by omega) prior
    (kol_first H (by omega))
  obtain ⟨lim,zeros,inv⟩ := kol_prepare H rp (by omega) lo
  exact kol_descend (kol_words H) (by omega) (by omega) rp rd (dvd_zero _)
    (by omega) zeros inv lo stop

theorem kol_missing {N : ℕ} (res : KolResult N) :
    ∃ r : ℕ, 0<r ∧ 2528760948139150268710991174144187693300∣r ∧
      65000000000*r≤N ∧ (∀ p : ℕ, jncPrimitive p → p≤60000000000*r+2 → p-1∣r) ∧
      ∀ p : ℕ, r+1<p → p≤60000000000*r+2 → ¬jncPrimitive p := by
  obtain ⟨r,rp,dv,lim,every⟩ := res
  refine ⟨r,rp,dv,lim,every,?_⟩
  intro p lo hi test
  have le := Nat.le_of_dvd rp (every p test hi)
  omega

open FiveNoFive FiveSuccessorCatalog

theorem kol_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d)
    (gap : 2*padicValNat 2 n<4*bayHeight d+2*bayWidth d+24) :
    ∃ r : ℕ, 0<r ∧ 2528760948139150268710991174144187693300∣r ∧
      130000000000*r+2534≤Nat.log 2 (padicValNat 2 n) ∧
      (∀ p : ℕ, jncPrimitive p → p≤60000000000*r+2 → p-1∣r) ∧
      ∀ p : ℕ, r+1<p → p≤60000000000*r+2 → ¬jncPrimitive p := by
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  obtain ⟨a,run⟩ := heb_from fail H (by omega)
  obtain ⟨r,rp,div,lim,all,avoid⟩ := kol_missing (kol_interval run)
  have low := run.floor
  have rm := run.room
  have sz := run.size
  have ap := run.ap
  have bound := (dor_scale run.bad run.main (by omega) (by omega) run.before).2
  exact ⟨r,rp,div,by omega,all,avoid⟩

#print axioms kol_interval
#print axioms kol_missing
#print axioms kol_width

end FiveSeedForest
