import ZygadenusTest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zyg_forty_check (vm : V%8=0) (fm : F%8=0)
    (ratio : 2^u*r≤4096*120^2*p) (room : 1+2^u+V+F≤Q+p*120) :
    ZygCheck 15 p r u 1 V F Q := by
  have beta (A B : ℕ) (ha : A%8=0) (hb : B%8=0) : zygBeta 15 p A B=120 := by
    have a8 : (A+8)%8=0 := by omega
    have prod : (15*p*(A+8))%8=0 := by
      simp only [Nat.mul_mod (15*p) (A+8) 8,a8,mul_zero,Nat.zero_mod]
    unfold zygBeta
    rw [hb,Nat.sub_zero,Nat.add_mod (15*p*(A+8)) 7 8,prod]
  intro z hz A B
  have am : A%8=0 := by unfold A; split <;> omega
  have bm : B%8=0 := by unfold B; split <;> omega
  simp only [one_pow,mul_one,one_mul,beta A B am bm,beta B A bm am]
  refine ⟨ratio,?_⟩
  unfold B
  split <;> omega

theorem zyg_forty (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (shift : r=41*(p-1)+37) (width : u≤20) :
    (2*bayWidth d≤e → ZygCheck 15 p r u 1 (2^37) (2^(37/2+(u+3)/2)) (2^42)) ∧
    (e<2*bayWidth d → ZygCheck 15 p r u 1 (2^(37+u)) (2^(37/2+(u+3)/2)) (2^36*2^u)) := by
  have pos := pp.pos
  have slope : r≤41*p := by omega
  have ratio : 2^u*r≤4096*120^2*p :=
    ybl_ratio (b:=1) (m:=41) (z:=120) width (by decide)
      (by simpa only [one_mul] using slope) le_rfl (by decide)
  have mod8 (k : ℕ) (hk : 3≤k) : 2^k%8=0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hk)
  have fm := mod8 (37/2+(u+3)/2) (by omega)
  constructor
  · intro lower
    have ou : u%2=1 := by
      obtain ⟨n,S,D,free,rfl,fail⟩ := bad
      have res := D.residue
      unfold elmDistance at dist
      omega
    have cross := vls_cross (t:=37) ou (by decide)
    have up : 2^u≤2^20 := Nat.pow_le_pow_right (by decide) width
    exact zyg_forty_check (mod8 37 (by decide)) fm ratio (by omega)
  intro upper
  have large : u+88≤Nat.log 2 e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    have gap := hls_distance D free fail upper
    unfold elmDistance at dist
    omega
  have lim := uro_shift_small (b:=5) pp fac shift (by decide) (by decide) (by decide)
  have floor : 2^(u+31)≤p :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show u+31≤Nat.log 2 p by omega)).trans
      (Nat.pow_log_le_self 2 pp.ne_zero)
  have fbound : 2^(37/2+(u+3)/2)≤2^20*2^u := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have scale : (2+2^37+2^20)*2^u≤p*120 := calc
    _ ≤ (120*2^31)*2^u := Nat.mul_le_mul_right _ (by decide)
    _ = 120*2^(u+31) := by rw [mul_assoc,←pow_add,add_comm 31 u]
    _ ≤ p*120 := by rw [mul_comm p 120]; exact Nat.mul_le_mul_left _ floor
  apply zyg_forty_check (mod8 (37+u) (by omega)) fm ratio
  rw [pow_add 2 37 u]
  rw [add_mul,add_mul] at scale
  have upos : 0<2^u := by positivity
  omega

#print axioms zyg_forty_check
#print axioms zyg_forty

end FiveSeedForest
