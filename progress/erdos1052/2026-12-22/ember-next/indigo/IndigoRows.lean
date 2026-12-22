import IndigoBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_rows (H : GingerRecord e d j h u g m q k) (res : e%6=1) (five : e%5≠0)
    (large : 8≤a) (cp : 1≤c) (small : c≤15) (form : 2^a+c=e)
    (range : u=a+r) (lo : 3≤r) (hi : r+5≤a) (cap : g+12≤a)
    (cl : c≤2^L) (mid : m+L≤a+20) (et : k+t=2^r) (high : 2^a<q)
    (main : 2^a*t≤q+2^a) (par : c*t%4=2) : IndigoCases c t ((2*(m-a))%8) := by
  have ma : a<m := by
    by_contra! h
    exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0<2) h)) (high.trans H.upper)
  have sc := H.scale
  have c4 : c≤2^4 := by omega
  have eq := indigo_mod H form range hi et
  obtain ⟨a1,a2,a3,a4,a5⟩ := indigo_table
  by_cases h0 : r≤23
  · have size := indigo_size H.upper main (by omega : m≤a+5)
    exact indigo_crt H res five (by omega) cp small form range lo et size ma.le
      (indigo_test H (by decide) (by decide) (by omega) (by omega)
        (hyssop_size H.upper high main c4 (by omega) par (by decide)) par eq a1)
  by_cases h1 : r≤25
  · have size := indigo_size H.upper main (by omega : m≤a+6)
    exact indigo_crt H res five (by omega) cp small form range lo et size ma.le
      (indigo_test H (by decide) (by decide) (by omega) (by omega)
        (hyssop_size H.upper high main c4 (by omega) par (by decide)) par eq a2)
  by_cases h2 : r≤35
  · have size := indigo_size H.upper main (by omega : m≤a+11)
    exact indigo_crt H res five (by omega) cp small form range lo et size ma.le
      (indigo_test H (by decide) (by decide) (by omega) (by omega)
        (hyssop_size H.upper high main c4 (by omega) par (by decide)) par eq a3)
  by_cases h3 : r≤36
  · have size := indigo_size H.upper main (by omega : m≤a+12)
    exact indigo_crt H res five (by omega) cp small form range lo et size ma.le
      (indigo_test H (by decide) (by decide) (by omega) (by omega)
        (hyssop_size H.upper high main c4 (by omega) par (by decide)) par eq a4)
  have size := indigo_size H.upper main (by omega : m≤a+20)
  exact indigo_crt H res five (by omega) cp small form range lo et size ma.le
    (indigo_test H (by decide) (by decide) (by omega) (by omega)
      (hyssop_size H.upper high main cl mid par (by decide)) par eq a5)

#print axioms indigo_rows

end FiveSeedForest
