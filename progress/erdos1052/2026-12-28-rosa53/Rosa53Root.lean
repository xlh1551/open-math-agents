import Rosa53M009

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03789 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03807 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03809_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03809 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03809_batch.1

theorem psf13_t03792 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03809_batch.2.1

theorem psf13_t03798 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03809_batch.2.2

theorem psf13_t03810_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03810 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.1

theorem psf13_t03802 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.1

theorem psf13_t03800 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.2.1

theorem psf13_t03790 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.2.2.1

theorem psf13_t03796 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.2.2.2.1

theorem psf13_t03794 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.2.2.2.2.1

theorem psf13_t03804 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.2.2.2.2.2.1

theorem psf13_t03813 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.2.2.2.2.2.2.1

theorem psf13_t03815 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03810_batch.2.2.2.2.2.2.2.2

theorem psf13_t03791 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03789 psf13_t03790

theorem psf13_t03793 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03791 psf13_t03792

theorem psf13_t03795 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03793 psf13_t03794

theorem psf13_t03797 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03795 psf13_t03796

theorem psf13_t03799 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03797 psf13_t03798

theorem psf13_t03801 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03800 psf13_t03799

theorem psf13_t03803 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03802 psf13_t03801

theorem psf13_t03805 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03803 psf13_t03804

theorem psf13_t03806 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03805 psf13_t03788

theorem psf13_t03808 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03806 psf13_t03807

theorem psf13_t03811 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03809 psf13_t03810

theorem psf13_t03812 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03811 psf13_t03808

theorem psf13_t03814 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03812 psf13_t03813

theorem psf13_t03816 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03814 psf13_t03815

theorem psf13_t03817 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03816 psf13_t03704

theorem psf13_t03819 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03817 psf13_t03818

theorem psf13_t03821 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03819 psf13_t03820

theorem psf13_t03875 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03874 psf13_t03821

theorem psf13_t03876 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03875 psf13_t03516

theorem psf13_t03877 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03876 psf13_t03475

theorem psf13_t03879 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03878 psf13_t03877

theorem psf13_t03897 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03896 psf13_t03879

theorem psf13_t03907 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03906 psf13_t03897

theorem psf13_t03909 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03907 psf13_t03908

theorem psf13_t03910 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03909 psf13_t03237

theorem psf13_t03912 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03910 psf13_t03911

theorem psf13_t03914 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03912 psf13_t03913

theorem psf13_t03916 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03915 psf13_t03914

theorem psf13_t03994 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03993 psf13_t03916

theorem psf13_t03996 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03995 psf13_t03994

theorem psf13_t03998 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03997 psf13_t03996

theorem psf13_t04000 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03999 psf13_t03998

theorem psf13_t04002 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t04000 psf13_t04001

theorem psf13_t04004 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t04003 psf13_t04002

#print axioms psf13_t03789
#print axioms psf13_t03807
#print axioms psf13_t03809_batch
#print axioms psf13_t03809
#print axioms psf13_t03792
#print axioms psf13_t03798
#print axioms psf13_t03810_batch
#print axioms psf13_t03810
#print axioms psf13_t03802
#print axioms psf13_t03800
#print axioms psf13_t03790
#print axioms psf13_t03796
#print axioms psf13_t03794
#print axioms psf13_t03804
#print axioms psf13_t03813
#print axioms psf13_t03815
#print axioms psf13_t03791
#print axioms psf13_t03793
#print axioms psf13_t03795
#print axioms psf13_t03797
#print axioms psf13_t03799
#print axioms psf13_t03801
#print axioms psf13_t03803
#print axioms psf13_t03805
#print axioms psf13_t03806
#print axioms psf13_t03808
#print axioms psf13_t03811
#print axioms psf13_t03812
#print axioms psf13_t03814
#print axioms psf13_t03816
#print axioms psf13_t03817
#print axioms psf13_t03819
#print axioms psf13_t03821
#print axioms psf13_t03875
#print axioms psf13_t03876
#print axioms psf13_t03877
#print axioms psf13_t03879
#print axioms psf13_t03897
#print axioms psf13_t03907
#print axioms psf13_t03909
#print axioms psf13_t03910
#print axioms psf13_t03912
#print axioms psf13_t03914
#print axioms psf13_t03916
#print axioms psf13_t03994
#print axioms psf13_t03996
#print axioms psf13_t03998
#print axioms psf13_t04000
#print axioms psf13_t04002
#print axioms psf13_t04004

end FiveSeedForest
