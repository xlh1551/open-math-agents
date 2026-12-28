import Protea53M002

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02877 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02890 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02896_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02896 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.1

theorem psf13_t02907 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.1

theorem psf13_t02879 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.1

theorem psf13_t02894 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.1

theorem psf13_t02881 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.1

theorem psf13_t02885 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.2.1

theorem psf13_t02887 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.2.2.1

theorem psf13_t02892 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.2.2.2.1

theorem psf13_t02899 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02904 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02909 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02911 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02896_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t02902_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02902 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02902_batch.1

theorem psf13_t02913 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02902_batch.2

theorem psf13_t02883 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02897 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02901 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02878 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02876 psf13_t02877

theorem psf13_t02880 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02879 psf13_t02878

theorem psf13_t02882 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02880 psf13_t02881

theorem psf13_t02884 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02882 psf13_t02883

theorem psf13_t02886 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02884 psf13_t02885

theorem psf13_t02888 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02886 psf13_t02887

theorem psf13_t02889 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02888 psf13_t02875

theorem psf13_t02891 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02890 psf13_t02889

theorem psf13_t02893 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02891 psf13_t02892

theorem psf13_t02895 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02894 psf13_t02893

theorem psf13_t02898 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02896 psf13_t02897

theorem psf13_t02900 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02898 psf13_t02899

theorem psf13_t02903 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02901 psf13_t02902

theorem psf13_t02905 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02903 psf13_t02904

theorem psf13_t02906 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02905 psf13_t02900

theorem psf13_t02908 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02906 psf13_t02907

theorem psf13_t02910 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02908 psf13_t02909

theorem psf13_t02912 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02910 psf13_t02911

theorem psf13_t02914 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02912 psf13_t02913

#print axioms psf13_t02877
#print axioms psf13_t02890
#print axioms psf13_t02896_batch
#print axioms psf13_t02896
#print axioms psf13_t02907
#print axioms psf13_t02879
#print axioms psf13_t02894
#print axioms psf13_t02881
#print axioms psf13_t02885
#print axioms psf13_t02887
#print axioms psf13_t02892
#print axioms psf13_t02899
#print axioms psf13_t02904
#print axioms psf13_t02909
#print axioms psf13_t02911
#print axioms psf13_t02902_batch
#print axioms psf13_t02902
#print axioms psf13_t02913
#print axioms psf13_t02883
#print axioms psf13_t02897
#print axioms psf13_t02901
#print axioms psf13_t02878
#print axioms psf13_t02880
#print axioms psf13_t02882
#print axioms psf13_t02884
#print axioms psf13_t02886
#print axioms psf13_t02888
#print axioms psf13_t02889
#print axioms psf13_t02891
#print axioms psf13_t02893
#print axioms psf13_t02895
#print axioms psf13_t02898
#print axioms psf13_t02900
#print axioms psf13_t02903
#print axioms psf13_t02905
#print axioms psf13_t02906
#print axioms psf13_t02908
#print axioms psf13_t02910
#print axioms psf13_t02912
#print axioms psf13_t02914

end FiveSeedForest
