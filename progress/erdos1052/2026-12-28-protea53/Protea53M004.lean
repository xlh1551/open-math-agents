import Protea53M003

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02935 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02920_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02920 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.1

theorem psf13_t02933 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.2.1

theorem psf13_t02946 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.2.2.1

theorem psf13_t02918 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.2.2.2.1

theorem psf13_t02926 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.2.2.2.2.1

theorem psf13_t02928 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.2.2.2.2.2.1

theorem psf13_t02931 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.2.2.2.2.2.2.1

theorem psf13_t02937 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02920_batch.2.2.2.2.2.2.2

theorem psf13_t02924_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02924 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02924_batch.1

theorem psf13_t02922 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02924_batch.2

theorem psf13_t02915 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02944_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02944 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02944_batch.1

theorem psf13_t02939 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02944_batch.2

theorem psf13_t02943 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02941 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02916 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02917 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02915 psf13_t02916

theorem psf13_t02919 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02917 psf13_t02918

theorem psf13_t02921 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02920 psf13_t02919

theorem psf13_t02923 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02921 psf13_t02922

theorem psf13_t02925 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02924 psf13_t02923

theorem psf13_t02927 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02925 psf13_t02926

theorem psf13_t02929 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02927 psf13_t02928

theorem psf13_t02930 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02929 psf13_t02914

theorem psf13_t02932 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02930 psf13_t02931

theorem psf13_t02934 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02932 psf13_t02933

theorem psf13_t02936 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02934 psf13_t02935

theorem psf13_t02938 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02936 psf13_t02937

theorem psf13_t02940 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02938 psf13_t02939

theorem psf13_t02942 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02941 psf13_t02940

theorem psf13_t02945 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02943 psf13_t02944

theorem psf13_t02947 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02945 psf13_t02946

#print axioms psf13_t02935
#print axioms psf13_t02920_batch
#print axioms psf13_t02920
#print axioms psf13_t02933
#print axioms psf13_t02946
#print axioms psf13_t02918
#print axioms psf13_t02926
#print axioms psf13_t02928
#print axioms psf13_t02931
#print axioms psf13_t02937
#print axioms psf13_t02924_batch
#print axioms psf13_t02924
#print axioms psf13_t02922
#print axioms psf13_t02915
#print axioms psf13_t02944_batch
#print axioms psf13_t02944
#print axioms psf13_t02939
#print axioms psf13_t02943
#print axioms psf13_t02941
#print axioms psf13_t02916
#print axioms psf13_t02917
#print axioms psf13_t02919
#print axioms psf13_t02921
#print axioms psf13_t02923
#print axioms psf13_t02925
#print axioms psf13_t02927
#print axioms psf13_t02929
#print axioms psf13_t02930
#print axioms psf13_t02932
#print axioms psf13_t02934
#print axioms psf13_t02936
#print axioms psf13_t02938
#print axioms psf13_t02940
#print axioms psf13_t02942
#print axioms psf13_t02945
#print axioms psf13_t02947

end FiveSeedForest
