import Quince53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03915 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03917_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03917 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03917_batch.1

theorem psf13_t03941 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03917_batch.2.1

theorem psf13_t03911 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03917_batch.2.2.1

theorem psf13_t03913 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03917_batch.2.2.2.1

theorem psf13_t03925 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03917_batch.2.2.2.2.1

theorem psf13_t03931 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03917_batch.2.2.2.2.2

theorem psf13_t03923_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03923 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03923_batch.1

theorem psf13_t03933 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03923_batch.2.1

theorem psf13_t03935 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03923_batch.2.2.1

theorem psf13_t03939 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03923_batch.2.2.2

theorem psf13_t03918 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03937_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03937 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03937_batch.1

theorem psf13_t03929 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03937_batch.2

theorem psf13_t03908_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03908 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03908_batch.1

theorem psf13_t03927 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03908_batch.2

theorem psf13_t03922_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03922 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03922_batch.1

theorem psf13_t03920 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03922_batch.2

theorem psf13_t03919 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03917 psf13_t03918

theorem psf13_t03921 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03919 psf13_t03920

theorem psf13_t03924 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03922 psf13_t03923

theorem psf13_t03926 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03924 psf13_t03925

theorem psf13_t03928 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03927 psf13_t03926

theorem psf13_t03930 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03928 psf13_t03929

theorem psf13_t03932 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03930 psf13_t03931

theorem psf13_t03934 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03932 psf13_t03933

theorem psf13_t03936 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03934 psf13_t03935

theorem psf13_t03938 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03937 psf13_t03936

theorem psf13_t03940 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03938 psf13_t03939

theorem psf13_t03942 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03940 psf13_t03941

#print axioms psf13_t03915
#print axioms psf13_t03917_batch
#print axioms psf13_t03917
#print axioms psf13_t03941
#print axioms psf13_t03911
#print axioms psf13_t03913
#print axioms psf13_t03925
#print axioms psf13_t03931
#print axioms psf13_t03923_batch
#print axioms psf13_t03923
#print axioms psf13_t03933
#print axioms psf13_t03935
#print axioms psf13_t03939
#print axioms psf13_t03918
#print axioms psf13_t03937_batch
#print axioms psf13_t03937
#print axioms psf13_t03929
#print axioms psf13_t03908_batch
#print axioms psf13_t03908
#print axioms psf13_t03927
#print axioms psf13_t03922_batch
#print axioms psf13_t03922
#print axioms psf13_t03920
#print axioms psf13_t03919
#print axioms psf13_t03921
#print axioms psf13_t03924
#print axioms psf13_t03926
#print axioms psf13_t03928
#print axioms psf13_t03930
#print axioms psf13_t03932
#print axioms psf13_t03934
#print axioms psf13_t03936
#print axioms psf13_t03938
#print axioms psf13_t03940
#print axioms psf13_t03942

end FiveSeedForest
