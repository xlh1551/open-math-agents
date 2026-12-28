import Rosemary53M002

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00943 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00938 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00959_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00959 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00959_batch.1

theorem psf13_t00951 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00959_batch.2.1

theorem psf13_t00963 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00959_batch.2.2.1

theorem psf13_t00947 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00959_batch.2.2.2.1

theorem psf13_t00949 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00959_batch.2.2.2.2

theorem psf13_t00967_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00967 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00967_batch.1

theorem psf13_t00942 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00967_batch.2.1

theorem psf13_t00953 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00967_batch.2.2.1

theorem psf13_t00955 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00967_batch.2.2.2.1

theorem psf13_t00957 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00967_batch.2.2.2.2.1

theorem psf13_t00961 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00967_batch.2.2.2.2.2.1

theorem psf13_t00975 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00967_batch.2.2.2.2.2.2

theorem psf13_t02566_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02566 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02566_batch.1

theorem psf13_t00945 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02566_batch.2.1

theorem psf13_t00940 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02566_batch.2.2

theorem psf13_t00965_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00965 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00965_batch.1

theorem psf13_t00972 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00965_batch.2

theorem psf13_t00970 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00939 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00938 psf13_t00937

theorem psf13_t00941 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00939 psf13_t00940

theorem psf13_t00944 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00942 psf13_t00943

theorem psf13_t00946 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00945 psf13_t00944

theorem psf13_t00948 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00946 psf13_t00947

theorem psf13_t00950 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00948 psf13_t00949

theorem psf13_t00952 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00950 psf13_t00951

theorem psf13_t00954 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00952 psf13_t00953

theorem psf13_t00956 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00954 psf13_t00955

theorem psf13_t00958 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00956 psf13_t00957

theorem psf13_t00960 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00959 psf13_t00958

theorem psf13_t00962 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00960 psf13_t00961

theorem psf13_t00964 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00962 psf13_t00963

theorem psf13_t00966 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00965 psf13_t00964

theorem psf13_t00968 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00966 psf13_t00967

theorem psf13_t00969 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00968 psf13_t00941

theorem psf13_t00971 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00970 psf13_t00969

theorem psf13_t00973 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00972 psf13_t00971

#print axioms psf13_t00943
#print axioms psf13_t00938
#print axioms psf13_t00959_batch
#print axioms psf13_t00959
#print axioms psf13_t00951
#print axioms psf13_t00963
#print axioms psf13_t00947
#print axioms psf13_t00949
#print axioms psf13_t00967_batch
#print axioms psf13_t00967
#print axioms psf13_t00942
#print axioms psf13_t00953
#print axioms psf13_t00955
#print axioms psf13_t00957
#print axioms psf13_t00961
#print axioms psf13_t00975
#print axioms psf13_t02566_batch
#print axioms psf13_t02566
#print axioms psf13_t00945
#print axioms psf13_t00940
#print axioms psf13_t00965_batch
#print axioms psf13_t00965
#print axioms psf13_t00972
#print axioms psf13_t00970
#print axioms psf13_t00939
#print axioms psf13_t00941
#print axioms psf13_t00944
#print axioms psf13_t00946
#print axioms psf13_t00948
#print axioms psf13_t00950
#print axioms psf13_t00952
#print axioms psf13_t00954
#print axioms psf13_t00956
#print axioms psf13_t00958
#print axioms psf13_t00960
#print axioms psf13_t00962
#print axioms psf13_t00964
#print axioms psf13_t00966
#print axioms psf13_t00968
#print axioms psf13_t00969
#print axioms psf13_t00971
#print axioms psf13_t00973

end FiveSeedForest
