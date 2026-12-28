import Protea53M004

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02976 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02953 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02972 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02963_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02963 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02963_batch.1

theorem psf13_t02958 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02963_batch.2.1

theorem psf13_t02977 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02963_batch.2.2.1

theorem psf13_t02961 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02963_batch.2.2.2.1

theorem psf13_t02965 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02963_batch.2.2.2.2

theorem psf13_t02969_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02969 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02969_batch.1

theorem psf13_t02954 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02969_batch.2.1

theorem psf13_t02967 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02969_batch.2.2.1

theorem psf13_t02974 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02969_batch.2.2.2.1

theorem psf13_t02979 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02969_batch.2.2.2.2.1

theorem psf13_t02981 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02969_batch.2.2.2.2.2.1

theorem psf13_t02983 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02969_batch.2.2.2.2.2.2

theorem psf13_t02948_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02948 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02948_batch.1

theorem psf13_t02971 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02948_batch.2.1

theorem psf13_t02950 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02948_batch.2.2.1

theorem psf13_t02956 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02948_batch.2.2.2

theorem psf13_t02949 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02947 psf13_t02948

theorem psf13_t02951 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02950 psf13_t02949

theorem psf13_t02952 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02951 psf13_t02942

theorem psf13_t02955 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02953 psf13_t02954

theorem psf13_t02957 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02956 psf13_t02955

theorem psf13_t02959 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02958 psf13_t02957

theorem psf13_t02960 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02959 psf13_t02952

theorem psf13_t02962 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02960 psf13_t02961

theorem psf13_t02964 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02962 psf13_t02963

theorem psf13_t02966 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02964 psf13_t02965

theorem psf13_t02968 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02966 psf13_t02967

theorem psf13_t02970 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02969 psf13_t02968

theorem psf13_t02973 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02971 psf13_t02972

theorem psf13_t02975 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02973 psf13_t02974

theorem psf13_t02978 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02976 psf13_t02977

theorem psf13_t02980 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02978 psf13_t02979

theorem psf13_t02982 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02980 psf13_t02981

theorem psf13_t02984 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02982 psf13_t02983

#print axioms psf13_t02976
#print axioms psf13_t02953
#print axioms psf13_t02972
#print axioms psf13_t02963_batch
#print axioms psf13_t02963
#print axioms psf13_t02958
#print axioms psf13_t02977
#print axioms psf13_t02961
#print axioms psf13_t02965
#print axioms psf13_t02969_batch
#print axioms psf13_t02969
#print axioms psf13_t02954
#print axioms psf13_t02967
#print axioms psf13_t02974
#print axioms psf13_t02979
#print axioms psf13_t02981
#print axioms psf13_t02983
#print axioms psf13_t02948_batch
#print axioms psf13_t02948
#print axioms psf13_t02971
#print axioms psf13_t02950
#print axioms psf13_t02956
#print axioms psf13_t02949
#print axioms psf13_t02951
#print axioms psf13_t02952
#print axioms psf13_t02955
#print axioms psf13_t02957
#print axioms psf13_t02959
#print axioms psf13_t02960
#print axioms psf13_t02962
#print axioms psf13_t02964
#print axioms psf13_t02966
#print axioms psf13_t02968
#print axioms psf13_t02970
#print axioms psf13_t02973
#print axioms psf13_t02975
#print axioms psf13_t02978
#print axioms psf13_t02980
#print axioms psf13_t02982
#print axioms psf13_t02984

end FiveSeedForest
