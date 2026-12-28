import Quince53M002

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03956 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03976_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03976 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03976_batch.1

theorem psf13_t03971 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03976_batch.2.1

theorem psf13_t04003 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03976_batch.2.2.1

theorem psf13_t03969 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03976_batch.2.2.2

theorem psf13_t03973_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03973 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03973_batch.1

theorem psf13_t03957 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03973_batch.2.1

theorem psf13_t03948 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03973_batch.2.2

theorem psf13_t03945_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03945 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.1

theorem psf13_t03952 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.2.1

theorem psf13_t03954 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.2.2.1

theorem psf13_t03981 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.2.2.2.1

theorem psf13_t03999 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.2.2.2.2.1

theorem psf13_t03988 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.2.2.2.2.2.1

theorem psf13_t03990 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.2.2.2.2.2.2.1

theorem psf13_t04001 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03945_batch.2.2.2.2.2.2.2

theorem psf13_t03943_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03943 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03943_batch.1

theorem psf13_t03965 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03943_batch.2.1

theorem psf13_t03995 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03943_batch.2.2

theorem psf13_t03950_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03950 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.1

theorem psf13_t03975 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.1

theorem psf13_t03985 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.1

theorem psf13_t03992 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.1

theorem psf13_t03997 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.2.1

theorem psf13_t03983 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.2.2.1

theorem psf13_t03979 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.2.2.2.1

theorem psf13_t03959 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.2.2.2.2.1

theorem psf13_t03961 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t03963 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t03967 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03950_batch.2.2.2.2.2.2.2.2.2.2

theorem psf13_t03944 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03943 psf13_t03942

theorem psf13_t03946 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03944 psf13_t03945

theorem psf13_t03947 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03946 psf13_t03921

theorem psf13_t03949 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03948 psf13_t03947

theorem psf13_t03951 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03950 psf13_t03949

theorem psf13_t03953 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03952 psf13_t03951

theorem psf13_t03955 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03953 psf13_t03954

theorem psf13_t03958 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03956 psf13_t03957

theorem psf13_t03960 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03958 psf13_t03959

theorem psf13_t03962 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03960 psf13_t03961

theorem psf13_t03964 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03962 psf13_t03963

theorem psf13_t03966 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03965 psf13_t03964

theorem psf13_t03968 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03966 psf13_t03967

theorem psf13_t03970 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03968 psf13_t03969

theorem psf13_t03972 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03971 psf13_t03970

theorem psf13_t03974 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03972 psf13_t03973

theorem psf13_t03977 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03975 psf13_t03976

theorem psf13_t03978 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03977 psf13_t03974

theorem psf13_t03980 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03979 psf13_t03978

theorem psf13_t03982 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03981 psf13_t03980

theorem psf13_t03984 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03983 psf13_t03982

theorem psf13_t03986 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03984 psf13_t03985

theorem psf13_t03987 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03986 psf13_t03955

theorem psf13_t03989 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03987 psf13_t03988

theorem psf13_t03991 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03989 psf13_t03990

theorem psf13_t03993 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03992 psf13_t03991

#print axioms psf13_t03956
#print axioms psf13_t03976_batch
#print axioms psf13_t03976
#print axioms psf13_t03971
#print axioms psf13_t04003
#print axioms psf13_t03969
#print axioms psf13_t03973_batch
#print axioms psf13_t03973
#print axioms psf13_t03957
#print axioms psf13_t03948
#print axioms psf13_t03945_batch
#print axioms psf13_t03945
#print axioms psf13_t03952
#print axioms psf13_t03954
#print axioms psf13_t03981
#print axioms psf13_t03999
#print axioms psf13_t03988
#print axioms psf13_t03990
#print axioms psf13_t04001
#print axioms psf13_t03943_batch
#print axioms psf13_t03943
#print axioms psf13_t03965
#print axioms psf13_t03995
#print axioms psf13_t03950_batch
#print axioms psf13_t03950
#print axioms psf13_t03975
#print axioms psf13_t03985
#print axioms psf13_t03992
#print axioms psf13_t03997
#print axioms psf13_t03983
#print axioms psf13_t03979
#print axioms psf13_t03959
#print axioms psf13_t03961
#print axioms psf13_t03963
#print axioms psf13_t03967
#print axioms psf13_t03944
#print axioms psf13_t03946
#print axioms psf13_t03947
#print axioms psf13_t03949
#print axioms psf13_t03951
#print axioms psf13_t03953
#print axioms psf13_t03955
#print axioms psf13_t03958
#print axioms psf13_t03960
#print axioms psf13_t03962
#print axioms psf13_t03964
#print axioms psf13_t03966
#print axioms psf13_t03968
#print axioms psf13_t03970
#print axioms psf13_t03972
#print axioms psf13_t03974
#print axioms psf13_t03977
#print axioms psf13_t03978
#print axioms psf13_t03980
#print axioms psf13_t03982
#print axioms psf13_t03984
#print axioms psf13_t03986
#print axioms psf13_t03987
#print axioms psf13_t03989
#print axioms psf13_t03991
#print axioms psf13_t03993

end FiveSeedForest
