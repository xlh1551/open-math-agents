import Rosemary53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00918 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00931_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00931 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.1

theorem psf13_t00915 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.1

theorem psf13_t00922 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.1

theorem psf13_t00936 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.2.1

theorem psf13_t00897 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.2.2.1

theorem psf13_t00899 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.2.2.2.1

theorem psf13_t00908 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.2.2.2.2.1

theorem psf13_t00910 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.2.2.2.2.2.1

theorem psf13_t00913 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t00920 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00931_batch.2.2.2.2.2.2.2.2.2

theorem psf13_t00902_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00902 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00902_batch.1

theorem psf13_t00893 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00902_batch.2.1

theorem psf13_t00934 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00902_batch.2.2.1

theorem psf13_t00895 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00902_batch.2.2.2

theorem psf13_t00891_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00891 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00891_batch.1

theorem psf13_t00906 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00891_batch.2

theorem psf13_t00925_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00925 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00925_batch.1

theorem psf13_t00917 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00925_batch.2

theorem psf13_t00932_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00932 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00932_batch.1

theorem psf13_t00901 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00932_batch.2.1

theorem psf13_t00904 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00932_batch.2.2

theorem psf13_t00928 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00892 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00891 psf13_t00890

theorem psf13_t00894 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00892 psf13_t00893

theorem psf13_t00896 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00894 psf13_t00895

theorem psf13_t00898 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00896 psf13_t00897

theorem psf13_t00900 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00898 psf13_t00899

theorem psf13_t00903 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00901 psf13_t00902

theorem psf13_t00905 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00903 psf13_t00904

theorem psf13_t00907 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00906 psf13_t00905

theorem psf13_t00909 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00907 psf13_t00908

theorem psf13_t00911 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00909 psf13_t00910

theorem psf13_t00912 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00911 psf13_t00900

theorem psf13_t00914 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00912 psf13_t00913

theorem psf13_t00916 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00914 psf13_t00915

theorem psf13_t00919 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00917 psf13_t00918

theorem psf13_t00921 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00919 psf13_t00920

theorem psf13_t00923 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00921 psf13_t00922

theorem psf13_t00924 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00923 psf13_t00916

theorem psf13_t00926 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00924 psf13_t00925

theorem psf13_t00927 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00926 psf13_t00885

theorem psf13_t00929 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00928 psf13_t00927

theorem psf13_t00933 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00931 psf13_t00932

theorem psf13_t00935 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00933 psf13_t00934

theorem psf13_t00937 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00935 psf13_t00936

#print axioms psf13_t00918
#print axioms psf13_t00931_batch
#print axioms psf13_t00931
#print axioms psf13_t00915
#print axioms psf13_t00922
#print axioms psf13_t00936
#print axioms psf13_t00897
#print axioms psf13_t00899
#print axioms psf13_t00908
#print axioms psf13_t00910
#print axioms psf13_t00913
#print axioms psf13_t00920
#print axioms psf13_t00902_batch
#print axioms psf13_t00902
#print axioms psf13_t00893
#print axioms psf13_t00934
#print axioms psf13_t00895
#print axioms psf13_t00891_batch
#print axioms psf13_t00891
#print axioms psf13_t00906
#print axioms psf13_t00925_batch
#print axioms psf13_t00925
#print axioms psf13_t00917
#print axioms psf13_t00932_batch
#print axioms psf13_t00932
#print axioms psf13_t00901
#print axioms psf13_t00904
#print axioms psf13_t00928
#print axioms psf13_t00892
#print axioms psf13_t00894
#print axioms psf13_t00896
#print axioms psf13_t00898
#print axioms psf13_t00900
#print axioms psf13_t00903
#print axioms psf13_t00905
#print axioms psf13_t00907
#print axioms psf13_t00909
#print axioms psf13_t00911
#print axioms psf13_t00912
#print axioms psf13_t00914
#print axioms psf13_t00916
#print axioms psf13_t00919
#print axioms psf13_t00921
#print axioms psf13_t00923
#print axioms psf13_t00924
#print axioms psf13_t00926
#print axioms psf13_t00927
#print axioms psf13_t00929
#print axioms psf13_t00933
#print axioms psf13_t00935
#print axioms psf13_t00937

end FiveSeedForest
