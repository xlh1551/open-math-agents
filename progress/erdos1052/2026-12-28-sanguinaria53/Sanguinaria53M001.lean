import Salvia53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00977 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00978_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00978 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00978_batch.1

theorem psf13_t01286 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00978_batch.2.1

theorem psf13_t00982 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00978_batch.2.2.1

theorem psf13_t01284 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00978_batch.2.2.2.1

theorem psf13_t00980 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00978_batch.2.2.2.2

theorem psf13_t01289 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t01288_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t01288 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01288_batch.1

theorem psf13_t00984 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t01288_batch.2

theorem psf13_t00979 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00977 psf13_t00978

theorem psf13_t00981 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00979 psf13_t00980

theorem psf13_t00983 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00981 psf13_t00982

theorem psf13_t00985 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00983 psf13_t00984

theorem psf13_t01290 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t01288 psf13_t01289

def psf13_k01291 : PnxKey :=
  (4,561374,16,32047633665555986510733687463039420880147708527297691648,32047629515279805157373007401163138653227891346197935229,[561373, 46093, 12553, 9241, 9157, 8053, 4663, 4597, 3001, 1933, 1291, 1153, 373])

theorem psf13_t01291 : pnxDone false psf13_k01291 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01292 : PnxKey :=
  (4,666434,16,32996785495014041591036276993359172135031046915751936,32996771955651183312660718661484668227537650831891763,[666433, 46093, 12553, 9241, 9157, 8053, 4663, 4597, 3001, 1933, 1291, 373])

theorem psf13_t01292 : pnxDone false psf13_k01292 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01293 : PnxKey :=
  (4,867578,16,49528192258377346450618038929769247272198535592177303552,49528154705432426152303738710888487009534013898669536263,[867577, 46093, 12553, 9241, 9157, 8053, 4663, 4597, 3001, 1933, 1291, 1153, 373])

theorem psf13_t01293 : pnxDone false psf13_k01293 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k01294 : PnxKey :=
  (5,57038,17,171378738817927767109226119467736135485448491246813184,171377697942672754852262071663974003493197279926192167,[57037, 12553, 9241, 9157, 8053, 4663, 4597, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t01294 : pnxDone false psf13_k01294 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t00977
#print axioms psf13_t00978_batch
#print axioms psf13_t00978
#print axioms psf13_t01286
#print axioms psf13_t00982
#print axioms psf13_t01284
#print axioms psf13_t00980
#print axioms psf13_t01289
#print axioms psf13_t01288_batch
#print axioms psf13_t01288
#print axioms psf13_t00984
#print axioms psf13_t00979
#print axioms psf13_t00981
#print axioms psf13_t00983
#print axioms psf13_t00985
#print axioms psf13_t01290
#print axioms psf13_t01291
#print axioms psf13_t01292
#print axioms psf13_t01293
#print axioms psf13_t01294

end FiveSeedForest
