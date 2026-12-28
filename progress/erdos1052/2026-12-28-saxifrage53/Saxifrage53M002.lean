import Saxifrage53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02295_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02295 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.1

theorem psf13_t02293 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.2.1

theorem psf13_t02283 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.2.2.1

theorem psf13_t02285 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.2.2.2.1

theorem psf13_t02289 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.2.2.2.2.1

theorem psf13_t02291 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.2.2.2.2.2.1

theorem psf13_t02287 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.2.2.2.2.2.2.1

theorem psf13_t02297 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02295_batch.2.2.2.2.2.2.2

theorem psf13_t02284 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02282 psf13_t02283

theorem psf13_t02286 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02284 psf13_t02285

theorem psf13_t02288 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02286 psf13_t02287

theorem psf13_t02290 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02288 psf13_t02289

theorem psf13_t02292 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02290 psf13_t02291

theorem psf13_t02294 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02293 psf13_t02292

theorem psf13_t02296 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02295 psf13_t02294

theorem psf13_t02298 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02296 psf13_t02297

theorem psf13_t02299 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02298 psf13_t02281

def psf13_k02300 : PnxKey :=
  (4,351158,16,7433914285704645438896957765828077460054779624668790784,7433911840947257800100952882178796868506802765100297961,[351157, 73453, 18313, 14173, 8053, 6793, 5323, 4597, 3001, 1291, 1213, 1153, 73])

theorem psf13_t02300 : pnxDone false psf13_k02300 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02301 : PnxKey :=
  (4,335654,16,899503510251525902814758870916772412303482657273819430912,899503332754618193812215298743634421089323134577136053281,[335653, 73453, 18313, 14173, 9241, 8053, 6793, 5323, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02301 : pnxDone false psf13_k02301 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02302 : PnxKey :=
  (4,561374,16,109821332853903820602767033543423635114475773470249442082816,109821179626313839480891376928427366138450997248826701777853,[561373, 73453, 18313, 14173, 9241, 8053, 6793, 5323, 4597, 3001, 1291, 1213, 1153, 73])

theorem psf13_t02302 : pnxDone false psf13_k02302 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02303 : PnxKey :=
  (5,73454,17,391259760814659132529590961957285566332815341921501184,391258517944592515794786993798884045710884356057910419,[73453, 18313, 14173, 9241, 8053, 6793, 5323, 4597, 3001, 1291, 1213, 1153, 73])

theorem psf13_t02303 : pnxDone false psf13_k02303 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02300 (pnx_cons psf13_t02301 (pnx_cons psf13_t02302 (pnx_nil false))))
    decide +kernel

def psf13_k02304 : PnxKey :=
  (5,142358,17,1465771685757903250246449531597428716884670026910183456768,1465757370988323720092481233242671973139738819991895037579,[142357, 18313, 14173, 9241, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 73])

theorem psf13_t02304 : pnxDone false psf13_k02304 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02305 : PnxKey :=
  (5,73454,17,391259955022162628259387578891077873133729642935484416,391258517944592515794786993798884045710884356057910419,[73453, 18481, 14173, 9157, 8053, 6793, 5323, 4597, 3001, 1291, 1213, 1153, 73])

theorem psf13_t02305 : pnxDone false psf13_k02305 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02306 : PnxKey :=
  (3,561374,16,18503455411516809920418436685926818015872975037898439195227062272,18503441091698739872616945424539941638569193173463064502445118411,[561373, 42193, 22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153])

theorem psf13_t02306 : pnxDone false psf13_k02306 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02307 : PnxKey :=
  (3,237158,16,513918076921422698665493427285126839375775846411674125082820608,513917900165420286601373629928657779906599540243288859207855277,[237157, 46093, 22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1153, 73])

theorem psf13_t02307 : pnxDone false psf13_k02307 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02308 : PnxKey :=
  (3,351158,16,82345582505231860908752091457693392647959050559101744447488,82345441462172774651718255075894532912449854229016000513997,[351157, 46093, 22153, 14173, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1153, 73])

theorem psf13_t02308 : pnxDone false psf13_k02308 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02309 : PnxKey :=
  (3,208658,16,452159306854549712083681782084901900930648287709342082275475456,452158819068790705612584938621736880222262149571526858822357527,[208657, 49057, 22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1213, 1153, 73])

theorem psf13_t02309 : pnxDone false psf13_k02309 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t02295_batch
#print axioms psf13_t02295
#print axioms psf13_t02293
#print axioms psf13_t02283
#print axioms psf13_t02285
#print axioms psf13_t02289
#print axioms psf13_t02291
#print axioms psf13_t02287
#print axioms psf13_t02297
#print axioms psf13_t02284
#print axioms psf13_t02286
#print axioms psf13_t02288
#print axioms psf13_t02290
#print axioms psf13_t02292
#print axioms psf13_t02294
#print axioms psf13_t02296
#print axioms psf13_t02298
#print axioms psf13_t02299
#print axioms psf13_t02300
#print axioms psf13_t02301
#print axioms psf13_t02302
#print axioms psf13_t02303
#print axioms psf13_t02304
#print axioms psf13_t02305
#print axioms psf13_t02306
#print axioms psf13_t02307
#print axioms psf13_t02308
#print axioms psf13_t02309

end FiveSeedForest
