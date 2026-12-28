import Penstemon53H

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf08_t00130 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by
    apply pwl_block (pnx_nil true)
    decide +kernel

theorem psf08_t00164_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00164 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00164_batch.1

theorem psf08_t00141 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00164_batch.2.1

theorem psf08_t00168 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00164_batch.2.2.1

theorem psf08_t00170 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00164_batch.2.2.2.1

theorem psf08_t00172 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00164_batch.2.2.2.2

theorem psf08_t00158_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00158 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.1

theorem psf08_t00166 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.1

theorem psf08_t00154 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.1

theorem psf08_t00192 : pnxPiece true (ppvVector true) (ppvMasks true) [true] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.2.1

theorem psf08_t00174 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.2.2.1

theorem psf08_t00176 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.2.2.2.1

theorem psf08_t00178 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.2.2.2.2.1

theorem psf08_t00180 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.2.2.2.2.2.1

theorem psf08_t00184 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.2.2.2.2.2.2.1

theorem psf08_t00186 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00158_batch.2.2.2.2.2.2.2.2.2

theorem psf08_t00131_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [false,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  by decide +kernel

theorem psf08_t00131 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.1

theorem psf08_t00162 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.1

theorem psf08_t00133 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.1

theorem psf08_t00190 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.1

theorem psf08_t00135 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.1

theorem psf08_t00137 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.2.1

theorem psf08_t00139 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.2.2.1

theorem psf08_t00145 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.2.2.2.1

theorem psf08_t00147 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.2.2.2.2.1

theorem psf08_t00150 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.2.2.2.2.2.1

theorem psf08_t00152 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf08_t00156 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00131_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf08_t00160_batch : pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,true,false,true,false] = true ∧
    pwlBlock (ppvVector true) (ppvMasks true) [] [true,true,false] = true :=
  by decide +kernel

theorem psf08_t00160 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00160_batch.1

theorem psf08_t00182 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,false,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00160_batch.2.1

theorem psf08_t00188 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false] = true :=
  pwl_block (pnx_nil true) psf08_t00160_batch.2.2

theorem psf08_t00132 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00130 psf08_t00131

theorem psf08_t00134 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00132 psf08_t00133

theorem psf08_t00136 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00134 psf08_t00135

theorem psf08_t00138 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00136 psf08_t00137

theorem psf08_t00140 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00138 psf08_t00139

theorem psf08_t00142 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00141 psf08_t00140

theorem psf08_t00143 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00142 psf08_t00129

theorem psf08_t00144 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00143 psf08_t00029

theorem psf08_t00146 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00144 psf08_t00145

theorem psf08_t00148 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00146 psf08_t00147

theorem psf08_t00149 : pnxPiece true (ppvVector true) (ppvMasks true) [false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00148 psf08_t00008

theorem psf08_t00151 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00149 psf08_t00150

theorem psf08_t00153 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00151 psf08_t00152

theorem psf08_t00155 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00154 psf08_t00153

theorem psf08_t00157 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00155 psf08_t00156

theorem psf08_t00159 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00158 psf08_t00157

theorem psf08_t00161 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00159 psf08_t00160

theorem psf08_t00163 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00162 psf08_t00161

theorem psf08_t00165 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00164 psf08_t00163

theorem psf08_t00167 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00166 psf08_t00165

theorem psf08_t00169 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00168 psf08_t00167

theorem psf08_t00171 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00170 psf08_t00169

theorem psf08_t00173 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00172 psf08_t00171

theorem psf08_t00175 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00174 psf08_t00173

theorem psf08_t00177 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00176 psf08_t00175

theorem psf08_t00179 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,true,false,true,false] = true :=
  pnx_join psf08_t00178 psf08_t00177

theorem psf08_t00181 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,true,false,true,false] = true :=
  pnx_join psf08_t00180 psf08_t00179

theorem psf08_t00183 : pnxPiece true (ppvVector true) (ppvMasks true) [true,true,false,true,false] = true :=
  pnx_join psf08_t00181 psf08_t00182

theorem psf08_t00185 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false,true,false] = true :=
  pnx_join psf08_t00184 psf08_t00183

theorem psf08_t00187 : pnxPiece true (ppvVector true) (ppvMasks true) [false,true,false] = true :=
  pnx_join psf08_t00186 psf08_t00185

theorem psf08_t00189 : pnxPiece true (ppvVector true) (ppvMasks true) [true,false] = true :=
  pnx_join psf08_t00187 psf08_t00188

theorem psf08_t00191 : pnxPiece true (ppvVector true) (ppvMasks true) [false] = true :=
  pnx_join psf08_t00190 psf08_t00189

theorem psf08_t00193 : pnxPiece true (ppvVector true) (ppvMasks true) [] = true :=
  pnx_join psf08_t00191 psf08_t00192

#print axioms psf08_t00130
#print axioms psf08_t00164_batch
#print axioms psf08_t00164
#print axioms psf08_t00141
#print axioms psf08_t00168
#print axioms psf08_t00170
#print axioms psf08_t00172
#print axioms psf08_t00158_batch
#print axioms psf08_t00158
#print axioms psf08_t00166
#print axioms psf08_t00154
#print axioms psf08_t00192
#print axioms psf08_t00174
#print axioms psf08_t00176
#print axioms psf08_t00178
#print axioms psf08_t00180
#print axioms psf08_t00184
#print axioms psf08_t00186
#print axioms psf08_t00131_batch
#print axioms psf08_t00131
#print axioms psf08_t00162
#print axioms psf08_t00133
#print axioms psf08_t00190
#print axioms psf08_t00135
#print axioms psf08_t00137
#print axioms psf08_t00139
#print axioms psf08_t00145
#print axioms psf08_t00147
#print axioms psf08_t00150
#print axioms psf08_t00152
#print axioms psf08_t00156
#print axioms psf08_t00160_batch
#print axioms psf08_t00160
#print axioms psf08_t00182
#print axioms psf08_t00188
#print axioms psf08_t00132
#print axioms psf08_t00134
#print axioms psf08_t00136
#print axioms psf08_t00138
#print axioms psf08_t00140
#print axioms psf08_t00142
#print axioms psf08_t00143
#print axioms psf08_t00144
#print axioms psf08_t00146
#print axioms psf08_t00148
#print axioms psf08_t00149
#print axioms psf08_t00151
#print axioms psf08_t00153
#print axioms psf08_t00155
#print axioms psf08_t00157
#print axioms psf08_t00159
#print axioms psf08_t00161
#print axioms psf08_t00163
#print axioms psf08_t00165
#print axioms psf08_t00167
#print axioms psf08_t00169
#print axioms psf08_t00171
#print axioms psf08_t00173
#print axioms psf08_t00175
#print axioms psf08_t00177
#print axioms psf08_t00179
#print axioms psf08_t00181
#print axioms psf08_t00183
#print axioms psf08_t00185
#print axioms psf08_t00187
#print axioms psf08_t00189
#print axioms psf08_t00191
#print axioms psf08_t00193

end FiveSeedForest
