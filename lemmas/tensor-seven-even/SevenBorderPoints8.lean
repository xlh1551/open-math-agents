import SevenBorderData8
import TensorFixedBorderGeometry
namespace TensorFixedBorder.SevenData8

private def newXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x6488e0d4a
  | 1 => 0x4529589c8
  | 2 => 0x74f5f1f8d
  | 3 => 0x44089f63b
  | 4 => 0x77801ece0
  | 5 => 0x4c4cd348d
  | 6 => 0x64ba8c922
  | _ => 0

def newX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newXPart0 i
  | _ => 0

private def newYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x29989a7ef3c39
  | 1 => 0xd032d0f82cf6
  | 2 => 0x1a7525bcae128
  | 3 => 0x2bbeecfd9633
  | 4 => 0x3d28bdded8c6b
  | 5 => 0x12acd4590382c
  | 6 => 0x232707b58d556
  | _ => 0

def newY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newYPart0 i
  | _ => 0

private def newZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x7486cab6bc4511
  | 1 => 0x21e46bfd8eb86e
  | 2 => 0x4b229dd843b5e
  | 3 => 0x19255c0e035988
  | 4 => 0x238cf258c1c9f2
  | 5 => 0x5c0e59d6d93f4a
  | 6 => 0x3bb3e14c2792dd
  | _ => 0

def newZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newZPart0 i
  | _ => 0

private def oldXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x163a628e3
  | 1 => 0x678a26ca9
  | 2 => 0x4b8667907
  | 3 => 0x8354dad5
  | 4 => 0x677840a0b
  | 5 => 0x6001ac337
  | 6 => 0x8b33aa54
  | 7 => 0x52f2cd32a
  | 8 => 0x6f94be8fe
  | 9 => 0x6a02839d9
  | 10 => 0x4e4f8709a
  | 11 => 0x4f3097620
  | 12 => 0x2f4dc0fb5
  | 13 => 0x24e65d228
  | 14 => 0x272ae4180
  | 15 => 0x29b1438d4
  | _ => 0

private def oldXPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x607bed179
  | 1 => 0x4d62242a7
  | 2 => 0x1145a23d1
  | 3 => 0x37025e87b
  | 4 => 0x34bb70af6
  | 5 => 0xce1bcc8c
  | 6 => 0x15c2f1627
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldXPart0 i
  | 1 => oldXPart1 i
  | _ => 0

private def oldYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0xda423e5f7
  | 1 => 0xb1b2a14443
  | 2 => 0xbccc849f8e
  | 3 => 0x10ccf3d493
  | 4 => 0x76c2a2f8e9
  | 5 => 0xa0f841767d
  | 6 => 0x80ea24c938
  | 7 => 0x9ee4d86c8
  | 8 => 0x28ed5ae475
  | 9 => 0x3be1e53968
  | 10 => 0x4688c1050b
  | 11 => 0x38afc31a61
  | 12 => 0x5c0a4467b7
  | 13 => 0x7d4267d14e
  | 14 => 0xd4b0fa91cd
  | 15 => 0xd88e01dd78
  | _ => 0

private def oldYPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x2b5e90bfd3
  | 1 => 0xb4547a74
  | 2 => 0x2f28f5cf2d
  | 3 => 0xc5cee118af
  | 4 => 0xbb564329ad
  | 5 => 0xe03bb96fc6
  | 6 => 0x168452358d
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldYPart0 i
  | 1 => oldYPart1 i
  | _ => 0

private def oldZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x124707ae52ba
  | 1 => 0x30cda6e0ee
  | 2 => 0x8e5696e2df5
  | 3 => 0x618e59bb34b
  | 4 => 0x1e5de1749db1
  | 5 => 0x5f2d46f0f95
  | 6 => 0x11910b4900db
  | 7 => 0x105778fdf7c4
  | 8 => 0x118c713a4970
  | 9 => 0x19766fb7da75
  | 10 => 0x11bf631216f
  | 11 => 0x32079bc52
  | 12 => 0x13065a0ea9cc
  | 13 => 0x1e6b92be7008
  | 14 => 0xc83afb02d1b
  | 15 => 0x12bb380a43c6
  | _ => 0

private def oldZPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x1e1361a7f72c
  | 1 => 0xd78b81140e9
  | 2 => 0x13c62980423c
  | 3 => 0x19d4713974d1
  | 4 => 0x8727800637e
  | 5 => 0xc4f3a0c3770
  | 6 => 0x1506294f0a38
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldZPart0 i
  | 1 => oldZPart1 i
  | _ => 0

def points : Points := ⟨(fun t j => (newX t >>> (5*j))%32),
  (fun t j => (newY t >>> (5*j))%32),
  (fun t j => (newZ t >>> (5*j))%32),
  (fun t j => (oldX t >>> (5*j))%32),
  (fun t j => (oldY t >>> (5*j))%32),
  (fun t j => (oldZ t >>> (5*j))%32)⟩

def productCheck (i : ℕ) : Bool :=
  let s := atRow points 6 8 23 i
  (decide (sparseDot s (fun _ => 1 : _ → ℕ)*32 < 67108864)) &&
    (sparseDot s (fun j => word j.val) == 67108864^i + 31*quotient i)
end TensorFixedBorder.SevenData8
