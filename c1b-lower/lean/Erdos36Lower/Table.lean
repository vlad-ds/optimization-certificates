import Erdos36Lower.Trig
import Erdos36Lower.GridData

/-! Certified samples on the harmonic lattice of the six-subcell grid. -/
namespace Erdos36Lower
open Erdos36Lower.Ball

def sampleOK (i : ℕ) : Bool :=
  let v := sampleAt i
  let b := trigBall i 576
  let D : ℤ := 100000000
  decide ((v.1*SC-b.re*D).natAbs + b.r*100000000 ≤ 2*SC ∧
    (v.2*SC-b.im*D).natAbs + b.r*100000000 ≤ 2*SC)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem block0 : ∀ j : Fin 24, sampleOK (0+j.val) = true := by decide +kernel
private theorem block24 : ∀ j : Fin 24, sampleOK (24+j.val) = true := by decide +kernel
private theorem block48 : ∀ j : Fin 24, sampleOK (48+j.val) = true := by decide +kernel
private theorem block72 : ∀ j : Fin 24, sampleOK (72+j.val) = true := by decide +kernel
private theorem block96 : ∀ j : Fin 24, sampleOK (96+j.val) = true := by decide +kernel
private theorem block120 : ∀ j : Fin 24, sampleOK (120+j.val) = true := by decide +kernel
private theorem block144 : ∀ j : Fin 24, sampleOK (144+j.val) = true := by decide +kernel
private theorem block168 : ∀ j : Fin 24, sampleOK (168+j.val) = true := by decide +kernel
private theorem block192 : ∀ j : Fin 24, sampleOK (192+j.val) = true := by decide +kernel
private theorem block216 : ∀ j : Fin 24, sampleOK (216+j.val) = true := by decide +kernel
private theorem block240 : ∀ j : Fin 24, sampleOK (240+j.val) = true := by decide +kernel
private theorem block264 : ∀ j : Fin 24, sampleOK (264+j.val) = true := by decide +kernel
private theorem block288 : ∀ j : Fin 24, sampleOK (288+j.val) = true := by decide +kernel
private theorem block312 : ∀ j : Fin 24, sampleOK (312+j.val) = true := by decide +kernel
private theorem block336 : ∀ j : Fin 24, sampleOK (336+j.val) = true := by decide +kernel
private theorem block360 : ∀ j : Fin 24, sampleOK (360+j.val) = true := by decide +kernel
private theorem block384 : ∀ j : Fin 24, sampleOK (384+j.val) = true := by decide +kernel
private theorem block408 : ∀ j : Fin 24, sampleOK (408+j.val) = true := by decide +kernel
private theorem block432 : ∀ j : Fin 24, sampleOK (432+j.val) = true := by decide +kernel
private theorem block456 : ∀ j : Fin 24, sampleOK (456+j.val) = true := by decide +kernel
private theorem block480 : ∀ j : Fin 24, sampleOK (480+j.val) = true := by decide +kernel
private theorem block504 : ∀ j : Fin 24, sampleOK (504+j.val) = true := by decide +kernel
private theorem block528 : ∀ j : Fin 24, sampleOK (528+j.val) = true := by decide +kernel
private theorem block552 : ∀ j : Fin 24, sampleOK (552+j.val) = true := by decide +kernel
private theorem block576 : ∀ j : Fin 24, sampleOK (576+j.val) = true := by decide +kernel
private theorem block600 : ∀ j : Fin 24, sampleOK (600+j.val) = true := by decide +kernel
private theorem block624 : ∀ j : Fin 24, sampleOK (624+j.val) = true := by decide +kernel
private theorem block648 : ∀ j : Fin 24, sampleOK (648+j.val) = true := by decide +kernel
private theorem block672 : ∀ j : Fin 24, sampleOK (672+j.val) = true := by decide +kernel
private theorem block696 : ∀ j : Fin 24, sampleOK (696+j.val) = true := by decide +kernel
private theorem block720 : ∀ j : Fin 24, sampleOK (720+j.val) = true := by decide +kernel
private theorem block744 : ∀ j : Fin 24, sampleOK (744+j.val) = true := by decide +kernel
private theorem block768 : ∀ j : Fin 24, sampleOK (768+j.val) = true := by decide +kernel
private theorem block792 : ∀ j : Fin 24, sampleOK (792+j.val) = true := by decide +kernel
private theorem block816 : ∀ j : Fin 24, sampleOK (816+j.val) = true := by decide +kernel
private theorem block840 : ∀ j : Fin 24, sampleOK (840+j.val) = true := by decide +kernel
private theorem block864 : ∀ j : Fin 24, sampleOK (864+j.val) = true := by decide +kernel
private theorem block888 : ∀ j : Fin 24, sampleOK (888+j.val) = true := by decide +kernel
private theorem block912 : ∀ j : Fin 24, sampleOK (912+j.val) = true := by decide +kernel
private theorem block936 : ∀ j : Fin 24, sampleOK (936+j.val) = true := by decide +kernel
private theorem block960 : ∀ j : Fin 24, sampleOK (960+j.val) = true := by decide +kernel
private theorem block984 : ∀ j : Fin 24, sampleOK (984+j.val) = true := by decide +kernel
private theorem block1008 : ∀ j : Fin 24, sampleOK (1008+j.val) = true := by decide +kernel
private theorem block1032 : ∀ j : Fin 24, sampleOK (1032+j.val) = true := by decide +kernel
private theorem block1056 : ∀ j : Fin 24, sampleOK (1056+j.val) = true := by decide +kernel
private theorem block1080 : ∀ j : Fin 24, sampleOK (1080+j.val) = true := by decide +kernel
private theorem block1104 : ∀ j : Fin 24, sampleOK (1104+j.val) = true := by decide +kernel
private theorem block1128 : ∀ j : Fin 24, sampleOK (1128+j.val) = true := by decide +kernel

theorem sampleOK_all (i : ℕ) (hi : i < 1152) : sampleOK i = true := by
  by_cases h0 : i < 24
  · simpa [show 0+(i-0)=i by omega] using block0 ⟨i-0, by omega⟩
  by_cases h24 : i < 48
  · simpa [show 24+(i-24)=i by omega] using block24 ⟨i-24, by omega⟩
  by_cases h48 : i < 72
  · simpa [show 48+(i-48)=i by omega] using block48 ⟨i-48, by omega⟩
  by_cases h72 : i < 96
  · simpa [show 72+(i-72)=i by omega] using block72 ⟨i-72, by omega⟩
  by_cases h96 : i < 120
  · simpa [show 96+(i-96)=i by omega] using block96 ⟨i-96, by omega⟩
  by_cases h120 : i < 144
  · simpa [show 120+(i-120)=i by omega] using block120 ⟨i-120, by omega⟩
  by_cases h144 : i < 168
  · simpa [show 144+(i-144)=i by omega] using block144 ⟨i-144, by omega⟩
  by_cases h168 : i < 192
  · simpa [show 168+(i-168)=i by omega] using block168 ⟨i-168, by omega⟩
  by_cases h192 : i < 216
  · simpa [show 192+(i-192)=i by omega] using block192 ⟨i-192, by omega⟩
  by_cases h216 : i < 240
  · simpa [show 216+(i-216)=i by omega] using block216 ⟨i-216, by omega⟩
  by_cases h240 : i < 264
  · simpa [show 240+(i-240)=i by omega] using block240 ⟨i-240, by omega⟩
  by_cases h264 : i < 288
  · simpa [show 264+(i-264)=i by omega] using block264 ⟨i-264, by omega⟩
  by_cases h288 : i < 312
  · simpa [show 288+(i-288)=i by omega] using block288 ⟨i-288, by omega⟩
  by_cases h312 : i < 336
  · simpa [show 312+(i-312)=i by omega] using block312 ⟨i-312, by omega⟩
  by_cases h336 : i < 360
  · simpa [show 336+(i-336)=i by omega] using block336 ⟨i-336, by omega⟩
  by_cases h360 : i < 384
  · simpa [show 360+(i-360)=i by omega] using block360 ⟨i-360, by omega⟩
  by_cases h384 : i < 408
  · simpa [show 384+(i-384)=i by omega] using block384 ⟨i-384, by omega⟩
  by_cases h408 : i < 432
  · simpa [show 408+(i-408)=i by omega] using block408 ⟨i-408, by omega⟩
  by_cases h432 : i < 456
  · simpa [show 432+(i-432)=i by omega] using block432 ⟨i-432, by omega⟩
  by_cases h456 : i < 480
  · simpa [show 456+(i-456)=i by omega] using block456 ⟨i-456, by omega⟩
  by_cases h480 : i < 504
  · simpa [show 480+(i-480)=i by omega] using block480 ⟨i-480, by omega⟩
  by_cases h504 : i < 528
  · simpa [show 504+(i-504)=i by omega] using block504 ⟨i-504, by omega⟩
  by_cases h528 : i < 552
  · simpa [show 528+(i-528)=i by omega] using block528 ⟨i-528, by omega⟩
  by_cases h552 : i < 576
  · simpa [show 552+(i-552)=i by omega] using block552 ⟨i-552, by omega⟩
  by_cases h576 : i < 600
  · simpa [show 576+(i-576)=i by omega] using block576 ⟨i-576, by omega⟩
  by_cases h600 : i < 624
  · simpa [show 600+(i-600)=i by omega] using block600 ⟨i-600, by omega⟩
  by_cases h624 : i < 648
  · simpa [show 624+(i-624)=i by omega] using block624 ⟨i-624, by omega⟩
  by_cases h648 : i < 672
  · simpa [show 648+(i-648)=i by omega] using block648 ⟨i-648, by omega⟩
  by_cases h672 : i < 696
  · simpa [show 672+(i-672)=i by omega] using block672 ⟨i-672, by omega⟩
  by_cases h696 : i < 720
  · simpa [show 696+(i-696)=i by omega] using block696 ⟨i-696, by omega⟩
  by_cases h720 : i < 744
  · simpa [show 720+(i-720)=i by omega] using block720 ⟨i-720, by omega⟩
  by_cases h744 : i < 768
  · simpa [show 744+(i-744)=i by omega] using block744 ⟨i-744, by omega⟩
  by_cases h768 : i < 792
  · simpa [show 768+(i-768)=i by omega] using block768 ⟨i-768, by omega⟩
  by_cases h792 : i < 816
  · simpa [show 792+(i-792)=i by omega] using block792 ⟨i-792, by omega⟩
  by_cases h816 : i < 840
  · simpa [show 816+(i-816)=i by omega] using block816 ⟨i-816, by omega⟩
  by_cases h840 : i < 864
  · simpa [show 840+(i-840)=i by omega] using block840 ⟨i-840, by omega⟩
  by_cases h864 : i < 888
  · simpa [show 864+(i-864)=i by omega] using block864 ⟨i-864, by omega⟩
  by_cases h888 : i < 912
  · simpa [show 888+(i-888)=i by omega] using block888 ⟨i-888, by omega⟩
  by_cases h912 : i < 936
  · simpa [show 912+(i-912)=i by omega] using block912 ⟨i-912, by omega⟩
  by_cases h936 : i < 960
  · simpa [show 936+(i-936)=i by omega] using block936 ⟨i-936, by omega⟩
  by_cases h960 : i < 984
  · simpa [show 960+(i-960)=i by omega] using block960 ⟨i-960, by omega⟩
  by_cases h984 : i < 1008
  · simpa [show 984+(i-984)=i by omega] using block984 ⟨i-984, by omega⟩
  by_cases h1008 : i < 1032
  · simpa [show 1008+(i-1008)=i by omega] using block1008 ⟨i-1008, by omega⟩
  by_cases h1032 : i < 1056
  · simpa [show 1032+(i-1032)=i by omega] using block1032 ⟨i-1032, by omega⟩
  by_cases h1056 : i < 1080
  · simpa [show 1056+(i-1056)=i by omega] using block1056 ⟨i-1056, by omega⟩
  by_cases h1080 : i < 1104
  · simpa [show 1080+(i-1080)=i by omega] using block1080 ⟨i-1080, by omega⟩
  by_cases h1104 : i < 1128
  · simpa [show 1104+(i-1104)=i by omega] using block1104 ⟨i-1104, by omega⟩
  by_cases h1128 : i < 1152
  · simpa [show 1128+(i-1128)=i by omega] using block1128 ⟨i-1128, by omega⟩
  omega

end Erdos36Lower
