/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import Program
public import QuoteBook

/-!
# Deletion paths with 6 involutions retained
-/

@[expose] public section

namespace Arxiv.«2612.03591».Schedules

open Finset Support Moment Growth Threshold Tariffs Rates

set_option maxHeartbeats 38000000
set_option maxRecDepth 28000

def lower6 (m : ℕ) : ℕ :=
  ([1,2,4,6,8,11,14,17,23,27,33,38,44,49,55,64,71,80,
    91,101,112,123,136,148,161,173,1344,1408,1472,1536,1600,1664,1728,1792,1856,1920,
    1984,2048,2112,2176,2240,2304,2368,2432,2496,2560,2624,2688,2752,2816,2880,2944,3008,3072,
    3136,3200,3264,3328,3392,3456,3520,3584,3648,3712,3776,3840,3904,3968,4032,4096,4160,4224,
    4288,4352,4416,4480,4544,4608,4672,4736,4800,4864,4928,4992,5056,5120,5184,5248,5312,5376,
    5440,5504,5568,5632,5696,5760,4610,4706,4804,4902,5002,5102,5204,5306,5410,5514,5620,5726,
    5834,5942,6052,6162,6274,6386,6500,6614,6730,6846,6964,7082,7202,7322,7444,7566,7690,7814,
    7940,8066,8194,8322,8452,8582,8714,8846,8980,9114,9250,9386,9524,9662,9802,9942,10084,10226,
    10370,10514,10660] : List ℕ).getD m 0

def plan6 (m : ℕ) : Paths :=
  ([
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[])],
    [(0,[0,0,0,0])],
    [(0,[0,0,0,0,0])],
    [(0,[0,0,0,0,0,0])],
    [(0,[0,0,0,0,0,0,0])],
    [(0,[0,0,0,0,0,0,0,0])],
    [(0,[0,0,0,0,0,0,0,0,0])],
    [(0,[0,0,0,0,0,0,0,0,0,0])],
    [(0,[0,0,0,0,0,0,0,0,0,0,8])],
    [(0,[0,0,0,0,0,0,0,0,0,0,8])],
    [(0,[0,0,0,0,0,0,0,0,0,98,8])],
    [(0,[0,0,0,0,0,0,0,0,0,98,8])],
    [(0,[0,0,0,0,0,0,0,0,0,26,8])],
    [(0,[0,0,0,0,0,0,0,0,0,26,8])],
    [(0,[0,0,0,0,0,0,0,0,0,26,8])],
    [(0,[0,0,0,0,0,0,0,0,0,2,8])],
    [(0,[0,0,0,0,0,0,0,0,0,2,2])],
    [(0,[0,0,0,0,0,0,0,0,0,2,2])],
    [(0,[0,0,0,0,0,0,0,0,101,2,2])],
    [(0,[0,0,0,0,0,0,0,0,101,2,2])],
    [(0,[0,0,0,0,0,0,0,0,101,2,2])],
    [(0,[0,0,0,0,0,0,0,0,7,2,2])],
    [(0,[0,0,0,0,0,0,0,0,7,2,2,1])],
    [(0,[0,0,0,0,0,0,0,0,197,2,2,1])],
    [(0,[0,0,0,0,0,0,0,0,197,2,2,1])]
  ] : List Paths).getD (m-26) []

theorem interval6_0 : ∀ j : Fin 50,
    row rateBook lower6 plan6 6 (j.val+0) = true := by
  decide +kernel

theorem interval6_50 : ∀ j : Fin 15,
    row rateBook lower6 plan6 6 (j.val+50) = true := by
  decide +kernel

theorem interval6_65 : ∀ j : Fin 15,
    row rateBook lower6 plan6 6 (j.val+65) = true := by
  decide +kernel

theorem interval6_80 : ∀ j : Fin 14,
    row rateBook lower6 plan6 6 (j.val+80) = true := by
  decide +kernel

theorem interval6_94 : ∀ j : Fin 9,
    row rateBook lower6 plan6 6 (j.val+94) = true := by
  decide +kernel

theorem interval6_103 : ∀ j : Fin 11,
    row rateBook lower6 plan6 6 (j.val+103) = true := by
  decide +kernel

theorem interval6_114 : ∀ j : Fin 11,
    row rateBook lower6 plan6 6 (j.val+114) = true := by
  decide +kernel

theorem interval6_125 : ∀ j : Fin 11,
    row rateBook lower6 plan6 6 (j.val+125) = true := by
  decide +kernel

theorem interval6_136 : ∀ j : Fin 11,
    row rateBook lower6 plan6 6 (j.val+136) = true := by
  decide +kernel

theorem schedule6 : Certified rateBook lower6 plan6 6 := by
  intro m h
  by_cases h0 : m < 50
  · have ok := interval6_0 ⟨m-0,by omega⟩
    change row rateBook lower6 plan6 6 (m-0+0) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 0 ≤ m)] at ok
  by_cases h50 : m < 65
  · have ok := interval6_50 ⟨m-50,by omega⟩
    change row rateBook lower6 plan6 6 (m-50+50) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 50 ≤ m)] at ok
  by_cases h65 : m < 80
  · have ok := interval6_65 ⟨m-65,by omega⟩
    change row rateBook lower6 plan6 6 (m-65+65) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 65 ≤ m)] at ok
  by_cases h80 : m < 94
  · have ok := interval6_80 ⟨m-80,by omega⟩
    change row rateBook lower6 plan6 6 (m-80+80) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 80 ≤ m)] at ok
  by_cases h94 : m < 103
  · have ok := interval6_94 ⟨m-94,by omega⟩
    change row rateBook lower6 plan6 6 (m-94+94) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 94 ≤ m)] at ok
  by_cases h103 : m < 114
  · have ok := interval6_103 ⟨m-103,by omega⟩
    change row rateBook lower6 plan6 6 (m-103+103) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 103 ≤ m)] at ok
  by_cases h114 : m < 125
  · have ok := interval6_114 ⟨m-114,by omega⟩
    change row rateBook lower6 plan6 6 (m-114+114) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 114 ≤ m)] at ok
  by_cases h125 : m < 136
  · have ok := interval6_125 ⟨m-125,by omega⟩
    change row rateBook lower6 plan6 6 (m-125+125) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 125 ≤ m)] at ok
  by_cases h136 : m < 147
  · have ok := interval6_136 ⟨m-136,by omega⟩
    change row rateBook lower6 plan6 6 (m-136+136) = true at ok
    rwa [Nat.sub_add_cancel (by omega : 136 ≤ m)] at ok
  omega

#print axioms interval6_0
#print axioms interval6_50
#print axioms interval6_65
#print axioms interval6_80
#print axioms interval6_94
#print axioms interval6_103
#print axioms interval6_114
#print axioms interval6_125
#print axioms interval6_136
#print axioms schedule6

end Arxiv.«2612.03591».Schedules
