import Critical.TransitArcScalarMargin

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance secantFlightMarginSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance secantFlightMarginOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

variable {b v : ℝ}


open Coordinates
variable {b₀ v₀ δ K C β : ℝ} {w₀ : Fast}

structure SegmentFlightMargin (β D H N δ ξ ε : ℝ) : Prop where
  large : 2*H ≤ D
  major : shellConstant ≤ D
  low : lowPrice β ≤ N^ξ
  high : N^(-(2*δ))+1024*capacity H ≤ D*N^ξ
  small : ∀ a m : Coordinates.Kinetic, ‖a‖ ≤ 2*N^(-(1/2:ℝ)) → ‖a-m‖ ≤ 2*N^(-ε) →
    firstCost D N ξ (a-m) ≤ 1/(2*H) ∧ ‖a‖ + N^(-(2*δ)) + firstCost D N ξ (a-m) ≤ radius

theorem segment_flight_margins (β : ℝ) (hd : 0 < δ) (hx : 0 < ξ) (hu : ξ < ε) (hH : 1 ≤ H)
    (hD : 2*H ≤ D) (hc : shellConstant ≤ D) :
    ∀ᶠ N in atTop, SegmentFlightMargin β D H N δ ξ ε := by
  have hh := zero_lt_one.trans_le hH
  have hh' : 0 < D := by linarith only [hD,hh]
  have h₀ := tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)
  have he := tendsto_rpow_neg_atTop (show 0 < 2*δ by positivity)
  have hl := tendsto_rpow_atTop hx
  have h₁ : Tendsto (fun n : ℝ => 2*n^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using h₀.const_mul 2
  have h₂ : Tendsto (fun n : ℝ => D*n^ξ*(2*n^(-ε))) atTop (𝓝 0) := by
    have hf : Tendsto (fun n : ℝ => D*2*n^(-(ε-ξ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hu)).const_mul (D*2)
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    rw [show -(ε-ξ) = ξ + -ε by ring,Real.rpow_add hn]
    ring
  have h₃ : Tendsto (fun n : ℝ =>
      2*n^(-(1/2:ℝ))+n^(-(2*δ))+D*n^ξ*(2*n^(-ε))) atTop (𝓝 0) := by
    simpa using (h₁.add he).add h₂
  filter_upwards [hl.eventually (eventually_ge_atTop (lowPrice β)),
    (hl.const_mul_atTop hh').eventually (eventually_ge_atTop (1+1024*capacity H)),
    he.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (ge_mem_nhds (show (0:ℝ) < 1/(2*H) by positivity)),
    h₃.eventually (ge_mem_nhds radius_pos),eventually_gt_atTop (0:ℝ)] with n hl' hu' he' hf' ht hn
  refine ⟨hD,hc,hl',(add_le_add_right he' _).trans hu',?_⟩
  intro a m ha ham
  have h₄ := mul_le_mul_of_nonneg_left ham (show 0 ≤ D*n^ξ by positivity)
  exact ⟨h₄.trans hf',(add_le_add (add_le_add_right ha _) h₄).trans ht⟩

variable {m : Coordinates.Kinetic}

theorem SegmentFlightMargin.bounds (h : SegmentFlightMargin β D H N δ ξ ε)
    (f : Flight N W H δ x L w₀ b v b₀ v₀)
    (hx : ‖x‖ ≤ 2*N^(-(1/2:ℝ))) (hm : ‖x-m‖ ≤ 2*N^(-ε)) :
    1/D + firstCost D N ξ (x-m) ≤ N*b ∧ N*b + firstCost D N ξ (x-m) ≤ D ∧
    ‖x‖+N^(-(2*δ))+firstCost D N ξ (x-m) ≤ radius := by
  have hh := f.finish.large
  have hH := zero_lt_one.trans_le hh
  have hb := f.finish.regular
  have h₀ : 1/H ≤ N*b := by
    rw [div_le_iff₀ hH]
    have h₁ := (div_le_iff₀ hb).mp f.finish.floor
    linarith only [h₁]
  obtain ⟨hs,hm⟩ := h.small x m hx hm
  have he : 1/D ≤ 1/(2*H) := one_div_le_one_div_of_le (by positivity) h.large
  have he' : 1/(2*H)+1/(2*H) = 1/H := by
    rw [← add_div,div_eq_div_iff (by positivity) hH.ne']
    ring
  have ht : 1/(2*H) ≤ 1 := (div_le_one (by positivity : 0 < 2*H)).mpr (by linarith only [hh])
  exact ⟨(add_le_add he hs).trans (he'.le.trans h₀),by linarith only [hs,h.large,hh,ht,f.endTop],hm⟩

end Critical.LinearFlow.Meter
