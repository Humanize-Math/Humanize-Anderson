import Critical.TransitArcScalarBands
import Critical.TransitArcScalarFlight
import Critical.TransitArcScalarPoint

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcScalarMarginSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcScalarMarginOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

variable {b v : ℝ}


open Coordinates
variable {b₀ v₀ δ K C β : ℝ} {w₀ : Fast}

structure Margin (β D H N δ ξ : ℝ) : Prop where
  large : 2*H ≤ D
  major : shellConstant ≤ D
  low : lowPrice β ≤ N^ξ
  high : N^(-(2*δ))+1024*capacity H ≤ D*N^ξ
  small : ∀ a : Coordinates.Kinetic, ‖a‖ ≤ 2*N^(-(1/2:ℝ)) →
    firstCost D N ξ a ≤ 1/(2*H) ∧ ‖a‖ + N^(-(2*δ)) + firstCost D N ξ a ≤ radius

theorem margins (β : ℝ) (hd : 0 < δ) (hx : 0 < ξ) (hu : ξ < 1/2) (hH : 1 ≤ H)
    (hD : 2*H ≤ D) (hc : shellConstant ≤ D) :
    ∀ᶠ N in atTop, Margin β D H N δ ξ := by
  have hh := zero_lt_one.trans_le hH
  have hh' : 0 < D := by linarith only [hD,hh]
  have h₀ := tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)
  have he := tendsto_rpow_neg_atTop (show 0 < 2*δ by positivity)
  have hl := tendsto_rpow_atTop hx
  have h₁ : Tendsto (fun n : ℝ => 2*n^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using h₀.const_mul 2
  have h₂ : Tendsto (fun n : ℝ => D*n^ξ*(2*n^(-(1/2:ℝ)))) atTop (𝓝 0) := by
    have hf : Tendsto (fun n : ℝ => D*2*n^(-(1/2-ξ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hu)).const_mul (D*2)
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    rw [show -(1/2-ξ) = ξ + -(1/2:ℝ) by ring,Real.rpow_add hn]
    ring
  have h₃ : Tendsto (fun n : ℝ =>
      2*n^(-(1/2:ℝ))+n^(-(2*δ))+D*n^ξ*(2*n^(-(1/2:ℝ)))) atTop (𝓝 0) := by
    simpa using (h₁.add he).add h₂
  filter_upwards [hl.eventually (eventually_ge_atTop (lowPrice β)),
    (hl.const_mul_atTop hh').eventually (eventually_ge_atTop (1+1024*capacity H)),
    he.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (ge_mem_nhds (show (0:ℝ) < 1/(2*H) by positivity)),
    h₃.eventually (ge_mem_nhds radius_pos),eventually_gt_atTop (0:ℝ)] with n hl' hu' he' hf' ht hn
  refine ⟨hD,hc,hl',(add_le_add_right he' _).trans hu',?_⟩
  intro a ha
  have h₄ := mul_le_mul_of_nonneg_left ha (show 0 ≤ D*n^ξ by positivity)
  exact ⟨h₄.trans hf',(add_le_add (add_le_add_right ha _) h₄).trans ht⟩

theorem Margin.bounds (h : Margin β D H N δ ξ)
    (f : Flight N W H δ x L w₀ b v b₀ v₀)
    (hx : ‖x‖ ≤ 2*N^(-(1/2:ℝ))) :
    1/D + firstCost D N ξ x ≤ N*b ∧ N*b + firstCost D N ξ x ≤ D ∧
    ‖x‖+N^(-(2*δ))+firstCost D N ξ x ≤ radius := by
  have hh := f.finish.large
  have hH := zero_lt_one.trans_le hh
  have hb := f.finish.regular
  have h₀ : 1/H ≤ N*b := by
    rw [div_le_iff₀ hH]
    have h₁ := (div_le_iff₀ hb).mp f.finish.floor
    linarith only [h₁]
  obtain ⟨hs,hm⟩ := h.small x hx
  have he : 1/D ≤ 1/(2*H) := one_div_le_one_div_of_le (by positivity) h.large
  have he' : 1/(2*H)+1/(2*H) = 1/H := by
    rw [← add_div,div_eq_div_iff (by positivity) hH.ne']
    ring
  have ht : 1/(2*H) ≤ 1 := (div_le_one (by positivity : 0 < 2*H)).mpr (by linarith only [hh])
  exact ⟨(add_le_add he hs).trans (he'.le.trans h₀),by linarith only [hs,h.large,hh,ht,f.endTop],hm⟩

theorem Margin.point (h : Margin β D H N δ ξ)
    (f : Flight N W H δ x L w₀ b v b₀ v₀)
    (hn : 1 ≤ N) (hw : 0 < W) (hd : 0 ≤ δ)
    (hx : ‖x‖ ≤ 2*N^(-(1/2:ℝ))) (g : Safe d t x M) (p : Mark (moved d t a P x))
    (hf : ScalarFinish μ d t x L (moved d t a P x) W N b v (N^(-(2*δ))) (capacity H))
    (hb : BandBounds μ d t x (moved d t a P x) N (max (N^ξ) (lowPrice β)) (N^(2*ξ)*(W/N)))
    (hc : Control D C) (hk : capacity H ≤ K/2) (hp : C*(1+capacity H) ≤ K/2) :
    Cumulants μ D N W ξ t x d (moved d t a P x) ∧
    AtAnchor (N • tangent (reading μ N t d x) (measuredShift μ N t a d P x))
      w₀ W (K/2) N (N^(-δ)) := by
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨h₁,h₂,h₃⟩ := h.bounds f hx
  rw [max_eq_left h.low] at hb
  obtain ⟨hm,he⟩ := hb.scalar g p hn' hw hf (mul_le_mul_of_nonneg_right h.major (by positivity))
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.major (by positivity)) (by positivity))) h.high h₁ h₂ h₃
  rw [g.origin.reference_shift g.origin P a]
  exact ⟨hm,f.anchor hn hd hw.le he hc hk hp⟩

end Critical.LinearFlow.Meter
