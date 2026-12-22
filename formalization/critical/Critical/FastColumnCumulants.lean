import Critical.FastColumnAnchor

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnCumulantsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnCumulantsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

/-- The fixed-reading box follows from a variance margin at the
moving symbol and a bound for the ten angular means there. -/
theorem BandBounds.cumulants (h : BandBounds μ d t a P N A B)
    (g : Safe d t a M) (p : Mark P) (hn : 0 < N) (hw : 0 < W)
    (f : Finish μ d t a L P W N R ε H)
    (ha : shellConstant*A ≤ D*N^ξ) (hb : shellConstant*B ≤ D*N^(2*ξ)*(W/N))
    (hH : ε+1024*H ≤ D*N^ξ)
    (h₁ : 1/D + firstCost D N ξ a ≤ N*primary μ d t a)
    (h₂ : N*primary μ d t a + firstCost D N ξ a ≤ D)
    (h₃ : ‖a‖+ε+firstCost D N ξ a ≤ radius) :
    Cumulants μ D N W ξ t a d P := by
  have he := h.compare g p hn ha
  have hp := (norm_nonneg _).trans he
  have hc : reading μ N t d a = (N*primary μ d t a, a+ten (mean μ (ordinary d t a))) := by
    rw [reading,raw,primary,g.origin.ordinary_cov]
  have h₄ : ‖(reading μ N t d a).2‖ + firstCost D N ξ a ≤ radius := by
    rw [hc]
    exact (add_le_add_right ((norm_add_le _ _).trans (add_le_add le_rfl
      (ten_bound _ f.mean))) _).trans h₃
  have hf : reading μ N t d 0 ∈ box D := box_of_gap he
    (by rw [hc]; exact h₁) (by rw [hc]; exact h₂) h₄
  have hu : reading μ N t d a ∈ box D := box_of_gap (v := reading μ N t d a)
    (C := firstCost D N ξ a) (by rw [sub_self,norm_zero]; exact hp)
    (by rw [hc]; exact h₁) (by rw [hc]; exact h₂) h₄
  have hj := (norm_nonneg _).trans f.direction
  refine ⟨?_,?_,fun _ hs => h.covariance g p hn ha hs,fun _ hs => h.kinetic g ha hs,?_,?_,
    fun _ hs => h.mixed g p hn hb hs,fun _ hs => h.difference g p hb hs⟩
  · simpa only [line,sub_self,zero_smul] using hf
  · simpa only [line,sub_zero,one_smul] using hu
  · simpa only [line,sub_zero,one_smul] using
      f.projected g p hn hw (show H+ε ≤ D*N^ξ by linarith only [hH,hj])
  · simpa only [line,sub_zero,one_smul] using f.initial hn hw hH

end Critical.LinearFlow.Meter

