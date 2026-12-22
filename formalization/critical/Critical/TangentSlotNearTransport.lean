import Critical.TangentSlotNearRows
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearTransportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearTransportVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}



open Board Tangent
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {p : ℕ} {Y L D : ℝ} {M : Z → Op}


variable {R : ℝ} {x y : UnitTorus}


variable {ht} [IsFiniteMeasure μ]

def feeRate (hκ : 0 < κ) := radialCost hκ + radialCost (half_pos hκ)

theorem feeRate_nn (hκ : 0 < κ) : 0 ≤ feeRate hκ :=
  add_nonneg (radialCost_nn hκ) (radialCost_nn (half_pos hκ))

theorem HeatRows.transferred {V : Z → Op}
    (h : HeatRows μ M ht Y) (g : HeatRows μ V ht Y)
    (hl : ∀ u : Ends, dist u.1 x + dist u.2 y < R/1000 →
      Capped μ 128 (fun z => Reading.report ht ((M z)-(V z)) u) (quietRate κ R r*(Y+Y)))
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hL : 0 ≤ L)
    {F G F' G' : Z → H}
    (hF : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (F z) x r κ L)
    (hG' : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (G' z) y r κ L)
    (hF' : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (F z-F' z) x r κ (L*quietRate κ R r))
    (hG : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (G z-G' z) y r κ (L*quietRate κ R r)) :
    Capped μ 128 (fun z => ((t^3:ℝ):ℂ)*⟪F z,M z (G z)⟫_ℂ -
      ((t^3:ℝ):ℂ)*⟪F' z,V z (G' z)⟫_ℂ)
      (2*feeRate hκ*r^4*L^2*Y*quietRate κ R r) := by
  have he := mul_nonneg hL (quietRate_pos κ R r).le
  have hf := h.tested hκ hr hu hL he hF hG
  have hg := g.tested hκ hr hu he hL hF' hG'
  have hm := (h.sub g).suppressed hl hκ hr hu hL hL hF hG'
  refine (((hf.add hm (by decide)).add hg (by decide)).mono (le_of_eq ?_)).major
    (.of_forall fun z => le_of_eq (congrArg norm ?_))
  · unfold feeRate
    ring
  simp only [map_sub,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,mul_sub]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal

