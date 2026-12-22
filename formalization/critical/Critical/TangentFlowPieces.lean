import Critical.TangentThirdWarmRoutes
import Critical.TangentThirdWeighted


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowPiecesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

variable {V : Channels Ω} {H g : ℝ}

/-- Each slot is tested after the two exterior heat factors. The exact
compensating factors are retained in the transport price. -/
def Entries (μ : Measure Ω) (V : Channels Ω) (s D g H : ℝ) : Prop :=
  Warm.Tiles μ V s D g H

theorem Entries.quote (h : Entries μ V s D g H) (k l : I) :
    Quote μ V s D g H k l := by
  have he := h 0 0
  have hi : tile (Warm.slots s V) 0 0 (V 0 0) := .inl (Warm.origin s V).symm
  have hj := he.second' _ _ hi hi
  rw [show spread s 0 0 = 1 by
    simp [spread,frequency,squareSum,periodicFrequency,gridPoint],mul_one] at hj
  have hh := Warm.routes (h k l)
  have hD := he.constant
  have hg := he.coupling
  have hH := he.tangent
  have hd := damping_le he.positive.le l
  refine ⟨hD,hg,hH,he.second _ _ hi hi,hj,?_,fun _ => ?_⟩
  · exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans hh.1
  rw [mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) hd).trans hh.2

end Critical.Tangent.Cubic
