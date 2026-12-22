import PaperAlignment.CommonPhiRefBox

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Lifts (MatrixData)
namespace AnchorSite
local notation "Args" => (ℝ × State) × MatrixData
variable {i : Cutoff} {r : MatrixData} (p : AnchorSite a i x (G (0,0,r))) (hr : ‖r‖ < 1/8)

include p hr in
theorem moving_interior :
    (parameters i x,r) ∈ MovingCap.admissible a := by
  refine ⟨⟨sq_pos_of_pos p.interior.coupling,hr⟩,?_⟩
  change ∀ᶠ z in 𝓝 (PhysicalCap.fromVariance (parameters i x)), Position a z
  rw [p.parameters_chart]
  exact p.chart.property.mono fun _ h => h.toPosition

def moving (p : AnchorSite a i x (G (0,0,r))) (hr : ‖r‖ < 1/8) : MovingCap.Charts a :=
  ⟨(parameters i x,r),p.moving_interior hr⟩

theorem frozen_chart : MovingCap.frozen (p.moving hr) (p.moving hr) = p.chart :=
  Subtype.ext p.parameters_chart

theorem moving_amplitude {j : ℕ} (hj : j ≤ a.grid.k) (t : a.grid.arc j) :
    MovingCap.amplitude hj (p.moving hr) t =
      (p.interior.phiPlane p.lower p.upper p.matrix).capValue hj t := by
  change PhiInputs.amplitude hj (MovingCap.frozen (p.moving hr) (p.moving hr)) t =
    PhiInputs.amplitude hj p.chart t
  rw [p.frozen_chart hr]

theorem moving_ratio (h : x.2.1 = coupling i.strength i.ε) :
    MovingCap.ratio (p.moving hr) = i.y * Real.sqrt (G (0,0,r)).det / i.length-1 := by
  change Real.sqrt (G (0,0,r)).det /
    (TwoLoop.Return.d₀ * i.length * x.2.1^2) - 1 = _
  rw [h,TwoLoop.Return.d₀,Cutoff.y]
  change Real.sqrt (G (0,0,r)).det / (1/(2*Real.pi^2) * i.length *
      (i.strength/Real.sqrt i.length)^2) - 1 = _
  rw [div_pow,Real.sq_sqrt i.length_pos.le]
  have hl := i.length_pos
  have hs := i.coupling_pos
  have hpi := Real.pi_pos
  field_simp
  ring

theorem moving_threshold (A : ℝ) :
    MovingCap.threshold A (p.moving hr) = A*x.2.1^2 := rfl

theorem moving_separation (k l : Fin 4) :
    MovingCap.separation k l (p.moving hr) = |G x k l - G (0,0,r) k l| := rfl

theorem moving_closed (A : ℝ) :
    p.moving hr ∈ MovingCap.capped A ↔ p.peakCap ≤ A*x.2.1^2 := by
  rw [← p.chart_capped]
  simp only [MovingCap.capped,Set.mem_setOf_eq,p.moving_amplitude,p.moving_threshold]
  rfl

theorem moving_open (A : ℝ) :
    p.moving hr ∈ MovingCap.strict A ↔ p.peakCap < A*x.2.1^2 := by
  rw [p.strict_cap_iff]
  simp only [MovingCap.strict,Set.mem_setOf_eq,p.moving_amplitude,p.moving_threshold]

end AnchorSite
end Critical.Shield.Prescribed
