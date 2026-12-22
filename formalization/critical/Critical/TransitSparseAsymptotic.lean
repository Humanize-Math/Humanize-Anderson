import Critical.TransitSparseKernel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseAsymptoticInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
open Tangent.Even
open scoped ENNReal

def allowance (β A : ℝ) := Real.exp (β*A/400)

def markedAllowance (β A : ℝ) (v : Input) :=
  allowance β A * (‖kinetic v.2.1‖ + Real.exp (-A/9))

theorem enough (m : Method q.setup) : ∀ᶠ A in atTop, ∀ v : Input,
    q.setup.M * (allowance β A * markedAllowance β A v +
      sensorFactor m * markedAllowance β A v * (allowance β A * allowance β A)) ≤
      source β A v := by
  let c := q.setup.M*(1+sensorFactor m)
  have hc : Tendsto (fun A => allowance β A) atTop atTop := by
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_id.const_mul_atTop q.beta).atTop_div_const (by norm_num : (0:ℝ) < 400))
  filter_upwards [hc.eventually (eventually_ge_atTop c),hc.eventually (eventually_ge_atTop 1)]
    with A ha hu v
  let T := allowance β A
  let D := ‖kinetic v.2.1‖ + Real.exp (-A/9)
  have ht : 1 ≤ T := hu
  have hd : 0 ≤ D := by unfold D; positivity
  have h₀ : 0 ≤ T := zero_le_one.trans ht
  have he : T^4 = Real.exp ((β/100)*A) := by
    rw [show T = Real.exp (β*A/400) from rfl,← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  change q.setup.M * (T * (T*D)+sensorFactor m*(T*D)*(T*T)) ≤
    Real.exp ((β/100)*A)*D
  calc
    _ ≤ q.setup.M * (T*(T*D)*T+sensorFactor m*(T*D)*(T*T)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right
        (by positivity) ht) le_rfl) q.setup.nonneg
    _ = c*(T^3*D) := by unfold c; ring
    _ ≤ T*(T^3*D) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by rw [← he]; ring

/-- The subexponential allowance pays for all deterministic layer factors.
Only local pulse and sensor estimates, at a fixed pair of spatial points,
are required on the part of the path after the common observation. -/
theorem late_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {x y : ℝ}
      (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
      (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator),
    (∀ l ∈ Finset.Ico (s.grid.firstFace x) (s.grid.firstFace y),
      Sensor (y := y) h v V l (markedAllowance β A v) ∧
        ∀ i, PulseTests p r h v V l i (allowance β A) (markedAllowance β A v)) →
    CellsBound p r h v V := by
  filter_upwards [enough m] with A he s w x y p r h v V hc
  apply of_kernel
  exact fun l hl => ⟨_,_,_,he v,hc l hl⟩

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
