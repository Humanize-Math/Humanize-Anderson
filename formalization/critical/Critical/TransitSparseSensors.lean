import Critical.TransitSparseInputs
import Critical.TransitSparseNarrow
import Critical.TangentFlowSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseSensorsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

def sensorFactor (m : Method q.setup) :=
  responseGain m * m.d.squareConstant * (2*(1+2))^4

/-- A moment for a single point of the unsmoothed measurement vector,
before application of the mask smoothstep or its spatial convolution. -/
def Sensor (l : ℕ) (H : ℝ) :=
  0 ≤ H ∧ ∃ P' : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry P') ∧
    (∀ z a, 0 ≤ P' z a) ∧ (∀ z, ∃ d : ℝ, ∀ a, P' z a ≤ d) ∧
    (∀ a, eLpNorm (fun z => P' z a) 32 ν ≤ ENNReal.ofReal H) ∧
    ∀ᵐ z ∂ν, ∀ a, h.mask l z a ≠ 0 → ∀ u, dist u a ≤ Real.sqrt (s.grid.t (l+1)) →
      ‖h.vectorRate l z v (V l z) u‖ ≤ P' z u

include p in
theorem sensor (l : ℕ) (hl : l < j₀) {H : ℝ} (hd : Sensor (y := y) h v V l H)
    (i : Fin (s.grid.tiles l).n) :
    ∃ d : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ d z) ∧ Bound ν 32 d (sensorFactor m * H) ∧
      ∀ z u, u ∈ region s l i → |h.maskRate l z v (V l z) u| ≤ d z := by
  obtain ⟨hH,Y,hY,hp,hb,hm,hu⟩ := hd
  have he (a) : eLpNorm (fun z => Y z a) ((32:ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal H := by
    simpa using hm a
  obtain ⟨d,h₁,h₂,h₃,h₄⟩ := h.mask_local_moment (hl.trans_le p.bound) v (V l)
    (show 0 < (32:ℕ) by decide) hH zero_le_one Y hY hp hb he ((s.grid.tiles l).center i)
    (hu.mono fun _ hz a _ => hz a)
  have hc : 0 ≤ sensorFactor m :=
    mul_nonneg (mul_nonneg (responseGain_nonneg _) m.d.squareConstant_nonneg) (by positivity)
  refine ⟨d,h₁,⟨mul_nonneg hc hH,h₂,h₃⟩,?_⟩
  intro z u hi
  apply h₄
  rw [one_mul,← show (s.grid.tiles l).label u = i from hi]
  exact (s.grid.tiles l).near _

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
