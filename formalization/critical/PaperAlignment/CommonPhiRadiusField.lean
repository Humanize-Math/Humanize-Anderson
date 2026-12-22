import PaperAlignment.CommonPhiRadiusChart
import PaperAlignment.CommonPhiRadiusVariation

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiRadiusFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiRadiusFieldRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiRadiusFieldRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] AnchorSite.Terminal.meas
set_option maxRecDepth 3400
variable [StandardBorelSpace Ω] [Nonempty Ω]

local notation "Args" => (ℝ × State) × MatrixData

/-- Both probabilistic estimates can be restricted to radii far outside
the cutoff. At every smaller radius the second moment follows from the
cap, and the same clipped-input event pays for all failures. -/
theorem phi_radius_field (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    {θ E J : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hE : 0 ≤ E) (d : ℕ) {Cₘ : ℝ} (hₘ : 0 < Cₘ)
    (hB : 0 ≤ m.width.B) (d₀ : Direct.List) (hJ : 1 ≤ J)
    (hδ : J*(8*(10*q.setup.δ)*(2*m.H+1)) < 1)
    (l : Direct.List) {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀) (hx' : x₀ ≤ 1/3)
    (hm : Delayed.RadiusSecondLimit W φ m A x₀ Cₘ J hB d₀)
    (hv : Delayed.RadiusVariationLimit W φ m A x₀ Cₘ l hB d₀) :
    ∀ᶠ C : ℝ in atTop,
    ∀ᶠ b : ℕ in atTop, let m := Selection.method hB d₀ b m
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop, ∀ (a : Gauge W φ m B n),
      ∀ K : Set Args, IsCompact K → K ⊆ MovingCap.admissible a →
      let S := K ∩ MovingCap.physical a A x₀
      S ⊆ MovingCap.strip n Cₘ →
      (∀ z ∈ S, ∀ hp : 0 < z.1.1, MeasuredExpansion a hβ θ C (MovingCap.decode z hp)
        z.1.2.1 (G (0,0,z.2)) (G (MovingCap.trueState z))) →
      let hj := (terminal_spec a hβ).1
      let hs := (terminal_spec a hβ).2
      IsCompact S ∧ (∃ η > 0, Metric.cthickening η S ⊆ MovingCap.expanded a A x₀) ∧
      (∀ f, ContinuousOn (MovingCap.monitor hj hs (((n:ℝ)^d)⁻¹) f) S) ∧
      ∀ D : Finset UnitTorusL2, (∀ f ∈ D, ‖f‖ ≤ E) → MovingCap.FieldOn hj hs D S θ C d := by
  have hM := (hm.zero hA.le hₘ.le hJ).modes
  have hV := hv.costly hₘ.le hJ hδ
  have hL := (hM.costly_spectral (zero_le_one.trans hJ) hV).lift hA.le
  exact phi_costly_chart W φ m hβ hθ hs hE d hₘ hB d₀ hJ hδ (α:=1) zero_lt_one l hA hx hx'
    (hL.observations hJ hδ)

#print axioms phi_radius_field
end Critical.Shield.Prescribed
