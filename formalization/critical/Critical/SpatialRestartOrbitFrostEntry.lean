import Critical.SpatialRestartOrbitNet
import Critical.SpatialRestartOrbitIce

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}


open Tangent Tangent.Origin Tangent.Radii Tangent.Match
open scoped ScoreNoise
local notation "Input" => ℝ × State × State

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Shot.frost_response (d : Contact (ℕ → Ω) β) (z : ℕ → Ω) (e : State)
    (D : UnitTorusOperator) (f g : UnitTorusL2) :
    ⟪f, Shot.responseForm d z e D g⟫_ℂ =
      ((d.base^2:ℝ):ℂ)*(-⟪d.G z (((d.base⁻¹:ℝ):ℂ) • f),
        (Shot.markedLeg d z e D) (((d.base⁻¹:ℝ):ℂ) • g)⟫_ℂ) := by
  have hb : (d.base:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.base_pos.ne'
  rw [Shot.responseForm,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
    inner_neg_right,← Shot.green_symm, map_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_inv,Complex.ofReal_pow]
  unfold Shot.markedLeg
  field_simp
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Room.frost_kernel {x : Input} (h : g.Room x) {j : ℕ} (hj : j ≤ g.grid.k)
    (hy : y ∈ g.grid.arc j) (v : Input) (U : (ℕ → Ω) → UnitTorusOperator)
    (c₀ : ℝ) (z : ℕ → Ω) (p : UnitTorus × UnitTorus)
    (he : Q z = Shot.responseForm (h.contact hj hy) z v.2.1 (h.correctedJet U c₀ j v z)) :
    let a := h.contact hj hy
    ∀ ht : 0 < radiusTime y/512,
      physicalHeatSmoothedKernel ht (Q z) p =
        ((a.base^2:ℝ):ℂ)*h.frostLive hj hy v U c₀ p z := by
  intro a ht
  have h₀ : a.S = radiusTime y := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  have hu : ∀ ht : 0 < a.S/512,
    physicalHeatSmoothedKernel ht (Q z) p =
      ((a.base^2:ℝ):ℂ)*h.frostLive hj hy v U c₀ p z := by
    intro ht
    rw [he,physicalHeatSmoothedKernel,Shot.frost_response]
    rfl
  rw [h₀] at hu
  exact hu ht

end Gauge
end Critical.Shield.Method.Vary

