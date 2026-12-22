import Critical.TangentFlowWarmShot
import Critical.TransitArcJetMark
import Critical.TangentThermalPanel
import Critical.TangentStartTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetPanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcJetPanelTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room

variable (h : s.Room w)
local notation "D₀" => UnitTorusDomain


open RealAxis.HeatSymbol

def SpatialTail (q : Plan β) (A γ : ℝ) :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
    {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
    {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    Board.ReadySwitch s → 1/β ≤ Real.exp A →
    ∀ {r : ℝ}, 0 < r → r^2 = radiusTime y → 2*Real.pi*r ≤ 1 →
    ∀ z, Shot.ShotTail (h.contact hj hy) z (Real.exp A^22) (A^2/512*r)
      (Real.exp A^7*Real.exp (-(γ*A^2)))

theorem spatial_tails (q : Plan β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop, SpatialTail q A γ := by
  obtain ⟨C,γ,hC,hγ,h₀⟩ := Alarm.marked_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨γ/512,by positivity,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)]
    with A ha Ω _ P W φ B m s w h j hj y hy hr' hβ r hr he hπ z x
  let p := h.contact hj hy
  have hs : p.S = r^2 := by
    change time (-y) = r^2
    rw [time,neg_neg]
    exact he.symm
  have hu : r ≤ 1 := by
    have hh := h.observation_time hj hy
    change p.S ≤ 1 at hh
    rw [hs] at hh
    nlinarith only [hh,sq_nonneg (r-1)]
  have ht : 0 < r^2/32 := by positivity
  have hh := hr'.2.2 h hj hy
  have hn : r⁻¹^2 ≤ Real.exp A^6 := by rw [inv_pow,he];exact hh.start
  have h₁ : C*r⁻¹^4 ≤ Real.exp A^13 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)
      (Real.exp_pos _).le).trans_eq (by ring)
  have h₂ : C*r⁻¹^2 ≤ Real.exp A^7 :=
    (mul_le_mul ha hn (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
  have hf (x) := Shot.markedSource_eq p (hQ := h.cube) rfl hs
    (ht:=ht) (by rw [hs]) x
  have hm :=
    let b := p.medium h.cube z rfl hs
    let hb : Decay.Prepared b.U r heatCost := h.prior_prepared hj hy hr hs z
    h₀ hr hu hπ ht rfl h.cube b hb
  have hq : 6 ≤ Real.exp A := by linarith only [hh.large]
  have hG : ‖p.G z‖ ≤ Real.exp A :=
    (p.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hj hy) q.beta.le).trans hβ)
  have he' : p.S⁻¹ ≤ Real.exp A^6 := by rw [hs,he];exact hh.start
  have hp : ‖Shot.markedSource p x‖ ≤ Real.exp A^13 := by
    rw [hf]
    exact (hm x).1.trans h₁
  refine ⟨?_,Shot.graph_scale p z hq hG (hh.bare z) he' hp,?_⟩
  · change ‖p.G z (Shot.markedSource p x)‖ ≤ _
    rw [hf]
    exact (hm x).2.1.trans (h₂.trans (pow_le_pow_right₀ (by linarith only [hq]) (by decide)))
  change ∃ u : D₀, Screen.Supported u _ ∧ ‖p.G z (Shot.markedSource p x)-(u:H)‖ ≤ _
  rw [hf,show γ/512*A^2 = γ*(A^2/512) by ring]
  obtain ⟨u,ht',hx⟩ := (hm x).2.2 (A^2/512) (by positivity)
  exact ⟨u,ht',hx.trans (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
