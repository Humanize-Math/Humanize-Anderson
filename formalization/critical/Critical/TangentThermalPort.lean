import Critical.TangentThermalVeil
import Critical.TangentThermalPanel
import Critical.TangentThermalBudget
import Critical.TangentFlowSpacePairSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPortInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source


variable {γ : ℝ} {hj : j ≤ s.grid.k} {hy : y ∈ s.grid.arc j}

structure Port (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (γ : ℝ) : Prop where
  size : ∀ x : UnitTorus, ‖Shot.markedSource (h.contact hj hy) x‖ ≤ Real.exp A^13
  bounded : ∀ z x, let p := h.contact hj hy
    ‖p.G z (Shot.markedSource p x)‖ ≤ Real.exp A^7
  tail : ∀ z x, let p := h.contact hj hy
    ∃ u : UnitTorusDomain, Screen.Supported u (testing (saved (s:=s) j) x) ∧
      ‖p.G z (Shot.markedSource p x) - (u:H)‖ ≤ Real.exp A^7*Real.exp (-(γ*A^2))

theorem open_port (q : Plan β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j), Board.ReadySwitch s →
      Alarm.Thermal.Slender y → h.Port hj hy γ := by
  obtain ⟨C,γ,hC,hγ,h₀⟩ := Alarm.marked_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨γ/2,by positivity,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)]
    with A ha Ω _ _ P W φ B m s w h j hj y hy hr' hπ
  let r := Real.exp y
  let p := h.contact hj hy
  have hr : 0 < r := Real.exp_pos _
  have hs : p.S = r^2 := by
    change time (-y) = r^2
    rw [time,neg_neg]
  have ht : 0 < r^2/32 := by positivity
  have hn : r⁻¹^2 ≤ Real.exp A^6 := by
    rw [inv_pow]
    exact (hr'.2.2 h hj hy).start
  have h₁ : C*r⁻¹^4 ≤ Real.exp A^13 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)
      (Real.exp_pos _).le).trans_eq (by ring)
  have h₂ : C*r⁻¹^2 ≤ Real.exp A^7 :=
    (mul_le_mul ha hn (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
  have hf (x) := Shot.markedSource_eq p (hQ := h.cube) rfl hs
    (ht:=ht) (by rw [hs]) x
  have hm (z : ℕ → Ω) :=
    let b := p.medium h.cube z rfl hs
    let hb : Decay.Prepared b.U r heatCost := h.prior_prepared hj hy hr hs z
    h₀ hr hπ.1 hπ.2 ht rfl h.cube b hb
  constructor
  · intro x
    rw [hf]
    exact (hm (fun _ => Classical.arbitrary Ω) x).1.trans h₁
  · intro z x p'
    dsimp only [p']
    rw [hf]
    exact (hm z x).2.1.trans h₂
  · intro z x p'
    dsimp only [p']
    rw [hf]
    obtain ⟨u,hu,hx⟩ := (hm z x).2.2 (A^2/2) (by positivity)
    have h₃ : r^2 ≤ 4*s.grid.t j :=
      hs.symm.le.trans ((s.grid.onArc hj hy).after.trans (mul_le_mul_of_nonneg_right
        (by linarith only [q.setup.small]) (s.grid.pos _).le))
    have h₄ : A^2/2*r ≤ saved (s:=s) j := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt (by positivity) (s.grid.pos _).le |>.mpr
        (by nlinarith only [h₃])) (sq_nonneg _)
    refine ⟨u,?_,hx.trans (mul_le_mul h₂ ?_ (Real.exp_pos _).le (by positivity))⟩
    · filter_upwards [hu] with z hz
      exact fun he => hz fun hv => he ((Metric.closedBall_subset_closedBall h₄) hv)
    · exact le_of_eq (congrArg Real.exp (by ring))

end Room
end Gauge
end Critical.Shield.Method.Vary
