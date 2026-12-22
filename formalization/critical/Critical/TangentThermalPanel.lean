import Critical.TangentThermalDecay
import Critical.TangentFlowGuardBoard
import Critical.TangentFlowPulseStill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "τ₀" => s.grid.logPoint (j+1)

structure MarkedPanel (hj : j < s.grid.k) (γ : ℝ) : Prop where
  size : ∀ x : UnitTorus, ‖Shot.markedSource (h.contact hj.le (s.grid.arc_right j)) x‖ ≤ Real.exp A^13
  bounded : ∀ z x, let p := h.contact hj.le (s.grid.arc_right j)
    ‖p.G z (Shot.markedSource p x)‖ ≤ Real.exp A^7
  tail : ∀ z x, let p := h.contact hj.le (s.grid.arc_right j)
    ∃ u : UnitTorusDomain, Screen.Supported u (testing (A^2*Real.sqrt (s.grid.t (j+1))) x) ∧
      ‖p.G z (Shot.markedSource p x) - (u:H)‖ ≤ Real.exp A^7*Real.exp (-(γ*A^2))

theorem marked_panel (q : Plan β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), Board.ReadySwitch s →
      2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 → h.MarkedPanel hj γ := by
  obtain ⟨C,γ,hC,hγ,h₀⟩ := Alarm.marked_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)]
    with A ha Ω _ _ P W φ B m s w h j hj hr' hπ
  let r := Real.sqrt (s.grid.t (j+1))
  let p := h.contact hj.le (s.grid.arc_right j)
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have he : r^2 = s.grid.t (j+1) := Real.sq_sqrt (s.grid.pos _).le
  have he' : radiusTime (s.grid.logPoint (j+1)) = r^2 := by
    rw [radiusTime,Mesh.logPoint,min_eq_left hj,Real.exp_log hr]
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hj)
  have hs : p.S = r^2 := by
    change time (-(s.grid.logPoint (j+1))) = r^2
    rw [time,neg_neg]
    exact he'
  have ht : 0 < r^2/32 := by positivity
  have hn : r⁻¹^2 ≤ Real.exp A^6 := by
    rw [inv_pow,← he']
    exact (hr'.2.2 h hj.le (s.grid.arc_right j)).start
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
    let hb : Decay.Prepared b.U r heatCost :=
      h.face_decay hj z hr ((s.grid.step _ hj).1.trans_eq he.symm)
    h₀ hr hu hπ ht rfl h.cube b hb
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
    obtain ⟨u,hu,hx⟩ := (hm z x).2.2 (A^2) (sq_nonneg _)
    exact ⟨u,hu,hx.trans (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

