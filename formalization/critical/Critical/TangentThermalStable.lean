import Critical.TangentThermalPort
import Critical.TangentThermalPanel
import Critical.TangentThermalBudget
import Critical.TangentFlowSpacePairSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalStableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {h} {γ : ℝ} {hj : j ≤ s.grid.k} {hy : y ∈ s.grid.arc j}
variable {i : ℕ} (hi : i ≤ s.grid.k) {u : ℝ} (hu : u ∈ s.grid.arc i)
local notation "p₀" => h.contact hi hu
local notation "p₁" => h.contact hj hy
local notation "Ends" => UnitTorus × UnitTorus

theorem Port.stable (p : h.Port hj hy γ) (hr : Board.ReadySwitch s)
    (hb : 1/β ≤ Real.exp A) (hil : i ≤ j) (hf : Strip (s:=s) i j)
    (v : State) (D E U : (ℕ → Ω) → Op) (z : ℕ → Ω)
    (hs : U z = Shot.sandwich (p₀) z v (D z))
    (x : Ends) (hx : h.Quiet j 1 x.1 z) (hy' : h.Quiet j 1 x.2 z)
    (he : ∀ f : UnitTorusDomain, Screen.Supported f (testing (saved (s:=s) j) x.2) →
      (E z-D z) (f:H) = 0) :
    let a := (p₁)
    let b := (p₀)
    ‖-⟪a.G z (Shot.markedSource a x.1),Shot.markedLeg a z v (E z) (Shot.markedSource a x.2)⟫_ℂ -
      ((b.base^2:ℝ):ℂ)*⟪Shot.cooled a b x.1 z,U z (Shot.cooled a b x.2 z)⟫_ℂ‖ ≤
      385*Real.exp A^37*Real.exp (-(γ*A^2))*(‖kinetic v‖ + (‖E z‖+‖D z‖)) := by
  intro a b
  have ha := hr.2.2 h hj hy
  have hb' := hr.2.2 h hi hu
  have hr' : ‖b.G z‖ ≤ Real.exp A :=
    (b.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hi hu) q.beta.le).trans hb)
  have ht : a.S⁻¹ ≤ Real.exp A^6 := by
    change (time (-y))⁻¹ ≤ _
    rw [time,neg_neg]
    exact ha.start
  have ht' : b.S⁻¹ ≤ Real.exp A^6 := by
    change (time (-u))⁻¹ ≤ _
    rw [time,neg_neg]
    exact hb'.start
  have h₁ (x : UnitTorus) (hq : h.Quiet j 1 x z) :
      ‖Shot.markDiff a b x z‖ ≤ 2*Real.exp A^14*Real.exp (-(γ*A^2)) := by
    obtain ⟨f,hu',hv⟩ := p.tail z x
    let V := a.b.V z-b.b.V z
    have hh : V (f:H) = 0 := saved_field hil hf hq hu'
    have hV : ‖V‖ ≤ Real.exp A^7+Real.exp A^7 :=
      (norm_sub_le _ _).trans (add_le_add (ha.bare z) (hb'.bare z))
    have hg := V.le_of_opNorm_le hV (a.G z (Shot.markedSource a x) - (f:H))
    rw [map_sub,hh,sub_zero] at hg
    exact hg.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring))
  refine Shot.barrier a b z v D E U hs x (a.principal.trans b.principal.symm)
    (Real.one_le_exp_iff.mpr s.pos.le) (Real.exp_pos _).le hr' (ha.bare z) (hb'.bare z)
    ht ht' p.size (p.bounded z) (h₁ _ hx) (h₁ _ hy') ?_
  obtain ⟨f,hu',hv⟩ := p.tail z x.2
  have hg := (E z-D z).le_of_opNorm_le (norm_sub_le _ _)
    (a.G z (Shot.markedSource a x.2) - (f:H))
  rw [map_sub,he f hu',sub_zero] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left hv (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
