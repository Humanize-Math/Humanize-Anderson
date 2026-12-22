import Critical.TangentDuoShield

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoFocusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoFocusSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoFocusBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



variable {F c₀ : ℝ}
local notation "η₁" => (1/100000000 : ℝ)

/-- Only nearby physical point costs remain. The high temperature factor in
the tests is always the fixed one used in the original direction window. -/
def TerminalInner (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (S : Set (ℕ → Ω)) (V : Ends → (ℕ → Ω) → ℂ) (N c F s H R₀ : ℝ) : Prop :=
  ∀ p : Ends, dist p.1 p.2 ≤ R₀ →
    Capped ((ν₀).restrict S) 4 (V p) (Cubic.Warm.reach N*H/s^3/4) ∧
    InnerWindow W S (V p) p N (η₁) c F s (Cubic.Warm.reach N*H/s^3/2) R₀

theorem terminal_focused (hd : DecisionJets W φ m B) (k : ℕ) (X : Column)
    (hw : A ≤ -w.1) (hi : i < s.grid.k) (hh : (level) k ≤ i)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A)
    (ht : t ∈ s.grid.arc i) (hscale : h.RingScale hi.le ht γ L)
    (hL : 1 ≤ L) (hdep : 20*m.dependency ≤ 163850*L)
    (hγ : 54000+2*c ≤ γ) (hH : 0 ≤ H)
    (hv : ‖v‖ ≤ Real.exp (c*A)*H)
    (htj : Capped ν₀ 128 (h.correctedJet ((b.terminalMotion k X).response i) a i v)
      (2*Real.exp (c*A)*H)) (hn : 1 ≤ N) (ha : N ≤ A)
    (hinner : TerminalInner W (h.safe i)
      (h.terminalLive hi.le ht v ((b.terminalMotion k X).response i) a)
      N c₀ F (radiusTime t) H (163850*L*A*Real.exp t)) :
    TerminalRead h hi.le ht v ((b.terminalMotion k X).response i) a N c₀ F H := by
  intro p
  have ht₀ : radiusTime t ≤ 1 := by
    have hu := h.observation_time hi.le ht
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  obtain ⟨he,hp⟩ := terminal_tariff (c:=c₀) (F:=F) hn ha (Alarm.Mass.pos t) ht₀ hH
  have hpos : 0 < L*A*Real.exp t := hscale.positive
  have hdist (hp : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t)) :
      dist p.1 p.2 ≤ 163850*L*A*Real.exp t := by linarith only [hp,hpos]
  refine ⟨?_,?_,?_⟩
  · by_cases hnear : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t)
    · exact (hinner p (hdist hnear)).1
    exact (b.terminal_outer k X hi ht hscale hγ hH hv htj p (lt_of_not_ge hnear)).mono
      (div_le_div_of_nonneg_right he (by norm_num))
  · intro R hR hx'
    by_cases hnear : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t)
    · exact (hinner p (hdist hnear)).2.long R hR
        (by linarith only [hnear,hpos,hx']) hx'
    refine (b.terminal_outer k X hi ht hscale hγ hH hv htj p
      (lt_of_not_ge hnear)).mono (le_trans ?_ (hp R))
    exact div_le_self (mul_nonneg (Real.exp_pos _).le hH) (by norm_num)
  · intro R hR
    by_cases hnear : dist p.1 p.2 ≤ 32769*(L*A*Real.exp t) ∧ R < 163850*L*A*Real.exp t
    · exact (hinner p (hdist hnear.1)).2.diagonal R hR hnear.2
    refine (b.terminal_linear hd k X hw hi hh hφ hm ht hscale hL hdep hγ hH hv htj p
      (R:=R) ?_).mono (div_le_div_of_nonneg_right (hp R) (by norm_num))
    intro h₁
    have h₃ := le_of_not_gt (fun h' => hnear ⟨h₁,h'⟩)
    linarith only [h₃]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
