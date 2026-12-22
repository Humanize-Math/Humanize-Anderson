import Critical.TransitArcWaveAverage
import Critical.TransitArcFourthSafe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcWaveLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β

open Alarm.Mass.Force
variable {U γ : ℝ}





def MassResponse (a : c₀) (y : ℝ) (k : Grid 4) :=
  modeResponse a (torusOperatorMode 1 k) (Meter.refSum (RealAxis.HeatSymbol.time (-y)) 0 k)

def ColumnRange (P : ProbabilityMeasure Ω) (a : c₀) (y H L c : ℝ) : Prop :=
  c ∈ Icc 0 H ∧ ∀ k, lowProbe k →
    Integrable (fun z => |‖MassResponse a y k z‖^2 - c|) (supply P) ∧
      (∫ z, |‖MassResponse a y k z‖^2 - c| ∂supply P) ≤ L

theorem Shot.column_law (p : s.Shot y) (hw : s.Room w)
    (hM : M = -w.1) (hl : A ≤ M)
    {a : c₀} (hs : Solution (s.rolling M w.2.1) (s.grid.firstFace y) y a)
    (k : Grid 4) (c : ℝ) :
    IdentDistrib (fun z => |‖p.fixedColumn hw k z‖^2 - c|)
      (fun z => |‖MassResponse a y k z‖^2 - c|) ν₀ (supply P) := by
  subst M
  have ht : RealAxis.HeatSymbol.time (-y) = radiusTime y := p.scan_time hw
  unfold MassResponse
  rw [ht]
  have hm : Measurable (Meter.marked (torusOperatorMode 1 k) (Meter.refSum (radiusTime y) 0 k)) :=
    measurable_const.smul ((show Measurable (fun R : UnitTorusOperator => R)
      from measurable_id).apply_continuousLinearMap _)
  exact (hw.fixed_distribution p.bound p.arc hl hs).comp
    (((hm.norm.pow_const 2).sub (measurable_const (a:=c))).abs)

open Shot
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem column_safe (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J) :
    ∀ᶠ M in atTop, ∀ {s : Gauge W φ m B M} {x : State} {y L : ℝ},
      Trajectory.Body.Safe β J M x → s.Shot y → -M/100 ≤ y → y ≤ -3 → M ≤ L →
      ∀ a : c₀, Solution (s.sample x) (s.grid.firstFace y) y a →
      Screen.Near a.a β ∧ FourthBound (supply P) (switchModes a y 0) (L^108) ∧
        ∃ c, ColumnRange P a y (columnCeiling β) (columnError β M y) c := by
  filter_upwards [fourth_safe hg hj,wave_average W φ m B]
    with M hf hm s x y L hx p hy ht hl a hs
  obtain ⟨hw,h₁⟩ := hf (w:=(-M,x,0)) (neg_neg M).symm le_rfl
    (Nat.lt_floor_add_one M).le hx p hy ht hl
  have ha : Solution (s.rolling M x) (s.grid.firstFace y) y a := by
    rwa [s.rolling_at_base]
  obtain ⟨hn,hd⟩ := p.rolling_law hw (neg_neg M).symm le_rfl ha
  have hh := hm p hw (neg_neg M).symm.le hy ht
  refine ⟨hn,h₁.transfer (hd 0),_,(hh 0 (.inl rfl)).1,?_⟩
  intro k hk
  have hd' := p.column_law hw (neg_neg M).symm le_rfl ha k (∫ b, p.outputSquare hw b ∂ν₀)
  exact ⟨hd'.integrable_iff.mp (hh k hk).2.1,hd'.integral_eq.symm.le.trans (hh k hk).2.2⟩

end Gauge
end Critical.Shield.Method.Vary
