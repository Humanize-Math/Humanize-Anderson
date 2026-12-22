import Critical.ClockDiagonalWave
import Critical.ClockDiagonalJet

/-! The operator underlying the measured scalar is the screened inverse on the same tape. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

include h in
theorem room_small : ‖(kinetic w.2.1)‖ < 1/8 := h.principal.trans_lt (by linarith only [q.short])

theorem mode_symbol : (c₀).a.ω = matrixSymbol (G w.2.1) := by
  have he : h.data.G = G w.2.1 := (values _ _ h.inside).2.2
  rw [← he]
  rfl

theorem mode_frame :
    Secure (c₀).b t₀ (kinetic w.2.1) (t₀/β) ∧ Meter.Frame (c₀).b (kinetic w.2.1) ∧
      Frozen.field (c₀).b y w.2.1 = (c₀).field := by
  have hd := frozen_data (c₀) (room_small h).le (p.mode_symbol h)
  have he : arcPotential (c₀).a (c₀).b (-(c₀).s) = (c₀).field := funext (c₀).arc_field
  rw [he] at hd
  change Secure (c₀).b (radiusTime (- -y)) (kinetic w.2.1) (radiusTime (- -y)/β) ∧
    Meter.Frame (c₀).b (kinetic w.2.1) ∧ Frozen.field (c₀).b (- -y) w.2.1 = _ at hd
  rw [neg_neg] at hd
  exact hd

theorem mode_screen : screen t₀ (kinetic w.2.1) = (c₀).a.L (c₀).s := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [screen,harmonics_repr (shift_sum (Mass.pos y) (room_small h).le),
    RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,p.mode_symbol h,
    show RealAxis.HeatSymbol.time (c₀).s = t₀ by
      change Real.exp (- -y)^2 = _
      rw [neg_neg]
      rfl]
  rfl

theorem mode_solve (k : Grid 4) (z : ℕ → Ω) :
    addBounded ((c₀).b.A z) (screen t₀ (kinetic w.2.1)) (p.modeState h k z) = e k := by
  rw [p.mode_screen h]
  exact ((c₀).inverse z).apply_inverse _

theorem mode_read (k : Grid 4) (z : ℕ → Ω) :
    p.observedMode k w z = ordinary (c₀).b t₀ (kinetic w.2.1) k z := by
  obtain ⟨hs,hf,he⟩ := p.mode_frame h
  rw [p.mode_eq k h,Frozen.read hs hf,he]

def fixedMode (v : Input) (k : Grid 4) (u : ℝ) (z : ℕ → Ω) :=
  ordinary (c₀).b t₀ ((kinetic w.2.1) + u • kinetic v.2.1) k z

theorem fixed_zero (v : Input) (k : Grid 4) (z : ℕ → Ω) :
    p.fixedMode h v k 0 z = p.observedMode k w z := by
  rw [fixedMode,zero_smul,add_zero,p.mode_read h]

theorem fixed_deriv (v : Input) (k : Grid 4) (z : ℕ → Ω) :
    HasDerivAt (fun u => p.fixedMode h v k u z)
      (Frozen.move (G w.2.1) (G (w.2.1+v.2.1)-G w.2.1) y ((c₀).field z) k) 0 := by
  obtain ⟨hs,hf,he⟩ := p.mode_frame h
  have ht := Frozen.entry_derivative hs hf (room_small h) v.2.1 k z
  rw [he] at ht
  exact ht

end Shot
end Gauge
end Critical.Shield.Method.Vary
