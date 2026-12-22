import Critical.TransitLockedGauge
import Critical.AnnulusFrozenEnergy
import Critical.MeterMatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLockedContactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


variable {M L y : ℝ} {x : State}
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open Classical in
def lockedMeter (s : Gauge W φ m B A) (M : ℝ) (x : State) (y : ℝ) : ℝ :=
  if h : 0 < M then phaseAt W (s.lockedFixed h x) (s.grid.firstFace y) y else 0

def lockedView (s : Gauge W φ m B A) (y : ℝ) (w : Input) :=
  s.lockedMeter (-w.1) w.2.1 y

private theorem identical {τ τ' : ℝ} {n n' : ℝ}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (hn : 0 < n) (hn' : 0 < n') (a : RealAxis.HeatSymbol) (d : Sample (Space Ω))
    (he : τ = τ') (hnn : n = n') (ht : ∀ l ≤ j, r.t l = p.t l) :
    VaryMass.phase r hn (Locked.rule W m r a n) d j = VaryMass.phase p hn' (Locked.rule W m p a n') d j := by
  subst τ' n'
  exact Sync.rawPhases hn (Locked.symbol q.setup a) d W m ht

theorem locked_fixed_sync (s : Gauge W φ m B A) (g : Gauge W φ m B M) (he : ⌊A⌋₊ = ⌊M⌋₊)
    (h : 0 < L) (x : State) :
    Sync (s.lockedFixed h x) (g.lockedFixed h x) := by
  have ht : s.startTime = g.startTime := by
    rw [startTime,startTime,micro,micro,record_length,record_length,he]
  refine ⟨rfl,ht,rfl,fun j hj => ?_⟩
  let p := record h x
  exact identical W m s.grid g.grid s.rolling_good.2.1.1 g.rolling_good.2.1.1 (Readout.reference p)
    (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic) ht (congrArg Nat.cast he) (j := j) hj

theorem locked_same_view (s : Gauge W φ m B A) (g : Gauge W φ m B M) (he : ⌊A⌋₊ = ⌊M⌋₊)
    (p : s.Shot y) (r : g.Shot y) : s.lockedView y = g.lockedView y := by
  funext u
  rw [lockedView,lockedView,lockedMeter,lockedMeter]
  by_cases hh : 0 < -u.1
  · rw [dif_pos hh,dif_pos hh]
    have hf : Face (g.lockedFixed hh u.2.1) y (g.grid.firstFace y) := ⟨r.bound,r.arc⟩
    exact (Sync.first_read (s.locked_fixed_sync g he hh u.2.1) W hf
      (p.arc.2.trans (s.grid.log_terminal _))).2
  rw [dif_neg hh,dif_neg hh]


namespace Room
variable (h : s.Room w)

theorem locked_stage (j : ℕ) :
    (s.lockedFixed h.pos w.2.1).pre j = h.frozenStage j := by
  change (((m.rawRule W s.grid (Frozen.pick (hd₀) q.setup.small h.symbol) ⌊A⌋₊).flow
    s.grid s.rolling_good.2.1.1 h.source).layer h.source j).start = _
  rw [h.frozen_pick,← Frozen.fixed_rule_eq W m s.grid]
  rfl

theorem locked_rolling (hl : A ≤ -w.1) (j : ℕ) :
    (s.lockedRolling (-w.1) w.2.1).pre j = h.frozenStage j := by
  rw [← s.locked_fixed_rolling hl]
  exact h.locked_stage j

theorem locked_sample (he : -w.1 = A) (j : ℕ) :
    (s.lockedSample w.2.1).pre j = h.frozenStage j := by
  have hh := h.locked_rolling he.ge j
  rwa [he,s.locked_rolling_at_base] at hh

theorem locked_read (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    phaseAt W (s.lockedFixed h.pos w.2.1) j y =
      (h.frozenContact hj hy).physicalMean (Seed.product P : Measure (ℕ → Ω)) := by
  unfold phaseAt
  rw [h.locked_stage]
  exact (Realizes.mean (W := W) (d := Readout.reference h.data)
    (b := h.frozenStage j) (y := y) (β := β) (w := h.frozenContact hj hy)
    ⟨rfl,rfl,rfl⟩).symm

theorem locked_view_eq (hy : y ∈ s.grid.arc (s.grid.firstFace y))
    (hj : s.grid.firstFace y ≤ s.grid.k) :
    s.lockedView y w =
      (h.frozenContact hj hy).physicalMean (Seed.product P : Measure (ℕ → Ω)) := by
  rw [lockedView,lockedMeter,dif_pos h.pos]
  exact h.locked_read hj hy

end Room

end Gauge
end Critical.Shield.Method.Vary
