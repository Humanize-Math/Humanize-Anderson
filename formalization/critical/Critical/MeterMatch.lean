import Critical.MeterChoice

/-! At a common clock, grids indexed by the same integer define the
same measurement as a function of all physical variables. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

private theorem identical {τ τ' : ℝ} {n n' : ℝ}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (hn : 0 < n) (hn' : 0 < n') (a : RealAxis.HeatSymbol) (d : Sample (Space Ω))
    (he : τ = τ') (hnn : n = n') (ht : ∀ l ≤ j, r.t l = p.t l) :
    VaryMass.phase r hn (m.rule W r a n) d j = VaryMass.phase p hn' (m.rule W p a n') d j := by
  subst τ' n'
  exact Sync.phases hn a d W m ht

theorem fixed_sync (s : Gauge W φ m B A) (g : Gauge W φ m B M) (he : ⌊A⌋₊ = ⌊M⌋₊)
    (h : 0 < L) (x : State) :
    Sync (s.fixedCourse h x) (g.fixedCourse h x) := by
  have ht : s.startTime = g.startTime := by
    rw [startTime,startTime,micro,micro,record_length,record_length,he]
  refine ⟨rfl,ht,rfl,fun j hj => ?_⟩
  let p := record h x
  exact identical W m s.grid g.grid s.rolling_good.2.1.1 g.rolling_good.2.1.1 (Readout.reference p)
    (Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic) ht (congrArg Nat.cast he) (j := j) hj

theorem same_view (s : Gauge W φ m B A) (g : Gauge W φ m B M) (he : ⌊A⌋₊ = ⌊M⌋₊)
    (p : s.Shot y) (r : g.Shot y) : s.view y = g.view y := by
  funext u
  rw [view,view,meter,meter]
  by_cases hh : 0 < -u.1
  · rw [dif_pos hh,dif_pos hh]
    have hf : Face (g.fixedCourse hh u.2.1) y (g.grid.firstFace y) := ⟨r.bound,r.arc⟩
    exact (Sync.first_read (s.fixed_sync g he hh u.2.1) W hf
      (p.arc.2.trans (s.grid.log_terminal _))).2
  rw [dif_neg hh,dif_neg hh]

end Gauge
end Critical.Shield.Method.Vary
