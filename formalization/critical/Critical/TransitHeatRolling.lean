import Critical.TransitHeatCommon
import Critical.RollingThrough

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatRollingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {M : ℝ} {g : Gauge W φ m B M}

theorem matching_start (s : Gauge W φ m B A) (g : Gauge W φ m B M)
    (hf : ⌊M⌋₊ = ⌊A⌋₊) : s.startTime = g.startTime := by
  rw [startTime,startTime,micro,micro,record_length,record_length,hf]

theorem Room.aligned (h : s.Room w) (g : Gauge W φ m B (-w.1))
    (hf : ⌊-w.1⌋₊ = ⌊A⌋₊) : g.Room w := by
  refine ⟨h.lo,by linarith,h.inside,h.principal,?_⟩
  rw [← matching_start s g hf]
  exact h.clip

private theorem matching_phase {t u n n' : ℝ} (r : Mesh q.setup A t)
    (p : Mesh q.setup M u) (hn : 0 < n) (hn' : 0 < n')
    (a : RealAxis.HeatSymbol) (d : Sample (Space Ω))
    (he : t = u) (hh : n = n') (ht : ∀ l ≤ j, r.t l = p.t l) :
    VaryMass.phase r hn (m.rule W r a n) d j = VaryMass.phase p hn' (m.rule W p a n') d j := by
  subst u n'
  exact Sync.phases hn a d W m ht

theorem Room.aligned_phase (h : s.Room w) (h' : g.Room w)
    (hf : ⌊M⌋₊ = ⌊A⌋₊) (ht : ∀ l ≤ j, s.grid.t l = g.grid.t l) :
    h.stage j = h'.stage j := by
  exact matching_phase (m := m) (W := W) s.grid g.grid s.rolling_good.2.1.1
    g.rolling_good.2.1.1 h.symbol h.source (matching_start s g hf)
    (congrArg (Nat.cast : ℕ → ℝ) hf.symm) ht

private theorem matching_decision {t u n n' : ℝ} (ht : 0 < t) (hu : 0 < u)
    (a : RealAxis.HeatSymbol) {b b' : Sample (Space Ω)}
    (he : t = u) (hf : n = n') (hb : b = b') :
    Sync.decision W m a j ht n b = Sync.decision W m a j hu n' b' := by
  subst u n' b'
  rfl

theorem Room.aligned_mask (h : s.Room w) (h' : g.Room w)
    (hf : ⌊M⌋₊ = ⌊A⌋₊) (ht : ∀ l ≤ j+1, s.grid.t l = g.grid.t l)
    (z : ℕ → Ω) : h.mask j z = h'.mask j z := by
  have he := h.aligned_phase (j := j) h' hf (fun l hl => ht l (Nat.le_succ_of_le hl))
  exact congrFun (matching_decision (W := W) (m := m) (j := j)
    (s.grid.pos _) (g.grid.pos _) h.symbol (ht _ le_rfl)
    (congrArg (Nat.cast : ℕ → ℝ) hf.symm) he) (restore W z)


end Gauge
end Critical.Shield.Method.Vary
