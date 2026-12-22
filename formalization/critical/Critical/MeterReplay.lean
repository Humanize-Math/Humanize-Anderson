import Critical.MeterActivity
import Critical.LocalUpperPhysical

/-! Replay for the moving sample on a fixed grid. The bounded part
is measurable in operator norm, even though the space of all
bounded operators need not be separable. -/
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

namespace Room
variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def play (j k : ℕ) :=
  m.startAt h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j k

def deck (j : ℕ) := m.data W φ h.data.i s.grid j

theorem deck_measurable (j : ℕ) : Measurable (h.deck j) :=
  m.data_measurable W φ h.data.i s.grid j

theorem play_eq (j : ℕ) (z : Space Ω) : (h.play j j).A (h.deck j z) = (h.stage j).A z :=
  m.same_start W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1
    j j le_rfl z

theorem play_measurable (j k : ℕ) : StronglyMeasurable (h.play j k).V := by
  let f := m.replay s.grid h.symbol j (⌊A⌋₊:ℝ)
  let d := base h.data.i B h.data.c h.data.kinetic j
  let hn := s.rolling_good.2.1.1
  induction k with
  | zero =>
    letI : BorelSpace FieldSample := ⟨rfl⟩
    exact (Seed.continuous_potential B h.data.i.strength h.data.i.ε (h.data.c-1)).neg.comp_stronglyMeasurable
      (measurable_pi_apply (0:Fin (j+2))).stronglyMeasurable
  | succ k ih =>
    let b := ((f.flow s.grid hn d).layer d k).start
    have he : (h.play j (k+1)).V = fun z => b.V z + s.update k (f.m k b z) := by
      funext z
      let T := Screen.CutHeat.operator (div_pos (s.grid.pos (k+1)) (sq_pos_of_pos hn))
        (Seed.χ_measurable (s.grid.t (k+1))) (Seed.χ_range (s.grid.t (k+1)))
      change _ = b.V z + Screen.correction q.setup.M (s.grid.t (k+1)) T
        (Screen.multiplication (f.m k b z))
      rw [← f.change s.grid hn d k z]
      rfl
    rw [he]
    exact ih.add ((s.update k).continuous.comp_stronglyMeasurable (f.meas k b).stronglyMeasurable)

theorem play_gap (hj : j < s.grid.k) (z : Tape j) :
    Screen.Lower h.symbol (Screen.form ((h.play j j).A z)) (s.grid.t (j+1)) (10*q.setup.δ) := by
  refine m.replay_gap h.data.i s.grid B h.data.c h.data.kinetic s.rolling_good.2.1.1 j
    h.cube s.width rfl h.standard s.rolling_good z ?_ _ hj
  change s.startTime*‖-initialEffectivePotential B h.data.i.strength h.data.i.ε
    (h.data.c-1) (z 0)‖ ≤ 1/8
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_left (initialEffectivePotential_norm_le (s.start 0).hb.le
    _ _ _) s.startTime_pos.le).trans ?_
  rw [data,(values h.pos w.2.1 h.inside).1,div_eq_mul_inv,← one_div,Seed.inv_sq,
    record_length,add_comm]
  exact h.clip

end Room
end Gauge
end Critical.Shield.Method.Vary
