import Critical.AnnulusFrozenTape
import Critical.AnnulusFrozenEnergy
import Critical.MeterRisk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenPlayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

local instance frozenPlayMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frozenPlayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
def frozenPlay (j k : ℕ) :=
  m.startAt h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix) s.rolling_good.2.1.1 j k

theorem frozenPlay_eq (j : ℕ) (z : Space Ω) : (h.frozenPlay j j).A (h.deck j z) = (h.frozenStage j).A z :=
  m.same_start W φ h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix) s.rolling_good.2.1.1
    j j le_rfl z

theorem frozenPlay_measurable (j k : ℕ) : StronglyMeasurable (h.frozenPlay j k).V := by
  let f := m.replay s.grid (decisionMatrix) j (⌊A⌋₊:ℝ)
  let d := base h.data.i B h.data.c h.data.kinetic j
  let hn := s.rolling_good.2.1.1
  induction k with
  | zero =>
    letI : BorelSpace FieldSample := ⟨rfl⟩
    exact (Seed.continuous_potential B h.data.i.strength h.data.i.ε (h.data.c-1)).neg.comp_stronglyMeasurable
      (measurable_pi_apply (0:Fin (j+2))).stronglyMeasurable
  | succ k ih =>
    let b := ((f.flow s.grid hn d).layer d k).start
    have he : (h.frozenPlay j (k+1)).V = fun z => b.V z + s.update k (f.m k b z) := by
      funext z
      let T := Screen.CutHeat.operator (div_pos (s.grid.pos (k+1)) (sq_pos_of_pos hn))
        (Seed.χ_measurable (s.grid.t (k+1))) (Seed.χ_range (s.grid.t (k+1)))
      change _ = b.V z + Screen.correction q.setup.M (s.grid.t (k+1)) T
        (Screen.multiplication (f.m k b z))
      rw [← f.change s.grid hn d k z]
      rfl
    rw [he]
    exact ih.add ((s.update k).continuous.comp_stronglyMeasurable (f.meas k b).stronglyMeasurable)

theorem frozenPlay_gap (hj : j < s.grid.k) (z : Tape j) :
    Screen.Lower (decisionMatrix) (Screen.form ((h.frozenPlay j j).A z)) (s.grid.t (j+1)) (10*q.setup.δ) := by
  have hh := Frozen.replay_gap m s.grid h.data.i B h.data.c h.data.kinetic
    s.rolling_good.2.1.1 j h.cube s.width rfl h.standard s.rolling_good z
  dsimp only at hh
  rw [show matrixHeat h.data.G h.cube = h.symbol from rfl, h.frozen_pick] at hh
  simp only [← Frozen.fixed_start] at hh
  refine (hh ?_ j hj).2
  change s.startTime*‖-initialEffectivePotential B h.data.i.strength h.data.i.ε
    (h.data.c-1) (z 0)‖ ≤ 1/8
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_left (initialEffectivePotential_norm_le (s.start 0).hb.le
    _ _ _) s.startTime_pos.le).trans ?_
  rw [data,(values h.pos w.2.1 h.inside).1,div_eq_mul_inv,← one_div,Seed.inv_sq,
    record_length,add_comm]
  exact h.clip

end Gauge.Room
end Critical.Shield.Method.Vary

