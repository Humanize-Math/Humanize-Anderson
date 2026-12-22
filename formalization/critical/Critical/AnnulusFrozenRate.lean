import Critical.AnnulusFrozenLayer
import Critical.TransitCloudSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open scoped ContinuousMap
def frozenNode (j : ℕ) :=
  m.rawTest s.grid (decisionMatrix) ⌊A⌋₊ j (h.frozenStage j)

def frozenOutput (j : ℕ) (z : ℕ → Ω) :=
  (h.frozenNode j).F (restore W z)

def frozenVector (j : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => Local.reading (decisionMatrix) (h.frozenLayer j z) (s.grid.t (j+1))
    (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)

def frozenVectorRate (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
    (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => Local.derivative (decisionMatrix) (h.frozenLayer j z) (s.grid.t (j+1)) (δ₀)
    (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
    (Screen.form (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype))

def frozenOutputRate (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator) (x : UnitTorus) :=
  fderiv ℝ (first m.H) (score (h.frozenVector j z x))
    (fderiv ℝ score (h.frozenVector j z x) (h.frozenVectorRate j z v D x))

def frozenRate (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator) :=
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let η := m.input W s.grid ⌊A⌋₊ j (restore W z)
  activateRate η (m.d.spread hr (h.frozenOutput j z)) (m.d.spread hr (h.frozenOutputRate j z v D))

theorem frozenMask_eq (j : ℕ) (z : ℕ → Ω) :
    h.frozenMask j z = activate (m.input W s.grid ⌊A⌋₊ j (restore W z))
      (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) ((h.frozenNode j).F (restore W z))) := by
  rw [frozenNode,← Frozen.fixed_choice]
  ext x
  exact congrArg (fun t => ψ (t + j₀ (m.input W s.grid ⌊A⌋₊ j (restore W z) x)))
    (m.d.spread_eq (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (m.test s.grid (decisionMatrix) ⌊A⌋₊ j (h.frozenStage j)) (restore W z) x).symm



variable (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)

theorem frozen_inactive (x : UnitTorus) (hx : h.frozenMask j z x = 0) :
    h.frozenRate j z v D x = 0 := by
  let a := (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.frozenOutput j z)) x +
    Shield.j₀ (m.input W s.grid ⌊A⌋₊ j (restore W z) x)
  have he : ψ a = 0 := by
    rw [h.frozenMask_eq] at hx
    exact hx
  have hm : IsLocalMin ψ a :=
    .of_forall fun y => he.le.trans (ψ_range y).1
  change fderiv ℝ ψ a _ = 0
  rw [hm.fderiv_eq_zero,ContinuousLinearMap.zero_apply]

end Gauge.Room
end Critical.Shield.Method.Vary
