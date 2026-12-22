import Critical.AnnulusFrozenFault

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


private theorem contact_ext {c d : Contact (ℕ → Ω) β}
    (hs : c.s = d.s) (hb : c.b = d.b) (ha : c.a = d.a) : c = d := by
  cases c
  cases d
  simp only at hs hb ha
  subst_vars
  rfl

theorem contact_sensor (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    h.contact hj hy = h.frozenContact hj hy :=
  contact_ext rfl (congrArg (restrictSample (restore_measurable W)) (h.stage_eq hj)) rfl

theorem layer_sensor (hj : j ≤ s.grid.k) (z : ℕ → Ω) :
    h.layer j z = h.frozenLayer j z := by
  rw [layer,h.stage_eq hj,frozenLayer]

theorem output_sensor (hj : j < s.grid.k) (z : ℕ → Ω) :
    h.output j z = h.frozenOutput j z := by
  rw [h.output_eq hj z,h.stage_eq hj.le]
  rfl

theorem mask_sensor (hj : j < s.grid.k) (z : ℕ → Ω) :
    h.mask j z = h.frozenMask j z := by
  rw [h.mask_eq, h.frozenMask_eq]
  have he := h.output_sensor hj z
  unfold output frozenOutput at he
  rw [he]

theorem vector_sensor (hj : j < s.grid.k) (z : ℕ → Ω) (x : UnitTorus) :
    h.vector j z x = h.frozenVector j z x := by
  unfold vector value frozenVector
  rw [h.layer_sensor hj.le]

theorem vectorRate_sensor (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input)
    (D : UnitTorusOperator) (x : UnitTorus) :
    h.vectorRate j z v D x = h.frozenVectorRate j z v D x := by
  unfold vectorRate slope frozenVectorRate
  rw [h.layer_sensor hj.le]

theorem rate_sensor (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator) :
    h.maskRate j z v D = h.frozenRate j z v D := by
  have he : h.outputRate j z v D = h.frozenOutputRate j z v D := by
    funext x
    rw [outputRate,h.vector_sensor hj,h.vectorRate_sensor hj]
    rfl
  unfold maskRate frozenRate
  rw [h.output_sensor hj,he]

theorem failure_sensor (hj : j < s.grid.k) (z : Space Ω) (x : UnitTorus) :
    h.failure j z x ↔ h.frozenFailure j z x := by
  unfold failure frozenFailure
  rw [h.stage_eq hj.le]

end Gauge.Room
end Critical.Shield.Method.Vary
