import Critical.TransitFixedProjection
import Critical.MeterSensorPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorProjectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Critical.Shield.Frozen
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

variable (h : s.Room w)

theorem face_sensor (hj : j < s.grid.k) :
    h.faceContact hj = h.frozenFace hj :=
  h.contact_sensor hj.le (s.grid.arc_right j)

/-- Input of the physical inverse after changing the reference used to
test the Dirichlet energy. -/
def sensorInput (hj : j < s.grid.k) (z : ℕ → Ω) (f : UnitTorusL2) :=
  Reference.adjusted h hj z h.frozen_above f

theorem sensor_solve (hj : j < s.grid.k) (z : ℕ → Ω) (f : UnitTorusL2) :
    Local.op (decisionMatrix) (h.layer j z) (s.grid.t (j+1))
      (Shot.lift (h.faceContact hj) z (h.sensorInput hj z f)) = f := by
  rw [h.layer_sensor hj.le, h.face_sensor hj,sensorInput,Reference.adjusted_lift]
  exact Reference.solved h hj z h.frozen_above f

def sensorInserted (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input)
    (D : UnitTorusOperator) (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => h.insertedRate hj z v D (h.sensorInput hj z ((m.probes r).p i x))

theorem sensorInserted_eq (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input)
    (D : UnitTorusOperator) (x : UnitTorus) :
    h.sensorInserted hj z v D x =
      fun i => h.frozenInserted hj z v D
        (h.sensorInput hj z ((m.probes (Real.sqrt (s.grid.t (j+1)))).p i x)) := by
  funext i
  unfold sensorInserted insertedRate
  rw [h.face_sensor hj]
  rfl

end Room

/-- Uniform projection for the decision actually used in every room.
The input changes, while the inverse in the right hand side is the
physical one. -/
theorem sensor_projection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {β : ℝ} {q : Plan β}, q.setup.δ = δ → ∀ {m : Method q.setup},
      L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), ∀ z v D x,
        ‖h.vectorRate j z v D x - h.sensorInserted hj z v D x‖ ≤
          Real.exp (-η*A)*(‖kinetic v.2.1‖+‖D‖) := by
  obtain ⟨L,hL⟩ := frozen_projection W φ hδ B hb K hη
  refine ⟨L,?_⟩
  intro β q hq m hm hp
  filter_upwards [hL hq hm hp] with A he s w h j hj z v D x
  rw [h.vectorRate_sensor hj, h.sensorInserted_eq hj, pi_norm_le_iff_of_nonempty]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact he h hj (Frozen.cube (mul_pos (by norm_num) q.setup.pos) q.setup.small)
    h.frozen_above z v D x i

end Gauge
end Critical.Shield.Method.Vary
