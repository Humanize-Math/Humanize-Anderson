import Critical.AlarmBridgeFinish
import Critical.JointInput

/-! The two masses use the same original field and tape. The paired
decision law is preserved when the zero Gaussian mode is put back. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 255000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

open scoped ContinuousMap
local instance alarmBridgeTapeBorelMeasure : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance alarmBridgeTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def row (c : ℝ) (k : ℕ) :=
  m.decisionAt W φ b.p.i b.r B b.p.kinetic (Readout.reference b.p) b.start.good.2.1.1 c k

def mask (c : ℝ) (k : ℕ) := b.row c k ∘ restore W

theorem row_measurable (c : ℝ) (k : ℕ) : Measurable (b.row c k) :=
  m.decisionAt_measurable W φ b.p.i b.r b.start.good.2.1.1 (Along.cube b.p) c k

theorem mask_measurable (c : ℝ) (k : ℕ) : Measurable (b.mask c k) :=
  (b.row_measurable c k).comp (restore_measurable W)

def stagedRow (c : ℝ) (k : ℕ) :=
  let f := m.replay b.r (Readout.reference b.p) k ⌊b.p.i.length⌋₊
  (f.paint b.r b.start.good.2.1.1 (Method.base b.p.i B c b.p.kinetic k)).m k

theorem stagedRow_measurable (c : ℝ) (k : ℕ) : Measurable (b.stagedRow c k) :=
  ((m.replay b.r (Readout.reference b.p) k ⌊b.p.i.length⌋₊).paint b.r b.start.good.2.1.1
    (Method.base b.p.i B c b.p.kinetic k)).meas k

theorem stagedRow_eq (c : ℝ) (k : ℕ) (u : Space Ω) :
    b.stagedRow c k (m.data W φ b.p.i b.r k u) = b.row c k u := by
  let a := Readout.reference b.p
  let n : ℝ := ⌊b.p.i.length⌋₊
  let hn : 0 < n := b.start.good.2.1.1
  let z := m.data W φ b.p.i b.r k u
  let d := m.startAt b.p.i b.r B c b.p.kinetic a hn k k
  let f := m.prior W b.r a hn (original W φ b.p.i B c b.p.kinetic) k
  have he : d.A z = f.A u := m.same_start W φ b.p.i b.r B c b.p.kinetic a hn k k le_rfl u
  have hh : (m.test b.r a n k d).F z = (m.test b.r a n k f).F u := by
    funext y
    simp only [test,Frozen.guarded,Probes.run,he]
  unfold stagedRow row decisionAt
  rw [Rule.equation,Rule.equation]
  ext y
  change ψ ((m.test b.r a n k d).smooth m.d _ z y +
    j₀ (jitter b.r k n k (m.data W φ b.p.i b.r k u) y)) =
    ψ ((m.test b.r a n k f).smooth m.d _ u y + j₀ (m.input W b.r n k u y))
  rw [m.jitter_data W φ b.p.i b.r k le_rfl,Choice.smooth,Choice.smooth]
  simp only [hh]

theorem mask_probability (c v : ℝ) (k : ℕ) (y : UnitTorus) (E : Set (ℝ × ℝ))
    (hE : MeasurableSet E) :
    (Seed.product P : Measure (ℕ → Ω)).real {z | (b.mask c k z y,b.mask v k z y) ∈ E} =
      (supply P).real {z | (b.row c k z y,b.row v k z y) ∈ E} := by
  let F (z : Tape k) := (b.stagedRow c k z y,b.stagedRow v k z y)
  let d := m.data W φ b.p.i b.r k
  have hm (t : ℝ) : Measurable (fun z => b.stagedRow t k z y) :=
    (continuous_eval_const y).measurable.comp (b.stagedRow_measurable t k)
  have he : MeasurableSet (F ⁻¹' E) := ((hm c).prodMk (hm v)) hE
  have hd : Measurable d := m.data_measurable W φ b.p.i b.r k
  have hl := congrArg (fun μ : Measure (Tape k) => μ (F ⁻¹' E)) (m.restore_law W φ b.p.i b.r k)
  dsimp only at hl
  rw [Measure.map_apply (hd.comp (restore_measurable W)) he,Measure.map_apply hd he] at hl
  have hz : d ⁻¹' (F ⁻¹' E) = {z | (b.row c k z y,b.row v k z y) ∈ E} := by
    ext z
    simp only [mem_preimage,F,d,b.stagedRow_eq,mem_setOf_eq]
  rw [Set.preimage_comp,hz] at hl
  exact congrArg ENNReal.toReal hl

end MassRay
end Critical.Shield.Method.Vary
