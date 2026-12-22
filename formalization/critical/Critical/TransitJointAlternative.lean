import Critical.TransitJointSelect
import Critical.FastModes
import Critical.JointPairs

/-! A direct comparison can be supplied on each prescribed bounded
window after the individual paths have been constructed. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitJointAlternativeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


variable {J A : ℝ}



def JointAt (u U σ : ℝ) (b : PairDirections) : Prop :=
    ∃ A δ ρ κ c : ℝ, 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧ c ≤ σ ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ U → |a'| ≤ U →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.HeldPairStep φ W b p z j A δ ρ κ c σ


def JointAlternative (mesh : q.RadialChoice d B s)
    (scope : Alarm.Course (Space Ω) m → Prop)
    (align : ℕ → Record.Box → Record.Box → ℝ) (J H u U σ : ℝ) : Prop :=
  (∀ V, 0 < V → q.OffModes φ W d B s m mesh scope align u V σ) ∨
  (q.SinglePath u → q.JointAt φ (Seed.copy W 0) u U σ
    (q.physicalDirections φ W d B s m mesh (q.dualAlign φ W d B s m J H)))

end Critical.Trajectory.Chart
