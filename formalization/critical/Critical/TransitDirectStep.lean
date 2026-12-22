import Critical.TransitSlope

/-! The two-radii estimate can be supplied directly on the real
line. Its constant is fixed independently of the cost of the resets. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (u : ℝ)

def DirectSteps (R : ℝ) : Prop :=
  ∃ C : ℝ, 7 ≤ C ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, (q.plan i).Ready →
      ∀ b : ℝ, |b| ≤ R →
        let x := (q.plan i).base + i.width*b
        x ∈ Set.Ioo (q.plan i).I.1 (q.plan i).I.2 →
        q.valid i x i.last ∧ ∀ l, j ≤ l → l < i.last →
          q.valid i x (l+1) → |q.measuredShift i b (l+1)| ≤ 2*R+1 →
          q.valid i x l ∧
          q.ReturnLines φ W d B s m i x l 7 ∧
          RealAxis.Resets φ (Seed.copy W 0) (q.vertex φ (Seed.copy W 0) i x l)
            (q.vertex φ (Seed.copy W 0) i x (l+1)) (scale l) C q.rate

end Critical.Trajectory.Chart
