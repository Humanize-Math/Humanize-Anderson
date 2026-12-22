import Critical.ShortRunChart
import Critical.JointClusterPaths

/-! A single schedule and insertion rule give the two kinds of
observation. The estimates on the mass lines are stated before the
energy reduction. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method ShortTest
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)


def TestedPaths : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ),
    q.AlarmLimits φ W u s m B ∧ q.ClusterPaths φ W u d B s m mesh align ∧
      q.SpatialTests φ W u d B s m mesh

variable {q φ W u d}

theorem TestedPaths.measured (h : q.TestedPaths φ W u d) :
    q.MeasuredPaths φ W u d := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,ha,hr,_⟩,hb⟩
  exact ⟨s,m,mesh,align,ha,(hr.rows hb ha.basis.normalized).moments hb ha.basis.normalized⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem TestedPaths.expansion (h : q.TestedPaths φ W u d) (hp : 63 ≤ d.power)
    (hc : q.Continuation φ (Seed.copy W 0) u) (hT : TalentiSharpSobolev4) :
    q.ExpansionTests φ (Seed.copy W 0) u := by
  obtain ⟨B,⟨s,m,mesh,align,ha,hr,ht⟩,hb⟩ :=
    (h.and_eventually (Method.available W φ d q.hL hp)).exists
  exact ht.expansion hc hr.single ha hT (hb s m ha.basis)

end Critical.Trajectory.Chart
