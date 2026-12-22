import Critical.TransitHold

/-! A test at one physical mass segment. The two endpoints are
compared with the local means, before multiplying by the short
radius weight. At a common vertex the right error is identically zero. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitLineInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)
  (scope : Alarm.Course (Space Ω) m → Prop)
  (align : ℕ → Record.Box → Record.Box → ℝ)

def LineTest {N : ℝ} (p : Record.Point N q.L) (x : ℝ) (j : ℕ)
    (b z : Record.Box) (ρ S a : ℝ) (f : ℕ) : Prop :=
  let mesh := q.radialChoice d B s
  let F := q.physicalMean φ W d B s m mesh j p.i p.G
  let ε := Real.exp (-(8*(2*q.massRate))*S)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
      (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
    q.OffMass φ W d B s m mesh p j hr hn scope x ρ S a f) ∧
  |q.localMean φ W d B s m j b - F x| ≤ ε ∧
  |q.localMean φ W d B s m j z - F p.c| ≤ ε

variable {φ W q d B s m scope align} {j k : ℕ} {a C S ρ : ℝ} {f : ℕ} {p z : ℕ → Record.Box}

theorem LineTest.cross
    (h : q.LineTest φ W d B s m scope (q.point k (z k)) (align k (p k) (z k)) j
      (p j) (z j) ρ S a f)
    (hp : q.ExactAt φ W d B s m j (p j)) (hz : q.ExactAt φ W d B s m j (z j))
    (hc : 1 ≤ C) (hn : 1 ≤ S) :
    q.OffCross φ W d B s m (q.radialChoice d B s) scope align p z k j ρ C S q.massRate a f := by
  obtain ⟨hl,ha,hb⟩ := h
  unfold ExactAt at hp hz
  refine ⟨hl,Secant.single_switch hc hn ?_,Secant.single_switch hc hn ?_⟩
  · rw [hp]
    exact ha
  rw [hz]
  exact hb

theorem line_self {v b : Record.Box} {x : ℝ}
    (h : ∀ (hr : Nonempty (Seed.Mesh s.setup (scale j)
        (Seed.micro (q.L+1) B (q.point j v).i)))
        (hn : 0 < (⌊(q.point j v).i.length⌋₊:ℝ)),
      q.OffMass φ W d B s m (q.radialChoice d B s) (q.point j v) j hr hn scope x ρ S a f)
    (he : |q.localMean φ W d B s m j b -
      q.physicalMean φ W d B s m (q.radialChoice d B s) j (q.point j v).i (q.point j v).G x| ≤
        Real.exp (-(8*(2*q.massRate))*S)) :
    q.LineTest φ W d B s m scope (q.point j v) x j b v ρ S a f := by
  refine ⟨h,he,?_⟩
  simp only [localMean,sub_self,abs_zero]
  exact (Real.exp_pos _).le

end Critical.Trajectory.Chart
