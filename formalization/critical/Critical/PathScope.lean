import Critical.PathContinuation
import Critical.JointScopedPaths

/-! The two recorded lines, the terminal segment and the lines in
the two-sample comparison can all use one class of physical courses.
Only a membership test is needed at an interior mass. -/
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
  (mesh : q.RadialChoice d B s)
  (scope : Alarm.Course (Space Ω) m → Prop)
  (align : ℕ → Record.Box → Record.Box → ℝ)

def ScopedOriginal (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (J : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let F := q.physicalMean φ W d B s m mesh (j+1) i 1
  (∀ (hi : Record.Corridor i.length i) (hx : |x| ≤ q.L*Real.exp (2*i.length))
      (hr : Nonempty (Seed.Mesh s.setup (scale (j+1)) (Seed.micro (q.L+1) B i)))
      (hn : 0 < (⌊i.length⌋₊:ℝ)),
    q.ScopedMass φ W d B s m mesh (q.terminalPoint i x hi hx) (j+1) hr hn scope
      (q.plan i).base q.η (scale j) a J) ∧
  Secant.Held (F (q.plan i).base) (q.unscaled d (j+1) (p (j+1))) C (scale j) (2*q.massRate) ∧
  Secant.Held (F x) (q.unscaled d (j+1) (z (j+1))) C (scale j) (2*q.massRate)

def ScopedAdjacent (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (J : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  |q.trackMass align i x (j+1)| ≤ q.L*Real.exp (2*scale (j+1)) ∧
  q.ScopedCross φ W d B s m mesh scope align p z (j+1) j q.η C (scale j) q.massRate a J ∧
  q.ScopedCross φ W d B s m mesh scope align p z (j+1) (j+1) q.η C (scale j) q.massRate a J ∧
  (j+1 = i.last → q.ScopedOriginal φ W d B s m mesh scope i x j C a J)

variable {q φ W d B s m mesh scope align} {i : Cutoff} {x C a T : ℝ} {j J : ℕ}

theorem ScopedOriginal.samples (h : q.ScopedOriginal φ W d B s m mesh scope i x j C a J)
    (hu : q.UniformAlarms φ W d B s m scope T) (ht : T ≤ i.length) :
    q.OriginalSamples φ W d B s m mesh i x j C a J := by
  intro hi hx
  refine ⟨?_,h.2⟩
  intro hr hn
  obtain ⟨D,U,hD,hU,hm,hA⟩ := h.1 hi hx hr hn
  exact ⟨D,U,hD,hU,fun c hc => ⟨hu _ _ _ _ _ ht (hm c hc).1,(hm c hc).2⟩,hA⟩

theorem ScopedAdjacent.samples (h : q.ScopedAdjacent φ W d B s m mesh scope align i x j C a J)
    (hu : q.UniformAlarms φ W d B s m scope T) (ht : T ≤ scale j) (hl : j < i.last) :
    q.AdjacentSamples φ W d B s m mesh align i x j C a J := by
  have hh := ht.trans (scale_mono (Nat.le_succ j))
  have hi := ht.trans ((scale_mono hl.le).trans (dyadic_of_lt hl).1)
  exact ⟨h.1,q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) j hu hh h.2.1,
    q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hu hh h.2.2.1,
    fun eq => (h.2.2.2 eq).samples hu hi⟩

end Critical.Trajectory.Chart
