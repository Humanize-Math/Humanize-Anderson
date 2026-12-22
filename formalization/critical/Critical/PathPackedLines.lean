import Critical.PathScope
import Critical.JointPackedPaths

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

def PackedOriginal (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (J f : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let F := q.physicalMean φ W d B s m mesh (j+1) i 1
  (∀ (hi : Record.Corridor i.length i) (hx : |x| ≤ q.L*Real.exp (2*i.length))
      (hr : Nonempty (Seed.Mesh s.setup (scale (j+1)) (Seed.micro (q.L+1) B i)))
      (hn : 0 < (⌊i.length⌋₊:ℝ)),
    q.PackedMass φ W d B s m mesh (q.terminalPoint i x hi hx) (j+1) hr hn scope
      (q.plan i).base q.η (scale j) a J f) ∧
  Secant.Held (F (q.plan i).base) (q.unscaled d (j+1) (p (j+1))) C (scale j) (2*q.massRate) ∧
  Secant.Held (F x) (q.unscaled d (j+1) (z (j+1))) C (scale j) (2*q.massRate)

def PackedAdjacent (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (J f : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  |q.trackMass align i x (j+1)| ≤ q.L*Real.exp (2*scale (j+1)) ∧
  q.PackedCross φ W d B s m mesh scope align p z (j+1) j q.η C (scale j) q.massRate a J f ∧
  q.PackedCross φ W d B s m mesh scope align p z (j+1) (j+1) q.η C (scale j) q.massRate a J f ∧
  (j+1 = i.last → q.PackedOriginal φ W d B s m mesh scope i x j C a J f)

variable {q φ W d B s m mesh scope align} {i : Cutoff} {x C a T : ℝ} {j J f : ℕ}

theorem PackedAdjacent.scoped (h : q.PackedAdjacent φ W d B s m mesh scope align i x j C a J f)
    (hu : q.Recovery φ W d B s m scope J f (scale j))
    (hv : q.Recovery φ W d B s m scope J f (scale (j+1)))
    (hs : 1 ≤ scale j) (hl : j < i.last) :
    q.ScopedAdjacent φ W d B s m mesh scope align i x j C a J := by
  have hp := zero_lt_one.trans_le hs
  have hm := scale_mono (Nat.le_succ j)
  have ht := hs.trans hm
  refine ⟨h.1,q.packed_cross φ W d B s m mesh scope align _ _ (j+1) j
      hu hp le_rfl ht h.2.1,
    q.packed_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hv hp hm ht h.2.2.1,?_⟩
  intro eq
  have hi := hs.trans ((scale_mono hl.le).trans (dyadic_of_lt hl).1)
  have he := h.2.2.2 eq
  refine ⟨?_,he.2⟩
  intro hr hx hr' hn
  exact q.packed_mass φ W d B s m mesh scope (q.terminalPoint i x hr hx)
    (j+1) hr' hn hv hp hm hi (he.1 hr hx hr' hn)

end Critical.Trajectory.Chart
