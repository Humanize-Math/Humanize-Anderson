import Critical.JointLine
import Critical.JointCascade

/-! Regularity of the observed inverse through the entire clipped mask
recursion. Its mass slope is reduced to the two scalar estimates in
the marked response argument. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))

theorem massExtension_variation (i : Cutoff) (c v : ℝ) :
    |q.massExtension i c - q.massExtension i v| ≤ |c-v| := by
  unfold massExtension
  dsimp only
  rw [add_sub_add_left_eq_sub]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact abs_nonneg _
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_sub_sub_cancel_right]
    · rw [sub_self,abs_zero]
      exact abs_nonneg _

private theorem line_compare (v c : ℝ) (ω : Space Ω) (u : UnitTorusDomain) :
    let r := mesh j p.i hr
    let x := m.data W φ p.i r r.k ω
    let op := fun t => m.startAt p.i r B (q.massExtension p.i t) p.kinetic
      (Readout.reference p) hn r.k r.k
    q.lineOperator φ W d B s m mesh p j hr hn v ω u -
      q.lineOperator φ W d B s m mesh p j hr hn c ω u =
        ((op v).V x - (op c).V x) (u : UnitTorusL2) := by
  intro r x op
  have he (t : ℝ) : (op t).A x = (q.lineSample φ W d B s m mesh p j hr hn t).A ω :=
    m.same_start W φ p.i r B (q.massExtension p.i t) p.kinetic (Readout.reference p)
      hn r.k r.k le_rfl ω
  have href (t : ℝ) : (op t).ref = p.kinetic :=
    m.base_ref p.i r B (q.massExtension p.i t) p.kinetic (Readout.reference p) hn r.k r.k
  rw [lineOperator,lineOperator,← he,← he,Schedule.physicalOrigin,Schedule.physicalOrigin,
    LinearMap.add_apply,LinearMap.add_apply,add_sub_add_right_eq_sub,
    Sample.apply,Sample.apply,href,href,add_sub_add_left_eq_sub,ContinuousLinearMap.sub_apply]

theorem line_regular (hB : 0 < B)
    (fit : Fits s.setup (scale j) ⌊p.i.length⌋₊ m.width.B) (hp : Seed.Principal p.kinetic)
    (good : s.setup.Good (scale j) ⌊p.i.length⌋₊)
    (near : matrixCube p.G ((10*s.setup.δ)/256))
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ l y, ‖(m.probes w).p l y‖ ≤ 1) :
    Nonempty (Response (q.lineOperator φ W d B s m mesh p j hr hn)) := by
  let r := mesh j p.i hr
  obtain ⟨C,hC,h⟩ := m.start_variation p.i p.kinetic hn r.k r
    (matrixCube_of_upper p.symm p.cube) (add_nonneg q.hL zero_le_one) hB fit rfl hp good norms
    r.k le_rfl
  apply q.line_response φ W d B s m mesh p j hr hn hB fit hp good near hC
  intro c v ω u
  rw [q.line_compare φ W d B s m mesh p j hr hn v c ω u]
  have hw := h (q.massExtension p.i v) (q.massExtension p.i c)
    (q.massExtension_bound p.i v) (q.massExtension_bound p.i c) (m.data W φ p.i r r.k ω)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hw.trans (mul_le_mul_of_nonneg_left (q.massExtension_variation p.i v c) hC)) (norm_nonneg _)

theorem marked_slope (hB : 0 < B)
    (fit : Fits s.setup (scale j) ⌊p.i.length⌋₊ m.width.B) (hp : Seed.Principal p.kinetic)
    (good : s.setup.Good (scale j) ⌊p.i.length⌋₊)
    (near : matrixCube p.G ((10*s.setup.δ)/256))
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ l y, ‖(m.probes w).p l y‖ ≤ 1)
    {α x y : ℝ}
    (estimate : ∀ h : Response (q.lineOperator φ W d B s m mesh p j hr hn),
      h.Mark (supply P) (d.s.data j).K (d.s.β*scale j) N α x y) :
    MassSlope (q.physicalMean φ W d B s m mesh j p.i p.G) (d.s.β*scale j) N α x y := by
  obtain ⟨h⟩ := q.line_regular φ W d B s m mesh p j hr hn hB fit hp good near norms
  exact q.line_slope φ W d B s m mesh p j hr hn h (estimate h)

end Critical.Trajectory.Chart
