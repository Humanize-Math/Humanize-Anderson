import Critical.TransitCourse
import Critical.TransitSpan

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitIntervalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (scope : Alarm.Course (Space Ω) m → Prop)

/-- The mass interval is an interval of parameters of the original
experiment. In particular every mesh at that horizon is covered. -/
def ProbesAlong {N : ℝ} (p : Record.Point N q.L) (l : ℕ) (D : Set ℝ) :=
  ∀ c ∈ D, RunsIn W φ scope (q.L+1) B (scale l) p.i c
    (p.i.y*Real.sqrt p.G.det/N-1) (matrixCube_of_upper p.symm p.cube)

/-- Uniform tests on the physical courses, allowing both observational
radii and a cutoff lying strictly between consecutive dyadic lengths. -/
def CourseTests (ρ S a : ℝ) (f : ℕ) :=
  ∀ b, scope b → S ≤ b.N → b.N ≤ 2*S → b.N ≤ b.i.length → b.i.length ≤ 2*b.N →
    b.Measurements P ρ S a f

variable {q φ W d B s m scope} {N x t ρ a : ℝ} {p : Record.Point N q.L} {j l f : ℕ}

theorem ProbesAlong.segment (h : q.ProbesAlong φ W d B s m scope p l (uIoo x p.c))
    (bounds : q.CourseTests (P := P) d s m scope ρ (scale j) a f)
    (hj : j ≤ l) (hl : l ≤ j+1) (h₁ : scale l ≤ N) (h₂ : N ≤ 2*scale l)
    (hx : |x| ≤ q.L*Real.exp (2*N)) :
    q.Probed φ W d B s m mesh scope p l x ρ (scale j) a f := by
  intro hr hn
  let b := q.trialCourse φ W d B s m mesh p l hr hn
  have ht (c) (hc : c ∈ uIoo x p.c) : (b c).Measurements P ρ (scale j) a f :=
    bounds (b c) (h c hc hn _) (scale_mono hj)
      (by change scale l ≤ _; rw [mul_comm,← scale_succ]; exact scale_mono hl)
      (h₁.trans p.size.length.ge) (p.size.length.le.trans h₂)
  constructor
  · intro c hc
    have hu := ht c hc
    refine ⟨h c hc,?_,q.trial_flags φ W d B s m mesh p l hr hn c f hu.localTest⟩
    have hm := (open_mass p hx (uIoo_subset_uIcc _ _ hc)).le
    have hf := hu.finalTest
    unfold Alarm.Course.fourthTail at hf
    dsimp only [b] at hf
    rw [q.trial_scale] at hf
    simp only [q.trial_plain φ W d B s m mesh p l hr hn hm]
    exact hf
  exact ae_of_all _ fun c hc => by
    have hm := (open_mass p hx (uIoo_subset_uIcc _ _ hc)).le
    rw [q.trial_anchor φ W d B s m mesh p l hr hn hm]
    have hu := (ht c hc).tangent
    unfold Alarm.Course.quarter at hu
    change |_ - (p.i.length/(d.s.β*scale l))^(1/4:ℝ)| ≤ _ at hu
    rw [p.size.length] at hu
    exact hu

theorem ProbesAlong.around (h : q.ProbesAlong φ W d B s m scope p l (Ioo (p.c-t) (p.c+t)))
    (bounds : q.CourseTests (P := P) d s m scope ρ (scale j) a f)
    (hj : j ≤ l) (hl : l ≤ j+1) (h₁ : scale l ≤ N) (h₂ : N ≤ 2*scale l)
    (ht : 0 ≤ t) (hx : |p.c|+t ≤ q.L*Real.exp (2*N)) :
    q.ProbedAround φ W d B s m mesh scope p l t ρ (scale j) a f := by
  constructor
  · refine ProbesAlong.segment mesh ?_ bounds hj hl h₁ h₂
      ((abs_sub _ _).trans (by rwa [abs_of_nonneg ht]))
    intro c hc
    rw [uIoo_of_le (sub_le_self _ ht)] at hc
    exact h c ⟨hc.1,hc.2.trans_le (le_add_of_nonneg_right ht)⟩
  refine ProbesAlong.segment mesh ?_ bounds hj hl h₁ h₂
    ((abs_add_le _ _).trans (by rwa [abs_of_nonneg ht]))
  intro c hc
  rw [uIoo_of_ge (le_add_of_nonneg_right ht)] at hc
  exact h c ⟨lt_of_le_of_lt (sub_le_self _ ht) hc.1,hc.2⟩

end Critical.Trajectory.Chart
