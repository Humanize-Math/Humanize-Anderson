import Critical.JointIdentification
import Critical.LinearHeld

/-! Transport of the physical endpoint along paths on which the recorded
coordinate is held. The speed constant can depend on the displacement
window. Only the exponential rate needs to work for every window. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)

def HeldIdentifies (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, 0 < R → ∃ K : ℝ, 1 ≤ K ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R → q.Genuine i a j →
      let p := q.Mark i a j
      ∃ (r : Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))
        (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
        Secant.Held (recordedValue W φ d s m p r hn) ((q.testPoint i a j).reading (q.M j))
          K (scale j) κ

variable {q φ W u d s m}

theorem HeldIdentifies.approx (h : q.HeldIdentifies φ W u d B s m) :
    q.ApproxIdentifies φ W u d B s m := by
  obtain ⟨κ,hκ,hw⟩ := h
  refine ⟨4*κ,2,by positivity,by norm_num,?_⟩
  intro i a x hi hx
  obtain ⟨K,hK,hh⟩ := hw (|x|+1) (by positivity)
  filter_upwards [hh,Secant.held_eventually (F := ℝ) hK hκ] with j hj ht
  filter_upwards [hi.eventually hj,hx.abs.eventually (gt_mem_nhds (lt_add_one |x|))] with n hn ha
  intro hg
  obtain ⟨r,hr,he⟩ := hn (a n) ha.le hg
  refine ⟨r,hr,?_⟩
  simpa only [Real.norm_eq_abs,two_mul] using (ht _ _ he).held

end Critical.Trajectory.Chart
