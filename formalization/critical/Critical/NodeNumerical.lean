import Critical.Bounded
import Critical.SamplingRecord
import Critical.SamplingEndpoints

/-! The two numerical tests at recorded points and the activation
hypothesis can be restricted to the same moving sequence. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)

def Genuine (i : Cutoff) (a : ℝ) (j : ℕ) :=
  q.valid i ((q.plan i).base+i.width*a) j

def Mark (i : Cutoff) (a : ℝ) (j : ℕ) := q.point j (q.testPoint i a j)

theorem genuine (hc : q.Continuation φ (Seed.copy W 0) u)
    (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ)
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto a atTop (𝓝 x)) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j := by
  let R := |x|+1
  have hr : 0 < R := by unfold R; positivity
  have h : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  let D := q.model φ (Seed.copy W 0)
  filter_upwards [hc.path.control.path hr] with j hj
  filter_upwards [hi.eventually hj,h,(D.diverges.comp hi).eventually (eventually_gt_atTop j)]
    with n hn hb hl
  exact (hn (a n) hb j (Finset.mem_Ico.mpr ⟨le_rfl,hl⟩)).1

theorem numerical (hs : q.SinglePath u) (ha : q.Alarms φ W u B s m)
    {i : ℕ → Cutoff} {a : ℕ → ℝ} {x : ℝ}
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto a atTop (𝓝 x))
    (hl : Tendsto (fun n => (i n).last) atTop atTop) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
      RecordValid d s (q.Mark (i n) (a n) j) ∧
      RecordBound W φ d s m (q.Mark (i n) (a n) j) B := by
  let R := |x|+1
  have hr : 0 < R := by unfold R; positivity
  have hd : 0 < 10*s.δ/256 := by have := s.pos; positivity
  have hb : 0 < 2*d.s.β/1000 := by have := d.positive; positivity
  have h : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [hs.near hr hd,hs.defect hr hb,ha.recorded R hr] with j h₁ h₂ h₃
  filter_upwards [hi.eventually h₁,hi.eventually h₂,hi.eventually h₃,h,
    hl.eventually (eventually_gt_atTop j)] with n hm hc he hn ht
  intro hv
  have hk : j ∈ Finset.Ico j (i n).last := Finset.mem_Ico.mpr ⟨le_rfl,ht⟩
  exact ⟨⟨hm _ hn j hk,hc _ hn j hk⟩,he _ hn j hk hv⟩

end Critical.Trajectory.Chart
