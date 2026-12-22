import PaperAlignment.VaryEndpointWitness
import PaperAlignment.VaryEndpointVerified

/-! Every limit of actual terminal laws with verified dyadic records
has a non-Gaussian real quadratic test. No measurability of the
choice of records is required. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Modes Readout Shield Shield.Method ShortTest
open scoped FixedMass
local instance endpointCubicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000


open Method.Vary.MatrixStart

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {α B J A : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}

def Certified (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : LocalPlan (α/2)) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (B J A : ℝ) : Prop :=
  ∀ ν : Law, (∀ᶠ j in atTop, ∃ w : Record.Box,
    Allowed W φ m B J A (scale j) (w.point j 2 (by norm_num)) ∧
    dist (lawHomeo.symm ν) (coarse φ W j w) ≤ Real.exp (-(α/2)*scale j)) →
      NonGaussian testLaw ν

theorem certify [StandardBorelSpace Ω] [Nonempty Ω]
    {J' A' H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange} (hα : 0 < α)
    (hd : d.s.β ≤ 10*s.δ) (hB : 0 < B) (g : Alarm.Family m)
    (hu : SurveyRange W φ m 2 B J (Half.Domain W φ m 2 B J A) r e)
    (hh : SurveyBounds W φ m (2+1) B (Half.Domain W φ m 2 B J A) H)
    (hc : Spatial.ScarceAt W φ m 2 B J' A') (hj : J ≤ J') (ha' : A ≤ A')
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) 2, Available W φ d s m p B) :
    Certified φ W d s m B J A := by
  intro ν hν
  classical
  let z := fun j => if h : ∃ w : Record.Box,
      Allowed W φ m B J A (scale j) (w.point j 2 (by norm_num)) ∧
      dist (lawHomeo.symm ν) (coarse φ W j w) ≤ Real.exp (-(α/2)*scale j)
    then h.choose else Record.Box.origin
  have hz : ∀ᶠ j in atTop,
      Allowed W φ m B J A (scale j) ((z j).point j 2 (by norm_num)) ∧
      dist (lawHomeo.symm ν) (coarse φ W j (z j)) ≤ Real.exp (-(α/2)*scale j) := by
    filter_upwards [hν] with j hj
    rw [show z j = hj.choose from dif_pos hj]
    exact hj.choose_spec
  let q := dyadicArray α z
  have hs : q.OnDyadic φ W d B s m J A :=
    hz.mono fun _ h _ _ => h.1.2.2
  have hv : ∀ᶠ j in atTop, ∀ i a, RecordValid d s (q.Mark i a j) :=
    hz.mono fun _ h _ _ => ⟨h.1.1,h.1.2.1⟩
  exact dyadic_nonGaussian hα
    (hs.expansion hd hB g hu hh hc hj ha' ht hv (fun _ _ _ => trivial))
    (hz.mono fun _ h => h.2)

theorem Certified.cluster {D : ℝ} {k : ℕ} {ν : Law}
    {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ}
    (h : Certified φ W d s m B J A) (ha : 0 < α)
    (hl : Tendsto (fun n => (x n).i.last) atTop atTop)
    (hv : ∀ᶠ n in atTop, Verified φ W m B J A D α k (x n) (c n))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) :
    NonGaussian testLaw ν := by
  apply h
  have he := (scale_exp_tendsto (half_pos ha)).const_mul D
  rw [mul_zero] at he
  have ht := (lawHomeo.symm.continuous.tendsto ν).comp hν
  filter_upwards [eventually_ge_atTop k,he.eventually (ge_mem_nhds (half_pos zero_lt_one))]
    with j hj hj'
  let r := Real.exp (-(α/2)*scale j)
  obtain ⟨n,hn,hs,hh⟩ := (hv.and ((hl.eventually (eventually_gt_atTop j)).and
    (Metric.tendsto_nhds.mp ht _ (half_pos (Real.exp_pos (-(α/2)*scale j)))))).exists
  obtain ⟨w,hw,hd⟩ := hn j hj hs
  refine ⟨w,hw,?_⟩
  have hu : D*Real.exp (-α*scale j) ≤ (1/2)*r := by
    have hr : 0 < r := Real.exp_pos _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hj' hr.le)
    unfold r
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  refine (dist_triangle _ (lawHomeo.symm ((x n).law φ W (c n))) _).trans ?_
  rw [dist_comm]
  change dist (lawHomeo.symm ((x n).law φ W (c n))) (lawHomeo.symm ν) < r/2 at hh
  change _ ≤ r
  linarith only [hh,hd,hu]

end Critical.Trajectory.Chart
