import PaperAlignment.ReadoutFormula
import Critical.JointApprox

/-! Retain the identity of the observable when passing from a physical
measurement at a terminal layer to the mass coordinate on the compact box. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {q : Chart} {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ} {d : LocalPlan (q.rate/2)}

/-- Both errors decay at the smaller of the two exponential rates. -/
private theorem two_errors {x y z b h H : ℝ} (j : ℕ) (hH : 0 ≤ H)
    (hx : |x-y| ≤ Real.exp (-b*scale j)) (hz : |z-y| ≤ H*Real.exp (-h*scale j)) :
    |x-z| ≤ (1+H)*Real.exp (-(min b h)*scale j) := by
  have decay (r : ℝ) (hr : min b h ≤ r) :
      Real.exp (-r*scale j) ≤ Real.exp (-(min b h)*scale j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (scale_pos j).le)
  rw [add_mul,one_mul]
  rw [abs_sub_comm z y] at hz
  exact (abs_sub_le x y z).trans (add_le_add (hx.trans (decay b (min_le_left _ _)))
    (hz.trans (mul_le_mul_of_nonneg_left (decay h (min_le_right _ _)) hH)))

/-- The witness carries the prescribed formula on the full dyadic tail. -/
theorem ApproxMeasurements.paper_observable (h : q.ApproxMeasurements φ W u d) :
    ∃ R : MassObservable lawHomeo (scheme (q.model φ W) φ W u) (q.rate/2),
      ∀ᶠ i in atTop, R.J i = paperJ d.s.n d.s.b d.s.β d.s.ι (scale i) := by
  obtain ⟨b,H,hb,hH,hh⟩ := h
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp d.s.budget.sizes
  let J := fun i => if i₀ ≤ i then (d.s.data i).read else fun _ => 0
  have tail : ∀ᶠ i in atTop, J i = (d.s.data i).read :=
    (eventually_ge_atTop i₀).mono fun _ hi => if_pos hi
  refine ⟨⟨J,?_,?_,?_,?_⟩, (tail.and d.s.eventually_paperJ).mono
    (fun _ hi => hi.1.trans hi.2)⟩
  · intro j
    unfold J
    split
    · exact (d.s.data j).continuous
    · exact continuous_const
  · intro j x
    unfold J
    split
    · rename_i hj
      exact ((d.s.data j).read_bound x).trans (hi₀ j hj).1
    · rw [abs_zero]
      exact (Real.exp_pos _).le
  · intro j x y
    unfold J
    split
    · rename_i hj
      exact ((d.s.data j).read_lip x y).trans
        (mul_le_mul_of_nonneg_right (hi₀ j hj).2 dist_nonneg)
    · rw [sub_self,abs_zero]
      positivity
  · refine ⟨min d.rates.rate b,1+H,lt_min d.rates.rate_pos hb,by positivity,?_⟩
    intro i a x hi hx
    filter_upwards [tail,q.eventually_read φ W d,hh i a x hi hx] with j hj hv hn
    rw [hj]
    filter_upwards [hn] with n ht
    obtain ⟨y,l,hy,⟨hl⟩⟩ := ht
    rw [← q.testPoint_law φ W u (i n) (a n) j]
    exact two_errors j hH (hv _ l y hl) hy

end Critical.Trajectory.Chart
