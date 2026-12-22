import Critical.ReadoutLocal

/-!
# Readout with a controlled change of measurement scheme

The mass kept in the compact box is unchanged. At each scale we may
use a different real number for the physical terminal measurement, with
a uniform exponential error. This error is added after extrapolation.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

private theorem combine {x y z b h H : ℝ} (j : ℕ) (hH : 0 ≤ H)
    (hx : |x-y| ≤ Real.exp (-b*scale j)) (hz : |z-y| ≤ H*Real.exp (-h*scale j)) :
    |x-z| ≤ (1+H)*Real.exp (-(min b h)*scale j) := by
  have he (r : ℝ) (hr : min b h ≤ r) :
      Real.exp (-r*scale j) ≤ Real.exp (-(min b h)*scale j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (scale_pos j).le)
  rw [add_mul,one_mul]
  rw [abs_sub_comm z y] at hz
  exact (abs_sub_le x y z).trans (add_le_add (hx.trans (he b (min_le_left _ _)))
    (hz.trans (mul_le_mul_of_nonneg_left (he h (min_le_right _ _)) hH)))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

def ApproxMeasurements : Prop :=
  ∃ h H : ℝ, 0 < h ∧ 0 ≤ H ∧
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, let z := q.testPoint (i n) (a n) j
      ∃ (y : ℝ) (l : (q.point j z).Layers φ W d.C d.s.β),
        |z.reading (q.M j)-y| ≤ H*Real.exp (-h*scale j) ∧
        Nonempty (LocalReading d (q.point j z) l y)

theorem eventually_read :
    ∀ᶠ j in atTop, ∀ (z : Record.Box) (l : (q.point j z).Layers φ W d.C d.s.β)
      (y : ℝ), LocalReading d (q.point j z) l y →
      |(∫ v, (d.s.data j).read v ∂((q.point j z).law φ W : Measure Fourier))-y| ≤
        Real.exp (-d.rates.rate * scale j) := by
  filter_upwards [d.eventually_ready,q.band_parameters φ W d.limits,
    d.choice.eventually,d.activity.eventually (Ω × ℝ),d.rates.eventually (Ω × ℝ)]
    with j hr hp hn ha he
  intro z l y h
  let x := q.band φ W d.limits j z l (hp z)
  let meter : Meter d.rates j x := {
    m := h.m
    rate := le_rfl
    budget := d.budget
    size := d.size
    distance := h.run hr
    allowance := d.allowance h.gap
    matrix := fun m n => (h.matrix m n).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.gap (by norm_num)) (by norm_num))
    evolution := h.evolution }
  have ho : Observed d.activity meter y :=
    ⟨h.value,h.count.trans (le_max_left _ _),h.cells⟩
  obtain ⟨v⟩ := meter.nodes ho hn.1 hn.2 (fun p => ha p)
  exact (v.evaluation (he v.estimates)).accuracy

variable {q φ W u d}

theorem ApproxMeasurements.observable (h : q.ApproxMeasurements φ W u d) :
    Nonempty (MassObservable lawHomeo (scheme (q.model φ W) φ W u) (q.rate/2)) := by
  obtain ⟨b,H,hb,hH,hh⟩ := h
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp d.s.budget.sizes
  refine ⟨⟨fun j => if j₀ ≤ j then (d.s.data j).read else fun _ => 0,?_,?_,?_,?_⟩⟩
  · intro j
    dsimp only
    split
    · exact (d.s.data j).continuous
    · exact continuous_const
  · intro j x
    dsimp only
    split
    · rename_i hj
      exact ((d.s.data j).read_bound x).trans (hj₀ j hj).1
    · rw [abs_zero]
      exact (Real.exp_pos _).le
  · intro j x y
    dsimp only
    split
    · rename_i hj
      exact ((d.s.data j).read_lip x y).trans
        (mul_le_mul_of_nonneg_right (hj₀ j hj).2 dist_nonneg)
    · rw [sub_self,abs_zero]
      positivity
  · refine ⟨min d.rates.rate b,1+H,lt_min d.rates.rate_pos hb,by positivity,?_⟩
    intro i a x hi hx
    filter_upwards [eventually_ge_atTop j₀,q.eventually_read φ W d,hh i a x hi hx]
      with j hj hv hn
    simp only [if_pos hj]
    filter_upwards [hn] with n ht
    obtain ⟨y,l,hy,⟨h⟩⟩ := ht
    rw [← q.testPoint_law φ W u (i n) (a n) j]
    exact combine j hH (hv _ l y h) hy

end Critical.Trajectory.Chart
