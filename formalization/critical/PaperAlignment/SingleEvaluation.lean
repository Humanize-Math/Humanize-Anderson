import PaperAlignment.SinglePair

/-! Part II, §19. The mass statistic is exponentially close in absolute
mean to the physical terminal entry on the given coupling. -/
noncomputable section
namespace Critical.Readout.Absolute
open PAM4D FixedMass MeasureTheory Filter Topology Finset
open scoped FixedMass
set_option maxHeartbeats 550000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

theorem split {F G : Ω → ℝ} {bad : Set Ω} {r c : ℝ}
    (hf : Integrable F μ) (hg : Integrable G μ) (hb : MeasurableSet bad) (hr : 0 ≤ r)
    (hgood : ∀ ω ∉ bad, |F ω-G ω| ≤ r) (hbad : ∀ ω ∈ bad, |F ω-G ω| ≤ c) :
    err μ F G ≤ r + μ.real bad*c := by
  have hh := split_expectation (μ := μ) (F := fun x => |F x - G x|) (G := fun _ => 0)
    (hf.sub hg).abs (integrable_const _) hb hr
    (c := c) (fun x hx => by simpa using hgood x hx)
    (fun x hx => by simpa using hbad x hx)
  rw [integral_zero,sub_zero] at hh
  exact (le_abs_self _).trans hh

variable {p : Data} {law : Law} {record ε : ℝ} (q : Evaluation Ω p law record ε)

def observed (j : ℕ) (ω : Ω) := sample p.r p.e (p.D j) (p.X (q.kernel ω))
def massSample (ω : Ω) := -(p.b^(1/4:ℝ)) * (p.K⁻¹)^2 * (corner q.pair ω - p.K)

theorem integrable_observed (j) (hj : j ∈ range p.n) :
    Integrable (observed q (j+1)) (q.ν : Measure Ω) :=
  (integrable_const p.sampleBound).mono'
    (((p.sample_cont j hj).measurable.comp q.measurable).aestronglyMeasurable)
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact p.sample_bound j hj _)

theorem integrable_original (j) (hj : j ∈ range p.n) :
    Integrable (line p q.Z (j+1)) (q.ν : Measure Ω) :=
  (integrable_const q.V).mono' (q.entry_meas j hj).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact (entry_le p.unit _).trans (q.Z_bound j hj _))

theorem integrable_corner : Integrable (corner q.pair) (q.ν : Measure Ω) :=
  integrable_line q.pair.final (Nat.zero_le _)

theorem integrable_mass : Integrable (massSample q) (q.ν : Measure Ω) :=
  ((integrable_corner q).sub (integrable_const _)).const_mul _

theorem observed_error :
    err (q.ν : Measure Ω) (extendGrid p.n (observed q)) (extendGrid p.n (line p q.Z)) ≤
      weightSum p.n * (p.sampleLip * q.δ + (q.ν : Measure Ω).real q.bad * (p.sampleBound + q.V)) := by
  have hm : 0 ≤ p.sampleLip := by unfold Data.sampleLip; positivity
  apply compare (integrable_observed q) (integrable_original q)
  intro j hj
  refine split (integrable_observed q j hj) (integrable_original q j hj)
    q.bad_meas (mul_nonneg hm q.δpos) ?_ ?_
  · intro ω hω
    obtain ⟨R,hR,hr,hclose⟩ := q.good ω hω
    have hs := sample_on_inverse p.r hR (q.inverse j hj ω) (q.perturb j hj ω)
      (Ring.mul_inverse_cancel _ (p.W_unit j hj)) (Ring.inverse_mul_cancel _ (p.W_unit j hj))
      ((p.nodes hr).unit j hj) p.Pself p.heat
    unfold observed line
    rw [← hs]
    exact (p.sample_lip j hj _ hr).trans (mul_le_mul_of_nonneg_left hclose hm)
  · intro ω _
    exact (abs_sub _ _).trans (add_le_add (p.sample_bound j hj _)
      ((entry_le p.unit _).trans (q.Z_bound j hj _)))

theorem absolute_accuracy (h : Linked q.pair) :
    err (q.ν : Measure Ω) (p.read ∘ q.kernel) (massSample q) ≤ ε := by
  let c := -(p.b^(1/4:ℝ)) * (p.K⁻¹)^2
  let G := fun ω => c * (extendGrid p.n (line p q.Z) ω - p.K)
  have hi : Integrable G (q.ν : Measure Ω) :=
    ((integrable_grid (integrable_original q)).sub (integrable_const _)).const_mul _
  have hf : Integrable (p.read ∘ q.kernel) (q.ν : Measure Ω) :=
    ((integrable_grid (integrable_observed q)).sub (integrable_const p.K)).const_mul c
  refine le_trans (triangle hf hi (integrable_mass q) ?_ ?_) q.budget
  · rw [show p.read ∘ q.kernel = fun ω => c * (extendGrid p.n (observed q) ω - p.K) from rfl]
    unfold G
    rw [affine]
    exact mul_le_mul_of_nonneg_left (observed_error q) (abs_nonneg _)
  · unfold G massSample
    rw [affine]
    unfold c
    rw [abs_mul,abs_of_nonneg (sq_nonneg (p.K⁻¹)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (corner_transfer q.pair h) (abs_nonneg _)

end Critical.Readout.Absolute
