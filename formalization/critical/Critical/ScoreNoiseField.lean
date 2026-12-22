import Critical.ScoreNoiseWiener
import Critical.ScoreNoiseChain
import Critical.SeedVolume

/-!
# Spatial L² representatives of bounded scalar scores

The spatial section is taken at each individual history. The support
estimate uses a four-dimensional ball, even if it wraps around the torus.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Set TopologicalSpace Metric
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

structure Section (Z : Type*) [MeasurableSpace Z] (B : ℝ) where
  val : Z → UnitTorus → ℝ
  meas : Measurable val.uncurry
  bound : ∀ z y, |val z y| ≤ B

namespace Section
variable {Z : Type*} [MeasurableSpace Z] {B : ℝ} (f : Section Z B)

theorem mem (z : Z) : MemLp (f.val z) 2 (volume : Measure UnitTorus) := by
  refine MemLp.of_bound (f.meas.comp measurable_prodMk_left).aestronglyMeasurable B ?_
  exact .of_forall fun y => by rw [Real.norm_eq_abs]; exact f.bound z y

def vector (z : Z) : RealTorusL2 := (f.mem z).toLp (f.val z)

theorem coe (z : Z) : ⇑(f.vector z) =ᵐ[volume] f.val z := (f.mem z).coeFn_toLp

theorem square (z : Z) : ‖f.vector z‖ ^ 2 = ∫ y, (f.val z y)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coe z] with y hy
  simp [hy,pow_two]

private theorem distances (u : RealTorusL2) :
    Measurable (fun z => ‖f.vector z - u‖) := by
  have hm : Measurable (fun p : Z × UnitTorus => (f.val p.1 p.2 - u p.2)^2) :=
    (f.meas.sub ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).pow_const 2
  have hh (z) : ‖f.vector z - u‖ =
      Real.sqrt (∫ y, (f.val z y - u y)^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (f.vector z) u, f.coe z] with y he hy
    rw [he,Pi.sub_apply,hy]
    simp [pow_two]
  simp_rw [hh]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sqrt

theorem measurable : Measurable f.vector := by
  apply measurable_of_isClosed
  intro S hc
  obtain ⟨U,hU,hcount,hd⟩ := (show IsSeparable S from .of_separableSpace S).exists_countable_dense_subset
  letI : Countable U := hcount.to_subtype
  have he : f.vector ⁻¹' S =
      ⋂ n : ℕ, ⋃ u : U, {z | ‖f.vector z - u.val‖ < 1 / ((n:ℝ) + 1)} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iInter,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro hz n
      obtain ⟨u,hu,h⟩ := Metric.mem_closure_iff.mp (hd hz)
        (1 / ((n:ℝ) + 1)) (by positivity)
      rw [dist_eq_norm] at h
      exact ⟨⟨u,hu⟩,h⟩
    · intro hh
      apply hc.closure_subset_iff.mpr hU
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨u,hu⟩ := hh n
      exact ⟨u,u.property,by rw [dist_eq_norm]; exact hu.trans hn⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun u =>
    measurableSet_lt (f.distances u) measurable_const

theorem support_bound {R : ℝ} (hr : 0 < R) (hB : 0 ≤ B)
    (z : Z) (x : UnitTorus) (h : ∀ y, y ∉ ball x R → f.val z y = 0) :
    ‖f.vector z‖ ≤ B*(2*R)^2 := by
  have hi := ((f.mem z).integrable_sq)
  have hg := (integrable_const (B^2) (μ := (volume : Measure UnitTorus))).indicator
    (measurableSet_ball (x := x) (ε := R))
  apply le_of_sq_le_sq _ (by positivity)
  rw [f.square]
  refine (integral_mono hi hg (fun y => ?_)).trans ?_
  · by_cases hy : y ∈ ball x R
    · rw [indicator_of_mem hy]
      exact sq_le_sq.mpr ((f.bound z y).trans_eq (abs_of_nonneg hB).symm)
    rw [indicator_of_not_mem hy,h y hy]
    simp
  · rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Seed.ball_upper x hr) (sq_nonneg B)).trans_eq (by ring)

theorem indicator {A : Set UnitTorus} (ha : MeasurableSet A)
    (hf : volume A ≠ ⊤) (z : Z) :
    (∫ y in A, f.val z y) = ⟪indicatorConstLp 2 ha hf (1:ℝ), f.vector z⟫_ℝ := by
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae (f.coe z).symm)

variable {X : Type*} [MeasurableSpace X] {L : ℝ}

private theorem vector_integral (g : Section (X × ℝ) L) (x : X)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hi : Integrable (fun t => g.vector (x,t)) μ) :
    (fun y => ∫ t, g.val (x,t) y ∂μ) =ᵐ[volume] ⇑(∫ t, g.vector (x,t) ∂μ) := by
  have hr (ν : Measure UnitTorus) [IsFiniteMeasure ν] :
      Integrable (fun p : ℝ × UnitTorus => g.val (x,p.1) p.2) (μ.prod ν) := by
    refine (integrable_const L).mono' (g.meas.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable ?_
    exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact g.bound _ _
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (hr volume).integral_prod_right.integrableOn)
    (fun _ _ _ => ((Lp.memLp _).integrable (by norm_num)).integrableOn) ?_
  intro A hA hAf
  rw [← integral_integral_swap (f := fun t y => g.val (x,t) y) (hr (volume.restrict A))]
  simp_rw [g.indicator hA hAf.ne]
  rw [integral_inner hi,L2.inner_indicatorConstLp_one]

theorem curve {D : ℝ} (u : Section (X × ℝ) D) (g : Section (X × ℝ) L) (x : X)
    (hb : ∀ s, ‖g.vector (x,s)‖ ≤ B)
    (hc : ∀ y, IntegralCurve (fun s => u.val (x,s) y) (fun s => g.val (x,s) y)) :
    IntegralCurve (fun s => u.vector (x,s)) (fun s => g.vector (x,s)) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun s => g.vector (x,s)) volume a b := by
    constructor <;> exact ((integrable_const B).mono'
      (g.measurable.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall hb))
  have he (a b : ℝ) (hab : a ≤ b) :
      u.vector (x,b) - u.vector (x,a) = ∫ s in a..b, g.vector (x,s) := by
    rw [intervalIntegral.integral_of_le hab]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (u.vector (x,b)) (u.vector (x,a)),
      u.coe (x,b),u.coe (x,a),vector_integral g x _ (hi a b).1] with y hy hu hv ht
    rw [hy,Pi.sub_apply,hu,hv,← ht,← intervalIntegral.integral_of_le hab]
    exact (hc y).delta _ _
  refine ⟨hi,fun a b => ?_⟩
  rcases le_total a b with h|h
  · exact he a b h
  rw [intervalIntegral.integral_symm,← he b a h,neg_sub]

end Section
end Critical.ScoreNoise
