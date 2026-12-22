import Critical.ContactSignCosts
import Critical.ContactScalarVariance
import Critical.ContactHeatPoint
import Critical.ContactArcMoments

/-! Uniform constants for the interior comparison. The threshold is
paid by the covariance coefficient. The fourth moment only enters
the fixed error constant. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

structure Rates where
  L : ℝ
  large : 1 ≤ L

namespace Rates
variable (r : Rates)

def c (_ : Rates) := (1/4:ℝ)

theorem pos : 0 < r.c := by unfold c; norm_num

theorem upper : r.c ≤ 1/4 := le_rfl

def K := max 1 (4*(fourthCost ((2*r.L)^2) r.c * greenCost r.c + 1))

theorem one_le_K : 1 ≤ r.K := le_max_left _ _

def height (φ : UnitTorusMollifier) (β J : ℝ) :=
  max (J+(φ.exists_initialNoiseTest_scale.choose^2+J)/β + 1) (2*(4+2*r.L*greenCost r.c))

theorem start (φ : UnitTorusMollifier) (β J : ℝ) {g : ℝ} (hg : 0 < g) :
    (J+(φ.exists_initialNoiseTest_scale.choose^2+J)/β)*g^2 < r.height φ β J * g^2 :=
  mul_lt_mul_of_pos_right (lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)) (by positivity)

theorem reserve (φ : UnitTorusMollifier) (β J g : ℝ) :
    2*(4+2*r.L*greenCost r.c)*g^2 ≤ r.height φ β J * g^2 :=
  mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end Rates

theorem mean_reserve (A : ℝ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, (A*g^2 + g^2) + g^(31/16:ℝ) ≤ g^(15/8:ℝ) := by
  have hp {s : ℝ} (hs : 0 < s) : Tendsto (fun g : ℝ => g^s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun g : ℝ => g^s) :=
      continuous_id.rpow_const (fun _ => Or.inr hs.le)
    simpa only [ContinuousWithinAt, Real.zero_rpow hs.ne'] using hc.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)
  have he := ((hp (by norm_num : (0:ℝ) < 1/8)).const_mul (A+1)).add
    (hp (by norm_num : (0:ℝ) < 1/16))
  rw [mul_zero,zero_add] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),self_mem_nhdsWithin] with g h hg
  change 0 < g at hg
  change (A+1)*g^(1/8:ℝ)+g^(1/16:ℝ) ≤ 1 at h
  have hu := mul_le_of_le_one_left (by positivity : 0 ≤ g^(15/8:ℝ)) h
  rw [add_mul,mul_assoc,← Real.rpow_add hg,← Real.rpow_add hg,
    show (1/8:ℝ)+15/8 = 2 by norm_num,show (1/16:ℝ)+15/8 = 31/16 by norm_num,
    Real.rpow_two,add_mul,one_mul] at hu
  exact hu

variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

structure OriginBounds (r : Rates) (g : ℝ) : Prop where
  mean : y.meanDeficit Q ≤ g^(31/16:ℝ)
  variance : ProbabilityTheory.variance (Shield.Alarm.Kernel.constant y.field) (Q : Measure Ω) ≤
    r.L*g^2
  loss : pairDeficit Q (y.originDensity Q r.upper) ≤ r.L*g^2*y.S^2
  reduced : y.ReducedPoint Q r.upper g

variable {Q}

theorem origin_moments {U : ℝ} (hU : 0 ≤ U) (r : Rates) (A : ℝ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {δ : ℝ} (y : Contact Ω δ) (b : Source Q y.d y.S),
      y.a = matrixHeat b.G b.cube → Covariant Q y.unsmoothed →
      2*(4+2*r.L*greenCost r.c)*g^2 ≤ A*g^2 →
      |(y.mean Q 0 0).re| ≤ A*g^2 + g^2 → y.Rapid U → y.OriginBounds Q r g →
      connectedPrice Q (y.originDensity Q r.upper) ≤ g^(63/16:ℝ)*y.S^6 →
      Nonempty (y.ArcMoments Q b g r.K (A*g^2)) := by
  filter_upwards [mean_reserve A,mean_charges,point_payment (Q := Q) hU,self_mem_nhdsWithin]
    with g hs hy hd hg
  change 0 < g at hg
  intro δ y b ha h hp hh hr hv hconn
  obtain ⟨he⟩ := hd y b r.one_le_K h hr (y.quarter_point Q b ha h hv.reduced)
  have hl := r.large
  have hu : 1 ≤ (2*r.L)^2 := one_le_pow₀ (by linarith)
  refine ⟨⟨mean_checks (hy r.K r.one_le_K)
    ((y.mean_cost Q b ha h).trans ((add_le_add hh hv.mean).trans hs)),
    r.c,r.pos,r.upper,2*r.L,(2*r.L)^2,by linarith,hu,le_rfl,le_max_right _ _,hp,?_,?_,he⟩⟩
  · refine (y.pair_cost Q b r.upper ha h).trans ?_
    rw [y.scalar_variance_eq Q]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv.variance (sq_nonneg _)) hv.loss).trans_eq
      (by ring)
  · rw [y.origin_fourth_eq Q b r.upper h,mul_assoc ((2*r.L)^2)]
    exact hconn.trans (le_mul_of_one_le_left (by positivity) hu)

end Critical.Trajectory.FirstContact.Contact
