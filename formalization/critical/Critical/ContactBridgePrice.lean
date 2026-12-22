import Critical.ContactBridgeInterpolation
import Critical.ContactOriginPrice

/-! Payment of the interior remainder from an unweighted moment
at the origin and a uniform gap estimate. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source ShortTest.ShortAt Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {U g K δ : ℝ}

def Rapid (y : Contact Ω δ) (U : ℝ) : Prop :=
  ∀ ω p, ‖y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4) ω p‖ ≤
    U/(Real.sqrt y.S)^4 * decay (Real.sqrt y.S) 16 p.1 p.2 ^ 129

def PointMoment (y : Contact Ω δ) (Q : ProbabilityMeasure Ω) (g : ℝ) : Prop :=
  ∀ x, (∫ ω, ‖y.originDensity Q (by norm_num : (0:ℝ) ≤ 1/4) ω (0,x)‖^58 ∂(Q : Measure Ω))
    ≤ (Source.factor g*g/(Real.sqrt y.S)^4)^58

theorem point_payment (hU : 0 ≤ U) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {K δ : ℝ} (y : Contact Ω δ) (b : Source Q y.d y.S),
      1 ≤ K → Covariant Q y.unsmoothed → y.Rapid U → y.PointMoment Q g →
      Nonempty (Source.Envelope Q (y.density Q b (by norm_num : (0:ℝ) ≤ 1/4)) g K) := by
  let V := 1+2*U
  have hv : 1 ≤ V := le_add_of_nonneg_right (by positivity)
  have hv' := zero_le_one.trans hv
  filter_upwards [Source.row_payment hv',self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with g hk hg ht
  intro K δ y b hK hs hr hm
  let hc : (0:ℝ) ≤ 1/4 := by norm_num
  let w := Real.sqrt y.S
  have hw : 0 < w := Real.sqrt_pos.mpr y.positive
  have hb (ω : Ω) (p) : ‖y.density Q b hc ω p‖ ≤ V/w^4 * decay w 16 p.1 p.2 ^ 129 := by
    let d := decay w 16 p.1 p.2
    have hd : 0 ≤ d := (decay_pos hw 16 _ _).le
    have hi : Integrable (fun z => y.rawKernel hc z p) (Q : Measure Ω) :=
      (integrable_const (U/w^4*d^129)).mono' (y.raw_measurable hc p).aestronglyMeasurable
        (.of_forall fun z => hr z p)
    have ha : ‖y.kernelAverage Q hc p‖ ≤ U/w^4*d^129 :=
      (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm
        (integrable_const _) (fun z => hr z p)).trans_eq (by simp [w,d]))
    rw [y.density_eq Q b hc]
    refine (norm_sub_le _ _).trans ((add_le_add (hr ω p) ha).trans ?_)
    change U/w^4*d^129 + U/w^4*d^129 ≤ (1+2*U)/w^4*d^129
    rw [← add_mul,← add_div,← two_mul U]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity)
  refine Source.envelope_of_point hw hv' ?_ ?_ hg (Source.loss_ge_one hg ht)
    (y.measured_density Q b hc) (hk _ hK)
  · intro ω p
    have ht' := decay_le_one hw 16 p.1 p.2
    exact (hb ω p).trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one
      (decay_pos hw _ _ _).le ht' (by decide : (129:ℕ) ≠ 0)) (by positivity))
  · apply Source.moment_interpolate hw hg ht hv (y.density_stationary Q b hc hs) hb
    rw [y.origin_eq Q b hc]
    exact hm

end Critical.Trajectory.FirstContact.Contact
