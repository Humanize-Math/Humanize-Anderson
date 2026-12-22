import Critical.AlarmMassSchur
import Critical.AlarmMassConnector

/-! The disjoint cell projections used to sample a constant vector and
a multiplication potential on that vector. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {w : ℝ} (b : Cover w) (i : Fin b.n)

def site (b : Cover w) (i : Fin b.n) := b.label ⁻¹' {i}

theorem site_meas : MeasurableSet (site b i) := b.meas (measurableSet_singleton i)

theorem site_radius {z : UnitTorus} (hz : z ∈ site b i) : dist z (b.center i) ≤ w := by
  change b.label z = i at hz
  exact hz ▸ b.near z

theorem site_volume (hw : 0 < w) :
    (volume : Measure UnitTorus).real (site b i) ≤ (4*w)^4 := by
  have he : site b i ⊆ Metric.ball (b.center i) (2*w) := by
    intro x hx
    exact (site_radius b i hx).trans_lt (by linarith only [hw])
  exact ((measureReal_mono he).trans (ball_upper _ (by positivity))).trans_eq (by ring)

theorem site_integral (u : UnitTorusL2) :
    ‖slice b i u‖^2 = ∫ x in site b i, ‖u x‖^2 :=
  restrictedTorusL2_norm_sq (site_meas b i) u

theorem slice_lp (hw : 0 < w) {u : UnitTorusL2} {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖u x‖ ≤ B) :
    ‖slice b i u‖ ≤ 16*w^2*B := by
  have hi : (∫ x in site b i, ‖u x‖^2) ≤ ∫ _x in site b i, B^2 := by
    refine integral_mono_ae ((Lp.memLp u).norm.integrable_sq.integrableOn)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_of_ae (s := site b i) hu] with z hz
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [setIntegral_const,smul_eq_mul] at hi
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [site_integral]
  exact (hi.trans (mul_le_mul_of_nonneg_right (site_volume b i hw)
    (sq_nonneg _))).trans_eq (by ring)

theorem unit_ae : ⇑unitVector =ᵐ[(volume : Measure UnitTorus)] fun _ => (1 : ℂ) := by
  simpa only [unitVector,inv_one,one_pow,Complex.ofReal_one] using
    torusOperatorMode_zero_coe (L := 1)

theorem slice_unit (hw : 0 < w) : ‖slice b i unitVector‖ ≤ 16*w^2 := by
  rw [← mul_one (16*w^2)]
  apply slice_lp b i hw zero_le_one
  filter_upwards [unit_ae] with _ hx
  rw [hx,norm_one]

theorem slice_sub (u v : UnitTorusL2) :
    slice b i (u-v) = slice b i u - slice b i v := by
  apply Lp.ext
  filter_upwards [slice_ae b i (u-v),slice_ae b i u,slice_ae b i v,Lp.coeFn_sub u v,
    Lp.coeFn_sub (slice b i u) (slice b i v)] with z hz hu hv he hi
  rw [hz,hi,Pi.sub_apply,hu,hv]
  by_cases hh : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
  · rw [indicator_of_mem hh,indicator_of_mem hh,indicator_of_mem hh]
    exact he
  · rw [indicator_of_not_mem hh,indicator_of_not_mem hh,indicator_of_not_mem hh,sub_zero]

theorem slice_norm (u : UnitTorusL2) : ‖slice b i u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [slice_ae b i u] with z hz
  by_cases h : b.label z = i <;> simp [hz,h]

theorem slice_continuous : Continuous (slice b i) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,← slice_sub,NNReal.coe_one,one_mul]
  exact slice_norm b i (u-v)

theorem slice_ball (u : UnitTorusL2) :
    ‖slice b i u‖ ≤ ballNorm (b.center i) w u := by
  let S := testing w (b.center i)
  have he : ⇑(restrictedTorusL2 S measurableSet_closedBall u) =ᵐ[(volume : Measure UnitTorus)]
      S.indicator u := MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [slice_ae b i u,he] with z hz he'
  rw [hz,he']
  by_cases h : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
  · rw [indicator_of_mem h,indicator_of_mem (show z ∈ S from site_radius b i h)]
  · rw [indicator_of_not_mem h,norm_zero]
    exact norm_nonneg _

theorem slice_mul (f : C(UnitTorus,ℂ)) (u : UnitTorusL2) :
    slice b i (-torusMultiplication f u) = -torusMultiplication f (slice b i u) := by
  apply Lp.ext
  filter_upwards [slice_ae b i (-torusMultiplication f u),slice_ae b i u,
    torusMultiplication_coe f u,torusMultiplication_coe f (slice b i u),
    Lp.coeFn_neg (torusMultiplication f u),Lp.coeFn_neg (torusMultiplication f (slice b i u))]
    with z hz hu hf hg hn hm
  rw [hz,hm,Pi.neg_apply,hg,hu]
  by_cases hh : z ∈ b.label ⁻¹' ({i} : Set (Fin b.n))
  · rw [indicator_of_mem hh,indicator_of_mem hh,hn,Pi.neg_apply,hf]
  · rw [indicator_of_not_mem hh,indicator_of_not_mem hh,mul_zero,neg_zero]

theorem slice_inner (u v : UnitTorusL2) :
    ⟪slice b i u,slice b i v⟫_ℂ = ⟪slice b i u,v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [slice_ae b i u,slice_ae b i v] with z hu hv
  by_cases hh : b.label z = i <;> simp [hu,hv,hh]

end Critical.Shield.Alarm.Mass
