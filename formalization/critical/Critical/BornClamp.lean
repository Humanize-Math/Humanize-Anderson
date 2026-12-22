import Critical.BornDensity
import Critical.AlarmMassNoise
import Critical.ContactSeedNoise

/-! Dissipation of the clipping error at a spatial point. The sixth
power bound uses the twenty-fourth absolute Gaussian moment. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornClipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
namespace Density

def clipDiff (i : Cutoff) (B : ℝ) (u : FieldSample) :=
  clampedPotential B i.strength i.ε u - rawPotential i.strength i.ε u

def clipWeight (B τ : ℝ) (x : UnitTorus) (z : Ω) :=
  (τ * ‖clipDiff i B (φ.sample W i.ε z) x‖)^2

def clipPrice (B D : ℝ) := (Real.sqrt 24 * D)^12 / B^10

theorem clip_meas (B τ : ℝ) :
    Measurable (Function.uncurry (clipWeight φ W i B τ)) := by
  have hc : Continuous (clipDiff i B) :=
    (OffBall.Source.Boot.clamp_cont i B).sub (OffBall.Source.Boot.raw_cont i)
  have he : Measurable (fun p : FieldSample × UnitTorus => p.1 p.2) :=
    continuous_eval.measurable
  have hf : Measurable (fun u : UnitTorus × Ω => clipDiff i B (φ.sample W i.ε u.2)) :=
    hc.measurable.comp ((φ.measurable_sample W i.ε).comp measurable_snd)
  have hg : Measurable (fun u : UnitTorus × Ω => clipDiff i B (φ.sample W i.ε u.2) u.1) :=
    he.comp (hf.prodMk measurable_fst)
  exact (measurable_const.mul hg.norm).pow_const (2:ℕ)

private theorem clip_pow {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |max (-b) (min b x)-x| ≤ |x|^6/b^5 := by
  by_cases hx : |x| ≤ b
  · rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1,sub_self,abs_zero]
    positivity
  have hu : |max (-b) (min b x)-x| ≤ |x| := by
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun he => hx (by rw [he,abs_zero];exact hb.le)) with h|h
    · rw [min_eq_right (h.le.trans hb.le),abs_of_neg h,abs_le]
      constructor
      · linarith only [le_max_right (-b) x,h]
      · linarith only [max_le (neg_nonpos.mpr hb.le) h.le]
    · rw [max_eq_right ((neg_nonpos.mpr hb.le).trans (le_min hb.le h.le)),abs_of_pos h,abs_le]
      constructor
      · linarith only [le_min hb.le h.le]
      · linarith only [min_le_right b x,h]
  refine hu.trans ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [show |x|^6 = |x| * |x|^5 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (le_of_not_ge hx) 5) (abs_nonneg _)

theorem clip_major {B : ℝ} (hb : 0 < B) (ht : 0 < τ) (x : UnitTorus) :
    ∀ᵐ z ∂μ, clipWeight φ W i B τ x z ^ 2 ≤
      (τ*(coupling i.strength i.ε)^6/(B/i.ε^2)^5)^4 *
        |W.evaluate (initialNoiseTest φ i.positive x) z|^24 := by
  have hp := i.positive
  filter_upwards [φ.sample_ae W i.positive x] with z hz
  change _ = _ at hz
  simp only [clipWeight,clipDiff,ContinuousMap.sub_apply,clampedPotential,rawPotential,
    ContinuousMap.coe_mk,hz,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,neg_div]
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (clip_pow (by positivity) _) ht.le) 4).trans_eq ?_
  rw [Complex.ofReal_re,abs_mul,mul_pow |coupling i.strength i.ε|,Even.pow_abs (by decide : Even 6) (coupling i.strength i.ε)]
  let f := initialNoiseTest φ i.positive x
  change (τ*(coupling i.strength i.ε ^ 6 * |W.evaluate f z| ^ 6 / (B/i.ε^2)^5)) ^ (2*2) = _
  ring

end Density
end Critical.Trajectory.FirstContact.Outer
