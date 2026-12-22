import Critical.TransitHeatLocal
import Critical.TransitPointCut
import Critical.AverageCut

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatSupportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


variable {τ σ R : ℝ} {x : UnitTorus} {f : UnitTorusL2}

def Confined (x : UnitTorus) (R : ℝ) (f : UnitTorusL2) : Prop :=
  ∀ᵐ y ∂(volume : Measure UnitTorus), R < dist y x → f y = 0

def CloseTo (x : UnitTorus) (R E : ℝ) (f : UnitTorusL2) : Prop :=
  ∃ g, Confined x R g ∧ ‖f-g‖ ≤ E

theorem Confined.mono {S : ℝ} (h : Confined x R f) (hr : R ≤ S) : Confined x S f := by
  filter_upwards [h] with y hy
  exact fun hs => hy (hr.trans_lt hs)

theorem Confined.annihilate (h : Confined x R f) {S : ℝ} (hs : 0 < S) (hr : R < S) :
    (1-LocalAverage.restrict x S) f = 0 := by
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_eq_zero]
  apply Lp.ext
  filter_upwards [h,LocalAverage.acts x S f] with y hy he
  rw [he]
  rcases lt_or_ge (dist y x) S with hu|hu
  · rw [LocalAverage.cutoff_on _ hs _ hu,Complex.ofReal_one,one_mul]
  rw [hy (hr.trans_le hu),mul_zero]

theorem cut_support (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) (hf : Confined x R f) :
    Confined x (R+Real.sqrt t/10)
      (Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t) f) := by
  let hu := torusHeatKernel_bounded (L := 1) hσ
  have he := boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable σ (χ_measurable t)) hu.choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le σ (χ_range t) z).trans (hu.choose_spec.2 z)) f
  unfold Screen.CutHeat.operator
  filter_upwards [he] with y hy
  intro hd
  rw [hy,boundedIntegralKernelFn]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℂ)) ?_) (integral_zero _ _)
  filter_upwards [hf] with z hz
  rcases le_or_gt (Real.sqrt t/10) (dist y z) with he|he
  · rw [Screen.CutHeat.kernel,χ_outer ht y z he,Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [hz (by linarith only [hd,he,dist_triangle y z x]),mul_zero]

def heatLoss (R τ : ℝ) := 4*Real.exp (-(R^2)/(32*τ))

theorem heat_loss (hR : 0 < R) (hσ : 0 < σ) (hs : σ ≤ τ) (hf : Confined x R f) :
    CloseTo x (2*R) (heatLoss R τ*‖f‖) (torusFourierHeat σ hσ.le f) := by
  let t := (10*R)^2
  have ht : 0 < t := by unfold t; positivity
  have hr : Real.sqrt t = 10*R := Real.sqrt_sq (by positivity)
  have he := Screen.CutHeat.of_radius hσ
    (by positivity : 0 < Real.sqrt t/20) (χ_measurable t) (χ_range t) (χ_inner ht)
  refine ⟨_,(cut_support hσ ht hf).mono (by linarith only [hr]),?_⟩
  rw [← ContinuousLinearMap.sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (he.tail_bound.trans ?_) (norm_nonneg _))
  unfold heatLoss
  rw [hr]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [neg_div,neg_div,neg_le_neg_iff]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 32))).trans_eq ?_
  field_simp
  ring

theorem wave_tail {n : ℕ} (hτ : 0 < τ) (hn : 0 < n) (hR : 0 < R)
    (hf : Confined x R f) (l : ℕ) (hl : l ≤ n) :
    ‖(1-LocalAverage.restrict x (3*R)) (wave hτ n l f)‖ ≤ heatLoss R τ*‖f‖ := by
  have h₃ : 0 < 3*R := by positivity
  rcases Nat.eq_zero_or_pos l with h|h
  · subst l
    have hu : wave hτ n 0 f = f := by
      apply (torusOperatorFourierBasis 1).repr.injective
      ext k
      rw [wave_coeff,pow_zero,one_mul]
    rw [hu,hf.annihilate h₃ (by linarith only [hR]),norm_zero]
    unfold heatLoss
    positivity
  have hs : τ/n*l ≤ τ :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl)
      (by positivity : 0 ≤ τ/n)).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨g,hg,hg'⟩ := heat_loss hR (by positivity) hs hf
  let X := 1-LocalAverage.restrict x (3*R)
  have he : X g = 0 := hg.annihilate h₃ (by linarith only [hR])
  rw [← sub_zero (X _),← he,← map_sub]
  exact (X.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (LocalAverage.interior x h₃).1).trans hg')

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
