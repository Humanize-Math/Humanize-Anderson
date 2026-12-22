import PaperAlignment.PowerMicroNorm
import PAM4D.NoiseContinuousVersion
import PAM4D.NoisePhysicalScaling

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem cut_subtract (f g : RealTorusL2) (hD : MeasurableSet D) :
    localCut f hD - localCut g hD = localCut (f-g) hD := by
  apply Lp.ext
  filter_upwards [localCut_ae f hD,localCut_ae g hD,localCut_ae (f-g) hD,
    Lp.coeFn_sub (localCut f hD) (localCut g hD),Lp.coeFn_sub f g] with x hf hg hu ht hh
  rw [ht,Pi.sub_apply,hf,hg,hu]
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx,hh,Pi.sub_apply]
  · simp [indicator_of_not_mem hx]

theorem test_lipschitz (φ : UnitTorusMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ x y : UnitTorus,
      ∀ᵐ z ∂(volume : Measure UnitTorus), |(φ.test hε x-φ.test hε y) z| ≤ (C/ε^5) * dist x y := by
  obtain ⟨K,hK,hlip⟩ := φ.exists_lipschitz_bound
  let n : ℝ := (mollifierStencil 4 φ.radius).card
  refine ⟨2*n*K+1,by unfold n; positivity,?_⟩
  intro ε hε hlim x y
  let f := realMollifierDilation4 ε φ.φ
  let k : ℝ≥0 := ⟨K/ε^5,by positivity⟩
  have hh : LipschitzWith k (fun z => (f z:ℂ)) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun z u => ?_
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact realMollifierDilation4_increment hε hlip z u
  have hs : ∀ z, φ.radius < ‖z‖ → (f z:ℂ) = 0 := by
    intro z hz
    rw [show f z = 0 from realMollifierDilation4_support hε φ.support z
      ((mul_le_of_le_one_left φ.radius_nonneg hlim).trans_lt hz),Complex.ofReal_zero]
  have hL := torusPeriodizedMollifier_lipschitz (L:=1) le_rfl φ.radius_nonneg hh hs
  have he (x : UnitTorus) : ⇑(φ.test hε x) =ᵐ[volume]
      (fun z => torusRealMollifier 1 f (x-z)) :=
    microscopicNoiseTest_coe hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded x
  filter_upwards [he x,he y,Lp.coeFn_sub (φ.test hε x) (φ.test hε y)] with z hx hy hz
  rw [hz,Pi.sub_apply,hx,hy,torusRealMollifier,torusRealMollifier,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h := hL.dist_le_mul (x-z) (y-z)
  rw [dist_sub_right,dist_eq_norm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,k,NNReal.coe_mk]
  change 2*n*(K/ε^5) ≤ _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
