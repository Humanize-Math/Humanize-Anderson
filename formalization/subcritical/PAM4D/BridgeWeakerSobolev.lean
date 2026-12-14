import PAM4D.NoiseH7Transfer
import PAM4D.Main

/-! Continuous passage to a weaker negative Sobolev norm in the weighted Fourier model. -/

open Filter Function MeasureTheory
open scoped ENNReal Topology

noncomputable section
namespace PAM4D

private theorem boundedRealL2Multiply_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : X → ℝ} (hr : Measurable r) {C : ℝ} (hC : ∀ x, ‖r x‖ ≤ C) (f : Lp ℝ 2 μ) :
    MemLp (fun x => r x * f x) 2 μ := by
  refine ((Lp.memLp f).norm.const_mul C).mono' (hr.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Pointwise multiplication by a bounded measurable real function on `L²`. -/
def boundedRealL2Multiply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : X → ℝ) (hr : Measurable r) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖r x‖ ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let M (f : Lp ℝ 2 μ) := (boundedRealL2Multiply_memLp hr hBound f).toLp (fun x => r x * f x)
  have hM (f : Lp ℝ 2 μ) : ⇑(M f) =ᵐ[μ] fun x => r x * f x :=
    (boundedRealL2Multiply_memLp hr hBound f).coeFn_toLp
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := M
      map_add' := fun f g => Lp.ext (by
        filter_upwards [hM (f+g),hM f,hM g,Lp.coeFn_add f g,Lp.coeFn_add (M f) (M g)]
          with x h₀ h₁ h₂ h₃ h₄
        rw [h₀,h₄,h₃]
        change r x * (f x + g x) = M f x + M g x
        rw [h₁,h₂,mul_add])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [hM (c • f),hM f,Lp.coeFn_smul c f,Lp.coeFn_smul c (M f)] with x h₀ h₁ h₂ h₃
        change M (c • f) x = (c • M f) x
        rw [h₀,h₃,h₂]
        change r x * (c * f x) = c * M f x
        rw [h₁]
        ring) }
  refine L.mkContinuous C fun f => ?_
  have hf : ‖M f‖ ≤ ‖C • f‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [hM f,Lp.coeFn_smul C f] with x hx h'
    rw [hx,h',Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _))
  simpa only [norm_smul,Real.norm_of_nonneg hC] using hf

theorem boundedRealL2Multiply_coe {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : X → ℝ} (hr : Measurable r) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖r x‖ ≤ C)
    (f : Lp ℝ 2 μ) : ⇑(boundedRealL2Multiply r hr hC hBound f) =ᵐ[μ] fun x => r x * f x :=
  (boundedRealL2Multiply_memLp hr hBound f).coeFn_toLp

/-- Elements store the real and imaginary parts of the Fourier transform
after multiplication by the weight of the indicated Sobolev index. -/
abbrev BridgeSobolev (_s : ℝ) := Bool → WholeGaussianH7Part

def bridgeSobolevFourierWeight (s : ℝ) (ξ : WholeFrequency9) : ℝ :=
  Real.sqrt (negativeSobolevWeight s ξ)

def bridgeSobolevFourierWeightRatio (s t : ℝ) (ξ : WholeFrequency9) : ℝ :=
  (1 + ‖ξ‖^2) ^ ((s-t)/2)

theorem bridgeSobolevFourierWeightRatio_measurable (s t : ℝ) :
    Measurable (bridgeSobolevFourierWeightRatio s t) := by
  unfold bridgeSobolevFourierWeightRatio
  fun_prop

theorem bridgeSobolevFourierWeightRatio_norm_le_one {s t : ℝ} (h : s ≤ t) (ξ : WholeFrequency9) :
    ‖bridgeSobolevFourierWeightRatio s t ξ‖ ≤ 1 := by
  unfold bridgeSobolevFourierWeightRatio
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num))

theorem bridgeSobolevFourierWeightRatio_mul (s t : ℝ) (ξ : WholeFrequency9) :
    bridgeSobolevFourierWeightRatio s t ξ * bridgeSobolevFourierWeight s ξ = bridgeSobolevFourierWeight t ξ := by
  have hB : 0 < 1+‖ξ‖^2 := by positivity
  unfold bridgeSobolevFourierWeightRatio bridgeSobolevFourierWeight negativeSobolevWeight
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hB.le,← Real.rpow_mul hB.le,← Real.rpow_add hB]
  congr 1
  ring

/-- The Fourier-side continuous inclusion from `H⁻ˢ` to `H⁻ᵗ` for `s ≤ t`. -/
def bridgeSobolevWeaken (s t : ℝ) (h : s ≤ t) : BridgeSobolev s →L[ℝ] BridgeSobolev t :=
  ContinuousLinearMap.pi fun im =>
    (boundedRealL2Multiply _ (bridgeSobolevFourierWeightRatio_measurable s t) zero_le_one
      (bridgeSobolevFourierWeightRatio_norm_le_one h)).comp (ContinuousLinearMap.proj im)

theorem bridgeSobolevWeaken_coe {s t : ℝ} (h : s ≤ t) (f : BridgeSobolev s) (im : Bool) :
    ⇑(bridgeSobolevWeaken s t h f im) =ᵐ[(volume : Measure WholeFrequency9)]
      fun ξ => bridgeSobolevFourierWeightRatio s t ξ * f im ξ :=
  boundedRealL2Multiply_coe (bridgeSobolevFourierWeightRatio_measurable s t) zero_le_one
    (bridgeSobolevFourierWeightRatio_norm_le_one h) (f im)

theorem bridgeSobolevWeaken_injective {s t : ℝ} (h : s ≤ t) : Function.Injective (bridgeSobolevWeaken s t h) := by
  intro f g hfg
  funext im
  apply Lp.ext
  filter_upwards [bridgeSobolevWeaken_coe h f im,bridgeSobolevWeaken_coe h g im] with ξ hf hg
  have hξ := congrArg (fun z : BridgeSobolev t => z im ξ) hfg
  change bridgeSobolevWeaken s t h f im ξ = bridgeSobolevWeaken s t h g im ξ at hξ
  rw [hf,hg] at hξ
  have hPos : 0 < bridgeSobolevFourierWeightRatio s t ξ :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_left_cancel₀ hPos.ne' hξ

abbrev BridgeH22 := BridgeSobolev 22

def bridgeH7ToH22 : BridgeH7 →L[ℝ] BridgeH22 := bridgeSobolevWeaken 7 22 (by norm_num)

theorem bridgeH7ToH22_coe (f : BridgeH7) (im : Bool) :
    ⇑(bridgeH7ToH22 f im) =ᵐ[(volume : Measure WholeFrequency9)]
      fun ξ => (1+‖ξ‖^2) ^ (-(15:ℝ)/2) * f im ξ := by
  simpa only [bridgeH7ToH22,bridgeSobolevFourierWeightRatio,show (7:ℝ)-22 = -15 by norm_num] using
    bridgeSobolevWeaken_coe (s := 7) (t := 22) (by norm_num) f im

theorem bridgeH7ToH22_weighted (f : BridgeH7) (im : Bool) (F : WholeFrequency9 → ℝ)
    (hf : ⇑(f im) =ᵐ[(volume : Measure WholeFrequency9)] fun ξ => wholeGaussianH7Weight ξ * F ξ) :
    ⇑(bridgeH7ToH22 f im) =ᵐ[(volume : Measure WholeFrequency9)]
      fun ξ => bridgeSobolevFourierWeight 22 ξ * F ξ := by
  filter_upwards [bridgeSobolevWeaken_coe (s := 7) (t := 22) (by norm_num) f im,hf] with ξ h₀ h₁
  change bridgeH7ToH22 f im ξ = _ at h₀
  change f im ξ = bridgeSobolevFourierWeight 7 ξ * F ξ at h₁
  rw [h₀,h₁,← mul_assoc,bridgeSobolevFourierWeightRatio_mul]

theorem ConvergesInLaw.bridgeH7ToH22 {Ω I : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {l : Filter I} {X : I → Ω → BridgeH7} {Y : Ω → BridgeH7}
    {hX : ∀ i, Measurable (X i)} {hY : Measurable Y} (h : ConvergesInLaw P l hX hY) :
    ConvergesInLaw P l (fun i => (bridgeH7ToH22.continuous.measurable.comp (hX i)))
      (bridgeH7ToH22.continuous.measurable.comp hY) :=
  h.map PAM4D.bridgeH7ToH22.continuous

end PAM4D
