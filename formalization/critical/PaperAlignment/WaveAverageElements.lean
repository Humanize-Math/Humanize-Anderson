import PaperAlignment.WaveAverageRatio

/-! Exact extraction at the changed reference. The measurement uses
K_I, while the domain of the Hamiltonian and all earlier decisions
continue to use the recorded kinetic matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
open Waves Waves.Kernel
namespace Reference

open LinearFlow LinearFlow.Meter
variable {G₁ : KineticMatrix} {n : ℕ} (v : Reference y)
local notation "e₀" => torusOperatorMode 1

theorem base_even (ha : y.a.ω = matrixSymbol G₁) (p : Grid 4) :
    base y (-p) = base y p := by
  simp only [base,ha,matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,
    Int.cast_neg,mul_neg,neg_mul,neg_neg]

theorem actual_entry (p q : Grid 4) (ω : Space Ω) :
    ⟪e₀ p,v.R ω (e₀ q)⟫_ℂ =
      (base y p:ℂ) * ((base y q:ℂ) * ⟪e₀ p,v.changed.field ω (e₀ q)⟫_ℂ) +
        (base y q:ℂ)*⟪e₀ p,e₀ q⟫_ℂ := by
  have he := Waves.Kernel.Width.response (y:=v.changed) ω p q
  rw [show -v.changed.unsmoothed.V ω = v.R ω - y.a.shortGreen y.s by
    change -(-(v.changed.G ω - y.a.shortGreen y.s)) = _;rw [neg_neg,v.changed_G],
    torusOperatorKernelCoeff,ContinuousLinearMap.sub_apply,inner_sub_right,
    RealAxis.HeatSymbol.shortGreen_mode,inner_smul_right] at he
  exact sub_eq_iff_eq_add.mp he

theorem actual_wave (ha : y.a.ω = matrixSymbol G₁) (k : WaveIndex n) (ω : Space Ω) :
    v.offAt (momentum k) ω = ratioAt y (momentum k) * Waves.Kernel.Z v.changed k ω := by
  let p := momentum k
  have hp : p ≠ 0 := by
    intro he
    have hh : 0 < p 0 := momentum_positive k 0
    rw [he,Pi.zero_apply] at hh
    exact (lt_irrefl _) hh
  have he : ⟪cosine p,v.R ω zeroMode⟫_ℂ =
      ((base y p*base y 0:ℝ):ℂ)*⟪cosine p,v.changed.field ω zeroMode⟫_ℂ := by
    rw [cos_split,cos_split,zeroMode,v.actual_entry p 0 ω,v.actual_entry (-p) 0 ω,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hp,
      (torusOperatorMode_orthonormal 1).inner_eq_zero (neg_ne_zero.mpr hp),
      base_even ha,Complex.ofReal_mul]
    ring
  change (Waves.heat (Real.exp (-y.s)) p * Waves.heat (Real.exp (-y.s)) 0)⁻¹ *
    (⟪cosine p,v.R ω zeroMode⟫_ℂ).re =
    ratioAt y p * (⟪cosine p,v.changed.field ω zeroMode⟫_ℂ).re
  rw [he,Complex.re_ofReal_mul,mul_inv,←base_iso,←base_iso]
  have hh := ratio_zero ha
  unfold ratioAt at hh ⊢
  linear_combination base y p * coefficient y.S 1 p *
    (⟪cosine p,v.changed.field ω zeroMode⟫_ℂ).re * hh

def shiftAt (y : Contact (Space Ω) β) (p : Grid 4) :=
  coefficient y.S 1 p * (ratioAt y p - 1)

theorem actual_diagonal (p : Grid 4) (ω : Space Ω) :
    v.measureAt 1 p ω = (ratioAt y p)^2 * Waves.Kernel.U v.changed p ω + shiftAt y p := by
  have hu : ⟪e₀ p,e₀ p⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    norm_num
  change coefficient y.S 1 p ^ 2 * (⟪e₀ p,v.R ω (e₀ p)⟫_ℂ).re -
    coefficient y.S 1 p = _
  rw [v.actual_entry,hu,mul_one,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.ofReal_re,shiftAt,ratioAt,Waves.Kernel.U]
  ring

theorem actual_zero (ha : y.a.ω = matrixSymbol G₁) : v.measureAt 1 0 = Waves.Kernel.U v.changed 0 := by
  funext ω
  rw [v.actual_diagonal,shiftAt,ratio_zero ha,sub_self,mul_zero,one_pow,one_mul,add_zero]

end Reference
end Critical.Shield.Reset
end
