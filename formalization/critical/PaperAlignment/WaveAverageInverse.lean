import PaperAlignment.WaveAverageScale

/-! Uniform inverse heat estimates on the entire four-dimensional
positive box. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

def energyBox (n : ℕ) := 6*(2*Real.pi*(n:ℝ))^2

theorem momentum_energy (k : WaveIndex n) :
    frequency (momentum k) ≤ 4*(2*Real.pi*(n:ℝ))^2 := by
  refine (Finset.sum_le_sum (g:=fun _ => (2*Real.pi*(n:ℝ))^2) fun i _ => ?_).trans_eq ?_
  · change (2 * Real.pi / 1 * (momentum k i:ℝ))^2 ≤ _
    rw [div_one]
    have hi : 0 < (momentum k i:ℝ) := by exact_mod_cast momentum_positive k i
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (((k i).val + 1:ℤ):ℝ) ≤ (n:ℝ)
    exact_mod_cast (k i).isLt
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

namespace Width
variable {y} (w : Width y)

theorem undo_budget (p : Grid 4) {E : ℝ} (he : w.shape p ≤ E) (hw : w.t*E ≤ 1/2) :
    |w.undo p| ≤ 2 ∧ |w.undo p ^ 2 - 1| ≤ 8*w.t*E := by
  have hh : 0 ≤ frequency p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 ≤ w.shape p := (div_nonneg hh (by norm_num)).trans (w.shape_lower p)
  have ht := w.pos
  have hc := mul_le_mul_of_nonneg_left he ht.le
  let x := w.t*w.shape p
  have hx : 0 ≤ x := mul_nonneg ht.le hn
  have hk : x ≤ 1/2 := hc.trans hw
  have hi : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hu : Real.exp x ≤ 2 := by
    have hg := Real.add_one_le_exp (-x)
    rw [Real.exp_neg,le_inv_comm₀ (by linarith : 0 < -x+1) (Real.exp_pos _)] at hg
    exact hg.trans ((inv_le_iff_one_le_mul₀ (by linarith : 0 < -x+1)).mpr (by linarith))
  change |Real.exp x| ≤ _ ∧ |Real.exp x ^ 2 - 1| ≤ _
  rw [abs_of_pos (Real.exp_pos _),abs_of_nonneg (by nlinarith : 0 ≤ Real.exp x ^ 2 - 1)]
  refine ⟨hu,?_⟩
  have hg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(x+x)))
    (Real.exp_pos (x+x)).le
  rw [← Real.exp_add (-(x+x)),neg_add_cancel,Real.exp_zero,Real.exp_add] at hg
  have ha : Real.exp x ^2 ≤ 4 := by nlinarith only [hi,hu]
  calc
    _ ≤ 8*x := by nlinarith only [hg,mul_le_mul_of_nonneg_left ha hx]
    _ ≤ _ := by unfold x; linarith only [hc]

theorem undo_wave (hw : w.t * energyBox n ≤ 1/2) (k : WaveIndex n) :
    |w.undo (momentum k)| ≤ 2 ∧ |w.undo (momentum k)^2 - 1| ≤ 8*w.t*energyBox n := by
  apply w.undo_budget _ _ hw
  unfold energyBox
  linarith only [w.shape_upper (momentum k), momentum_energy k]
end Width

end Kernel
end Critical.Waves
end
