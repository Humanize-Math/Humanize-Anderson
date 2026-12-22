import Critical.AnnulusPowerDrop

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highDampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


theorem mass16_smul (c : ℝ) (f : Field) : mass16 (c • f) = c^16*mass16 f := by
  unfold mass16
  simp_rw [ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,Even.pow_abs (by decide : Even 16)]
  exact integral_const_mul _ _

theorem osc16_smul (μ : Law) (c : ℝ) (f : Field) : osc16 μ (c • f) = c^16*osc16 μ f := by
  have ht (z) : translate z (c • f) = c • translate z f := rfl
  unfold osc16
  simp_rw [ht,avg_scale,←smul_sub,mass16_smul]
  exact integral_const_mul _ _

namespace Heat
variable (h : Heat)
theorem remainder16_le : h.rate^16 ≤ 1 := pow_le_one₀ h.pos h.le

theorem contract16 (f : Field) : mass16 (h.push f) ≤ mass16 f := by
  rw [push,mass16_smul]
  exact (mul_le_of_le_one_left (mass16_nn _) h.remainder16_le).trans (mass16_average _ _)

theorem reduce16 (μ : Law) (f : Field) : osc16 μ (h.push f) ≤ osc16 μ f := by
  rw [push, osc16_smul]
  exact (mul_le_of_le_one_left (osc16_nn _ _) h.remainder16_le).trans (osc16_average _ _ _)

theorem dissipate16 (f : Field) :
    osc16 h.law f ≤ 65536*(mass16 f - mass16 (h.push f)) := by
  rw [push,mass16_smul]
  exact (drop16 _ _).1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_of_le_one_left (mass16_nn _) h.remainder16_le) _) (by norm_num))

theorem upper16 (f : Field) (hε : 0 ≤ ε) :
    ε^7*(mass16 f-mass16 (h.push f)) ≤
      (240*ε^8 + ε^7*(1-h.rate^16))*mass16 f + 120*osc16 h.law f := by
  rw [push,mass16_smul]
  have h₁ := (drop16 h.law f).2 ε hε
  have h₂ : ε^8*(mass16 (average h.law f)) ≤ ε^8*mass16 f :=
    mul_le_mul_of_nonneg_left (mass16_average _ _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (mass16_average h.law f)
    (mul_nonneg (pow_nonneg hε 7) (sub_nonneg.mpr h.remainder16_le))
  linarith only [h₁,h₂,h₃]


private theorem iterated_mass16 (f : Field) (n : ℕ) :
    (n:ℝ)*osc16 h.law (h.push^[n] f) + 65536*mass16 (h.push^[n] f) ≤ 65536*mass16 f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    have hu := h.reduce16 h.law (h.push^[n] f)
    have hc := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [ih,hc,hu,h.dissipate16 (h.push^[n] f)]

theorem iterates16 (f : Field) (n : ℕ) :
    ((n:ℝ)+1)*osc16 h.law (h.push^[n] f) ≤ 65536*mass16 f := by
  linarith only [h.iterated_mass16 f n,h.dissipate16 (h.push^[n] f),mass16_nn (h.push (h.push^[n] f))]

end Heat

end Critical.Shield.Spatial.Quartic
