import PaperAlignment.PowerDrop

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenDampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Powers Moment
variable (d : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}
theorem massEven_smul (c : ℝ) (f : Field) : massP (order d) (c • f) = c^(order d)*massP (order d) f := by
  unfold massP
  simp_rw [ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,Even.pow_abs (order_even d)]
  exact integral_const_mul _ _

theorem oscEven_smul (μ : Law) (c : ℝ) (f : Field) : oscEven d μ (c • f) = c^(order d)*oscEven d μ f := by
  have ht (z) : translate z (c • f) = c • translate z f := rfl
  unfold oscEven
  simp_rw [ht,avg_scale,←smul_sub,massEven_smul]
  exact integral_const_mul _ _

namespace Heat
variable (h : Heat)
theorem remainderEven_le : h.rate^(order d) ≤ 1 := pow_le_one₀ h.pos h.le

theorem contractEven (f : Field) : massP (order d) (h.push f) ≤ massP (order d) f := by
  rw [push,massEven_smul]
  exact (mul_le_of_le_one_left (massEven_nn d _) (h.remainderEven_le d)).trans (massEven_average d _ _)

theorem reduceEven (μ : Law) (f : Field) : oscEven d μ (h.push f) ≤ oscEven d μ f := by
  rw [push, oscEven_smul]
  exact (mul_le_of_le_one_left (oscEven_nn d _ _) (h.remainderEven_le d)).trans (oscEven_average d _ _ _)

theorem dissipateEven (f : Field) :
    oscEven d h.law f ≤ Moment.lower d*(massP (order d) f - massP (order d) (h.push f)) := by
  rw [push,massEven_smul]
  exact (dropEven d _ _).1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_of_le_one_left (massEven_nn d _) (h.remainderEven_le d)) _) (Moment.lower_pos d).le)

theorem upperEven (f : Field) (hε : 0 ≤ ε) :
    ε^(d+1)*(massP (order d) f-massP (order d) (h.push f)) ≤
      (2*Moment.upper d*ε^(d+2) + ε^(d+1)*(1-h.rate^(order d)))*massP (order d) f + Moment.upper d*oscEven d h.law f := by
  rw [push,massEven_smul]
  have h₁ := (dropEven d h.law f).2 ε hε
  have h₂ : ε^(d+2)*(massP (order d) (average h.law f)) ≤ ε^(d+2)*massP (order d) f :=
    mul_le_mul_of_nonneg_left (massEven_average d _ _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (massEven_average d h.law f)
    (mul_nonneg (pow_nonneg hε (d+1)) (sub_nonneg.mpr (h.remainderEven_le d)))
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Moment.upper_pos d).le,h₃]


private theorem iterated_massEven (f : Field) (n : ℕ) :
    (n:ℝ)*oscEven d h.law (h.push^[n] f) + Moment.lower d*massP (order d) (h.push^[n] f) ≤ Moment.lower d*massP (order d) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    have hu := h.reduceEven d h.law (h.push^[n] f)
    have hc := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [ih,hc,hu,h.dissipateEven d (h.push^[n] f)]

theorem iteratesEven (f : Field) (n : ℕ) :
    ((n:ℝ)+1)*oscEven d h.law (h.push^[n] f) ≤ Moment.lower d*massP (order d) f := by
  linarith only [h.iterated_massEven d f n,h.dissipateEven d (h.push^[n] f),mul_nonneg (Moment.lower_pos d).le (massEven_nn d (h.push (h.push^[n] f)))]

end Heat

end Critical.Shield.Spatial.Quartic
