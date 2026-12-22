import Critical.SpatialRestartFourthDrop

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticDampFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

theorem mass_smul (c : ℝ) (f : Field) : mass (c • f) = c^4*mass f := by
  unfold mass
  simp_rw [ContinuousMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,Even.pow_abs (by decide : Even 4)]
  exact integral_const_mul _ _

theorem osc_smul (μ : Law) (c : ℝ) (f : Field) : osc μ (c • f) = c^4*osc μ f := by
  have ht (z) : translate z (c • f) = c • translate z f := rfl
  unfold osc
  simp_rw [ht,avg_scale,←smul_sub,mass_smul]
  exact integral_const_mul _ _

structure Heat where
  law : Law
  rate : ℝ
  pos : 0 ≤ rate
  le : rate ≤ 1

namespace Heat
variable (h : Heat)
def push (f : Field) := h.rate • average h.law f

theorem fourth_le : h.rate^4 ≤ 1 := pow_le_one₀ h.pos h.le

theorem contract (f : Field) : mass (h.push f) ≤ mass f := by
  rw [push,mass_smul]
  exact (mul_le_of_le_one_left (mass_nn _) h.fourth_le).trans (mass_average _ _)

theorem reduce (μ : Law) (f : Field) : osc μ (h.push f) ≤ osc μ f := by
  rw [push, osc_smul]
  exact (mul_le_of_le_one_left (osc_nn _ _) h.fourth_le).trans (osc_average _ _ _)

theorem dissipate (f : Field) :
    osc h.law f ≤ 4*(mass f - mass (h.push f)) := by
  rw [push,mass_smul]
  exact (drop _ _).1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_of_le_one_left (mass_nn _) h.fourth_le) _) (by norm_num))

theorem upper (f : Field) (hε : 0 ≤ ε) :
    ε*(mass f-mass (h.push f)) ≤
      (2*ε^2 + ε*(1-h.rate^4))*mass f + 8*osc h.law f := by
  rw [push,mass_smul]
  have h₁ := (drop h.law f).2 ε hε
  have h₂ : ε^2*(mass (average h.law f)) ≤ ε^2*mass f :=
    mul_le_mul_of_nonneg_left (mass_average _ _) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left (mass_average h.law f)
    (mul_nonneg hε (sub_nonneg.mpr h.fourth_le))
  linarith only [h₁,h₂,h₃]


private theorem iterated_mass (f : Field) (n : ℕ) :
    (n:ℝ)*osc h.law (h.push^[n] f) + 4*mass (h.push^[n] f) ≤ 4*mass f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    have hu := h.reduce h.law (h.push^[n] f)
    have hc := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [ih,hc,hu,h.dissipate (h.push^[n] f)]

theorem iterates (f : Field) (n : ℕ) :
    ((n:ℝ)+1)*osc h.law (h.push^[n] f) ≤ 4*mass f := by
  linarith only [h.iterated_mass f n,h.dissipate (h.push^[n] f),mass_nn (h.push (h.push^[n] f))]

end Heat

end Critical.Shield.Spatial.Quartic
