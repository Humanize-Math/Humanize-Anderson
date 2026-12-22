import Critical.ClockWickLeading

/-! The Fourier test left after removing the zero and quadratic terms has a fourth-order zero. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]



namespace Quartic



theorem cosine (x : ℝ) : |Real.cos x - 1 + x^2/2| ≤ x^4 := by
  rw [abs_of_nonneg (by linarith only [Real.one_sub_sq_div_two_le_cos (x:=x)] :
    0 ≤ Real.cos x - 1 + x^2/2)]
  by_cases hx : 1 ≤ |x|
  · have hs : 1 ≤ x^2 := by simpa using pow_le_pow_left₀ zero_le_one hx 2
    linarith only [Real.cos_le_one x,mul_le_mul_of_nonneg_left hs (sq_nonneg x),sq_nonneg x]
  have h := Real.cos_le_one_div_sqrt_sq_add_one
    (x:=x) (by linarith only [abs_lt.mp (not_le.mp hx),Real.two_le_pi])
    (by linarith only [abs_lt.mp (not_le.mp hx),Real.two_le_pi])
  have he : 1/Real.sqrt (x^2+1) ≤ 1 - x^2/2 + x^4 := by
    rw [div_le_iff₀ (by positivity)]
    have hp : 0 ≤ 1 - x^2/2 + x^4 := by nlinarith only [sq_nonneg (x^2-1/4)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ x^10 by positivity, show 0 ≤ x^6 by positivity,
      show 0 ≤ x^4 by positivity]
  linarith only [h,he]

theorem phase_cost {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |1-Real.exp a*Real.cos x-(x^2/2-a)| ≤ Real.exp a*(2*(a^2+x^4)) := by
  let E := Real.exp a
  have he : 0 < E := Real.exp_pos _
  have h₀ : a+1 ≤ E := Real.add_one_le_exp a
  have h₁ : E-1 ≤ E*a := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) he.le
    rw [show Real.exp (-a)*E = 1 by rw [Real.exp_neg];exact inv_mul_cancel₀ he.ne'] at hh
    linarith only [hh]
  have h₂ : E-1-a ≤ E*a^2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₁ ha]
  have h₄ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)
  have h₅ := mul_nonneg (by linarith only [h₀,ha] : 0 ≤ E-1) (sq_nonneg x)
  have h₆ := mul_nonneg he.le (sq_nonneg (a-x^2))
  rw [abs_le]
  change -(E * _) ≤ 1-E*_ - _ ∧ 1-E*_ - _ ≤ E * _
  obtain ⟨hl,hu⟩ := abs_le.mp (cosine x)
  constructor <;> linarith only [h₄,h₅,h₆,h₀,h₂,
    mul_le_mul_of_nonneg_left hl he.le,mul_le_mul_of_nonneg_left hu he.le,
    mul_nonneg he.le (sq_nonneg a),mul_nonneg he.le (by positivity : 0 ≤ x^4)]

def face (a : Coordinates 4) (q : ℝ) : KineticMatrix :=
  Matrix.of (fun i j => a i*a j/2 - if i=j then q/8 else 0)

theorem face_symm (a : Coordinates 4) (q : ℝ) (i j) : face a q i j = face a q j i := by
  simp only [face,Matrix.of_apply]
  simp only [mul_comm (a i),eq_comm (a:=i)]

theorem face_axis (a : Coordinates 4) (q : ℝ) (k : Grid 4) :
    axisValue (face a q) k = (periodicFrequency 1 k ⬝ᵥ a)^2/2-Projection.rate k*q := by
  let y := periodicFrequency 1 k
  have hr : (∑ i, ∑ j, (a i*a j/2)*y i*y j) = (y ⬝ᵥ a)^2/2 := by
    simp only [sq,dotProduct,Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  change (∑ i, ∑ j, (face a q i j)*y i*y j) = (y ⬝ᵥ a)^2/2-(∑ i, y i^2)/8*q
  simp only [face,Matrix.of_apply,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,
    ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [hr,Finset.sum_div,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Quartic
end Character
end Critical.TwoLoop.Physical
