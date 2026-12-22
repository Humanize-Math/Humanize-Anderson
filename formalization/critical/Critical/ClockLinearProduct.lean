import Critical.ClockLinearIteration

/-! The second pass uses the scalar gain only on the small first-pass error. -/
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





namespace Coefficient


variable {z H : ℝ}


open Stable



structure Fine (r : v.Retained) (G : KineticMatrix) (j : ℕ) (t z H : ℝ) : Prop extends
    Small r G j t z where
  nonneg : 0 ≤ H
  margin : z^640 ≤ 100*H
  main : ∀ k, |gauss G (radiusTime t) (1/2) k*
    (thirdRatio r j t k - primary G (radiusTime t) k)| ≤ 32*H+2*z^200
  integral : |J r j G t-16*κ| ≤ 60000*(H+z^200)
  mass : |Pin.bulk r G j t| ≤ 2*(H/100000)
  thermal : ∀ k, |gauss G (radiusTime t) (1/2) k * edgeError r G j t k| ≤ 126*(H/100000)
  formula : loopRate r j t = (J r j G t-16*κ)*B r j G t+8*Pin.bulk r G j t+8*κ*B r j G t
  symbol : v.p.a.ω = matrixSymbol G

namespace Fine

variable (h : Fine r G j t z H)
include h

theorem floor : z^690 ≤ H/10000000000 := by
  linarith only [h.toSmall.mono 641 690 (by decide),h.margin,
    mul_le_mul_of_nonneg_right h.upper (pow_nonneg h.positive.le 640)]

theorem scalar_error : |B r j G t*(J r j G t-16*κ)| ≤ H/10000 := by
  rw [abs_mul]
  apply (mul_le_mul h.b h.integral (abs_nonneg _) (pow_nonneg h.positive.le _)).trans
  have hh : z^490 ≤ 1/1000000000000 := by
    linarith only [h.toSmall.mono 1 490 (by decide),h.upper]
  linarith only [h.floor,mul_le_mul_of_nonneg_right hh h.nonneg,h.nonneg]

theorem factor_bound (k) : |factor r j t k| ≤ 40*z^490+H/1000 := by
  have he : |κ*B r j G t| ≤ z^490 := by
    rw [abs_mul,abs_of_pos κ_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) κ_le).trans h.b
  rw [factor,h.formula,abs_le]
  constructor <;> linarith only [abs_le.mp h.scalar_error,abs_le.mp h.mass,abs_le.mp he,
    abs_le.mp (h.edge k),abs_le.mp (h.edge 0),h.nonneg,pow_nonneg h.positive.le 490]

theorem iteration (k) :
    |gauss G (radiusTime t) (1/2) k*factor r j t k*
      (thirdRatio r j t k-primary G (radiusTime t) k)| ≤ H/10 := by
  rw [mul_comm _ (factor r j t k),mul_assoc,abs_mul]
  apply (mul_le_mul_of_nonneg_left (h.main k) (abs_nonneg _)).trans
  rw [mul_add]
  have h₀ := mul_le_mul_of_nonneg_right (h.toSmall.tiny_cost k) h.nonneg
  have h₁ := mul_le_mul_of_nonneg_right (h.factor_bound k) (pow_nonneg h.positive.le 200)
  have h₂ : z^200 ≤ 1 := by linarith only [h.toSmall.mono 0 200 (by decide)]
  linarith only [h.floor,h₀,h₁,mul_le_mul_of_nonneg_left h₂ h.nonneg,h.nonneg]

theorem correction (k) :
    |gauss G (radiusTime t) (1/2) k*(factor r j t k-target r G j t k)| ≤ H/100 := by
  let w := gauss G (radiusTime t) (1/2) k
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith only [arg_nonneg h.kernel (Mass.pos t) k])
  have hx (x : ℝ) : |w*x| ≤ |x| := by
    rw [abs_mul,abs_of_pos (show 0 < w from Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hw
  change |w*_| ≤ _
  rw [identity h.formula h.symbol,abs_le]
  have he : |w*edgeError r G j t k| ≤ _ := h.thermal k
  constructor <;> linarith only [abs_le.mp ((hx _).trans h.mass),abs_le.mp he,
    abs_le.mp ((hx _).trans h.scalar_error),h.nonneg]

theorem linear : ThirdSize G t (linearError r G j t) H := by
  intro k
  let w := gauss G (radiusTime t) (1/2) k
  have h₀ := mul_le_mul (h.correction k) (primary_bound h.kernel (Mass.pos t) k)
    (abs_nonneg _) (div_nonneg h.nonneg (by norm_num))
  rw [← abs_mul] at h₀
  have he : w*linearError r G j t k =
      w*factor r j t k * (thirdRatio r j t k-primary G (radiusTime t) k) +
      (w*(factor r j t k-target r G j t k))*primary G (radiusTime t) k := by
    unfold linearError linearTarget factor target primary
    ring
  change |w*linearError r G j t k| ≤ _
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add (h.iteration k) h₀).trans (by linarith only [h.nonneg]))

end Fine
end Coefficient
end Character
end Critical.TwoLoop.Physical
