import PaperAlignment.TalentiKinetic
import PaperAlignment.PaperParameters

/-! Linear changes of variables for the weak four-dimensional Sobolev estimate. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix TwoLoop.Quadrature
open scoped Matrix ENNReal
set_option maxHeartbeats 950000


variable {B G : KineticMatrix}


variable {u : X → ℝ} {du : Fin 4 → X → ℝ}



open Critical.Shield.Prescribed

def sharpConstant (G : KineticMatrix) :=
  Real.sqrt sobolevSq * Real.sqrt (Real.sqrt G.det)

def leading (G : KineticMatrix) (x t : ℝ) : ℝ :=
  1 / (dPaper G * (1+x-t))

def budget (G : KineticMatrix) (ν x t : ℝ) :=
  (1-ν)*sobolevSq*Real.sqrt G.det/(2*leading G x t)

theorem constant_sq (G : KineticMatrix) :
    (sharpConstant G)^2 = sobolevSq * Real.sqrt G.det := by
  have hS : 0 ≤ sobolevSq := by unfold sobolevSq; positivity
  rw [sharpConstant,mul_pow,Real.sq_sqrt hS,Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem leading_pos (hg : 0 < G.det) {x t : ℝ} (ht : t < 1+x) : 0 < leading G x t := by
  have hx := sub_pos.mpr ht
  unfold leading dPaper
  positivity

theorem sharp_ratio (hg : 0 < G.det) (x t : ℝ) :
    sobolevSq * Real.sqrt G.det / (2 * leading G x t) = 8/3*(1+x-t) := by
  have hh := (Real.sqrt_pos.mpr hg).ne'
  have hp := Real.pi_pos.ne'
  unfold leading dPaper sobolevSq
  simp only [div_eq_mul_inv,one_mul,_root_.mul_inv_rev,inv_inv]
  field_simp
  <;> ring

theorem budget_eq (hg : 0 < G.det) (ν x t : ℝ) :
    budget G ν x t = (1-ν)*(8/3)*(1+x-t) := by
  unfold budget
  rw [mul_assoc (1-ν),mul_div_assoc,sharp_ratio hg,mul_assoc]

theorem budget_margin (hg : 0 < G.det) {α x t : ℝ} (ha : 0 < α)
    (hx : |x| ≤ α/50) (ht : 3*α/4 ≤ 1-t) :
    2*(1-t)+α/4 < budget G (1/100) x t := by
  rw [budget_eq hg]
  linarith only [ha,(abs_le.mp hx).1,ht]

theorem budget_small {ν x t a : ℝ} (hg : 0 < G.det) (ht : t < 1+x) (hn : ν ≤ 1)
    (h : a^2 ≤ 2*budget G ν x t*leading G x t) :
    a ≤ Real.sqrt (1-ν)*sharpConstant G := by
  have hv := (leading_pos hg ht).ne'
  have hh : 2*budget G ν x t*leading G x t = (1-ν)*(sharpConstant G)^2 := by
    rw [constant_sq,budget]
    field_simp
    ring
  apply le_of_sq_le_sq _ (by unfold sharpConstant;positivity)
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hn),← hh]
  exact h

end Critical.Modes.Anisotropic
