import Critical.GapIMS
import Critical.GapSymbol
import FixedMass.RareHeatCommutator
import FixedMass.PhysicalCutoffIncrement
import FixedMass.ScreeningWeightedSchur

/-!
# Cutting off the actual heat kernel in the screening step

For the heat time σ = (w/n)² and a cutoff equal to one for distances
at most w/20, the discarded mass is bounded by 4 exp(−n²/3200) in
both variables. The loss of the mass factor is estimated separately.
-/
noncomputable section
namespace Critical.Screen
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace CutHeat
variable {σ : ℝ} {χ : UnitTorus × UnitTorus → ℝ}

def H (σ : ℝ) (z : UnitTorus × UnitTorus) := compactTorusHeat4 1 σ (z.1-z.2)

theorem heat_nonneg (σ : ℝ) (z : UnitTorus × UnitTorus) : 0 ≤ H σ z :=
  periodHeat4Real_nonneg _ _ _

theorem heat_norm (σ : ℝ) (z : UnitTorus × UnitTorus) :
    ‖torusHeatKernel 1 σ z‖ = H σ z := by
  change ‖(H σ z : ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (heat_nonneg _ _)]

theorem row_mass (hσ : 0 < σ) (x : UnitTorus) : (∫ y : UnitTorus, H σ (x,y)) = 1 := by
  simp only [H]
  simp_rw [show ∀ y : UnitTorus, compactTorusHeat4 1 σ (x-y) =
    compactTorusHeat4 1 σ (y-x) by intro y; rw [← neg_sub,compactTorusHeat4_even]]
  rw [integral_sub_right_eq_self,compactTorusHeat4_mass 1 hσ]

theorem column_mass (hσ : 0 < σ) (y : UnitTorus) : (∫ x : UnitTorus, H σ (x,y)) = 1 := by
  simp only [H]
  rw [integral_sub_right_eq_self,compactTorusHeat4_mass 1 hσ]

private theorem dominated {Q : UnitTorus × UnitTorus → ℝ} {C : ℝ}
    (hσ : 0 < σ) (hQ : ∀ z, 0 ≤ Q z) (hu : ∀ z, Q z ≤ C * H σ z) :
    (∀ x : UnitTorus, (∫ y : UnitTorus, Q (x,y)) ≤ C) ∧
    (∀ y : UnitTorus, (∫ x : UnitTorus, Q (x,y)) ≤ C) := by
  have hc : Continuous (H σ) :=
    (uvCompactTorusHeat4_continuous hσ).comp (continuous_fst.sub continuous_snd)
  constructor
  · intro x
    have he : Continuous (fun y : UnitTorus => C * H σ (x,y)) :=
      continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))
    have hi := he.integrable_of_hasCompactSupport (μ := (volume : Measure UnitTorus))
      (HasCompactSupport.of_compactSpace _)
    refine (integral_mono_of_nonneg (.of_forall fun y => hQ (x,y)) hi
      (.of_forall fun y => hu (x,y))).trans_eq ?_
    rw [integral_const_mul,row_mass hσ,mul_one]
  · intro y
    have he : Continuous (fun x : UnitTorus => C * H σ (x,y)) :=
      continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))
    have hi := he.integrable_of_hasCompactSupport (μ := (volume : Measure UnitTorus))
      (HasCompactSupport.of_compactSpace _)
    refine (integral_mono_of_nonneg (.of_forall fun x => hQ (x,y)) hi
      (.of_forall fun x => hu (x,y))).trans_eq ?_
    rw [integral_const_mul,column_mass hσ,mul_one]

def kernel (σ : ℝ) (χ : UnitTorus × UnitTorus → ℝ) (z : UnitTorus × UnitTorus) :=
  (χ z : ℂ) * torusHeatKernel 1 σ z

def tail (σ : ℝ) (χ : UnitTorus × UnitTorus → ℝ) (z : UnitTorus × UnitTorus) :=
  (1-χ z)*H σ z

theorem kernel_measurable (σ : ℝ) (hm : Measurable χ) :
    Measurable (kernel σ χ) :=
  (Complex.continuous_ofReal.measurable.comp hm).mul (torusHeatKernel_measurable _)

theorem kernel_norm_le (σ : ℝ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) (z : UnitTorus × UnitTorus) :
    ‖kernel σ χ z‖ ≤ ‖torusHeatKernel 1 σ z‖ := by
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc z).2

theorem tail_eq (σ : ℝ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) (z : UnitTorus × UnitTorus) :
    ‖(torusHeatKernel 1 σ - kernel σ χ) z‖ = tail σ χ z := by
  rw [Pi.sub_apply,kernel,← one_sub_mul,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (hc z).2),
    heat_norm]
  rfl

/-- The spatial operator with kernel χ(x,y) Hσ(x,y). -/
def operator (hσ : 0 < σ) (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) :
    UnitTorusOperator :=
  boundedIntegralKernelOperator (kernel_measurable σ hm)
    (torusHeatKernel_bounded (L := 1) hσ).choose_spec.1
    (fun z => (kernel_norm_le σ hc z).trans
      ((torusHeatKernel_bounded (L := 1) hσ).choose_spec.2 z))

end CutHeat

/-- A spatial truncation of the unmassed heat kernel. The tail bounds
are the only properties of the transition region needed in the estimate. -/
structure CutHeat (σ : ℝ) (hσ : 0 < σ) (Φ : UnitTorusOperator) (ε : ℝ) where
  χ : UnitTorus × UnitTorus → ℝ
  measurable : Measurable χ
  cutoff : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1
  realization : Φ = CutHeat.operator hσ measurable cutoff
  row : ∀ x : UnitTorus, (∫ y : UnitTorus, CutHeat.tail σ χ (x,y)) ≤ ε
  column : ∀ y : UnitTorus, (∫ x : UnitTorus, CutHeat.tail σ χ (x,y)) ≤ ε

namespace CutHeat
variable {σ ε : ℝ} {hσ : 0 < σ} {Φ : UnitTorusOperator} (c : CutHeat σ hσ Φ ε)

include c
theorem nonneg : 0 ≤ ε :=
  (integral_nonneg (fun y : UnitTorus => mul_nonneg (sub_nonneg.mpr (c.cutoff (0,y)).2)
    (heat_nonneg σ (0,y)))).trans (c.row 0)

theorem contract : ‖Φ‖ ≤ 1 := by
  have he (z) : ‖kernel σ c.χ z‖ ≤ 1 * H σ z := by
    rw [one_mul,← heat_norm]
    exact kernel_norm_le σ c.cutoff z
  have h := dominated hσ (fun _ => norm_nonneg _) he
  rw [c.realization,operator]
  exact norm_boundedIntegralKernelOperator_le_of_schur _ _ _ zero_le_one h.1 h.2

theorem tail_bound : ‖torusFourierHeat (L := 1) σ hσ.le - Φ‖ ≤ ε := by
  rw [← torusHeatIntegralOperator_eq_fourier σ hσ,c.realization,
    torusHeatIntegralOperator,operator,boundedIntegralKernelOperator_sub]
  refine norm_boundedIntegralKernelOperator_le_of_schur _ _ _ c.nonneg ?_ ?_
  · intro x
    simp_rw [tail_eq σ c.cutoff]
    exact c.row x
  · intro y
    simp_rw [tail_eq σ c.cutoff]
    exact c.column y

theorem bound : ‖massiveHeat 1 σ hσ - Φ‖ ≤ σ + ε := by
  let T := torusFourierHeat (L := 1) σ hσ.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ T _).trans (add_le_add ?_ c.tail_bound)
  rw [norm_sub_rev,massiveHeat_eq_mass_mul_torusFourierHeat hσ,neg_one_mul]
  change ‖T - (Real.exp (-σ):ℂ) • T‖ ≤ σ
  rw [show T - (Real.exp (-σ):ℂ) • T = ((1-Real.exp (-σ):ℝ):ℂ) • T by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]]
  refine (norm_smul_le ((1-Real.exp (-σ):ℝ):ℂ) T).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hσ.le)))]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hσ.le))) (torusFourierHeat_norm_le σ hσ.le)).trans
      (by linarith only [Real.add_one_le_exp (-σ)])

end CutHeat

namespace CutHeat
variable {χ : UnitTorus × UnitTorus → ℝ} {σ R w n : ℝ}

/-- Outside the unmodified region, compare to the kernel at twice the
heat time. Optimize the exponential weight at R/(4σ). -/
theorem gaussian_tail (hσ : 0 < σ) (hR : 0 < R)
    (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (hcore : ∀ x y, dist x y ≤ R → χ (x,y) = 1) (z : UnitTorus × UnitTorus) :
    tail σ χ z ≤ 4 * Real.exp (-(R^2)/(8*σ)) * H (2*σ) z := by
  have hp := heat_nonneg σ z
  have hd := heat_nonneg (2*σ) z
  by_cases h : dist z.1 z.2 ≤ R
  · rw [tail,hcore z.1 z.2 h,sub_self,zero_mul]
    positivity
  have hle : tail σ χ z ≤ H σ z :=
    mul_le_of_le_one_left hp (sub_le_self 1 (hc z).1)
  let a := R / (4*σ)
  have ha : 0 < a := by unfold a; positivity
  have hw := compactUnitHeat_weight_le_doubled (β := a) hσ zero_lt_one (z.1-z.2)
  simp only [one_pow,mul_one,div_one] at hw
  have hdxy : dist (z.1-z.2) 0 = dist z.1 z.2 := by
    rw [← dist_sub_right z.1 z.2 z.2,sub_self]
  rw [hdxy] at hw
  have hm := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le)
  apply hle.trans
  apply le_of_mul_le_mul_right _ (Real.exp_pos (a*R))
  refine ((mul_le_mul_of_nonneg_left hm hp).trans hw).trans_eq ?_
  have he : 2*σ*a^2 = -(R^2)/(8*σ) + a*R := by unfold a; field_simp; ring
  rw [he,Real.exp_add]
  unfold H
  ring

/-- Both Schur tails follow from the core condition alone. The extra
support and differentiability of a smooth cutoff are not needed here. -/
def of_radius (hσ : 0 < σ) (hR : 0 < R)
    (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (hcore : ∀ x y, dist x y ≤ R → χ (x,y) = 1) :
    CutHeat σ hσ (operator hσ hm hc) (4 * Real.exp (-(R^2)/(8*σ))) := by
  have h := dominated (show 0 < 2*σ by positivity)
    (fun z => mul_nonneg (sub_nonneg.mpr (hc z).2) (heat_nonneg σ z))
    (gaussian_tail hσ hR hc hcore)
  exact ⟨χ,hm,hc,rfl,h.1,h.2⟩

/-- The spatial truncation at w/10 in (T:mask) is equal to one up to
w/20. Its norm error is exponentially small in n², uniformly in w. -/
def of_scale (hw : 0 < w) (hn : 0 < n)
    (hm : Measurable χ) (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1)
    (hcore : ∀ x y, dist x y ≤ w/20 → χ (x,y) = 1) :
    let ht := sq_pos_of_pos (div_pos hw hn)
    CutHeat ((w/n)^2) ht (operator ht hm hc) (4*Real.exp (-(n^2)/3200)) := by
  intro ht
  rw [show -(n^2)/3200 = -((w/20)^2)/(8*(w/n)^2) by field_simp; ring]
  exact of_radius ht (by positivity) hm hc hcore

end CutHeat
end Critical.Screen
