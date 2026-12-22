import Critical.SpatialFourthQuadratic
import Critical.SpatialFourthMultiplier

/-! A bilinear response to a single real insertion with two weightedColumn solution columns. -/
noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
open Method.Vary.Gauge.Room
local instance annFreeGradWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "V" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {u v : V} {x y : UnitTorus} {κ r B : ℝ}

def radial (κ r : ℝ) (x : UnitTorus) : C(UnitTorus, ℂ) :=
  ⟨fun z => (Real.exp (3*κ*(dist z x / r)) : ℂ), by fun_prop⟩

def weightedColumn (κ r : ℝ) (x : UnitTorus) (u : V) :=
  torusMultiplication (radial κ r x) u

def weightedEnergy (κ r : ℝ) (x : UnitTorus) (Q : C(UnitTorus, ℝ)) :=
  Gate.energy (⟨fun z => Real.exp (-κ*(dist z x / r))*Q z, by fun_prop⟩ : C(UnitTorus,ℝ))

theorem bill_nn (κ r : ℝ) (x : UnitTorus) (Q : C(UnitTorus, ℝ)) :
    0 ≤ weightedEnergy κ r x Q := Gate.energy_nn _

private def discount (κ r : ℝ) (x y : UnitTorus) (Q : C(UnitTorus, ℝ)) :
    C(UnitTorus, ℂ) :=
  ⟨fun z => ((Real.exp (2*κ*(dist x y/r)-3*κ*(dist z x/r)-3*κ*(dist z y/r))*Q z :
    ℝ):ℂ), by fun_prop⟩

private theorem discount_size (hk : 0 ≤ κ) (hr : 0 < r) (x y : UnitTorus)
    (Q : C(UnitTorus, ℝ)) :
    (∫ z, ‖discount κ r x y Q z‖^2 ∂ν) ≤ weightedEnergy κ r x Q ^ 2 := by
  let F : C(UnitTorus,ℝ) := ⟨fun z => Real.exp (-κ*(dist z x / r))*Q z, by fun_prop⟩
  change _ ≤ Gate.energy F ^ 2
  rw [Gate.energy_sq]
  have hi : Integrable (fun z => (F z)^2) ν :=
    (F.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
  filter_upwards with z
  have ht := dist_triangle x z y
  rw [dist_comm x z] at ht
  have hl := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hr.le) hk
  rw [add_div,mul_add] at hl
  have hp := mul_nonneg hk (div_nonneg (dist_nonneg (x:=z) (y:=y)) hr.le)
  change ‖((Real.exp _ * Q z : ℝ):ℂ)‖^2 ≤ (Real.exp _ * Q z)^2
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (by linarith only [hl,hp])) _) (sq_nonneg _)

private theorem bill_identity (κ r : ℝ) (x y : UnitTorus)
    (Q : C(UnitTorus,ℝ)) (u v : V) :
    ⟪torusMultiplication (discount κ r x y Q) (weightedColumn κ r x u),
      weightedColumn κ r y v⟫_ℂ =
    (Real.exp (2*κ*(dist x y/r)):ℂ) * ⟪perturbing Q u,v⟫_ℂ := by
  unfold weightedColumn perturbing
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe (discount κ r x y Q)
    (torusMultiplication (radial κ r x) u),torusMultiplication_coe (radial κ r x) u,
    torusMultiplication_coe (radial κ r y) v,torusMultiplication_coe (extendField Q) u]
    with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  simp only [discount,radial,extendField,ContinuousMap.coe_mk,RCLike.inner_apply,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  have hz : (Real.exp (2*κ*(dist x y/r) - 3*κ*(dist z x/r) - 3*κ*(dist z y/r)):ℂ) *
      (Real.exp (3*κ*(dist z x/r)):ℂ) * (Real.exp (3*κ*(dist z y/r)):ℂ) =
      (Real.exp (2*κ*(dist x y/r)):ℂ) := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add]
    ring_nf
  linear_combination (v z * conj (u z) * (Q z:ℂ)) * hz

theorem weighted_insertion (hk : 0 ≤ κ) (hr : 0 < r)
    (hu : Cost (weightedColumn κ r x u) B) (hv : Cost (weightedColumn κ r y v) B)
    (Q : C(UnitTorus,ℝ)) :
    ‖⟪perturbing Q u,v⟫_ℂ‖ ≤
      weightedEnergy κ r x Q * Real.sqrt B * Real.exp (-(2*κ)*(dist x y/r)) := by
  have h := hu.bilinear hv _ (bill_nn κ r x Q) (discount_size hk hr x y Q)
  rw [bill_identity,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact h

end Critical.Shield.Spatial.Fourth
