import Critical.AlarmFluxStability
import Critical.JointOffRough

/-! The kernel of the marked observable is the Gram matrix of
distorted heat vectors. Its normalization here gives it the same
deterministic scale as the ordinary two-point kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Decay Collar

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ D H c : ℝ} {ht : 0 < t}
  {x y z : UnitTorus} {j : ℕ}


def product {s : ℝ} (p : Medium a d s δ) : UnitTorusOperator :=
  (1-p.U*p.step.R)*(1-p.step.R*p.U)

theorem product_pair {s : ℝ} (p : Medium a d s δ) (u v : UnitTorusL2) :
    ⟪u,product p v⟫_ℂ = ⟪p.state u,p.state v⟫_ℂ := by
  change ⟪u,p.state v - p.U (p.step.R (p.state v))⟫_ℂ =
    ⟪u - p.step.R (p.U u),p.state v⟫_ℂ
  rw [inner_sub_left,inner_sub_right,p.R_symm,p.symm]

theorem product_symm {s : ℝ} (p : Medium a d s δ) (u v : UnitTorusL2) :
    ⟪product p u,v⟫_ℂ = ⟪u,product p v⟫_ℂ := by
  rw [← inner_conj_symm,product_pair,product_pair,inner_conj_symm]

def slot (ht : 0 < t) (p : Medium a d (w^2) δ) : Test :=
  (w^2)⁻¹ • raw ht (product p)

def vector (ht : 0 < t) (p : Medium a d (w^2) δ) (x : UnitTorus) :=
  p.step.R (principal a d w ht x)

theorem slot_eq (ht : 0 < t) (p : Medium a d (w^2) δ) (x y : UnitTorus) :
    slot ht p (x,y) = (w^2)⁻¹ * (⟪vector ht p x,vector ht p y⟫_ℂ).re := by
  change (w^2)⁻¹ * (⟪physicalHeatVector ht x,product p (physicalHeatVector ht y)⟫_ℂ).re = _
  rw [product_pair]
  change (w^2)⁻¹ * (⟪p.state (physicalHeatDomain ht x),p.state (physicalHeatDomain ht y)⟫_ℂ).re = _
  rw [p.solve,p.solve]
  rfl

theorem vector_norm (b : Sources a d w ht C γ) (hw : 0 < w) (hd : 0 < δ)
    (p : Medium a d (w^2) δ) (x : UnitTorus) :
    ‖vector ht p x‖ ≤ (C/δ)*w⁻¹^2 := by
  have hc := b.size
  exact (p.step.R.le_opNorm _).trans ((mul_le_mul (p.R_norm hd) (b.base x)
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring))

def tip (δ C κ : ℝ) := 2*(Real.exp (1+κ)+1)*C/δ

theorem vector_close (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p : Medium a d (w^2) δ) (hp : p.Localize κ) (hr : 0 ≤ R) (x : UnitTorus) :
    Close (vector ht p x) x (48*(R*w))
      (tip δ C κ*w⁻¹^2*Real.exp (-(min κ γ*R))) := by
  have hh := Close.shell_bound hw hu hk hr ((dist_self x).trans_le (mul_nonneg hr hw.le))
    (b.base x) (b.baseClose _ _ hr)
  have he := hp.close hd hh
  convert he using 1
  unfold tip
  field_simp
  ring

def farCost (δ C κ : ℝ) := 2*(tip δ C κ)*(C/δ) + (C/δ)^2

theorem slot_abs (b : Sources a d w ht C γ) (hw : 0 < w) (hd : 0 < δ)
    (p : Medium a d (w^2) δ) (x y : UnitTorus) :
    |slot ht p (x,y)| ≤ (C/δ)^2*w⁻¹^6 := by
  have hc := b.size
  rw [slot_eq,abs_mul,abs_of_pos (by positivity : 0 < (w^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (vector_norm b hw hd p x) (vector_norm b hw hd p y)
      (norm_nonneg _) (by positivity)))) (by positivity)).trans_eq ?_
  rw [← inv_pow]
  ring

theorem far (b : Sources a d w ht C γ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (p : Medium a d (w^2) δ) (hp : p.Localize κ) (x y : UnitTorus) :
    |slot ht p (x,y)| ≤ farCost δ C κ*w⁻¹^6*Real.exp (-(min κ γ/128*(dist x y/w))) := by
  have hc := b.size
  have htip : 0 ≤ tip δ C κ := by unfold tip; positivity
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h|h
  · rw [← h,zero_div,mul_zero,neg_zero,Real.exp_zero,mul_one]
    exact (slot_abs b hw hd p x y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  let T := dist x y/w/128
  have hT : 0 ≤ T := by unfold T; positivity
  have sep : 48*(T*w) + 48*(T*w) < dist x y := by
    rw [show T*w = dist x y/128 by unfold T; field_simp; ring]
    linarith only [h]
  have h₁ := vector_close b hw hu hd hk p hp hT x
  have h₂ := vector_close b hw hu hd hk p hp hT y
  have he := (h₁.inner h₂ sep).trans (add_le_add
    (mul_le_mul_of_nonneg_left (vector_norm b hw hd p y) (by positivity))
    (mul_le_mul_of_nonneg_right (vector_norm b hw hd p x) (by positivity)))
  rw [slot_eq,abs_mul,abs_of_pos (by positivity : 0 < (w^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans he) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg (C/δ)))
      (by positivity)) (Real.exp_pos _).le)
  rw [show min κ γ/128*(dist x y/w) = min κ γ*T by unfold T; ring,← inv_pow]
  exact le_of_eq (by ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

