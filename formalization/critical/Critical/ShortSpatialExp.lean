import Critical.ShortSpatialTail

/-! A fixed exponential moment controls both the exterior error in
the short expansion and the envelope for the terminal equation. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w)
local notation "τ" => (volume : Measure UnitTorus)

def envelope (w c : ℝ) (x : UnitTorus) :=
  weight₁₀ w x * Real.exp (-(c*(dist x 0/w)))

variable {c N B : ℝ}
include hw
theorem envelope_pos (c : ℝ) (x : UnitTorus) : 0 < envelope w c x :=
  mul_pos (weight_pos hw x) (Real.exp_pos _)

theorem envelope_cont (c : ℝ) : Continuous (envelope w c) :=
  (weight_cont hw).mul (continuous_const.mul
    ((continuous_id.dist continuous_const).div_const w)).neg.rexp

theorem envelope_l2 (hc : 0 < c) : Real.sqrt (∫ x, ‖envelope w c x‖^2) ≤ w^2 := by
  refine (Real.sqrt_le_sqrt ?_).trans (weight_l2 hw)
  have he (f : UnitTorus → ℝ) (h : Continuous f) : Integrable (fun x => ‖f x‖^2) τ :=
    (h.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (he _ (envelope_cont hw c)) (he _ (weight_cont hw)) ?_
  intro x
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [envelope,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))

theorem envelope_out (hc : 0 < c) (hn : 1 ≤ N) (x : UnitTorus)
    (hx : x ∉ inputBall N w) : ‖envelope w c x‖ ≤ Real.exp (-(c*N^2)) := by
  have hh : N^2 ≤ dist x 0/w := (le_div_iff₀ hw).mpr
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide : 2 ≤ 3)) hw.le).trans
      (le_of_not_ge hx))
  rw [Real.norm_of_nonneg (envelope_pos hw _ _).le,envelope]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (weight_small hw x)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hh hc.le)))

def priced (w c : ℝ) (v : UnitTorusL2) (x : UnitTorus) :=
  (envelope w c x)⁻¹ * ‖v x‖

theorem priced_mem (c : ℝ) (v : UnitTorusL2) : MemLp (priced w c v) 2 τ := by
  have hi : Continuous (fun x => (envelope w c x)⁻¹) :=
    (envelope_cont hw c).inv₀ (fun x => (envelope_pos hw c x).ne')
  have hh : MemLp (fun x => (envelope w c x)⁻¹) ⊤ τ :=
    hi.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (Lp.memLp v).norm.mul' hh

theorem priced_eq (c : ℝ) (v : UnitTorusL2) (x : UnitTorus) :
    ‖v x‖ = ‖envelope w c x‖ * ‖priced w c v x‖ := by
  have hp := envelope_pos hw c x
  rw [priced,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (by positivity),
    mul_inv_cancel_left₀ hp.ne']

def WeightedSize (w c : ℝ) (v : UnitTorusL2) := Real.sqrt (∫ x, ‖priced w c v x‖^2)

theorem priced_out (hc : 0 < c) (hn : 1 ≤ N) (v : UnitTorusL2) (h : WeightedSize w c v ≤ B) :
    Real.sqrt (∫ x in (inputBall N w)ᶜ, ‖v x‖^2 ∂τ) ≤ Real.exp (-(c*N^2))*B := by
  let e := Real.exp (-(c*N^2))
  have hi := (priced_mem hw c v).integrable_norm_pow (p := 2) (by decide)
  have hp := (Real.sqrt_nonneg _).trans h
  have he : 0 ≤ e := (Real.exp_pos _).le
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg he hp,?_⟩
  have hh := (Real.sqrt_le_iff.mp h).2
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [← integral_const_mul]
  have hs := (show MeasurableSet (inputBall N w) from measurableSet_closedBall).compl
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s := (inputBall N w)ᶜ))
    (.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hi.const_mul _))
  refine setIntegral_mono_on ((Lp.memLp v).integrable_norm_pow
    (p := 2) (by decide)).integrableOn (hi.const_mul _).integrableOn hs ?_
  intro x hx
  rw [← mul_pow,priced_eq hw c v x]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (envelope_out hw hc hn x hx) (norm_nonneg _)) _

end Critical.ShortTest.ShortAt
