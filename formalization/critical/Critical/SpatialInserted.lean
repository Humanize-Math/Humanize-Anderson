import Critical.SpatialSeparated

/-! The wide exclusion of activations absorbs every insertion,
uniformly even when the ratio to the test radius is exponential. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {U' : UnitTorusOperator} {E F : Set UnitTorus} {hE : MeasurableSet E} {hF : MeasurableSet F}

def insCost (q : Plan β) := 2/β*(4*q.setup.M)*(1/β)

theorem insCost_nn (q : Plan β) : 0 ≤ insCost q := by
  have := q.beta
  have := q.setup.nonneg
  unfold insCost
  positivity

theorem discard (hk : 0 < κ) (q : Plan β) :
    ∀ᶠ N : ℝ in atTop,
    20 ≤ N ∧ insCost q * Real.exp (-(κ*N^3))*Real.exp (2*N) ≤ N^(-2:ℝ) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) 1 zero_lt_one).const_mul
    (insCost q)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (20:ℝ),
    eventually_ge_atTop (3/κ)] with N hN h₁ h₂
  have hn : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn
  have hc : 3*N ≤ κ*N^3 := by
    have hh := (div_le_iff₀' hk).mp h₂
    have hd := mul_le_mul_of_nonneg_right hh hp.le
    rw [mul_assoc,← sq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide : 2 ≤ 3)) hk.le)
  refine ⟨h₁,?_⟩
  rw [mul_assoc,← Real.exp_add,Real.rpow_neg hp.le,← one_div,le_div_iff₀ (by positivity)]
  have he := Real.exp_le_exp.mpr (show -(κ*N^3)+2*N ≤ -1*N by linarith only [hc])
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (insCost_nn q)) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) hN.le

theorem wide_decay (hk : 0 ≤ κ) (hn : 20 ≤ N) :
    Real.exp (κ*(1+2*Real.pi*(24*N^3)))*Real.exp (-(κ*2*(24*N^4)/3))
      ≤ Real.exp (-(κ*N^3)) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₀ : 1 ≤ N^3 := one_le_pow₀ (by linarith)
  have he : 0 ≤ N^3 := zero_le_one.trans h₀
  have hh : 1+2*Real.pi*(24*N^3)-2*(24*N^4)/3 ≤ -N^3 := by
    linarith only [h₀,mul_le_mul_of_nonneg_right hn he,
      mul_le_mul_of_nonneg_right Real.pi_le_four he]
  linarith only [mul_le_mul_of_nonneg_left hh hk]

theorem wide_step (q : Plan β) (hk : 0 < κ) (hn : 20 ≤ N)
    (hs : Small s) (ht : Small t) (hw : Real.exp (-N) ≤ w)
    (ha : insCost q * Real.exp (-(κ*N^3))*Real.exp (2*N) ≤ N^(-2:ℝ))
    (hV : V.adjoint = V)
    (hm : ‖V‖ ≤ 4*q.setup.M/t^2)
    (hz : ∀ u : UnitTorusL2, (∀ᵐ y ∂ν, y ∉ Metric.closedBall (0:UnitTorus) (24*N^4*t) →
      u y = 0) → V u = 0)
    (hh : ‖U‖ ≤ s^2/β)
    (hg : ∀ u, W 0 t κ (U' u) ≤ 2/β*t^2*W 0 t κ u)
    (he : E ⊆ Metric.closedBall (0:UnitTorus) (24*N^3*t)) :
    ‖cellProject E hE * ShortLift.R w U' * (((w^2:ℝ):ℂ) • V) *
      ShortLift.R w U * cellProject F hF‖ ≤ N^(-2:ℝ) := by
  have hβ := q.beta
  have hM := q.setup.nonneg
  have h₁ := hs.pos
  have h₂ := ht.pos
  have h₃ := (Real.exp_pos _).trans_le hw
  have h₄ : 0 < N := by linarith only [hn]
  refine op_unit _ (by positivity) ?_
  intro f hf
  let g := cellProject F hF f
  let u := U g
  have hu : ‖u‖ ≤ 1/β := by
    refine ((U.le_of_opNorm_le hh g).trans (mul_le_of_le_one_right
      (by positivity) ((cell_contraction _ _).trans hf))).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_one₀ h₁.le hs.unit) hβ.le
  have hv := (V.le_of_opNorm_le hm u).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  have hd := (removed ht hk.le hV hz u).trans (mul_le_mul_of_nonneg_left hv
    (Real.exp_pos _).le)
  have h₅ := (hg (V u)).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have h₆ := (cell_inner hE ht hk.le he (U' (V u))).trans
    (mul_le_mul_of_nonneg_left h₅ (Real.exp_pos _).le)
  have hr : (w^2)⁻¹ ≤ Real.exp (2*N) := by
    rw [← one_div,div_le_iff₀ (sq_pos_of_pos h₃)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hw 2) (Real.exp_pos _).le)
    rw [sq,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
    linarith
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
    ShortLift.R,map_smul,smul_smul,← Complex.ofReal_mul,
    mul_inv_cancel₀ (sq_pos_of_pos h₃).ne',Complex.ofReal_one,mul_one]
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ (w^2)⁻¹)).trans ?_
  refine le_trans ?_ ((mul_le_mul (mul_le_mul_of_nonneg_left (wide_decay hk.le hn)
    (insCost_nn q)) hr (by positivity) (mul_nonneg (insCost_nn q)
      (Real.exp_pos _).le)).trans ha)
  unfold insCost
  exact le_of_eq (by field_simp; ring)

end Critical.Shield.Spatial
