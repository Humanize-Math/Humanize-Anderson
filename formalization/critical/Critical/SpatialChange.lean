import Critical.SpatialWeights
import Critical.SpatialRow

/-! A pointwise increment for the actual anisotropic heat tests.
Only the local size of the normalized quarter kernel and the
unscreened residual of the earlier equation enter the right side. -/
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
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t η δ b γ K B : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
  (y : Contact Z δ) (z : Z)

theorem Smooth.heat_bound (h : Smooth s κ C) (ht : 0 < t) (hu : t ≤ s^2) (x) (u) :
    W x s κ (heat (matrixHeat G hG) t u) ≤ 2*C*W x s κ u := by
  rw [heat_eq _ ht]
  exact (h.corr hG ht hu _ _).trans ((mul_le_mul_of_nonneg_left (h.free hG ht hu x u)
    (div_nonneg h.nn ht.le)).trans_eq (by field_simp; ring))

theorem solve_bound (ha : y.a = matrixHeat G hG) (hs : 0 < s) (hS : y.S = s^2)
    (h : Smooth s κ C) (hg : y.WeightedGreen s κ z) (u : UnitTorusDomain) (x : UnitTorus) :
    W x s κ u ≤ 6*C/δ * W x s κ (heat y.a (y.S/2) u) +
      (2/δ*s^2) * W x s κ (y.b.A z u) := by
  let v := heat y.a (y.S/2) u
  have hn := h.nn
  have hd := y.pos
  have h₀ : W x s κ (Contact.diff y.a y.S v) ≤ (C/(s^2/2)+C/s^2) * W x s κ v := by
    rw [Contact.diff,ha,hS,ContinuousLinearMap.sub_apply,W,map_sub,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.corr hG (half_pos (sq_pos_of_pos hs))
      (half_le_self (sq_nonneg _)) x v) (h.corr hG (sq_pos_of_pos hs) le_rfl x v))
  conv_lhs => rw [solve_diff y z u]
  refine (W_add _ _ _ _ _).trans (add_le_add ((hg x _).trans ?_) (hg x _))
  exact (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2/δ*s^2)).trans_eq
    (by change _ = _ * W x s κ v; field_simp; ring)

theorem increment_point (ha : y.a = matrixHeat G hG) (ht : 0 < t) (hS : y.S = 3*t)
    (u : UnitTorusDomain) (x : UnitTorus) :
    value hG ht u x - value hG (by positivity : 0 < 4*t) u x =
      (y.S:ℂ)⁻¹ * value hG (by linarith : 0 < t-y.S/4)
        (green y.a y.S (slot y z (heat y.a (y.S-y.S/4) u))) x +
      value hG ht (y.G z (y.b.A z u)) x := by
  let v := green y.a y.S (slot y z (heat y.a (y.S-y.S/4) u))
  let w := y.G z (y.b.A z u)
  have he := slot_split y z ht hS u
  change _ = ((y.S:ℂ)⁻¹) • heat y.a (t-y.S/4) v + heat y.a t w at he
  rw [ha] at he
  refine congrFun (Measure.eq_of_ae_eq (μ := ν) ?_ ((value_continuous hG ht _).sub
    (value_continuous hG (by positivity : 0 < 4*t) _))
    ((continuous_const.mul (value_continuous hG (by linarith : 0 < t-y.S/4) v)).add
      (value_continuous hG ht w))) x
  have hr := congrArg (fun u : UnitTorusL2 => (u : UnitTorus → ℂ)) he
  let T := heat (matrixHeat G hG)
  filter_upwards [value_ae hG ht u,value_ae hG (by positivity : 0 < 4*t) u,
    value_ae hG (by linarith : 0 < t-y.S/4) v,value_ae hG ht w,
    Lp.coeFn_sub (T t u) (T (4*t) u), Lp.coeFn_smul ((y.S:ℂ)⁻¹) (T (t-y.S/4) v),
    Lp.coeFn_add (((y.S:ℂ)⁻¹) • T (t-y.S/4) v) (T t w)] with p h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have hh := congrFun hr p
  change (T t u - T (4*t) u : UnitTorusL2) p =
    (((y.S:ℂ)⁻¹) • T (t-y.S/4) v + T t w : UnitTorusL2) p at hh
  rw [h₄,Pi.sub_apply,h₆,Pi.add_apply,h₅,Pi.smul_apply,smul_eq_mul] at hh
  simp only [h₀,h₁,h₂,h₃]
  exact hh

end Critical.Shield.Spatial
