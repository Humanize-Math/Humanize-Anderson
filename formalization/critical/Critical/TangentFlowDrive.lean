import Critical.TangentFlowJet


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowDriveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

def drive (a : RealAxis.HeatSymbol) (v : State) (M : Op) (t : ℝ) (V : Op) (j : I) :=
  -(gradient a v t V j + M (liftWave a t V (e j)))

variable {V : ℝ → Op} (v : State) (M : Op)

theorem ordinaryEq.driven (h : ordinaryEq a t V)
    (hs : ∀ u w, ⟪V t u,w⟫_ℂ = ⟪u,V t w⟫_ℂ) :
    MassEq a t V (fun s => drive a v M s (V s)) (drive a v M.adjoint t (V t)) := by
  refine ⟨h,hs,?_,?_⟩
  · intro j
    have hh := (heat_cont a.pos (heat_repr a) (pos t)).comp (radius_deriv t).continuousAt
    have hc := (h.vector j).continuousAt
    have hv : ContinuousAt (fun s => V s (e j)) t := by
      unfold ordinaryEq at h
      exact (ContinuousLinearMap.apply ℂ H (e j)).continuous.continuousAt.comp h.continuousAt
    have he : Continuous (fun p : Op × H => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    have hk : ContinuousAt (fun s => gradient a v s (V s) j) t :=
      continuousAt_const.add ((fraction a v).continuous.continuousAt.comp
        (hv.sub (he.continuousAt.comp (hh.prodMk hv))))
    exact (hk.add (M.continuous.continuousAt.comp hc)).neg
  intro i j
  filter_upwards with s
  rw [drive,drive,inner_neg_right,inner_neg_left,inner_add_right,inner_add_left,
    gradient_symmetric,ContinuousLinearMap.adjoint_inner_left]

def loadRate (v : State) (K : ℝ) (j : I) := |kineticRate v j| + 16*‖kinetic v‖*K + K

theorem drive_bound {K Y : ℝ} (a : RealAxis.HeatSymbol) (t : ℝ) (U : Op) (j : I)
    (hk : 0 ≤ K) (hV : ‖U‖ ≤ K) (hw : ‖liftWave a t U‖ ≤ K)
    (hy : 1 ≤ Y) (hm : ‖M‖ ≤ Y) : ‖drive a v M t U j‖ ≤ loadRate v K j*Y := by
  have hn := (torusOperatorMode_orthonormal 1).norm_eq_one j
  have h₁ := U.le_of_opNorm_le hV (e j)
  have h₂ := (liftWave a t U).le_of_opNorm_le hw (e j)
  rw [hn,mul_one] at h₁ h₂
  have h₃ : ‖heat a (radiusTime t) (U (e j))‖ ≤ K :=
    ((heat a _).le_of_opNorm_le (norm_heat a _) _).trans ((one_mul _).le.trans h₁)
  have hf := ((fraction a v).le_of_opNorm_le (fraction_norm a v)
    (U (e j) - heat a (radiusTime t) (U (e j)))).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₃)) (by positivity))
  rw [drive,norm_neg]
  refine (norm_add_le _ _).trans ?_
  unfold gradient loadRate
  rw [add_mul _ K,mul_comm K Y]
  refine add_le_add ?_ ((M.le_of_opNorm_le hm _).trans
    (mul_le_mul_of_nonneg_left h₂ (by linarith only [hy])))
  refine (norm_add_le _ _).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hy))
  rw [norm_smul,hn,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add le_rfl (hf.trans_eq (by ring))


end Critical.Tangent.Cubic
