import PaperAlignment.CommonPhiCoarseHeat

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoarseOpticFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}



open Spatial (shortCost shortCost_pos)

def subFree (t : ℝ) (U : UnitTorusOperator) : UnitTorusOperator :=
  U - (cutoffGreenSymbol t 1:ℂ) • (1:UnitTorusOperator)

def optic (ht : 0 < t) (U : UnitTorusOperator) : UnitTorusOperator :=
  subFree t U * twiceHeat ht * twiceHeat ht * subFree t U

@[simp] theorem subFree_apply (t : ℝ) (U : UnitTorusOperator) (u : UnitTorusL2) :
    subFree t U u = U u - (cutoffGreenSymbol t 1:ℂ) • u := rfl

theorem weighted_subFree {c : ℝ} (ht : 0 < t) (hw : Weighted U κ r (c*t)) :
    Weighted (subFree t U) κ r ((c+1)*t) := by
  intro u
  rw [subFree_apply,map_sub,map_smul,add_mul,one_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hw u) ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (cutoffGreenSymbol_pos ht zero_lt_one).le]
  exact mul_le_mul_of_nonneg_right (cutoffGreenSymbol_le_time zero_lt_one) (norm_nonneg _)

theorem Weighted.times {a b : ℝ} {S T : UnitTorusOperator}
    (h : Weighted S κ r a) (ha : 0 ≤ a) (g : Weighted T κ r b) :
    Weighted (S*T) κ r (a*b) := by
  intro u
  rw [ContinuousLinearMap.mul_apply,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g u) ha)

theorem weighted_optic {c : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hw : Weighted U κ r (c*t))
    (hf : Weighted (torusFourierHeat t ht.le) κ r shortCost) :
    Weighted (optic ht U) κ r (((c+1)^2*shortCost^4)*t^2) := by
  have hh := weighted_subFree ht hw
  have hp := shortCost_pos
  have ht' : Weighted (twiceHeat ht) κ r (shortCost*shortCost) :=
    hf.times hp.le hf
  have hr := ((hh.times (by positivity) ht').times (by positivity) ht').times (by positivity) hh
  rw [show (c+1)*t*(shortCost*shortCost)*(shortCost*shortCost)*((c+1)*t) =
    (c+1)^2*shortCost^4*t^2 by ring] at hr
  exact hr

theorem scalar_entry (v : UnitTorusL2) (T : UnitTorusOperator) :
    Annular.entry v T = (⟪v,T v⟫_ℂ).re := rfl

theorem optic_entry (ht : 0 < t)
    (hu : ∀ u v, ⟪U u,v⟫_ℂ = ⟪u,U v⟫_ℂ) (v : UnitTorusL2) :
    Annular.entry v (optic ht U) = ‖twiceHeat ht (subFree t U v)‖^2 := by
  have hs (x y : UnitTorusL2) : ⟪subFree t U x,y⟫_ℂ = ⟪x,subFree t U y⟫_ℂ := by
    rw [subFree_apply,subFree_apply,inner_sub_left,inner_sub_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,hu]
  simp only [scalar_entry,optic,ContinuousLinearMap.mul_apply]
  rw [←hs,←twice_heat_sym]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

end PhiPlane
end Critical.Shield.Prescribed
