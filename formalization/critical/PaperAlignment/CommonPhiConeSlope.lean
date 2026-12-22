import PaperAlignment.CommonPhiConeRatio

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}


def Weighted (U : UnitTorusOperator) (κ r c : ℝ) :=
  ∀ v, ‖localWeight κ r (U v)‖ ≤ c*‖localWeight κ r v‖

theorem StationaryMean.pure (h : StationaryMean U) (k : Grid 4) :
    U (mode k) = channel k k U • mode k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [h.coefficient,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · rw [hl]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

theorem StationaryMean.mode_le {c : ℝ} (h : StationaryMean U) (hκ : 0 < κ)
    (hr : 0 < r) (hu : r ≤ 1) (hw : Weighted U κ r c) (k : Grid 4) :
    ‖channel k k U‖ ≤ c := by
  have he := hw (mode k)
  rw [h.pure,map_smul,norm_smul] at he
  apply le_of_mul_le_mul_right he
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sq_pos_of_pos hr))
    (weighted_mode_lower hκ hr hu k)

theorem StationaryMean.mode_diff {c : ℝ} (h : StationaryMean U) (hκ : 0 < κ)
    (hr : 0 < r) (hu : r ≤ 1) (hw : Weighted U κ r c) (k : Grid 4)
    (hc : Mass.SpatialCost (κ/3) C) :
    ‖channel k k U - channel 0 0 U‖ ≤
      (c+c) * (coneRatio κ C * (r*Real.sqrt (massiveFrequency 1 k))) := by
  let V := localWeight κ r
  let d := mode k-mode 0
  have he : V ((channel k k U-channel 0 0 U) • mode 0) =
      V (U d) - channel k k U • V d := by
    unfold d
    rw [← map_smul,← map_sub]
    congr 1
    rw [map_sub,h.pure,h.pure,smul_sub,sub_smul]
    abel
  have h₀ := h.mode_le hκ hr hu hw k
  have h₁ := (norm_nonneg _).trans h₀
  have hp : 0 < ‖V (mode 0)‖ := lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (sq_pos_of_pos hr)) (weighted_mode_lower hκ hr hu 0)
  apply le_of_mul_le_mul_right _ hp
  rw [← norm_smul,←map_smul V,he,mul_assoc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  refine (add_le_add (hw d) (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_left (weighted_difference hκ hr hu k hc) (add_nonneg h₁ h₁)

end PhiPlane
end Critical.Shield.Prescribed
