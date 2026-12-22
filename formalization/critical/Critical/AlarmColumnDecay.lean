import Critical.AlarmTransportScale
import FixedMass.CumulantCrudeGeometry

/-! Integrate the radial envelope for the projected moments. The same
constant controls the total mass and the first moment in units of the
observation radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance colDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance colDecayProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 920000

def radial (κ w : ℝ) (x : UnitTorus) := Real.exp (-(κ * (dist x 0 / w)))

theorem radial_pos (κ w : ℝ) (x : UnitTorus) : 0 < radial κ w x := Real.exp_pos _

theorem radial_cont (κ w : ℝ) : Continuous (radial κ w) := by unfold radial; fun_prop

theorem radial_int (κ w : ℝ) : Integrable (radial κ w) :=
  (radial_cont κ w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

structure SpatialCost (κ C : ℝ) : Prop where
  positive : 0 < κ
  bound : 0 ≤ C
  integral : ∀ w : ℝ, 0 < w → (∫ x, radial κ w x) ≤ C*w^4
  first : ∀ w : ℝ, 0 < w → (∫ x, ‖x‖ * radial κ w x) ≤ w*(C*w^4)

theorem spatial_cost {κ : ℝ} (hk : 0 < κ) : ∃ C, SpatialCost κ C := by
  obtain ⟨B,hb,h⟩ := exists_integral_unitTorus_radial_exp_le (half_pos hk)
  let C := (1+2/κ)*B
  refine ⟨C,hk,by unfold C; positivity,?_,?_⟩
  · intro w hw
    refine (integral_mono (radial_int κ w) (radial_int (κ/2) w) ?_).trans
      ((h hw).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    · intro z
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (half_le_self hk.le) (div_nonneg dist_nonneg hw.le)))
    · exact le_mul_of_one_le_left hb (le_add_of_nonneg_right (by positivity))
  · intro w hw
    have hc : Continuous (fun x => ‖x‖ * radial κ w x) := continuous_norm.mul (radial_cont κ w)
    have hh := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    refine (integral_mono hh ((radial_int (κ/2) w).const_mul (w*(1+2/κ))) ?_).trans ?_
    · intro x
      simp only [radial,dist_zero_right]
      let d := κ/2 * (‖x‖/w)
      have he : ‖x‖ = w*(2/κ)*d := by unfold d; field_simp; ring
      have he' : Real.exp (-(κ * (‖x‖/w))) = Real.exp (-d) * Real.exp (-d) := by
        rw [← Real.exp_add]
        unfold d
        ring_nf
      rw [he',← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc
        _ ≤ w*(2/κ)*Real.exp d*Real.exp (-d) :=
          mul_le_mul_of_nonneg_right
            (he.le.trans (mul_le_mul_of_nonneg_left
              (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
              (by positivity))) (Real.exp_pos _).le
        _ = w*(2/κ) := by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hw.le
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (h hw) (by positivity)).trans_eq (by unfold C; ring)

variable {κ C A w : ℝ} (d : SpatialCost κ C)
include d

theorem SpatialCost.l1 {u : UnitTorusL2} (hw : 0 < w) (ha : 0 ≤ A)
    (hu : ∀ᵐ z ∂(volume : Measure UnitTorus), ‖u z‖ ≤ A * radial κ w z) :
    volumeCost u ≤ A * (C*w^4) := by
  refine (integral_mono_ae ((Lp.memLp u).integrable (by norm_num)).norm
    ((radial_int κ w).const_mul A) hu).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (d.integral w hw) ha

theorem SpatialCost.located {u : UnitTorusL2} {x : ℝ} (ha : 0 ≤ A)
    (hu : ∀ᵐ z ∂(volume : Measure UnitTorus), ‖u z‖ ≤ A * radial κ (Real.exp x) z) :
    LocalizedCost x (A * (C*Real.exp x^4)) u := by
  let w := Real.exp x
  have hc : Continuous (fun z => ‖z‖ * radial κ w z) := continuous_norm.mul (radial_cont κ w)
  have hh := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  refine ⟨d.l1 (Real.exp_pos _) ha hu,
    (integral_mono_ae (first_integrable u) (hh.const_mul A) ?_).trans ?_⟩
  · filter_upwards [hu] with z hz
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  · rw [integral_const_mul,mul_left_comm (Real.exp x) A]
    exact mul_le_mul_of_nonneg_left (d.first w (Real.exp_pos _)) ha

end Critical.Shield.Alarm.Mass
