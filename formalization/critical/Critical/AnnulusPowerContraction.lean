import Critical.AnnulusPowerEnvelope

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highContractionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Pulse Screen.CutHeat Method.MeanPath

theorem cost16_heat (s κ : ℝ) (ht : 0 ≤ t) (u : UV) :
    cost16 s κ (torusFourierHeat t ht u) ≤ cost16 s κ u := by
  let c := Real.sqrt t
  let d (y : Coordinates 4) := torusProjection4 1 (c • y)
  let T (y : Coordinates 4) := torusTranslationIsometry (d y) u
  have hp : Continuous (torusProjection4 1) :=
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have hd : Continuous d := hp.comp (continuous_const.smul continuous_id)
  have hi : Integrable T heatLaw := integrable_of_constant_norm
    ((continuous_unitTorusTranslation u).comp hd)
    (B := ‖u‖) fun y => LinearIsometryEquiv.norm_map _ _
  have he : (∫ y, T y ∂heatLaw) = torusFourierHeat t ht u := by
    have hh := heat_average c u
    simpa only [show c^2 = t from Real.sq_sqrt ht] using hh
  let F : Field := ⟨fun x => (W x s κ u:ℂ),Complex.continuous_ofReal.comp (W_cts s κ u)⟩
  have hb (x : UnitTorus) : ‖W x s κ u ^ 16‖ ≤ ‖F‖^16 := by
    have hx : W x s κ u ≤ ‖F‖ := by
      refine le_trans (le_of_eq ?_) (F.norm_coe_le_norm x)
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg (W_nn x s κ u)) |>.symm
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (W_nn _ _ _ _) hx _
  have hj : Integrable (fun z : UnitTorus × Coordinates 4 =>
      W (z.1-d z.2) s κ u ^ 16) ((ν).prod heatLaw) :=
    (integrable_const (‖F‖^16)).mono' (((W_cts s κ u).comp
      (continuous_fst.sub (hd.comp continuous_snd))).pow 16).aestronglyMeasurable
      (.of_forall fun _ => hb _)
  have hw (x : UnitTorus) :
      W x s κ (torusFourierHeat t ht u) ^ 16 ≤
      ∫ y, W (x-d y) s κ u ^ 16 ∂heatLaw := by
    rw [← he,W,← ContinuousLinearMap.integral_comp_comm _ hi]
    let L := Decay.weight (radial x s κ)
    have hh := L.integrable_comp hi
    have hm (y) : ‖L (T y)‖ = W (x-d y) s κ u := W_shift _ _ _ _ _
    have hl : Integrable (fun y => ‖L (T y)‖^16) heatLaw := by
      simp_rw [hm]
      exact (integrable_const (‖F‖^16)).mono' (((W_cts s κ u).comp
        (continuous_const.sub hd)).pow 16).aestronglyMeasurable (.of_forall fun _ => hb _)
    simp_rw [←hm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 16).trans
      ((convexOn_pow 16).map_integral_le (continuous_id.pow 16).continuousOn
        isClosed_Ici (.of_forall fun _ => norm_nonneg _) hh.norm hl)
  refine le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (cost16_nn _ _ _) ?_
  rw [cost16_pow]
  refine (integral_mono (ci ((W_cts _ _ _).pow 16)) hj.integral_prod_left hw).trans_eq ?_
  change (∫ x, ∫ y, W (x-d y) s κ u ^ 16 ∂heatLaw ∂ν) = _
  rw [integral_integral_swap hj]
  have hz (y : Coordinates 4) : (∫ x, W (x-d y) s κ u ^ 16 ∂ν) = cost16 s κ u ^ 16 := by
    rw [cost16_pow]
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (μ:=ν) (fun x => W x s κ u ^ 16) (-d y)
  simp_rw [hz]
  simp

end Critical.Shield.Spatial.Quartic
