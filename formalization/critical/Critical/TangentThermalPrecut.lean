import Critical.TransitHeatInsert
import Critical.TangentThermalOutlier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPrecutInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset



variable {f g : UnitTorusL2} {x : UnitTorus} {R S E F D M t n τ : ℝ} {hτ : 0 < τ}

private theorem cut_price (ht : 0 < t) (hn : 0 < n) {σ : ℝ}
    (hσ : 0 < σ) (hs : σ ≤ t/n^2) :
    ‖torusFourierHeat (L:=1) σ hσ.le -
      Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t)‖ ≤ leak n := by
  have he := Screen.CutHeat.of_radius hσ
    (by positivity : 0 < Real.sqrt t/20) (χ_measurable t) (χ_range t) (χ_inner ht)
  refine he.tail_bound.trans ?_
  unfold leak
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [div_pow,Real.sq_sqrt ht.le]
  have hv := (le_div_iff₀ (by positivity : 0 < n^2)).mp hs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hv]

/-- Pull a cut heat vector back through a shorter heat step. Cropping
the residual heat at the original radius preserves finite support. -/
theorem cut_back (ht : 0 < t) (hn : 0 < n) (hτ : 0 < τ)
    (hs : 2*τ ≤ t/n^2) (hf : Confined x R f) (hF : ‖f‖ ≤ F) :
    Tight hτ x (R+Real.sqrt t/10) F (2*leak n*F) (Sync.heat ht hn f) := by
  let σ := t/n^2-τ
  have hσ : 0 < σ := by unfold σ; linarith
  let Φ := Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t)
  have he := Screen.CutHeat.of_radius hσ
    (by positivity : 0 < Real.sqrt t/20) (χ_measurable t) (χ_range t) (χ_inner ht)
  refine ⟨Φ f,cut_support hσ ht hf,((Φ.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) he.contract)).trans hF,?_⟩
  let L := torusFourierHeat (L:=1) _ (div_pos ht (sq_pos_of_pos hn)).le
  let V := torusFourierHeat (L:=1) _ hσ.le
  let T := torusFourierHeat (L:=1) _ hτ.le
  have hh : T (V f) = L f := by
    unfold T V L
    rw [torusFourierHeat_unit_add_apply]
    have h : torusFourierHeat (L:=1) _ (add_nonneg hτ.le hσ.le) =
        torusFourierHeat _ (div_pos ht (sq_pos_of_pos hn)).le := by
      congr 1; unfold σ; ring
    rw [h]
  have hl : 0 ≤ leak n := by unfold leak; positivity
  have h₁ : ‖Sync.heat ht hn f-L f‖ ≤ leak n*F := by
    rw [norm_sub_rev,←ContinuousLinearMap.sub_apply]
    exact ((L-Sync.heat ht hn).le_of_opNorm_le (cut_price ht hn (div_pos ht (sq_pos_of_pos hn)) le_rfl) f).trans
      (mul_le_mul_of_nonneg_left hF hl)
  have h₂ : ‖T (V f-Φ f)‖ ≤ leak n*F := by
    rw [←ContinuousLinearMap.sub_apply]
    refine ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (torusFourierHeat_norm_le _ _))).trans ?_
    exact ((V-Φ).le_of_opNorm_le (cut_price ht hn hσ (sub_le_self _ hτ.le)) f).trans
      (mul_le_mul_of_nonneg_left hF hl)
  rw [map_sub,hh] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L f) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
