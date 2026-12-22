import Critical.TransitFreezeLegs
import Critical.TransitTangentEnergy

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeEnergyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000
set_option maxRecDepth 4096


namespace Pin
open Gauge.Shot

variable {Y : Type} [MeasurableSpace Y] {β σ Z : ℝ} (d : Contact Y β) (z : Y)
  (ha : Screen.Near d.a β) (hd : β ≤ 1)

private theorem inner_energy {t : ℝ} (ht : 0 < t) (T : Operator) :
    let U : Operator := torusFourierHeat _ ht.le
    ‖U*T*U‖ ≤ Real.sqrt (Gauge.Shot.energy ht T) := by
  intro U
  have he : 0 ≤ Gauge.Shot.energy ht T := integral_nonneg (fun _ => sq_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt he]
  exact action ht T x


def fee (β σ : ℝ) := 16 * (1 + 8/β)^2 * (σ⁻¹)^2

include ha hd
theorem controlled (hσ : 0 < σ) (X : Operator) :
    let T := (endModel d ha hd).atDamping σ z
    let F := Screen.iso.F d.s
    ‖((d.base^2:ℝ):ℂ) • (T*F*leave d z*X*enter d z*F*T)‖ ≤
      fee β σ * Real.sqrt (Gauge.Shot.energy (warm_pos d.positive) X) := by
  intro T F
  let V := exterior Screen.iso d.s
  have he : T*F*leave d z*X*enter d z*F*T =
      T*(V*outside d z)*(heat d * X * heat d)*((inside d z*V)*T) := by
    calc
      _ = T*(F*leave d z)*X*(enter d z*F)*T := by simp only [mul_assoc]
      _ = _ := by
        unfold F V
        rw [← leg_left,← leg_right]
        simp only [mul_assoc]
  have hb : d.base ≤ d.S := cutoffGreenSymbol_le_time zero_lt_one
  have hs := d.positive
  have hi : ‖heat d * X * heat d‖ ≤ Real.sqrt (Gauge.Shot.energy (warm_pos d.positive) X) :=
    inner_energy (warm_pos hs) X
  have hT : ‖T‖ ≤ σ⁻¹ := (endModel d ha hd).atDamping_norm σ hσ z
  have hV : ‖V‖ ≤ 4/d.S := exterior_norm _ _
  obtain ⟨hl,hr⟩ := cost d z ha hd
  have hu := norm_step (norm_step (norm_step hT (norm_step hV hl)) hi)
    (norm_step (norm_step hr hV) hT)
  refine (norm_smul_le ((d.base^2:ℝ):ℂ) (T*F*leave d z*X*enter d z*F*T)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),he]
  refine (mul_le_mul (pow_le_pow_left₀ d.base_pos.le hb 2) hu (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  unfold fee
  have hp := d.pos
  field_simp
  ring

theorem estimate (hσ : 0 < σ) {f : Fourier → ℝ} (hf : RealAxis.Controlled Z f)
    (v : Trajectory.Body) (H D : Operator) :
    |fderiv ℝ (pinnedTest d.s σ f) (triple d z) (jet v,H,D)| ≤
      ‖image‖ * fee β σ * Real.sqrt (Gauge.Shot.energy (warm_pos d.positive) (Gauge.Shot.sandwich d z v D)) := by
  rw [scalar_deriv d z ha hd v H D hσ hf,mul_assoc ‖image‖]
  exact (scalar_cost hf _ _).trans (mul_le_mul_of_nonneg_left
    (controlled d z ha hd hσ (Gauge.Shot.sandwich d z v D)) (norm_nonneg image))

end Pin
end Critical.Shield.Method.Vary.Lens
