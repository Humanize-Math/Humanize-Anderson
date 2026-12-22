import Critical.TransitTangentBridge
import Critical.TransitTangentTest

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentEnergyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


open Gauge.Shot

variable {Y : Type} [MeasurableSpace Y] {β σ Z : ℝ} (d : Contact Y β) (z : Y)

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

private theorem product_norm {E : Type*} [NormedRing E] {R P T : E} {a b c : ℝ}
    (hr : ‖R‖ ≤ a) (hp : ‖P‖ ≤ b) (ht : ‖T‖ ≤ c) :
    ‖R*P*T*(P*R)‖ ≤ a*b*c*(b*a) := by
  have hh {X Y : E} {u v : ℝ} (hx : ‖X‖ ≤ u) (hy : ‖Y‖ ≤ v) :
      ‖X*Y‖ ≤ u*v :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  exact hh (hh (hh hr hp) ht) (hh hp hr)

theorem weighted (hσ : 0 < σ) (T : Operator) :
    ‖((d.base^2:ℝ):ℂ) • (d.d.atDamping σ z * d.a.F d.s * T * d.a.F d.s * d.d.atDamping σ z)‖ ≤
      (16*(σ⁻¹)^2)*Real.sqrt (Gauge.Shot.energy (warm_pos d.positive) T) := by
  let R := d.d.atDamping σ z
  let U : Operator := torusFourierHeat _ (warm_pos d.positive).le
  let V := exterior d.a d.s
  have he : R*d.a.F d.s*T*d.a.F d.s*R = R*V*(U*T*U)*(V*R) := by
    obtain ⟨hl,hr⟩ := exterior_pair d.a d.s
    change U*V = _ at hl
    change V*U = _ at hr
    calc
      _ = R*(V*U)*T*(U*V)*R := by rw [hl,hr]
      _ = _ := by simp only [mul_assoc]
  have hb : d.base ≤ d.S := cutoffGreenSymbol_le_time zero_lt_one
  have hs := d.positive
  have hi := inner_energy (warm_pos hs) T
  have hl := product_norm (d.d.atDamping_norm σ hσ z) (exterior_norm d.a d.s) hi
  refine (norm_smul_le ((d.base^2:ℝ):ℂ) (R*d.a.F d.s*T*d.a.F d.s*R)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  change d.base^2 * ‖R*d.a.F d.s*T*d.a.F d.s*R‖ ≤ _
  rw [he]
  refine (mul_le_mul (pow_le_pow_left₀ d.base_pos.le hb 2) hl (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  change d.S^2 * (σ⁻¹*(4/d.S)*_*(4/d.S*σ⁻¹)) = _
  field_simp; ring

theorem scalar_cost {f : Fourier → ℝ} (hf : RealAxis.Controlled Z f) (X : Fourier) (T : Operator) :
    |fderiv ℝ f X (image T)| ≤ ‖image‖ * ‖T‖ := by
  have hl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hf.lip x y
  have hh : ‖fderiv ℝ f X‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ f X).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hh).trans (image.le_opNorm _))

end Critical.Shield.Method.Vary.Lens
