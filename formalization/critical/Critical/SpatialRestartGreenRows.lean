import Critical.SpatialRestartGreenRule

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Tangent.Even
variable {μ : Measure Y} [IsFiniteMeasure μ] {V : Y → Op}

omit [IsFiniteMeasure μ] in
theorem Bound_congr {F : Type} [NormedAddCommGroup F] {f g : Y → F} {p : ℕ}
    (h : Bound μ p f L) (he : f =ᵐ[μ] g) : Bound μ p g L :=
  ⟨h.pos,h.measured.congr he,(eLpNorm_congr_ae he.symm).le.trans h.upper⟩

theorem heated_bound (b : Contact Y β) (p : PT) (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hm : AEStronglyMeasurable V μ) (hL : 0 ≤ L)
    (hb : ∀ q : PT, Bound μ 128 (fun z => Reading.report b.positive (V z) q) L) :
    Bound μ 128 (fun z => heated b (V z) p r κ)
      ((radialCost (half_pos hk)) * (r^2/b.S)^2 * L) := by
  let T := hm.mk V
  have he : T =ᵐ[μ] V := hm.ae_eq_mk.symm
  have h₀ := b.positive
  have hc : 0 ≤ b.S^3 := by positivity
  have ht := Shot.warm_pos b.positive
  have hq (q : PT) : Bound μ (2*64)
      (fun z => b.S^3*‖physicalHeatSmoothedKernel ht (T z) q‖) L := by
    refine Bound_congr (hb q).norm ?_
    filter_upwards [he] with z hz
    rw [hz,Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  let a := Decay.radial p.1 r (κ/2)
  let c := Decay.radial p.2 r (κ/2)
  have hi := Shot.Thermal.moment ht a c (by decide : (64:ℕ) ≠ 0)
    hm.stronglyMeasurable_mk hc hL hq
  have hx := radial_mass (half_pos hk) hr hu p.1
  have hy := radial_mass (half_pos hk) hr hu p.2
  have hK := radialCost_nn (half_pos hk)
  have hs : Real.sqrt (Shot.Thermal.mass a * Shot.Thermal.mass c) ≤ radialCost (half_pos hk)*r^4 :=
    (Real.sqrt_le_sqrt (mul_le_mul hx hy (mass_nn _) (by positivity))).trans_eq
      (by rw [← sq,Real.sqrt_sq (by positivity)])
  have hs' := hi.mono (mul_le_mul_of_nonneg_right hs hL)
  have hbill := hs'.scale ((b.S^2)⁻¹)
  have hu' : ‖(b.S^2)⁻¹‖ * (radialCost (half_pos hk) * r^4 * L) =
      radialCost (half_pos hk) * (r^2/b.S)^2 * L := by
    rw [Real.norm_of_nonneg (by positivity)]
    rw [div_pow, ← pow_mul,div_eq_mul_inv _ (b.S^2)]
    ring
  rw [hu'] at hbill
  refine Bound_congr hbill ?_
  filter_upwards [he] with z hz
  change (b.S^2)⁻¹ * (b.S^3 * Real.sqrt (Shot.Thermal.energy ht (T z) a c)) = _
  rw [hz,← mul_assoc,show (b.S^2)⁻¹ * b.S^3 = b.S by field_simp; ring]
  rfl

end Critical.Shield.Method.Vary.Gauge.Board.Green
