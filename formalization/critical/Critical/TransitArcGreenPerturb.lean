import Critical.TransitArcGreenTriangle
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcShiftEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcShiftVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

theorem energy_direct (hw : 0 < w) (ht : 0 < τ) (T : Op) (hD : 0 ≤ D)
    (hv : ∀ p : PT, ‖physicalHeatSmoothedKernel ht T p‖ ≤ Arc.weight w p.1 p.2 * D) :
    Real.sqrt (Shot.Thermal.energy ht T 0 ψ) ≤
      Real.sqrt ((weightedLaw w ψ).real univ)*D := by
  have he : Shot.Thermal.energy ht T 0 ψ ≤ (weightedLaw w ψ).real univ * D^2 := by
    have hu := weighted_eq hw ψ (fun _ => D^2)
    rw [integral_const,smul_eq_mul] at hu
    rw [hu,Shot.Thermal.energy]
    refine integral_mono ?_ ?_ ?_
    · exact ((fee_cont _ _).mul ((continuous_physicalHeatSmoothedKernel ht T).norm.pow 2)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ((density_cont hw ψ).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    intro p
    have h := pow_le_pow_left₀ (norm_nonneg _) (hv p) 2
    rw [mul_pow] at h
    dsimp only [density]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (fee_nn _ _ _)
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  rw [Real.sqrt_mul measureReal_nonneg,Real.sqrt_sq hD]

theorem Scheme.perturb (q : Scheme β B) (b : Contact Y β) (hw : 0 < w)
    (hb : b.S = w^2) (x : UnitTorus) (hr : 0 < r) (hu : r ≤ 1) (hl : b.S ≤ r^2)
    (z z' : Y) (hD : 0 ≤ D)
    (hv : ∀ p : PT, ‖physicalHeatSmoothedKernel (cold b) (b.field z - b.field z') p‖ ≤
      Arc.weight w p.1 p.2*(D/w^6)) :
    pressure b z x r q.κ ≤ pressure b z' x r q.κ + q.price * (r^2/b.S)*D := by
  let ψ := Decay.radial x r q.κ
  let T := b.field z - b.field z'
  have hg := q.gauge x hr
  have hk : b.S/32*(4*(q.k/r))^2 ≤ 1 := by
    calc
      _ ≤ r^2/32*(4*(q.k/r))^2 := by gcongr
      _ = q.k^2/2 := by field_simp; ring
      _ ≤ 1 := by linarith only [q.scale.2]
  have hc : Shot.Thermal.energy (Shot.warm_pos b.positive) T 0 ψ ≤
      shortCost^2 * Shot.Thermal.energy (cold b) T 0 ψ := by
    convert energy_half (cold b) T hg hk using 2
    ring
  have hh := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq shortCost_pos.le] at hh
  have hm := Real.sqrt_le_sqrt ((weighted_mass hw ψ (q.shape hw)).trans
    (mul_le_mul_of_nonneg_left (radial_mass q.positive hr hu x)
      (mul_nonneg q.cost (pow_nonneg hw.le _))))
  rw [show q.C*w^4*(radialCost q.positive*r^4) =
      (q.C*radialCost q.positive)*(w^2*r^2)^2 by ring,
    Real.sqrt_mul (mul_nonneg q.cost (radialCost_nn q.positive)),Real.sqrt_sq (by positivity)] at hm
  have hd := (energy_direct ψ hw (cold b) T (by positivity : 0 ≤ D/w^6) hv).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  refine (mul_le_mul_of_nonneg_left (energy_triangle ψ (Shot.warm_pos b.positive)
    (b.field z) (b.field z')) b.positive.le).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hd shortCost_pos.le)) b.positive.le).trans_eq ?_)
  rw [hb,Scheme.price]
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board.Green
