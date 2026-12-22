import PaperAlignment.DampedRegular
import PaperAlignment.DampedOuter
import Critical.AnnulusTransport
import Critical.TransitFreezeMotion

import Critical.MeterSharedMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent
namespace Shot
variable (p : s.Shot y) (h : s.Room w) {σ : ℝ} {f : UnitTorusL2}
local notation "c₀" => h.contact p.bound p.arc

def detectorGradient (σ : ℝ) (f : UnitTorusL2) (z : ℕ → Ω) : Operator →L[ℝ] ℝ :=
  (fderiv ℝ (Lens.Scalar.pinned (-y) σ f) (Lens.triple (c₀) z)).comp
    ((0 : Operator →L[ℝ] Operator).prod
      ((0 : Operator →L[ℝ] Operator).prod (ContinuousLinearMap.id ℝ Operator)))



theorem scalarFee_nonneg (β σ : ℝ) (f : UnitTorusL2) : 0 ≤ Lens.Scalar.fee β σ f := by
  unfold Lens.Scalar.fee Lens.Pin.fee
  positivity

theorem detector_pair (v : Input) (D U : (ℕ → Ω) → Operator) (z : ℕ → Ω) :
    p.detectorJet σ f h v D z + p.detectorGradient h σ f z (U z) =
    p.detectorJet σ f h v (D+U) z := by
  unfold detectorJet
  change _ + fderiv ℝ (Lens.Scalar.pinned (-y) σ f) (Lens.triple (c₀) z) (0,0,U z) = _
  rw [← map_add]
  simp only [Room.trend,Prod.mk_add_mk,add_zero,Pi.add_apply]


theorem detector_energy (hs : 0 < σ) (f : UnitTorusL2)
    (v : Input) (D : (ℕ → Ω) → Operator) (z : ℕ → Ω) :
    (c₀).S^6 * (p.detectorJet σ f h v D z)^2 ≤ p.square h v D z * Lens.Scalar.fee β σ f ^ 2 := by
  let T := p.terminal h v D z
  have he : 0 ≤ energy (warm_pos (c₀).positive) T :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hc : |p.detectorJet σ f h v D z| ≤
      Lens.Scalar.fee β σ f * Real.sqrt (energy (warm_pos (c₀).positive) T) :=
    Lens.Scalar.estimate f (c₀) h.near q.short hs z v.2.1 (Lens.heatJet (-y) h.cube v.2.1) (D z)
  have hl := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,mul_pow,Real.sq_sqrt he,mul_comm _ (energy _ _)] at hl
  rw [square,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)


variable {U : (ℕ → Ω) → Operator}

theorem detector_price (hy : -A ≤ y) (hA : 16 ≤ A)
    (hf : ‖f‖^2 ≤ Real.exp (2*A)) (hd : (σ⁻¹)^2 ≤ Real.exp (2*A)) :
    Lens.Scalar.price (radiusTime y) σ f ≤ Real.exp (12*A) := by
  have hh : (radiusTime y)⁻¹ ≤ Real.exp (2*A) := by
    rw [radiusTime,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    push_cast
    linarith
  calc
    _ = 16*‖f‖^2*(σ⁻¹)^2*((radiusTime y)⁻¹)^2 := by
      rw [Lens.Scalar.price,div_eq_mul_inv]
      ring
    _ ≤ Real.exp A * Real.exp (2*A) * Real.exp (2*A) * Real.exp (2*A)^2 := by
      have hv : 16 ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
      have ht := Mass.pos y
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

theorem FixedTransport.detectors {p : s.Shot y} {h : s.Room w}
    (ht : p.FixedTransport h U) (hy : -A ≤ y) (hA : 16 ≤ A) :
    ∃ d : MotionData s U, ∀ {σ : ℝ} {f : UnitTorusL2}, 0 < σ →
      ‖f‖^2 ≤ Real.exp (2*A) → (σ⁻¹)^2 ≤ Real.exp (2*A) →
      d.Read (p.detector σ f w) (p.detectorGradient h σ f) := by
  obtain ⟨d,a,hk,he⟩ := ht
  refine ⟨d,fun {σ f} hs hf hd => ?_⟩
  let c := Lens.Scalar.sensor f (h.contact p.bound p.arc) h.near q.short hs (p.detector_pin f hs h)
  refine d.restore_read (h.contact p.bound p.arc).fixedG
    (a.observe c he (Lens.Scalar.read_cost f (h.contact p.bound p.arc) h.near q.short hs) ?_)
    (Lens.Scalar.compressed_identity f (h.contact p.bound p.arc) h.near q.short hs)
  rw [p.scan_time h]
  exact (mul_le_mul_of_nonneg_right (detector_price hy hA hf hd) (Real.exp_pos _).le).trans hk

end Shot
end Gauge
end Critical.Shield.Method.Vary
