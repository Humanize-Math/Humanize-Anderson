import Critical.TransitFreezeEnergy
import Critical.TransitFreezeSigned
import Critical.MeterSharedMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (p : s.Shot y) (h : s.Room w) {σ : ℝ} {f : Fourier → ℝ}
local notation "c₀" => h.contact p.bound p.arc

def stillGradient (σ : ℝ) (f : Fourier → ℝ) (z : ℕ → Ω) : Operator →L[ℝ] ℝ :=
  (fderiv ℝ (Lens.pinnedTest (-y) σ f) (Lens.triple (c₀) z)).comp
    ((0 : Operator →L[ℝ] Operator).prod
      ((0 : Operator →L[ℝ] Operator).prod (ContinuousLinearMap.id ℝ Operator)))

def stillPrice (β σ : ℝ) := ‖Lens.image‖ * Lens.Pin.fee β σ

theorem stillPrice_nonneg (β σ : ℝ) : 0 ≤ stillPrice β σ := by
  unfold stillPrice Lens.Pin.fee
  positivity

theorem still_pair (v : Input) (D U : (ℕ → Ω) → Operator) (z : ℕ → Ω) :
    p.stillJet σ f h v D z + p.stillGradient h σ f z (U z) =
    p.stillJet σ f h v (D+U) z := by
  unfold stillJet
  change _ + fderiv ℝ (Lens.pinnedTest (-y) σ f) (Lens.triple (c₀) z) (0,0,U z) = _
  rw [← map_add]
  simp only [Room.trend,Prod.mk_add_mk,add_zero,Pi.add_apply]


theorem energy_still (hs : 0 < σ) (hf : Controlled Z f)
    (v : Input) (D : (ℕ → Ω) → Operator) (z : ℕ → Ω) :
    (c₀).S^6 * (p.stillJet σ f h v D z)^2 ≤ p.square h v D z * stillPrice β σ ^ 2 := by
  let T := p.terminal h v D z
  have he : 0 ≤ energy (warm_pos (c₀).positive) T :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hc : |p.stillJet σ f h v D z| ≤
      stillPrice β σ * Real.sqrt (energy (warm_pos (c₀).positive) T) :=
    Lens.Pin.estimate (c₀) z h.near q.short hs hf v.2.1 (Lens.heatJet (-y) h.cube v.2.1) (D z)
  have hl := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,mul_pow,Real.sq_sqrt he,mul_comm _ (energy _ _)] at hl
  rw [square,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Shot

namespace Shot
variable (p : s.Shot (-Critical.Budget.a*Z)) (h : s.Room w)
  {f : Fourier → ℝ} {D X : ℝ} {U : (ℕ → Ω) → Operator}
local notation "c₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace (-Critical.Budget.a*Z)
local notation "E₀" => h.safe (j₀)
local notation "τ₀" => Lens.dampRate Z


theorem still_points (hl : s.Large X Z) (hf : Controlled Z f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (data : MotionData s U)
    (hc : data.Read (p.stillObserved τ₀ f w) (p.stillGradient h τ₀ f))
    (hp : p.Points h v U D) (hd : 0 ≤ D) :
    |p.signedStill h v f| ≤ D * stillPrice β τ₀ / (c₀).S^3 + Real.exp (-A) := by
  let d := h.jet v s.surface j₀
  let F := p.stillJet τ₀ f h v d
  have he := h.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict (E₀), h.good j₀ z :=
    (ae_restrict_mem he).mono fun _ hz => h.safe_good hz
  have hD := path_differential v hw s.surface_coupled p.bound hg
  have hF : IntegrableOn F (E₀) ν₀ :=
    ((still_secants hl p hf hw hv le_rfl).slope
      (p.regular_still (σ := τ₀) (Real.exp_pos _) hf hw hD)).1
  have ho := hp.oscillation hw
  obtain ⟨ha,hb⟩ := hc.cancel
  apply signed_cancellation he hbad ha hb hc.integrable hc.bound hF ho.1 (c₀).positive
    (stillPrice_nonneg _ _) hd _ ho.2
  exact .of_forall fun z => by
    change _ * (p.stillJet τ₀ f h v d z + p.stillGradient h τ₀ f z (U z))^2 ≤ _
    rw [p.still_pair h v d U]
    exact p.energy_still h (σ := τ₀) (Real.exp_pos _) hf v (d+U) z

end Shot
end Gauge
end Critical.Shield.Method.Vary
