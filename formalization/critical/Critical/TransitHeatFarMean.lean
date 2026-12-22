import Critical.TransitHeatFarTest
import Critical.MeterAnnuli

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarMeanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent
variable {v : Input} {U : (ℕ → Ω) → UnitTorusOperator}

theorem safe_cancel {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {S : Set Y} {D H C : ℝ} {f X g : Y → ℝ} (hm : MeasurableSet S)
    (hx : μ.real Sᶜ ≤ Real.exp (-(H+2)*A))
    (hi : Integrable X μ) (hz : (∫ z, X z ∂μ) = 0)
    (hq : Integrable (fun z => X z^2) μ) (hp : (∫ z, X z^2 ∂μ) ≤ Real.exp (H*A))
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ)
    (hh : (∫ z in S, g z ∂μ) ≤ D) (hc : 0 ≤ C)
    (he : ∀ z, |f z + X z| ≤ C * g z) :
    |∫ z in S, f z ∂μ| ≤ C*D + Real.exp (-A) := by
  have he' := signed_cancellation hm hx hi hz hq hp (d := fun z => -X z)
    hi.neg.integrableOn (W := fun _ => 0) (integrable_const _) zero_lt_one zero_le_one
    (le_refl (0:ℝ)) (.of_forall fun z => by simp) (by simp)
  simp only [integral_neg,abs_neg,zero_mul,zero_div,zero_add] at he'
  have hu : |∫ z in S, f z+X z ∂μ| ≤ C*D := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hg.const_mul C)
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact he z)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hh hc
  rw [integral_add hf hi.integrableOn] at hu
  have hj := (abs_sub (∫ z in S, f z ∂μ + ∫ z in S, X z ∂μ)
    (∫ z in S, X z ∂μ)).trans (add_le_add hu he')
  rw [add_sub_cancel_right] at hj
  exact hj

theorem local_mean (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hx : (ν₀).real (h.safe j₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hu : p.Annular w U)
    {D C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z, ∀ᵐ u ∂(volume : Measure UnitTorus), ‖input (a₀) z u‖ ≤ C)
    (hl : Local (a₀) ν (p.terminal h v (p.shiftedJet h v U)) D) :
    |p.signed h v| ≤ C^2*D + Real.exp (-A) := by
  obtain ⟨H,Γ,I,_,_,_,_,ρ,_,b,L,rfl,hb',hi,hq⟩ := hu
  obtain ⟨h₁,h₂⟩ := b.admissible hb'
  have hμ : (ν).real univ ≤ 1 := by
    refine (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans ?_
    simp
  obtain ⟨h₃,h₄⟩ := hl.bare hμ
  refine safe_cancel (h.safe_meas p.bound) hx h₁ h₂ hi hq (p.drift_integrable h hw v)
      h₃ h₄ (sq_nonneg _) ?_
  intro z
  have hz := p.combine w v (h.jet v s.surface j₀) L (b.average ρ) z
  change p.drift h v s.surface z + p.gradient w L z (b.average ρ z) =
    p.differential w v (p.shiftedJet h v (fun z => L z (b.average ρ z))) z at hz
  rw [hz,← p.terminal_pairing h]
  exact local_pair (a₀) hc _ _ (hb z)


end Gauge.Shot
end Critical.Shield.Method.Vary
