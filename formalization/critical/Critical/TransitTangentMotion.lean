import Critical.TransitTangentGradient
import Critical.MeterAnnuli

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable (p : s.Shot (-Critical.Budget.a*Z)) (h : s.Room w)
  {f : Fourier → ℝ} {D X : ℝ} {U : (ℕ → Ω) → Operator}
local notation "c₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace (-Critical.Budget.a*Z)
local notation "E₀" => h.safe (j₀)
local notation "τ₀" => Lens.dampRate Z

def testMotion (f : Fourier → ℝ) (U : (ℕ → Ω) → Operator) : Prop :=
  ∃ (H Γ I : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (_ : CompleteSpace H)
    (_ : MeasurableSpace Γ) (ρ : Measure Γ) (_ : IsFiniteMeasure ρ)
    (b : Tangent.Motion (ℕ → Ω) Γ I H) (L : (ℕ → Ω) → H →L[ℝ] Operator),
    U = (fun z => L z (b.average ρ z)) ∧ b.Usable ν₀ ρ (p.lensObserved τ₀ f w)
      (fun z => (p.testGradient h τ₀ f z).comp (L z)) ∧
    Integrable (fun z => (p.testGradient h τ₀ f z (L z (b.average ρ z)))^2) ν₀ ∧
    (∫ z, (p.testGradient h τ₀ f z (L z (b.average ρ z)))^2 ∂ν₀) ≤
      Real.exp (crudePrice m*A)

theorem signed_points (hl : s.Large X Z) (hf : Controlled Z f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hc : p.testMotion h f U) (hp : p.Points h v U D) (hd : 0 ≤ D)
    (hr : IntegrableOn (p.testDrift h τ₀ f v) (E₀) ν₀) :
    |p.signedTest h v f| ≤ D * testPrice τ₀ / (c₀).S^3 + Real.exp (-A) +
      |∫ z in (E₀), p.testDrift h τ₀ f v z ∂ν₀| := by
  let d := h.jet v s.surface j₀
  let F := p.responseJet τ₀ f h v d
  let G := p.testDrift h τ₀ f v
  have he := h.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict (E₀), h.good j₀ z :=
    (ae_restrict_mem he).mono fun _ hz => h.safe_good hz
  have hD := path_differential v hw s.surface_coupled p.bound hg
  have hF : IntegrableOn F (E₀) ν₀ :=
    ((test_secants hl p hf hw hv le_rfl).slope
      (p.regular_test (σ := τ₀) (Real.exp_pos _) hf hw hD)).1
  have hG : IntegrableOn G (E₀) ν₀ := hr
  have ho := hp.oscillation hw
  obtain ⟨H,Γ,I,gi,si,ci,mi,ρ,ri,b,T,rfl,hz,hi,hq⟩ := hc
  obtain ⟨ha,hb⟩ := b.admissible hz
  have hb' : |∫ z in (E₀), F z - G z ∂ν₀| ≤ D * testPrice τ₀ / (c₀).S^3 + Real.exp (-A) := by
    apply signed_cancellation he hbad ha hb hi hq (hF.sub hG) ho.1 (c₀).positive
      (testPrice_nonneg _) hd _ ho.2
    exact .of_forall fun z => by
      change _ * (F z - G z + p.testGradient h τ₀ f z (T z (b.average ρ z)))^2 ≤ _
      rw [sub_add_eq_add_sub]
      unfold F G
      rw [p.test_pair h v d (fun z => T z (b.average ρ z))]
      exact p.test_marked_square h (Real.exp_pos _) hf v _ z
  rw [integral_sub hF hG] at hb'
  simpa only [sub_add_cancel] using (abs_add_le
    ((∫ z in (E₀), F z ∂ν₀) - ∫ z in (E₀), G z ∂ν₀)
    (∫ z in (E₀), G z ∂ν₀)).trans (add_le_add hb' le_rfl)

end Shot
end Gauge
end Critical.Shield.Method.Vary
