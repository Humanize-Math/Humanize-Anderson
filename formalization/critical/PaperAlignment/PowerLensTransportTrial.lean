import PaperAlignment.PowerLensTransportRaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensTransportTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot FreeSum LinearFlow TwoLoop.Physical

open private short_error from PaperAlignment.PowerLensLaw

/-- The trial form for every annular index. The spatial decay estimates
before the step may be supplied on the raw spatial sigma-algebra. -/
theorem T_onemotion_raw_trial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ δ L C c C₀ : ℝ, ∀ hδ₀ : 0 < δ, δ < 1/100 → 0 ≤ C → 0 < c → 0 ≤ C₀ →
      ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β J A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∃ d : Board s (-A,x,0) N θ M,
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ}, |a₁| ≤ N →
        |b₁| ≤ (2+C₀)*(x.2.1^2)^2 → ∀ x₁ : TangentV,
        let X := Tangent.Match.trial a₁ b₁ x.2.1 x₁
        let E := trialInput x.2.1 N x₁
        |d.sourceCovariance hj.le X - d.physicalReadings.b j X| ≤ Real.exp (-8*A)*(A^6*E) ∧
        ∀ {H K₁ : ℝ}, Real.exp (-N)*E ≤ H → 2 ≤ K₁ →
        d.PrefixRawIncoming hδ₀ hj X C c K₁ H E →
        d.shortPeak hδ₀ hj X ≠ ⊤ ∧
        ∀ z, Bound ν₀ 128 (d.shortCentered hδ₀ hj X z)
          (shortCost δ*(3*((N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.shortPeak hδ₀ hj X).toReal +
            |d.sourceCovariance hj.le X|/x.2.1))) + N^(-L)*H) := by
  filter_upwards [T_onemotion_same_heat W φ,
    (nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000)) :
      ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000)] with β hp hβ
  filter_upwards [hp] with B hp
  obtain ⟨q,m,hM,he⟩ := hp
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he] with J he
  intro θ hθ ht δ L C c C₀ hδ₀ hδ₁ hC hc hC₀
  filter_upwards [he θ hθ ht δ (L+12) C c hδ₀ hδ₁ hC hc] with M he
  filter_upwards [he,Tangent.Radii.regime hC₀ hθ (ht.trans (by norm_num)),
    eventually_ge_atTop (2:ℝ)] with N he hreg hn
  intro A x s ha hb hx hS
  have hS' := prefix_rolling_at_base hβ hS
  obtain ⟨d,hgood,hg⟩ := he (s:=s) ha hb hx hS'
  refine ⟨d,hgood,?_⟩
  intro j hj a₁ b₁ h₁ h₂ x₁ X E
  obtain ⟨hw,hg₀,hq⟩ := d.earlier_board_strength (J:=J/2) (x:=x) (by rwa [show 2*(J/2)=J by ring])
  have hX : ‖X‖ ≤ A^6*E := d.prefix_trial_norm hw hreg hg₀ hq h₁ h₂ x₁
  have he' : 0 ≤ E := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (pow_pos s.pos 6)
  obtain ⟨hcov,htr⟩ := hg hj hX
  refine ⟨hcov,?_⟩
  intro H K₁ hH hK hraw
  have hh := (mul_nonneg (Real.exp_pos _).le he').trans hH
  obtain ⟨hpeak,hstep⟩ := htr (transport_lower A hH) hK
    (d.transport_raw_data hδ₀ hj X hreg hC hh he' hraw)
  exact ⟨hpeak,fun z => (hstep z).mono (add_le_add le_rfl (transport_error hn s.pos.le hb hh L))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
