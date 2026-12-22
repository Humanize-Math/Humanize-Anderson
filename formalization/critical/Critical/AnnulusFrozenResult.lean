import Critical.AnnulusFrozenStages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenResultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




/-- The mask derivative contributes no unscaled kinetic error in the
frozen model. In particular the jump has the budget for the trial itself. -/
theorem frozen_stage_jump (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles) :
    ∃ c : ℝ, 0 < c ∧ ∀ {χ : ℝ}, 0 < χ → FrozenPrepared W φ m B (c+26) →
    ∀ a f n : ℕ, 1 ≤ f → ∀ᶠ N in atTop,
    ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      ∀ {C r b u : ℝ} (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |r| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      ∀ x : TangentV, let X := Tangent.Match.trial r b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)}, d.FrozenSurvey (j+1) f n u χ c E →
        d.FrozenStages hj X a f n u H E →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) := by
  obtain ⟨c,hc,he⟩ := frozen_trial_moment W φ m B hp (by decide : 0 < 128)
  refine ⟨c,hc,?_⟩
  rintro χ hχ ⟨b,K,C,hb,hc'⟩ a f n hf
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((hc' (f+2+2*(4*n)) n).and
    (frozen_origin_sensor W φ m hB hp (f+2+2*(4*n))))
  filter_upwards [he,frozen_pulse W φ m B hχ a n hf,
    frozen_response_jump W φ m B hp c,eventually_ge_atTop L] with N h₁ h₂ h₃ h₄
  intro A θ M J s w d hP C' r b' u h hg hq hr hb' z p x X j hj H E hs hst y
  have hA := s.pos
  have hl : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [hA]).trans hP.1
  have hh : d.FrozenHigh X 256 H c := h₁ d hl h hg hq hr hb' x hj.le
  refine h₃ d h hj hh ?_ y
  obtain ⟨hw,ho⟩ := hL A (h₄.trans d.fit.low)
  intro l hmem
  rcases hst l hmem with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact ho d hP hj hmem ht hs.activation h hg hq hr hb' x hu
  obtain ⟨ε,D,κ,o,hε,hz⟩ := hw s
  exact h₂ d hj hmem hh ht hε hb le_rfl hz hs.measurable hs.tail hs.compact hs.cells hu

end Board
end Gauge
end Critical.Shield.Method.Vary
