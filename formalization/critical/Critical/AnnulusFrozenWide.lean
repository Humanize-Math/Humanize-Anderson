import Critical.MeterSensorRadius
import Critical.AnnulusFrozenResult
import Critical.AnnulusFrozenExponent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



/-- The order of quantifiers permits choosing the spatial multiplier
before constructing a method. In particular it need not depend on the
response estimates for the resulting process. -/
theorem locked_stage_wide (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    ∀ {m : Method q.setup}, m.H = h →
    lockedWidth W φ q.setup.pos B hb K (frozenExponent q h K) ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    ∀ {χ : ℝ}, 0 < χ →
    ∀ a f n : ℕ, 1 ≤ f → ∀ᶠ N in atTop,
    ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      ∀ {C r b u : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |r| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial r b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)}, d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.FrozenStages hj X a f n u H E →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) := by
  intro m hm hw hloc hfam χ hχ a f n hf
  subst h
  have hc := frozenExponent_nonneg m K
  have hs : FrozenPrepared W φ m B (max 0 (frozenExponent q m.H K) + 26) := by
    obtain ⟨C,_,hp⟩ := (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q m.H K))
        (by norm_num : (0:ℝ) ≤ 26))).choose_spec (q := q) rfl (m := m) hw hloc hfam
    exact ⟨b,K,C,hb.le,hp⟩
  rw [max_eq_right hc] at hs
  obtain ⟨b₀,K₀,C,hb₀,hc'⟩ := hs
  let c := frozenExponent q m.H K
  have hp := hfam.profiles
  have he := frozen_high_explicit W φ m B hb hloc (by decide : 0 < 128)
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((hc' (f+2+2*(4*n)) n).and
    (frozen_origin_sensor W φ m hB hp (f+2+2*(4*n))))
  filter_upwards [he,frozen_pulse W φ m B hχ a n hf,
    frozen_response_jump W φ m B hp c,eventually_ge_atTop L] with N h₁ h₂ h₃ h₄
  intro A θ M J s w d hP C' r b' u h hg hq hr hb' z p x X j hj H E hs hst y
  have hA := s.pos
  have hl : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [hA]).trans hP.1
  have hh : d.FrozenHigh X 256 H c := by
    have hv := d.trial_request h hg hq hr hb' x hj.le
    have hu : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h hg hq hr hb' d.fit.low).2.2
    exact h₁ d hl hu X hv (fun hy => (balancing_norm s.pos.le hy).trans hv)
  refine h₃ d h hj hh ?_ y
  obtain ⟨hw,ho⟩ := hL A (h₄.trans d.fit.low)
  intro l hmem
  rcases hst l hmem with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact ho d hP hj hmem ht hs.activation h hg hq hr hb' x hu
  obtain ⟨ε,D,κ,o,hε,hz⟩ := hw s
  exact h₂ d hj hmem hh ht hε hb₀ le_rfl hz hs.measurable hs.tail hs.compact hs.cells hu


theorem frozen_stage_wide (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    ∀ {χ : ℝ}, 0 < χ →
    ∀ a f n : ℕ, 1 ≤ f → ∀ᶠ N in atTop,
    ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      ∀ {C r b u : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |r| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial r b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)}, d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.FrozenStages hj X a f n u H E →
        ∀ y : PT, eLpNorm (d.frozenJump hj X y) 128 (d.frozenPointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) :=
  ⟨lockedWidth W φ q.setup.pos B hb K (frozenExponent q h K),
    locked_stage_wide W φ q hB h hb K⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
