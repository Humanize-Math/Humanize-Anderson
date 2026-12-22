import Critical.SpatialWindowCallback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowCurrentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem flexible_current (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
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
        d.FrozenStages hj X (a+Even.offsetDegree χ A) f n u H E →
        ∀ l ∈ between s N θ j, d.FrozenPrice hj X l H (frozenExponent q h K) := by
  intro L m hm hw hloc hfam χ hχ a f n hf
  subst h
  have hc : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    have h₁ := allGain_nn m K
    have h₂ := q.setup.loss.pos
    have h₃ := historyExponent_nonneg m
    positivity
  have hs : FrozenPrepared W φ m B (max 0 (frozenExponent q m.H K) + 26) := by
    obtain ⟨C,_,hp'⟩ := (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q m.H K)) (by norm_num : (0:ℝ) ≤ 26))).choose_spec
      rfl hw hloc hfam
    exact ⟨b,K,C,hb.le,hp'⟩
  rw [max_eq_right hc] at hs
  obtain ⟨b₀,K₀,C,hb₀,hc'⟩ := hs
  let c := frozenExponent q m.H K
  have hp := hfam.profiles
  have he := frozen_high_explicit W φ m B hb hloc (by decide : 0 < 128)
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((hc' (f+2+2*(4*n)) n).and
    (frozen_origin_sensor W φ m hB hp (f+2+2*(4*n))))
  filter_upwards [he,flexible_pulse W φ m B hχ a n hf,
    eventually_ge_atTop L] with N h₁ h₂ h₄
  intro A θ M J s w d hP C' r b' u h hg hq hr hb' z p x X j hj H E hs hst
  have hA := s.pos
  have hl : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [hA]).trans hP.1
  have hh : d.FrozenHigh X 256 H c := by
    have hv := d.trial_request h hg hq hr hb' x hj.le
    have hu : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h hg hq hr hb' d.fit.low).2.2
    exact h₁ d hl hu X hv (fun hy => (balancing_norm s.pos.le hy).trans hv)
  obtain ⟨hw,ho⟩ := hL A (h₄.trans d.fit.low)
  intro l hmem
  rcases hst l hmem with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact ho d hP hj hmem ht hs.activation h hg hq hr hb' x hu
  obtain ⟨ε,D,κ,o,hε,hz⟩ := hw s
  exact h₂ d hj hmem hh ht hε hb₀ le_rfl hz hs.measurable hs.tail hs.compact hs.cells hu


open Alarm.OffBall

theorem current_relay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    OffBall.Clipping W φ 64 B → OffBall.Clipping W φ ((crudePrice m+2)+10) B →
    OffBall.Clipping W φ (crudePrice m+2) (B/2) → TalentiSharpSobolev4 → 103 < m.H →
    q.δ ≤ β → β ≤ 1/100000000 → (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {χ : ℝ}, 0 < χ → ∀ (r f n : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)} {u : ℝ}, d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.FrozenRelay hj X (r+Even.offsetDegree χ A) f n u H E →
        ∀ l ∈ between s N θ j, d.FrozenPrice hj X l H (frozenExponent q h K) := by
  intro L m hm hw hloc family h₁ h₂ h₃ hT hh hδ hβ hg
  filter_upwards [calibrated_all W φ m hB family h₁ h₂ h₃ hT hh hδ hβ hg] with R h₆
  filter_upwards [h₆] with J h₈
  intro χ hχ r f n hf θ M
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (frozen_opening W φ m hB family.profiles
    (f+2+2*(4*n)) θ M)
  filter_upwards [h₈,flexible_current W φ q hB h hb K hm hw hloc family hχ r f n hf,eventually_ge_atTop T,
    Shot.calibration_safe W φ m J R hβ h₃] with N hcal hstage hL hsafe
  intro hv A s w d u₀ hA hB' hN' hP hS C a b h hg' hq ha hb z p x X j hj H E u hrep hst
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  refine hstage d hP h hg' hq ha hb x hj hrep ?_
  intro l hl
  rcases le_or_gt (s.grid.t (l+1)) (A^(f+2+2*(4*n))*s.grid.t 0) with hu|hu
  · exact Or.inl ⟨hu,hT' A (hL.trans d.fit.low) d hP hj hl hu hs
      (fun _ _ hi => hcal hv d hA hB' hN' hP hS hq hi) h hg' hq ha hb x⟩
  exact Or.inr ⟨hu.le,hst l hl hu⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
