import PaperAlignment.AmplitudePivot
import PaperAlignment.DampedBoard

/-! The detector uses time speed one and the final D bound. It never
needs the off-axis terminal rows for its comparison argument. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeDetectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}


namespace Gauge.Board

variable (b₀ : Board s w N θ M)
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "P₀" => s.endShot b₀.fit b₀.small
local notation "H₀" => b₀.room.self_of_nhds
local notation "V₀" => Tangent.Match.Velocity MatrixData

theorem axis_detector_solution (hg : 0 < w.2.1.2.1) (hg' : w.2.1.2.1 ≤ 1) (hC : 0 ≤ C)
    (hu : 4*(1+C)*Real.exp (-A/8) ≤ Real.exp (-A/9))
    (htr : ∀ X : V₀, X.1 = 1 →
      ‖direction (reverseVelocity r₀ w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      (P₀).FixedTransport (H₀) (b₀.finalBlock.U X)) {v : State}
    (hvel : ‖direction v‖ ≤ Real.exp (8*A))
    (hv : Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1)
      (Shooting.axisRows (s.measurements b₀.fit b₀.small b₀.room (b₀.price b₀.cumulant b₀.fourth))) v) :
    ∃ (U : (ℕ → Ω) → Operator) (D : ℝ), (P₀).FixedTransport (H₀) U ∧
      (P₀).Points (H₀) (direction v) U D ∧ 0 ≤ D ∧ D ≤ Real.exp (-A/9) := by
  let e := b₀.price b₀.cumulant b₀.fourth
  let T := s.measurements b₀.fit b₀.small b₀.room e
  obtain ⟨a,b,ρ,_,hv',_,_,_,_,hD⟩ := hv
  let X := Tangent.Match.trial a b w.2.1.2.1 (1,ρ)
  have he : v = reverseVelocity r₀ w.2.1.2.1 X := hv'
  rw [he] at hvel ⊢
  obtain ⟨hpos,hp⟩ := b₀.detector_response (X:=X) rfl
  exact ⟨_,_,htr X rfl hvel,hp,hpos,
    Shooting.terminal_D (T:=T) (X:=X) b₀.fit hg hg' hC hu (hD k₀ le_rfl)⟩

theorem axis_scalar_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C E : ℝ)
    (hb : β ≤ 1/100000000) (hC : 0 ≤ C)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {n : ℕ} {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
        ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
        ∀ v, Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1) (Shooting.axisRows T) v → d.ScalarTests v E := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (transport W φ m B)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (Shot.detector_run W φ m B E hb)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (Shooting.final_margin C)
  filter_upwards [detector_safe W φ m J R hb hc,small_cutoff W φ m B,
    eventually_ge_atTop U,eventually_ge_atTop V,eventually_ge_atTop Y,
    eventually_ge_atTop (|Tangent.cost C| + 1),eventually_ge_atTop (184*(1+C)),
    eventually_ge_atTop (64:ℝ)] with N hsafe he h₀ h₁ h₂ h₃ h₄ h₅ hcov
  intro n A θ M w s d hs hn ha T v hv
  have hp : w ∈ Plate β J A := by rw [ha];exact hs.2.plate hcov.positive (by linarith only [h₅])
  have hl := d.fit.low
  obtain ⟨hg,hq⟩ := Plate.coupling hp (by linarith only [h₅]) hl
  have hg' : w.2.1.2.1 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left h₅ (sq_nonneg w.2.1.2.1)
    nlinarith only [hh,hq,sq_nonneg (w.2.1.2.1-1)]
  have hd := (leading_le hp.2.2 (by linarith only [d.small])
    (s.pos.trans_le (Plate.limits hp s.pos.le).1)).2
  have hb' := Shooting.detector_velocity d.fit hg hg' hC (h₃.trans hl) (h₄.trans hl) hd hv
  obtain ⟨U,D,ht,hh,hnonneg,hu⟩ :=
    d.axis_detector_solution hg hg' hC (hY A (h₂.trans hl))
      (fun X hx hv => (hU A (h₀.trans hl) d (he d hp) X hx hv).2) hb' hv
  exact hV A (h₁.trans hl) (s.endShot d.fit d.small) d.room hg hb'
    (hsafe hcov hs hn ha d.room d.room.self_of_nhds) ht hh hnonneg hu

end Gauge.Board
end Critical.Shield.Method.Vary
