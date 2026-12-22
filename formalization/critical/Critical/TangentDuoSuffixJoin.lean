import Critical.TangentDuoSuffixShade
import Critical.TangentDuoSuffixRates

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSuffixJoinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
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



variable {h : s.Room w} {D₀ : ℝ}





open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

def tailPrice (C₀ R D : ℝ) :=
  Cubic.Feed.matrixBudget C₀ R D + (D+8*(320*R+1))

theorem SensorSetup.path_under_tails {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ C₀ D ξ H δ : ℝ, 0 ≤ C₀ → 0 ≤ D → Meter.LeadingBounds ξ →
      Meter.LeadingBounds H → 2*ξ ≤ β*H → 0 ≤ δ → δ < 1/200 →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine → |D₀| ≤ A →
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let r₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity r₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      s.TerminalControl (b r) e (C₀*σ) →
      (AllModes W φ m B J R N → ∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e r₀ N a f d₀ →
        ‖(σ/a) • L‖ ≤ 1 → cellMassSpeed A N J a b r → |a⁻¹*v| ≤ 800/Real.sqrt N →
        d.room.self_of_nhds.ScalarRemainders e ((σ/a) • L) r₀ (-(2*β)*A) N a ∧
        d.room.self_of_nhds.TailTests e r₀ N a D ∧ (d.ActualRows p e a C₀ (tailPrice C₀ R D) H → d.Fluctuations p e a)) →
      d.room.self_of_nhds.PathProbes e r₀ N σ f d₀ ∧ early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.path_under_fluctuations hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with R hf hR
  filter_upwards [hf,all_modes W φ m hB family hT R] with J hf hwm
  intro θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hc₀ hpf hfc hfd C₀ D ξ H δ hC₀ hD hξ hH hξH hδ₀ hd'
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  let K₀ := tailPrice C₀ R D
  have hp := Stay.traceMass_nonneg
  have hK : 0 ≤ Cubic.Feed.matrixBudget C₀ R D := by unfold Cubic.Feed.matrixBudget; positivity
  have hq : Cubic.Feed.matrixBudget C₀ R D ≤ K₀ := le_add_of_nonneg_right (by positivity)
  have hw : D+8*(320*R+1) ≤ K₀ := le_add_of_nonneg_left hK
  filter_upwards [hf C f d₀ hC hc₀ hpf hfc hfd C₀ K₀ ξ H δ hC₀ (hK.trans hq)
    hξ hH hξH hδ₀ hd',pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,hwm]
    with N hf hthr hwm
  intro A D₀ σ u₀ r v s b L d p hsig hline hD₀ hpath hi hx fr hs hL hmass hsl
    e r₀ X Y S early late hpay hsteps
  refine hf d p hsig hline hD₀ hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl hpay ?_
  intro a ha hearly hlate hprob hL' hm' hl'
  obtain ⟨hr,ht,hc⟩ := hsteps hwm.1 a ha hearly hlate hprob hL' hm' hl'
  refine ⟨hr,?_,hc⟩
  have t := hthr A d.fit.low
  have hband := coupling_band d.fit hx
  have hg₀ := (hpath.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hsp := (jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')).trans
    (mul_le_mul_of_nonneg_left ha.le (Real.exp_pos _).le)
  let q₁ := s.strip_shot (show -A ≤ -β*A by
    linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]) le_rfl
  exact hprob.tail_rates d.room d.fit t.regular hβ hi hx hpath.evidence (hs.trans ha)
    hpath.moving t.wide hR t.height hC₀ (hpay.mono (mul_le_mul_of_nonneg_left ha.le hC₀))
    q₁ hpath.back fr hg' hsp t.left hwm.2 hD hq hw ht

end Board
end Gauge
end Critical.Shield.Method.Vary
