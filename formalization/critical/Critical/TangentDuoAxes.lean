import Critical.TangentDuoTransfer
import Critical.TangentDuoTable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoAxesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}

local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm

open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem enlarged_direction {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}
    (hσ : 0 < σ) {a : ℝ} (ha : σ ≤ a)
    (hm : cellMassSpeed A N J σ b r)
    (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*v| ≤ 800/Real.sqrt N) :
    cellMassSpeed A N J a b r ∧ ‖(σ/a) • L‖ ≤ 1 ∧ |a⁻¹*v| ≤ 800/Real.sqrt N ∧
      arcDirection b r v (a • ((σ/a) • L)) = arcDirection b r v (σ • L) := by
  have ha' := hσ.trans_le ha
  have hi : a⁻¹ ≤ σ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hσ ha
  have he (u : ℝ) : |a⁻¹*u| ≤ |σ⁻¹*u| := by
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr ha'),abs_of_pos (inv_pos.mpr hσ)]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  refine ⟨?_,?_,(he v).trans hl,?_⟩
  · unfold cellMassSpeed at hm ⊢
    rw [abs_mul] at hm ⊢
    exact (mul_le_mul_of_nonneg_right (he _) (abs_nonneg _)).trans_lt hm
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ σ/a)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one ha').mpr ha)).trans hL
  · rw [smul_smul,mul_div_cancel₀ _ ha'.ne']

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem enlarged_allowance (hn : 1 ≤ N) (hs : 0 ≤ σ) :
    N^(1/50:ℝ)*σ ≤ duoScale N σ := by
  have hp := zero_le_one.trans hn
  unfold duoScale Tangent.Origin.root
  rw [← Real.rpow_mul_natCast hp]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hs

/-- A common rescaling of the same physical direction removes a priori
bounds on the point norms of *both* meshes. The enlarged-scale estimates
are needed only at radii strictly larger than the requested scale. -/
theorem SensorSetup.axes_path {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ β/32 ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∃ d₂ : ℝ, 32 ≤ d₂ ∧ ∀ (d₁ : ℕ), d₂ ≤ d₁ →
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 160 ≤ F ∧ ∀ C f d₀ : ℝ, 1 ≤ C → 0 < f → f ≤ c → F ≤ d₀ →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {D₀ : ℝ} (p : FlatBoard d.room.self_of_nhds θ D₀), |D₀| ≤ A →
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      let S := N^(1/50:ℝ)
      let early := fun a => ∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ S*a
      let late := fun a => ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S*a
      (∀ a ≥ σ, early a → late a → e ≠ 0 → p.ShortRows Y N (duoScale N a) d₁) →
      (∀ a > σ, early a → late a →
        d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N a f d₀ →
        ∃ p₁ p₂ : Tangent.Budget, p₁.J = Tangent.Radii.count N A θ ∧ p₂.J = p.grid.part.count ∧
          d.physicalReadings.Axis p₁ X (S*a) ∧ p.terminalRows.Axis p₂ Y (S*a)) →
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N σ f d₀ ∧
        early σ ∧ late σ := by
  obtain ⟨c,hc,hc',hf⟩ := h.short_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg hd
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hf] with R hf
  filter_upwards [hf] with J hf
  obtain ⟨d₂,h₂,hf⟩ := hf
  refine ⟨d₂,h₂,?_⟩
  intro d₁ hd₁ θ M hθ hθ'
  obtain ⟨F,hF,hf⟩ := hf d₁ hd₁ θ M hθ hθ'
  refine ⟨F,hF,?_⟩
  intro C f d₀ hC hpf hfc hfd
  filter_upwards [hf C f d₀ hC hpf hfc hfd] with N hf
  intro A σ x s d hsig hline hP hr hg hq b r v L hσ hm hL hl e X hrun D₀ p hD₀ Y S early late hₛ hₐ
  let Q := fun a => d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N A θ 0) N a f d₀
  have hn := d.fit.positive.le
  have hp := zero_lt_one.trans_le hn
  have hS : 0 < S := Real.rpow_pos_of_pos hp _
  refine Readings.axes (r₁:=d.physicalReadings) (r₂:=p.terminalRows)
    (x₁:=X) (x₂:=Y) (j:=Tangent.Radii.count N A θ) (k:=p.grid.part.count)
    hσ hS Q ?_ (fun a ha hQ h₁ h₂ => hₐ a ha h₁ h₂ hQ)
  intro a ha h₁ h₂
  obtain ⟨hm',hL',hl',he⟩ := enlarged_direction hσ ha hm hL hl
  have ha' := hσ.trans_le ha
  have he' : arcDirection b r v (a • ((σ/a) • L)) = e := he
  have hw := hf d hsig hline hP hr hg hq (L:=(σ/a) • L) (v:=v) ha' hm' hL' hl'
  rw [he'] at hw
  exact hw (fun i hi => (h₁ i hi).trans (enlarged_allowance hn ha'.le))
    hrun p hD₀ (hₛ a ha h₁ h₂)

end Board
end Gauge
end Critical.Shield.Method.Vary
