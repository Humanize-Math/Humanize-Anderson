import PaperAlignment.PowerLensCrudeSeries

/-! The complete calibration of the two integer moment levels. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulCrudeIntegerulGateIntegerulMildResultiEarlierFaceIntegerUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory
variable [HeatRatio]

/-- At every block, with the original law defining the envelope,
    the point and localization conclusions have order 128. Suppression
    is proved at order 127 and hence at all smaller positive integer orders. -/
theorem lens_certified_full_integer (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup), Nonempty (Alarm.Family m) ∧
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ →
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ M : ℝ, ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let H := trialInput x₀.2.1 ⌊A⌋₊ x
          (∀ {i} (hi : i ≤ Tangent.Radii.count N A θ), d.mildFullPeak hσ hi X ≠ ⊤) ∧
          (∀ y : ℝ, Tangent.Radii.radius N A θ k ≤ Real.exp y →
            Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) → ∀ e : s.Shot y,
            ∀ {i : ℕ}, k ≤ i → i ≤ k+1 → ∀ (hi : i ≤ Tangent.Radii.count N A θ) (z : PT),
              d.MildFaceFineFront hσ hi X e k a v o H K₀ τ z ∧
              d.GateSuppression y (d.shortRowEntry hσ hi X e.bound e.arc z)
                (d.mildFullMajor hσ X H k) v o) ∧
          ∀ {j : ℕ} (hj : j < s.grid.k),
            Tangent.Radii.radius N A θ k ≤ Real.exp (s.grid.logPoint (j+1)) →
            Real.exp (s.grid.logPoint (j+1)) < Tangent.Radii.radius N A θ (k+1) →
            ∀ {i : ℕ}, k ≤ i → i ≤ k+1 → ∀ (hi : i ≤ Tangent.Radii.count N A θ) (z : PT),
            d.MildFaceFinePost hσ hi X hj k a H K₀ τ z ∧
              d.GateSuppression (s.grid.logPoint (j+1))
                (d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) z)
                (d.mildFullMajor hσ X H k) v o ∧
              Bound ν₀ 127 (d.briefFaceEntry hσ hi X hj z) ((A^v)⁻¹*d.mildFullMajor hσ X H k) := by
  filter_upwards [lens_certified_full_switches hσ uσ W φ K₀ hK] with β hp
  filter_upwards [hp] with B hp
  obtain ⟨q,m,hcal,hM,he⟩ := hp
  refine ⟨q,m,hcal,hM,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he] with J he
  intro θ hθ
  obtain ⟨a,τ,ht',he⟩ := he hθ
  refine ⟨a,τ,ht',?_⟩
  intro M v o
  filter_upwards [he M (faceUpgrade (a+2) v) o] with N he
  intro A C x₀ s d hreg hx hrun hfilter k hk a₁ b₁ ha hb₁ x X H
  obtain ⟨hg,hf,hh,hp⟩ := he d hreg hx hrun hfilter hk ha hb₁ x
  refine ⟨hf,?_,?_⟩
  · intro y h₁ h₂ e i hi₁ hi₂ hi z
    have hf' := d.mild_face_front_fine hσ X hi z (hh y h₁ h₂ e hi₁ hi₂ hi z)
    refine ⟨hf',?_⟩
    intro ι I S hI he
    exact hf'.2.2 I S hI (.inr (.inr (fun i hi => hg y h₁ h₂ (he i hi))))
  intro j hj h₁ h₂ i hi₁ hi₂ hi z
  obtain ⟨h₃,h₄⟩ := hp hj h₁ h₂ hi₁ hi₂ hi z
  have hb := d.mild_face_back_fine hσ X hi hj z h₃
  refine ⟨hb,?_,d.mild_face_switch_fine hσ X (o:=o) hk hi hj h₂ z ?_ hb h₄⟩
  · intro ι I S hI he
    exact hb.2.2 v o I S hI (fun i hi => hg _ h₁ h₂.le (he i hi))
  intro e
  exact d.mild_face_front_fine hσ X hi z (hh _ h₁ h₂.le e hi₁ hi₂ hi z)




end Board
end Gauge
end Critical.Shield.Method.Vary
end

