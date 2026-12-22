import PaperAlignment.PowerLensMildOrigin
import PaperAlignment.PowerLensMildPiece
import PaperAlignment.PowerLensMildReduce
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildResultulMildEveryiEarlierTrialAll4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
set_option maxHeartbeats 1800000

theorem mild_jump_every_window {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ →
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            d.MildPaper hσ e X k a H K₀ τ ∧ d.MildRare hσ e X k (a+1) H := by
  filter_upwards [mild_jump_initial hσ uσ W φ b₀ hb₀' hβ,mild_paid_support hσ uσ W φ b₀ hb₀' hβ] with B hs hl
  intro q m hprice K u hsetup hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hs m hprice hsetup hcover hsc family hh hδ hgauge K₀ hK hK',
    hl m hprice hsetup hcover hsc family hh hδ hgauge K₀ hK hK'] with R hs hl
  filter_upwards [hs,hl] with J hs hl
  obtain ⟨n,hl⟩ := hl
  intro θ hθ
  let f := largePower θ (chosenPower 30) (2*n) + 2
  obtain ⟨b,γ,hγ,hl⟩ := hl hθ 30 le_rfl
  obtain ⟨a,τ,hτ,hs⟩ := hs hθ f
  refine ⟨max a b,min τ γ,lt_min hτ hγ,?_⟩
  intro M
  filter_upwards [hs M,hl M] with N hs hl
  intro A C x₀ s d hr hx hrun hfilter k hk y h₁ h₂ e X H hX
  have hA := d.fit.positive.le.trans d.fit.low
  have hQ := (d.charge_nn hk.le X).trans
    (d.charge_le_paperMajor hk.le X (hX.nn))
  rcases le_total (Real.exp y) ((⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0) with hcut | hcut
  · exact mild_enlarge hσ (e:=e) hA hQ (le_max_left a b) (min_le_left τ γ)
      (hs d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)
  exact mild_enlarge hσ (e:=e) hA hQ (le_max_right a b) (min_le_right τ γ)
    (hl d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

