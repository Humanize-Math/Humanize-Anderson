import PaperAlignment.EarlierTrialAll
import PaperAlignment.EarlierTrialOrigin

/-! Physical T:supp with the paper's input size, including the independent mass coordinate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialResultUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable [HeatRatio]

/-- The trial coefficients a₁ and b₁ denote s₀² a♭ and w♭.
    There is no unweighted forward-norm hypothesis. -/
theorem T_supp_trial_orders (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) {a₁ b₁ : ℝ}, |a₁| ≤ N →
            |b₁| ≤ (2+C)*(x₀.2.1^2)^2 → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let H := trialInput x₀.2.1 N x
          d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H ∧ d.JumpSuppression e X k v o H ∧ d.JumpSuppressionRatio e X k v o H := by
  filter_upwards [T_supp_scaled_orders W φ (K₀+6) (by linarith only [hK])] with β hp
  filter_upwards [hp] with B hp
  obtain ⟨q,m,hM,he⟩ := hp
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he] with J he
  intro θ hθ M
  obtain ⟨a,τ,ht',he⟩ := he hθ M
  refine ⟨a+6,τ,ht',?_⟩
  intro v o
  filter_upwards [he (v+6) o] with N he
  intro A C x₀ s d hreg hx hrun hfilter k hk y h₁ h₂ e a₁ b₁ ha hb x X H
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  have hX := d.trial_budget_origin hw hreg hg hq ha hb x
  have hA := s.pos
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos hA 6)
  obtain ⟨h₃,h₄,h₅,h₆⟩ := he d hreg hx hrun hfilter hk y h₁ h₂ e X hX
  obtain ⟨hp,hr⟩ := trial_reduce (e:=e) hk.le hH ⟨h₃,h₄⟩
  have h₇ : (A^(v+6))⁻¹*d.paperMajor X (A^6*H) k ≤ (A^v)⁻¹*d.paperMajor X H k := by
    refine (mul_le_mul_of_nonneg_left (trial_major_reduce (d:=d) hk.le X H) (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
    ring
  refine ⟨hp,hr,?_,?_⟩
  · intro l hj hj' hl₀ p V ι I S hI he
    exact (h₅ hj hj' hl₀ p I S hI he).mono h₇
  intro l hj hj' hl₀ p V ι I S hI he
  exact (h₆ hj hj' hl₀ p I S hI he).mono h₇

#print axioms T_supp_trial_orders

end Board
end Gauge
end Critical.Shield.Method.Vary
end