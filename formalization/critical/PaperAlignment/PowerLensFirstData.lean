import PaperAlignment.PowerLensFirstIncoming
import PaperAlignment.PowerLensTrialPhysical
import PaperAlignment.PowerCrudeFreeGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensFirstDataInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100)


include uσ₁ in
/-- Uniform in the width M. For the very first physical trial row one
can instantiate the short-heat hypothesis using an auxiliary board. -/
theorem first_trial_data (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ → ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
        ∃ (D τ : ℝ), 0 ≤ D ∧ 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C M : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          ∀ (hj : 0 < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ}, |a₁| ≤ N →
            |b₁| ≤ (2+C)*(x₀.2.1^2)^2 → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let E := A^6*trialInput x₀.2.1 N x
          ‖X‖ ≤ E ∧ d.ShortIncoming hσ₁ hj X D τ K₀ E E := by
  filter_upwards [T_supp_short_trial_initial_all hσ₁ uσ₁ W φ b₀ hb₀' hβ] with B he
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [he m hprice hs hcover hsc family hh hδ hgauge K₀ hK hK'] with R hm
  filter_upwards [hm,eventually_gt_atTop (0:ℝ)] with J hm hJ
  intro θ hθ ht
  obtain ⟨a,τ,ht',he⟩ := hm hθ 1 0
  refine ⟨2*(a:ℝ)+1,τ,by positivity,ht',?_⟩
  filter_upwards [he,free_board_exists W φ m B hβ (by positivity : 0 < 2*J)
    hθ ht (by norm_num : (0:ℝ) < 1),eventually_ge_atTop (2:ℝ)] with N he hboard hn
  intro A C M x₀ s d hreg hx hrun hj a₁ b₁ ha hb x X E
  obtain ⟨d',_⟩ := hboard (s:=s) d.fit.low d.fit.high hx
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  have hX := d.trial_budget_origin hw hreg hg hq ha hb x
  refine ⟨d.prefix_trial_norm hw hreg hg hq ha hb x,
    d.first_transfer hσ₁ d' hj X hreg hn d.fit.high hX.nn (by linarith only [hK]) ?_⟩
  intro e p v hv
  let r := Tangent.Radii.radius N A θ 0
  have hr : Real.exp (Real.log r) = r := Real.exp_log (d.fit.pos hj.le)
  have h₁ : r ≤ Real.exp (Real.log r) := hr.symm.le
  have h₂ : Real.exp (Real.log r) ≤ Tangent.Radii.radius N A θ (0+1) :=
    hr.le.trans (d.fit.site_le hreg (Nat.zero_le 1) hj)
  have h₃ : Real.exp (Real.log r) ≤ (⌊A⌋₊:ℝ)^0*r := by rw [hr,pow_zero,one_mul]
  have hu := he d' hreg hx hrun hj (Real.log r) h₁ h₂ h₃ e X hX p v hv
  rw [hr] at hu
  exact hu

end Board
end Gauge
end Critical.Shield.Method.Vary
end
