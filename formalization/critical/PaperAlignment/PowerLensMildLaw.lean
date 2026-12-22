import PaperAlignment.PowerLensMildOrders
import PaperAlignment.PowerLensProjectionLaw
import PaperAlignment.PowerCrudeFreeGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildResultlensProjectionLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ProbabilityTheory

set_option maxHeartbeats 2200000


/-- Both sides of every jump, at every intermediate radius. The conditioning
uses just the available levels, and the same rare events as the internal proof. -/
theorem T_supp_short_all_windows {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ {M C : ℝ}, 0 < M → 0 ≤ C → ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A : ℝ} {x₀ : State} {s : Gauge W φ m B A},
          N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) {a₁ b₁ : ℝ}, |a₁| ≤ N →
            |b₁| ≤ (2+C)*(x₀.2.1^2)^2 → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let H := trialInput x₀.2.1 N x
          d.MildFinite hσ e X k a H K₀ τ ∧ d.MildRare hσ e X k (a+1) H ∧
          d.MildSuppression hσ e X k v o H ∧ d.MildSuppressionRatio hσ e X k v o H := by
  letI : HeatRatio := ⟨σ,hσ,uσ.trans (by norm_num)⟩
  have hlow : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  filter_upwards [T_supp_mild_trial hσ uσ W φ K₀ hK,hlow] with β hp hβ
  filter_upwards [hp] with B hp
  obtain ⟨q,m,hM,he⟩ := hp
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he] with R he
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with J he hJ
  intro θ hθ ht
  obtain ⟨a,τ,ht',he⟩ := he hθ
  refine ⟨a,τ,ht',?_⟩
  intro M C hm hc v o
  filter_upwards [he M v o,free_board_exists W φ m B hβ
    (by positivity : 0 < 2*J) hθ ht hm,Tangent.Radii.regime hc hθ ht] with N he hboard hreg
  intro A x₀ s ha hb hx hrun
  obtain ⟨d,hgood⟩ := hboard (s:=s) ha hb hx
  have hfilter : d.FilteredAtEnd := ⟨Set.univ,by rw [Set.inter_univ]; exact hgood,permitted_univ m A P⟩
  refine ⟨d,hgood,?_⟩
  intro k hk y h₁ h₂ e a₁ b₁ ha' hb' x X H
  obtain ⟨hp,hr⟩ := he d hreg hx hrun hfilter hk y h₁ h₂ e ha' hb' x
  exact ⟨d.projection_mild_rows hσ (e:=e) hk hreg h₁ hp,hr⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
