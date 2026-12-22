import Critical.AnnulusFreeGradientTwinResult
import Critical.AnnulusFreeGradientTwinGrowth
import Critical.AnnulusFreeGradientMatched

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientTwinRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularGradientTwinRuleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientTwinRuleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}

open Room (HeatedColumn column)

local notation "D₂" => Real.exp (-256*((historyExponent m+63)*A))

local notation "ε₀" => 1/N^12

open Room (ScaledEighth)


open Shot.Backheat Room
local notation "D₃" => Real.exp (-256*((historyExponent m+64)*A))


variable {n : ℕ} {γ δ ξ : ℝ}

def TwinRule (j n : ℕ) (K H γ δ C ξ κ : ℝ) : Prop :=
  let k := level s N θ j
  let Z := probeMoment N θ n
  ∀ (hs : k ≤ s.grid.k) (z z' : ℕ → Ω),
    (h₀).TightAt hs z n K γ δ C ξ → (h₀).TightAt hs z' n K γ δ C ξ →
    z ∈ (h₀).safe k → z' ∈ (h₀).safe k →
    (h₀).FullMoments k z κ Z → (h₀).FullMoments k z' κ Z →
    (h₀).Resolved (endLevel+1) k z → (h₀).Resolved (endLevel+1) k z' →
    (h₀).EnergyBound (π₀) k (w.2.1.2.1*gradientSize N θ) z' →
    ∀ x : UnitTorus, ∀ R : ℝ,
      let c := Real.exp (6*(κ/8)*(R/(rad j)))
      1 ≤ c → 2*|K| * H ≤ c → c ≤ Real.exp A →
      (∀ {i} (hi : i < s.grid.k), i < k → ∀ y, dist y x ≤ 2*R →
        (h₀).ProbeClose hi z z' y H c) →
      ∀ D : D₀, (h₀).LocalChange k z z' D x κ (rad j) R N

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem twin_rule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (K γ : ℝ) (n : ℕ) (hδ : 0 < δ) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hH : 0 ≤ H) (hk : 0 < κ) (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A M J : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M), 1 ≤ w.2.1.2.1*A → w ∈ Plate β J A →
      ∀ {j}, j ≤ Tangent.Radii.count N A θ → d.TwinRule j n K H γ δ C ξ κ := by
  obtain ⟨G,hG⟩ := pair_differential ψ_smooth 2
  obtain ⟨L,hL⟩ := family.probe_differential (K^2/(10*q.setup.δ))
  have hk' : 0 < 2*κ := by positivity
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((plane_universal (W:=W) (B:=B) φ m).and (ready_pair (W:=W) (B:=B) φ m hδ))
  filter_upwards [twin_prices q hk' C H (zero_le_one.trans hG.positive) hL.nonneg n ht hu,
    gradient_budget q.setup φ hk ht C 0,eventually_ge_atTop A₀] with
    N hp hn hn' A M J w s d hga hP j hj
  obtain ⟨hh,hr,_⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hc₁,hc₂⟩ := h₀' A (hn'.trans d.fit.low)
  have hN : 1 ≤ N := by linarith only [hn.1]
  have hD : gradientSize N θ ≤ N := by
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le hN
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
  have ha := nonneg_of_mul_nonneg_left (zero_le_one.trans hga) s.pos
  unfold TwinRule
  dsimp only
  intro hs z z' p p' hz hz' hm hm' h₁ h₂ hE x R hb hl hc hclose D
  have hcost := hc₁ d.room.self_of_nhds hP.1
    (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _) K p.1
  exact p.local_change p' hc₂ hga hcost hC hξ hδ hG hL hH hk'
    (zero_le_one.trans hp.1) (zero_le_one.trans hN) hp.2 (hr.trans hh)
    hz hz' hm hm' h₁ h₂ hE (mul_le_mul_of_nonneg_left hD ha) hb hl hc rfl hclose D

end Board
end Gauge
end Critical.Shield.Method.Vary
