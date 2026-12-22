import Critical.TangentSlotNearArc
import Critical.TangentSlotSample
import Critical.TangentSlotNearLinear
import Critical.TangentSlotPulseCapped
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearReachFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearReachSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearReachBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

theorem live_supplied (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    d.supplied X hk (indices i) = d.force hi hk X := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have he (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  funext z
  simp only [supplied, Room.correctedJet]
  rw [he]
  rfl

theorem live_reach (hs : d.DecisionSignals) (h : Regime C N θ)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (indices i) → Reach s (indices i) (d.force hi hk X z) := by
  have hl := (d.scheduled_radius h hi).1
  have he := (ae_restrict_iff' ((h₀).safe_meas hl.le)).mp (d.force_eq hi hk X)
  filter_upwards [d.sample_reach hs hk X hl,he] with z hz hv h₁
  rw [hv h₁,←hs.state hl.le hk X z]
  intro x y r f g hf hg hxy
  rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_left,hz h₁ hf hg hxy,mul_zero]

theorem live_force (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) :
    Capped ν₀ 128 (d.force hi hk X) (2*(Real.exp (c*A)*H)) := by
  rw [←d.live_supplied]
  exact h.supplied128 hk (s.scheduled d.fit d.small hi).bound

theorem live_kit (hd : DecisionJets W φ m B) (h : Regime C N θ)
    (hθ : 0 < θ) (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV)
    (hw : w ∈ Plate β J A) {S F : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hs : s.grid.t (indices i) ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (hL : (20*m.dependency)*A*rad i ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → s.potentialAt (indices i) w z.1 u =
        s.potentialAt (indices i) w z.2 u) ∧
      (z.1 ∈ (h₀).safe (indices i) → z.2 ∈ (h₀).safe (indices i) →
        ∀ u : H₀, Inside u x (R/5) → d.force hi hk X z.1 u = d.force hi hk X z.2 u) := by
  have hl := (d.scheduled_radius h hi).1
  obtain ⟨_,hr',hp⟩ := d.near_base hw hθ hl
    ((d.fit.site_le h (Nat.zero_le k) hk).trans ht) hs hF hr
  have hc : s.grid.t (indices i) ≤ (rad i)^2 := by
    have hu := (s.grid.onArc hl.le (s.scheduled d.fit d.small hi).arc).before
    change s.grid.t (indices i) ≤ RealAxis.HeatSymbol.time (-Real.log (rad i)) at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos hi)] at hu
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  let c := m.cost s.grid (⌊A⌋₊:ℝ) (indices i)
  have hc₀ : 0 ≤ c := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  have hb : c ≤ m.dependency*A*rad i := by
    have := m.dependency_pos
    have := s.pos
    have := d.fit.pos hi
    unfold c
    change indices i < s.grid.k at hl
    generalize indices i = l at hl hc ⊢
    change m.cost s.grid (⌊A⌋₊:ℝ) l ≤ _
    change s.grid.t l ≤ _ at hc
    change l < s.grid.k at hl
    clear hp
    cases l with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ l =>
      refine (m.cost_bound s.grid (zero_lt_one.trans_le hn) l (Nat.lt_of_succ_lt hl)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le s.pos.le) m.dependency_pos.le)
        ((Real.sqrt_le_sqrt hc).trans_eq (Real.sqrt_sq (d.fit.pos hi).le))
        (Real.sqrt_nonneg _) (mul_pos m.dependency_pos s.pos).le
  have he := d.near_twin hd h hθ hk X hw hl ht hF hr x (forward (r₀) w.2.1.2.1 X)
    (by change 0 < R/5+c;positivity)
    (by change 2*(R/5+c)+_ ≤ R; linarith only [hp _ le_rfl,hb,hL])
  filter_upwards [he] with z hz
  refine ⟨hz.1,?_⟩
  intro h₁ h₂ u hu
  obtain ⟨hv,he'⟩ := hz.2 h₁ h₂ u hu
  rw [←d.live_supplied]
  simp only [supplied,correctedJet,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply]
  exact congrArg₂ HSub.hSub hv (congrArg (fun b : H₀ => ((Shot.factor A (r₀) w.2.1.2.1 X:ℝ):ℂ) • b) he')

end Board
end Gauge
end Critical.Shield.Method.Vary
