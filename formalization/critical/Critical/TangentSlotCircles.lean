import Critical.TangentSlotShifted
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotCirclesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotCirclesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotCirclesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)

variable {ρ : ℝ} {x y : UnitTorus}
local notation "window₀" => A^4*(t₀)
theorem shifted_silent (g : Regime C N θ) (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) (hki : level s N θ k ≤ i) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (ht : A^11*(t₀) ≤ ρ) (hy : dist y x ≤ ρ/4) :
    let V := (d.motion hk X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), (h₀).frozenGood i z.1 →
      ∀ a : UnitTorus, ∀ u v : Dᵣ, Screen.Supported u (testing (A^4*(t₀)) a) →
        Screen.Supported v (testing (A^4*(t₀)) y) →
        ⟪(u:H₀),(h₀).frozenNoise (π₀) i z.1 (V.average volume z.1 - V.average volume z.2)
          (v:H₀)⟫_ℂ = 0 := by
  intro V
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large]))
  have hr : Real.sqrt (s.grid.t i) ≤ A^4*(t₀) :=
    (Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ i) hi)).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (show 1 ≤ A by linarith only [s.large])))
  let U := Metric.closedBall x ρ
  have he := (Twin.first ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving
  filter_upwards [d.shifted_same g hk X hi hki hw nh hφ hm ht hy,
    he.ae ((h₀).muted_noise (π₀) hi.le hn),he.ae ((h₀).telescope_noise (π₀) hi.le)]
    with z hz hv hs
  intro hg a u v hu hh
  let D := V.average volume z.1 - V.average volume z.2
  have hmute := hv hg D y (5*(A^4*(t₀))) (fun b hb y hy =>
    hz b hb y (hy.trans (muted_radius (s:=s) hi ha)))
  exact silent_cross hi.le hr hmute _ (fun j => (h₀).incidence (π₀) j z.1 D)
    (hs hg D i le_rfl) hu hh

theorem shifted_pair (g : Regime C N θ) (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k) (hki : level s N θ k ≤ i) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (ht : A^11*(t₀) ≤ ρ) (hy : dist y x ≤ ρ/4) :
    let T (z : ℕ → Ω) := d.frozenState hk X z i
    ∀ᵐ z ∂twins W (testing ρ x),
      (∀ v : H₀, Inside v y (5*(window₀)) →
        s.potentialAt i w z.1 v = s.potentialAt i w z.2 v) ∧
      (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
        ∀ a : UnitTorus, ∀ u v : Dᵣ, Screen.Supported u (testing (window₀) a) →
          Screen.Supported v (testing (window₀) y) →
          ⟪(u:H₀),T z.1 (v:H₀)⟫_ℂ = ⟪(u:H₀),T z.2 (v:H₀)⟫_ℂ) := by
  intro T
  have hh := hk
  let V := (d.motion hh X).perturb
  let p := passing w A (r₀) X
  obtain ⟨hr,hp,hu⟩ := d.shifted_interior hw hi hB hφ hm ha ht hy
  have he := (h₀).twin_match hi x hr (show _ ≤ ρ by linarith only [hu,hp])
  have hi' {u : H₀} (hu : Inside u y (5*(window₀))) :
      Inside u x (5*(window₀) + dist y x) := by
    filter_upwards [hu] with p hf hn
    exact hf fun hp => hn ((dist_triangle p y x).trans (add_le_add hp le_rfl))
  filter_upwards [he,(h₀).twin_jet d.room p hi x hr hu,
    (h₀).match_rate (π₀) hi.le (testing ρ x),
    d.shifted_silent g hk X hi hki hw nh hφ hm ha ht hy] with z hz hj hv ht'
  refine ⟨fun v hv => (h₀).match_potential hz (hi' hv),?_⟩
  intro h₁ h₂ a u v h₃ h₄
  have h₅ : Inside (v:H₀) y (5*(window₀)) :=
    (show Inside (v:H₀) y (window₀) from h₄).mono
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hg : (h₀).frozenGood i z.1 := (h₀).frozenSafe_good ((hs.safe hi.le).symm ▸ h₁)
  have heq := ht' hg a u v h₃ h₄
  rw [(hd (h₀) hi.le).2.2,map_sub,ContinuousLinearMap.sub_apply,inner_sub_right] at heq
  have hT (y : ℕ → Ω) : T y = (h₀).jet p s.surface i y +
      (h₀).jointRate (π₀) i y (V.average volume y) := hs.state hi.le hh X y
  rw [hT,hT,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
    inner_add_right,hj h₁ h₂ _ (hi' h₅),sub_eq_zero.mp heq,hv hz _ _ (hi' h₅)]

end Board
end Gauge
end Critical.Shield.Method.Vary
