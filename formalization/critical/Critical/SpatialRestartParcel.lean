import Critical.SpatialRestartWide
import Critical.SpatialRestartFinite
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartParcelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartParcelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartParcelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartParcelVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ

def backWindows (θ : ℝ) (n r k : ℕ) :=
  Finset.Icc (k-slotLag θ n r) (k-(pdepth θ 32+1))

def WindowTerm (hk : k ≤ endIndex) (X : TangentV) (x : UnitTorus) (S : Finset ℕ)
    (ρ a b e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a b 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → ∀ i ∈ S, ∀ hi : i ≤ k,
      d.VacantSlot hk hi z x → ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
        ‖d.oldPulse hk hi X z p‖ ≤ scaling w A (r₀) X*‖Y z‖

def WindowDifference (hk : k ≤ endIndex) (X : TangentV) (x : UnitTorus) (S : Finset ℕ)
    (E : Set (ℕ → Ω)) (ρ a b e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a b 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → z ∉ E → ∀ i ∈ S, ∀ hi : i ≤ k,
      d.DeepVacant hk hi z x → ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x,
        ‖d.oldDifference hk hi X z p‖ ≤ scaling w A (r₀) X*‖Y z‖

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem restart_safer {i j : ℕ} (h : s.Room w) (hi : i ≤ j) :
    h.safe j ⊆ h.safe i := by
  intro z hz hbad
  apply hz
  rcases hbad with hbad|hbad
  · exact .inl hbad
  right
  obtain ⟨l,hl,hz'⟩ := Set.mem_iUnion₂.mp hbad
  exact Set.mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le hi),hz'⟩

theorem window_combination (g : Regime C N θ) {hk : k ≤ endIndex} {x : UnitTorus} {S : Finset ℕ}
    (hs : ∀ i ∈ S, i ≤ k) (h : ∀ i, ∀ hi : i ∈ S, d.PulseOffer hk (hs i hi) X x ρ a₁ a₂ ε) :
    d.WindowTerm hk X x S ρ (S.card*a₁) (S.card*a₂) (S.card*ε) := by
  classical
  unfold PulseOffer at h
  choose! Y hY hz using h
  have hh := Allowance.finite_window S Y hY
  rw [mul_zero] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hz] with z hq hsafe i hi hik ha p hp
  have hu := restart_safer (h₀) (d.level_le hk hik g) hsafe
  refine (hq i hi hu ha p hp).trans ?_
  have hl := Finset.single_le_sum (f:=fun r => ‖Y r z‖) (fun _ _ => norm_nonneg _) hi
  exact mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (Shot.factor_pos A (r₀) w.2.1.2.1 X).le

end Board
end Gauge
end Critical.Shield.Method.Vary
