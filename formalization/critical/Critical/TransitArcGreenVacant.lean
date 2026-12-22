import Critical.TransitArcGreenExpanded
import Critical.SpatialRestartWide
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenVacantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance arcGreenVacantSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenVacantBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance arcGreenVacantVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_expanded (g : Regime C N θ) (hk : k ≤ endIndex) (hj : ind k ≤ ind j)
    (hN : 4 ≤ N) (hsmall : (A^2+1)*Real.sqrt (s.grid.t (ind k+1)) ≤ 1)
    (hr : 2 ≤ θ*r) (e : ℕ)
    (hn : e+2*(Room.expandedCount n)*r ≤ k)
    (hf : 4*(e+2*(Room.expandedCount n)*r)+1 ≤ f)
    (x : UnitTorus) {z : ℕ → Ω}
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z) (ind j) n f A) :
    ∃ i, ∃ hi : i ≤ k, k ≤ i + (e+2*(Room.expandedCount n)*r) ∧
      i+e ≤ k ∧ d.DeepVacant hk hi z x := by
  let pick := fun a : Fin ((Room.expandedCount n)+1) => k-e-a.val*r
  have hn' : e+(Room.expandedCount n)*r ≤ k := (show e+(Room.expandedCount n)*r ≤ e+2*(Room.expandedCount n)*r from Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans hn
  have h₁ (a) : pick a ≤ k := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have h₂ (a) : k ≤ pick a+(e+2*(Room.expandedCount n)*r) := by
    have hh := Nat.mul_le_mul_right r (show (a:Fin ((Room.expandedCount n)+1)).val ≤ (Room.expandedCount n) from Nat.le_of_lt_succ a.isLt)
    change k ≤ pick a+(e+2*(Room.expandedCount n)*r)
    have hp : (Room.expandedCount n)*r ≤ 2*(Room.expandedCount n)*r := Nat.mul_le_mul_right _ (by omega)
    unfold pick
    omega
  have h₃ (a) : pick a ≤ endIndex := (h₁ a).trans hk
  have hs : rad k ≤ Real.sqrt (s.grid.t (ind k+1)) :=
    Real.le_sqrt_of_sq_le (d.level_square hk le_rfl (d.restart_level_open hk))
  have ht (a b : Fin ((Room.expandedCount n)+1)) (hab : a < b) : A^2*rad (pick b)^2 ≤ rad (pick a)^2 := by
    have hm := Nat.mul_le_mul_right r (show a.val+1 ≤ b.val from hab)
    have hu := Nat.mul_le_mul_right r (show b.val ≤ (Room.expandedCount n) from Nat.le_of_lt_succ b.isLt)
    rw [Nat.succ_mul] at hm
    exact d.fit.stride hN hr (by unfold pick;omega) (h₃ a)
  have hu (a) : s.grid.t (ind k+1) ≤ A^f * rad (pick a)^2 := by
    have ha := d.fit.positive.le.trans d.fit.low
    have he := d.fit.site_ratio g (h₁ a) hk
    have hw : 4*(k-pick a)+1 ≤ f := by
      have hh := h₂ a
      omega
    refine (d.level_bound hk).trans ((mul_le_mul_of_nonneg_left he s.pos.le).trans ?_)
    rw [←mul_assoc,mul_comm A,←pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hw) (sq_nonneg _)
  have hd (a l) (ha : ind (pick a) ≤ l) (hl : l < ind k) :
      rad (pick a)^2 ≤ s.grid.t (l+1) :=
    d.level_square (h₃ a) ha (hl.trans (d.restart_level_open hk))
  obtain ⟨a,ha⟩ := (h₀).choose_expanded (d.restart_level_open hk) hj hs x hsmall
    (fun a => ind (pick a)) (fun a => rad (pick a)^2)
    (fun a => sq_pos_of_pos (d.fit.pos (h₃ a))) ht hu hd hz
  have he : pick a+e ≤ k := by unfold pick; omega
  refine ⟨pick a,h₁ a,h₂ a,he,?_⟩
  unfold DeepVacant
  rw [d.site_time,show 512*(A^2*rad k) = 512*A^2*(rad k) by ring]
  exact ha

end Board
end Gauge
end Critical.Shield.Method.Vary
