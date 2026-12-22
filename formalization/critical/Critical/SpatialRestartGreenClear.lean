import Critical.SpatialRestartGreenField
import Critical.SpatialRestartGreenSurvey
import Critical.SpatialRestartGreenQuiet
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenClearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenClearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenClearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenClearVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

omit [StandardBorelSpace Ω] [Nonempty Ω]

def greenFailure (hj : j < endIndex) (κ : ℝ) (p : PT) : Set (ℕ → Ω) :=
  (d.excessive hj κ p.1 ∪ d.excessive hj κ p.2) ∪
    ((d.greenVacant hj p.1)ᶜ ∪ (d.greenVacant hj p.2)ᶜ)

theorem greenFailure_meas (hj : j < endIndex) (κ : ℝ) (p : PT) :
    MeasurableSet (d.greenFailure hj κ p) :=
  ((d.excessive_meas hj κ p.1).union (d.excessive_meas hj κ p.2)).union
    ((d.greenVacant_meas hj p.1).compl.union (d.greenVacant_meas hj p.2).compl)

theorem green_potential (hk : k ≤ endIndex) (ha : s.Account (Real.exp (2*A)))
    (z : ℕ → Ω) : ‖(d.site hk).b.V z‖ ≤ Real.exp (8*A) := by
  let p := s.scheduled d.fit d.small hk
  refine ((h₀).bounded p.bound (restore W z)).trans (ha.spread.trans_eq ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  ring_nf

theorem green_clear (g : Green.Scheme β heatCost) (hj : j < endIndex) (hr : Regime C N θ)
    (ha : s.Account (Real.exp (2*A))) (hf : 1/β ≤ Real.exp A)
    (hn : 1 ≤ N) (hc : 0 ≤ c)
    (hl : rad j ≤ rad (j+1))
    {F : ℝ} (hd : 0 ≤ F)
    (ht : 2*Real.exp (8*A)*F*Real.exp (-(γ*(A/2)^2)) ≤ Green.allowance c A)
    (hw : ∀ z x, WarmLeg (d.site (j:=j+1) hj) z x (A/2) F γ)
    {p : PT} {z : ℕ → Ω} (hz : z ∉ d.greenFailure hj g.κ p)
    (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
    let a := d.site (j:=j+1) hj
    let b := d.site hj.le
    Green.Small a b z x (Real.exp (-a.s)) g.κ g.L (N^(-1/3:ℝ)) (Green.allowance c A) := by
  intro a b
  have hh : z ∉ d.excessive hj g.κ x ∧ z ∈ d.greenVacant hj x := by
    simp only [greenFailure, Set.mem_union,Set.mem_compl_iff,not_or,not_not] at hz
    rcases Set.mem_insert_iff.mp hx with h|h
    · rw [h]; exact ⟨hz.1.1,hz.2.1⟩
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨hz.1.2,hz.2.2⟩
  have hp : Green.pressure b z x (Real.exp (-a.s)) g.κ ≤ N^(-1/3:ℝ) := by
    rw [d.screen_radius]
    exact not_lt.mp hh.1
  have hb : b.S ≤ 1 := under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  have h₁ : b.S ≤ a.S := by
    dsimp only [a,b]
    rw [d.site_time,d.site_time]
    exact pow_le_pow_left₀ (d.fit.pos hj.le).le hl 2
  have h₂ : ‖a.b.V z-b.b.V z‖ ≤ 2*Real.exp (8*A) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (d.green_potential hj ha z)
      (d.green_potential hj.le ha z))
  have h₃ := Green.modest (by linarith only [s.large] : 2 ≤ A) hf hb (d.green_potential hj.le ha) z
  exact Green.small_of_insert g.lower h₁ hb hn d.fit.low hc h₃ h₂ hp hd ht
    (d.green_insert hj hr hh.2 (hw z x))

end Board
end Gauge
end Critical.Shield.Method.Vary
