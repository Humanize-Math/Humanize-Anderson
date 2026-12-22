import Critical.SpatialRestartPicked
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartOldPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartOldPassSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartOldPassBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartOldPassVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

set_option Elab.async false in
/-- Each pair of points uses the same slot.  In particular the discarded
sample set is independent of the second point in the cube. -/
theorem chosen_old (g : Regime C N θ) {hk : k < endIndex}
    (hN : 4 ≤ N) (hwide : 1024 ≤ N^θ) (hr : 2 ≤ θ*r) (hf : slotDepth θ n r ≤ f)
    (hl : lo+slotLag θ n r ≤ k)
    (hmeas : MeasurableSet E)
    (hbad : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)))
    (hsafe : ∀ z ∉ E, z ∈ (h₀).safe (ind k))
    (hcomp : ∀ z ∉ E, Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (ind (k+1)) n f A)
    {x : UnitTorus}
    (hPulse : d.WindowTerm hk.le X x (backWindows θ n r k) ρ a₁ a₂ (Real.exp (-37*A)))
    (hDiff : d.WindowDifference hk.le X x (backWindows θ n r k) E ρ a₁ a₂ (Real.exp (-37*A))) :
    Nonempty (d.SpreadCell hk.le X lo x ρ (2*a₁) (2*a₂)) := by
  obtain ⟨Y,hY,hy⟩ := hPulse
  obtain ⟨Z,hZ,hz⟩ := hDiff
  have he : 2*Real.exp (-37*A) ≤ Real.exp (-22*A) := by
    have hu : 2 ≤ Real.exp A := (by linarith only [s.large] : 2 ≤ A).trans (by linarith only [Real.add_one_le_exp A])
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [s.pos]
  refine ⟨_, ((hY.joinTwo hZ).mono le_rfl le_rfl (Real.exp_pos _).le he),
    E,hmeas,hbad,?_⟩
  filter_upwards [hy,hz] with z h₁ h₂ hgood
  obtain ⟨i,hi,hu,ht,hv⟩ := d.slot_long g hk hN hwide hr (by omega) hf x (hcomp z hgood)
  have hs : i ∈ backWindows θ n r k := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine ⟨i,by omega,hi,?_⟩
  intro p hp
  have hh := hsafe z hgood
  refine (norm_sub_le _ _).trans ((add_le_add (h₁ hh i hs hi (DeepVacant.small d hv) p hp)
    (h₂ hh hgood i hs hi hv p hp)).trans_eq ?_)
  rw [← mul_add,Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y z‖ + ‖Z z‖)]

end Board
end Gauge
end Critical.Shield.Method.Vary
