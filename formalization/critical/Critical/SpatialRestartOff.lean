import Critical.SpatialRestartFacing
import Critical.SpatialRestartAlign
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartOffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option Elab.async false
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

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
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




local instance spatialRestartOffSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartOffBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartOffVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing


/-- In a gap the preliminary move from the slot to its selected right face
has no local derivative of the mask. Only the heat tail remains. -/
theorem withheld {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) (hd : d.SensorLine) (hs : d.DecisionSignals) (X : TangentV)
    (g : Regime C N θ) {D γ : ℝ} (hD : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg b.face z x (A/2) D γ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) →
      ∀ x : UnitTorus, d.DeepVacant hk hi z x →
        ∀ p ∈ probeWindow x (256*(Rk)),
        let U := d.supplied X (hi.trans hk) b.cut z-d.force (hi.trans hk) (hi.trans hk) X z
        ‖Reading.jump b.face z U p‖ ≤ D^2*Real.exp (-(γ*(A/2)^2))*‖U‖ := by
  have ha : 8 ≤ A := by linarith only [s.large]
  have hS : radiusTime (s.grid.logPoint (b.cut+1)) ≤ A^1*(d.site (hi.trans hk)).S := by
    rw [b.time_identity,pow_one]
    exact b.upper.trans (mul_le_mul_of_nonneg_right ha (d.site (hi.trans hk)).positive.le)
  filter_upwards [d.pulse_narrow (hi.trans hk) X g b.open_cut.le (s.grid.arc_right b.cut)
    b.old.le hS hD hγ hw] with z hz hsafe x hv p hp
  have hu := hz (restart_safer (h₀) b.recent.le hsafe) p (fun _ => 0) (fun _ _ => le_rfl)
  have he : ∀ j ∈ Finset.Ico (ind i) b.cut, ∀ a,
      dist a p.2 ≤ A^2/4*Real.sqrt (radiusTime (s.grid.logPoint (b.cut+1))) +
        Real.sqrt (s.grid.t (j+1)) → |d.pastRate (hi.trans hk) X j z a| ≤ 0 := by
    rw [b.time_identity]
    intro j hj a h
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hj
    have hc := s.grid.increasing (Nat.succ_le_succ hh.le) b.open_cut
    have ht := hc.trans_lt (lt_mul_of_one_lt_left (s.grid.pos _) (by linarith only [ha] : 1 < A))
    rw [b.dormant hd hs hv (Finset.mem_Ico.mpr ⟨hl,hh.trans b.recent⟩) ht X a ?_,abs_zero]
    have h₁ := front_radius (d:=d) hk b.recent
    have h₂ := front_radius (d:=d) hk (hh.trans b.recent)
    have h₃ : rad k ≤ Rk := le_mul_of_one_le_left (d.fit.pos hk).le
      (by nlinarith only [ha] : 1 ≤ A^2)
    linarith only [dist_triangle a p.2 x,h,h₂,Metric.mem_ball.mp hp.2,
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg A),h₃,(d.fit.pos hk)]
  simpa only [Finset.sum_const_zero,mul_zero,zero_add] using hu he

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
