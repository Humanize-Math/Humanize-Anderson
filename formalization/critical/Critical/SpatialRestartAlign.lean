import Critical.SpatialRestartSupport
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartAlignFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartAlignSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartAlignBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartAlignVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

/-- The sensor identity on a genuine frozen installation. Only the
bounded derivative of the mask and the physical right face are used. -/
structure SensorLine : Prop where
  rate : ∀ l, l < s.grid.k → ∀ z v D,
    (h₀).maskRate l z v D = (h₀).frozenRate l z v D
  contact : ∀ l, ∀ hl : l < s.grid.k,
    (h₀).contact hl.le (s.grid.arc_right l) = (h₀).frozenFace hl



theorem supplied_at (hk : k ≤ endIndex) (hi : i ≤ endIndex) (X : TangentV) :
    d.supplied X hi (ind k) = d.force hk hi X := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have he (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  funext z
  simp only [supplied, Room.correctedJet]
  rw [he]
  rfl

theorem supply_follows (hs : d.SensorLine) (hi : i ≤ endIndex)
    (X : TangentV) (g : Regime C N θ) {l : ℕ} (hl : l ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → (h₀).FrozenFollows z
      (forward (r₀) w.2.1.2.1 X) (fun k => d.supplied X hi k z) (ind i) l := by
  let r := d.motion hi X
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let v := forward (r₀) w.2.1.2.1 X
  have he : ∀ᵐ z ∂ν₀, ∀ k, ind i ≤ k → k < l → z ∈ (h₀).safe (k+1) →
      d.supplied X hi (k+1) z - d.supplied X hi k z =
        s.update k (d.pastRate hi X k z) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ae_all_iff.mpr fun hk' => ?_
    have hoff : r.off (k+1) := by
      refine (d.motion_off hi X _).mpr ?_
      exact fun j hj => Nat.lt_succ_of_le ((d.level_le hi hj.le g).trans hk)
    exact r.aligned c d.room (hk'.trans_le hl) (by linarith only [s.large]) hoff v
  filter_upwards [he] with z hz hsafe k hk
  obtain ⟨hb,hk'⟩ := Finset.mem_Ico.mp hk
  have hu := hz k hb hk' (Shot.later_safe (h₀) hk' hsafe)
  unfold pastRate at hu
  rw [hs.rate k (hk'.trans_le hl)] at hu
  exact (sub_eq_iff_eq_add'.mp hu)

variable {d}

theorem Clearing.dormant {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus} {z : ℕ → Ω}
    (b : d.Clearing hk hi) (hd : d.SensorLine)
    (hs : d.DecisionSignals) (hv : d.DeepVacant hk hi z x)
    {g : ℕ} (hg : g ∈ Finset.Ico (ind i) (ind k))
    (ht : s.grid.t (g+1) < A*s.grid.t (b.cut+1))
    (X : TangentV) (y : UnitTorus) (hy : dist y x ≤ 300*(A^2*rad k)) :
    d.pastRate (hi.trans hk) X g z y = 0 := by
  have hg' := (Finset.mem_Ico.mp hg).2.trans (d.restart_level_open hk)
  rw [pastRate,hd.rate _ hg']
  exact (h₀).frozen_inactive g z _ _ y (by rw [← hs.mask hg' z]; exact b.early hv hg ht y hy)

end Board
end Gauge
end Critical.Shield.Method.Vary
