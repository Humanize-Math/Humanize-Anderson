import Critical.MeterSensorRange
import Critical.TangentSlotNearLinear
import Critical.TangentSlotSample
import Critical.TangentThermalPredefect
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sensorRadialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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

local instance sensorRadialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sensorRadialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain


local notation "γ₀" => scaling w A (r₀) X

theorem awake_supplied_reach (hs : d.DecisionSignals) (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe i → Room.Reach s i (d.supplied X hk i z) := by
  have hh := (ae_restrict_iff' ((h₀).safe_meas hi.le)).mp (d.supplied_scale hk X hi.le)
  filter_upwards [d.sample_reach hs hk X hi,hh] with z hz ht hv
  rw [ht hv, ← hs.state hi.le hk X z]
  intro x y r f g hf hg he
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_left,hz hv hf hg he,mul_zero]

theorem supplied_local (hd : DecisionJets W φ m B) (h : Regime C N θ)
    (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV) (hw : w ∈ Plate β J A)
    (hi : i < s.grid.k) {S F : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : s.grid.t i ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (hL : (20*m.dependency)*A*Real.sqrt S ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
        ∀ u : H₀, Inside u x (R/5) → d.supplied X hk i z.1 u = d.supplied X hk i z.2 u) := by
  filter_upwards [d.linear_twin hd h hθ hk X hw hi ht hs hF hr hL x
    (forward (r₀) w.2.1.2.1 X)] with z hz
  refine ⟨hz.1,fun h₁ h₂ u hu => ?_⟩
  obtain ⟨ht',hu'⟩ := hz.2 h₁ h₂ u hu
  simp only [supplied,Room.correctedJet,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ht',hu']

variable {d}

theorem Scalable.supplied_price (h : d.Scalable X H c)
    (hk : k ≤ endIndex) (hi : i < s.grid.k) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 4 Y (3*Real.exp (c*A)*H) ∧
      ∀ᵐ z ∂ν₀, ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ + ‖d.supplied X hk i z‖ ≤ Y z := by
  let L := Real.exp (c*A)*H
  let v := (forward (r₀) w.2.1.2.1 X)
  have hv : ‖kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp := (norm_nonneg _).trans hv
  let c₀ := Shot.factor A (r₀) w.2.1.2.1 X
  obtain ⟨Y,hY,hy⟩ := (h.2.1 i hi.le).sub (h.2.2 hk i hi.le) (by decide)
  have hc : Bound ν₀ 128 (fun z => L+Y z) (3*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add hY
      (by decide)).mono (by unfold L;linarith)
  refine ⟨_,hc.limit (by decide),?_⟩
  filter_upwards [hy] with z hz
  have he (T : Op) : (c₀:ℂ) • T = c₀ • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  refine add_le_add hv ?_
  simp only [Board.supplied,Room.correctedJet]
  rw [he]
  exact hz

end Board
end Gauge
end Critical.Shield.Method.Vary
