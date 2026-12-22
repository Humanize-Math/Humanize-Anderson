import Critical.TangentThermalSilentBound
import Critical.TangentThermalSilentRemainder
import Critical.TangentThermalEnergyLine
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSilentPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

open scoped ComplexConjugate
local notation "ν" => (volume : Measure UnitTorus)
variable {x x' : UnitTorus}
local notation "Dᵣ" => UnitTorusDomain

local instance thermalSilentPtSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance thermalSilentPtBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {γ t : ℝ} {D : ℕ}

theorem split_response (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (l D : ℕ) (x : UnitTorus) (z : ℕ → Ω) :
    let U := (h₀).jointRate (π₀) l z
    let σ := scaling w A (r₀) X
    d.changeResponse X (hi.trans hk) hk l z + (σ:ℂ) • U (d.heatSlice hk X i D x z) =
      -(σ:ℂ) • U (d.heatRemainder hk hi X D x z) := by
  intro U σ
  let V := (d.motion hk X).perturb.average volume z
  let F := (d.motion (hi.trans hk) X).perturb.average volume z
  change (σ:ℂ) • (U F - U V) + _ =
    -(σ:ℂ) • U (V-F-d.heatSlice hk X i D x z)
  rw [map_sub,map_sub,neg_smul,smul_sub,smul_sub,smul_sub]
  abel

theorem point_silent (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : Ends) (hg : d.ThermalRadii hk i l D (nullRadius s l))
    (hγ : 0 ≤ γ) (hp : (h₀).Port hl ht γ) :
    ∀ᵐ z ∂ν₀, (h₀).frozenGood l z →
      (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z →
      let a := (h₀).contact hl ht
      let V := d.changeResponse X (hi.trans hk) hk l
      let U := (h₀).jointRate (π₀) l z
      let H := scaling w A (r₀) X*d.hitSum hk X i D p.2 z
      ‖Shot.changeJet a 0 V p z‖ ≤ ‖d.heatLine a l z p‖*H +
        3*gateError A γ*(‖V z‖+‖U‖*H) := by
  filter_upwards [d.silent_remainder hk X hi hl hn p hg, d.slice_bound hk X i D p.2] with z hz he
  intro hs hm a V U H
  let σ := scaling w A (r₀) X
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  let e := d.heatSlice hk X i D p.2 z
  obtain ⟨f,hf,hf'⟩ := hp.tail z p.1
  obtain ⟨g,hg,hg'⟩ := hp.tail z p.2
  have hx : ⟪(f:H₀),(V z+(σ:ℂ) • U e) (g:H₀)⟫_ℂ = 0 := by
    have hu := hz hs f g hf hg
    rw [hm] at hu
    unfold V σ U e
    rw [d.split_response]
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,hu,mul_zero]
  have hL : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ Real.exp A^7 :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := silent_total_fee (L:=Real.exp A^7) (E:=Real.exp A^7*Real.exp (-(γ*A^2)))
    (by positivity) (by positivity) hL (hp.bounded z p.1)
    (hp.bounded z p.2) hf' hg' σ (V z) (U e) hσ hx
  rw [Shot.changeJet,Pi.zero_apply,sub_zero]
  refine hb.trans (add_le_add ?_ ?_)
  · change σ*‖d.heatLine a l z p e‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (((d.heatLine a l z p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
        (by unfold H σ;ring)
  have he' : σ*‖U e‖ ≤ ‖U‖*H :=
    (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
      (by unfold H σ;ring)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖V z‖) he')
    (show 0 ≤ 3*Real.exp A^7*(Real.exp A^7*Real.exp (-(γ*A^2))) by positivity)).trans_eq
      (by unfold gateError;ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
