import Critical.TangentSlotPulseNoise
import Critical.TangentSlotPulseSilent
import Critical.TangentSlotWarmBound
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseShotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseShotSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseShotBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


variable {γ t : ℝ} {D : ℕ}

theorem pulse_silent (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : PT) (hg : d.ThermalRadii hk i l D (pulseRadius s l ((h₀).contact hl ht).S))
    (hγ : 0 < γ) (hL₀ : 0 < L) (hp : ∀ z x, WarmLeg ((h₀).contact hl ht) z x A L γ) :
    ∀ᵐ z ∂ν₀, (h₀).frozenGood l z →
      (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z →
      let a := (h₀).contact hl ht
      let V := d.changeResponse X (hi.trans hk) hk l
      let U := (h₀).jointRate (π₀) l z
      let H := scaling w A (r₀) X*d.hitSum hk X i D p.2 z
      ‖pulseChange a 0 V p z‖ ≤ ‖d.pulseLine a l z p‖*H +
        3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2)))*(‖V z‖+‖U‖*H) := by
  filter_upwards [d.shifted_support (l:=l) (s.grid.onArc hl ht).before hk X hi hl hn p hg, d.slice_bound hk X i D p.2] with z hz he
  intro hs hm a V U H
  let σ := scaling w A (r₀) X
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  let e := d.heatSlice hk X i D p.2 z
  obtain ⟨hb₁,f,hf,hf'⟩ := hp z p.1
  obtain ⟨hb₂,g,hg,hg'⟩ := hp z p.2
  have hx : ⟪(f:H₀),(V z+(σ:ℂ) • U e) (g:H₀)⟫_ℂ = 0 := by
    have hu : ⟪(f:H₀),(h₀).jointRate (π₀) l z (d.heatRemainder hk hi X D p.2 z)
        (g:H₀)⟫_ℂ = 0 := by
      rw [←hm]
      exact hz hs f g hf hg
    unfold V σ U e
    rw [d.split_response]
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,hu,mul_zero]
  have hS := a.positive
  have hL : (L/a.S)*Real.exp (-(γ*A^2)) ≤ (L/a.S) :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := silent_total_fee (L:=(L/a.S)) (E:=(L/a.S)*Real.exp (-(γ*A^2)))
    (by positivity) (by positivity) hL hb₁ hb₂ hf' hg' σ (V z) (U e) hσ hx
  rw [pulseChange,Pi.zero_apply,sub_zero]
  refine hb.trans (add_le_add ?_ ?_)
  · change σ*‖d.pulseLine a l z p e‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (((d.pulseLine a l z p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
        (by unfold H σ;ring)
  have he' : σ*‖U e‖ ≤ ‖U‖*H :=
    (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
      (by unfold H σ;ring)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖V z‖) he')
    (show 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) by positivity))

end Board
end Gauge
end Critical.Shield.Method.Vary
