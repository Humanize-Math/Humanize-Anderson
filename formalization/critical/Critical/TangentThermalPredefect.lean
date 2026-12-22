import Critical.TangentThermalPrepool
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalDefectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {d} {γ : ℝ} {t : ℝ}
theorem Scalable.slot_estimate (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hf : (h₀).Port hl ht γ) (p : Ends) :
    Capped (ν₀) 128 (d.testedMark X hi hl ht p)
      (24*Real.exp A^28*(3*Real.exp (c*A)*H)) := by
  let a := (h₀).contact hl ht
  let v := forward (r₀) w.2.1.2.1 X
  let L := Real.exp (c*A)*H
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp := (norm_nonneg _).trans hk
  let c₀ := Shot.factor A (r₀) w.2.1.2.1 X
  obtain ⟨Y,hY,hy⟩ := (h.2.1 l hl).sub (h.2.2 hi l hl) (by decide)
  have hc : Bound ν₀ 128 (fun z => L+Y z) (3*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add hY
      (by decide)).mono (by unfold L;linarith)
  have hh : a.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-t))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 (h₀) hl ht).start
  refine hc.capped.weighted (by positivity) ?_
  filter_upwards [hy] with z hz
  by_cases hs : z ∈ (h₀).safe l
  · have hu : ‖a.G z‖ ≤ Real.exp A :=
      (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
        ((h₀).observation_time hl ht) q.beta.le).trans hβ)
    have he (T : Op) : (c₀:ℂ) • T = c₀ • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    have h₁ : ‖Trajectory.Body.kinetic v.2.1‖ + ‖d.supplied X hi l z‖ ≤ ‖L+Y z‖ := by
      refine le_trans (add_le_add hk ?_) (le_abs_self _)
      simp only [Board.supplied, Room.correctedJet]
      rw [he]
      exact hz
    have h₂ := (Shot.marked_price a z v.2.1 (d.supplied X hi l z)
        (Real.one_le_exp_iff.mpr s.pos.le) hu ((hr.2.2 (h₀) hl ht).bare z) hh).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
    simp only [testedMark,Shot.keptMark,Set.indicator_of_mem hs,norm_neg]
    change ‖⟪a.G z (Shot.markedSource a p.1),
      Shot.markedLeg a z v.2.1 (d.supplied X hi l z) (Shot.markedSource a p.2)⟫_ℂ‖ ≤ _
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf.bounded z p.1)
      (((Shot.markedLeg a z v.2.1 (d.supplied X hi l z)).le_of_opNorm_le h₂ _).trans
        (mul_le_mul_of_nonneg_left (hf.size p.2) (by positivity))) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  simp only [testedMark,Shot.keptMark,Set.indicator_of_not_mem hs,norm_zero]
  positivity

theorem Scalable.cloud_slot (h : d.Scalable X H (2*historyExponent m+60))
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hf : (h₀).Port hl ht γ) (p : Ends) {E : Set (ℕ → Ω)}
    (he : MeasurableSet E) (hc : (ν₀).real E ≤ Real.exp (-(cloudRate m)*A)) (hh : 0 ≤ H) :
    Capped (ν₀) 16 (E.indicator (d.testedMark X hi hl ht p)) H := by
  exact (slot_exception he (h.slot_estimate hi hl ht hr hβ hf p)).mono
    (slot_rate (historyExponent_nonneg m) (d.fit.positive.le.trans d.fit.low)
      measureReal_nonneg hc hh)

end Board
end Gauge
end Critical.Shield.Method.Vary
