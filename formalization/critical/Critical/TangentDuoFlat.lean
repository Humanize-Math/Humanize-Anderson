import Critical.TangentSlotNearCombined
import Critical.TangentThermalUnit
import Critical.TangentThermalReserve
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoFlatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot.Backheat Room


/-- The measured directions have a single price on all slabs.
For zero length speed no exponential weight is imposed on the kinetic term. -/
structure FlatScale (d : Board s w N θ M) (X : TangentV) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  velocity : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H
  initial : shortSize s (forward (r₀) w.2.1.2.1 X) ≤ A^9*H
  readings : ∀ i ≤ endIndex, d.physicalReadings.D i X ≤ H

theorem FlatScale.cost {d : Board s w N θ M} (h : d.FlatScale X H) (o : ℕ) :
    shortSize s (forward (r₀) w.2.1.2.1 X) ≤ A^((o+1)*5+4)*H :=
  h.initial.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [s.large])
    (by omega)) h.nonneg)

theorem FlatScale.all {d : Board s w N θ M} (h : d.FlatScale X H) (o i : ℕ) (hi : i ≤ endIndex) :
    d.physicalReadings.D i X ≤ A^o*H :=
  (h.readings i hi).trans (le_mul_of_one_le_left h.nonneg (one_le_pow₀ (by linarith only [s.large])))

theorem flat_128 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh : 100 ≤ m.H) :
    let c := 2*historyExponent m+60
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), d.SafeCost → A/2 ≤ -w.1 →
      ‖w.2.1.2.1‖ ≤ 1 → ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H → d.Scalable X H c := by
  intro v
  let c := historyExponent m + 10
  have hc' := historyExponent_nonneg m
  have hc : 10 ≤ c := le_add_of_nonneg_left hc'
  have he := unit_jet W φ m B hp hh
  dsimp only at he
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and ((Gauge.account W φ m B).and
    ((annularGain_large 64).and ((Room.coord_small (W:=W) (B:=B) φ m).and
      (Real.tendsto_exp_atTop.eventually
        (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hs hl hw X H hb
  obtain ⟨hjet,hacc,hgain,hcoord,hr⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have h₀' := hb.nonneg
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*H ≤ Real.exp (v*A)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) h₀'
  have hf : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
    hb.velocity
  have hi : initialBill s (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)
      (Real.exp (c*A)) ≤ Real.exp (v*A)*H := by
    refine (mul_le_mul (bill_price (hacc s) hc) hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add,show (c+1)*A+13*A=(c+14)*A by ring]
    exact hm (by unfold v; dsimp only [c] at hc ⊢; linarith only [hc'])
  have ht' := hjet d hl hw X
  refine ⟨hf.trans (hm (by unfold v; dsimp only [c] at hc ⊢; linarith only [hc,hc'])),fun l hℓ =>
    (ht' l hℓ).mono ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (kineticCost_nn s)) (norm_nonneg _)).trans hi),?_⟩
  exact fun {k} hk l hℓ => d.local_128 X h₀' ht' (Real.exp_pos _).le hs
    (hcoord _ heps _) hr hgain (fun i hi => (hb.readings i hi).trans (le_mul_of_one_le_left h₀'
      (Real.one_le_exp_iff.mpr (by linarith only [s.pos]))))
    (hm (by unfold v; dsimp only [c] at hc ⊢; linarith only [hc])) hi hk l hℓ

end Board
end Gauge
end Critical.Shield.Method.Vary



