import Critical.TangentThermalPrebatch
import Critical.TangentThermalPreopening
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPretariffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {r n : ℕ} {t : ℝ}

theorem panel_price (he : d.Sound n r) (ho : d.OldPrices (C:=C) c (2*n*r))
    (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * N ≤ 64)
    (x X : TangentV) (hj : j+1 < endIndex)
    (hv : X.2.2.2 = x.2.2.2) (ha : seedFactor q B ≤ A)
    (hl : l ≤ s.grid.k) (hl' : indices (j+1) ≤ l)
    (ht : t ∈ s.grid.arc l) (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends) :
    let z := h.geometry d.fit hg hq
    let P₀ := z.budget h.ready
    let H := d.request P₀ z.size x X (j+1)
    d.Scalable X H c → d.LateEntry X hj n r H hl ht p →
    ∀ k : Fin (2*n*r+1), Capped ((ν₀).restrict (d.panelEvent hj n r l t p k)) 16
      (d.testedMark X (lagged hj) hl ht p)
      (A^(oldPower (2*n*r))*H/(radiusTime t)^3 + Real.exp (A/4000)*H/(radiusTime t)^3) := by
  intro z P₀ H hs hf k
  let S := d.panelEvent hj n r l t p k
  let a := (h₀).contact hl ht
  have hS : MeasurableSet S := d.panel_meas hj he hl t p k
  have hY : S ⊆ (h₀).safe l := by
    unfold S panelEvent
    dsimp only
    split_ifs
    · exact Set.diff_subset
    · exact inter_subset_left.trans Set.diff_subset
  by_cases hk : j < 2*n*r
  · have hprice (w' : ℕ → Ω) := d.seed_limit h hg hq x X hj hk hv ha hl ht hu p w'
    have hpos : 0 ≤ A^(oldPower (2*n*r))*H/(radiusTime t)^3 :=
      (norm_nonneg _).trans (hprice (Classical.arbitrary (ℕ → Ω)))
    have hh : Capped ((ν₀).restrict S) 128 (seedMark N A θ w X a p)
        (A^(oldPower (2*n*r))*H/(radiusTime t)^3) := by
      exact ⟨_,(Bound.constant (μ:=ν₀) (x:=_) (Real.norm_of_nonneg hpos).le).mono_measure
        Measure.restrict_le_self, .of_forall hprice⟩
    refine priced_difference hS hh ?_ (fun _ hz => d.seed_split X (lagged hj) hl ht p (hY hz))
    simpa only [S,panelEvent,if_pos hk] using hf.1 hk
  let i := j-k.val
  have hi : i ≤ j := Nat.sub_le _ _
  have hi' : j ≤ i+2*n*r := by unfold i;omega
  have hj' : i ≤ endIndex := hi.trans (by omega)
  have he' : S = ((h₀).safe l \ d.outage n r) ∩ {z | d.absent hj' l t p z} := by
    simp only [S,panelEvent,if_neg hk,i]
  have hw : ∀ᵐ z ∂((ν₀).restrict S), d.absent hj' l t p z := by
    filter_upwards [ae_restrict_mem hS] with w' hw
    rw [he'] at hw
    exact hw.2
  have hp := ho h hg hq x X hj hi hi' hs hl hl' ht hu p
    (Measure.restrict_mono hY le_rfl) hw
  refine priced_difference hS hp ?_ (fun _ hz => d.old_split hj' X (lagged hj) hl ht p (hY hz))
  rw [he']
  exact hf.2 (le_of_not_gt hk) i hi hi'

end Board
end Gauge
end Critical.Shield.Method.Vary
