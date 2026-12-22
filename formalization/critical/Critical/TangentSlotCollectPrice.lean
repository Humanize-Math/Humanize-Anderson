import Critical.TangentSlotChanges
import Critical.TangentSlotStart
import Critical.TangentSlotCollector
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotCollectPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotCollectPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotCollectPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



variable {f b : ℕ} {χ : ℝ} {E : Set (ℕ → Ω)}

theorem collect_price (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (x X : TangentV) (hj : j < endIndex) (hv : X.2.2.2 = x.2.2.2)
    (ha : seedPulseFactor q B ≤ A) (he : i < level s N θ (j+1)) (hi : i < s.grid.k)
    (S : Set (ℕ → Ω)) (hS : MeasurableSet S) (hSi : S ⊆ (h₀).safe i)
    (hh : d.StopCharges (C:=C) c o) (p : PT)
    (hz : o < j → ∀ z ∈ S, ∃ k : ℕ, ∃ hk : k ≤ j,
      StopBand (s:=s) (N:=N) (θ:=θ) j o i k ∧
      d.absent (hk.trans hj.le) i (s.grid.logPoint (i+1)) p z) :
    let a := (h₀).contact hi.le (s.grid.arc_right i)
    let e := h.geometry d.fit hg hq
    let d₀ := e.budget h.ready
    let H := d.request d₀ e.size x X j
    let hπ := (pause_le s N θ (j+1) i).trans hj
    let V := d.supplied X hπ i
    let U := strip χ A * H / (s.grid.t (i+1))^3
    0 ≤ H → d.Scalable X H c →
    (j ≤ o → Capped ((ν₀).restrict S) 128 (pulseChange a 0 V p) U) →
    (o < j → ∀ k, ∀ hk : k ≤ j, StopBand (s:=s) (N:=N) (θ:=θ) j o i k →
      let h' := hk.trans hj.le
      Capped ((ν₀).restrict (S ∩ {z | d.absent h' i (s.grid.logPoint (i+1)) p z}))
        128 (pulseChange a (d.force h' h' X) V p) U) →
    Capped ((ν₀).restrict S) 128 (d.pulseRead hπ X hi p)
      (((j:ℝ)+1)*(A^(oldPower o)*H+strip χ A*H)) := by
  intro a e d₀ H hπ V U hH hs hb hu

  have ht := s.grid.pos (i+1)
  have hκ : 0 ≤ strip χ A := (Real.exp_pos (offsetGain χ/2*A)).le
  have hQ := add_nonneg (mul_nonneg (pow_nonneg s.pos.le (oldPower o)) hH) (mul_nonneg hκ hH)

  have hT : a.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-s.grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]

  rcases le_or_gt j o with hjo|hoj
  · have hm : Capped ((ν₀).restrict S) 128 (seedWarm N A θ w X a p)
        (A^(oldPower o)*H/(s.grid.t (i+1))^3) := by
      have hh' := div_nonneg (mul_nonneg (pow_nonneg s.pos.le (oldPower o)) hH) (pow_nonneg ht.le 3)
      refine ⟨_,(Bound.constant (μ:=ν₀) (Real.norm_of_nonneg hh').le).mono_measure
        Measure.restrict_le_self,?_⟩
      exact .of_forall fun z => d.pulse_seed_limit h hg hq x X hj he hjo hv ha hi p z
    refine Capped.mono (paid_response ht hm (hb hjo) ?_) (le_mul_of_one_le_left hQ ?_)
    · intro z
      rw [← hT]
      exact d.pulse_origin hπ X hi p z
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)

  let F (k : Fin (j+1)) := {z | d.absent (k.isLt.trans_le hj).le i
    (s.grid.logPoint (i+1)) p z}
  let Q (k : Fin (j+1)) := StopBand (s:=s) (N:=N) (θ:=θ) j o i k.val
  refine joined_over hS F Q (fun k => d.absent_meas (k.isLt.trans_le hj).le i (s.grid.logPoint (i+1)) p) hQ ?_ ?_
  · intro k hk
    have hc : k.val ≤ j := Nat.le_of_lt_succ k.isLt
    have hF : MeasurableSet (F k) := d.absent_meas (k.isLt.trans_le hj).le i (s.grid.logPoint (i+1)) p

    have hm := hh h hg hq x X hj hs hi he hc hk p
      (μ:=(ν₀).restrict (S ∩ F k))
      (Measure.restrict_mono (inter_subset_left.trans hSi) le_rfl)
      ((ae_restrict_mem (hS.inter hF)).mono (fun z hz => hz.2))

    refine paid_response ht hm (hu hoj k.val hc hk) ?_
    intro z
    rw [← hT]
    exact d.pulse_restart hπ X hi (hc.trans hj.le) p z
  · intro z hzs
    obtain ⟨k,hk,hv,hw⟩ := hz hoj z hzs
    exact ⟨⟨k,Nat.lt_succ_of_le hk⟩,hv,hw⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
