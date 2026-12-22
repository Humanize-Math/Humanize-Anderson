import Critical.TangentSlotNearEarlyReach
import Critical.TangentSlotNearEarlyTwin
import Critical.TangentSlotNearEarlyCost
import Critical.TangentSlotNearEarlyCap
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEarlyMixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearEarlyMixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearEarlyMixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



open Shot

theorem early_mix (hs : d.DecisionSignals) (hk : k ≤ endIndex) (X : TangentV)
    (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (p : Ends) (Q : Set (ℕ → Ω)) (hQ : MeasurableSet Q) (hQ' : Q ⊆ (h₀).safe l)
    {r E L Y : ℝ} (hr : 0 < r) (hr' : 9*(256*r) ≤ 1) (hR : 32769*r < R/240)
    (ha : ((h₀).contact hl.le ht).S ≤ r^2) (hb : Real.sqrt (s.grid.t (l+1)) ≤ 2*r)
    (hL : 1 ≤ L) (he₀ : 0 ≤ E) (he₁ : E ≤ 1) (hH : 0 < H)
    (hv : H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ ((h₀).contact hl.le ht).S*Y)
    (hT : Capped ((ν₀).restrict ((h₀).safe l)) 128 (d.supplied X hk l) Y)
    (hleg : ∀ z x, let a := (h₀).contact hl.le ht
      EarlyLeg a z (markedSource a x) x r L E)
    (he : dist p.1 p.2 ≤ R/240 → ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ Q → z.2 ∈ Q →
        let a := (h₀).contact hl.le ht
        (∀ x, dist p.1 x ≤ R/240 →
          ‖a.G z.1 (markedSource a x)-a.G z.2 (markedSource a x)‖ ≤ E/a.S) ∧
        ∀ v : UnitTorusDomain, Alarm.Inside (v:H₀) p.2 r →
          d.supplied X hk l z.1 (v:H₀) = d.supplied X hk l z.2 (v:H₀)) :
    let a := (h₀).contact hl.le ht
    let V := d.testedMark X hk hl.le ht p
    let B₀ := earlyCost L E a.S*(2*Y)
    (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
    Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
      (2*B₀) := by
  intro a V B₀
  let v := (forward (r₀) w.2.1.2.1 X).2.1
  let T := d.supplied X hk l
  have hc : Capped ((ν₀).restrict Q) 128 T Y :=
    hT.mono_measure (Measure.restrict_mono hQ' le_rfl)
  have remote (hxy : R/240 ≤ dist p.1 p.2) : Capped ((ν₀).restrict Q) 128 V B₀ := by
    refine early_single hc (earlyCost_nn L E a.S) ?_
    filter_upwards [ae_restrict_mem hQ,ae_restrict_of_ae (d.supplied_reach hs hk X hl)] with z hz ht'
    unfold V
    rw [d.initial_entry hk X hl.le ht p (hQ' hz),norm_neg]
    refine (early_far v (T z) hH hr hr' ha hL he₀ he₁ (hleg z _) (hleg z _)
      (hR.trans_le hxy) ?_).trans (early_fee a.positive hL he₀ he₁ hv (norm_nonneg _))
    intro u u' hu hu'
    rw [←inner_conj_symm]
    have hm : ⟪T z (u':H₀),(u:H₀)⟫_ℂ = 0 := by
      exact ht' (hQ' hz) hu' hu (by rw [dist_comm];linarith only [hr,hR,hxy,hb])
    rw [hm,map_zero]
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R p.1)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R p.1)).le
  have hR₀ : 0 ≤ R := by linarith only [hr,hR]
  refine ⟨fun hxy => cap_four hQ (remote (by linarith only [hR₀,hxy])),
    cap_four (hQ.prod hQ) ?_⟩
  rcases le_total (R/240) (dist p.1 p.2) with hf | hf
  · exact cap_on_twins h₁ h₂ hQ (remote hf)
  refine early_twins h₁ h₂ hQ hc (earlyCost_nn L E a.S) ?_
  filter_upwards [ae_restrict_of_ae (he hf),ae_restrict_mem (hQ.prod hQ)] with z hz ht'
  obtain ⟨hd,hD⟩ := hz ht'.1 ht'.2
  unfold V
  rw [d.initial_entry hk X hl.le ht p (hQ' ht'.1),
    d.initial_entry hk X hl.le ht p (hQ' ht'.2),neg_sub_neg,norm_sub_rev]
  refine (early_twin v (T z.1) (T z.2) hL he₀ (hleg z.2 _) (hleg z.1 _)
    (hd _ (by rw [dist_self]; positivity)) (hd _ hf) hD).trans ?_
  exact early_difference_fee a.positive hL he₀ he₁
    ((le_add_of_nonneg_left hH.le).trans hv) hT.pos (by positivity)


end Board
end Gauge
end Critical.Shield.Method.Vary
