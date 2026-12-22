import Critical.TransitTrialShelterEarly
import Critical.TangentSlotRequest
import Critical.TransitArcGreenShelterLate
import Critical.AnnulusFreeRareShelter
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTrialShieldAlarmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


theorem trial_shelter_price {N A H V : ℝ} (hn : 1 ≤ N) (ha : N ≤ A)
    (hh : 0 ≤ H) (hv : V ≤ A*H) : (A^32)⁻¹*V ≤ N^(-15:ℝ)*H := by
  have hp := zero_lt_one.trans_le hn
  have hp' := hp.trans_le ha
  have hr : N^(-15:ℝ) = (N^(15:ℕ))⁻¹ := by
    rw [Real.rpow_neg hp.le,←Real.rpow_natCast]
    norm_num
  rw [hr]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (A^32)⁻¹)).trans ?_
  rw [←mul_assoc,show (A^32)⁻¹*A = (A^31)⁻¹ by field_simp; ring]
  refine mul_le_mul_of_nonneg_right ?_ hh
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  exact (pow_le_pow_left₀ hp.le ha 15).trans (pow_le_pow_right₀ (hn.trans ha) (by decide))

theorem trial_shelter_measure (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (hχ : 0 < χ) (D o : ℕ) (θ M : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
      d.DecisionSignals → d.SafeCost → d.Certified → d.Retention →
      ∀ {u c : ℝ}, 256*(c+2)+1 ≤ u →
      ∀ {j : ℕ} (hj : j+1 < Tangent.Radii.count N A θ)
        (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ},
        |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 → ∀ x : TangentV,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ u →
        (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
          A^(28+o)*s.startTime < (Tangent.Radii.radius N A θ j)^2 →
          d.LocalRows hj.le X (sensorRadius s (level s N θ j)) H c D) →
        d.ShelterMeasures hj X (d.request p z.size x X (j+1)) D c := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((trial_early_measure W φ m hB hp (62+o) θ M).and (shelter_late_measure W φ m B hχ D))
  filter_upwards [eventually_ge_atTop A₀] with N hn
  intro A C J s w d hw hsig hs hc ht u c hu j hj hr hg hg' a b ha hb x₀ z p₀ X H hq hcell hrows
  have hz : 0 ≤ z.size := mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans hr.ready.large) _)
  have hH : 0 ≤ H := d.request_pos p₀ hz x₀ X (Nat.le_of_succ_le hj.le)
  obtain ⟨he,hl⟩ := h₀' A (hn.trans d.fit.low)
  intro _ i hi _ hrad x μ hμ hsize _ _ htransfer p
  have hij : i ≤ j := by omega
  have hh : Tangent.Radii.radius N A θ j ≤ A^17*Tangent.Radii.radius N A θ i := by
    simpa only [Nat.add_sub_cancel] using hrad
  have hq' : d.sampleEntry (j:=j+1) hj.le X p =
      fun z => Reading.report (d.site (j:=j+1) hj.le).positive
        (d.current (j:=j+1) (k:=j+1) hj.le hj.le X z) p := funext (d.sample_eq hj.le X p)
  rw [←hq']
  have hn' := d.fit.positive.le.trans d.fit.low
  have hV := d.slot_request hr hg hg' x₀ X hj.le (r:=1) (k:=j) (by omega) (Nat.le_succ j)
  simp only [pow_one] at hV
  refine Capped.mono ?_ (trial_shelter_price d.fit.positive.le d.fit.low
    (d.request_pos p₀ hz x₀ X hj.le) hV)
  have he' := he d hw hj hq hs (fun i _ => hc i) hr hg hg' ha hb x₀
  rcases le_or_gt ((Tangent.Radii.radius N A θ j)^2) (A^(62+o)*s.startTime) with hearly|hlate
  · exact he' (Or.inl hearly) μ hμ hsize p
  by_cases hx : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact he' (Or.inr ⟨hx,ht⟩) μ hμ hsize p
  have hL := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hn' (Nat.le_add_right 62 o)) s.startTime_pos.le).trans hlate.le
  exact hl d hj.le hsig hq hcell hu hH hL (hrows hx
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn'
      (by omega : 28+o ≤ 62+o)) s.startTime_pos.le).trans_lt hlate)) i hij hh x μ hμ htransfer p

end Board
end Gauge
end Critical.Shield.Method.Vary
