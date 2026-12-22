import PaperAlignment.EarlierStartRows
import PaperAlignment.PowerLensOpeningMass
import PaperAlignment.PowerLensOpeningEntry
import PaperAlignment.PowerLensOpeningScreens

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateOpeningLowulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


open Shot Rings

variable {b t o : ℕ}

def low_order (a v : ℕ) := 256*((↑(a+v):ℝ)+1)

theorem opening_low (uσ : σ ≤ 1/100) (a : ShortPulseInitial q hσ)
    (hj : j < endIndex) (hy : y ≤ -β*A) (hA : 2304 ≤ A)
    (ha : 1+|a.C|+q.setup.potential ≤ A)
    (hπ : 200*Real.pi ≤ A)
    (hl : rad j ≤ Real.exp y) (hu : Real.exp y ≤ rad (j+1))
    (hstart : Real.exp y ≤ (⌊A⌋₊:ℝ)^t * (r₀))
    (hS : Real.exp y^2 ≤ A^(t*2+4)*s.startTime)
    (hX : TrialBudget s w (r₀) X (A^6*H))
    (hjet : ∀ {k} (hk : k ≤ j+1),
      Capped ((ν₀).restrict ((h₀).safe (obs))) 256 (d.supplied X (hk.trans hj) (obs))
      (2*A^b*(A^6*H)/s.startTime))
    (hB : d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H))
    (hs : (ν₀).real ((h₀).safe (obs))ᶜ ≤ Real.exp (-(restartPrice m K+2)*A))
    (hQ : 0 ≤ d.mildFullMajor hσ X H j) (hhQ : H ≤ Real.exp A*d.mildFullMajor hσ X H j)
    (hv : Real.exp (-2*A) ≤ (A^v)⁻¹)
    (hmask : d.LensSmallRates (low_order (openingPower (t*2+4) b+t) (v+o)) 512)
    (hcost : Real.exp (-A) ≤ (A^(openingPower (t*2+4) b+t+(v+o)))⁻¹/2) :
    d.CurrentSuppressed hσ X H j e (1+1) v o := by
  have ha₁ := s.pos
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos ha₁ 6)
  have he := ((Real.le_log_iff_exp_le (d.fit.pos hj)).mpr hu).trans (d.radius_upper hj)
  have hsmall : Alarm.Thermal.Slender y := by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [he,ha₁]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos y),one_div,←Real.exp_neg]
    linarith only [hπ,he,Real.add_one_le_exp (-y)]
  have hs₀ := (d.earlier_start_major hj hl hstart hh X).trans
    (mul_le_mul_of_nonneg_left (d.mild_face_full_major hσ X uσ H hj.le
      (fun hi => d.contact_peak_finite hσ hB hi)) (pow_nonneg ha₁.le t))
  have hs' : (ν₀).real (((h₀).safe (obs)) ∩ univ)ᶜ ≤
      Real.exp (-(256*(historyExponent m+65))*A) := by
    rw [Set.inter_univ]
    refine hs.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) ha₁.le))
    unfold restartPrice
    linarith only [historyExponent_nonneg m,frozenExponent_history m K]
  intro u ι I T hI hT k _ hk hk'
  have hm := fun l hl => hmask y hy (hT l hl)
  have hU : MeasurableSet (⋃ l ∈ I, T l) := MeasurableSet.biUnion I.countable_toSet (fun l h => (hm l h).1)
  have hx := (d.opening_entry e hσ a hk' hA ha hsmall hS hX (hjet hk) u)
  have hx' := hx.mono (mul_le_mul_of_nonneg_left hs₀ (by positivity))
  rw [←mul_assoc,←pow_add] at hx'
  refine immediate_remove ha₁ hv hh hQ hhQ ((h₀).safe_meas e.bound) MeasurableSet.univ hU
    (order_256 ((hB hk' e.bound e.arc).2 u)) hs' ?_
  rw [Measure.restrict_univ,one_mul,inter_comm,←Measure.restrict_restrict hU]
  refine opening_events I T ha₁ hQ hI hx' ?_
  intro l hl
  obtain ⟨hle,hu'⟩ := hm l hl
  exact ⟨hle,opening_mass (by linarith only [hA]) hle
    (hu' 0 0 (by positivity)) hcost⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
