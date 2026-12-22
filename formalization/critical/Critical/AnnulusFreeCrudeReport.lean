import Critical.AnnulusFreeCrudeBlocks
import Critical.AnnulusFreeCrudeGood

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
local instance crudeReportSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeReportBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}

theorem capped_report_of_jump {T : (ℕ → Ω) → UnitTorusOperator} {p : Atom}
    (hb : Capped μ d (fun z => Reading.jump a z (T z) p) Y) :
    Capped μ d (fun z => Reading.report a.positive (sandwiched a z (T z)) p) Y := by
  refine hb.major (.of_forall fun z => ?_)
  rw [pulse_jump_eq, Reading.report, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg a.positive.le 3)]

/-- Use a common exceptional set for the derivative and keep all the
motion estimates on the original probability space. -/
theorem LocalJump.capped_report (hd : d ≠ 0) (hG : 0 ≤ G) (hY : 0 ≤ Y)
    {E : Set (ℕ → Ω)} (hE : MeasurableSet E)
    (hh : ∀ᵐ z ∂μ, z ∉ E → h.LocalJump n k z a κ r G) (p : Atom)
    (I : Finset ι) (x : ι → UnitTorus) (U : ι → (ℕ → Ω) → Directions n)
    (u : (ℕ → Ω) → Directions n)
    (hu : ∀ᵐ z ∂μ, ∑ j ∈ I, U j z = u z)
    (hs : ∀ᵐ z ∂μ, ∀ j ∈ I, ∀ i, Supported (U j z i) (closedBall (x j) (2*r)))
    (hb : ∀ j ∈ I, Capped μ d (U j) Y)
    (hw : (∑ j ∈ I, Real.exp (-κ*(dist (x j) p.1/r))) ≤ K) :
    Capped (μ.restrict Eᶜ) d (fun z => Reading.report a.positive
      (sandwiched a z (h.jointRate (coord n) k z (u z))) p) (G * (K * Y)) := by
  have hh' : ∀ᵐ z ∂μ.restrict Eᶜ, h.LocalJump n k z a κ r G :=
    (ae_restrict_iff' hE.compl).mpr hh
  have hg := LocalJump.capped hd hG hh' p I x U u
    (ae_restrict_of_ae hu) (ae_restrict_of_ae hs)
    (fun j hj => (hb j hj).mono_measure Measure.restrict_le_self)
  exact (capped_report_of_jump hg).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hY) hG)

end Room
end Gauge
end Critical.Shield.Method.Vary
