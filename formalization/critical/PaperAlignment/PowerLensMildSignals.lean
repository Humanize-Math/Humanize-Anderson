import PaperAlignment.PowerLensMildCells
import PaperAlignment.EarlierNearGlobal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem mild_motion_entry (hj : j < endIndex) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ b : PT,
    Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z) b =
      Reading.shortJump (obsA) hσ z ((h₀).jointRate (coord (last+1)) (obs) z
        (d.annularVelocity hj X z)) b := by
  filter_upwards [d.point_step e hj X,d.increment hj X] with z hz hi b
  rw [←hz,d.earlier_point_difference e hj X z,hi (obs),Reading.short_report_pulse,Reading.shortJump]
  let a := (obsA)
  let T := d.freeRowRate (obs) z (d.annularVelocity hj X z)
  change ((a.S^3:ℝ):ℂ) * ⟪Reading.shortPulse a hσ b.1,
      ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))) (Reading.shortPulse a hσ b.2)⟫_ℂ =
    ((a.S^3 / a.base^2:ℝ):ℂ) * ⟪a.G z (Reading.shortPulse a hσ b.1),T (a.G z (Reading.shortPulse a hσ b.2))⟫_ℂ
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right,← Shot.green_symm,Complex.ofReal_div,Complex.ofReal_inv]
  ring

variable {κ G Y : ℝ} {μ : Measure (ℕ → Ω)}

theorem mild_motion_separation (hj : j < endIndex) (X : TangentV) (hp : p ≠ 0)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 ≤ G) (hμ : μ ≤ ν₀)
    (hh : ∀ᵐ z ∂μ, (h₀).MildGlobalJump hσ (last+1) (obs) z (obsA) κ (obsR) G ∧
      (h₀).MildLocalJump hσ (last+1) (obs) z (obsA) κ (obsR) G)
    (b : Seed.Cover (obsR))
    (hb : ∀ i, Capped μ p (fun z => crudeCell b i (d.annularVelocity hj X z)) Y)
    (u : PT) :
    Capped μ p (fun z => Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z) u)
      ((G*Real.exp (-κ*(dist u.1 u.2/obsR))) * (packing (κ/2) * Y)) := by
  refine (mild_motion_sep hσ hp hg (Real.exp_pos _) hu hk hh u b (d.annularVelocity hj X) hb).major ?_
  filter_upwards [ae_mono hμ (d.mild_motion_entry e hσ hj X)] with z hz
  exact (congrArg norm (hz u)).le

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildDifferenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_difference {x : UnitTorus} (hj : j < endIndex) (X : TangentV) (hp : p ≠ 0)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 ≤ G) (hc : D ≤ κ*(m₀/2))
    (hμ : μ ≤ twins W (testing R x)) (u : PT)
    (hh : ∀ᵐ z ∂μ, (h₀).MildLocalJump hσ (last+1) (obs) z.1 (obsA) κ (obsR) G ∧
      (h₀).MildLocalJump hσ (last+1) (obs) z.2 (obsA) κ (obsR) G)
    (ht : ∀ᵐ z ∂μ, ∀ t : dir,
      ‖Reading.shortJump (obsA) hσ z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.shortJump (obsA) hσ z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤ G * ‖t‖ * Real.exp (-D))
    (b : Seed.Cover (obsR))
    (he : ∀ᵐ z ∂μ, ∀ i, dist (b.center i) u.1 ≤ m₀*obsR/2 →
      crudeCell b i (d.annularVelocity hj X z.1) = crudeCell b i (d.annularVelocity hj X z.2))
    (hb : ∀ i, Bound ν₀ p (fun z => crudeCell b i (d.annularVelocity hj X z)) Y) :
    Capped μ p (fun z => Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z.1) u -
        Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z.2) u)
      ((G*Real.exp (-(D/2))) * (packing (κ/2) * (Y+Y))) := by
  let hU := (OffBall.rawInfo W (testing R x)).le
  have ha := Twin.first ν₀ hU
  have ha' := Twin.second ν₀ hU
  have h := mild_motion_contrast hσ hp hg (Real.exp_pos _) hu hk hc b Prod.fst Prod.snd
    (fun z => d.annularVelocity hj X z.1) (fun z => d.annularVelocity hj X z.2)
    hh ht he (fun i => ((hb i).lift Prod.fst ha).capped.mono_measure hμ)
      (fun i => ((hb i).lift Prod.snd ha').capped.mono_measure hμ)
  refine h.major ?_
  filter_upwards [ae_mono hμ (ha.quasiMeasurePreserving.ae (d.mild_motion_entry e hσ hj X)),
    ae_mono hμ (ha'.quasiMeasurePreserving.ae (d.mild_motion_entry e hσ hj X))] with z h₁ h₂
  rw [h₁ u,h₂ u]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSignalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
def MildMotionGradient (E : Set (ℕ → Ω)) (κ G : ℝ) : Prop :=
  ∀ᵐ z ∂ν₀, z ∈ E →
    (h₀).MildGlobalJump hσ (last+1) (obs) z (obsA) κ (obsR) G ∧
    (h₀).MildLocalJump hσ (last+1) (obs) z (obsA) κ (obsR) G


end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildMonoFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {z : ℕ → Ω} {γ K₀ : ℝ}
open Alarm.OffBall Alarm.Selection

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_gradient_mono (hg : 0 ≤ w.2.1.2.1)
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^motionExponent))
    {F : Set (ℕ → Ω)} (hF : F ⊆ E) :
    d.MildMotionGradient e hσ F κ (w.2.1.2.1*N^(1:ℝ)) := by
  have hu : w.2.1.2.1*N^motionExponent ≤ w.2.1.2.1*N^(1:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (by unfold motionExponent; norm_num)) hg
  filter_upwards [ha] with z hz h
  obtain ⟨hl,hr⟩ := hz (hF h)
  constructor
  · intro p t
    exact (hl p t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (Real.exp_pos _).le)
  intro p x t ht
  exact (hr p x t ht).trans (mul_le_mul_of_nonneg_right hu (by positivity))
end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open FreeSum
variable {X : TangentV} {H δ : ℝ}


set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
variable {E : Set (ℕ → Ω)}
theorem mild_motion_off (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hE : MeasurableSet E) (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^δ))
    (hb : d.MotionPaid hj X H) (u : PT) :
    Capped ((ν₀).restrict E) 128
      (fun z => Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z) u)
      (Real.exp (-κ*(dist u.1 u.2/obsR))*d.motionHeight X H j (obsR) κ δ) := by
  obtain ⟨b⟩ := Seed.cover (Real.exp_pos y)
  have := zero_lt_one.trans d.fit.positive
  rw [←d.motion_height_id hg]
  exact d.mild_motion_separation e hσ hj X (by decide) hu hk (by positivity) Measure.restrict_le_self
    ((ae_restrict_iff' hE).mpr ha) b (fun i => (hb (Real.exp_pos _) b i).capped.mono_measure
      Measure.restrict_le_self) u

theorem mild_motion_twin (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (ha : d.MildMotionGradient e hσ E κ (w.2.1.2.1*N^δ))
    (hb : d.MotionPaid hj X H) (u : PT)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hm : 2 ≤ m₀)
    (hn : m₀*obsR + motionWindow M N θ * rad j ≤ R)
    (hc : D ≤ κ*(m₀/2))
    (hμ : μ ≤ twins W (testing R u.1)) (hE : ∀ᵐ z ∂μ, z.1 ∈ E ∧ z.2 ∈ E)
    (hd : ∀ᵐ z ∂μ, ∀ t : dir,
      ‖Reading.shortJump (obsA) hσ z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.shortJump (obsA) hσ z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤
        w.2.1.2.1*N^δ * ‖t‖ * Real.exp (-D)) :
    Capped μ 128 (fun z => Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z.1) u -
        Reading.shortReport (obsA).positive hσ (d.pointMotion e j X z.2) u)
      (2*(Real.exp (-(D/2))*d.motionHeight X H j (obsR) κ δ)) := by
  obtain ⟨b⟩ := Seed.cover (Real.exp_pos y)
  have := zero_lt_one.trans d.fit.positive
  rw [←d.motion_height_id hg,two_mul,←mul_add,←mul_add]
  refine d.mild_motion_difference e hσ hj X (by decide) hu hk (by positivity) hc hμ u ?_ hd b
    (ae_mono hμ (d.earlier_velocity_inner b hj X h ht hl _ hm (Real.exp_pos _) hn))
    (hb (Real.exp_pos _) b)
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  filter_upwards [hE,ae_mono hμ ((Twin.first ν₀ hU).quasiMeasurePreserving.ae ha),
    ae_mono hμ ((Twin.second ν₀ hU).quasiMeasurePreserving.ae ha)] with z hz h₁ h₂
  exact ⟨(h₁ hz.1).2,(h₂ hz.2).2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

