import PaperAlignment.PowerLensPrefixBase
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensPrefixSliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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
open Alarm.OffBall Tangent.Even
set_option Elab.async false

/-- Take one fixed continuation. Fubini permits a choice with no loss
in the moment bound, and with an integrable section. -/
theorem prefix_slice {n : ℕ} (hn : n ≠ 0) {l : ℕ} {x : UnitTorus}
    {X Y : (ℕ → Ω) → ℂ}
    (hX : ∀ᵐ z ∂(ν₀).prod ν₀, X (prefixJoin l z) = X z.1)
    (hY : Measurable[(rawInfo W (Metric.closedBall x R)).space] Y)
    (h : Bound ν₀ n (fun z => X z - Y z) C) :
    ∃ Z : (ℕ → Ω) → ℂ, Measurable[sourceInfo W l x R] Z ∧
      Bound ν₀ n (fun z => X z - Z z) C := by
  let F (z : (ℕ → Ω) × (ℕ → Ω)) := X z.1 - Y (prefixJoin l z)
  have he : Bound ((ν₀).prod ν₀) n F C := by
    have hu := h.lift _ (prefixJoin_law P l)
    have hfe : (fun z => X (prefixJoin l z) - Y (prefixJoin l z)) =ᵐ[(ν₀).prod ν₀] F :=
      hX.mono fun z hz => congrArg (· - Y (prefixJoin l z)) hz
    exact hu.major (hu.measured.congr hfe) (hfe.mono fun z hz => (congrArg norm hz).symm.le)
  have hi := he.mem.integrable_norm_pow hn
  have hh : ∀ᵐ y ∂ν₀, Integrable (fun z => F (z,y)) ν₀ ∧
      Integrable (fun z => ‖F (z,y)‖^n) ν₀ :=
    (he.integral hn).prod_left_ae.and hi.prod_left_ae
  obtain ⟨y,hy,hc⟩ := exists_not_mem_null_le_integral hi.integral_prod_right
    (ae_iff.mp hh)
  have hy' := not_not.mp hy
  refine ⟨_,prefixJoin_measurable hY y,Bound.of_moment hn h.pos
    hy'.1.aestronglyMeasurable hy'.2 ?_⟩
  exact hc.trans ((integral_prod_symm _ hi).symm.le.trans (he.moment hn))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
