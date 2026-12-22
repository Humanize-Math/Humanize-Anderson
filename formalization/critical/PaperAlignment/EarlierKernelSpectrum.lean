import PaperAlignment.AnchorMeasured
import Critical.AnnulusFreeMeanSymm

/-! The two opposite safe modes agree. The measured spectrum is the restricted mean of the unsymmetrised variation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierKernelSpectrumUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open TwoLoop.Return.Difference TwoLoop.Physical
open Tangent.Anchored
open scoped ENNReal
local notation "load₀" => d.physicalReadings
local notation "Grid₄" => Grid 4
local notation "endLev" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "k₀" => level s N θ
variable {X : TangentV} {H σ : ℝ}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kernel_plain_mode (hj : j ≤ endIndex) (X : TangentV) (k : Grid₄) (z : ℕ → Ω) :
    let p := s.scheduled d.fit d.small hj
    Anchored.wave (d.site hj) (d.plainVariation hj X) k z =
      p.factorAt (h₀) k * obs k (p.forwardMap (h₀) (r₀) z X) := by
  intro p
  let a := d.site hj
  let F := p.forwardMap (h₀) (r₀) z X
  rw [wave_eq]
  change (shortAt a k)⁻¹ ^ 2 *
    (⟪torusOperatorMode 1 k,(((a.base^2:ℝ):ℂ) • F) (torusOperatorMode 1 k)⟫_ℂ).re =
    a.base^2/(shortAt a k)^2 * _
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,← mul_assoc,
    inv_pow,div_eq_mul_inv,mul_comm _ (a.base^2)]
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kernel_expected_even (hj : j ≤ endIndex) (X : TangentV) (k : Grid₄) :
    let p := s.scheduled d.fit d.small hj
    p.spectrum (h₀) d.room (r₀) X (-k) = p.spectrum (h₀) d.room (r₀) X k := by
  intro p
  let E := (h₀).safe (k₀ j)
  have he (l : Grid₄) : p.spectrum (h₀) d.room (r₀) X l =
      p.factorAt (h₀) l * (⟪torusOperatorMode 1 l,
        p.expected (h₀) (r₀) X (torusOperatorMode 1 l)⟫_ℂ).re := by
    let v := torusOperatorMode 1 l
    have hi := p.finite_forward (h₀) d.room (r₀) X
    have hm : Integrable (fun z => p.forwardMap (h₀) (r₀) z X v) ((ν₀).restrict E) :=
      (ContinuousLinearMap.apply ℂ UnitTorusL2 v).integrable_comp hi
    change p.factorAt (h₀) l * (∫ z in E, (⟪v,p.forwardMap (h₀) (r₀) z X v⟫_ℂ).re ∂ν₀) =
      _ * (⟪v,p.expected (h₀) (r₀) X v⟫_ℂ).re
    rw [Shot.expected,ContinuousLinearMap.integral_apply hi]
    exact congrArg (p.factorAt (h₀) l * ·) ((integral_re (hm.const_inner (𝕜 := ℂ) v)).trans
      (congrArg Complex.re (integral_inner (𝕜 := ℂ) hm v)))
  rw [he,he,p.expected_even (h₀) d.room (r₀) X k]
  simp only [Shot.factorAt,FreeSum.even_matrix]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kernel_restricted_mode (hj : j ≤ endIndex) (X : TangentV) (k : Grid₄) :
    d.meanField j X k =
      ∫ z in (h₀).safe (k₀ j), Anchored.wave (d.site hj) (d.plainVariation hj X) k z ∂ν₀ := by
  let p := s.scheduled d.fit d.small hj
  simp only [meanField,min_eq_left hj,Shot.pairedSymbol_apply,Fourth.even_apply,
    d.kernel_expected_even hj X k,d.kernel_plain_mode hj X k,integral_const_mul,
    show ∀ v : ℝ, (v+v)/2 = v by intro v; ring]
  rfl



end Board
end Gauge
end Critical.Shield.Method.Vary
end