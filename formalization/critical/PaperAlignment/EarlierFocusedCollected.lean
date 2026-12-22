import PaperAlignment.EarlierFocusedPayments
import PaperAlignment.EarlierDriftPhysical

/-! Integrating the old-boundary terms requires no supremum over random probe locations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedCollectedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000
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

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}


variable {hi : i ≤ endIndex} {X : TangentV} {r U H₁ ε : ℝ} {b : UnitTorus}
local notation "σ₀" => scaling w A (r₀) X

theorem earlier_focus_fund {hi : i ≤ endIndex} {X : TangentV}
    (hp : d.Panel hi X) (g : EarlierDrift) (hr : 0 < r) (hH : 0 ≤ H₁)
    (hB : let p := pulsePrice (r^2) (d.site hi).S (g.L*A^2) A g.κ
      p*(2*A^25+5)^4 * (2*(A^2*(A^2*r)))^4 ≤ A^(n*2*5+127))
    (hv : Bound ν₀ 128 (hp.paired (x,x) (A^3*r) g.κ)
      (radialCost g.hκ*(A^3*r)^4*(A^n*H₁/(scaling w A (r₀) X))))
    {V : (ℕ → Ω) → ℝ} (hV : Bound ν₀ 256 V ε)
    (hV' : ∀ᵐ z ∂ν₀, let a := d.site hi
      pulseLoss (r^2) a.S (g.L*A^2) A g.γ*(a.S*‖d.current hi hi X z‖) ≤
        (scaling w A (r₀) X)*V z) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 128 Y
      (focusHeight g A n*H₁ + Real.exp A*((scaling w A (r₀) X)*ε)) ∧
        ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (ind i) → d.focusFund hi X x z r g ≤ Y z := by
  let a := d.site hi
  let p := pulsePrice (r^2) a.S (g.L*A^2) A g.κ
  let σ := scaling w A (r₀) X
  have hp₁ : 0 ≤ p := by
    have := a.positive
    unfold p pulsePrice
    positivity
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hw := earlier_focus_height g (d.fit.positive.le.trans d.fit.low)
    hr hp₁ hH hσ hB hv
  have hh := ((hV.limit (by decide : 128 ≤ 256)).scale σ).scale (Real.exp A)
  rw [Real.norm_of_nonneg hσ.le,Real.norm_of_nonneg (Real.exp_pos _).le] at hh
  refine ⟨_,hw.add hh (by decide),?_⟩
  filter_upwards [hp.actual,hV'] with z hz hv hs
  have he : hp.paired (x,x) (A^3*r) g.κ z =
      focusRms a.positive (d.current hi hi X z) σ x (A^3*r) g.κ := by
    unfold Panel.paired focusRms
    congr 1
    funext u
    rw [hz u,Set.indicator_of_mem hs]
    rfl
  simp only [smul_eq_mul,he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)

theorem earlier_focus_correction {hi : i ≤ endIndex} {X : TangentV}
    (g : EarlierDrift) (hr : 0 < r) (hH : 0 ≤ H₁) (hU : 0 ≤ U)
    (hE : Real.exp (-(g.κ/48*(U/r))) ≤ E)
    (hB : let p := pulsePrice (r^2) (d.site hi).S (g.L*A^2) A g.κ
      p*(2*A^25+5)^4 * (2*(A^2*(A^2*r)))^4 ≤ A^(n*2*5+127))
    (hv : Bound μ 128 (fun z => focusRms (d.site hi).positive
      (d.current hi hi X z.1-d.current hi hi X z.2) (scaling w A (r₀) X) b r g.κ)
      (radialCost (half_pos g.hκ)*r^4*
        (Real.exp (-(g.κ/6*(U/r)))*(2*(A^n*H₁)/(scaling w A (r₀) X))))) :
    Bound μ 128 (fun z => d.focusCorrection hi X b z.1 z.2 r U E g)
      (focusVariation g A n*(2*H₁)) := by
  let p := pulsePrice (r^2) (d.site hi).S (g.L*A^2) A g.κ
  have hp : 0 ≤ p := by
    have := (d.site hi).positive
    unfold p pulsePrice
    positivity
  exact earlier_focus_variation g (d.fit.positive.le.trans d.fit.low)
    hr hp hH (Shot.factor_pos A (r₀) w.2.1.2.1 X) hU hE hB hv

end Board
end Gauge
end Critical.Shield.Method.Vary