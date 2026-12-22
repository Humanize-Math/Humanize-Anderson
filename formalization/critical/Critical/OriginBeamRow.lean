import Critical.OriginBeamTail

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamRowTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



variable {X Y U : Ω → ℝ}
local notation "μ" => (P : Measure Ω)

structure Pilot (P : ProbabilityMeasure Ω) (X Y : Ω → ℝ) (g : ℝ) : Prop where
  positive : 0 < g
  int : Integrable X (P : Measure Ω)
  centered : (∫ z, X z ∂(P : Measure Ω)) = 0
  size : SquareBound (P : Measure Ω) X (2*g)
  leading : Integrable Y (P : Measure Ω)
  second : Integrable (fun z => Y z ^ 2) (P : Measure Ω)
  value : (∫ z, Y z ^ 2 ∂(P : Measure Ω)) = g^2
  error : SquareBound (P : Measure Ω) (fun z => X z-Y z) (g/1000)

theorem Pilot.cross (h : Pilot P X Y g) (hu : modeCost P U C) :
    Integrable (fun z => X z*U z) μ ∧ |2 * ∫ z, X z*U z ∂μ| ≤ 4*g*C := by
  let r := ∫ z,U z ∂μ
  have hx : Integrable (fun z => U z-r) μ := hu.1.sub (integrable_const _)
  obtain ⟨hi,hb⟩ := h.size.multiply hu.2 h.int hx
  have he : (fun z => X z*U z) = fun z => X z*(U z-r) + X z*r := by
    ext z;ring
  rw [he]
  refine ⟨hi.add (h.int.mul_const _),?_⟩
  rw [integral_add hi (h.int.mul_const _),integral_mul_const,h.centered,zero_mul,add_zero,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb]

theorem Pilot.noise (h : Pilot P X Y g)
    (hu : modeCost P (fun z => U z-Y z) (g/200)) :
    |2 * (∫ z, X z*U z ∂μ)-2*g^2| ≤ g^2/10 := by
  have hy : SquareBound μ Y g := by
    refine ⟨h.positive.le,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs]
    exacts [h.second,h.value.le]
  obtain ⟨h₁,h₂⟩ := h.cross hu
  obtain ⟨h₃,h₄⟩ := h.error.multiply hy (h.int.sub h.leading) h.leading
  have he : (fun z => X z*U z) = fun z =>
      X z*(U z-Y z)+((X z-Y z)*Y z+Y z^2) := by
    ext z;ring
  rw [he,integral_add h₁ (by exact h₃.add h.second),integral_add h₃ h.second,h.value]
  apply abs_le.mpr
  rw [abs_le] at h₂ h₄
  constructor <;> linarith only [h₂,h₄,sq_nonneg g]

variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

def responseMode (v : Input) := (h.safe (k₀)).indicator (p.responseAt h v 0)

theorem variance_mode (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ) (v : Velocity MatrixData) :
    p.varianceRow h hw σ v =
      2 * ∫ z, p.centeredMode h z * p.responseMode h (forward σ w.2.1.2.1 v) z ∂ν₀ := by
  rw [varianceRow_eq]
  congr 1
  let E := h.safe (k₀)
  let F := p.responseAt h (forward σ w.2.1.2.1 v) 0
  have hh : (fun z => p.centeredMode h z * E.indicator F z) =
      E.indicator (fun z => p.centeredMode h z*F z) := by
    ext z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [responseMode,hh,integral_indicator (h.safe_meas p.bound)]
  apply integral_congr_ae
  filter_upwards [p.response_ae h hw (forward σ w.2.1.2.1 v) 0] with z hz
  rw [p.factorAt_zero,one_mul] at hz
  exact congrArg (fun u => p.centeredMode h z*u) hz

end Shot
end Gauge
end Critical.Shield.Method.Vary

