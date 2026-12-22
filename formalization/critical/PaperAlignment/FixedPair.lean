import PaperAlignment.FixedLaw
import PaperAlignment.FixedResponses
import PaperAlignment.FixedInverse

/-! Quadratic bounds for changes of the physical operator, uniform in
the allowed reference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

local notation "T₀" => 2*(t₀/β)

include h in
theorem matrix_second :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Input}, g.Room u → ∀ (k : Grid 4) (b : State),
      Allows β u b → Allows β w b →
      (∫ z, (p.atMatrix b k u z - p.atMatrix b k w z)^2 ∂ν₀) ≤
          ((refSum t₀ (kinetic b) k)^2)^2*C*dist u w ^ 2 ∧
      ∀ a : State, Allows β u a → Allows β w a →
      (∫ z, ((p.atMatrix a k u z - p.atMatrix a k w z) -
        (p.atMatrix b k u z - p.atMatrix b k w z))^2 ∂ν₀) ≤
          (crossCost t₀ (T₀) (kinetic a) (kinetic b) k)^2*C*dist u w ^ 2 := by
  obtain ⟨C,hC,h₀⟩ := p.matrix_majorant
  refine ⟨C,hC,?_⟩
  intro u hu k b hb hb'
  obtain ⟨D,hD,hd,hv⟩ := h₀ hu h
  have bound {X : (ℕ → Ω) → ℝ} (hX : MemLp X 2 ν₀) (r : ℝ)
      (hx : ∀ z, |X z| ≤ r * D z) : (∫ z, (X z)^2 ∂ν₀) ≤ r^2*C*dist u w^2 := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    rw [←integral_const_mul]
    refine integral_mono hX.integrable_sq (hD.const_mul _) (fun z => ?_)
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx z) 2
  have hX := (p.atMatrix_lp hu hb k).sub (p.atMatrix_lp h hb' k)
  constructor
  · apply bound hX
    intro z
    simp only [Pi.sub_apply,p.atMatrix_eq hu,p.atMatrix_eq h,ordinary,Meter.diagonal,
      sub_sub_sub_cancel_right,←mul_sub,←entry_sub,abs_mul,abs_of_nonneg (sq_nonneg (refSum t₀ (kinetic b) k))]
    exact mul_le_mul_of_nonneg_left
      ((entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one _) _).trans (hv b hb hb' z))
      (sq_nonneg _)
  intro a ha ha'
  apply bound (((p.atMatrix_lp hu ha k).sub (p.atMatrix_lp h ha' k)).sub hX)
  intro z
  simp only [Pi.sub_apply,p.atMatrix_eq hu,p.atMatrix_eq h]
  exact cross_cost (p.secure_read hu ha) (p.secure_read hu hb) (p.secure_read h ha')
    (p.secure_read h hb') k z (hv a ha ha' z) (hv b hb hb' z)

end Shot
end Gauge
end Critical.Shield.Method.Vary
