import PaperAlignment.EarlierFocusedAbsolute
import PaperAlignment.EarlierFocusedTandem
import PaperAlignment.EarlierFocusedColumns

/-! One spatial envelope for all paired probes. Its moving center costs only exp(2κ U/(480s)). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRelativeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
set_option Elab.async false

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


variable {hi : i ≤ endIndex} {X : TangentV} {T δ U α ω C' : ℝ} {b : UnitTorus}
local notation "jt" => s.grid.t (j+1)
local notation "σ₀" => scaling w A (r₀) X

theorem CompactInput.enlarge {f : UnitTorusL2} {r : ℝ}
    (h : CompactInput f x r C δ) (hC : C ≤ C') : CompactInput f x r C' δ := by
  refine ⟨h.1.trans hC,?_⟩
  intro l hl
  obtain ⟨v,hv,hv'⟩ := h.2 l hl
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)⟩

def focusRelative (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (x b : UnitTorus) (z z' : ℕ → Ω) (r U L κ γ E : ℝ) :=
  let T := d.current hi hi X z
  let T' := d.current hi hi X z'
  let a := d.site hi
  let S := A^3*r
  let W := Real.exp (2*κ)*(focusRms a.positive T (scaling w A (r₀) X) x S κ + focusRms a.positive T' (scaling w A (r₀) X) x S κ)
  let D := Real.exp (2*κ*(U/480/r))*focusRms a.positive (T-T') (scaling w A (r₀) X) b r κ/E
  3*focusUnit (r^2) a.S A L κ γ (scaling w A (r₀) X) (W+D) (a.S*(‖T‖+‖T'‖)/E)

include e in
theorem earlier_focus_relative {hi : i ≤ endIndex} {X : TangentV}
    (hA : 1 ≤ A) (hb : dist b x ≤ U/960) (hT : T ≤ U/960) (hS : T ≤ A^3*Real.exp y)
    (hδ : 0 ≤ δ) (hκ : 0 < κ) (hE : 0 < E) (hd : α ≤ E) (hE' : E ≤ 1)
    (h : d.room.self_of_nhds.EarlierFocusedWindow (obs) b z z' U K C δ (C'*Real.exp (-ω)))
    (hj : j < s.grid.firstFace y)
    (hp : ∀ a : UnitTorus, dist a x ≤ A^3*Real.exp y → dist a x ≤ U/960 →
      d.EarlierActivePrices hi j a z z' L κ γ α)
    (h₁ : d.focusTail hi X z (δ/2) ξ j ≤ Z*E)
    (h₂ : d.focusTail hi X z' (δ/2) ξ j ≤ Z*E)
    (h₃ : d.focusRelative hi X x b z z' (Real.exp y) U L κ γ E ≤ Z) :
    d.FocusTandem hi X x z z' T (A^2*Real.exp y) (max C C') δ Z ξ E ω j := by
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  have hτ := (s.grid.increasing hj e.bound).trans ht
  have hr := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hτ⟩
  obtain ⟨h₄,h₅⟩ := focusTail_parts (hj.trans_le e.bound) (by positivity : 0 ≤ δ/2) hr h₁
  obtain ⟨h₆,h₇⟩ := focusTail_parts (hj.trans_le e.bound) (by positivity : 0 ≤ δ/2) hr h₂
  refine ⟨h₄,h₆,h₅,h₇,?_⟩
  intro hj₁ a ha l f g old
  have ha' : dist a b ≤ U/480 := by
    linarith only [dist_triangle a x b,ha,hT,hb,dist_comm b x]
  obtain ⟨_,hg,hg',hg''⟩ := h j hj hj₁ a (by linarith only [ha',dist_nonneg (x:=a) (y:=b)]) l
  have hg₀ := mul_le_mul_of_nonneg_left (le_max_left C C') (s.grid.pos (j+1)).le
  have hu : d.room.self_of_nhds.EarlierFocusedPrice hj₁
      (s.scheduled d.fit d.small hi).bound (s.scheduled d.fit d.small hi).arc
      a f z z' L κ γ α := by
    intro σ hσ
    exact hp a (ha.trans hS) (ha.trans hT) hj₁ l hσ
  have hs := le_mul_of_one_le_left (Real.exp_pos y).le (one_le_pow₀ hA (n:=3))
  refine ⟨hg.enlarge hg₀,hg'.enlarge hg₀,?_,hu.twin (T:=d.current hi hi X z) (T':=d.current hi hi X z') hτ hr hs hκ
    (Shot.factor_pos A (r₀) w.2.1.2.1 X) (ha.trans hS)
    (ha'.trans_eq (div_mul_cancel₀ _ (Real.exp_pos y).ne').symm) hE hd hE' h₃⟩
  rw [mul_one,mul_assoc]
  exact hg''.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (Real.exp_pos _).le) (s.grid.pos _).le)

#print axioms earlier_focus_relative

end Board
end Gauge
end Critical.Shield.Method.Vary