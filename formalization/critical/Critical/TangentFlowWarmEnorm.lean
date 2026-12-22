import Critical.TangentFlowWarmTest


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmEnormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)

/-! Each spatial point is a pair of torus endpoints. Absolute integrals
are taken in the extended nonnegative reals before imposing a finite
moment budget. No regularity of an essential supremum is needed. -/

variable {F : Tap → ℂ}

theorem Represent.pay (h : Represent F) (i j : I) :
    ‖F (tap i j)‖ₑ ≤ ∫⁻ z, ‖F (sample z)‖ₑ ∂ν := by
  rw [h.read]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  refine lintegral_congr fun z => ?_
  rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm,norm_mul,phase_norm,one_mul]

abbrev Fr := I × I
def tone (r : Fr) := tap r.1 r.2

def size (F : Tap → ℂ) := ∫⁻ z, ‖F (sample z)‖ₑ ∂ν

def size₂ (X : Tap → Tap → ℂ) := ∫⁻ z, size (X (sample z)) ∂ν
def size₃ (X : Tap → Tap → Tap → ℂ) := ∫⁻ z, size₂ (X (sample z)) ∂ν
def size₄ (X : Tap → Tap → Tap → Tap → ℂ) := ∫⁻ z, size₃ (X (sample z)) ∂ν

theorem pay₂ {X : Tap → Tap → ℂ} (h : ∀ b, Represent (E:=Fiber) (fun a => X a b))
    (g : ∀ a, Represent (X a)) (r s : Fr) :
    ‖X (tone r) (tone s)‖ₑ ≤ size₂ X :=
  ((h (tone s)).pay r.1 r.2).trans (lintegral_mono fun z => (g (sample z)).pay s.1 s.2)

theorem pay₃ {X : Tap → Tap → Tap → ℂ}
    (h : ∀ b c, Represent (E:=Fiber) (fun a => X a b c)) (g : ∀ a c, Represent (E:=Fiber) (fun b => X a b c))
    (f : ∀ a b, Represent (X a b)) (r s t : Fr) :
    ‖X (tone r) (tone s) (tone t)‖ₑ ≤ size₃ X :=
  ((h (tone s) (tone t)).pay r.1 r.2).trans (lintegral_mono fun z =>
    pay₂ (g (sample z)) (f (sample z)) s t)

theorem pay₄ {X : Tap → Tap → Tap → Tap → ℂ}
    (h : ∀ b c d, Represent (E:=Fiber) (fun a => X a b c d))
    (g : ∀ a c d, Represent (E:=Fiber) (fun b => X a b c d))
    (f : ∀ a b d, Represent (E:=Fiber) (fun c => X a b c d))
    (w : ∀ a b c, Represent (X a b c)) (r s t u : Fr) :
    ‖X (tone r) (tone s) (tone t) (tone u)‖ₑ ≤ size₄ X :=
  ((h (tone s) (tone t) (tone u)).pay r.1 r.2).trans (lintegral_mono fun z =>
    pay₃ (g (sample z)) (f (sample z)) (w (sample z)) s t u)

end Warm

end Critical.Tangent.Cubic
