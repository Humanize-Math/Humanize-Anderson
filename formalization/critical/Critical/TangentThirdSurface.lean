import Critical.TangentThirdRobust
import Critical.TangentThirdOutput

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SurfaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SurfaceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Touch
open Shield.Method.Vary.Gauge.Shot (Scale)
namespace ThirdLocal
variable {Λ : Ω → ℝ} {a b d m n : ℤ}


/-- Estimates with a polynomial loss, used only outside the ordinary event
or at separation larger than the localization threshold. -/
structure Surface (P : ProbabilityMeasure Ω) (T : Ω → Tape j)
    (Λ : Ω → ℝ) (U : Ω → Op) (t w D κ : ℝ) (n m : ℤ) : Prop where
  measured : ∀ f g, Measurable (slab U f g)
  bound : ∀ {x y f g}, Probe w x f → Probe w y g →
    ∀ z, ‖slab U f g z‖ ≤ w^2*t^n*Λ z^2
  stable : ∃ E, Scale t m E ∧ Local P T (slab U) w E D κ

theorem Surface.sub (h : Surface P S Λ U t w D κ n m)
    (k : Surface P S Λ V t w D κ a b)
    {A B : ℤ} (h₁ : n < A) (h₂ : a < A) (h₃ : m < B) (h₄ : b < B) :
    Surface P S Λ (U-V) t w D κ A B := by
  obtain ⟨_,he,hu⟩ := h.stable
  obtain ⟨_,hf,hv⟩ := k.stable
  have hh (f g : H) (z) : slab (U-V) f g z = slab U f g z-slab V f g z := by
    rw [slab,slab,slab,Pi.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_right]
  refine ⟨?_,?_,
    _,he.add hf h₃ h₄,hu.diff hv hh⟩
  · intro f g
    rw [funext (hh f g)]
    exact (h.measured _ _).sub (k.measured _ _)
  intro x y f g hl hr z
  rw [hh]
  refine (norm_sub_le _ _).trans ((add_le_add (h.bound hl hr z) (k.bound hl hr z)).trans ?_)
  rw [← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (((pure_rate he.big).add (pure_rate he.big) h₁ h₂).le) (sq_nonneg _)) (sq_nonneg _)

structure Arrange (P : ProbabilityMeasure Ω) (T : Ω → Tape j)
    (Λ : Ω → ℝ) (t w D L κ : ℝ) : Prop where
  big : 2 ≤ t
  lower : 0 < w
  upper : w ≤ 1
  rate : 0 < κ
  distance : 0 < D
  span : 132*D ≤ L
  small : t^(1000:ℤ)*Real.exp (-(κ/264)*L) ≤ t^(-300:ℤ)
  independent : ThreeTape P T (D*w)
  bulk : Bulk P Λ (t^(4:ℤ))

def Routine (P : ProbabilityMeasure Ω) (t : ℝ) (Z : Ω → Prop) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ (P : Measure Ω).real E ≤ t^(-8192:ℤ) ∧ ∀ z ∉ E, Z z

theorem Arrange.network (h : Arrange P S Λ t w D L κ) (p : Seed.Cover w) : Network P S p L κ :=
  ⟨h.lower,h.upper,h.rate,_,h.distance,h.span,h.independent⟩

theorem Arrange.pieces (h : Arrange P S Λ t w D L κ) (p : Seed.Cover w)
    (hu : Surface P S Λ U t w D κ n m) (hn : n ≤ 100) (hm : m ≤ 1000)
    (he : Scale t (a-1) E) (ha : -300 ≤ a)
    (hb : ∀ {x y f g}, Probe w x f → Probe w y g →
      Routine P t (fun z => ‖slab U f g z‖ ≤ w^2*E)) :
    Pieces P S p U (t^a) L κ := by
  obtain ⟨M,hM,hu'⟩ := hu.stable
  have ht := he.pos
  refine hu'.pieces p (by positivity) hM.nn h.lower h.distance h.rate h.span ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (hM.widen hm).le (Real.exp_pos _).le).trans
      (h.small.trans (zpow_le_zpow_right₀ he.unit ha))
  intro x y f g hf hg
  obtain ⟨_,hs,hr,hb'⟩ := hb hf hg
  exact Quart.robust h.bulk hs hr ha ((pure_rate h.big).widen hn) he
    (hu.measured f g) (hu.bound hf hg) hb'

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
