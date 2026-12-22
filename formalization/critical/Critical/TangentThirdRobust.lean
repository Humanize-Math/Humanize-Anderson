import Critical.TangentThirdShield

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3RobustFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3RobustTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

open Touch

theorem pure_rate {n : ℤ} (h : 2 ≤ t) : Scale t n (t^n) := by
  have hh : 0 < t := by linarith
  exact ⟨h,by positivity,le_rfl⟩

private theorem scale_q {n : ℤ} {k : ℕ} (ht : 2 ≤ t) :
    Scale t (n*(k:ℤ)) ((t^n)^k) := by
  rw [← zpow_natCast ((t^n)),← zpow_mul]
  exact pure_rate ht

theorem Quart.robust {Q : Set Ω} (h : Bulk P Λ (t^(4:ℤ)))
    (hs : MeasurableSet Q) (hz : (μ).real Q ≤ t^(-8192:ℤ))
    {m : ℤ} (hr : -300 ≤ m) (ha : Scale t 100 B) (he : Scale t (m-1) E)
    (hm : Measurable X) (hb : ∀ z, ‖X z‖ ≤ w^2*B*Λ z^2)
    (hu : ∀ z ∉ Q, ‖X z‖ ≤ w^2*E) :
    Quart P X (w^2*t^m) := by
  have ht := ha.big
  have hp := ha.pos
  have hm' : (μ).real Q ≤ (t^(-4096:ℤ))^2 := by
    rw [sq,← zpow_add₀ hp.ne']
    exact hz
  have hh := ((scale_q (n:=512) (k:=4) ht).mul (pure_rate (n:=-4096) ht))
  have hi := ((pure_rate (n:=-1024) ht).mul (scale_q (n:=4) (k:=12) ht))
  rw [show t^(-1024:ℤ) = ((t^(512:ℤ))^2)⁻¹ by
    rw [sq,← zpow_add₀ hp.ne',← zpow_neg];norm_num] at hi
  have hj := hh.add hi (l:=-900) (by decide) (by decide)
  have hc := (he.sq.add (ha.sq.mul hj) (l:=m+m) (by omega) (by omega)).le
  rw [zpow_add₀ hp.ne',← sq] at hc
  refine Quart.shield h hs (by positivity) hm' (by positivity : 0 < t^(512:ℤ))
    (by positivity) hm hb hu ?_
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ w^4)).trans_eq (by ring))

end Residual
end Critical.Trajectory.FirstContact.Outer
