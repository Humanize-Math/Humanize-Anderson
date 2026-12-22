import Critical.TangentThirdBoundary

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ConeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ConeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

open Shield.Method.Vary.Gauge.Shot (liftOp)
open Born
variable {δ γ c : ℝ} (y : Contact Ω δ)
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "bare₀" => fun z => ((y.S:ℂ) • y.bare z : Op)
local notation "ξ₀" => source φ W i y.S γ
local notation "η₀" => source ψ W i y.S γ
local notation "K₀" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ
local notation "T₀" => freeNoise ψ W i γ

open Touch Shield.Method Shield.Method.Paths Start
variable {j : ℕ} {S : Ω → Tape (j+1)} {π π' : Tape (j+1) → Tape j}
  {p : Seed.Cover w} {y φ ψ W i} {U V Q : Ω → Op}

theorem Weak.field (h : Weak y t c) (ht : 2 ≤ t) (z : Ω) :
    Scale t 21 (y.S*‖y.field z‖) := by
  have hb : Scale t 10 (y.S*‖y.bare z‖) :=
    ⟨ht,mul_nonneg y.positive.le (norm_nonneg _),by rw [Contact.bare,norm_neg];exact h.bound z⟩
  have hl : Scale t 10 ‖liftOp y z‖ := ⟨ht,norm_nonneg _,h.lift z⟩
  refine (hb.add (hb.mul hl) (by decide : (10:ℤ)<21) (by decide)).shrink
    (mul_nonneg y.positive.le (norm_nonneg _)) ?_
  rw [Slope.field_action,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_mul_le _ _))) y.positive.le

theorem maskPrice_budget (h : Scale t 300 B) (hc : Scale t 1 C) :
    Scale t 900 (maskPrice (t^(22:ℤ)) B C) := by
  have hu : Scale t 1 2 := Scale.fixed h.big zero_le_two h.big
  exact (hc.mul (pure_rate (n:=22) h.big).sq).add
    ((hu.mul h).mul (hc.mul h)) (by decide) (by decide)

theorem ThirdSite.angle_surface {J : Op} (h : ThirdSite P S Λ y t w D L κ R c)
    (hj : Stencil y J w C) (hc : C ≤ t) :
    Surface P S Λ (angle y J) t w D (κ/2) 80 900 := by
  have ht := h.setup
  have hw := ht.arrange.lower
  have ha := y.positive
  have hm := ht.arrange.big
  have hs : Scale t 1 C := Scale.fixed hm hj.cost hc
  have hv := h.small.field hm
  obtain ⟨M,B,hB,hb,he⟩ := h.backLift
  have hu (z) {x f} (hf : Probe w x f) : ‖y.field z f‖ ≤ t^(22:ℤ) := by
    refine ((y.field z).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hf.size
      (norm_nonneg _)).trans ?_)
    rw [← ht.time,show ‖y.field z‖*(16*y.S) = 16*(y.S*‖y.field z‖) by ring]
    exact (ht.fixed.mul (hv z)).le
  have hh := hj.localized (P:=P) ht.time ht.arrange.rate hu (back_meas.comp ht.meas) hb he
  have hd : Stable P S (angle y J) t w D (κ/2) 900 :=
    ⟨_,maskPrice_budget hB hs,hh.pull back_ok⟩
  refine hd.surface ht.large (angle_meas y J) ?_
  intro z
  have hl : Scale t 10 ‖liftOp y z‖ := ⟨hm,norm_nonneg _,h.small.lift z⟩
  have hf := ((hl.mul hs).mul (hv z)).widen (by decide : (10:ℤ)+1+21 ≤ 79)
  rw [← ht.time]
  unfold angle
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hj.bound (norm_nonneg _))) (norm_nonneg _))) ha.le).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact le_trans (by ring_nf;exact le_rfl) (hf.le.trans (le_mul_of_one_le_right
    (hf.nn.trans hf.le) (one_le_pow₀ (ht.arrange.bulk.one z))))

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
