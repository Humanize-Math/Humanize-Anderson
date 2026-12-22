import Critical.TangentThirdCone

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3AngleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3AngleTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def angularFee (b C : ℝ) := firstFee b * (C*(32+secondFee b))

theorem angular_nn (hb : 0 ≤ b) (hc : 0 ≤ C) : 0 ≤ angularFee b C := by
  unfold angularFee secondFee firstFee; positivity

theorem point_angle {z : Ω} {J : Op} (hj : ‖J‖ ≤ C)
    (h : Operators ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
      (liftOp y z) (normalized y) (1/δ) d q)
    (hf : Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z) (liftOp y z) u q d y.S R x)
    (hg : Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z) (liftOp y z) v q d y.S R x') :
    ‖slab (angle y J) u v z‖ ≤ y.S*(q^2*angularFee (1/δ) C) := by
  have hc := (norm_nonneg _).trans hj
  have hs := y.positive
  have hb := h.bound
  have hq := h.small
  have he : ‖(y.S:ℂ) • y.field z v‖ ≤ y.S*(32+secondFee (1/δ))*q := by
    have hu := interact h hg h.actual (fun _ hv => hg.direct h hv)
    rw [Slope.field_action,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,smul_add]
    refine (norm_add_le _ _).trans ((add_le_add (hg.actual h) hu).trans ?_)
    have hd : 0 ≤ secondFee (1/δ) := by unfold secondFee firstFee;positivity
    have hh := mul_le_mul_of_nonneg_left ((sq q).le.trans (mul_le_of_le_one_left hq h.cutoff))
      (mul_nonneg hs.le hd)
    linarith only [hh]
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le] at he
  rw [angle_apply]
  have hv := (J.le_of_opNorm_le hj (y.field z v)).trans
    (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
      (he.trans_eq (by ring : y.S*(32+secondFee (1/δ))*q = y.S*((32+secondFee (1/δ))*q))) hs) hc)
  exact (small_inner (lift h hf) hv).trans_eq (by unfold angularFee; ring)

theorem ThirdSite.angular {J : Op}
    (h : ThirdSite P S Λ y t w D L κ R c)
    (hf : Ordinary φ W i S Λ π y.S γ w t R)
    (hh : Clean φ W i y γ c w t R)
    (hj : Stencil y J w C) (hc : C ≤ t)
    (hp : angularFee (1/δ) C ≤ t)
    (he : t^(1000:ℤ)*Real.exp (-((κ/2)/264)*L) ≤ t^(-300:ℤ))
    (p : Seed.Cover w) : Pieces P S p (angle y J) (t^(-84:ℤ)) L (κ/2) := by
  have ht := h.setup.arrange
  have hu : Arrange P S Λ t w D L (κ/2) := ⟨ht.big,ht.lower,ht.upper,
    half_pos ht.rate,ht.distance,ht.span,he,ht.independent,ht.bulk⟩
  have hr := ((pure_rate (n:=-44) ht.big).sq.times _ (angular_nn
    (div_nonneg zero_le_one y.pos.le) hj.cost) hp).widen (by decide : (-44:ℤ)+ -44+1 ≤ -84-1)
  rw [mul_comm (angularFee (1/δ) C)] at hr
  refine hu.pieces p (h.angle_surface hj hc) (by decide) (by decide) hr (by decide) ?_
  intro x x' f g h₁ h₂
  rw [← h.setup.time]
  exact (h.good hf hf hh h₁ h₂).mono fun _ hz =>
    point_angle hj.bound hz.1 hz.2.1 hz.2.2

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
