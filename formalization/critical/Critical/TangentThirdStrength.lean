import Critical.TangentThirdPhysical

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3StrengthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3StrengthTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Weak (y : Contact Ω δ) (t c : ℝ) : Prop where
  bound : ∀ z, y.S*‖y.b.V z‖ ≤ t^(10:ℤ)
  lift : ∀ z, ‖liftOp y z‖ ≤ t^(10:ℤ)
  scalar : y.S*|c-1| ≤ 1

variable (h : Tuning P S Λ y t w D L κ)
  (hg : Stain ψ W i S Λ π' y.S γ) (hw : Weak y t c)

include h hw

theorem Tuning.value_surface (hh : Stable P S y.field t w D κ 899) :
    Surface P S Λ (plusMass y c) t w D κ 80 900 := by
  refine (h.physical hh hw.scalar).surface h.large ?_ ?_
  · intro f g
    exact (innerSL ℂ f).measurable.comp
      ((y.field_meas g).add (measurable_const (a:=massDrift c g)))
  intro z
  have ht := h.arrange.big
  have hb : Scale t 10 (y.S*‖y.bare z‖) :=
    ⟨ht,mul_nonneg y.positive.le (norm_nonneg _),by rw [Contact.bare,norm_neg];exact hw.bound z⟩
  have hl : Scale t 10 ‖liftOp y z‖ := ⟨ht,norm_nonneg _,hw.lift z⟩
  have hz := y.positive
  have hm : Scale t 0 (y.S*‖massDrift c‖) := by
    refine ⟨ht,by positivity,?_⟩
    rw [zpow_zero]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hz.le) hw.scalar
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro u
    rw [massDrift,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hc := (hb.add (hb.mul hl) (l:=21) (by decide) (by decide)).add hm
    (l:=79) (by decide) (by decide)
  rw [← h.time,plusMass,Slope.field_action]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) hz.le).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_mul_le _ _) hz.le)) le_rfl).trans ?_
  rw [← mul_assoc y.S ‖y.bare z‖]
  exact hc.le.trans (le_mul_of_one_le_right (hc.nn.trans hc.le)
    (one_le_pow₀ (h.arrange.bulk.one z)))

include hg in
theorem Tuning.switched_surface {M : Tape j → Op}
    (hu : Beam M w B D κ) (hb : Scale t 300 B)
    (he : ∀ z, M (back (S z)) = liftOp y z) :
    Surface P S Λ (switched y ψ W i γ) t w D κ 80 900 := by
  refine (h.response hg hu hb he).surface h.large ?_ ?_
  · intro f g
    rw [show slab (switched y ψ W i γ) f g = core W i y ψ γ f g from
      funext (fun z => switched_apply y ψ W i z γ)]
    exact measured_core ψ W i y γ f g
  intro z
  let V := 1+liftOp y z
  have hn := h.arrange.bulk.one z
  have hp := y.positive
  have hl : Scale t 10 ‖liftOp y z‖ := ⟨h.arrange.big,norm_nonneg _,hw.lift z⟩
  have hc : Scale t 11 ‖V‖ :=
    ((Scale.one h.arrange.big).add hl (by decide : (0:ℤ)<11) (by decide)).shrink
      (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (show ‖(1:Op)‖ ≤ 1 by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro u
        simp) le_rfl))
  rw [← h.time]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le (V.adjoint * T₀ z) V).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) hp.le).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hd := hc.sq.widen (by decide : (11:ℤ)+11 ≤ 79)
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul hd.le ((hg.major z).trans (le_self_pow₀ hn (by decide)))
      (by positivity) (hd.nn.trans hd.le))

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
