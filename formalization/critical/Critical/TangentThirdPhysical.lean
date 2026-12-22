import Critical.TangentThirdPorts

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3PhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3PhysicalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem Stable.last (h : Stable P S U t w D κ 899) :
    Stable P S U t w D κ 900 := by
  obtain ⟨_,h₁,h₂⟩ := h
  exact ⟨_,h₁.widen (by decide),h₂⟩

variable (h : Tuning P S Λ y t w D L κ)
  (hf : Stain φ W i S Λ π y.S γ) (hg : Stain ψ W i S Λ π' y.S γ)

include h

theorem Tuning.physical (hh : Stable P S y.field t w D κ 899)
    (hc : y.S*|c-1| ≤ 1) :
    Stable P S (plusMass y c) t w D κ 900 := by
  have hw := h.arrange.lower
  have hp := Port.one (κ:=κ) S h.arrange.bulk.one hw h.span
  have hm := negative_mass (κ:=κ) S h.arrange.bulk.one hw h.span hc
  have he : Stable P S (fun _ => -massDrift c) t w D κ 899 := by
    refine h.term hp hm (h.fixed.widen (by decide))
      (by rw [mul_one];exact h.fixed.widen (by decide)) ?_
    intro u v z
    simp only [couple,slab,ContinuousLinearMap.one_apply,ContinuousLinearMap.neg_apply,
      drift,ContinuousLinearMap.smul_apply,← smul_neg,cancel_right hw h.time]
  obtain ⟨_,h₁,h₂⟩ := hh
  obtain ⟨_,h₃,h₄⟩ := he
  refine ⟨_,h₁.add h₃ (by decide) (by decide),h₂.diff h₄ ?_⟩
  intro u v z
  simp only [slab,plusMass,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    inner_add_right,inner_neg_right,sub_neg_eq_add]

include hg in
theorem Tuning.response {M : Tape j → Op}
    (hu : Beam M w B D κ) (hb : Scale t 300 B)
    (he : ∀ z, M (back (S z)) = liftOp y z) :
    Stable P S (switched y ψ W i γ) t w D κ 900 := by
  have hw := h.arrange.lower
  have hh := Port.one (κ:=κ) S h.arrange.bulk.one hw h.span
  have hv := hh.plus (of_beam hu h.arrange.bulk.one S)
  have hc := (h.fixed.add hb (l:=301) (by decide) (by decide))
  refine Stable.last (h.term hv (hv.push (stain_leaf hg.axis hg.raw hg.major))
    (hc.widen (by decide))
    ((hc.times 3 (by norm_num) (by linarith only [h.large])).widen (by decide)) ?_)
  intro f g z
  have ha (u : H) : u+liftOp y z u = state y z u := by rw [lift_eq,state,sub_eq_add_neg]
  simp only [switched_apply,core,couple,Function.comp_apply,he,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,ha,stain_eq (hg.raw z),
    source,ContinuousLinearMap.smul_apply,cancel_right hw h.time]

include hf hg in
theorem Tuning.both :
    Stable P S (reached T₀ F₀ K₀ + reached F₀ T₀ K₀) t w D κ 900 :=
  (h.reach hf hg).add (h.reach hg hf) (by decide) (by decide)

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
