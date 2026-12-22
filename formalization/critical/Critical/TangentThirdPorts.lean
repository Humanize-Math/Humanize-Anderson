import Critical.TangentThirdStable

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3PortsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3PortsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Tuning (P : ProbabilityMeasure Ω) (T : Ω → Tape (j+1)) (Λ : Ω → ℝ)
    (y : Contact Ω δ) (t w D L κ : ℝ) : Prop where
  arrange : Arrange P T Λ t w D L κ
  meas : Measurable T
  time : y.S=w^2
  large : 256 ≤ t
  span : 8 ≤ D
  norm : ‖normalized y‖ ≤ 1
  decay : ∃ C, Scale t 1 C ∧ Rapid (y.a.shortGreen y.s) w C κ

structure Stain (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
    (T : Ω → Tape (j+1)) (Λ : Ω → ℝ)
    (π : Tape (j+1) → Tape j) (s γ : ℝ) : Prop where
  axis : Coordinate π
  raw : ∀ z, π (T z) 0 = φ.sample W i.ε z
  major : ∀ z, s*‖freeNoise φ W i γ z‖ ≤ Λ z

variable (h : Tuning P S Λ y t w D L κ)
  (hf : Stain φ W i S Λ π y.S γ) (hg : Stain ψ W i S Λ π' y.S γ)

include h

theorem Tuning.term {M₁ M₂ : Tape (j+1) → Op}
    (hu : Port S Λ M₁ w B D κ) (hv : Port S (fun z => Λ z^2) M₂ w C D κ)
    (hb : Scale t 400 B) (hc : Scale t 400 C)
    (hh : ∀ f g z, slab U f g z = couple w M₁ M₂ f g (S z)) :
    Stable P S U t w D κ 899 :=
  stable_of_ports hu hv h.arrange.bulk.nonneg (fun _ => sq_nonneg _) (fun _ => by ring)
    h.arrange.bulk h.arrange.rate h.meas (by linarith only [h.large]) hb hc hh

theorem Tuning.fixed : Scale t 1 16 :=
  Scale.fixed h.arrange.big (by norm_num) (by linarith only [h.large])

include hf in
theorem Tuning.first :
    Stable P S F₀ t w D κ 899 := by
  have hh := Port.one (κ:=κ) S h.arrange.bulk.one h.arrange.lower h.span
  refine h.term hh (hh.push (stain_leaf hf.axis hf.raw hf.major))
    (h.fixed.widen (by decide)) ((h.fixed.times 3 (by norm_num)
      (by linarith only [h.large])).widen (by decide)) ?_
  intro f g z
  simp only [slab,couple,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    stain_eq (hf.raw z),source,ContinuousLinearMap.smul_apply,cancel_right h.arrange.lower h.time]

include hf hg in
theorem Tuning.reach :
    Stable P S (reached T₀ F₀ K₀) t w D κ 899 := by
  obtain ⟨C,hC,hr⟩ := h.decay
  have hh := Port.one (κ:=κ) S h.arrange.bulk.one h.arrange.lower h.span
  have hu := surge_port hf.axis hf.raw hf.major h.arrange.lower h.time h.span hC.nn hr h.norm
  have hv := (h.fixed.mul ((Scale.one h.arrange.big).add hC (l:=2)
    (by decide) (by decide))).times 3 (by norm_num) (by linarith only [h.large])
  refine h.term hh (hu.push (stain_leaf hg.axis hg.raw hg.major))
    (h.fixed.widen (by decide)) (hv.widen (by decide)) ?_
  intro f g z
  simp only [slab,couple,reached,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    stain_eq (hg.raw z),surge_eq (hf.raw z),source,ContinuousLinearMap.smul_apply,
    cancel_right h.arrange.lower h.time,wave]

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
