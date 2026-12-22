import Critical.TangentThirdPatchGood

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3RegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3RegularTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Ordinary (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (T : Ω → Tape (j+1)) (Λ : Ω → ℝ)
    (π : Tape (j+1) → Tape j) (s γ w t R : ℝ) : Prop where
  marked : Stain φ W i T Λ π s γ
  small : Quiet P (source φ W i s γ) (R*w/4) (t^(-44:ℤ)) (t^(-8200:ℤ))


variable (h : ThirdSite P S Λ y t w D L κ R c)
  (hf : Ordinary φ W i S Λ π y.S γ w t R) (hg : Ordinary ψ W i S Λ π' y.S γ w t R)
  (hh : Clean φ W i y γ c w t R)
local notation "small₀" => t^(-44:ℤ)
local notation "cost₀" => t^(1024:ℤ)

include h hg in
theorem ThirdSite.operators :
    Typical P t (-8200) (fun z =>
      Operators ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
        (liftOp y z) (normalized y) (1/δ) cost₀ small₀) := by
  have ht := h.setup.arrange.big
  have hl := (pure_rate (n:=-44) ht)
  refine (typical_bulk h.setup.arrange.bulk ht).mono fun z hz => ?_
  exact coefficients hl.nn (by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ hl.unit (by decide : (-44:ℤ) ≤ 0))
    (pure_rate ht).nn ((h.small.bound z).trans (zpow_le_zpow_right₀ hl.unit (by decide)))
    ((source_norm hg.marked.major z).trans hz) h.setup.norm h.mass

include h hf hg hh in
theorem ThirdSite.ready (hu : Probe w x u) :
    Typical P t (-8198) (fun z =>
      Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
        (liftOp y z) u small₀ cost₀ y.S (R*w/4) x) := by
  have ht := h.setup.arrange.big
  have hw := h.setup.arrange.lower
  have hr := mul_le_mul_of_nonneg_right (h.setup.span.trans h.distant) hw.le
  refine ((hh x).pair ((typical_quiet hf.small ht x).pair
    (typical_quiet hg.small ht x))).mono ?_
  rintro z ⟨ha,hb,hc⟩
  refine ⟨y.positive.le,by rw [h.setup.time]; exact hu.size,
    hu.inside.mono (by linarith only [hw,hr]),?_,hb,hc,h.tail hu⟩
  intro v hv
  rw [ContinuousLinearMap.smul_apply,ha v hv,smul_sub]
  rfl

include h hf hg hh in
theorem ThirdSite.good (hu : Probe w x u) (hv : Probe w x' v) :
    Routine P t (fun z =>
      Operators ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
        (liftOp y z) (normalized y) (1/δ) cost₀ small₀ ∧
      Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
        (liftOp y z) u small₀ cost₀ y.S (R*w/4) x ∧
      Ready ((bare₀) z) (drift y c) (ξ₀ z) (η₀ z)
        (liftOp y z) v small₀ cost₀ y.S (R*w/4) x') :=
  ((h.operators (π':=π') hg).pair
    ((h.ready hf hg hh hu).pair (h.ready hf hg hh hv))).routine (by decide)

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
