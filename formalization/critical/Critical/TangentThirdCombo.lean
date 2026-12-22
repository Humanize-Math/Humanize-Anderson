import Critical.TangentThirdBlend

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ComboFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ComboTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.RollingNoise.Six
open Tangent.Cubic (Price)
local notation "I" => PAM4D.Grid 4

structure Contribution (P : ProbabilityMeasure Ω) (y : Contact Ω δ)
    (F Q X : Ω → Op) (C : ℝ) : Prop where
  bound : ∀ i j, InFourth P (note y.field i j)
  linear : ∀ i j, InFourth P (note X i j)
  primary : Insertable P (y.a.shortGreen y.s) F F
  mixed : Insertable P (y.a.shortGreen y.s) F Q
  price : Price y.S C (deviation P X y F Q)

theorem ThirdSite.contribution (h : ThirdSite P S Λ y t w D L κ R c)
    (hf : Ordinary φ W i S Λ π y.S γ w t R)
    (hg : Ordinary ψ W i S Λ π' y.S γ w t R)
    (hh : Clean φ W i y γ c w t R) (ha : minimum (1/δ) ≤ t) (hγ : 0 < γ)
    (hb : 18*tree L κ*(t^(-42:ℤ))^5 ≤ B) :
    Contribution P y F₀ T₀ (switched y ψ W i γ) B := by
  obtain ⟨p⟩ := Seed.cover h.setup.arrange.lower
  have hw := h.wiped hf hh ha p
  have hd := h.led hf hg hh ha p
  exact ⟨hw.finite,fun i j => (hd i j).2.full.finite,hw.self_insertable,
    hd.insertable,(h.deviation hf hg hh ha hγ).weaken hb⟩

theorem Contribution.completed (h : Contribution P y U V Q C)
    (h₁ : Price y.S A (WickLeading P K₀ U V)) :
    Price y.S (C+A) (assembled P y.field (note Q)) := by
  have h₂ := h.price.add h₁
  rwa [deviation,sub_add_cancel] at h₂

theorem Contribution.combo {X₁ X₂ Y₁ Y₂ : Ω → Op}
    (h : Contribution P y U X₁ Y₁ A) (h' : Contribution P y U X₂ Y₂ B) (a b : ℝ) :
    Price y.S (|a| * A+|b| * B) (deviation P (a • Y₁ - b • Y₂) y U (a • X₁ - b • X₂)) := by
  have hh : note (a • Y₁ - b • Y₂) = a • note Y₁ - b • note Y₂ :=
    funext fun i => funext (note_mix a b Y₁ Y₂ i)
  have he := (h.price.scale a).add (h'.price.scale (-b))
  rw [abs_neg,neg_smul] at he
  rw [deviation,hh,assembled_mix h.bound h.linear h'.linear,leading_mix h.primary
    h.mixed h'.mixed,sub_sub_sub_comm,← smul_sub,← smul_sub,sub_eq_add_neg]
  exact he

def switchedLength (y : Contact Ω δ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (d : JetSplit φ) (γ : ℝ) :=
  d.a • switched y d.up W i γ - d.b • switched y d.down W i γ

theorem length_price (d : JetSplit φ)
    (h₁ : Contribution P y F₀ (freeNoise d.up W i γ) (switched y d.up W i γ) A)
    (h₂ : Contribution P y F₀ (freeNoise d.down W i γ) (switched y d.down W i γ) A)
    (hg : 0 < γ) (he : i.ε^2/y.S ≤ 4/t^2) :
    Price y.S (|d.a| * A+|d.b| * A + 96*logCost d*(γ^4/t^2))
      (assembled P y.field (note (switchedLength y W i d γ))) := by
  have hh := h₁.combo h₂ d.a d.b
  have hl : logSource W i d γ =
      d.a • freeNoise d.up W i γ - d.b • freeNoise d.down W i γ := by
    funext z
    simp only [logSource,Complex.coe_smul,Pi.sub_apply,Pi.smul_apply]
  rw [← hl] at hh
  have h := hh.add (leading_length W i y d hg he)
  rwa [deviation,sub_add_cancel] at h

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
