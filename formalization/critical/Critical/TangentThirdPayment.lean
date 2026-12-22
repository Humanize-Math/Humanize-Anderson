import Critical.TangentThirdRegular

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3PaymentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3PaymentTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable (h : ThirdSite P S Λ y t w D L κ R c)
  (hf : Ordinary φ W i S Λ π y.S γ w t R) (hg : Ordinary ψ W i S Λ π' y.S γ w t R)
  (hh : Clean φ W i y γ c w t R)
local notation "small₀" => t^(-44:ℤ)
local notation "cost₀" => t^(1024:ℤ)

local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1

theorem finite_surface {n m : ℤ} (hc : Surface P S Λ U t w D κ n m)
    (ht : Tuning P S Λ y t w D L κ) (p : Seed.Cover w) (a b : I) :
    InFourth P (note U a b) := by
  let B := w^2*t^n
  have he := ht.arrange.bulk.sixth.scale (sq_nonneg B)
  rw [decompose p]
  apply tiles_finite
  intro i j
  have hu := mode_probe ht.arrange.lower p i a
  have hv := mode_probe ht.arrange.lower p j b
  refine ⟨_,Quart.dom he (Real.sqrt_nonneg _) (hc.measured _ _)
    (Real.sq_sqrt he.pos).ge ?_⟩
  intro z
  refine (pow_le_pow_left₀ (norm_nonneg _) (hc.bound hu hv z) 2).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ht.arrange.bulk.one z) (by decide))
    (sq_nonneg _)

def minimum (b : ℝ) :=
  max (max (256+valueFee b) (valueThird b)) (max (256+signalFee b) (signalThird b))

include h hf hh

theorem ThirdSite.wiped (hp : minimum (1/δ) ≤ t) (p : Seed.Cover w) :
    Wipe P S p y.field F₀ K₀ (t^(-42:ℤ)) L κ := by
  have hd := y.pos
  have ht := h.setup
  obtain ⟨hx,hy⟩ := max_le_iff.mp (max_le_iff.mp hp).1
  have hu := ht.value_surface h.small h.stable
  have hv := ht.free_surface hf.marked
  have hq := (ht.direct_surface hf.marked hf.marked).1
  intro k l
  let b := ⟪e k,massDrift c (e l)⟫_ℂ
  refine ⟨b,?_⟩
  have hn : note y.field k l + (fun _ => b) = note (plusMass y c) k l := by
    ext1 z
    simp only [note,plusMass,Pi.add_apply,ContinuousLinearMap.add_apply,inner_add_right,b]
  rw [hn]
  refine ht.arrange.terms p hu hv hq ?_ hx ?_ hy ?_ k l
  · unfold valueFee firstFee; positivity
  · unfold valueThird thirdFee secondFee firstFee; positivity
  intro x x' u v h₁ h₂
  rw [← ht.time]
  exact (h.good hf hf hh h₁ h₂).mono fun _ hz =>
    point_value hz.1 hz.2.1 hz.2.2

include hg in
theorem ThirdSite.led (hp : minimum (1/δ) ≤ t) (p : Seed.Cover w) :
    Leads P S p (note (switched y ψ W i γ)) F₀ T₀ K₀ (t^(-42:ℤ)) L κ := by
  have hd := y.pos
  have ht := h.setup
  obtain ⟨hx,hy⟩ := max_le_iff.mp (max_le_iff.mp hp).2
  obtain ⟨M,C,hC,hb,he⟩ := h.backLift
  have hu := ht.switched_surface hg.marked h.small hb hC he
  have hv := ht.free_surface hg.marked
  obtain ⟨hn,hq⟩ := ht.direct_surface hf.marked hg.marked
  intro k l
  have h₀ : bridge T₀ F₀ K₀ k l + bridge F₀ T₀ K₀ k l =
      note (reached T₀ F₀ K₀ + reached F₀ T₀ K₀) k l := by
    ext1 z
    simp only [bridge,note,reached,Pi.add_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply,inner_add_right]
  rw [h₀]
  refine ⟨finite_surface hn ht p k l,ht.arrange.terms p hu hv hq ?_ hx ?_ hy ?_ k l⟩
  · unfold signalFee secondFee firstFee; positivity
  · unfold signalThird thirdFee secondFee firstFee; positivity
  intro x x' u v h₁ h₂
  rw [← ht.time]
  exact (h.good hf hg hh h₁ h₂).mono fun _ hz =>
    point_signal hz.1 hz.2.1 hz.2.2

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
