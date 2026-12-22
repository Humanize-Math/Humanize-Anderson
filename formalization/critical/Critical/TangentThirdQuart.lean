import Critical.TangentThirdRates

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3QuartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3QuartTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Quart (P : ProbabilityMeasure Ω) (X : Ω → ℂ) (A : ℝ) : Prop where
  lower : 0 ≤ A
  meas : Measurable X
  energy : Modulation.Energy P (fun z => ‖X z‖^2) (A^2)

theorem Quart.rms (h : Quart P X A) : RMS P X A := by
  have hc : Modulation.Energy P (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  have hh := h.energy.cross hc
  simp only [mul_one] at hh
  exact ⟨h.meas,h.lower,fun _ => norm_nonneg _,h.meas.norm,hh.1,hh.2⟩

theorem Quart.product (h : Quart P X A) (k : Quart P Y B) : RMS P (X*Y) (A*B) := by
  have hh := h.energy.cross k.energy
  have hm : Measurable (X*Y) := h.meas.mul k.meas
  refine ⟨hm,mul_nonneg h.lower k.lower,fun _ => norm_nonneg _,hm.norm,?_,?_⟩
  · simpa only [Pi.mul_apply,norm_mul,mul_pow] using hh.1
  · simpa only [Pi.mul_apply,norm_mul,mul_pow] using hh.2

theorem RMS.coupled (h : RMS P X A) (k : RMS P Y B) :
    Integrable (X*Y) μ ∧ ‖avg μ (X*Y)‖ ≤ A*B := by
  obtain ⟨hi,hb⟩ := h.energy.cross k.energy
  have hm : Measurable (X*Y) := h.meas.mul k.meas
  have he (z) : ‖(X*Y) z‖ ≤ ‖X z‖*‖Y z‖ := (norm_mul _ _).le
  exact ⟨hi.mono' hm.aestronglyMeasurable (.of_forall he),
    (norm_integral_le_of_norm_le hi (.of_forall he)).trans hb⟩

theorem RMS.triple_bound (h : RMS P X A) (k : Quart P Y B) (l : Quart P Z C) :
    ‖τ₃ μ X Y Z‖ ≤ 6*A*B*C := by
  have h₀ : ‖avg μ (X*Y*Z)‖ ≤ A*(B*C) := by
    rw [mul_assoc]
    exact (h.coupled (k.product l)).2
  have h₁ := (h.coupled k.rms).2
  have h₂ := (h.coupled l.rms).2
  have h₃ := (k.rms.coupled l.rms).2
  have hx : ‖avg μ X‖ ≤ A := h.average
  have hy : ‖avg μ Y‖ ≤ B := k.rms.average
  have hz : ‖avg μ Z‖ ≤ C := l.rms.average
  have hu {a b : ℂ} {u v : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ v) :
      ‖a*b‖ ≤ u*v := by
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have he : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  unfold Tangent.Cubic.triple
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add h₀ (hu h₁ hz))) (hu h₂ hy))) (hu h₃ hx)))
      (hu (hu (hu he hx) hy) hz)).trans_eq ?_)
  ring

theorem RMS.triple_sub (h : RMS P X A) (h' : RMS P F D)
    (k : Quart P Y B) (l : Quart P Z C) :
    τ₃ μ X Y Z - τ₃ μ F Y Z = τ₃ μ (X-F) Y Z := by
  have hev {x y : Ω → ℂ} (hx : Integrable x μ) (hy : Integrable y μ) :
      avg μ (x-y) = avg μ x-avg μ y := integral_sub hx hy
  have h₁ := (h.coupled (k.product l)).1
  have h₂ := (h'.coupled (k.product l)).1
  unfold Tangent.Cubic.triple
  simp only [sub_mul, mul_assoc X Y Z,mul_assoc F Y Z,
    hev h₁ h₂,hev h.int h'.int,hev (h.coupled k.rms).1 (h'.coupled k.rms).1,
    hev (h.coupled l.rms).1 (h'.coupled l.rms).1]
  ring

end Residual
end Critical.Trajectory.FirstContact.Outer
