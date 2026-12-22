import Critical.TangentThirdClip

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ApartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ApartTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Tangent.Cubic (triple_swap triple_tail)

theorem triple_independent (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hi : IndepFun X (fun u => (Y u,Z u)) μ) : τ₃ μ X Y Z = 0 := by
  have hh {V : Ω → ℂ} (hv : Measurable V) (he : IndepFun X V μ) :
      avg μ (X*V) = avg μ X*avg μ V :=
    Shield.Alarm.Mass.independent_product hx hv he
  have h₁ := hh hy (hi.comp measurable_id measurable_fst)
  have h₂ := hh hz (hi.comp measurable_id measurable_snd)
  have h₃ := hh (V:=Y*Z) (hy.mul hz) (hi.comp measurable_id
    (measurable_fst.mul measurable_snd))
  rw [Tangent.Cubic.triple,mul_assoc X Y Z,h₁,h₂,h₃]
  ring

theorem Quart.transfer (hx : Quart P X A) (hy : Quart P Y B) (hz : Quart P Z C)
    (hf : Quart P F (2*A)) (hg : Quart P G (2*B)) (hj : Quart P J (2*C))
    (h₁ : RMS P (X-F) (2*A*t)) (h₂ : RMS P (Y-G) (2*B*t)) (h₃ : RMS P (Z-J) (2*C*t))
    (hi : IndepFun F (fun u => (G u,J u)) μ) : ‖τ₃ μ X Y Z‖ ≤ 84*A*B*C*t := by
  have hu := hx.rms.triple_sub hf.rms hy hz
  have hv := hy.rms.triple_sub hg.rms hf hz
  have hw := hz.rms.triple_sub hj.rms hf hg
  rw [triple_swap μ Y F Z,triple_swap μ G F Z] at hv
  rw [triple_swap μ Z F G,triple_tail μ F Z G,
    triple_swap μ J F G,triple_tail μ F J G,
    triple_independent hf.meas hg.meas hj.meas hi,sub_zero] at hw
  rw [sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv,hw]
  exact (norm_add_le _ _).trans ((add_le_add (h₁.triple_bound hy hz)
    ((norm_add_le _ _).trans (add_le_add (h₂.triple_bound hf hz)
      (h₃.triple_bound hf hg)))).trans_eq (by ring))

/-- The patch approximations require only L² control. Truncation obtains
the fourth moments needed for the product while preserving independence. -/
theorem Quart.apart (hx : Quart P X A) (hy : Quart P Y B) (hz : Quart P Z C)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1)
    (h₁ : RMS P (X-F) (A*t^2)) (h₂ : RMS P (Y-G) (B*t^2)) (h₃ : RMS P (Z-J) (C*t^2))
    (hi : IndepFun F (fun u => (G u,J u)) μ) : ‖τ₃ μ X Y Z‖ ≤ 84*A*B*C*t := by
  have hf : Measurable F := by simpa only [Pi.sub_apply,sub_sub_cancel] using hx.meas.sub h₁.meas
  have hg : Measurable G := by simpa only [Pi.sub_apply,sub_sub_cancel] using hy.meas.sub h₂.meas
  have hj : Measurable J := by simpa only [Pi.sub_apply,sub_sub_cancel] using hz.meas.sub h₃.meas
  obtain ⟨hu,hu'⟩ := hx.shorten ha ht ht' hf h₁
  obtain ⟨hv,hv'⟩ := hy.shorten hb ht ht' hg h₂
  obtain ⟨hw,hw'⟩ := hz.shorten hc ht ht' hj h₃
  exact hx.transfer hy hz hu hv hw hu' hv' hw' (hi.comp (shrink_meas _) <|
    ((shrink_meas _).comp measurable_fst).prodMk ((shrink_meas _).comp measurable_snd))

end Residual
end Critical.Trajectory.FirstContact.Outer
