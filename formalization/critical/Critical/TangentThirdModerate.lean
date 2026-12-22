import Critical.TangentThirdQuiet

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3ModerateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3ModerateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

theorem quiet_power (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ b : ℝ, Scale t 106 b →
      b^4*(1026*Real.exp (-(t^2))) ≤ t^(-(n:ℤ)) := by
  let k := 106*4+n
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) 1 zero_lt_one).const_mul
    (1026:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with t h
  intro b hb
  have hp := hb.pos
  have hh : b ≤ t^106 := by simpa using hb.le
  have hc : Real.exp (-(t^2)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_self_pow₀ hb.unit (by decide)))
  change 1026*(t^(k:ℝ)*Real.exp (-1*t)) ≤ 1 at h
  rw [Real.rpow_natCast,neg_one_mul,show k=106*4+n by rfl,pow_add,pow_mul] at h
  rw [zpow_neg,zpow_natCast,← one_div,le_div_iff₀ (by positivity)]
  have he := hb.nn
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ he hh 4)
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 1026)) (by positivity)
      (by positivity)) (pow_nonneg hp.le n)).trans (le_trans (le_of_eq (by ring)) h)

theorem moderate (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {i : Cutoff}, i.ε * (2*(φ.radius+3)) < 1 →
      ∀ {w g L : ℝ}, 0 < w → 0 < g → Scale t 3 (w^2/i.ε^2) →
      Scale t (-49) g → Scale t 101 L →
      Quiet P (source φ W i (w^2) g) (L*w/4) (t^(-44:ℤ)) (t^(-(n:ℤ))) := by
  obtain ⟨C,hC,h⟩ := local_noise φ W
  filter_upwards [eventually_ge_atTop (66*C),quiet_power n] with t h₁ h₂
  intro i hi w g L hw hg hs hq hl x
  have he := i.positive
  have ht := hs.pos
  have hl' := hl.nn
  obtain ⟨E,hE,hp,hb⟩ := h hi hw hg hs.unit (by positivity : 0 ≤ L*w/4) x
  have h₃ : Scale t 2 (w/i.ε) := by
    have hh := hs.root (by decide : (3:ℤ) ≤ 2+2)
    rwa [← div_pow,Real.sqrt_sq (by positivity)] at hh
  have h₄ := (hl.mul h₃).times 2 (by norm_num) hs.big
  have h₅ := h₄.add (Scale.fixed hs.big (by norm_num : (0:ℝ) ≤ 2) hs.big)
    (by decide : (101:ℤ)+2+1 < 106) (by decide)
  have h₆ := (((hs.mul hq).mul (Scale.fixed hs.big ht.le le_rfl)).times (66*C)
    (by positivity) h₁).le
  refine ⟨E,hE,hp.trans (h₂ _ (h₅.shrink (by positivity) ?_)),?_⟩
  · rw [show 2*(L*w/4)/i.ε = L*(w/i.ε)/2 by ring]
    linarith only [show 0 ≤ L*(w/i.ε) by positivity]
  intro z hz f hf
  exact (hb z hz hf).trans (mul_le_mul_of_nonneg_right
    (le_trans (le_of_eq (by ring)) h₆) (norm_nonneg _))

end Residual
end Critical.Trajectory.FirstContact.Outer
