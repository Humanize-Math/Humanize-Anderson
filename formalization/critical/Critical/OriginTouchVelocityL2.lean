import Critical.OriginTouchNorm

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchVelocityL2Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchVelocityL2Top : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise Shield.RollingNoise.Six

theorem slope_measurable (γ c a b h : ℝ) :
    Measurable (slope φ W i y γ c a b h) := by
  let k := y.a.shortGreen y.s
  let F (p : FieldSample × FieldSample) := diagonal
    (polynomialStep k ((γ:ℂ) • torusMultiplicationCLM p.1)
      ((moved γ b h:ℂ) • torusMultiplicationCLM p.2)
      (massDrift c) (massAt y.S c a h)
      ((proposed γ b h:ℂ) • torusMultiplicationCLM p.1 +
        (moved γ b h:ℂ) • torusMultiplicationCLM (h⁻¹ • (p.2-p.1)))
      (massDot y.S a))
  have hc : Continuous F := by unfold F diagonal polynomialStep;fun_prop
  have he : slope φ W i y γ c a b h = F ∘ (fun z =>
      (φ.sample W i.ε z, φ.sample W (i.ε*Real.exp (-h)) z)) := by
    funext z
    unfold slope F Function.comp freeNoise movingStep quotient freshAt
    rfl
  rw [he]
  exact hc.measurable.comp ((φ.measurable_sample W i.ε).prodMk
    (φ.measurable_sample W (i.ε*Real.exp (-h))))

theorem Bulk.fourth (h : Bulk P Λ A) (hm : Measurable X)
    (hb : ∀ z, ‖X z‖ ≤ B*Λ z^3) :
    Modulation.Energy P (fun z => ‖X z‖^2) (B^2*A^12) := by
  have hh := h.sixth.scale (sq_nonneg B)
  have he (z) : (‖X z‖^2)^2 ≤ (B^2*Λ z^6)^2 := by
    refine pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) (hb z) 2).trans_eq ?_) 2
    rw [mul_pow,← pow_mul]
  have hi : Integrable (fun z => (‖X z‖^2)^2) μ := hh.int.mono'
    ((hm.norm.pow_const _).pow_const _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact he z)
  exact ⟨hh.pos,fun _ => sq_nonneg _,hm.norm.pow_const _,hi,(integral_mono hi hh.int he).trans hh.bound⟩

theorem slope_L2 {Z : Ω → Surface r} (d : JetSplit φ)
    (hc : Coupled φ W Z) (hr : 0 < r) (hi : r < i.ε) (hg : 0 < γ)
    (hL : 1 ≤ i.length) (hL' : 16416 ≤ Real.exp i.length)
    (hφ : i.ε * (2*(φ.radius+3)) < 1)
    (hd : RMS P (derivative φ W i y d γ c a b) B) (ha : 0 < A) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0,
    RMS P (fun z => slope φ W i y γ c a b h z - derivative φ W i y d γ c a b z) A := by
  obtain ⟨V,-,hv⟩ := slope_size φ W i y hg c a b
  obtain ⟨J,-,hj⟩ := secant_envelope φ W i hr hi hL hL' hφ
  refine square_limit (C:=V^2*J^12) (good:=regular i r γ b) hd ha ?_
    (fun _ ht hh => derivative_limit φ W i y d hc hr hi hg ht hh c a)
  filter_upwards [regular_eventually i hi hg b,hv,hj] with h hh hV hJ
  obtain ⟨Λ,hb,hx,hy⟩ := hJ
  have hm := slope_measurable φ W i y γ c a b h
  exact ⟨hh,hm,hb.fourth hm (fun z => hV z _ (hb.one z) (hx z) (hy z))⟩
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

