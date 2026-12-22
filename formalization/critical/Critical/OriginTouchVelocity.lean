import Critical.OriginTouchFlow

import Critical.OriginTouchFormula

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchVelocityTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 650000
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

open Shield.RollingNoise Shield.RollingNoise.Six RealAxis.HeatSymbol

def massAt (S c a h : ℝ) := massDrift (c+h*a/S)

def massDot (S a : ℝ) : Op := ((a/S:ℝ):ℂ) • 1

theorem mass_step {h : ℝ} (hh : h ≠ 0) (S c a : ℝ) :
    h⁻¹ • (massAt S c a h - massDrift c) = massDot S a := by
  rw [massAt,massDot,massDrift,massDrift,real_scale,← sub_smul,← mul_smul,
    ← Complex.ofReal_sub,← Complex.ofReal_mul]
  congr 2
  rw [show (c+h*a/S-1)-(c-1) = h*(a/S) by ring,inv_mul_cancel_left₀ hh]

def diagonal (T : Op) := ⟪unitVector,T unitVector⟫_ℂ

def slope (γ c a b h : ℝ) (z : Ω) :=
  diagonal (polynomialStep (y.a.shortGreen y.s)
    (freeNoise φ W i γ z) (freshAt φ W i γ b h z)
    (massDrift c) (massAt y.S c a h) (movingStep φ W i γ b h z) (massDot y.S a))

def derivative (d : JetSplit φ) (γ c a b : ℝ) (z : Ω) :=
  diagonal (polynomialStep (y.a.shortGreen y.s)
    (freeNoise φ W i γ z) (freeNoise φ W i γ z)
    (massDrift c) (massDrift c) (drag φ W i d γ b z) (massDot y.S a))

variable {Q : KineticMatrix}

theorem field_change {h : ℝ} (hQ : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hQ)
    (he : (i.ε*l)^2=y.S) (hr : 0 < r)
    (hh : regular i r γ b h) (hg : 0 < γ) (c a : ℝ) (z : Ω) :
    let F := Tangent.Origin.field W φ hQ i.ε l c γ a b
    (h⁻¹:ℂ)*(F h z-F 0 z) = slope φ W i y γ c a b h z := by
  let j := Tangent.Origin.slide i.ε h
  have hj : j.ε = i.ε*Real.exp (-h) := by
    have hu : i.ε*Real.exp (-h) ∈ Set.Ioo 0 1 := ⟨hr.trans hh.2.1.1,hh.2.1.2⟩
    rw [show j=Tangent.Origin.slide i.ε h from rfl,Tangent.Origin.slide,dif_pos hu]
  have hk : Shield.Alarm.Mass.green (matrixHeat Q hQ) y.S = y.a.shortGreen y.s := by
    rw [← hy,Shield.Alarm.Mass.green,Contact.S,time,Real.sqrt_sq (Real.exp_pos _).le,
      Real.log_exp,neg_neg]
  have h₀ := poly_probe φ W i 0 hQ y.positive γ c z
  have h₁ := poly_probe φ W j 0 hQ y.positive (moved γ b h) (c+h*a/y.S) z
  dsimp only at h₀ h₁
  rw [hk] at h₀
  rw [hk,show (moved γ b h)^2=γ^2+h*b from Real.sq_sqrt hh.2.2.le,
    show freeNoise φ W j (moved γ b h) z = freshAt φ W i γ b h z by
      unfold freeNoise freshAt;rw [hj]] at h₁
  unfold moved at h₁
  dsimp only
  rw [Tangent.Origin.read_field W φ i y hQ rfl he hg,Tangent.Origin.field,Tangent.Origin.wave,he,
    ← h₀,← h₁,slope,← exact_step φ W i hg hh.1 hh.2.2,← mass_step hh.1 y.S c a,
    step_eq,diagonal,real_scale,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,inner_smul_right,inner_sub_right,Complex.ofReal_inv]
  rfl

theorem derivative_limit {Z : Ω → Surface r} (d : JetSplit φ)
    (hc : Coupled φ W Z) (hr : 0 < r) (hi : r < i.ε) (hg : 0 < γ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] 0)) (hh : ∀ n, regular i r γ b (t n))
    (c a : ℝ) :
    ∀ᵐ z ∂μ, Tendsto (fun n => slope φ W i y γ c a b (t n) z) atTop
      (𝓝 (derivative φ W i y d γ c a b z)) := by
  have hu : Continuous (massAt y.S c a) := by unfold massAt massDrift;fun_prop
  have hv := (hu.tendsto 0).comp (ht.mono_right nhdsWithin_le_nhds)
  rw [show massAt y.S c a 0 = massDrift c by simp [massAt]] at hv
  have hd : Continuous diagonal := by unfold diagonal;fun_prop
  filter_upwards [drag_limit φ W i d hc hr hi hg ht hh] with z hz
  have hx := hz.1.prodMk_nhds (hv.prodMk_nhds (hz.2.prodMk_nhds
    (tendsto_const_nhds (x:=massDot y.S a))))
  let M := (freeNoise φ W i γ z,massDrift c,drag φ W i d γ b z,massDot y.S a)
  have h₀ := (step_continuous (y.a.shortGreen y.s) (freeNoise φ W i γ z) (massDrift c)).tendsto M
  have h₁ := h₀.comp hx
  exact (hd.tendsto _).comp h₁
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

