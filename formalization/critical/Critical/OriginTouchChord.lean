import Critical.OriginTouchSecant

import Critical.OriginScaleJet

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchChordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchChordTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def moved (γ b h : ℝ) := Real.sqrt (γ^2+h*b)

def proposed (γ b h : ℝ) := b/(moved γ b h+γ)

def regular (r γ b h : ℝ) :=
  h ≠ 0 ∧ i.ε*Real.exp (-h) ∈ Set.Ioo r 1 ∧ 0 < γ^2+h*b

theorem regular_eventually (hi : r < i.ε) (hg : 0 < γ) (b : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, regular i r γ b h := by
  have ht : Tendsto (fun h => i.ε*Real.exp (-h)) (𝓝[≠] (0:ℝ)) (𝓝 i.ε) := by
    simpa only [neg_zero,Real.exp_zero,mul_one] using
      ((show Continuous (fun h : ℝ => i.ε*Real.exp (-h)) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hs : Tendsto (fun h => γ^2+h*b) (𝓝[≠] (0:ℝ)) (𝓝 (γ^2)) := by
    simpa only [zero_mul,add_zero] using
      ((show Continuous (fun h : ℝ => γ^2+h*b) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (isOpen_Ioo.mem_nhds ⟨hi,i.small⟩),
    hs.eventually (lt_mem_nhds (sq_pos_of_pos hg))] with x hx h₁ h₂
  exact ⟨hx,h₁,h₂⟩

theorem move_limit (hg : 0 < γ) (b : ℝ) :
    Tendsto (moved γ b) (𝓝 (0:ℝ)) (𝓝 γ) := by
  have h : Continuous (moved γ b) := by unfold moved;fun_prop
  simpa only [show moved γ b 0 = γ by simp [moved,Real.sqrt_sq hg.le]] using h.tendsto 0

theorem ratio_limit (hg : 0 < γ) (b : ℝ) :
    Tendsto (proposed γ b) (𝓝 (0:ℝ)) (𝓝 (b/(2*γ))) := by
  rw [two_mul]
  exact tendsto_const_nhds.div ((move_limit hg b).add_const _) (by positivity)

theorem scalar_step {h : ℝ} (hg : 0 < γ) (hh : h ≠ 0) (hp : 0 < γ^2+h*b) :
    h⁻¹*(moved γ b h-γ) = proposed γ b h := by
  have hx : 0 < moved γ b h := Real.sqrt_pos.mpr hp
  have hs : (moved γ b h)^2 = γ^2+h*b := Real.sq_sqrt hp.le
  rw [proposed,inv_mul_eq_div,div_eq_div_iff hh (by positivity)]
  linarith only [hs]

def freshAt (γ b h : ℝ) (z : Ω) : Op :=
  (moved γ b h:ℂ) • torusMultiplication (φ.sample W (i.ε*Real.exp (-h)) z)

def movingStep (γ b h : ℝ) (z : Ω) : Op :=
  (proposed γ b h:ℂ) • torusMultiplication (φ.sample W i.ε z) +
    (moved γ b h:ℂ) • torusMultiplication (quotient φ W i.ε h z)

theorem real_scale (c : ℝ) (T : Op) : c • T = (c:ℂ) • T := by
  rw [← one_smul ℂ T,← smul_assoc,Complex.real_smul,mul_one,one_smul]

theorem exact_step {h : ℝ} (hg : 0 < γ) (hh : h ≠ 0) (hp : 0 < γ^2+h*b) (z : Ω) :
    h⁻¹ • (freshAt φ W i γ b h z - freeNoise φ W i γ z) = movingStep φ W i γ b h z := by
  let X := φ.sample W i.ε z
  let Y := φ.sample W (i.ε*Real.exp (-h)) z
  have he : torusMultiplication (h⁻¹ • (Y-X)) =
      (h⁻¹:ℂ) • (torusMultiplication Y-torusMultiplication X) := by
    change torusMultiplicationCLM (h⁻¹ • (Y-X)) = _
    rw [← Complex.coe_smul h⁻¹ (Y-X),map_smul,map_sub,Complex.ofReal_inv]
    rfl
  unfold movingStep quotient freshAt freeNoise
  rw [← scalar_step hg hh hp,he,real_scale]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_inv,smul_sub,
    mul_smul,sub_smul]
  rw [smul_comm (moved γ b h:ℂ) (h:ℂ)⁻¹,smul_comm (moved γ b h:ℂ) (h:ℂ)⁻¹]
  abel
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

