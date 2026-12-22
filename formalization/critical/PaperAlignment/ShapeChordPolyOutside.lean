import Critical.OriginTouchOutside
import PaperAlignment.ShapeChordPolyDiff

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance chordPolyOutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance chordPolyOutsideTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.RollingNoise.Six

theorem shape_outside {E : Set Ω} {Λ' : Ω → ℝ}
    (h : Bulk P Λ A) (k : Bulk P Λ' A)
    (hu : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (hw : ∀ z, y.S*‖freeNoise ψ W i γ z‖ ≤ Λ' z)
    (hs : Real.exp (-(4*A)) ≤ y.S)
    (hY : ∀ z, ‖state y z unitVector‖ ≤ A^2)
    (ha : |a| ≤ 1)
    (hm : Measurable (shapeFull φ ψ W i y γ a)) (he : MeasurableSet E)
    (hE : (μ).real E ≤ Real.exp (-(100*A))) :
    RMS P (E.indicator (shapeFull φ ψ W i y γ a)) (Real.exp (-A)) := by
  have hA := h.pos
  have hs₀ := y.positive
  let D := A*(A^2)^2/y.S
  have hD : 0 ≤ D := by unfold D;positivity
  have hr : (μ).real E ≤ Real.exp (-(25*A))^4 := by
    refine hE.trans_eq ?_
    rw [← Real.exp_nat_mul];congr 1;ring
  have hc := (h.rare he (Real.exp_pos _).le hr).add (k.rare he (Real.exp_pos _).le hr)
  refine second_of (hc.scale (by positivity : 0 ≤ 4*D)) (hm.indicator he)
    (t:=1) (fun z => ?_) zero_lt_one (by rw [one_mul];exact scalar_outside hA hs)
  rw [one_mul]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,Set.indicator_of_mem hz]
    let L := Λ z^3 + Λ' z^3
    have hL : Λ z ≤ L := (le_self_pow₀ (h.one z) (by decide : 3 ≠ 0)).trans
      (le_add_of_nonneg_right (pow_nonneg (k.nonneg z) _))
    have hL' : Λ' z ≤ L := (le_self_pow₀ (k.one z) (by decide : 3 ≠ 0)).trans
      (le_add_of_nonneg_left (pow_nonneg (h.nonneg z) _))
    have h₃ := scalar_core y hA ((abs_one (α:=ℝ)).le.trans hA) _ (hY z) _ ((hu z).trans hL)
    have h₅ := scalar_core y hA ((abs_one (α:=ℝ)).le.trans hA) _ (hY z) _ ((hw z).trans hL')
    rw [Complex.ofReal_one,one_mul] at h₃ h₅
    have h₆ : ‖(a:ℂ)*massFull y z‖ ≤ D*L := by
      have hj := (h.one z).trans hL
      rw [massFull,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_inv,
        Complex.norm_real,Real.norm_of_nonneg hs₀.le]
      have ht := norm_inner_le_norm (𝕜:=ℂ) (state y z unitVector) (state y z unitVector)
      refine le_trans (b := A*(y.S⁻¹*(A^2*A^2))) ?_ ?_
      · have hh := ha.trans hA
        exact mul_le_mul hh (mul_le_mul_of_nonneg_left
          (ht.trans (mul_self_le_mul_self (norm_nonneg _) (hY z))) (by positivity)) (by positivity) (by positivity)
      · exact le_trans (le_of_eq (show _ = D by unfold D;ring)) (le_mul_of_one_le_right hD hj)
    rw [shapeFull]
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add h₅ h₃)) h₆).trans ?_)
    change D*L+D*L+D*L ≤ 4*D*L
    linarith only [mul_nonneg hD ((h.nonneg z).trans hL)]
  simp [hz]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

