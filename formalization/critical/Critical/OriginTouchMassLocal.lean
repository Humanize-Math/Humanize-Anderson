import Critical.OriginTouchMass

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchMassLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchMassLocalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Method.Paths
variable {T' : Ω → Tape (j+1)} {φ W i y}

def massLocal (B C : ℝ) :=
  let U := 16+B
  let V := 16*(1+C)
  4*U*U+4*16*16+4*V*16+4*16*V

theorem mass_local_nn (hb : 0 ≤ B) (hc : 0 ≤ C) :
    0 ≤ massLocal B C := by simp only [massLocal];positivity

theorem mass_local_le (hb : 0 ≤ B) (hc : 0 ≤ C) :
    massLocal B C ≤ scalarCost B C 0 := by
  simp only [massLocal,scalarCost]
  linarith only [sq_nonneg B,sq_nonneg C,hb,hc]

theorem mass_locality (hl : Bulk P Λ A) (ht : Measurable T')
    (hφ : ∀ z, back (T' z) 0 = φ.sample W i.ε z)
    (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (h : Beam S₁ w B D κ) (hx : ∀ z, S₁ (back (T' z)) = liftOp y z)
    (hs : y.S=w^2) (hc : 0 ≤ C) (hk : 0 < κ)
    (hr : Rapid (y.a.shortGreen y.s) w C κ) (hn : ‖normalized y‖ ≤ 1) :
    Local P T' (massPair φ W i y γ) w (massLocal B C*A^6) D κ := by
  have hw := h.lower
  have hd := h.radius
  let L z := Λ z^2
  have hl' : ∀ z, 1 ≤ L z := fun z => one_le_pow₀ (hl.one z)
  have h₀ : ∀ z, 0 ≤ L z := fun _ => sq_nonneg _
  have h₁ : ∀ z, Λ z*L z = Λ z^3 := by intro;unfold L;ring
  have hh := Port.one (κ:=κ) T' hl.one hw hd
  have hh' := Port.one (κ:=κ) T' hl' hw hd
  have hv := hh.plus (of_beam h hl.one T')
  have hv' := hh'.plus (of_beam h hl' T')
  have hw₁ := surge_port back_ok hφ hY hw hs hd hc hr hn
  have hw₂ := surge_port back_ok hφ (Λ:=L)
    (fun z => (hY z).trans (le_self_pow₀ (hl.one z) (by decide : (2:ℕ) ≠ 0))) hw hs hd hc hr hn
  have h₃ := hv.price hv' hl.nonneg h₀ h₁ hl hk ht
  have h₄ := hh.price hh' hl.nonneg h₀ h₁ hl hk ht
  have h₅ := hw₁.price hh' hl.nonneg h₀ h₁ hl hk ht
  have h₆ := hh.price hw₂ hl.nonneg h₀ h₁ hl hk ht
  have h₇ := h₃.diff h₄ (Z₀ := fun f g z =>
      (y.S:ℂ)⁻¹*(⟪state y z f,state y z g⟫_ℂ - ⟪f,g⟫_ℂ))
    (fun f g z => by
      have ha (u : H) : u+liftOp y z u = state y z u := by rw [lift_eq,state,sub_eq_add_neg]
      simp only [couple,Function.comp_apply,hx,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.one_apply,ha,hs,mul_sub])
  have h₈ := h₇.diff h₅ (Z₀ := fun f g z => (y.S:ℂ)⁻¹*
      (⟪state y z f,state y z g⟫_ℂ - ⟪f,g⟫_ℂ-⟪wave φ W i y γ f z,g⟫_ℂ))
    (fun f g z => by simp only [couple,surge_eq (hφ z),hs,mul_sub,ContinuousLinearMap.one_apply])
  simp only [massLocal,add_mul _ _ (A^6)]
  refine h₈.diff h₆ ?_
  intro f g z
  rw [massPair,couple,surge_eq (hφ z),hs,ContinuousLinearMap.one_apply]
  ring
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

