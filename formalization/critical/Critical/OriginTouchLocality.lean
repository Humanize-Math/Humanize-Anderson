import Critical.OriginTouchTrialPort

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchLocalityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchLocalityTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {T' : Ω → Tape (j+1)} {φ ψ W i y}

set_option maxHeartbeats 540000 in
theorem locality (hl : Bulk P Λ A) (ht : Measurable T')
    (hφ : ∀ z, back (T' z) 0 = φ.sample W i.ε z)
    (hψ : ∀ z, front (T' z) 0 = ψ.sample W i.ε z)
    (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (hZ : ∀ z, y.S*‖freeNoise ψ W i γ z‖ ≤ Λ z)
    (h : Beam S₁ w B D κ) (hx : ∀ z, S₁ (back (T' z)) = liftOp y z)
    (hs : y.S=w^2) (hc : 0 ≤ C) (hk : 0 < κ)
    (hr : Rapid (y.a.shortGreen y.s) w C κ) (hn : ‖normalized y‖ ≤ 1)
    (hm : y.S*|c-1| ≤ J) :
    Local P T' (pricePair φ W i y ψ γ c) w (scalarCost B C J*A^6) D κ := by
  have hw := h.lower
  have hd := h.radius
  have h₀ : ∀ z, 0 ≤ Λ z^2 := fun _ => sq_nonneg _
  have h₁ : ∀ z, Λ z*Λ z^2 = Λ z^3 := by intro;ring
  have h₂ : ∀ z, Λ z^2*Λ z = Λ z^3 := by intro;ring
  have hh := Port.one (κ:=κ) T' hl.one hw hd
  have hv := hh.plus (of_beam h hl.one T')
  have hw₁ := surge_port back_ok hφ hY hw hs hd hc hr hn
  have hw₂ := surge_port front_ok hψ hZ hw hs hd hc hr hn
  have hu := hh.plus hw₁
  have hu' := leading_port back_ok hφ hl.one hY hw₁ hm
  have hm' := stain_leaf front_ok hψ hZ
  have h₃ := hv.price (hv.push hm') hl.nonneg h₀ h₁ hl hk ht
  have h₄ := hu.price (hu.push hm') hl.nonneg h₀ h₁ hl hk ht
  have h₅ := hu'.price hw₂ h₀ hl.nonneg h₂ hl hk ht
  have h₆ := hw₂.price hu' hl.nonneg h₀ h₁ hl hk ht
  have h₇ := h₃.diff h₄ (Z₀ := fun f g z =>
      core W i y ψ γ f g z -
        ⟪lifted φ W i y γ f z,freeNoise ψ W i γ z (lifted φ W i y γ g z)⟫_ℂ)
    (fun f g z => by
      have ha (u : H) : u+liftOp y z u = state y z u := by rw [lift_eq,state,sub_eq_add_neg]
      simp only [core,couple,Function.comp_apply,hx,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,ha,stain_eq (hψ z),
        surge_eq (hφ z),← lifted_eq,source,ContinuousLinearMap.smul_apply,cancel_right hw hs])
  have h₈ := h₇.diff h₅ (Z₀ := fun f g z => core W i y ψ γ f g z -
      ⟪lifted φ W i y γ f z,freeNoise ψ W i γ z (lifted φ W i y γ g z)⟫_ℂ -
      ⟪leading φ W i y γ c f z,wave ψ W i y γ g z⟫_ℂ)
    (fun f g z => by rw [couple,leading_eq (hφ z),surge_eq (hψ z),cancel_left hw hs])
  simp only [scalarCost,add_mul _ _ (A^6)]
  refine h₈.diff h₆ ?_
  intro f g z
  rw [pricePair,target,couple,leading_eq (hφ z),surge_eq (hψ z),cancel_right hw hs]
  abel
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

