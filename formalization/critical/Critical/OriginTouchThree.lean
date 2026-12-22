import Critical.OriginTouchTarget

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchThreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchThreeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
theorem target_locality (hl : Bulk P Λ A) (ht : Measurable T')
    (hφ : ∀ z, back (T' z) 0 = φ.sample W i.ε z)
    (hψ : ∀ z, front (T' z) 0 = ψ.sample W i.ε z)
    (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (hZ : ∀ z, y.S*‖freeNoise ψ W i γ z‖ ≤ Λ z)
    (h : Beam S₁ w B D κ) (hx : ∀ z, S₁ (back (T' z)) = liftOp y z)
    (hs : y.S=w^2) (hc : 0 ≤ C) (hk : 0 < κ)
    (hr : Rapid (y.a.shortGreen y.s) w C κ) (hn : ‖normalized y‖ ≤ 1)
    (hm : y.S*|c-1| ≤ J) :
    Local P T' (target φ W i y ψ γ c) w (4*(16+B)*(3*(16+B))*A^6+scalarCost B C J*A^6) D κ := by
  have hw := h.lower
  have hd := h.radius
  have h₀ : ∀ z, 0 ≤ Λ z^2 := fun _ => sq_nonneg _
  have h₁ : ∀ z, Λ z*Λ z^2 = Λ z^3 := by intro;ring
  have hh := Port.one (κ:=κ) T' hl.one hw hd
  have hv := hh.plus (of_beam h hl.one T')
  have hm' := stain_leaf front_ok hψ hZ
  have h₃ := hv.price (hv.push hm') hl.nonneg h₀ h₁ hl hk ht

  have he := locality hl ht hφ hψ hY hZ h hx hs hc hk hr hn hm
  refine h₃.diff he ?_
  intro f g z
  have ha (u : H) : u+liftOp y z u = state y z u := by rw [lift_eq,state,sub_eq_add_neg]
  simp only [pricePair,core,couple,Function.comp_apply,hx,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,ha,stain_eq (hψ z),
    source,ContinuousLinearMap.smul_apply,cancel_right hw hs,sub_sub_cancel]

theorem target_sum (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (y : Contact Ω δ) (γ c : ℝ) (b : Seed.Cover w) z :
    target φ W i y ψ γ c unitVector unitVector z =
      ∑ i₁, ∑ j, target φ W i y ψ γ c
        (slice b i₁ unitVector) (slice b j unitVector) z := by
  simp only [target,leading,lifted_eq,wave,Finset.sum_add_distrib,← inner_sum,
    ← sum_inner,← map_sum,Finset.sum_sub_distrib,slice_sum]

theorem first_le (hc : 0 ≤ C) (hj : 0 ≤ J) :
    4*(16+B)*(3*(16+B)) ≤ scalarCost B C J := by
  simp only [scalarCost]
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem fees (hd : 0 < D) (hk : 0 < κ) (C : ℝ) (hK : 0 < K) (hp : 1 ≤ B) :
    ∀ᶠ S : ℝ in atTop, ∀ {N A E w E₀ : ℝ} {j : ℕ} {T : Ω → Tape j}
      {F : H → H → Ω → ℂ},
      1 ≤ S*A → A^2 ≤ E → 0 ≤ E₀ → E₀ ≤ C*S^10 →
      1 ≤ N → S ≤ 2*N → 0 < w → w ≤ 1 →
      SeparateTape P T (D*w) → Local P T F w E₀ D κ →
      (∀ {x x' f g}, Probe w x f → Probe w x' g → RMS P (F f g) (w^2*(B*E))) →
      (∀ (b : Seed.Cover w) z, F unitVector unitVector z =
        ∑ i, ∑ j, F (slice b i unitVector) (slice b j unitVector) z) →
      Fee P w (N^(1/100:ℝ)*E/K) (F unitVector unitVector) := by
  filter_upwards [read_distant C D 10 hk,row_budget B κ hK] with S h₁ h₂
  intro N A E w E₀ j T F hs hl he he' hN hu hw hw' ht h hr hx
  have hn := zero_lt_one.trans_le hN
  have hb := zero_le_one.trans hp
  have h₀ := (sq_nonneg _).trans hl
  obtain ⟨hl',he''⟩ := h₁ hs le_rfl hp he'
  rw [mul_one] at he''
  have hh := h₂ (A:=Real.sqrt E) hN hu
  rw [Real.sq_sqrt h₀] at hh
  exact board h hw hw' hd he hk (by positivity) ht hr hx hl'
    (he''.trans (mul_le_mul_of_nonneg_left hl hb)) (by positivity) hh
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

