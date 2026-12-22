import Critical.SpatialFourthRates

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthJointProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


/-- Simultaneous local estimates at the bare scale and at all possible
insertion scales. The time t is the square of the macroscopic radius. -/
structure Fourth.Charge (u : UnitTorusL2) (τ t M C L : ℝ) : Prop where
  power : Fourth.Cost u (C*L^2)
  smooth : ∀ {σ n : ℝ} (hσ : 0 < σ) (hn : 0 < n), σ/n^2 ≤ 1 → n ≤ M →
    τ ≤ σ → σ ≤ t → ∀ᵐ y ∂ν, ‖Sync.heat hσ hn u y‖ ≤ C

namespace Flexible
variable {θ : ℝ}

theorem joint (o : Optic (Space Ω) β) (q : Plan β) (H : ℝ) (hξ : 0 ≤ ξ)
    (hA : 0 ≤ A) (hθ : 0 < θ) (D : ℝ) (p : Threshold o q ξ θ) :
    ∀ᶠ M : ℝ in atTop, ∀ {m : Method q.setup} {a : Course (Space Ω) m}
      {t : ℝ} {j : ℕ} {G : KineticMatrix} {hG : matrixCube G (1/8)},
      Channel a W₀ j (Real.exp t) M hG →
      a.i.length = M → Real.exp (-3*M) ≤ a.τ →
      Rare a W₀ j t (o.κ/6) o.γ p.d p.K H →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, Bare a z q.setup.potential → ∀ {u} (top : Top (a.pre j) z u (Real.exp t) ξ A)
          {L : ℝ}, ‖u‖ ≤ D*L → Real.exp t^2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ D*L →
          Fourth.Charge u a.τ (Real.exp t^2) M (Real.exp (13*θ*M)) L := by
  filter_upwards [modest o q ξ H hθ,fourth_factored o q ξ H hθ hA q.setup.bound
    (sq_nonneg D),blurred_cost o q ξ A H hθ] with M hm hp hc
  intro m a t j G hG h hM hτ hh
  have hm' : Modest o q ξ H θ (ticks a) := by rwa [ticks,hM]
  obtain ⟨E,hE,hp',he⟩ := bound h p hθ hM hτ hm' hξ hA hh
  refine ⟨E,hE,hp',?_⟩
  intro z hz seed u top L hn ha
  have ht := peak_nonneg o q ξ H θ M hA
  constructor
  · obtain ⟨s,hs,_,h₂,hu⟩ := he z hz top le_rfl h.bottom
    have hu' : s^2 ≤ 64*a.τ := by
      refine (pow_le_pow_left₀ hs.pos.le h₂ 2).trans_eq ?_
      rw [mul_pow,Real.sq_sqrt ((Real.exp_pos _).le.trans hτ)]
      norm_num
    refine (h.fourth_bound (o:=o) seed hs hu' top hA ht hu hn ha).mono ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  · intro σ n hσ hn hσ' hₙ hτ' hs'
    obtain ⟨s,hs,h₁,h₂,hu⟩ := he z hz top hτ' hs'
    have h₃ := W_rms hs.pos hs.unit o.hi.le hu
    filter_upwards [h₃.blurred (mul_nonneg (Real.exp_pos _).le ht) hσ hn hσ' h₁ h₂]
      with x hx using hx.trans (hc hn hₙ)

end Flexible
end Critical.Shield.Spatial
