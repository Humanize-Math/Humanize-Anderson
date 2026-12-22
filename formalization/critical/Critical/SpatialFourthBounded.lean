import Critical.SpatialFourthPotential

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthBoundedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthBoundedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


theorem Channel.free_global (h : Channel a W₀ j w M hG) (b : Bare a z K)
    (h₁ : s^2 ≤ 64*a.τ) (u : UnitTorusDomain) (hu : ‖(u:UnitTorusL2)‖ ≤ L)
    (ha : w^2*‖(a.pre j).A z u‖ ≤ L) :
    s^2 * ‖(matrixHeat G hG).D u‖ ≤ 64*(1+K)*L := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := b.nonneg ht
  have hl := (norm_nonneg _).trans hu
  have hv := (((a.pre j).V z).le_of_opNorm_le (b.bounded _ h.bound) (u:UnitTorusL2)).trans
    (mul_le_mul_of_nonneg_left hu (div_nonneg hk ht.le))
  have he : (matrixHeat G hG).D u = (a.pre j).A z u - (a.pre j).V z (u:UnitTorusL2) := by
    rw [Sample.apply,h.base,h.symbol,add_sub_cancel_right]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  have h₂ : s^2 ≤ 64*w^2 := h₁.trans (by gcongr; exact h.bottom)
  have hc : s^2*‖(a.pre j).A z u‖ ≤ 64*L :=
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans
      (by rw [mul_assoc]; gcongr)
  have hd : s^2*‖(a.pre j).V z (u:UnitTorusL2)‖ ≤ 64*a.τ*(K/a.τ*L) := by gcongr
  exact (add_le_add hc hd).trans_eq (by field_simp; ring)

def fourthPrice (o : Optic Z β) (q : Plan β) (A K T : ℝ) :=
  4608*o.C^2 * (T^2 + (64*(o.F*A + localFactor q K*T))^2) * (64*(1+K))^2

theorem Channel.fourth_bound (h : Channel a W₀ j w M hG) (seed : Bare a z K)
    (hs : Small s) (h₁ : s^2 ≤ 64*a.τ) (top : Top (a.pre j) z u w ξ A)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hu : ∀ y, W y s o.ξ u ≤ s^2*T)
    (hn : ‖u‖ ≤ L) (ha : w^2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ L) :
    Fourth.Cost u (fourthPrice o q A K T * L^2) := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hk := seed.nonneg ht
  have hl := (norm_nonneg _).trans hn
  have h₂ := h.free_global seed h₁ ⟨u,top.dom⟩ hn ha
  have h₃ := h.local_differential seed hs h₁ top hA hT hu
  have h₄ : ‖u‖ ≤ 64*(1+K)*L := hn.trans
    (le_mul_of_one_le_left hl (by linarith only [hk]))
  exact (Fourth.estimate hG (o.smooth hs o.hi (le_max_right _ _)) hs.pos ⟨u,top.dom⟩
    hu h₃ h₄ h₂).mono (by unfold fourthPrice; exact le_of_eq (by ring))

end Critical.Shield.Spatial
