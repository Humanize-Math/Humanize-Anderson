import Critical.SpatialFourthCourse

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthPotentialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthPotentialProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


theorem Bare.nonneg (b : Bare a z K) (hτ : 0 < a.τ) : 0 ≤ K := by
  simpa only [zero_mul] using (le_div_iff₀ hτ).mp
    ((norm_nonneg _).trans (b.bounded _ (Nat.zero_le _)))

theorem Channel.free_charge (h : Channel a W₀ j w M hG) (b : Bare a z K) (hT : 0 ≤ T)
    (u : UnitTorusDomain) (hh : ∀ y, W y s κ u ≤ T) (x : UnitTorus) :
    W x s κ ((matrixHeat G hG).D u) ≤
      W x s κ ((a.pre j).A z u) + (feeFactor q*q.setup.M + K)*T/a.τ := by
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have he : W x s κ ((a.pre 0).A z u) ≤ W x s κ ((a.pre j).A z u) +
      feeFactor q*(q.setup.M*T)/a.τ := by
    refine le_trans ?_ (add_le_add le_rfl (h.potential_charge (x:=x) (z:=z) hT u hh))
    rw [W,W,W,map_sub]
    simpa only [sub_sub_cancel] using norm_sub_le
      (Decay.weight (radial x s κ) ((a.pre j).A z u))
      (Decay.weight (radial x s κ) ((a.pre j).A z u) -
        Decay.weight (radial x s κ) ((a.pre 0).A z u))
  have hs := (b.weight_seed x s κ u).trans
    (mul_le_mul_of_nonneg_left (hh x) (div_nonneg (b.nonneg ht) ht.le))
  refine le_trans ?_ ((add_le_add he hs).trans_eq (by ring))
  have hf : (matrixHeat G hG).D u = (a.pre 0).A z u - (a.pre 0).V z (u:UnitTorusL2) := by
    rw [Sample.apply,h.base,h.symbol,add_sub_cancel_right]
  rw [hf,W,W,W,map_sub]
  exact norm_sub_le _ _

def localFactor (q : Plan β) (K : ℝ) := feeFactor q*q.setup.M + K

theorem Channel.local_differential (h : Channel a W₀ j w M hG) (seed : Bare a z K)
    (hs : Small s) (h₁ : s^2 ≤ 64*a.τ) (top : Top (a.pre j) z u w ξ A)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hu : ∀ y, W y s o.ξ u ≤ s^2*T) (x : UnitTorus) :
    W x s o.ξ ((matrixHeat G hG).D ⟨u,top.dom⟩) ≤
      64*(o.F*A + localFactor q K*T) := by
  let f : UnitTorusDomain := ⟨u,top.dom⟩
  have hw := sq_pos_of_pos h.pos
  have ht := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have ha : W x s o.ξ ((a.pre j).A z f) ≤ 64*(o.F*A) := by
    have hi := o.hi
    refine (o.windowI hs (b := 0) (by linarith)
      (by positivity : 0 ≤ A/w^2) x _ ?_).trans ?_
    · filter_upwards [top.rhs] with y hh
      simpa only [window,neg_zero,zero_mul,Real.exp_zero,one_mul] using hh
    · have h₂ : s^2 ≤ 64*w^2 := h₁.trans (by gcongr; exact h.bottom)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ o.hF)
        (show 0 ≤ A/w^2 by positivity)).trans_eq (by field_simp; ring)
  refine (h.free_charge seed (mul_nonneg (sq_nonneg s) hT) f hu x).trans ?_
  have hK := seed.nonneg ht
  have hG := feeFactor_pos q
  have hM := q.setup.nonneg
  have h₂ : (feeFactor q*q.setup.M + K)*(s^2*T)/a.τ ≤
      (feeFactor q*q.setup.M + K)*(64*a.τ*T)/a.τ := by gcongr
  exact (add_le_add ha h₂).trans_eq (by unfold localFactor; field_simp; ring)

end Critical.Shield.Spatial
