import Critical.SpatialFourthPeak

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthExponentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthExponentProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


theorem priceScale (o : Optic Z β) (q : Plan β) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hv : 1 ≤ v) :
    fourthPrice o q A K (T*v) ≤ fourthPrice o q A K T * v^2 := by
  have hb : 0 ≤ localFactor q K :=
    add_nonneg (mul_nonneg (feeFactor_pos q).le q.setup.nonneg) hK
  have he := le_mul_of_one_le_right (mul_nonneg o.hF hA) hv
  have hf := o.hF
  have hn := zero_le_one.trans hv
  have hd : 64*(o.F*A + localFactor q K*(T*v)) ≤ (64*(o.F*A + localFactor q K*T))*v := by
    linarith only [he]
  have hi : 0 ≤ 64*(o.F*A + localFactor q K*(T*v)) := by positivity
  unfold fourthPrice
  apply le_trans (b := 4608*o.C^2 *
    ((T*v)^2+((64*(o.F*A + localFactor q K*T))*v)^2)*(64*(1+K))^2)
  · gcongr
  · rw [mul_pow T,mul_pow (64*_),← add_mul]
    exact le_of_eq (by ring)

theorem fourth_small (o : Optic Z β) (q : Plan β) (ξ H : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∀ᶠ M : ℝ in atTop, fourthPrice o q A K (peakFactor o q ξ A H M) ≤
      Real.exp (β*M/500) := by
  have hb := q.beta
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by positivity : 0 < β/8000))
  filter_upwards [he.eventually (eventually_ge_atTop (fourthPrice o q A K
    (peakFactor o q ξ A H 0))),eventually_ge_atTop (0:ℝ)] with M h₁ h₂
  have hs : peakFactor o q ξ A H M = peakFactor o q ξ A H 0 * Real.exp (6*speed β*M) := by
    unfold peakFactor
    rw [mul_zero,zero_add,Real.exp_add]
    ring
  have hp : 0 ≤ peakFactor o q ξ A H 0 :=
    mul_nonneg (mul_nonneg (by norm_num) (gain_nn o q.beta ξ))
      (mul_nonneg (initial_nn o q.beta hA ξ) (Real.exp_pos _).le)
  rw [hs]
  refine (priceScale o q hA hK hp (Real.one_le_exp_iff.mpr (by unfold speed; positivity))).trans
    ((mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_)
  change Real.exp (β/8000*M)*_ = _
  rw [sq,← Real.exp_add,← Real.exp_add,speed]
  congr 1
  ring

theorem Channel.fourth_uniform (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (hM : a.i.length = M) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (hh : Rare a W₀ j t (o.κ/6) o.γ p.d p.K H)
    (hc : fourthPrice o q A K (peakFactor o q ξ A H M) ≤ Real.exp (β*M/500)) :
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
      ∀ z ∉ E, Bare a z K → ∀ {u} (top : Top (a.pre j) z u (Real.exp t) ξ A)
          {L : ℝ}, ‖u‖ ≤ L → Real.exp t ^ 2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ L →
          Fourth.Cost u (Real.exp (β*M/500)*L^2) := by
  obtain ⟨E,hE,hp,he⟩ := h.fourth_peak (K:=K) p hM hm ht hi hA hh
  exact ⟨E,hE,hp,fun z hz seed _ top _ hn ha => (he z hz seed top hn ha).mono
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

end Critical.Shield.Spatial
