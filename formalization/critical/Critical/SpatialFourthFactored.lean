import Critical.SpatialFourthGlobal

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthFactoredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthFactoredProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem fourth_factored (o : Optic Z β) (q : Plan β) (ξ H : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) {D : ℝ} (hd : 0 ≤ D) :
    ∀ᶠ M : ℝ in atTop, fourthPrice o q A K (peakFactor o q ξ A H M)*D ≤
      Real.exp (β*M/500) := by
  have hb := q.beta
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by positivity : 0 < β/8000))
  filter_upwards [he.eventually (eventually_ge_atTop (fourthPrice o q A K
    (peakFactor o q ξ A H 0)*D)),eventually_ge_atTop (0:ℝ)] with M h₁ h₂
  have hs : peakFactor o q ξ A H M = peakFactor o q ξ A H 0 * Real.exp (6*speed β*M) := by
    unfold peakFactor
    rw [mul_zero,zero_add,Real.exp_add]
    ring
  have hp : 0 ≤ peakFactor o q ξ A H 0 :=
    mul_nonneg (mul_nonneg (by norm_num) (gain_nn o q.beta ξ))
      (mul_nonneg (initial_nn o q.beta hA ξ) (Real.exp_pos _).le)
  rw [hs]
  refine (mul_le_mul_of_nonneg_right
    (priceScale o q hA hK hp (Real.one_le_exp_iff.mpr (by unfold speed; positivity))) hd).trans ?_
  rw [mul_right_comm _ _ D]
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
  change Real.exp (β/8000*M)*_ = _
  rw [sq,← Real.exp_add,← Real.exp_add,speed]
  congr 1
  ring


variable {J : ℝ}
theorem ScarceAt.fourth_top (h : ScarceAt W₀ φ m L B J K) (hξ : 0 ≤ ξ) (hA : 0 ≤ A) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, ∀ {u : UnitTorusL2}, Top (a.pre j) z u (Real.exp t) ξ A →
          Fourth.Cost u (Real.exp (β*M/500)) := by
  obtain ⟨γ,hγ,hh⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hs⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  let D := max (4*(Real.exp (ξ*(1+2*Real.pi))*A)) A
  filter_upwards [hs,modest o q ξ H,fourth_factored o q ξ H hA q.setup.bound (sq_nonneg D),face_large q.beta]
    with M hrare hm hc ht
  intro a j t hM ha hf hp hn
  subst M
  obtain ⟨G,hG,h⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hp',he⟩ := h.fourth_peak (K:=q.setup.potential) p rfl (record_micro ha) hm hξ hA
    (hrare rfl ha hf hp hn)
  refine ⟨E,hE,hp',?_⟩
  intro z hz u top
  have hw := h.small.shrink h.pos (by linarith only [h.pos])
  obtain ⟨h₁,h₂⟩ := top.global hw hξ hA
  exact (he z hz (bare_of_origin ha.origin z) top (h₁.trans (le_max_left _ A))
    (h₂.trans (le_max_right _ _))).mono hc

end Critical.Shield.Spatial
