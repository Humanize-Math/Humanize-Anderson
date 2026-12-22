import Critical.SpatialRestartModerateFlags

/-! Any polynomial budget in the pointwise moderate-deviation estimate. -/
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenPointProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Alarm.OffBall.Source
variable {f c : ℝ}

theorem point_tail_even (p : ℕ) (hf : 0 < f) (hc : 0 < c) :
    ∀ᶠ M : ℝ in atTop, Real.exp (-(c*M*(roughThreshold f M 4)^2)) ≤ 1/M^p := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((p:ℝ)/(c*f^2)),
    eventually_ge_atTop (1:ℝ)] with M hl hM
  have hw : 0 < M := zero_lt_one.trans_le hM
  have hz : 0 ≤ Real.log M := Real.log_nonneg hM
  have ht := (div_le_iff₀' (by positivity)).mp hl
  have h₀ : (Real.log M)^2 ≤ (1+Real.log M)^8 :=
    (pow_le_pow_left₀ hz (le_add_of_nonneg_left zero_le_one) 2).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hz) (by decide))
  have he : M*(roughThreshold f M 4)^2 = f^2*(1+Real.log M)^8 :=
    finalRoughThreshold_normalization (strength := f) hw 4
  have hh : (p:ℝ)*Real.log M ≤ c*M*(roughThreshold f M 4)^2 := by
    rw [mul_assoc c,he,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht hz).trans (by
      rw [mul_assoc (c*f^2),← sq]; exact mul_le_mul_of_nonneg_left h₀ (by positivity))
  refine (Real.exp_le_exp.mpr (neg_le_neg hh)).trans_eq ?_
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hw,one_div]

end Critical.Shield.Spatial.Quartic
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance evenResidualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

open private floor_log from Critical.SpatialRestartModerateResidual
variable (p : ℕ)
private theorem residual_payment_even {f : ℝ} (hf : 0 < f) :
    ∀ᶠ N : ℝ in atTop, (4+8*countFactor q)*(1+Real.log N)*
        Real.exp (-(2*1*N*(roughThreshold f N 4)^2)) ≤ 1/N^p := by
  filter_upwards [Spatial.Quartic.point_tail_even (10+p) hf (by norm_num : (0:ℝ)<2*1),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4+8*countFactor q)] with N he hn hc
  have hp := zero_lt_one.trans_le hn
  have hl : 1 + Real.log N ≤ N := by linarith only [Real.log_le_sub_one_of_pos hp]
  have hu : 0 ≤ 1 + Real.log N := add_nonneg zero_le_one (Real.log_nonneg hn)
  have hv := (mul_le_mul hc hl hu hp.le).trans (show N*N ≤ N^10 by
    rw [← sq]; exact pow_le_pow_right₀ hn (by decide))
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  rw [show N^(10+p)=N^10*N^p by rw [←pow_add]]
  field_simp

theorem moderate_residual_even (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W φ q m L B J a →
      ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
        (supply P).real {ω | moderateFloor N/4 < |s.residual W φ u v ω|} ≤ 1/N^p := by
  obtain ⟨K₀,h₀,h⟩ := moderate_flow_cost W φ m L B J e hm hmv hl hb he zero_lt_one
  let K := max K₀ (4*D)
  have hK : 0 < K := h₀.trans_le (le_max_left _ _)
  obtain ⟨u,hu,h₁⟩ := moderate_initial W φ m J hl hb hm hmv zero_lt_one e.strength hK.le
  have h₃ := moderate_jump_cost W φ m J hl hb hm hmv zero_lt_one e.strength hK.le
  refine ⟨K,hK,?_⟩
  filter_upwards [h₁,h K (le_max_left _ _),h₃,
    (tendsto_roughThreshold_atTop_zero e.f 4).eventually_le_const (lt_min hu e.top),
    eventually_ge_atTop (1:ℝ),floor_log e.strength hD,
    residual_payment_even p (q:=q) e.strength] with N h₁' h₂' h₃' hu' hn hs' hp
  intro a ha ho j hj hs rates past x hx s y t ht
  subst N
  let z := roughThreshold e.f a.i.length 4
  let w := moderateFloor a.i.length
  have hw : 0 < w := by have := a.i.length_pos;unfold w moderateFloor;positivity
  have hdist : dist y t / Real.exp x ≤ K*(1+|Real.log z|) :=
    (ht.trans hs').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu'
  let d := (z/w)^2
  have heq : 2*d*a.i.length*w^2 = 2*1*a.i.length*z^2 := by
    unfold d
    field_simp
    ring
  have hpay : Charges s W φ y t w d := by
    constructor
    · rw [heq]
      exact h₁' rfl ho hx s rfl hu₁ (hu₂.trans he) y t hdist
    · intro i hi
      rw [heq]
      exact h₂' rfl ho hj hs past hx s rfl hu₂ y t hdist i hi
    · intro i hi
      rw [heq]
      exact h₃' rfl ho hj hs hx s rfl (hu₂.trans he) y t hdist i hi
  refine (hpay.paid hw hn hj hx).trans ?_
  rw [heq]
  exact hp

theorem moderate_points_even (h : PeelControl W φ q m L B J rates e)
    (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D : ℝ}, 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j x →
    ∀ {z}, N^(-17/32:ℝ) ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
    ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp (dist u v/Real.exp x) →
    (supply P).real {ω | 3*z/4 < physicalRoughKernelEnvelope (peeling x) (Real.exp x)
      (courseField a j x ω) u v} ≤ 2*Real.exp (-(c*(N*R)*z^2)) + 1/N^p := by
  obtain ⟨c,hc,h₁⟩ := moderate_tail W φ m L B J rates hmv
  refine ⟨c,hc,?_⟩
  intro D hD
  obtain ⟨K,hK,h₂⟩ := moderate_residual_even p W φ m L B J e hm hmv hl hb he hD
  filter_upwards [h₁ hD,h₂,h K hK,moderate_average W φ m L B J hmv hD,
    eventually_ge_atTop (2:ℝ)] with N h₁' h₂' hh h₃' hn
  intro a ha ho j hj hs x hx hcap z hz hu u v hsep R hr hr' hd
  subst N
  obtain ⟨s⟩ := exists_cut hn hj hx
  let g := coupling a.i.strength a.i.ε
  have hold (i : ℕ) (hil : i < j) (y : ℝ) (hy : y ∈ a.r.arc i) :
      LowOrders a P i y g rates ∧ PeelPoints a P i y e.f e.z K e.c :=
    hh a rfl ho i (hil.le.trans hj) y hy
      ⟨fun l hl => hcap.1 l (hl.trans hil),fun t ht _ => hcap.1 i hil t ht,
        (hcap.1 i hil y hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
      (fun l h => hs l (h.trans hil))
  have past : Past a P j rates e K :=
    ⟨fun i hil y hy => (hold i hil y hy).1,fun i hil y hy => (hold i hil y hy).2⟩
  have hN : 1 ≤ a.i.length := by linarith
  have hw : 1/a.i.length ≤ z := by
    rw [one_div,← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-1:ℝ) ≤ -17/32)).trans hz
  have hlin := h₁' rfl ho hj hs past.orders hx hw hu u v hsep hr hr' hd s
  have hav := h₃' rfl ho hj hx (hh a rfl ho j hj x hx hcap hs).1.first u v hsep
  have hrem := h₂' rfl ho hj hs past hx s u v hsep
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hlin hrem))
  intro ω hω
  change 3*z/4 < physicalRoughKernelEnvelope _ _ _ _ _ at hω
  rw [envelope hj hx ho] at hω
  by_contra hn
  rw [mem_union,not_or] at hn
  have hli : |s.projection W φ u v ω| ≤ z/4 := le_of_not_gt hn.1
  have hre : |s.residual W φ u v ω| ≤ moderateFloor a.i.length/4 := le_of_not_gt hn.2
  have hm' : moderateFloor a.i.length ≤ z :=
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-3/4:ℝ) ≤ -17/32)).trans hz
  let μ := ∫ ξ, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ξ) ∂(supply P)
  have hsum : Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) =
      s.residual W φ u v ω + s.projection W φ u v ω + μ := by
    unfold residual Point.linear centeredKernelStatistic μ
    simp only [Function.comp_apply]
    ring
  rw [hsum] at hω
  refine (not_le.mpr hω) ((abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add hre hli)) hav).trans ?_))
  linarith only [hm',hz]

end PointCut
end Critical.Shield.Method

