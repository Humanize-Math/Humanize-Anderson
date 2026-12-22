import PaperAlignment.ShapeDriftSites
import PaperAlignment.ShapeMovedModerateBase
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance movedMod_moderateResidualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J cap : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

private theorem segment_floor_log {f D : ℝ} (hf : 0 < f) (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, D*(1+Real.log N) ≤ 4*D*(1+|Real.log (roughThreshold f N 4)|) := by
  have hh := (tendsto_coarse_logPower_mul_rpow 4
    (by norm_num : (1:ℝ)/4 ≤ 1/4)).const_mul f
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one,
    eventually_ge_atTop (1:ℝ)] with N hm hn
  have hp := zero_lt_one.trans_le hn
  have hs : roughThreshold f N 4 ≤ N^(-(1/4):ℝ) := by
    refine le_trans ?_ (mul_le_of_le_one_left (Real.rpow_nonneg hp.le (-((1:ℝ)/4))) hm)
    rw [mul_assoc f,mul_assoc ((1+Real.log N)^4),← Real.rpow_add hp]
    unfold roughThreshold
    rw [show -(1/4:ℝ) + -(1/4) = -1/2 by ring]
    exact le_of_eq (by ring)
  have he := Real.log_le_log (threshold hf hn) hs
  rw [Real.log_rpow hp] at he
  rw [mul_comm (4:ℝ) D,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  linarith only [he, neg_le_abs (Real.log (roughThreshold f N 4))]

private theorem segment_residual_payment {f : ℝ} (hf : 0 < f) :
    ∀ᶠ N : ℝ in atTop, (4+8*countFactor q)*(1+Real.log N)*
        Real.exp (-(2*1*N*(roughThreshold f N 4)^2)) ≤ 1/N^100 := by
  filter_upwards [Spatial.Quartic.point_tail hf (by norm_num : (0:ℝ)<2*1),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4+8*countFactor q)] with N he hn hc
  have hp := zero_lt_one.trans_le hn
  have hl : 1 + Real.log N ≤ N := by linarith only [Real.log_le_sub_one_of_pos hp]
  have hu : 0 ≤ 1 + Real.log N := add_nonneg zero_le_one (Real.log_nonneg hn)
  have hv := (mul_le_mul hc hl hu hp.le).trans (show N*N ≤ N^10 by
    rw [← sq]; exact pow_le_pow_right₀ hn (by decide))
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  rw [show N^110=N^10*N^100 by rw [←pow_add]]
  field_simp

theorem segment_moderate_residual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a →
      ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
        (supply P).real {ω | moderateFloor N/4 < |s.residual W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) u v ω|} ≤ 1/N^100 := by
  obtain ⟨K₀,h₀,h⟩ := segment_moderate_flow_cost W φ ψ m L B J e hm hmv hl hb he zero_lt_one
  let K := max K₀ (4*D)
  have hK : 0 < K := h₀.trans_le (le_max_left _ _)
  obtain ⟨u,hu,h₁⟩ := segment_moderate_initial W φ ψ m J hl hb hm hmv zero_lt_one e.strength hK.le
  have h₃ := segment_moderate_jump_cost W φ ψ m J hl hb hm hmv zero_lt_one e.strength hK.le
  refine ⟨K,hK,?_⟩
  filter_upwards [h₁,h K (le_max_left _ _),h₃,
    (tendsto_roughThreshold_atTop_zero e.f 4).eventually_le_const (lt_min hu e.top),
    eventually_ge_atTop (1:ℝ),segment_floor_log e.strength hD,
    segment_residual_payment (q:=q) e.strength] with N h₁' h₂' h₃' hu' hn hs' hp
  intro tₛ htₛ a ha ho j hj hs rates past x hx s y t ht
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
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
  have hpay : Charges s W φₛ y t w d := by
    constructor
    · rw [heq]
      exact h₁' htₛ rfl ho hx s rfl hu₁ (hu₂.trans he) y t hdist
    · intro i hi
      rw [heq]
      exact h₂' htₛ rfl ho hj hs past hx s rfl hu₂ y t hdist i hi
    · intro i hi
      rw [heq]
      exact h₃' htₛ rfl ho hj hs hx s rfl (hu₂.trans he) y t hdist i hi
  refine (hpay.paid hw hn hj hx).trans ?_
  rw [heq]
  exact hp

end PointCut
end Critical.Shield.Method

end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance movedMod_moderatePointsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J cap : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

theorem segment_moderate_points (h : SegmentPeelControl W φ ψ q m L B J cap rates e)
    (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D : ℝ}, 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    nearCap a P (cap*a.i.variance) (coupling a.i.strength a.i.ε) j x →
    ∀ {z}, N^(-17/32:ℝ) ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
    ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp (dist u v/Real.exp x) →
    (supply P).real {ω | 3*z/4 < physicalRoughKernelEnvelope (peeling x) (Real.exp x)
      (courseField a j x ω) u v} ≤ 2*Real.exp (-(c*(N*R)*z^2)) + 1/N^100 := by
  obtain ⟨c,hc,h₁⟩ := segment_moderate_tail W φ ψ m L B J rates hmv
  refine ⟨c,hc,?_⟩
  intro D hD
  obtain ⟨K,hK,h₂⟩ := segment_moderate_residual W φ ψ m L B J e hm hmv hl hb he hD
  filter_upwards [h₁ hD,h₂,h K hK,segment_moderate_average W φ ψ m L B J hmv hD,
    eventually_ge_atTop (2:ℝ)] with N h₁' h₂' hh h₃' hn
  intro tₛ htₛ a ha ho j hj hs x hx hcap z hz hu u v hsep R hr hr' hd
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  obtain ⟨s⟩ := exists_cut hn hj hx
  let g := coupling a.i.strength a.i.ε
  have hold (i : ℕ) (hil : i < j) (y : ℝ) (hy : y ∈ a.r.arc i) :
      LowOrders a P i y g rates ∧ PeelPoints a P i y e.f e.z K e.c :=
    hh htₛ a rfl ho i (hil.le.trans hj) y hy
      ⟨fun l hl => hcap.1 l (hl.trans hil),fun t ht _ => hcap.1 i hil t ht,
        (hcap.1 i hil y hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
      (fun l h => hs l (h.trans hil))
  have past : Past a P j rates e K :=
    ⟨fun i hil y hy => (hold i hil y hy).1,fun i hil y hy => (hold i hil y hy).2⟩
  have hN : 1 ≤ a.i.length := by linarith
  have hw : 1/a.i.length ≤ z := by
    rw [one_div,← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-1:ℝ) ≤ -17/32)).trans hz
  have hlin := h₁' htₛ rfl ho hj hs past.orders hx hw hu u v hsep hr hr' hd s
  have hav := h₃' htₛ rfl ho hj hx (hh htₛ a rfl ho j hj x hx hcap hs).1.first u v hsep
  have hrem := h₂' htₛ rfl ho hj hs past hx s u v hsep
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hlin hrem))
  intro ω hω
  change 3*z/4 < physicalRoughKernelEnvelope _ _ _ _ _ at hω
  rw [envelope hj hx ho] at hω
  by_contra hn
  rw [mem_union,not_or] at hn
  have hli : |s.projection W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) u v ω| ≤ z/4 := le_of_not_gt hn.1
  have hre : |s.residual W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) u v ω| ≤ moderateFloor a.i.length/4 := le_of_not_gt hn.2
  have hm' : moderateFloor a.i.length ≤ z :=
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-3/4:ℝ) ≤ -17/32)).trans hz
  let μ := ∫ ξ, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ξ) ∂(supply P)
  have hsum : Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) =
      s.residual W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) u v ω + s.projection W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) u v ω + μ := by
    unfold residual Point.linear centeredKernelStatistic μ
    simp only [Function.comp_apply]
    ring
  rw [hsum] at hω
  refine (not_le.mpr hω) ((abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add hre hli)) hav).trans ?_))
  linarith only [hm',hz]

end PointCut
end Critical.Shield.Method

end



noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance movedModCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance movedModCutProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Deep


open scoped ENNReal
local notation "V₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

namespace Moderate
open Alarm.OffBall.Source Alarm.OffBall Alarm.Mass.Force
variable {e : TailRange} {rates : Contact.Rates} {c δ D : ℝ}


variable {cap : ℝ}
theorem segment_uniform_cut (h : SegmentPeelControl W₀ φ ψ q m L B J cap rates e)
    (hp : m.Profiles) (hv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {κ γ : ℝ}, 0 < κ → 0 ≤ γ → γ ≤ δ → κ+γ ≤ 1 →
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 10 →
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {t : ℝ} {j i : ℕ},
      a.i.length = N → AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      priorSafe a P j → nearCap a P (cap*a.i.variance)
        (coupling a.i.strength a.i.ε) j t → a.τ ≤ quarterTime t i →
      ∀ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y →
      ∀ x : UnitTorus, ∃ E, (supply P).real E ≤ N^(-ξ)/2 ∧ ∀ z ∉ E,
      ∀ p q : UnitTorus, (stepRadius t i)^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (p,q)‖ ≤
        C*bar K ξ N*Real.exp (weight (stepRadius t i) κ γ x p q) := by
  obtain ⟨A,b,hA,hb',h₀⟩ := AdmissibleRecord.shared_kernel
    (W := W₀) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨c,hc,h₁⟩ := PointCut.segment_moderate_points h hp hv hl hb he
  let D := 4/b
  let δ := min (b/4) (min (1/4) (1/(128*D)))
  let K := 4/c
  have hD : 0 < D := by unfold D;positivity
  have hδ : 0 < δ := by unfold δ;positivity
  have hK : 0 < K := by unfold K;positivity
  have hK' : 4 ≤ c*K := by unfold K;rw [mul_div_cancel₀ _ hc.ne']
  have hu : 4*δ ≤ b := by linarith only [show δ ≤ b/4 from min_le_left _ _]
  have hw : 4 ≤ b*D := by unfold D;rw [mul_div_cancel₀ _ hb'.ne']
  have hn : 4*δ ≤ 1 := by linarith only [show δ ≤ 1/4 from (min_le_right _ _).trans (min_le_left _ _)]
  have hd : 128*δ*D ≤ 1 := by
    have hh : δ ≤ 1/(128*D) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  refine ⟨δ,hδ,?_⟩
  intro κ γ hk hg hg' hkg
  obtain ⟨C,hC,h₂⟩ := payment_cost hk hδ
  obtain ⟨R,hR,h₃⟩ := heat_density
  let g := Stay.Source.Moderate.gain
  have hG' : 0 < g := Stay.Source.Moderate.gain_pos
  refine ⟨K,R^2*(C+1)*g^64,hK,by positivity,?_⟩
  intro ξ hξ hx
  filter_upwards [h₀,h₁ hD.le,tail_charge (μ:=supply P) hA hc hK hK' hξ hx hδ hu hw hn hd,
    absorb hξ C (arrival A ξ),eventually_gt_atTop (1:ℝ)] with N h₀' h₁' h₄ h₅ hN
  have hn' := zero_lt_one.trans hN
  have hd' := bar_pos hK hξ hN
  intro tₛ htₛ a t j i hM ha hf hsafe hcap hi y hy x
  let s := stepRadius t i
  have hs : 0 < s := step_pos _ _
  let l := lastAt a.r j (s^2)
  have hj : l ≤ j := last_le a.r j _
  obtain ⟨hy',hr'⟩ := age_arc hf hi
  have ht : -y.s = Real.log s := by
    refine Real.exp_injective ?_
    rw [Real.exp_log hs]
    exact (sq_eq_sq₀ (Real.exp_pos _).le hs.le).mp hy.time
  have ht' : Real.exp (-y.s) = s := by rw [ht,Real.exp_log hs]
  have hyl : -y.s ∈ a.r.arc l := ht.symm ▸ hy'
  have hc' := MeanPath.earlier hcap hj hyl (ht.trans_le hr')
  have hf' : courseField a l (-y.s) = y.field := by
    funext z
    rw [courseField,←hy.symbol,←hy.phase,y.arc_field]
  have hrad : radiusTime (-y.s) = s^2 := by
    change Real.exp (-y.s)^2 = s^2
    rw [ht']
  let ht₀ := peeling (-y.s)
  have ht₀' : radiusTime (-y.s)/16 = s^2/16 := by rw [hrad]
  obtain ⟨hs',hm,hk'⟩ := h₀' hM ha (hj.trans hf.bound) hyl
  have hl' := hk' ht₀ (by rw [hrad,ht'];ring)
  have hp' := fun {z : ℝ} => h₁' htₛ hM ha (hj.trans hf.bound) (fun u hu => hsafe u (hu.trans_le hj)) hyl hc' (z:=z)
  rw [ht'] at hs'
  rw [hf'] at hm
  rw [ht',hf'] at hl' hp'
  obtain ⟨M,hM',_,ha'⟩ := ha.origin.represent j
  have hs'' : y.a = matrixHeat M hM' := hy.symbol.trans ha'
  exact envelope_drop hR (h₃ hs hs') hs hA hk hg hg' hkg hδ hu hC x (h₂ hs x)
    hd' hn' hξ h₄ h₅ hs'' hy.time ht₀ ht₀' hm hl' hp'

theorem segment_quiet (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (o : Optic (Space Ω) β)
    (hK : 0 < K) (hξ : 0 < ξ) (prof : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      a.i.length = M → AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → j ≤ a.r.k →
      priorSafe a P j → a.τ ≤ quarterTime t i → ∀ x : UnitTorus,
      ∃ E, Reads W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a x (M^8*stepRadius t i) E ∧ (supply P).real E ≤ 1/M^11 ∧
        ∀ z ∉ E, ∀ y, dist y x ≤ stepRadius t i →
          Quiet a W₀ (ticks a) j (stepRadius t i) o.κ (bar K ξ M) z y := by
  obtain ⟨D,hd,hs⟩ := segment_sites W₀ φ ψ m prof hl hb
  filter_upwards [margin hK hξ zero_lt_one,hs,mask_budget_large (Ω:=Ω) q D,eventually_ge_atTop (1:ℝ),
    poly_inv (div_pos o.hk (by norm_num : (0:ℝ)<3)) 1 1] with M hu h₀ h₁ hM h₂
  rw [one_mul,pow_one] at h₂
  rw [one_mul] at hu
  intro tₛ htₛ a t i j hma ha hj hp hi x
  have hv := (scales ha).1.trans hma
  obtain ⟨E,he,hp',h⟩ := mask_cell ha hj hp (zero_lt_one.trans_le hM) hd
    (h₀ htₛ hv ha.origin) t i x
  rw [hma] at hp'
  exact ⟨E,he.mono (mul_le_mul_of_nonneg_right h₁.1 (step_pos _ _).le),
    hp'.trans (h₁.2 hv),fun z hz y hy => quiet_bar hM hu o.hk h₂ hi (h _ hz _ hy)⟩


end Moderate
open Moderate
variable {e : TailRange} {rates : Contact.Rates} {cap : ℝ}
def SegmentModerateFlags (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∃ D : ℝ, 0 < D ∧ ∀ {ν₀ : ℝ}, 0 < ν₀ → ν₀ ≤ 10 →
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∀ i, a.τ ≤ quarterTime t i → ModerateVisits W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a o M (stepRadius t i) (Real.sqrt (D*ν₀*Real.log M/M)) j ν₀

private theorem moved_radius_budget (hM : 10 ≤ M) : 2*(M^3+M^2) ≤ M^8 := by
  have hh : 1 ≤ M := by linarith
  have h₁ : M^2 ≤ M^3 := pow_le_pow_right₀ hh (by decide)
  have h₂ : 4*M^3 ≤ M^4 := by
    conv_rhs => rw [show (4:ℕ) = 3+1 by rfl,pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
  exact le_trans (by linarith only [h₁,h₂] : 2*(M^3+M^2) ≤ M^4)
    (pow_le_pow_right₀ hh (by decide))

private theorem moved_union_budget (hM : 10 ≤ M) (hξ : ξ ≤ 10) :
    1/M^11 ≤ M^(-ξ)/2 := by
  have hh : 1 ≤ M := by linarith
  have hp := zero_lt_one.trans_le hh
  have hx : M^((-10):ℝ) ≤ M^(-ξ) :=
    Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  refine le_trans ?_ (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.rpow_neg hp.le,show (10:ℝ) = (10:ℕ) by norm_num,Real.rpow_natCast,
    ← one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [show M^11 = M^10*M by ring]
    exact mul_le_mul_of_nonneg_left (by linarith : 2 ≤ M) (by positivity))

theorem segment_moderate_flags (h : SegmentPeelControl W₀ φ ψ q m L B J cap rates e)
    (prof : m.Profiles) (hv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) :
    SegmentModerateFlags W₀ φ ψ m L B J (cap) := by
  obtain ⟨A,C,c,hA,hC,hc,hmodel⟩ := segment_represented W₀ φ ψ m prof L B
  obtain ⟨δ,hδ,hu⟩ := segment_uniform_cut h prof hv hl hb he
  refine ⟨min δ (min (c/2) (1/4)),by positivity,?_⟩
  intro o ho
  obtain ⟨hδ',hγ,hγ'⟩ := (show o.γ ≤ δ ∧ o.γ ≤ c/2 ∧ o.γ ≤ 1/4 from
    ⟨ho.trans (min_le_left _ _),ho.trans ((min_le_right _ _).trans (min_le_left _ _)),
      ho.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
  let κ := min (o.κ/6) (1/4)
  have hk : 0 < κ := by have := o.hk;unfold κ;positivity
  have hkb : κ ≤ o.κ/6 := min_le_left _ _
  have hb' : 0 < o.κ/6 := hk.trans_le hkb
  have hkg : κ+o.γ ≤ 1 := by linarith only [show κ ≤ 1/4 from min_le_right _ _,hγ']
  obtain ⟨K,U,hK,hU,hcut⟩ := hu hk o.hγ.le hδ' hkg
  let D := (4*U*Real.exp κ)^2*K
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D,hD,?_⟩
  intro ξ hξ hξ'
  filter_upwards [hmodel,hcut hξ hξ',segment_quiet (J:=J) W₀ φ ψ m o hD hξ prof hl hb,
    shielded hK hξ hU hc hγ hC,poly_inv hb' C 1,poly_inv (half_pos hc) C 1,
    margin hD hξ (zero_lt_one.trans_le o.hd),
    eventually_ge_atTop A,eventually_ge_atTop (10:ℝ)] with M hm h₀ hmask hc' h₁ h₂ h₃ ha hM
  have hh : 1 ≤ M := hA.trans ha
  have hM' := zero_lt_one.trans_le hh
  have hm' : 1 < M := by linarith
  rw [neg_mul,pow_one] at h₁ h₂
  have hd : 0 < o.D*bar D ξ M := (by positivity : 0 < 1/M).trans_le h₃
  have hs : 4*U*bar K ξ M*Real.exp κ ≤ o.D*bar D ξ M := by
    rw [←stretch hU hξ hK hm' κ]
    exact le_mul_of_one_le_left (bar_pos hD hξ hm').le o.hd
  have hboost : 0 < 4*U*bar K ξ M := mul_pos (by positivity) (bar_pos hK hξ hm')
  have hw' := moved_radius_budget hM
  intro tₛ htₛ a j t hma h₀' hf hs' hu₀ i hi
  have hw := step_pos t i
  have hlen := (scales h₀').1.trans hma
  obtain ⟨l,hl',hlw,hpad,Y,hY,hf',he'⟩ := hm htₛ hlen h₀' hf hi
  have ham : A ≤ M^8 := ha.trans (le_self_pow₀ hh (by decide))
  refine ⟨⟨l,hl',hpad.trans (mul_le_mul_of_nonneg_right ham hw.le)⟩,?_⟩
  intro x
  obtain ⟨U₀,hU₀,hpU,hsU⟩ := hmask htₛ hma h₀' hf.bound hs' hi x
  have hpU' := hpU.trans (moved_union_budget hM hξ')
  by_cases hx : ∃ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y
  · have hR : A ≤ M^3 := ha.trans (le_self_pow₀ hh (by decide))
    obtain ⟨E,hreads,hgets,hgives⟩ := amplify_cut hk.le o.hγ.le hC.le hA (by positivity : 0 < M^2)
      hw hboost hR hc' hY hf' hl' hlw hpad x W₀ (a := a)
    have hE := hreads.mono (mul_le_mul_of_nonneg_right hw' hw.le)
    refine ⟨U₀ ∪ E,(hU₀.both hE).1,?_,?_⟩
    · obtain ⟨y,hy⟩ := hx
      obtain ⟨V,hV,hv'⟩ := h₀ htₛ hma h₀' hf hs' hu₀ hi y hy x
      have hy' : (supply P).real E ≤ M^(-ξ)/2 := by
        refine (measureReal_mono ?_).trans hV
        intro z hz
        by_contra hn
        have hbad := hgives z hz
        rw [←he' y hy z,show 4*U*bar K ξ M/4 = U*bar K ξ M by ring] at hbad
        exact no_peak _ _ _ _ _ _ (Y:=y.rawKernel (le_refl (1/4:ℝ)) z) (hv' z hn) hbad
      exact (measureReal_union_le _ _).trans ((add_le_add hpU' hy').trans (by linarith))
    intro z hz u hu'
    refine ⟨hsU z (fun h => hz (.inl h)) u hu',?_⟩
    intro y hy p v
    rw [he' y hy z]
    exact le_of_not_gt fun hbad => hz (.inr (hgets z
      (close_region hk hkb hC hc hb' o.hγ hγ hd hM' (by linarith : 3 ≤ M) le_rfl
        (h₁.trans h₃) (h₂.trans h₃) hs hw (hY.size _) x u hu' p v hbad)))
  exact ⟨U₀,hU₀,hpU'.trans (by have := Real.rpow_pos_of_pos hM' (-ξ); linarith),
    fun z hz u hu' => ⟨hsU z hz u hu',fun y hy => (hx ⟨y,hy⟩).elim⟩⟩


end Critical.Shield.Spatial.Quartic
end