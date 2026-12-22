import Critical.SpatialRestartModerateResidual
import Critical.JointPeelControl
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance moderatePointsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem moderate_points (h : PeelControl W φ q m L B J rates e)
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
      (courseField a j x ω) u v} ≤ 2*Real.exp (-(c*(N*R)*z^2)) + 1/N^100 := by
  obtain ⟨c,hc,h₁⟩ := moderate_tail W φ m L B J rates hmv
  refine ⟨c,hc,?_⟩
  intro D hD
  obtain ⟨K,hK,h₂⟩ := moderate_residual W φ m L B J e hm hmv hl hb he hD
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
