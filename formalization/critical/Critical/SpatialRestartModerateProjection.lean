import Critical.SpatialRestartModerateRaw
import Critical.SpatialRestartModerateOrigin
import Critical.JointPointCut
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance moderateProjection : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force

def TiltedCut (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (x r D c : ℝ) :=
  ∀ {z : ℝ}, 1/a.i.length ≤ z → z ≤ 1 →
  ∀ u v : UnitTorus, dist u v/r ≤ D*(1+Real.log a.i.length) → ∀ {s : ℝ} (hs : 0 < s),
    s = r^2/16 → ∀ {R : ℝ}, 1 ≤ R → R ≤ a.i.length → R ≤ Real.exp (dist u v/r) →
    (supply P).real {ω | z/4 < |Point.linear (supply P) (courseField a j x) hs r u v ω|} ≤
      2*Real.exp (-(c*(a.i.length*R)*z^2))

theorem tilted_cut (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D : ℝ}, 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    LowOrders a P j x (coupling a.i.strength a.i.ε) rates →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → Real.exp x = N^(-20:ℝ)*r →
      TiltedCut a P j x r D c := by
  obtain ⟨C,H,hC,hH,hh⟩ := cut_bounds W φ m L B J
  obtain ⟨A,b,hA,hb,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hL : 0 ≤ rates.L := zero_le_one.trans rates.large
  have hM : 0 ≤ rates.L*(2*Real.pi)^2/2 := by positivity
  obtain ⟨c,hc,h⟩ := Point.moderate_origin hC hH hM
  refine ⟨c,hc,?_⟩
  intro D hD
  filter_upwards [hh,hk,h hA hb hD] with N hn hn' hd
  intro a ha he j hj hs x hx ho r hr hr' hρ
  subst N
  obtain ⟨_,hv,hv'⟩ := hn' rfl he hj.le hx
  have hk := hv' (peeling x) (by unfold radiusTime; ring)
  obtain ⟨k⟩ := he.kernel hm hj hx hv hA hb hk
  obtain ⟨hw,hp⟩ := hn rfl he hj hs hx
  have hvar := ho.variance he k
  intro z hz hz' u v hsep s hs' hs'' R hR hr₀ hd₀
  rw [Point.Stationary.tail (he.stationary hm hj.le hx)]
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  exact hd k φ hr hr' hρ rfl hk (hw k) hvar hp hz hz' (v-u) (heq ▸ hsep) hs' hs'' hR hr₀ (heq ▸ hd₀)

namespace PointCut

private theorem moderate_mono {c d L z : ℝ} (h : d ≤ c) (hL : 0 < L) :
    2*Real.exp (-(c*L*z^2)) ≤ 2*Real.exp (-(d*L*z^2)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hL.le)
      (sq_nonneg _)))) (by norm_num)

theorem moderate_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D : ℝ}, 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → ∀ {z}, 1/N ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
    ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp (dist u v/Real.exp x) →
    ∀ s : PointCut a j x, (supply P).real {ω | z/4 < |s.projection W φ u v ω|} ≤
      2*Real.exp (-(c*(N*R)*z^2)) := by
  obtain ⟨c,hc,h⟩ := tilted_cut W φ m L B J rates hm
  obtain ⟨d,hd,h'⟩ := Point.moderate_bare
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro D hD
  filter_upwards [h hD,eventually_ge_atTop (1:ℝ)] with N hn hl
  intro a ha he j hj hs ho x hx z hz hz' u v hsep R hR hr₀ hd₀ s
  subst N
  have hr := Real.exp_pos x
  have hu := exp_le a hx
  cases s with
  | initial _ =>
    exact (h' W φ a.i he.strength hr hu ((one_div_pos.mpr a.i.length_pos).trans_le hz)
      (peeling x) rfl u v hR hd₀).trans (moderate_mono (min_le_right c d) (mul_pos a.i.length_pos (zero_lt_one.trans_le hR)))
  | mesh k hk h₀ h₁ =>
    have hb : priorSafe a P k := fun i hi => hs i (hi.trans hk)
    have ht : fineTime a x ∈ a.r.arc k := ⟨h₀,h₁.le⟩
    exact (hn rfl he (hk.trans_le hj) hb ht (ho k hk _ ht) hr hu (fineTime_eq a x)
      hz hz' u v hsep (peeling x) rfl hR hr₀ hd₀).trans (moderate_mono (min_le_left c d) (mul_pos a.i.length_pos (zero_lt_one.trans_le hR)))

end PointCut
end Critical.Shield.Method
