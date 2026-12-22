import Critical.JointPointPatches

/-! The screened linear estimate at all small heights, without
a roughness hypothesis. The constants are selected before the height
and before the size of the logarithmic observation window. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force

def LinearCut (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (x r f D c : ℝ) :=
  ∀ {z : ℝ}, roughThreshold f a.i.length 4 ≤ z → z ≤ 1 →
  ∀ u v : UnitTorus, dist u v/r ≤ D*(1+|Real.log z|) → ∀ {s : ℝ} (hs : 0 < s),
    s = r^2/16 →
    (supply P).real {ω | z/4 < |Point.linear (supply P) (courseField a j x) hs r u v ω|} ≤
      2*Real.exp (-(c*a.i.length*z^2))

theorem linear_cut (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    LowOrders a P j x (coupling a.i.strength a.i.ε) rates →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → Real.exp x = N^(-20:ℝ)*r →
      LinearCut a P j x r f D c := by
  obtain ⟨C,H,hC,hH,hh⟩ := cut_bounds W φ m L B J
  obtain ⟨A,b,hA,hb,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hL : 0 ≤ rates.L := zero_le_one.trans rates.large
  have hM : 0 ≤ rates.L*(2*Real.pi)^2/2 := by positivity
  obtain ⟨c,hc,h⟩ := Point.origin hC hH hM
  refine ⟨c,hc,?_⟩
  intro f D hf hD
  filter_upwards [hh,hk,h hA hb hD hf] with N hn hn' hd
  intro a ha he j hj hs x hx ho r hr hr' hρ
  subst N
  obtain ⟨_,hv,hv'⟩ := hn' rfl he hj.le hx
  have hk := hv' (peeling x) (by unfold radiusTime; ring)
  obtain ⟨k⟩ := he.kernel hm hj hx hv hA hb hk
  obtain ⟨hw,hp⟩ := hn rfl he hj hs hx
  have hvar := ho.variance he k
  intro z hz hz' u v hsep s hs' hs''
  rw [Point.Stationary.tail (he.stationary hm hj.le hx)]
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  exact hd k φ hr hr' hρ rfl hk (hw k) hvar hp hz hz' (v-u) (heq ▸ hsep) hs' hs''

end Critical.Shield.Method
