import Critical.JointPeelTail
import Critical.JointPeelRange

/-! A single short-time Gaussian point condition controls both contact
tests, uniformly up to and including the last section. -/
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


private theorem points_time {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → UnitTorusOperator} {t s w N z₀ z₁ K c : ℝ} {hs : 0 < s} {ht : 0 < t}
    (h : s = t) (hp : SmallPoints μ V hs w N z₀ z₁ K c) :
    SmallPoints μ V ht w N z₀ z₁ K c := by subst t; exact hp

theorem peel_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (L B J : ℝ) (e : TailRange) :
    ∃ (e' : TailRange) (K : ℝ), 0 < K ∧ ∀ᶠ N in atTop,
    ∀ {m : Method q.setup} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j →
    PeelPoints a P j x e.f e.z K e.c → ∀ K', NearPoints a P j x e'.f e'.z K' e'.c := by
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,d,hD,hd,h'⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE e.strength e.rate
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨F,c,hF,hc,hc'⟩ := double_window hA hb e.strength hz (half_pos e.rate)
  refine ⟨⟨F,min e.z 1,c,hF,hz,hc⟩,K,hK,?_⟩
  filter_upwards [h,h',hg,eventually_ge_atTop (1:ℝ)] with N hm hm' hn hN
  intro m a ha he j hj x hx hp K'
  obtain ⟨hu,hv,hk⟩ := hm ha he hj hx
  have h₀ := hk (Force.peeling x) (by unfold radiusTime; ring)
  have h₁ := (hm' ha he hj hx).2.2 (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
  have hw := Real.exp_pos x
  have hmo (z : Space Ω) := hs x hu hd _ (h₁ z)
  rw [PeelPoints,ha] at hp
  have hr := hn hw hu (Force.peeling x) (min_le_right e.z 1) h₀ hmo
    (μ := supply P) (fun z hz => hp z ⟨hz.1,
      hz.2.trans (min_le_left _ _)⟩)
  have ht : radiusTime x/16 ≤ (Real.exp x)^2 := by
    unfold radiusTime
    linarith only [sq_nonneg (Real.exp x)]
  unfold NearPoints
  rw [ha]
  exact points_time (by change radiusTime x/16+radiusTime x/16 = radiusTime x/8; ring)
    (hc' hw (Force.peeling x) ht hN hv h₀ hr K')

theorem PeelControl.prefix (h : PeelControl W φ q m L B J rates e) :
    ∃ e' : TailRange, PrefixControl W φ q m L B J rates e' := by
  obtain ⟨e',K,hK,hp⟩ := peel_near W φ q L B J e
  refine ⟨e',fun K' _ => ?_⟩
  filter_upwards [h K hK,hp] with N hn hn'
  intro a ha he g A j hj x hx hcap hprior
  obtain ⟨ho,hh⟩ := hn a ha he j hj x hx hcap hprior
  exact ⟨ho,hn' ha he hj hx hh K'⟩

end Critical.Shield.Method
