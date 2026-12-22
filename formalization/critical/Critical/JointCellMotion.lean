import Critical.JointCellPrior
import Critical.JointCellAdvanceMoment

/-! Quadratic gain for the actual unmarked change between any two
times in a single mesh arc, with the whole earlier history fixed. -/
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


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

theorem motion_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hmv : MovingProbes m) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a → ∀ {i}, i < a.r.k → priorSafe a P i →
      ∀ {l}, l ∈ a.r.arc i → ∀ {r}, r ∈ a.r.arc i → l ≤ r →
      Entry (supply P) (courseField a i l) l n A →
      Source.Moments (supply P) id (Source.raw (peeling l) ∘ motion a i l r)
        (Real.exp r) n C 8 := by
  obtain ⟨K,hK,h⟩ := Arc.advances
  obtain ⟨C,γ,hc,hγ,hc'⟩ := Arc.fixed_range (b := 1/16) q (show (0:ℝ) < 1/32 by norm_num)
  let D := 1+2^16*(C*Source.loss γ)
  have hD : 0 < D := by
    have := Source.loss_nonneg γ
    unfold D
    positivity
  have hk := zero_lt_one.trans_le hK
  have ha : 0 ≤ 8*(K*A*Arc.upgrade K A D) := by unfold Arc.upgrade; positivity
  refine ⟨64*(8*(K*A*Arc.upgrade K A D)),mul_nonneg (by norm_num) ha,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*N₀)] with N hN hn
  intro a ha' ho i hi hs l hl r hr hlr hv
  subst N
  let b := full (visit hi hs)
  have hl' := on_track hi hs hl
  have hr' := on_track hi hs hr
  have hu := exp_le a hr
  have hπ : 2*Real.pi*Real.exp r ≤ 1 := by
    have hn' : N₀ ≤ a.N := by linarith only [hn,ho.origin.high]
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (b.interval hr').2)
      (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ a.N hn' a.i ho.origin.start.low).patch a.r _ hi)
  obtain ⟨hst,hρ,h₁,_,h₃⟩ := path_scales hi hs hl hr hlr
  have hw := Real.exp_pos l
  have hwr := Real.exp_le_exp.mpr hlr
  have hf := pow_le_pow_left₀ hw.le hwr 2
  have hm := (ho.control_stationary hmv hi.le hl).1.meas
  have hm' := (ho.control_stationary hmv hi.le hr).1.meas
  unfold motion
  rw [on_field ho.origin hi hs hl] at hv hm ⊢
  rw [on_field ho.origin hi hs hr] at hm' ⊢
  have h₂ := hc' b ho.origin (le_refl i) hr' hu hπ (peeling l)
    (by unfold radiusTime at hst ⊢; linarith only [hst])
    (by unfold radiusTime; linarith only [hf]) h₃
  have hU (p : ℕ) : Arc.Entries (supply P) p (peeling l) (Real.exp l) (b.field i r) D :=
    Arc.uniform_range hw hγ hc hwr hρ hm' h₂
  obtain ⟨G,hG,_,hM⟩ := ho.origin.reference i
  have hh := Arc.Advances.twice (μ := supply P) (V := b.field i l) (U := b.field i r)
    hK h hG hM hlr h₁ hst hu hπ (Arc.change b ho.origin (le_refl i) hl' hr')
    hm hm' (b.field_symm ho.origin (le_refl i) hl') (b.field_symm ho.origin (le_refl i) hr')
    hA hD hN hv hU
  exact Arc.Entries.moments hh hw hwr hρ (fun f => (hm' f).sub (hm f)) hN ha

end PointCut
end Critical.Shield.Method
