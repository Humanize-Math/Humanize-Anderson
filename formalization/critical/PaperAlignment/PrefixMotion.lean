import PaperAlignment.PrefixGrowth
import Critical.JointCellMotion

/-! Continuation through any (possibly shortened) physical mesh interval. -/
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


theorem motion_thermal {σ : ℝ} (hσ : 0 < σ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hmv : MovingProbes m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a → ∀ {i}, i ≤ a.r.k → priorSafe a P i →
      ∀ {l}, l ∈ a.r.arc i → ∀ {r}, r ∈ a.r.arc i → l ≤ r →
      ∀ {t : ℝ} (ht : 0 < t), σ*(Real.exp r)^2 ≤ t → t ≤ radiusTime l/16 →
      ∀ {A E : ℝ}, 0 ≤ A → 0 < E →
      Arc.Band (supply P) ht (Real.exp l) (courseField a i l) n A E →
      Arc.Band (supply P) ht (Real.exp r) (courseField a i r) n (C*A) (C*E) := by
  obtain ⟨K,hK,h⟩ := Arc.thermal_advance
  obtain ⟨C,γ,hc,hγ,hc'⟩ := Arc.fixed_range (b := 1/16) q hσ
  let D := 1+2^16*(C*Source.loss γ)
  have hD : 0 < D := by
    have := Source.loss_nonneg γ
    unfold D
    positivity
  have hk := zero_lt_one.trans_le hK
  have hg := Arc.growth_ge hk hD
  have hh : 1 ≤ 64*Arc.growth K D := by linarith
  refine ⟨64*Arc.growth K D,hh,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*N₀)] with N hN hn
  intro a ha' ho i hi hs l hl r hr hlr t ht ht₁ ht₂ A E hA hE hv
  subst N
  rcases hi.eq_or_lt with he|hi
  · rw [he,a.r.last_arc,Set.mem_singleton_iff] at hl hr
    rw [← hl] at hr
    subst r
    exact hv.mono (Real.exp_pos _) a.i.length_pos hA hE
      (le_mul_of_one_le_left hA hh) (le_mul_of_one_le_left hE.le hh)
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
  rw [on_field ho.origin hi hs hl] at hv hm
  rw [on_field ho.origin hi hs hr] at hm' ⊢
  have h₂ := hc' b ho.origin (le_refl i) hr' hu hπ ht ht₁
    (by unfold radiusTime at ht₂; linarith only [hf,ht₂])
    (by unfold radiusTime at ht₂ h₃; linarith only [hf,ht₂,h₃])
  have hU (p : ℕ) : Arc.Entries (supply P) p ht (Real.exp l) (b.field i r) D :=
    Arc.uniform_range hw hγ hc hwr hρ hm' h₂
  obtain ⟨G,hG,_,hM⟩ := ho.origin.reference i
  have hv' := Arc.ThermalAdvance.once (μ := supply P) (V := b.field i l) (U := b.field i r)
    hk h hG hM hlr h₁ hst hu hπ (Arc.change b ho.origin (le_refl i) hl' hr')
    hm hm' (b.field_symm ho.origin (le_refl i) hl') (b.field_symm ho.origin (le_refl i) hr')
    ht ht₂ hA hD a.i.length_pos hE hv hU
  have hg' := zero_lt_one.trans_le hg
  rw [mul_assoc (64:ℝ) _ A,mul_assoc (64:ℝ) _ E]
  exact hv'.scale hw a.i.length_pos (mul_nonneg hg'.le hA) (mul_pos hg' hE) hwr hρ

end PointCut
end Critical.Shield.Method
