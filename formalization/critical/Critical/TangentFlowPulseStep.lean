import Critical.TangentFlowPulsePrice
import Critical.TangentFlowPulseUpdate
import Critical.JointCellOrigin

/-! Transport of the physical entry moments with the measurement heat time kept fixed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000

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

variable {i : ℕ} {u t l A D K : ℝ}

def narrow (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (u : ℝ) (i : ℕ) (l A : ℝ) :=
  Arc.Rates (supply P) (peeling u) (Real.exp u) (courseField a i l) a.i.length A

def HalfSpan (u t : ℝ) := u ≤ t ∧ radiusTime t ≤ 2*radiusTime u

theorem HalfSpan.pair (ht : HalfSpan u t) :
    Real.exp u ≤ Real.exp t ∧ Real.exp t ≤ 2*Real.exp u := by
  refine ⟨Real.exp_le_exp.mpr ht.1,le_of_sq_le_sq (ht.2.trans ?_) (by positivity)⟩
  rw [radiusTime,mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem HalfSpan.sub (ht : HalfSpan u t) (ha : u ≤ l) (hb : l ≤ t) : HalfSpan u l :=
  ⟨ha,(pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hb) 2).trans ht.2⟩

theorem narrow_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a → ∀ {i}, i < a.r.k → priorSafe a P i →
      ∀ {u t}, t ∈ a.r.arc i → HalfSpan u t →
        Real.exp t ≤ 1 ∧ 2*Real.pi*Real.exp t ≤ 1 ∧
        ∀ p, Arc.Entries (supply P) p (peeling u) (Real.exp u) (courseField a i t) D := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Arc.fixed_range (b := 1/16) q (show (0:ℝ) < 1/32 by norm_num)
  have := Source.loss_nonneg γ
  refine ⟨1+2^16*(C*Source.loss γ),by positivity,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  filter_upwards [eventually_ge_atTop (2*N₀)] with N hn
  intro a ha ho i hi hs u t ht hw
  subst N
  let b := full (visit hi hs)
  have hr' := on_track hi hs ht
  have hu := exp_le a ht
  have hπ : 2*Real.pi*Real.exp t ≤ 1 := by
    have hn' : N₀ ≤ a.N := by linarith only [hn,ho.origin.high]
    exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (b.interval hr').2)
      (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ a.N hn' a.i ho.origin.start.low).patch a.r _ hi)
  refine ⟨hu,hπ,fun p => ?_⟩
  have hm := (ho.control_stationary hmv hi.le ht).1.meas
  rw [on_field ho.origin hi hs ht] at hm ⊢
  obtain ⟨hr,hρ⟩ := hw.pair
  have hf := pow_le_pow_left₀ (Real.exp_pos u).le hr 2
  have hl := hw.2
  have h₃ : 4*(radiusTime u/16) ≤ 1 := by
    unfold radiusTime
    linarith only [hf,pow_le_one₀ (Real.exp_pos _).le hu (n:=2)]
  have he := h b ho.origin (le_refl i) hr' hu hπ (peeling u)
    (by unfold radiusTime at hl ⊢; linarith only [hl])
    (by unfold radiusTime; linarith only [hf]) h₃
  exact Arc.uniform_range (Real.exp_pos _) hγ hc hr hρ hm he

theorem narrow_arc (hK : 1 ≤ K) (h : Arc.Lateral K)
    (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hi : i < a.r.k) (hs : priorSafe a P i)
    (hl : l ∈ a.r.arc i) (ht : t ∈ a.r.arc i) (hul : u ≤ l) (hlt : l ≤ t)
    (hw : HalfSpan u t) (hn : 1 ≤ a.i.length) (hA : 0 < A) (hD : 0 < D)
    (hu : Real.exp t ≤ 1) (hπ : 2*Real.pi*Real.exp t ≤ 1)
    (hV : narrow a P u i l A)
    (hU : ∀ p, Arc.Entries (supply P) p (peeling u) (Real.exp u) (courseField a i t) D) :
    narrow a P u i t (Arc.upgrade K A D) := by
  let b := full (visit hi hs)
  have hl' := on_track hi hs hl
  have hr' := on_track hi hs ht
  have h₁ := (path_scales hi hs hl ht hlt).2.2.1
  have hm := (ho.control_stationary hmv hi.le hl).1.meas
  have hm' := (ho.control_stationary hmv hi.le ht).1.meas
  unfold narrow at hV ⊢
  rw [on_field ho.origin hi hs hl] at hV hm
  rw [on_field ho.origin hi hs ht] at hm' hU ⊢
  obtain ⟨G,hG,_,hM⟩ := ho.origin.reference i
  exact Arc.Lateral.update (μ := supply P) (V := b.field i l) (U := b.field i t)
    hK h hG hM hul hlt h₁ hw.2 hu hπ (Arc.change b ho.origin (le_refl i) hl' hr')
    hm hm' (b.field_symm ho.origin (le_refl i) hl') (b.field_symm ho.origin (le_refl i) hr')
    hA hD hn hV hU

end PointCut
end Critical.Shield.Method

