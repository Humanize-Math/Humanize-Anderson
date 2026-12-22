import Critical.JointCellMotion
import PaperAlignment.ShapePalette

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


open Scan Force
variable {i : ℕ} {l r : ℝ}

private theorem seg_dilate {F : Tape i → OffBall.Test} {w ρ H γ : ℝ} (h : Local F w H γ)
    (hw : 0 < w) (hρ : w ≤ ρ) (hr : ρ ≤ 2*w) (hh : 0 ≤ H) (hg : 0 < γ) :
    Local F ρ (64*H) γ := by
  have hρ' := hw.trans_le hρ
  have hu (D : ℝ) (hd : 0 ≤ D) : H*w⁻¹^6*Real.exp (-(γ*(D/w))) ≤
      64*H*ρ⁻¹^6*Real.exp (-(γ*(D/ρ))) := by
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hd hw hρ) hg.le))) (Real.exp_nonneg _) (by positivity)
    rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ'.le hr 6) hh).trans_eq (by ring)
  refine ⟨fun u x y => (h.decay u x y).trans (hu _ dist_nonneg),?_⟩
  intro R hR z u v he x y hx hy
  have hr' : 0 ≤ R := (show 0 ≤ ρ*(32*Real.pi) by positivity).trans
    ((le_div_iff₀ (by positivity : 0 < 32*Real.pi)).mp hR)
  exact (h.near _ (hρ.trans hR) z u v he x y hx hy).trans (hu _ hr')


theorem segment_motion_tape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.Origin W (segment φ χ t₀ ht₀) L B → a.i.length = n → ∀ i, i < a.r.k → priorSafe a P i →
      ∀ l ∈ a.r.arc i, ∀ r ∈ a.r.arc i, l ≤ r →
      HasTape W (segment φ χ t₀ ht₀) m a i (Real.exp r) H γ (Source.raw (peeling l) ∘ motion a i l r) := by
  obtain ⟨H,γ,N,hH,hγ,h⟩ := Scan.segment_tape_sources (L := L) (B := B) W φ χ m hm
    (by norm_num : (0:ℝ) < 1/32) (1/16)
  refine ⟨2*(64*H),γ,by positivity,hγ,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t₀ ht₀ a ho ha i hi hs l hl r hr hlr
  subst n
  let b := full (visit hi hs)
  obtain ⟨h₀,h₁,_,_,h₂⟩ := path_scales hi hs hl hr hlr
  have he := pow_le_pow_left₀ (Real.exp_pos l).le (Real.exp_le_exp.mpr hlr) 2
  obtain ⟨F,hF,hf,hf'⟩ := h ht₀ ho hn b i (le_refl i) l (on_track hi hs hl) (peeling l)
    (by unfold radiusTime; linarith only [sq_nonneg (Real.exp l)])
    (by unfold radiusTime; linarith only) h₂
  obtain ⟨G,hG,hg,hg'⟩ := h ht₀ ho hn b i (le_refl i) r (on_track hi hs hr) (peeling l)
    (by unfold radiusTime at *; linarith only [h₀])
    (by unfold radiusTime; linarith only [he]) h₂
  have hc := (Source.Boot.larger hg (Real.exp_pos _) (show H ≤ 64*H by linarith only [hH])).sub
    (seg_dilate hf (Real.exp_pos _) (Real.exp_le_exp.mpr hlr) h₁ hH hγ)
  refine ⟨fun u => G u - F u,hG.sub hF,hc,?_⟩
  have fh : Source.raw (peeling l) ∘ b.field i l = F ∘ m.data W (segment φ χ t₀ ht₀) a.i a.r i := hf'
  have gh : Source.raw (peeling l) ∘ b.field i r = G ∘ m.data W (segment φ χ t₀ ht₀) a.i a.r i := hg'
  change _ = (fun z => (G ∘ m.data W (segment φ χ t₀ ht₀) a.i a.r i) z - (F ∘ m.data W (segment φ χ t₀ ht₀) a.i a.r i) z)
  rw [← gh,← fh]
  unfold b
  funext z
  ext ⟨x,y⟩
  simp only [Function.comp_apply,ContinuousMap.sub_apply,Source.raw,ContinuousMap.coe_mk,
    motion,on_field ho hi hs hl,on_field ho hi hs hr,physicalHeatSmoothedKernel,
    ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]

end PointCut
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


local instance segMotionSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar


theorem segment_motion_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hmv : MovingProbes m) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ {i}, i < a.r.k → priorSafe a P i →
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
  intro t₀ ht₀ a ha' ho i hi hs l hl r hr hlr hv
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
