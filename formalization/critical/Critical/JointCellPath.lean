import Critical.JointScanMultiplier
import Critical.JointCellPulse
import Critical.JointCellArcFields

/-! Locality for continuous changes measured at the heat time of
the earlier endpoint. The loss is at most the sixth power of two. -/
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


open Scan Force
variable {i : ℕ} {l r : ℝ}

def visit (hi : i < a.r.k) (hs : priorSafe a P i) :
    Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
  ⟨a,trivial,i,hi,(a.r.tiles i).label 0,fun j h => (hs j h).safe⟩

theorem on_track (hi : i < a.r.k) (hs : priorSafe a P i) (hl : l ∈ a.r.arc i) :
    l ∈ Icc ((full (visit hi hs)).logRadius i) ((full (visit hi hs)).logRadius (i+1)) := by
  rw [Mesh.arc,Mesh.logPoint,Mesh.logPoint,min_eq_left hi.le,min_eq_left hi] at hl
  exact hl

theorem on_field (ho : a.Origin W φ L B) (hi : i < a.r.k) (hs : priorSafe a P i)
    (hl : l ∈ a.r.arc i) :
    courseField a i l = (full (visit hi hs)).field i l :=
  track_field (full (visit hi hs)) ho (le_refl i) (on_track hi hs hl)

theorem path_scales (hi : i < a.r.k) (hs : priorSafe a P i)
    (hl : l ∈ a.r.arc i) (hr : r ∈ a.r.arc i) (hlr : l ≤ r) :
    radiusTime r ≤ 2*radiusTime l ∧ Real.exp r ≤ 2*Real.exp l ∧ r-l ≤ 1 ∧
    a.r.t i ≤ (Real.exp r)^2 ∧ 4*(radiusTime l/16) ≤ 1 := by
  let b := full (visit hi hs)
  have he : a.r.t i ≤ (Real.exp l)^2 := (b.interval (on_track hi hs hl)).1
  have he' : (Real.exp r)^2 ≤ a.r.t (i+1) := (b.interval (on_track hi hs hr)).2
  have hu : 1+q.setup.g ≤ 2 := by linarith only [q.setup.step,q.setup.small]
  have h₀ : (Real.exp r)^2 ≤ 2*(Real.exp l)^2 :=
    he'.trans ((a.r.step _ hi).2.trans (mul_le_mul hu he (a.r.pos i).le (by norm_num)))
  have h₁ : Real.exp r ≤ 2*Real.exp l := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₀,sq_nonneg (Real.exp l)]
  have h₂ : Real.exp (r-l) ≤ 2 := by
    rwa [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
  have h₃ := (Real.exp_le_exp.mpr hlr).trans (exp_le a hr)
  exact ⟨h₀,h₁,by linarith only [h₂,Real.add_one_le_exp (r-l)],
    (b.interval (on_track hi hs hr)).1,
    by unfold radiusTime; linarith only [pow_le_one₀ (Real.exp_pos l).le h₃ (n:=2)]⟩

private theorem dilate {F : Tape i → OffBall.Test} {w ρ H γ : ℝ} (h : Local F w H γ)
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

def motion (a : Course (Space Ω) m) (i : ℕ) (l r : ℝ) (z : Space Ω) :=
  courseField a i r z - courseField a i l z

theorem motion_tape (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → a.i.length = n → ∀ i, i < a.r.k → priorSafe a P i →
      ∀ l ∈ a.r.arc i, ∀ r ∈ a.r.arc i, l ≤ r →
      HasTape W φ m a i (Real.exp r) H γ (Source.raw (peeling l) ∘ motion a i l r) := by
  obtain ⟨H,γ,N,hH,hγ,h⟩ := Scan.tape_sources (L := L) (B := B) W φ m hm
    (by norm_num : (0:ℝ) < 1/32) (1/16)
  refine ⟨2*(64*H),γ,by positivity,hγ,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a ho ha i hi hs l hl r hr hlr
  subst n
  let b := full (visit hi hs)
  obtain ⟨h₀,h₁,_,_,h₂⟩ := path_scales hi hs hl hr hlr
  have he := pow_le_pow_left₀ (Real.exp_pos l).le (Real.exp_le_exp.mpr hlr) 2
  obtain ⟨F,hF,hf,hf'⟩ := h ho hn b i (le_refl i) l (on_track hi hs hl) (peeling l)
    (by unfold radiusTime; linarith only [sq_nonneg (Real.exp l)])
    (by unfold radiusTime; linarith only) h₂
  obtain ⟨G,hG,hg,hg'⟩ := h ho hn b i (le_refl i) r (on_track hi hs hr) (peeling l)
    (by unfold radiusTime at *; linarith only [h₀])
    (by unfold radiusTime; linarith only [he]) h₂
  have hc := (Source.Boot.larger hg (Real.exp_pos _) (show H ≤ 64*H by linarith only [hH])).sub
    (dilate hf (Real.exp_pos _) (Real.exp_le_exp.mpr hlr) h₁ hH hγ)
  refine ⟨fun u => G u - F u,hG.sub hF,hc,?_⟩
  have fh : Source.raw (peeling l) ∘ b.field i l = F ∘ m.data W φ a.i a.r i := hf'
  have gh : Source.raw (peeling l) ∘ b.field i r = G ∘ m.data W φ a.i a.r i := hg'
  change _ = (fun z => (G ∘ m.data W φ a.i a.r i) z - (F ∘ m.data W φ a.i a.r i) z)
  rw [← gh,← fh]
  unfold b
  funext z
  ext ⟨x,y⟩
  simp only [Function.comp_apply,ContinuousMap.sub_apply,Source.raw,ContinuousMap.coe_mk,
    motion,on_field ho hi hs hl,on_field ho hi hs hr,physicalHeatSmoothedKernel,
    ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
end PointCut
end Critical.Shield.Method
