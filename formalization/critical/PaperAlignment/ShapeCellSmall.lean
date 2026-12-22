import Critical.JointCellSmall
import PaperAlignment.ShapeCellLeft
import PaperAlignment.ShapeCellCost
import PaperAlignment.ShapeCellOrigin
import PaperAlignment.ShapeCellMotion

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance segSmallSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Force




def SegmentPointStepFrom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ)
    (rates : Contact.Rates) (e : TailRange) (K₀ : ℝ) : Prop :=
  ∀ K > 0, K₀ ≤ K → ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := κ * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x → PeelPoints a P j x e.f e.z K e.c

def SegmentSmallFrom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ)
    (rates : Contact.Rates) (e : TailRange) (d K₀ : ℝ) : Prop :=
  ∀ K > 0, K₀ ≤ K → ∃ η > 0, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := κ * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x →
      ∀ s : PointCut a j x, ∀ {z}, roughThreshold e.f N 4 ≤ z → z ≤ min η e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) → Charges s W (segment φ χ t₀ ht₀) u v z d


theorem segment_flow_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ η > 0, ∀ᶠ N in atTop,
      ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
      ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold e.f N 4 ≤ z → z ≤ η → z ≤ e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      ∀ i ∈ Finset.Ico s.first (j+1),
        (supply P).real {ω | z/16*fraction j i < |s.flow P u v i ω|} ≤
          4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨K₀,D,h₀,hD,hleft⟩ := segment_left_entries W φ χ m L B J hm hmv e he
  obtain ⟨A,hA,hp⟩ := segment_motion_price W φ χ m L B J hmv hD
  obtain ⟨H,γ,hH,hγ,ht⟩ := segment_motion_tape W φ χ m (L+1) B hm
  refine ⟨K₀,h₀,?_⟩
  intro K hK
  obtain ⟨C,hC,hh⟩ := segment_at_fixed W φ χ m hl hb hH hγ hA (h₀.le.trans hK) 8
  obtain ⟨η,hη,h⟩ := charge_cell P m (zero_lt_one.trans_le hC) e.strength hd 8 16
  refine ⟨η,hη,?_⟩
  filter_upwards [hleft,hp,ht,h,eventually_ge_atTop (1:ℝ)] with N hL hp' ht' h' hn
  intro t₀ ht₀ a ha ho j hj hs rates past x hx s z hz hs₁ hs₂ u v hsep i hi
  subst N
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
  have hi' := Nat.le_of_lt_succ hi₁
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.interval hi₀ hi' hx
  have hz' := (threshold e.strength hn).trans_le hz
  rcases (hi'.trans hj).eq_or_lt with heq|hii
  · have hlast : a.r.arc i = {a.r.logPoint i} := by rw [heq,a.r.last_arc]
    rw [hlast,Set.mem_singleton_iff] at h₁ h₂
    have hu := fraction_pos hi'
    simp only [flow,h₁,h₂,sub_self,abs_zero,not_lt.mpr
      (by positivity : 0 ≤ z/16*fraction j i),Set.setOf_false,measureReal_empty]
    positivity
  have hs' : priorSafe a P i := fun t h => hs t (h.trans_le hi')
  have h₅ := hL ht₀ rfl ho (hz.trans hs₂) hs hK past hx s i hi₀ hi' hii
  have h₆ := hp' ht₀ rfl ho hii hs' h₁ h₂ h₃ h₅
  have h₇ := ht' ht₀ ho.origin rfl i hii hs' _ h₁ _ h₂ h₃
  have hc := (ho.control_stationary hmv hii.le h₂).1
  have hd' := (ho.control_stationary hmv hii.le h₁).1
  have hcov := (covariant ho hmv hii.le h₂).sub (covariant ho hmv hii.le h₁)
  have hstat : Point.Stationary (supply P) (motion a i (s.left i) (right a j x i)) :=
    hcov.stationary
  have hflow : s.flow P u v i =
      Point.linear (supply P) (motion a i (s.left i) (right a j x i)) (peeling x)
        (Real.exp x) u v := linear_sub hc hd' (peeling x) (Real.exp x) u v
  rw [hflow,hstat.tail]
  refine h' rfl hj hx s hz hs₁ (hs₂.trans he) hi (Classical.choice ?_)
  rw [ratioAt,Real.exp_sub]
  have h₈ := (path_scales hii hs' h₁ h₂ h₃).2.2.2.1
  have h₉ : radiusTime (s.left i)/16 ≤ (Real.exp (right a j x i))^2/16 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr h₃) 2) (by norm_num)
  rw [dist_comm,dist_eq_norm] at hsep
  exact hh ht₀ ho.origin hn (Real.exp_pos _) (Real.exp_le_exp.mpr h₄) (exp_le a hx)
    (peeling x) rfl (V := motion a i (s.left i) (right a j x i))
    (fun f => (hc.meas f).sub (hd'.meas f)) (peeling _) h₉ h₆
    (fun _ => ⟨i,hii,h₈,h₇⟩) hz' (hs₂.trans he) (v-u) hsep

theorem segment_small_from (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ rates : Contact.Rates, SegmentSmallFrom W φ χ m L B J κ rates e d K₀ := by
  obtain ⟨K₀,h₀,h⟩ := segment_flow_cost W φ χ m L B J e hm hmv hl hb he hd
  refine ⟨K₀,h₀,?_⟩
  intro rates K hK hk
  obtain ⟨u,hu,h₁⟩ := segment_initial_cost W φ χ m J hl hb hm hmv hd e.strength hK.le
  obtain ⟨v,hv,h₂⟩ := h K hk
  obtain ⟨w,hw,h₃⟩ := segment_jump_cost W φ χ m J hl hb hm hmv hd e.strength hK.le
  refine ⟨min u (min v w),by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃] with N h₁' h₂' h₃'
  intro t₀ ht₀ a ha ho _ _ j hj x hx _ hs past _ s z hz hsmall y t ht
  subst N
  obtain ⟨hu',he'⟩ := le_min_iff.mp hsmall
  obtain ⟨hmin,hmax⟩ := le_min_iff.mp hu'
  obtain ⟨hv',hw'⟩ := le_min_iff.mp hmax
  exact ⟨h₁' ht₀ rfl ho hx s hz hmin (he'.trans he) y t ht,
    h₂' ht₀ rfl ho hj hs past hx s hz hv' he' y t ht,
    h₃' ht₀ rfl ho hj hs hx s hz hw' (he'.trans he) y t ht⟩

end PointCut
end Critical.Shield.Method
