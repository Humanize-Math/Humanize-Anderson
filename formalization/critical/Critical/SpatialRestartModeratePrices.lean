import Critical.SpatialRestartModerateCells
import Critical.JointCellSmall
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance moderatePricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force
local instance moderatePricesSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

theorem moderate_flow_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ N in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W φ q m L B J a →
      ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold e.f N 4 = z → z ≤ e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      ∀ i ∈ Finset.Ico s.first (j+1),
        (supply P).real {ω | moderateFloor N/16*fraction j i < |s.flow P u v i ω|} ≤
          4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨K₀,D,h₀,hD,hleft⟩ := left_entries W φ m L B J hm hmv e he
  obtain ⟨A,hA,hp⟩ := motion_price W φ m L B J hmv hD
  obtain ⟨H,γ,hH,hγ,ht⟩ := motion_tape W φ m (L+1) B hm
  refine ⟨K₀,h₀,?_⟩
  intro K hK
  obtain ⟨C,hC,hh⟩ := at_fixed W φ m hl hb hH hγ hA (h₀.le.trans hK) 8
  have h := moderate_arc P m (zero_lt_one.trans_le hC) e.strength hd 8 16
  filter_upwards [hleft,hp,ht,h,eventually_ge_atTop (1:ℝ)] with N hL hp' ht' h' hn
  intro a ha ho j hj hs rates past x hx s z hz hs₂ u v hsep i hi
  subst N
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
  have hi' := Nat.le_of_lt_succ hi₁
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.interval hi₀ hi' hx
  have hz' := (threshold e.strength hn).trans_le hz.le
  rcases (hi'.trans hj).eq_or_lt with heq|hii
  · have hlast : a.r.arc i = {a.r.logPoint i} := by rw [heq,a.r.last_arc]
    rw [hlast,Set.mem_singleton_iff] at h₁ h₂
    have hu := fraction_pos hi'
    simp only [flow,h₁,h₂,sub_self,abs_zero,not_lt.mpr
      (by have := a.i.length_pos;unfold moderateFloor;positivity : 0 ≤ moderateFloor a.i.length/16*fraction j i),Set.setOf_false,measureReal_empty]
    positivity
  have hs' : priorSafe a P i := fun t h => hs t (h.trans_le hi')
  have h₅ := hL rfl ho (hz.le.trans hs₂) hs hK past hx s i hi₀ hi' hii
  have h₆ := hp' rfl ho hii hs' h₁ h₂ h₃ h₅
  have h₇ := ht' ho.origin rfl i hii hs' _ h₁ _ h₂ h₃
  have hc := (ho.control_stationary hmv hii.le h₂).1
  have hd' := (ho.control_stationary hmv hii.le h₁).1
  have hcov := (covariant ho hmv hii.le h₂).sub (covariant ho hmv hii.le h₁)
  have hstat : Point.Stationary (supply P) (motion a i (s.left i) (right a j x i)) :=
    hcov.stationary
  have hflow : s.flow P u v i =
      Point.linear (supply P) (motion a i (s.left i) (right a j x i)) (peeling x)
        (Real.exp x) u v := linear_sub hc hd' (peeling x) (Real.exp x) u v
  rw [hflow,hstat.tail]
  refine h' rfl hj hx s hz.symm (hs₂.trans he) hi (Classical.choice ?_)
  rw [ratioAt,Real.exp_sub]
  have h₈ := (path_scales hii hs' h₁ h₂ h₃).2.2.2.1
  have h₉ : radiusTime (s.left i)/16 ≤ (Real.exp (right a j x i))^2/16 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr h₃) 2) (by norm_num)
  rw [dist_comm,dist_eq_norm] at hsep
  exact hh ho.origin hn (Real.exp_pos _) (Real.exp_le_exp.mpr h₄) (exp_le a hx)
    (peeling x) rfl (V := motion a i (s.left i) (right a j x i))
    (fun f => (hc.meas f).sub (hd'.meas f)) (peeling _) h₉ h₆
    (fun _ => ⟨i,hii,h₈,h₇⟩) hz' (hs₂.trans he) (v-u) hsep


theorem moderate_jump_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (J : ℝ)
    (hl : 0 ≤ L+1) (hb : 0 < B) (hm : m.Profiles) (hmv : MovingProbes m)
    {d f K : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ {j}, j ≤ a.r.k → priorSafe a P j →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold f N 4 = z → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      ∀ i ∈ Finset.Ico s.first j,
      (supply P).real {ω | moderateFloor N/16*fraction j i < |jump P u v a x i ω|} ≤
        4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨A,hA,hp⟩ := pulse_price W φ m (L+1) B hm
  obtain ⟨H,γ,hH,hγ,ht⟩ := pulse_tape W φ m (L+1) B hm
  obtain ⟨C,hC,hh⟩ := at_origin W φ m hl hb hH hγ hA hK 8
  have h := moderate_arc P m (zero_lt_one.trans_le hC) hf hd 8 16
  filter_upwards [hp,ht,h,eventually_ge_atTop (1:ℝ)] with N hp' ht' h' hn
  intro a ha ho j hj hs x hx s z hz hu u v hsep i hi
  subst N
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
  have hi' := hi₁.trans_le hj
  have hs' : priorSafe a P (i+1) := fun l hl => hs l (hl.trans_le hi₁)
  have hc := (ho.control_stationary hmv hi' (a.r.arc_left (i+1))).1
  have hd' := (ho.control_stationary hmv hi'.le (a.r.arc_right i)).1
  have hcov := (covariant ho hmv hi' (a.r.arc_left (i+1))).sub
    (covariant ho hmv hi'.le (a.r.arc_right i)).lift
  have hstat : Point.Stationary (supply P) (pulseField a i) := hcov.stationary
  have hjump : jump P u v a x i =
      Point.linear (supply P) (pulseField a i) (peeling x) (Real.exp x) u v :=
    linear_sub hc hd' (peeling x) (Real.exp x) u v
  rw [hjump,hstat.tail]
  have hi₂ : i ∈ Finset.Ico s.first (j+1) :=
    Finset.mem_Ico.mpr ⟨hi₀,hi₁.trans (Nat.lt_succ_self j)⟩
  refine h' rfl hj hx s hz.symm hu hi₂ (Classical.choice ?_)
  rw [ratioAt,right,if_neg hi₁.ne,Real.exp_sub]
  have hhx : Real.exp (a.r.logPoint (i+1)) ≤ Real.exp x :=
    Real.exp_le_exp.mpr ((a.r.logPoint_mono hi₁).trans hx.1)
  have hz' := (threshold hf hn).trans_le hz.le
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  obtain ⟨cell⟩ := hh ho.origin hn (Real.exp_pos _) hhx (exp_le a hx) (peeling x) rfl
    (V := pulseField a i) (fun f => (hc.meas f).sub (hd'.meas f))
    (by intro t ht; exact hp' ho.origin rfl i hi' hs' 8 ht) (by
      intro hsmall
      have hi₃ : i+1 < a.r.k := by
        by_contra! hle
        have hj' : j = a.r.k := le_antisymm hj (hle.trans hi₁)
        rw [hj',a.r.last_arc,Set.mem_singleton_iff] at hx
        rw [le_antisymm hi' hle,← hx] at hsmall
        linarith only [hsmall,Real.exp_pos x]
      refine ⟨i+1,hi₃,?_,ht' ho.origin rfl i hi₃ hs'⟩
      rw [Mesh.logPoint,min_eq_left hi',Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),
        Real.sq_sqrt (a.r.pos _).le])
    hz' hu (v-u) (heq ▸ hsep)
  exact ⟨cell⟩

end PointCut
end Critical.Shield.Method
