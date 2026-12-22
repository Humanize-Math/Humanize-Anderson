import Critical.JointCellFixed
import Critical.JointCellLeft
import Critical.JointCellMotion

/-! Payment of a continuous change. The earlier heat time and
the later mesh scale are deliberately kept separate. -/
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

open Force

theorem flow_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ η > 0, ∀ᶠ N in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W φ q m L B J a →
      ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold e.f N 4 ≤ z → z ≤ η → z ≤ e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      ∀ i ∈ Finset.Ico s.first (j+1),
        (supply P).real {ω | z/16*fraction j i < |s.flow P u v i ω|} ≤
          4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨K₀,D,h₀,hD,hleft⟩ := left_entries W φ m L B J hm hmv e he
  obtain ⟨A,hA,hp⟩ := motion_price W φ m L B J hmv hD
  obtain ⟨H,γ,hH,hγ,ht⟩ := motion_tape W φ m (L+1) B hm
  refine ⟨K₀,h₀,?_⟩
  intro K hK
  obtain ⟨C,hC,hh⟩ := at_fixed W φ m hl hb hH hγ hA (h₀.le.trans hK) 8
  obtain ⟨η,hη,h⟩ := charge_cell P m (zero_lt_one.trans_le hC) e.strength hd 8 16
  refine ⟨η,hη,?_⟩
  filter_upwards [hleft,hp,ht,h,eventually_ge_atTop (1:ℝ)] with N hL hp' ht' h' hn
  intro a ha ho j hj hs rates past x hx s z hz hs₁ hs₂ u v hsep i hi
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
  have h₅ := hL rfl ho (hz.trans hs₂) hs hK past hx s i hi₀ hi' hii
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
  refine h' rfl hj hx s hz hs₁ (hs₂.trans he) hi (Classical.choice ?_)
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

end PointCut
end Critical.Shield.Method
