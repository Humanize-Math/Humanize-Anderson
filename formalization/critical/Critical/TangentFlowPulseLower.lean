import Critical.TangentFlowPulsePrefix
import Critical.TangentFlowPulseClimb

/-! Uniform heat observations on the whole interval [S/32,S/16].
The left edge is required to remain above the initial mesh time. -/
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


def BeforeRecord (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (rates : Contact.Rates)
    (a : Course (Space Ω) m) (j : ℕ) :=
  AdmissibleRecord W φ q m 2 B J a ∧ priorSafe a P j ∧
    withinCap a P (rates.height φ β J * (coupling a.i.strength a.i.ε)^2) j

theorem earlier_face {N τ : ℝ} (r : Mesh q.setup N τ) {j : ℕ}
    (hj : j < r.k) (ht : t ∈ r.arc j) (hu : r.logPoint 0 ≤ u)
    (hl : u ≤ t) (h : radiusTime t = 2*radiusTime u) :
    r.firstFace u < j := by
  have he (k) (hk : k ≤ r.k) : radiusTime (r.logPoint k) = r.t k := by
    rw [radiusTime,Mesh.logPoint,min_eq_left hk,Real.exp_log (Real.sqrt_pos.mpr (r.pos _)),
      Real.sq_sqrt (r.pos _).le]
  have hw := (r.first_spec hu (hl.trans (ht.2.trans (r.log_terminal _)))).2
  refine lt_of_le_of_ne (r.first_le (hl.trans ht.2)) (fun he' => ?_)
  rw [he'] at hw
  have h₀ : radiusTime t ≤ r.t (j+1) := by
    rw [← he _ hj]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) _
  have h₁ : r.t j ≤ radiusTime u := by
    rw [← he _ hj.le]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw.1) _
  have h₂ : (1+q.setup.g) < 2 := by linarith only [q.setup.step,q.setup.small]
  exact (not_lt.mpr ((h.ge.trans h₀).trans (r.step _ hj).2))
    ((mul_lt_mul_of_pos_right h₂ (r.pos _)).trans_le
      (mul_le_mul_of_nonneg_left h₁ zero_le_two))

theorem narrow_entries (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = M →
    ∀ {j : ℕ}, j < a.r.k → BeforeRecord W φ m B J rates a j →
      ∀ {t u : ℝ}, t ∈ a.r.arc j → HalfSpan u t → a.r.logPoint 0 ≤ u →
      radiusTime t = 2*radiusTime u → narrow a P u j t C := by
  obtain ⟨A,hA,h₁⟩ := Vary.Gauge.Room.prefix_entries hc hz
  obtain ⟨D,hD,h₂⟩ := narrow_uniform W φ m 2 B J hmv
  obtain ⟨F,hF,h₃⟩ := pulse_lower (show (0:ℝ) < 1/32 by norm_num) W φ m (2+1) B hm
  obtain ⟨K,hK,hl⟩ := Arc.lateral
  obtain ⟨n,h₀⟩ := half_count q
  let c := narrowCost K F D A
  have hp (k) : 0 < c k := narrowCost_pos hK hF hD hA k
  let C := ∑ k ∈ Finset.range (n+1), c k
  have hb (k : ℕ) (hk : k ≤ n) : c k ≤ C :=
    Finset.single_le_sum (f:=c) (fun d _ => (hp d).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨C,(hp 0).trans_le (hb 0 (Nat.zero_le _)),?_⟩
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop (1:ℝ)] with M h₁' h₂' h₃' hn
  intro a ha j hj h t u ht htu hs htime
  subst M
  obtain ⟨hi,hu,hd⟩ := h₀ a.r hs htu hj ht
  obtain ⟨ho,hsafe,hcap⟩ := h
  have hprev {k} (hk : k ≤ j) : priorSafe a P k := fun l hlo =>
    hsafe l (hlo.trans_le hk)
  have hi' := earlier_face a.r hj ht hs htu.1 htime
  have he : ObservedRecord W φ q m 2 B J rates a (a.r.firstFace u) :=
    ⟨ho,hprev hi,fun k hk => hcap k (hk.trans_le hi')⟩
  have hv : narrow a P u (a.r.firstFace u) u A := h₁' rfl (hi.trans_lt hj) he hu
  have hz' := narrow_climb hK hF hD hA hl ho hmv hj hsafe hi hu ht htu hn hv
    (fun {_} hk => h₂' rfl ho (hk.trans_lt hj) (hprev hk))
    (fun {k} hk => h₃' ho.origin rfl k (hk.trans hj) (hprev hk) 8)
  exact Arc.Rates.mono hz' (Real.exp_pos _) hn (hp _).le (hb _ hd)

end PointCut
end Critical.Shield.Method

