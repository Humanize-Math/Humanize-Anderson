import PaperAlignment.PowerSigmaRange
import Critical.TransitArcSpanLower

noncomputable section
namespace Critical.Shield.Method
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance ratioStepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance ratioStepSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}

def RatioSpan (u t : ℝ) := u ≤ t ∧ radiusTime t ≤ thermalSpan*radiusTime u

theorem RatioSpan.pair (ht : RatioSpan u t) :
    Real.exp u ≤ Real.exp t ∧ Real.exp t ≤ thermalSpan*Real.exp u := by
  refine ⟨Real.exp_le_exp.mpr ht.1,le_of_sq_le_sq (ht.2.trans ?_) (mul_nonneg thermalSpan_pos.le (Real.exp_pos _).le)⟩
  rw [radiusTime,mul_pow]
  exact mul_le_mul_of_nonneg_right thermalSpan_sq (sq_nonneg _)

theorem RatioSpan.sub (ht : RatioSpan u t) (ha : u ≤ l) (hb : l ≤ t) : RatioSpan u l :=
  ⟨ha,(pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hb) 2).trans ht.2⟩

theorem ratio_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W φ q m L B J a → ∀ {i}, i < a.r.k → priorSafe a P i →
      ∀ {u t}, t ∈ a.r.arc i → RatioSpan u t →
        Real.exp t ≤ 1 ∧ 2*Real.pi*Real.exp t ≤ 1 ∧
        ∀ p, Arc.Entries (supply P) p (peeling u) (Real.exp u) (courseField a i t) D := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Arc.fixed_range (b := 1/16) q heatRatio_pos
  have := Source.loss_nonneg γ
  refine ⟨1+thermalSpan^16*(C*Source.loss γ),by positivity,?_⟩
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
    (thermalSpan_cut hl)
    (by unfold radiusTime; linarith only [hf]) h₃
  exact Arc.ratio_uniform (Real.exp_pos _) hγ hc hr hρ hm he

theorem ratio_arc (hK : 1 ≤ K) (h : Arc.RatioStep K)
    (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hi : i < a.r.k) (hs : priorSafe a P i)
    (hl : l ∈ a.r.arc i) (ht : t ∈ a.r.arc i) (hul : u ≤ l) (hlt : l ≤ t)
    (hw : RatioSpan u t) (hn : 1 ≤ a.i.length) (hA : 0 < A) (hD : 0 < D)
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
  exact Arc.RatioStep.update (μ := supply P) (V := b.field i l) (U := b.field i t)
    hK h hG hM hul hlt h₁ hw.2 hu hπ (Arc.change b ho.origin (le_refl i) hl' hr')
    hm hm' (b.field_symm ho.origin (le_refl i) hl') (b.field_symm ho.origin (le_refl i) hr')
    hA hD hn hV hU

end PointCut
end Critical.Shield.Method


end

noncomputable section
namespace Critical.Shield.Method
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance ratioJumpInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance ratioJumpSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}


theorem ratio_jump (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hi : i+1 < a.r.k) (hs : priorSafe a P (i+1)) (hn : 1 ≤ a.i.length)
    (hw : RatioSpan u (a.r.logPoint (i+1)))
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hV : narrow a P u i (a.r.logPoint (i+1)) A)
    (hU : LowerSlot (supply P) (pulseField a i) (Real.exp (a.r.logPoint (i+1)))
      a.i.length K heatRatio 8)
    (hT : ∀ p, Arc.Entries (supply P) p (peeling u)
      (Real.exp u) (courseField a (i+1) (a.r.logPoint (i+1))) D) :
    narrow a P u (i+1) (a.r.logPoint (i+1)) (4*(A+thermalSpan^16*K)+D) := by
  have h₀ := (ho.control_stationary hmv hi.le (a.r.arc_left (i+1))).1.meas
  have h₁ := (ho.control_stationary hmv (Nat.le_of_succ_le hi.le) (a.r.arc_right i)).1.meas
  obtain ⟨hl,ht⟩ := hw.pair
  refine Arc.Rates.insert_ratio hV (Real.exp_pos _) hl ht hn hA hK hD (fun f =>
    (h₀ f).sub (h₁ f)) h₀ ?_ (hU (peeling u) ?_ ?_) hT
  · intro z f
    have hr {u : ℕ} (hj : u < a.r.k) (hs' : priorSafe a P u) (hx : a.r.logPoint (i+1) ∈ a.r.arc u) :
        unitTorusL2Conjugation (courseField a u (a.r.logPoint (i+1)) z f) =
          courseField a u (a.r.logPoint (i+1)) z (unitTorusL2Conjugation f) := by
      rw [on_field ho.origin hj hs' hx]
      exact Scan.field_real (full (visit hj hs')) ho.origin (le_refl u) (on_track hj hs' hx) z f
    simp only [ContinuousLinearMap.sub_apply,map_sub,hr hi hs (a.r.arc_left _),
      hr (Nat.lt_of_succ_lt hi) (fun u hu => hs u (hu.trans (Nat.lt_succ_self _))) (a.r.arc_right i)]
  · exact thermalSpan_cut hw.2
  · unfold radiusTime
    linarith only [pow_le_pow_left₀ (Real.exp_pos _).le hl 2,sq_nonneg (Real.exp u)]

end PointCut
end Critical.Shield.Method


end

noncomputable section
namespace Critical.Shield.Method
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance ratioCountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance ratioCountSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}


private theorem fixed_power {N τ : ℝ} (r : Mesh q.setup N τ)
    (j d : ℕ) (hj : j+d < r.k) :
    r.t (j+d) = (1+q.setup.g)^d*r.t j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← r.full (j+d) hj,ih (by omega),pow_succ',mul_assoc]

private theorem at_clock {N τ : ℝ} (r : Mesh q.setup N τ)
    {j : ℕ} (hj : j ≤ r.k) :
    radiusTime (r.logPoint j) = r.t j := by
  rw [radiusTime,Mesh.logPoint,min_eq_left hj,
    Real.exp_log (Real.sqrt_pos.mpr (r.pos _)),Real.sq_sqrt (r.pos j).le]

theorem ratio_count (q : Plan β) :
    ∃ n : ℕ, ∀ {N τ : ℝ} (r : Mesh q.setup N τ) {u t : ℝ} {j : ℕ},
      r.logPoint 0 ≤ u → RatioSpan u t → j < r.k → t ∈ r.arc j →
      r.firstFace u ≤ j ∧ u ∈ r.arc (r.firstFace u) ∧ j - r.firstFace u ≤ n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt thermalSpan
    (show 1 < 1+q.setup.g from lt_add_of_pos_right _ q.setup.ratio)
  refine ⟨n,?_⟩
  intro N τ r u t j h₀ hu hj ht
  have hi := r.first_le (j:=j) (hu.1.trans ht.2)
  have he := (r.first_spec h₀ (hu.1.trans (ht.2.trans (r.log_terminal _)))).2
  refine ⟨hi,he,?_⟩
  by_contra! h
  have h₁ : r.firstFace u+1+n ≤ j := by omega
  have h₂ : radiusTime u ≤ r.t (r.firstFace u+1) := by
    rw [← at_clock r (hi.trans_lt hj)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he.2) _
  have h₃ : r.t j ≤ radiusTime t := by
    rw [← at_clock r hj.le]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.1) _
  have h₄ := (r.increasing h₁ hj.le).trans (h₃.trans hu.2)
  rw [fixed_power r _ _ (h₁.trans_lt hj)] at h₄
  exact (not_lt.mpr h₄) ((mul_le_mul_of_nonneg_left h₂ thermalSpan_pos.le).trans_lt
    (mul_lt_mul_of_pos_right hn (r.pos _)))

end PointCut
end Critical.Shield.Method


end

noncomputable section
namespace Critical.Shield.Method
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance ratioClimbInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance ratioClimbSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}


def ratioCost (K B D A : ℝ) : ℕ → ℝ
  | 0 => Arc.upgrade K A D
  | n+1 => Arc.upgrade K (4*(ratioCost K B D A n+thermalSpan^16*B)+D) D

theorem ratioCost_pos {F : ℝ} (hK : 1 ≤ K) (hF : 0 ≤ F)
    (hD : 0 < D) (hA : 0 < A) (n : ℕ) :
    0 < ratioCost K F D A n := by
  have := zero_lt_one.trans_le hK
  induction n with
  | zero => rw [ratioCost,Arc.upgrade]; positivity
  | succ n ih => rw [ratioCost,Arc.upgrade]; positivity

theorem ratio_climb {F : ℝ} {j : ℕ} (hK : 1 ≤ K) (hF : 0 ≤ F)
    (hD : 0 < D) (hA : 0 < A) (h : Arc.RatioStep K)
    (ho : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hj : j < a.r.k) (hs : priorSafe a P j)
    (hi : i ≤ j) (htu : u ∈ a.r.arc i) (ht : t ∈ a.r.arc j) (hw : RatioSpan u t)
    (hn : 1 ≤ a.i.length)
    (hV : narrow a P u i u A)
    (hU : ∀ {k}, k ≤ j → ∀ {y : ℝ}, y ∈ a.r.arc k → RatioSpan u y →
        Real.exp y ≤ 1 ∧ 2*Real.pi*Real.exp y ≤ 1 ∧
        ∀ p, Arc.Entries (supply P) p (peeling u) (Real.exp u) (courseField a k y) D)
    (hJ : ∀ {k}, k < j → LowerSlot (supply P) (pulseField a k)
      (Real.exp (a.r.logPoint (k+1))) a.i.length F heatRatio 8) :
    narrow a P u j t (ratioCost K F D A (j-i)) := by
  have hstep {r} (hir : i ≤ r) (hr : r ≤ j)
      {x} (hx : x ∈ a.r.arc r) (hy : RatioSpan u x) :
      narrow a P u r x (ratioCost K F D A (r-i)) := by
    induction hir generalizing x with
    | refl =>
      obtain ⟨hb,hπ,hT⟩ := hU hr hx hy
      rw [Nat.sub_self,ratioCost]
      exact ratio_arc hK h ho hmv (hr.trans_lt hj) (fun k hk =>
        hs k (hk.trans_le hr)) htu hx le_rfl hy.1 hy hn hA hD hb hπ hV hT
    | @step r hir ih =>
      have hqr : priorSafe a P (r+1) := fun k hk => hs k (hk.trans_le hr)
      have hr' := hr.trans_lt hj
      have hu := htu.2.trans (a.r.logPoint_mono (Nat.succ_le_succ hir))
      have ht' := hy.sub hu hx.1
      have hprev := ih (Nat.le_of_succ_le hr) (a.r.arc_right r) ht'
      have hprice := ratioCost_pos hK hF hD hA (r-i)
      have hnext := ratio_jump ho hmv hr' hqr hn ht' hprice.le hD.le hF hprev
        (hJ hr) (hU hr (a.r.arc_left _) ht').2.2
      obtain ⟨hb,hπ,hT⟩ := hU hr hx hy
      rw [Nat.succ_sub hir,ratioCost]
      exact ratio_arc hK h ho hmv hr' hqr (a.r.arc_left _) hx hu hx.1 hy hn
        (by positivity) hD hb hπ hnext hT
  exact hstep hi le_rfl ht hw

end PointCut
end Critical.Shield.Method


end

noncomputable section
namespace Critical.Shield.Method
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance ratioLowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance ratioLowerSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

open Scan Force Collar

variable {i : ℕ} {u t l A D K : ℝ}


theorem ratio_earlier_face {N τ : ℝ} (r : Mesh q.setup N τ) {j : ℕ}
    (hj : j < r.k) (ht : t ∈ r.arc j) (hu : r.logPoint 0 ≤ u)
    (hl : u ≤ t) (h : radiusTime t = thermalSpan*radiusTime u) :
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
  have h₂ : (1+q.setup.g) < thermalSpan := by linarith only [q.setup.step,q.setup.small,thermalSpan_two]
  exact (not_lt.mpr ((h.ge.trans h₀).trans (r.step _ hj).2))
    ((mul_lt_mul_of_pos_right h₂ (r.pos _)).trans_le
      (mul_le_mul_of_nonneg_left h₁ thermalSpan_pos.le))

theorem ratio_entries (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = M →
    ∀ {j : ℕ}, j < a.r.k → BeforeRecord W φ m B J rates a j →
      ∀ {t u : ℝ}, t ∈ a.r.arc j → RatioSpan u t → a.r.logPoint 0 ≤ u →
      radiusTime t = thermalSpan*radiusTime u → narrow a P u j t C := by
  obtain ⟨A,hA,h₁⟩ := Vary.Gauge.Room.prefix_entries hc hz
  obtain ⟨D,hD,h₂⟩ := ratio_uniform W φ m 2 B J hmv
  obtain ⟨F,hF,h₃⟩ := pulse_lower heatRatio_pos W φ m (2+1) B hm
  obtain ⟨K,hK,hl⟩ := Arc.ratio_step
  obtain ⟨n,h₀⟩ := ratio_count q
  let c := ratioCost K F D A
  have hp (k) : 0 < c k := ratioCost_pos hK hF hD hA k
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
  have hi' := ratio_earlier_face a.r hj ht hs htu.1 htime
  have he : ObservedRecord W φ q m 2 B J rates a (a.r.firstFace u) :=
    ⟨ho,hprev hi,fun k hk => hcap k (hk.trans_le hi')⟩
  have hv : narrow a P u (a.r.firstFace u) u A := h₁' rfl (hi.trans_lt hj) he hu
  have hz' := ratio_climb hK hF hD hA hl ho hmv hj hsafe hi hu ht htu hn hv
    (fun {_} hk => h₂' rfl ho (hk.trans_lt hj) (hprev hk))
    (fun {k} hk => h₃' ho.origin rfl k (hk.trans hj) (hprev hk) 8)
  exact Arc.Rates.mono hz' (Real.exp_pos _) hn (hp _).le (hb _ hd)

end PointCut
end Critical.Shield.Method


end

