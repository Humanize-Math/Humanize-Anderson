import Critical.TransitLevelSites

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segRoomClock : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ} {R c : ℝ} {x : Trajectory.Body} {j : ℕ} {t : ℝ}
open MeanPath
local notation "State" => Trajectory.Body



private theorem rolling_root_det :
    ∀ᶠ N : ℝ in atTop, ∀ x : State, ‖kinetic x‖ ≤ 1/Real.sqrt N →
      Real.sqrt (G x).det ∈ Ioo (15/16:ℝ) (17/16) := by
  let f (z : Lifts.MatrixData) := G (0,0,z)
  have hc : Continuous f := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_G i j).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have he : f 0 = 1 := by ext i j; simp [f,G]
  have hb : (fun z => Real.sqrt (f z).det) ⁻¹' Ioo (15/16:ℝ) (17/16) ∈ 𝓝 0 :=
    hc.matrix_det.sqrt.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [he,Matrix.det_one,Real.sqrt_one]; constructor <;> norm_num))
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp hb
  have hs : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with N hn
  intro x hx
  exact he' (show kinetic x ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right]
    exact hx.trans_lt hn)

theorem joint_clock_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (m : Method q.setup) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {B J : ℝ} (s : Gauge W φ m B N) {x : State},
      Trajectory.Body.Safe β J N x →
        |2*Real.pi^2/(s.sample x).i.variance-N| ≤ N/8 := by
  filter_upwards [rolling_root_det] with N hn
  intro φ B J s x h
  have he : (s.sample x).i.variance = x.2.1^2 :=
    congrArg (·^2) (values s.pos x h.toInside).2.1
  rw [he]
  obtain ⟨hl,hu⟩ := hn x h.small
  have hy : 0 ≤ 2*Real.pi^2/x.2.1^2 := by positivity
  have hp := s.pos
  have hc := (abs_le.mp (h.clock.trans (show 2*β/1000 ≤ 1/100 by
    linarith only [q.setup.short])))
  have hc₁ := (le_div_iff₀ hp).mp (show 99/100 ≤
    2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det/N by linarith only [hc.1])
  have hc₂ := (div_le_iff₀ hp).mp (show
    2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det/N ≤ 101/100 by linarith only [hc.2])
  exact abs_le.mpr ⟨by linarith only [hc₁,hp,mul_le_mul_of_nonneg_left hu.le hy],
    by linarith only [hc₂,hp,mul_le_mul_of_nonneg_left hl.le hy]⟩

end Critical.Shield.Method.Vary.Gauge
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segRoomFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge
private theorem entry_clips_strict (s : Gauge W φ m B A) {x : State}
    (hm : 0 < M) (hu : M ≤ (⌊A⌋₊:ℝ)+1) (hx : |x.1| < 2*Real.exp (2*M)) :
    s.startTime*(|x.1-1|+B*Real.exp (2*M)) < 1/8 := by
  have hb := (s.start 0).hb
  have hc : |x.1-1| < (2+1)*Real.exp (2*M) := by
    have h := abs_sub x.1 1
    rw [abs_one] at h
    linarith only [hx,h,Real.add_one_le_exp (2*M),hm]
  refine (mul_lt_mul_of_pos_left (add_lt_add_right hc (B*Real.exp (2*M))) s.startTime_pos).trans_le ?_
  rw [← add_mul,startTime,micro,record_length]
  have h₀ : Real.exp (-2*((⌊A⌋₊:ℝ)+1)) * Real.exp (2*M) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [hu]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2+1+B)*8)]

private theorem entry_room_nhds (s : Gauge W φ m B A)
    (hl : 1 < -w.1) (hu : -w.1 ≤ (⌊A⌋₊:ℝ)+1)
    (hv : w.2.1.2.1 * Real.sqrt (-w.1) ∈ Ioo Real.pi (2*Real.pi))
    (hm : |w.2.1.1| < 2*Real.exp (2*(-w.1)))
    (hk : ‖kinetic w.2.1‖ < β/256) :
    ∀ᶠ u in 𝓝 w, s.Room u := by
  have hs : -w.1 < A+2 := by linarith only [hu,Nat.floor_le s.pos.le]
  have hc := s.entry_clips_strict (zero_lt_one.trans hl) hu hm
  have hl' : Continuous (fun u : Input => -u.1) := by fun_prop
  have hv' : Continuous (fun u : Input => u.2.1.2.1*Real.sqrt (-u.1)) := by fun_prop
  have hm' : Continuous (fun u : Input => |u.2.1.1| - 2*Real.exp (2*(-u.1))) := by fun_prop
  have hk' : Continuous (fun u : Input => ‖kinetic u.2.1‖) := by fun_prop
  have hc' : Continuous
      (fun u : Input => s.startTime*(|u.2.1.1-1| + B*Real.exp (2*(-u.1)))) := by fun_prop
  filter_upwards [hl'.continuousAt.eventually (le_mem_nhds hl),
    hl'.continuousAt.eventually (ge_mem_nhds hs),
    hv'.continuousAt.eventually (Icc_mem_nhds hv.1 hv.2),
    hm'.continuousAt.eventually (ge_mem_nhds (sub_neg.mpr hm)),
    hk'.continuousAt.eventually (ge_mem_nhds hk),
    hc'.continuousAt.eventually (ge_mem_nhds hc)] with u h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,⟨h₃,sub_nonpos.mp h₄,h₅.trans (by linarith only [q.short])⟩,h₅,h₆⟩

theorem joint_rooms (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {n : ℕ} {L A : ℝ}, ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n → N ≤ A →
      ∀ w : Input, A ≤ -w.1 → Site W φ m B J R N L n w → ∀ᶠ u in 𝓝 w, s.Room u := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (joint_clock_bound W q m)
  have he : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨U,hu⟩ := eventually_atTop.mp (he.eventually
    (gt_mem_nhds (show 0 < β/256 from div_pos q.beta (by norm_num))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (64*J)] with N hT hU hN hJ
  intro φ n L A s h₀ hn w hw hs
  obtain ⟨v,l,h⟩ := hs.gauge
  have hm := hn.trans hw
  have hp := v.pos
  have hj : 0 < J := by
    by_contra! h'
    exact (not_lt_of_ge ((div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h' (sq_nonneg _)) (sq_nonneg _)).trans
        (abs_nonneg _))) h.valid.bound
  apply s.entry_room_nhds (hN.trans_le hm) _
    (v.strength_open h.valid (ht _ (hT.trans hm) v h.valid))
    (mass_open hj (hJ.trans_le hm) hp h.valid)
    (h.valid.small.trans_lt (hu _ (hU.trans hm)))
  rw [h₀]
  linarith only [hs.range.1.1]

end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeLevelInteriorSitesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




theorem joint_interior_rooms (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} (s : Gauge W φ m B N) {x : State} {u : ℝ},
      Trajectory.Body.Safe β J N x → Interior (s.sample x) P R u →
      ∀ᶠ z in 𝓝 (-N,x,(0:State)), s.Room z := by
  filter_upwards [joint_rooms W m B J R,eventually_ge_atTop (1:ℝ)] with N h hN
  intro φ s x u hx hi
  have he := h s rfl le_rfl _ (neg_neg N).ge (s.interior_site hN hx hi)
  have hc : ContinuousAt (fun z : Input => (z.1,z.2.1,z.2.1)) (-N,x,0) := by fun_prop
  filter_upwards [hc.eventually he] with z hz
  exact ⟨hz.lo,hz.hi,hz.inside,hz.principal,hz.clip⟩

end Gauge
end Critical.Shield.Method.Vary
