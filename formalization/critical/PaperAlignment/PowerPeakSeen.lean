import PaperAlignment.PowerPeakBridge
import PaperAlignment.PowerMicroPulse
import PaperAlignment.PowerMicroMask
import Critical.ResetCompare
import Critical.TransitArcGreenHidden

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


theorem price_seen (h : s.Room (-A,x,0)) (hx : Trajectory.Body.Safe β J A x)
    (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (ha : ObservedRecord W φ q m 2 B J rates (s.sample x) j)
    (hN : 1 ≤ A) (hκ : 0 < κ) (hp : s.buffer ≤ κ*Real.exp t)
    (hno : ∀ (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m 2 B)) (F : Set (Space Ω)),
      v.p.i.length = A → ¬Challenge ζ₀ W φ m 2 B J rates D d κ v F (Real.exp t))
    (p u : UnitTorus) :
    let E := {z | Hot (h.contact hj.le ht) z p (Real.exp t) D d}
    let I := rawInfo W (Metric.closedBall u (κ*Real.exp t))
    (ν₀).real {z | Real.exp (-κ*A) <
      ((ν₀)[E.indicator (fun _ => (1:ℝ))|I.space]) z} ≤ Real.exp (-(48*ζ₀.val)*A) := by
  intro E I
  have hf : Face (s.sample x) t j := by
    rw [← h.pulse_sample]
    exact ⟨hj.le,ht⟩
  obtain ⟨y,hy⟩ := Reset.actual_on s hx hf
  have hn := s.at_length x
  rw [← h.pulse_sample] at ha hy hn
  have hs : s.grid.t j ≤ Real.exp t^2 := (h.shot_before hj ht).trans_eq (h.true_arc_time hj.le ht)
  have hl : Real.exp t ≤ Real.sqrt (s.grid.t (j+1)) :=
    Real.le_sqrt_of_sq_le ((h.true_arc_time hj.le ht).ge.trans (h.shot_after hj ht))
  have hu : Real.sqrt (s.grid.t (j+1)) ≤ 2*Real.exp t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow]
    exact (s.grid.step j hj).2.trans (mul_le_mul
      (by linarith only [q.setup.step,q.setup.small]) hs (s.grid.pos j).le (by norm_num))
  have hb : m.padding φ h.data.i s.grid 0 ≤ κ*Real.sqrt (s.grid.t (j+1)) :=
    (h.bare_inside (by simp)).trans (hp.trans (mul_le_mul_of_nonneg_left hl hκ.le))
  let Y := h.readTape hj.le ht
  have hY : Y.S = Real.exp t^2 := h.true_arc_time hj.le ht
  have hh := price_at (t:=t) ha hj (hN.trans_eq hn.symm) hs hl hu hy Y hY
    (h.pulse_deck hj.le ht) hκ hb (fun v F h₀ => hno v F (h₀.trans hn)) p u
  have he : E = {z | Hot Y (m.restoredTape W φ h.data.i s.grid j z) p (Real.exp t) D d} := by
    ext z
    exact hot_congr ((h.true_arc_time hj.le ht).trans hY.symm) (h.pulse_field hj.le ht z)
  rw [he]
  rw [hn] at hh
  exact hh
end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


theorem late_crop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*ζ₀.val) B)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hD : 0 < D) (hd : 0 < d) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      s.buffer ≤ κ*Real.exp t → ∀ p u : UnitTorus, 
      let E := {z | Hot (h.contact hj.le ht) z p (Real.exp t) D d}
      let I := rawInfo W (Metric.closedBall u (κ*Real.exp t))
      ∀ F, MeasurableSet[I.space] F →
        (ν₀).real (E ∩ F) ≤ Real.exp (-κ*A)*(ν₀).real F + Real.exp (-(48*ζ₀.val)*A) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨K,hK,hm,hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) family hB hT).and
    (all_inward W φ m 2 (by norm_num) family hh hB hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel J
  obtain ⟨κ,hκ,T,hp⟩ := Spatial.PulsePeak.forbid he (by norm_num) hB family hc hh hK hk' hm hD hd
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hJ,eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with A ha hcost hN
  intro s x h hx hf j t hj ht hb p u E I F hF
  have hi := ha _ (s.at_length x) (s.valid hx)
  have ho := observed_basis (s:=s) (x:=x) (j:=j) hx hi hf hj
  have hy := h.price_seen hx hj ht ho hN hκ hb
    (ζ₀:=ζ₀) (D:=D) (d:=d) (fun v U hv => hp v U _ (hcost.trans_eq hv.symm)) p u
  exact Cloud.conditional I.le hF (hot_measurable _ _ _ _ _) (Real.exp_pos _).le hy
end Critical.Shield.Method.Vary.Gauge.Room
end
