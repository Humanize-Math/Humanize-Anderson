import PaperAlignment.PrefixSmallPrice
import PaperAlignment.PowerMicroCrop
import Critical.TransitArcGreenRefresh

/-! Localized mask probabilities simultaneously through the stopping radius. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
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

open scoped ContinuousMap
open Tangent.Even.Pieces
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem prefix_micro_crop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {κ H : ℝ} (hκ : 0 < κ) (hH : 0 ≤ H) :
    ∃ δ > 0, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {R T J Y : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T → Through (s.sample x) P Y R →
      ∀ {j : ℕ}, j < s.grid.k → s.grid.logPoint (j+1) ≤ Y → κ*Real.sqrt (s.grid.t (j+1)) < s.buffer →
      ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
        U ⊆ Metric.closedBall y (δ*Real.sqrt (s.grid.t (j+1))) →
        ∀ S, MeasurableSet[(rawInfo W U).space] S →
        (ν₀).real (h.alarmCell j i ∩ S) ≤
          Real.exp (-(β/2)*A)*(ν₀).real S + Real.exp (-H*A) := by
  obtain ⟨C,D,hC,hD,hcost⟩ := micro_history W φ m B (by positivity : 0 ≤ H+1)
  obtain ⟨δ,a,K,hδ,ha,hsteps⟩ := early_stability (W:=W) m φ B hκ hC.le hD.le
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hcost,eventually_ge_atTop (K:ℝ)] with A hc hk s x h R T J Y hx hi ht j hj hy he i y U hU S hS
  obtain ⟨h₀,h₁,h₂⟩ := hsteps hj he
  let ρ := δ*Real.sqrt (s.grid.t (j+1))
  let V := Metric.closedBall y ρ
  have hρ : 0 < ρ := mul_pos hδ (Real.sqrt_pos.mpr (s.grid.pos _))
  obtain ⟨E,_,hprice,hgood⟩ := hc h hj.le hρ h₁ y
  have h₃ : (Board.insideRefresh W y ρ).real E ≤ Real.exp (-H*A) := by
    have hstep : 1 + (j:ℝ) ≤ Real.exp A :=
      (add_le_add le_rfl ((Nat.cast_le.mpr h₀).trans hk)).trans
        ((add_comm _ _).le.trans (Real.add_one_le_exp A))
    refine hprice.trans ((mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have hm : MeasurableSet (h.alarmCell j i) := m.readMask_meas W φ h.data.i s.grid B
    h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j i
  have hp := prefix_expanded_price h hx hi ht hj hy i
  have hh : Indep (rawInfo W V).space (rawInfo W Vᶜ).space ν₀ := rawRead_indep W disjoint_compl_right
  have hv := (s.potential_meas j (-A,x,0)).measurable
  have hf := Twin.refreshed_bound (rawInfo W Vᶜ).le (rawInfo W V).le hh
    (rawInfo_mono hU S hS) (broaden_meas hv (h.alarmCell j i) (s.grid.t (j+1)) (gateWidth m))
    hm (MeasurableSet.empty) (F:=E)
  have he' : (ν₀).real (h.alarmCell j i ∩ S) ≤
      (ν₀).real S * (ν₀).real (broaden (s.potentialAt j (-A,x,0)) (h.alarmCell j i)
        (s.grid.t (j+1)) (gateWidth m)) + (Board.insideRefresh W y ρ).real E := by
    simp only [measureReal_empty,empty_inter,add_zero] at hf
    apply hf
    filter_upwards [hgood] with z hz hf _ _ h₄
    refine ⟨z.1,h₄,?_⟩
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (hz hf) (s.grid.pos _).le).trans_lt h₂
  rw [mul_comm (Real.exp _)]
  exact he'.trans (add_le_add (mul_le_mul_of_nonneg_left hp measureReal_nonneg) h₃)

end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

open Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
def CellsTo (h : s.Room w) (Y κ H : ℝ) :=
  ∀ j < s.grid.k, s.grid.logPoint (j+1) ≤ Y → Crop W (s.grid.pos (j+1)) (h.mask j) κ A H

theorem prefix_raw_crop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ χ > 0, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      ∀ {Y : ℝ}, Trajectory.Body.Safe β J A x → Through (s.sample x) P Y R → h.CellsTo Y χ H := by
  obtain ⟨K,hK,hm,hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) d hB hT).and
    (all_inward W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel J
  obtain ⟨κ,hκ,hp⟩ := crop_seen W φ m he hB d hH hc hT hh hK hk' hm
  obtain ⟨δ,hd,h₀⟩ := prefix_micro_crop W φ m B hκ hH
  let χ := min κ (min δ (β/2))
  refine ⟨χ,lt_min hκ (lt_min hd (half_pos q.beta)),?_⟩
  filter_upwards [hJ,hp,h₀] with A ha hcost hsmall s x h Y hx hf j hj hy i y E hE
  have hi := ha _ (s.at_length x) (s.valid hx)
  by_cases hb : s.buffer ≤ κ*Real.sqrt (s.grid.t (j+1))
  · have hχ : χ ≤ κ := min_le_left _ _
    have ho := prefix_observed (s:=s) (x:=x) (j:=j) hx hi hf hj hy
    have hv := hcost s (w:=(-A,x,0)) hj ho h (neg_neg A) hb
    refine (hv i y E (rawInfo_mono (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hχ (Real.sqrt_nonneg _))) E hE)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hχ) s.pos.le)) measureReal_nonneg) le_rfl
  have hχ : χ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hχ' : χ ≤ β/2 := (min_le_right _ _).trans (min_le_right _ _)
  rw [← h.alarmCell_eq]
  refine (hsmall h hx hi hf hj hy (not_le.mp hb) i y _ (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right hχ (Real.sqrt_nonneg _))) E hE).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hχ') s.pos.le)) measureReal_nonneg) le_rfl

end Critical.Shield.Method.Vary.Gauge.Room
end
