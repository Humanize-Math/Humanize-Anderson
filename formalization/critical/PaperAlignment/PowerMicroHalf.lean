import PaperAlignment.PowerMicroQuiet
import PaperAlignment.PowerMicroTransfer

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenMicroLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Tangent.Even Tangent.Even.Pieces Alarm.OffBall.Source
variable {W φ} {β B A N Q J R : ℝ} {q : Plan β} {m : Method q.setup}

theorem entry_microRatio {χ : ℝ} (N Q:ℝ) (hχ:0 < χ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : Trajectory.Body} (h : s.Room (-A,x,0))
      {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ 0 → (Real.exp t)^2 ≤ A^28*s.startTime →
      h.AllCells χ (max 0 Q + 3) →
      (∃ E : Set (ℕ → Ω), MeasurableSet E ∧
        (ν₀).real E ≤ Real.exp (-8*((max 0 Q + 3)*A)) ∧
        ∀ z ∉ E, PowerArc16 (h.contact hj.le ht) z (A^(1:ℝ)) (ratioConst+1)) →
      (∀ p : UnitTorus × UnitTorus,
        (ν₀).real {z | A^(-1/8:ℝ)/2 < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z}
          ≤ Real.exp (-greenRate ⌈N⌉₊ A*A)/8) →
      ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
        U ⊆ Metric.closedBall y (Real.exp t/A^20) →
        Cloud.SmallConclusion ν₀ (rawInfo W U).space
          {z | A^(-1/8:ℝ) < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z} A N Q := by
  let d : Spatial.Deep.Depth := ⟨max 0 Q+3,by linarith only [le_max_left 0 Q]⟩
  filter_upwards [Cloud.polynomial_product N Q,micro_transfer W φ m B d,
    green_refresh_price q hχ ⌈N⌉₊ 28,eventually_ge_atTop (1/χ), eventually_ge_atTop (16:ℝ)]
    with A hp hc hq hn ha
  intro s x h j t hj ht hu hτ hcell hcol ht₁ p y U hU
  have ha₁ : 1 ≤ A := by linarith only [ha]
  let a := h.contact hj.le ht
  let ρ := Real.exp t/A^20
  let V := Metric.closedBall y ρ
  have hρ : 0 < ρ := by have := s.pos; unfold ρ; positivity
  obtain ⟨exc,_,hexc,htest⟩ := hc h hj ht hu hτ hcol y hρ le_rfl
  let E := {z | A^(-1/8:ℝ) < entrySizeRatio a p (Real.exp t) z}
  let T := {z | A^(-1/8:ℝ)/2 < entrySizeRatio a p (Real.exp t) z}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (entry_measRatio _ _ _)
  have hT : MeasurableSet T := measurableSet_lt measurable_const (entry_measRatio _ _ _)
  have hex : (insideRefresh W y ρ).real exc ≤ Real.exp (-(max 0 Q+2)*A)/8 := by
    refine hexc.trans ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    refine (mul_le_mul_of_nonneg_left (show 8 ≤ Real.exp 7 by
      linarith only [Real.add_one_le_exp 7]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change -(max 0 Q + 3)*A + 7 ≤ -(max 0 Q + 2)*A
    linarith only [ha]
  refine hp (rawInfo W U).le hE ?_
  intro S hS
  have hS' : MeasurableSet[(rawInfo W V).space] S := rawInfo_mono hU S hS
  have hi : Indep (rawInfo W V).space (rawInfo W Vᶜ).space (ν₀) :=
    rawRead_indep W disjoint_compl_right
  have hquiet : ∀ L, MeasurableSet[(rawInfo W V).space] L →
      (ν₀).real ({z | ¬ h.Quiet j 28 y z} ∩ L) ≤
        Real.exp (-greenRate ⌈N⌉₊ A*A)/16 * (ν₀).real L + Real.exp (-(max 0 Q + 2)*A)/16 := by
    intro L hL'
    exact (h.conditional_all_quiet hj.le hcell 28 y y hL'
      (fun l hlj _ => micro_quiet_radius hχ hn hτ le_rfl (hlj.trans hj))).trans
      (hq ((Nat.cast_le.mpr hj.le).trans s.grid.count) (by linarith) measureReal_nonneg)
  have hs : (ν₀).real (E ∩ S) ≤ Real.exp (-greenRate ⌈N⌉₊ A*A)/4 * (ν₀).real S +
      Real.exp (-(max 0 Q + 2)*A)/4 := by
    refine Twin.refreshed_small (rawInfo W Vᶜ).le (rawInfo W V).le hi hS' hT hE (F:=exc)
      (Real.exp_pos _).le (ht₁ p) hex hquiet ?_
    filter_upwards [htest] with z hz hf h₁ h₂ h₃
    have hu := hz hf (not_not.mp h₁) (not_not.mp h₂) p
    change A^(-1/8:ℝ) < entrySizeRatio a p (Real.exp t) z.1 at h₃
    change A^(-1/8:ℝ)/2 < entrySizeRatio a p (Real.exp t) z.2
    linarith only [hu,h₃]
  exact hs.trans (add_le_add le_rfl (by linarith only [Real.exp_pos (-(max 0 Q + 2)*A)]))

end Critical.Shield.Method.Vary.Gauge.Room
end
