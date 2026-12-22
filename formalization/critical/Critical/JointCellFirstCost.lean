import Critical.JointResidualCells

/-! Payment of a localized initial reading with one exceptional
event for clipping the original field. -/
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


theorem first_payment {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {C f d : ℝ} (hc : 0 < C) (hf : 0 < f) (hd : 0 < d) (k r : ℕ) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {z b : ℝ}, roughThreshold f N 4 ≤ z → z ≤ η → z ≤ 1 →
      0 < b → b ≤ 1 → |Real.log b| ≤ 20*Real.log N →
      ∀ {X Y : Z → ℝ} {E : Set Z}, μ.real E ≤ Real.exp (-N) →
      (∀ ω ∉ E, X ω = Y ω) → ∀ {T : Z → ℝ},
      μ.real {ω | z/8 < |Y ω|} = μ.real {ω | z/8 < |T ω|} →
      CellsAt μ N b z C k r T → μ.real {ω | z/8 < |X ω|} ≤
        4*Real.exp (-(2*d*N*z^2)) := by
  have hj : 0 < 2*d := by positivity
  have hj' : 0 < 2*(2*d) := by positivity
  obtain ⟨η,hη,h⟩ := scale_small (A := 1) (Colored.coeff_pos hc hj').le hf k r
  refine ⟨min η (1/(2*(2*d))),by positivity,?_⟩
  filter_upwards [h,cells_tail (μ := μ) hc hj' hf,eventually_ge_atTop (1:ℝ),
    absorb (C := 5) hj hf] with N hn hb hN ha
  intro z b hz hs hu hp hq hl X Y E hE he T ht H
  have hw := hn hz (le_min_iff.mp hs).1 hu hp hq hl zero_le_one
    (by simpa only [one_mul] using logMass_large b z : (1:ℝ) ≤ 1*logMass b z)
  rw [one_pow,mul_one] at hw
  have hz' := (threshold hf hN).trans_le hz
  have h₀ : μ.real {ω | z/8 < |Y ω|} ≤ 4*Real.exp (-(2*(2*d)*N*z^2)) := by
    rw [ht]
    refine (measureReal_mono ?_).trans (hb hz hu hp hl H)
    intro ω hω
    exact lt_of_le_of_lt (hw.trans (by linarith only [hz'] : z/16 ≤ z/8)) hω
  have h₁ : μ.real E ≤ Real.exp (-(2*(2*d)*N*z^2)) := by
    have hh := (le_div_iff₀ hj').mp (le_min_iff.mp hs).2
    have hh' : z^2*(2*(2*d)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show z^2 ≤ z by nlinarith only [mul_le_mul_of_nonneg_left hu hz'.le]) hj'.le).trans hh
    refine hE.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hh' (zero_le_one.trans hN)]
  have hsub : {ω | z/8 < |X ω|} ⊆ {ω | z/8 < |Y ω|} ∪ E := by
    intro ω hω
    exact or_iff_not_imp_right.mpr fun hω' => by
      change z/8 < |Y ω|
      rw [← he ω hω']
      exact hω
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₀ h₁).trans ?_))
  have hl' : 5 ≤ 5*(1+Real.log N) := by linarith only [Real.log_nonneg hN]
  have H := (mul_le_mul_of_nonneg_right hl' (Real.exp_nonneg _)).trans (ha hz)
  linarith only [H,Real.exp_pos (-(2*d*N*z^2))]

end PointCut
end Critical.Shield.Method
