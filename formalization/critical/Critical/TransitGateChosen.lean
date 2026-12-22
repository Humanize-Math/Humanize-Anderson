import Critical.TransitEndMatch
import Critical.TransitBandSlope

/-! A matching mass in the permitted segment is the chosen mass.
No comparison on the opposite side of the physical mass is needed. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitGateChosenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


theorem Match.shoot_eq {F : ℝ → ℝ} {D a b r N α : ℝ}
    (ha : |a| ≤ D) (hb : |b| ≤ D)
    (hs : MassSlope F r N α a b) (hr : 0 < r) (hN : 0 < N) (hα : α ≤ 1/2) :
    shoot F D (F a) b = a := by
  have hh : 0 ≤ (F b - F a)*(a-b) := by
    rcases le_total a b with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hs.falls hr hN (by linarith only [hα]) h)) (sub_nonpos.mpr h)
    exact mul_nonneg (sub_nonneg.mpr (hs.exchange.falls hr hN (by linarith only [hα]) h))
      (sub_nonneg.mpr h)
  obtain ⟨K,hK⟩ := hs.lip
  obtain ⟨hm,he⟩ := bracket hb ha hK.continuous.continuousOn hh right_mem_uIcc
  have hi : uIcc (shoot F D (F a) b) a ⊆ uIcc a b := by
    rw [uIcc_comm a b]
    exact uIcc_subset_uIcc hm right_mem_uIcc
  have h' : MassSlope F r N α (shoot F D (F a) b) a := by
    obtain ⟨L,hL,h⟩ := hs.marked
    exact ⟨hs.lip,L,hL,h.mono fun _ h hmem => h (hi hmem)⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (h'.displacement (t:=0) hr hN hα (by rw [he,sub_self,abs_zero,mul_zero,zero_div])))

theorem align_segment {k : ℕ} {p z : Record.Box} {a α : ℝ}
    (h : q.Same k p z → a = (q.point k p).c)
    (ha : |a| ≤ q.L*Real.exp (2*scale k))
    (he : q.alongMean φ W d B s m k z a = q.localMean φ W d B s m k p)
    (hs : MassSlope (q.alongMean φ W d B s m k z) (d.s.β*scale k) (scale k) α a
      (q.point k z).c) (hα : α ≤ 1/2) :
    q.align φ W d B s m k p z = a := by
  by_cases hh : q.Same k p z
  · exact (q.align_same φ W d B s m k p z hh.1 hh.2).trans (h hh).symm
  rw [align,if_neg hh,← he]
  exact Match.shoot_eq ha (q.point k z).mass hs (mul_pos s.beta (scale_pos _)) (scale_pos _) hα

end Critical.Trajectory.Chart
