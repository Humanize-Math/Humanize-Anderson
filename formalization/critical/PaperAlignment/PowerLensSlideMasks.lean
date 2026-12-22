import PaperAlignment.PowerLensOpeningResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlideMasks : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Metric
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable (h : s.Room w)
set_option Elab.async false
theorem slide_masks (hj : j+1 < s.grid.k) (x : UnitTorus) :
    ∃ I : Finset (Fin (s.grid.tiles j).n),
      (I.card:ℝ) ≤ A^12 ∧ ∀ z ∉ (⋃ i ∈ I, h.alarmCell j i), h.Quiet (j+1) 0 x z := by
  let M := A^2+2
  have ha := s.pos
  have hM : 0 < M := by unfold M; positivity
  classical
  let r := Real.sqrt (s.grid.t (j+1))
  let p := s.grid.tiles j
  let I := Finset.univ.filter (fun i : Fin p.n => x ∈ ball (p.center i) (M*r))
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hj.le).trans_eq (one_pow _).symm⟩
  refine ⟨I,?_,?_⟩
  · have hh := p.overlap hr hu hM x
    simp only [Set.indicator,Finset.sum_boole] at hh
    refine le_trans hh ?_
    rw [show (12:ℕ) = 3*4 by decide,pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have hh₁ : 10 ≤ A := by linarith only [s.large]
    unfold M
    nlinarith only [hh₁,mul_le_mul_of_nonneg_right hh₁ (sq_nonneg A)]
  intro z hz l hl ht u hu'
  have he : l = j := by
    by_contra hn
    have hlt : l < j := by omega
    rw [pow_zero,one_mul] at ht
    have h₁ := s.grid.log_rise hj
    have h₂ : s.grid.logPoint (j+1) ≤ s.grid.logPoint (l+1) := by
      unfold Mesh.logPoint
      rw [min_eq_left hj.le,min_eq_left (show l+1 ≤ s.grid.k by omega)]
      exact Real.log_le_log (Real.sqrt_pos.mpr (s.grid.pos _)) (Real.sqrt_le_sqrt ht)
    exact (not_le_of_gt h₁) (h₂.trans (s.grid.logPoint_mono hlt))
  subst l
  apply Classical.byContradiction
  intro ht'
  apply hz
  refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (p.label u),?_⟩) ?_
  · have hn : dist u (p.center (p.label u)) ≤ r := p.near u
    rw [mem_ball,dist_comm]
    rw [dist_comm u] at hn
    change dist u x ≤ A^2*r+r/10 at hu'
    exact (dist_triangle _ u _).trans_lt (by unfold M; linarith only [hu',hr,hn])
  · have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 j (p.label u)
    apply he.subset
    rw [Method.active,Paint.active_iff]
    refine ⟨u,rfl,?_⟩
    rw [Rule.equation]
    exact ht'

end Room
end Gauge
end Critical.Shield.Method.Vary
end
