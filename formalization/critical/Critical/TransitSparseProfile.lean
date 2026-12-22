import Critical.TransitMomentNear
import Critical.AnnulusRateCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseProfileInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


include p in
/-- Each layer keeps the exponential saving at its own radius,
even if the observation lies much later. -/
theorem sparse_profile {R : ℝ} (ha : s.SiteAlarms J R)
    (hu : β ≤ 1/100000000) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hp : w ∈ Plate β J A) (hs : s.BeforeShot w y (2*R))
    (hy : y ≤ -β*A) (he : h.LateCells (j₀) (Real.exp ((12/5)*y)))
    (l : ℕ) (hl : l < j₀) (i : Fin (s.grid.tiles l).n) :
    (ν₀).real (h.alarmCell l i) ≤ Real.exp ((12/5)*s.grid.logPoint (l+1)+1) := by
  rw [Room.alarmCell,m.readMask_real]
  by_cases hh : -β*(-w.1) ≤ s.grid.logPoint (l+1)
  · refine (he l hl hh i).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hh,hy,hu,mul_le_mul_of_nonneg_left h.hi q.beta.le]
  have h₀ : s.grid.logPoint (l+1) < y := lt_of_not_ge
    fun hu => not_le.mpr hl (s.grid.first_le hu)
  obtain ⟨t,ht,hy⟩ := exists_between (lt_min (lt_min h₀ (lt_of_not_ge hh))
    (show s.grid.logPoint (l+1) < s.grid.logPoint (l+1)+1/3 by linarith))
  obtain ⟨hy,htop⟩ := lt_min_iff.mp hy
  obtain ⟨hy,hy'⟩ := lt_min_iff.mp hy
  have ht' : s.Shot t :=
    let H := s.grid.first_spec ((s.grid.logPoint_mono (Nat.zero_le _)).trans ht.le)
      (hy.le.trans (p.arc.2.trans (s.grid.log_terminal _)))
    ⟨H.1,H.2⟩
  have h₄ : l < s.grid.firstFace t :=
    lt_of_not_ge fun hl' => not_le.mpr ht (ht'.arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl')))
  have h₅ : s.BeforeShot w t (2*R) := fun j hj u h hu => hs j hj u h (hu.trans hy)
  refine (ha ht' h hp h₅ hw hy'.le l h₄ i).trans (Real.exp_le_exp.mpr ?_)
  linarith only [htop]


end Gauge.Shot
end Critical.Shield.Method.Vary
