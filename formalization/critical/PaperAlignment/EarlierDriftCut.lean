import PaperAlignment.EarlierDriftSum

/-! A small global update equal to the difference of the two outer patches on inner inputs. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierDriftCutInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i j : ℕ}
    (h : s.Room w) {z : ℕ → Ω} {x : UnitTorus} {R E F τ : ℝ} (hτ : 0 < τ)

open scoped ContinuousMap
local notation "H" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)

theorem earlier_patch_telescope (h : s.Room w) (hi : i ≤ j) (z : ℕ → Ω) :
    s.potentialAt j w z-s.potentialAt i w z =
      ∑ l ∈ Finset.Ico i j, s.update l (h.mask l z) := by
  induction hi with
  | refl => simp
  | @step l hle ih =>
    rw [h.evolve,add_sub_right_comm,Finset.sum_Ico_succ_top hle,ih]

theorem earlier_patch_clip {z z' : ℕ → Ω} {r D : ℝ} (hD : 0 ≤ D)
    (hi : i ≤ j) (hj : j ≤ s.grid.k) (hr : Real.sqrt (s.grid.t j) ≤ r)
    (hz : h.Vacant z x (A^2*r) (2*τ) i j) (hz' : h.Vacant z' x (A^2*r) (2*τ) i j)
    (hd : ∀ l ∈ Finset.Ico i j, ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1)) →
      |h.mask l z y-h.mask l z' y| ≤ D) :
    ∃ U : UnitTorusOperator, Board.PatchLeg hτ x r A (Shot.price s i j*D) U ∧
      ∀ v : UnitTorusDomain, Screen.Supported v (testing R x) →
        (s.potentialAt j w z-s.potentialAt i w z) (v:H) -
        (s.potentialAt j w z'-s.potentialAt i w z') (v:H) = U (v:H) := by
  let Q (l : ℕ) := h.mask l z-h.mask l z'
  let U (l : ℕ) : Q₀ :=
    ⟨fun y => max (-D) (min D (Q l y)),continuous_const.max (continuous_const.min (Q l).continuous)⟩
  have hb (l : ℕ) (_ : l ∈ Finset.Ico i j) (y) : |U l y| ≤ D :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hD]) (min_le_left _ _)⟩
  have hv (l : ℕ) (hl : l ∈ Finset.Ico i j) (ht : s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 < 2*τ)
      (y : UnitTorus) (hy : dist y x ≤ A^2*r+Real.sqrt (s.grid.t (l+1))/10) : U l y = 0 := by
    change max (-D) (min D (h.mask l z y-h.mask l z' y)) = 0
    rw [hz l hl ht y hy,hz' l hl ht y hy,sub_zero,min_eq_right hD,max_eq_right (neg_nonpos.mpr hD)]
  have he (l : ℕ) (hl : l ∈ Finset.Ico i j) : Real.sqrt (s.grid.t (l+1)) ≤ r :=
    (Real.sqrt_le_sqrt (s.grid.increasing (Finset.mem_Ico.mp hl).2 hj)).trans hr
  refine ⟨_,earlier_patch_sum hτ U hD (Finset.Ico i j) hb he hv,?_⟩
  intro v hv
  rw [h.earlier_patch_telescope hi z,h.earlier_patch_telescope hi z',
    ←ContinuousLinearMap.sub_apply,← Finset.sum_sub_distrib,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro l hl
  rw [←map_sub]
  apply update_agrees s l (Q l) (U l) hv
  intro y hy
  obtain ⟨ha,hb⟩ := abs_le.mp (hd l hl y hy)
  change Q l y = max (-D) (min D (Q l y))
  rw [min_eq_right (show Q l y ≤ D from hb),max_eq_right (show -D ≤ Q l y from ha)]

end Room
end Gauge
end Critical.Shield.Method.Vary