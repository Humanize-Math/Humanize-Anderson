import PaperAlignment.EarlierNearProjection
import Critical.AnnulusEvenSums

/-! Passing from one offset to the observed cell with a quadratic radius factor. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Set Filter Metric
open Critical.Tangent.Cylindrical Channel Local
open Critical.Seed Critical.Shield.Alarm.Mass
open scoped NNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {n : ℕ} {r κ : ℝ} (b : Seed.Cover r) (j : Fin b.n)
local notation "μ" => (volume : Measure UnitTorus)


open Critical.Tangent.FreeSum


open Critical.Tangent.Even
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {Y t : ℝ} {p : ℕ}


private theorem rootLp {B : ℝ} {H : Type*} [NormedAddCommGroup H] {Y : Ω → H} {n : ℕ} (hb : 0 ≤ B)
    :
    eLpNorm (fun z => ‖Y z‖^2) n ν ≤ ENNReal.ofReal (B^2) ↔
      eLpNorm Y ((2*n : ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal B := by
  have h := eLpNorm_norm_rpow («μ» := ν) (p := (n:ℝ≥0∞)) Y (show 0 < ((2:ℕ):ℝ) by norm_num)
  have he : eLpNorm (fun z => ‖Y z‖^2) n ν =
      eLpNorm Y ((2*n : ℕ):ℝ≥0∞) ν ^ 2 := by
    simpa only [Real.rpow_natCast,ENNReal.rpow_natCast,
      Nat.cast_mul,ENNReal.ofReal_natCast,mul_comm (n:ℝ≥0∞)] using h
  rw [he,ENNReal.ofReal_pow hb,← ENNReal.rpow_natCast,← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_iff (by norm_num)


include b in
theorem motion_larger_cell (a : Cover t) (i : Fin a.n) (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < t)
    (u : Ω → Directions n) (hu : AEStronglyMeasurable u ν) (hp : p ≠ 0)
    (hb : ∀ x, Bound ν (2*p) (fun z => beams n x r (u z)) Y) :
    Bound ν (2*p) (fun z => crudeCell a i (u z)) ((2*(t/r+2)+1)^2 * Y) := by
  let D := t/r+2
  have hd : 0 < D := by unfold D;positivity
  let T (j : Fin b.n) (z : Ω) := crudeCell b j (crudeCell a i (u z))
  let C (j : Fin b.n) := (ball (b.center j) (D*r)).indicator (fun _ => Y) (a.center i)
  have hy := (hb 0).pos
  have hm := (crudeCell a i).continuous.comp_aestronglyMeasurable hu
  have hc : ∀ j, Bound ν (2*p) (T j) (C j) := by
    intro j
    have hh := (crudeCell b j).continuous.comp_aestronglyMeasurable hm
    by_cases hj : a.center i ∈ ball (b.center j) (D*r)
    · unfold C
      rw [indicator_of_mem hj]
      exact (hb _).major hh (.of_forall fun z => motion_intersection b j (u z) a i)
    unfold C
    rw [indicator_of_not_mem hj]
    have h₀ : r+t < dist (a.center i) (b.center j) := by
      have hx : D*r = t+2*r := by unfold D;field_simp
      exact lt_of_lt_of_le (by linarith only [hx,hr]) (not_lt.mp hj)
    have h₁ : T j = 0 := funext fun z => motion_empty b j (u z) a i h₀
    rw [h₁]
    exact ⟨le_rfl,aestronglyMeasurable_zero,by simp⟩
  have hh (j) : Bound ν p (fun z => ‖T j z‖^2) (C j^2) :=
    ⟨sq_nonneg _,(hc j).measured.norm.pow _,(rootLp (hc j).pos).mpr (hc j).upper⟩
  have hs := Bound.sum (T:=fun j z => ‖T j z‖^2) (C:=fun j => C j^2)
    hp Finset.univ (fun j _ => hh j)
  have he : (∑ j, C j^2) ≤ ((2*D+1)^2 * Y)^2 := by
    rw [mul_pow,←pow_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (b.overlap hr hr' hd (a.center i)) (sq_nonneg Y))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro j hj
    by_cases hx : a.center i ∈ ball (b.center j) (D*r) <;> simp [C,hx]
  refine ⟨by positivity,hm,(rootLp (by positivity)).mp ?_⟩
  have hi (z) := motion_partition b (crudeCell a i (u z))
  simp_rw [hi]
  exact (hs.mono he).upper

end Critical.Shield.Method.Vary.Gauge.Room