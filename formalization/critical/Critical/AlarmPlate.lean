import Critical.AlarmCloud
import FixedMass.RareRoughPolyChart

/-! The physical amplitudes on the expanding charts. Index i counts
insertions backwards from the observation. It is zero when no such
insertion occurred, including at the first observation. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


def shrink (q : Seed.Plan β) := Real.sqrt ((1+q.setup.g)⁻¹)

theorem shrink_pos (q : Seed.Plan β) : 0 < shrink q :=
  Real.sqrt_pos.mpr (inv_pos.mpr (add_pos zero_lt_one q.setup.ratio))

theorem shrink_lt (q : Seed.Plan β) : shrink q < 1 := by
  have hg := q.setup.ratio
  have he := inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 hg)
  have hp := Real.sq_sqrt (inv_nonneg.mpr (add_pos zero_lt_one hg).le)
  unfold shrink
  nlinarith only [he,hp]

theorem shrink_sq (q : Seed.Plan β) :
    shrink q ^ 2 = (1+q.setup.g)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (add_pos zero_lt_one q.setup.ratio).le)

namespace Visit
variable (b : Visit (law P : Measure (Space Ω)) scope) (hv : Regular b.p)

def paint (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hv : Regular b.p) :=
  let n : ℝ := ⌊b.p.i.length⌋₊
  let hn : 0 < n := by unfold n; exact_mod_cast Nat.floor_pos.mpr hv.large.le
  let f := m.rule W b.p.r b.p.a n
  f.paint b.p.r hn (b.p.pre 0)

def chart (x : Coordinates 4) := rareRoughCellProjection b.radius b.site.z x

theorem chart_dist (x : Coordinates 4) :
    dist b.site.z (b.chart x) ≤ b.radius*‖x‖ := by
  have he : b.chart 0 = b.site.z := by
    rw [chart,rareRoughCellProjection,smul_zero,
      show torusProjection4 1 0 = 0 by ext i; simp [torusProjection4],add_zero]
  have hh : dist (b.chart 0) (b.chart x) ≤ b.radius*dist (0:Coordinates 4) x :=
    dist_rareRoughCellProjection_le b.radius_pos.le b.site.z 0 x
  rwa [he,dist_zero_left] at hh

def prev (i : ℕ) := b.j-(i+1)

theorem prev_lt {i : ℕ} (hi : i < b.j) : b.prev i < b.j := by unfold prev; omega

def cellRadius (i : ℕ) := Real.sqrt (b.p.r.t (b.prev i+1))

theorem cellRadius_pos (i : ℕ) : 0 < b.cellRadius i := Real.sqrt_pos.mpr (b.p.r.pos _)

theorem cellRadii {i : ℕ} (hi : i < b.j) :
    b.radius * (shrink q*shrink q^i) ≤ b.cellRadius i ∧ b.cellRadius i ≤ b.radius * shrink q^i := by
  have h₀ := b.radius_pos
  have hw := b.cellRadius_pos i
  have ha := shrink_pos q
  have hp : 0 < b.time := b.p.r.pos _
  have he : b.cellRadius i^2 = b.radius^2 * (b.phase * (shrink q^i)^2) := by
    rw [cellRadius,Real.sq_sqrt (b.p.r.pos _).le,radius,
      Real.sq_sqrt hp.le,← pow_mul,Nat.mul_comm i,pow_mul,shrink_sq,inv_pow,
      ← div_eq_mul_inv,← b.past_time i hi,mul_div_cancel₀ _ hp.ne']
    rfl
  constructor
  · apply le_of_sq_le_sq _ hw.le
    rw [he,mul_pow,mul_pow,shrink_sq,← one_div (1+q.setup.g)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b.phase_mem.1
      (sq_nonneg _)) (sq_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) b.phase_mem.2) (sq_nonneg _)

def plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hv : Regular b.p) (ω : Space Ω) (i : ℕ) (x : Coordinates 4) :=
  if i < b.j then
    (q.setup.M * (b.time / b.p.r.t (b.prev i+1))) *
      (b.paint W hv).m (b.prev i) ω (b.chart x)
  else 0

theorem plate_nonneg (ω : Space Ω) (i : ℕ) (x : Coordinates 4) :
    0 ≤ b.plate W hv ω i x := by
  unfold plate
  split
  · exact mul_nonneg (mul_nonneg q.setup.nonneg (div_nonneg (b.p.r.pos _).le (b.p.r.pos _).le))
      ((b.paint W hv).range _ _ _).1
  · exact le_rfl

theorem plate_bound (ω : Space Ω) (i : ℕ) (x : Coordinates 4) :
    b.plate W hv ω i x ≤ q.setup.M / (shrink q*shrink q^i)^2 := by
  have ha := shrink_pos q
  have hm := q.setup.nonneg
  unfold plate
  split
  · rename_i hi
    have hh : 0 < b.time := b.p.r.pos _
    refine (mul_le_of_le_one_right
      (mul_nonneg hm (div_pos hh (b.p.r.pos _)).le)
      ((b.paint W hv).range _ _ _).2).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (b.p.r.pos _) (by positivity),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hm
    have he := pow_le_pow_left₀ (mul_nonneg b.radius_pos.le (by positivity)) (b.cellRadii hi).1 2
    rw [mul_pow,radius,Real.sq_sqrt hh.le,cellRadius,Real.sq_sqrt (b.p.r.pos _).le] at he
    exact he
  · positivity

theorem plate_active {ω : Space Ω} {i : ℕ} {x : Coordinates 4}
    (h : b.plate W hv ω i x ≠ 0) :
    i < b.j ∧ ω ∈ b.active W hv (b.prev i) ((b.p.r.tiles (b.prev i)).label (b.chart x)) := by
  unfold plate at h
  split at h
  · rename_i hi
    exact ⟨hi,(b.paint W hv).active_iff b.p.r _ _ ω |>.mpr
      ⟨b.chart x,rfl,right_ne_zero_of_mul h⟩⟩
  · contradiction

end Visit
end Critical.Shield.Alarm

