import Critical.TangentFlatGrid
import Critical.PivotGeometry

noncomputable section
namespace Critical.Tangent.Radii.FlatGrid
open Filter Set
set_option maxHeartbeats 320000

variable {β A θ C g : ℝ} (p : FlatGrid A β θ)

def atTime (i : ℕ) := p.part.time (min i p.part.count)

theorem ordered : Monotone p.atTime :=
  fun i j h => p.part.mono (mul_pos p.fit.power (Real.log_pos p.fit.positive)).le
    (mem_Iic.mpr (min_le_right i p.part.count)) (mem_Iic.mpr (min_le_right j p.part.count)) (min_le_min_right _ h)

theorem first : p.atTime 0 = firstTime A θ := by
  rw [atTime,min_eq_left (Nat.zero_le _),p.part.start]

theorem last : p.atTime p.part.count = -β*A := by
  rw [atTime,min_self,p.part.stop]

theorem interval (i : ℕ) : p.atTime i ∈ Icc (firstTime A θ) (-β*A) := by
  refine ⟨p.first.ge.trans (p.ordered (Nat.zero_le _)),?_⟩
  exact (p.part.mono (mul_pos p.fit.power (Real.log_pos p.fit.positive)).le
    (mem_Iic.mpr (min_le_right i p.part.count)) (mem_Iic.mpr le_rfl) (min_le_right _ _)).trans_eq p.part.stop

theorem hits (y : ℝ) (hy : y = middleTime A β ∨ y = -β*(2*A)) :
    ∃ i ≤ p.part.count, p.atTime i = y := by
  have he : ∃ i ≤ p.part.count, p.part.time i = y := by
    rcases hy with rfl|rfl
    · exact p.middle
    · exact p.second
  obtain ⟨i,hi,h⟩ := he
  exact ⟨i,hi,by rw [atTime,min_eq_left hi,h]⟩

def scale (i : ℕ) := Real.exp (p.atTime i)

theorem ratio {i : ℕ} (hi : i < p.part.count) :
    A^θ ≤ p.scale (i+1)/p.scale i ∧ p.scale (i+1)/p.scale i ≤ Real.exp 1*A^θ := by
  have ha := zero_lt_one.trans p.fit.positive
  rw [scale,scale,← Real.exp_sub,Real.rpow_def_of_pos ha,← Real.exp_add,atTime,atTime,
    min_eq_left (show i+1 ≤ p.part.count from hi),min_eq_left hi.le,Real.exp_le_exp,Real.exp_le_exp]
  obtain ⟨hl,hu⟩ := p.part.widths i hi
  constructor <;> linarith only [hl,hu]

theorem bounds (r : Regime C A θ) {i : ℕ} (hi : i < p.part.count) :
    16 ≤ p.scale (i+1)/p.scale i ∧ 2*C ≤ p.scale (i+1)/p.scale i ∧
      p.scale (i+1)/p.scale i ≤ (A^θ)^2 := by
  obtain ⟨hl,hu⟩ := p.ratio hi
  refine ⟨by linarith only [hl,r.low],by linarith only [hl,r.constant,r.low],hu.trans ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [r.upper,Real.exp_pos 1])
    (zero_le_one.trans r.ready.ratio)

def geometry (r : Regime C A θ) (hg : 0 < g) (hq : g^2*A ≤ 64) :
    Geometry C A (A^θ) where
  J := p.part.count
  s := p.scale
  A := A^(1/2000:ℝ)
  a := A^(1/5000:ℝ)
  R := (A^θ)^(1/8:ℝ)
  g := g
  ε := 1/20
  radius _ _ := Real.exp_pos _
  ratio _ := p.bounds r
  loss := Real.rpow_nonneg (zero_le_one.trans r.ready.ratio) _
  loss_le := le_rfl
  factor := Real.one_le_rpow r.ready.large (by norm_num)
  fixed := Real.rpow_le_rpow_of_exponent_le r.ready.large (by norm_num)
  inflate i hi := r.inflate (div_pos (Real.exp_pos _) (Real.exp_pos _)).le (p.bounds r hi).2.2
  enlarge := by
    rw [← Real.rpow_mul (zero_le_one.trans r.ready.large)]
    exact Real.rpow_le_rpow_of_exponent_le r.ready.large (by linarith only [r.short])
  small := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans r.ready.large)]
    norm_num
  coupling := hg
  weak := r.weak hg hq
  init := ⟨by norm_num,le_rfl⟩

end Critical.Tangent.Radii.FlatGrid
