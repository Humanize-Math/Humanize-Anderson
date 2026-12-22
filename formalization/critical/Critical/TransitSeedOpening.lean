import Critical.ScalarPrefix

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitSeedOpeningInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β N v L B c x : ℝ} {i : Cutoff} {q : Plan β}
  {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {d : Kinetic}



/-- The two grids bordering an integer length. At that length either
integer parameter is permitted. The physical cutoff itself is unchanged. -/
structure Opening (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (L B N : ℝ) (i : Cutoff) (n : ℕ) (τ : ℝ) : Prop where
  start : Start φ W q.setup L B N i
  low : n ≤ ⌊i.length⌋₊
  high : i.length ≤ (n:ℝ)+1
  good : q.setup.Good N n
  first : τ = Real.exp (-2*((n:ℝ)+1))/(8*(L+B+1))

namespace Opening
variable {n : ℕ} {τ : ℝ} (h : Opening φ W q L B N i n τ)

def current (h : Start φ W q.setup L B N i) :
    Opening φ W q L B N i ⌊i.length⌋₊ (micro L B i) :=
  ⟨h,le_rfl,(Nat.lt_floor_add_one _).le,h.good,rfl⟩

include h in
theorem lower : micro L B i ≤ τ := by
  rw [h.first,micro]
  have hl := h.start.hl
  have hb := h.start.hb
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [Nat.cast_le (α := ℝ) |>.mpr h.low])) (by positivity)

include h in
theorem potential (he : q.setup.potential/micro L B i ≤ Real.exp (6*N)) :
    q.setup.potential/τ ≤ Real.exp (6*N) :=
  (div_le_div_of_nonneg_left q.setup.bound
    (micro_pos h.start.hl h.start.hb i) h.lower).trans he

include h in
theorem bottom : Real.exp (-6*N) ≤ τ :=
  (micro_bottom h.start.hl h.start.hb h.start.bottom h.start.high).trans h.lower

include h in
theorem top : τ ≤ Real.exp (-N)^2 := by
  rw [h.first,sq,← Real.exp_add]
  have hd : 1 ≤ 8*(L+B+1) := by linarith only [h.start.hl,h.start.hb]
  exact (div_le_self (Real.exp_pos _).le hd).trans
    (Real.exp_le_exp.mpr (by linarith only [h.start.low,h.high]))

include h in
theorem clipped (hm : |c-1| ≤ L/i.ε^2) (d : Kinetic) (x : Ω × ℝ) :
    τ*‖(sample φ W B i c d).V x‖ ≤ 1/8 := by
  have hl := h.start.hl
  have hb := h.start.hb
  have ht := (micro_pos hl hb i).le.trans h.lower
  refine (mul_le_mul_of_nonneg_left ((size φ W hb i c d x).trans
    (add_le_add hm le_rfl)) ht).trans ?_
  have hd : 0 < 8*(L+B+1) := by positivity
  have hs : Real.exp (-2*((n:ℝ)+1)) * Real.exp (2*i.length) ≤ 1 := by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [h.high]
  rw [h.first,← add_div,← mul_one_div (L+B),inv_sq,div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hs (add_nonneg hl hb.le)]

include h in
theorem active (r : Mesh q.setup N τ) (j : ℕ) (hj : j < r.k) (hx : |x| ≤ 2*β/1000) :
    ∃ u : ActiveRadius β N, u.w^2 = r.t (j+1) ∧ u.p = min 1 (deviation i x τ (r.t (j+1))) := by
  have tw := r.pos (j+1)
  have hw : Real.sqrt (r.t (j+1)) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  have hd : 0 ≤ deviation i x τ (r.t (j+1)) := (Real.exp_pos _).le
  have hp := Real.sqrt_pos.mpr (micro_pos h.start.hl h.start.hb i)
  have he : elapsed i τ (r.t (j+1)) ≤ elapsed i (micro L B i) (r.t (j+1)) :=
    div_le_div_of_nonneg_right (Real.log_le_log
      (div_pos (Real.sqrt_pos.mpr tw) (hp.trans_le (Real.sqrt_le_sqrt h.lower)))
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp (Real.sqrt_le_sqrt h.lower)))
        i.length_pos.le
  let u : ActiveRadius β N :=
    { n := i.length
      L := i.length
      x := x
      t := elapsed i τ (r.t (j+1))
      w := Real.sqrt (r.t (j+1))
      p := min 1 (deviation i x τ (r.t (j+1)))
      block := ⟨h.start.low,by linarith only [h.start.high,h.start.low,i.length_pos]⟩
      length := ⟨i.length_pos.le,by linarith⟩
      defect := hx
      radius := ⟨Real.sqrt_pos.mpr tw,hw⟩
      location := (location tw h.start.hl h.start.hb h.start.offset).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) i.length_pos.le)
      probability := ⟨le_min zero_le_one hd,min_le_left _ _⟩
      activation := min_le_right _ _ }
  exact ⟨u,Real.sq_sqrt tw.le,rfl⟩

end Opening
end Critical.Seed
