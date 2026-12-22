import Critical.AnnulusFreeMotion

/-! Scale-correct estimates for the actual periodic samples and their
increments. The operator inside a column need only have a norm bound. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshTurnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
local notation "c" => unitScreeningGridCentre n

theorem grid_neg (a : Cell n) : c (-a) = -c a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← grid_add,neg_add_cancel]
  ext i
  simp [unitScreeningGridCentre, torusProjection4]

theorem row_add (x : UnitTorus) (u : UnitTorusL2) (i a : Cell n) :
    row hr x u (i+a) = row hr x (translate (c a) u) i := by
  have he : tile x (i+a) = c a + tile x i := by rw [tile,grid_add,tile]; abel
  rw [row,row,he,sampler,sampler,← physicalHeatVector_translate,tr_inner]

theorem row_diff (x : UnitTorus) (u : UnitTorusL2) (a : Cell n) :
    diff (row hr x u) a = row hr x (shift (c a) u) := by
  ext i
  rw [diff,row_add,shift,row,row,row,inner_sub_right]

theorem row_curl (x : UnitTorus) (u : UnitTorusL2) (a : Cell n) :
    curl (row hr x u) a = row hr x (twice (c a) u) := by
  ext i
  rw [curl,sub_eq_add_neg i a,row_add,row_add,grid_neg,twice_eq]
  simp only [row,inner_sub_right,inner_add_right,two_mul]

def scan (h : 0 < r) (x : UnitTorus) (u : UnitTorusL2) : Cell n → ℂ :=
  row h x (smooth h (smooth h u))

def relative (r : ℝ) (a : Cell n) := ‖c a‖ / r

theorem relative_neg (a : Cell n) : relative r (-a) = relative r a := by
  rw [relative,relative,grid_neg,norm_neg]

structure Controlled (r : ℝ) (f : Cell n → ℂ) (D : ℝ) : Prop where
  size : Data ((1/(n:ℝ))^2/r^2) f D
  first : ∀ a, Data ((1/(n:ℝ))^2/r^2) (diff f a) (D*relative r a)
  second : ∀ a, Data ((1/(n:ℝ))^2/r^2) (curl f a) (D*relative r a^2)

theorem control : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r), r ≤ 1 → 1/(n:ℝ) ≤ r →
      ∀ (x : UnitTorus) (u : UnitTorusL2) {D : ℝ}, 0 ≤ D → ‖u‖ ≤ D*r^2 →
        Controlled r (scan (n:=n) hr x u) (K*D) := by
  obtain ⟨B,hB,hb⟩ := sample_bound
  refine ⟨B*128^2,by positivity,?_⟩
  intro n _ r hr ht hn x u D hd hu
  constructor
  · rw [mul_assoc]
    exact hb hr ht hn x _ (by positivity)
      (((smooth_bound hr _).trans (smooth_bound hr _)).trans (hu.trans (by linarith only [mul_nonneg hd (sq_nonneg r)])))
  · intro a
    rw [scan,row_diff,← show B*(128^2*D*relative r a) = B*128^2*D*relative r a by ring]
    have hf := (smooth_bound hr u).trans hu
    have hc : 0 ≤ relative r a := div_nonneg (norm_nonneg _) hr.le
    refine hb hr ht hn x _ (by positivity) ((warm_shift hr _ _).trans ?_)
    rw [show 128*‖unitScreeningGridCentre n a‖/r = 128*relative r a by rw [relative]; ring]
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
    linarith only [mul_nonneg (mul_nonneg hd hc) (sq_nonneg r)]
  · intro a
    rw [scan,row_curl,← show B*(128^2*D*relative r a^2) = B*128^2*D*relative r a^2 by ring]
    refine hb hr ht hn x _ (by positivity) ((warm_twice hr _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by rw [relative]; ring)

end Critical.Tangent.FreeSum.Weight
