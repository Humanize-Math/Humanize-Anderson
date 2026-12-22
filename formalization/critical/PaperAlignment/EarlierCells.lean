import PaperAlignment.ClusterComplete
import Critical.TransitCloudScatter

/-! A bounded list of labelled active cells for every recent window. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance earlierCellsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial


open Classical Cloud
open scoped ContinuousMap

namespace Cloud
variable {Z : Type} {τ : ℝ} {s : Setup β} {r : Mesh s N τ}
  {F : ℕ → C(UnitTorus,ℝ)} {Y : ∀ j, Fin (r.tiles j).n → Set Z}
  {k n d : ℕ} {z : Z}

/-- One list contains pairs of time and cell label, so that different
labels at the same time are charged separately. -/
def RecentCells (r : Mesh s N τ) (F : ℕ → C(UnitTorus,ℝ)) (k n d : ℕ) : Prop :=
  ∀ j ≤ k, j < r.k → ∀ x : UnitTorus,
    ∃ t : Finset ((l : ℕ) × Fin (r.tiles l).n), t.card ≤ n ∧
      ∀ l < j, r.t (j+1) ≤ N^d*r.t (l+1) →
      ∀ y, dist y x ≤ (N^4+1)*Real.sqrt (r.t (j+1)) →
        F l y ≠ 0 → ⟨l,(r.tiles l).label y⟩ ∈ t

theorem RecentCells.compact (hn : 1 ≤ N) (h : RecentCells r F k n d) :
    CompactPast r F k n d N := by
  intro j hj hj' x
  obtain ⟨t,ht,hs⟩ := h j hj hj' x
  refine ⟨t.image Sigma.fst,Finset.card_image_le.trans ht,?_⟩
  intro l hl hh y hy he
  have h₀ : N^2+1 ≤ N^4+1 := add_le_add (pow_le_pow_right₀ hn (by decide)) le_rfl
  exact Finset.mem_image_of_mem _ (hs l hl hh y
    (hy.trans (mul_le_mul_of_nonneg_right h₀ (Real.sqrt_nonneg _))) he)

theorem recent (hn : 1 ≤ N)
    (hy : ∀ l < k, ∀ y, F l y ≠ 0 → z ∈ Y l ((r.tiles l).label y))
    (h : PolynomialCount r Y ((d+4:ℕ):ℝ) K z) (hk : K ≤ n) :
    RecentCells r F k n d := by
  intro j hj hj' x
  let w := Real.sqrt (r.t (j+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  let I := (Finset.range r.k).filter (fun l =>
    w/N^(d+4) ≤ Real.sqrt (r.t (l+1)) ∧ Real.sqrt (r.t (l+1)) ≤ N^(d+4)*w)
  let J (l : ℕ) := (r.tiles l).litNear (fun u => z ∈ Y l u) x (4*N^(d+4)*w)
  refine ⟨I.sigma J,?_,?_⟩
  · have hh := (h x w hw).trans hk
    simp only [Real.rpow_natCast] at hh
    rw [Finset.card_sigma]
    exact Nat.cast_le (α := ℝ) |>.mp (by rw [Nat.cast_sum]; exact hh)
  intro l hl ht y hd hF
  let v := Real.sqrt (r.t (l+1))
  have hv : 0 < v := Real.sqrt_pos.mpr (r.pos _)
  have hvw : v ≤ w := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) hj')
  have hp := zero_lt_one.trans_le hn
  have h₁ : w ≤ N^(d+4)*v := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ht.trans ?_⟩
    rw [mul_pow,Real.sq_sqrt (r.pos _).le,←pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) (r.pos _).le
  have h₂ : w ≤ N^(d+4)*w := le_mul_of_one_le_left hw.le (one_le_pow₀ hn)
  refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hl.trans hj'),
    (div_le_iff₀' (by positivity)).mpr h₁,hvw.trans h₂⟩,?_⟩
  refine ((r.tiles l).litNear_iff _ _ _ _).mpr ⟨?_, hy l (hl.trans_le hj) y hF⟩
  have h₃ : N^4*w ≤ N^(d+4)*w :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) hw.le
  refine (dist_triangle x y _).trans_lt ?_
  have h₄ : dist y ((r.tiles l).center ((r.tiles l).label y)) ≤ v := (r.tiles l).near _
  change dist y x ≤ (N^4+1)*w at hd
  rw [dist_comm x y]
  linarith only [h₄,hd,h₃,hvw,h₂,hw]

#print axioms recent
end Cloud
end Critical.Shield.Method