import Critical.JointWindow

/-! Move the center of the test to a grid point of the largest cell.
Both that displacement and the displacement to each activated cell
center are included in the radius of the counting window. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ R L n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (b : Mesh s N τ)

def cloudPower (J f : ℕ) := 2+packingPower J f*(2*J+1)

theorem neighborhood_reach (hn' : n ≤ i.length) {J f : ℕ}
    (hi : 1 ≤ i.length) (hL : (2*(J:ℝ)+1)*(m.C+2)+3 ≤ i.length) {k l : ℕ}
    (hk : k < b.k) (hl : l < k)
    (ht : b.t (k+1) ≤ (spread i J f)^(2*J+1)*b.t (l+1))
    (x y : UnitTorus) (hy : dist y x ≤ (2*J+1:ℝ)*(m.C*n+2)*Real.sqrt (b.t (k+1))) :
    (b.tiles l).label y ∈ Cloud.neighborhood b (i.length^cloudPower J f)
      ((b.tiles k).center ((b.tiles k).label x)) l := by
  let w := Real.sqrt (b.t (k+1))
  let v := Real.sqrt (b.t (l+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (b.pos _)
  have hv : 0 < v := Real.sqrt_pos.mpr (b.pos _)
  have hvw : v ≤ w := Real.sqrt_le_sqrt (b.increasing (Nat.succ_le_succ hl.le) hk)
  let d := packingPower J f*(2*J+1)
  have hd : w ≤ i.length^d * v := by
    have := i.length_pos
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ht.trans_eq ?_⟩
    unfold spread v d
    rw [mul_pow,Real.sq_sqrt (b.pos _).le,← pow_mul,← pow_mul,← pow_mul]
    ring_nf
  let T := (2*(J:ℝ)+1)*(m.C*n+2)
  have hm := m.size
  have hh : T + 3 ≤ i.length^2 := by
    have he := mul_le_mul_of_nonneg_right hL i.length_pos.le
    have h₀ : m.C*n+2 ≤ (m.C+2)*i.length := by
      linarith only [mul_le_mul_of_nonneg_left hn' hm.le,hi]
    unfold T
    linarith only [he,hi,mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2*(J:ℝ)+1)]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩
  let X := (b.tiles k).center ((b.tiles k).label x)
  let Y := (b.tiles l).center ((b.tiles l).label y)
  have hX : dist X x ≤ w := (dist_comm _ _).trans_le ((b.tiles k).near _)
  have hY : dist y Y ≤ v := (b.tiles l).near _
  have hx : dist X Y ≤ w+(T*w+v) :=
    (dist_triangle X x Y).trans (add_le_add hX ((dist_triangle x y Y).trans
      (add_le_add ((dist_comm _ _).trans_le hy) hY)))
  refine (lt_of_le_of_lt hx (show w+(T*w+v) < (T+3)*w by linarith only [hvw,hw])).trans_le ?_
  have h₁ := mul_le_mul hh hd hw.le (sq_nonneg _)
  rw [← mul_assoc,← pow_add] at h₁
  exact h₁

theorem cloud_of_scattered {Z : Type} (F : ℕ → C(UnitTorus,ℝ))
    {Y : ∀ j, Fin (b.tiles j).n → Set Z} {z : Z}
    (hn' : n ≤ i.length) {J f : ℕ}
    (hi : 1 ≤ i.length) (hL : (2*(J:ℝ)+1)*(m.C+2)+3 ≤ i.length)
    (hy : ∀ j y, F j y ≠ 0 → z ∈ Y j ((b.tiles j).label y))
    (hs : Cloud.scattered b Y (i.length^cloudPower J f) J z) :
    m.cloud b F n (spread i J f) J := by
  intro k hk x
  let u := (b.tiles k).label x
  refine ⟨_,hs k hk u,?_⟩
  intro l hl ht y hd hF
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,_,m.neighborhood_reach i b hn'
    hi hL hk hl ht x y hd,hy l y hF⟩

end Critical.Shield.Method

