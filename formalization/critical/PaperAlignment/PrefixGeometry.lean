import Critical.RollingFirst
import Critical.JointCellOrigin

/-! Any fixed range of relative observation times meets only boundedly
many mesh cells. The short interval and its final face are counted. -/
noncomputable section
namespace Critical.Seed.Mesh
open Set Shield Shield.Alarm.Mass
set_option maxHeartbeats 650000

variable {β N τ x y σ : ℝ} {a : Setup β}
    (r : Mesh a N τ) {i j : ℕ}

def heatStride (a : Setup β) := Real.log (Real.sqrt (1+a.g))

theorem heatStride_pos (a : Setup β) : 0 < heatStride a := by
  apply Real.log_pos
  rw [Real.lt_sqrt (by norm_num)]
  linarith only [a.ratio]

theorem heatPoint (hj : j < r.k) :
    r.logPoint j = r.logPoint 0+j*heatStride a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Nat.lt_of_succ_lt hj
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← ih hh]
    rw [logPoint,logPoint,min_eq_left hj.le,min_eq_left hh.le,← r.full _ hj,
      Real.sqrt_mul (add_pos zero_lt_one a.ratio).le,
      Real.log_mul (Real.sqrt_pos.mpr (add_pos zero_lt_one a.ratio)).ne'
        (Real.sqrt_pos.mpr (r.pos _)).ne',add_comm]
    rfl

theorem heatCount {H : ℝ} (_hH : 0 ≤ H) (hj : j ≤ r.k)
    (hy : y ∈ r.arc i) (hx : x ∈ r.arc j) (ht : x-y ≤ H) :
    j-i ≤ ⌈H/heatStride a⌉₊+2 := by
  by_cases h : i+2 ≤ j
  · have hh := heatStride_pos a
    have hu := hy.2
    have hl := (r.logPoint_mono (Nat.sub_le j 1)).trans hx.1
    rw [heatPoint r (by omega : i+1 < r.k),Nat.cast_succ] at hu
    rw [heatPoint r (by omega : j-1 < r.k),Nat.cast_sub (by omega),Nat.cast_one] at hl
    have hz : ((j-(i+2):ℕ):ℝ) ≤ H/heatStride a := by
      rw [le_div_iff₀ hh,Nat.cast_sub h,Nat.cast_add,Nat.cast_ofNat]
      linarith only [hu,hl,ht]
    have hc : j-(i+2) ≤ ⌈H/heatStride a⌉₊ := by
      exact_mod_cast hz.trans (Nat.le_ceil _)
    omega
  omega

def heatLag (σ : ℝ) := -Real.log (16*σ)/2

theorem heatLag_nonneg (hσ : 0 < σ) (hu : σ ≤ 1/16) :
    0 ≤ heatLag σ :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by positivity) (by linarith))) (by norm_num)

theorem heatLag_time (hσ : 0 < σ) (x : ℝ) :
    radiusTime (x-heatLag σ)/16 = σ*(Real.exp x)^2 := by
  unfold radiusTime heatLag
  rw [sq,← Real.exp_add,show x - -Real.log (16*σ)/2 + (x - -Real.log (16*σ)/2) =
    Real.log (16*σ) + (x+x) by ring,Real.exp_add,Real.exp_log (by positivity),Real.exp_add]
  ring

theorem heatAnchor (hσ : 0 < σ) (hu : σ ≤ 1/16) (hj : j ≤ r.k)
    (hx : x ∈ r.arc j) :
    ∃ (i : ℕ) (y : ℝ), i ≤ j ∧ y ∈ r.arc i ∧ y ≤ x ∧
      j-i ≤ ⌈heatLag σ/heatStride a⌉₊+2 ∧
      σ*(Real.exp x)^2 ≤ radiusTime y/16 ∧
      ((i = 0 ∧ y = r.logPoint 0) ∨ σ*(Real.exp x)^2 = radiusTime y/16) := by
  have hh := heatLag_nonneg hσ hu
  have hs : r.logPoint 0 ≤ x := (r.logPoint_mono (Nat.zero_le _)).trans hx.1
  rcases le_total (x-heatLag σ) (r.logPoint 0) with h|h
  · refine ⟨0,r.logPoint 0,Nat.zero_le _,r.arc_left _,hs,r.heatCount hh hj
      (r.arc_left 0) hx (by linarith only [h]),?_,Or.inl ⟨rfl,rfl⟩⟩
    rw [← heatLag_time hσ]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr h) 2) (by norm_num)
  let y := x-heatLag σ
  have hy : y ≤ x := sub_le_self _ hh
  have ht := hy.trans hx.2
  obtain ⟨_,hb⟩ := r.first_spec h (ht.trans (r.log_terminal _))
  exact ⟨_,y,r.first_le ht,hb,hy,r.heatCount hh hj hb hx (by linarith),
    (heatLag_time hσ _).ge,Or.inr (heatLag_time hσ _).symm⟩

end Critical.Seed.Mesh
