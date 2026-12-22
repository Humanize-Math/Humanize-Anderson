import Critical.StripMovingRate

/-! Charges for both end readings and intermediate changes of the
observation schedule, with an integrated local variation. -/
noncomputable section
namespace Critical.Trajectory.StripChain
open Filter Set Chart Topology Body
open Chart.Partition
set_option maxHeartbeats 260000
variable {a b t K N δ c d V H y₀ y₁ : ℝ} {p : StripChain Body a b}
  {F : ℕ → ℝ × Body × Body → ℝ} {U : ℕ → ℝ → Prop} {x : Body} {j : ℕ}

theorem moving_charged
    (hV : 0 ≤ fieldCost K N c) (hH : 0 ≤ sensitivity K N δ d)
    (h : ∀ i < p.n, ∀ s ∈ p.arc i, (∀ u ∈ Icc (p.time i) s, U i u) →
      |p.seen x F i s-p.seen x F i (p.time i)| ≤ (s-p.time i)*movingRate K N δ c d)
    (hc : ∀ i, i+1 < p.n → U i (p.time (i+1)) → U (i+1) (p.time (i+1)) →
      |p.seen x F (i+1) (p.time (i+1))-p.seen x F i (p.time (i+1))| ≤ fieldCost K N c/2)
    (ha : |y₀-p.seen x F 0 (p.time 0)| ≤ fieldCost K N c/4)
    (hy : |y₁-p.seen x F j t| ≤ fieldCost K N c/4) :
    p.Charged x U K N δ c d j t y₀ y₁ := by
  intro hb hj ht hu
  let z (i : ℕ) := if i ≤ j then if i = 0 then y₀ else p.seen x F i (p.time i) else y₁
  apply travel_track (p:= (hb.prefix hj ht)) (z:=z)
    (by simp only [z,Nat.zero_le,if_true])
    (show z (j+1) = y₁ from if_neg (Nat.not_succ_le_self _)) hV hH
  intro i hi
  have hi' : i ≤ j := Nat.le_of_lt_succ hi
  have hh : |z i - p.seen x F i (p.time i)| ≤ fieldCost K N c/4 := by
    unfold z
    rw [if_pos hi']
    split
    next he => subst i; exact ha
    rw [sub_self,abs_zero]
    positivity
  have hs : p.cut t (i+1) ∈ p.arc i :=
    ⟨le_min (p.le i) ((p.order hi').trans ht.1),min_le_left _ _⟩
  have he := h i (hi'.trans_lt hj) _ hs (fun u hu' =>
    hu.at_time hi' ⟨hu'.1,hu'.2.trans hs.2⟩ (hu'.2.trans (min_le_right _ _)))
  have hjump : |z (i+1)-p.seen x F i (p.cut t (i+1))| ≤ fieldCost K N c/2 := by
    unfold z
    rcases hi'.eq_or_lt with rfl|hil
    · rw [if_neg (Nat.not_succ_le_self _),cut,min_eq_right ht.2]
      linarith only [hy,hV]
    rw [if_pos (show i+1 ≤ j from hil),if_neg (Nat.succ_ne_zero _),cut_eq ht hil]
    exact hc i (Nat.lt_of_le_of_lt hil hj)
      (hu.1 i hil _ (right_mem_Icc.mpr (p.le i)))
      (hu.at_time hil (left_mem_Icc.mpr (p.le (i+1))) ((p.order hil).trans ht.1))
  change |z (i+1)-z i| ≤ _ + (p.cut t (i+1)-p.cut t i)*_
  rw [cut_eq ht hi',abs_le]
  constructor <;> linarith only [abs_le.mp hjump,abs_le.mp he,abs_le.mp hh,hV]

end Critical.Trajectory.StripChain
