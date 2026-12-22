import Critical.ClockProfileDet

/-! Separate kinetic trace jumps from the two determinant endpoint corrections. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}

def bJump (r : v.Retained) (G : KineticMatrix) (index : ℕ → ℕ) (time : ℕ → ℝ) (j : ℕ) :=
  |B r (index (j+1)) G (time (j+1))-B r (index j) G (time (j+1))|

def tJump (r : v.Retained) (G : KineticMatrix) (index : ℕ → ℕ) (time : ℕ → ℝ) (j : ℕ) :=
  |T r (index (j+1)) G (time (j+1))-T r (index j) G (time (j+1))|

def endsFee (r : v.Retained) (G : KineticMatrix) (n : ℕ)
    (index : ℕ → ℕ) (time : ℕ → ℝ) (j : ℕ) :=
  |value r G n index time j-T r (index j) G (time j)|

theorem endsFee_sides (r : v.Retained) (G : KineticMatrix) (index : ℕ → ℕ) (time : ℕ → ℝ) (j : ℕ) (hj : j = 0 ∨ n ≤ j) :
    endsFee r G n index time j =
      |terminal r (index j) G (time j)-T r (index j) G (time j)| := by
  rw [endsFee,value,if_pos hj]

theorem endsFee_sum (r : v.Retained) (G : KineticMatrix) (index : ℕ → ℕ)
    (time : ℕ → ℝ) (hn : 0 < n) :
    (∑ j ∈ Finset.range n, (endsFee r G n index time j+endsFee r G n index time (j+1))) =
      endsFee r G n index time 0+endsFee r G n index time n := by
  rw [Finset.sum_add_distrib,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn),
    Finset.sum_eq_single_of_mem (n-1) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel hn]
  · intro j hj he
    have := Finset.mem_range.mp hj
    rw [endsFee,value,if_neg (by omega),sub_self,abs_zero]
  · intro j hj he
    have := Finset.mem_range.mp hj
    rw [endsFee,value,if_neg (by omega),sub_self,abs_zero]

theorem bill_item (r : v.Retained) (G : KineticMatrix) (n : ℕ) (index : ℕ → ℕ) (time : ℕ → ℝ)
    (hi : 0 < i) (hd : 0 ≤ D*N) (j : ℕ) :
    4*i*bill r G n index time i D N j ≤
      (D*N)^2*bJump r G index time j +
        D*N*(endsFee r G n index time j+endsFee r G n index time (j+1)+tJump r G index time j) := by
  rw [bill,cost,cost,mul_add,mul_div_cancel₀ _ (by positivity : 4*i ≠ 0),
    mul_div_cancel₀ _ (by positivity : 4*i ≠ 0),sub_self,abs_zero,mul_zero,
    bJump,tJump,endsFee,endsFee,abs_sub_comm (T r _ _ _)]
  have he := abs_sub_le (value r G n index time (j+1)) (T r (index (j+1)) G (time (j+1)))
    (T r (index j) G (time (j+1)))
  linarith only [mul_le_mul_of_nonneg_left he hd]

end Critical.TwoLoop.Physical
