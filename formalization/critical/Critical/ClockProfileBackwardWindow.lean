import Critical.ClockProfileBackwardCap

/-! Backward integration up to an arbitrary terminal time inside a retained arc. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}



namespace Backward


variable {S b q J₀ U₀ E : ℝ}


variable {ε R v₀ H : ℝ}


variable {c : ℝ}





variable {n : ℕ} {F : ℕ → ℝ → ℝ} {time : ℕ → ℝ}

structure Window (F : ℕ → ℝ → ℝ) (time : ℕ → ℝ) (n : ℕ) (C c ω l u a ε : ℝ) : Prop where
  positive : 0 < c
  constant : 2 ≤ C
  rate : 0 < ω
  slow : ω ≤ 1
  end_time : u ≤ time (n+1)
  order : ∀ j ≤ n, time j ≤ time (j+1)
  eqn : ∀ j ≤ n, ∀ t d, time j ≤ t → d ≤ time (j+1) → a ≤ t → d ≤ u → t ≤ d →
    Equation (F j) C c ω l u t d
  nonneg : 0 ≤ ε
  amount : n*ε ≤ 1/c^23
  jump : ∀ j < n, |F j (time (j+1))-F (j+1) (time (j+1))| ≤ ε
  last : ∀ j ≤ n, u ∈ Icc (time j) (time (j+1)) → |F j u| ≤ C/2*envelope c ω l u u

namespace Window
variable (h : Window F time n C c ω l u a ε)
include h

theorem iterate (j : ℕ) (hj : j ≤ n) :
    ∀ t ∈ Icc (time j) (time (j+1)), t ∈ Icc a u →
      |F j t| ≤ C/2*envelope c ω l u t+((n:ℝ)-j)*ε := by
  suffices end_case : ∀ j ≤ n, u ≤ time (j+1) →
      ∀ t ∈ Icc (time j) (time (j+1)), t ∈ Icc a u →
        |F j t| ≤ C/2*envelope c ω l u t+((n:ℝ)-j)*ε by
    induction hj using Nat.decreasingInduction with
    | self => exact end_case n le_rfl h.end_time
    | of_succ j hj ih =>
      rcases le_total u (time (j+1)) with ht|ht
      · exact end_case j hj.le ht
      intro t hx hy
      have hh := ih _ (left_mem_Icc.mpr (h.order _ hj)) ⟨hy.1.trans hx.2,ht⟩
      have h₀ := h.eqn j hj.le t _ hx.1 le_rfl hy.1 ht hx.2
      have h₁ : 0 ≤ ((n:ℝ)-j)*ε :=
        mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj.le)) h.nonneg
      refine h₀.step h.positive (by linarith only [h.constant]) h.rate h.slow hx.2 h₁ ?_
        t (left_mem_Icc.mpr hx.2)
      have h₂ := abs_sub_le (F j (time (j+1))) (F (j+1) (time (j+1))) 0
      rw [sub_zero,sub_zero] at h₂
      norm_num only [Nat.cast_add,Nat.cast_one] at hh
      linarith only [h₂,hh,h.jump j hj]
  intro j hj ht t hx hy
  have he := h.eqn j hj t u hx.1 ht hy.1 le_rfl hy.2
  have hn := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj : (j:ℝ) ≤ n)) h.nonneg
  exact he.step h.positive (by linarith only [h.constant]) h.rate h.slow hy.2 hn
    ((h.last j hj ⟨hx.1.trans hy.2,ht⟩).trans (le_add_of_nonneg_right hn))
    t (left_mem_Icc.mpr hy.2)

theorem bound (j : ℕ) (hj : j ≤ n) (t : ℝ) (ht : t ∈ Icc (time j) (time (j+1)))
    (ha : t ∈ Icc a u) : |F j t| ≤ C*envelope c ω l u t := by
  have hh := h.iterate j hj t ht ha
  have hc := h.positive
  have he := floor (c:=c) (t:=t) (l:=l) (u:=u) h.rate
  have hn := mul_le_mul_of_nonneg_right h.constant ((by positivity : 0 ≤ 1/c^23).trans he)
  linarith only [hh,h.amount,he,hn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.nonneg]

end Window
end Backward
end Critical.TwoLoop.Physical
