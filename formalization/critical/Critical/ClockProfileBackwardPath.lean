import Critical.ClockProfileBarrier

/-! Backward integration on a finite path with no restriction on the location of jumps. -/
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




def Equation (F : ℝ → ℝ) (C c ω l u a d : ℝ) : Prop :=
  ContinuousOn F (Icc a d) ∧ ∀ t ∈ Ioo a d, ∃ V f,
    HasDerivAt F (V*F t+f) t ∧ 3/2 ≤ V ∧ |f| ≤ C/8*envelope c ω l u t

theorem Equation.step {F : ℝ → ℝ} (h : Equation F C c ω l u a d)
    (hc : 0 < c) (hC : 0 ≤ C) (hw : 0 < ω) (hu : ω ≤ 1) (ha : a ≤ d)
    (hH : 0 ≤ H) (hT : |F d| ≤ C/2*envelope c ω l u d+H) :
    ∀ t ∈ Icc a d, |F t| ≤ C/2*envelope c ω l u t+H := by
  let G (t : ℝ) := C/2*envelope c ω l u t + H
  refine terminal_barrier (H:=G) ha h.1 (by unfold G envelope; fun_prop) ?_
    (by intro t; unfold G envelope; positivity) hT
  intro t ht
  obtain ⟨V,f,hd,hv,hf⟩ := h.2 t ht
  obtain ⟨he,hk⟩ := envelope_calc hw hu hc l u t
  refine ⟨V,f,_,hd,(he.const_mul (C/2)).add_const H,hv,?_,?_⟩
  · unfold G
    linarith only [hf,hH]
  · unfold G
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans (le_add_of_nonneg_right hH)

variable {n : ℕ} {F : ℕ → ℝ → ℝ} {time : ℕ → ℝ}

structure Path (F : ℕ → ℝ → ℝ) (time : ℕ → ℝ) (n : ℕ) (C c ω l u ε : ℝ) : Prop where
  positive : 0 < c
  constant : 2 ≤ C
  rate : 0 < ω
  slow : ω ≤ 1
  order : Monotone time
  eqn : ∀ j < n, Equation (F j) C c ω l u (time j) (time (j+1))
  nonneg : 0 ≤ ε
  amount : n*ε ≤ 1/c^23
  jump : ∀ j < n, |F j (time (j+1))-F (j+1) (time (j+1))| ≤ ε
  last : |F n (time n)| ≤ C/2*envelope c ω l u (time n)

namespace Path
variable (h : Path F time n C c ω l u ε)
include h

theorem arc (j : ℕ) (hj : j < n)
    (h₁ : |F (j+1) (time (j+1))| ≤ C/2*envelope c ω l u (time (j+1))+
      ((n:ℝ)-↑(j+1))*ε) :
    ∀ t ∈ Icc (time j) (time (j+1)), |F j t| ≤
      C/2*envelope c ω l u t + ((n:ℝ)-j)*ε := by
  refine (h.eqn j hj).step h.positive (by linarith only [h.constant]) h.rate h.slow
    (h.order (Nat.le_succ j)) (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj.le)) h.nonneg) ?_
  have h₂ := abs_sub_le (F j (time (j+1))) (F (j+1) (time (j+1))) 0
  rw [sub_zero,sub_zero] at h₂
  norm_num only [Nat.cast_add,Nat.cast_one] at h₁
  linarith only [h₂,h₁,h.jump j hj]

theorem start (j : ℕ) (hj : j ≤ n) :
    |F j (time j)| ≤ C/2*envelope c ω l u (time j) + ((n:ℝ)-j)*ε := by
  induction hj using Nat.decreasingInduction with
  | self => simpa only [sub_self,zero_mul,add_zero] using h.last
  | of_succ j hj ih => exact h.arc j hj ih _ (left_mem_Icc.mpr (h.order (Nat.le_succ j)))

theorem bound (j : ℕ) (hj : j < n) (t : ℝ) (ht : t ∈ Icc (time j) (time (j+1))) :
    |F j t| ≤ C*envelope c ω l u t := by
  have hh := h.arc j hj (h.start _ hj) t ht
  have hc := h.positive
  have he := floor (c:=c) (t:=t) (l:=l) (u:=u) h.rate
  have hn := mul_le_mul_of_nonneg_right h.constant ((by positivity : 0 ≤ 1/c^23).trans he)
  linarith only [hh,h.amount,he,hn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.nonneg]

end Path
end Backward
end Critical.TwoLoop.Physical
