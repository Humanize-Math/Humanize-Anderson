import Critical.TransitHeatChoice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatDuoInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


variable {k J d : ℕ}

private theorem separate_rect {J : ℕ} (hj : j < s.grid.k)
    (ht : A^(d+2+2*(4*J))*s.grid.t 0 ≤ s.grid.t (j+1)) :
    ∃ pick : Fin (2*J+1) → ℕ,
    (∀ m, pick m < j ∧ A^d*s.grid.t (pick m+1) ≤ s.grid.t (j+1) ∧
        s.grid.t (j+1) ≤ A^(d+2+2*(4*J))*s.grid.t (pick m+1)) ∧
    ∀ m n, m < n → A^2*s.grid.t (pick n+1) ≤ 8*s.grid.t (pick m+1) := by
  obtain ⟨pick,hp,hs⟩ := s.grid.scale_choices (k := 4*J) (d := d) hj
    (show 2 ≤ A by linarith only [s.large]) ht
  let f (m : Fin (2*J+1)) : Fin (4*J+1) := ⟨2*m.val,by omega⟩
  refine ⟨fun m => pick (f m),fun m => hp (f m),?_⟩
  intro m n hmn
  let a : Fin (4*J+1) := ⟨2*m.val+1,by omega⟩
  have ha := hs (f m) a (show 2*m.val < 2*m.val+1 by omega)
  have hb := hs a (f n) (show 2*m.val+1 < 2*n.val by omega)
  have hh : 32 ≤ A^2 := by nlinarith only [s.large]
  have hu := mul_le_mul_of_nonneg_right hh (s.grid.pos (pick a+1)).le
  linarith only [ha,hb,hu]

private theorem avoid_rect {t : Finset ℕ} (ht : t.card ≤ J)
    (pick : Fin (J+1) → ℕ) (hj : j < s.grid.k) (hA : 0 < A)
    (hp : ∀ m n, m < n → A^2*s.grid.t (pick n+1) ≤ 8*s.grid.t (pick m+1)) :
    ∃ m, ∀ l ∈ t, l < j → pick m ≤ l → s.grid.t (pick m+1)/8 ≤
      s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 := by
  by_contra! h
  choose i hi hl hu hs using h
  have hh (m) : s.grid.t (i m+1) < A^2*(s.grid.t (pick m+1)/8) := by
    refine ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mp (hs m)).trans_le ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le hA.le) _) (div_nonneg (s.grid.pos _).le (by norm_num))
  have hd {m n} (hmn : m < n) : i m ≠ i n := by
    intro he
    have hu' := s.grid.increasing (Nat.succ_le_succ (hu m)) ((hl m).trans hj)
    rw [he] at hu'
    linarith only [hu',hh n,hp m n hmn]
  let g (m) : t := ⟨i m,hi m⟩
  have hg : Function.Injective g := by
    intro m n he
    have hv : i m = i n := congrArg Subtype.val he
    exact le_antisymm (le_of_not_gt (fun hm => hd hm hv.symm))
      (le_of_not_gt fun hm => hd hm hv)
  have he := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin,Fintype.card_coe] at he
  omega

namespace Room


/-- The selected earlier sample can depend on the pair of endpoints of
a rectangular observation. There are at most twice as many forbidden
layers as at either single endpoint. -/
theorem warm_rectangle (h : s.Room w) (hj : j < s.grid.k) (hk : j ≤ k)
    (hd : 2 ≤ d) (ht : A^(d+2+2*(4*J))*s.grid.t 0 ≤ s.grid.t (j+1)) :
    ∃ pick : Fin (2*J+1) → ℕ,
    (∀ m, pick m < j ∧ A^d*s.grid.t (pick m+1) ≤ s.grid.t (j+1) ∧
        s.grid.t (j+1) ≤ A^(d+2+2*(4*J))*s.grid.t (pick m+1)) ∧
    ∀ x y : UnitTorus, ∀ z : ℕ → Ω,
      Cloud.CompactPast s.grid (fun l => h.mask l z) k J (d+2+2*(4*J)) A →
      ∃ m, ∀ c, c = x ∨ c = y → h.Vacant z c (A^2*Real.sqrt (s.grid.t (j+1)))
        (s.grid.t (pick m+1)/8) (pick m) (j+1) := by
  obtain ⟨pick,hp,hs⟩ := separate_rect hj ht
  refine ⟨pick,hp,?_⟩
  intro x y z h₀
  obtain ⟨t,htt,h₁'⟩ := h₀ j hk hj x
  obtain ⟨u,hu,h₂'⟩ := h₀ j hk hj y
  have htu : (t ∪ u).card ≤ 2*J := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨p,hp'⟩ := avoid_rect htu pick hj s.pos hs
  refine ⟨p,?_⟩
  intro c hc l hl he v hv
  obtain ⟨hi,hl'⟩ := Finset.mem_Ico.mp hl
  have hl' : l < j := by
    refine lt_of_le_of_ne (Nat.le_of_lt_succ hl') ?_
    rintro rfl
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le s.pos.le) 2
    have ht := hu.trans (pow_le_pow_right₀ (by linarith only [s.large] : 1 ≤ A) hd)
    have hh := mul_le_mul_of_nonneg_right ht (s.grid.pos (pick p+1)).le
    have he' := (div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mp he
    linarith only [he',hh,(hp p).2.1,s.grid.pos (l+1)]
  have hg : s.grid.t (j+1) ≤ A^(d+2+2*(4*J))*s.grid.t (l+1) :=
    (hp p).2.2.trans (mul_le_mul_of_nonneg_left
      (s.grid.increasing (Nat.succ_le_succ hi) (hl'.trans hj)) (pow_nonneg s.pos.le _))
  have hv' : dist v c ≤ (A^2+1)*Real.sqrt (s.grid.t (j+1)) := by
    rw [add_mul,one_mul]
    exact hv.trans (add_le_add le_rfl ((div_le_self (Real.sqrt_nonneg _) (by norm_num :
      (1:ℝ) ≤ 10)).trans (Real.sqrt_le_sqrt
        (s.grid.increasing (Nat.succ_le_succ hl'.le) hj))))
  by_contra hne
  refine (not_lt.mpr (hp' l ?_ hl' hi)) he
  rw [Finset.mem_union]
  rcases hc with rfl|rfl
  · exact Or.inl (h₁' l hl' hg v hv' hne)
  · exact Or.inr (h₂' l hl' hg v hv' hne)

end Room

end Gauge
end Critical.Shield.Method.Vary
