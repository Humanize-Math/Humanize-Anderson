import Critical.TransitFrozenSupport
import Critical.TransitHeatChoice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenChoiceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot

variable {k J d : ℕ}

private theorem separate {J : ℕ} (hj : j < s.grid.k)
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

private theorem avoid_warm {t : Finset ℕ} (ht : t.card ≤ J)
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

/-- All candidates use the same test time and grid, and the same deterministic
list works simultaneously for the two samples being compared. -/
theorem frozen_warm_pair (h : s.Room w) (hj : j < s.grid.k) (hk : j ≤ k)
    (ht : A^(d+2+2*(4*J))*s.grid.t 0 ≤ s.grid.t (j+1)) :
    ∃ pick : Fin (2*J+1) → ℕ,
    (∀ m, pick m < j ∧ A^d*s.grid.t (pick m+1) ≤ s.grid.t (j+1) ∧
        s.grid.t (j+1) ≤ A^(d+2+2*(4*J))*s.grid.t (pick m+1)) ∧
    ∀ x : UnitTorus, ∀ z z' : ℕ → Ω,
      Cloud.CompactPast s.grid (fun l => h.frozenMask l z) k J (d+2+2*(4*J)) A →
      Cloud.CompactPast s.grid (fun l => h.frozenMask l z') k J (d+2+2*(4*J)) A →
      ∃ m, ∀ y, y = z ∨ y = z' → h.FrozenVacant y x (A^2*Real.sqrt (s.grid.t (j+1)))
        (s.grid.t (pick m+1)/8) (pick m) j := by
  obtain ⟨pick,hp,hs⟩ := separate hj ht
  refine ⟨pick,hp,?_⟩
  intro x z z' h₁ h₂
  obtain ⟨t,htt,h₁'⟩ := h₁ j hk hj x
  obtain ⟨u,hu,h₂'⟩ := h₂ j hk hj x
  have htu : (t ∪ u).card ≤ 2*J := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨p,hp'⟩ := avoid_warm htu pick hj s.pos hs
  refine ⟨p,?_⟩
  intro y hy l hl he v hv
  obtain ⟨hi,hl'⟩ := Finset.mem_Ico.mp hl
  have hg : s.grid.t (j+1) ≤ A^(d+2+2*(4*J))*s.grid.t (l+1) :=
    (hp p).2.2.trans (mul_le_mul_of_nonneg_left
      (s.grid.increasing (Nat.succ_le_succ hi) (hl'.trans hj)) (pow_nonneg s.pos.le _))
  have hv' : dist v x ≤ (A^2+1)*Real.sqrt (s.grid.t (j+1)) := by
    rw [add_mul,one_mul]
    exact hv.trans (add_le_add le_rfl ((div_le_self (Real.sqrt_nonneg _) (by norm_num :
      (1:ℝ) ≤ 10)).trans (Real.sqrt_le_sqrt
        (s.grid.increasing (Nat.succ_le_succ hl'.le) hj))))
  by_contra hne
  refine (not_lt.mpr (hp' l ?_ hl' hi)) he
  rw [Finset.mem_union]
  rcases hy with rfl|rfl
  · exact Or.inl (h₁' l hl' hg v hv' hne)
  · exact Or.inr (h₂' l hl' hg v hv' hne)

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (x : UnitTorus)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

def FrozenNear (x : UnitTorus) (R : ℝ) (i j : ℕ) (I : Finset ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 →
    h.frozenMask l z y ≠ 0 → l ∈ I

include hj in
theorem frozen_near {n k d : ℕ} (hk : j ≤ k) (ht : t₀ ≤ A^d*t₁)
    (he : Cloud.CompactPast s.grid (fun l => h.frozenMask l z) k n d A) :
    ∃ I : Finset ℕ, I.card ≤ n ∧ I ⊆ Finset.Ico i j ∧
      h.FrozenNear z x (A^2*Real.sqrt t₀) i j I := by
  obtain ⟨I,hI,hL⟩ := he j hk hj x
  refine ⟨I ∩ Finset.Ico i j,(Finset.card_le_card Finset.inter_subset_left).trans hI,
    Finset.inter_subset_right,?_⟩
  intro l hl y hy hne
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hl
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    (s.grid.increasing (Nat.succ_le_succ h₁) (h₂.trans hj)) (pow_nonneg s.pos.le _))
  refine Finset.mem_inter.mpr ⟨hL l h₂ hh y ?_ hne,hl⟩
  rw [add_mul,one_mul]
  exact hy.trans (add_le_add le_rfl ((div_le_self (Real.sqrt_nonneg _) (by norm_num :
    (1:ℝ) ≤ 10)).trans (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ h₂.le) hj))))

end Room

end Gauge
end Critical.Shield.Method.Vary
