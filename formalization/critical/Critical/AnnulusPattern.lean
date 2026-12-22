import Critical.AnnulusDisplacement

/-! Simultaneous annular averages at the chosen radii. The second
Boolean label distinguishes the test direction from the local energy. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularPatternFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

abbrev Edge (m : Fin K → ℕ) (L : ℕ) := Σ i : Fin K, Site (m i) × Step L
abbrev Tag (m : Fin K → ℕ) (L : ℕ) := Edge m L × Bool

open scoped Classical

def edges (m : Fin K → ℕ) (L : ℕ) : Finset (Tag m L × Tag m L) :=
  Finset.univ.image (fun i : Edge m L => ((i,false),(i,true)))

structure Prepared (m : Fin K → ℕ) (L : ℕ) (A R : ℝ) : Prop where
  height : 0 ≤ A
  annulus : 0 < L
  width : 0 < R
  step : R + 1/2 ≤ L
  cells : ∀ i, 4*L ≤ m i
  count : (K:ℝ) ≤ Real.exp A
  space : ∀ i, (m i:ℝ) ≤ Real.exp A
  size : (2:ℝ)*L ≤ Real.exp (A/2)

def place (t : Tag m L) (x : UnitTorus) : UnitTorus :=
  if t.2 then x + center t.1.2.1 + move (m t.1.1) t.1.2.2 else x + center t.1.2.1

theorem place_measured (t : Tag m L) : Measurable (place t) := by
  unfold place
  split_ifs <;> fun_prop

namespace Prepared
variable (h : Prepared m L A R)
include h

theorem positive (i : Fin K) : 0 < (m i:ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 4) h.annulus) (h.cells i))

theorem apart (t : UnitTorus) (p : Tag m L × Tag m L) (hp : p ∈ edges m L) :
    R/(m p.1.1.1:ℝ) + (m p.2.1.1:ℝ)⁻¹ / 2 ≤ dist (place p.1 t) (place p.2 t) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  have hm := h.positive i.1
  change R/(m i.1:ℝ)+(m i.1:ℝ)⁻¹/2 ≤ dist (t + center i.2.1)
    (t + center i.2.1 + move (m i.1) i.2.2)
  refine le_trans ?_ (move_lower (by exact_mod_cast hm) (h.cells i.1) _ _)
  rw [show R/(m i.1:ℝ)+(m i.1:ℝ)⁻¹/2 = (R + 1/2)/(m i.1:ℝ) by ring]
  exact div_le_div_of_nonneg_right h.step hm.le

theorem card : ((edges m L).card:ℝ) ≤ Real.exp (8*A) := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_image_le)) ?_
  rw [Finset.card_univ,Fintype.card_sigma]
  simp only [Fintype.card_prod,site_card,step_card]
  push_cast
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((Real.exp A)^4 * (Real.exp (A/2))^4)
    (fun i _ => mul_le_mul (pow_le_pow_left₀ (by positivity) (h.space i) 4)
      (pow_le_pow_left₀ (by positivity) h.size 4) (by positivity) (by positivity))) ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h.count (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [h.height]

theorem coeff {D : ℝ} (hd : Real.exp (-(4*A)) ≤ |D|) :
    |mass L / D| ≤ Real.exp (4*A) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast h.annulus
  have hu : mass L ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (by linarith only [hl] : 1 ≤ (2:ℝ)*L))
  rw [abs_div,abs_of_nonneg (by unfold mass;positivity : 0 ≤ mass L)]
  refine (div_le_div₀ zero_le_one hu (Real.exp_pos _) hd).trans_eq ?_
  rw [one_div,Real.exp_neg,inv_inv]

omit h in
def pairs (h : Prepared m L A R) (level : Fin K → ℕ) (den : Fin K → ℝ)
    (hd : ∀ i, Real.exp (-(4*A)) ≤ |den i|) : GridPairs UnitTorus (Tag m L) A where
  active := edges m L
  weight _ _ := mass L
  denom t := den t.1.1
  level t := level t.1.1
  cell t := (m t.1.1:ℝ)⁻¹
  radius t := R/(m t.1.1:ℝ)
  center := place
  measured := place_measured
  pos _ := inv_pos.mpr (h.positive _)
  width _ := div_pos h.width (h.positive _)
  apart := h.apart
  count := h.card
  coeff p _ := h.coeff (hd p.1.1.1)

end Prepared
end Lattice
end Critical.Tangent.Cylindrical.Local

