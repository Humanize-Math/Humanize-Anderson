import Critical.AnnulusGrid

/-! A concrete signed annular average on the four-dimensional lattice.
Each coordinate has integer absolute size between L and 2L−1. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularDisplacementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice
variable {L m : ℕ}

abbrev Site (m : ℕ) := Fin 4 → Fin m
abbrev Step (L : ℕ) := Fin 4 → Bool × Fin L

def center (i : Site m) : UnitTorus :=
  fun k => ((i k).val/(m:ℝ) : ℝ)

def step (i : Step L) (k : Fin 4) : ℝ :=
  if (i k).1 then ((i k).2.val:ℝ) + L else -(((i k).2.val:ℝ)+L)

def move (m : ℕ) (i : Step L) : UnitTorus := fun k => (step i k / (m:ℝ) : ℝ)

theorem step_abs (i : Step L) (k : Fin 4) : |step i k| = ((i k).2.val:ℝ)+L := by
  unfold step
  split
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_neg,abs_of_nonneg (by positivity)]

theorem move_norm (hm : 0 < m) (hh : 4*L ≤ m) (i : Step L) (k : Fin 4) :
    ‖move m i k‖ = (((i k).2.val:ℝ)+L)/m := by
  have ha : (4:ℝ)*L ≤ m := by exact_mod_cast hh
  have hl : ((i k).2.val:ℝ) < L := by exact_mod_cast (i k).2.isLt
  have he : |step i k/m| = (((i k).2.val:ℝ)+L)/m := by
    rw [abs_div,step_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  refine ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 ?_).trans he
  rw [he,abs_one,div_le_div_iff₀ (by positivity : 0 < (m:ℝ)) (by norm_num : (0:ℝ)<2)]
  linarith only [ha,hl]

theorem move_lower (hm : 0 < m) (hh : 4*L ≤ m) (i : Step L) (x : UnitTorus) :
    L/(m:ℝ) ≤ dist x (x+move m i) := by
  have hd := dist_le_pi_dist x (x+move m i) (0:Fin 4)
  rw [Pi.add_apply,dist_self_add_right,move_norm hm hh] at hd
  exact le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) hd

theorem move_upper (hm : 0 < m) (hh : 4*L ≤ m) (i : Step L) (x : UnitTorus) :
    dist x (x+move m i) ≤ (2:ℝ)*L/m := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ (2:ℝ)*L/m)).mpr
  intro k
  rw [Pi.add_apply,dist_self_add_right,move_norm hm hh]
  exact div_le_div_of_nonneg_right (by
    linarith only [show ((i k).2.val:ℝ) < L by exact_mod_cast (i k).2.isLt]) (Nat.cast_nonneg _)

theorem step_card (L : ℕ) : Fintype.card (Step L) = (2*L)^4 := by
  simp [Step,Fintype.card_fun]

theorem site_card (m : ℕ) : Fintype.card (Site m) = m^4 := by
  simp [Site,Fintype.card_fun]

def reverse (L : ℕ) : Equiv.Perm (Step L) where
  toFun i k := (!(i k).1,(i k).2)
  invFun i k := (!(i k).1,(i k).2)
  left_inv i := by ext k <;> simp
  right_inv i := by ext k <;> simp

theorem step_neg (i : Step L) (k : Fin 4) : step (reverse L i) k = - step i k := by
  simp only [step,reverse,Equiv.coe_fn_mk]
  cases (i k).1 <;> simp

theorem step_mean (L : ℕ) (k : Fin 4) : ∑ i : Step L, step i k = 0 := by
  have hh := Equiv.sum_comp (reverse L) (fun i => step i k)
  simp_rw [step_neg,Finset.sum_neg_distrib] at hh
  linarith only [hh]

def mass (L : ℕ) : ℝ := ((2*(L:ℝ))^4)⁻¹

theorem mass_one (h : 0 < L) : ∑ _ : Step L, mass L = 1 := by
  rw [Finset.sum_const,Finset.card_univ,step_card,nsmul_eq_mul,mass]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

end Lattice
end Critical.Tangent.Cylindrical.Local

