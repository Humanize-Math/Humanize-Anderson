import PaperAlignment.WaveMean
import PaperAlignment.CommonDeterminant
import Critical.LoopDet

/-! A deterministic stability bound for the actual clipped kinetic
factor. Only the target needs to be close to identity. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

open Modes

def capRoot (a : ℝ) := max (1/2 : ℝ) (min 2 (Real.sqrt a))

theorem capRoot_eq (a : ℝ) :
    capRoot a = Real.sqrt (max (1/4:ℝ) (min 4 a)) := by
  have hh : Real.sqrt (1/4) = 1/2 := by
    rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h₄ : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hm : Monotone Real.sqrt := fun _ _ h => Real.sqrt_le_sqrt h
  rw [hm.map_max, hm.map_min, hh,h₄]
  rfl

theorem capRoot_lip (a b : ℝ) :
    |capRoot a - capRoot b| ≤ |a-b| := by
  let f := fun t : ℝ => max (1/4:ℝ) (min 4 t)
  have he (t : ℝ) : 1/4 ≤ f t := le_max_left _ _
  have hp (t : ℝ) : 0 ≤ f t := (by norm_num : (0:ℝ) ≤ 1/4).trans (he t)
  have hs (t : ℝ) : 1/2 ≤ Real.sqrt (f t) :=
    (Real.le_sqrt (by norm_num) (hp t)).mpr (by linarith [he t])
  have hd : |f a-f b| ≤ |a-b| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) <|
      (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl))
  rw [capRoot_eq,capRoot_eq]
  change |Real.sqrt (f a)-Real.sqrt (f b)| ≤ _
  refine (le_mul_of_one_le_right (abs_nonneg _)
    (show 1 ≤ |Real.sqrt (f a)+Real.sqrt (f b)| by
      linarith [hs a,hs b,le_abs_self (Real.sqrt (f a)+Real.sqrt (f b))])).trans ?_
  rw [← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt (hp a),Real.sq_sqrt (hp b)]
  exact hd

theorem capRoot_compare {B G : KineticMatrix} {e : ℝ}
    (hG : matrixCube G (1/32)) (he : ∀ i j, |B i j-G i j| ≤ e) :
    |capRoot B.det - Real.sqrt G.det| ≤ 2592 * e := by
  have hg := TwoLoop.Return.det_control (by norm_num : (0:ℝ) ≤ 1/32) le_rfl hG
  have hq : 1/2 ≤ Real.sqrt G.det := by linarith [abs_le.mp hg]
  have hq' : Real.sqrt G.det ≤ 2 := by linarith [abs_le.mp hg]
  by_cases hb : e ≤ 1
  · have hh (i j) : |G i j| ≤ 2 := by
      have hx := hG i j
      rw [Matrix.one_apply] at hx
      split at hx <;> apply abs_le.mpr <;> constructor <;> linarith [abs_le.mp hx]
    have hc (i j) : |B i j| ≤ 3 := by
      linarith [abs_sub_abs_le_abs_sub (B i j) (G i j),he i j,hh i j]
    have hd := Shield.Reset.Comparison.determinant_difference hc
      (fun i j => (hh i j).trans (by norm_num)) he
    have hu := capRoot_lip B.det G.det
    rw [show capRoot G.det = Real.sqrt G.det by
      rw [capRoot,min_eq_right hq',max_eq_right hq]] at hu
    exact hu.trans (hd.trans_eq (by ring))
  · have h₁ : 1/2 ≤ capRoot B.det := le_max_left _ _
    have h₂ : capRoot B.det ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    exact abs_le.mpr (by constructor <;> linarith)

end Critical.Waves
