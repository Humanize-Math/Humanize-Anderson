import Critical.ChartTrace

/-!
# Entrywise inputs for the physical trace

On the entire four-dimensional matrix box a direct expansion gives a
uniform determinant bound. Every permutation except the identity has
at least two moved indices, hence contributes two off-diagonal factors.
This proves the initial clock threshold at all sufficiently large scales.
-/
noncomputable section
namespace Critical
open Modes Lifts Finset
set_option maxHeartbeats 1300000

namespace Record.Box

private theorem entry_upper (z : Box) (i j : Fin 4) : |z.matrix i j| ≤ 9/8 := by
  have hh := abs_le.mp (z.cube i j)
  rw [Matrix.one_apply] at hh
  split at hh <;> rw [abs_le] <;> constructor <;> linarith only [hh]

private theorem offdiag (z : Box) {i j : Fin 4} (h : i ≠ j) : |z.matrix i j| ≤ 1/8 := by
  simpa only [Matrix.one_apply,if_neg h,sub_zero] using z.cube i j

private theorem small_term (z : Box) (σ : Equiv.Perm (Fin 4)) (h : σ ≠ 1) :
    |Equiv.Perm.sign σ • ∏ i, z.matrix (σ i) i| ≤ (1/8)^2 * (9/8)^2 := by
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! hh
    exact h (Equiv.ext hh)
  have hj : σ (σ i) ≠ σ i := σ.injective.ne hi
  have hi' := mem_univ i
  have hj' : σ i ∈ (univ : Finset (Fin 4)).erase i := mem_erase.mpr ⟨hi,mem_univ _⟩
  let S := (univ.erase i).erase (σ i)
  have hS : S.card = 2 := by
    rw [show S = (univ.erase i).erase (σ i) from rfl,card_erase_of_mem hj',
      card_erase_of_mem hi',card_univ,Fintype.card_fin]
  have hb : (∏ k ∈ S, |z.matrix (σ k) k|) ≤ (9/8)^2 := by
    refine (prod_le_prod (fun k _ => abs_nonneg _) (fun k _ => z.entry_upper (σ k) k)).trans ?_
    rw [prod_const,hS]
  have hp : |∏ k, z.matrix (σ k) k| ≤ (1/8)^2 * (9/8)^2 := by
    rw [Finset.abs_prod,← mul_prod_erase _ _ hi',← mul_prod_erase _ _ hj',
      ← mul_assoc,sq (1/8:ℝ)]
    exact mul_le_mul (mul_le_mul (z.offdiag hi) (z.offdiag hj) (abs_nonneg _) (by norm_num))
      hb (prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
    simpa only [he,Units.smul_def,Units.val_one,Units.val_neg,one_smul,neg_smul,abs_neg] using hp

theorem det_lower (z : Box) : 1/8 ≤ z.matrix.det := by
  have hd : (7/8:ℝ)^4 ≤ ∏ i, z.matrix i i := by
    have hh (i : Fin 4) : 7/8 ≤ z.matrix i i := by
      have h := (abs_le.mp (z.cube i i)).1
      rw [Matrix.one_apply,if_pos rfl] at h
      linarith only [h]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod (s := univ) (fun _ _ => by norm_num : ∀ i : Fin 4, i ∈ univ → (0:ℝ) ≤ 7/8)
        (fun i _ => hh i))
  let t (σ : Equiv.Perm (Fin 4)) := Equiv.Perm.sign σ • ∏ i, z.matrix (σ i) i
  have ht : t 1 = ∏ i, z.matrix i i := by simp [t]
  have he : |∑ σ ∈ univ.erase 1, t σ| ≤ 23 * ((1/8)^2 * (9/8)^2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun σ hσ => z.small_term σ (mem_erase.mp hσ).1)).trans ?_)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num [Nat.factorial]
  rw [Matrix.det_apply,← add_sum_erase _ t (mem_univ 1),ht]
  linarith only [hd,(abs_le.mp he).1]

theorem clock_lower (z : Box) (j : ℕ) (hj : 16 ≤ scale j) : 2 ≤ clock j z := by
  have hs : 1/4 ≤ Real.sqrt z.matrix.det := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by norm_num : (1/4:ℝ)^2 ≤ 1/8) z.det_lower
  have hy : 8 ≤ (z.cutoff j).y := le_trans (by linarith only [hj] : 8 ≤ scale j/2)
    (z.corridor j).lower
  exact le_trans (by norm_num : (2:ℝ) ≤ 8*(1/4)) (mul_le_mul hy hs (by norm_num)
    (by linarith only [hy]))

end Record.Box

namespace Trajectory.Chart

private def position : Fin 10 → Record.Upper :=
  (Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)).symm

/-- Coordinates are in the same fixed order as the compact chart. -/
def entries (G : KineticMatrix) : MatrixData := fun k =>
  G (position k).1.1 (position k).1.2 - (1:KineticMatrix) (position k).1.1 (position k).1.2

private theorem entries_box (z : Record.Box) : entries z.matrix = z.coordinates := by
  funext k
  rw [entries,Record.Box.matrix,Matrix.of_apply,add_sub_cancel_left]
  let a := position k
  have he : (⟨(min a.1.1 a.1.2,max a.1.1 a.1.2),min_le_max⟩ : Record.Upper) = a := by
    apply Subtype.ext
    exact Prod.ext (min_eq_left a.property) (max_eq_right a.property)
  exact congrArg (fun u => (z.2.2.2 u:ℝ)) he

theorem kineticAt_eq (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) :
    q.kineticAt i x j = entries (q.matrixAt i x j) := by
  by_cases hj : j < i.last
  · simp only [kineticAt,matrixAt,if_pos hj,entries_box]
  · simp only [kineticAt,matrixAt,if_neg hj]
    funext k
    simp [entries]

/-- At each end allow an extraction error and compare the two
measurements on the ten upper triangular entries. -/
def MatrixStep (G H : KineticMatrix) (B : ℝ) : Prop :=
  ∃ U V : KineticMatrix, ∀ i j, i ≤ j →
    |U i j - G i j| ≤ B/3 ∧ |V i j - H i j| ≤ B/3 ∧ |U i j - V i j| ≤ B/3

private theorem entries_bound {G H : KineticMatrix} {B : ℝ}
    (h : ∀ i j, i ≤ j → |G i j - H i j| ≤ B) :
    ‖entries G - entries H‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonempty]
  intro k
  rw [Pi.sub_apply,entries,entries,sub_sub_sub_cancel_right,Real.norm_eq_abs]
  exact h _ _ (position k).property

theorem MatrixStep.record {G H : KineticMatrix} {B : ℝ} (h : MatrixStep G H B) :
    MatrixRecord (entries G) (entries H) B := by
  obtain ⟨U,V,hh⟩ := h
  exact ⟨entries U,entries V,entries_bound (fun i j h => (hh i j h).1),
    entries_bound (fun i j h => (hh i j h).2.1),
    entries_bound (fun i j h => (hh i j h).2.2)⟩

theorem Leg.of_entries {q : Chart} {i : Cutoff} {x C η : ℝ} {j : ℕ}
    (hj : j < i.last) (hs : 16 ≤ scale j)
    (hc : ∀ l, j ≤ l → l < i.last →
      q.ClockStep i x l (C * scale l ^ (-η)))
    (hm : ∀ l, j ≤ l → l < i.last →
      MatrixStep (q.matrixAt i x l) (q.matrixAt i x (l+1)) (C / lengthAt i (l+1))) :
    Leg q C η i x j := by
  refine ⟨hj,?_,fun l hl hu => (hc l hl hu).record,?_⟩
  · rw [clockAt,if_pos hj]
    exact (q.record i x j).clock_lower j hs
  · intro l hl hu
    rw [kineticAt_eq,kineticAt_eq]
    exact (hm l hl hu).record

end Trajectory.Chart
end Critical
