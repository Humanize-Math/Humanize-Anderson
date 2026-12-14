import FixedMass.PhysicalFrozenFlowIntegral

/-! Exact telescoping across the continuous intervals and last-radius
jump operators on a finite screening path. -/

open MeasureTheory PAM4D Set
open scoped BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem sum_fin_successive_sub {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    (∑ i : Fin n, (f i.succ-f i.castSucc)) = f (Fin.last n)-f 0 := by
  rw [Finset.sum_sub_distrib]
  have h : f 0+(∑ i : Fin n, f i.succ) = (∑ i : Fin n, f i.castSucc)+f (Fin.last n) := by
    rw [← Fin.sum_univ_succ,← Fin.sum_univ_castSucc]
  exact (sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using h))

theorem effective_potential_log_telescope {m r₀ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    {n : ℕ} (s : Fin (n+1) → ℝ) (U : Fin (n+1) → UnitTorusOperator)
    (hS : ∀ i : Fin n, s i.castSucc ≤ s i.succ)
    (hUnit : ∀ (i : Fin n) t, t ∈ Icc (s i.castSucc) (s i.succ) →
      IsUnit (1-U i.castSucc*cutoffGreenLog m hm r₀ t)) :
    let V (t : ℝ) (i : Fin (n+1)) := effectivePotential (cutoffGreenLog m hm r₀ t) (U i)
    V (s (Fin.last n)) (Fin.last n)-V (s 0) 0 =
      ∑ i : Fin n, ((∫ t in (s i.castSucc)..(s i.succ),
        V t i.castSucc*cutoffHeatLog m hr₀ t*V t i.castSucc) +
        (V (s i.succ) i.succ-V (s i.succ) i.castSucc)) := by
  intro V
  have h (i : Fin n) : (∫ t in (s i.castSucc)..(s i.succ),
      V t i.castSucc*cutoffHeatLog m hr₀ t*V t i.castSucc) = V (s i.succ) i.castSucc-V (s i.castSucc) i.castSucc :=
    (effective_potential_log_sub_eq_integral hm hr₀ (hS i) (U i.castSucc) (hUnit i)).symm
  have hStep (i : Fin n) : (V (s i.succ) i.castSucc-V (s i.castSucc) i.castSucc)+
      (V (s i.succ) i.succ-V (s i.succ) i.castSucc) = V (s i.succ) i.succ-V (s i.castSucc) i.castSucc := by
    abel
  simp_rw [h,hStep]
  exact (sum_fin_successive_sub (fun i ↦ V (s i) i)).symm

theorem effective_marked_log_telescope {m r₀ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀)
    {n : ℕ} (s : Fin (n+1) → ℝ) (U : Fin (n+1) → UnitTorusOperator)
    (hS : ∀ i : Fin n, s i.castSucc ≤ s i.succ)
    (hUnit : ∀ (i : Fin n) t, t ∈ Icc (s i.castSucc) (s i.succ) →
      IsUnit (1-U i.castSucc*cutoffGreenLog m hm r₀ t)) :
    let V (t : ℝ) (i : Fin (n+1)) := effectivePotential (cutoffGreenLog m hm r₀ t) (U i)
    let J (t : ℝ) (i : Fin (n+1)) := effectiveMarked (cutoffGreenLog m hm r₀ t) (U i)
    J (s (Fin.last n)) (Fin.last n)-J (s 0) 0 =
      ∑ i : Fin n, ((∫ t in (s i.castSucc)..(s i.succ),
        J t i.castSucc*cutoffHeatLog m hr₀ t*V t i.castSucc+V t i.castSucc*cutoffHeatLog m hr₀ t*J t i.castSucc) +
        (J (s i.succ) i.succ-J (s i.succ) i.castSucc)) := by
  intro V J
  have h (i : Fin n) : (∫ t in (s i.castSucc)..(s i.succ),
      J t i.castSucc*cutoffHeatLog m hr₀ t*V t i.castSucc+V t i.castSucc*cutoffHeatLog m hr₀ t*J t i.castSucc) =
        J (s i.succ) i.castSucc-J (s i.castSucc) i.castSucc :=
    (effective_marked_log_sub_eq_integral hm hr₀ (hS i) (U i.castSucc) (hUnit i)).symm
  have hStep (i : Fin n) : (J (s i.succ) i.castSucc-J (s i.castSucc) i.castSucc)+
      (J (s i.succ) i.succ-J (s i.succ) i.castSucc) = J (s i.succ) i.succ-J (s i.castSucc) i.castSucc := by
    abel
  simp_rw [h,hStep]
  exact (sum_fin_successive_sub (fun i ↦ J (s i) i)).symm

end FixedMass
