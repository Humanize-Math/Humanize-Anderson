import FixedMass.PhysicalRoughWindowGeometry
import Mathlib.Topology.Sequences

/-! A square-sum bound passes to the local suprema of a pointwise kernel
limit on any finite family of physical cells with bounded overlap. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem rareRoughCellLimit_square_sum_le {I : Type*} [Fintype I] {Y : I → Type*}
    [∀ i, Nonempty (Y i)] (F : ∀ i, Y i → ℝ) (Fₙ : ∀ i, Y i → ℕ → ℝ)
    (X : ℕ → I → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ i y, 0 ≤ F i y) (hLim : ∀ i y, Tendsto (Fₙ i y) atTop (𝓝 (F i y)))
    (hBound : ∀ i y, ∀ᶠ n in atTop, Fₙ i y n ≤ X n i)
    (hX : ∀ᶠ n in atTop, (∀ i, 0 ≤ X n i) ∧ (∑ i, (X n i)^2) ≤ C) :
    (∑ i, (sSup (range (F i)))^2) ≤ C := by
  classical
  let S : Set (I → ℝ) := Set.pi univ (fun _ => Icc 0 (Real.sqrt C))
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hXS : ∀ᶠ n in atTop, X n ∈ S := by
    filter_upwards [hX] with n hn
    refine fun i _ => ⟨hn.1 i,?_⟩
    have h := (Finset.single_le_sum (f := fun i => (X n i)^2)
      (fun i _ => sq_nonneg (X n i)) (Finset.mem_univ i)).trans hn.2
    exact (Real.le_sqrt (hn.1 i) hC).2 h
  obtain ⟨x,hx,θ,hθ,hlim⟩ := hS.tendsto_subseq' hXS.frequently
  have hx₀ (i : I) : 0 ≤ x i := (hx i (mem_univ i)).1
  have hM : (∑ i, (x i)^2) ≤ C := by
    have hcont : Continuous (fun x : I → ℝ => ∑ i, (x i)^2) :=
      continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
    apply le_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
    exact hθ.tendsto_atTop.eventually (hX.mono fun n hn => hn.2)
  have hFx (i : I) (y : Y i) : F i y ≤ x i := by
    apply le_of_tendsto_of_tendsto ((hLim i y).comp hθ.tendsto_atTop)
      ((continuous_apply i).continuousAt.tendsto.comp hlim)
    exact hθ.tendsto_atTop.eventually (hBound i y)
  have hSup (i : I) : sSup (range (F i)) ≤ x i :=
    csSup_le (range_nonempty (F i)) (by rintro _ ⟨y,rfl⟩; exact hFx i y)
  have hSup₀ (i : I) : 0 ≤ sSup (range (F i)) := by
    let y : Y i := Classical.choice inferInstance
    have hUpper : BddAbove (range (F i)) := ⟨x i,by rintro _ ⟨z,rfl⟩; exact hFx i z⟩
    exact (hF i y).trans (le_csSup hUpper (mem_range_self y))
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hSup₀ i) (hSup i) 2).trans hM

theorem rareRoughCellLimit_square_sum_le_of_injective_window {I : Type*} [Fintype I] {Y : I → Type*}
    [∀ i, Nonempty (Y i)] {V : ℕ → Type*} (F : ∀ i, Y i → ℝ) (Fₙ : ∀ i, Y i → ℕ → ℝ)
    (J : ∀ n, Finset (V n)) (X : ∀ n, V n → ℝ) (pick : ∀ n, I → V n) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ i y, 0 ≤ F i y) (hLim : ∀ i y, Tendsto (Fₙ i y) atTop (𝓝 (F i y)))
    (hBound : ∀ i y, ∀ᶠ n in atTop, Fₙ i y n ≤ X n (pick n i))
    (hWindow : ∀ᶠ n in atTop, Injective (pick n) ∧ (∀ i, pick n i ∈ J n) ∧
      (∀ i, 0 ≤ X n (pick n i)) ∧ (∑ j ∈ J n, (X n j)^2) ≤ C) :
    (∑ i, (sSup (range (F i)))^2) ≤ C := by
  classical
  refine rareRoughCellLimit_square_sum_le F Fₙ (fun n i => X n (pick n i)) hC hF hLim hBound ?_
  filter_upwards [hWindow] with n hn
  refine ⟨hn.2.2.1,?_⟩
  have hSub : Finset.univ.image (pick n) ⊆ J n := by
    rintro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact hn.2.1 i
  have hEq : (∑ i, (X n (pick n i))^2) = ∑ j ∈ Finset.univ.image (pick n), (X n j)^2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hn.1 h)]
  rw [hEq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => sq_nonneg (X n j))).trans hn.2.2.2

end FixedMass
