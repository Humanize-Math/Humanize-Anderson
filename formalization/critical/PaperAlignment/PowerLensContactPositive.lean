import PaperAlignment.PowerLensContactCost

/-! A common event and a choice of one boundary in a fixed finite set. No restriction
    on the measurability of the chosen index is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α G : Type} [MeasurableSpace α] [NormedAddCommGroup G]
  {μ : Measure α} {a b c d D : ℝ} {S : Set α} {V : α → G}

theorem contact_positive {n : ℕ} (Valid : Fin n → Prop)
    (F T : Fin n → α → ℝ) (E₀ E₁ E₂ Y₀ Y₁ : α → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ i, Valid i → Bound μ 128 (S.indicator (F i)) a ∧
      Bound μ 128 (S.indicator (T i)) b)
    (h₀ : Bound μ 128 E₀ D) (h₁ : Bound μ 128 E₁ D) (h₂ : Bound μ 128 E₂ D)
    (h₃ : Bound μ 128 Y₀ D) (h₄ : Bound μ 128 Y₁ D) :
    ∃ Z : α → ℝ, Bound μ 128 Z (n*(a+c*d*b)+((D+c*(d*D+D))+(D+c*d*D))) ∧
      ∀ z ∈ S, ∀ i, Valid i →
        F i z+c*d*T i z + ((E₀ z+c*(d*E₁ z+E₂ z))+(Y₀ z+c*d*Y₁ z)) ≤ Z z := by
  classical
  let L (i : Fin n) : α → ℝ := if Valid i then fun z =>
      S.indicator (F i) z + (c*d) • S.indicator (T i) z else fun _ => 0
  have hl (i) : Bound μ 128 (L i) (a+c*d*b) := by
    unfold L
    split
    · rename_i h
      have hh := (hf _ h).1.add ((hf _ h).2.scale (c*d)) (by decide)
      rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc hd)] at hh
    · exact Bound.zero.mono (by positivity)
  have he := (h₀.add (((h₁.scale d).add h₂ (by decide)).scale c) (by decide)).add
    (h₃.add (h₄.scale (c*d)) (by decide)) (by decide)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd,
    abs_of_nonneg hc,abs_of_nonneg (mul_nonneg hc hd)] at he
  have hs := Bound.uniform_sum (T:=fun i z => ‖L i z‖) (by decide : 128 ≠ 0)
    Finset.univ (fun i _ => (hl i).norm)
  rw [Finset.card_univ,Fintype.card_fin] at hs
  refine ⟨_,hs.add he (by decide),?_⟩
  intro z hz i hi
  simp only [smul_eq_mul]
  refine add_le_add ?_ le_rfl
  have hu := Finset.single_le_sum (f:=fun i => ‖L i z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  refine le_trans ?_ hu
  simp only [L,if_pos hi,indicator_of_mem hz,smul_eq_mul,Real.norm_eq_abs]
  exact le_abs_self _

end Critical.Shield.Method.Vary.Gauge.Board
end

