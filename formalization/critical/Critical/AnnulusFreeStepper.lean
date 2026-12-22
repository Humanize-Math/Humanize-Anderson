import Critical.AnnulusFreeReady

/-! A redrawing on a fixed scale only needs the cells and the signed
offsets.  Collapse the final slice of a dependent multiscale table. -/
noncomputable section
namespace Critical.Tangent.FreeSum

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j L n : ℕ} (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → E) (P : Cell n → Ω → E)

theorem p_smul (i : Cell n) (f : Cell n → E) :
    (∑ k, p hm i k • f k) = (size L ^ 2)⁻¹ • ∑ d, f (i+offset hm d) := by
  simp only [p,ite_smul,zero_smul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  rw [← Finset.smul_sum,neighbors,Finset.sum_image (add_injective hm i).injOn]

theorem whirl_sum (d₀ : ℝ) (z : Ω) :
    whirl hm Y Z h P d₀ z =
      ∑ i, ∑ u, (-((size L ^ 2)⁻¹)/d₀) •
        (Y i z • h (i+offset hm u) - Z (i+offset hm u) z • P i z) := by
  unfold whirl
  simp only [p_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  rw [smul_smul, neg_div,neg_smul,← smul_neg,neg_sub,div_eq_inv_mul]

section Last
variable (F : Fin (j+1) → Type) [∀ i, Fintype (F i)]
abbrev Tag := (Σ i, F i) × Bool
abbrev Pair := Tag F × Tag F
def tagPair (u : Σ i, F i) : Pair F := ((u,false),(u,true))

open scoped Classical
omit [NormedSpace ℝ E] in
theorem last_sum [DecidableEq (Pair F)] (v : Pair F → E) :
    (∑ p ∈ (Finset.univ.image (tagPair F)).filter (fun p => j ≤ (p.1.1.1:ℕ)), v p) =
      ∑ u : F (Fin.last j), v (tagPair F ⟨Fin.last j,u⟩) := by
  let G (u : F (Fin.last j)) := tagPair F ⟨Fin.last j,u⟩
  have hG : Function.Injective G := by
    intro u v e
    have hu : (Sigma.mk (Fin.last j) u : Σ i, F i) = Sigma.mk _ v :=
      congrArg (fun p => p.1.1) e
    exact (Sigma.mk.inj hu).2 |> eq_of_heq
  rw [← Finset.sum_image (f:=v) hG.injOn]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨k,u⟩,_,rfl⟩ := Finset.mem_image.mp hp
    change j ≤ k.val at hq
    have he : k = Fin.last j := Fin.ext (by rw [Fin.val_last]; omega)
    subst k
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  · intro hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨_,u⟩,Finset.mem_univ _,rfl⟩,le_rfl⟩

end Last
end Critical.Tangent.FreeSum
