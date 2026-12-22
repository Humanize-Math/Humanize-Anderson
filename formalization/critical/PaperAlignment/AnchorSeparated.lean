import PaperAlignment.AnchorHolder

/-! A far pair is chosen among all endpoints, including the fixed anchor. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

variable {n : ℕ} {u : ℝ}

def gapFactor (n : ℕ) := 4 * (((n+1:ℕ):ℝ) + 1) + 2
theorem gapFactor_pos (n : ℕ) : 0 < gapFactor n := by unfold gapFactor; positivity

def Split (z : Relative (n+1)) (u : ℝ) (L : Finset (Fin (n+1))) : Prop :=
  L.Nonempty ∧ (∃ j, j ∉ L) ∧
  ∀ i ∈ L, ∀ j ∉ L, 4*u ≤ dist (pairs z i).1 (pairs z j).1

theorem endpoints_split (z : Relative (n+1)) (hu : 0 < u)
    (h : gapFactor n * u ≤ uvVertexDiameter (Fin.cons 0 z)) :
    (∃ i, u < dist (pairs z i).1 (pairs z i).2) ∨ ∃ L, Split z u L := by
  let x := Fin.cons (α:=fun _ => UnitTorus) 0 z
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin (2*(n+1)-1+1) × Fin (2*(n+1)-1+1) => dist (x p.1) (x p.2))
  have he (j) : x j =
      if !((endpoints n).symm j).2 then (pairs z ((endpoints n).symm j).1).1
      else (pairs z ((endpoints n).symm j).1).2 := by
    obtain ⟨⟨i,b⟩,rfl⟩ := (endpoints n).surjective j
    rw [Equiv.symm_apply_apply]
    cases b <;> rfl
  have hh : gapFactor n * u ≤ dist (x p.1) (x p.2) := h.trans_eq hp
  rw [he p.1,he p.2,gapFactor] at hh
  rcases long_argument_or_exists_separated_split_of_far_endpoints
    (fun i => (pairs z i).1) (fun i => (pairs z i).2)
    ((endpoints n).symm p.1).1 ((endpoints n).symm p.2).1
    (!((endpoints n).symm p.1).2) (!((endpoints n).symm p.2).2) hu (by simpa only [Fintype.card_fin] using hh) with hL | ⟨L,h₁,h₂,h₃⟩
  · exact Or.inl hL
  · exact Or.inr ⟨L,⟨_,h₁⟩,⟨_,h₂⟩,h₃⟩

end Critical.Tangent.Anchored
end
