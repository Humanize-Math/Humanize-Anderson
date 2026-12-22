import Critical.ReadoutEndpoints
import Critical.NodeMeasurable
import Critical.NodeData

/-! Derivation of all three line controls from the two physical gaps.
The screening corrections increase the real quadratic form, so the gap
at r is also available on the right, with the original reference matrix. -/
noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset FixedMass PAM4D
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1200000

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {A B : Ω → Hamiltonian}

structure Gaps (r : Rates s.budget) (i : ℕ) (A B : Ω → Hamiltonian) where
  δ : ℝ
  positive : 0 < δ
  allowance : 2/δ*(1+gapCost δ) ≤ r.B
  symbol : RealAxis.HeatSymbol
  left : RandomPrincipal A
  right : RandomPrincipal B
  real : ∀ ω u, (⟪A ω u,(u:UnitTorusL2)⟫_ℂ).im = 0
  final_real : ∀ ω u, (⟪B ω u,(u:UnitTorusL2)⟫_ℂ).im = 0
  initial : ∀ ω (u : UnitTorusDomain), δ*‖(u:UnitTorusL2)‖^2 ≤
    (s.r i)^2*(⟪symbol.screened (-Real.log (s.r i)) (A ω) u,(u:UnitTorusL2)⟫_ℂ).re
  increase : ∀ ω (u : UnitTorusDomain),
    (⟪A ω u,(u:UnitTorusL2)⟫_ℂ).re ≤ (⟪B ω u,(u:UnitTorusL2)⟫_ℂ).re
  terminal : ∀ ω, s.TerminalGap i (B ω) δ

namespace Gaps
variable (g : Gaps r i A B)

def start (ω : Ω) : s.Gapped i (A ω) g.δ :=
  ⟨g.left.principal ω,g.real ω,g.symbol,g.initial ω⟩

def finish (ω : Ω) : s.Gapped i (B ω) g.δ where
  principal := g.right.principal ω
  real := g.final_real ω
  a := g.symbol
  gap u := by
    refine (g.initial ω u).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    simp only [RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_re]
    exact add_le_add (g.increase ω u) le_rfl

theorem auxiliary {D : Ω → Hamiltonian} (d : RandomPrincipal D)
    (hd : ∀ ω, s.Gapped i (D ω) g.δ) : Auxiliary r i D := by
  intro j _
  have bound (k : ℕ) (ω : Ω) :
      Nonempty (Entrance (grid (s.data i) (s.scalar i) (D ω) (j+1) k) (r.aux i)) := by
    have H := ((hd ω).localForm g.positive (s.scalar_pos i).le).some
    exact H.regular (s.small i)
      (mul_le_mul_of_nonneg_right g.allowance (div_nonneg (sq_nonneg _) (s.hz i).le))
      (j+1) k (Nat.succ_pos j)
  exact ⟨fun k _ => bound k,
    fun k _ => d.measurable (fun ω => (bound k ω).some.resolved_spec.1)⟩

include g in
theorem left_aux : Auxiliary r i A := g.auxiliary g.left g.start

include g in
theorem right_aux : Auxiliary r i B := g.auxiliary g.right g.finish

include g in
theorem final : EndLine (s.data i) (s.scalar i) (r.final i) B := by
  have hc : 2/g.δ ≤ r.B := (le_mul_of_one_le_right
    (div_nonneg (by norm_num) g.positive.le)
    (le_add_of_nonneg_right (gapCost_pos g.δ).le)).trans g.allowance
  have bound (j : ℕ) (ω : Ω) :
      Nonempty (Entrance (grid (s.data i) (s.scalar i) (B ω) j 0) (r.final i)) :=
    ((g.finish ω).finalForm (h := s.scalar i) g.positive (g.terminal ω)).some.regular
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) j
  exact ⟨fun j _ => bound j,
    fun j _ => g.right.measurable (fun ω => (bound j ω).some.resolved_spec.1)⟩

end Gaps
end Critical.Readout
