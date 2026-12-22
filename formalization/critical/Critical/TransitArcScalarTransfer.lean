import Critical.TransitArcScalarDescend

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {ι : Type}

namespace Ordered
open Warm (Tap Represent KernelRow Line)

variable [Fintype ι] [DecidableEq ι]
open Warm (Ends CellBudget cellProfile legs sample tap)
variable {s r C A : ℝ} {F : (ι → Tap) → ℂ}
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)

theorem Separate.transfer (h : Separate F) (hc : Warm.CellBudget s r C) (ha : 0 ≤ A) (i : ι)
    (hf : ∀ x : ι → Ends, ‖F (fun j => sample (x j))‖ ≤
      A * cellProfile s r (Warm.LongEntry.length x i) (2*Fintype.card ι-1))
    (p q : ι → I) :
    ‖F (fun j => tap (p j) (q j))‖ ≤ A*(C*s^2)^(2*Fintype.card ι-1) := by
  let v := fun j => tap (p j) (q j)
  let S := (Finset.univ : Finset ι).erase i
  have he : Sᶜ = {i} := by ext j; simp [S]
  have hu : 2*Fintype.card ι - 1 = 2*S.card + 1 := by
    have hh : S.card + 1 = Fintype.card ι :=
      Finset.card_erase_add_one (Finset.mem_univ _)
    omega
  have hp := zero_le_one.trans hc.cost
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A*(C*s^2)^(2*Fintype.card ι-1))).mp
  rw [ofReal_norm_eq_enorm,hu,pow_succ,pow_mul,← mul_assoc A]
  have h₀ (x : ι → Ends) : ‖F (fun j => sample (x j))‖ₑ ≤ ENNReal.ofReal
      (A * cellProfile s r (Warm.LongEntry.length x i) (2*Fintype.card ι-1)) := by
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hf x)
  refine (h.lift_one v i (l:=p i) (m:=q i) rfl).trans (hc.sum_cell (by positivity) ?_)
  intro z
  have hb : ∀ j ∈ S, ∃ l m, update v i (sample z) j = tap l m := by
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    exact ⟨p j,q j,rfl⟩
  have hd : ∀ j ∉ S, update v i (sample z) j = sample z := by
    intro j hj
    have hj' : j = i := by simpa [S] using hj
    subst j
    rw [update_self]
  have ht := h.descend hc ha i h₀ S (by simp [S]) _
    (fun _ => z) hb hd
  simpa only [lengths,he,Finset.card_singleton,Finset.sum_singleton,legs,dist_self,
    zero_add,Warm.cell] using ht

end Ordered
end Critical.Tangent.Cubic
