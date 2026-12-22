import Critical.TransitArcScalarForms
import Critical.TransitArcScalarSpatial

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

def lengths (i : ι) (x : ι → Ends) (S : Finset ι) :=
  ∑ j ∈ Sᶜ, legs (x i).1 (x j)

theorem lengths_insert {i k : ι} {S : Finset ι} (hi : i ≠ k) (hk : k ∉ S)
    (x : ι → Ends) (p : Ends) :
    lengths i (update x k p) S = lengths i x (insert k S) + legs (x i).1 p := by
  rw [lengths,← Finset.sum_erase_add _ _ (Finset.mem_compl.mpr hk),
    update_of_ne hi, update_self,lengths]
  have hs : (Sᶜ).erase k = (insert k S)ᶜ := by
    ext j
    simp
  refine congrArg (· + legs (x i).1 p) (Finset.sum_congr hs fun j hj => ?_)
  rw [update_of_ne ((show j ≠ k from fun he => Finset.mem_compl.mp hj (Finset.mem_insert.mpr (.inl he))))]

omit [Fintype ι] in
theorem Separate.lift_one (h : Separate F) (v : ι → Tap) (i : ι)
    {l m : I} (he : v i = tap l m) :
    ‖F v‖ₑ ≤ ∫⁻ p, ‖F (update v i (sample p))‖ₑ ∂ν := by
  have hh := (h i v).pay l m
  rw [← he,update_eq_self] at hh
  exact hh

theorem Separate.descend (h : Separate F) (hc : Warm.CellBudget s r C) (ha : 0 ≤ A) (i : ι)
    (hf : ∀ x : ι → Ends, ‖F (fun j => sample (x j))‖ₑ ≤ ENNReal.ofReal
      (A * cellProfile s r (Warm.LongEntry.length x i) (2*Fintype.card ι-1))) (S : Finset ι)
    (hi : i ∉ S) (v : ι → Tap) (x : ι → Ends) (hv : ∀ j ∈ S, ∃ l m, v j = tap l m)
    (hx : ∀ j ∉ S, v j = sample (x j)) :
    ‖F v‖ₑ ≤ ENNReal.ofReal
      (A*((C*s^2)^2)^S.card * cellProfile s r (lengths i x S) (2*(Sᶜ).card-1)) := by
  induction S using Finset.induction_on generalizing v x with
  | empty =>
    rw [show v = fun j => sample (x j) by exact funext fun j => hx j (by simp)]
    simpa only [lengths,Warm.LongEntry.length,Finset.compl_empty,Finset.card_empty,
      Finset.card_univ,pow_zero,mul_one] using hf x
  | @insert k S hk ih =>
    obtain ⟨hl,hm⟩ : i ≠ k ∧ i ∉ S := by simpa using hi
    obtain ⟨a,b,he⟩ := hv k (Finset.mem_insert_self _ _)
    have hd := zero_le_one.trans hc.cost
    refine (h.lift_one v k he).trans ?_
    rw [Finset.card_insert_of_not_mem hk,pow_succ,← mul_assoc A]
    refine hc.sum_fan (by positivity) _ _ (x i).1 ?_
    intro p
    have hh := ih hm (update v k (sample p)) (update x k p)
      (fun j hj => by
        rw [update_of_ne (show j ≠ k from ne_of_mem_of_not_mem hj hk)]
        exact hv j (Finset.mem_insert_of_mem hj))
      (fun j hj => by
        by_cases he' : j = k
        · subst j; rw [update_self,update_self]
        rw [update_of_ne he',update_of_ne he']
        exact hx j (by simp [he',hj]))
    have hj : 0 < ((insert k S)ᶜ).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_compl.mpr hi⟩
    have hw : 2*(Sᶜ).card-1 = 2*((insert k S)ᶜ).card-1+2 := by
      rw [Finset.card_compl] at hj
      rw [Finset.card_compl,Finset.card_compl,Finset.card_insert_of_not_mem hk]
      rw [Finset.card_insert_of_not_mem hk] at hj
      omega
    rwa [lengths_insert hl hk,hw] at hh

end Ordered
end Critical.Tangent.Cubic
