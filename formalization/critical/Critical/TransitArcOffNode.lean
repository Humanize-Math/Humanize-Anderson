import Critical.RadialCompareClock
import Critical.StripGauge

/-! A choice of the clipping level can avoid every full-step terminal
coincidence on both dyadic meshes. The set to avoid is countable. -/
noncomputable section
namespace Critical.Seed
open Filter MeasureTheory Set Topology FixedMass
set_option maxHeartbeats 360000

def OffNode (β g B N : ℝ) : Prop :=
  ∀ n : ℕ, (1+g)^n * (Real.exp (-2*((⌊N⌋₊:ℝ)+1))/(8*(2+1+B+1))) ≠ Real.exp (-2*β*N)

def OffNodes (β g B : ℝ) : Prop :=
  (∀ j, OffNode β g B (scale j)) ∧ (∀ j, OffNode (β/2) g B (scale j))

private def excluded (β g : ℝ) (i : ℕ × ℕ) :=
  ((1+g)^i.2 * Real.exp (-2*((⌊scale i.1⌋₊:ℝ)+1)) / Real.exp (-2*β*scale i.1))/8-4

private theorem off_nodes_of_notMem {B β g : ℝ} (hb : 0 < B) (h : B ∉ range (excluded β g)) :
    ∀ j, OffNode β g B (scale j) := by
  intro j n he
  rw [← mul_div_assoc,div_eq_iff (by positivity)] at he
  refine h ⟨(j,n),?_⟩
  dsimp only [excluded]
  rw [he,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  ring

theorem off_nodes (β g : ℝ) : ∃ᶠ B in atTop, OffNodes β g B := by
  rw [frequently_atTop]
  intro L
  let S := range (excluded β g) ∪ range (excluded (β/2) g)
  have hc : S.Countable := (countable_range _).union (countable_range _)
  have hh : ¬ Ioi (max L 0) ⊆ S := by
    intro he
    have := measure_mono_null he (hc.measure_zero (volume : Measure ℝ))
    rw [Real.volume_Ioi] at this
    exact ENNReal.top_ne_zero this
  obtain ⟨B,hB,h⟩ := not_subset.mp hh
  obtain ⟨hl,hb⟩ := max_lt_iff.mp (mem_Ioi.mp hB)
  exact ⟨B,hl.le,off_nodes_of_notMem hb (fun he => h (Or.inl he)),
    off_nodes_of_notMem hb (fun he => h (Or.inr he))⟩

namespace Mesh
variable {β N τ : ℝ} {a : Setup β} (r p : Mesh a N τ)

theorem power_at {j : ℕ} (hj : j < r.k) :
    r.t j = (1+a.g)^j * τ := by
  induction j with
  | zero => rw [r.start,pow_zero,one_mul]
  | succ j ih =>
    rw [← r.full j hj,ih (Nat.lt_of_succ_lt hj),pow_succ',mul_assoc]

theorem same_length (he : ∀ n : ℕ, (1+a.g)^n*τ ≠ Real.exp (-2*β*N)) :
    r.k = p.k ∧ ∀ i ≤ r.k, r.t i = p.t i := by
  have hn (r p : Mesh a N τ) : ¬ r.k < p.k := by
    intro hl
    have ht := le_antisymm (r.clock_before p le_rfl hl)
      ((p.increasing hl.le le_rfl).trans_eq (p.stop.trans r.stop.symm))
    exact he r.k ((p.power_at hl).symm.trans (ht.symm.trans r.stop))
  have hk := le_antisymm (le_of_not_gt (hn p r)) (le_of_not_gt (hn r p))
  refine ⟨hk,fun i hi => ?_⟩
  rcases hi.eq_or_lt with h|h
  · rw [h,r.stop,hk,p.stop]
  rw [r.power_at h,p.power_at (h.trans_eq hk)]

end Mesh
end Critical.Seed
