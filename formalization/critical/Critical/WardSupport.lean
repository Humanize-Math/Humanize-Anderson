import Critical.WardSix

/-! A sum of two independent spectral factors bounds each
sixth-order pairing on a pair of three-mode loops. The two
labels are recovered on the support before summing. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardSupportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardSupportProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward

namespace Wick
variable {Y : Type*} {s : Finset Y} {f g : Y → ℂ} {B C : ℝ}

def Cost (s : Finset Y) (f : Y → ℂ) (B : ℝ) := (∑ p ∈ s, ‖f p‖) ≤ B

theorem Cost.plus (hf : Cost s f B) (hg : Cost s g C) :
    Cost s (fun p => f p + g p) (B+C) := by
  refine (Finset.sum_le_sum (s := s) (fun p _ => norm_add_le (f p) (g p))).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add hf hg

theorem support_bound {w : I → ℝ} (hw : Summable w) (hp : ∀ k, 0 ≤ w k)
    (a c : Y → I) (h : ∀ v, ‖f v‖ ≤ w (a v)*w (c v))
    (hi : ∀ p q, f p ≠ 0 → f q ≠ 0 → a p = a q → c p = c q → p = q) :
    Cost s f ((∑' k, w k)^2) := by
  classical
  let t := s.filter (fun v => f v ≠ 0)
  let e (v : Y) := (a v,c v)
  let F (z : I × I) := w z.1 * w z.2
  have hh : Set.InjOn e ↑t := by
    intro p hp q hq he
    exact hi p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have he : t.image e ⊆ t.image a ×ˢ t.image c := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  unfold Cost
  calc
    _ = ∑ p ∈ t, ‖f p‖ := by
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn =>
        norm_eq_zero.mpr (by simpa [t,hp] using hn)).symm
    _ ≤ ∑ p ∈ t, F (e p) := Finset.sum_le_sum fun p _ => h p
    _ = ∑ z ∈ t.image e, F z := (Finset.sum_image hh).symm
    _ ≤ ∑ z ∈ t.image a ×ˢ t.image c, F z :=
      Finset.sum_le_sum_of_subset_of_nonneg he fun _ _ _ => mul_nonneg (hp _) (hp _)
    _ = (∑ p ∈ t.image a, w p)*(∑ q ∈ t.image c, w q) := by
      rw [Finset.sum_product,Finset.sum_mul]
      simp only [F,Finset.mul_sum]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul (hw.sum_le_tsum _ (fun k _ => hp k))
        (hw.sum_le_tsum _ (fun k _ => hp k)) (Finset.sum_nonneg fun k _ => hp k)
        (tsum_nonneg hp)

end Wick
end Critical.Trajectory.FirstContact.Outer
