import Critical.AnnulusFreeBill

/-! Localized centered transport before averaging over the offset.
The two centered products are estimated after extracting the common
row means. No conditional cancellation on the mask history is needed. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {Ω α : Type*} [Fintype α] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {r : Regions UnitTorus μ} {x : UnitTorus}
  {n L b : ℕ} [NeZero n] {D T S w B C M A d₀ m : ℝ}
  {Y N : Cell n → Ω → ℝ} {G H : α → Cell n → Ω → ℝ} {d e : α → ℝ}

def delivery (b L : ℕ) (D T S B C M A d₀ m : ℝ) (d e : α → ℝ) :=
  colours b*(16*B*S) +
  |m/(2*d₀)| * (colours b*(16*C*D)) +
  |d₀⁻¹| * ∑ a, (rowCost b L C A T D (e a) + rowCost b L B M T D (d a))

theorem freecenter (hY : Row r x w B Y) (hN : Row r x w C N)
    (hG : ∀ a, Row r x w M (G a)) (hH : ∀ a, Row r x w A (H a))
    (hm : 4*L ≤ n) (hl : 0 < L) (hw : 0 < w) (hu : w ≤ 1) (hb : 2*w ≤ (b:ℝ)/n)
    (hs : ∀ (i : Cell n) k, 6*w ≤ dist (tile x i) (tile x i + displacement n (L:=L) k))
    (ht : 0 ≤ T) (hd : 0 ≤ D) (hS : 0 ≤ S)
    (f : Cell n → ℝ) (g : α → Cell n → ℝ) (hf : (∑ i, f i ^ 2) ≤ D^2)
    (he : ∀ a, (∑ i, (g a - f) i ^ 2) ≤ T^2)
    (hg : ∀ a, (∑ i, g a i ^ 2) ≤ D^2)
    (hk : ∀ k, (∑ i, second hm f i k ^ 2) ≤ S^2)
    (h₀ : d₀ ≠ 0) (h₁ : ∑ a, d a = d₀) (h₂ : ∑ a, e a = m/2) :
    Bill μ (fun z => linear Finset.univ f Y z + d₀⁻¹ * changes hm g Y N G H d e z)
      (delivery b L D T S B C M A d₀ m d e) := by
  simp_rw [leading hm f g Y N G H d e h₀ h₁ h₂]
  refine ((hY.linear_bill hb hS _ (delta_square hm hl f hk)).add
    ((hN.linear_bill hb hd _ (conv_square hm hl f hf)).scale _)).add ?_
  exact (Bill.sum fun a =>
    (hN.remainder_bill (hH a) hm hl hw hu hb hs ht hd f (g a) (he a) (hg a) (e a)).sub
    (hY.remainder_bill (hG a) hm hl hw hu hb hs ht hd f (g a) (he a) (hg a) (d a))).scale d₀⁻¹

end Critical.Tangent.FreeSum
