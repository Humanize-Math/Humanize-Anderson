import Critical.ClockCubicJoint
import Critical.ClockCubicBinary

/-! The table of ordered stars and paths now feeds the actual momentum sum. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 650000

variable {G D : KineticMatrix} {t d a b c e : ℝ}

def trees (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  10*entry G t 0 0 0 0 k + 20*entry G t 0 0 0 1 k + 20*entry G t 0 0 1 0 k +
  12*entry G t 0 0 1 1 k + 20*entry G t 0 1 1 0 k + 12*entry G t 1 0 1 0 k +
  12*entry G t 0 1 0 1 k + 22*entry G t 1 1 1 1 k + 44*entry G t 0 1 1 1 k +
  44*entry G t 1 0 1 1 k

def leading (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  4*leg G t k + 2*gauss G t 1 k

/-- External heat weight times the leading and first cubic profiles. -/
def cubic (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  leading G t k + splits G D t b k + meanSource G D t b k + b*κ*trees G t k

namespace Range
variable (r : Range G t d)
include r

theorem trees_sum :
    Approx (wt G t) (trees G t)
      (κ*heatValue (combine (table configA) (table configB))) (432000*d) := by
  have h₀ : (0:ℝ)^2 ≤ 1 := by norm_num
  have h₁ : (1:ℝ)^2 ≤ 1 := by norm_num
  have h := (r.entry_sum (b:=0) (e:=0) h₀ h₀).scale 10
  have h := h.add ((r.entry_sum (b:=0) (e:=1) h₀ h₀).scale 20)
  have h := h.add ((r.entry_sum (b:=0) (e:=0) h₀ h₁).scale 20)
  have h := h.add ((r.entry_sum (b:=0) (e:=1) h₀ h₁).scale 12)
  have h := h.add ((r.entry_sum (b:=1) (e:=0) h₀ h₁).scale 20)
  have h := h.add ((r.entry_sum (b:=0) (e:=0) h₁ h₁).scale 12)
  have h := h.add ((r.entry_sum (b:=1) (e:=1) h₀ h₀).scale 12)
  have h := h.add ((r.entry_sum (b:=1) (e:=1) h₁ h₁).scale 22)
  have h := h.add ((r.entry_sum (b:=1) (e:=1) h₀ h₁).scale 44)
  have h := h.add ((r.entry_sum (b:=0) (e:=1) h₁ h₁).scale 44)
  rw [combined_table,heatValue]
  convert h using 1 <;> first | rfl | (norm_num; ring)

theorem leading_sum : Approx (wt G t) (leading G t) (4*κ) (12000*d) := by
  have h := (r.integrated.scale 4).add (r.ordinary.scale 2)
  convert h using 1 <;> first | rfl | (norm_num; ring)

theorem cubic_sum (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (hb : |b| ≤ 1) (hp : 0 < b) :
    Approx (wt G t) (cubic G D t b)
      ((16*κ+b*Profile.third κ ((G⁻¹*D).trace/4/b))/4) (1308000*d) := by
  have hd := r.step
  have h₁ := (r.trees_sum.scale (b*κ)).mono
    (mul_le_of_le_one_left (show 0 ≤ 432000*d by positivity) (product_small hb))
  have he := ((r.leading_sum.add (r.splits_sum hD hr hb hp)).add
    (r.mean_sum hD hr hb hp)).add h₁
  rw [Profile.third]
  convert he using 1 <;> first | rfl | ring

end Range
end Critical.TwoLoop.Quadrature

