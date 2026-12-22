import Critical.ClockCubicKernel

/-! The two binary and one mean sources of the first cubic correction. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 650000

variable {G D : KineticMatrix} {t d a b n : ℝ}

/-- n=3 for the X pattern and n=2 for the Y pattern. -/
def pair (G D : KineticMatrix) (t b n a : ℝ) (k : Grid 4) :=
  b*κ*(2*(E G t a k - K G t a k)+n*J G t a k) - 2*XK G D t a k

def splits (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  2*pair G D t b 3 1 k + 6*pair G D t b 3 2 k + 2*pair G D t b 2 2 k

def meanSource (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  (-1)*(b*κ*(12*(4*K G t 1 k+2*E G t 1 k)+2*(4*K G t 2 k+2*E G t 2 k))
      +2*(4*XK G D t 2 k+2*X G D t 2 k))

namespace Range
variable (r : Range G t d)
include r

omit r in
theorem product_small (hb : |b| ≤ 1) : |b*κ| ≤ 1 := by
  rw [abs_mul,abs_of_pos κ_pos]
  exact (mul_le_of_le_one_left κ_pos.le hb).trans κ_le

theorem pair_sum (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (hb : |b| ≤ 1) (hp : 0 < b) (ha : 1 ≤ a) (hu : a ≤ 2) (hn : |n| ≤ 3) :
    Approx (wt G t) (pair G D t b n a)
      (κ*b*binaryPiece κ ((G⁻¹*D).trace/4/b) n (1/a) (Real.log (1+1/a))
        (1/a-(2+1/a)*Real.log (1+1/(2*a))) (1/(a+1))) (54000*d) := by
  have ha' := hu.trans (by norm_num : (2:ℝ) ≤ 3)
  have he := ((((r.E_sum ha ha').sub (r.K_sum ha hu)).scale 2).add
    ((r.J_sum ha hu).scale n)).scale (b*κ)
  have hh := he.sub ((r.XK_sum hD hr ha hu).scale 2)
  have h₀ : κ*b*binaryPiece κ ((G⁻¹*D).trace/4/b) n (1/a) (Real.log (1+1/a))
        (1/a-(2+1/a)*Real.log (1+1/(2*a))) (1/(a+1)) =
      b*κ*(2*(κ/a-κ*Real.log (1+1/a))+n*(κ*(1/a-(2+1/a)*Real.log (1+1/(2*a)))))
        - 2*(κ*((G⁻¹*D).trace/4)*(1/a-1/(a+1))) := by
    unfold binaryPiece
    rw [show 2*(1/a-1/(a+1))*((G⁻¹*D).trace/4/b) =
      (2*(1/a-1/(a+1))*((G⁻¹*D).trace/4))/b by ring,mul_sub]
    rw [show κ*b*((2*(1/a-1/(a+1))*((G⁻¹*D).trace/4))/b) =
      κ*(2*(1/a-1/(a+1))*((G⁻¹*D).trace/4)) by field_simp; ring]
    ring
  rw [h₀]
  apply hh.mono
  have hd := r.step
  norm_num
  have hh₀ := mul_le_of_le_one_left (show 0 ≤
    2*(2000*d+2000*d)+|n| * (6500*d) by positivity) (product_small hb)
  linarith only [hh₀,mul_le_mul_of_nonneg_right hn hd.le,hd]

theorem splits_sum (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (hb : |b| ≤ 1) (hp : 0 < b) :
    Approx (wt G t) (splits G D t b)
      (κ*b*integratedBinary κ ((G⁻¹*D).trace/4/b)) (540000*d) := by
  have he := (((r.pair_sum hD hr hb hp (a:=1) le_rfl (by norm_num) (n:=3) (by norm_num)).scale 2).add
    ((r.pair_sum hD hr hb hp (a:=2) (by norm_num) le_rfl (n:=3) (by norm_num)).scale 6)).add
    ((r.pair_sum hD hr hb hp (a:=2) (by norm_num) le_rfl (n:=2) (by norm_num)).scale 2)
  rw [integratedBinary_eq,binary]
  norm_num at he ⊢
  convert he using 1 <;> first | rfl | ring

theorem mean_sum (hD : ∀ i j, |D i j| ≤ 2) (hr : ∀ i j, D i j = D j i)
    (hb : |b| ≤ 1) (hp : 0 < b) :
    Approx (wt G t) (meanSource G D t b)
      (κ*b*integratedMean κ ((G⁻¹*D).trace/4/b)) (324000*d) := by
  have h₁ := (((r.K_sum (a:=1) le_rfl (by norm_num)).scale 4).add
    ((r.E_sum (a:=1) le_rfl (by norm_num)).scale 2)).scale 12
  have h₂ := (((r.K_sum (a:=2) (by norm_num) le_rfl).scale 4).add
    ((r.E_sum (a:=2) (by norm_num) (by norm_num)).scale 2)).scale 2
  have h₃ := (((r.XK_sum hD hr (a:=2) (by norm_num) le_rfl).scale 4).add
    ((r.X_sum hD hr (a:=2) (by norm_num) (by norm_num)).scale 2)).scale 2
  have he := ((((h₁.add h₂).scale (b*κ)).add h₃).scale (-1))
  have hd := r.step
  have hh := he.mono (show _ ≤ 324000*d by
    norm_num
    linarith only [mul_le_mul_of_nonneg_right (product_small hb) hd.le])
  rw [integratedMean_eq,meanTerm]
  convert hh using 1
  norm_num
  field_simp
  ring

end Range
end Critical.TwoLoop.Quadrature

