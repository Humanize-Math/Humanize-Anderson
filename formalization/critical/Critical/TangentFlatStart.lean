import Critical.OriginColumns
import Critical.TangentFlatInput

/-! Initial data for directions with zero time component. No matching
of the length derivative or initial covariance equation is needed. -/
noncomputable section
namespace Critical.Tangent.Match
open Origin
set_option maxHeartbeats 370000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : Row E} {D F : Velocity E → ℝ} {a b g K H L U : ℝ} {x : Velocity E}

def StationaryStart (m : Row E) (D F : Velocity E → ℝ) (g K : ℝ) : Prop :=
  ∀ x : Velocity E, x.1 = 0 →
    let S := expense x.2.1 (x.2.2.1/g) ‖x.2.2.2‖
    D x ≤ K*S ∧ |m x+x.2.1| ≤ S/20 ∧ F x ≤ S/20

theorem StationaryStart.of_columns (hg : 0 < g)
    (hD : Columns D a b g H K) (hF : Columns F a b g L (3/100))
    (h₁ : |m (0,1,0,0)+1| ≤ 1/20) (h₂ : |m (0,0,g,0)| ≤ 1/20)
    (h₃ : ∀ u, |m (0,0,0,u)| ≤ 1/20*‖u‖) :
    StationaryStart m D F g K := by
  intro x hx S
  let d : Data E := (x.2.1,x.2.2.1/g,x.2.2.2)
  have he : trial a b g (0,d) = x := by
    apply Prod.ext hx.symm
    apply Prod.ext
    · change 0*a + x.2.1 = x.2.1
      ring
    exact Prod.ext (by
      change 0*b + g*(x.2.2.1/g) = x.2.2.1
      rw [zero_mul,zero_add,mul_div_cancel₀ _ hg.ne']) rfl
  have hd := hD.eval (0,d)
  have hf := hF.eval (0,d)
  rw [he,abs_zero,mul_zero,zero_add] at hd hf
  refine ⟨hd,?_,?_⟩
  · have hh : |m (trial a b g (0,d)) + d.1| ≤ expense d.1 d.2.1 ‖d.2.2‖/20 := by
      rw [Match.split,zero_mul,zero_add,expense,abs_norm]
      have ht := sum_bounds (v := d.1) (t := d.2.1) h₁ h₂ (h₃ d.2.2)
      exact (le_of_eq (congrArg abs (by ring))).trans (ht.trans_eq (by ring))
    rwa [he] at hh
  · have hS : 0 ≤ S := by unfold S expense; positivity
    change F x ≤ 3/100*S at hf
    linarith only [hf,hS]

theorem StationaryStart.widen (h : StationaryStart m D F g K) (hk : K ≤ L) :
    StationaryStart m D F g L := by
  intro x hx S
  obtain ⟨hd,hm,hf⟩ := h x hx
  exact ⟨hd.trans (mul_le_mul_of_nonneg_right hk (by unfold expense; positivity)),hm,hf⟩

end Critical.Tangent.Match
