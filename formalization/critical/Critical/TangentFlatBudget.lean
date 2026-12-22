import Critical.TangentFlatBound

noncomputable section
namespace Critical.Tangent.Budget
set_option maxHeartbeats 320000

variable (p : Budget) {i : ℕ}

theorem flat_scale (hc : 1 ≤ p.C) (hi : i < p.J) :
    p.d i ≤ 1/2 ∧ p.C*p.d i ≤ 1/2 := by
  have hw := p.weight i hi.le
  have h : p.C*p.d i ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [p.forward i hi,p.shrink i hi,hw]
  exact ⟨(le_mul_of_one_le_left (p.scale i hi).1 hc).trans h,h⟩

theorem flat_contract (hi : i < p.J) : p.R*p.b + p.a*p.ζ ≤ 1/4 := by
  have hw := p.weight i hi.le
  have h₁ := p.coupling
  have h₂ := p.loss
  have h₃ := p.constant
  have h₄ := (p.scale i hi).1
  have h₅ := p.positive
  have hn : 0 ≤ (p.R*(110*p.A^2*p.g^2) +
      p.C*(4*p.A*p.g+p.d i*(48*p.A*p.g)))*p.W i := by positivity
  apply le_of_mul_le_mul_right _ hw
  linarith only [p.contract i hi,p.shrink i hi,hn]

def slack (H : ℝ) := H / (100*p.C)

theorem slack_cost {H : ℝ} (hc : 1 ≤ p.C) :
    100*p.C*p.slack H = H := by
  unfold slack
  have hh : 100*p.C ≠ 0 := by have := zero_lt_one.trans_le hc; positivity
  rw [← mul_div_assoc,mul_comm, mul_div_cancel_right₀ _ hh]

theorem flat_forcing {H : ℝ} (hc : 1 ≤ p.C) (hh : 0 ≤ H) :
    p.a*p.g*H ≤ p.slack H := by
  have hp := zero_lt_one.trans_le hc
  apply (le_div_iff₀ (by positivity : 0 < 100*p.C)).mpr
  have ha := mul_le_mul_of_nonneg_right p.enlarge p.coupling.le
  have he := mul_nonneg p.positive.le p.coupling.le
  have hb : 100*p.C*(p.a*p.g) ≤ 1 := by
    linarith only [p.absorb,he,mul_le_mul_of_nonneg_left ha hp.le,
      mul_nonneg hp.le he]
  linarith only [mul_le_mul_of_nonneg_right hb hh]

theorem flat_price {H d v z m f : ℝ} (hi : i < p.J)
    (hh : 0 ≤ H) (hd : d ≤ H) (hf : 0 ≤ f)
    (hv : p.R*(|v|/p.g) ≤ p.slack H) :
    p.R*(p.b*d + |v|/p.g) + p.C*(|m| + |z| + p.d i*f) + p.a*p.ζ*H ≤
      H/4 + p.slack H + p.C*(|m| + |z| + f) := by
  have hl := mul_le_mul_of_nonneg_left hd (mul_nonneg p.loss p.step)
  have hc := mul_le_mul_of_nonneg_right (p.flat_contract hi) hh
  have hr := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hf (p.scale i hi).2) p.constant
  linarith only [hl,hc,hr,hv]

end Critical.Tangent.Budget
