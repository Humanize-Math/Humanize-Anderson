import Critical.TransitArcScalarProducts

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4



open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}


variable {b' v' h : ℝ} {k : I}


variable {u : ℕ}

theorem scaled_initial {X : ℂ} {A : ℝ} (hn : Wide N) (hs : 0 < σ) (ht : 0 < s) (hu : u ≤ 122)
    (hx : ‖X‖ ≤ σ/(H)^147*weight s k) (ha : |A| ≤ 1/(H)^123*s) :
    ‖X-(σ:ℂ)*A‖ ≤ σ/(H)^u*weight s k := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hp := zero_lt_one.trans_le hh
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,Complex.norm_real,Real.norm_eq_abs]
  have h₁ : s ≤ weight s k := warm_small ht.le k
  have hw := weight_pos ht k
  have h₂ : σ/(H)^147 ≤ σ/(H)^123 :=
    div_le_div_of_nonneg_left hs.le (by positivity) (pow_le_pow_right₀ hh (by decide))
  have h₃ : σ * |A| ≤ σ/(H)^123*weight s k :=
    (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
      hs.le).trans_eq (by ring)
  refine (add_le_add (hx.trans (mul_le_mul_of_nonneg_right h₂ hw.le)) h₃).trans ?_
  have h₄ : 2*(H)^u ≤ (H)^123 := by
    refine le_trans (b:=(H)^(u+1)) ?_ (pow_le_pow_right₀ hh (by omega))
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hn.2.1]
  rw [← add_mul,← two_mul,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hw.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₄ hs.le]

theorem template_initial (hn : Wide N) (hs : 0 < σ) (ht : 0 < s)
    (hL : ‖L‖ ≤ 1) (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^25)
    (h₁ : Price s (1/(H)^149) (triangle μ V 0 0))
    (h₂ : Price s (σ/(H)^147) (variation μ V 0 0)) (k : I) :
    ‖triangle μ V 0 0 k - (template b s k : ℂ)‖ ≤ 1/(H)^121*weight s k ∧
    ‖variation μ V 0 0 k - (σ:ℂ)*templateMark b v s L k‖ ≤ σ/(H)^111*weight s k := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  obtain ⟨hl,hr⟩ := template_price hn ht hL hb hv k
  have he := (h₁.bound k).trans (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hh (by decide : 147 ≤ 149)))
    (weight_pos ht k).le)
  refine ⟨?_,scaled_initial hn hs ht (by decide : 111 ≤ 122) (h₂.bound k) hr⟩
  simpa only [Complex.ofReal_one,one_mul] using
    scaled_initial hn zero_lt_one ht (by decide : 121 ≤ 122) he hl

end Critical.Tangent.Cubic.Feed.Scalar
