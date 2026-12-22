import Critical.AlarmMassMoment

/-! The two scalar contractions. There are four occurrences of the
integrated edge and two of the zero-mode edge for a single split.
The product of means has to be retained before the two splits are added. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory Set

set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {a b t : ℝ} {X Y : ℝ → Z → ℝ}

def connected (μ : Measure Z) (X Y : Z → ℝ) (l : ℝ) :=
  let m := ∫ z, X z ∂μ
  ∫ z, (X z - m) * (Y z - 2*l*m*X z + l*m^2) ∂μ

theorem Moment.split (x : Moment a b X) (y : Moment a b Y)
    (ht : t ∈ Icc a b) (l : ℝ) :
    Moment.drift μ (X t) (Y t) =
      2*connected μ (X t) (Y t) l +
      4*l*(∫ z, X t z ∂μ)*variance (X t) μ := by
  let m := ∫ z, X t z ∂μ
  have hx := x.int (μ := μ) ht
  have hy := y.int (μ := μ) ht
  have hxy := (x.mul y).int (μ := μ) ht
  have hxx := (x.mul x).int (μ := μ) ht
  have ha (z : Z) : (X t z-m)*(Y t z - 2*l*m*X t z + l*m^2) =
      X t z*Y t z - m*Y t z - (2*l*m)*(X t z*X t z) + (3*l*m^2)*X t z - l*m^3 := by ring
  have hb : Integrable (fun z => X t z*Y t z - m*Y t z - (2*l*m)*(X t z*X t z)) μ :=
    (hxy.sub (hy.const_mul _)).sub (hxx.const_mul _)
  have hh : connected μ (X t) (Y t) l =
      ∫ z, X t z*Y t z - m*Y t z - (2*l*m)*(X t z*X t z) + (3*l*m^2)*X t z - l*m^3 ∂μ :=
    integral_congr_ae (.of_forall ha)
  have h₁ : Integrable (fun z => X t z*Y t z - m*Y t z) μ :=
    hxy.sub (hy.const_mul m)
  have h₂ : Integrable (fun z => X t z*Y t z - m*Y t z - (2*l*m)*(X t z*X t z) +
      (3*l*m^2)*X t z) μ := hb.add (hx.const_mul _)
  rw [x.variance_eq ht,Moment.drift,hh]
  rw [integral_sub h₂ (integrable_const _),
    integral_add hb (hx.const_mul _),
    integral_sub h₁ (hxx.const_mul _),
    integral_sub hxy (hy.const_mul _),integral_const,measureReal_univ_eq_one,one_smul]
  simp_rw [integral_const_mul]
  unfold m
  ring

def loop (A : ℝ) := 1/(8*A)

/-- Per-scale error allocation. The individual coefficients i and j
represent the integrated and zero-frequency edges before continuum
replacement. The field in the second term is the projected mean. -/
structure Slots (A b m l T i j H : ℝ) : Prop where
  third : 2*|T - b^2*(4*i+2*j)| ≤ H/3
  mean : 4*|b| *|l*m + 2*loop A*b| ≤ H/3
  edges : b^2*(8*|i-loop A|+4*|j-2*loop A|) ≤ H/3

theorem Slots.residual {A b m l T i j H : ℝ} (h : Slots A b m l T i j H) :
    |2*T + 4*l*m*b - b^2/A| ≤ H := by
  have he : b^2/A = 8*loop A*b^2 := by
    unfold loop
    rw [div_eq_mul_inv,one_div,mul_inv_rev]
    ring
  let u := T - b^2*(4*i+2*j)
  let v := l*m + 2*loop A*b
  let z := 8*(i-loop A)+4*(j-2*loop A)
  have hz : |b^2*z| ≤ H/3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)) ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact h.edges
  have hv : |4*b*v| ≤ H/3 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact h.mean
  have hu : |2*u| ≤ H/3 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact h.third
  rw [he,show 2*T+4*l*m*b-8*loop A*b^2 = 2*u + 4*b*v + b^2*z by unfold u v z; ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hu,hv,hz]

end Critical.Shield.Alarm.Mass
