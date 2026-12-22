import PaperAlignment.SmoothReal
import PAM4D.TorusSmoothCoefficient

/-! Classical smoothness implies the Fourier criterion used by the paper.
Apply the coordinate derivative identity on the compact period cell and
reserve five powers of the squared frequency for lattice summation. -/
noncomputable section
namespace Critical.SmoothReal
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem freq_nn (k : Grid 4) : 0 ≤ frequency k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem lattice :
    Summable (fun k : Grid 4 => ((1+frequency k)^5)⁻¹) := by
  obtain ⟨C,hC,h⟩ := normalized_period_lattice (n:=4) (s:=10) (by norm_num)
  have he : (∑' k : Grid 4, ENNReal.ofReal ((1+frequency k)^(-5:ℝ))) ≤ C := by
    simpa only [Pi.zero_apply, sub_zero, frequency, show (-(10:ℝ)/2) = -5 by norm_num,
      inv_one, one_pow, ENNReal.ofReal_one, one_mul] using h 1 le_rfl (0 : Coordinates 4)
  have hs := ENNReal.summable_toReal (he.trans_lt hC).ne
  refine hs.congr fun k => ?_
  have h₀ : 0 ≤ 1 + frequency k := add_nonneg zero_le_one (freq_nn k)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h₀ _), Real.rpow_neg h₀,
      show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]

variable {f : UnitTorusL2} {F : C(UnitTorus, ℂ)}

private theorem coord_bound
    (hs : ContDiff ℝ ∞ (fun x : Coordinates 4 => F (torusProjection4 1 x)))
    (ha : ⇑f =ᵐ[(volume : Measure UnitTorus)] ⇑F) (m : ℕ) (j : Fin 4) :
    ∃ B : ℝ, ∀ k : Grid 4, ((periodicFrequency 1 k j)^2)^m *
      ‖(torusOperatorFourierBasis 1).repr f k‖ ≤ B := by
  letI : IsFiniteMeasure (periodMeasure4 1) := periodMeasure4_finite zero_lt_one
  let J := smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun x => F (torusProjection4 1 x)) (2*m)
  have hJ : Continuous J := (smoothDirectionalJet_contDiff _ hs _).continuous
  obtain ⟨hK,hμ⟩ := torusSmooth_compactCell (L:=1) zero_lt_one
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hJ.continuousOn
  refine ⟨D * (periodMeasure4 1).real Set.univ, fun k => ?_⟩
  have he : (torusOperatorFourierBasis 1).repr f k =
      ∫ x : UnitTorus, conj (torusOperatorModeFn 1 k x) * F x := by
    rw [torusSmoothBasis_repr]
    exact integral_congr_ae (ha.mono fun _ hx => congrArg (_ * ·) hx)
  have hp := torusSmoothDirectionalJet_spatialCoefficient F hs k j (2*m)
  rw [← he] at hp
  have hn : ‖(Complex.I * (periodicFrequency 1 k j : ℂ)) ^ (2*m) *
      (torusOperatorFourierBasis 1).repr f k‖ ≤ D * (periodMeasure4 1).real Set.univ := by
    rw [← hp]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hμ] with x hx
    have hu : ‖torusOperatorModeFn 1 k (torusProjection4 1 x)‖ = 1 := by
      simpa only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul,
        torusFourierMonomial, ContinuousMap.coe_mk] using monomial_norm k (torusProjection4 1 x)
    rw [norm_mul, Complex.norm_conj, hu, one_mul]
    exact hD _ hx
  rwa [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, pow_mul, sq_abs] at hn

private theorem weighted_bound
    (hs : ContDiff ℝ ∞ (fun x : Coordinates 4 => F (torusProjection4 1 x)))
    (ha : ⇑f =ᵐ[(volume : Measure UnitTorus)] ⇑F) (m : ℕ) :
    ∃ B : ℝ, ∀ k : Grid 4, (1 + frequency k)^m *
      ‖(torusOperatorFourierBasis 1).repr f k‖ ≤ B := by
  choose D hD using coord_bound hs ha m
  obtain ⟨A,hA⟩ := coord_bound hs ha 0 0
  refine ⟨5^m*(|A| + ∑ j, |D j|), fun k => ?_⟩
  let v (j : Fin 4) := (periodicFrequency 1 k j)^2
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) v Finset.univ_nonempty
  have hsum : frequency k ≤ 4*v j := by
    change ∑ i, v i ≤ _
    exact (Finset.sum_le_sum hj).trans_eq (by simp [nsmul_eq_mul])
  have he : 1 + frequency k ≤ 5 * max 1 (v j) := by
    linarith [le_max_left (1:ℝ) (v j),le_max_right (1:ℝ) (v j)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg zero_le_one (freq_nn k)) he m) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (v j) 1 with h|h
  · rw [max_eq_left h, one_pow]
    simpa only [pow_zero] using (hA k).trans
      ((le_abs_self A).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg (D _)))))
  · rw [max_eq_right h]
    exact (hD j k).trans ((le_abs_self _).trans ((Finset.single_le_sum (f:=fun i => |D i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (abs_nonneg _))))

theorem of_representative {G : C(UnitTorus, ℝ)}
    (hs : ContDiff ℝ ∞ (fun x : Coordinates 4 => G (torusProjection4 1 x)))
    (ha : ∀ᵐ x ∂(volume : Measure UnitTorus), f x = (G x : ℂ)) : SmoothReal f := by
  refine ⟨ha.mono (fun x hx => by rw [hx, Complex.ofReal_im]), fun n => ?_⟩
  let T : C(UnitTorus, ℂ) := ⟨fun x => (G x : ℂ), Complex.continuous_ofReal.comp G.continuous⟩
  have hT : ContDiff ℝ ∞ (fun x : Coordinates 4 => T (torusProjection4 1 x)) :=
    Complex.ofRealCLM.contDiff.comp hs
  obtain ⟨B,hB⟩ := weighted_bound (f:=f) hT ha (n+5)
  refine (lattice.mul_left B).of_nonneg_of_le (fun k =>
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (freq_nn k)) _) (norm_nonneg _)) ?_
  intro k
  have hpos : 0 < 1 + frequency k := add_pos_of_pos_of_nonneg zero_lt_one (freq_nn k)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 5)]
  rw [mul_right_comm, ← pow_add]
  exact hB k

/-- Equality of the spectral and physical notions of smooth real test. -/
theorem iff_representative (f : UnitTorusL2) :
    SmoothReal f ↔ ∃ G : C(UnitTorus, ℝ), ContDiff ℝ ∞ (fun x : Coordinates 4 =>
      G (torusProjection4 1 x)) ∧ ∀ᵐ x ∂(volume : Measure UnitTorus), f x = (G x : ℂ) :=
  ⟨exists_representative, fun ⟨_,hs,ha⟩ => of_representative hs ha⟩

end Critical.SmoothReal

