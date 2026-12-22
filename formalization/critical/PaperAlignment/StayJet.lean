import PaperAlignment.SmoothEquivalence

/-! Finite-order variant of PAM4D.TorusSmoothCoefficient. No derivative
past order 16 is used. Absolute Fourier summability is required only with
three powers of 1 + |k|², leaving five powers for the lattice sum. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace FixedMass ComplexConjugate
set_option maxHeartbeats 850000

namespace PAM4D
open private torusSmoothJetDirection torusSmoothJetPhase torusSmoothProjection_continuous
  torusSmoothTranslate_coeff torusSmoothProjection_add from PAM4D.TorusSmoothCoefficient

theorem finite_jet (d : Coordinates 4) {f : Coordinates 4 → ℂ}
    (hf : ContDiff ℝ 16 f) (m r : ℕ) (hm : m + r ≤ 16) :
    ContDiff ℝ r (smoothDirectionalJet d f m) := by
  induction m generalizing r with
  | zero =>
    exact hf.of_le (by exact_mod_cast (show r ≤ 16 by omega))
  | succ m ih =>
    have h := ih (r+1) (by omega)
    exact (h.fderiv_right (m:=r) (by simp)).clm_apply contDiff_const

private theorem finite_jet_deriv (d x : Coordinates 4) {f : Coordinates 4 → ℂ}
    (hf : ContDiff ℝ 16 f) (m : ℕ) (hm : m+1 ≤ 16) (s : ℝ) :
    HasDerivAt (fun t : ℝ => smoothDirectionalJet d f m (x + t • d))
      (smoothDirectionalJet d f (m+1) (x + s • d)) s := by
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d s := by
    simpa only [one_smul] using ((hasDerivAt_id s).smul_const d).const_add x
  exact ((finite_jet d hf m 1 hm).differentiable (by simp)
    (x + s • d)).hasFDerivAt.comp_hasDerivAt s hline

variable {L : ℝ} [Fact (0 < L)]
theorem finiteJet_coefficient (F : C(PAMTorus L, ℂ))
    (hF : ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 L x)))
    (k : Grid 4) (j : Fin 4) (n : ℕ) (hn : n ≤ 16) :
    (∫ x, conj (torusOperatorModeFn L k (torusProjection4 L x)) *
      smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun y => F (torusProjection4 L y)) n x ∂periodMeasure4 L) =
    (Complex.I * (periodicFrequency L k j : ℂ)) ^ n *
      (∫ x : PAMTorus L, conj (torusOperatorModeFn L k x) * F x) := by
  let d : Coordinates 4 := torusSmoothJetDirection j
  let c : ℂ := Complex.I * (periodicFrequency L k j : ℂ)
  let W (x : Coordinates 4) : ℂ := conj (torusOperatorModeFn L k (torusProjection4 L x))
  let J := smoothDirectionalJet d (fun x => F (torusProjection4 L x))
  let A (m : ℕ) (s : ℝ) : ℂ := ∫ x, W x * J m (x + s • d) ∂periodMeasure4 L
  let b : ℂ := ∫ x : PAMTorus L, conj (torusOperatorModeFn L k x) * F x
  letI : IsFiniteMeasure (periodMeasure4 L) := periodMeasure4_finite (Fact.out : 0 < L)
  have hW : Continuous W := Complex.continuous_conj.comp ((torusSmoothMode_continuous k).comp torusSmoothProjection_continuous)
  have hJ (m : ℕ) (hm : m ≤ 16) : Continuous (fun p : ℝ × Coordinates 4 => W p.2 * J m (p.2 + p.1 • d)) :=
    (hW.comp continuous_snd).mul ((finite_jet d hF m 0 (by omega)).continuous.comp
      (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hDA (m : ℕ) (hm : m+1 ≤ 16) (s : ℝ) : HasDerivAt (A m) (A (m + 1) s) s := by
    obtain ⟨hK,hμ⟩ := torusSmooth_compactCell (L := L) (Fact.out : 0 < L)
    exact compactIntegral_hasDerivAt hK hμ (hJ m (by omega)) (hJ (m + 1) hm) (fun t x =>
      (finite_jet_deriv d x hF m hm t).const_mul (W x)) s
  have hA (m : ℕ) (hm : m ≤ 16) (s : ℝ) : A m s = c ^ m * Complex.exp ((s : ℂ) * c) * b := by
    induction m generalizing s with
    | zero =>
      let a := torusProjection4 L (s • d)
      have hp := torusProjection4_measurePreserving L
      have hm : Continuous (fun x : PAMTorus L => conj (torusOperatorModeFn L k x) * F (x + a)) :=
        (Complex.continuous_conj.comp (torusSmoothMode_continuous k)).mul
          (F.continuous.comp (continuous_id.add continuous_const))
      have he : A 0 s = ∫ x : PAMTorus L, conj (torusOperatorModeFn L k x) * F (x + a) := by
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
        unfold A W
        simp only [J, smoothDirectionalJet, torusSmoothProjection_add]
        rfl
      rw [he, torusSmoothTranslate_coeff]
      change _ * b = _
      rw [torusSmoothJetPhase, pow_zero, one_mul]
    | succ m ih =>
      have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c))
          (Complex.exp ((s : ℂ) * c) * c) s := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c).cexp
      have ht := ((hd.const_mul (c ^ m)).mul_const b)
      have h := hDA m hm s
      rw [funext (ih (by omega))] at h
      rw [h.unique ht, pow_succ]
      ring
  simpa only [A, W, J, d, torusSmoothJetDirection, b, c, zero_smul, add_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one] using hA n hn 0
end PAM4D

namespace Critical
open PAM4D FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Finite-order spectral condition sufficient for the outer corrector
and the high-frequency tail in the first contact argument. -/
def StayProbe (f : UnitTorusL2) : Prop :=
  (∀ᵐ z ∂(volume : Measure UnitTorus), (f z).im = 0) ∧
  Summable fun k : Grid 4 =>
    (1+frequency k)^3 * ‖(torusOperatorFourierBasis 1).repr f k‖

namespace StayProbe
open private SmoothReal.lattice SmoothReal.freq_nn from PaperAlignment.SmoothEquivalence

variable {f : UnitTorusL2} {F : C(UnitTorus, ℂ)}

private theorem coord_bound
    (hs : ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)))
    (ha : ⇑f =ᵐ[(volume : Measure UnitTorus)] ⇑F) (m : ℕ) (hm : 2*m ≤ 16) (j : Fin 4) :
    ∃ B : ℝ, ∀ k : Grid 4, ((periodicFrequency 1 k j)^2)^m *
      ‖(torusOperatorFourierBasis 1).repr f k‖ ≤ B := by
  letI : IsFiniteMeasure (periodMeasure4 1) := periodMeasure4_finite zero_lt_one
  let J := smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun x => F (torusProjection4 1 x)) (2*m)
  have hJ : Continuous J := (finite_jet _ hs (2*m) 0 (by omega)).continuous
  obtain ⟨hK,hμ⟩ := torusSmooth_compactCell (L:=1) zero_lt_one
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hJ.continuousOn
  refine ⟨D * (periodMeasure4 1).real Set.univ, fun k => ?_⟩
  have he : (torusOperatorFourierBasis 1).repr f k =
      ∫ x : UnitTorus, conj (torusOperatorModeFn 1 k x) * F x := by
    rw [torusSmoothBasis_repr]
    exact integral_congr_ae (ha.mono fun _ hx => congrArg (_ * ·) hx)
  have hp := finiteJet_coefficient F hs k j (2*m) hm
  rw [← he] at hp
  have hn : ‖(Complex.I * (periodicFrequency 1 k j : ℂ)) ^ (2*m) *
      (torusOperatorFourierBasis 1).repr f k‖ ≤ D * (periodMeasure4 1).real Set.univ := by
    rw [← hp]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hμ] with x hx
    have hu : ‖torusOperatorModeFn 1 k (torusProjection4 1 x)‖ = 1 := by
      simpa only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul,
        torusFourierMonomial, ContinuousMap.coe_mk] using SmoothReal.monomial_norm k (torusProjection4 1 x)
    rw [norm_mul, Complex.norm_conj, hu, one_mul]
    exact hD _ hx
  rwa [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, pow_mul, sq_abs] at hn

private theorem weighted_bound
    (hs : ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)))
    (ha : ⇑f =ᵐ[(volume : Measure UnitTorus)] ⇑F) (m : ℕ) (hm : 2*m ≤ 16) :
    ∃ B : ℝ, ∀ k : Grid 4, (1 + frequency k)^m *
      ‖(torusOperatorFourierBasis 1).repr f k‖ ≤ B := by
  choose D hD using coord_bound hs ha m hm
  obtain ⟨A,hA⟩ := coord_bound hs ha 0 (by norm_num) 0
  refine ⟨5^m*(|A| + ∑ j, |D j|), fun k => ?_⟩
  let v (j : Fin 4) := (periodicFrequency 1 k j)^2
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) v Finset.univ_nonempty
  have hsum : frequency k ≤ 4*v j := by
    change ∑ i, v i ≤ _
    exact (Finset.sum_le_sum hj).trans_eq (by simp [nsmul_eq_mul])
  have he : 1 + frequency k ≤ 5 * max 1 (v j) := by
    linarith [le_max_left (1:ℝ) (v j),le_max_right (1:ℝ) (v j)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg zero_le_one (SmoothReal.freq_nn k)) he m) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (v j) 1 with h|h
  · rw [max_eq_left h, one_pow]
    simpa only [pow_zero] using (hA k).trans
      ((le_abs_self A).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg (D _)))))
  · rw [max_eq_right h]
    exact (hD j k).trans ((le_abs_self _).trans ((Finset.single_le_sum (f:=fun i => |D i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (abs_nonneg _))))


theorem of_C16 {G : C(UnitTorus, ℝ)}
    (hs : ContDiff ℝ 16 (fun x : Coordinates 4 => G (torusProjection4 1 x)))
    (ha : ∀ᵐ x ∂(volume : Measure UnitTorus), f x = (G x : ℂ)) : StayProbe f := by
  refine ⟨ha.mono (fun x hx => by rw [hx, Complex.ofReal_im]), ?_⟩
  let T : C(UnitTorus, ℂ) := ⟨fun x => (G x : ℂ), Complex.continuous_ofReal.comp G.continuous⟩
  have hT : ContDiff ℝ 16 (fun x : Coordinates 4 => T (torusProjection4 1 x)) :=
    Complex.ofRealCLM.contDiff.comp hs
  obtain ⟨B,hB⟩ := weighted_bound (f:=f) hT ha 8 (by decide)
  refine (SmoothReal.lattice.mul_left B).of_nonneg_of_le (fun k =>
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (SmoothReal.freq_nn k)) _) (norm_nonneg _)) ?_
  intro k
  have hpos : 0 < 1 + frequency k := add_pos_of_pos_of_nonneg zero_lt_one (SmoothReal.freq_nn k)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 5), mul_right_comm, ← pow_add]
  exact hB k

end StayProbe
end Critical

