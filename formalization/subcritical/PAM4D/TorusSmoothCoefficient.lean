import PAM4D.SmoothDirectionalIntegral
import PAM4D.TorusHeatMultiplier

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

theorem torusSmoothBasis_repr (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr f k =
      ∫ x : PAMTorus L, conj (torusOperatorModeFn L k x) * f x := by
  rw [HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusOperatorMode_coe (L := L) k] with x hx
  rw [hx, RCLike.inner_apply']

theorem torusSmoothMode_continuous (k : Grid 4) : Continuous (torusOperatorModeFn L k) :=
  continuous_const.mul (continuous_finset_prod _ fun j _ => (fourier (k j)).continuous.comp (continuous_apply j))

omit [Fact (0 < L)] in
private theorem torusSmoothProjection_add (x y : Coordinates 4) :
    torusProjection4 L (x + y) = torusProjection4 L x + torusProjection4 L y := by
  funext j
  exact AddCircle.coe_add L (x j) (y j)

omit [Fact (0 < L)] in
private theorem torusSmoothProjection_continuous : Continuous (torusProjection4 L) := by
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' L).comp (continuous_apply j)

private def torusSmoothJetDirection (j : Fin 4) : Coordinates 4 := Pi.single j (1 : ℝ)

private theorem torusSmoothJetPhase (k : Grid 4) (j : Fin 4) (s : ℝ) :
    conj (compactTorusCharacter L k (torusProjection4 L (s • torusSmoothJetDirection j))) =
      Complex.exp ((s : ℂ) * (Complex.I * (periodicFrequency L k j : ℂ))) := by
  rw [compactTorusCharacter_projection, spatialCharacter]
  have he : (∑ i : Fin 4, ((periodicFrequency L k i * (s • torusSmoothJetDirection j) i : ℝ) : ℂ)) =
      ((periodicFrequency L k j * s : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp [torusSmoothJetDirection]
    · intro i _ hij
      simp [torusSmoothJetDirection, Pi.single_eq_of_ne hij]
    · simp
  rw [he, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private theorem torusSmoothTranslate_coeff (F : C(PAMTorus L, ℂ)) (k : Grid 4) (a : PAMTorus L) :
    (∫ x : PAMTorus L, conj (torusOperatorModeFn L k x) * F (x + a)) =
      conj (compactTorusCharacter L k a) * (∫ x : PAMTorus L, conj (torusOperatorModeFn L k x) * F x) := by
  calc
    _ = ∫ x : PAMTorus L, conj (torusOperatorModeFn L k (x - a)) * F x := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x : PAMTorus L => conj (torusOperatorModeFn L k (x - a)) * F x) a)
    _ = _ := by
      simp_rw [torusOperatorModeFn_sub, map_mul, mul_assoc (conj (torusOperatorModeFn L k _)),
        mul_left_comm (conj (torusOperatorModeFn L k _))]
      rw [integral_const_mul]

omit [Fact (0 < L)] in
theorem torusSmooth_compactCell (hL : 0 < L) :
    IsCompact (Icc (0 : Coordinates 4) (fun _ => L)) ∧
      ∀ᵐ x ∂periodMeasure4 L, x ∈ Icc (0 : Coordinates 4) (fun _ => L) := by
  constructor
  · exact isCompact_Icc
  · filter_upwards [ae_restrict_mem (periodCell_measurable (n := 4) hL)] with x hx
    rw [periodCell_eq_pi hL] at hx
    exact ⟨fun i => (hx i (mem_univ i)).1, fun i => (hx i (mem_univ i)).2.le⟩

/-- The order-`n` coordinate derivative of the lifted initial datum has the expected
Fourier coefficient. The proof differentiates Haar translation under the cell integral. -/
theorem torusSmoothDirectionalJet_spatialCoefficient (F : C(PAMTorus L, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 => F (torusProjection4 L x)))
    (k : Grid 4) (j : Fin 4) (n : ℕ) :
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
  have hJ (m : ℕ) : Continuous (fun p : ℝ × Coordinates 4 => W p.2 * J m (p.2 + p.1 • d)) :=
    (hW.comp continuous_snd).mul ((smoothDirectionalJet_contDiff d hF m).continuous.comp
      (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hDA (m : ℕ) (s : ℝ) : HasDerivAt (A m) (A (m + 1) s) s := by
    obtain ⟨hK,hμ⟩ := torusSmooth_compactCell (L := L) (Fact.out : 0 < L)
    exact compactIntegral_hasDerivAt hK hμ (hJ m) (hJ (m + 1)) (fun t x =>
      (smoothDirectionalJet_hasDerivAt d x hF m t).const_mul (W x)) s
  have hA (m : ℕ) (s : ℝ) : A m s = c ^ m * Complex.exp ((s : ℂ) * c) * b := by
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
      have h := hDA m s
      rw [funext ih] at h
      rw [h.unique ht, pow_succ]
      ring
  simpa only [A, W, J, d, torusSmoothJetDirection, b, c, zero_smul, add_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one] using hA n 0

end PAM4D
