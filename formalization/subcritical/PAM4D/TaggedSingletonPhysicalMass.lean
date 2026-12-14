import PAM4D.EndpointAnchoredSources
import PAM4D.TaggedUpwardSmoothing

/-!
# Exact projection of full stationary singleton sources
-/

open Function MeasureTheory
open scoped BigOperators

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

local notation "T" => PAMTorus L

theorem taggedStationaryFiberMass4 {I : Type*} [Fintype I] (F : (Option I → T) → ℂ)
    (hF : ∀ a z, F (fun j => a + z j) = F z) (η : T) :
    (∫ a : I → T, F (unoptionEndpoints (a,η))) = ∫ a : I → T, F (unoptionEndpoints (a,0)) := by
  let e : (I → T) ≃ᵐ (I → T) := MeasurableEquiv.addLeft (fun _ => η)
  have hMP : MeasurePreserving e volume volume :=
    volume_preserving_pi fun j => measurePreserving_add_left volume (η : (fun _ : I => T) j)
  rw [← hMP.integral_comp' (fun a : I → T => F (unoptionEndpoints (a,η)))]
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  have he : unoptionEndpoints (e a,η) = fun j => η + unoptionEndpoints (a,0) j := by
    funext j
    cases j with
    | none => exact (add_zero η).symm
    | some j => rfl
  change F (unoptionEndpoints (e a,η)) = _
  rw [he,hF]

/-- Full endpoint integration of the actual stationary binary
contraction removes exactly one Haar translation volume. Each daughter
may have an arbitrary finite family of surviving endpoints. -/
theorem taggedEndpointBinarySource4_integral {I J : Type*} [Fintype I] [Fintype J]
    (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ) (H : T → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hFS : ∀ a z, F (fun j => a + z j) = F z) (hGS : ∀ a z, G (fun j => a + z j) = G z) :
    (∫ z, endpointBinarySource F G H z) = (L^4 : ℝ) •
      ((∫ a : I → T, F (unoptionEndpoints (a,0))) * (∫ p : T, H p) *
        (∫ b : J → T, G (unoptionEndpoints (b,0)))) := by
  let A := (I → T) × (J → T)
  let B := T × T
  let μ : Measure A := (volume : Measure (I → T)).prod volume
  let ν : Measure B := (volume : Measure T).prod volume
  let W (a : A) (p : B) := F (unoptionEndpoints (a.1,p.1)) * H (p.1-p.2) * G (unoptionEndpoints (a.2,p.2))
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => T)).symm
  have he : MeasurePreserving e μ volume :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J => (volume : Measure T))
  have hJoin (a : A) : e a = Sum.elim a.1 a.2 := rfl
  letI : OpensMeasurableSpace (I → T) := inferInstanceAs (OpensMeasurableSpace (I → PAMTorus L))
  letI : OpensMeasurableSpace (J → T) := inferInstanceAs (OpensMeasurableSpace (J → PAMTorus L))
  letI : SecondCountableTopology (I → T) := inferInstanceAs (SecondCountableTopology (I → PAMTorus L))
  letI : SecondCountableTopology (J → T) := inferInstanceAs (SecondCountableTopology (J → PAMTorus L))
  letI : OpensMeasurableSpace A := inferInstanceAs (OpensMeasurableSpace ((I → T) × (J → T)))
  letI : OpensMeasurableSpace B := inferInstanceAs (OpensMeasurableSpace (T × T))
  letI : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology ((I → T) × (J → T)))
  letI : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology (T × T))
  have hW : Continuous (uncurry W) := by
    change Continuous (fun z : A × B => W z.1 z.2)
    exact ((hF.comp (continuous_unoptionEndpoints.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)))).mul (hH.comp ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)))).mul (hG.comp (continuous_unoptionEndpoints.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
  have hI : Integrable (uncurry W) (μ.prod ν) :=
    hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hExterior (p : B) : (∫ a : A, W a p ∂μ) =
      H (p.1-p.2) * ((∫ a : I → T, F (unoptionEndpoints (a,0))) *
        (∫ b : J → T, G (unoptionEndpoints (b,0)))) := by
    change (∫ a : A, F (unoptionEndpoints (a.1,p.1)) * H (p.1-p.2) *
      G (unoptionEndpoints (a.2,p.2)) ∂μ) = _
    simp_rw [mul_comm _ (H (p.1-p.2)), mul_assoc, integral_const_mul]
    change H (p.1-p.2) * (∫ a : (I → T) × (J → T),
      F (unoptionEndpoints (a.1,p.1)) * G (unoptionEndpoints (a.2,p.2)) ∂(volume.prod volume)) = _
    rw [← taggedStationaryFiberMass4 F hFS p.1, ← taggedStationaryFiberMass4 G hGS p.2]
    exact congrArg (H (p.1-p.2) * ·) (integral_prod_mul
      (fun a : I → T => F (unoptionEndpoints (a,p.1))) (fun b : J → T => G (unoptionEndpoints (b,p.2))))
  have hRow (b : T) : (∫ a : T, H (a-b)) = ∫ a : T, H a := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self H (-b)
  have hHpair : Integrable (fun p : B => H (p.1-p.2)) ν :=
    (hH.comp (continuous_fst.sub continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ a : A, endpointBinarySource F G H (e a) ∂μ := (he.integral_comp' _).symm
    _ = ∫ a : A, ∫ p : B, W a p ∂ν ∂μ := by
      apply integral_congr_ae
      refine .of_forall fun a => ?_
      change endpointBinarySource F G H (e a) = _
      rw [hJoin]
      rfl
    _ = ∫ p : B, ∫ a : A, W a p ∂μ ∂ν := integral_integral_swap hI
    _ = _ := by
      simp_rw [hExterior, integral_mul_const]
      rw [integral_prod_symm _ hHpair]
      simp_rw [hRow]
      rw [integral_const, Measure.real, torusVolume4 L, ENNReal.toReal_ofReal (by positivity)]
      simp only [Algebra.smul_def]
      ring

/-- In the short-clock singleton term the shortened connector has the
same mass as the unshortened heat. The actual covariance daughter has
three free displacements and the mean daughter has one. -/
theorem taggedEndpointBinarySource4_short_mass {I J : Type*} [Fintype I] [Fintype J]
    (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (hFS : ∀ a z, F (fun j => a + z j) = F z) (hGS : ∀ a z, G (fun j => a + z j) = G z)
    {δ r : ℝ} (hδ : δ < 1 / 2) (hr : 0 < r) (m : ℂ) :
    (∫ z, endpointBinarySource F G (taggedMixed22Head4 δ r m) z) = (L^4 : ℝ) •
      (((2*r^2 : ℝ) * Complex.exp (-m * (r^2 : ℝ))) *
        ((∫ a : I → T, F (unoptionEndpoints (a,0))) *
          (∫ b : J → T, G (unoptionEndpoints (b,0))))) := by
  let c : ℂ := (2*r^2 : ℝ) * Complex.exp (-m * (r^2 : ℝ))
  let θ := (1-2*δ)*r^2
  have hθ : 0 < θ := by dsimp [θ]; exact mul_pos (by linarith) (by positivity)
  have hH : Continuous (taggedMixed22Head4 (L := L) δ r m) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hMass : (∫ d, taggedMixed22Head4 (L := L) δ r m d) = c := by
    change (∫ d : T, c * (compactTorusHeat4 L θ d : ℂ)) = c
    rw [integral_const_mul, integral_complex_ofReal, compactTorusHeat4_mass L hθ, Complex.ofReal_one, mul_one]
  rw [taggedEndpointBinarySource4_integral F G _ hF hG hH hFS hGS, hMass]
  congr 1
  ring

end PAM4D
