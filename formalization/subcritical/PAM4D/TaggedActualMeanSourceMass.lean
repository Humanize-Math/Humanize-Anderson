import PAM4D.TaggedActualMeanUpward
import PAM4D.TaggedUpwardPhysicalMass
import PAM4D.WilsonLocalMeanDecomposition

/-! Exact anchored mean source contractions. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

/-- In the single-slot upward source the two contracted endpoints
sit in coordinates 1 and 2; coordinates 0 and 3 survive. -/
def taggedMeanUpwardOrder4 : Fin 4 ≃ Option (Option (Fin 1 × Bool)) where
  toFun := ![some (some (0,false)),some none,none,some (some (0,true))]
  invFun v := v.elim 2 (fun p => p.elim 1 (fun j => if j.2 then 3 else 0))
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro (_ | _ | ⟨i,b⟩)
    · rfl
    · rfl
    · have h : i = 0 := Subsingleton.elim _ _
      subst i
      cases b <;> rfl

set_option maxHeartbeats 850000 in
/-- The mean upward source has the genuine Haar normalized covariance
zero mode with its actual contracted ports in positions 0 and 1
after removing the anchor. -/
theorem taggedEndpointUpwardSource4_short_mean {δ r : ℝ} (hδ : δ < 1 / 2) (hr : 0 < r)
    (m : ℂ) (F : (Option (Option (Fin 1 × Bool)) → T) → ℂ) (hF : Continuous F)
    (hS : ∀ a z, F (fun i => a+z i) = F z) :
    ((r^2/L^4 : ℝ) • ∫ z, endpointUpwardSource F (taggedMixed22Head4 δ r m) z) =
      taggedActualMeanUpwardMass4 δ r m (wilsonEndpointRelativeProfile taggedMeanUpwardOrder4 F) := by
  let θ := (1-2*δ)*r^2
  have hθ : 0 < θ := mul_pos (by linarith) (sq_pos_of_pos hr)
  let H := taggedMixed22Head4 (L := L) δ r m
  have hH : Continuous H :=
    continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  let K (z : Option (Option (Fin 1×Bool)) → T) := H (z (some none)-z none)*F z
  have hPort : Continuous (fun z : Option (Option (Fin 1 × Bool)) → T => z (some none)-z none) :=
    (continuous_apply (some none)).sub (continuous_apply none)
  have hK : Continuous K := (hH.comp hPort).mul hF
  have hKS (a : T) (z : Option (Option (Fin 1×Bool)) → T) : K (fun j => a+z j) = K z := by
    unfold K
    rw [add_sub_add_left_eq_sub,hS]
  have h := taggedEndpointUpwardSource4_integral F H hF hH
  change (∫ z, endpointUpwardSource F H z) = ∫ z, K z at h
  rw [h,← wilsonEndpointRelativeMass_eq_global taggedMeanUpwardOrder4 K hK hKS,smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ (Fact.out : 0 < L).ne')]
  rfl

set_option maxHeartbeats 850000 in
/-- Decompose the true Haar-normalized upward mean source into its
diagonal scalar term and the tested physical mean complement. -/
theorem taggedEndpointUpwardSource4_short_mean_split {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2) (hr : 0 < r)
    (m : ℂ) (F : (Option (Option (Fin 1 × Bool)) → T) → ℂ) (hF : Continuous F)
    (hS : ∀ a z, F (fun i => a+z i) = F z) :
    let f := wilsonEndpointRelativeProfile taggedMeanUpwardOrder4 F
    let b := ∫ z, f z
    ((r^2/L^4 : ℝ) • ∫ z, endpointUpwardSource F (taggedMixed22Head4 δ r m) z) =
      (Complex.exp (-m*(r^2:ℝ))*(taggedHeatJ L (r^2):ℂ))*b +
        taggedActualMeanUpwardMass4 δ r m (wilsonRelativeZeroMass (δ*r^2) f) := by
  intro f b
  rw [taggedEndpointUpwardSource4_short_mean hδh hr m F hF hS,
    ← taggedActualMeanUpwardMass4_diagonal hδ hδh hr m b]
  let θ := (1-2*δ)*r^2
  let τ := δ*r^2
  have hθ : 0 < θ := mul_pos (by linarith) (sq_pos_of_pos hr)
  have hτ : 0 < τ := mul_pos hδ (sq_pos_of_pos hr)
  let H := taggedMixed22Head4 (L := L) δ r m
  let G := taggedCovarianceDiagonalDensity4 (L := L) δ r b
  let χ (z : Fin 3 → T) := H (z 0-z 1)
  have hH : Continuous H :=
    continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hχ : Continuous χ := hH.comp ((continuous_apply _).sub (continuous_apply _))
  have hf : Continuous f := wilsonEndpointRelativeProfile_continuous taggedMeanUpwardOrder4 hF
  have hG : Continuous G := continuous_const.mul (Complex.continuous_ofReal.comp
    (wilsonCompactDiagonalProfile4_continuous hτ))
  have hI {q : (Fin 3 → T) → ℂ} (hq : Continuous q) : Integrable q :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (r^2:ℝ) • (∫ z, χ z*f z) = (r^2:ℝ) • (∫ z, χ z*G z) +
    (r^2:ℝ) • (∫ z, χ z*(f z-G z))
  rw [← smul_add,← integral_add (hI (hχ.mul hG)) (hI (hχ.mul (hf.sub hG)))]
  apply congrArg ((r^2:ℝ) • ·)
  exact integral_congr_ae (.of_forall fun z => by ring)

/-- The two singleton daughters contribute precisely the product of
their normalized masses with massive coefficient 2 exp(-m r²). -/
theorem taggedEndpointBinarySource4_short_normalized_mean {I J : Type*} [Fintype I] [Fintype J]
    {δ r : ℝ} (hδ : δ < 1/2) (hr : 0 < r) (m : ℂ)
    (F : (Option I → T) → ℂ) (G : (Option J → T) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hFS : ∀ a z, F (fun j => a+z j) = F z) (hGS : ∀ a z, G (fun j => a+z j) = G z) :
    ((r^2/L^4:ℝ) • ∫ z, endpointBinarySource F G (taggedMixed22Head4 δ r m) z) =
      (2*Complex.exp (-m*(r^2:ℝ))) *
        (((r^2:ℝ) • ∫ a : I → T, F (unoptionEndpoints (a,0))) *
          ((r^2:ℝ) • ∫ b : J → T, G (unoptionEndpoints (b,0)))) := by
  rw [taggedEndpointBinarySource4_short_mass F G hF hG hFS hGS hδ hr m,smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ (Fact.out : 0 < L).ne')]
  push_cast
  simp only [Complex.real_smul]
  push_cast
  ring

end PAM4D
