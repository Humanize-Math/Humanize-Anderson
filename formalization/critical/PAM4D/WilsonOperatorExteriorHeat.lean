import PAM4D.WilsonJointHeat
import PAM4D.WilsonMovingCumulantHeat

/-!
# Exact exterior heat smoothing for an arbitrary bounded vertex operator
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap

noncomputable section
namespace PAM4D

section Pairing

variable {V X : Type*} [Fintype V] [MeasureSpace X] [SigmaFinite (volume : Measure X)]

def wilsonExteriorPairing : (V → X × X) ≃ᵐ (V × Bool → X) where
  toFun p i := if i.2 then (p i.1).2 else (p i.1).1
  invFun x i := (x (i,false),x (i,true))
  left_inv p := by funext i; rfl
  right_inv x := by funext j; rcases j with ⟨i,b⟩; cases b <;> rfl
  measurable_toFun := by
    apply measurable_pi_lambda
    rintro ⟨i,b⟩
    cases b
    · exact measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_snd.comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_lambda _ fun i ↦
    (measurable_pi_apply (i,false)).prodMk (measurable_pi_apply (i,true))

theorem wilsonExteriorPairing_volume_preserving :
    MeasurePreserving (wilsonExteriorPairing (V := V) (X := X)) := by
  let e := wilsonExteriorPairing (V := V) (X := X)
  refine ⟨e.measurable,?_⟩
  rw [volume_pi]
  refine (Measure.pi_eq (fun s hs ↦ ?_)).symm
  have hPre : e ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun i ↦ s (i,false) ×ˢ s (i,true)) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_prod]
    exact ⟨fun h i ↦ ⟨h (i,false),h (i,true)⟩,fun h ⟨i,b⟩ ↦ by
      cases b
      · exact (h i).1
      · exact (h i).2⟩
  rw [e.map_apply,hPre,Measure.pi_pi]
  change (∏ i : V, ((volume : Measure X).prod volume) (s (i,false) ×ˢ s (i,true))) =
    ∏ j : V × Bool, volume (s j)
  simp_rw [Measure.prod_prod]
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,mul_comm]

end Pairing

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T,ℂ) →L[ℂ] C(T,ℂ)

theorem wilsonExteriorRightProfile_heatTransport {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : T) :
    (∫ y : T, (compactTorusHeat4 L a (x-y):ℂ) • uvArityRightHeatProfile4 hb y) =
      uvArityRightHeatProfile4 (add_pos ha hb) x := by
  let F (y : T) := (compactTorusHeat4 L a (x-y):ℂ) • uvArityRightHeatProfile4 hb y
  have hF : Integrable F :=
    ((Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous ha).comp
      (continuous_const.sub continuous_id))).smul (wilsonEndpointRightHeat_continuous hb)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext z
  change (ContinuousMap.evalCLM ℂ z) (∫ y, F y) = _
  rw [← (ContinuousMap.evalCLM ℂ z).integral_comp_comm hF]
  change (∫ y : T, (compactTorusHeat4 L a (x-y):ℂ) * (compactTorusHeat4 L b (y-z):ℂ)) =
    (compactTorusHeat4 L (a+b) (x-z):ℂ)
  simp_rw [← Complex.ofReal_mul,integral_complex_ofReal,compactTorusHeat4_semigroup L ha hb]

theorem wilsonExteriorLeftProfile_heatTransport {a : ℝ} (ha : 0 < a) (f : C(T,ℂ)) (x : T) :
    (∫ y : T, (compactTorusHeat4 L a (x-y):ℂ) * f y) =
      uvBoundedComplexHeatConvolution L (a:ℂ) ha f x := by
  letI : (volume : Measure T).IsNegInvariant := by
    constructor
    rw [volume_pi]
    exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
      (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq
  rw [uvBoundedComplexHeatConvolution_real_time ha]
  exact (uvConvolution_kernel_form (volume : Measure T) (wilsonEndpointHeatProfile ha)
    (wilsonEndpointHeatProfile_integrable ha) f x).symm

theorem wilsonSmoothedOperatorEndpoint_prod_integral_heat {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (V : Op) (x y : T) :
    let F (s : T × T) :=
      uvBoundedComplexHeatConvolution L (b:ℂ) hb (V (uvArityRightHeatProfile4 hb s.2)) s.1
    (∫ s : T × T, ((compactTorusHeat4 L a (x-s.1):ℂ) * (compactTorusHeat4 L a (y-s.2):ℂ)) * F s
      ∂(volume.prod volume)) =
      uvBoundedComplexHeatConvolution L ((a+b:ℝ):ℂ) (add_pos ha hb)
        (V (uvArityRightHeatProfile4 (add_pos ha hb) y)) x := by
  intro F
  let S := uvBoundedComplexHeatConvolution L (b:ℂ) hb
  let f := uvArityRightHeatProfile4 (L := L) hb
  let h (z w : T) := (compactTorusHeat4 L a (z-w):ℂ)
  have hh (z : T) : Continuous (h z) := Complex.continuous_ofReal.comp
    ((uvCompactTorusHeat4_continuous ha).comp (continuous_const.sub continuous_id))
  have hf : Continuous f := wilsonEndpointRightHeat_continuous hb
  have hC : Continuous (fun p : T × T ↦ (h x p.1 * h y p.2) * F p) :=
    (((hh x).comp continuous_fst).mul ((hh y).comp continuous_snd)).mul
      (continuous_eval.comp (((S.continuous.comp (V.continuous.comp hf)).comp continuous_snd).prodMk continuous_fst))
  change (∫ p : T × T, (h x p.1 * h y p.2) * F p ∂(volume.prod volume)) = _
  rw [integral_prod _ (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hRight (z : T) :
      (∫ w, (h x z * h y w) * F (z,w)) =
        h x z * S (V (uvArityRightHeatProfile4 (add_pos ha hb) y)) z := by
    let E := (ContinuousMap.evalCLM ℂ z).comp (S.comp V)
    have hI : Integrable (fun w ↦ h y w • f w) :=
      ((hh y).smul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = h x z * ∫ w, E (h y w • f w) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun w ↦ by
          simp only [F,E,S,f,map_smul,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,
            smul_eq_mul,mul_assoc]
      _ = _ := by
        rw [E.integral_comp_comm hI]
        change h x z * E (∫ w, (compactTorusHeat4 L a (y-w):ℂ) • uvArityRightHeatProfile4 hb w) = _
        rw [wilsonExteriorRightProfile_heatTransport ha hb]
        rfl
  simp_rw [hRight]
  change (∫ z, (compactTorusHeat4 L a (x-z):ℂ) * (S (V (uvArityRightHeatProfile4 (add_pos ha hb) y)) z)) = _
  rw [wilsonExteriorLeftProfile_heatTransport ha]
  let v := V (uvArityRightHeatProfile4 (add_pos ha hb) y)
  have hSemi := uvComplexHeatConvolution_semigroup L
    (show 0 < (a:ℂ).re from ha) (show 0 < (b:ℂ).re from hb) v
  have hEq := congrFun (congrArg DFunLike.coe hSemi) x
  simpa only [v,S,uvBoundedComplexHeatConvolution,uvComplexHeatConvolution,uvBoundedConvolution,
    LinearMap.mkContinuous_apply,← Complex.ofReal_add] using hEq

end PAM4D
