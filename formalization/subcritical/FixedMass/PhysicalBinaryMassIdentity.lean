import FixedMass.PhysicalBinaryCumulant
import FixedMass.PhysicalThirdTree
import FixedMass.PhysicalHeatCumulantContinuous
import PAM4D.TaggedSingletonPhysicalMass
import PAM4D.TaggedUpwardPhysicalMass

/-! The exact full mass of a physical binary daughter product is the
product of the two full daughter masses and the residual heat mass. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
private theorem integral_stationary_unoption_zero_eq_full {I : Type*} [Fintype I]
    (F : (Option I → UnitTorus) → ℂ) (hF : Continuous F)
    (hS : ∀ a x, F (fun j ↦ a+x j) = F x) :
    (∫ x : I → UnitTorus,F (unoptionEndpoints (x,0))) = ∫ z,F z := by
  let X := I → UnitTorus
  let T := UnitTorus
  let e := taggedUnoptionEquiv4 (L := 1) (I := I)
  have he := taggedUnoptionMeasurePreserving4 (L := 1) (I := I)
  have hI : Integrable F := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFI : Integrable (fun z : X × T ↦ F (e z)) ((volume : Measure X).prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hI
  have hSlice (a : T) : (∫ x : X,F (unoptionEndpoints (x,a))) =
      ∫ x : X,F (unoptionEndpoints (x,0)) := by
    let E := MeasurableEquiv.addLeft (fun _ : I ↦ a)
    have hE : MeasurePreserving E (volume : Measure X) volume :=
      volume_preserving_pi (fun _ : I ↦ measurePreserving_add_left volume a)
    have hF' (x : X) : F (unoptionEndpoints (E x,a)) = F (unoptionEndpoints (x,0)) := by
      have hh : unoptionEndpoints (E x,a) = fun j ↦ a+unoptionEndpoints (x,0) j := by
        funext j
        cases j with
        | none =>
          change a = a + 0
          rw [add_zero]
        | some j => rfl
      rw [hh]
      exact hS a _
    have hh := hE.integral_comp' (fun x : X ↦ F (unoptionEndpoints (x,a)))
    change (∫ x : X,F (unoptionEndpoints (E x,a))) = _ at hh
    simpa only [hF'] using hh.symm
  have hVolume : (volume : Measure T) univ = 1 := by rw [torusVolume4]; norm_num
  haveI : IsProbabilityMeasure (volume : Measure T) := ⟨hVolume⟩
  have hh := (he.integral_comp' F).symm.trans (integral_prod (fun z : X × T ↦ F (e z)) hFI)
  change (∫ z,F z) = ∫ x : X,∫ a : T,F (e (x,a)) at hh
  rw [hh,integral_integral_swap hFI]
  change (∫ x : X,F (unoptionEndpoints (x,0))) = ∫ a : T,∫ x : X,F (unoptionEndpoints (x,a))
  simp_rw [hSlice,integral_const,measureReal_univ_eq_one,one_smul]

set_option maxHeartbeats 850000 in
theorem physicalStationaryBinarySource_mass_eq {I J : Type*} [Fintype I] [Fintype J]
    (F : (Option I → UnitTorus) → ℂ) (G : (Option J → UnitTorus) → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (hFS : ∀ a x, F (fun j ↦ a+x j) = F x) (hGS : ∀ a x, G (fun j ↦ a+x j) = G x)
    {m α r : ℝ} (hα : α < 1 / 2) (hr : 0 < r) :
    (∫ z, endpointBinarySource F G (physicalResidualConnector m α (r^2)) z) =
      ((2*r^2*Real.exp (-(m*r^2)) : ℝ) : ℂ) * ((∫ x,F x)*(∫ y,G y)) := by
  rw [show physicalResidualConnector m α (r^2) = taggedMixed22Head4 α r (m : ℂ) from
    funext (physicalResidualConnector_eq_tagged m α r)]
  rw [taggedEndpointBinarySource4_short_mass F G hF hG hFS hGS hα hr (m : ℂ),
    integral_stationary_unoption_zero_eq_full F hF hFS,integral_stationary_unoption_zero_eq_full G hG hGS]
  simp only [one_pow,one_smul,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]
  ring

end FixedMass

