import PaperAlignment.VaryEndpointDyadic
import PaperAlignment.VaryEndpointShadow

/-! Quadratic non-Gaussianity from one chosen record per dyadic length.
The law to be tested may be a cluster law, with no prescribed rate
of approach by the terminal laws. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory Modes Readout Shield Shield.Method ShortTest
open scoped FixedMass
local instance endpointShortWitnessFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000



variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {α : ℝ} {ν : Law} {z : ℕ → Record.Box}

/-- An array of dyadic records as a chart. Only the recorded tests
are read from this object. It does not assert a comparison of paths. -/
def dyadicArray (α : ℝ) (z : ℕ → Record.Box) : Chart where
  L := 2
  hL := by norm_num
  M _ := 0
  plan _ := ⟨0,fun _ _ => 0,(0,0),0⟩
  record _ _ := z
  valid _ _ _ := True
  rate := α
  massRate := α
  η := 1/2

open Method.Vary.MatrixStart

theorem dyadic_nonGaussian
    (ha : 0 < α) (h : (dyadicArray α z).ExpansionTests φ (Seed.copy W 0) 0)
    (hν : ∀ᶠ j in atTop, dist (lawHomeo.symm ν) (coarse φ W j (z j)) ≤ Real.exp (-(α/2)*scale j)) :
    NonGaussian testLaw ν := by
  let V := Seed.copy W 0
  let q := dyadicArray α z
  let S := scheme (q.model φ V) φ V 0
  have ht := h.localTests.heat.short.physical.screened.recorded.experiments.trials
  have hm := trials_to_modified lawHomeo S ht
  have he : ∀ᶠ j in atTop, S.error j ≤ 1 * Real.exp (-(α/2)*scale j) :=
    .of_forall fun _ => le_of_eq (one_mul _).symm
  have htest := S.test_of_moments lawHomeo ScaledLP.BL (half_pos ha) he hm
  obtain ⟨i,hi⟩ := Cutoff.exists_sequence 0
  obtain ⟨j,hj,B,t,d,e,_,hed,_,hLip,hneg⟩ :=
    (hν.and (htest i (fun _ => 0) 0 hi tendsto_const_nhds)).exists
  obtain ⟨n,f,hf,hval⟩ := hneg.exists
  let w := S.coarse j (S.data (i n) 0 j)
  have heq : w = coarse φ W j (z j) := by
    change lawHomeo.symm (((z j).point j 2 (by norm_num)).law φ (Seed.copy W 0)) = _
    rw [copied_law]; rfl
  rw [← heq] at hj
  obtain ⟨h₁,h₂⟩ := hLip f hf _ _ hj
  let T := fun f : Test => testLaw f ∘ lawHomeo
  have hw : NonGaussian T (lawHomeo.symm ν) := by
    refine ⟨f,not_gaussian_of_witness_neg (t := t) ?_⟩
    exact witness_neg_of_close (fun s => norm_charFun_le_one (μ := (T f w : Measure ℝ)) s)
      (fun s => norm_charFun_le_one (μ := (T f (lawHomeo.symm ν) : Measure ℝ)) s)
      hval h₁ h₂ hed
  simpa only [NonGaussian,T,Function.comp_apply,Homeomorph.apply_symm_apply] using hw

end Critical.Trajectory.Chart
