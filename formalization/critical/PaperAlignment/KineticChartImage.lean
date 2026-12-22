import PaperAlignment.KineticChartJet
import FixedMass.RareMarkedChartRestriction

noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
set_option maxHeartbeats 960000
set_option maxRecDepth 3100


open Form (H)
local notation "μ" => (volume : Measure X)

theorem partial_inside (k : RareWeakPDETest) (i : Fin 4) :
    tsupport (partialTest k i).value ⊆ tsupport k.value := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra he
  apply hx
  have hd : fderiv ℝ k.value x = 0 := by
    by_contra hh
    exact he (support_fderiv_subset (𝕜 := ℝ) hh)
  change fderiv ℝ k.value x (Pi.single i 1) = _
  rw [hd];rfl

theorem partial_twice (k : RareWeakPDETest) (i j : Fin 4) (x : X) :
    (partialTest (partialTest k j) i).value x =
      fderiv ℝ (fderiv ℝ k.value) x (Pi.single i 1) (Pi.single j 1) := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : X)).hasFDerivAt.comp x
    (((k.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun T : X →L[ℝ] ℝ => T (Pi.single i 1)) h.fderiv

def image (G : KineticMatrix) (k : RareWeakPDETest) : H :=
  -(∑ i, ∑ j, G i j • (partialTest (partialTest k j) i).asLp)

theorem sum_coe {ι : Type} (s : Finset ι) (f : ι → H) (g : ι → X → ℝ)
    (hf : ∀ i, ⇑(f i) =ᵐ[μ] g i) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j),hf i,ih] with x hx hy hz
    simp only [hx,Pi.add_apply,hy,hz]

theorem test_coe (k : RareWeakPDETest) : ⇑k.asLp =ᵐ[μ] k.value := MemLp.coeFn_toLp _

theorem image_coe (G : KineticMatrix) (k : RareWeakPDETest) :
    ⇑(image G k) =ᵐ[μ] negative G k := by
  let f (i j : Fin 4) := G i j • (partialTest (partialTest k j) i).asLp
  let g (i j : Fin 4) (x : X) := G i j *
    fderiv ℝ (fderiv ℝ k.value) x (Pi.single i 1) (Pi.single j 1)
  have he (i j) : ⇑(f i j) =ᵐ[μ] g i j := by
    filter_upwards [Lp.coeFn_smul (G i j) (partialTest (partialTest k j) i).asLp,
      test_coe (partialTest (partialTest k j) i)] with x hx hy
    simp only [f,g,hx,Pi.smul_apply,hy,partial_twice,smul_eq_mul]
  have hu := sum_coe Finset.univ (fun i => ∑ j, f i j)
    (fun i x => ∑ j, g i j x) (fun i => sum_coe Finset.univ (f i) (g i) (he i))
  refine (Lp.coeFn_neg (∑ i, ∑ j, f i j)).trans ?_
  exact hu.mono fun x hx => congrArg Neg.neg hx

end Critical.Modes.Anisotropic
