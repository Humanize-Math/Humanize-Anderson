import Critical.AnnulusFreeGradientActive

noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
open Method.Vary.Gauge.Room
local instance annFreeGradEighthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "V" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {u v : V} {x y : UnitTorus} {κ r B : ℝ}

def activeVolume (E : Set UnitTorus) (κ r : ℝ) (x : UnitTorus) :=
  ∫ z in E, Real.exp (-(24*κ)*(dist z x/r)) ∂ν

private theorem weighted_fourth (κ r : ℝ) (x : UnitTorus) (u : V) :
    ∀ᵐ z ∂ν, ‖weightedColumn κ r x u z‖ ^ 4 =
      Real.exp (-(12*κ)*(dist z x/r)) * ‖weightedColumn (2*κ) r x u z‖^4 := by
  filter_upwards [torusMultiplication_coe (radial κ r x) u,
    torusMultiplication_coe (radial (2*κ) r x) u] with z h₁ h₂
  rw [weightedColumn,weightedColumn,h₁,h₂,norm_mul,norm_mul,mul_pow,mul_pow,← mul_assoc]
  simp only [radial,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

theorem ActiveCost.of_eighth {E : Set UnitTorus} {V₀ T : ℝ} (he : MeasurableSet E)
    (hi : Integrable (fun z => ‖weightedColumn (2*κ) r x u z‖^8) ν)
    (ht : (∫ z, ‖weightedColumn (2*κ) r x u z‖^8 ∂ν) ≤ T)
    (hv : activeVolume E κ r x ≤ V₀) :
    ActiveCost E u x κ r (Real.sqrt V₀ * Real.sqrt T) := by
  let f : UnitTorus → ℝ := fun z => Real.exp (-(12*κ)*(dist z x/r))
  let v := weightedColumn (2*κ) r x u
  let g : UnitTorus → ℝ := fun z => ‖v z‖^4
  have hf : Continuous f := by unfold f; fun_prop
  have hf' : MemLp f 2 ((ν).restrict E) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      (((hf.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).restrict)
  have he' : Integrable (fun z => g z ^ 2) ν := by
    simpa only [g,← pow_mul] using hi
  have hg' : MemLp g 2 ((ν).restrict E) :=
    (memLp_two_iff_integrable_sq ((Lp.stronglyMeasurable v).norm.pow 4).aestronglyMeasurable).mpr
      he'.restrict
  have h₀ : (fun z => ‖weightedColumn κ r x u z‖ ^ 4) =ᵐ[(ν).restrict E]
      (fun z => f z * g z) := ae_restrict_of_ae (weighted_fourth κ r x u)
  refine ActiveCost.of_support he ((hf'.integrable_mul hg').congr h₀.symm) ?_
  rw [integral_congr_ae h₀]
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := f) (g := g)
    (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
    (by simpa using hf') (by simpa using hg')
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hs
  have hu : (∫ z in E, f z^2 ∂ν) ≤ V₀ := by
    refine le_trans (le_of_eq ?_) hv
    apply setIntegral_congr_fun he
    intro z _
    dsimp only [f]
    rw [sq,← Real.exp_add]
    ring_nf
  have hg : (∫ z in E, g z^2 ∂ν) ≤ T := by
    refine (setIntegral_le_integral he' (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    simpa only [g,← pow_mul] using ht
  exact hs.trans (mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hg)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Critical.Shield.Spatial.Fourth
