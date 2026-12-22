import Critical.AlarmScaleFlux
import FixedMass.ProjectedCumulantDuhamel
import FixedMass.CumulantNormTimeIntegral

/-! A fixed observation radius for each insertion in a smooth segment.
There is no loss from repeatedly transporting the left endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 240000


namespace Segment

variable {Z : Type} [MeasurableSpace Z] {n l : ℕ}
    {V D : ℝ → Z → UnitTorusOperator} {a b t : ℝ}

def site (e : Fin n × Bool ≃ Fin (l+1)) (z : Fin l → UnitTorus) : Ends (Fin n) :=
  Fin.cons (α := fun _ => UnitTorus) 0 z ∘ e

theorem site_cont (e : Fin n × Bool ≃ Fin (l+1)) : Continuous (site e) := by
  apply continuous_pi
  intro i
  simp only [site,comp_apply]
  generalize e i = j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact continuous_const
  · exact continuous_apply k

private theorem site_joint (e : Fin n × Bool ≃ Fin (l+1)) (Q : ℝ → Ends (Fin n) → ℂ)
    (hc : Continuous (uncurry Q)) :
    Continuous (uncurry (fun s => Q s ∘ site e)) :=
  hc.comp (continuous_fst.prodMk ((site_cont e).comp continuous_snd))

theorem projected (h : Segment V D a b) (μ : Measure Z) [IsProbabilityMeasure μ]
    (ht : t ∈ Icc a b) (y : ℝ) (e : Fin n × Bool ≃ Fin (l+1)) (p : ℤ) :
    let N (E : (Fin l → UnitTorus) → ℂ) :=
      scaledCumulantNorm p (Real.exp y) (removeCumulantDiagonal (radiusTime y/16) E)
    let F (s : ℝ) := tensor μ (V s) y ∘ site e
    let G (s : ℝ) := generator μ (V s) (D s) y ∘ site e
    IntegrableOn (fun s => N (G s)) (Ioc a t) ∧
      N (F t) ≤ N (F a) + ∫ s in Ioc a t, N (G s) := by
  intro N F G
  let ν : Measure ℝ := volume.restrict (Ioc a t)
  let T := Fin l → UnitTorus
  have hc : Continuous (uncurry G) :=
    site_joint e (fun s => generator μ (V s) (D s) y) (h.cont μ y (n := n))
  have hg : Integrable (uncurry G) (ν.prod volume) := by
    dsimp only [ν]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      ((isCompact_Icc (a := a) (b := t)).prod isCompact_univ)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (le_refl _))
  have hgs (z : T) : Integrable (fun s => G s z) ν :=
    (hc.comp (continuous_id.prodMk (continuous_const (y := z)))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hf : Continuous (F a) := ((h.value.limit a n).cont μ (peeling y)).comp (site_cont e)
  have hi : Integrable (F a) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : T) : F t z = F a z + ∫ s, G s z ∂ν := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (h.evolve μ ht.1 ht.2 y (site e z))
  let κ (z : T) : ℂ := compactDiagonalProfile4 1 (radiusTime y/16) z
  have hk : Integrable κ := (compactDiagonalProfile4_integrable_mass 1 (peeling y)).1.ofReal
  let E (s : ℝ) := removeCumulantDiagonal (radiusTime y/16) (G s)
  have hE : Integrable (uncurry E) (ν.prod volume) := hg.sub (hg.integral_prod_left.mul_prod hk)
  have hF : Integrable (removeCumulantDiagonal (radiusTime y/16) (F a)) :=
    hi.sub (hk.const_mul _)
  have hP := removeCumulantDiagonal_add_integral ν (radiusTime y/16) (F a) (F t) G hi hg hgs he
  exact ⟨integrable_scaledCumulantNorm_param ν (Real.exp_pos y) p E hE,
    scaledCumulantNorm_add_integral_le ν (Real.exp_pos y) p _ _ E hF hE hP⟩

end Segment
end Critical.Shield.Alarm.Mass.Force
