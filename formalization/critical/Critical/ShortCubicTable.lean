import Critical.ShortCubicSix

/-! Continuity and differentiation of the six placements, with a
fixed smoothing time for the test legs. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 155000


local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}



variable {A : Type} [TopologicalSpace A]

theorem tip_cont (x : ℝ) (q : Fin 3) (b : Bool) (S : Finset (Fin 3)) :
    Continuous (fun p => tip x p q b S) := by
  refine (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℂ).continuous.comp ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc (i : Fin 3 × Bool) : Continuous (fun u : Vertices × UnitTorus =>
      wick x (u.1 i) u.2) :=
    by
      have hh : Continuous (fun u : Vertices × UnitTorus => u.1 i - u.2) := by fun_prop
      exact Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous (peeling x)).comp hh)
  exact (hc (q,b)).mul (continuous_finset_prod S fun j _ => (hc (j,false)).mul (hc (j,true)))

theorem table_cont {X : A → UnitTorusOperator} {p : A → Vertices}
    (hX : Continuous X) (hp : Continuous p) (x : ℝ) :
    Continuous (fun u => table (X u) x (p u)) := by
  have h (q i j : Fin 3) : Continuous (fun u => branch (X u) x (p u) q i j) :=
    ((tip_cont x q false {i}).comp hp).inner (hX.clm_apply ((tip_cont x q true {j}).comp hp))
  exact (((((h 0 1 2).add (h 0 2 1)).add (h 1 0 2)).add (h 1 2 0)).add (h 2 0 1)).add (h 2 1 0)

def output (a : RealAxis.HeatSymbol) (x t : ℝ) (p : Vertices) :=
  table (Mass.green a (radiusTime t)) x p

def flow (a : RealAxis.HeatSymbol) (x t : ℝ) (p : Vertices) :=
  table (connector a t) x p

theorem output_cont (a : RealAxis.HeatSymbol) (x : ℝ) : Continuous (uncurry (output a x)) :=
  table_cont ((continuous_iff_continuousAt.mpr fun t =>
    (deriv_green a t).continuousAt).comp continuous_fst) continuous_snd x

theorem flow_cont (a : RealAxis.HeatSymbol) (x : ℝ) : Continuous (uncurry (flow a x)) :=
  table_cont ((continuous_connector a).comp continuous_fst) continuous_snd x

theorem output_deriv (a : RealAxis.HeatSymbol) (x t : ℝ) (p : Vertices) :
    HasDerivAt (fun u => output a x u p) (flow a x t p) t := by
  have h (q i j : Fin 3) :
      HasDerivAt (fun u => branch (Mass.green a (radiusTime u)) x p q i j)
        (branch (connector a t) x p q i j) t := by
    let l := tip x p q false {i}
    let r := tip x p q true {j}
    have hd := ((ContinuousLinearMap.apply ℂ UnitTorusL2 r).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (deriv_green a t)
    exact ((innerSL ℂ l).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  exact (((((h 0 1 2).add (h 0 2 1)).add (h 1 0 2)).add (h 1 2 0)).add (h 2 0 1)).add (h 2 1 0)

theorem six_integral {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    (F : Fin 3 → Fin 3 → Fin 3 → Y → ℂ) (hi : ∀ q i j, Integrable (F q i j) ν) :
    (∫ y, six (fun q i j => F q i j y) ∂ν) = six (fun q i j => ∫ y, F q i j y ∂ν) := by
  let h₁ := (hi 0 1 2).add (hi 0 2 1)
  let h₂ := h₁.add (hi 1 0 2)
  let h₃ := h₂.add (hi 1 2 0)
  let h₄ := h₃.add (hi 2 0 1)
  change (∫ y, (F 0 1 2 + F 0 2 1 + F 1 0 2 + F 1 2 0 + F 2 0 1 + F 2 1 0) y ∂ν) = _
  rw [integral_add' h₄ (hi 2 1 0),integral_add' h₃ (hi 2 0 1),
    integral_add' h₂ (hi 1 2 0),integral_add' h₁ (hi 1 0 2),integral_add' (hi 0 1 2) (hi 0 2 1)]
  rfl

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
