import Critical.ShortCubicDot

/-! The differentiated third cumulant after removal of its moving
principal part. Differentiating the squared charge is included. -/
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

open PairHeat

variable {x y d u v t : ℝ} {n : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator}


variable {U W : Ω → UnitTorusOperator}

def delta (μ : Measure Ω) (U : Ω → UnitTorusOperator) (z : Record.Box) (y t : ℝ)
    (p : Vertices) : ℂ :=
  tensor μ U y p - (scalar μ U)^2 * output (HeatVectors.a z) y t p

def deltaDot (μ : Measure Ω) (U W : Ω → UnitTorusOperator) (z : Record.Box) (y t : ℝ)
    (p : Vertices) : ℂ :=
  generator μ U W y p - ((scalar μ U)^2 * flow (HeatVectors.a z) y t p +
    2*scalar μ U*scalarDot μ U W * output (HeatVectors.a z) y t p)

theorem delta_cont (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Windowed V)
    (z : Record.Box) (y : ℝ) :
    Continuous (uncurry (fun r => delta μ (V r) z y r)) := by
  have hc : Continuous (uncurry (fun r => tensor (I := Fin 3) μ (V r) y)) :=
    Windowed.joint (U := fun r _ => V r) μ (fun _ => h) y
  have he := ((scalar_cont μ h).pow 2).comp (continuous_fst (Y := Vertices))
  exact hc.sub (he.mul (output_cont _ _))

theorem deltaDot_cont (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Segment V D u v)
    (z : Record.Box) (y : ℝ) :
    Continuous (uncurry (fun r => deltaDot μ (V r) (D r) z y r)) := by
  have hc := (scalar_cont μ h.value).comp (continuous_fst (Y := Vertices))
  have hd := (scalarDot_cont μ h).comp (continuous_fst (Y := Vertices))
  exact (h.cont (n := 3) μ y).sub (((hc.pow 2).mul (flow_cont _ _)).add
    (((continuous_const.mul hc).mul hd).mul (output_cont _ _)))

theorem delta_deriv (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Segment V D u v)
    (z : Record.Box) (y : ℝ) (ht : t ∈ Ioo u v) (p : Vertices) :
    HasDerivAt (fun r => delta μ (V r) z y r p) (deltaDot μ (V t) (D t) z y t p) t := by
  have hs := scalar_deriv μ h ht
  have hh := (h.rate μ ht y p).sub
    ((hs.mul hs).mul (output_deriv (HeatVectors.a z) y t p))
  simp only [delta,deltaDot,sq]
  refine hh.congr_deriv ?_
  ring

theorem delta_sent (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Limited (fun _ : Fin 3 => U))
    (z : Record.Box) (t : ℝ) (hd : 0 < d) (he : d+radiusTime x/16 = radiusTime y/16) :
    sent d (delta μ U z x t) = delta μ U z y t := by
  letI : BorelSpace Vertices := ends_borel
  funext p
  have hc := channel_second hd p
  have hi := (hc.mul (h.cont μ (peeling x))).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hg := table_cont (continuous_const (y := Mass.green (HeatVectors.a z) (radiusTime t)))
    continuous_id x
  have hk := (hc.mul hg).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  change _ = tensor μ U y p - (scalar μ U)^2 * output (HeatVectors.a z) y t p
  rw [← tensor_sent μ h hd he,← output_sent t z hd he]
  simp only [sent,delta,mul_sub,mul_left_comm _ ((scalar μ U)^2)]
  change Integrable (fun r => PairHeat.channel d p r * tensor μ U x r) volume at hi
  change Integrable (fun r => PairHeat.channel d p r * output (HeatVectors.a z) x t r) volume at hk
  rw [integral_sub hi (hk.const_mul _),integral_const_mul]

theorem deltaDot_sent (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Segment V D u v)
    (z : Record.Box) (ht : t ∈ Ioo u v)
    (hd : 0 < d) (he : d+radiusTime x/16 = radiusTime y/16) :
    sent d (deltaDot μ (V t) (D t) z x t) = deltaDot μ (V t) (D t) z y t := by
  funext p
  have hg := sent_derivative hd (delta_cont μ h.value z x) (deltaDot_cont μ h z x)
    (fun _ hs p => delta_deriv μ h z x hs p) ht p
  simp_rw [delta_sent μ (h.value.limit _ 3) z _ hd he] at hg
  exact hg.unique (delta_deriv μ h z y ht p)

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
