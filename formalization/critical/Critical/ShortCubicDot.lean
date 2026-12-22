import Critical.ShortCubicTransfer

/-! The derivative of the moving diagonal coefficient is a second
cumulant with one differentiated slot, integrated over both endpoints. -/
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

def scalar (μ : Measure Ω) (U : Ω → UnitTorusOperator) :=
  ∫ p, tensor (I := Fin 2) μ U 0 p

def scalarDot (μ : Measure Ω) (U W : Ω → UnitTorusOperator) :=
  ∫ p, generator (n := 2) μ U W 0 p

theorem scalar_cont (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Windowed V) :
    Continuous (fun t => scalar μ (V t)) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc := Windowed.joint (n := 2) (U := fun s _ => V s) μ (fun _ => h) 0
  simpa only [setIntegral_univ,scalar,tensor] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure (Ends (Fin 2))))
      hc isCompact_univ

theorem scalarDot_cont (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Segment V D u v) :
    Continuous (fun t => scalarDot μ (V t) (D t)) := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  simpa only [setIntegral_univ,scalarDot] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure (Ends (Fin 2))))
      (h.cont μ 0) isCompact_univ

theorem scalar_deriv (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Segment V D u v)
    (ht : t ∈ Ioo u v) :
    HasDerivAt (fun r => scalar μ (V r)) (scalarDot μ (V t) (D t)) t := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc : Continuous (uncurry (fun r => tensor (I := Fin 2) μ (V r) 0)) :=
    Windowed.joint (n := 2) (U := fun r _ => V r) μ (fun _ => h.value) 0
  exact compact_derivative hc (h.cont μ 0) (fun _ hs p => h.rate μ hs 0 p) ht

theorem scalar_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {U W : Ω → UnitTorusOperator}
    (hi : Inputs U W a t) (ht : t ≤ 0) :
    scalar μ U = (PairHeat.charge μ U:ℂ) := fresh_mass μ hi ht

theorem scalarDot_bound (h : Segment V D u v) (ht : t ∈ Ioo u v) (ht' : t ≤ 0)
    (hi : Inputs (V t) (D t) a t) (hr : Preserves (V t)) (hd : Preserves (D t))
    (hs : Stationary μ (V t) t) :
    ‖scalarDot μ (V t) (D t)‖ ≤
      PairPath.rawCost (n := 2) t (relativeSource μ (V t) (D t) t coarseCovarianceOrder) := by
  let F := generator (n := 2) μ (V t) (D t) t
  have hc : Continuous F :=
    continuous_finset_sum _ fun i _ => (h.limit t i).cont μ (peeling t)
  have he : scalarDot μ (V t) (D t) = ∫ p, F p := by
    rcases ht'.lt_or_eq with ht'|ht'
    · have hp := sub_pos.mpr (peeled_mono ht')
      exact (congrArg (fun f : Ends (Fin 2) → ℂ => ∫ p, f p)
        (generator_sent (μ := μ) h ht hp (sub_add_cancel _ _)).symm).trans (sent_mass hp hc)
    · subst t; rfl
  have hsta (b : UnitTorus) (p : Ends (Fin 2)) : F ((b+·) ∘ p) = F p := by
    unfold F generator
    apply Finset.sum_congr rfl
    intro i _
    rw [vary_eq hi]
    exact mixed_station hi hr hd hs i b p
  have hp := PairPath.cost_raw coarseCovarianceOrder hc hsta t
  rw [pair_cost_zero] at hp
  rw [he]
  exact (norm_integral_le_integral_norm _).trans hp

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
