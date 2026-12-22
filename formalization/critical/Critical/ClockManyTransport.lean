import Critical.ClockManyFifth

/-! Smoothing the sum of all differentiated slots contracts its L¹ norm. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 260000

local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}

open PairHeat

variable {x y d u v t : ℝ} {n : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator}


variable {U W : Ω → UnitTorusOperator}


variable {A B C N K R : ℝ} {z : Record.Box}


theorem tensor_contract (ht : 0 < t) {F : (Ends (Fin n)) → ℂ} (h : Continuous F) :
    (∫ x, ‖sent t F x‖) ≤ ∫ y, ‖F y‖ := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  have hc : Continuous (fun z : Ends (Fin n) × Ends (Fin n) => PairHeat.channel t z.1 z.2 * F z.2) :=
    (channel_cont ht).mul (h.comp continuous_snd)
  have he (y : (Ends (Fin n))) : (∫ x, ‖PairHeat.channel t x y * F y‖) = ‖F y‖ := by
    let f (i : Fin n × Bool) (x : UnitTorus) := ‖torusHeatKernel 1 t (x,y i)‖
    simp only [PairHeat.channel,norm_mul,norm_prod,integral_mul_const]
    rw [integral_fintype_prod_eq_prod _ f]
    simp only [f,leg_mass ht,Finset.prod_const_one,one_mul]
  have hi := hc.norm.integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ends (Fin n))).prod volume) (HasCompactSupport.of_compactSpace _)
  have hu : (∫ x, ∫ y, ‖PairHeat.channel t x y * F y‖) = ∫ y, ‖F y‖ := by
    rw [integral_integral_swap hi]
    simp only [he]
  rw [← hu]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_left (.of_forall fun _ => norm_integral_le_integral_norm _)



theorem generator_contract (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Segment V D u v) (ht : t ∈ Ioo u v) (hx : t ≤ x) :
    (∫ p : Ends (Fin n), ‖generator μ (V t) (D t) x p‖) ≤
      ∫ p : Ends (Fin n), ‖generator μ (V t) (D t) t p‖ := by
  rcases hx.lt_or_eq with hx|rfl
  · have hd := sub_pos.mpr (peeled_mono hx)
    rw [← generator_sent h ht hd (sub_add_cancel _ _)]
    refine tensor_contract hd ?_
    have he : Continuous (fun p : Ends (Fin n) => (t,p)) := continuous_const.prodMk continuous_id
    simpa only [comp_def,uncurry] using (h.cont μ t (n:=n)).comp he
  · exact le_rfl

open PairPath

theorem anchored_generator {n : ℕ} (e : Order n) (hn : 3 ≤ n)
    (h : Segment V D u v) (hi : Inputs (V t) (D t) a t)
    (hr : Preserves (V t)) (hd : Preserves (D t)) (hs : Stationary μ (V t) t)
    (hh : PairPath.rawCost (n:=n) t (relativeSource μ (V t) (D t) t e) ≤ A) :
    (∫ p : Ends (Fin n), ‖generator μ (V t) (D t) t p‖) ≤ A * scaling n t := by
  let F := generator (n:=n) μ (V t) (D t) t
  have hc : Continuous F := by
    have he : Continuous (fun p : Ends (Fin n) => (t,p)) := continuous_const.prodMk continuous_id
    simpa only [F,comp_def,uncurry] using (h.cont μ t (n:=n)).comp he
  have he (y : UnitTorus) (p : Ends (Fin n)) : F ((y+·) ∘ p) = F p := by
    unfold F generator
    simp_rw [vary_eq hi]
    exact Finset.sum_congr rfl fun i _ => mixed_station hi hr hd hs i y p
  have hu := (cost_raw e hc he t).trans hh
  simp only [cost,weighed,mul_zero,zero_mul,Real.exp_zero,one_mul] at hu
  rw [show 2*n = (2*n-4)+4 by omega,pow_add,
    mul_div_mul_right _ _ (pow_ne_zero _ (Real.exp_pos _).ne')] at hu
  exact (div_le_iff₀ (scaling_pos n t)).mp hu

end Critical.Shield.Alarm.Mass.Force.Mean.Tree

