import Critical.ShortCubicNatural

/-! Transport on the six vertices contracts total variation. The
displacement across a jump also includes the change of squared charge. -/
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


variable {A B C N K R : ℝ} {z : Record.Box}


theorem six_contract (ht : 0 < t) {F : Vertices → ℂ} (h : Continuous F) :
    (∫ x, ‖sent t F x‖) ≤ ∫ y, ‖F y‖ := by
  letI : BorelSpace Vertices := ends_borel
  have hc : Continuous (fun z : Vertices × Vertices => PairHeat.channel t z.1 z.2 * F z.2) :=
    (channel_cont ht).mul (h.comp continuous_snd)
  have he (y : Vertices) : (∫ x, ‖PairHeat.channel t x y * F y‖) = ‖F y‖ := by
    let f (i : Fin 3 × Bool) (x : UnitTorus) := ‖torusHeatKernel 1 t (x,y i)‖
    simp only [PairHeat.channel,norm_mul,norm_prod,integral_mul_const]
    rw [integral_fintype_prod_eq_prod _ f]
    simp only [f,leg_mass ht,Finset.prod_const_one,one_mul]
  have hi := hc.norm.integrable_of_hasCompactSupport
    (μ := (volume : Measure Vertices).prod volume) (HasCompactSupport.of_compactSpace _)
  have hu : (∫ x, ∫ y, ‖PairHeat.channel t x y * F y‖) = ∫ y, ‖F y‖ := by
    rw [integral_integral_swap hi]
    simp only [he]
  rw [← hu]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_left (.of_forall fun _ => norm_integral_le_integral_norm _)


theorem delta_profile (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Record.Box) (t : ℝ)
    (hu : Limited (fun _ : Fin 3 => U)) : Continuous (delta μ U z t t) :=
  (hu.cont μ (peeling t)).sub (continuous_const.mul
    (table_cont (continuous_const (y := Mass.green (HeatVectors.a z) (radiusTime t))) continuous_id t))

theorem delta_contract (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Record.Box) (hu : Limited (fun _ : Fin 3 => U)) (ht : t ≤ x) :
    (∫ p, ‖delta μ U z x t p‖) ≤ ∫ p, ‖delta μ U z t t p‖ := by
  rcases ht.lt_or_eq with ht|rfl
  · have hd := sub_pos.mpr (peeled_mono ht)
    rw [← delta_sent μ hu z t hd (sub_add_cancel _ _)]
    exact six_contract hd (delta_profile μ z t hu)
  · exact le_rfl

theorem deltaDot_contract (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Record.Box)
    (h : Segment V D u v) (ht : t ∈ Ioo u v) (hx : t ≤ x) :
    (∫ p, ‖deltaDot μ (V t) (D t) z x t p‖) ≤ ∫ p, ‖deltaDot μ (V t) (D t) z t t p‖ := by
  rcases hx.lt_or_eq with hx|rfl
  · have hd := sub_pos.mpr (peeled_mono hx)
    rw [← deltaDot_sent μ h z ht hd (sub_add_cancel _ _)]
    refine six_contract hd ?_
    have he : Continuous (fun p : Vertices => (t,p)) := continuous_const.prodMk continuous_id
    simpa only [comp_def,uncurry] using (deltaDot_cont μ h z t).comp he
  · exact le_rfl

theorem initial (hi : Inputs U W (HeatVectors.a z) t) (ht : t ≤ 0)
    (hc : PairHeat.charge μ U ≤ B) (hf : cost 0 t (tensor (I := Fin 3) μ U t) ≤ A) :
    (∫ p, ‖delta μ U z t t p‖) ≤ (A+6*B^2)*scaling 3 t := by
  have he : ‖scalar μ U ^ 2‖ ≤ B^2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (scalar_size μ hi ht hc) _
  have hg : Continuous (output (HeatVectors.a z) t t) :=
    table_cont (continuous_const (y := Mass.green (HeatVectors.a z) (radiusTime t))) continuous_id t
  rw [cost_three] at hf
  exact (difference_norm (hi.tensor_cont μ) hg ((div_le_iff₀ (scaling_pos 3 t)).mp hf)
    (mass z t) he).trans_eq (by ring)

theorem jump {U' W' : Ω → UnitTorusOperator}
    (hi : Inputs U W (HeatVectors.a z) t) (hi' : Inputs U' W' (HeatVectors.a z) t) (ht : t ≤ 0)
    (hc : PairHeat.charge μ U ≤ B) (hc' : PairHeat.charge μ U' ≤ B)
    (h₂ : rangeAt μ U' U 2 t ≤ A*scaling 2 t) (h₃ : rangeAt μ U' U 3 t ≤ A*scaling 3 t) :
    (∫ p, ‖delta μ U' z t t p - delta μ U z t t p‖) ≤ (1+12*B)*A*scaling 3 t := by
  have hd : ‖scalar μ U' - scalar μ U‖ ≤ A := by
    rw [scalar_eq μ hi' ht,scalar_eq μ hi ht,← pair_mass μ hi',← pair_mass μ hi,
      ← integral_sub (pair_int μ (limited hi') t) (pair_int μ (limited hi) t)]
    rw [scaling,show 2*2-4 = (0:ℕ) by decide,pow_zero,mul_one] at h₂
    exact (norm_integral_le_integral_norm _).trans h₂
  have he : ‖scalar μ U'^2 - scalar μ U^2‖ ≤ (B+B)*A := by
    rw [sq_sub_sq,norm_mul]
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add (scalar_size μ hi' ht hc')
      (scalar_size μ hi ht hc))) hd (norm_nonneg _) (add_nonneg
        ((norm_nonneg _).trans (scalar_size μ hi ht hc)) ((norm_nonneg _).trans (scalar_size μ hi ht hc)))
  have hg : Continuous (output (HeatVectors.a z) t t) :=
    table_cont (continuous_const (y := Mass.green (HeatVectors.a z) (radiusTime t))) continuous_id t
  have hy (p) : delta μ U' z t t p - delta μ U z t t p =
      (tensor μ U' t p - tensor μ U t p) -
        (scalar μ U'^2 - scalar μ U^2)*output (HeatVectors.a z) t t p := by unfold delta; ring
  simp_rw [hy]
  exact (difference_norm ((hi'.tensor_cont μ).sub (hi.tensor_cont μ)) hg h₃
    (mass z t) he).trans_eq (by ring)

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
