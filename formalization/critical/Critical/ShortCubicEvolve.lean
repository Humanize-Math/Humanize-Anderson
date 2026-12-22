import Critical.ShortCubicMotion

/-! Integrated norm on a smooth arc. The decaying initial covariance
defect is paid at one power of radius, the rest at two. -/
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



def envelope (A B x : ℝ) := A * scaling 3 x + B * Real.exp x

theorem envelope_depth (ha : 0 ≤ A) (hx : u ≤ x) :
    (∫ t in Ioc u x, envelope A B t) ≤ envelope A B x - envelope A B u := by
  have hf : IntegrableOn (scaling 3) (Ioc u x) :=
    (scaling_cont 3).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg : IntegrableOn Real.exp (Ioc u x) :=
    Real.continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [envelope]
  rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,
    ← intervalIntegral.integral_of_le hx,← intervalIntegral.integral_of_le hx,integral_exp]
  have hi := scaling_integral (le_refl 3) hx
  rw [← intervalIntegral.integral_of_le hx] at hi
  linarith only [mul_le_mul_of_nonneg_left hi ha]

theorem evolved (h : Segment V D u v) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Record.Box) (hx : x ∈ Icc u v) (p : Vertices) :
    delta μ (V x) z x x p - delta μ (V u) z x u p =
      ∫ t in Ioc u x, deltaDot μ (V t) (D t) z x t p := by
  have hz : Continuous (fun t : ℝ => (t,p)) := continuous_id.prodMk continuous_const
  have hc := (delta_cont μ h.value z x).comp hz
  have he := (deltaDot_cont μ h z x).comp hz
  rw [← intervalIntegral.integral_of_le hx.1]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc.continuousOn
    (fun s hs => delta_deriv μ h z x ⟨hs.1,hs.2.trans_le hx.2⟩ p)
    (he.intervalIntegrable u x)).symm

theorem displace (h : Segment V D u v) (hx : x ∈ Icc u v) (ha : 0 ≤ A)
    (hb : ∀ t ∈ Ioo u x, (∫ p, ‖deltaDot μ (V t) (D t) z t t p‖) ≤ envelope A B t) :
    (∫ p, ‖delta μ (V x) z x x p - delta μ (V u) z x u p‖) ≤
      envelope A B x - envelope A B u := by
  letI : BorelSpace Vertices := ends_borel
  let f (t : ℝ) (p : Vertices) := ‖deltaDot μ (V t) (D t) z x t p‖
  have hi : Integrable (uncurry f) ((volume.restrict (Ioc u x)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((deltaDot_cont μ h z x).norm.continuousOn.integrableOn_compact
      (μ := (volume : Measure ℝ).prod volume)
      ((isCompact_Icc (a := u) (b := x)).prod isCompact_univ)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (le_refl _))
  have hu (p : Vertices) : ‖delta μ (V x) z x x p - delta μ (V u) z x u p‖ ≤
      ∫ t in Ioc u x, f t p := by
    rw [evolved h μ z hx]
    exact norm_integral_le_integral_norm _
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_right (.of_forall hu)).trans ?_
  refine (integral_integral_swap hi).symm.le.trans ?_
  have hc : Continuous (envelope A B) :=
    (continuous_const.mul (scaling_cont _)).add (continuous_const.mul Real.continuous_exp)
  have hg : IntegrableOn (envelope A B) (Ioc u x) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (integral_mono_ae hi.integral_prod_left hg ?_).trans (envelope_depth ha hx.1)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  exact (deltaDot_contract μ z h ⟨ht.1,ht.2.trans_le hx.2⟩ ht.2.le).trans (hb t ht)

theorem load_tri {F G : Vertices → ℂ} (hf : Continuous F) (hg : Continuous G) :
    (∫ p, ‖F p‖) ≤ (∫ p, ‖F p - G p‖) + (∫ p, ‖G p‖) := by
  letI : BorelSpace Vertices := ends_borel
  have hi := (hf.sub hg).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := hg.norm.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.add hj)
    (.of_forall fun p => sub_le_iff_le_add.mp (norm_sub_norm_le _ _))

theorem move (h : Segment V D u v) (hx : x ∈ Icc u v) (ha : 0 ≤ A)
    (hb : ∀ t ∈ Ioo u x, (∫ p, ‖deltaDot μ (V t) (D t) z t t p‖) ≤ envelope A B t) :
    (∫ p, ‖delta μ (V x) z x x p‖) ≤
      (envelope A B x - envelope A B u) + (∫ p, ‖delta μ (V u) z u u p‖) := by
  have hg : Continuous (delta μ (V u) z x u) := by
    exact ((h.value.limit u 3).cont μ (peeling x)).sub
      (continuous_const.mul (table_cont (continuous_const (y := Mass.green
        (HeatVectors.a z) (radiusTime u))) continuous_id x))
  exact (load_tri (delta_profile μ z x (h.value.limit x 3)) hg).trans
    (add_le_add (displace h hx ha hb) (delta_contract μ z (h.value.limit u 3) hx.1))

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
