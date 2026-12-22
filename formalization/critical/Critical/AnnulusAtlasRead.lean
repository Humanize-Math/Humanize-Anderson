import Critical.AnnulusAtlasField

/-! Local conditioning of a bounded cell observation on all selected input channels. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasReadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasReadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

structure Readings (a : Fin n → Channel) (Γ I : Type) [MeasurableSpace Γ] (A : ℝ) where
  G : I → Γ → Tape a → ℝ
  measured : ∀ i, Measurable (Function.uncurry (G i))
  bound : ∀ i t x, |G i t x| ≤ Real.exp (10*A)

namespace Readings

def restrict (G : I → Γ → Tape a → ℝ) (hg : ∀ i, Measurable (Function.uncurry (G i)))
    (A : ℝ) : Readings a Γ I A where
  G i t x := max (-Real.exp (10*A)) (min (G i t x) (Real.exp (10*A)))
  measured i := measurable_const.max ((hg i).min measurable_const)
  bound _ _ _ := abs_le.mpr ⟨le_max_left _ _,max_le
    (neg_le_self (Real.exp_pos _).le) (min_le_right _ _)⟩

theorem restrict_eq {G : I → Γ → Tape a → ℝ} (hg : ∀ i, Measurable (Function.uncurry (G i)))
    {i : I} {t : Γ} {x : Tape a} (hx : |G i t x| ≤ Real.exp (10*A)) :
    (restrict G hg A).G i t x = G i t x := by
  simp only [restrict,min_eq_left (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

variable (v : Readings a Γ I A) (d : Stencil Γ I n A)

def F (i : I) (t : Γ) :=
  Conditional.center ν₀ (full W a) (Raw.localField W a (d.region i t)) (v.G i t)

theorem measured_F (i : I) : Measurable (Function.uncurry (v.F W d i)) :=
  Conditional.moving (V:=fun t => Raw.localField W a (d.region i t))
    (P:=ν₀) (F:=v.G i) (moving_field W (d.moving i) a) (full_measurable W a) (v.measured i)

theorem price (i : I) (t : Γ) :
    let Y := fun z => v.F W d i t (Raw.localField W a (d.region i t) z)
    Integrable (fun z => Y z ^ 2) ν₀ ∧ (∫ z, Y z ∂ν₀) = 0 ∧
      (∫ z, Y z ^ 2 ∂ν₀) ≤ Real.exp (20*A) := by
  have hm : Measurable (v.G i t) := (v.measured i).comp (measurable_const.prodMk measurable_id)
  have he (z) : (v.G i t (full W a z))^2 ≤ Real.exp (20*A) := by
    refine le_trans (b:= (Real.exp (10*A))^2) ?_ ?_
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (v.bound i t (full W a z)) 2
    · rw [← Real.exp_nat_mul]
      push_cast
      exact le_of_eq (by ring_nf)
  have hi : Integrable (fun z => v.G i t (full W a z)^2) ν₀ :=
    (integrable_const (Real.exp (20*A))).mono' ((hm.comp
      (full_measurable W a)).pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he z)
  obtain ⟨hi',hc,hb⟩ := Conditional.estimate (full_test W a)
    (Raw.local_test W a (d.region i t)) hm hi
  refine ⟨hi',hc,hb.trans ((integral_mono hi (integrable_const _) he).trans ?_)⟩
  simp

theorem bound_F (i : I) (t : Γ) (x : Tape a) :
    |v.F W d i t x| ≤ Real.exp (10*A) + Real.exp (10*A) := by
  have he (f : (ℕ → Ω) → Tape a) : ‖∫ z, v.G i t (f z) ∂ν₀‖ ≤ Real.exp (10*A) := by
    refine (norm_integral_le_of_norm_le_const (C:=Real.exp (10*A))
      (.of_forall fun z => ?_)).trans ?_
    · simpa only [Real.norm_eq_abs] using v.bound i t (f z)
    · simp [Measure.real]
  rw [← Real.norm_eq_abs,F,Conditional.center]
  exact (norm_sub_le _ _).trans (add_le_add (he _) (he _))

end Readings
end Raw
end Critical.Tangent.Cylindrical

