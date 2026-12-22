import Critical.AnnulusFreeStepper

/-! Exact reindexing after disintegrating the common translation.
The representatives on the left side may depend on the offset.
Only equalities almost everywhere in the noise at fixed translation
are used. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Filter FixedMass
open scoped ENNReal FixedMass Classical
local instance whirlGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {j L : ℕ} (m : Fin (j+1) → ℕ)
local notation "F" => fun k => Cell (m k) × Step L
local notation "n" => m (Fin.last j)
local notation "α" => UnitTorus
local notation "I" => Pair (F)
local notation "σ" => (volume : Measure UnitTorus)

def finalLink (i : Cell (m (Fin.last j))) (u : Step L) : Pair (fun k => Cell (m k) × Step L) :=
  tagPair (fun k => Cell (m k) × Step L) ⟨Fin.last j,(i,u)⟩

theorem final_sum
    (hm : 4*L ≤ n) (d₀ : ℝ)
    (Y Z : α → Cell (n) → Ω → ℝ)
    (h : α → Cell (n) → E) (P : α → Cell (n) → Ω → E)
    (V : α → I → Ω → E)
    (hV : ∀ i u, StronglyMeasurable (fun q : Ω × α =>
        V q.2 (finalLink m i u) q.1))
    (hY : ∀ i, Measurable (fun q : α × Ω => Y q.1 i q.2))
    (hZ : ∀ i, Measurable (fun q : α × Ω => Z q.1 i q.2))
    (hh : ∀ i, StronglyMeasurable (fun q : α × Ω => h q.1 i))
    (hP : ∀ i, StronglyMeasurable (fun q : α × Ω => P q.1 i q.2))
    (hv : ∀ t i u, ∀ᵐ z ∂μ, V t (finalLink m i u) z =
      (-(((2:ℝ)*L)^4)⁻¹ / d₀) • (Y t i z • h t (i+offset hm u) -
      Z t (i+offset hm u) z • P t i z)) :
    ∀ᵐ z ∂μ, ∀ᵐ t ∂σ,
      (∑ p ∈ (Finset.univ.image (tagPair (F))).filter (fun p => j ≤ (p.1.1.1:ℕ)), V t p z) =
        whirl hm (Y t) (Z t) (h t) (P t) d₀ z := by
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  have he (i : Cell (n)) (u : Step L) : ∀ᵐ z ∂μ, ∀ᵐ t ∂σ,
      V t (finalLink m i u) z = (-(((2:ℝ)*L)^4)⁻¹ / d₀) •
      (Y t i z • h t (i+offset hm u) - Z t (i+offset hm u) z • P t i z) := by
    have hV' : StronglyMeasurable (fun q : α × Ω => V q.1 (finalLink m i u) q.2) :=
      (hV i u).comp_measurable (show Measurable (@Prod.swap α Ω) from measurable_swap)
    have e := (hY i).stronglyMeasurable.smul (hh (i+offset hm u))
    have f := (hZ (i+offset hm u)).stronglyMeasurable.smul (hP i)
    exact (Measure.ae_ae_comm (p:=fun t z => V t (finalLink m i u) z =
      (-(((2:ℝ)*L)^4)⁻¹ / d₀) • (Y t i z • h t (i+offset hm u) -
      Z t (i+offset hm u) z • P t i z)) (measurableSet_eq_fun
        hV'.measurable ((e.sub f).const_smul _).measurable)).mp
      (.of_forall fun t => hv t i u)
  have he' : ∀ᵐ z ∂μ, ∀ i u, ∀ᵐ t ∂σ,
      V t (finalLink m i u) z = (-(((2:ℝ)*L)^4)⁻¹ / d₀) •
      (Y t i z • h t (i+offset hm u) - Z t (i+offset hm u) z • P t i z) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)
  filter_upwards [he'] with z hz
  have hw : ∀ᵐ t ∂σ, ∀ i u, V t (finalLink m i u) z = (-(((2:ℝ)*L)^4)⁻¹ / d₀) •
      (Y t i z • h t (i+offset hm u) - Z t (i+offset hm u) z • P t i z) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hz i)
  filter_upwards [hw] with t ht
  refine (last_sum (F) (fun p => V t p z)).trans ?_
  rw [Fintype.sum_prod_type,whirl_sum]
  have hs : size L ^ 2 = ((2:ℝ)*L)^4 := by unfold size; ring
  rw [hs]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ht i u

end Critical.Tangent.FreeSum
