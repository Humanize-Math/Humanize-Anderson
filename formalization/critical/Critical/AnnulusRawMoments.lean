import Critical.AnnulusEssential
import Critical.AnnulusScalarLaw
import Critical.AnnulusCells

/-! Finite moments of the joint angular displacement for truncated energy tests. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularRawMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusRawMomentsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusRawMomentsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
    {ρ : Measure Γ} [IsProbabilityMeasure ρ] {M : ℝ}


namespace Stencil

variable {W} {d : Stencil Γ I n A} [StandardBorelSpace Ω] [Nonempty Ω]

namespace Energies

variable (e : Energies W a d)

theorem term_bounded (hb : ∀ i t x, |e.F i t x| ≤ M) (hm : 0 ≤ M)
    (p : I × I) (hp : p ∈ d.active) :
    ∀ᵐ q ∂(ν₀).prod ρ, |e.motion.localY q.2 p.1 q.1| ≤ M ∧
        ‖e.motion.primitive q.2 p.1 q.1‖ ≤ Turn.stop * M := by
  refine Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (p := fun q : Γ × (ℕ → Ω) => |e.realize.Y p.1 q.1 q.2| ≤ M ∧
      ‖e.realize.U p.1 q.1 q.2‖ ≤ Turn.stop * M) ?_
  have hh : MeasurableSet {q : Γ × (ℕ → Ω) | |e.realize.Y p.1 q.1 q.2| ≤ M ∧
      ‖e.realize.U p.1 q.1 q.2‖ ≤ Turn.stop * M} :=
    (measurableSet_le (e.realize.test p.1).abs measurable_const).inter
      (measurableSet_le (e.realize.vector p.1).norm.measurable measurable_const)
  apply (Measure.ae_prod_iff_ae_ae hh).mpr
  filter_upwards with t
  have ht : ∀ᵐ z ∂ν₀, |e.realize.Y p.1 t z| ≤ M := by
    filter_upwards [e.realize.agrees p.1 t] with z hz
    rw [hz]
    exact hb _ _ _
  have hf : Measurable (scalarSample W (d.h p.2 t)) :=
    (scalarSample_measurable W (d.measured p.2)).comp (measurable_const.prodMk measurable_id)
  obtain ⟨b,hr,hi,_⟩ := (e.realize.packet p.1 t).region
    (d.unit t _ hp) (d.perpendicular t _ hp) hf (scalarSample_ae W _)
  exact ht.and (b.primitive_essential hr hi hm ht)

theorem term_moment (hb : ∀ i t x, |e.F i t x| ≤ M) (hm : 0 ≤ M)
    (p : I × I) (hp : p ∈ d.active) (k : ℕ) :
    MemLp (fun q : (ℕ → Ω) × Γ => e.motion.term q.2 p q.1) k ((ν₀).prod ρ) := by
  have h₁ := ((e.realize.test p.1).comp measurable_swap).stronglyMeasurable
  have h₂ : StronglyMeasurable (fun z : (ℕ → Ω) × Γ => d.h p.2 z.2) :=
    (d.measured p.2).comp_measurable measurable_snd
  have h₃ := ((scalarSample_measurable W (d.measured p.2)).comp measurable_swap).stronglyMeasurable
  have h₄ := (e.realize.vector p.1).comp_measurable measurable_swap
  let c := -d.weight p.1 p.2/d.denom p.1
  have hc : StronglyMeasurable (fun _ : (ℕ → Ω) × Γ => c) := stronglyMeasurable_const
  have hg := scalarSample_moment W (ρ:=ρ) (d.measured p.2) (fun t => d.unit t _ hp) k
  have hf := ((memLp_const M).add (hg.norm.const_mul (Turn.stop*M))).const_mul ‖c‖
  refine hf.mono' (hc.smul ((h₁.smul h₂).sub (h₃.smul h₄))).aestronglyMeasurable ?_
  filter_upwards [e.term_bounded hb hm p hp] with q hq
  change ‖c • (e.motion.localY q.2 p.1 q.1 • d.h p.2 q.2 -
    e.motion.noise q.2 p.2 q.1 • e.motion.primitive q.2 p.1 q.1)‖ ≤
      ‖c‖ * (M + Turn.stop * M * ‖e.motion.noise q.2 p.2 q.1‖)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,d.unit q.2 p hp,mul_one,Real.norm_eq_abs,mul_comm (Turn.stop*M)]
  exact add_le_add hq.1 (mul_le_mul_of_nonneg_left hq.2 (norm_nonneg _))

set_option maxHeartbeats 40000 in
private theorem finite_raw {Z E : Type} [MeasurableSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : Motion Z Γ I E) (μ : Measure (Z × Γ))
    (t : Finset (I × I)) (k : ℕ) (ht : ∀ u, T.active u = t)
    (h : ∀ p ∈ t, MemLp (fun q : Z × Γ => T.term q.2 p q.1) k μ) :
    MemLp (fun q : Z × Γ => T.raw q.2 q.1) k μ := by
  simp only [Motion.raw,ht]
  exact memLp_finset_sum (α:=Z × Γ) (E:=E) (μ:=μ) (p:=k) t
    (f:=fun p (q : Z × Γ) => T.term q.2 p q.1) h

theorem raw_moment (hb : ∀ i t x, |e.F i t x| ≤ M) (hm : 0 ≤ M) (k : ℕ) :
    MemLp (fun q : (ℕ → Ω) × Γ => e.motion.raw q.2 q.1) k ((ν₀).prod ρ) :=
  finite_raw e.motion ((ν₀).prod ρ) d.active k (fun _ => rfl)
    fun p hp => e.term_moment (ρ:=ρ) hb hm p hp k

end Energies
end Stencil
end Channel
end Critical.Tangent.Cylindrical

