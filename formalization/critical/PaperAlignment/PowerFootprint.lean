import Critical.AnnulusFreeTwinCircle
import Critical.AnnulusEvenSections

/-! A fixed physical observation ball, independent of the random grid offset. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace Classical ENNReal
local instance footprintFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
set_option maxHeartbeats 450000
variable {l n L : ℕ} [NeZero n] {W : ℝ} {x t : UnitTorus}

def footprint (n : ℕ) [NeZero n] (W : ℝ) (x t : UnitTorus) : Finset (Cell n) :=
  Finset.univ.filter (fun i => dist x (tile t i) ≤ W/2)

theorem footprint_card {b : ℕ} (hw : W ≤ (b:ℝ)/n) :
    ((footprint n W x t).card:ℝ) ≤ colours b^2 := by
  obtain ⟨c,hc⟩ := translated (b:=b) (NeZero.pos n)
  have hi : Function.Injective (fun i : footprint n W x t => c i.val) := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    have hu := hc t i.val j.val hn he
    have h₁ : dist x (tile t i.val) ≤ W/2 := (Finset.mem_filter.mp i.property).2
    have h₂ : dist x (tile t j.val) ≤ W/2 := (Finset.mem_filter.mp j.property).2
    exact (not_lt.mpr ((dist_triangle_left (tile t i.val) (tile t j.val) x).trans
      (by linarith only [h₁,h₂,hw]))) hu
  have hall := Fintype.card_le_of_injective _ hi
  rw [←colours_eq,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Fintype.card_coe] at hall
  exact_mod_cast hall

private theorem fixed_zero {i : Cell n} {u : Directions l} {r : ℝ}
    (hi : i ∉ footprint n W x t) (hw : 0 ≤ W) (hr : r ≤ W/4)
    (hu : ∀ a, Supported (u a) (closedBall (tile t i) (W/16))) :
    beams l x r u = 0 := by
  have he : ¬ dist x (tile t i) ≤ W/2 :=
    fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hd : Disjoint (closedBall x r) (closedBall (tile t i) (W/16)) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact he (by linarith only [dist_triangle_left x (tile t i) z,
      mem_closedBall.mp hz,mem_closedBall.mp hz',hw,hr])
  let p := shutter l x r
  have h : u ∈ p.spaceᗮ := by
    intro v hv
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ => separate (p.mem.mp hv i) (hu i) hd
  change p.space.subtypeL (p.space.orthogonalProjection u) = _
  rw [Submodule.orthogonalProjection_eq_zero_iff.mpr h,map_zero]

theorem whirl_footprint {Ω : Type*} (hm : 4*L ≤ n) (Y Z : Cell n → Ω → ℝ)
    (h : Cell n → Directions l) (P : Cell n → Ω → Directions l)
    (d₀ : ℝ) (z : Ω) (x : UnitTorus) {r : ℝ} (hw : 0 ≤ W) (hr : r ≤ W/4)
    (ht : ∀ i, ‖h i‖ ≤ 1)
    (hh : ∀ i a, Supported (h i a) (closedBall (tile t i) (W/16)))
    (hp : ∀ i a, Supported (P i z a) (closedBall (tile t i) (W/16))) :
    ‖beams l x r (whirl hm Y Z h P d₀ z)‖ ≤
      localEnvelope hm Y Z P (footprint n W x t) d₀ z :=
  whirl_norm hm Y Z h P d₀ z (beam_norm _ _ _) ht fun i hi =>
    ⟨fixed_zero hi hw hr (hh i),fixed_zero hi hw hr (hp i)⟩

theorem projected_average {Ω Γ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Γ} [IsProbabilityMeasure ρ]
    {p : ℕ} {C : ℝ} (hp : p ≠ 0) (hC : 0 ≤ C)
    (F : Γ → Ω → H) (T : H →L[ℝ] H) (hF : StronglyMeasurable (Function.uncurry F))
    (hi : ∀ᵐ z ∂μ, Integrable (fun t => F t z) ρ)
    (hb : ∀ t, Even.Bound μ p (fun z => T (F t z)) C) :
    Even.Bound μ p (fun z => T (∫ t, F t z ∂ρ)) C := by
  let G (q : Ω × Γ) := T (F q.2 q.1)
  have hG : StronglyMeasurable G :=
    T.continuous.comp_stronglyMeasurable (hF.comp_measurable measurable_swap)
  have h := (Even.Bound.sections hp hC (ρ:=ρ) hG.aestronglyMeasurable hb).avg hp
  have he : (fun z => ∫ t, G (z,t) ∂ρ) =ᵐ[μ] (fun z => T (∫ t, F t z ∂ρ)) := by
    filter_upwards [hi] with z hz
    exact T.integral_comp_comm hz
  exact ⟨h.pos,h.measured.congr he,(eLpNorm_congr_ae he.symm).le.trans h.upper⟩

end Critical.Tangent.FreeSum
