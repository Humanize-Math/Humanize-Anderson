import PaperAlignment.KineticQuiet
import PaperAlignment.KineticWeighted

/-! Form-domain comparison at every selected relative level, including quiet equality. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance fixedDomainUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}


variable {F : KineticMatrix} {x : Series v z} {κ α : ℝ} (h : F.det ≠ 0)

def Domain (x : Series v z) (sp : Sparse W v z) (V : H) (κ : ℝ) (d : ℕ) : Prop :=
  ∃ P K : Form.Op,
    PhysicalInverse h (x.depth_pos d) V P ∧ PhysicalInverse h (x.depth_pos d) 0 K ∧
    (∀ Y, PhysicalInverse h (x.depth_pos d) V Y → Y = P) ∧
    (∀ Y, PhysicalInverse h (x.depth_pos d) 0 Y → Y = K) ∧
    (∀ f, 0 ≤ ⟪f,x.R d f⟫_ℝ ∧ ⟪f,x.R d f⟫_ℝ ≤ ⟪f,P f⟫_ℝ ∧
      ⟪f,P f⟫_ℝ ≤ κ⁻¹ * ⟪f,K f⟫_ℝ) ∧
    (sp.Quiet d → x.R d = P)

theorem domain_moved
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : CubeMatrices F v) (sp : Sparse W v z)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hv : ‖V‖ ≤ (1-κ)*sharpConstant (Fᵀ*F))
    (d : ℕ) (hm : ∀ f, x.Moved d f V) : Domain h x sp V κ d := by
  have ht := x.depth_limit hj d
  have hu : x.depth d ≤ 1 := le_of_tendsto ht (.of_forall fun n =>
    (div_le_one (windows v z n).pos).mpr ((x.track n).prior d))
  have hh := potential_small h hv
  obtain ⟨⟨Y,hY⟩,⟨K,hK⟩⟩ := Form.inverses (x.depth_pos d) hu hk hk' hh
  have hsol (f : H) := solution_of_moved h (hm f) hr sp hg (x.depth_pos d) ht
  have hp := physical_inverse h hY
  have hK' : PhysicalInverse h (x.depth_pos d) 0 (revertOp h K) :=
    physical_inverse h (by rw [potential_zero]; exact hK)
  refine ⟨_,_,hp,hK',fun _ hb => inverse_unique h hu hk hk' hv hb hp,
    fun _ hb => inverse_unique h hu zero_lt_one le_rfl (by simp) hb hK',?_,?_⟩
  · intro f
    obtain ⟨sol⟩ := hsol f
    have hu' := (sol.pull h).profile
    rw [← (unitary h).inner_map_map f (x.R d f),← revert_pair,← revert_pair]
    obtain ⟨T,hT,rfl⟩ := hY
    obtain ⟨D,hD,rfl⟩ := hK
    exact Form.order_of_profile hk hk' hh hT hD hu'
  · intro hquiet
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨sol⟩ := hsol f
    apply (unitary h).injective
    rw [revert_apply,LinearIsometryEquiv.apply_symm_apply]
    exact Form.unique hk hk' hh (sol.pull h).four (Form.inverse_four hY _)
      (quiet_moved h (hm f) hr hg hquiet (x.depth_pos d) ht) (Form.inverse_eqn hY _)

theorem fixed_formdom (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : FixedLimit F v) (sp : Sparse W v z)
    {a : RareWeightedProbeFamily} (ha : 0 < α) (ha' : α ≤ 1/4)
    {G : RareWeightedTestIndex → ℕ → ℝ}
    (hw : Weighted a (x.observed ha) G (fun j n => (v n).relative j))
    (hm : Matches a G (fun j => mul_pos ha (x.depth_pos j)) V)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hv : ‖V‖ ≤ (1-κ)*sharpConstant (Fᵀ*F))
    (d : ℕ) : Domain hg.det x sp V κ d :=
  domain_moved hg.det hr hj hg.matrices sp hk hk' hv d
    (weighted_moved_cube hr hj hg sp ha ha' hw hm d)

#print axioms fixed_formdom
end Critical.Modes.Anisotropic
