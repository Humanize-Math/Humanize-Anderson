import PaperAlignment.KineticEarlier
import Critical.AlarmRepairLimit
import PaperAlignment.KineticRayNorm

/-! High and low tests on the original moving torus with arbitrary Gram limit. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionExclusionBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) (x : Series v z)


theorem repair {p : LowIndex v z} (a : CubeRays F p e) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hk : IdentifiedRay h x V e J) :
    Nonempty (Repair (potential h V) (δ := 10*q.setup.δ) p J) := by
  let f := (1/100:ℝ) • e
  have he : unitary h f = (1/100:ℝ) • unitary h e := map_smul _ _ _
  refine ⟨⟨unitary h e,unitary h (x.R 0 f),fun n => (x.track n).now,
    fun n => (windows v z n).view.adjoint f,?_,?_,?_,?_⟩⟩
  · rw [← he]
    exact (Classical.choice hk.now).pull h
  · rw [← he,LinearIsometryEquiv.inner_map_map]
    exact a.pair f
  · rw [← he,LinearIsometryEquiv.inner_map_map]
    exact (x.limits 0).pair f
  rw [LinearIsometryEquiv.norm_map]

  by_cases hj : Tendsto (fun n => (v n).j) atTop atTop
  · right
    intro η hη
    obtain ⟨d,⟨⟨he⟩,hh⟩,hs⟩ :=
      ((hk.back hj η hη).and_eventually (x.small.eventually (gt_mem_nhds hη))).exists
    exact ⟨id,strictMono_id,earlier_test h x a hj d hs he hh⟩
  · left
    rw [tendsto_atTop] at hj
    push_neg at hj
    obtain ⟨k,hk⟩ := hj
    obtain ⟨ρ,hρ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp hk)
    exact bounded_cube_unit (v := v ∘ ρ) (ξ₀ := z ∘ ρ) (a.sub hρ)
      (fun n => hr (ρ n)) k (.of_forall fun n => le_of_not_ge (hh n))

theorem exclude_low {p : LowIndex v z} (a : CubeRays F p e) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hk : IdentifiedRay h x V e J) (hv : ‖V‖ ≤ (99/100)*sharpConstant (Fᵀ*F))
    (hj : 1 ≤ J) (hb : 8*(10*q.setup.δ)*J < 1/100) : False := by
  obtain ⟨d⟩ := repair h x a hr hk
  exact d.exclude talenti_sharp_sobolev_four (unit_budget h hv)
    (mul_pos (by norm_num) q.setup.pos) hj hb

theorem exclude_high {p : HighIndex v z} {f : EuclideanRealL2}
    (hr : ∀ n, unitTorusL2Conjugation
      ((windows v z n).probes.p (p n).i (p n).y) = (windows v z n).probes.p (p n).i (p n).y)
    (hl : Tendsto (fun n => (windows v z n).view
      ((windows v z n).probes.p (p n).i (p n).y)) atTop (𝓝 f))
    (hf : ‖f‖ ≤ 1) (he : PhysicalSolution h V (x.R 0 f) f zero_lt_one)
    (hv : ‖V‖ ≤ (99/100)*sharpConstant (Fᵀ*F)) (hH : 100 < m.H-3) : False := by
  have hp : ProbeEquation (potential h V) p (10*q.setup.δ) := by
    refine ⟨fun n => (x.track n).now,unitary h f,unitary h (x.R 0 f),?_,he.pull h,?_⟩
    · rwa [LinearIsometryEquiv.norm_map]
    rw [LinearIsometryEquiv.inner_map_map]
    exact (x.limits 0).moving (mul_pos (by norm_num) q.setup.pos) hr hl
  exact hp.exclude talenti_sharp_sobolev_four (unit_budget h hv)
    (mul_pos (by norm_num) q.setup.pos) hH

#print axioms exclude_low
#print axioms exclude_high
end Critical.Modes.Anisotropic
