import PaperAlignment.KineticCompensated
import PaperAlignment.KineticSmears
import PaperAlignment.WorkingCompact
import Critical.AlarmMaskEvidence

/-! The principal matrix left by isotropic testing is fixed throughout the local limit. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingPhysicalPairUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

open Transfer
variable {F : KineticMatrix} {x : Series v z} {a : TestingScale (windows v z)}
    {k : RareWeakPDETest} {w : ℕ → H} {d : ℕ}

structure FixedLimit (F : KineticMatrix) (v : ℕ → Visit (law P : Measure (Space Ω)) scope) : Prop where
  bound : matrixCube (Fᵀ*F) (1/128)
  model : ∃ (G : ℕ → KineticMatrix) (hg : ∀ n, matrixCube (G n) (1/8)),
    (∀ n, matrixCube (G n) (1/128)) ∧ Tendsto G atTop (𝓝 (Fᵀ*F)) ∧
      ∀ n, (v n).p.a = matrixHeat (G n) (hg n)

theorem FixedLimit.matrices (r : FixedLimit F v) : CubeMatrices F v := by
  obtain ⟨G,hg,_,ht,ha⟩ := r.model
  exact ⟨G,hg,ht,ha⟩

theorem FixedLimit.sub (r : FixedLimit F v) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    FixedLimit F (v ∘ ρ) := by
  obtain ⟨G,hg,hu,ht,ha⟩ := r.model
  exact ⟨r.bound,G ∘ ρ,fun n => hg (ρ n),fun n => hu (ρ n),
    ht.comp hρ.tendsto_atTop,fun n => ha (ρ n)⟩

theorem FixedLimit.det (r : FixedLimit F v) : F.det ≠ 0 :=
  gram_nonsingular (Prescribed.Working.small_cube r.bound)

variable {D : KineticMatrix} (hD : D.det ≠ 0)
    (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : FixedLimit F v)
    (he : remaining a.α (Fᵀ*F) = Dᵀ*D)

include b hr hj hg he in
theorem bulk_fixed_cube (hα : a.α ≤ 1/4) (f : EuclideanRealL2) (hw : x.WeakField d a k w)
    (j : ℕ) :
    Tendsto (fun n => x.bulk d f a false k (j,n)) atTop
      (𝓝 ⟪w j,heatVector hD ((1-a.α)*(x.radii d j)^2) (x.R d f)⟫_ℝ) := by
  obtain ⟨G,hG,hsmall,hn,ha⟩ := hg.model
  rw [radii_square]
  let g := heatVector hD ((1-a.α)*x.depth (d+j)) (x.R d f)
  have ht := x.depth_limit hj (d+j)
  obtain ⟨C,hC,hb⟩ := b.vector_bound hr k (x.depth_pos _) ht
  have hs (n : ℕ) := ((x.track n).level (d+j)).stage.pos
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hnorm (n) : ‖((x.track n).u d f:UnitTorusL2)‖ ≤ (10*q.setup.δ)⁻¹*‖f‖ :=
    ((x.track n).level d).output.le_of_opNorm_le
      (((x.track n).level d).output_bound hd ((x.track n).prior d)) f
  have hx : Tight (windows v z) (fun n => ((x.track n).u d f:UnitTorusL2)) (x.R d f) := by
    refine ⟨a.period,⟨_,(norm_nonneg _).trans (hnorm 0),fun n => ?_⟩,
      fun n => (x.track n).u_real (hr n) d f,fun g => (x.limits d).weak g f,
      fun _ => x.tight hr (small_radius a) f d⟩
    exact (@chart_le (windows v z n).z (windows v z n).L ⟨(windows v z n).lpos⟩ _).trans (hnorm n)
  have hz : Tendsto (fun n => ((x.track n).level (d+j)).s) atTop (𝓝 0) := by
    have hu := ht.mul a.vanishing
    rw [mul_zero] at hu
    exact hu.congr' (.of_forall fun n => div_mul_cancel₀ _ (windows v z n).pos.ne')
  have hh : Tendsto (fun n => remaining a.α (G n)) atTop (𝓝 (Dᵀ*D)) := by
    rw [← he]
    exact ((remaining_continuous _).tendsto _).comp hn
  have hu := hx.compensated hD hα hG hsmall hh hs (x.depth_pos _) ht hz
  have hy := hu.norm.const_mul C
  rw [norm_zero,mul_zero] at hy
  refine (hw j g).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hb.mono fun n h => ?_) hy)
  rw [dist_comm,dist_eq_norm,b.bulk_eq _ (ha n) hα,seen_inner,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))


end Critical.Modes.Anisotropic
