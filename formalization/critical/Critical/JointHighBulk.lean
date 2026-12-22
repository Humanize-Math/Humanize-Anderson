import Critical.JointHighSmears

/-! Compactness at every fixed relative screening time and the
limit of the principal term in the two-radius identity. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω) {R : Point.High.Inverse}

theorem bulk_eq {G : KineticMatrix} {hG : matrixCube G (1/8)} (p : ℕ × ℕ)
    (ha : (v p.2).a.a = matrixHeat G hG) (k : RareWeakPDETest) (f : EuclideanRealL2) :
    a.bulk ω k f p = ⟪a.vector ω k p,Compensate.op hG ((a.testing ω).positive p)
      (by norm_num : (1:ℝ)/8 ≤ 1/4) ((v p.2).solution (ω p.2) f)⟫_ℝ := by
  let r := a.testing ω
  rw [vector,real_inner_smul_left,real_pair,TestingScale.S,terminalSmoothing_inner_symmetric,
    Medium.symm_eff]
  let u := (v p.2).solution (ω p.2) f
  let T := Compensate.op hG (r.positive p) (by norm_num : (1:ℝ)/8 ≤ 1/4) u
  have he : terminalSmoothing r.α (r.τ p) r.nonnegative (r.positive p) T =
      Mass.heat (v p.2).a.a ((v p.2).pastTime p.1) u := by
    rw [ha]
    exact (Compensate.factor hG (r.positive p) (by norm_num : (1:ℝ)/8 ≤ 1/4) r.nonnegative u).symm
  unfold T r u at he
  rw [he]
  rfl

theorem compensated (hl : Limits v ω R)
    {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (k : ℕ) (f : EuclideanRealL2) :
    Tendsto (fun n => Compensate.op (hg n) ((a.testing ω).positive (k,n))
      (by norm_num : (1:ℝ)/8 ≤ 1/4) ((v n).solution (ω n) f) -
      ((v n).window (ω n)).view.adjoint
        (rareEuclideanHeatAtTime ((1-1/8)*a.depth k) (R f))) atTop (𝓝 0) := by
  let r := a.testing ω
  let s n := (v n).pastTime k
  let w n := (v n).window (ω n)
  have hs (n) : 0 < s n := r.positive (k,n)
  have ht := a.ratio k
  have hγ : 0 < (1:ℝ)-1/8 := by norm_num
  have hα : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have hb (n) : ‖(v n).solution (ω n) f‖ ≤ β⁻¹*‖f‖ := (a.valid n).bound (ω n) f
  have hc := Window.heat_compact (w := w) r.period hs (a.depth_pos _) hγ ht
    (fun n => (a.valid n).response_real (ω n) f) hb (hl.response a.valid f)
    (fun _ => tight a.valid a.large ω f)
  obtain ⟨e,he,hh⟩ := cube_error hn
  have hs' : Tendsto s atTop (𝓝 0) := by
    have hu := ht.mul r.vanishing
    rw [mul_zero] at hu
    exact hu.congr' (.of_forall fun n => div_mul_cancel₀ _ (w n).pos.ne')
  have hm := (hs'.add (he.const_mul 16)).mul_const (β⁻¹*‖f‖)
  rw [mul_zero,add_zero,zero_mul] at hm
  refine hc.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right]
  have h := Compensate.op_bound (hg n) (hs n) hα (hh n).1 (hh n).2
  exact ((Compensate.op (hg n) (hs n) hα -
    terminalSmoothing (1-1/8) (s n) hγ.le (hs n)).le_of_opNorm_le h _).trans
    (mul_le_mul_of_nonneg_left (hb n) ((norm_nonneg _).trans h))

theorem bulk_fixed (hl : Limits v ω R) (k : RareWeakPDETest) (f : EuclideanRealL2)
    {w : ℕ → EuclideanRealL2} (hw : a.WeakField ω k w) (j : ℕ) :
    Tendsto (fun n => a.bulk ω k f (j,n)) atTop
      (𝓝 ⟪w j,rareEuclideanHeatAtTime ((1-1/8)*(a.radii j)^2) (R f)⟫_ℝ) := by
  obtain ⟨G,hG,hn,ha⟩ := matrices a.valid a.large
  rw [radii_square]
  let g := rareEuclideanHeatAtTime ((1-1/8)*a.depth j) (R f)
  obtain ⟨C,hC,hb⟩ := a.vector_bound ω k j
  have hu := a.compensated ω hl hG hn j f
  have hy := hu.norm.const_mul C
  rw [norm_zero,mul_zero] at hy
  refine (hw j g).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hb.mono fun n h => ?_) hy)
  rw [dist_comm,dist_eq_norm,a.bulk_eq _ _ (ha n),seen_inner,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end Journey
end PointCut.Look
end Critical.Shield.Method
