import FixedMass.RareOriginGaussianLaw
import PAM4D.NoiseCells

/-! A Gaussian oscillation exclusion on each bounded-zoom spatial
cell. Clipping is used only to apply the existing cell chaining lemma
to the increment field on the actual physical cell. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareOriginNoiseUncoupled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε r : ℝ) (x : Coordinates 4) (ω : Ω) : ℝ :=
  r^2*(φ.sample W ε ω (torusProjection4 1 (r • x))).re

theorem rareOriginNoiseUncoupled_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hε : 0 < ε) [Fact (0 < (1 : ℝ)/r)]
    (x : Coordinates 4) (hx : ‖x‖+(ε/r)*φ.radius < ((1 : ℝ)/r)/2) :
    rareOriginNoiseUncoupled φ W ε r x =ᵐ[P]
      W.evaluate (uvDilationNoiseL2Embedding (L := 1) hr
        (rareCenteredTorusRestriction ((1 : ℝ)/r) (rareOriginNoiseTest φ (div_pos hε hr) x))) := by
  let z := torusUVDilation 1 r (torusProjection4 (1/r) x)
  let T := microscopicNoiseTest hε φ.radius_nonneg φ.smooth.continuous.measurable φ.support φ.bounded z
  have hD := rareOrigin_physical_noise_test φ hr hr₁ hε x hx
  have hz : z = torusProjection4 1 (r • x) := torusUVDilation_apply_projection hr x
  have hScalar : (fun ω => r^2*W.evaluate T ω) =ᵐ[P] W.evaluate (r^2 • T) := by
    simpa only [Finset.sum_singleton] using W.ae_evaluate_finset_smul ({0} : Finset ℕ)
      (fun _ => r^2) (fun _ => T)
  rw [hD]
  have hSample : rareOriginNoiseUncoupled φ W ε r x =ᵐ[P] fun ω => r^2*W.evaluate T ω :=
    (φ.sample_ae W hε z).mono fun ω hω => by
      change φ.sample W ε ω z = (W.evaluate T ω : ℂ) at hω
      rw [rareOriginNoiseUncoupled,← hz,hω,Complex.ofReal_re]
  exact hSample.trans hScalar

private theorem rareCenteredTorusRestriction_norm_le (L : ℝ) [Fact (0 < L)] (v : EuclideanRealL2) :
    ‖rareCenteredTorusRestriction L v‖ ≤ ‖v‖ := by
  let E := (centeredTorusL2Embedding L).toContinuousLinearMap
  have hE : ‖E‖ ≤ 1 := E.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact ((centeredTorusL2Embedding L).norm_map x).le
  have hAdj : ‖E.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hE
  rw [rareCenteredTorusRestriction_eq_adjoint]
  exact (E.adjoint.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hAdj (norm_nonneg _)).trans_eq (one_mul _))

def rareOriginClosedCell (x : Coordinates 4) (d : ℝ) : Set (Coordinates 4) :=
  Icc x (fun i => x i+d)

def rareOriginCellClip (x : Coordinates 4) (d : ℝ) (z : Coordinates 4) : Coordinates 4 :=
  fun i => max (x i) (min (x i+d) (z i))

theorem rareOriginCellClip_mem (x : Coordinates 4) {d : ℝ} (hd : 0 ≤ d) (z : Coordinates 4) :
    rareOriginCellClip x d z ∈ rareOriginClosedCell x d := by
  constructor
  · intro j
    exact le_max_left _ _
  · intro j
    exact max_le (le_add_of_nonneg_right hd) (min_le_left _ _)

theorem rareOriginCellClip_eq {x z : Coordinates 4} {d : ℝ} (hz : z ∈ noiseCell4 x d) :
    rareOriginCellClip x d z = z := by
  funext j
  have h := hz j (mem_univ j)
  exact (congrArg (max (x j)) (min_eq_right h.2.le)).trans (max_eq_right h.1)

theorem rareOriginCellClip_lipschitz (x : Coordinates 4) (d : ℝ) :
    LipschitzWith 1 (rareOriginCellClip x d) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro y z
  rw [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h : LipschitzWith 1 (fun t : ℝ => max (x i) (min (x i+d) t)) :=
    (LipschitzWith.id.const_min _).const_max _
  exact ((lipschitzWith_iff_dist_le_mul.mp h _ _).trans_eq (one_mul _)).trans
    ((dist_pi_le_iff dist_nonneg).mp le_rfl i)

theorem rareOriginClosedCell_dist_anchor {x z : Coordinates 4} {d : ℝ} (hd : 0 ≤ d)
    (hz : z ∈ rareOriginClosedCell x d) : dist z x ≤ d := by
  apply (dist_pi_le_iff hd).mpr
  intro i
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hz.1 i))]
  exact sub_le_iff_le_add'.mpr (hz.2 i)

theorem rareOrigin_cell_oscillation_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hε : 0 < ε) [Fact (0 < (1 : ℝ)/r)]
    (x : Coordinates 4) {d S u : ℝ} (hd : 0 < d) (hS : 0 < S) (hu : 1 ≤ u)
    (hMargin : ∀ z ∈ rareOriginClosedCell x d, ‖z‖+(ε/r)*φ.radius < ((1 : ℝ)/r)/2)
    (hLip : ∀ z ∈ rareOriginClosedCell x d, ∀ w ∈ rareOriginClosedCell x d,
      ‖rareOriginNoiseTest φ (div_pos hε hr) z-rareOriginNoiseTest φ (div_pos hε hr) w‖ ≤
        (S/(3*d))*dist z w) :
    P {ω | ∃ z ∈ noiseCell4 x d, 66*S*u <
        |rareOriginNoiseUncoupled φ W ε r z ω-rareOriginNoiseUncoupled φ W ε r x ω|} ≤
      ENNReal.ofReal (1026*Real.exp (-(u^2))) := by
  let l := (1 : ℝ)/r
  let D := uvDilationNoiseL2Embedding (L := 1) hr
  let A (z : Coordinates 4) := D (rareCenteredTorusRestriction l (rareOriginNoiseTest φ (div_pos hε hr) z))
  let clip := rareOriginCellClip x d
  let q := rareOriginNoiseUncoupled φ W ε r
  let test (z : Coordinates 4) := A (clip z)-A x
  let ξ (z : Coordinates 4) (ω : Ω) := q (clip z) ω-q x ω
  have hx : x ∈ rareOriginClosedCell x d := ⟨le_rfl,fun _ => le_add_of_nonneg_right hd.le⟩
  have hClip (z : Coordinates 4) : clip z ∈ rareOriginClosedCell x d := rareOriginCellClip_mem x hd.le z
  have hξ (z : Coordinates 4) : ξ z =ᵐ[P] W.evaluate (test z) := by
    filter_upwards [rareOriginNoiseUncoupled_ae φ W hr hr₁ hε (clip z) (hMargin _ (hClip z)),
      rareOriginNoiseUncoupled_ae φ W hr hr₁ hε x (hMargin _ hx),
      W.ae_evaluate_sub (A (clip z)) (A x)] with ω h₁ h₂ h₃
    change q (clip z) ω-q x ω = W.evaluate (test z) ω
    change q (clip z) ω = W.evaluate (A (clip z)) ω at h₁
    change q x ω = W.evaluate (A x) ω at h₂
    rw [h₁,h₂]
    exact h₃
  have hC (ω : Ω) : Continuous (fun z => q z ω) := by
    have hπ : Continuous (torusProjection4 1) :=
      continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
    exact continuous_const.mul (Complex.continuous_re.comp
      ((φ.sample W ε ω).continuous.comp (hπ.comp
        (continuous_const.smul continuous_id))))
  have hCont (ω : Ω) : Continuous (fun z => ξ z ω) :=
    ((hC ω).comp (rareOriginCellClip_lipschitz x d).continuous).sub continuous_const
  have hA (z w : Coordinates 4) : ‖A z-A w‖ ≤
      ‖rareOriginNoiseTest φ (div_pos hε hr) z-rareOriginNoiseTest φ (div_pos hε hr) w‖ := by
    change ‖D (rareCenteredTorusRestriction l (rareOriginNoiseTest φ (div_pos hε hr) z))-
      D (rareCenteredTorusRestriction l (rareOriginNoiseTest φ (div_pos hε hr) w))‖ ≤ _
    rw [← map_sub,D.norm_map,rareCenteredTorusRestriction_eq_adjoint,
      rareCenteredTorusRestriction_eq_adjoint,← map_sub,← rareCenteredTorusRestriction_eq_adjoint]
    exact rareCenteredTorusRestriction_norm_le l _
  have hK : 0 ≤ S/(3*d) := div_nonneg hS.le (by positivity)
  have hBase (z : Coordinates 4) : ‖test z‖ ≤ S := by
    refine ((hA (clip z) x).trans (hLip _ (hClip z) _ hx)).trans ?_
    have h := mul_le_mul_of_nonneg_left (rareOriginClosedCell_dist_anchor hd.le (hClip z)) hK
    refine h.trans ?_
    have hEq : S/(3*d)*d = S/3 := by field_simp [hd.ne']; ring
    rw [hEq]
    linarith only [hS]
  have hInc (z w : Coordinates 4) : ‖test z-test w‖ ≤ (S/(3*d))*dist z w := by
    change ‖(A (clip z)-A x)-(A (clip w)-A x)‖ ≤ _
    rw [sub_sub_sub_cancel_right]
    refine ((hA (clip z) (clip w)).trans (hLip _ (hClip z) _ (hClip w))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK
    simpa only [NNReal.coe_one,one_mul] using
      (lipschitzWith_iff_dist_le_mul.mp (rareOriginCellClip_lipschitz x d) z w)
  have hProb := W.noiseCell4_abs_gaussian_tail test ξ hξ hCont hd hS hu hBase (fun z w _ => hInc z w) x
  refine (measure_mono (fun ω hω => ?_)).trans hProb
  obtain ⟨z,hz,hz'⟩ := hω
  refine ⟨z,hz,?_⟩
  change 66*S*u < |q (clip z) ω-q x ω|
  rw [show clip z = z from rareOriginCellClip_eq hz]
  exact hz'

end FixedMass
