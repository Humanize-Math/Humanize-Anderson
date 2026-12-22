import Critical.SpatialWindow
import Critical.SpatialSplit
import Critical.ContactQuarterGap

/-! The heat regularization is read on a continuous row of the
correction kernel after applying the bounded free Green operator.
All estimates use the same radial weight, at any smaller heat time. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))

def value (ht : 0 < t) (u : UnitTorusL2) (x : UnitTorus) :=
  ⟪Contact.corrVector hG ht x,green (matrixHeat G hG) t u⟫_ℂ

theorem value_continuous (ht : 0 < t) (u : UnitTorusL2) :
    Continuous (value hG ht u) :=
  (Contact.corrVector_continuous hG ht).inner continuous_const

theorem heat_eq (a : HeatSymbol) (ht : 0 < t) (u : UnitTorusL2) :
    heat a t u = Screen.corr a t (green a t u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [heat_repr a ht,Screen.corr_repr a ht,green_repr a ht,← mul_assoc,← Complex.ofReal_mul,
    mul_comm (correctionSymbol _ _),cutoffGreenSymbol_mul_correctionSymbol ht (a.pos k)]

theorem value_ae (ht : 0 < t) (u : UnitTorusL2) :
    value hG ht u =ᵐ[ν] ⇑(heat (matrixHeat G hG) t u) := by
  rw [heat_eq _ ht]
  exact Contact.corrVector_inner hG ht _

structure Smooth (s κ C : ℝ) : Prop where
  nn : 0 ≤ C
  free : ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ}, 0 < t → t ≤ s^2 →
    ∀ x u, W x s κ (green (matrixHeat G hG) t u) ≤ 2*t * W x s κ u
  corr : ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ}, 0 < t → t ≤ s^2 →
    ∀ x u, W x s κ (Screen.corr (matrixHeat G hG) t u) ≤ C/t * W x s κ u
  observe : ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ} (ht : 0 < t), t ≤ s^2 →
    ∀ x u, ‖value hG ht u x‖ ≤ C/t * W x s κ u

theorem smooth :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {s κ : ℝ}, 0 < s → s ≤ 1 → 2*Real.pi*s ≤ 1 →
      0 < κ → κ ≤ c → Smooth s κ C := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨d,C,hd,hC,hc⟩ := Shield.Alarm.Diag.weighted
  obtain ⟨L,γ,hL,hγ,hl⟩ := MatrixLine.exponential
  obtain ⟨D,hD,hr⟩ := Contact.weighted_row hγ hL
  let η := min b d
  let U := 6+M
  let ε := min (η/4) (Real.sqrt ((1:ℝ)/2/U))
  have hη : 0 < η := by unfold η; positivity
  have hU : 0 < U := by unfold U; positivity
  have hε : 0 < ε := by unfold ε; positivity
  let c := min (ε/(A+1)) (γ/2/(2*Real.pi))
  have hc' : 0 < c := by unfold c; positivity
  let B := max C (D*Real.exp c*2)
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨B,c,hB,hc',?_⟩
  intro s κ hs hu hp hk hm
  let k := A*κ/s
  have hψ (x : UnitTorus) : Gauge (radial x s κ) k := hg x hs hk.le
  have hsmall {w : ℝ} (hle : w ≤ s) : 4*k*w ≤ η ∧ k*w ≤ ε := by
    have H : k*w ≤ ε := by
      refine (mul_le_mul_of_nonneg_left hle (hψ 0).nonneg).trans ?_
      unfold k
      rw [div_mul_cancel₀ _ hs.ne']
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hk.le).trans
        ((le_div_iff₀' (by positivity : 0 < A+1)).mp (hm.trans (min_le_left _ _)))
    exact ⟨by linarith only [H.trans (min_le_left (η/4) _)],H⟩
  have step {w : ℝ} (hle : w ≤ s) : 2*Real.pi*w ≤ 1 :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans hp
  have hfree {G : KineticMatrix} (hG : matrixCube G (1/8)) {w : ℝ} (hw : 0 < w)
      (hle : w ≤ s) (x : UnitTorus) (u : UnitTorusL2) :
      W x s κ (green (matrixHeat G hG) (w^2) u) ≤ 2*w^2*W x s κ u := by
    refine Contact.free_weight hG (hψ x) hw (he hG hw (hle.trans hu) (step hle))
      ((hsmall hle).1.trans (min_le_left _ _)) ?_ u
    exact (le_div_iff₀ hU).mp ((Real.le_sqrt (mul_nonneg (hψ x).nonneg hw.le)
      (by positivity : 0 ≤ 1/2/U)).mp ((hsmall hle).2.trans (min_le_right _ _)))
  refine ⟨hB,?_,?_,?_⟩
  · intro G hG t ht ht'
    simpa only [Real.sq_sqrt ht.le] using
      hfree hG (Real.sqrt_pos.mpr ht) (Real.sqrt_le_iff.mpr ⟨hs.le,ht'⟩)
  · intro G hG t ht ht' x u
    let w := Real.sqrt t
    have hw : 0 < w := Real.sqrt_pos.mpr ht
    have hle : w ≤ s := Real.sqrt_le_iff.mpr ⟨hs.le,ht'⟩
    rw [← show w^2 = t from Real.sq_sqrt ht.le]
    refine le_trans (hc hG hw (hle.trans hu) (step hle) _ ?_ u)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (W_nn x s κ u))
    intro p q
    refine (le_abs_self _).trans (((hψ x).lipschitz p q).trans ?_)
    rw [← mul_div_assoc d,le_div_iff₀ hw,mul_right_comm _ (dist p q)]
    exact mul_le_mul_of_nonneg_right ((hsmall hle).1.trans (min_le_right _ _)) dist_nonneg
  intro G hG t ht ht' x u
  let w := Real.sqrt t
  have hw : 0 < w := Real.sqrt_pos.mpr ht
  have hs' : w^2 = t := Real.sq_sqrt ht.le
  have hle : w ≤ s := Real.sqrt_le_iff.mpr ⟨hs.le,ht'⟩
  have hπ := (le_div_iff₀' (by positivity : 0 < 2*Real.pi)).mp (hm.trans (min_le_right _ _))
  have hv : ∀ᵐ p ∂ν, ‖Contact.corrVector hG ht x p‖ ≤ L/w^6*Real.exp (-γ*(dist x p/w)) := by
    filter_upwards [Contact.corrVector_ae hG ht x] with p h
    rw [h,Complex.norm_conj,← hs']
    exact hl hG hw (hle.trans hu) (step hle) x p
  have hrow := hr hw x _ hv (-radial x s κ) κ (fun p =>
    (Contact.radial_left hs hu hk hπ x p).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left dist_nonneg hw hle)
        (by positivity)) _))
  have hf := hfree hG hw hle x u
  rw [hs'] at hf
  refine (Contact.inner_weight (radial x s κ) _ _).trans ((mul_le_mul hrow hf
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [← hs']
  exact le_trans (le_of_eq (show D/w^4*Real.exp κ * (2*w^2*W x s κ u) =
    D*Real.exp κ*2/w^2*W x s κ u by field_simp; ring)) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) hD) (by norm_num : (0:ℝ) ≤ 2)).trans
       (le_max_right _ _)) (sq_nonneg _)) (W_nn _ _ _ _))

end Critical.Shield.Spatial
