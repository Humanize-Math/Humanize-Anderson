import Critical.LoopFiniteLow
import Critical.WardExact
import Critical.WardComparison
import Critical.WardUpper

/-! Low-mode measurements follow from one comparison in the
centered L² norm, one scalar mean comparison and the backward
boundary value of that same mean. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return FirstContact PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {C : ℝ} {i : Cutoff} {Z : KineticMatrix}

open FirstContact.Outer
local notation "μ" => (P : Measure Ω)

def centeredRead (P : ProbabilityMeasure Ω) (F : Ω → ℂ) (x : Ω) :=
  F x - ∫ y, F y ∂(P : Measure Ω)

structure CenterEstimate (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff)
    (e : Endpoint) (Q : KineticMatrix) (x : Body) (K N δ : ℝ) (F : Ω → ℂ) : Prop where
  integrable : Integrable F μ
  moment : Integrable (fun z => ‖centeredRead P F z‖^2) μ
  measured : (∫ z, ‖centeredRead P F z‖^2 ∂μ) = e.b₀
  backward : |e.microscopicSquare*(∫ z, F z ∂μ).re+e.D/8*e.b₀| ≤ e.q*(K*N^(-δ))/6144
  approximation : ∀ᶠ s in atTop,
    let A := cubicRaw m W i Q e.microscopicSquare x.2.1 e.q x.1 s
    |e.microscopicSquare*((∫ z, F z ∂μ).re-(∫ z, A z ∂μ).re)| ≤ e.q*(K*N^(-δ))/6144 ∧
    Integrable (fun z => ‖centeredRead P F z - centeredRead P A z‖^2) μ ∧
    (∫ z, ‖centeredRead P F z - centeredRead P A z‖^2 ∂μ) ≤ e.q*(e.q*N^(-δ)/16384)^2

theorem CenterEstimate.compare {F : Ω → ℂ} (h : CenterEstimate m W i e Q x K N δ F)
    (hn : 4096 ≤ N) (hd : 0 < δ) (hk : 1 ≤ K) (hq : e.q ≤ 64/N)
    (hg : x.2.1^2 = e.q)
    (hu : ∀ s, varianceActual m W i Q e.microscopicSquare x.2.1 e.q x.1 s ≤ 2*e.q)
    (hv : ∀ s, |varianceActual m W i Q e.microscopicSquare x.2.1 e.q x.1 s -
          variancePoly m W i e Q x.1 s| ≤ e.q^2*N^(-δ)/3072) :
    FiniteRemainder m W i e Q x.1 (K/256) (N^(-δ)) := by
  have hn' : 0 < N := by linarith only [hn]
  have hq' := e.hq
  have hp : 0 < N^(-δ) := by positivity
  have hk' : e.q ≤ 1 := hq.trans ((div_le_iff₀ hn').mpr (by linarith only [hn]))
  have he : e.q*N^(-δ)/16384 ≤ 1 := by
    have hm : N^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith only [hn]) (by linarith only [hd])
    linarith only [mul_le_one₀ hk' hp.le hm]
  refine ⟨e.microscopicSquare*(∫ z, F z ∂μ).re,h.backward.trans_eq (by ring),?_⟩
  filter_upwards [h.approximation] with s h'
  dsimp only [centeredRead] at h'
  simp_rw [raw_center] at h'
  obtain ⟨ha,hb,hc⟩ := h'
  constructor
  · rw [← raw_scalar m W i e x.2.1 x.1 s,← mul_sub]
    exact ha.trans_eq (by ring)
  have hh := Wick.variance_bound (by positivity) he h.moment
    (cubic_int m W i hg x.1 s) hb (hu s) hc
  rw [h.measured] at hh
  refine (abs_sub_le _ _ _).trans ((add_le_add hh (hv s)).trans ?_)
  have ha' := mul_le_mul_of_nonneg_right hk (show 0 ≤ e.q^2*N^(-δ) by positivity)
  linarith only [ha',show 0 ≤ e.q^2*N^(-δ) by positivity]

end Critical.Trajectory
