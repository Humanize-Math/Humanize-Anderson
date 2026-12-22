import PaperAlignment.FiniteError
import PaperAlignment.FiniteFourierReading
import PaperAlignment.ClockSmooth

/-! The explicit matrix function from the finite-part formula. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Chart FixedMass TwoLoop Body Modes Lifts
open scoped FixedMass Topology ContDiff
open TwoLoop.Return.FinitePart
set_option maxHeartbeats 550000

def clockMatrix (z : MatrixData) : Entries := fun i j => Body.G (0,0,z) i j

theorem clockMatrix_smooth : ContDiff ℝ ∞ clockMatrix := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  exact contDiff_const.add (ContinuousLinearMap.proj (Body.index i j) :
    MatrixData →L[ℝ] ℝ).contDiff

theorem clockMatrix_zero : clockMatrix 0 = origin := by
  funext i j
  simp [clockMatrix,G,origin]

def paperCoefficient (φ : UnitTorusMollifier) := C φ ∘ clockMatrix

theorem coefficient_smooth (φ : UnitTorusMollifier) :
    ContDiffOn ℝ ∞ (paperCoefficient φ) (clockMatrix ⁻¹' interior) :=
  (C_smooth φ).comp clockMatrix_smooth.contDiffOn (fun _ hx => hx)

theorem coefficient_zero (φ : UnitTorusMollifier) :
    paperCoefficient φ 0 = 5/8 - profilePart φ / 2 := by
  rw [paperCoefficient,Function.comp_apply,clockMatrix_zero,C_origin]

theorem clock_explicit (φ : UnitTorusMollifier) : ClockEstimate φ (paperCoefficient φ) := by
  obtain ⟨K₀,h⟩ := clock_uniform_explicit φ
  let b := 5/8 - profilePart φ / 2
  let C := paperCoefficient φ
  have hc : C 0 = b := coefficient_zero φ
  have h₀ : clockMatrix ⁻¹' interior ∈ 𝓝 (0:MatrixData) :=
    (interior_open.preimage clockMatrix_smooth.continuous).mem_nhds
      (show clockMatrix 0 ∈ interior by rw [clockMatrix_zero]; exact origin_mem)
  have hd : DifferentiableAt ℝ C 0 :=
    ((coefficient_smooth φ).contDiffAt h₀).differentiableAt (by simp)
  obtain ⟨A,hA,hv⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp hv.bound
  refine ⟨K₀,?_⟩
  intro K hK δ hδ
  refine ⟨Endpoint.charge (max K 128) + A,?_⟩
  have ht : Tendsto (fun N : ℝ => 1 / Real.sqrt N) atTop (𝓝 0) :=
    by
      simp_rw [Real.sqrt_eq_rpow]
      exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  filter_upwards [h K hK δ hδ,ht.eventually (gt_mem_nhds hr),
    eventually_ge_atTop (1:ℝ)] with N hn hn' hN
  intro L β J x e hl hu hb hx he hw
  have hp := zero_lt_one.trans_le hN
  have hm : ‖kinetic x‖ ≤ 1 / Real.sqrt N :=
    hx.small.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hl))
  have hr' := hf (y := kinetic x) (by rw [dist_zero_right]; exact hm.trans_lt hn')
  simp only [sub_zero, Real.norm_eq_abs,hc] at hr'
  have ht' : 1 / Real.sqrt N ≤ N^(-δ) := by
    rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hδ.2])
  have hg := hr'.trans (mul_le_mul_of_nonneg_left (hm.trans ht') hA.le)
  change |clockError e x L (C (entries (Body.G x)))| ≤ _
  rw [entries_G,add_mul]
  have hw' := hn hl hu hb hx he hw
  rw [show clockError e x L (C (kinetic x)) =
    clockError e x L b - (C (kinetic x)-b) by unfold clockError; ring]
  exact (abs_sub _ _).trans (add_le_add hw' hg)


theorem paper_clock (φ : UnitTorusMollifier) :
    IsOpen (clockMatrix ⁻¹' interior) ∧ (0:MatrixData) ∈ clockMatrix ⁻¹' interior ∧
    ContDiffOn ℝ ∞ (paperCoefficient φ) (clockMatrix ⁻¹' interior) ∧
    ClockEstimate φ (paperCoefficient φ) ∧
    ∀ z ∈ clockMatrix ⁻¹' interior,
      let Q := clockMatrix z
      Tendsto (fun ℓ => bubble φ ℓ Q - Return.d₀/Real.sqrt (Matrix.of Q).det * Real.log ℓ)
        atTop (𝓝 (B φ Q)) ∧ paperCoefficient φ z =
          5/8 - B φ Q / (Return.d₀/Real.sqrt (Matrix.of Q).det) := by
  refine ⟨interior_open.preimage clockMatrix_smooth.continuous,?_,coefficient_smooth φ,
    clock_explicit φ,fun z hz => B_formula φ (Q:=clockMatrix z) hz (Body.symm _)⟩
  change clockMatrix 0 ∈ interior
  rw [clockMatrix_zero]
  exact origin_mem

end Critical.Trajectory
