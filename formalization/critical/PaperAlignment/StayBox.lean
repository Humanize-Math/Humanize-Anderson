import PaperAlignment.StayRegion
import Critical.StayChart
import Critical.ClockDet
import Critical.SeedScale

/-! Any mass can be read using a temporary record width. The outer
estimate then puts it in the fixed record of width 2. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Topology
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
open private abs_sum_diag from Critical.ClockDet

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

/-- The anisotropic working cube and coupling imply the entire
factor-two cutoff corridor. -/
theorem matrix_corridor {i : Cutoff} {G : KineticMatrix}
    (hi : 16384 ≤ i.length) (hG : matrixCube G (1/Real.sqrt i.length))
    (hx : |i.y*Real.sqrt G.det/i.length - 1| ≤ 1/4) :
    matrixCube G (1/8) ∧ Record.Corridor i.length i := by
  let V : KineticMatrix := G - 1
  have ht : 1/Real.sqrt i.length ≤ 1/128 :=
    one_div_le_one_div_of_le (by norm_num)
      ((Real.le_sqrt (by norm_num) i.length_pos.le).mpr (by linarith only [hi]))
  have hv : ∀ a b, |V a b| ≤ 1/128 := fun a b => (hG a b).trans ht
  have hd := TwoLoop.Endpoint.sqrt_det_remainder (V:=V) (by norm_num) (by norm_num) hv
  rw [show 1 + V = G by unfold V; abel] at hd
  have htr : |V.trace| ≤ 4*(1/128) := by
    simpa only [Matrix.trace,Matrix.diag_apply,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
      using abs_sum_diag (v:=fun j => V j j) (fun j => hv j j) Finset.univ
  have hl : 3/4 ≤ Real.sqrt G.det := by linarith only [abs_le.mp hd,abs_le.mp htr]
  have hu : Real.sqrt G.det ≤ 5/4 := by linarith only [abs_le.mp hd,abs_le.mp htr]
  have hy : 0 ≤ i.y := by rw [i.reciprocal]; positivity
  obtain ⟨hl',hu'⟩ := abs_le.mp hx
  have hl'' := (le_div_iff₀ i.length_pos).mp (le_sub_iff_add_le.mp hl')
  have hu'' := (div_le_iff₀ i.length_pos).mp (sub_le_iff_le_add.mp hu')
  refine ⟨fun a b => (hv a b).trans (by norm_num),rfl,?_,?_⟩
  · linarith only [hl'',mul_le_mul_of_nonneg_left hu hy,hi]
  · linarith only [hu'',mul_le_mul_of_nonneg_left hl hy,hi]

theorem fixed_mass_box :
    ∀ᶠ N in atTop, ∀ i : Cutoff, Record.Corridor N i → ∀ c : ℝ,
      |c-1| < (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 →
      |c| ≤ 2*Real.exp (2*N) := by
  have h : ∀ᶠ g : ℝ in 𝓝[>] 0, (threshold φ+1)*g^2 < 1 := by
    have hc : Continuous (fun g : ℝ => (threshold φ+1)*g^2) := by fun_prop
    exact (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [Chart.small_coupling h] with N hn
  intro i hi c hc
  have hb : (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ Real.exp (2*N) := by
    rw [← hi.length,← Seed.inv_sq]
    exact div_le_div_of_nonneg_right (hn i hi).le (sq_nonneg _)
  have he : 1 ≤ Real.exp (2*N) :=
    Real.one_le_exp_iff.mpr (by rw [← hi.length]; linarith only [i.length_pos])
  rw [abs_le]
  constructor <;> linarith only [abs_lt.mp hc,hb,he]

/-- No width restriction on c. A point evaluated here has exactly the
same Hamiltonian as the fixed-width point built after the outer bound. -/
def unrestrictedPoint (i : Cutoff) (c : ℝ) (G : KineticMatrix)
    (hs : ∀ i j, G i j = G j i) (hG : matrixCube G (1/8))
    (hi : Record.Corridor i.length i) :
    Record.Point i.length (|c|/Real.exp (2*i.length)) :=
  ⟨i,c,G,hs,fun i j _ => hG i j,hi,by rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']⟩

theorem x_scalar (i : Cutoff) :
    ((2*Real.pi^2)⁻¹*i.length*(coupling i.strength i.ε)^2)⁻¹-1 =
      i.y*Real.sqrt (1:KineticMatrix).det/i.length-1 := by
  rw [Matrix.det_one,Real.sqrt_one,mul_one,i.reciprocal,inv_pow,mul_inv,mul_inv,
    inv_inv,← inv_pow]
  have hl := i.length_pos
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr hl)
  field_simp [hl.ne',hg.ne']
  ring

end Critical.Trajectory.FirstContact.Outer

