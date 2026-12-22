import PaperAlignment.ReadoutFormula

/-! Part II, §19. The same countable tests for every sample. The zero
extension of paperJ before heat separation is included in measurability. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
set_option maxHeartbeats 850000

theorem paperJ_bounded (n : ℕ) (b β ι N : ℝ) :
    Continuous (paperJ n b β ι N) ∧ ∃ C : ℝ, ∀ x, |paperJ n b β ι N x| ≤ C := by
  let d := Real.exp (-β*N)
  let r := Real.exp (-b*N)
  let z := Real.exp (-ι*N)
  by_cases h : 2*r^2 ≤ d^2
  · have hr : 0 < r := Real.exp_pos _
    have hd : 0 < d := Real.exp_pos _
    have hz : 0 < z := Real.exp_pos _
    let p : Data := heatData n (β*N) r d z hr hd h hz (ReadoutHeat.X r)
      (ReadoutHeat.realX r) (ReadoutHeat.C r) (ReadoutHeat.Cpos r) (ReadoutHeat.smooth hr)
    have he : paperJ n b β ι N = p.read := by
      funext x
      rw [Data.read_paperSum]
      have hK : p.K = 1 - Real.exp (-(d^2)) := heatData_K _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [hK]
      unfold paperJ
      dsimp only
      rw [dif_pos h]
      rfl
    rw [he]
    exact ⟨p.continuous,p.supBound,p.read_bound⟩
  · have he : paperJ n b β ι N = fun _ => 0 := by
      funext x
      unfold paperJ
      dsimp only
      exact dif_neg h
    rw [he]
    exact ⟨continuous_const,0,fun _ => le_of_eq abs_zero⟩

def b (j : ℕ) : ℝ := (2^j : ℝ)⁻¹
def beta (j : ℕ) : ℝ := b j / 1000000000
def iota (j : ℕ) : ℝ := beta j / 2000

theorem exponents (j : ℕ) :
    0 < iota j ∧ iota j < beta j ∧ beta j < b j ∧
    40*iota j < (beta j/10)/4 ∧ 12*beta j < ((25001:ℝ)-1)*iota j := by
  have hb : 0 < b j := by unfold b; positivity
  unfold iota beta
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem b_zero : Tendsto b atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp scale_tendsto

def massReadout (j k : ℕ) := paperJ 25001 (b j) (beta j) (iota j) (scale k)

theorem massReadout_continuous (j k : ℕ) : Continuous (massReadout j k) :=
  (paperJ_bounded _ _ _ _ _).1

theorem massReadout_bounded (j k : ℕ) : ∃ C : ℝ, ∀ x, |massReadout j k x| ≤ C :=
  (paperJ_bounded _ _ _ _ _).2

theorem massReadout_integrable (ν : Law) (j k : ℕ) :
    Integrable (massReadout j k) (ν : Measure Fourier) := by
  obtain ⟨C,hC⟩ := massReadout_bounded j k
  exact (integrable_const C).mono' (massReadout_continuous j k).measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hC x))

end Critical.Single
