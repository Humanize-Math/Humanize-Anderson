import PaperAlignment.WavePrice
import PaperAlignment.WaveFiniteTest

/-! Costs of the heat-normalized entries and the clipped variance. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 200000


def probePrice (j k : ℕ) (u v : UnitTorusL2) : ℝ :=
  let r := radius j k
  let R := upper j k
  let z := lowerNode j k
  if h : 2*r^2 ≤ R^2 then
    let hr : 0 < r := Real.exp_pos _
    let p : Data := heatData 25001 (Single.beta j * scale k) r R z hr
      (sq_pos_of_pos (Real.exp_pos _)) h (Real.exp_pos _) (ReadoutHeat.X r)
      (ReadoutHeat.realX r) (ReadoutHeat.C r) (ReadoutHeat.Cpos r) (ReadoutHeat.smooth hr)
    price p u v
  else 0


theorem probe_priced (j k : ℕ) (u v : UnitTorusL2) :
    Priced (probe j k u v) (probePrice j k u v) := by
  unfold probe probePrice
  dsimp only
  split
  · exact interpolate_priced _ _ _
  · constructor <;> intros <;> simp

def offPrice (j k : ℕ) (p : Grid 4) :=
  |Real.exp ((radius j k)^2*(1+frequency p/2)) / (heat (upper j k) p * heat (upper j k) 0)| *
    probePrice j k (cosine p) zeroMode

theorem off_priced (j k : ℕ) (p : Grid 4) :
    Priced (offDiag j k p) (offPrice j k p) := by
  simpa only [abs_zero,add_zero] using ((probe_priced j k (cosine p) zeroMode).linear
    (Real.exp ((radius j k)^2*(1+frequency p/2)) / (heat (upper j k) p * heat (upper j k) 0)) 0)

def diagPrice (j k : ℕ) (p : Grid 4) :=
  let e := torusOperatorMode 1 p
  let K := heat (upper j k) p
  |(K⁻¹)^2 * Real.exp ((radius j k)^2*(1+frequency p))| * probePrice j k e e +
    |-((K⁻¹)^2*K)|

theorem diag_priced (j k : ℕ) (p : Grid 4) :
    Priced (diag j k p) (diagPrice j k p) := by
  let e := torusOperatorMode 1 p
  let K := heat (upper j k) p
  have h := (probe_priced j k e e).linear
    ((K⁻¹)^2 * Real.exp ((radius j k)^2*(1+frequency p))) (-((K⁻¹)^2*K))
  have he : diag j k p = fun x =>
      (K⁻¹)^2 * Real.exp ((radius j k)^2*(1+frequency p)) * probe j k e e x +
        -((K⁻¹)^2*K) := by
    funext x
    unfold diag
    dsimp only
    rw [mul_sub,← mul_assoc ((heat (upper j k) p)⁻¹ ^2),sub_eq_add_neg]
  rw [he]
  exact h

def varPrice (j k : ℕ) :=
  2 * ((∑ p : WaveIndex (2^k), offPrice j k (momentum p)) / ((2^k : ℕ):ℝ)^2)

theorem var_priced (j k : ℕ) (x y : Fourier) :
    |variance j k x - variance j k y| ≤ varPrice j k * dist x y := by
  unfold variance varPrice
  refine (estimate_sum (n := 2^k) (fun p => offDiag j k (momentum p) x)
    (fun p => offDiag j k (momentum p) y)).trans ?_
  rw [mul_assoc,div_mul_eq_mul_div,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun p _ => (off_priced j k (momentum p)).lip x y)) (sq_nonneg _))
    (by norm_num)

end Critical.Waves
