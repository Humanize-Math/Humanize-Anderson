import PaperAlignment.SingleReadout

/-! Part II (readcouple) and (waveobs). Bounded heat sandwich and
the real part of its damped inverse at each of the interpolation nodes. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

def damped (p : Data) (i : ℕ) (x : Fourier) : Operator :=
  p.X x * Ring.inverse (1+p.W (i+1)*p.X x)

theorem damped_continuous (p : Data) (i : ℕ) (hi : i ∈ Finset.range p.n) :
    Continuous (damped p i) := by
  have hp : 0 ≤ p.A^2*p.B^2 := by positivity
  apply LipschitzWith.continuous (K := ⟨p.A^2*p.B^2*p.C, mul_nonneg hp p.Cpos⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := p.nodes (p.realX x)
  have h' := p.nodes (p.realX y)
  rw [dist_eq_norm, damped, damped, (p.paper_inverse x i hi).2, (p.paper_inverse y i hi).2]
  exact (wood_lipschitz (h.bound i hi) (h.unit i hi) (h'.unit i hi)
    (h.inverse i hi) (h'.inverse i hi)).trans
    ((mul_le_mul_of_nonneg_left (p.smooth x y) hp).trans_eq (mul_assoc _ _ _).symm)

def interpolate (p : Data) (u v : UnitTorusL2) (x : Fourier) :=
  ∑ i ∈ Finset.range p.n, ((-1:ℝ)^i * (p.n.choose (i+1):ℝ)) *
    (⟪u,damped p i x v⟫_ℂ).re

theorem interpolate_continuous (p : Data) (u v : UnitTorusL2) :
    Continuous (interpolate p u v) := by
  apply continuous_finset_sum
  intro i hi
  exact continuous_const.mul (Complex.continuous_re.comp
    (continuous_const.inner ((damped_continuous p i hi).clm_apply continuous_const)))

def radius (j k : ℕ) := Real.exp (-Single.b j * scale k)
def upper (j k : ℕ) := Real.exp (-Single.beta j * scale k)^2
def lowerNode (j k : ℕ) := Real.exp (-Single.iota j * scale k)

def probe (j k : ℕ) (u v : UnitTorusL2) : Fourier → ℝ :=
  let r := radius j k
  let R := upper j k
  let z := lowerNode j k
  if h : 2*r^2 ≤ R^2 then
    let hr : 0 < r := Real.exp_pos _
    let p : Data := heatData 25001 (Single.beta j * scale k) r R z hr
      (sq_pos_of_pos (Real.exp_pos _)) h (Real.exp_pos _) (ReadoutHeat.X r)
      (ReadoutHeat.realX r) (ReadoutHeat.C r) (ReadoutHeat.Cpos r) (ReadoutHeat.smooth hr)
    interpolate p u v
  else fun _ => 0

theorem probe_continuous (j k : ℕ) (u v : UnitTorusL2) : Continuous (probe j k u v) := by
  unfold probe
  dsimp only
  split
  · exact interpolate_continuous _ _ _
  · exact continuous_const

def heat (R : ℝ) (p : Grid 4) :=
  (1-Real.exp (-(R^2)*(1+frequency p))) / (1+frequency p)

def cosine (p : Grid 4) : UnitTorusL2 :=
  ((Real.sqrt 2)⁻¹ : ℝ) • (torusOperatorMode 1 p + torusOperatorMode 1 (-p))

def offDiag (j k : ℕ) (p : Grid 4) (x : Fourier) :=
  Real.exp ((radius j k)^2*(1+frequency p/2)) / (heat (upper j k) p * heat (upper j k) 0) *
    probe j k (cosine p) zeroMode x

def diag (j k : ℕ) (p : Grid 4) (x : Fourier) :=
  let K := heat (upper j k) p
  let e := torusOperatorMode 1 p
  (K⁻¹)^2 * (Real.exp ((radius j k)^2*(1+frequency p)) * probe j k e e x - K)

theorem offDiag_continuous (j k : ℕ) (p : Grid 4) : Continuous (offDiag j k p) :=
  continuous_const.mul (probe_continuous _ _ _ _)

theorem diag_continuous (j k : ℕ) (p : Grid 4) : Continuous (diag j k p) :=
  continuous_const.mul ((continuous_const.mul (probe_continuous _ _ _ _)).sub continuous_const)

end Critical.Waves
