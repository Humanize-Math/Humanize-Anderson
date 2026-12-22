import PaperAlignment.FiniteConstant

/-! The Fourier normalization in the finite part of the clock. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

variable {ℓ : ℝ}

def bubble (m : UnitTorusMollifier) (ℓ : ℝ) (Q : Entries) : ℝ :=
  2 / (2*Real.pi)^4 * ∫ p : X, ((spectrum m p)^2 + spectrum m p) *
    ((1-Real.exp (-(ℓ^2)*matrixForm (Matrix.of Q) p))^2 / (matrixForm (Matrix.of Q) p)^2)

def factor : ℝ := 4 / (2*Real.pi)^4
def B (m : UnitTorusMollifier) (Q : Entries) : ℝ := factor * constantTerm m Q
def d (Q : Entries) := d₀ / Real.sqrt (tensor Q).det
def C (m : UnitTorusMollifier) (Q : Entries) := 5/8 - B m Q / d Q

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem d_eq (Q : Entries) : d Q = 2*factor * lead Q := by
  unfold d d₀ factor lead
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

theorem d_pos (hQ : Q ∈ interior) : 0 < d Q :=
  div_pos d₀_range.1 (tensor_positive hQ)

theorem B_smooth : ContDiffOn ℝ ∞ (B m) interior := contDiffOn_const.mul (constant_smooth m)
theorem d_smooth : ContDiffOn ℝ ∞ d interior := by
  simp_rw [show d = fun Q => 2*factor*lead Q from funext d_eq]
  exact contDiffOn_const.mul lead_smooth

theorem C_smooth : ContDiffOn ℝ ∞ (C m) interior :=
  contDiffOn_const.sub ((B_smooth m).div d_smooth fun _ h => (d_pos h).ne')

theorem C_origin : C m origin = 5/8 - profilePart m / 2 := by
  rw [C,d_eq,lead_origin,B,constant_origin]
  have hp := factor_pos
  field_simp
  ring

theorem bubble_eq (hℓ : 1 ≤ ℓ) (hQ : Q ∈ cube) :
    bubble m ℓ Q = factor * clipped m (ℓ^2) Q := by
  rw [bubble,clipped_eq m (one_le_pow₀ hℓ) hQ]
  have hh (p : X) : (spectrum m p)^2 + spectrum m p = 2 * density m p := by
    unfold density; ring
  simp_rw [hh,mul_assoc,integral_const_mul]
  unfold factor
  ring

theorem bubble_smooth (hℓ : 1 ≤ ℓ) : ContDiffOn ℝ ∞ (bubble m ℓ) cube :=
  (contDiffOn_const.mul (clipped_smooth m (one_le_pow₀ hℓ (n:=2)))).congr
    (fun _ hx => bubble_eq m hℓ hx)

theorem bubble_split (hℓ : 1 ≤ ℓ) (hQ : Q ∈ interior) :
    bubble m ℓ Q - d Q * Real.log ℓ - B m Q = factor * tail m (ℓ^2) Q := by
  have he := split m (one_le_pow₀ hℓ (n:=2)) hQ
  rw [Real.log_pow,Nat.cast_ofNat] at he
  rw [bubble_eq m hℓ (interior_cube hQ),d_eq,B]
  linear_combination factor * he

theorem B_limit (hQ : Q ∈ interior) :
    Tendsto (fun ℓ => bubble m ℓ Q - d Q * Real.log ℓ) atTop (𝓝 (B m Q)) := by
  have he := ((limit m hQ).comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).const_mul factor
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with ℓ hℓ
  simp only [Function.comp_def,bubble_eq m hℓ (interior_cube hQ),d_eq,Real.log_pow,Nat.cast_ofNat]
  ring

end Critical.TwoLoop.Return.FinitePart
