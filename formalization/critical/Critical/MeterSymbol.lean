import Critical.MeterChord
import Critical.MeterTrack

/-! Differentiation of the kinetic and screening symbols together.
A single summable energy dominates the Fourier series throughout
the chart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix
namespace Gauge
variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

def principalEntry (t : ℝ) (k : Grid 4) (x : Input) :=
  matrixSymbol (G x.2.1) k + correctionSymbol t (matrixSymbol (G x.2.1) k)

theorem Room.entry_eq (h : s.Room w) (t : ℝ) (k : Grid 4) :
    principalEntry t k w = matrixSymbol h.data.G k + correctionSymbol t (matrixSymbol h.data.G k) := by
  rw [Room.data,(values _ _ h.inside).2.2]
  rfl

theorem Room.entry_smooth (h : s.Room w) (ht : 0 < t) (k : Grid 4) :
    ContDiffAt ℝ 1 (principalEntry t k) w := by
  let f (x : Input) := matrixSymbol (G x.2.1) k
  have hc : ContDiff ℝ 1 f := by
    simp only [f,matrixSymbol,matrixForm,G,Matrix.of_apply]
    exact contDiff_const.add (ContDiff.sum (fun i _ => ContDiff.sum (fun l _ =>
      ((contDiff_const.add ((contDiff_apply ℝ ℝ (Trajectory.Body.index i l)).comp
        contDiff_snd.fst.snd.snd)).mul contDiff_const).mul contDiff_const)))
  have hp : 0 < f w := by
    have hh : 0 < matrixSymbol h.data.G k := (matrixHeat _ h.cube).pos k
    rw [Room.data,(values _ _ h.inside).2.2] at hh
    exact hh
  have hh : Real.exp (t*f w) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hp))).ne'
  exact hc.contDiffAt.add (hc.contDiffAt.div
    (((contDiff_const.mul hc).exp).sub contDiff_const).contDiffAt hh)

private theorem compare_entry (h : s.Room w) (g : s.Room u) (ht : 0 < t) (k : Grid 4) :
    principalEntry t k u ≤ 3 * principalEntry t k w := by
  have he (i j) : |g.data.G i j - h.data.G i j| ≤ 1/4 :=
    (abs_sub_le _ ((1:KineticMatrix) i j) _).trans (by
      rw [abs_sub_comm _ (h.data.G i j)]
      linarith only [g.cube i j,h.cube i j])
  rw [g.entry_eq,h.entry_eq,show (3:ℝ)=1+8*(1/4) by norm_num]
  exact symbol_le g.cube h.cube ht (by norm_num) he k

private theorem entry_jump (h : s.Room w) {u' : Input} (g : s.Room u) (l : s.Room u')
    (ht : 0 < t) (k : Grid 4) :
    |principalEntry t k u - principalEntry t k u'| ≤ 24*dist u u' * principalEntry t k w := by
  have hm := compare_entry h l ht k
  have hn := compare_entry h g ht k
  simp only [g.entry_eq,l.entry_eq,h.entry_eq] at hm hn ⊢
  have hh := dist_nonneg (x := u) (y := u')
  have h₁ := symbol_le g.cube l.cube ht hh (g.matrix_dist l) k
  have h₂ := symbol_le l.cube g.cube ht hh
    (fun i j => by rw [abs_sub_comm]; exact g.matrix_dist l i j) k
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁,mul_le_mul_of_nonneg_left hm hh],
    by linarith only [h₂,mul_le_mul_of_nonneg_left hn hh]⟩

def principalRate (t : ℝ) (w v : Input) (f : UnitTorusDomain) :=
  ∑' k : Grid 4, fderiv ℝ (principalEntry t k) w v *
    ‖(torusOperatorFourierBasis 1).repr (f:UnitTorusL2) k‖^2

theorem principal_limit (h : s.Room w) (ha : ∀ n, s.Room (a n))
    (hb : ∀ n, s.Room (b n)) (ht : 0 < t) (ch : Chord θ a b w v)
    (f : UnitTorusDomain) :
    Tendsto (fun n => (VaryMatrix.kinetic (ha n).cube t f -
      VaryMatrix.kinetic (hb n).cube t f) / θ n) atTop (𝓝 (principalRate t w v f)) := by
  let d (k : Grid 4) := ‖(torusOperatorFourierBasis 1).repr (f:UnitTorusL2) k‖^2
  let W (k) := principalEntry t k w * d k
  have hs : HasSum W (VaryMatrix.kinetic h.cube t f) := by
    unfold W
    simp_rw [h.entry_eq]
    exact kinetic_sum h.cube ht f
  let c (n : ℕ) (k) := ((θ n)⁻¹ * (principalEntry t k (a n) - principalEntry t k (b n))) * d k
  refine (tendsto_tsum_of_dominated_convergence (f := c)
    (hs.summable.mul_left (24*(‖v‖+1))) ?_ ?_).congr (fun n => ?_)
  · intro k
    exact (ch.map ((h.entry_smooth ht k).hasStrictFDerivAt le_rfl)).vel.mul_const (d k)
  · filter_upwards [ch.ne,ch.bound] with n hn hg
    intro k
    have hp : 0 ≤ principalEntry t k w := by
      rw [h.entry_eq]
      have h₀ : 0 < matrixSymbol h.data.G k := (matrixHeat _ h.cube).pos k
      exact add_nonneg h₀.le (correctionSymbol_pos ht h₀).le
    have hl := entry_jump h (ha n) (hb n) ht k
    rw [dist_eq_norm] at hl
    have hd : 0 ≤ d k := sq_nonneg _
    unfold c
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hd,abs_mul,abs_inv]
    unfold W
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (abs_pos.mpr hn)).mpr ?_) hd
    exact (hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
      (by norm_num : (0:ℝ) ≤ 24)) hp)).trans_eq (by ring)
  · have hh := ((kinetic_sum (ha n).cube ht f).sub
      (kinetic_sum (hb n).cube ht f)).div_const (θ n)
    exact (hh.congr_fun (fun k => by
      dsimp only [c,d]
      rw [(ha n).entry_eq,(hb n).entry_eq,← sub_mul,div_eq_inv_mul,← mul_assoc])).tsum_eq

end Gauge
end Critical.Shield.Method.Vary
