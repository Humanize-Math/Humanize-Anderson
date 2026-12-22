import Critical.TransitHeatTileIndex
import Critical.TransitHeatFace
import Critical.TransitCloudSpill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudLagInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}



private theorem lag_length (s : Gauge W φ m B A)
    {k : ℕ} (hk : k < s.grid.k) :
    s.grid.t k = (1+q.setup.g)^k*s.grid.t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← s.grid.full k hk,ih (Nat.lt_of_succ_lt hk),pow_succ',mul_assoc]

theorem lag_step (m : Method q.setup) :
    ∃ T : ℕ, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {y : ℝ} (_p : s.Shot y),
    -A/100 ≤ y → ∃ k : ℕ, k+2 < s.grid.k ∧ s.grid.firstFace y ≤ k+T ∧
      (A^2+1)*Real.sqrt (s.grid.t (k+1)) ≤ 1 ∧ s.grid.logPoint (k+2) < y ∧
      s.grid.logPoint (k+2) ≤ -β*(A+1) := by
  have hg := q.setup.ratio
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (Real.exp 4) (lt_add_of_pos_right (1:ℝ) hg)
  let T := l+2
  refine ⟨T,?_⟩
  filter_upwards [late_tile (W:=W) (φ:=φ) (m:=m) (B:=B) 1,
    eventually_gt_atTop ((1+q.setup.g)^T),Room.polynomial_margin 2 2 q.beta]
    with A hs hA hr s y p hy
  obtain ⟨j,hj,_,ht⟩ := hs p hy
  have hj' := p.inside hj
  rw [lag_length s hj',pow_one] at ht
  have hb : T < j+1 := by
    have hu := le_of_mul_le_mul_right ht (s.grid.pos 0)
    exact lt_of_not_ge fun h => not_le_of_gt hA (hu.trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hg.le) h))
  let k := j+1-T
  have hk : k+2+l = j+1 := by unfold k; unfold T at *; omega
  have hk' : k+2 < s.grid.k := (Nat.le.intro hk).trans_lt hj'
  have hh : s.grid.t (j+1) = (1+q.setup.g)^l * s.grid.t (k+2) := by
    rw [lag_length s hj',lag_length s hk',← hk,add_comm (k+2) l,pow_add,mul_assoc]
  have hw : s.grid.logPoint (k+2) + 2 ≤ s.grid.logPoint (j+1) := by
    rw [Mesh.logPoint,Mesh.logPoint,min_eq_left hk'.le,min_eq_left hj'.le,
      Real.log_sqrt (s.grid.pos _).le,Real.log_sqrt (s.grid.pos _).le]
    have he := Real.log_le_log (mul_pos (Real.exp_pos 4) (s.grid.pos (k+2)))
      ((mul_le_mul_of_nonneg_right hl.le (s.grid.pos _).le).trans_eq hh.symm)
    rw [Real.log_mul (Real.exp_pos _).ne' (s.grid.pos _).ne',Real.log_exp] at he
    linarith only [he]
  have h₀ : s.grid.logPoint (j+1) ≤ y := hj ▸ p.arc.1
  have h₁ : y ≤ -β*A := by
    have hu := p.arc.2.trans (s.grid.log_terminal _)
    rw [Mesh.logPoint,min_self,s.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp] at hu
    linarith only [hu]
  refine ⟨k,hk',by rw [hj]; exact le_of_eq (by unfold T; omega),?_,
    by linarith only [hw,h₀],by linarith only [hw,h₀,h₁,q.short]⟩
  have h₂ : Real.sqrt (s.grid.t (k+1)) ≤ Real.exp (-β*A) := by
    have hu := Real.sqrt_le_sqrt (s.grid.last (k+1) (Nat.le_of_succ_le hk'.le))
    rw [Real.sqrt_eq_rpow (Real.exp _),← Real.exp_mul] at hu
    exact hu.trans_eq (by congr 1;ring)
  rw [neg_zero,zero_mul,Real.exp_zero] at hr
  exact (mul_le_mul (by nlinarith only [s.large] : A^2+1 ≤ 2*A^2)
    h₂ (Real.sqrt_nonneg _) (by positivity)).trans hr


end Gauge
end Critical.Shield.Method.Vary
