import PaperAlignment.CommonPhiVaryBounds

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryApproxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
  {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)

include hj hm in
theorem moving_approximates (ha : ∀ n, PhiPlane s (hH n) (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hv : Tendsto (fun n => (ha n).phase j z) atTop (𝓝 (h.phase j z))) :
    Local.Approximates (decisionMatrix) (h.layer j z) αₙ
      (fun n => (ha n).layer j z) τ := by
  obtain ⟨e,he,he'⟩ := hm
  let η := fun n => ‖(a n).2.1.2.2-w.2.1.2.2‖*s.reserve + ‖(ha n).phase j z-h.phase j z‖
  let price := fun n => 17*η n*(τ/δ₀)+32*e n/τ*(τ/δ₀)
  have hc : Tendsto η atTop (𝓝 0) := by
    have hu := ht.snd_nhds.fst_nhds.snd_nhds.snd_nhds
    simpa only [zero_mul,add_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const
      s.reserve).add (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  have hp : Tendsto price atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,zero_div,add_zero] using ((hc.const_mul 17).mul_const (τ/δ₀)).add
      (((he.const_mul 32).div_const τ).mul_const (τ/δ₀))
  intro ε hε
  filter_upwards [hp.eventually (gt_mem_nhds hε)] with n hn
  have hk : ‖(a n).2.1.2.2-w.2.1.2.2‖*s.reserve ≤ η n := le_add_of_nonneg_right (norm_nonneg _)
  have hh : ‖(ha n).phase j z-h.phase j z‖ ≤ η n :=
    le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)
  have hb := Allowed.movingCompare (hH n) hₐ (ha n).allowed h.allowed hj z
    (he' n).1 (he' n).2 hk hh
  have hb' := Allowed.movingCompare hₐ (hH n) h.allowed (ha n).allowed hj z
    (he' n).1 (fun i k => by rw [abs_sub_comm];exact (he' n).2 i k)
    (η:=η n) (by rwa [norm_sub_rev]) (by rw [norm_sub_rev];exact hh)
  have hh' : 1+price n ≤ 1+ε := add_le_add le_rfl hn.le
  have hd := q.setup.pos
  have ht := s.grid.pos (j+1)
  constructor
  · intro u
    refine (hb' u).trans (mul_le_mul_of_nonneg_right hh' (le_trans ?_ ((ha n).decision_gap hj z u)))
    unfold Screen.mass
    positivity
  intro u
  refine (hb u).trans (mul_le_mul_of_nonneg_right hh' (le_trans ?_ (h.decision_gap hj z u)))
  unfold Screen.mass
  positivity

end PhiPlane
end Critical.Shield.Prescribed
