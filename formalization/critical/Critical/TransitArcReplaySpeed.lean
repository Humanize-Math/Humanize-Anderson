import Critical.TransitArcReplayBegin
import Critical.TransitArcCellNatural

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplaySpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}

private theorem shifted_derivative {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} {v : H} (hf : HasDerivAt f v r) (σ : ℝ) :
    HasDerivAt (fun h => f (shiftBy r σ h)) (σ⁻¹ • v) 0 := by
  have hc : HasDerivAt (shiftBy r σ) σ⁻¹ 0 := by
    simpa only [shiftBy,one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const σ⁻¹).const_add r)
  exact (show HasDerivAt f v (shiftBy r σ 0) by simpa [shiftBy] using hf).scomp _ hc

private theorem shifted_dist {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} {v : H} (hf : HasDerivAt f v r) (hv : ‖σ⁻¹ • v‖ < X) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), dist (f (shiftBy r σ u)) (f r) ≤ X*u := by
  have hd := (hasDerivAt_iff_tendsto_slope.mp (shifted_derivative hf σ)).norm
  filter_upwards [self_mem_nhdsWithin,
    (hd.eventually (ge_mem_nhds hv)).filter_mono (nhdsGT_le_nhdsNE (0:ℝ))] with u hu he
  have hp : 0 < u := hu
  rw [slope_def_module,norm_smul,Real.norm_eq_abs,sub_zero,abs_inv,abs_of_pos hp,
    inv_mul_le_iff₀ hp,mul_comm u] at he
  simpa only [dist_eq_norm,shiftBy,zero_mul,add_zero] using he

theorem Line.short_dist (hf : g.Line b r l) (hn : 1 ≤ N) (hj : 800 < J)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      let x := b r
      let x' := b (shiftBy r σ u)
      |x'.1-x.1| ≤ J/(Real.exp (-M))^2*u ∧ |x'.2.1-x.2.1| ≤ J*u := by
  have h₀ : ‖σ⁻¹ • deriv (fun v => (b v).1) r‖ < J/(Real.exp (-M))^2 := by
    unfold cellMassSpeed at hm
    have hh := hm.trans_le (div_le_self (by linarith only [hj])
      (Real.one_le_rpow hn (by norm_num)))
    rw [abs_mul,abs_of_nonneg (sq_nonneg (Real.exp (-M)))] at hh
    rw [smul_eq_mul,Real.norm_eq_abs,lt_div_iff₀ (by positivity)]
    exact hh
  have h₁ : ‖σ⁻¹ • l‖ < J := by
    rw [smul_eq_mul,Real.norm_eq_abs]
    exact (hl.trans (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hn))).trans_lt hj
  filter_upwards [shifted_dist hf.mass.hasDerivAt h₀,shifted_dist hf.smooth h₁]
    with u hm' hl'
  rw [Real.dist_eq] at hm' hl'
  exact ⟨hm',hl'⟩

theorem Line.replay_dist (hf : g.Line b r l) (hn : 1 ≤ N) (hj : 800 < J)
    (hJ : J < E) (he : E = Real.exp (2*M))
    (hσ : 0 < σ) (hL : ‖L‖ ≤ 1) (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      let x := b r
      let x' := b (shiftBy r σ u)
      dist ((-M,x',0) : ℝ × State × State) (-M,x,0) ≤ E^2*u ∧
      ∀ i j, |u⁻¹| * |G x' i j-G x i j| ≤ 2 := by
  have hp : 1 ≤ E := by linarith only [hj,hJ]
  have h₀ : ‖σ⁻¹ • deriv (fun v => (b v).1) r‖ < E^2 := by
    unfold cellMassSpeed at hm
    have hh := hm.trans_le (div_le_self (by linarith only [hj])
      (Real.one_le_rpow hn (by norm_num)))
    rw [abs_mul,abs_of_nonneg (sq_nonneg (Real.exp (-M))),show (Real.exp (-M))^2 = E⁻¹ by
      rw [he,Real.exp_neg,inv_pow,two_mul,Real.exp_add,sq],← div_eq_mul_inv,
      div_lt_iff₀ (zero_lt_one.trans_le hp)] at hh
    rw [smul_eq_mul,Real.norm_eq_abs,sq]
    exact hh.trans (mul_lt_mul_of_pos_right hJ (zero_lt_one.trans_le hp))
  have h₁ : ‖σ⁻¹ • l‖ < E^2 := by
    rw [smul_eq_mul,Real.norm_eq_abs]
    have hu := hl.trans (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hn))
    nlinarith only [hu,hj,hJ,hp]
  have h₂ : ‖σ⁻¹ • σ • L‖ < 2 := by
    rw [inv_smul_smul₀ hσ.ne']; linarith only [hL]
  filter_upwards [self_mem_nhdsWithin,shifted_dist hf.mass.hasDerivAt h₀,
    shifted_dist hf.smooth h₁,shifted_dist hd h₂] with u hu hm' hl' hd'
  have hu' : 0 < u := hu
  intro x x'
  constructor
  · have hh : 2 ≤ E^2 := by nlinarith only [hj,hJ,hp]
    rw [Prod.dist_eq,dist_self,Prod.dist_eq,dist_self,Prod.dist_eq,Prod.dist_eq]
    exact max_le (by positivity) (max_le
      (max_le hm' (max_le hl' (hd'.trans (mul_le_mul_of_nonneg_right hh hu'.le)))) (by positivity))
  intro i j
  rw [abs_inv,abs_of_pos hu',inv_mul_le_iff₀ hu',mul_comm u]
  refine le_trans ?_ hd'
  simp only [G,Matrix.of_apply,add_sub_add_left_eq_sub,dist_eq_norm]
  exact (Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm (kinetic x'-kinetic x) (Trajectory.Body.index i j))

end Gauge
end Critical.Shield.Method.Vary
