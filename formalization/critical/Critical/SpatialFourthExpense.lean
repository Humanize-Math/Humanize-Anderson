import Critical.SpatialFourthLimit

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
open Classical
local instance spatialFourthExpenseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

namespace Cloud
open Vary.Gauge.Room.PlaneCost

def toll (J d : ℕ) := 1+(1+(1+(d+1+1)+0+1)*4)*J

theorem toll_pos (J d : ℕ) : 0 < (toll J d:ℝ) := by
  unfold toll
  positivity

theorem exponential_fee (s : Setup β) (hH : 0 ≤ H) (J d : ℕ)
    (hγ : 0 < γ) (ht : (toll J d:ℝ)*γ ≤ 4) :
    ∀ᶠ N in atTop, ∀ {τ : ℝ} (b : Mesh s N τ) (L : ℝ), N ≤ L →
      ∀ V R : ℝ, 0 ≤ V → V ≤ (b.k:ℝ)+1 → 0 ≤ R → R ≤ Real.exp (γ*N)^d+2 →
      (b.k:ℝ)*(Real.exp (5*L)*((V*(2*R+1)^4)^J*Real.exp (-(H+9)*L))) ≤
        Real.exp (-H*N) := by
  have he : Tendsto (fun N : ℝ => Real.exp (γ*N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventual_linear (s.loss.K+1) hγ,
    he.eventually (eventually_ge_atTop 2)] with N hN hlin h₂
  intro τ b L hL V R hV hv hR hr
  let D := Real.exp (γ*N)
  have hc : (b.k:ℝ)+1 ≤ D :=
    (add_le_add b.count hN).trans (by simpa only [add_mul,one_mul] using hlin)
  have hk := Cap.init (Nat.cast_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans hc)
  have hv' := Cap.init hV (hv.trans hc)
  have hp := Cap.init (by norm_num) h₂
  have h₀ : Cap D d (D^d) := ⟨by unfold D; positivity,le_rfl⟩
  have h₁ : Cap D (d+1+1) R := ⟨hR,hr.trans (h₀.add hp h₂).le⟩
  have hr' := ((hp.mul h₁).add (Cap.unit D) h₂).power 4
  have hcap : Cap D (toll J d) ((b.k:ℝ)*(V*(2*R+1)^4)^J) :=
    hk.mul ((hv'.mul hr').power J)
  refine (le_of_eq (show (b.k:ℝ)*(Real.exp (5*L)*((V*(2*R+1)^4)^J*Real.exp (-(H+9)*L))) = (b.k:ℝ)*(V*(2*R+1)^4)^J*
    (Real.exp (5*L)*Real.exp (-(H+9)*L)) by ring)).trans ?_
  refine (mul_le_mul_of_nonneg_right hcap.le (by positivity)).trans ?_
  unfold D
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ht (zero_le_one.trans hN),
    mul_le_mul_of_nonneg_left hL hH,hL]
end Cloud

end Critical.Shield.Method
