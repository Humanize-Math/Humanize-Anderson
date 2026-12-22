import Critical.ResetIncoming

/-! A one-sided path to every endpoint, including points on a
strength or kinetic boundary. Preserve the normalized strength
and the dimensionless clock exactly. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Topology

def approach (x : Trajectory.Body) (M l : ℝ) : Trajectory.Body :=
  (x.1*Real.exp (2*(l-M)), x.2.1*Real.sqrt M / Real.sqrt l, x.2.2)

variable {A l : ℝ}

theorem approach_cont (x : Trajectory.Body) (M : ℝ) (ha : 0 < A) :
    ContinuousOn (approach x M) (Ici A) := by
  refine ContinuousOn.prodMk (by fun_prop)
    (ContinuousOn.prodMk (continuousOn_const.div Real.continuous_sqrt.continuousOn ?_)
      continuousOn_const)
  exact fun l hl => (Real.sqrt_pos.mpr (ha.trans_le hl)).ne'

theorem arrive (x : Trajectory.Body) (hm : 0 < M) : approach x M M = x := by
  simp [approach,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hm).ne']

theorem safe_approach (hx : Trajectory.Body.Safe β J M x)
    (hl : 0 < l) (hu : l ≤ M)
    (hb : |(approach x M l).1-1| < J*(approach x M l).2.1^2/(Real.exp (-l))^2) :
    Trajectory.Body.Safe β J l (approach x M l) := by
  have hm := hl.trans_le hu
  have hs : (approach x M l).2.1 * Real.sqrt l = x.2.1 * Real.sqrt M := by
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hl).ne'
  have he : (approach x M l).2.1^2 * l = x.2.1^2 * M := by
    have hh := congrArg (fun r : ℝ => r^2) hs
    dsimp only at hh
    rwa [mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hm.le] at hh
  refine ⟨⟨hs.symm ▸ hx.strength,?_,hx.matrix⟩,hb,?_,?_⟩
  · change |x.1*Real.exp (2*(l-M))| ≤ _
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right hx.mass (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,show 2*M+2*(l-M) = 2*l by ring]
  · have hh : G (approach x M l) = G x := rfl
    rw [hh,div_mul_eq_mul_div,div_div,he,← div_div,← div_mul_eq_mul_div]
    exact hx.clock
  exact hx.small.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hl)
    (Real.sqrt_le_sqrt hu))

theorem approach_safe (hx : Trajectory.Body.Safe β J M x) (hm : 0 < M) :
    ∀ᶠ l in 𝓝[<] M, Trajectory.Body.Safe β J l (approach x M l) := by
  have hc : ContinuousAt (approach x M) M :=
    (approach_cont x M (half_pos hm)).continuousAt (Ici_mem_nhds (half_lt_self hm))
  have hs : ContinuousAt (fun l => |(approach x M l).1-1|) M :=
    (hc.fst.sub continuousAt_const).abs
  have he : ContinuousAt (fun l => J*(approach x M l).2.1^2/(Real.exp (-l))^2) M :=
    (continuousAt_const.mul (hc.snd.fst.pow 2)).div (by fun_prop) (by positivity)
  have h := hs.tendsto.eventually_lt he.tendsto (by rw [arrive x hm]; exact hx.bound)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hm),
    h.filter_mono nhdsWithin_le_nhds] with l hl hp hb
  exact safe_approach hx hp (le_of_lt hl) hb

def Slice (β J A M : ℝ) (x : Trajectory.Body) :=
  Icc A M ∩ {l | Trajectory.Body.Safe β J l (approach x M l)}

theorem neighborhood (hx : Trajectory.Body.Safe β J M x)
    (ha : 0 < A) (hl : A < M) :
    M ∈ Slice β J A M x ∧ 𝓝[<] M ≤ 𝓝[Slice β J A M x] M := by
  have hm := ha.trans hl
  refine ⟨⟨⟨hl.le,le_rfl⟩,by change Trajectory.Body.Safe β J M (approach x M M); rwa [arrive x hm]⟩,
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)⟩
  filter_upwards [approach_safe hx hm,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hl)] with l hs h h'
  exact ⟨⟨h',le_of_lt h⟩,hs⟩

end Critical.Shield.Reset
