import Critical.MeterEnvelope
import Critical.LocalUpperBound

/-! Stability of the first variation under a Dirichlet compression.
The inserted form is only assumed relatively bounded. In particular
it can contain an unbounded variation of the kinetic energy. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout VaryMatrix
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance transitEndRitzInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {a : RealAxis.HeatSymbol} {A T : Hamiltonian}
    {t δ r K ε : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}
    {u v : UnitTorusDomain}

def RelativeInsertion (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ) (T : Hamiltonian)
    (K : ℝ) : Prop :=
  ∀ u, |Screen.form T u| ≤ K * energy a A t u

theorem RelativeInsertion.polar (h : RelativeInsertion a A t T K)
    (hu : close a A t S p u (r^2)) (hv : close a A t S p v (r^2))
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ K) :
    |Screen.form T u - Screen.form T v| ≤ K*(2+4*(value a A t S p + 1))*r := by
  have he (f) : rate a (A+T) a A t 1 f = Screen.form T f := by
    simp only [rate,energy,Screen.level,Screen.form,LinearMap.add_apply,
      inner_add_left,Complex.add_re,div_one]
    ring
  rw [← he u,← he v]
  exact hu.polar hv ht hd hg hr hr' hk (fun f => by rw [he]; exact h f)

theorem RelativeInsertion.cauchy (h : RelativeInsertion a A t T K)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (hk : 0 ≤ K) {f : ℕ → UnitTorusDomain} (hf : Maximizing a A t S p f) :
    CauchySeq (fun n => -Screen.form T (f n)) := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  let L := K*(2+4*(value a A t S p + 1))
  let r := min 1 (ε/(|L|+1))
  have hr : 0 < r := by unfold r; positivity
  have hs : L*r < ε := by
    have hu : L < |L|+1 := by linarith only [le_abs_self L]
    exact (mul_lt_mul_of_pos_right hu hr).trans_le
      ((le_div_iff₀' (by positivity)).mp (min_le_right _ _))
  have hb : ∀ᶠ n in atTop, close a A t S p (f n) (r^2) := by
    filter_upwards [hf.2.eventually (lt_mem_nhds
      (show value a A t S p-r^2 < value a A t S p from sub_lt_self _ (by positivity)))]
        with n hn
    exact ⟨hf.1 n,by linarith only [hn]⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 hb
  refine ⟨m,fun i hi j hj => ?_⟩
  rw [Real.dist_eq,neg_sub_neg]
  exact (h.polar (hm _ hj) (hm _ hi) ht hd hg hr (min_le_left _ _) hk).trans_lt hs

private theorem all_supported (v : UnitTorusDomain) : Screen.Supported v Set.univ :=
  .of_forall fun _ hn => False.elim (hn (Set.mem_univ _))

theorem global_trial (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hv : op a A t v = p) :
    value a A t Set.univ p = trial a A t p v := by
  refine le_antisymm (csSup_le ⟨0,zero a A t Set.univ p⟩ ?_)
    (test Set.univ p ht hd hg (all_supported v))
  rintro _ ⟨u,_,rfl⟩
  have hh : ⟪op a A t u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),op a A t v⟫_ℂ := by
    rw [op_apply,op_apply,inner_add_left,inner_add_right,hs]
    congr 1
    unfold Screen.corr
    exact a.sym_L _ _ _
  have hn : 0 ≤ energy a A t (u-v) :=
    (mul_nonneg (div_nonneg hd.le ht.le) (sq_nonneg _)).trans (hg _)
  rw [energy_eq,map_sub,Submodule.coe_sub,inner_sub_left,inner_sub_right,
    inner_sub_right,hh,hv,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    ← inner_conj_symm (u:UnitTorusL2) p,Complex.conj_re] at hn
  rw [trial_eq,trial_eq,hv]
  linarith only [hn]

/-- Comparison with an actual solution on the whole torus.
The scale (r) is the square root of the allowed loss in energy. -/
theorem RelativeInsertion.compare (h : RelativeInsertion a A t T K)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ K)
    (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hv : op a A t v = p)
    (he : trial a A t p v - value a A t S p < r^2) :
    |derivative a A t δ S p (Screen.form T) + Screen.form T v/t| ≤
      K*(2+4*(trial a A t p v+1))*r/t := by
  let f := (maximizing S p ht hd hg).choose
  have hf : Maximizing a A t S p f := (maximizing S p ht hd hg).choose_spec
  unfold derivative
  rw [dif_pos (And.intro ht (And.intro hd hg)),← add_div,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply le_of_tendsto (((h.cauchy ht hd hg hk hf).tendsto_limUnder.add_const
    (Screen.form T v)).abs)
  filter_upwards [hf.2.eventually (lt_mem_nhds (show trial a A t p v-r^2 <
    value a A t S p by linarith only [he]))] with n hn
  have hu : close a A t Set.univ p (f n) (r^2) :=
    ⟨all_supported _,by rw [global_trial ht hd hg hs hv];linarith only [hn]⟩
  have hv' : close a A t Set.univ p v (r^2) :=
    ⟨all_supported _,by rw [global_trial ht hd hg hs hv,sub_self];exact sq_nonneg _⟩
  have hh := h.polar hv' hu ht hd hg hr hr' hk
  rw [global_trial ht hd hg hs hv] at hh
  simpa only [neg_add_eq_sub] using hh

end Critical.Shield.Local
