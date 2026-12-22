import Critical.MaskReading
import Critical.TransitEndRitz

noncomputable section
namespace Critical.Shield.Local
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance transitFrozenMeasInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

variable {a : RealAxis.HeatSymbol} {A T : Hamiltonian}
    {t δ r K : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}

theorem RelativeInsertion.sample (h : RelativeInsertion a A t T K)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ K) {v : UnitTorusDomain}
    (hv : close a A t S p v (r^2)) :
    |derivative a A t δ S p (Screen.form T) + Screen.form T v/t| ≤
      K*(2+4*(value a A t S p+1))*r/t := by
  let f := (maximizing S p ht hd hg).choose
  have hf : Maximizing a A t S p f := (maximizing S p ht hd hg).choose_spec
  unfold derivative
  rw [dif_pos (And.intro ht (And.intro hd hg)),← add_div,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply le_of_tendsto (((h.cauchy ht hd hg hk hf).tendsto_limUnder.add_const
    (Screen.form T v)).abs)
  filter_upwards [hf.2.eventually (lt_mem_nhds
    (show value a A t S p-r^2 < value a A t S p from sub_lt_self _ (by positivity)))]
      with n hn
  have hu : close a A t S p (f n) (r^2) := ⟨hf.1 n,by linarith only [hn]⟩
  simpa only [neg_add_eq_sub] using h.polar hv hu ht hd hg hr hr' hk

variable {Z : Type} [MeasurableSpace Z] (b : Sample Z) (z : Z)
  (w : ℝ) (P : UnitTorus → UnitTorusL2)

/-- A dense sequence on the common graph domain suffices to measure the
directional derivative. No choice of a measurable optimizer is assumed. -/
theorem derivative_measurable (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form (b.A z)) t δ)
    (h : RelativeInsertion a (b.A z) t T K) (hk : 0 ≤ K)
    (hT : Continuous (fun f => T (Graph.ofSource f))) (hp : Measurable P) :
    Measurable fun x => derivative a (b.A z) t δ (testing w x) (P x) (Screen.form T) := by
  classical
  letI := separableSpace_unitTorusL2
  let B := fun _ : ℝ => True
  haveI : Nonempty (Graph.Test w B) := by
    obtain ⟨u,hu,-⟩ := zero a 0 t (testing w 0) 0
    exact (Graph.exists_trial (P := B) hu trivial).nonempty
  obtain ⟨q,hq⟩ := Graph.dense w B
  let F (x : UnitTorus) (f : Graph.Test w B) := trial a (b.A z) t (P x) (Graph.trial x f)
  let V (x : UnitTorus) := value a (b.A z) t (testing w x) (P x)
  have hc (x) : Continuous (F x) :=
    (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.inner (𝕜 := ℂ) (Graph.continuous_trial w B x)))).sub
        (Graph.continuous_level b a t w B z x)
  have hm (j : ℕ) : Measurable (fun x => F x (q j)) := by
    have hpair : Continuous (fun v : UnitTorusL2 × UnitTorusL2 => (⟪v.1,v.2⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
    exact (measurable_const.mul (hpair.measurable.comp
      (hp.prodMk (Graph.measurable_trial (q j))))).sub
        (Graph.continuous_level_center b a t z (q j)).measurable
  have hV : Measurable V := by
    have he := ((measurable b a t w P hp).comp
      (show Measurable fun x : UnitTorus => (z,x) from measurable_const.prodMk measurable_id)).mul_const t
    simpa only [Function.comp_def,reading,div_mul_cancel₀ _ ht.ne'] using he
  let u (n : ℕ) := 1/((n:ℝ)+1)
  let H (n j : ℕ) (x : UnitTorus) := V x - (u n)^2 < F x (q j)
  have hh (n : ℕ) (x : UnitTorus) : ∃ j, H n j x := by
    by_contra! h'
    have h₀ (f) : F x f ≤ V x - (u n)^2 := hq.induction_on
      (p := fun g => F x g ≤ V x - (u n)^2) f (isClosed_le (hc x) continuous_const)
      (fun j => le_of_not_gt (h' j))
    have h₁ : V x ≤ V x - (u n)^2 := by
      refine csSup_le ⟨0,zero a (b.A z) t (testing w x) (P x)⟩ ?_
      rintro _ ⟨g,hg',rfl⟩
      obtain ⟨f,rfl⟩ := Graph.exists_trial (P := B) hg' trivial
      exact h₀ f
    exact not_lt.mpr h₁ (sub_lt_self _ (by unfold u; positivity))
  let Y (j : ℕ) (x : UnitTorus) := -(Screen.form T (Graph.trial x (q j))/t)
  have hY (j : ℕ) : Measurable (Y j) := by
    have hh' : Continuous (fun x => T (Graph.trial x (q j))) :=
      hT.comp (continuous_unitTorusTranslation (q j).val)
    exact ((Complex.continuous_re.comp (hh'.inner (Graph.continuous_center (q j)))).measurable.div_const _).neg
  let G (n : ℕ) (x : UnitTorus) := Y (Nat.find (hh n x)) x
  have hG (n) : Measurable (G n) :=
    Measurable.find hY (fun j => measurableSet_lt (hV.sub_const _) (hm j)) (hh n)
  apply measurable_of_tendsto_metrizable hG
  refine tendsto_pi_nhds.mpr ?_
  intro x
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hv : Tendsto (fun n => K*(2+4*(V x+1))*u n/t) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (hu.const_mul (K*(2+4*(V x+1)))).div_const t
  filter_upwards [hv.eventually (gt_mem_nhds he)] with n hn
  let f := Graph.trial x (q (Nat.find (hh n x)))
  have hf : close a (b.A z) t (testing w x) (P x) f (u n ^ 2) := by
    have hi : V x - (u n)^2 < F x (q (Nat.find (hh n x))) := Nat.find_spec (hh n x)
    exact ⟨Graph.supported _ _,(sub_le_comm.mp hi.le)⟩
  have ht' : 0 < u n := by unfold u; positivity
  have hu' : u n ≤ 1 := by
    rw [show u n = 1/((n:ℝ)+1) from rfl,div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [dist_comm,Real.dist_eq]
  change |derivative _ _ _ _ _ _ _ - -(Screen.form T f/t)| < ε
  rw [sub_neg_eq_add]
  exact (h.sample ht hd hg ht' hu' hk hf).trans_lt hn

end Critical.Shield.Local
