import Critical.TransitFrozenMeas
import Critical.TransitEndRitz

noncomputable section
namespace Critical.Shield.Local
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance annulusFrozenJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 215000

variable {a : RealAxis.HeatSymbol} {A T : Hamiltonian}
    {t δ r K : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}


private theorem frozen_joint_aux {Ω : Type} [MeasurableSpace Ω] (F : Ω → UnitTorus → ℝ)
    (hc : ∀ ω, Continuous (F ω))
    (hm : ∀ y, Measurable (fun ω => F ω y)) : Measurable (Function.uncurry F) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun y ω => F ω y) hc hm
  exact h.comp (show Measurable (@Prod.swap Ω UnitTorus) from measurable_swap)

theorem joint_derivative {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    (b : Sample Z) {g : Ω → Z} (hm₀ : Measurable g)
    {D : Ω → Hamiltonian} {K : Ω → ℝ} (w : ℝ) (P : UnitTorus → UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ)
    (hg : ∀ z, Screen.Lower a (Screen.form (b.A (g z))) t δ)
    (h : ∀ z, RelativeInsertion a (b.A (g z)) t (D z) (K z)) (hk : ∀ z, 0 ≤ K z)
    (hT : ∀ z, Continuous (fun f => D z (Graph.ofSource f)))
    (hD : ∀ f, Measurable (fun z => Screen.form (D z) f))
    (hp : Measurable P) :
    Measurable fun x : Ω × UnitTorus => derivative a (b.A (g x.1)) t δ (testing w x.2)
      (P x.2) (Screen.form (D x.1)) := by
  classical
  letI := separableSpace_unitTorusL2
  let c : Sample Ω := ⟨b.ref,b.V ∘ g,fun f => (b.meas f).comp hm₀,fun z => b.symm (g z)⟩
  let B := fun _ : ℝ => True
  haveI : Nonempty (Graph.Test w B) := by
    obtain ⟨u,hu,-⟩ := zero a 0 t (testing w 0) 0
    exact (Graph.exists_trial (P := B) hu trivial).nonempty
  obtain ⟨q,hq⟩ := Graph.dense w B
  let F (x : Ω × UnitTorus) (f : Graph.Test w B) :=
    trial a (c.A x.1) t (P x.2) (Graph.trial x.2 f)
  let V (x : Ω × UnitTorus) := value a (c.A x.1) t (testing w x.2) (P x.2)
  have hc (x) : Continuous (F x) :=
    (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.inner (𝕜 := ℂ) (Graph.continuous_trial w B x.2)))).sub
        (Graph.continuous_level c a t w B x.1 x.2)
  have hm (j : ℕ) : Measurable (fun x => F x (q j)) := by
    have hpair : Continuous (fun v : UnitTorusL2 × UnitTorusL2 => (⟪v.1,v.2⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
    exact (measurable_const.mul (hpair.measurable.comp
      ((hp.comp measurable_snd).prodMk ((Graph.measurable_trial (q j)).comp measurable_snd)))).sub
        (Graph.measurable_level c a t (q j))
  have hV : Measurable V := by
    have he := (measurable c a t w P hp).mul_const t
    simpa only [Function.comp_def,reading,div_mul_cancel₀ _ ht.ne'] using he
  let u (n : ℕ) := 1/((n:ℝ)+1)
  let H (n j : ℕ) (x : Ω × UnitTorus) := V x - (u n)^2 < F x (q j)
  have hh (n : ℕ) (x : Ω × UnitTorus) : ∃ j, H n j x := by
    by_contra! h'
    have h₀ (f) : F x f ≤ V x - (u n)^2 := hq.induction_on
      (p := fun g => F x g ≤ V x - (u n)^2) f (isClosed_le (hc x) continuous_const)
      (fun j => le_of_not_gt (h' j))
    have h₁ : V x ≤ V x - (u n)^2 := by
      refine csSup_le ⟨0,zero a (c.A x.1) t (testing w x.2) (P x.2)⟩ ?_
      rintro _ ⟨g,hg',rfl⟩
      obtain ⟨f,rfl⟩ := Graph.exists_trial (P := B) hg' trivial
      exact h₀ f
    exact not_lt.mpr h₁ (sub_lt_self _ (by unfold u; positivity))
  let Y (j : ℕ) (x : Ω × UnitTorus) := -(Screen.form (D x.1) (Graph.trial x.2 (q j))/t)
  have hY (j : ℕ) : Measurable (Y j) := by
    have hh (ω : Ω) : Continuous (fun x => -(Screen.form (D ω) (Graph.trial x (q j))/t)) := by
      have hh' : Continuous (fun x => D ω (Graph.trial x (q j))) :=
        (hT ω).comp (continuous_unitTorusTranslation (q j).val)
      exact ((Complex.continuous_re.comp (hh'.inner (Graph.continuous_center (q j)))).div_const _).neg
    have hu (x : UnitTorus) : Measurable (fun ω => -(Screen.form (D ω) (Graph.trial x (q j))/t)) :=
      ((hD _).div_const _).neg
    exact frozen_joint_aux (fun ω x => -(Screen.form (D ω) (Graph.trial x (q j))/t)) hh hu
  let G (n : ℕ) (x : Ω × UnitTorus) := Y (Nat.find (hh n x)) x
  have hG (n) : Measurable (G n) :=
    Measurable.find hY (fun j => measurableSet_lt (hV.sub_const _) (hm j)) (hh n)
  apply measurable_of_tendsto_metrizable hG
  refine tendsto_pi_nhds.mpr ?_
  intro x
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hv : Tendsto (fun n => K x.1*(2+4*(V x+1))*u n/t) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (hu.const_mul (K x.1*(2+4*(V x+1)))).div_const t
  filter_upwards [hv.eventually (gt_mem_nhds he)] with n hn
  let f := Graph.trial x.2 (q (Nat.find (hh n x)))
  have hf : close a (c.A x.1) t (testing w x.2) (P x.2) f (u n ^ 2) := by
    have hi : V x - (u n)^2 < F x (q (Nat.find (hh n x))) := Nat.find_spec (hh n x)
    exact ⟨Graph.supported _ _,(sub_le_comm.mp hi.le)⟩
  have ht' : 0 < u n := by unfold u; positivity
  have hu' : u n ≤ 1 := by
    rw [show u n = 1/((n:ℝ)+1) from rfl,div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [dist_comm,Real.dist_eq]
  change |derivative _ _ _ _ _ _ _ - -(Screen.form (D x.1) f/t)| < ε
  rw [sub_neg_eq_add]
  exact ((h x.1).sample ht hd (hg x.1) ht' hu' (hk x.1) hf).trans_lt hn

end Critical.Shield.Local
