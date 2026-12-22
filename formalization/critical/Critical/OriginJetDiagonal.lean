import Critical.MeterSlopeNoise

/-! Identification of the diagonal value of any continuous
divided-difference modification against the original white noise. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

private theorem scale_ae (f : RealTorusL2) (c : ℝ) :
    (fun ω => c * W.evaluate f ω) =ᵐ[P] W.evaluate (c • f) := by
  simpa only [Finset.sum_singleton] using W.ae_evaluate_finset_smul ({()} : Finset Unit)
    (fun _ => c) (fun _ => f)

private theorem away {u v : Range a} (hne : (u:ℝ) ≠ v)
    {Z : Ω → Surface a} (h : Coupled φ W Z) (x : UnitTorus) :
    ∀ᵐ ω ∂P, Z ω (u,v) x = (W.evaluate (testRate φ ha (u,v,x)) ω : ℂ) := by
  have hg := scale_ae W (testRate φ ha (u,v,x)) ((u:ℝ)-v)
  rw [testRate_eq] at hg
  filter_upwards [h u v,hg,W.ae_evaluate_sub (test φ ha (u,x)) (test φ ha (v,x)),
    φ.sample_ae W (ha.trans_le u.property.1) x,
    φ.sample_ae W (ha.trans_le v.property.1) x] with ω hw h₁ h₂ h₃ h₄
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hb := DFunLike.congr_fun hw x
  rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,h₃,h₄,Complex.real_smul,
    ← Complex.ofReal_sub] at hb
  rw [hb,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (h₂.trans h₁.symm)

private theorem left_sequence (u : Range a) (hu : a < u) :
    ∃ v : ℕ → Range a, (∀ n, (u:ℝ) ≠ v n) ∧ Tendsto v atTop (𝓝 u) := by
  obtain ⟨x,hx⟩ := (𝓝[<] (u:ℝ)).exists_seq_tendsto
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually (Ioo_mem_nhdsLT hu))
  have hn n := hN (n+N) (Nat.le_add_left N n)
  refine ⟨fun n => ⟨x (n+N),(hn n).1.le,(hn n).2.le.trans u.property.2⟩,
    fun n => (hn n).2.ne',tendsto_subtype_rng.mpr ?_⟩
  exact (hx.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)

variable {φ W}
theorem Coupled.diagonal {Z : Ω → Surface a} (h : Coupled φ W Z)
    (u : Range a) (hu : a < u) (x : UnitTorus) :
    ∀ᵐ ω ∂P, Z ω (u,u) x = (W.evaluate (testRate φ ha (u,u,x)) ω : ℂ) := by
  have ha' := u.property.1.trans u.property.2
  obtain ⟨v,hv,ht⟩ := left_sequence u hu
  obtain ⟨K,hK,hl⟩ := testRate_lip φ ha
  obtain ⟨X,_,hm,hz⟩ := interpolate W hK (show (0:ℝ) < 2 by norm_num) hl
    (J := Index) (grid ha') (cover₂ ha ha') size
  filter_upwards [hz,hm (u,u,x),ae_all_iff.mpr (fun n => hm (u,v n,x)),
    ae_all_iff.mpr (fun n => away φ ha W (hv n) h x)] with ω hc hw he hd
  have hcont : Continuous fun t => Z ω t x := by fun_prop
  have h₀ : Tendsto (fun n => Z ω (u,v n) x) atTop (𝓝 (Z ω (u,u) x)) :=
    (hcont.tendsto (u,u)).comp
      (tendsto_const_nhds.prodMk_nhds ht)
  have h₁ : Tendsto (fun n => (X ((u,v n,x),ω) : ℂ)) atTop (𝓝 (X ((u,u,x),ω) : ℂ)) :=
    (Complex.continuous_ofReal.comp hc).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds))
  rw [← hw]
  exact tendsto_nhds_unique h₀ (h₁.congr (fun n => by rw [he n,hd n]))

end Critical.Shield.RollingNoise.Six
