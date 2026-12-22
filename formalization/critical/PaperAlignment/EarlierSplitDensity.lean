import PaperAlignment.EarlierSplitCost
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! The functional dominated by an integral has one velocity-independent bounded density. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ


def mass (f : Lp ℂ 2 μ) := ∫ u, ‖f u‖ ∂μ

theorem mass_cost : Cost (mass (μ:=μ)) where
  scale := by
    intro c f
    unfold mass
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  add := by
    intro f g
    have hh (f : L₂) : Integrable (fun x => ‖f x‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
    unfold mass
    rw [←integral_add (hh f) (hh g)]
    apply integral_mono_ae (hh (f+g)) ((hh f).add (hh g))
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx,Pi.add_apply]
    exact norm_add_le _ _

theorem mass_le (f : L₂) : mass f ≤ ‖f‖ := by
  let g : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp _
  have hg : ‖g‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with x hx
    change ‖g x‖ ≤ ‖f x‖
    rw [show g x = ‖f x‖ from hx,norm_norm]
  have he : mass f = ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1:ℝ),g⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one,setIntegral_univ]
    exact integral_congr_ae (Lp.memLp f).norm.coeFn_toLp.symm
  rw [he]
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  simpa using hg

theorem inner_control (f : L₂) (h : ∀ g : L₂, ⟪f,g⟫_ℝ ≤ mass g) :
    ∀ᵐ u ∂μ, ‖f u‖ ≤ 1 := by
  have hc : Integrable (fun u => ⟪f u,f u⟫_ℝ) μ := L2.integrable_inner f f
  have hn := ((Lp.memLp f).integrable (by norm_num)).norm
  have hh : ∀ᵐ u ∂μ, ⟪f u,f u⟫_ℝ ≤ ‖f u‖ := by
    apply ae_le_of_forall_setIntegral_le hc hn
    intro s hs _
    let g : L₂ := ((Lp.memLp f).indicator hs).toLp _
    have hg : ⇑g =ᵐ[μ] s.indicator f := ((Lp.memLp f).indicator hs).coeFn_toLp
    have h₁ : ⟪f,g⟫_ℝ = ∫ u in s, ⟪f u,f u⟫_ℝ ∂μ := by
      rw [L2.inner_def,←integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
      by_cases hi : x ∈ s <;> simp [hi]
    have h₂ : mass g = ∫ u in s, ‖f u‖ ∂μ := by
      rw [mass,←integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
      by_cases hi : x ∈ s <;> simp [hi]
    rw [←h₁,←h₂]
    exact h g
  filter_upwards [hh] with x hx
  rw [real_inner_self_eq_norm_mul_norm] at hx
  by_contra! h'
  exact (not_lt_of_ge hx) (lt_mul_of_one_lt_right (zero_lt_one.trans h') h')

theorem density (B : L₂ →ₗ[ℝ] ℝ) (h : ∀ f, |B f| ≤ mass f) :
    ∃ b : S → ℂ, Integrable b μ ∧ (∀ u, ‖b u‖ ≤ 1) ∧
      ∀ f, B f = ∫ u, ⟪b u,f u⟫_ℝ ∂μ := by
  let T := B.mkContinuous 1 (fun f => by rw [one_mul,Real.norm_eq_abs];exact (h f).trans (mass_le f))
  let g := (InnerProductSpace.toDual ℝ (L₂)).symm T
  have he (f : L₂) : ⟪g,f⟫_ℝ = B f := by
    change (InnerProductSpace.toDual ℝ (L₂)) g f = T f
    rw [show (InnerProductSpace.toDual ℝ (L₂)) g = T from
      (InnerProductSpace.toDual ℝ (L₂)).apply_symm_apply T]
  have hn := inner_control g (fun f => (he f).trans_le ((le_abs_self _).trans (h f)))
  let b := fun u => if ‖g u‖ ≤ 1 then g u else 0
  have hb : b =ᵐ[μ] g := hn.mono fun _ hx => if_pos hx
  refine ⟨b,((Lp.memLp g).integrable (by norm_num)).congr hb.symm,?_,?_⟩
  · intro u
    unfold b
    split_ifs with h
    · exact h
    simp
  intro f
  rw [←he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hb] with x hx
  rw [hx]

theorem real_kernel {p : E → ℝ} (hp : Cost p) (J : E →ₗ[ℝ] L₂)
    (L : E →ₗ[ℝ] ℝ) (h : ∀ x, L x ≤ mass (J x) + p x) :
    ∃ b : S → ℂ, Integrable b μ ∧ (∀ u, ‖b u‖ ≤ 1) ∧
      ∀ x, |L x - (∫ u, ⟪b u,J x u⟫_ℝ ∂μ)| ≤ p x := by
  obtain ⟨B,hB,hb⟩ := split hp mass_cost J L h
  obtain ⟨b,hb₁,hb₂,he⟩ := density B hB
  exact ⟨b,hb₁,hb₂,fun x => by rw [←he];exact hb x⟩

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
