import Critical.TangentSlotAvg
import Critical.TangentDuoCrudeTotal
import PaperAlignment.EarlierNearResidual

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → ℂ} {Y : α × α → ℂ} {p : ℕ} {a r : ℝ}

/-- Jensen's inequality for the conditional refresh. -/
theorem jump_avg (h : Bound (law μ hm) p Y a) (hp : p ≠ 0)
    (hx : AEStronglyMeasurable X μ) (heq : X =ᵐ[μ] fun x => ∫ y, Y (x,y) ∂kernel μ hm x) :
    Bound μ p X a := by
  have hi : Integrable Y (μ ⊗ₘ kernel μ hm) := h.integral hp
  have he : Integrable (fun z => ‖Y z‖ ^ p) (μ ⊗ₘ kernel μ hm) := h.mem.integrable_norm_pow hp
  obtain ⟨hl,hr⟩ := (Measure.integrable_compProd_iff he.1).mp he
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hr
  have hu : ∀ᵐ z ∂μ, ‖X z‖^p ≤ ∫ t, ‖Y (z,t)‖^p ∂kernel μ hm z := by
    filter_upwards [((Measure.integrable_compProd_iff hi.1).mp hi).1,hl,heq] with z hz ht hz'
    rw [hz']
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) p).trans ?_
    exact (convexOn_pow p).map_integral_le (continuous_id.pow p).continuousOn
      isClosed_Ici (.of_forall fun _ => norm_nonneg _) hz.norm ht
  have hu' := hr.mono' (hx.norm.pow p)
    (hu.mono fun _ hz => by rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]; exact hz)
  exact Bound.of_moment hp h.pos hx hu' ((integral_mono_ae hu' hr hu).trans
    ((Measure.integral_compProd he).symm.le.trans (h.moment hp)))

theorem jump_residual (h : Bound (law μ hm) p (fun z => X z.1 - X z.2) r)
    (hp : p ≠ 0) (hi : Integrable X μ) :
    Bound μ p (fun z => X z - (μ[X | m]) z) r := by
  have hy : Integrable (fun z : α × α => X z.2) (μ ⊗ₘ kernel μ hm) :=
    ((second μ hm).integrable_comp hi.1).mpr hi
  refine jump_avg h hp (hi.1.sub (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable) ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hi,
    ((Measure.integrable_compProd_iff hy.1).mp hy).1] with x hx hx'
  change Integrable X (kernel μ hm x) at hx'
  rw [hx,integral_sub (integrable_const _) hx', integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_smul]
  rfl


theorem jump_first_marginal (h : Bound (law μ hm) p (fun z => X z.1) r)
    (hp : p ≠ 0) (hx : AEStronglyMeasurable X μ) :
    Bound μ p X r := by
  refine jump_avg h hp hx (.of_forall ?_)
  intro x
  change X x = ∫ _y, X x ∂kernel μ hm x
  rw [integral_const, Measure.real,measure_univ, ENNReal.toReal_one,one_smul]

variable {A b H : ℝ} {S : Set α}

theorem jump_pay_bad (hA : 1 ≤ A) (hH : 0 ≤ H) (hS : MeasurableSet S)
    (hs : μ.real Sᶜ ≤ Real.exp (-256*((b+60)*A)))
    (Y : α × α → ℂ)
    (hY : Bound (law μ hm) 256 Y (2*(Real.exp ((b+56)*A)*H)))
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 128 Y r) :
    Bound (law μ hm) 128 Y (r+Real.exp (-2*A)*H) := by
  let ρ := law μ hm
  let T : Set (α × α) := Prod.fst ⁻¹' Sᶜ ∪ Prod.snd ⁻¹' Sᶜ
  have ht : MeasurableSet T :=
    (hS.compl.preimage measurable_fst).union (hS.compl.preimage measurable_snd)
  have he : ρ.real T ≤ Real.exp (-256*((b+59)*A)) := by
    refine (measureReal_union_le _ _).trans ?_
    unfold ρ
    rw [(first μ hm).measureReal_preimage hS.compl.nullMeasurableSet,
        (second μ hm).measureReal_preimage hS.compl.nullMeasurableSet]
    refine le_trans (add_le_add hs hs) ?_
    rw [←two_mul,show -256*((b+59)*A) = 256*A + -256*((b+60)*A) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hA,Real.add_one_le_exp (256*A)]) (Real.exp_pos _).le
  have h₀ : Capped (ρ.restrict T) 128 Y (Real.exp (-2*A)*H) := by
    refine (hY.capped.short T he).mono ?_
    have h₂ : 2 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
      (by positivity : 0 ≤ Real.exp ((b+56)*A)*H)) (Real.exp_pos _).le).trans_eq ?_
    rw [←mul_assoc,mul_right_comm _ H,←Real.exp_add,←Real.exp_add]
    ring_nf
  have h₁ : Set.univ ∩ Tᶜ ⊆ S ×ˢ S := by
    intro z hz
    exact ⟨Classical.byContradiction fun h => hz.2 (Or.inl h),Classical.byContradiction fun h => hz.2 (Or.inr h)⟩
  have h₂ := Capped.crude_total (by decide) MeasurableSet.univ ht
    (h.mono_measure (Measure.restrict_mono h₁ le_rfl)) h₀
  rw [Measure.restrict_univ] at h₂
  exact h₂.bound hY.measured

theorem jump_point_transfer (hA : 1 ≤ A) (hH : 0 ≤ H) (hS : MeasurableSet S)
    (hs : μ.real Sᶜ ≤ Real.exp (-256*((b+60)*A)))
    (hX : Bound μ 256 X (Real.exp ((b+56)*A)*H))
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 128 (fun z => X z.1) r) :
    Bound μ 128 X (r+Real.exp (-2*A)*H) := by
  have hh := (hX.lift _ (first μ hm)).mono (le_mul_of_one_le_left hX.pos (by norm_num : (1:ℝ) ≤ 2))
  exact jump_first_marginal (jump_pay_bad hA hH hS hs _ hh h) (by decide) hX.measured

theorem jump_local_transfer (hA : 1 ≤ A) (hH : 0 ≤ H) (hS : MeasurableSet S)
    (hs : μ.real Sᶜ ≤ Real.exp (-256*((b+60)*A)))
    (hX : Bound μ 256 X (Real.exp ((b+56)*A)*H))
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 128 (fun z => X z.1 - X z.2) r) :
    Bound μ 128 (fun z => X z - (μ[X | m]) z) (r+Real.exp (-2*A)*H) := by
  have hh := (hX.lift _ (first μ hm)).sub (hX.lift _ (second μ hm)) (by decide)
  rw [←two_mul] at hh
  exact jump_residual (jump_pay_bad hA hH hS hs _ hh h) (by decide) (hX.integral (by decide))

end Critical.Tangent.Even.Pieces.Twin