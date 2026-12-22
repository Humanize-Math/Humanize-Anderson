import Critical.DecaySupport
import Critical.DecayFlow

/-! Exact collar locality of the physical partial insertion.
The initial clip is pointwise. Each subsequent correction consists
of two short-range heat steps with a pointwise mask between them. -/
noncomputable section
namespace Critical.Decay.Separate
open FixedMass PAM4D MeasureTheory Modes Seed
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {q : UnitTorus → ℝ} {a b w : ℝ} {u v : UnitTorusDomain}
  (h : Separate q w a b u v)

private theorem short_heat {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hw : 0 < w) (hle : t ≤ 2*w^2) (f : UnitTorusL2) :
    ∀ᵐ x ∂(volume : Measure UnitTorus),
      (∀ᵐ y ∂(volume : Measure UnitTorus), dist x y ≤ w/4 → f y = 0) →
      Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t) f x = 0 := by
  have hb : Real.sqrt t/10 ≤ w/4 := by
    have hh : Real.sqrt t ≤ 2*w := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    linarith only [hh,hw]
  let hu := torusHeatKernel_bounded (L := 1) hσ
  have he := boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable σ (χ_measurable t)) hu.choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le σ (χ_range t) z).trans (hu.choose_spec.2 z)) f
  unfold Screen.CutHeat.operator
  filter_upwards [he] with x hx
  intro hf
  rw [hx,boundedIntegralKernelFn]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℂ)) ?_) (integral_zero _ _)
  filter_upwards [hf] with y hy
  rcases le_or_gt (dist x y) (w/4) with hd|hd
  · rw [hy hd,mul_zero]
  · rw [Screen.CutHeat.kernel,χ_outer ht x y (hb.trans hd.le),Complex.ofReal_zero,
      zero_mul,zero_mul]

include h

theorem pointwise (m : C(UnitTorus,ℂ)) :
    ⟪torusMultiplication m (u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h.left,h.right,torusMultiplication_coe m (u:UnitTorusL2)] with x hx hy hz
  rw [Pi.zero_apply]
  rcases lt_or_ge a (q x) with he|he
  · rw [hz,hx he,mul_zero,inner_zero_left]
  · rw [hy (by linarith only [he,h.gap]),inner_zero_right]

theorem initial {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (B : ℝ) (i : Cutoff) (c : ℝ) (D : Kinetic) (x : Ω × ℝ) :
    ⟪(Seed.sample φ W B i c D).V x (u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0 := by
  rw [Seed.potential,ContinuousLinearMap.neg_apply,inner_neg_left]
  let V := clampedPotential B i.strength i.ε (Resampling.field φ W i x) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
  exact (congrArg Neg.neg (h.pointwise V)).trans neg_zero

theorem correction {T : UnitTorusOperator} (m : Multiplier T) (M : ℝ)
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hle : t ≤ 2*w^2) :
    let Φ := Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t)
    ⟪Screen.correction M t Φ T (u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0 := by
  intro Φ
  have hu : ∀ᵐ x ∂(volume : Measure UnitTorus), a+1/2 < q x → Φ (u:UnitTorusL2) x = 0 := by
    filter_upwards [short_heat hσ ht h.positive hle u] with x hx
    intro he
    apply hx
    filter_upwards [h.left] with y hy
    intro hd
    exact hy (by linarith only [he,h.near hd])
  have hv : ∀ᵐ x ∂(volume : Measure UnitTorus), q x ≤ a+1/2 → Φ (v:UnitTorusL2) x = 0 := by
    filter_upwards [short_heat hσ ht h.positive hle v] with x hx
    intro he
    apply hx
    filter_upwards [h.right] with y hy
    intro hd
    exact hy (by linarith only [he,h.gap,h.near ((dist_comm y x).trans_le hd)])
  have he : ⟪T (Φ (u:UnitTorusL2)),Φ (v:UnitTorusL2)⟫_ℂ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hu,hv,m.acts (Φ (u:UnitTorusL2))] with x hx hy hm
    rw [Pi.zero_apply]
    rcases le_or_gt (q x) (a+1/2) with hl|hl
    · rw [hy hl,inner_zero_right]
    · rw [hm,hx hl,mul_zero,inner_zero_left]
  rw [Screen.correction,ContinuousLinearMap.smul_apply,inner_smul_left,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_left,he,mul_zero]

variable {Z : Type} [MeasurableSpace Z] {n β N τ : ℝ} {s : Setup β}
  (p : Paint Z) (r : Mesh s N τ) (hn : 0 < n) (d : Sample Z) (ω : Z)

theorem layer_change (j : ℕ) (ht : r.t (j+1) ≤ 2*w^2) (x : Cells.Mask ((p.flow r hn).cells j)) :
    ⟪((p.flow r hn).layer d j).U x ω (u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0 :=
  h.correction (cells ((p.masks r).cell j) x ω) s.M
    (div_pos (r.pos _) (sq_pos_of_pos hn)) (r.pos (j+1)) ht

theorem sample (j : ℕ) (hj : j < r.k) (he : r.t (j+1) = 2*w^2)
    (x : Cells.Mask ((p.flow r hn).cells j))
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (href : d.ref.D = (matrixKinetic G hG).D)
    (hV : ⟪d.V ω (u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0) :
    ⟪(((p.flow r hn).layer d j).sample x).A ω u,(v:UnitTorusL2)⟫_ℂ = 0 := by
  have hi (i : ℕ) (hi : i ≤ j) :
      ⟪((p.flow r hn).before d i).A ω u,(v:UnitTorusL2)⟫_ℂ = 0 := by
    induction i with
    | zero =>
      rw [Flow.before,Sample.apply,href,inner_add_left,h.kinetic hG,hV,add_zero]
    | succ i ih =>
      have hh := h.layer_change p r hn d ω i
        ((r.increasing (Nat.succ_le_succ (Nat.le_of_succ_le hi)) hj).trans_eq he)
        (fun _ => true)
      have hd : ((p.flow r hn).before d (i+1)).A ω u =
          ((p.flow r hn).before d i).A ω u +
            ((p.flow r hn).layer d i).U (fun _ => true) ω (u:UnitTorusL2) := by
        rw [Flow.before,Sample.apply,Sample.apply]
        exact (add_assoc _ _ _).symm
      rw [hd,inner_add_left,ih (Nat.le_of_succ_le hi),hh,add_zero]
  have hd : (((p.flow r hn).layer d j).sample x).A ω u =
      ((p.flow r hn).before d j).A ω u +
        ((p.flow r hn).layer d j).U x ω (u:UnitTorusL2) := by
    rw [Sample.apply,Sample.apply]
    exact (add_assoc _ _ _).symm
  rw [hd,inner_add_left,hi j le_rfl,h.layer_change p r hn d ω j he.le x,add_zero]

end Critical.Decay.Separate

