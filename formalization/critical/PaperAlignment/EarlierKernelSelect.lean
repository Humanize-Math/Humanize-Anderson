import PaperAlignment.EarlierUniScalarData

/-! Invert the two physical scalar rows after the safe-event restriction is removed. -/

noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open Trajectory Trajectory.Body Lifts Shield.Method.Vary Tangent Tangent.Match Tangent.Origin
open scoped FixedMass NNReal
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {c Q d g r a b M C ε Λ N L : ℝ} {T : Readings MatrixData}
local notation "TV" => Velocity MatrixData

variable {m₁ b₁ : Tangent.Match.Row MatrixData} {Y D δ : ℝ}
local notation "V₁" => startTrial r c g d a b

def kernelPlane (r c g d a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] TV where
  toFun x := startTrial r c g d a b 0 x.1 x.2 0
  map_add' x y := by
    unfold startTrial
    rw [← map_add]
    simp [startScalars,mul_add]
  map_smul' t x := by
    unfold startTrial
    rw [RingHom.id_apply,←map_smul]
    simp [startScalars,mul_left_comm d t]

theorem kernel_trial_split {α ω l μ t u : ℝ} (hr : 0 < r) :
    startTrial r c g d (a+α/r^2) (b+g*ω) l μ t u =
      l • (V₁ 1 0 0 0 + V₁ 0 α ω 0) + V₁ 0 μ t u := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [startTrial,startScalars,Tangent.Match.trial,smul_eq_mul]
  all_goals (try field_simp)
  all_goals ring
  all_goals exact Or.inl trivial

structure KernelInitial (m₁ b₁ : Tangent.Match.Row MatrixData)
    (r c g d a b C ε Y : ℝ) : Prop where
  mass : ∀ μ t u, |m₁ (startTrial r c g d a b 0 μ t u)+μ| ≤ ε*(|μ|+|t|+|u|)
  variance : ∀ μ t u, |b₁ (startTrial r c g d a b 0 μ t u)-g*t| ≤
    ε*g*|t|+C*g^2*(|μ|+|u|)
  pure : |m₁ (startTrial r c g d a b 1 0 0 0)| +
    |b₁ (startTrial r c g d a b 1 0 0 0)| ≤ g*Y

theorem KernelInitial.lower (h : KernelInitial m₁ b₁ r c g d a b C ε Y)
    (hg : 0 < g) (he : ε ≤ 1/8) (hs : C*g ≤ 1/8) (μ t : ℝ) :
    g*(|μ|+|t|) ≤ 2*(g*|m₁ (V₁ 0 μ t 0)|+|b₁ (V₁ 0 μ t 0)|) := by
  have hm := h.mass μ t 0
  have hb := h.variance μ t 0
  rw [abs_zero,add_zero] at hm
  rw [abs_zero,add_zero] at hb
  have h₁ := (abs_sub_abs_le_abs_sub μ (-m₁ (V₁ 0 μ t 0)))
  rw [abs_neg,sub_neg_eq_add,add_comm μ] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (g*t) (b₁ (V₁ 0 μ t 0))
  rw [abs_sub_comm (g*t),abs_mul,abs_of_pos hg] at h₂
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans hm) hg.le,h₂.trans hb,
    mul_le_mul_of_nonneg_right he (show 0 ≤ g*|μ| by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ g*|t| by positivity),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ g*|μ| by positivity),
    show 0 ≤ g*|μ| by positivity,show 0 ≤ g*|t| by positivity]

theorem KernelInitial.select (h : KernelInitial m₁ b₁ r c g d a b C ε Y)
    (hr : 0 < r) (hg : 0 < g) (hgu : g ≤ 1)
    (he : ε ≤ 1/8) (hs : C*g ≤ 1/8) :
    ∃ α ω : ℝ, |α|+|ω| ≤ 2*Y ∧
      let V := startTrial r c g d (a+α/r^2) (b+g*ω)
      m₁ (V 1 0 0 0) = 0 ∧ b₁ (V 1 0 0 0) = 0 ∧
      ∀ l μ t u, m₁ (V l μ t u) = m₁ (V₁ 0 μ t u) ∧
        b₁ (V l μ t u) = b₁ (V₁ 0 μ t u) := by
  let L := (m₁.prod b₁).comp (kernelPlane r c g d a b)
  have hi : Function.Injective L := by
    rw [←LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨μ,t⟩ h₁
    change (m₁ (V₁ 0 μ t 0), b₁ (V₁ 0 μ t 0)) = (0,0) at h₁
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₁
    have hl := h.lower hg he hs μ t
    rw [h₁,h₂,abs_zero,mul_zero,add_zero,mul_zero] at hl
    have hr := nonpos_of_mul_nonpos_right hl hg
    exact Prod.ext (abs_nonpos_iff.mp (by linarith [abs_nonneg t] : |μ| ≤ 0))
      (abs_nonpos_iff.mp (by linarith [abs_nonneg μ] : |t| ≤ 0))
  have hu : Function.Surjective L := LinearMap.injective_iff_surjective.mp hi
  obtain ⟨⟨α,ω⟩,hp⟩ := hu (-m₁ (V₁ 1 0 0 0),-b₁ (V₁ 1 0 0 0))
  change (m₁ (V₁ 0 α ω 0), b₁ (V₁ 0 α ω 0)) = _ at hp
  obtain ⟨hm,hb⟩ := Prod.mk.inj hp
  have hl := h.lower hg he hs α ω
  rw [hm,hb,abs_neg,abs_neg] at hl
  have hs₀ : |α|+|ω| ≤ 2*Y := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hl,h.pure,mul_le_of_le_one_left (abs_nonneg (m₁ (V₁ 1 0 0 0))) hgu]
  have hid (l μ t u : ℝ) :
      m₁ (startTrial r c g d (a+α/r^2) (b+g*ω) l μ t u) = m₁ (V₁ 0 μ t u) ∧
      b₁ (startTrial r c g d (a+α/r^2) (b+g*ω) l μ t u) = b₁ (V₁ 0 μ t u) := by
    rw [kernel_trial_split hr]
    simp only [map_add,map_smul,hm,hb,add_neg_cancel,smul_zero,zero_add]
    exact ⟨trivial,trivial⟩
  refine ⟨α,ω,hs₀,?_⟩
  dsimp only
  have hzero : V₁ 0 0 0 0 = 0 := by simp [startTrial,startScalars,Tangent.Match.trial]
  have h₀ := hid 1 0 0 0
  rw [hzero,map_zero,map_zero] at h₀
  exact ⟨h₀.1,h₀.2,hid⟩

end Critical.Amplitude
end