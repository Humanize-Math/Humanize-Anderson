import PaperAlignment.FormUnitWeak
import PaperAlignment.FormUnitStrong
import PaperAlignment.FormUnitError

/-! Three physical normalizations at a moving radius. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000

variable {a : ℝ} {r : ℕ → ℝ} (ha : 0 < a) (hr : ∀ n, 0 < r n)
    {T : ℕ → Op} {U : Op}

def testing := dilate (inv_pos.mpr ha)

def conjugate (T : Op) : Op :=
  let D := (testing ha).toContinuousLinearMap
  D.adjoint ∘L (T ∘L D)

def inverse (T : Op) : Op := (a^2)⁻¹ • conjugate ha T

theorem on_pair (T : Op) (f g : H) :
    ⟪f,conjugate ha T g⟫_ℝ = ⟪testing ha f,T (testing ha g)⟫_ℝ := by
  simp only [conjugate,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem on_inverse (T : Op) (f g : H) :
    ⟪f,inverse ha T g⟫_ℝ = (a^2)⁻¹ * ⟪testing ha f,T (testing ha g)⟫_ℝ := by
  rw [inverse,ContinuousLinearMap.smul_apply,real_inner_smul_right,on_pair]

theorem test_limit (h : Tendsto r atTop (𝓝 a)) (f : H) :
    Tendsto (fun n => testing (hr n) f) atTop (𝓝 (testing ha f)) :=
  strong (inv_pos.mpr ha) (fun n => inv_pos.mpr (hr n)) (h.inv₀ ha.ne') f

theorem potential_limit (h : Tendsto r atTop (𝓝 a)) (ht : Weak T U) :
    Weak (fun n => transported (hr n) (T n)) (transported ha U) := by
  intro f g
  simp only [paired]
  exact (h.pow 2).mul (ht.moving (test_limit ha hr h f) (test_limit ha hr h g))

theorem right_limit (h : Tendsto r atTop (𝓝 a))
    (ht : ∀ f g : H, Tendsto (fun n => ⟪f,T n g⟫_ℝ) atTop (𝓝 ⟪f,U g⟫_ℝ)) (f g : H) :
    Tendsto (fun n => ⟪testing (hr n) f,T n (testing (hr n) g)⟫_ℝ)
      atTop (𝓝 ⟪f,conjugate ha U g⟫_ℝ) := by
  have hw : Weak T U := by
    intro u v
    simpa only [real_inner_comm v] using ht v u
  rw [on_pair]
  have hx := hw.moving (test_limit ha hr h g) (test_limit ha hr h f)
  simpa only [real_inner_comm (T _ _),real_inner_comm (U _)] using hx

theorem inverse_limit (h : Tendsto r atTop (𝓝 a))
    (ht : ∀ f g : H, Tendsto (fun n => ⟪f,T n g⟫_ℝ) atTop (𝓝 ⟪f,U g⟫_ℝ)) (f g : H) :
    Tendsto (fun n => ⟪f,inverse (hr n) (T n) g⟫_ℝ)
      atTop (𝓝 ⟪f,inverse ha U g⟫_ℝ) := by
  simp only [on_inverse]
  exact ((h.pow 2).inv₀ (pow_ne_zero _ ha.ne')).mul
    (by rw [← on_pair]; exact right_limit ha hr h ht f g)

theorem scalar_limit (c : ℝ)
    (ht : ∀ f g : H, Tendsto (fun j => ⟪f,T j g⟫_ℝ) atTop (𝓝 (c*⟪f,g⟫_ℝ))) (f g : H) :
    Tendsto (fun j => ⟪f,conjugate ha (T j) g⟫_ℝ) atTop (𝓝 (c*⟪f,g⟫_ℝ)) := by
  simpa only [on_pair,LinearIsometry.inner_map_map] using ht (testing ha f) (testing ha g)

end Critical.Form.Units
