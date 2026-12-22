import PaperAlignment.CollarResponse
import PaperAlignment.OperatorAverage

noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {A T B : Hamiltonian} {P R S W : UnitTorusOperator} {σ a t C : ℝ}

def add (T : Hamiltonian) (W : UnitTorusOperator) : Hamiltonian :=
  T + W.toLinearMap.comp UnitTorusDomain.subtype

def loss (W : UnitTorusOperator) (σ : ℝ) := 1 + ‖W‖ / σ

theorem one_le_loss (W : UnitTorusOperator) (hs : 0 < σ) : 1 ≤ loss W σ :=
  le_add_of_nonneg_right (by positivity)

theorem dual_add (hT : Dual T T) (W : UnitTorusOperator) :
    Dual (add T W) (add T W.adjoint) := by
  intro u v
  change ⟪T u + W u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),T v + W.adjoint v⟫_ℂ
  rw [inner_add_left,inner_add_right,hT u v,ContinuousLinearMap.adjoint_inner_right]

theorem pert (hs : 0 < σ) (hW : Dissipative W σ) (hT : Dual T T) :
    Perturbation T (add T W) ‖W‖ (loss W σ) ∧
    Perturbation T (add T W.adjoint) ‖W‖ (loss W σ) := by
  have he (u : UnitTorusDomain) :
      σ * ‖(u:UnitTorusL2)‖^2 ≤ (⟪add T W u,(u:UnitTorusL2)⟫_ℂ).im := by
    have hz : (⟪T u,(u:UnitTorusL2)⟫_ℂ).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      rw [inner_conj_symm,← hT u u]
    change _ ≤ (⟪T u + W u,(u:UnitTorusL2)⟫_ℂ).im
    rw [inner_add_left,Complex.add_im,hz,zero_add]
    exact hW u
  have hh (u : UnitTorusDomain) :
      ‖W‖ * ‖(u:UnitTorusL2)‖^2 ≤ loss W σ * |(⟪add T W u,(u:UnitTorusL2)⟫_ℂ).im| := by
    calc
      _ = (‖W‖/σ)*(σ*‖(u:UnitTorusL2)‖^2) := by field_simp; ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
        ((he u).trans (le_abs_self _)) (by positivity) (zero_le_one.trans (one_le_loss W hs))
  have hd (V : UnitTorusOperator) (hv : ‖V‖ = ‖W‖) (u : UnitTorusDomain) :
      ‖add T V u - T u‖ ≤ ‖W‖*‖(u:UnitTorusL2)‖ := by
    change ‖T u + V u - T u‖ ≤ _
    rw [add_sub_cancel_left, ← hv]
    exact V.le_opNorm _
  refine ⟨⟨hd W rfl,hh⟩,⟨hd W.adjoint (ContinuousLinearMap.adjoint.norm_map _),fun u => ?_⟩⟩
  have eq := dual_add hT W u u
  rw [← inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2) (add T W.adjoint u)] at eq
  have hu := hh u
  rw [eq, Complex.conj_im,abs_neg] at hu
  exact hu

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (x : ℝ)

theorem zero_dual : Dual (pencil b ω P a 0 x) (pencil b ω P a 0 x) := by
  simpa only [neg_zero] using signs b ω P a 0 x

theorem opposite (ha : 0 < a) (hs : 0 < σ) (hW : Dissipative W σ) :
    IsDomainInverse (damped b ω P a W.adjoint x) (general b ω P a W.adjoint x) := by
  have h : Entrance (damped b ω P a W.adjoint x) σ⁻¹ := {
    A := pencil b ω P a (-σ) x
    R := (LocalAverage.inverse b ω P a σ x).adjoint
    H := change W.adjoint (-σ)
    a := 0
    b := -σ⁻¹
    reference := mirror b ω P x ha hs
    shift := damped_eq b ω P a W.adjoint x (-σ)
    start := fun u => by
      rw [zero_mul,zero_add,pencil_form,Complex.ofReal_im,zero_mul,zero_mul,add_zero,
        ← mul_assoc,neg_mul_neg, inv_mul_cancel₀ hs.ne',one_mul]
    finish := fun u => by
      have hh := damped_im b ω P (a:=a) x hW u
      have hh' : Dual (damped b ω P a W x) (damped b ω P a W.adjoint x) :=
        dual_add (zero_dual b ω P x) W
      have he := hh' u u
      rw [← inner_conj_symm (𝕜 := ℂ) (u:UnitTorusL2) (damped b ω P a W.adjoint x u)] at he
      rw [he,Complex.conj_im] at hh
      rw [zero_mul,zero_add,neg_mul,← mul_neg,le_inv_mul_iff₀ hs]
      exact hh
    bound := by simp [abs_of_pos (inv_pos.mpr hs)] }
  exact h.resolved_spec.1

def side (ha : 0 < a) (hs : 0 < σ) (hW : Dissipative W σ)
    (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (hm : t*‖W‖ ≤ 3)
    (d : Zone (pencil b ω P a 0 x) P t C) :
    Side (pencil b ω P a 0 x) (damped b ω P a W x) (damped b ω P a W.adjoint x) P
      (general b ω P a W x) (general b ω P a W.adjoint x) t C ‖W‖ (loss W σ) where
  d := d
  bound := ⟨ht,hc,hp,norm_nonneg _,hm,one_le_loss W hs⟩
  right := (pert hs hW (zero_dual b ω P x)).1
  left := (pert hs hW (zero_dual b ω P x)).2
  dual := dual_add (zero_dual b ω P x) W
  primary := (general_spec b ω P x ha hs hW).1
  secondary := opposite b ω P x ha hs hW

end Critical.Collar.General
