import PaperAlignment.TalentiUnitary

/-! The physical Euclidean L² isometry induced by x = Bᵀ y. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix Filter
open Form (H V grad)
open scoped Matrix ENNReal InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 3100

variable {B : KineticMatrix} (h : B.det ≠ 0)
local notation "μ" => (volume : Measure X)


theorem row_ae (y : Fin 4 → H) (v : X) (s : Finset (Fin 4)) :
    ⇑(∑ j ∈ s, v j • y j) =ᵐ[μ] fun x => ∑ j ∈ s, v j * y j x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i • y i) (∑ j ∈ s, v j • y j),
      Lp.coeFn_smul (v i) (y i),ih] with x hx hy hz
    simp only [hx,Pi.add_apply,hy,Pi.smul_apply,hz,smul_eq_mul]

def row (x : V) (v : X) : H := ∑ j, v j • grad j x

theorem row_coe (x : V) (v : X) :
    ⇑(row x v) =ᵐ[μ] along (fun j => grad j x) v :=
  row_ae (fun j => grad j x) v _

theorem unitary_coe (u : H) :
    ⇑(unitary h u) =ᵐ[μ] pullFun h u := pullL_coe h u

theorem weak_unitary (x : V) :
    hasWeakGradient4 (unitary h (Form.value x)) (fun i => unitary h (row x (B i))) := by
  have hw := pulled_weak h (Lp.memLp (Form.value x)) (du := fun i => grad i x)
    (fun i => Lp.memLp (grad i x)) (Form.weak x)
  intro i f hf hc
  have ht := hw i f hf hc
  have hu := unitary_coe h (Form.value x)
  have hv : ⇑(unitary h (row x (B i))) =ᵐ[μ]
      fun z => jac B * pulled h (fun j => grad j x) i z :=
    pull_coe h (row_coe x (B i))
  have hi : (∫ z, unitary h (Form.value x) z * fderiv ℝ f z (Pi.single i 1)) =
      ∫ z, jac B * (((Form.value x) ∘ change h) z * fderiv ℝ f z (Pi.single i 1)) := by
    apply integral_congr_ae
    filter_upwards [hu] with z hz
    rw [hz,pullFun,Function.comp_apply,mul_assoc]
  rw [hi,integral_const_mul,ht,mul_neg,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [hz,mul_assoc]

def lift (x : V) : V :=
  Form.sectionOf (unitary h (Form.value x)) (fun i => unitary h (row x (B i))) (weak_unitary h x)

theorem value_lift (x : V) : Form.value (lift h x) = unitary h (Form.value x) := rfl
theorem grad_lift (x : V) (i : Fin 4) : grad i (lift h x) = unitary h (row x (B i)) := rfl

end Critical.Modes.Anisotropic
