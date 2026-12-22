import Critical.NodeGrid

/-! The auxiliary scalar shift alone controls every positive node.
No terminal gap or endpoint continuation is used. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z)
  {c : ℝ} (s : Schedule c) (i j k : ℕ)

theorem im_addend (u : UnitTorusL2) :
    0 ≤ (⟪addend s i (j+1) u,u⟫_ℂ).im := by
  let p := s.data i
  have he (v w : UnitTorusL2) : ⟪v,p.P w⟫_ℂ = ⟪p.P v,w⟫_ℂ :=
    Phalf_inner (s.hr i) v w
  change 0 ≤ (⟪p.P (p.W (j+1) (p.P u)),u⟫_ℂ).im
  rw [← he]
  exact (mul_nonneg (sq_nonneg _) p.mpos.le).trans (p.W_im _ _)

theorem coercion (hk : 0 < k) :
    Nonempty (Entrance (grid (s.data i) (s.scalar i) (b.A ω) (j+1) k)
      (damping s i k)⁻¹) := by
  have hs := damping_pos s i k hk
  let σ := damping s i k
  let W := addend s i (j+1)
  rw [form]
  refine ⟨{
    A := base b ω σ
    R := b.atDamping σ ω
    H := W
    a := 0
    b := σ⁻¹
    reference := base_inverse b ω hs
    shift := fun _ => rfl
    start := ?_
    finish := ?_
    bound := by simp [σ,abs_of_pos (inv_pos.mpr hs)] }⟩
  · intro u
    rw [zero_mul,zero_add,base_form,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  · intro u
    rw [zero_mul,zero_add,drive_apply,inner_add_left,Complex.add_im,base_form]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (im_addend s i j u)) (inv_nonneg.mpr hs.le))
    rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]

theorem actual_inverse (hk : 0 < k) :
    let T := nodes (s.data i) (s.scalar i) b.A (j+1) k ω
    IsDomainInverse (drive (base b ω (damping s i k)) (addend s i (j+1))) T ∧
      ‖T‖ ≤ (damping s i k)⁻¹ := by
  intro T
  rw [← form]
  exact (coercion b ω s i j k hk).some.resolved_spec

end Critical.Collar.Node
